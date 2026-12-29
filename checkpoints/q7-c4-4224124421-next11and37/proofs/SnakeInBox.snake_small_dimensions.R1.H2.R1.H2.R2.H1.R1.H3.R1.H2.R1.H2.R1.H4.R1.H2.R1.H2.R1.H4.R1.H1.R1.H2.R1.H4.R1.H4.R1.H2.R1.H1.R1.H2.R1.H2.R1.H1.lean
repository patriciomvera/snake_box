import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2088313 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123155503644696) (lf 155659) (lf 155659)) (lf 8265006124671624773784) (lf 50033081294923) (lf 68726792478797)) (node (node (lf 5301854219) (lf 16241279011) (lf 5301854219) (lf 5301854219)) (lf 11611234445) (lf 123709085524113) (lf 9298262528114529304756)) (node (node (lf 118209782161559) (lf 13826023502) (lf 118209782161559) (lf 118209782161559)) (lf 3825639475) (lf 66526426882073) (lf 3473695)) (node (node (lf 103914654638235) (lf 16242221170) (lf 103914654638235) (lf 103914654638235)) (lf 106115557138589) (lf 1843359) (lf 3211625))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 8634058123378647646346) (lf 8855504637150434525356)) (node (node (lf 936845490254913676) (lf 128654538260526) (lf 936845490254913676) (lf 936845490254913676)) (lf 11812593830) (lf 133605092925651) (lf 8121032761)) (node (node (lf 119307280507029) (lf 16643981379) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 123709622395033) (lf 3277107)) (node (node (lf 8117414155484147122316) (lf 138554572243056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1441187618644951072) (lf 15101305041) (lf 3539313))) (node (node (node (lf 106507) (lf 117658348077086) (lf 106507) (lf 106507)) (lf 11879653543) (lf 14027432077) (lf 7852679267)) (node (node (lf 12013723795) (lf 133053121708086) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 14564368595) (lf 139104664395965)) (node (node (lf 32437539397643) (lf 123159664394326) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001626) (lf 990912328639266970) (lf 3178821)) (node (lf 53328528793625) (lf 1679555) (lf 2007269) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 1597603) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 62128917192781) (lf 68727597867123)) (node (node (lf 954862087519248530) (lf 138550948364346) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225475784723) (lf 12617969311018801217558) (lf 3547567)) (node (node (lf 120409073885339) (lf 136354072559706) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311931) (lf 139103053766813) (lf 3211601)) (node (lf 106113677910173) (lf 963883583378350274) (lf 1925227) (lf 128652524994576)))) (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 417827) (lf 99739700883462732043010058) (lf 139104396091627)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 8265082710607389065360) (lf 991319)) (node (node (lf 118209782210711) (lf 14631329882) (lf 118209782210711) (lf 118209782210711)) (lf 7852204085) (lf 136903762043093) (lf 3195173)) (node (node (lf 121506572230805) (lf 16913309820) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472861) (lf 1761487) (lf 3457387))) (node (node (node (lf 9740205152083120300038) (lf 131951865233436) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876149) (lf 7315497035) (lf 1657386792527921232)) (node (node (lf 1812111379) (lf 138550143057966) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 133605361344659) (lf 16712106216)) (node (node (lf 119307280490633) (lf 117661569302606) (lf 119307280490633) (lf 119307280490633)) (lf 12282282134) (lf 9150593986187708924056) (lf 3391803)) (node (lf 1288047087694594070) (lf 106115489988768) (lf 123709890961569) (lf 3252619))) (node (node (node (lf 2885902347) (lf 15369224222) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 8707854109071898132620) (lf 7718199347)) (node (node (lf 14161436819) (lf 12482797626) (lf 14161436819) (lf 14161436819)) (lf 132504104607919) (lf 14832836821) (lf 139104597278908)) (node (node (lf 32437673615371) (lf 128657222615126) (lf 32437673615371) (lf 32437673615371)) (lf 103916399648923) (lf 68725987057755) (lf 3293509)) (node (lf 18143888220177) (lf 1876169) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 112710479093899) (lf 14362632278) (lf 112710479093899) (lf 112710479093899)) (lf 6862972516324592599178) (lf 62128917192721) (lf 139104933028083)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 100617462112403) (lf 14564384919) (lf 3424531)) (node (node (lf 120409073868939) (lf 15033221216) (lf 120409073868939) (lf 120409073868939)) (lf 68723839311925) (lf 123709890863261) (lf 3359067)) (node (lf 123708011454623) (lf 7047159881) (lf 1630362445917274154) (lf 138548129792016)))) (node (node (node (node (lf 1597579) (lf 10940022812) (lf 1597579) (lf 1597579)) (lf 1859747) (lf 129207314784459) (lf 139104127639725)) (node (node (lf 114909770817677) (lf 105564793733166) (lf 114909770817677) (lf 114909770817677)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 942135)) (node (node (lf 1253401) (lf 835651) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 123709622509721) (lf 3326245)) (node (node (lf 103914654638221) (lf 16643981414) (lf 103914654638221) (lf 103914654638221)) (lf 9298023808194401697964) (lf 1843297) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 10603487262) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 7315628109) (lf 132507057856721)) (node (node (lf 3422773267) (lf 113261912113206) (lf 3422773267) (lf 3422773267)) (lf 35737416605713) (lf 8929206034056095482002) (lf 2072701)) (node (node (lf 972861642219094152) (lf 15369617486) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136281) (lf 1558296054712582170) (lf 3326269)) (node (lf 87971601793174) (lf 680003) (lf 1053967672365564066) (lf 3219847))) (node (node (node (lf 11476885643) (lf 133051511095326) (lf 11476885643) (lf 11476885643)) (lf 58827831894059) (lf 114363102478534) (lf 134706483585203)) (node (node (lf 29139004497941) (lf 119859250413626) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 14832803989) (lf 3187075)) (node (node (lf 85232590957988797898440714) (lf 138552827412566) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103366643826858) (lf 68725718605853) (lf 3408201)) (node (lf 53328528777233) (lf 1026937276964864194) (lf 108807751456828358694338600) (lf 13087408144))) (node (node (node (lf 918828891648401546) (lf 15033720928) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 132505178595529) (lf 139104664576181)) (node (node (lf 47830836371463) (lf 15369502784) (lf 47830836371463) (lf 47830836371463)) (lf 102816619585683) (lf 14430036119) (lf 3244315)) (node (node (lf 8043618172539944263818) (lf 136354475212896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115557187757) (lf 9298167940976811344076) (lf 3539291)) (node (lf 106113677893777) (lf 14564335817) (lf 130307900137643) (lf 95667712540696)))) (node (node (node (node (lf 188423) (lf 13087506460) (lf 188423) (lf 188423)) (lf 10773348927599370633250) (lf 129207314768011) (lf 132507057627309)) (node (node (lf 114910844690577) (lf 119858445107246) (lf 114910844690577) (lf 114910844690577)) (lf 97318524510375) (lf 63228026216531) (lf 13798705061769037660214)) (node (node (lf 48932092846101) (lf 16107044931) (lf 48932092846101) (lf 48932092846101)) (lf 1098981675319574676) (lf 136904298930389) (lf 3457327)) (node (node (lf 6936696433977169445004) (lf 136355146301546) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808193998979228) (lf 1585320401323032608) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 102265185058846) (lf 900812294115631238) (lf 900812294115631238)) (lf 783718705347707014) (lf 15906480331) (lf 132506990543024)) (node (node (lf 10134659219) (lf 15369420854) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 5704933397) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 133054732320846) (lf 32437673631771) (lf 32437673631771)) (lf 94300641405253634983526424) (lf 14832853147) (lf 3473729)) (node (lf 35736342749213) (lf 1859779) (lf 958565) (lf 3506557))) (node (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 62127843434569) (lf 134156727763122)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 5973401683) (lf 3326211)) (node (node (lf 102814874558611) (lf 14630568026) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 53332555702301) (lf 3408207)) (node (lf 53330676293657) (lf 56630151012359) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 3154370577) (lf 15704342563) (lf 3154370577) (lf 3154370577)) (lf 7315365933) (lf 132506252353741) (lf 136905641074869)) (node (node (lf 118207768879251) (lf 133053792796736) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 53332287348809) (lf 3522845)) (node (node (lf 85835946946058649289785356) (lf 15705350250) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100906021045) (lf 9298167940976408625308) (lf 3473761)) (node (lf 123705863905425) (lf 14564270217) (lf 129207784521898) (lf 13087473688))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369175064) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671624773776) (lf 58829174317131) (lf 68726792478765)) (node (node (lf 3154370567) (lf 16241680498) (lf 3154370567) (lf 3154370567)) (lf 15906218155) (lf 132505178546321) (lf 9298276040562678857908)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 7852171315) (lf 53332287332377) (lf 3490079)) (node (node (lf 121506840682651) (lf 16643981413) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472885) (lf 1794263) (lf 3342697))) (node (node (node (lf 13356032135) (lf 15369207836) (lf 13356032135) (lf 13356032135)) (lf 1876137) (lf 8634058124478159274122) (lf 9298226494919463764140)) (node (node (lf 936845490254913672) (lf 131953073193006) (lf 936845490254913672) (lf 936845490254913672)) (lf 11745444006) (lf 133605361361107) (lf 8120901689)) (node (node (lf 88520954929289) (lf 16644595832) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 136904298930329) (lf 3326259)) (node (node (lf 8117414157133615890572) (lf 136355683172466) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557105825) (lf 15101272273) (lf 3178869))) (node (node (node (lf 2885787659) (lf 119857371365406) (lf 2885787659) (lf 2885787659)) (lf 11342766217) (lf 15906611405) (lf 7852679251)) (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 14832804051) (lf 139104127525053)) (node (node (lf 50031738724379) (lf 14362124374) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272302936090) (lf 1810525) (lf 3195205)) (node (lf 35736342749201) (lf 1745091) (lf 7047274595) (lf 86871082516496))) (node (node (node (lf 95117487743115) (lf 13825064995) (lf 95117487743115) (lf 95117487743115)) (lf 129205167055019) (lf 53331750395921) (lf 68727597867093)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 14564384979) (lf 3383707)) (node (node (lf 102815008776339) (lf 138553095848026) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 139103322218709) (lf 3162451)) (node (lf 88521357598865) (lf 927851487757353094) (lf 59930564976683) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 99740291179273090748661770) (lf 132507057873101)) (node (node (lf 44533509398541) (lf 16912769148) (lf 44533509398541) (lf 44533509398541)) (lf 12684992653) (lf 8855378520966094717072) (lf 991287)) (node (node (lf 118209782145159) (lf 15033172035) (lf 118209782145159) (lf 118209782145159)) (lf 7852236853) (lf 119311441764505) (lf 3227941)) (node (node (lf 121506572230797) (lf 15704342630) (lf 121506572230797) (lf 121506572230797)) (lf 139100905971869) (lf 1761439) (lf 3506539))) (node (node (node (lf 84122371432583) (lf 133051376877596) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631073954) (lf 6241787981) (lf 1657386792527921200)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 35737416622097) (lf 8043744303020015894674) (lf 16712106200)) (node (node (lf 720660063086346376) (lf 119860592590926) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617260679318) (lf 1794139) (lf 3473723)) (node (lf 10805829787) (lf 12953452704) (lf 123709622460577) (lf 3277175))) (node (node (node (lf 10403029131) (lf 10604036126) (lf 10403029131) (lf 10403029131)) (lf 15637749897) (lf 1695823) (lf 63228563054643)) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 16443449557) (lf 139104060407996)) (node (node (lf 50029859659787) (lf 131955757547606) (lf 50029859659787) (lf 50029859659787)) (lf 103916399583387) (lf 53332555816989) (lf 3342661)) (node (lf 35736342732825) (lf 1745101) (lf 66528037642343) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 14630469667) (lf 95118293082253) (lf 95118293082253)) (lf 8633859947400709554314) (lf 101553901283135817486237712) (lf 136905641320661)) (node (node (lf 47830836387863) (lf 119859653066816) (lf 47830836387863) (lf 47830836387863)) (lf 133602945179827) (lf 14430134471) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 128657893703776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311901) (lf 139103322218653) (lf 3391835)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 1630361895557480490) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 368675) (lf 120410282221707) (lf 130307900154029)) (node (node (lf 97317584773257) (lf 13087653934) (lf 97317584773257) (lf 97317584773257)) (lf 1433647) (lf 1728595) (lf 843863)) (node (node (lf 48929945346069) (lf 1597542) (lf 48929945346069) (lf 48929945346069)) (lf 12685058197) (lf 136903762043081) (lf 3244331)) (node (node (lf 121508719763613) (lf 16912449638) (lf 121508719763613) (lf 121508719763613)) (lf 9298023808194401697948) (lf 53332555800657) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 10940039198) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707719) (lf 7315496973) (lf 132507057856689)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 1744981) (lf 1711436585663037532)) (node (node (lf 972865490711134344) (lf 13825261646) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953542169) (lf 1558295504352788506) (lf 3350935)) (node (lf 1318945) (lf 1630403) (lf 1089996469384528034) (lf 3375485))) (node (node (node (lf 13624369291) (lf 136350046027806) (lf 13624369291) (lf 13624369291)) (lf 90068884478223274941366282) (lf 1712209) (lf 133605898215603)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 16443416725) (lf 3227907)) (node (node (lf 87421711769747) (lf 123159932829786) (lf 87421711769747) (lf 87421711769747)) (lf 103366643826842) (lf 68725987057749) (lf 3162443)) (node (lf 53330676293661) (lf 1630279) (lf 136905372803273) (lf 113259361976336))) (node (node (node (lf 918828892453707914) (lf 1876131) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 114912858284177) (lf 134706483601589)) (node (node (lf 47832447049751) (lf 12885737536) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 972895731106496662) (lf 3375389)) (node (node (lf 8043618172539877081226) (lf 138553498501216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115557187741) (lf 8265136760400524181660) (lf 3318163)) (node (lf 123705863938193) (lf 15638077641) (lf 129758144512202) (lf 100065759117336)))) (node (node (node (node (lf 10134560903) (lf 113260167282716) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 8634058124478226456770) (lf 139104127393965)) (node (node (lf 792721505079361672) (lf 123156980039726) (lf 792721505079361672) (lf 792721505079361672)) (lf 96768768688294) (lf 50033618214931) (lf 2039929)) (node (node (lf 84628054144109948558278664) (lf 16107724912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1499191) (lf 123709622493337) (lf 3522863)) (node (node (lf 8117288054694580748428) (lf 138554169589866) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1581121) (lf 1585320401054597152) (lf 3457393))) (node (node (node (lf 900812294652502150) (lf 105563719991326) (lf 900812294652502150) (lf 900812294652502150)) (lf 819747502366670982) (lf 13758980237) (lf 132506722107568)) (node (node (lf 10403094675) (lf 12214648886) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 7852466261) (lf 14020088509751603462204)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 14698569931) (lf 3506497)) (node (lf 53328528793629) (lf 696397) (lf 1876195) (lf 3539325))) (node (node (node (lf 15944059559947) (lf 12482723875) (lf 15944059559947) (lf 15944059559947)) (lf 102815948431499) (lf 62128917192783) (lf 1099011914909499570)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320616) (lf 5973401623) (lf 3350935)) (node (node (lf 120407060603027) (lf 128657491050586) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 68725987057693) (lf 3457359)) (node (lf 53330676293649) (lf 98531217821732469624815622) (lf 1117024664621449384) (lf 9664503824))) (node (node (node (lf 5301854225) (lf 15704809578) (lf 5301854225) (lf 5301854225)) (lf 7315234829) (lf 123709085556881) (lf 139104664330421)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3359007)) (node (node (lf 85837127537679366701088780) (lf 16107044965) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103916399599773) (lf 1843419) (lf 3490145)) (node (lf 123708011454617) (lf 15638012041) (lf 1941613) (lf 113259898847256))))) (node (node (node (node (node (lf 1138823) (lf 10201382936) (lf 1138823) (lf 1138823)) (lf 8265006124671624741008) (lf 58829979639883) (lf 110016382146554406048989228)) (node (node (lf 5301854215) (lf 16643981347) (lf 5301854215) (lf 5301854215)) (lf 12685025453) (lf 132506252353681) (lf 991347)) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (lf 4094107701) (lf 53332287234073) (lf 3522847)) (node (node (lf 86322065875085) (lf 16644874360) (lf 86322065875085) (lf 86322065875085)) (lf 106115557073053) (lf 1794255) (lf 3359083))) (node (node (node (lf 891803995751907463) (lf 10469818396) (lf 891803995751907463) (lf 891803995751907463)) (lf 1482925) (lf 1679437) (lf 9298240007367613317292)) (node (node (lf 7674638256168252833928) (lf 133052584837166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 133605361377491) (lf 136905641238745)) (node (node (lf 119307817394327) (lf 16912449603) (lf 119307817394327) (lf 119307817394327)) (lf 12282380454) (lf 136903761928345) (lf 3211577)) (node (node (lf 1302559) (lf 138554706460786) (lf 1302559) (lf 1302559)) (lf 12953551024) (lf 15101272225) (lf 3309941))) (node (node (node (lf 221195) (lf 123155906297886) (lf 221195) (lf 221195)) (lf 15637749927) (lf 14832738445) (lf 64329148424243)) (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 16443416787) (lf 139104597410012)) (node (node (lf 32437673615379) (lf 15369683030) (lf 32437673615379) (lf 32437673615379)) (lf 1414162721943142426) (lf 53332555817045) (lf 3227973)) (node (lf 53328528793617) (lf 1679561) (lf 7047274567) (lf 9663963152))) (node (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (lf 129204361715851) (lf 62128917192777) (lf 68727597867061)) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3293449)) (node (node (lf 102815008776331) (lf 15033213024) (lf 102815008776331) (lf 102815008776331)) (lf 68723570860077) (lf 123709890928797) (lf 3277139)) (node (lf 106113677910169) (lf 963880284776317062) (lf 1630362445917470794) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (lf 1400995) (lf 99740291233316286277107722) (lf 132507057873069)) (node (node (lf 97316510998665) (lf 100067235512366) (lf 97316510998665) (lf 97316510998665)) (lf 15906349229) (lf 8855446076609906966672) (lf 942183)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058227) (lf 123709622509769) (lf 3260709)) (node (node (lf 121508719730843) (lf 16107044966) (lf 121508719730843) (lf 121508719730843)) (lf 139100905906333) (lf 1695903) (lf 3539307))) (node (node (node (lf 92918464454791) (lf 136349911810076) (lf 92918464454791) (lf 92918464454791)) (lf 1368103) (lf 7315529805) (lf 1657386792527724592)) (node (node (lf 3422740499) (lf 105565330604086) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 8929188018558074372242) (lf 16712007896)) (node (node (lf 7969714099905612644488) (lf 123159127523406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 1558296054712647754) (lf 3506491)) (node (lf 10805829783) (lf 581699) (lf 1013430876934635680) (lf 3449251))) (node (node (node (lf 11476770955) (lf 128653464518686) (lf 11476770955) (lf 11476770955)) (lf 1044931881915957384) (lf 1504246261309063238) (lf 134706483716307)) (node (node (lf 15944596496403) (lf 113262180548666) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766673) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 50031738740763) (lf 133055269191766) (lf 50031738740763) (lf 50031738740763)) (lf 102816351084699) (lf 68725718605909) (lf 3162439)) (node (lf 53328528777241) (lf 1876173) (lf 62129454243913) (lf 102264245534736))) (node (node (node (lf 112710479126669) (lf 14631067738) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 132505178595533) (lf 136905641320629)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 133603213615283) (lf 14430134423) (lf 3277077)) (node (node (lf 8043492070650799079562) (lf 131956428636256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3473755)) (node (lf 106113677893785) (lf 14027399367) (lf 130307900334283) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 368681) (lf 129206375243915) (lf 139104396091597)) (node (node (lf 114909770817673) (lf 113261375242286) (lf 114909770817673) (lf 114909770817673)) (lf 3288719403) (lf 50033618231379) (lf 843831)) (node (node (lf 48932092846103) (lf 15704342595) (lf 48932092846103) (lf 48932092846103)) (lf 16443220149) (lf 119311441666201) (lf 3359023)) (node (node (lf 121506572181645) (lf 131957099724906) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401632412) (lf 1585320401323098192) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 95668115193886) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360903) (lf 14027432139) (lf 132506990739664)) (node (node (lf 5570453523) (lf 119858981978166) (lf 5570453523) (lf 5570453523)) (lf 35737416572945) (lf 5973385299) (lf 1711436585663037500)) (node (node (lf 972865490711117960) (lf 128656685744206) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953443865) (lf 14832853203) (lf 3375425)) (node (lf 18144022470681) (lf 1663171) (lf 860261) (lf 3391869))) (node (node (node (lf 13624500363) (lf 138549069316126) (lf 13624500363) (lf 13624500363)) (lf 102816082665643) (lf 53331750412365) (lf 134156727894226)) (node (node (lf 10182981059645284720658) (lf 15369453626) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132504104607913) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 87421711769739) (lf 14630559834) (lf 87421711769739) (lf 87421711769739)) (lf 103366643761306) (lf 53332555767837) (lf 3342667)) (node (lf 35736342700049) (lf 47834058006599) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 2080514059) (lf 835619) (lf 2080514059) (lf 2080514059)) (lf 3288702989) (lf 132506252353743) (lf 139104933028053)) (node (node (lf 87421443301523) (lf 128655746220096) (lf 87421443301523) (lf 87421443301523)) (lf 133602945163411) (lf 1777753) (lf 3391773)) (node (node (lf 1286173) (lf 835685) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 9298167940976811344028) (lf 3375457)) (node (lf 123708011454621) (lf 14027399305) (lf 129758144512170) (lf 102264782405656)))) (node (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 8043708269824413548682) (lf 9298240007368016167116)) (node (node (lf 936836693155217544) (lf 15369355310) (lf 936836693155217544) (lf 936836693155217544)) (lf 96768768688294) (lf 63228026183699) (lf 8121131097)) (node (node (lf 84628054252200188107210772) (lf 16241279043) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825655859) (lf 136903762026649) (lf 3162419)) (node (node (lf 8117414157133615939732) (lf 133057014022256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1441187618913452064) (lf 12986944727638820388896) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 13087522846) (lf 900812294652559497) (lf 900812294652559497)) (lf 1384489) (lf 14832771277) (lf 1085497268139327664)) (node (node (lf 12013707411) (lf 128655075131446) (lf 12013707411) (lf 12013707411)) (lf 97318524526737) (lf 5973385237) (lf 139104664527069)) (node (node (lf 32437539397651) (lf 138552290541646) (lf 32437539397651) (lf 32437539397651)) (lf 33539064422427) (lf 14698569883) (lf 3522881)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 1908965) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 53331750412305) (lf 133605831098546)) (node (node (lf 810733705035423890) (lf 133053390143546) (lf 810733705035423890) (lf 810733705035423890)) (lf 8855234388183685070992) (lf 5839151127) (lf 3482023)) (node (node (lf 102814874558603) (lf 131956025983066) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026797) (lf 139103053766869) (lf 3490127)) (node (lf 88521357631641) (lf 113812943986823) (lf 1080992018976014504) (lf 15369109520))) (node (node (node (lf 5301985297) (lf 16107044899) (lf 5301985297) (lf 5301985297)) (lf 11879686315) (lf 132505178579089) (lf 9298276040563618513076)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3408159)) (node (node (lf 85837127663781805736280084) (lf 16108003440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021037) (lf 1843415) (lf 3514795)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 68727060930667) (lf 117657945423896))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 352291) (lf 50033081278475) (lf 110016824868412175078228012)) (node (node (lf 5301985311) (lf 16644333688) (lf 5301985311) (lf 5301985311)) (lf 11879686285) (lf 8855446076609906966728) (lf 991335)) (node (node (lf 100615985488007) (lf 14630469699) (lf 100615985488007) (lf 100615985488007)) (lf 3825639445) (lf 66526963769369) (lf 3178789)) (node (node (lf 103914386186389) (lf 16912449637) (lf 103914386186389) (lf 103914386186389)) (lf 139101174472877) (lf 1794207) (lf 3391851))) (node (node (node (lf 1122313) (lf 128653330300956) (lf 1122313) (lf 1122313)) (lf 1876141) (lf 6241755211) (lf 1974385)) (node (node (lf 1543675923) (lf 136351119769646) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 133605092909203) (lf 136905574121688)) (node (node (lf 119307817394325) (lf 16913031292) (lf 119307817394325) (lf 119307817394325)) (lf 12282380438) (lf 8265118743802991411352) (lf 3359035)) (node (node (lf 2214846491) (lf 138555109113976) (lf 2214846491) (lf 2214846491)) (lf 12953551008) (lf 15101206689) (lf 3342709))) (node (node (node (lf 614411) (lf 10604027934) (lf 614411) (lf 614411)) (lf 11879653513) (lf 15906480269) (lf 7718330451)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 14295916693) (lf 139104597409980)) (node (node (lf 50029859659795) (lf 14362132566) (lf 50029859659795) (lf 50029859659795)) (lf 103916399648939) (lf 53332555817037) (lf 3260741)) (node (lf 53330676293663) (lf 1745097) (lf 6913024071) (lf 10939924496))) (node (node (node (lf 95118293049483) (lf 14362001443) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 53331750363153) (lf 112434528969722038816768052)) (node (node (lf 17044108140551) (lf 113262583201856) (lf 17044108140551) (lf 17044108140551)) (lf 102816619602099) (lf 14564384967) (lf 3244301)) (node (node (lf 120409073868947) (lf 15369764960) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 139103322218701) (lf 3424599)) (node (lf 106113677910161) (lf 5973352521) (lf 1630362445917470762) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (lf 1466531) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 114908697043081) (lf 102266258800686) (lf 114908697043081) (lf 114908697043081)) (lf 15906218125) (lf 8855446076609906933904) (lf 942167)) (node (node (lf 7896026205551422750854) (lf 1876163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170901) (lf 136904298930391) (lf 3309861)) (node (node (lf 121506840682645) (lf 16241279078) (lf 121506840682645) (lf 121506840682645)) (lf 7084401006900703232156) (lf 1008926177661403294) (lf 3178861))) (node (node (node (lf 110511187370119) (lf 138548935098396) (lf 110511187370119) (lf 110511187370119)) (lf 100617059377319) (lf 5436448781) (lf 1657386792259289136)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (lf 62125695688721) (lf 8929206032956583854226) (lf 136905574121688)) (node (node (lf 972865490711134356) (lf 13825253454) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524816023607) (lf 1558296054712647706) (lf 3522875)) (node (lf 10671579287) (lf 614467) (lf 1859683) (lf 3187075))) (node (node (node (lf 13624254603) (lf 131951999451166) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 14027448523) (lf 134706483716275)) (node (node (lf 29138736029715) (lf 117660227125306) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 16443482325) (lf 3162371)) (node (node (lf 85231410240267290920763402) (lf 136353804124246) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 846779546229620890) (lf 68725718605901) (lf 3375433)) (node (lf 35736342732817) (lf 1876181) (lf 62129454243881) (lf 105562780467216))) (node (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 114912858316945) (lf 139104664576213)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 133602810945683) (lf 118211661586583) (lf 3522841)) (node (node (lf 8043618172539944263826) (lf 133055940280416) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 106115557187765) (lf 139103053652125) (lf 3490139)) (node (lf 123705863938201) (lf 15638012103) (lf 130307900334251) (lf 10939990040)))) (node (node (node (node (lf 873787397950750854) (lf 105563585773596) (lf 873787397950750854) (lf 873787397950750854)) (lf 434221) (lf 129206509461643) (lf 139104396091565)) (node (node (lf 114910844559497) (lf 117659421818926) (lf 114910844559497) (lf 114910844559497)) (lf 1360113478899417126) (lf 63228026200147) (lf 712759)) (node (node (lf 31337759285257) (lf 15705071722) (lf 31337759285257) (lf 31337759285257)) (lf 16443154581) (lf 136903762043033) (lf 3408175)) (node (node (lf 121508719730829) (lf 133056611369066) (lf 121508719730829) (lf 121508719730829)) (lf 9298010295745849426076) (lf 1585320401323098144) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 100066161770526) (lf 110512261243017) (lf 110512261243017)) (lf 819750800968704162) (lf 14832738507) (lf 132506990739632)) (node (node (lf 82814444134824463330082835) (lf 123157516910646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446953) (lf 7852433491) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 131955220676686) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 14832853195) (lf 3408193)) (node (lf 18144022470673) (lf 1728707) (lf 893029) (lf 3416479))) (node (node (node (lf 909820593553113227) (lf 11678277678) (lf 909820593553113227) (lf 909820593553113227)) (lf 96218878664843) (lf 53331750412361) (lf 134156727894194)) (node (node (lf 86321931657363) (lf 12483084346) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 1761367) (lf 3293443)) (node (node (lf 102815008792731) (lf 15369715802) (lf 102815008792731) (lf 102815008792731)) (lf 102816283967642) (lf 68725987057741) (lf 3359055)) (node (lf 53328528744465) (lf 56630151028807) (lf 132506789159081) (lf 119856431841296))) (node (node (node (lf 5301739527) (lf 1335398) (lf 5301739527) (lf 5301739527)) (lf 7315267629) (lf 132505178595473) (lf 139104933028021)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 133603213598867) (lf 53332287348821) (lf 3490077)) (node (node (lf 51131384569883) (lf 1876070) (lf 51131384569883) (lf 51131384569883)) (lf 103916399665309) (lf 9298167940976811278492) (lf 3408225)) (node (lf 106113677861009) (lf 15638143177) (lf 129758144315562) (lf 105563317338136)))) (node (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 8634004080183119200394) (lf 9298240007368016167084)) (node (node (lf 936845489248239752) (lf 11677777966) (lf 936845489248239752) (lf 936845489248239752)) (lf 11812593834) (lf 102158438002440724053245970) (lf 8121131065)) (node (node (lf 88520954929301) (lf 16241942642) (lf 88520954929301) (lf 88520954929301)) (lf 3825655831) (lf 136904298930377) (lf 3195187)) (node (node (lf 8117414157133615939724) (lf 136355548954736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1441187618913386528) (lf 15101305049) (lf 3506545))) (node (node (node (lf 1138699) (lf 113260301500446) (lf 1138699) (lf 1138699)) (lf 3825606697) (lf 15906513101) (lf 1990771)) (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 7852433429) (lf 139104664527037)) (node (node (lf 50029725442067) (lf 119861129461846) (lf 50029725442067) (lf 50029725442067)) (lf 1414163272303001642) (lf 14698504347) (lf 3547567)) (node (lf 35736342749209) (lf 1646787) (lf 1941733) (lf 83572547584016))) (node (node (node (lf 9887797121270329483274) (lf 12886237248) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204227498123) (lf 62127843434513) (lf 2007157)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 5839052823) (lf 3514795)) (node (node (lf 120407060603019) (lf 133055537627226) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026781) (lf 139103053766861) (lf 3539279)) (node (lf 88521357631633) (lf 118210990497927) (lf 1117020815994978472) (lf 9664512016))) (node (node (node (lf 3154370571) (lf 16107462768) (lf 3154370571) (lf 3154370571)) (lf 12684992683) (lf 132506252353737) (lf 9150688575524852891828)) (node (node (lf 100615582834823) (lf 13825065027) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 48934106505241) (lf 3440927)) (node (node (lf 85837127663781805736280076) (lf 16241279077) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021021) (lf 1843407) (lf 3539297)) (node (lf 8264866511433774596240) (lf 1663051) (lf 62129722712141) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26a63ec82af1135 0x22424d5c5b70c0d 0x1f3a4d6c2af0572 0x26b64d687c9055a) (w 0xf424d7c45b0899 0x1a4c4a749b187e2 0x26d603c87de9367 0x1cd44dbc7bd0df5)) (q (w 0x141c40249b98352 0x26f63de87349377 0x267c4b68507100d 0x27060a681a8937f) (w 0x25a239ec6e10e79 0xf424ddc9911376 0x71c2cd45158a2a 0x27164db87749387))) (q (q (w 0x1dd44e3c7bd0e4d 0x263423487de9393 0x1d243b9870e9397 0x212a4e6c3bd0432) (w 0x26f438a49cf936a 0xed41dc85f28e2b 0x274621a89b0937b 0xf424e9c7bd0f2d)) (q (w 0x1c124eac46f08e6 0x1ea43c847058dc2 0x181e1de86070e8a 0xca23a2c2630545) (w 0xe824ebc0ff046a 0x98c41c49d9855a 0x3dc19349db906a 0x277e071832693bb)))) (q (q (q (w 0x27863438689128d 0x26ce4f089b31321 0x278e34486971185 0x278c4a7868b1165) (w 0x1a1c34588ba93cb 0x230c34a899093cf 0x70c3ec49e793ce 0xbdc00b49e9838e)) (q (w 0x1a1c4ac49eb841e 0x1c1c3d7871c93db 0xea38ec21905ca 0x8c11c49ef803a) (w 0x27ce15f829e93e3 0xa0c36349f584b2 0x271c39a49f784fe 0x27ee304863493f3))) (q (q (w 0x19624fec5170d59 0x18242f949ff8cd2 0x1ed43db87769403 0x1a9a502c5991407) (w 0x21a400b4a078ba6 0x1df43bd4a09920a 0x1664506c73b1417 0x1d6a508c39f141f)) (q (w 0x148c357475b8f3a 0x1abe2de85c1130a 0x1d72509c2d50755 0x27142cc475d8efa) (w 0x1ed43db8736942b 0x28663de8768942f 0x1b7c3964a1b8eea 0x1ca63db8728943b))))) (q (q (q (q (w 0x28743b74a1f8dfa 0x24244368016943b 0x288650c87b290db 0x288e4458927002d) (w 0x217e472885f002d 0x21c6438890d002d 0x2176465885d002d 0x86437687950e19)) (q (w 0xa141cb46ed81aa 0xf42512c3a70756 0xea2513c5670ac6 0x28a61c386cb0512) (w 0xe7a285c50b0a29 0x1b7438c4515941a 0x5c4006816e8e33 0xf44439801682df))) (q (q (w 0x21ce16f834082e3 0x28ae2df85c10d89 0x1bea3b3c7ad0ecd 0x1a2c45846fb93a6) (w 0x43a516c93b13a7 0x1a5c4564a2f817e 0x2102519c8e91463 0x5a51ac8370d2e)) (q (w 0x1c6a42cc8af10b2 0x95c14f471b8dc2 0x28e615d83a8946f 0x1a5c4624a3b870e) (w 0x28fe2af83d0947b 0x1c0a520c7b70f69 0x145c35546df8dbe 0x290e122822a8e07)))) (q (q (q (w 0x291641d8a111089 0x22dc476832f12e1 0x1c943d88708948f 0x1a244b847098432) (w 0x21a41154a499282 0x1d041de4869928a 0x16fc2e086c69497 0x2624445822a949b)) (q (w 0x233c34488de9117 0x29463448852949f 0x148c4f24a539082 0x1a2c42945118a22) (w 0x1b6c3884a55906e 0x98415146db8432 0x295e33486aa8e23 0xdc41d2827d06a1))) (q (q (w 0x17043368a4294b3 0x290e10586ab0d5a 0x296e2dd85c10cad 0x29761a9805106a1) (w 0x297e44d826110e1 0x17da530c2630539 0x1a2c47d4a6384c6 0x1a2c4b84a65915a)) (q (w 0x1a3c47c4a67916e 0xb241d24a6991d2 0x29b6334865694d7 0x1daa3abc7bd0ead) (w 0xb244d04a6f8f6e 0x9241154a719152 0xa1435586ad062a 0x29d616783a894e7)))))) (q (q (q (q (q (w 0x29cc105820f0649 0xeac34d85230d5e 0xf92357c1fb074e 0x1a244a24a738766) (w 0xd7c4174a77930a 0xd7c4124a7986c2 0xd7c46e4a7b91ae 0x1c2419c4a7d9056)) (q (w 0x215c44980168e13 0x13440c480e094ff 0x219400b4a818176 0xc3c07048659202) (w 0x208409d89529507 0x16ec2e08654950b 0x2a26130829e950f 0x177a11cc20b0471))) (q (q (w 0x2a2e31c863707e6 0x2a3611782c10541 0x2a3e349868d1299 0x235c42581391049) (w 0xdbc17383509523 0x16f42e086a89527 0x3dc1788326952b 0xfc41fb863a952f)) (q (w 0x2a6e36e879a9533 0x20844b9855112a5 0x9fc14685f6953b 0x16fc21f8624953f) (w 0xf1c1e584909543 0x2a8e3de87848923 0x2a961b382510685 0xe72553c04d0135)))) (q (q (q (w 0x16fc3114aa9942e 0x2ab612a829e9557 0x1b3a4fcc9f90681 0xc3838aaf8f5e) (w 0xa9431c47078432 0x2ace1fc80389563 0x1b3e36886cf0005 0x17a2368c5070b39)) (q (w 0x29043cc47858f0a 0x1e163718784956b 0x202a136c27d04d9 0x8da55bc32d065e) (w 0xe5c1d242378416 0x2aee23883d09573 0x1ae2370c6e10e5d 0x16ec2d9472f8bf6))) (q (q (w 0x271c3d945b38422 0x17e255fc341157b 0x1ce2560c05100a6 0x98c14f46dd8dba) (w 0x1b7636e879a9587 0x28fa3cdc6090d89 0x1e43ec455d8aba 0x1e22562c845147f)) (q (w 0xa1414f4ac78f3a 0x2b2e3658ac984fe 0x1b22566c241053d 0x1edc3c34acf8706) (w 0x12b626284ac8f0f 0xcfa568c2c30541 0x133c3654ad38dc2 0x1d043d7876295ab))))) (q (q (q (q (w 0x1d4e3d787528ec7 0x10261de84090e82 0x2b5e45182ab0fc5 0x2b5a56cc293055a) (w 0x17f435c4ad7935a 0xcc619888fa95b7 0x205a56ec5fd0c59 0x13241e84adf86ce)) (q (w 0x2b8e028829e95c3 0x239a572c07d1121 0x9242ef4ae780fa 0xf42574c6350c72) (w 0x17ec5584aeb8a3e 0x172432f86a695db 0x2bc612486ac95df 0x5a579c2650545))) (q (q (w 0x1ae23f7c7f90fde 0x1d02371c6e30f66 0x1d061de8003155e 0x2abe36083150d05) (w 0xf4210dc21b002d 0xbcc195447f88fe 0x2bde179835695eb 0x1b1257cc37106a9)) (q (w 0x1b841a04afb8996 0x24fc0a1881c95fb 0x16c62dd85b095ff 0xd6111803507a1) (w 0x15da28ac5150b2d 0x166a2bac5750796 0x1df43cf457788d2 0x2c0e26786549603)))) (q (q (q (w 0x165a4fcc9f9073d 0x144c3534b0589fa 0x1e43e54b078bb2 0xb1c14f4b09911a) (w 0x41408580169617 0x2c3e4e28596961b 0xd240b54b118352 0x3ac0d4416b818a)) (q (w 0x2c56179865c9627 0x1bf258bc2e9064d 0x101c3a04b198f6e 0x287c1a144018802) (w 0x1b12203c1391626 0xdac1ce4b1b851a 0x188e2218622963b 0x1b8e29686e30ed1))) (q (q (w 0x179258fc2d50c6d 0x7b41d34b218bfa 0x2c6658c876a9647 0x2c960a685311382) (w 0x2c9e290851b07a1 0x11fa575c51915d5 0x4ec298447f88f2 0xa243114b29880a)) (q (w 0x1db2311c63b0c6a 0xf423c4c7890f3a 0x2a6431b879d8c32 0xc4418a83509657) (w 0x2cbe4e2859a965b 0x14c2598c1390351 0x2b341514b338a92 0x2cd650d8596959b))))))) (q (q (q (q (q (q (w 0x2c043bd4b378a5e 0x2c0617986568ef7 0x1f2259cc1e30361 0x1a5444f4b3b80f6) (w 0x2cbe59781a8967b 0x1aaa59ecb3d1119 0x18a259fc66b0a12 0x99c57b4b4188b6)) (q (w 0x229c343889e9687 0x2d1e2838596968b 0x6c25a4c2d30755 0x90411c4b4b83ce) (w 0x2d3e1c483a6969b 0x229a5a8c693112d 0x1ddc2cb4b538d0e 0x227c59f8b5096ab))) (q (q (w 0x2d66119832896af 0xef25adc3731645 0xe24591474b8e96 0x227c5ab8b5296bb) (w 0x2d7e50b86b896af 0x2d861b081d9073a 0x1a9a5b1c4530b31 0x99c4f54b658c62)) (q (w 0x2da64e281a896cf 0x2dae3bf873d1639 0x2db644b8693113d 0x16525b7c3670681) (w 0xe9a5b8c6290ef6 0xb541d24b7383f6 0x172427a86ac96eb 0x116c314859516ef)))) (q (q (q (w 0x841944b79912a 0x116c3164b7b8046 0x16241f2845096fb 0x1ddc3cc8b7907cb) (w 0x1acc00287b50f6e 0x17e432f868304d2 0x215c45488930caa 0x16245a84b79913a)) (q (w 0x13d42e48b7096ff 0x116c5a986ab0d52 0x2de43278b7f112a 0x17ec59e82eb05e6) (w 0x228c309843f0872 0x22a42a4860b113e 0x224c5ab83d10c1e 0x1ab44534b3d913a))) (q (q (w 0x18a427a85c90b96 0x2dfc44a845b0b2a 0x1ed43db87770f32 0x2cf432c865f0d66) (w 0x227c45185fb0a92 0xf4430788a90c16 0x1ed644e889316ae 0xc9c59ec01f0471)) (q (w 0x88459e4b57864a 0x2d4259ec325064e 0x1ed444d8b798afa 0x160c5a847b5913e) (w 0x1ed644f87b51132 0x6a25c0ca1b0b31 0x194419340f381e6 0x223427684e30d56))))) (q (q (q (q (w 0x1a1c34a8897114e 0x1ed644f87b50d26 0x6cc0e383a91121 0x2e0e0618326914f) (w 0x2e1633682eb0cad 0x1b125c3c31506a5 0x5341a24b898cd2 0x2e3617983269717)) (q (w 0xd145c7c2df064d 0x20d45c6888f029a 0x22342c188990b16 0x2e46127889f0d2a) (w 0x13cc1f180230651 0x1ef43ba859509ea 0x16244498b910e4e 0x152444f8695111a))) (q (q (w 0x160c44c857d1136 0x193c52183248e4f 0x13a458686ab04be 0x215c2f985f70e4e) (w 0x225422d87b51126 0x228c2be889b0b12 0x1c9e44f8695111a 0x26bc27a83d309e5)) (q (w 0x1edc3ba87590b2a 0x14c43b4876b0f7a 0x2c345c6888f029a 0x152439383ff082a) (w 0x162c41a889310ae 0x225422d85831132 0x228c2be889b0b12 0xf4e44f8695111a)))) (q (q (q (w 0x165412789c9067d 0xbcc27a85f7111e 0x150c21b835905be 0x2e2436386590d56) (w 0x22341e988a90cd2 0x116c44f87b50d2a 0x15f444d8589112a 0x227444983d11146)) (q (w 0x17721e9c89f16a2 0x1c9e3568415848a 0x19623b4c65f0d6d 0x14c23b5c66d05d6) (w 0x1d241de47bd829a 0x197418886828e93 0xf4c5a949c98caa 0x11f431c43d3913e))) (q (q (w 0x2dfe5bf889e961b 0x175411582d11675 0x227442b86350c72 0x215c23e8b3a90af) (w 0x227c34a888d0ed6 0x1ed444983d107a6 0x20d45bf8895113a 0x2d4c44f8b510b16)) (q (w 0x1d8c1de43d3913e 0x224416c87c88ec7 0x1dba42bc1c7038a 0x2cfc1e9476f8efa) (w 0x165a1e9c89f16a2 0x15420e4b3b96d6 0x1b125b5c5f50be6 0x2e4e3378b918ac6)))))) (q (q (q (q (q (w 0xf4e44f83d316a5 0xd4a5a9c2df067d 0x1b125cac15706e6 0x9fc1344b97944e) (w 0x2af435b4b99868e 0xc9c00f83249737 0x16ce1dc85b2973b 0x2a0a4f7c24313dd)) (q (w 0x8442d84a83817a 0xbf610782fc8b63 0x19fa255c3b70955 0x1704340467f8b82) (w 0xf861d983e08d03 0x12ba17dc20f05f5 0x83413444af876e 0x9ae106826a84d3))) (q (q (w 0x12c220ec3b50839 0x82c11d44b1876e 0xf8e1d983e28477 0xbe233ec5c10cf9) (w 0x170434142f9841e 0x10861da84208d07 0x107a310c5bf0c41 0xed420d441f876a)) (q (w 0x108e1da84228837 0x176a4e8c3b513a1 0x16f42ee45db8b7a 0x18962df86248bbb) (w 0x187a30ec5bf0c39 0x16f42ef461f8b7e 0x2b5e1cd8ad68bbf 0x9b2256c3b70959)))) (q (q (q (w 0x133c557426d841a 0x2e661078b98955f 0x27c2129c20704a5 0xeb41ed49f18416) (w 0xf6e1d7840c875b 0x1742205c3af0815 0x16e4333440d8b6a 0xb9610482e48ba3)) (q (w 0x127a302c5b70c09 0x3fc5ac449f8762 0x826104871c8ccf 0xa1d7c3af0801) (w 0x1b6400144018dae 0x1b4e36980028daf 0x2da001c6d50005 0x1c2c10c40b78dd2))) (q (q (w 0x1b6638682188dab 0xef210cc70f0431 0x1d1c1de46e98e86 0x1c2e3a783ea877b) (w 0x1a621f5c75107d5 0x1edc37a46998f56 0x2de3d680b68deb 0x1bba37bc77d0ded)) (q (w 0x1cfc37c46ef8e7e 0x1c363d7874c8df3 0x1ba2387c7b10e3d 0x1ea436946e98f62) (w 0x1b563d486d48da7 0x1b62001c7950005 0x1e541de46d98f2a 0x1b963b986e4877b))))) (q (q (q (q (w 0x1d22200c7730801 0x1ccc391471d8ee6 0x1c8e39987308e3f 0x5a36bc7330dad) (w 0x84400b420b8416 0x83610680168423 0x5a107c20f002d 0x20cc00b421d843a)) (q (w 0x1cce43b80168e63 0x5a39fc883002d 0x204400b474390fe 0x1d2644380168e8f) (w 0x5a3a6c87b002d 0x2411540178f8e 0x3e007822a8013 0x8aa009c0130455))) (q (q (w 0xee42d8422b90c2 0x1d462e08aae8e9f 0x8aa108c3b90421 0x20f4398422b921e) (w 0x1cce48987328e63 0x1d0a39fc91f0e7d 0x20643a347439236 0x1d2649187488e8f)) (q (w 0x5a3a6c9170e99 0x6d420340178fa2 0x1d665378758880f 0xa2410f85df0c75) (w 0x2dba3b9cae91556 0x7411c477d8286 0x3c004820e8f2b 0x1eae0a68b128f53)))) (q (q (q (w 0x18e23d6c35f0739 0x14413547af8886 0xd4c13f826a8f63 0x1ede00680c706ae) (w 0x18b23e3c33d0bd1 0x1aea408c39f0dba 0x29041a185310bc6 0x2c0a35dc72914de)) (q (w 0x131432e48198986 0x2de444f48338cae 0x18ec1448aaa90c3 0xa3431048778c6a) (w 0x2884298487b8d92 0xd9c2a881430d72 0x220e1c283a890ff 0x221e1b086dd073d))) (q (q (w 0x12aa48dc0c30955 0x16bc32e4aaf8192 0x2d6655a86b49607 0x3c009800914fd) (w 0x2de6249865896df 0x124c5814b9f85be 0x4ec5894b0385be 0xbd408183269743)) (q (w 0x4140858a7e9747 0x2e9e1208324974b 0x1ada1d7c49d075d 0x10143714ba98f66) (w 0x1a3c44b46e38bfa 0x2eb658c852e9757 0x2ebe452868d113d 0x1adc3be86450a5d)))))))) (q (q (q (q (q (q (q (w 0x2ece1bf86c89763 0x277a5dac2830c49 0x1c743c94bb785be 0x2ee613c87938c0a) (w 0xb725ddc2a50c5d 0x2ef61d583a7050a 0x2efe16783710751 0x1df25e0c5fd0c51)) (q (w 0x154432486431736 0x19d443d86c49737 0x2f0e33a86c490f7 0x2ec25e2c65f0d55) (w 0x14ba5d8c5510286 0x1b2a5e3c13b0aa2 0x2ec06f4bc9862a 0x2725e5c1a3033e))) (q (q (w 0x162c41a4bcd848e 0x2dbe44e8b6e979f 0x127a5e8c1d30a29 0x282c2ca47638ec6) (w 0x15b42b783d097a7 0x2bee2648afa97ab 0x1aca5ebc1d90739 0x124c2974bd98bfa)) (q (w 0xb641d44bdb826e 0xfbc1f6863497bb 0x18e41f9863687db 0x2f86175832697bf) (w 0x2f8e33784a10ca9 0x11325f2c6710cad 0x107a215c42b084e 0x7c41d4441f8872)))) (q (q (q (w 0x229e453883497cf 0x2fa630584110be5 0xeaa5f5c381001d 0x11c1ed4bed85b2) (w 0x109c2f243db889a 0x1b6c3c144278862 0x2fbe50185968f07 0x28342cb4bf18d6e)) (q (w 0x2a0c0984a0d873a 0x2fd632f865697e7 0x2fde1ab837d04d5 0x2f425fccb3d0d05) (w 0x28540d44bfb86be 0xfc41fb89fa942b 0x193632686c697fb 0x99c5ffc15d06a9))) (q (q (w 0x19363268b6a9803 0x18923dbc0c90f6d 0x2dae2fc85f304ba 0x300e1b8825d06a9) (w 0x2fd2602c2f30649 0x2e40704bf58b5e 0x6a2603c133026a 0x1b6c3d34bad975a)) (q (w 0x17e42218bb49813 0x197c3544bb58be6 0x1b5438982529817 0xf6c3a98a4a981b) (w 0x304630a86c4981f 0x1aaa609c2d70f91 0x174c1e84c1589ea 0x144c28483d0982f))))) (q (q (q (q (w 0x149428e83d09833 0x132421e89b09837 0x307634086aa9363 0x307e3088a9f0d95) (w 0xe72610c60f07a1 0xd841cf4c2386c2 0x309e33b86a8984b 0x30a633b83790d91)) (q (w 0x30ae1aa80c505f5 0x2a6c3598aef0c51 0x2bbe3bb8a410ef2 0x30b61bb82e706a5) (w 0x1b2a617c3150d01 0x4ca618c611071a 0x221c3174c338062 0x17741108680910f))) (q (q (w 0x30de2ec8b6e986b 0x2c8261cc47f13f5 0x125c1d74c3b9546 0x125e1b08514875f) (w 0x14c261ec1b30139 0x4dc0d84c3f9436 0x1a4c27188969883 0x310e1fb83d3113e)) (q (w 0x225c28984e307a5 0x2ebc5a2889f0d26 0x1dac12f8c36988b 0x30de2768ba507a6) (w 0x311e1e983ef09e5 0x30dc6238653064d 0x223c5a18ba4986f 0x124c09b814d188e)))) (q (q (q (w 0x2242623c52d0a62 0xa940d981c70756 0x2a6c3bb862f0b32 0x20d4623876d14de) (w 0x311e22d85c90b16 0x1ec42b8b0d0f91 0x19b435548578b32 0x17cc61b85f69893)) (q (w 0x311e6238c3787fe 0x117431c82d10f91 0x1ddc42b47c988a6 0x312e296885794de) (w 0x1f242c58835186e 0xf4c24984a107a2 0x228c2ea85d316de 0x312444e8893188e))) (q (q (w 0x16642c588a6986f 0xa24146845b15de 0xf142e986251146 0x152461b85fb0f6a) (w 0x227c34a888d1152 0x2d445a28baf188a 0x2aa435b47b5913e 0xbcc12e8350914f)) (q (w 0x2d143da86ac9553 0x160c5b647b5988a 0x30de254865c96a3 0x1ed45a8cb511131) (w 0x310c35447b59136 0x310e33486ab0cd2 0x1ed2622c55d1711 0x1ed65a28baf1886)))))) (q (q (q (q (q (w 0x2dc622d85fd16e1 0x224c2d884e30ca9 0x2d143528baf1887 0x30ec3ba4c4796da) (w 0x116c5b885950b86 0x22440ec84968b87 0x224c59582cf054a 0x17aa595c4f5113a)) (q (w 0x14c435b85c7067a 0x28645518a41089a 0x16543ba87770eae 0x18ea19ec549080a) (w 0xcf4229845d1826 0x223c32f8b2b16de 0x138c3b58b150caa 0x1a544468509175e))) (q (q (w 0x1fc444f85c31146 0x13d42a48b450a2e 0xb4431e433d880a 0x224c2d8833c8b87) (w 0x22a45b68c471142 0x310a19ec89b0f6a 0x2db45d78b450cd2 0x2d1219ec7b5067a)) (q (w 0x69c5e747f18d56 0x16643cb8a190a62 0x116c2fe8aef0c52 0x2cca0d3c549080a) (w 0x223c41a814d10ae 0x20d62a48b150b16 0x20d42498c4b179d 0x1a5444685490f92)))) (q (q (q (w 0x19ac1e88619113e 0x16c46248b6f0fe2 0x69c45185d50ba6 0x2d145d7889d1126) (w 0x69e2e488a1080a 0x22a40d386ad1689 0x2d145d78a5716da 0x2d443da889b067a)) (q (w 0xcf61798352834f 0x19623dac45b1781 0x26a3e4c66d05da 0x185c36347f180d6) (w 0xf4430a8b88906b 0x195a42bc4a30aba 0x69a447c655155e 0xdc41d241a790c2))) (q (q (w 0x224e1798b5690c3 0x177244ec3671761 0x182c1e8489f8492 0x228e14182689143) (w 0x8e2454c6750d55 0x19d41e84aaf8baa 0x2d1630886c69657 0x2d4630682d10c71)) (q (w 0xf4243dc87b07a1 0x2e1a5b6c55d1786 0x1dec3164b6f8622 0x2e1e33086b696e3) (w 0x1b6a5d7c3c70ae5 0x8225d8c2b3056e 0x1e942e84bc18602 0x10dc5704bc38e3a))))) (q (q (q (q (w 0x2f3e60485d095c3 0xc2e18584bb1785 0x3026250866b0ca9 0xc2e35c830b0d65) (w 0xf4255dc46d1575 0x304e3048bfd15f6 0x196261dc30d05f1 0x2dfc44a4c4385de)) (q (w 0x1dec2cd41a7834e 0x13ec2cd48958c52 0x311e26084ae96ff 0x2cba625c3cb0c41) (w 0x1dec3174c4d88a6 0x31462348577189f 0xd0a629c9eb06a5 0xb7c1924a1d943a))) (q (q (w 0x315e33b86aa98ab 0x1a9a62cc6770d91 0x1b1262dc6c51362 0x1a9431a4c5d8c1e) (w 0x1a0262fc6150d8a 0x318e3548c618996 0x31962348b710aed 0x319e2ad81d117e1)) (q (w 0x14ba634c43b00e1 0x30c1054c6b8286 0x152424b4c6d803e 0xc1c05586ec892f) (w 0x8fc13a8119097a 0xe7c0bf817d0a5e 0x1cf437c8a19073a 0x4661af877f0eea)))) (q (q (q (w 0x2cea13ac15310b1 0xcdc46146ed8ab6 0x31be13183569677 0x3092638c0510419) (w 0x1ae2507c549141e 0x93c14f4c7386ce 0x1bac06a4c758686 0x55413a40d58d9e)) (q (w 0x1bae5af8c2484eb 0x22c25afc26706ad 0x21c41b4c77810e 0x141c19b8a0c98f3) (w 0x5140a486d698f7 0xe7418486b698fb 0x15941e8436986d2 0x152c5fd4c7f8ad2))) (q (q (w 0xd6c199839c9903 0x321618683569907 0x2162643c07b0f95 0x322645c8013001e) (w 0xa7a645c16106a9 0x152c59b4c8d8bde 0x32260048c88991f 0x324626584c10ca9)) (q (w 0x15a649c07b1161 0x323431b4c9584ca 0x3266165829e992f 0x30fe0a68c3f0b29) (w 0xa8a64dc4c10955 0x1b2264ecacd0476 0x9b41514c9f861a 0xb2c150426d8542))))))) (q (q (q (q (q (q (w 0x166c50186b49943 0x3296260891a9947 0x329e2cb8a1b0a59 0x17e42fa84390839) (w 0x322645c8c889953 0x220a655c381074d 0xbdc1a94883859a 0xdfc0ac819c995b)) (q (w 0xe141c08c88995f 0xbb433686569963 0x32d60f383aa9967 0x32de1aa80c506a1) (w 0x2ba265cc2850c71 0xa2c0384cbb8886 0x2a9265ec19b033a 0x145c4004aa58286))) (q (q (w 0x203a523c32d148e 0xb7c55f4cbf83a2 0x17ec2244abf8d72 0x30d43554cc180b2) (w 0xa0c14f4c358d5a 0x87c15f8a8a9987 0x331e21a8488998b 0x3326142830d0731)) (q (w 0xbe2665c0c1041d 0x333632e86550622 0x333e106820b0545 0x33461af81cf073d) (w 0x17ca523ca47116d 0xc9a451c5f91146 0xca411c822105fa 0x2b743bd859c99a7)))) (q (q (q (w 0x335622185728b3b 0x1aa266bc6c90d8e 0x2d643154cd98622 0x1ab435585c90cbe) (w 0x336e54a898496b3 0xa5a66ec4f50d4d 0x1c5414b4cdf8e36 0x338603e87d88e2b)) (q (w 0x1b9c02f4ce383ce 0x1b046174ce58da6 0x339e1468624985f 0xd4a674c2ab1849) (w 0x8b462a4bf797ee 0x1c6c3708297067e 0xc940838cca98ab 0x19644b74ceb8652))) (q (q (w 0x87c1208ab899db 0xc9408382390442 0x186c3654107864e 0x228654c88a08c37) (w 0x2e463348b91111d 0x16e02d805d0e0d 0x17609f80cd02f9 0x17e209fc5d30c69)) (q (w 0x223a383c5f50872 0x21c3e14cef89c6 0x1e43e94cf180fa 0x33d66788cf3907e) (w 0x1a544994cf7813e 0x117c3174cf99162 0x225622d889499f7 0x33f645f86951319))))) (q (q (q (q (w 0x1f3a67fc0871089 0x3406476883b038a 0x2104681c6931095 0x1a4c34a88b29a0b) (w 0x251c34b88ba9a0f 0x342e34a88b09a13 0x1294683cd071a11 0x324432a8cef0caa)) (q (w 0x20fc09c881a894b 0x4e44144cef919a 0x2502684c8db109e 0x156c2cb4d0d8d2e) (w 0x344630685f49a1f 0x344e45a8697127d 0x340251eca3d12a1 0x34560d980a513d2))) (q (q (w 0x69a252c4a50d55 0x3ec0124d1799ea 0x116c15688e69a33 0xd5268dc6290c56) (w 0x339e38385f519ce 0x347647380871075 0x347e3f282c711f1 0x260400780090e7d)) (q (w 0xb0415d80089a43 0xb0415d8d209a47 0xb0415d87a89a4b 0x3c004885c9a4f) (w 0x82c14e4d2991aa 0x8ac0078009041a 0x3d40b181b09a57 0x34be24c8b369a5b)))) (q (q (q (w 0x832694c0131a51 0x4c6954d318456 0x34ce4248aad1a57 0x2124004800f0e61) (w 0x217a69ac8490026 0x23c4004800f0026 0x8d407f832a9a6f 0x18ec21f8aaa9a73)) (q (w 0x2b241aa4aab8c6e 0xd5c13f83529a77 0x34fe26184aa9a7b 0x9b256acad50cfd) (w 0x33126a0c2a304b2 0x18442fa4cc58c2e 0x95469d4d4384b2 0x19f656a867c9a77))) (q (q (w 0x2b5622e8469126d 0x35162a4854b105d 0x351e41685070fd5 0x35264b085070ffd) (w 0x23326a5c47f0c75 0x152c40a4d4d80fa 0x182431b4d4f91a6 0x354e202844c9aa3)) (q (w 0x166a6aac2350655 0x356627a8d5788ba 0x258a6adc07d0f95 0x35766a2881f0ab6) (w 0x357e3eb807d1255 0x1ca6b0c6690d8d 0x358e04d80a30882 0xe9a397ca410e5d)))))) (q (q (q (q (q (w 0x110c3104d6586de 0x35a611882a09acf 0x98c6544d6b9a6a 0x35be13185f89adb) (w 0x2de26b8c01f0e89 0x357454e4b798cbe 0x35ce2fe884c953b 0x359e3638d670d91)) (q (w 0x35d62bd857d0955 0x9541308d6b0419 0x21426b5c29f107a 0x2104529868f1712) (w 0x11ec24083d09aef 0x35e600f82a088f7 0x35ee19483251996 0x10f4513855d0ae5))) (q (q (w 0x34426bec4cf17aa 0xba400985b304b2 0xfdc20a4d1185ea 0x1c9a6bfc6a90d56) (w 0x35fc34084cb078e 0x12341e2848e8e4f 0x123e1e58488891b 0xc54596805106a5)) (q (w 0x116c2cc4d818622 0x21446b088529b07 0x34d26c2c68d0d0e 0x16ca6c3c2d105ae) (w 0xcc0964d898c9e 0x322e1bf8c8a9b17 0x1e6a6c6c3750749 0x18f23cdc6091792)))) (q (q (q (w 0x361442982850ba6 0x18f630b884b0d0e 0x214c428866918b5 0x212441e86870d1a) (w 0x185c31e83f31096 0x1b1c6be86ca8c7b 0xc7432482089793 0xd0411f83070156)) (q (w 0x1b8459b839d02fa 0x1dfc08c873d0df2 0x152c0a18599148a 0x21140e988471062) (w 0x1a3442540ab9076 0x2ae05588428233 0x35dc337858308fe 0x2f241ac84530d82))) (q (q (w 0x2aa522c83d1092 0x29143628b970aba 0x20e4407811910a2 0xd641be838d070e) (w 0x212441e84531792 0x32e2055c61704de 0x2ae0558a458c2e 0x185c0558d851095)) (q (w 0xde436340ab8c7a 0x1a34428463d8cee 0x212c2d88cb318b7 0x16c631e8609107a) (w 0x32e64288691106d 0x212a6bbc5d50d59 0x1aa26bec8370d2a 0x13a41944d858baa))))) (q (q (q (q (w 0x364608c88509b1f 0x364e69a8d850cd2 0x315c69a45b18b62 0x289c6084d959aee) (w 0x365e424883d15d6 0x210262dcb8918b5 0x185460c8d998d26 0x212c41e884918b6)) (q (w 0x20ec5588c8098b7 0xf4430a86c70706 0x26c42648843101e 0x211462d855d17aa) (w 0x174c3528d351b2e 0x20e4424883d0baa 0x16c66ca84f50b62 0x212a558c697106d))) (q (q (w 0x1a3c4284c5b951e 0x16c46138d929b2b 0x364e20285308b63 0x1b226cbc48307a1) (w 0x306464d4d9b8716 0x271c02283429b3b 0x9442f34d9f84a2 0x36862a488428bcf)) (q (w 0x5ca6d1c2a5013d 0x8941ca4da580a6 0x281435b43938726 0xb341248d34872b) (w 0x259c27d8cda940b 0x13ec28088009b4f 0x202c27e89708a03 0x141c3fe4da98a02)))) (q (q (q (w 0xb041d54dab9282 0x194406482fc9b5b 0xf2c2454daf8622 0x330c31b448b878e) (w 0x36ac4a74db1857e 0x10144cd4da99b52 0x1fec27e89289b67 0x36de18883249b6b)) (q (w 0xe926dcc3fb013d 0xbf26ddc2bb070e 0x36f619483250182 0x36fe249876f18d5) (w 0x34d26e0c259053d 0xa7a6e1c3850702 0x111c0384dc584ca 0x68c365804b1b8f))) (q (q (w 0xb3c69a4dc9833a 0x1a1c4254dcb85aa 0x1aa426588a09b9b 0xa82450c6ad1556) (w 0x2aaa6e7c249048a 0x1ab46d44dd18baa 0x149c3534dd389ea 0xf242e083cf0b7a)) (q (w 0xd541308cca9bab 0x76c4224dd786a6 0x32224f4c9e90f86 0x1ca6ecc2d5059e) (w 0x19e41e84ddb809e 0xb341698c889bbb 0x378606c81349bbf 0x32c16f865f0631))))))))) (q (q (q (q (q (q (q (q (w 0x29040be83410d6e 0x32e1b386f50e52 0x166a649cc930f95 0x74c5084de388b6) (w 0x306c6f04de586be 0x3d407d88589bcf 0xf141e585269bd3 0x31b61db8c6c9bd7)) (q (w 0x30ba272c4e51949 0x13c6344c2f899e 0x10562de841498d3 0x32aa4f4c9e91a01) (w 0x7dc5a44d0183da 0x14062808daa9bdb 0x37a2570c3b515c1 0x4c3d44dab81fa))) (q (q (w 0x37a6238813e8f53 0x3552662c2271989 0x6d45d04d558216 0x291e1cd8a469743) (w 0x27226cec3b71b39 0xec43b149c9950e 0x2f0e2dc8bc28ec7 0x345242bc3b710ad)) (q (w 0x2a546bf4d15834a 0x37be12283289aff 0x379a6e8c21f1ba1 0x15420e4de78452) (w 0x1ea26f8c5f30bea 0xd9c5cd47a98456 0x31ee0ec8c7a9737 0x20ba326c3b70c99)))) (q (q (q (w 0x34a26f9c9730376 0x1a0c32b4d2991aa 0x1a4c46b4df59066 0x37e66bf82a09bef) (w 0xe926fdca0b0b2d 0x11743f44dfd8706 0x117440d4dff927a 0x101443f4e018f82)) (q (w 0xa841178d2a90ff 0x4400a885e9c07 0x40e0818b169c0b 0xc9a703c4350839) (w 0x16fc6f84e09861a 0x16ec706c3cd1c17 0xbf400382389c1f 0x16f42df86369c23))) (q (q (w 0x38561178a8a9c27 0xbd469b82570439 0x82a702ce0505d6 0x35fc1944e178456) (w 0x21140fe87c29c33 0x387622d845f1c37 0x28270fc1030025 0x1541344e2180d6)) (q (w 0x2732711c5f50be6 0x7845a74e2581a6 0x1e0e3c1840c9c4f 0x82a714c1e11955) (w 0x38b66758e2b846a 0xc543544e2f9c3e 0x1f6422f892c9c63 0x1aa4188832688bf))))) (q (q (q (q (w 0x38d66e183a69c67 0xc9271bc367170d 0x35fc1924e3985d6 0x189271dc2eb0cda) (w 0x333a71ec5f50e0e 0x348c71fc00f0026 0x390615d82c10456 0x348c00780130e65)) (q (w 0x1d22721c2c10576 0x2614004800f0026 0x391e2fe8c649c8b 0x3926005858b1411) (w 0x392e4b7868f1281 0x27ca726c4050bd5 0x2fc0b64e4f84aa 0x394e1fd803a9ca3))) (q (q (w 0xd4a72ac2cf10c1 0x1ec41a94e57817e 0xdbc1128a930f63 0x396e08083269cb3) (w 0x1b2a3c4c7890bd5 0x1d3c6fa4e5d8c2e 0xa0c1a84e5f85e6 0x224c1208c049cc3)) (q (w 0x260433089889cc7 0x4c1084e65930a 0x399e2dd8009001e 0x82a734c2e70f51) (w 0xaec4304e6b8026 0x2a4c14c83a49cdb 0xb041d24a9386de 0xd54029816c9cdf)))) (q (q (q (w 0xf045b54e71996e 0x16a5b5c3b9076a 0x5fc0be80cd01a2 0x33607386d680b7) (w 0x2b72739c6f902f9 0x39a255acadb156a 0x39d61ab835506f6 0x39de16682d31cd1)) (q (w 0xc9a73cc2f306a1 0x39ee1798c05003e 0x8cc73ece69064d 0x9541514e7f803e) (w 0x3a0e11a82a09d03 0xd42742c67d0d8d 0x312c33f4e8786b2 0x1cc233fcd671d0a))) (q (q (w 0x1aaa625c00b0022 0x3a2e33a8e898992 0x1ab2746c5f90c41 0x1142747c3f307e2) (w 0x148c08643dd87ba 0xb9c3404e918a1e 0x2fc1934e9385e6 0x3a5e2fd862a9d2b)) (q (w 0x3a6671e82890be9 0xc9a74dc22f0541 0xd1c1d24e9d820a 0x494274810c9d3f) (w 0x92412086ad0652 0xd4c1d283a71cd2 0x1ab42748d989d43 0x34d4193884b048a)))))) (q (q (q (q (q (w 0x214a6ccc37106de 0x36664258d990d0e 0x2de62978b790d6d 0x3a8e2cb8a03170d) (w 0x1ab26cccd990649 0xbcc6c84ea598c6 0xeaa6c8cd7d1b32 0xde41a94d9983f6)) (q (w 0x3c00987ee9d4f 0x1fbe40180091006 0x1d3258dcb1b0d91 0x25e4009800f0012) (w 0x3aa6117832892f3 0x832755c255196d 0x37d2756c0130012 0x16244954df59cce))) (q (q (w 0x244324eaf8b06 0x3ac64988013001e 0x18dc31d86150911 0x1aa435f86369d67) (w 0x1b1c31986a89d6b 0x1cfc34687329d6f 0x3aee17483249d73 0xe9275ec139103d)) (q (w 0xc946ec4eb79d6e 0xb3c115820b0d22 0x4c00780091a42 0x170433486770f52) (w 0xe941678b751d6e 0x302e2e48c0a9bb3 0x1ea453686911a41 0x1a6c66d80131cce)))) (q (q (q (w 0x3ade6ec8383070e 0x82c75b83251911 0x3c3d480130012 0xe1c115869b19b6) (w 0x33d275bcdd90706 0x1afc58f4ebf83ca 0x3adc6ec85d50d52 0x3ade33486a89bb3)) (q (w 0x254a760cd4d0f99 0x1f32761c92d080a 0x53475e4ec580fa 0x3b1e2028b249d7b) (w 0xa82764c6951911 0x1a544c74ecb8476 0x251a767c6911d9b 0x1a544024ed18d2a))) (q (q (w 0x3b5634a89589da7 0x22ea766cecd1181 0x3b3476bc68d0d22 0x1cfc34287489d9b) (w 0x4c00488708e93 0x7343df4ed9801e 0x1a444614edb83a2 0x1a2c4604edd9346)) (q (w 0x25c276ecedd0d0a 0x203a76fc96f0d0a 0x24e2770c143029a 0x2052771c8b10d22) (w 0x7043ec4ee58276 0x3c00b4ee7837a 0x3b664b38ed89dd3 0x3c00980090e65))))) (q (q (q (q (w 0xe9a776c9771dd7 0x4c6904eef8706 0x3bce03c88389de3 0x11dc31d4ef58f9a) (w 0x4400a81729def 0x3bee0f383a89df3 0x24b277ec2631599 0x33844964eff810e)) (q (w 0x3c0e67f892c9e03 0xe72782c2ad073d 0xca2783c32d037e 0x3a6414f4f099cfe) (w 0xd0402482529e17 0x111c3124049867e 0xa6414b81a684a7 0x3c36116824f054a))) (q (q (w 0xc546c08e570415 0xc441928327003e 0x1a3c336896e9e1f 0x3c0a788c9411492) (w 0x226c78885890b16 0x3c4e2c48efe9e23 0x6740cc806d0ae1 0x161c2c28f029e2b)) (q (w 0x163403e892c9e2f 0x174438f87a69e33 0x305238fc30305ca 0x3c6e35b85970cbe) (w 0x3c762e085bd0d4d 0x26b656c89ad11ed 0xb6a56cc00d05f1 0xb6e050809d048e)))) (q (q (q (w 0x3c7e40281bf1095 0x2722790c2c70751 0x3c8e1dc83b70786 0xea2792c2f30cb1) (w 0x28742984f27859a 0xa3c14480a0943b 0x1f5403c88409e53 0x2f5a796c8971e57)) (q (w 0x2ec43d34f2f866e 0xaf416188689e63 0x155c2a9874a9e67 0xc2479885d09e6b) (w 0x29042cc86b50aa6 0x18a43cf87991416 0x106620c85f88f33 0xca23cfc2eb10d1))) (q (q (w 0xfa42cd4f3181fe 0x2102232c4650c52 0x3cde4948629810e 0x102279cc22f10d1) (w 0x15242ab855308b6 0x282c56d8add08ca 0x1ce439d8a411536 0x10262fe839f0e6e)) (q (w 0x181a232c1591411 0x15242cc44318862 0x3cee2ad881c8c0f 0x3cf649f814d1081) (w 0x229c3dc86a31bf5 0x1a7450646a38d6e 0x22ca34fc6a30d3e 0x182c31c46a39da2))))))) (q (q (q (q (q (q (w 0x37ee29186aa941b 0x207279fc07b1251 0x2bb41cf4f418272 0xafc4344aed8d72) (w 0x103c2fb4f43858a 0x182c20885f69e8b 0x1b5438980489e8f 0x1c4e03d87d48093)) (q (w 0x6c27a4c03307a1 0x12aa07ac0f502a6 0x2c2a0a9c65d1066 0xf9c5e14b0b849e) (w 0x29bc5bc4f4b896a 0xe144344b799482 0x3d3e0f683aa9e9b 0x3d4637e872918e9))) (q (q (w 0x21a27a9c6e118e9 0x3d3c68082c10576 0x3d361c08f4c9e9f 0x31fa303c4690c0d) (w 0xf9c3a04f558066 0x12fc05380190e83 0x166435b842f0082 0x5fc0be81a90b2e)) (q (w 0x1bdc36f8a0b0f66 0x156c1a0872d138e 0x2f9a00cc3670272 0x152450a4be7858e) (w 0xc345354f57829a 0xe2c1c688689eb3 0x3d764e38c749eb7 0x4bc095801d1565)))) (q (q (q (w 0xfdc2ee4ab38626 0x15727b0c6ab1ebf 0x14d432c4f6397be 0x3d9e2a58c6a9ecb) (w 0x18542ea8c1b0d59 0x3dae09c83409ed3 0x352a57ecafd0efd 0x152c6f24d4b8ba6)) (q (w 0x3db633486c89bcb 0xeaa5b1cb630c71 0x3cfc4204f6f83ca 0x21a279fc5810afe) (w 0x21c4944f71870e 0x2a6422183d09ee7 0x1e43ea4f758c72 0x179c5fa86b49eef))) (q (q (w 0x3de62a486b697eb 0x3dc27bdc6751575 0x206443d4f718706 0xbe27bec3c70796) (w 0x182431c4f7f8192 0x3dd62648f749f03 0x3e0e2c0857f1e6d 0x20727c2c07d0fa9)) (q (w 0xd641af8f6d0ad6 0x3e267c289289f0f 0x3e2e2a4814d16f1 0x3e360d4808518f9) (w 0x253a7c7c587127d 0x3e3a7c8c94d0d0a 0x21cc7c54f8f8a92 0x1cdc4e38f8b829a))))) (q (q (q (q (w 0x10a47a54f938e6a 0x166435b86b906d2 0x1eec3de852f0b2e 0xa947a987710efe) (w 0x15240a68f93184a 0xd844818585127e 0x26cc34d88cf12a2 0x10a64a081c70c7e)) (q (w 0x33727a5c4050f79 0x2d042cd865f0b92 0x290454d8a0b0d6a 0x116c39b87390e76) (w 0x1f54165863899bb 0x252c229845d0bf6 0x29046c185990d72 0x3e5639d8a0b0e6e))) (q (q (w 0x21a43ea8d591891 0x2f0a6acc2c50596 0x175435a886905fe 0x115c31c863b0bf6) (w 0x3e5e34d890308a6 0x312435685d510d1 0x3e5c2cd84f51f33 0x290431f89f51ab2)) (q (w 0x155c39d8a0b0e6e 0x303a7cdcf950aa6 0x35ea607c5cd0b8a 0x371414f82591486) (w 0xef434c4f9d920a 0xa9431783e9181e 0x116c2cd84f51f3a 0x240c2f08f9b1296)))) (q (q (q (w 0x18fc34d831b1286 0x2a6c39a87570a56 0x155c39d8a0b0e72 0x35621decf950aa6) (w 0x7ac3fe43e9857e 0x3e3463e819f01ce 0x3cd43ea806b051a 0x115c22e8f970c72)) (q (w 0x219c4a1890308a6 0x20742a985570a86 0x1c4a34cc1370ab6 0xf442fd863908fa) (w 0x197c33585d30d6a 0x166c27a86ab0d5a 0x25141f48c750d32 0x271c4db863f120a))) (q (q (w 0x282c39b8a410e6a 0xfa64678f950e76 0xfa44a585fd19b9 0xe741dec3bd1292) (w 0x26cc467895106c2 0x24a44a081c70d46 0xef435143e98852 0x21a4251876a877b)) (q (w 0x182c2ea85d307a2 0x251431c863b0c1a 0x9642fb4699920a 0x18c41e888690822) (w 0x1aac356866b0baa 0x3a3c48289451892 0x9dc10480488823 0x30941b086b906d2)))))) (q (q (q (q (q (w 0x303e3a983da8093 0x18143c9878f07ae 0x303c3d1460584ee 0xc245e185d107ae) (w 0x155c2a986050d6a 0x1d5c52081450092 0x1dd43bb86e11ea6 0x104427a859b0efe)) (q (w 0x240c2f0869908a6 0x1a6c18d88671286 0x14ac35182930c7e 0xfa43138947047e) (w 0x24a41de8c25054a 0x71c4a883610852 0x1264d988cf1282 0x1aac521866b0f39))) (q (q (w 0x195c30c879e8613 0xc2464886a507a2 0x18e431d82a10ba6 0xc263518905128a) (w 0xf443358c910d55 0x3a3c03d87d508fa 0x1246e8874f0612 0x30941528905128a)) (q (w 0x26cc2148929077a 0x25040e3895106c2 0x96479c4049919e 0x24146e2829f1af6) (w 0x104660586b48613 0xef461282a50611 0x25441b084291252 0x38ec4678941038e)))) (q (q (q (w 0x154e35189b30092 0x1aa427a865f1945 0x17f43cc85c90d5a 0x252c22d85531292) (w 0xfa41de8c250092 0x250c21489290b1e 0x233c4a8836110ce 0x71c31f89b30d36)) (q (w 0x17da024c9411082 0x17a21dec27d0512 0x9442fe8d9f0812 0xab41cf87351546) (w 0x2afc5ab43e986c2 0x3bdc31c85d50bf6 0xab43ea894b08ee 0x3e4c6128ce9054a))) (q (q (w 0x161449f8549029a 0x26cc467895106c2 0x250442081c70d46 0x305a204c049112e) (w 0x10a631c863b0c32 0x10a42a9c47d1b2d 0x225c2048f728aaf 0x38b2024c8410092)) (q (w 0xa945d184099b8a 0x16344948f95184a 0x15244678361120a 0x1a8c0248587127e) (w 0x2d8a302c9511282 0x13d462446198bf6 0xafc162849710d2 0x196a34cc8cf054a))))) (q (q (q (q (w 0x19b45f0832109ca 0xa7c12b88691486 0x38b434c82a11ba2 0x2414302874f1746) (w 0x1a8c0248587127e 0x18164d989511282 0x1e4c34cc251067d 0x12ec5e182170606)) (q (w 0x290435c86b7085a 0x1cd439b83e7138e 0xd841cf8a0f092e 0x186435c42178a92) (w 0x1cdc39d8a411416 0x1e661758b568c33 0x18ec30685d510d2 0xda45e7479d8c72))) (q (q (w 0x1ddc2598a410d6e 0x11f4241859907a2 0xb7c569479f88a6 0x1ae45ab82510f76) (w 0x1e742fd85d51292 0x18643cf86390c76 0xaac15482a70faa 0x181444b8217054a)) (q (w 0x240c2c3893f0a92 0x241443389451286 0x233c4a883611282 0x12431f89b30d36) (w 0x21a2153c6270d46 0x2f02154c2d705a2 0x2c61a1833f0162 0x4ac16884cd0aad)))) (q (q (q (w 0x199c01588690266 0x6c417581551412 0x1f5407e8ba3064e 0x7640ed881d0ffa) (w 0x251415381b303a6 0x1244d98941120a 0x163449442a78d46 0x21a230ccf950c0b)) (q (w 0x38b4117829f04ae 0xa9471d8ba30542 0xd844828619184a 0x24fc2a482a7119e) (w 0x1a8c4d980490b0e 0x181230cc9511282 0x225c1568a0f08b6 0x233c2c3893f0c32))) (q (q (w 0x252c02489511282 0x5547164605854e 0x1ecc3b48d7e8c33 0xb7c09b8341138e) (w 0x3e3c19383290362 0x6cc0ec87fd01fa 0x250402482a70c0a 0x26cc467895106c2)) (q (w 0x1a344a340498d46 0x12602482a7929a 0x23a2302c0e31381 0x18640d840498092) (w 0x1c9a30cc0fd01ea 0xd023b4cd7f0622 0xd023cec9c71882 0x26dc4e389c1176e)))))))) (q (q (q (q (q (q (q (w 0x1e7e0a6839f0e6a 0x253a3d1ce150539 0x130c48d4abf93c2 0x19c432c83270a6a) (w 0x3a6c434491b85d6 0x2f065ef8bc8976f 0x2f5427a8bfb1039 0x1e6c2e986ab0a86)) (q (w 0xa947a18c270cee 0x1e6e4678905128a 0x24fc2d98be916d9 0x285427a854b14ae) (w 0x4e419380e3165e 0x3d6c504881d1a22 0x17546bd8bc9046a 0x35446e28bdf08a6))) (q (q (w 0x2514304879b1f02 0x2f8635188cf120a 0x251c3a78b85151d 0x2fa6351894b1e86) (w 0xbd454c88570955 0x195c52b86551922 0x2a3c42bc9450cd2 0x2fa435189470e9e)) (q (w 0x2f864a58be117d3 0x37146e085d51c5d 0x2514304879b0c6e 0x2fa43518941120a) (w 0x252c55f8be11082 0x1e6e02488e91282 0x227a5f0c0f71411 0x227e52b8eb707ee)))) (q (q (q (w 0x2fa64a38627151e 0x3adc7b683f717a9 0x19a46fc4bfb94ae 0x309c33b8f609817) (w 0x2fa460582a6981f 0x225c3cd89b30c4e 0xbac5f2479b8092 0x145427a8a5697cb)) (q (w 0x35845c483590a86 0x2fa64a38a8f0c12 0x11f460988a907a1 0xaac7c08bdf0faa) (w 0x25143048be9054a 0x2d4c5364be9920a 0xe7c39a8a8f138e 0x24144a28bfa96a7))) (q (q (w 0xd641af881d151e 0x3106467825116a6 0xa9454788570d45 0x2fa44a4874f1882) (w 0x2e2242bc941128e 0x145431585430bf6 0x295c75b84f50b92 0x1a34620c94d17d3)) (q (w 0x1ce454d894b128e 0xab44a08359073e 0x23a44d988571296 0x310263ac0490f36) (w 0xe7c39c868d1536 0x20745fd8a8e9883 0x24144a28c4106be 0xab44a38941119e))))) (q (q (q (q (w 0x26cc63a88571296 0x1e6e3cd88e90092 0xc409581870361 0xa9a0c3c0fd1eb6) (w 0x1f540c389b317f6 0x76c420881d0ffa 0x6cc0e381d303b2 0x1a8c48289450f36)) (q (w 0x12602488e91282 0x3cf20c3c30d0649 0x1e7a3cdc5810af6 0x215e35188cf06c2) (w 0x3e6457585a31419 0x251442b82a513ea 0x26cc4748951120a 0x15ec49f85811082))) (q (q (w 0x38ec1844a0d8092 0x283442b86a3054a 0x16042bd8841127e 0x26cc47489510092) (w 0x3e0c0244309854e 0x2de2184c309112e 0xa943cf48578aa2 0x1a8c1b087351eba)) (q (w 0x2822506c8cf029a 0x124c32e82f5146e 0x8d411788690a66 0x3d4c1508b850ee2) (w 0x283461282a50e9e 0xa9c46783610d46 0x225e0438896941b 0x24fc4948405141a)))) (q (q (q (w 0x15ec2bf879b1082 0x233c4a880490b02 0xc244a489b311d2 0x1e6e3a78b908613) (w 0x2e4c3cd85d31871 0x24144a28669172e 0x1242bd8309054e 0x227c605479b9366)) (q (w 0x26cc184879b054e 0x1ab433a8c168f37 0x251430a8aeb0d56 0x19dc5db4a0d920a) (w 0x2bac3cf86ab054a 0x24144a286110c1e 0x210418488e90d46 0x1242bd893f0b02))) (q (q (w 0x2e463cd89b3119e 0x24144a28f7d111d 0x251c3a78a8f0cd2 0xc243cd8a0d1722) (w 0x1e6e4d980490af6 0xa9a506c22f1b79 0x23a4467879b1f0e 0x225c4d980490612)) (q (w 0x16042bf88411252 0x15fc02443098092 0x29412585de8f37 0x1b444b82cb0c76) (w 0x25142918b270a42 0x1e6c49481b3120a 0x6fc3fe81b9103a 0x21040e187d5090a)))))) (q (q (q (q (q (w 0x12418488e90b02 0xaa46a589b28a43 0x15a41e880331bc2 0x121429085ad0aca) (w 0x6fc40e87d50ffa 0x160442081b90386 0x6cc0248905128a 0x68a154c8e90612)) (q (w 0xb6c04e82850252 0x19e420a8dbc8253 0x1ab4240847b0cd6 0x26cc29185ad1bf6) (w 0x6cc3518905128a 0x1ff40e187d50552 0x1242c08841037e 0x68a154c8e90612))) (q (q (w 0x65404e44819592 0xf4401985a1026a 0x24144a285690aca 0xaa42cf81c30faa) (w 0x6e440e81bf0ffa 0x23a402485811082 0x2102024c3090366 0x2acc19142a98b02)) (q (w 0x18da184c30d0442 0x9ec67243239142 0x39407384330086 0x2cc40bf83430d72) (w 0x1c1437c86e11482 0x4e41b3877f0eee 0xeac1698f4c8087 0x2d5a219c049074e)))) (q (q (q (w 0xb4c7b844858592 0x148602483a70756 0x15964158661105d 0x1986344868f1345) (w 0x2286193879b85e6 0x2ace4d3854912c1 0x6825c8c01d0261 0x1e40d34b939b8e)) (q (w 0x2ede1308bfe972f 0xcaa5ffc6890fcd 0x4c004800f0416 0x682195ce690456) (w 0x305e1bd8e750502 0x166427d845d1275 0xaf45564c398b2e 0xd5c13f83989883))) (q (q (w 0x10bc4e64c7586a6 0x1b4c37881509947 0x3376043893c82a3 0x38c193834d053d) (w 0xd52672c1370352 0x352e1468d118506 0x26426acc4d71365 0x1e452f49918d1a)) (q (w 0xdec76c8667152e 0x35ee1ab835306ee 0x16146cbc07b1259 0x198c02080d49b3f) (w 0x229c0bf817d0cca 0x2c7439b86f506d6 0x1bf45208f1a8083 0x1f5a06ac9b70eea))))) (q (q (q (q (w 0x198e03c8cf50b0a 0x2da2332c5d50c75 0x2da659b859709ba 0x2da426c84db1759) (w 0x22ea6e3c549175b 0x24f245dc6970d26 0xafc7344df980f6 0xca4672822f0ed2)) (q (w 0x6a403c80e3034e 0x33961798137152a 0x3856349868f131d 0x2c5470a4e2f85e6) (w 0xc9407f8c6d0422 0x2a5c0ae8e2f064e 0x91460b8e689e37 0x1aa409281270652))) (q (q (w 0x22093ca950d56 0x68279ac667182e 0x3cf61aa8f39809a 0x1cdc3318a411ef1) (w 0xa740d38ad7073e 0x39a412282490baa 0x3cf41ac837b068e 0x36c3568f35041e)) (q (w 0x197c7498c610786 0x6cc17982e7024e 0x2a5c54a81eb03ba 0x9140078d3095af) (w 0xdec09280ff0d5a 0xd4c193832506ee 0x2a5478d8ad706ae 0x2b5e45d8d59152e)))) (q (q (q (w 0x1cc4698ce7b1c29 0x365278dca9702ba 0x3d4e0ee8f4385e6 0x34d47adc2450d59) (w 0xc941bb837b024a 0x3c6c7a98353064e 0x356445d81dd15ae 0x5746988a2295af)) (q (w 0xa745cb4d31952e 0xd1c73482450492 0x3cd45118f3d06f6 0x3a4c63080db0d5a) (w 0x2a5417982e7024e 0x21540f587e9152e 0x3d6c4454f1b83ba 0xc941bb837b024a))) (q (q (w 0x34c478d8353064e 0x2b5e6ac88bb15ae 0x1aac098866b1505 0x184e30985f69a63) (w 0x230278dc2bd053d 0x69a79ac6970d1e 0x17541914f3d810e 0x3d6e0638c9a9ea7)) (q (w 0x9bc183823f1945 0x5f41cf839d02fe 0x2682183c3590732 0xa7c2ab81a7055a) (w 0xd641cc839f050a 0x2140a84ca386a2 0x161c40f41518102 0x306c3554f5d901e))))))) (q (q (q (q (q (q (w 0x35142ad8f5c9ec3 0x3df6347882a9ebb 0x3e1e1ac836b1cf2 0x1a3c26d8b6912bd) (w 0x6a4071832705e6 0x5b40288f8701aa 0x2da609b8585153a 0x206c3a389d71e79)) (q (w 0x38bc1934f87952e 0x4dc06a81a901c6 0x5a47c3836b0ab6 0x2a5c26b8b690b1e) (w 0x6cc0d58d0316d3 0xc9c0928c489f0f 0x1aaa7c6c2f318ea 0xd4c1938315024a))) (q (q (w 0x3aa47344f8f98ea 0x3e3470a4f959a76 0x1a3c4d24f879f0e 0x288a7ccc2f31f2f) (w 0xc9c1a880ff00a2 0xb442ab4f9b952e 0x12cc27c83069f3b 0x328c54e85990b2e)) (q (w 0x5a437a87350eea 0x1bf44db8b2d0022 0xd2c0d486ab1446 0x3e6c071812501fe) (w 0x2a5c54a81b3064e 0x20bc4448987124a 0x6ac42a8203026e 0xc1e7c38f991f0e)))) (q (q (q (w 0x3e1c1838f8d1f2d 0xc1e6ac8ad71176 0x28c21a5c25d0c25 0x305c69b44b3860e) (w 0x217c122815d1b02 0x47c07f86ad0d56 0x23c41938325024a 0xbcc5344889952e)) (q (w 0x80c26b8889124b 0x222618384b31ab2 0x239c7c78f9515c9 0x16340ee81ab035a) (w 0x23c46ac87cf1112 0x2492444c4b3060e 0x3a1c06a492589ae 0x4dc42f81a900a2))) (q (q (w 0xc9c7c780e301fe 0x20ec54b81b3124a 0x7ac40b855b03c6 0xc1c259888911fa) (w 0x1a5c45b43079ab2 0x2112444c3070967 0x3fc43849259b2e 0x2a5c6bd832702ba)) (q (w 0x318457882a0930f 0x57473a8127045e 0x69c4eb887114be 0x261c17982e700f2) (w 0xc1c4b381dd108a 0x49e4448d59152e 0x3e344c3c68f12dd 0x356409382030356))))) (q (q (q (q (w 0x49e18387d91112 0x1ada4c3c2f3130d 0x197c0b48a41153a 0x6a435588710dfa) (w 0x38c09280ff026e 0x6cc4c383271f1e 0xdac0f18845152e 0x25cc47681eb1042)) (q (w 0x22246ac8307024e 0x13645378bc6824f 0x222634b8b08860f 0x1f9a4c3c4991345) (w 0x28c661c859709f6 0x297e4168e0116fd 0x156c4d38dff16fd 0x206a518ca3114be))) (q (q (w 0x1fa252fc7c100f6 0xb547a94a699bf2 0x2b965618dd095af 0x2b543e9845b0fc5) (w 0x199616a866495ab 0x39a252fc55b14bd 0x1ab4584ce550baa 0xbcc347895e96ff)) (q (w 0x30e6347899c982f 0x30e2651c68f0fc9 0x165c30384f516fe 0xe926bdc2f3152a) (w 0x1adc23483591776 0x1724584865f1872 0xbcc54a86ad0d56 0x1ddc52087791536)))) (q (q (q (w 0x9f457c4bbb9af6 0x9147348af990c2 0x49463083290d52 0x1dfc3828ce51776) (w 0xb9c60b8ca31af6 0x2a540fb81b305e6 0x305e6c0800e9777 0x82c1a9836f0455)) (q (w 0x1aac1228c1702da 0x296409280ff0d5a 0x7940f68327064a 0x3e5a61cca95152e) (w 0x2a7461c82f31776 0x2dfa5ddc8bb03da 0x16642cb8ad509ea 0x1aa40928dee96ff))) (q (q (w 0xd6435b865f0d56 0x2be473486671d42 0x30e654a8a9703ca 0x5c67a8d23034d) (w 0xd246728169074a 0x1ddc3828a411872 0x7dc0d98b7f0efe 0x161454a8a9703ca)) (q (w 0x7dc0f68a5f05ce 0x16140fb8a690b0a 0x8ac54981a694bf 0x305c432820b010e) (w 0x3fc35686ab048a 0xc9c1928a59024a 0x2a5c5dd858514be 0x1f9252fc8bb152a)))))) (q (q (q (q (q (w 0x297c0934a6980f6 0x2a347208d2a94bf 0x1e40d38e6d16ff 0x13ec09d8d2e9777) (w 0x1f9c3e087d70fca 0x6a418386fc9873 0x13ec41689610276 0x82c5a18e5e860f)) (q (w 0x30e2630c3251e46 0x1adc6308e651776 0x4dc1a9835906de 0x1ddc3828a410352) (w 0x38c18385970efe 0xc1e3cd8a9d064e 0x2a3454982611c2d 0x33d409b81a706ae))) (q (q (w 0x28c43bf87050352 0xc9c0718a59064a 0x2a4e09d8b109463 0x20bc4d3896309f6) (w 0x28c42c28a9d060e 0x1e6c19380e301fe 0x7dc0f681b314be 0x49c45d8a9703ca)) (q (w 0xd4407f8c70860f 0x20f47a1832706a6 0x2a5c0f283071b22 0x12cc183c1271176) (w 0x2c464b38bba94bf 0x2c425ddc84505ce 0x3fc4388a5d06de 0x297c5dd8a97064e)))) (q (q (q (w 0x79418387d9108a 0x24ea093c12703ee 0x161c2ba4307810e 0x60c1a94a5f83ba) (w 0x133c7494b118326 0x30e671788ba9777 0x3562638c0790fcd 0x2c442ba85391f1e)) (q (w 0x339645d81271872 0x149458484150651 0x1aac3548a95024a 0x22ec0938bbb0f36) (w 0x30bc3554b0999ca 0x3fc6c88a311486 0xc9c1928353024a 0x14e454b8af91612))) (q (q (w 0x7dc45d85750b0a 0x297c0d98ce503da 0x367c3ec4a31824e 0x33940f681f70aea) (w 0x49c52f8a31108a 0x152422e892a824f 0x149a518c5970b36 0x1aa42648a5f87ee)) (q (w 0xb5c31d4b098d56 0x339623b8bbb8baa 0x1fb2697ce8f1b71 0x35ee3fd8d59810e) (w 0x1a5c63bcc77106d 0x2adc59d87f29b03 0x2adc19887f69677 0x2ade57387ce8663))))) (q (q (q (q (w 0x24f4573c08710a9 0x36e61618e9a9b3f 0x2612690c68f1a41 0x3c7564df98d0a) (w 0x1e43f24e178456 0x2a0c06081309c5f 0x1aac52b867505f6 0x1f3a732cc570062)) (q (w 0x19a44474e8780f2 0x315c73287a89d43 0x3db466a8d609ccb 0x399678e8e649d5b) (w 0x1d3c60d860f1e89 0x1624334888f0772 0x3d1654a851d0b0a 0x5b27a9c0310261))) (q (q (w 0x8aa7c3c013001e 0x8343568283048a 0x29740928c290d96 0xc945ce8b1106a2) (w 0x49c1bf8c39064e 0x18e261cc8bb152e 0x4ec5d64f8d8c2e 0x257c7cbc54b1f2b)) (q (w 0x6cc347896f1056 0x22ec1798c390b0a 0x22ec2c682f31b2a 0x29741be800e9f33) (w 0x2fdc12e822a9f37 0x3e6c0b6820b06ae 0x49462b86ad048a 0x3e641938325173a)))) (q (q (q (w 0x22ec54a8a971872 0x2fde093858d0b0a 0x22cc61cc2f3054d 0x1a8a7ccc5891da2) (w 0x1b743154f9f8b12 0x3e665fb8f988dbb 0x3e3a768c5891da1 0x3541bd81a9026e)) (q (w 0x3c3c122835910d2 0x282435586ad14ba 0xc945ce80e3024a 0x3b444598a97064e) (w 0x24140d989510a92 0x16344208585127e 0x3e642c48bf71282 0x1ab41228f9a9167))) (q (q (w 0x2e740928a0918ae 0x3e7c54b8327064a 0x2fdc4a28f991166 0xb5c3d448b38b12) (w 0x22cc4f14bf785a2 0x39823cdc8b30f36 0x1a244b04e6186fa 0x3c3e45985851da3)) (q (w 0x9ac2f781530cc1 0x297436581590506 0x2c441bf835306a2 0x214c7cb882c84d7) (w 0x2a4a7c7c58d0366 0x1a247c74a938a96 0x16243cd8f0f04d6 0x9ae09388b30b0a)))))))))) (q (q (q (q (q (w 0x29223cdc2ad12d9 0x9ae459858904d6 0x2792787c36b0d3d 0x3caa7c7c5891166) (w 0x16242c681a704d6 0xe7c02c8da29f2f 0x1bd439a835902fe 0x1bf44db845314ba)) (q (w 0x3dc0d48a151412 0x6cc071812301fe 0x7ac40e813b0a96 0x16344208585127e) (w 0x253417983270b12 0x253c7c78f970d0a 0x22cc135894111d2 0xd647b640598b12))) (q (q (w 0x240439e855d073e 0x149431588950f42 0x1aa452b85c909ea 0x9ae33485fb0b7e) (w 0xa0c58d853906a9 0xab4135462b86fa 0x8941418c2a84d7 0x4400a8eb89167)) (q (w 0x2402615c00b1637 0x1ec41a84da3810e 0x1b2c29c83528f63 0x19a47b28b889f1f) (w 0x175416b86369ecb 0x3bc64c08ef09f2f 0x24da7ccc0871d61 0x17d27cdceb11f2e)))) (q (q (q (w 0x34427cfce671c2e 0x1f43eb4d1186fa 0x337e66f877e9f43 0x9f433a8bc10851) (w 0xdf46888355106a 0x2f061be8e5c8853 0x2f027b4cf691f2d 0x15727d1c4290a72)) (q (w 0x30a66148c570a4a 0x18ea7d2c087109d 0x17c420f4fa78bae 0x1b2c256854100aa) (w 0xdfc0b086c91eda 0x24e220fcc8b0ac2 0x6cc13585f18d1e 0x182473487b09917))) (q (q (w 0x322c49b8f691f46 0x322e0d38a951202 0x15025bec2ad16f9 0x9ac42844ad895a) (w 0x3e8e3478087109e 0x199c7b480111d71 0x1ec417982e70f52 0x322c7d186090c2e)) (q (w 0x69c54b8a950366 0xca4122832a9917 0x1afc35586a9024a 0x2a54645837d06f2) (w 0x3fc12d8cca9917 0xcc2ec81311cd2 0x2a5460d83d10d5a 0x3ae46d18c4a9d73))))) (q (w 0x157c267835501c2 0x1b2c3638f8f0a72 0x18f426b8a97083e 0x2a6c5f485f08a73) (w 0x3e6c156839f0e72 0x55f8c7a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,20771215915279992755492794126762762269),(26,7822338328240803946633),(32,11419330861967068627532214575833497371180986941446),(33,480499473145944359174848778923432426545168),(36,117660630597718),(44,67707483715259694008508569),(45,25942769225118331704186684376394212782683042488326),(46,703177750965524787600633831443),(85,1139543208487010334),(88,52174511276858908223245567086349860904),(91,127242468005662085500534803),(101,8458230324886023307713366859161626),(102,1012654900665982928595003260938),(106,86749614598901636551639072),(121,10551929453568162258970),(122,720663362091032723),(129,100617461948563),(131,623980117333641116426813300892),(140,10604142622),(147,9298167922281287983191),(148,2676388908366093805118013035627863690594885772),(159,1121528814205796553),(168,1825612478804273427332050008104978),(169,8966135553199758000274),(181,6973675491067398676618),(183,981886983952629915),(184,64080595611984007657504902),(195,103916131229862),(211,1425454),(260,282280554095039643588122443794),(261,873790146729820294),(262,873792345753075846),(263,873796743799586950),(264,124804368777350),(267,11419319741546961422224856298497859665496098856992),(268,14905419600110310195234),(269,873791246241448070),(270,873793445264703622),(277,107214464712872),(283,100067236446375),(284,95668787273862),(285,100066833784966),(297,1135039063398908045),(308,837765199746654346),(309,2821383229231684927436765499861995178221232160),(310,1053944579131490442),(314,6715331001493094449206),(339,16242098262),(340,123709420126238),(365,594274090083935937877033230476),(370,11289920813158069854226),(380,837769598330101906),(381,1089971177462849682),(382,1089973376486105234),(387,1117005965338992671),(388,57128497300361709953925264),(389,517249969341432039186687935647780430217282),(401,623997044324478273214184030380),(405,68915671624575129729958038),(408,1116998270905163831),(414,1094478076094898330),(421,1058458625931436205),(436,114859759342597481028821024),(457,1135012671898730652),(458,37783211944482009084559392),(470,12027736550504451858438),(471,2332724719933924086383570313297926),(478,129206173704365),(489,8966176081197418266670),(493,827043686533867342118183862342),(494,936862535504175239),(496,117661570236615),(497,113263121064070),(498,7674777890850136932486),(500,20771479611373918284407259527203119136),(501,125732122559049518329413640),(502,132506990485703),(512,14942159955973048975366),(515,26296350451642499535708185),(516,71031550063315563897413778),(517,12175328513094859710474),(518,13282196222757367775272),(520,14020646961053199835196),(522,131957033336999),(524,1058470171944239243),(525,1053962173398221003),(526,981897982156300426),(527,626472923591311217632371515538),(528,1053962173263995018),(529,1053962173398212746),(531,1630361895557636173),(532,626472924403031000673305338010),(533,1504253408134668358),(536,2515288693821595332952751874785324),(537,7896044221049846505558),(559,8265069165717538734161),(562,64684431138816591129526358),(573,8412728724089973784721),(575,8892357587952331268290),(576,66497377218441109954527372),(578,8892199938873347154088),(581,1080981022584717456),(582,1080987069898670224),(583,8265100726655300206736),(584,1080987070167130256),(587,309514329630174497402702397472),(591,12470512451469814947858),(594,1121530463943147702),(597,981902380739747986),(598,606663767379476818177538867346),(599,1089990970819895442),(600,1089990970954113170),(601,123157516910679),(626,119861331779735),(640,1008923974476701785),(645,8412692696941886718105),(648,123709622239385),(650,29319845722916825407553568),(656,9335016373882610393174),(668,23112771404335065625069309526747238387432238538799),(681,8892357580805304238225),(683,616566985757421325704538464401),(686,9335079443522806939842),(687,189339823344295159760246782287221831647803482107666464),(690,9298248970029465772060),(698,1135030266232520860),(699,12987016787981636993041),(718,2535581007247682056356713288040480),(728,9335174030106943537182),(729,1982691),(737,8892393620597372199057),(744,13724918087124272185396),(749,136355549880488),(750,131957033337000),(751,136355079848104),(755,13355929156955920621615),(760,133054732099662),(770,10552217703737335218207),(771,106390084321065885076029457),(777,1058458625931321514),(780,58639654547858399060795545),(781,1139531665762648237),(782,1135039063399416012),(783,1135039063399415980),(784,1080994218401956012),(785,76171219020335037466517712),(786,1135039063399170220),(788,963857187447889967),(789,9335151509912937783469),(798,1139547610761617589),(806,5132051339918259620950751416254652),(816,16644980823),(817,711647912001921055),(818,1121528812326625449),(819,100616656593031),(830,9150688575525389566132),(831,626472622208523650349258932396),(832,1135041812513849524),(833,1135043461982617780),(844,11585037196439035723823),(847,37783396411922745173442592),(849,14362787926),(855,1121520015226888345),(861,8458074324795364698291946002014234),(871,14351864145614343323654),(872,106389936675052951844421657),(873,14647012050793696149510),(874,14647165183078376472610),(875,15089733908562725388294),(876,14794739135668052885538),(877,15089887040847405711394),(878,1445717610041507888),(879,3514655),(880,3547451),(881,309519165923766794971811274812),(882,3318025),(884,14499591248083033849922),(885,309517654212968340240143351840),(886,37782510927659966457446429),(887,3547417),(890,3416349),(891,3514653),(892,3547421),(893,3023135),(897,136905573982361),(898,3547423),(899,129207784546474),(900,2434136757675242939008448914014232),(901,124523196739434889154707464),(902,3187015),(903,3219763),(904,102816082608267),(905,963849490866495519),(906,1445681871819456550),(908,3481903),(909,3547439),(910,14942313105852063088706),(911,36272091640008663909163026),(913,3350845),(915,76171514204273411884482727),(916,3416379),(919,1878131345130750012),(920,711649014735487006),(921,80273610948710),(926,3547457),(927,1089951383434608754),(928,16617155289764583561958757454873444358),(929,1080944184179867760),(930,129205167055014),(931,702641815480746012),(932,1117025758293868678),(933,15052993570294320398402),(934,1053922586415644778),(935,1917155),(936,136355885326525),(937,3187019),(939,3383631),(940,2842959),(941,3481935),(942,3514703),(945,282280555275775397087943393298),(947,3449175),(948,76171514204273411884474535),(949,1121529911972389045),(951,3514715),(953,623996742093032376757084848328),(957,3023201),(958,11585118278274758623261),(961,2434149150677748454006948261855266),(962,1860046026913169450),(963,3416427),(964,1562807901146923050),(969,2271899778577775247328590166507564),(970,95668787273865),(972,1094475326913101992),(973,8855446014478036377647),(974,124827494549468857495937074),(975,453113559839192391425502478367),(977,614091105974070521880817033386),(980,1026919683100868776),(981,86441553801713006451875865),(982,11806208973589243494429),(983,1085489020191482032),(984,8633923006042299809964),(986,111225787599529900205940815),(987,1053958323832209555),(990,12765561280205473407007),(995,109411771653769707727052827),(996,1121529911972421813),(1015,810742502202212376),(1016,6494033124652764766344),(1032,34156139261156903793066016),(1036,133605831188693),(1049,133605831123122),(1050,1139544862318100653),(1067,1032515441575152628214060523546),(1068,819735405792378934),(1070,837749804301860922),(1071,864771402066083904),(1072,106115422879917),(1074,927821796849270862),(1076,963869287847886934),(1078,981864992377716826),(1080,1008886590141939808),(1081,1414228693312036890),(1083,9298244509318241714380),(1085,5132066196407620016681475903127746),(1087,37782916841612276182507549),(1089,869289846577012881),(1091,309519165813032273038830600224),(1092,819750799357435935),(1093,1135006073687965820),(1095,9003105606939157643476),(1097,1094477526070575272),(1098,34156139369260888915304480),(1099,963865983540912159),(1102,940939013525403965817992208413),(1103,1139547611231813809),(1104,1116995524207231063),(1105,8670987639222433071242),(1107,37783211921949166198521888),(1108,139104932790485),(1113,73148756690155549895319725),(1117,1491031),(1165,9335146997516881813685),(1170,1008919576832638993),(1212,1053941280395296874),(1219,9150674997646566547539),(1224,16643981427),(1236,8264925050529462878257),(1237,13429788191944845393964),(1238,8855301942176215605295),(1239,12322934001327489499206),(1240,1026942225639678146),(1241,2031830),(1242,79171682689055),(1243,3383583),(1244,1445673074652561430),(1245,1117015863091576921),(1246,15839617219),(1247,9150666047626010296409),(1248,10551947470165694996502),(1249,12986944725439260139551),(1250,2892063),(1251,3383611),(1252,9298276039463033012434),(1253,1080943082252017745),(1254,2028448957264014187371642338213922),(1255,86871083106351),(1256,1026940026280878283),(1257,113261912465486),(1258,8412670175645416308881),(1259,100617059246215),(1260,11806425149669892284448),(1261,8670739917045080899614),(1262,100617260572819),(1263,12282380311),(1264,1753209),(1265,16644489303),(1266,16644751542),(1267,2031798),(1268,1008911880251637793),(1269,8965991420966902775942),(1270,14630723674),(1271,109962371203209),(1272,109413085282471),(1273,132502896615594),(1274,132506923163821),(1275,139104596893867),(1276,19647258443766438262210586),(1277,1139543212648366288),(1278,136904768675993),(1279,1139547611231568050),(1280,1139543212648317130),(1281,3121505),(1282,70427050246509851623694366),(1283,1121530463808848073),(1284,963850593868234838),(1285,3514721),(1286,8929061901823508865193),(1287,309514329630138468605683433504),(1288,29319845686888028388589600),(1289,132504104542368),(1290,29319845686869884500394006),(1291,3121473),(1292,3383643),(1293,2892123),(1294,27808651491857247890653210),(1295,2580767),(1296,3121499),(1297,1134987379708313724),(1298,9298028310144358809756),(1299,9335079445721964413122),(1300,1139531664957218976),(1301,16980418780),(1302,136353267761230),(1303,7896026205551691227270),(1304,871575681714698272472981307409),(1305,117660630564928),(1306,117659959279646),(1307,96768768712843),(1308,869298093920985248),(1309,1139516820342284448),(1310,138552827887740),(1311,1008885487811026975),(1312,3416445),(1313,1121529912374952103),(1314,1139543210836074669),(1315,67707852753721205614714937),(1316,136354475982944),(1317,14315123807345938333762),(1318,16980418748),(1319,136353804664890),(1320,136350045757470),(1321,136353804435486),(1322,136351656951838),(1323,139104933011672),(1324,106115422896301),(1325,16309330098),(1326,103366643826827),(1327,8597191663976556691608),(1328,1058448728581857446),(1329,1062978718233223343),(1330,136352328237120),(1331,136354475720800),(1332,1089950282311917599),(1333,132504104698031),(1334,1139547611231699122),(1335,3416411),(1336,9298028305192797995054),(1337,117661167575174),(1338,1085473625686253728),(1339,16644874454),(1340,1134992872366907451),(1341,837755299443515453),(1342,8929061886975671803965),(1343,783706608773414958),(1344,121508115734677),(1345,116560246309013),(1346,8265123215508995563547),(1347,16309330130),(1348,102816149790859),(1349,9150670557827808231592),(1350,106115154436265),(1351,16242098279),(1352,837756402579324955),(1353,29319808829410534100279318),(1354,2040037),(1355,102816619372691),(1356,132505715417264),(1357,3481969),(1358,1135030266030686301),(1359,129206173802669),(1360,1135039063399211180),(1361,3383659),(1362,94905289007702009469853725),(1363,6494024117452704669832),(1364,8966176069101918019757),(1365,9298244509318241452204),(1366,102816149790893),(1367,9187564044322335940742),(1368,100066162040862),(1369,9298276025712023183453),(1370,37783101309053563100954672),(1371,927847086018789423),(1372,76169447916702588443394204),(1373,8892357580805304344770),(1374,3121467),(1375,16644751446),(1376,129207784136843),(1377,129205167063215),(1378,1008893187614048303),(1379,3481963),(1380,12685009069),(1381,1139540462862196909),(1382,11745444009),(1383,1139544860908855477),(1384,96218610188433),(1385,1950091627960090666),(1386,1080977169931051089),(1387,623997044324460240123909734569),(1388,837769598330101899),(1389,14020088508102268911676),(1390,13577366650333239574576),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,96768768565387),(1394,76171514199740671709274281),(1395,1134993975838105647),(1396,9150670557827808493768),(1397,9187505493132019597506),(1398,7708108003858232444792497196466208),(1399,874060931337305936670510252112),(1400,136903694622889),(1401,129204361674891),(1402,1094477526070509718),(1403,1094477526070542490),(1404,106115422855322),(1405,139104060383445),(1406,1589803657770450970),(1407,8043744272225300602907),(1408,1099011914909311159),(1409,133597307232307),(1410,12986944727638752886809),(1411,1121530462063894697),(1412,9187577550176570228888),(1413,106114617319467),(1414,1085497266327126161),(1415,1292586425544015904),(1416,995398333932773533),(1417,10551929440923711389721),(1418,1094498968359362743),(1419,100617461874835),(1420,2842911),(1421,16241942662),(1422,11806479192865420607517),(1423,1085497268139204777),(1424,13356005721448725102666),(1425,106115489833113),(1426,27808651491856696322809878),(1427,8412728726838417309849),(1428,104576031414278396255133725),(1429,76473745672681269380055234),(1430,134702725243050),(1431,29319698112917294823981078),(1432,10551803340134145040406),(1433,12765709902292852490266),(1434,1562802403186245664),(1435,29319845736440270149648410),(1436,716157013416132753),(1437,1116992773347090489),(1438,100617462104238),(1439,136905506873557),(1440,13577312604388730871887),(1441,8966176068551893532811),(1442,1139544861915447469),(1443,12987052816778924392473),(1444,106114214789265),(1445,869282149592907921),(1446,97318457368710),(1447,139101174235293),(1448,1085496716772614289),(1449,344407132129712970425809094340136218738720),(1450,1873550777474809888),(1451,100617260744872),(1452,75263601827462591728287792),(1453,106115422724249),(1454,139101174210713),(1455,1058448728715903115),(1456,309517654397557380915957006361),(1457,106394364519677170971017248),(1458,9187577559523492823249),(1459,73450914385104509913620614),(1460,1544941849576664302798101226338199409807593853148064907295),(1461,1135039063264878779),(1462,626472924218563573681246240962),(1463,134702725243034),(1464,1589832798117167152),(1465,123708011675801),(1466,132504104698025),(1467,16710967385),(1468,1032515441575152628765896966170),(1469,13356163207),(1470,111225344855148633803726895),(1471,8412584592957033013420),(1472,1562802403186180128),(1473,116010759110803),(1474,1121529913046130869),(1475,14020088512500852293692),(1476,1139547611231781084),(1477,11584965138294637936671),(1478,133603213631638),(1479,12282150963),(1480,7969745625103004237959),(1481,4807475826508591366795195292188810),(1482,869297544366383261),(1483,11677196305),(1484,851278747542053002),(1485,4612203982417885093917),(1486,12282380423),(1487,134156726722611),(1488,10551947485558790660121),(1489,133602944999571),(1490,7932924206094562181166),(1491,100617260769449),(1492,1855551773738762300),(1493,117659422056494),(1494,29319845736439717038383130),(1495,8265136760399987286172),(1496,123616834470152191827386402),(1497,1139544860908806301),(1498,9298240006267967611082),(1499,846779546028187787),(1500,2271899778577775247328590166507581),(1501,1121528812326428817),(1502,8855306445777454497936),(1503,1085473625619144864),(1504,1139543211641364653),(1505,297140974714950986839901093940),(1506,16711876725),(1507,12765709898993713274909),(1508,76473265980763713637466300),(1509,544757697290793403921059741836),(1510,7674642764716689203340),(1511,2434178864865468816020628893401122),(1512,29319845722916825407553565),(1513,1932097572630626384),(1514,9335079443521531822237),(1515,11806353092076122865689),(1516,14020088509751939129436),(1517,1558361479949549659),(1518,1085473625686147217),(1519,132506990485680),(1520,64684283546847403920375894),(1521,1139544311555875029),(1522,1139544311555612853),(1523,869298093920854161),(1525,68915893012521213693763723),(1526,132504104468625),(1527,1715924790516842528),(1528,37783211944482009621430304),(1529,65289816484907333759189128),(1530,63145672633752686771464434882573721647),(1531,8892357563211104788625),(1532,76171477324280667164786862),(1533,76473745663674069454127261),(1534,1139543212648243401),(1535,136349106233360),(1536,1058449279075721355),(1537,1058452027854921882),(1538,133603213631654),(1539,65289816489413132611166344),(1540,1121529913046393045),(1541,9335174031211018715311),(1542,2150183021712667094620374800023562),(1543,1139547611030003880),(1544,1139544862318362829),(1545,76473450479740094625972418),(1546,16712106073),(1547,9039931519648602062987),(1548,9187505488733838868674),(1549,9187505488733100589209),(1550,9298280542512233480372),(1551,1139539913106604205),(1552,76473302905787504613982402),(1553,11806479192865622130720),(1554,11806479192865622065184),(1555,139104932921525),(1556,626472923923375122360210727065),(1557,1982659),(1558,842273747780214938),(1559,134706416558269),(1560,1139539913106366621),(1561,7969754636150751019153),(1562,76171514204273411079438536),(1563,1094498968963268755),(1564,963873136876871766),(1565,851282596369686674),(1566,936828446482432033),(1567,240188176272918691969226989599),(1568,102816082665617),(1569,1099011913835520147),(1570,626472924476854024459007885506),(1571,1089990971155439762),(1572,136905506881717),(1573,107212988104734),(1574,63169953139549035506647062),(1575,1589832797848731696),(1576,34155991763778151360233489),(1577,73449401725068866288173190),(1578,130872971751863002314694698),(1579,139104932790453),(1580,1139547609687883957),(1581,133055269552158),(1582,1139544861915709645),(1583,76473745654662473696542925),(1584,41875712506501938737815935609535086726),(1585,9298280542513307263156),(1586,34156139337730741036646417),(1587,37783211944479808718872593),(1588,111611974123661),(1589,12765561280206010277917),(1590,116009685147786),(1591,1058448728716075162),(1592,1116971880478531615),(1593,14020088505352482938909),(1594,76169411027718040785748122),(1595,927841589400092719),(1596,819741998902067247),(1597,4464548965583463874585),(1598,123615100291544634567647238),(1599,8412728729037172129949),(1600,29319808829428677921341469),(1601,11806208973589042167833),(1602,851283146058317978),(1603,819734302320672799),(1604,819754099772031030),(1605,1551071832927954781796866481340721542443473789819781046337),(1606,1067482319538225327),(1607,29319808829438021958082586),(1608,133605831155925),(1609,927841588460568607),(1610,8670879537985821442187),(1611,8892389116999019921583),(1612,132502896590993),(1613,981904030141407378),(1614,100067303571590),(1615,1139544860908757171),(1616,132502896558225),(1617,133050571350032),(1618,981904030141407383),(1619,29319845736440270149992480),(1620,8670987648019868237962),(1621,106115020095645),(1622,1094478076094660755),(1623,76472675500278829288685715),(1624,7121294492848293650486),(1625,1121529913046163637),(1626,106114684543121),(1627,103366643761299),(1628,133053122068510),(1629,74962293173692761871327432),(1630,544755278406032920444406988938),(1631,5829873742162616893457),(1632,8117504253868194504717),(1633,130303940485293),(1634,1139547061341249709),(1635,8265082710607321956496),(1636,9298023808193931911324),(1637,873796744135131270),(1638,8966135548799832473746),(1639,873794544776331398),(1640,11806208973588706598929),(1641,73146875099734884410867846),(1642,8744765618765524795548),(1643,76473561110659443088392348),(1644,136904768397491),(1645,1876088),(1646,1135020364116910111),(1647,1589797059895312422),(1648,1008885487811289135),(1649,67706967066798643294625839),(1650,1121528812259319953),(1651,76171182131347188388020378),(1652,96718677547955175890878481),(1653,873798944165191818),(1654,9003020029747459407968),(1655,7600896314770914394139),(1656,86871082917935),(1657,927828394321231919),(1658,113260302041135),(1659,62871743471239490652143663),(1660,13825917006),(1661,13577312602188029493265),(1662,16107618416),(1663,1008893184392683567),(1664,106115020071065),(1665,10603913246),(1666,14362591262),(1667,1753270),(1668,8855274911783164182555),(1669,113261912318030),(1670,123159664394295),(1671,12987070831177165439005),(1672,1139541010403401882),(1673,119861130215514),(1674,554660008826812758685718421535),(1675,113261375897744),(1676,7305658338148569120903),(1677,911186135677808726171221499951),(1678,927847086958313519),(1679,8929021365024385925136),(1680,8929034874177625145431),(1681,8412584591307564245127),(1682,73147133340642768407642226),(1683,564559297937638673671957897362),(1684,837768498281513018),(1685,8412526042313250930856),(1686,842261101920067731),(1687,9187527997933264969868),(1688,616567589777460635570128732296),(1689,56523923687580202316316702),(1690,810742502202261534),(1691,864790096045736000),(1692,824256600088977543),(1693,102816082665626),(1694,102816283992218),(1695,995415378779332754),(1696,837765749569536138),(1697,1139539913509036205),(1698,1134992874514653275),(1699,9150287705671201398812),(1700,9150566928848098377817),(1701,130304678666394),(1702,927843781712404497),(1703,8264979100320718872634),(1704,1139543212648366256),(1705,12322906976431257542726),(1706,968374537145409671),(1707,12986944725439192760337),(1708,711652309310234648),(1709,819734302320672815),(1710,1135026963334570077),(1711,981897978128842799),(1712,1139547611231781052),(1713,53199082463666751790989448),(1714,106115422920864),(1715,9335151511563211866284),(1716,96768768680071),(1717,56523923687580201645129758),(1718,71032730812578761746538634),(1719,1058470170803527855),(1720,1058448728514551943),(1721,8633787863964255625246),(1722,123709286932626),(1723,136905372663977),(1724,96768768532615),(1725,927828394857848856),(1726,12215107614),(1727,136905574187175),(1728,927841589400363055),(1729,12987016787981905813536),(1730,136905574195369),(1731,8892141388778314014750),(1732,16443531443),(1733,65289410570967669760229521),(1734,139101174456496),(1735,119311441518758),(1736,869298644481982494),(1737,12765628834750780792858),(1738,133051510874142),(1739,1008919572671356945),(1740,123708011577497),(1741,1139544860908757149),(1742,75264044968212307621019794),(1743,1135020366399242287),(1744,8043492053604476100638),(1746,8043694749126906568850),(1747,125909114495063),(1748,1117015867252736089),(1749,716156463526002742),(1750,106114617516192),(1751,134704335896755),(1752,132506721837229),(1753,9298212923638247186507),(1754,7896134288640320413774),(1755,134702456807590),(1756,100617059377297),(1757,139101174358189),(1758,1089973376687440038),(1759,15828256725347812728861),(1760,129204428857517),(1761,7121294485151041167390),(1762,129204428857483),(1763,37782510941182858356842522),(1764,626464157735231702525732356240),(1765,8892199937224012447774),(1766,10604191774),(1767,15637799081),(1768,9298280541963685331113),(1769,1044958273214808153),(1770,1121522216330772632),(1771,58639839069350577686372486),(1772,139104932995265),(1773,918845935957803149),(1774,75264672202539662455619765),(1775,7121262966551994310710),(1776,7969808679346547925128),(1777,12987016787981637378080),(1778,29319808793399880902377501),(1779,616555801939071663091001532552),(1780,1121528814205788361),(1781,1008925627905581208),(1782,106114214731921),(1783,128105386942614),(1784,8707921672962785788108),(1785,9298167905236373741599),(1786,76171477315255875388407976),(1787,12482961466),(1788,16644874355),(1789,136905574064281),(1790,139101174407344),(1791,9298086833846011830353),(1792,7600761199081552486428),(1793,8412539555311223431340),(1794,4929100957977402469016370397888576),(1795,981899631557959818),(1796,103916131229846),(1797,8671001163217602461900),(1798,1058471821681836238),(1799,129207985979598),(1800,73146875086226835918618791),(1801,16175112368),(1802,1982551),(1803,1026919682631098536),(1804,1121530463741468822),(1805,7121168378859754864656),(1806,58336611359628461123166238),(1807,8412539550912639918227),(1808,7674638263316085186705),(1809,8707921672960638042284),(1810,136125575894832257351907518491613175422997),(1811,139101174227101),(1812,106115020087453),(1813,7158160955549590634634),(1814,7158160955549053763722),(1815,1089950282311655455),(1816,136904768463029),(1817,1121523862846480534),(1818,7121199905160819875870),(1819,114852565094406981989916701),(1820,133602945179814),(1821,1121529913985654965),(1822,9298240006267967209642),(1823,68915929865478614002499718),(1824,1026926829993599151),(1825,8412584591307564245094),(1826,1116991675178483832),(1827,309519165923789311318398599185),(1828,878289348310679638),(1829,133055941099616),(1830,13355924648408021327914),(1831,132503701938349),(1832,8043492070650799120522),(1833,1049431082355728518),(1834,132504104689837),(1835,846779546229465235),(1836,70729281732942006387622062),(1837,118209782366361),(1838,1139543211641372845),(1839,76171477315285562806427828),(1840,1139541010403442861),(1841,1094477526070599854),(1842,5132066189152146416907261819691153),(1843,124806650757288),(1844,8412557571359201657000),(1845,564559297457987292910505246854),(1846,106115422871725),(1847,106115489980585),(1848,65893947393870761792094364),(1849,130869614444426742494085140),(1850,68915671624569631903293594),(1851,68915893003520062491336849),(1852,1094478076094898346),(1853,133603213631623),(1854,8412557571358731862166),(1855,8412557571358731853959),(1856,102816082665638),(1857,100617126535303),(1858,9335169527061367193780),(1859,864770297587687455),(1860,136905574031573),(1861,139104932831445),(1862,72544293951494368339001514),(1863,16711819465),(1864,75263934283211826116313222),(1865,9298262511619103187123),(1866,100617260589203),(1867,1657454962584387632),(1868,9298240006267967250602),(1869,100617126535337),(1870,118209782366355),(1871,869297544433631403),(1872,76473745663672971553325268),(1873,309521584070576447957808676896),(1874,1135044011537268916),(1875,1139513522210095258),(1876,100617059377302),(1877,846779546028318867),(1878,626472924476799975765451440284),(1879,14429143118),(1880,927840490828922958),(1881,626470506219332370287616721040),(1882,9335174030110970323120),(1883,139104933011688),(1885,100617462005907),(1886,981870484633411611),(1887,7600927841617372643375),(1888,927843787483856943),(1889,8265123242997524987979),(1890,837748700830187567),(1891,264946977058585753522872246294),(1892,819754099772031079),(1893,819751900950102150),(1894,1982646),(1895,1982519),(1896,136354072313943),(1897,10200997912),(1898,14630469687),(1899,1491059),(1900,1008905284121591904),(1901,684626314707345437),(1902,16644980918),(1903,136355684024416),(1904,711654509138894875),(1905,133054732877902),(1906,6862891406993494630427),(1907,1008885483583037465),(1908,564555065922452710034360025104),(1909,1026919682631073894),(1910,98967590600806),(1911,139101174407328),(1912,1089970077414260850),(1913,837756396002205713),(1914,837756401773658159),(1915,1085495067438088337),(1916,981891933634019483),(1917,869298093987979409),(1918,129205167055017),(1919,1008919572671488031),(1920,1008919575893114927),(1921,1008919576832639023),(1922,11806425149670160719904),(1923,11806208974138932191257),(1924,8412557571358731714695),(1925,9298240006267967234218),(1926,166038135464103),(1927,37783396411922745173213213),(1928,1103505066156212320),(1929,1008924520473813023),(1930,41875225666782005104206695762565955729),(1931,123159999938607),(1932,1008893734148235281),(1933,96218878656657),(1934,16711983320),(1935,711652310853885985),(1936,869298093920878737),(1937,138555110088899),(1938,1099011913835569335),(1939,869298093786661009),(1940,1067467472507240593),(1941,963857191340261423),(1942,963865988373282902),(1943,11806461196059701379097),(1944,100616455266439),(1945,7896017208799139078230),(1946,16241836119),(1947,963883580558852143),(1948,66497856824778177679360139),(1949,7895909093815544946774),(1950,11677589535),(1951,123709420126225),(1952,7895909072372517560347),(1953,6899906540716075704350),(1954,76473745663668023012442265),(1955,1085496717511073962),(1956,68916594056362102688456841),(1957,104576031414278396255363103),(1958,7896075762190894997590),(1959,7896075754493575372886),(1960,10589223828054994280474),(1961,7969754632302258978961),(1962,564568668145821393474341183625),(1963,309514329630138465305336471574),(1964,1085473625216540847),(1965,981904030141407387),(1966,9297861643417470869534),(1967,131957033476264),(1968,9187577552374452469913),(1969,626470506366924345523415040176),(1970,9335174031210750632114),(1971,12765583798204147130397),(1972,626472924403031000672097214609),(1973,11584825526706189361181),(1974,1139547611231649980),(1975,106114684543129),(1976,9335016377732847435862),(1977,963883575726694431),(1978,72846193342493847952310448),(1979,963849490866233375),(1980,14020088509750865256508),(1981,626472924550663518751311913154),(1982,133051376656412),(1983,950361788171845811),(1984,1139543212648169648),(1985,123709420126255),(1986,963849490866495535),(1987,564566551012904980684949651611),(1988,963883579619328047),(1989,8458542304514273450104985848602655),(1990,1139543210835968173),(1992,136355683942486),(1993,794830952076878642830650073119),(1994,29319845736439717038383133),(1995,1121528814205477009),(1996,7600869300870536618015),(1998,75264524628591470422892689),(1999,8707921674059747000488),(2000,981863889644412975),(2002,1080950779504353327),(2003,1085481872895901865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088313,get4 s2088313 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088313 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282c3178b770b35 0x2dde39c873b1536 0x2fa6156845b073e 0x3c6d1c20b0649) (w 0x39a41158eb98012 0x157c5f48fa51f2e 0x18f429c835906fa 0x2a5c54a81b31916)) (q (w 0x3fc7844539834e 0x14e468e455f952a 0x107c1018f03034e 0x135c2c788bb152e) (w 0x107e02c8127034e 0x2b544d68cdf0b35 0x1ab427a85251d66 0x8b40d38241048a))) (q (q (w 0x26b466f85988a73 0x15cc1e0842915aa 0x27dc36586750a86 0x93c29c8e691a22) (w 0x8b454a81a706aa 0x1cf41cf8ab68853 0x2b544d6859b0efe 0x1ab427a85251d66)) (q (w 0xdf43d48241048a 0x2a540d3842906b2 0xca40d38f0105ce 0x6ac0d681e3064e) (w 0x6cc20f81dd0b0e 0x107e45d812700b2 0xf341e785731455 0x163c0d688a08853)))) (q (q (q (w 0x107c45d84d700b2 0x1cc404388648a73 0x228604387308c7b 0x294a645c6891275) (w 0x135c6458cdf810e 0x107c02c8587034e 0x1a344b4441f8a72 0x33d2688c96f0a73)) (q (w 0x155c2ee4eb38356 0x19ac00880330126 0x32dc17d816d1a62 0x89c10f822506a2) (w 0x34c635581eb0356 0x1edc2798d2f07c5 0x9f4140816d000e 0x7ac0d58d3100a2))) (q (q (w 0x2d623dbc9fd0a2e 0x206c49b836b055a 0x360a5acc93d11ce 0x34723bdcb7d0ef6) (w 0x1de454d862f055a 0x2df67d2845b1b06 0xcc09880bb01c1 0x134c0704d31878e)) (q (w 0x17f45ac4f098176 0x2d6649e8935126e 0x4c404a863916fa 0x6cc3db8285051a) (w 0x27f42e481ab034e 0x7ac28b86ab1e12 0x313c6c147b7844a 0xa947d28c4f88b6))))) (q (q (q (q (w 0x17242ee8b591a5e 0x69c17d866b1f3a 0x1aac113821f044a 0x2cce2028b3296b3) (w 0x20fc421884d1432 0x166450a877510aa 0x2974142809f08a6 0x5b4008806316b2)) (q (w 0x1edc07180f90246 0x7ac0d581370366 0x6a2091c9fd0a2e 0xdac45380d5063e) (w 0x20fc45888e71036 0x193c2fc431f927a 0xd4465b8e7105f6 0x1ede31c85dc85f7))) (q (q (w 0x34c409880950126 0x3e40f5821f044a 0x2a7c146805302da 0x3c240d5825d05f6) (w 0x3c0a17dc22503d6 0x27f435582fb0246 0x6ac2c78a9d0a2e 0x1640d38eb303d6)) (q (w 0xbee2c18f368247 0x107c02c81ab0246 0x15244ae4123834e 0x15243eb4d2f9342) (w 0x77467a4d318fd2 0x3c260d380591d67 0xdac22e82ab1421 0x25443ea881d153a)))) (q (q (q (w 0x161c4a088e91252 0x6cc78482030b16 0x28460d3841f00b2 0x20fc40d813b063d) (w 0xab4627431f9d5e 0x3e3e1b580d49e13 0x312a7cbc4d31505 0x37c407c8b59010e)) (q (w 0x254048847d0262 0x2df416886391b12 0x78c0d381b3063e 0x3e5c32f89fd0b92) (w 0x3c0c0f585170d56 0x7ac0d3858f153a 0x78c314409183c6 0x2442c1892916b3))) (q (q (w 0x28440f58c751a96 0x69c20f80590246 0x368442a4091844a 0x20a41b589a08247) (w 0x1aac32f831e9897 0xf8c279431f8a2e 0x1c07c80c71a97 0x1ea463a4da182da)) (q (w 0x174c60b8da116de 0x1aac2e48b7d0baa 0xc7c28b8f1d13fa 0x3c0c17d858f153a) (w 0x24450881eb03c6 0x69c20f80590366 0xbee2c58cf48123 0x161c67a431f93ca)))))) (q (q (q (q (q (w 0x20c07680409423 0x2c7439a89b70352 0x218c40d832f0276 0x22c4473893b11fe) (w 0x106757893d107e 0x21544298f0f101d 0x2a740208a65010e 0x78c5338f370b06)) (q (w 0x444048831f03d6 0x69c20f80590366 0x107c02c8f888083 0x16417d8091834e) (w 0x22cc73040ed834e 0x145c52b8ee28223 0x3e405d8f52865f 0xd441a9816d1c2e))) (q (q (w 0x315c2c18e6514ba 0x44436548b38a2e 0x295c2e48f090a86 0x15ca088c51713fa) (w 0xb4433a863908fa 0x20d65e088350c2e 0x20d47d281111a39 0x4462c184291166)) (q (w 0x2a6c31785c90d59 0x116c156839f0e72 0x22fc348899c8e73 0x385c7c38356906b) (w 0x22b434888f89167 0x27f42ea88350e72 0xdf47328a571166 0x315c197811106b2)))) (q (q (q (w 0x3cdc2c185170852 0x3c0c0f181eb0366 0x3d8c5e0411183c6 0x1d2a197c61705a2) (w 0x29522aac5590aaa 0x21c52a45599e7a 0x4442ac8a2c8e73 0x69c02080ed03c6)) (q (w 0x8e2020c41f00b2 0x91428b80db1722 0x3b64fe81010652 0x107c02c82fb1251) (w 0x27c42794111834e 0xca412280ed095e 0x4044fe820305e6 0x162c2c18e5b0a2e))) (q (q (w 0x107c0d381111f0a 0x3cda088c041152e 0x78c20f81a700b2 0xac11c42fb8222) (w 0xca41228f970262 0x145c08089fd0d56 0x4440f582fb1cb6 0x2d6404841118082)) (q (w 0x107c0d380591252 0x206c787893c8123 0x107e1798e5a85f7 0x156649d86851272) (w 0x107c41ac68510a1 0x1642ac8f3d10a6 0x104048858b0222 0x1660a68bac8083))))) (q (q (q (q (w 0x34c2048c6971155 0x2224024411180f2 0x1245588041083f 0x204a2acc58d0082) (w 0x344c02c854b0d2e 0x12425985850122 0x16342ac81eb1562 0x24602080490366)) (q (w 0x206a2acc1a519e9 0xaac6f2488980fa 0x22d43e5881308ba 0x163c0ee86971162) (w 0x2447608a11034e 0x12cc02081a70092 0x20e24f8c0410092 0x16c2508c8cd010e))) (q (q (w 0x2ac642780ab8156 0x36040d34b59855a 0x12404889f103c6 0x1e43e640918082) (w 0x5342a58bac93e3 0x2df604388cc96df 0x3bca048c0911465 0x1f346a687cd0b1a)) (q (w 0x2052519c041034e 0x353c7ca4b919f2a 0x6cc2c288d11783 0x20e45be88150092) (w 0x69c51981eb03c6 0x34c402c4a338082 0x69c0d280790cc6 0x1a4c3ef4c178b0a)))) (q (q (q (w 0x353e0d380791a9b 0x2fec28e83b9111d 0x360654a8a570cd2 0x353e0208d4f0091) (w 0x35416f89df1661 0x399634989589b43 0x1a4c4124ee38b0a 0x3b8c02c854b1de7)) (q (w 0x6cc6a781eb1dc7 0x353e51980410092 0x21c79bc6931265 0x1240d38d4f1ea7) (w 0x16346814d4f8082 0x13d42e48c509ec7 0x3654628ca571d6e 0x166435b8dfe9f0b))) (q (q (w 0x1aac5208a0b0cbe 0xe7c27a87370e76 0x77454e8a790a2a 0x33d42c381b30b1e) (w 0x3e261558d4c9f0f 0x78c6814f879f0e 0xe3472e4f879f0e 0x3e1442785b11cbb)) (q (w 0x80c3e18b590ac2 0x1f027c2c1b30b1e 0x206a444c35f1112 0x1f5a7cdc92b0286) (w 0x3e6c03e87c10286 0xe7c39a89c70682 0xb7c7c488899112 0x7742c381ad064e))))))) (q (q (q (q (q (q (w 0x3d8c7c381b31f0a 0x1240488a331a9e 0x2ac2048c041034e 0x203c41f835f17d2) (w 0x3e1c04881eb03c6 0x6cc5198d4f1ec6 0x2460208049034e 0x124519c69312d1)) (q (w 0x1c22048c0410122 0x10452747098602 0x13ec6404ab18122 0x3d8e3448c709a9f) (w 0x1642a586891059 0x2ac47b181eb1da2 0x10402481a70366 0x24452485850122))) (q (q (w 0x3b460438c8a9563 0x2440208049034e 0x1ec3ec4ab19562 0x3e162c68a529ec7) (w 0x32027c3cab10122 0x206c49587d30556 0x13ec0ee858703c6 0x320649d883f119a)) (q (w 0x320441c81e31d89 0x3ace75981a69d8b 0x1f9c3e08d4f0fad 0x25846f2882c9a9f) (w 0x161c6a7845d0d12 0x3b146408eb30406 0x1240488ab11f0e 0x294a640c041034e)))) (q (q (q (w 0x2ac46408d4f83c6 0x353c5ff4c818122 0x1240d38c810556 0x292455880910082) (w 0x2dbc40b40918122 0x16144758e8703d6 0x1240d38d1d0366 0x10404888c711da)) (q (w 0x78c55b4ab1834a 0x69c558883b0b1a 0x16cc71140918122 0x2ac63048c311712) (w 0x2ade2c5858919e9 0x1624640c58b1a2d 0xa541a14d4f8122 0x379639d872d073e))) (q (q (w 0x12f4053842f0e81 0x5fc4e085990b2e 0x1bdc36f8a0b02fa 0x206c1af854b1bca) (w 0x218c4978eaf1f36 0x20c043807f11fe 0x4c2053c5830b12 0x10be7cb8aaf0056)) (q (w 0x12f6409868b1059 0x69c0d980a716f9 0x7ac04885890082 0x16240d38eff1a9e) (w 0x10bc42740a78122 0x27f43558e5b0652 0x145c6be810117d2 0x203c1af8589107e))))) (q (q (q (q (w 0x3734429442f8b16 0x353c0f5842f0def 0x6cc05388451072 0x2442c58041034e) (w 0x2442c585891a3a 0x29741084041834e 0x2461798e7b02a6 0x29e03c8d4d0fa9)) (q (w 0x326c792442f834e 0x2ee23a0c66914ae 0x10b635986b7085a 0x18247c082d11f3d) (w 0x2df61688e20955f 0x3ab25dcc06d0139 0x3ac25f4ca570a3a 0x2404614832f1ed2))) (q (q (w 0x1a5c458432f9262 0x39ec10881529853 0x90404d4d4f85e6 0x399c0308dcd8062) (w 0x54c6a7837706f6 0x2a5c1798c050122 0xa9c2c28e151bcb 0x258a6f2c5851bca)) (q (w 0x71c0d28b69175a 0x2da62c281371aba 0x54c6a78b430e9d 0x3e544154e8785e6) (w 0x3a1c759c68f12be 0x357454b81c716d2 0x1042178d071bca 0x30e41934b698b0a)))) (q (q (q (w 0x4ec7c781a901c6 0x2da449f881d12a2 0x37942c281c71aba 0x2da6020842f1a0e) (w 0x20aa61cc5851d65 0x30e4347895f0a96 0xd5261cc585038e 0x3a1e1be8d5d84b6)) (q (w 0x2da43a08c39054d 0x10bc0208a971bca 0x2d5a3a0c5851a0e 0x5742324b699cd2) (w 0x19863308f9088cb 0x5b261cc06b033d 0x312a6f2c005000e 0x1dfc39e839d13b2))) (q (q (w 0x1d063a089b293b3 0x4cc09584cd1505 0xac07f8b9d1507 0x1d266a787489d8b) (w 0x3a9e0078e691d4d 0x26a459c7a91165 0x157c73a806b04fa 0x385a2afc02b0cce)) (q (w 0xd4c1ab837b1b9a 0x18461682f3180a 0x24a42af88650be2 0x322c54b81611262) (w 0x59c432455f9252 0xbcc2f84dcd82d2 0x2cf277fc92918ea 0x9ac7b24b3d85ce)))))) (q (q (q (q (q (w 0x104c256426b85e6 0x9242ae84870d52 0x104e04e809b1d1e 0x19460d88a9180d) (w 0x3ac4018826b0826 0x3bfc1978e87126e 0x37344808931167a 0x157c7628a9710ca)) (q (w 0x71c2178d070b1e 0x1d0402081a5034e 0x1963a089291916 0x192135c37b1ab9) (w 0x4c77440659e7a 0x74541432f8012 0x104e07f8b9d0652 0xed41e085790a81))) (q (q (w 0x5ca217c3b70786 0x2df2256c005000e 0x3c0b9455f88ee 0x2eb468945798026) (w 0x11bc05081290a86 0x1ac02481c71836 0x11bc79484488253 0x35c54083d11b4a)) (q (w 0x4cc097803301b6 0x3be409b806b0252 0x2a540d284ad145e 0x11bc16d41298abe) (w 0x4ac09981851836 0x4a42bc8ce50062 0x6942568a2f1df2 0x371c4624129952a)))) (q (q (q (w 0x1aaa3a0c6971a26 0x379c60d80331bba 0x10dc02b821c945f 0x67c06d85710782) (w 0xac13e82850332 0x2a06035809d0142 0x344c3a0814d1155 0x16442e47418d2e)) (q (w 0xf0c5174a8390da 0x3640cc8f1500da 0x71c2c28740967b 0x12461480650092) (w 0x634363474180ca 0x2df62e085bf1456 0x1b22094c5850251 0x19dc1c58a2f0ade))) (q (q (w 0x3be45be81291abb 0x4a620f8585034a 0x2df65ea80330139 0x2a0e00580111505) (w 0x2a0c5ea847316f9 0x6640cf80d70a86 0x71c113838d00d6 0x18843654b7d8b0a)) (q (w 0xf0454188a30a86 0xee40088015076a 0x4cc004810e9507 0x19d41e880330bb2) (w 0x371e60d86ad0d56 0x6946e3806d05b5 0x3776036819a9b8f 0x4d42928c1b17aa))))) (q (q (q (q (w 0x371c06b80130062 0x546668f349b8f 0x22a26f3c3b9076e 0x11cc23783d11836) (w 0x33943498eea9d0f 0x379c6ae8e871b8e 0x107c0948b7d0092 0x150c02c41298092)) (q (w 0x4a451588d512ae 0x4a602481c70b0a 0x30a220fc38d1871 0x12402087410252) (w 0x174c356412980ca 0x4d23a0cc1b07a2 0x66c018806d1836 0x4a25bec0d70026))) (q (q (w 0x27c2094c1a7010e 0x305e0e381a7182e 0xf424eec0c513b9 0xa141f781a301b6) (w 0x2692614c0a108a2 0x1a3c46e895f1eae 0x36c335812f01c6 0x306c229847307a2)) (q (w 0x371e26785709873 0x1ab43558c391852 0x30a62c28a951836 0x258c4ae83e912b5) (w 0x2eb44688955120e 0x184c79484490a86 0x69c2af8c2908de 0x3d822afc585038e)))) (q (q (q (w 0x71c16d846f1872 0xf925d6c585152a 0x2eb423b809d0066 0x1440258c170abe) (w 0x12b44ee81731b4a 0x69402081371df2 0x161409480650092 0x2eb62a480588abf)) (q (w 0x54511886d10ba 0x30a60e3800b0022 0x11cc61cc0330149 0x67c06d828507a2) (w 0x1aac6e3806b0336 0x11ce2c28a951836 0x16140cd80d71501 0x2a026e3c46f00d6))) (q (q (w 0xfa44ce4a818b0a 0x23744d2891d12fe 0x71c0d3868f132e 0xa1454f82f50aae) (w 0x35c07b8f15064e 0x11bc6e384371502 0x30a454a84730796 0x1ea45ab44738b0a)) (q (w 0x672540ca950bb2 0x2a041e880db099e 0x306c1c886ad0d56 0x2cf2517ca95145e) (w 0x33945ab87a9061a 0x28bc237806d05b6 0x157c6148c1708e6 0x19402480410b0a)))))))) (q (q (q (q (q (q (q (w 0x4aa237c129152a 0x11bc79b447381b2 0x4ca237c0650092 0xf441fd8b570642) (w 0x306c35686ab0cea 0x15bc30d455f952a 0x1e400b461b871a 0x19d60058011002a)) (q (w 0x186c6c0855f1b79 0x28be112821f071a 0x1ab43558a811655 0x2a0654a8c1b18ae) (w 0x1ab452b82451b79 0xf940718c4c9657 0x13d47a282fd064e 0x4dc54a85791656))) (q (q (w 0x5cc0288da5095a 0xf960d2858513ba 0x15e606c838b1b91 0x36f400780090415) (w 0x277654a8a571656 0x3ada59ec7a91d71 0xc9c19482fd048a 0x86c034819b0242)) (q (w 0x2a544ee8b3d0cce 0x90c09541218ade 0x35c07b80130652 0x15bc2bc83e50242) (w 0x19d45178a81078a 0x15e62c28a95038e 0x16141c68d811c29 0x4865be81208ceb)))) (q (q (q (w 0x2a041e2856f07ca 0x2d4a1f2ca951aba 0x1d0c3998359055a 0x16140e38ce51506) (w 0xee4451891704a2 0x54008885d076a 0x6724eec1a70016 0x8ac517c0d90716)) (q (w 0x21b402c854313ba 0x4400a8ef910ba 0x15e433a83e50016 0x71c0d381a50b0a) (w 0x157c5fd8dbc87cb 0x89410f838d0c36 0x56c4324579952a 0x3ac4333812102be))) (q (q (w 0x15e454085591aba 0xf942c789010ac2 0x69c0d2804108de 0x4a454a80650092) (w 0x2400e84728243 0x4a607f86670652 0x4820adc20f1b45 0x2052090c1a7010e)) (q (w 0x3b8c0e388d11782 0x4847a981c70b0a 0x1960328049034e 0x1a244b08bad134d) (w 0x18404d4121949e 0x19603289b287cb 0x24e2237c58919f1 0x1a1c49945598d0a))))) (q (q (q (q (w 0x19d604385890af3 0xca409982450f29 0x21c23749dd93fa 0x2a0e0d3806508df) (w 0x2d4e308838d1ac1 0x2776080851713b9 0xc1a5bec2eb1cb5 0x69c0208a8313ba)) (q (w 0x19433a80650b12 0x28cc4a04065834e 0x83233ac065060f 0x2a0e1a88a5d173a) (w 0x2f0619380f702a5 0x3b43558e931cb5 0x3c4c33a40ed8a2e 0x210a032c1a700ca))) (q (q (w 0x24aa33ac5850b1a 0x305e33a883f0b0e 0x2cc36986f1029d 0x20dc2c388b48167) (w 0x74c0ed87c0829f 0x2c00a873e8de3 0x2a0c17988509853 0x3136420883d0d1e)) (q (w 0x35765478e15128d 0x2a5c62685870122 0x1d3c0a94c4d80ca 0x379e6fb80489b8f) (w 0x35f2626cd07189a 0xebc2974e878b16 0x3e5c72d43af8a62 0x145c07686ab025e)))) (q (q (q (w 0x186c69a40ed8202 0xca47cb82430abe 0x1aac0978e5b0266 0x162c41e851718ae) (w 0x3b437b455f8202 0x157c37b40ed8b16 0x20e474380ed0abf 0x1040328c4d0b16)) (q (w 0x2c363058b0c8c37 0xa9a626c5491325 0x1fc409442a79e6a 0xca411c8413003a) (w 0x4ba094ce131ba2 0x306c3a086ab09a6 0x2d665ac8a528e83 0x3a4e1bd83771a69))) (q (q (w 0x3ae649a85fd126d 0x385c0078e671951 0x3ad2771c5870b1a 0x4c3a34eb58baa) (w 0x341a774c00f0012 0x6c2775c0651d0e 0x207277fc3270692 0x3f477f4f159efa)) (q (w 0x3572076c0ed1a0a 0x3f41938eff85e6 0x162c2af4f359a0a 0x19402080ed1e6a) (w 0x379a076ceeb0c36 0x19407688390b16 0x157e03680a081db 0x3c00480130e85)))))) (q (q (q (q (q (w 0x1d0e0e9881a8c37 0x1e526f3cd891afd 0xa2c0cd47958486 0x9fc7114eeb8722) (w 0x3dfc32b4f358bea 0x104c11c4f458caa 0xc9c18687a9071a 0x384c68380fd0652)) (q (w 0x35846ae4eb59d6a 0x30a46c08eac9ea7 0x185454083c30022 0x3ad46838f530c2e) (w 0x161c3478693131a 0xab415289b30c2b 0x4a43ef4a8196b2 0xed4451412981fa))) (q (q (w 0x1f7a451c3b90022 0x4a44518741161a 0x1a4c7098d0701fa 0xa94349898d0253) (w 0x12454082ab055a 0x1940d380ed0676 0x19442589b30082 0x3b419d80490d26)) (q (w 0x2a063a786548557 0x19a45d18a571936 0x2aba5acc5871aba 0x35743ef82eb08fa) (w 0x189c34986150482 0x228c3a083270652 0x11f607e8a9516b2 0x76c4448bd51561)))) (q (q (q (w 0x1d041e2847d0112 0xc9c16f8b591146 0xcec68380fd152a 0x35fa23ec5870b1a) (w 0xca46ae86158cd2 0x11f623e8d0701fa 0xb4416b822b1679 0x85c0ed81290fbe)) (q (w 0x264c4ac89751222 0x161c344868f0d26 0xbac5d18627152a 0x3f4193833b1aba) (w 0x197c3ce8ba88253 0x35fc4ac83610a92 0xb7c09485871326 0x341c07e8329064e))) (q (q (w 0x69c4d9869308fa 0x3b419d80490082 0x124349884b0556 0x3b6076833b00ca) (w 0x2774094c58b0ded 0x19402080ed1d0e 0x3b62c583068083 0x1060208065108a)) (q (w 0x3472032c28d0be9 0x23ca155c8e90b12 0x1aa223ec8ad0d2a 0x1a4c47447418cda) (w 0x224468e858b0f3b 0x1e72444c04111e6 0x10447988890b12 0x222632786a88083))))) (q (q (q (q (w 0x17cc79a85370d95 0x1e763ce88f29123 0x2e2a451c1bb102d 0x6ec54949dd84a2) (w 0x2ac62a58b28955f 0x1e2612887890f79 0x33d25acca210d65 0x2ea61d58b8b83ee)) (q (w 0x924614c27d1c2d 0x3ab6348873e9b03 0x33d25c5cb8b074d 0x3e6469a4eb585a6) (w 0x3d8675a83aa9ea7 0xe9c7b4c1f71d7d 0x21c4264f7d86ea 0x3e06043884a9eff))) (q (q (w 0x160c7c3c0871085 0x21c50246298c52 0xb4c6944a0599ea 0x340459183ab050a) (w 0xdd41d34f8983da 0x249649287d89f1f 0x14947a282210bb9 0x376452b86691d6e)) (q (w 0x1ea400981529f2b 0x3e7603e87de9f37 0x3b343a78f9513cd 0x3dfc49a4f958082) (w 0x3e1e7c3892a9f47 0x3e961c383831ccd 0x3ac27d4c68b1c89 0x18bc3f14a05940a)))) (q (q (q (w 0x6ec0e287c08fc7 0xe1c1c18e449f57 0x8941c18d669f5b 0xb3c3d487b09f5f) (w 0x3df40d34fb185aa 0x3e560208f951efb 0x3e6a7d9c7a902a5 0x195a7cdc5870b16)) (q (w 0x33d27dac66d061a 0xb540d38fb51f36 0xe9c3a782d9059e 0x195a7daca950756) (w 0x25827dbc30d062a 0x26644d3882d154a 0x138c0974aa591be 0xb6418f4fb989da))) (q (q (w 0x3b347da81a70756 0x2ca44e9431f8082 0x28647c38fa3154a 0x274e3bf87750dc2) (w 0x69c0208f69063d 0x162c17c8152863f 0x1d3c68080f50b0e 0xeac34b8dde954b)) (q (w 0x2a9468086a31a2e 0x28127c3c0411d9a 0x2a947c389fd0492 0xa1476681a71a02) (w 0x281602083a70756 0xe5c33687031a0d 0xeac1428ecd140a 0x28167ca8041074e))))))) (q (q (q (q (q (q (w 0x2792552cdf310a9 0x3ea46584df3940a 0x162c75a4f87870a 0xeac68083a71f0e) (w 0x12f44e98a549f0f 0xc4c7dc865893a7 0xe9c1cb830d062a 0x166456a83ab059a)) (q (w 0x295425e81bb13a6 0x162c2c18f87153a 0x69c0208a051be6 0x3da47ca831f1d9a) (w 0x21da18fc1a70082 0xf241e685bd0912 0x28167338f9a93a7 0x21a26f9c7a91be9))) (q (q (w 0x374443088b30b06 0x1a2c4d34df59c26 0x162c6834f87918a 0x197429e83569f2b) (w 0x3ad47338e170f52 0x2a541d58d650b1e 0x3ad67ca83a706e2 0x160c4fe82491165)) (q (w 0x2d6c1d383711d6a 0xeac7ca8d65152a 0x69c766831f13ce 0x1e8456e431f8082) (w 0x1047b4831e9d6b 0x3ee4686431f834e 0xe9c18683130cb2 0x3b62189c0411e22)))) (q (q (q (w 0xc4c7808b49059a 0x69c0208f690756 0xc4e18f88b71d9a 0x34d459e81391045) (w 0xb7c19380fd01ee 0xc7e1158343067e 0x34d4686c0fd0651 0x1c6414b8087045a)) (q (w 0x34a4128831f0e56 0x3bbc5ae8eb112f2 0xa941d3838706b2 0x3f467a431f8756) (w 0x2d2412083290e33 0x2cf2395c3ab063e 0x396a59ec22b0026 0x1b225f9c10117e6))) (q (q (w 0x198448dc6711236 0x3b3453b8b3c9d9b 0x1dfc1288ad294ef 0x88411282dc95a7) (w 0x69c7b4872a9d9b 0x2fb2395c0410626 0x3afc1d54f0183ee 0x3e6e0208f01034e)) (q (w 0x32fe7d58cbf0f85 0x69c1d187190611 0x1cac78089d3167a 0xc4c7cd82d5059e) (w 0x3afc1d343098082 0x1040d38f010612 0x315422d8eb48613 0x25e4445825112fa))))) (q (q (q (q (w 0x34047c48b3d1d62 0xe9c14283591692 0x1c660fb83ab054a 0x33bc684845b15b9) (w 0x1ca41a18cef15ce 0x315414b87a10e2e 0x3f47d18a1104a2 0xe5c0c3822d1c12)) (q (w 0xd6414282a50e32 0x69c0fb83a70756 0xc2439580410626 0x1c6612083288e2f) (w 0x79407e83ab177a 0xc2438b8cf50e57 0xc260208313034e 0x3e3c16a89d30655))) (q (q (w 0x3f46b283ab177e 0x1ec2195cf0103ca 0x29341678fb105ce 0x198238bc3751b1a) (w 0x397c12283290202 0x2aac1b78df5167a 0xeac43083a5024e 0x2b7678089d316b6)) (q (w 0xb547348e591679 0x1c5c4e98add059e 0x1041898f010656 0x3df4020432b8612) (w 0xd245a547178612 0x3f439583a7064e 0x116c55a4add83ca 0x3ac4411897d0ab6)))) (q (q (q (w 0xa9459e888b12f2 0xe9c1d5835906e2 0x2d6c0fb8b491aca 0x2efe2c189589697) (w 0x342649b82af0fa5 0x1c5c56e8b4b19e9 0xc4c0d383090656 0x3c0467043098082)) (q (w 0xeaa195c041034e 0x19044b747179ed2 0x1eec2f38bf50d6a 0x25cc62a85fd0f1a) (w 0x3b6418f8359061a 0x7dc5a482cd074e 0x234c38b82a504a2 0x25b40208ce112d6))) (q (q (w 0x69c189892d0656 0x160c54e431f8612 0x250422f89a9156a 0x25cc09381f706b2) (w 0x2d6c6c683ab074a 0x359476c45e78082 0x3d8c0fb8b49059a 0xc7c56e88450bce)) (q (w 0x24b44b5832b12da 0xc2602083130612 0x399c189c5bf1e69 0x3e5467a431f9dc6) (w 0xcae02081a71e02 0x4c0078f451d59 0x3cd42df86bf0012 0xa145a48ddf1f4a)))))) (q (q (q (q (q (w 0x1041d383830756 0x69c1848f9519ea 0x38f42df8e168bcf 0x3d84320ce671e6a) (w 0xc5438187388e2f 0xc246838717074e 0x69c1d583a7050a 0x3e542f3832b0082)) (q (w 0x1c5e0dd8b308bcf 0x18e22f3c5e719f1 0xabc67d472f8e5e 0x69c7b485e6855f) (w 0x1ec42a45e78082 0x3d8c42247398fd2 0x26a60e287d28f1b 0x35947718e671c19))) (q (q (w 0x22ca56ec1e50b0e 0x385a5a5ce671c1a 0x2fd67338ca91c1a 0x2b7462ac371074d) (w 0x3e646c84add83ca 0x39c267dc36f06e2 0x300c12e83bd0a7e 0xe9c1d281f705ba)) (q (w 0xc245ad8add19f6 0xcac2f38041034e 0x179e2ad8d828657 0x3e5467dcded19e9) (w 0xcae02081a70656 0xc9c142830d063d 0x79407e83ab074e 0x399c18987a89beb)))) (q (q (q (w 0x37d47808d168627 0x383602083090656 0x2cf20dbc1b71041 0xe0c7d288910b7e) (w 0x39661868b569123 0x37d42c788910c82 0x383402083090656 0xc341894641850a)) (q (w 0xc2414286411cb6 0x3dc10543138656 0x19061938325173a 0xcac6fa83131751) (w 0xc4e0d380410612 0x2e2a448cf41119d 0xc240d38df50626 0x2d5a189c0410656))) (q (q (w 0x399c2df85f5068e 0x2e2e1b78371167a 0x2d2c12e8e710779 0x2d2e2c78e5b05ce) (w 0x29746e688a114fd 0x49a450cb9d06a6 0xb9c7348869149a 0x300c29f83bc9753)) (q (w 0x2d2c2c188a11752 0x2b745c583a7074a 0xc241898a9716b6 0x1caa184c0410656) (w 0x33ec6f68f6f05aa 0x10419581a70612 0xc242c48d068613 0xcae0fb8a3e8627))))) (q (q (q (q (w 0x359a395c0791089 0x3caa56ec2250ce2 0x22ca093c1f7024e 0x35941d583a7050a) (w 0xdc47934b4b952a 0x37642c48a529717 0xe0c59e4ba98b1a 0x2dbc3e64c03870e)) (q (w 0x33ee33180790f82 0x16347808cbf034e 0x1041848ba916ba 0x3fc52e87489753) (w 0x2ea454b8e7d1cd2 0xe941678dd90b12 0x16145ae84291806 0x3e4402083130612))) (q (q (w 0xb3c59e891b1bb2 0x2d742148c03074a 0x162418980410b0a 0x29740b647498612) (w 0x3acc6ca491b86a6 0x1645c84ba997d2 0x39e452986631723 0x7dc0d98ba90cfa)) (q (w 0x1b2c3638543074e 0x69c5ae84291806 0x9f4766858d0b12 0x1d241d282dd0512) (w 0x10a460183a703ee 0xc4c184858516ba 0xe9c0fb8f2d0082 0x10a42c685891806)))) (q (q (q (w 0x1614020831316ba 0x162468247498612 0x32fc67d4ba98b1a 0x1ab4092832897d3) (w 0x36341d382490482 0x37b45ae8be906ea 0x2fa62c68be899f7 0x2a5c1ba80910cc1)) (q (w 0x16245d48cfb17d2 0x16345ae8ded0b0a 0xc2402083130e92 0x1d246f68f2d034e) (w 0x104184858d0b12 0x300c19583a68123 0x2d742c288450852 0x24444d80410626))) (q (q (w 0x28fa195c3090b1a 0x211419587499bda 0x1634048889b0082 0x16247c240918612) (w 0x226e5d483088657 0xf3c54a888f0cc1 0xe1459e8e670b82 0x61a51fcd011646)) (q (w 0xb3459e8b5d8472 0x32fc1d583a70826 0x16242c68a3f0366 0x16140208313152a) (w 0xd9c6d044138612 0x20a446d8be98032 0x268443e897b1232 0x21ac4838be89233))))))))) (q (q (q (q (q (q (q (q (w 0x234440f896312aa 0x250c5f488ce99f7 0x20744a888671206 0x226c2098cfb1722) (w 0x16241898a3f153a 0xc242c280910082 0x104c0938b4a8827 0xc4c048858d147e)) (q (w 0x10418485890b0a 0x49e2c489b28123 0x2ea2048c0910612 0x2446f68589014e) (w 0x3b62048c3090082 0x340459183850e92 0xb345ae8ed8814f 0x7dc76283ab074e))) (q (q (w 0x211405380790fb2 0x16340d380910626 0x21143a480410612 0xc242c681a70122) (w 0x2c2436440418082 0x23da053c6770123 0x1fda184c80703b2 0x1fb2189c1c70382)) (q (w 0x1fca209c1c703b2 0x2c247b647499da6 0x1a4c479489b8cd2 0x2d2e2c4879c947f) (w 0x226c7bb868f1c5d 0x16242c882930082 0x2d761c483a703e2 0x31c45f4c1f1074d)))) (q (q (q (w 0x2fa2638c3890d12 0x2fa66388f770712 0x31c60098e671f65 0x4c007800910d9) (w 0x16245ae8be89b2b 0x1a3c44d885096bb 0x1045ae884114a6 0xe242c485910526)) (q (w 0x2a463498a9096bb 0x27c2298b2f1122 0x4341e5800500e6 0x149c0ff82f501c6) (w 0x92c1d583250652 0x3adc44f8d7f07ee 0x2cac27a8d5d0cd2 0x300c1ba83870706))) (q (q (w 0x2cf25f4cdd90b22 0x7fc16982cd014e 0x16445f483a5074e 0x2584549882c97d3) (w 0x3eb43448f709b43 0x12e402f817a9b9b 0x1b9c3b2849f0776 0x1e403f86d30006)) (q (w 0x165c59b877f0df2 0x1045f489b280bf 0x5ee2c884290526 0xd4c52e8e51064d) (w 0xe941d381ff1cee 0x2d742c4817a8777 0x5ee2c48d050b0a 0x12e60e081bb0fd5))))) (q (q (q (q (w 0x12e43f681cd101d 0x1045ae817b0973 0x7fa0bdc5910526 0x1b4e1d383a505b2) (w 0x2d2a30dc97d0c35 0x3b447b9417b82f6 0xc9c72b88a08dcf 0x2fa2450c3a51cee)) (q (w 0xa4c02086e71baa 0xbcc33046e78b22 0x1fec283893a9697 0x17a5f4c08716bb) (w 0x152c34280e501ce 0x3ac4757826f1526 0x23fc40d893b19de 0x1043fd84d710c6))) (q (q (w 0x24ea02fc5910526 0x15e604380e78af2 0x1b24363850919a9 0xb4c59e86770d56) (w 0xe9c1d281ff059a 0x24e266ac5830852 0x21c6fac9330d1a 0x13a419482451d6e)) (q (w 0xdd41c18c031656 0x160c214857919aa 0x164414980410dce 0x1b1c33888348dcf) (w 0x1de454d862d0bf6 0x1043f685070b36 0x33540534e0d8b22 0xb4c69a8e0d10a6)))) (q (q (q (w 0x7fc1528e1d059a 0x1b4c1d383a5109e 0x1bda053c5910082 0x31142c74cd58dce) (w 0x2d0419485fb09d2 0x3adc2e482450bb2 0x1de43468a9b10a2 0x13d4425845b0b36)) (q (w 0x33546ec8b2b109e 0x29c6c883831806 0x1b9c424883f107a 0x10425c85910526) (w 0x3652053c5910526 0x141c46f46e792ae 0x1f9c28387be9807 0x165c2cc8b5d08ba))) (q (q (w 0xe9c0f88cf499ab 0x347405383891b2b 0xb3477d40a782f6 0x28140098d2082f7) (w 0x328a68ec58b10d2 0x1f43ea8bff1136 0x10a468e838702f6 0x164414980411c4e)) (q (w 0x17c25ffc58b0b0e 0x24a41c38c8b1136 0xa4c0208bff1d62 0x17c62c6858b0b22) (w 0x79c7668dd914ed 0x8941c183a5074e 0x17c62c582930be2 0xe9c1d281ad0e31)))))) (q (q (q (q (q (w 0x233c57f83409137 0x2ffe2c589b294ef 0x24a2651c1e71691 0x1dc02d4c8b9916) (w 0x233c57f87d50a96 0x207443389031286 0x1724157405b8ffa 0x1a4c75b898d0fbe)) (q (w 0xa4c020805b1aba 0x2a3a02dcfa10b22 0x24dc684893318a2 0x1be454d805b0fa6) (w 0x2b542cd877f0ef2 0x8f42c38bff1bb2 0x226c1ba83591c4e 0x162c2c685f11946))) (q (q (w 0x13d45958da880b7 0x88444d837500b6 0xa4c020858b0be2 0x75c3ea405b8b22) (w 0x1f7419742af8ffa 0x1fac0eb87c09287 0x7347744c519db6 0x328c6284d098fde)) (q (w 0x10402d85f11c4e 0x37a02dc5910526 0x162c3ce45f1817a 0x16e053805b1a3b) (w 0x33cc2c48f770655 0x34862c488cc814f 0x16244344e0d949e 0x34844674e1d9d62)))) (q (q (q (w 0x48626b81209a43 0x38be26b858f0656 0x3ab64068507134d 0x20fa759c0870ded) (w 0x16442c78eb300be 0x1e4021405f8a56 0x25444338903103a 0x16241958d210ffa)) (q (w 0x2a7414980410896 0x165c02f852b0b22 0x17e2958591153a 0x1fd275acbe90ded) (w 0x162475a4c039806 0x164414980411b52 0x3afe75789289d6b 0x135c66f46298c52))) (q (q (w 0x36a42c18d4899bf 0x3cec4a84ec58b22 0x3b462c88a9d0b06 0x18a42c28589127d) (w 0x1fec6778b128c53 0x207c07587169da7 0x3b4c2c287ff11a2 0x1dfc3828cdf182e)) (q (w 0x164414980410c52 0x2b9c0438f5c99bf 0x206c2ad893c95cf 0x29a573cae71db7) (w 0x2c4c3df40a799e2 0x27c40a68cf180f2 0x164471780a693e3 0x27c468140a78a56))))) (q (q (q (q (w 0x33d42c489f19e56 0xa4c020877f0e0a 0x15246ff4e2f8b22 0x2cf2771c59b0b2e) (w 0x2a5416784850622 0x4440914ee98d56 0x1efa088c52b0b2e 0x3ba4403880d0c0e)) (q (w 0x3cac08884f509fa 0x29c7178cf50b12 0x4462c882930082 0x3654717c6630ce9) (w 0xe9c0d981f10222 0x156c4144111874a 0x21c76d4f019342 0x21c6da4f278b2e))) (q (q (w 0x104793cf271e5b 0x3cee26b85910526 0x20fc4278f5d1b05 0x3cec3144f4190aa) (w 0x2c1449f4f3b9e82 0x16142c487ff153a 0x164414980411e76 0x3cee0438ed2960b)) (q (w 0xa4c0208d030e0a 0x2a7467d4f618b22 0x3d842c2867519f7 0x2c143bf8cdf0c52) (w 0x13f43f64b058b22 0xc445ab4f619722 0x3ad478e86ab167a 0x3514149859709ea)))) (q (q (q (w 0x24f443180429ec7 0x34d27b4c0871036 0x3da442a880f0196 0x2844770852f0762) (w 0x28643bb8d451af6 0x32c70e4f698eea 0x34844a8881d1122 0x32a690cd451722)) (q (w 0x20e44078d351dc2 0x112c2c48d2110aa 0x35147b187771ed2 0x7fc04482cd160a) (w 0xe940d981110da6 0x16441498041074e 0x34c42bb8d2e8223 0x166c2cb8ad50b0a))) (q (q (w 0x3a3c21083dc8aef 0x193c2938e99078a 0x26cc35486ad0996 0x1624086800504d2) (w 0x36f40608cf50b0a 0x9041248329064a 0x87c1d282d305aa 0xa4c02081110442)) (q (w 0x116c4be41118b22 0x165c54e8edb1142 0xe9c0f885910b36 0xeea1eec3a505b2) (w 0x3b1478e84cb9142 0x33d40f883dd09ea 0x4442c882930082 0x152475643dd874e))))))) (q (q (q (q (q (q (w 0x360c4be46d399aa 0xb646a283bb1262 0xf742958cf503e2 0x4442c882930082) (w 0x2a0a1eec3a5074e 0x22867348c2d02b2 0x7c42bb82cf0dce 0x1ffc49f83bb09fa)) (q (w 0xe9c2c889571212 0x2284445497d874a 0x36a2450c989124e 0x15242cb84f51dd2) (w 0xe942c882cf1142 0x203427e89509143 0x1a041e385dc960b 0x374c6d482f30d56))) (q (q (w 0xb742bb8a5909ea 0xe9c0ff88a11d9a 0x16142c4897d074a 0xa4c020811107ba) (w 0x369c4a248a18b22 0x7c46a283bb0b2e 0x16142c4897d1142 0xa4c02083a707ba)) (q (w 0x186a1eec1110b22 0x3b8a450c2cd05b2 0x10426546d38da6 0x24c2265c3a703e2) (w 0xa4c2658849010e 0x7c433144cb99ea 0x10433a89570776 0x24c62c283a70526)))) (q (q (q (w 0x5641938b9d0219 0x1f724abcc2d05ce 0xb3c59e8dcb00f2 0x3cac6788f4292fb) (w 0xb7452c8af9026e 0x1040ff895712fa 0x25124abc5910526 0x212440188231742)) (q (w 0x24c44ab81f10776 0xe9426585850b12 0x16441498041074e 0x156449d43bb8e0a) (w 0x1fec0758ebe8997 0x1dfa2acc1a9010e 0xeee08883dd0776 0x3a9467a85890cc1))) (q (q (w 0xb4c1208249180a 0x4441dd8221074a 0xeee0d983a68223 0x3b6c2cb41118222) (w 0x179c40343dd9b6a 0x3b446c145e78fd6 0x2c142f384fd1296 0x1042c18f268bcf)) (q (w 0x33ea401c5910526 0x200e40189318b22 0x21547a08f5d16c5 0x3cec68148039006) (w 0x200c3bf87050c52 0xe142c882930082 0x18a6088828d050a 0x1fc04180ad0dad))))) (q (q (q (q (w 0x140c00c87170e96 0x23fc466881b01aa 0x24f449787fb10c6 0x3d0448c8d8308c2) (w 0x166422983e70c72 0x164414980410b2e 0x2a7c7d1407f9a8a 0xd0c298825107fe)) (q (w 0x1b8450c8a111dc2 0x351403f877f0eea 0xe14142828d0c52 0xa4c54a8e59167a) (w 0x165a03fc11106b2 0x104041cec515ce 0x165a230c5910526 0x11862308d451d6a))) (q (q (w 0x28444e08eb3107d 0x11843bf8cdf0e0a 0xe04186832701c6 0x337c04144618222) (w 0x20e2c882930082 0x3ad42c784d700bd 0x3d4c1c280830a56 0x4442c8807f08c2)) (q (w 0x1614498867480ff 0x4441498e588107 0x2704089817c88c3 0x1ff4467881d1122) (w 0x164414980411ec2 0x1fb427e88408c53 0x1adc3dd86f90c52 0x2c1435580d50cbe)))) (q (q (q (w 0xa4c020859709ea 0x18a608883590b22 0x240c46780431039 0x2e443fe895110ce) (w 0x10e2c882930082 0x1df402e84b70e3d 0x203c35b889d18d6 0x10c42a87ed1072)) (q (w 0x1be43708a191482 0x18a43bf87750eee 0x20c1d581ff0112 0x2cf41c28285153a) (w 0x10418d869b152a 0x4441ac85910526 0x118403f85850b12 0x2a7466f85968087))) (q (q (w 0x20e2c886e7070a 0x17a090c1211e99 0x20c0908a9d1722 0x1184021832b1b52) (w 0x10403f85850b12 0x10e08885910526 0x156c2838ea31301 0x17044118cdb1602)) (q (w 0x2cf444587ef1cce 0x10c1b7837306e2 0xd642c882930082 0x1a1477840438222) (w 0xe140e087ee80bf 0x10c25c83811b86 0x4442c882930082 0xb4c0f883aa8087)))))) (q (q (q (q (q (w 0x15dc229866480ff 0x13a46f740838b36 0x33d2090c6ab0d52 0x352230c04300fe) (w 0x1dd40418b050a92 0x10471789f1136e 0x20e2c485910526 0x20c19580a70cc5)) (q (w 0xd641b9807f08c2 0x3a92041c0430222 0x8841208249180a 0x114c3328f00814f) (w 0xf742cb859b08b6 0xf766028d5c8657 0x118635b865f1afe 0x10bc56b8ae71b3e))) (q (q (w 0x1c145208559026e 0x104195877f0eee 0x364411183590526 0x87c1108083072e) (w 0x160c08885910086 0xa4c02085831e5a 0x88404183971b22 0x4442c88043043e)) (q (w 0x10be043892a8657 0x20c1cb8d910656 0x444021821f0442 0x24f4558899a8657) (w 0x1bf406a8a6f105e 0x4ec40d45599a8a 0x339c2ac81a9010e 0x38c1a383491b12)))) (q (q (q (w 0x19941228329064a 0x166427a84530d5a 0xe5c6c883590b2e 0x3514088821f0442) (w 0x14ac2c781210106 0xd2602185910656 0xee41db8b151d49 0x87c1108ad70baa)) (q (w 0x1adc66e45598446 0x197c1a487771482 0x14ac6a2858f0242 0xe5c6c883590656) (w 0x10c10f82210106 0x46a090c1110b22 0x290423040298052 0x24fc27e85970eee))) (q (q (w 0xa4c02089630ffe 0xf7208dc591153a 0xcae2c88dd3048a 0x20344a88ba1105d) (w 0x1ddc3828a4108c2 0x46c19585970efe 0x4842c28589153a 0xd6414980410ab2)) (q (w 0x88404183971b22 0x4442c88043043e 0x46c2c189b28237 0x368454985648243) (w 0x9141948c0501c6 0x1adc35c85fb163e 0x2a742cb87771482 0x36442178cdd0b22))))) (q (q (q (q (w 0x10c10f8221072e 0xd6408d80830242 0xa4c0208be90222 0x87c11083971b22) (w 0x164408d81110086 0x116c4df432b8106 0x16641eecb5d0693 0x2de2230c5910b2e)) (q (w 0x206c265813b05e6 0x1ddc2178cdd010e 0x48454e832b08c2 0x36441ac82930082) (w 0x87c1108083072e 0x46c08885910086 0x1fb2041c11b024e 0x1efa088c1c503ae))) (q (q (w 0x44608887c30382 0x10c04184b900fe 0x10e2c882930082 0xe9c71483851679) (w 0x2cf2041c1e1152a 0xe14450831f13a6 0xe9c71483ab06e6 0xa4c31381e10b1a)) (q (w 0x78450980430b22 0x20c5ff411b8086 0x399449f41218086 0xc7e3498992824f) (w 0x49c7bc832b92a2 0x26cc217c6a90cbe 0x374c2bb87771482 0x328c1d583590492)))) (q (q (q (w 0x78408d81211136 0x161c2c882930082 0x357208dc0430b16 0xb3c1938b3d05d6) (w 0x162c1d383a5035a 0x79c2444121952a 0xe5c14283ab0c72 0x41c293830d0796)) (q (w 0x17ec35586a907ee 0xd6435b86b90cbe 0xd0416f8106859f 0xb3c470882f0286) (w 0x2904093812106b2 0x165c3bf87770dc2 0x16342c582930082 0x161c2c8811b153a))) (q (q (w 0x13f440241218086 0x1b8453b86930997 0xd6416782df0f76 0x2c1477483a5020e) (w 0xa4c020812109ea 0x46c54e858d0b16 0x41e02185870b22 0xc9c1b781ad074d)) (q (w 0x41c72a8e69167a 0x10a083c043152a 0x209a083c10717fe 0x3b04128899b0efa) (w 0x4846f38e988243 0x3c3416f82971abe 0xa941948327045a 0xe9c1d281ad03ce)))))))) (q (q (q (q (q (q (w 0x1daa14bc58d0b0e 0x162c2c38c491936 0x3b04090833e859f 0x4846f38f348243) (w 0xca419382df1abe 0xa341d581ad03ce 0x2e8c1678b3d050a 0x2a542c685870526)) (q (w 0x1b8414b8d5d06b2 0x162c2cb877f0e36 0x41c2c8811b153a 0x1f8a090c0430b0e) (w 0x79c152807d15aa 0x1adc1ac83a7074a 0x1de43bb8a9b1482 0x1aac2e485e70cbe))) (q (q (w 0x13d46e98db5160a 0x162c14980410242 0x161c2c8811b153a 0x486021858d020e) (w 0xa5e1b783711679 0x6ac0f38af905b9 0x48414b83a7074a 0x41c0218293152a)) (q (w 0x1c9a083c04317fe 0x6b4194832705e6 0x8842ac80a70756 0x59463041218446) (w 0x2e8c1798e7b1a9e 0x226c1cb81210cc2 0x46c0838221043e 0x41e021858b0b0e)))) (q (q (q (w 0x7343fe868f1011 0xe5c70f82cf1e2a 0x20c1d383ab050a 0x16441498041152a) (w 0x10c08381b30b16 0x1fec0e6881a8107 0x1ffc2a4880c8237 0x1f9a090cd3103ae)) (q (w 0xabc344880b03ae 0x162c04189b2852f 0x73441140838086 0xdc4167cd090fde) (w 0x20c1dd837306de 0x41c2c882930082 0x1ddc520842e8107 0x2b546e98595052e))) (q (q (w 0xd6409082d50492 0x20c44d8ca30756 0x162c2c681070366 0xa4c02080430b0e) (w 0x61c6de40438b22 0x24f475c86b88107 0x67c26880de820f 0x10c51f42978332)) (q (w 0x16c02182ab00b6 0x10e02d80431a3a 0x2f7202dccdb0f51 0x1ea453642ab83e2) (w 0x32442ec852685ab 0x10a1ddceb714ae 0x7c4219442f8736 0xe9414381a08867))))) (q (q (q (q (w 0x1a1c4bb44d1870a 0x15963d48e450ab3 0x34c44b18d491461 0x2822bbccd50da6) (w 0x5344b145e783e2 0x10f42b8462991c2 0x19960f888828cc7 0x19d646b868711bd)) (q (w 0x1c6e082810b0421 0x1f8e3428687131d 0x1f9a401c38517d5 0x11743f248238d0e) (w 0x6441648279272 0x24844428983134e 0x26444d1486791be 0x2da2448c7e31107))) (q (q (w 0x307244eca951caa 0x3a942ee83c707ee 0x2632450cb5705ce 0x2473549198d1a) (w 0x1952490c00f0456 0x24c63348a5709ca 0xe924abc3871689 0x25f61928b570482)) (q (w 0x39a24c8c31105f9 0x363419383290482 0xd024dfc375149a 0x4c6d149d39dc2) (w 0x1f74680832e93e3 0xb72197c1c51f56 0x3dc58b42dd8512 0x3b3418a83a48fbb)))) (q (q (q (w 0x26d634389b49463 0x29de40586871009 0x2a4e41681bb10cd 0x2b9e5ab8e111b79) (w 0x1f9a58bc68d1009 0x2d1649d8b1f80f6 0x2d8e59889c1103d 0x56a5b4c2cd0141)) (q (w 0x1a4c4a44b9184ce 0x1f44994ba19316 0x2b6c4ae4bdd8fbe 0x2634349894a97d3) (w 0x2094349881c97d7 0x1fd427e88ce97ff 0x1fac27e881c983b 0x337e343898a98c3))) (q (q (w 0x33c64d386871325 0x187c30e843f1e51 0x256434389608c3b 0x2841fa803a8c3f) (w 0xe1453a43f58136 0x33ee1258e5294eb 0x26b2129c28f04a5 0x57413549ad8526)) (q (w 0x10ce219804884d7 0x390a681c0111c91 0x77407a4d0992ee 0x34763588f5c81eb) (w 0x1212690c0c11cad 0x384c54544858baa 0x16d62da87829517 0x10c23c1c5b70f25)))))) (q (q (q (q (q (w 0x6ec00c44318b6e 0x78e0f186188033 0x1c9a2abc2270aad 0x88472f45b7952a) (w 0x1c9e10f8eca8c33 0x2b5a3b4ca950ed1 0x384c19147939bb2 0x2b5e00a8d028647)) (q (w 0x3dd2595c2211655 0xb442ab4d039c26 0x1bb60e986ec8aaf 0x123a3c9c2230f25) (w 0x2dac5c8448f878e 0x267c343898c9723 0x5ee1b8817a9a5f 0x323a6a4c2831c2d))) (q (q (w 0x1a1c3ef4c8f8286 0x10bc5244d5f8fce 0x367e0758b309b23 0x20a26d0c3b70ca9) (w 0x2b126d1c84f036a 0x10bc7254da7885e 0x2400789f09ba7 0xdbc053822b00b6)) (q (w 0x29e1428a950d36 0xc3418a84850d51 0x20940a18958890b 0xc941a3829a93e3) (w 0x3846178820e9bcf 0x24ca70ec07b0fd1 0x1a1c7764e1f80f6 0x213c6cf88289c5f)))) (q (q (q (w 0x29ac0d34829900e 0x39265208c729c87 0x32fc3ec81b71089 0x69c16483aa836f) (w 0x20946cf884a9ca7 0x395e4a388d7100a 0x20a64a5882911b5 0x201a4a5c3851471)) (q (w 0x10bc78148079b46 0x25a434389709473 0x396603d87de9b47 0x273251cca39034d) (w 0x34c22e7c5cf0b9a 0x219c4b849cd88d2 0x397e343896890cf 0x28641a08b9f18d5))) (q (q (w 0x8845064c6b938e 0x399615d83a4941b 0x252c7764e6b870a 0x3afe06586fc9d6b) (w 0x1812765c3671ed5 0x154471b46058e0a 0x2e9e5d38b569c6f 0x20fa4eec2df13b9)) (q (w 0x365c3ec4ee39da6 0x3c060f88e589dd3 0x1ea2786c1f1163d 0x286c6c94f159b76) (w 0x3c9e0a1854b1b06 0x3ca64258b311049 0xd42796c2f11d39 0x3cd673483250532))))) (q (q (q (w 0x56a79dc2f51d39 0x37143a74af395e6 0x3d0e1068e3c9e83 0x874033815f052d) (w 0xa7c14083f482bf 0xc4c209883a9e9b 0x27c03082009ea7 0x75c3e74f5d8146)) (q (w 0x28c0c8809e9ec3 0x3da634389ba9ec7 0x2fbe2a48bef1ef1 0x2827b7c68711e5) (w 0xdf47534f7180c2 0x96c7534f7386aa 0xbc4106425b9ee6 0x2f82753c35506a6))) (q (q (w 0x1c541cf4be18202 0x3d867b087f68e2b 0x3dce06b81eb0255 0x1062451c8a31075) (w 0x1a84317441984ca 0x128432c46a18742 0x74c0e3880e9eeb 0x71c41f48a39146)) (q (w 0x71c4254f7791ce 0x3e163438f7d91e6 0x217e42f81c70e61 0x18bc1ae835b0b9d) (w 0x1cd43808a9b073e 0x35b936e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,2535548817783202240660741470543901),(20,381160117260342301880228378392609048100870),(26,7822338328240803946633),(32,15033811097),(33,100611824025647),(36,117660630597718),(44,29319845736439718850330655),(45,810746350761476216),(46,703177750965524787600633831443),(47,1089970077414260857),(50,1058470169930997930),(63,106114214764689),(65,1089975026156232870),(72,76473745668175471400419480),(83,76171513983568989845381297),(85,1139547611096924190),(88,52174511276858908223245567086349860904),(89,1683603422718953213516427619811334),(91,127242468005662085500534803),(101,8458230324886023307713366859161626),(102,1012654900665982928595003260938),(106,86749614598901636551639072),(115,16644685902),(118,15033688160),(121,10551929453568162258970),(122,87421711753363),(129,100617461948563),(131,940910601039015841510602686524),(136,711652313672720417),(140,10604142622),(141,7600761203479598972961),(144,76170370100764090078830625),(145,9298140884736309698590),(147,14631485530),(148,16644759582),(159,1121528814205796553),(167,100061598367774),(168,1825612478804273427332050008104978),(169,8966135553199758000274),(173,873798942822842502),(175,36391551637595043261283717482605068422),(181,6973675491067398676618),(183,981886983952629915),(184,64080595611984007657504902),(189,869297544030838929),(195,103916131229862),(211,1425454),(219,1008893188419747873),(241,58639654547857849170731153),(260,282280554095039643588122443794),(261,873790146729820294),(262,873792345753075846),(263,873796743799586950),(264,124804368777350),(267,11419319741546961422224856298497859665496098856992),(268,14905419600110310195234),(269,873791246241448070),(270,873793445264703622),(277,107214464712872),(283,100067236446375),(284,95668787273862),(285,100066833784966),(297,138554573168781),(301,76472970648196653763477643),(308,837765199746654346),(309,102815948316811),(310,1053944579131490442),(314,6715331001493094449206),(331,465519862336850895076083253388),(339,16242098358),(340,123709420126238),(341,1085473625686122641),(343,7895891089862395871265),(359,54408008319310178454085665),(362,626472924476817994559859818664),(365,594274090083935937877033230476),(366,8855504605810728960144),(370,11289920813158069854226),(380,837769598330101906),(381,5111677298568978037444087913127968),(382,1089973376486105234),(387,15034138720),(388,8855301930079440609313),(389,517249969341432039186687935647780430217282),(393,864774697848676383),(399,16912449623),(401,76171514199765411928866988),(405,16913186940),(407,477896845173195353846318374943),(408,1116998270905163831),(414,1094478076094898330),(420,614090803299551439597974724687),(421,1058458625931436205),(429,26216945751939740300780551935304179265296927047712),(436,114859759342597481028821024),(457,1135012671898730652),(458,37783211944482009084559392),(470,12027736550504451858438),(471,57491443542417847953778846112267059206),(477,626472924476808986263375126680),(478,129206173704365),(489,8966176081197418266670),(493,827043686533867342118183862342),(494,614090803299794664214959431761),(496,117661570236615),(497,113263121064070),(498,6493974576207536152712),(500,20771479611373918284407259527203119136),(501,125732122559049518329413640),(502,132506990485703),(506,53198934889711963091337350),(512,14942159955973048975366),(515,26296350451642499535708185),(516,71031550063315563897413778),(517,12175328513094859710474),(518,13282196222757367775272),(520,14020646961053199835196),(521,711652310518341665),(522,131957033336999),(524,1058470171944280203),(525,1053962173398221003),(526,981897982156300426),(527,76472675437228434505547921),(528,1053962173263995018),(529,1053962173398212746),(531,1630361895557636173),(532,1139536614840287388),(533,1504253408134668358),(534,517249969260297448407461202620828797698114),(535,106115153797167),(536,307042076882487431396084695084),(537,963872585375948886),(559,8265069165717538734161),(560,871584749913088801011032358944),(562,7896048723000072126550),(567,118209714184223),(569,6678442016945168629896),(573,8412728724089973784721),(574,12886392896),(575,8892357587952331268290),(576,66497377218441109954527372),(578,75264524470952838343073969),(581,1080981022584717456),(582,1080987069898670224),(583,1008923428546789520),(584,1080987070167130256),(587,309514329630174497402702397472),(591,12470512451469814947858),(594,1121530463943147702),(597,981902380739747986),(598,981886983952621703),(599,1089990970819895442),(600,1089990970954113170),(601,123157516910679),(604,711654513232846881),(606,136351656935452),(613,684603224963620951),(616,8117436682278578372756),(626,119861331779735),(640,1008923974476701785),(645,8412692696941886718105),(648,123709622239385),(650,29319845722916825407553568),(656,9335016373882610393174),(668,15033327712),(681,8892357580805304238225),(682,123314123386407213708361757),(683,9187564032778806075537),(684,1876089),(686,9335079443522806939842),(687,7674768869354546372753),(690,1116991675648278696),(698,1135030266232520860),(699,7140032177226632345236223594078240),(700,136353266655263),(718,2535581007247682056356713288040480),(728,9335174030106943537182),(729,1982691),(730,297137347494716228791800496162),(731,9298280542513843830951),(737,8892393620597372199057),(744,13724918087124272185396),(749,136355549880488),(750,131957033337000),(751,136355079848104),(755,7674714826158816501900),(760,954862089062776981),(770,15975560461407943393311),(771,106390084321065885076029457),(777,1058458625931321514),(778,1139547611231813799),(780,76171477315285562806427817),(781,1080962878159519856),(782,9298240007368015610001),(783,16644784218),(784,1080994218401956012),(785,76171219020335037466517712),(786,1135039063399170220),(788,9298140900131283918875),(789,9335151509912937783469),(798,7600770207383070752815),(800,873798944970449034),(806,5132051339918259620950751416254652),(816,16644980950),(817,9298167940976811344081),(818,106114483200145),(819,100616656593031),(826,16644522042),(830,9150688575525389566132),(831,626472622208523650349258932396),(832,1135041812513849524),(833,1135043461982617780),(844,11585037196439035723823),(847,37783396411922745173442592),(848,911220587444230069240163860512),(849,14362787926),(855,1121520015226888345),(861,8458074324795364698291946002014234),(871,14351864145614343323654),(872,106389936675052951844421657),(873,7140032177226189380179673486155808),(874,14647165183078376472610),(875,15089733908562725388294),(876,14794739135668052885538),(877,15089887040847405711394),(878,1445717610041507888),(879,3514655),(880,3547451),(881,309519165923766794971811274812),(882,3318025),(883,981883686357368922),(884,14499591248083033849922),(885,309517654212968340240143351840),(886,4612122915974116999197),(887,3547417),(888,702640713217089569),(890,3416349),(891,16644292638),(892,3547421),(893,3023135),(897,136905573982361),(898,3547423),(899,129207784546474),(900,2434136757675242934504849286643736),(901,124523196739434889154707464),(902,3187015),(903,3219763),(904,102816082608267),(905,963849490866495519),(906,19647258394225192691089440),(907,10551974491763392094230),(908,100617193595030),(909,1022435325195247754),(910,14942313105852063088706),(911,36272091640008663909163026),(913,3350845),(915,819751900950143110),(916,3416379),(917,1008893184392421393),(919,126039408962314107372666940),(920,711649014735487006),(921,80273610948710),(924,1134993977180651599),(926,3547457),(927,1089951383434608754),(928,136905507012789),(929,7600761173241754034209),(930,129205167055014),(931,702641815480746012),(932,12215058456),(933,15052993570294320398402),(934,1053922586415644778),(935,1917155),(936,136355885326525),(937,3187019),(939,3383631),(940,2842959),(941,3481935),(942,3514703),(945,282280555275775397087943393298),(947,3449175),(948,9298280542513843822759),(949,1121529911972389045),(951,3514715),(953,623996742093032376757084848328),(957,279807093454708262015361998880),(958,11585118278274758623261),(961,277331515939597768003812868140),(962,1860046026913169450),(963,3416427),(964,264948790484262715057731133471),(966,1008893187614048335),(969,9187564022883134308521),(970,11678310537),(972,1094475326913101992),(973,8855446014478036377647),(974,14362869824),(975,453113559839192391425502478367),(977,614091105974070521880817033386),(980,1026919683100868776),(981,86441553801713006451875865),(982,11806208973589243494429),(983,1085489020191482032),(984,8633923006042299809964),(986,111225787599529900205940815),(987,8707912655866718191784),(990,12765561280205473407007),(995,109411771653769707727052827),(996,1121529911972421813),(1006,100617461899411),(1009,1982585),(1015,810742502202212376),(1016,6494033124652764766344),(1025,8412584596254762442891),(1027,8855148809893817745441),(1032,34156139261156903793066016),(1036,133605831188693),(1041,136349106364432),(1043,8929151952371149709393),(1044,5801363422547628973613459480379424),(1049,133605831123122),(1050,133051511152670),(1067,1032515441575152628214060523546),(1068,819735405792378934),(1070,837749804301860922),(1071,58034269170230913495998497),(1072,106115422879917),(1074,927821796849270862),(1075,5111781306086415285293226949607455),(1076,963869287847886934),(1078,981864992377716826),(1080,1008886590141939808),(1081,1414228693312036890),(1083,9298244509318241714380),(1085,5132066196407620016681475903127746),(1087,37782916841612276182507549),(1089,16644980856),(1091,309519165813032273038830600224),(1092,1121529913449144499),(1093,1135006073687965820),(1095,9003105606939157643476),(1096,2031858),(1097,1094477526070575272),(1098,34156139369260888915304480),(1099,963865983540912159),(1101,869298094457823391),(1102,75264524470951738831388840),(1103,1139547611231813809),(1104,623997044361407767617895514280),(1105,864778000343506977),(1107,37783211921949166198521888),(1108,139104932790485),(1113,564566551271195428713596698780),(1117,1491031),(1164,16107069552),(1165,65893393987040002270527634),(1168,1026919682631073959),(1170,1008919576833032288),(1176,9335174031210079535255),(1185,810742502202146832),(1189,869290946961080477),(1195,1139544861915488429),(1212,1053941280395296874),(1214,869298094457897134),(1219,9150674997646566547539),(1224,1103514962096447634),(1236,7600707130046225326111),(1237,13429788191944845393964),(1238,1080969473349263407),(1239,12322934001327489499206),(1240,1026942225639678146),(1241,2031830),(1242,79172957757471),(1243,3383583),(1244,1445673074652561430),(1245,1117015863091576921),(1246,15839617219),(1247,9334921798841735151766),(1248,10551947470165694996502),(1249,12986944725439260139551),(1250,2892063),(1251,3383611),(1252,9298276039463033012434),(1253,1080943082252017745),(1254,76170370064718250629636177),(1255,86871083106351),(1256,1026940026280878283),(1257,94906506713487256108621874),(1258,8412670175645416308881),(1259,100617059246215),(1260,874061838917253948377129148448),(1261,8670739917045080899614),(1262,94907281256061970101428255),(1263,12282380311),(1264,1753209),(1265,16644489303),(1266,16644751542),(1267,2031798),(1268,1008911880251637793),(1269,8965991420966902775942),(1270,14630723674),(1271,109962371203209),(1272,981870487519322139),(1273,132502896615594),(1274,132506923163821),(1275,139104596893867),(1276,19647258443766438262210586),(1277,1139543212648366288),(1278,136904768675993),(1279,1139547611231568050),(1280,1139543212648317130),(1281,3121505),(1282,8966144539505473159327),(1283,1121530463808848073),(1284,963850593868234838),(1285,3514721),(1286,1089973376687399081),(1287,309514329630138468605683433504),(1288,927843788423381039),(1289,132504104542368),(1290,29319845686869884500394006),(1291,3121473),(1292,3383643),(1293,2892123),(1294,27808651491857247890653210),(1295,2580767),(1296,3121499),(1297,1134987379708313724),(1298,9298028310144358809756),(1299,9335079445721964413122),(1300,1139531664957218976),(1301,16980418780),(1302,136353267761230),(1303,76472675473257231524511897),(1304,9039985566143269421200),(1305,15033172055),(1306,117659959279646),(1307,96768768712843),(1308,8265069192660271874206),(1309,1139516820342284448),(1310,138552827887740),(1311,12885614656),(1312,3416445),(1313,1121529912374952103),(1314,1139543210836074669),(1315,67707852753721205614714937),(1316,136354475982944),(1317,14315123807345938333762),(1318,16980418748),(1319,136353804664890),(1320,136350045757470),(1321,136353804435486),(1322,136351656951838),(1323,139104933011672),(1324,106115422896301),(1325,16309330098),(1326,103366643826827),(1327,8597191663976556691608),(1328,1058448728581857446),(1329,1062978718233223343),(1330,136352328237120),(1331,136354475720800),(1332,1089950282311917599),(1333,132504104698031),(1334,1139547611231699122),(1335,3416411),(1336,9298028305192797995054),(1337,117661167575174),(1338,1085473624679514269),(1339,16644243480),(1340,1134992872366907451),(1341,837755299443515453),(1342,8929061886975671803965),(1343,783706608773414958),(1344,134156727959762),(1345,7158183480145871257746),(1346,8265123215508995563547),(1347,16309330130),(1348,102816149790859),(1349,1117025214578163880),(1350,106115154436265),(1351,16242098279),(1352,837756402579202075),(1353,623996740063539188497021026335),(1354,2040037),(1355,102816619372691),(1356,132505715417264),(1357,3481969),(1358,1135030266030686301),(1359,129206173802669),(1360,1135039063399211180),(1361,3383659),(1362,9298167906338033598497),(1363,6494024117452704669832),(1364,8966176069101918019757),(1365,9298244509318241452204),(1366,102816149790893),(1367,3579078226246335963158),(1368,104576031436796394391986205),(1369,9298276025712023183453),(1370,37783101309053563100954672),(1371,14429585455),(1372,76169447916702588443394204),(1373,8892357580805304344770),(1374,3121467),(1375,16644751446),(1376,129207784136843),(1377,129205167063215),(1378,1008893187614048303),(1379,3481963),(1380,12685009069),(1381,1139540462862196909),(1382,11745444009),(1383,1139544860908855477),(1384,96218610188433),(1385,13023883234188380749871),(1386,1080977169931051089),(1387,13087531094),(1388,837769598330101899),(1389,14020088508102268911676),(1390,9335147007963584495797),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,96768768565387),(1394,76171514199740671709274281),(1395,8929061901823508857000),(1396,9150670557827808493768),(1397,9187505493132019597506),(1398,7708108003858232444792497196466208),(1399,874060931337305936670510252112),(1400,136903694622889),(1401,71031550063315013537513606),(1402,1094477526070509718),(1403,1094477526070542490),(1404,106115422855322),(1405,139104060383445),(1406,1589803657770450970),(1407,8043744272225300602907),(1408,1099011914909311159),(1409,133597307232307),(1410,9298122867041077305433),(1411,1121530462063894697),(1412,9187577550176570228888),(1413,106114617319467),(1414,1085496716571312273),(1415,1292586425544015904),(1416,995398333932773533),(1417,10551929440923711389721),(1418,1094498968359362743),(1419,10201489432),(1420,2842911),(1421,16241942662),(1422,11806479192865420607517),(1423,1116971880478793759),(1424,13356005721448725102666),(1425,106115489833113),(1426,27808651491856696322809878),(1427,8412728726838417309849),(1428,104576031414278396255133725),(1429,9335174016363987919017),(1430,134702725243050),(1431,29319698112917294823981078),(1432,10551803340134145040406),(1433,104576695564622343550132250),(1434,1562802403186245664),(1435,29319845736440270149648410),(1436,716157013416132753),(1437,1116992773347090489),(1438,1026921332435419304),(1439,136905506873557),(1440,13577312604388730871887),(1441,8966176068551893532811),(1442,1117005966950203423),(1443,12987052816778924392473),(1444,106114214789265),(1445,1117010367882911923),(1446,97318457368710),(1447,139101174235293),(1448,1085496716772614289),(1449,9335174031210683146397),(1450,1873550777474809888),(1451,100617260744872),(1452,1562817797959811164),(1453,106115422724249),(1454,9150512885652569923662),(1455,1058448728715903115),(1456,309517654397557380915957006361),(1457,86446239585456102966550550),(1458,9187577559523492823249),(1459,73450914385104509913620614),(1460,7674714824509750386828),(1461,1135039063264878779),(1462,626472924218563573681246240962),(1463,29319808824921777947009053),(1464,1589832798117167152),(1465,123708011675801),(1466,132504104698025),(1467,97025484011582788202790944),(1468,1032515441575152628765896966170),(1469,13356163207),(1470,1094492919233421465),(1471,8412584592957033013420),(1472,1562802403186180128),(1473,116010759110803),(1474,1121529913046130869),(1475,14020088512500852293692),(1476,1139547611231781084),(1477,869297544030847121),(1478,133603213631638),(1479,12282150963),(1480,623994324019820524690239275142),(1481,4807475826508591366795195292188810),(1482,869297544366383261),(1483,11677196305),(1484,851278747542053002),(1485,4612203982417885093917),(1486,12282380423),(1487,134156726722611),(1488,15705227370),(1489,133602944999571),(1490,7932924206094562181166),(1491,100617260769454),(1492,1695774),(1493,117659422056494),(1494,37782510941182860168790047),(1495,8265136760399987286172),(1496,123616834470152191827386402),(1497,1139544860908806301),(1498,9298240006267967611082),(1499,846779546028187787),(1500,7674768860558251925640),(1501,1121528812326428817),(1502,8855306445777454497936),(1503,14429241434),(1504,73450582451812417874051225),(1505,297140974714950986839901093940),(1506,16711876725),(1507,12765709898993713274909),(1508,76473265980763713637466300),(1509,544757697290793403921059741836),(1510,7674642764716689203340),(1511,2434178864865468816020628893401122),(1512,29319845722916825407553565),(1513,1932097572630626384),(1514,9335079443521531822237),(1515,11806353092076122865689),(1516,14020088509751939129436),(1517,1558361479949549659),(1518,113259362172975),(1519,132506990485680),(1520,6752197464743073595478),(1521,1139544311555875029),(1522,1139544311555612853),(1523,869298093920854161),(1524,940906973449409311594649436220),(1525,16107880560),(1526,132504104468625),(1527,37783211944481459865616416),(1528,37783211944482009621430304),(1529,65289927314005407328051336),(1530,71032435610616092207415434),(1531,8892357563211104788625),(1532,76171477324280667164786862),(1533,76473745663674069454127261),(1534,1139543212648243401),(1535,14362574876),(1536,1058449279075721355),(1537,9150422813660022513722),(1538,133603213631654),(1539,65289816489413132611166344),(1540,1121529913046393045),(1541,9335174031211018715311),(1542,2150183021712667094620374800023562),(1543,1139547611030003880),(1544,1139544862318362829),(1545,76473450479740094625972418),(1546,16712106073),(1547,6040436766),(1548,9187505488733838868674),(1549,9187505488733100589209),(1550,7896044216647773003834),(1551,1139539913106604205),(1552,76473302905787504613982402),(1553,11806479192865622130720),(1554,11806479192865622065184),(1555,139104932921525),(1556,1026919682966642856),(1557,1982659),(1558,842273747780214938),(1559,134706416558269),(1560,1139539913106366621),(1561,7969754636150751019153),(1562,76171514204273411079438536),(1563,1094498968963268755),(1564,62871559003799853940744332),(1565,851282596369686674),(1566,936828446482432033),(1567,240188176272918691969226989599),(1568,102816082665617),(1569,1099011913835520147),(1570,626472924476854024459007885506),(1571,1089990971155439762),(1572,136905506881717),(1573,9298239962829606625341),(1574,1134963187700703323),(1575,34155991763780352463994912),(1576,702645114417979425),(1577,73449401725068866288173190),(1578,106115422855328),(1579,139104932790453),(1580,1139547609687883957),(1581,133055269552158),(1582,1139544861915709645),(1583,76473745654662473696542925),(1584,7895909108658951888924),(1585,9298280542513307263156),(1586,34156139337730741036646417),(1587,37783211944479808718872593),(1588,111611974123661),(1589,8377239354492949303023205873852442),(1590,116009685147786),(1591,1058448728716075162),(1592,73450656238788712510881960),(1593,14020088505352482938909),(1594,76169411027718040785748122),(1595,927841589400092719),(1596,819741998902067247),(1597,4464548965583463874585),(1598,123615100291544634567647238),(1599,8412728729037172129949),(1600,118211325837456),(1601,11806208973589042167833),(1602,851283146058317978),(1603,819734302320672799),(1604,819754099772031030),(1605,136353804828750),(1606,1067482319538225327),(1607,29319808829438023770046493),(1608,133605831155925),(1609,927841588460568607),(1610,8670879537985821442187),(1611,8892389116999019921583),(1612,132502896590993),(1613,981904030141407378),(1614,100067303571590),(1615,1139544860908757171),(1616,132502896558225),(1617,106114214781073),(1618,981904030141407383),(1619,29319845736440270149992480),(1620,8670987648019868237962),(1621,106115020095645),(1622,1094478076094660755),(1623,76472675500278829288685715),(1624,7121294492848293650486),(1625,1121529913046163637),(1626,106114684543121),(1627,103366643761299),(1628,133053122068510),(1629,74962293173692761871327432),(1630,544755278406032920444406988938),(1631,711654512695975969),(1632,8117504253868194504717),(1633,130303940485293),(1634,1139547061341249709),(1635,8265082710607321956496),(1636,9298023808193931911324),(1637,873796744135131270),(1638,8966135548799832473746),(1639,873794544776331398),(1640,11806208973588706598929),(1641,73146875099734884410867846),(1642,871584748658467005220858331168),(1643,76473561110659443088392348),(1644,136904768397491),(1645,1876088),(1646,1135020364116910111),(1647,15704465514),(1648,1008885487811289135),(1649,67706967066798643294625839),(1650,1121528812259319953),(1651,76171182131347188388020378),(1652,96718677547955175890878481),(1653,873798944165191818),(1654,9003020029747459407968),(1655,7600896314770914394139),(1656,16913465468),(1657,927828394321231919),(1658,113260302041135),(1659,62871743471239490652143663),(1660,13825917006),(1661,128103306305670),(1662,16107618416),(1663,1008893184392683567),(1664,106115020071065),(1665,8892326058356624605360),(1666,14362591262),(1667,1753270),(1668,869293696008708198),(1669,113261912318030),(1670,100616455315609),(1671,12987070831177165439005),(1672,16242180192),(1673,119861130215514),(1674,554660008826812758685718421535),(1675,113261375897744),(1676,7305658338148569120903),(1677,911186135677808726171221499951),(1678,702630267856855070),(1679,8929021365024385925136),(1680,103366643605651),(1681,8412584591307564245127),(1682,73147133340642768407642226),(1683,564559297937638673671957897362),(1684,837768498281513018),(1685,8412526042313250930856),(1686,842261101920067731),(1687,16644964464),(1688,9298140877039728304144),(1689,56523923687580202316316702),(1690,810742502202261534),(1691,864790096045736000),(1692,824256600088977543),(1693,102816082665626),(1694,102816283992218),(1695,995415378779332754),(1696,837765749569536138),(1697,1139539913509036205),(1698,1134992874514653275),(1699,9150287705671201398812),(1700,1067478468093370536),(1701,65289927305010855409795206),(1702,9664389136),(1703,73450287285877996604506250),(1704,1139543212648366256),(1705,12322906976431257542726),(1706,968374537145409671),(1707,12986944725439192760337),(1708,711652309310234648),(1709,819734302320672815),(1710,1982678),(1711,16644177936),(1712,1139547611231781052),(1713,53199082463666751790989448),(1714,106115422920864),(1715,9335151511563211866284),(1716,96768768680071),(1717,56523923687580201645129758),(1718,71032730812578761746538634),(1719,1058470170803527855),(1720,1058448728514551943),(1721,8633787863964255625246),(1722,123709286932626),(1723,136905372663977),(1724,96768768532615),(1725,927828394857848856),(1726,12215107614),(1727,136905574187175),(1728,1049464069583937707),(1729,12987016787981905813536),(1730,136905574195369),(1731,8892141388778314014750),(1732,16443531443),(1733,65289410570967669760229521),(1734,139101174456496),(1735,119311441518758),(1736,9150593984537166274607),(1737,12765628834750780792858),(1738,7600927856461115269167),(1739,1008919572671356945),(1740,123708011577497),(1741,1139544860908757149),(1742,75264044968212307621019794),(1743,86441406101644783734988825),(1744,134156727894211),(1745,16644833376),(1746,8043694749126906568850),(1747,8265010640365879951407),(1748,1117015867252736089),(1749,716156463526002742),(1750,106114617516192),(1751,134704335896755),(1752,132506721837229),(1753,9298212923638247186507),(1754,7896134288640320413774),(1755,134702456807590),(1756,100617059377297),(1757,139101174358189),(1758,1089973376687440038),(1759,15828256725347812728861),(1760,129204428857517),(1761,7121294485151041167390),(1762,129204428857483),(1763,8966171581996776964242),(1764,626464157735231702525732356240),(1765,8892199937224012447774),(1766,9335169511665318731944),(1767,15637799081),(1768,9298280541963685331113),(1769,8929233055652651655215),(1770,1121522216330772632),(1771,58639839069350577686372486),(1772,139104932995265),(1773,918845935957803149),(1774,66498483964537087903039633),(1775,7121262966551994310710),(1776,7969808679346547925128),(1777,12987016787981637378080),(1778,981871590655615111),(1779,6973711533609655328934),(1780,1121528814205788361),(1781,1008925627905581208),(1782,106114214731921),(1783,128105386942614),(1784,8707921672962785788108),(1785,76171477315282263801692328),(1786,16242032718),(1787,12482961466),(1788,16644874355),(1789,136905574064281),(1790,139101174407344),(1791,9298086833846011830353),(1792,7600761199081552486428),(1793,8412539555311223431340),(1794,4929100957977402469016370397888576),(1795,981899631557959818),(1796,103916131229846),(1797,8671001163217602461900),(1798,136351924731962),(1799,129207985979598),(1800,7158178974346951868550),(1801,16175112368),(1802,1982551),(1803,1026919682631098536),(1804,1121530463741468822),(1805,7121168378859754864656),(1806,1134986279256711199),(1807,113256543019025),(1808,7674638263316085186705),(1809,8707921672960638042284),(1810,136125575894832257351907518491613175422997),(1811,139101174227101),(1812,106115020087453),(1813,7158160955549590634634),(1814,7158160955549053763722),(1815,98967590600825),(1816,136904768463029),(1817,1121523862846480534),(1818,7121199905160819875870),(1819,114852565094406981922807837),(1820,133602945179814),(1821,1121529913985654965),(1822,9298240006267967209642),(1823,68915929865478614002499718),(1824,1026926829993599151),(1825,132504104697902),(1826,1116991675178483832),(1827,309519165923789311318398599185),(1828,15385147566806989758493),(1829,133055941099616),(1830,13355924648408021327914),(1831,132503701938349),(1832,8043492070650799120522),(1833,132504104468526),(1834,132504104689837),(1835,708166386865487349836331925536),(1836,79171682951199),(1837,118209782366361),(1838,1139543211641249949),(1839,15033376864),(1840,1139541010403442861),(1841,1094477526070599854),(1842,106115489980589),(1843,124806650757288),(1844,8412557571359201657000),(1845,106114617548957),(1846,106115422871725),(1847,106115489980585),(1848,65893947393870761792094364),(1849,130869614444426742494085140),(1850,68915671624569631903293594),(1851,68915893003520062491336849),(1852,1094478076094898346),(1853,133603213631623),(1854,8412557571358731862166),(1855,8412557571358731853959),(1856,102816082665638),(1857,100617126535303),(1858,9335169527061367193780),(1859,14429896734),(1860,136905574031573),(1861,139104932831445),(1862,72544293951494368339001514),(1863,16711819465),(1864,75263934283211826116313222),(1865,6973711525362110013470),(1866,100617260589203),(1867,1657454962584387632),(1868,9298240006267967250602),(1869,100617126535337),(1870,118209782366355),(1871,869297544433631403),(1872,76473745663672971553325268),(1873,309521584070576447957808676896),(1874,1135044011537268916),(1875,58639839069354975732777094),(1876,100617059377302),(1877,846779546028318867),(1878,9298275989428407902297),(1879,14429143118),(1880,927840490828922958),(1881,136350045691951),(1882,58337312412494697623429222),(1883,139104933011688),(1884,8855491110951476633678),(1885,100617462005907),(1886,981870484633411611),(1887,5821517076411306152600224191979546),(1888,927843787483856943),(1889,8265123242997524987979),(1890,1116976276981891161),(1891,264946977058585753522872246294),(1892,819754099772031079),(1893,11585118260681968443421),(1894,1080963428250927248),(1895,1982519),(1896,1134992874514653270),(1897,47524079486250547640523421628393324575),(1898,14630469687),(1899,1491059),(1900,1008905284121591904),(1901,9298086840441269624910),(1902,16644980918),(1903,136355684024416),(1904,711654509138894875),(1905,5801279234161443803774831741747232),(1906,6862891406993494630427),(1907,1008885483583037465),(1908,1008919575893114911),(1909,41875144472763757057525538908229812372),(1910,98967590600806),(1911,139101174407328),(1912,1089970077414260850),(1913,10469695516),(1914,837756401773658159),(1915,1085495067438088337),(1916,981891933634019483),(1917,869298093987979409),(1918,129205167055017),(1919,117660295028915),(1920,7121168378310402105375),(1921,1008919576832639023),(1922,11806425149670160719904),(1923,11806208974138932191257),(1924,279805884528888647386187292704),(1925,9298240006267967234218),(1926,74960521984485320441847839),(1927,37783396411922745173213213),(1928,1103505066156212320),(1929,1008924520473813023),(1930,76472970675216602998628520),(1931,123159999938607),(1932,1008893734148235281),(1933,96218878656657),(1934,16711983320),(1935,711652310853885985),(1936,869298093920878737),(1937,138555110088899),(1938,1099011913835569335),(1939,279806791223248854758038175773),(1940,86444025976190899132301334),(1941,963857191340261423),(1942,118210050842771),(1943,11806461196059701379097),(1944,100616455266439),(1945,7896017208799139078230),(1946,564557484327561832542917460136),(1947,13825138766),(1948,66497856824778177679360139),(1949,133605092679827),(1950,11677589535),(1951,123709420126225),(1952,124806382346379),(1953,5111761502371808633840335143911558),(1954,9003105606937009897652),(1955,1085496717511073962),(1956,68916594056362102688456841),(1957,104576031414278396255363103),(1958,435807790716392139002920181894),(1959,7896075754493575372886),(1960,10589223828054994280474),(1961,864778000075071521),(1962,564568668145821393474341183625),(1963,309514329630138465305336471574),(1964,1085473625216540847),(1965,981904030141407387),(1966,4543774792309250200227002211983496),(1967,131957033476264),(1968,7084234350619175419937),(1969,7674696811760307019912),(1970,9335174031210750632114),(1971,12765583798204147130397),(1972,1117015863091732569),(1973,11584825526706189361181),(1974,1139547611231649980),(1975,12885893184),(1976,7674638256169058181259),(1977,5792966772361025167496),(1978,1099011914171326642),(1979,7600923336364719194145),(1980,14020088509750865256508),(1981,626472924550663518751311913154),(1982,864777996719628321),(1983,1053929181337477167),(1984,86868264345647),(1985,123709420126255),(1986,864777997994696737),(1987,138555109589116),(1989,8458542304514273450104985848602655),(1990,1139543210835968173),(1993,794830952076878642830650073119),(1994,1491103),(1995,134702188167317),(1998,79171682951215),(1999,8707921674059747000488),(2002,1139535513248047272),(2003,1085481872895901865),(2006,9335169500120178032760),(2007,9335151511563211907253),(2008,4888640139334331138165801559138478),(2011,133605830926517),(2012,968389929100058772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088313 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354a1aec2f5186d 0xafc37345cf8eb2 0x93c2fd85e88eb3 0x23cc34688f8986f) (w 0x3e3e102819c9f13 0x15247c8c3610d3d 0x3e6e1628e9a9f33 0x2e0a7d0c22f0539)) (q (w 0xc4464f4b838192 0x264a7d1c2fd193f 0x19d434388f31f22 0x8040508cf49f23) (w 0x175c01a83fc9f53 0x3e4462689589f57 0x31c32e4fb38d0e 0x7643df4fb5818a))) (q (q (w 0x364c41f4fbb83b6 0x71c69b4fbd909a 0x16444f48d871f7f 0x3f0e40c85709f83) (w 0x1f3a7e2c4c107a1 0x1bc6378881703a2 0x23c642481c711e1 0x3f1e39483611f15)) (q (w 0x3f263968b8f0681 0xd5a7e5c1bf0ff5 0x19bc7ba4fcd84c2 0x390451b800e8cdf) (w 0x3f3e06f81a09eeb 0xbd47e8c4a70cb9 0x21dc2de87729fa7 0x16f42df86348ee7)))) (q (q (q (w 0xfbe1f783e28b7b 0x20fc40d8ecb1199 0x1e16127878490ef 0x4f609e81410d9d) (w 0x506108821d1e85 0x33327a1c2611939 0x3f561dc83b7002a 0x12f625e83671f0d)) (q (w 0x22b22e7c5cf1b25 0x364c4b143318662 0x106a7ebc99b127a 0x1a5446b441b886e) (w 0x2fa44ad4fd99156 0x29bc7eb852f17d3 0x1ec3e04fdb9482 0x1d9411f86d89fbb))) (q (q (w 0x30941b482710b72 0xe7435b84b7093e 0x23f42fe887e893f 0x205c47588f511ce) (w 0x2d424f46d991ee 0x2194763886c8ecb 0x38c08587310e9a 0x3f7e03d87d690ff)) (q (w 0x2c647f0c14d0a5d 0x3b5445a4b199382 0x198e24786629dab 0x21127f1c68b0f95) (w 0x44608888011dce 0x24aa773c2c91a2d 0x24b27f2c92d1eae 0x71c5324f779eee))))) (q (q (q (q (w 0x71c47a4a6594ce 0x71c4754a6792d6 0x29965328d7c9fcf 0x173a7f4c0871af9) (w 0x6fc40045cf829a 0x288456d4feb91da 0x3b0c42283610f7a 0x23b44b6895312d6)) (q (w 0x3fbe3b78fc89fdb 0x21327f3cfe71085 0x2c2c0d34ff194ce 0x2b1c3ec80870bd2) (w 0x17f43de876d00f6 0x254c4b58ec3108a 0xb1c0504b0b92da 0x3fce1658f3c9d87))) (q (q (w 0x20ea7fac695116d 0x3fde40b87f7036a 0x28727fcc1bf0fd5 0x3fee202814306ce) (w 0x125c47b845b0b39 0x12dc3018bce9ffb 0x1ae411f887d12f6 0xda46118adb1ef2)) (q (w 0x17f43e34fff86c2 0x3ff47ff88f715b6 0x1cf46c984050a5a 0x1dd45518a190efe) (w 0x3ff62cb87771482 0x3ffe475836117d1 0x116c5e9cbd30f71 0x20ea7ffc95d1ffe)))) (q (q (q (w 0x10147fe87bd1f32 0x40062cb87751432 0xd841a180af093d 0x23d40a689c11fc2) (w 0x2904800884d10f2 0x1cf438286e11432 0x165c3bf87750eee 0x116c5e98ada815f)) (q (w 0x127e1b081c7109e 0x23dc41d845b187d 0x2bc7f88405093e 0xe9a057c5911ffe) (w 0x1ddc520810706b2 0xa941d241078b2e 0x1de456a8a9b0c5a 0x41c2cb819303e2))) (q (q (w 0x16442ba84f50a86 0x41e49b893d1d72 0x3ac401882d30149 0x1f4c3fd86651a02) (w 0x41c0d981c50382 0x111421e8575107e 0x41e26485910ae2 0x127e4ae8f4b109d)) (q (w 0x286420287c71b25 0x7c47ef47c79546 0x30fe0df88e497a7 0x26627a5c68b10b1) (w 0x9447fd499999be 0x3c1c07489b899bf 0x33ce67981a69373 0x1f3a705c5bb1c15)))))) (q (q (q (q (q (w 0x2de2783c83b00f6 0x3e6410b4fdf90e6 0xf141e385709fe3 0x1f2c34a87de9fff) (w 0x17ac581852ca003 0x271c20282510d32 0x3fc22f5caa31432 0x16e42f5896b122a)) (q (w 0x1cd439b8a410d6e 0x17ae1b0863f184a 0x3eec40081d50fb1 0x231434a89928d33) (w 0x2c0e34a88ac922b 0x34d476c8fc70e6d 0x92415f8c49184a 0x110c31c8ae9054a))) (q (q (w 0x3ffc3a788190ae2 0x198c4f485bd0c46 0x239a311ccf5034e 0x188e3118f079e0e) (w 0x1ddc39e8a4115d9 0xd8422e85990efe 0x3abc4a988eb0fae 0x198c4f4862315db)) (q (w 0x188e2be858b0a86 0x3abe4228f9910a5 0x31240d385eb1d61 0xa9416b82cb05a2) (w 0x10f4221863915d2 0x1d3c40c8571079a 0x15f47ff86270a86 0x3fcc31c45eb8c46)))) (q (q (q (w 0x20642b8843d0886 0x210c4958f998e9e 0x188c2be858b0bd6 0x1acc34e830a8bd7) (w 0x115c16586390bf6 0x165c0d3845308aa 0x1dd43d980870b32 0x23d40a68d931432)) (q (w 0x239c47188ed1076 0x150c2f588ef11d6 0x188c2be858b0c7e 0x10f426185708617) (w 0x197c2fd86390cb2 0x1adc35c82cb05be 0x1b843d981a70682 0x28743b88a1904a2))) (q (q (w 0x299c0a684051b26 0xb2c02045eb8a86 0x15c421e84430c72 0x21147a9874f1032) (w 0xc2c7bb86230bd6 0x17ae1b0857d0b16 0x30cc6248fc10c71 0x10f422185570202)) (q (w 0x1a542b888fb115a 0x1d3c47988190d0e 0x162c4768f530366 0xc2c31185eb0afa) (w 0x17ac7f389528bd7 0xc2e2c5857d0616 0x1664152872f0eed 0x20fc3e1845d141e))))) (q (q (q (q (w 0x19622f5c361108a 0x130c26786e110e6 0x110c35c85710f76 0x3f7a311c5430bf6) (w 0x1a7639a8737138e 0x188c31c82a5184a 0x150c33185eb029a 0x133c35545eb86c2)) (q (w 0x2c34477c5710e5f 0x183469a4a1d8596 0x299e31d86390baa 0x299c619c43d11dd) (w 0x17ac7578c491b0e 0x361e1508f3c94cf 0x3fcc31b8a8b048a 0x23fc10b4eaf81ce))) (q (q (w 0x3fcc0d3892d125e 0x85e31382a50596 0x1a6c10b8c330c71 0x299c0a686231d5e) (w 0xc2c2c5863f0bd6 0x10210bc3610afa 0x3d4c37b85eb943a 0x85c4f4830b108a)) (q (w 0x25c2311c57d0b16 0x25a440086870bd6 0x27a431181c7037e 0x15f4185858b042e) (w 0x17ae50e8f3c842f 0x1ec3e7868711f6 0x15f418588f311ce 0x85e2c582171076)))) (q (q (q (w 0x3f9c2a1866315d9 0x85c2c5857d12a6 0xb5c16886e68617 0x198e21e87ae8c47) (w 0x312431187af91de 0xd8434f89610616 0x85c4a988eb1fce 0x85e2be858b0a86)) (q (w 0x198c185cc491b95 0x1bdc3a788190ae2 0x188e10b858b0afa 0xaae65882ab0f95) (w 0x33ca34fc42f1ca5 0x198c477c2d90592 0x198c1648f3c943b 0x1d3c40c8571143a))) (q (q (w 0x85c2c5857d0c46 0x287621e8cba8c47 0x162c094830b0f5d 0x29aa094c57d042e) (w 0x10bc0d38e530326 0x85c6d189e70aea 0xef4331430b8afa 0x17542b88ed9086e)) (q (w 0x1aac62486ad099e 0x188e185857d0c46 0x69c2ea8e6b1d61 0x342c2178c490d5a) (w 0x10bc72147af9266 0x7c43ef86950f96 0x2fb43ef4a678326 0x284c34f82ab0d2a))))))) (q (q (q (q (q (q (w 0x1ebc03d8a670557 0x15d4094830b0c46 0x352a094c57d042e 0x179a060c0070182) (w 0x85e222843d05b2 0x3f0a185c6951169 0x1fa22f3c6630e9e 0x24f442a807b1f32)) (q (w 0x1a1c2f589a68c47 0x1ec3f486231326 0x162c42a893d0afa 0x3dbc47d41298252) (w 0x188e5e988428bd7 0x25a47d9858b1ef9 0x360a34fc33b0d0e 0x214c7e381c70eee))) (q (q (w 0x24ec4cf88fb0b16 0x150c2be869f12e2 0x36b475a469f8252 0x10bc0d38f011956) (w 0x252c6f947af92d2 0x69c7868cab1b5a 0x1a1c4b88985085e 0x39c2c586f70f5e)) (q (w 0x1a7c2be857513ce 0x1d941a0469f8c3e 0x1ddc3708fdb0686 0x360c5018d830efe) (w 0x280e22b87628ecb 0x2864505852d0b32 0x2f3a533c7350e76 0x308c6128369047e)))) (q (q (q (w 0x10147fe84bb14ce 0x1ae435b86010c06 0x12d422a8a028c03 0x2864505852d0b32) (w 0x3ff430087b30f72 0x2b41a04601880a 0x1bf44e086010dc2 0x5347e381c70ee2)) (q (w 0x21f44bd884f093e 0x1a743b240ad8c7e 0x23d4426814d038e 0x127e31f8879132a) (w 0x18064c586951179 0x180e2fe8b591b25 0x7ac09781950141 0x4543e984530ff6))) (q (q (w 0x181c2cc82a501c6 0x308c61289c10b2e 0x3f1c34e86fd0eee 0x20fc7bb8361029a) (w 0x150c496893711ce 0x17942e38f7c8d3b 0x1d5c5518d831aa6 0x17f422d87b315de)) (q (w 0x127c20280ad15b6 0x2b634d84d71fda 0x360c24fce5b1ea5 0x5346be884f108a) (w 0x2ed4127864f0686 0x10dc3708a0b0bee 0x15c43dd87b90886 0x2b432f84cf0d6e))))) (q (q (q (q (w 0x15f42c585750d3a 0x1aac2a181290d3e 0x28846c940ad8d3e 0xb7c24f45e595b6) (w 0x1b8450583411b06 0x197c35b87bb0f72 0x1a5445686ab0a86 0x20ec47988ed029a)) (q (w 0x1a7434f80ad11ee 0x4a42be85750b16 0xf5c2128bc2815b 0x173c30184bb0ae2) (w 0x1d3c47a80af1032 0x23cc471863f0a86 0x53447688f708b6 0xc4c6c1449f9076))) (q (q (w 0x3f8450c87751cb6 0xcec2a184931b5e 0xf8c38d84f28977 0x69c3278d5504ca) (w 0x12ec02185f70be6 0x133c2b88443086e 0x23b409488f71ffe 0x1a54456849f0d56)) (q (w 0xd841b1883b11e6 0x15d42c5869d015a 0x1a6c09484d70afa 0x1ca47c540ad8d3e) (w 0x195a24fc6fd06c7 0x1dc42d786e113ba 0x5342028d930f12 0x33d45b48d348977)))) (q (q (q (w 0x282c0e286068b5f 0x1acc33287b90fa6 0x24dc41f8eb91d62 0x35cc42745cf925a) (w 0x1ec6c987e08d3b 0x2904359869d029a 0x16643ba87771432 0x6cc0f88b0b15aa)) (q (w 0x252c2d781a68ecb 0x180c30d45af9a6a 0x252c79e478992f2 0x16bc0a687890fc3) (w 0x2b5457786068b5f 0x24b449b8eb90fa6 0x20fc2e7807f1352 0x2bc41d545cf925a))) (q (q (w 0x173c3b285af0c0f 0x33e22d7c6ab0cbe 0x2b547f280e3064e 0x173e49681b303e2) (w 0xe143c4c3bd0751 0x173c3038eb10fa7 0x39ac52145cf907e 0x35f443cc32512fa)) (q (w 0x370c3c4487d8326 0x3c7443e86071f3e 0x1ec34a87ca8f13 0x21e443ec1f11e02) (w 0x1f4c7cf48798326 0x173c3c488790c0e 0x10dc2d785f30c9e 0x19b421e8443088a)))))) (q (q (q (q (q (w 0x3ffc355872f07a2 0x150c2c5857d0aea 0x1a7c0568f1d0252 0x3f9c32f8394815b) (w 0x254c22d858b0d56 0x150c47583610afa 0x2b44ae892b0d3e 0x78431143958252)) (q (w 0x1f8437345af9256 0x162c42185af0c0e 0x15f42ba86ab0cda 0x1a7c056892b072a) (w 0x71c5c087bc815b 0x352a2d7c405072b 0x193c0d384931aaa 0x2ed40438fe10d56))) (q (q (w 0x266c50c89a7118a 0x1dd4343869501c6 0x166450a83ff080a 0x116c0a681c7072a) (w 0x162c7ff897310aa 0x150c47e89930afa 0x24f409489a112c6 0x34044454129815a)) (q (w 0x20344a585cf9bda 0x6cc0e081a70fd2 0x1dd46c1808700f6 0x188e49e8fd71432) (w 0x222a34fc1f11c39 0x269c33286071892 0x1a7c03d86870fd2 0x162c2ba88551326)))) (q (q (q (w 0x2b449e81290afa 0x4a60dc8ff8815b 0x3fb22acc5591309 0x71c5aa40af815e) (w 0x23ec4b888531f8e 0x3ddc7e38b548f13 0xcec7c847d3907e 0x1e263c48e5f1f0a)) (q (w 0x24b449587d311cd 0xcfc18e80b08fa7 0xc7412785f6863b 0x308c35c823f04ee) (w 0x16e439e86e11482 0x14545f8877f0eee 0x10dc22183610b2e 0x2b6a2dcc54309ea))) (q (q (w 0x290430085fd0f8e 0x116c2ca87750eee 0x23bc08347c799fa 0x1b847c58359074a) (w 0x7042cb877f0eee 0x13d42a187fb107e 0x1f867fa8968820f 0x34044a58dad1ccd)) (q (w 0x1e2430f487983da 0x14a44e4804110f2 0x15d42c584f50a86 0x13242cf8fff09c6) (w 0x1a9432a4789815a 0x1f4a471c6350e9e 0x24aa057c63f015e 0x2c82083c92d020e))))) (q (q (q (q (w 0xd645f447d3880a 0x2f4c1528a410752 0x116c2cb859d0eee 0x256c421895d0382) (w 0x16762a187ff12a6 0x69c3b28d270755 0x3f4c5c280430cbe 0x1d3c3e38655064e)) (q (w 0x15d4274859d1616 0x238c05781070736 0x26c426485710886 0x150c27a84e3150e) (w 0x162c3c4851709ae 0x20ea057c0ad0b3e 0x30941a288eb029a 0x165c3bf873d0dc2))) (q (q (w 0xb7c17587e11ea6 0x1a942ea86591f3e 0x340c31a82a5077a 0x26c42cf84f50a86) (w 0x41e2fb824f150e 0x16761938d891c31 0x6fc0a689b9116e 0x23b4400884506c2)) (q (w 0x2e3c456476592a6 0x1b840a68695068a 0x1dfc475883b11e6 0x1d947a985970b72) (w 0x13d431f8543020e 0x1e2428b84e90b16 0x2bc2fb824f0be6 0x3ffc2718a8715c2)))) (q (q (q (w 0x13242cf85710886 0x3b9c6814107815a 0x3b0c3e545b9842e 0x21c03d80e9034e) (w 0x3b540e0887d1eae 0x33f46be874908b6 0x16e42ce87e119f2 0x145c05785f3020e)) (q (w 0x2b8422184450f12 0x15d47ff85711362 0x167c2c584e9150e 0x2be05684c909c6) (w 0x2bc056850f19e1 0x71c59a87bc820f 0x1d960578cf08b73 0x3f5c0a6858b10a9))) (q (q (w 0x165c3ba8a1912c6 0x13d428b880d03b2 0x9647cf47898a86 0x215404381a71d52) (w 0x162c27485f70ed6 0x264c34a88c509c6 0x24f447e87650f12 0x26247ff8ae112e6)) (q (w 0x41c2b88443015e 0x188a3c4c0ad0992 0x238c42a89a1029a 0x258c2a184e30b16) (w 0x167446246238886 0x1a7c03d86950556 0x13a42f988551326 0x1e243b286230b16)))))))) (q (q (q (q (q (q (q (w 0x25cc2b88ae10886 0x26c408385751ffe 0x13240578989127a 0x1a1c41640ad815a) (w 0x3f24057ca7b06be 0x38c083c9e70676 0x364c763876f0557 0x20840dc88448b3b)) (q (w 0x39a311c8a311da 0x1bdc2f589990b3a 0x16762c585431dc2 0x124c3bf860509e5) (w 0x18160a68b370b2e 0x33140078009199d 0x69c7548d2f0b7a 0x38c229845b010e))) (q (q (w 0x3f4c2028ec7072a 0x1bdc2f5899917ca 0x39c6d1874f13ce 0x15f42c580ad0a86) (w 0x1d962be8da28d3f 0x1d9437b81c70bd5 0x1a7e2c5869f0f13 0xcec05747bd8c3e)) (q (w 0x1f1e1e28bae815f 0x21f641f845b109d 0x16641ac82df15f9 0x15cc2298bc90cde) (w 0x150c3048a1d15d2 0x41a451c5910f8e 0x20146c181011416 0x279c3438c7b131a)))) (q (q (q (w 0x282c1554107815e 0x267c22d8d83142a 0x1bdc75e88a3020e 0x150c21485eb01ce) (w 0x41e2c58591015a 0x17dc0438265034d 0x38c38d8b2507fe 0xd647f742ab93ce)) (q (w 0x13cc249864d1fc2 0x18241f68df10556 0x1812155c14d13ce 0x13c40808a150692) (w 0xd260a6859101c6 0x1b1c12c86711ccd 0x399a1f6cdf10bee 0x1af432a865905d6))) (q (q (w 0x3aa41f6c3ed0c22 0x3f841ac81a70926 0xffc50c8fc9010e 0x360c1ca87751416) (w 0xaac1a48d2f08b6 0x279c2f586f7029a 0xf442c5854301ce 0x41c2b78e0b0ada)) (q (w 0x187c05687bd0eca 0xaac2c587888557 0x1a647b088ec8557 0x24b425d884489e3) (w 0xaaa25dc96b12a6 0x442155c0ad14ae 0x15b623081b31e42 0x198c2b9874f1031))))) (q (q (q (q (w 0x2ba2302c57d0592 0x1f1c35e87511792 0x193421784ba8c9b 0x162c2a18605034e) (w 0x12ee2be80ad0852 0x35ec42986d11089 0x181636f8a0b16c6 0x1cb44e9842f12a5)) (q (w 0xa8407181a70c0a 0x37b412281b30652 0x3e9416f8d511426 0x2f2433782d906b2) (w 0x15cc6f88453091e 0x12ec50e860915d2 0x2b4214858b0a86 0xc9a247c57d0f8e))) (q (q (w 0x4045be8ea91e2a 0x69c0218f028977 0xa841758d268c0b 0xf8c00380231aaa) (w 0x2864297849309e6 0x39c37b83490eea 0x12ec6d184b908c2 0x123c3e384290a86)) (q (w 0x2b42be82ab13ce 0x368a1a4c58b1dc2 0xe6c1a481a70086 0x187c2be82ab13ce) (w 0x1ebc03d88228693 0xe245f380e70dee 0xe6c302848f815a 0xaac4f383490b16)))) (q (q (q (w 0xaae0568a570afa 0x239a1a4c50d144d 0x282c7e4450d8e86 0x41c6d146058b2e) (w 0xaac2cf86230b3a 0xfb2083c61f0b16 0x3f240d38ea906b2 0x16e40a6808707fe)) (q (w 0x17ac07386f713ce 0x3d4c2cb8a0b0d3e 0x162c27a85431b46 0x15bc285859f09d2) (w 0x138c54380ad020e 0x279a083c61f0556 0x14a41e680410976 0x132405687c70ae6))) (q (q (w 0x1d942c881070556 0x10c24781a687db 0x16441f6858b13ce 0x41e083839b0eca) (w 0x1654286845b0611 0x2e7c29743098b2e 0x1dfc3708ee113a6 0x2a021f6c7751432)) (q (w 0x41c334848f89c6 0x31aa25dc0ad0556 0x10f4681450b8286 0x73428a82a50ae6) (w 0x254c2a184f5103e 0x19a42648cd706b2 0x145c3ff850f015a 0x143647582ab020e)))))) (q (q (q (q (q (w 0xd0c32c8dbf0e59 0x2a7c76c824f061a 0x19a44fd85d50bee 0x1c2a294c14306b2) (w 0x1d2c22c83d70b9a 0xe7c1ce8bb1022e 0x344069852912da 0x31ac39a86f302fa)) (q (w 0x25a447681430396 0x21bc49688011042 0x143c27a89651216 0x34e1ac85170cd2) (w 0x399c18684e30cb1 0x27ec2ea85f3153e 0x162c1f641178cd2 0x13d406981170612))) (q (q (w 0x34e1ac85170cd2 0x33fc4968ce30755 0x227c6e7892d034e 0x255c6ec8ed91d6e) (w 0x1a5440941178cd2 0xf5e2858825085e 0x6cc6288b49059d 0xb3e1eb87750b2e)) (q (w 0x69c7cf82c11815 0x255c1c18117059e 0x143c27a80d31bb2 0x34e1ac85170cd2) (w 0x185445a8187071d 0x1cf45eb832d153e 0x23ac28683090efe 0x1ffc1ac84f50676)))) (q (q (q (w 0x10dc06989530a2e 0xf34212843d0886 0x19a42648cd70ae6 0x143c2a180ad0976) (w 0x5f208bc2ab020e 0xf6c06883d9027a 0x1e3c3c887530daa 0x2d0462782771356)) (q (w 0x1be43ab8a9b0b92 0x1dfc3ba87791d6e 0x1b9c22d8d83047a 0x37644ab838312ba) (w 0x207c4ac81cd022e 0x21ac49589530ffe 0xd64069890712aa 0x109421e8443086e))) (q (q (w 0x150c2b98cd7079a 0x19a428784c90d62 0xaac0838517015a 0x2f52068c4bb0bc2) (w 0x12ec068856f1c16 0x2b415581070a26 0xf0c2be8572815b 0x15f42b840d18782)) (q (w 0x16e2069c3c10786 0x217c43f84f309ea 0xecc1db800b11ca 0x2b5c41e80150022) (w 0x245c202890d09ae 0x1e8a083c9011212 0x69c127856d0592 0x1dd42178b23068a))))) (q (q (q (q (w 0x1dc450c81070dc2 0x24342f989171b26 0x1af436086690ad6 0x20f40a680d101a6) (w 0x197432a8ad705be 0xed448489011faa 0x2b41dc83b7121e 0x2b62a184d70676)) (q (w 0x279c58082f317f1 0x1fb40e5880e81a3 0x19d2083cff70252 0xb6c67a4117815a) (w 0x3f8a09ec34b0253 0x21c67c41cb80f6 0x1aca13bcd7d047b 0x15f42ba42ab9d72))) (q (q (w 0xbb412a87a8859f 0xc265db8c5285b7 0x364c02280770165 0x16643ba8a190a5a) (w 0xd4a022c40508ba 0x83203bc35505b6 0x39e419e805102b2 0x15c41e68a1c8167)) (q (w 0x1d3c40c857d1ffe 0x76c03d804485b7 0x234c33182cb0f9a 0x2324463857d0ae2) (w 0x150c42d88cd11b2 0x20641678175015a 0x2471f40458e9e 0x198c16282bf02eb)))) (q (q (q (w 0x32cc2be8571079a 0xb6c3a78819008a 0x69c2c58a10808b 0x69a196c045015a) (w 0x1142c5827784ee 0xf5e27283268767 0x2c541eb8d771125 0xcb41d983d985e6)) (q (w 0x1163a782db008a 0x18d433185d50eb1 0x22d2196c443087a 0x15c4196869507b2) (w 0x256430f8cb30afa 0x1d3c40c804511a2 0x15f42f34045815a 0x85c760432d8592))) (q (q (w 0x85e0d3857d0ae2 0x15c41e68fb10cc5 0x85c1b98cb30afa 0xcb416d874f1032) (w 0x11602282cf015a 0x2bd210bc1590421 0x8341a842db89da 0x2edc18489eb02b2)) (q (w 0x85e0ae82168613 0x3652196c69d0ef5 0xece2c581a706e6 0xf66043858b1085) (w 0x19d41848e7b13cd 0x279a1edc0ad059e 0x1d3c3a884259602 0x11641ed80d088b3))))))) (q (q (q (q (q (q (w 0x2b43a788190cea 0xf6e34a88aa81a3 0x2a8c4d785c70fa5 0x71c6c187750eae) (w 0x150c463858b1072 0x236c46688d9080a 0x36b222cc8d311c2 0x39ac6948e6f0326)) (q (w 0xf6c5c2842f034e 0x235c2be88d308b2 0x98410641938e9e 0x1ecc3c2835487b7) (w 0x101430186b3026e 0x92414e44598bfa 0x93c3d486ad1486 0x2a8c24985e90cba))) (q (q (w 0xd641bd87b30dc6 0x33f42fe84590d66 0x18043a78cb3080a 0x229a25dc6ab0cbe) (w 0x23b45238845037e 0x13947a98bee89cb 0x1d2432f845906b2 0x138c300865519fa)) (q (w 0x245425d84f50a2e 0x15c467c83cd0b16 0x64c2be874f1032 0xb3c02280d1015a) (w 0x6fc78244bb8a86 0x360a272c8ed108a 0x1cf450584e51ea6 0x1acc1ac87bb0f72)))) (q (q (q (w 0x1aaa22cc5fd08b2 0x197c32a84e589c6 0x3dfc67e874908b2 0x69c2c58041122a) (w 0x64c2a18cf90976 0x15f405682cf01a2 0xd5a22cc0450e9e 0x3554059818d07b6)) (q (w 0x13b45c6418d85e6 0x64c22c84bb962a 0x2b4167804501a2 0x60c1d444598e9e) (w 0xc247378d2300ee 0xf3422c83b306e6 0x64c659857d0ae2 0x206402282cf015a))) (q (q (w 0x632022c0d10e9e 0x2564167830b1fa6 0x1d3c056804511a2 0x3441ec889881a3) (w 0x298a022c0451256 0x279a068c443086e 0x15c426184cf1e4a 0x45c022857d01a2)) (q (w 0xf341e78570831b 0x130c2678f248327 0x69c50e813c8617 0x3ffc167858b1622) (w 0x10dc222843d0326 0xbcc022830b0ae2 0x4f41b98a82827b 0xc2c5fc8f25094e))))) (q (q (q (q (w 0x6342be89e705e6 0x3f6209ec2cf022e 0x3064397418d815a 0x64c06882cf8ae2) (w 0x15f42c58fd904ee 0xece0568045027a 0xca20c9c193059d 0x99438d8f3b1c56)) (q (w 0x17cc2fb8a11034e 0x64c22184370b16 0xecc022813d015a 0x398c331413d8afa) (w 0x3cb45c840d181a2 0x10dc06885f71cf6 0x4f418585710886 0x1161d980450afa))) (q (q (w 0x3464b881c710a5 0x4f645b81c7106d 0x17ca0c9c2d719e9 0x2f8c2b984370886) (w 0xb5673382d4859f 0x279c334848f0d55 0x138c4ff42d7808a 0x17dc1a386ab0767)) (q (w 0x335c2b986c3086e 0xb5c744857d0cd2 0x1144f38669031a 0xf3e60c86aa85af) (w 0xb5c1bf8a4d17f5 0x636022818d13ce 0xb5e19e80511cf1 0x2c043a8833d02da)))) (q (q (q (w 0x45c2c5874f1fa6 0x39ec059433d831a 0x45c19e83d986fe 0x33d219ec18d008a) (w 0x1c6c5c644458136 0x110c21b85f704ce 0x63418582cf0ae6 0x45c1ec857d008a)) (q (w 0x45e0c68045067a 0x32646248d490c71 0x114c46d84f50596 0x36e42cc8d830b2e) (w 0x2ca40d38a190eea 0x1ec3e688d51422 0x295a167c8cd1072 0xb3c40a856f1832))) (q (q (w 0x162c4698839038e 0x6342a188d90afa 0x234446a8045022e 0x34a2167c0ad118e) (w 0x2f5460c8b071892 0x2354334856f16a6 0x2a7c3b5838e8617 0x132457084e319ae)) (q (w 0xc2c2be87c70d56 0x63405688d5059e 0xb3e02281170cd2 0xbcc79283d714ad) (w 0x3d0438d430b8cd2 0x34a470c82c11262 0x10bc1c18387034e 0x306446984431ac2)))))) (q (q (q (q (q (w 0xb3c6ec86ab0692 0x45c334830b11aa 0x1160568045031a 0x4400a8b151e95) (w 0x248c1dc83b70016 0x232c06986550cd2 0x2b402283b9076e 0x38dc55e877c808b)) (q (w 0xd0455e8b86815b 0x45e433885281a7 0xa8a0c6cea91cf9 0x15f44b742cf8642) (w 0x257c49c8ab10617 0x18e219ec98f151e 0x267464c82cb186e 0x152c2cc8d8308a6))) (q (q (w 0x1f940d3830b080a 0x2b1c3ba807b010e 0x2a3c19e876d1432 0x24e44af81b9131e) (w 0x17546318d768617 0xd266ec8221067b 0x16a1ecc3b91b41 0xf5c32d443785d6)) (q (w 0x196c05e80dc87af 0xd9c46b40dd89aa 0x7d453a4459904a 0x130e043883c891f) (w 0x22745ab830d15cd 0x1f7c03d884a899f 0x130e261890089ab 0x2092286cac90749)))) (q (q (q (w 0x201446b884b080e 0x15b62d286aa8a53 0x15ce0d489c11dc9 0x16761318e710bf1) (w 0x18bc31682790b69 0x152c2c1895e8b6b 0x179e1b586b68bc3 0x66a326c3170d55)) (q (w 0x684415465b80c2 0x140c282874a8cdf 0x1a762be8d5c8d33 0x5fc35c83ff1981) (w 0x1bd409d85510a62 0x1aaa34fca4114de 0x125438f46c19b6e 0x1b0e1748e9c892b))) (q (q (w 0x802368c3fb0d59 0x1d8a36ac09f00d6 0x24e226cc4b509b2 0x214404386f98b12) (w 0x151c2cc470b929a 0x3854385472f88aa 0x1d0e72d81fe8e17 0x1da41888dbb1de1)) (q (w 0x10bc0d38329064e 0x3b3c460869d12de 0x177435484e90ea7 0x23e43138d5d0a26) (w 0x36345068ef08eaf 0x230421781a71b76 0x1d6634e896f1d9e 0x34943ac85b70541))))) (q (q (q (q (w 0x25bc21781a7020a 0x16de76788c10d3a 0x69c194822f0ea5 0x230434e896f085e) (w 0x1aac2db87539d9e 0x347c03d86f88b6f 0x21442db8315074a 0x10bc0d387530212)) (q (w 0x1aac313869d12de 0x357476788c111f2 0x28346f38e6e8b6f 0x16dc3ab822f0582) (w 0x230447c842f034e 0x224434e896f1d9e 0x1d4e27483268b6f 0x3bc418a8f590d56))) (q (q (w 0xe941a48d5d04fe 0x69c2db899d0592 0x224434e896f085e 0xa7c76788c111f2) (w 0x69c2db899d0592 0x3b3c46088f9085e 0x18121a4c69d12de 0x20ac53e85e10272)) (q (w 0x13d460c86630342 0xc34188830f0d56 0x230448f89810642 0xd240e388dd1d9e) (w 0x19ba2dbc69d12de 0xd845f886630bc2 0xc5c33c89a507a2 0x174c32f83150cee)))) (q (q (q (w 0x260427486ad0d56 0x71c46e891f1aba 0x181634e896f0692 0x178409c8ebf0e2d) (w 0xf4433181a11056 0x19dc18b8679134a 0x1ab435585d3062a 0xc9c071860509ea)) (q (w 0x162c42881c70b6e 0x984026805111ba 0x25bc4c086c30416 0x247c6ae83490d3a) (w 0xa7c76788c1046a 0x3062c480c08b6f 0x1b3441580191349 0x3044d886a50342))) (q (q (w 0x2f416f858b10a2 0x82c74e8b83018a 0x2f7c31c863711ba 0x954140827f04ae) (w 0xa7c2db8ef11a92 0x25fc4c0822f046a 0x1a744b78881123a 0x247c76788c11aba)) (q (w 0x1786082873e8b6f 0x109a2dbc5b70541 0xd6a213c42b0b8e 0x166421386991762) (w 0x26dc3c3875b0eea 0x116c28186fd0e02 0x11342e28b4086b7 0x1e2c551875d0f2e))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c2ff84030bd2 0xd6c0d4808518fa 0x1be4281850508b6 0x25bc440891d12fe) (w 0x35744c783490d3a 0xd6e17f824f133a 0x359a201c5891ab9 0xd844d284278cee)) (q (w 0x1c84172833f06b2 0x51437080850006 0x116c4e18b2f0efe 0xbfc1ad84031272) (w 0x95c46e89971de2 0xa7c127826104ca 0x220448e82a1045e 0x42c082873f007e))) (q (q (w 0x25bc1a4839b1ea6 0x214408088090d3a 0x3b3c4608d5d0212 0xe2db899d01c6) (w 0xbf4082c3111afd 0xc19383290b6e 0x2a240068ecf1182 0x257c2a185ae828b)) (q (w 0x116c2c187690d96 0xd2434e896f1272 0x35741938329133a 0x162446e8ecf1182) (w 0x2b246a48259132e 0x3cb41748ef1053e 0x16dc4c081450416 0xc9c1948235045e)))) (q (q (q (w 0x230448f8d5d0006 0x162c42840039d9e 0x3572001cd5d0006 0x42c2f041458b16) (w 0xbfe76788c11aba 0x100437280a90051 0x21413c85cd0432 0x18b43178305066a)) (q (w 0x2a6c1cf83a100f6 0x1dfc3bc873d0dde 0x116c0e38b2f1386 0x18432681a08053) (w 0xd640bb81371056 0x1c14778839f0352 0x1e842a182bd0e7a 0x1ec3178c4f0fca))) (q (q (w 0x13d435685c90492 0x24744bf845b0052 0x71c00182a51102 0x1a744b7834910a2) (w 0x404404803f1272 0x38c20182ff1aba 0x263c76788c1028a 0x26741658a688053)) (q (w 0xc20189390052 0x68a014c14510a2 0x2694034803f97aa 0x26041cf8c2514fa) (w 0x5de46e8349123e 0x282c2cd8589104d 0x306410281770e76 0x174c35584f50a2e))))) (q (q (q (q (w 0xc44186830f0e7e 0x3bc473486c31c66 0x247c4c082cb057e 0x21440e382a50736) (w 0x1a744b78349028a 0xca411a822f064e 0x23040148d5d0006 0x41419441779d9e)) (q (w 0x3b3c4608029064e 0x1624185410582ee 0x5a40ae89971056 0xbf43b4825b1582) (w 0x16cc1938981001a 0x5dc194822f020a 0x3b3c46080291aba 0x8661a4814510a2))) (q (q (w 0x145c09886d117a9 0x30940d08205134a 0x2f446e8a7d0332 0x8641058f2d018a) (w 0x1f942348b77073e 0x3bc415e8285050e 0x35740bb899d020a 0xca4193822f046a)) (q (w 0x51442881c70052 0x247c4c08003054a 0xd241cd869d12de 0x1b5a001cecf1182) (w 0xc448402981ca 0x14006810c8007 0x66418b8b08820b 0x22920bbc297033e)))) (q (q (q (w 0x28a001c0030e16 0x51400142198daa 0x47405481a884b7 0x26c409a40a981ca) (w 0x62e0c5809c823b 0x66a17ec16516bd 0x1b6a17fc06102aa 0x2c9c2d6430584e2)) (q (w 0x2fc1ab430b83f2 0xbc4193835785e2 0x1006123802486b7 0x98469d8acd001d) (w 0x10e02188ec8857 0x16046b68bb70b39 0x33b2226c57f0af6 0x1e322cec4930932))) (q (q (w 0x16be2c2892d0b0e 0xd0a2dbc9f502e9 0xcc2139c27904e6 0x2141d742799676) (w 0x3bc43468eec8663 0x171e3468ef08b8b 0x399c3d48eed14da 0x17542de86170b9b)) (q (w 0x16f42e645e18d5a 0x273a2e6c6ad0baa 0x69c16880030d1a 0x163431c8d61057e) (w 0x315c2f085cd148a 0xb4634989048007 0x1a9a2e6c9130b12 0x17122f0c6310d7e)))))) (q (q (q (q (q (w 0x2db445945c5871a 0xe3c1cf82a51c26 0x27a423684711a6e 0xe3e1ac847708ea) (w 0x89c236c8a91575 0x1dfc39e85c5071e 0x17842e684530b32 0x295c23a847713d2)) (q (w 0xe3c4b3846c871f 0xe3e00185cd08ea 0x11c411386171791 0x295c2e3446d8b9a) (w 0xc1c7846d1dda 0x15cc468438f9aee 0x315c1c7446d96c6 0x11c62e08f7a871f))) (q (q (w 0x22dc4008a851371 0x3b24776447591da 0x11c45b286c48ae7 0xc1c785430b9a) (w 0x10d46f840038b1a 0x19a46fa438f8be6 0x26e2001c0030d56 0x7f41d54471837e)) (q (w 0x171e12485da8b8b 0xa822e6c2591e35 0xb4c2e245db9c82 0x15f479b89288bc3) (w 0x317457545ff8afe 0x353a302c6ab0b3e 0x6a2326c2f31d2a 0x7f45c5466389ba)))) (q (q (q (w 0x1a9e14f8f3c8cdf 0x1afe18a830d0cb1 0xe92032c25900c9 0x1b0e7368e6f1e6a) (w 0x32aa366c22906de 0x2e0c08646d183ea 0x16042be86af0ed6 0x2afc1758327173a)) (q (w 0x112c29581a50b1e 0x169462b86608dab 0x7f438946e59dde 0x112c0d2858f074e) (w 0xeac2428d7e8df3 0xc54342894f0ada 0x6942c783250df2 0x15b44a746f98896))) (q (q (w 0xc4446783a7015a 0x207416f82e7061a 0x1b944a886f90da2 0x6942c786d5129a) (w 0x2f9a056c44b0a56 0xbb42d946d586e6 0x1be601580a28dcb 0x74c0dc82a91281)) (q (w 0x1c2e1d580488553 0x23a2389c5810081 0x2b449f42a98552 0x25042bd85ff144a) (w 0x207435181b30376 0x69c163870a815b 0x1c2e0d986a3085e 0x210438585811281))))) (q (q (q (q (w 0x6cc2198521015a 0x2d246b28868815b 0x2b60d980ad1716 0x377459342a98552) (w 0x15a46ee45218b3e 0x16847998c388e17 0x6640cd837718fe 0x4b2390c945120a)) (q (w 0x31fc0cb80331bae 0xc2c0478134832f 0x14840248721032e 0x35c3858905128a) (w 0x21040df87fd1412 0x207405688e90b02 0x17fc44b81b30552 0x4d2047c5811082))) (q (q (w 0x66c63f81978066 0x6cc4a289050a42 0x207403081bf0ffa 0x23a42c088410552) (w 0x2f347b84721815a 0x36c06c847b10d2 0x23c030826b0e42 0x1240d98945120a)) (q (w 0x6fc3fe82a9103a 0x2b447485811082 0x23c0158c3c811f 0x6fc3fe80db08f6) (w 0x2b447485811082 0x251448282a9103a 0x1b40ca830a84d7 0x241406d847b04d6)))) (q (q (q (w 0x1ff4154881d128a 0x23a42c08841037e 0x148409a426b815a 0x23c015826b0a43) (w 0x160442081bf0ffa 0x23a40d98945120a 0x23e154881d015a 0xac0d985a30269)) (q (w 0x55c42081bf0ffa 0x2074047846511d2 0x9ae05680490552 0x24141358bb90615) (w 0x1ff401581b3128a 0x23a40ab8841037e 0xaa440e808f08ca 0x62a135c0ad0092))) (q (q (w 0xac0d9826b0b42 0x55c42081bf0ffa 0x2074047846511d2 0x9ae05680490552) (w 0x36c0c2847b0139 0x6fc3fe802b04d6 0x23c23281571082 0x1240d98945120a)) (q (w 0xaa440e80ad11d2 0x375c1bb842a811f 0x6c407a80fb1412 0x1ff4420871302ae) (w 0x23c4a081d9038e 0x12447482a9103a 0x6cc4a28905015a 0x20747a78040811f))))))) (q (q (q (q (q (q (w 0x76c0e882af11d2 0x2b604787d51282 0x2b40478f3f0fa9 0x2b62a48596811f) (w 0x21320abc66d0631 0x211442788431e4e 0x616407883f1072 0x9ae4a486971179)) (q (w 0x12aa154c0410a4d 0x197441980c70a7a 0xabe1768fb706a6 0x1662185cc1b14ad) (w 0x17ec44a446588d2 0x1c862a585308e27 0x1d3a213c225084d 0x1c8239dc35104c6))) (q (q (w 0x7343f947218286 0x23401f473f9026 0x3b341d2403f8066 0x1d5e0dc87ac811b) (w 0x3014636874f1629 0x28a3acc26104c6 0xc4c476475d9eaa 0x87c30b8a8a8627)) (q (w 0xe9c05383aa8ec7 0x1db650f8eca814f 0x14ca3bdc68d04b5 0xfc404f477d8926) (w 0x17e23c2c3d1006a 0x4c23c3c41704ca 0x7ac6c5402f805e 0xb601680a48f13)))) (q (q (q (w 0x65a3c5c0ff17c1 0x65e0fc8a27164e 0x16620fcc5fb18c9 0x60c0c5478d96e2) (w 0x1e3e2bf80408317 0x21123c8c9b11a05 0xbcc58d4797912a 0x3bfa107c2f1041e)) (q (w 0x1b2a107c20f0216 0x2ef416e81ff0306 0xdf46ec8af91b1a 0xb76550838e8307) (w 0x200442281bf0625 0x3de23d1cf530627 0xa6a3d6c39f142e 0x376a14dcd271d3e))) (q (q (w 0x306c08647af8876 0x42477f47b99832 0x2c241e5887a8213 0xb3a3dec6a50552) (w 0x12ba3e3c20f04c2 0x1f1c0d344af898a 0x1c0454d8d1a8f8f 0x24b40d48eb9085e)) (q (w 0x1f9641f8937127a 0xe7a3cbc797109d 0x23f2404c8f71896 0x1aaa40fc9a1055a) (w 0x3e02257cc47095e 0x4243e38df50ef6 0x3c2441d47c785e6 0x48c427883f108a))))) (q (q (q (q (w 0x48c4224823908a 0x24ac15687ac8247 0x24dc49e892d11ce 0x20ae7c08df4904f) (w 0x117e56a845f12d9 0x20ec42a81230659 0xcb6427883f108a 0x219e0d9809b13d1)) (q (w 0x69c435c42f1a21 0x2a5414d87c70afe 0xbc4190820f0022 0x43214dc2e705e6) (w 0x1c44437c0410b12 0x4243e3857f000a 0x4261788321041e 0x339a107c44108a1))) (q (q (w 0x100a388c2671582 0x18c1fa440385e6 0x8e419447c7800a 0xb9c19e80050212) (w 0x168c244487b85e6 0xf241e68f1d0b7a 0xf244f9818c8793 0x42443d82611932)) (q (w 0x424194418d8806 0xf3617987690793 0x100e474857d0085 0x3e0a0c6c18d0799) (w 0x1da419443cd8afa 0xb9c17987a9067a 0x6ac57c41098212 0xbcc72a88a0867b)))) (q (q (q (w 0x12265a58e6d043e 0x21ee0d3842f1dbd 0xa2473b81831d09 0x87c17382f310c2) (w 0x39b40208371044e 0x1f642c48d968307 0x6ac2178489108a 0x2be41d381a71cee)) (q (w 0xdc4736822710c2 0x60c19e83a68357 0x2eaa0c1c3710356 0x30046d388a5174a) (w 0x39dc14d81ff0cfe 0x1041d383a5137e 0x1ea4737889b16ea 0xb9c1798375149a))) (q (q (w 0x226c56241ab8306 0x10bc4b38ed91cee 0xa6e1d2818305ce 0x69c3618df91a49) (w 0xb9c17882f30536 0x1a1402d429b874a 0xb047d0405b9de2 0x21ec17382f300b6)) (q (w 0x60c179829b068e 0x1a6c66d810880b7 0x16e0c181ab00b6 0x60e366822f1679) (w 0x6ae34d8cdb0472 0xefc1e280730f09 0xdcc293810503fe 0x1aa44be84e90cd6)))))) (q (q (q (q (q (w 0x9141208ea50d5a 0x29c0d681ab0442 0x60c0208327173a 0xc9434d8cdb14b2) (w 0x10bc53f41ab80b6 0xdd452e8d2110e2 0xc9c5ce81830356 0x1a6c1928cdb14b2)) (q (w 0x10bc6d141ab80b6 0x29640d58183034e 0x17a0c1c05b064a 0x8a42e085bb1602) (w 0x60c52c89850446 0x292202dc1ab00b6 0x17e21788451e26 0x60e36386710fc5))) (q (q (w 0x6ae2c185890089 0x1b2c0c1867d13c2 0x14d444741838d8e 0x373214dc8190caa) (w 0x2a3459e84290b06 0x60c1c383890706 0xe1c1c18b7e8307 0x42c33042f18b7e)) (q (w 0x2bcc19282eb0652 0x29ac1888faf1d76 0x30ac192818305e2 0x3a3219ec32505d6) (w 0xed61dc83b50782 0x2e418c86bd1725 0x1f7419381ff017e 0x40e0ad82e90206)))) (q (q (q (w 0x29ac3078add0fc5 0xbc42df8e6f167a 0x6843a142e98306 0x2b043c3858f009e) (w 0xc5c2d984190bf2 0xc9c0d686c90ce2 0x63c08f81fe8833 0x6b420c86bd0632)) (q (w 0x2b543c6411f864e 0x327c2d985430f0e 0xba4310811f05d6 0xed408182a50366) (w 0xcf411a8a6b0532 0x2cf47778dfd058e 0xbc42df85fb1cde 0xbc45358d2f0306))) (q (q (w 0xaec66141038306 0x2582081c1830206 0x16342c288530f56 0x6b40d48852823f) (w 0x220a0c1c1b301c6 0x1c140c18327086e 0x267c3f384650efe 0x37f40d98a6b058e)) (q (w 0x40c7378e451dde 0x2a347d641839b76 0x1b243388890831f 0x39bc72281830a86) (w 0x60e0818dbb031e 0x50c4298e271059 0x16c46f8183029a 0x7e436541ff8206))))) (q (q (q (q (w 0x7e668085611d8a 0x7e441681390305 0x7fc4b0858710a6 0xa94163899f0fce) (w 0x3bbc6fe81b314d6 0x36ec0c78e6f1c8a 0x40e02d810311be 0x3b146cf89c51a1d)) (q (w 0x6ec2c1894f1016 0x60e4b0858710a6 0xb1c0c181f70755 0x161c429807b0fce) (w 0x60e4b085851276 0x32ac6d6894b1c89 0x60c4168f0d031f 0x161c2c288531276))) (q (q (w 0x2c3c08f418392c2 0x24ec2c4894f1b52 0x1f9c405885300f6 0x6cc0f881ed03c2) (w 0x237c0c18549031e 0x47e08189a700b6 0x24ec2c48059129d 0x269c0c1854900f6)) (q (w 0x6cc02d88df0206 0x142c4d1418f8fce 0x319c3ba84990cbe 0x253c6d486d3191e) (w 0x214c2c5858d03ca 0x60c2a487e7031e 0x237c08f882d06ce 0x6cc08189a700b6)))) (q (q (q (w 0x12dc322871e831f 0x15246478bf1016a 0x1ddc39741e586ce 0x2e6c4d184d916f2) (w 0xd9c2a48983016a 0x39ca05ac2df0286 0x3d9c58c87710226 0x36a42c4893b016a)) (q (w 0x45c40581e50a0a 0x63c0f381f710a6 0xd9c2a4831b0366 0x60c08f882d0286) (w 0x16c46f8103134e 0x63e4ef8b188227 0x396c35f8987129d 0x7de24983a7144a))) (q (q (w 0x14142c480b51275 0x63c0fb880b1b52 0x1524429811705be 0x16c46f882d134e) (w 0xe9c7048a24816b 0x2d42c58da901fa 0x79457e40b580b6 0xd9c18d80b51a1e)) (q (w 0x237c4168143134e 0xb1c65a40b580b6 0x6ec3f388530287 0x20b408980b503a2) (w 0x237c4d38183023e 0x32fa05ac10300b6 0xb1c186832701fa 0x6cc1d383ab144a)))))))) (q (q (q (q (q (w 0x31440a184b88227 0x252c71741138226 0x36b4089811f9956 0x47a089c1a70366) (w 0x2cf208fc1a71b5a 0x26ca0a1ca8d0ab2 0x60e342834916fa 0x26920c7c0b50736)) (q (w 0x38c342832705d6 0x25442c588551382 0x165c3bf87050d12 0xbac3f141e59d5a) (w 0x1c144e080e3064e 0x3da437b85970efe 0x25320fbc18f016a 0x124c75180cb0d7e))) (q (q (w 0x165c59b83670eee 0x38a42808aff103a 0x14ac05a81f70b16 0x63c0f28689031e) (w 0x40c05a81130286 0x25420c7c05b034e 0x24f4597858901d6 0x29c40a6807b139a)) (q (w 0x203475688550fd2 0x340471481f1074a 0x152454e811f0702 0x44c0a1852b031e) (w 0x16c0d38103016a 0x1f3403d8e0c831f 0x2d40c7811f03e2 0x11b208fc05b034e)))) (q (q (q (w 0x16c175832701c6 0x79434288dc83cb 0x1c140a1852b023e 0x23842a485970efe) (w 0x40c05a8113031e 0x293a081c05b034e 0x63c08188390b16 0x60c601410380b6)) (q (w 0xe6c0a1818f0206 0x40e02d81a7016a 0x40c089c2bb0a19 0x2efc4f04103834e) (w 0x18e456a411f8d0e 0x116c4d0414388a6 0x21f20c1c599127a 0x47a0c7c4530c72))) (q (q (w 0x25020f2c0b50206 0x7e634981f78b12 0x6b4422807b125a 0x2cc20ffc7d912d2) (w 0x20841ac81391ea2 0x7fc16381f1074a 0x234c0d981ad108a 0x368a14cc0e300b6)) (q (w 0xe9c0c383151afe 0x2a3476c82931ca6 0xbac68842e98226 0x3b641748299064e) (w 0x224214cc113151a 0x3d6418882eb1c32 0x161470f42e9864e 0xa6414981e485e3))))) (q (q (q (q (w 0x128c0928a5e83cb 0x160c3b58c490e82 0xcf617481e50ef6 0x1dec3b58ca51891) (w 0x1dac3bd434985d2 0x79419e834909da 0x494048433d85d2 0x24662b867709d2)) (q (w 0x212c7ab82f112b1 0x235c4c989cb0fbe 0xb1c0f28091067a 0xa6402d83a30592) (w 0x6cc17481ad01c6 0x2d427d8d0e8123 0x156c4db80d50eea 0x264c4128f29128e))) (q (q (w 0x35614c805b11ae 0x149c26086bf0ef5 0x35fc35585d3024a 0x38c06a89b31c62) (w 0x37f40d982e9035a 0xc540c3838106b2 0x3a8a06ac091074a 0x40c4b1895f1d8a)) (q (w 0x3b4435f86ab016a 0x160c27684e90202 0xe0418a80d509ae 0x2446fe83a506b2) (w 0x6cc17482990526 0xc546bf81e48123 0x24472983a7030e 0x2a5459e40918526)))) (q (q (q (w 0x2a340488113016b 0x369c0d3409183ca 0x336c59e807f0122 0x16c1cb81e10d36) (w 0x10bc0ff40d5874a 0x35412082d30652 0x336c59e8091034e 0x13a418340d58d36)) (q (w 0xeac1208329085e 0x2440d380d50c0e 0x35634d8cdb167a 0x40e120889f1b79) (w 0x254c6cf8a1f13a5 0x20044a08821108a 0x1504217812591a6 0x5ac3298b890bda))) (q (q (w 0x2c241ec85d90f7a 0x19a475b81050776 0x36f416f81ad09d2 0x1040d383250652) (w 0xeac0d98b2b0122 0x40c1d2838906b2 0x1a6c66d8b3d1bb2 0x21aa0b5c0d500b6)) (w 0x3546ec816b0c2a 0x6ac091034e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9335174030109896605774),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,2535548817783202240660741470543901),(20,1012654900665982928595003195398),(22,62870636635070970534658183),(23,7969898747490334834823),(26,7822338328240803946633),(31,344403642257122577191379409651488347267209),(32,15033811097),(33,1008911881928704047),(34,1094496220117393614),(36,117660630597718),(44,29319845736439718850330655),(45,123158255853751),(46,703177750965524787600633831443),(47,9150593972991622889519),(50,1058470169931014317),(59,73450656103665879947215002),(63,106114214764689),(65,1089975026156232870),(70,8855306453474908422288),(71,14362001441),(72,123158255820975),(83,9298280515572252205216),(84,708186330525489717430808944659),(85,1139547611096924190),(86,12987070831177367224352),(87,1116978473857425467),(88,52174511276858908223245567086349860904),(89,73449401725068868234485894),(90,1121496924610199720),(91,127242468005662085500534803),(96,7969961829224555110547),(101,8458230324886023307713366859161626),(102,1012654900665982928595003260938),(104,9150593953745940783137),(105,309521584070553912365539541018),(106,9187487461139042173100),(110,40546383056589018126502645403584004248),(115,16644685902),(118,15033688160),(121,10551929453568162258970),(122,87421711753363),(129,626472924365948355293752991913),(130,963857191877664907),(131,864778000343957537),(132,76171514141193877023252652),(136,1008893188151312417),(137,12953444525),(139,5111781306086415294320222111416352),(140,10604142622),(141,7600761203479598972961),(142,564567458777279922725404704904),(143,991322),(144,76170370100764090078830625),(145,9298167939323516395550),(146,304929226564942218855117852717004932661280),(147,14631485530),(148,39881059124834366779722213053869162543),(158,8264961087019841667105),(159,1121528814205796553),(160,76171182131329593450250374),(161,8707791041080834400337),(162,1982623),(167,100061598367774),(168,1825612478804273427332050008104978),(169,8966135553199758000274),(171,9187573026783048908948),(173,873798942822842502),(175,36391551637595043261283717482605068422),(183,981886983952629915),(184,64080595611984007657504902),(186,8412589094907057373352),(187,41376765158451886749635857564700917900),(189,869297544030838929),(193,871585958838908400247044276256),(194,39881586512057762335909090680954421278),(195,103916131229862),(197,8154397715624180719752),(198,9298280512273448853643),(199,71334224208541891988955166),(201,8892258482369363951663),(203,5132014198392018483708466155389073),(211,1425454),(213,16309264599),(219,1008893188419747873),(229,819734305139449887),(241,58639654547857849170731153),(251,123159194632278),(252,123159194689632),(260,282280554095039643588122443794),(261,873790146729820294),(262,873792345753075846),(263,932357836365152397),(264,124804368777350),(267,1022419930287661190),(268,4543774792309250267784295627235464),(269,873791246241448070),(270,873793445264703622),(277,107214464712872),(283,100067236446375),(284,95668787273862),(285,100066833784966),(286,113261911859231),(297,138554573168781),(301,1982578),(308,837765199746654346),(309,128657223237738),(310,1053944579131490442),(313,1414190210337841178),(314,6715331001493094449206),(315,113261912899742),(316,1116998272919207993),(331,465519862336850895076083253388),(333,1099011914909589718),(339,16242098358),(340,8265118743802991411374),(341,940906974040069923420387377230),(343,1094498968627798197),(359,824257149844930711),(360,14362894439),(362,76473745663674068514472104),(363,1094478076094898315),(365,8966086009753754329254),(366,623994324019996184319710838956),(370,11289920813158069854226),(380,837769598330101906),(381,5111677298568978037444087913127968),(382,1058448728715944075),(383,66496823753066854013345931),(386,123616354638624696568184866),(387,15034138720),(388,73449401725068867697614982),(389,76473745663674070125265049),(393,8265006123021954187297),(398,6368958896100940945220405467365416),(399,16912449623),(401,76171514199765411928866988),(405,16913186940),(406,343044507442818028933417540403493760925726),(407,477896845173195353846318374943),(408,57491443542417847953778846112267100186),(421,1058458625931436205),(427,842273747041968275),(429,102816619511955),(430,1094498968963309715),(433,1032515439619671655611281924127),(436,114859759342597481028821024),(455,8707921672962785812686),(457,1135012671898730652),(458,240188176272882659873069162527),(470,12027736550504451858438),(471,57491443542417847953778846112267059206),(473,9335174031209475530930),(477,626472924476808986263375126680),(478,129206173704365),(484,102816619585702),(486,15100198959),(487,9187577552375190749378),(489,8966176081197418266670),(491,73753441132045579616444594),(492,16376553667),(493,7158178969948368552070),(494,614090803299794664214959431761),(496,117661570236615),(497,113263121064070),(498,6493974576207536152712),(500,20771479611373918284407259527203119136),(501,125732122559049518329413640),(502,7160294778276284340555670570369083),(503,128106930692230),(506,53198934889711963091337350),(512,7305707883242900865159),(513,864791739540963375),(515,26296350451642499535708185),(516,71031550063315563897413778),(517,12175328513094859710474),(518,13282196222757367775272),(520,14020646961053199835196),(521,711652310518341665),(522,131957033336999),(525,1053963823470985419),(526,981897982156300426),(527,76472675437228434505547921),(528,1053962173263995018),(529,1053962173398212746),(530,1117026864315777211),(531,9335174029561348718773),(533,8412557569709665632395),(534,517249969260297448407461202620828797698114),(535,106115153797167),(536,307042076882487431396084695084),(537,963872585375948886),(539,8965941876972485673080),(546,62266173684730159453765679),(550,8670987651866951114927),(556,837755300987322429),(559,1080987069696835665),(560,871584749913088801011032358944),(566,86446239720617418101612566),(567,118209714184223),(568,2398346975798534291481),(569,6678442016945168629896),(570,37222805922695227471906260298668179487),(573,8412728724089973784721),(574,12886392896),(575,8892357587952331268290),(576,66497377218441109954527372),(578,75264524470952838343073969),(581,1080981022584717456),(582,1080987069898670224),(583,1085491218207842461),(584,1080987070167130256),(586,2434178864865136788155144104992786),(587,309514329630174497402702397472),(591,710651029405472784137509625887),(594,1121530463943147702),(597,981902380739747986),(598,981886983952621703),(599,1121529362753675410),(600,1089990970954113170),(601,123157516910679),(604,711654513232846881),(605,1094498968694907063),(606,9298276005923229507643),(609,113262785183791),(613,684603224963620951),(615,616567288468406004137051144360),(616,8117436682278578372756),(618,86871083106383),(626,136905573982419),(632,1008911879848984609),(648,123709622239385),(650,29319845722916825407553568),(656,37887561902400022072087298787364708488),(660,460561452940104994336547504170),(668,15033327712),(681,8892357580805304238225),(682,123314123386407213708361757),(683,9187564032778806075537),(684,2031845),(686,9335079443522806939842),(687,7674768869354546372753),(690,1116991675648278696),(694,136905574064289),(697,100067639132328),(698,1135030266232520860),(699,7140032177226632345236223594078240),(700,136353266655263),(718,73752739939530917873901651),(727,123160000331872),(728,9335174030106943537182),(729,1982691),(730,500915584819723041118006952914951292125218),(731,72846451628423431014703272),(732,240188176272918688670088126495),(734,16175112400),(737,8892393620597372199057),(738,123708011577489),(739,136355549880497),(742,129204361732241),(743,76169447853639547732762748),(744,13724918087124272185396),(749,1026926829993582758),(750,131957033337000),(751,136355079848104),(752,123708011520145),(754,309519165923766794971609792538),(755,14020088509750529499165),(757,16644571200),(760,954862089062776981),(767,1843278),(768,15704965226),(769,309520072839559989372977274906),(770,76473745668181519654199490),(771,1121515067424448672),(777,1058458625931321514),(778,1139547611231813799),(780,76171477315285562806427817),(781,1080962878159519856),(782,9298240007368015610001),(783,16644784218),(785,1008911880251736097),(786,1135039063399170220),(788,9298140900131283918875),(789,9335151509912937783469),(798,7600770207383070752815),(800,873798944970449034),(806,73450287285877996604579978),(813,66496823744058005491163275),(817,10551929468961325047834),(818,106114483200145),(819,100616656593031),(823,1013416031581216913),(826,16644522042),(832,1135041812513849524),(833,1135043461982617780),(844,123314123386405014953541657),(846,1982689),(847,69290471925446561645673534496610443293),(848,911220587444230069240163860512),(849,14362787926),(851,96768432398367),(855,1121520015226888345),(861,8458074324795364698291946002014234),(863,133604757184693),(864,1121515066753458342),(871,14351864145614343323654),(872,123708011618461),(874,869297544165040273),(875,15089733908562725388294),(876,5111761502069282085085689812615227),(877,15089887040847405711394),(878,1445717610041507888),(879,3514655),(880,3547451),(881,309519165923766794971811274812),(882,124807120593075),(883,981883686357368922),(884,14499591248083033849922),(885,309517654212968340240143351840),(886,4612122915974116999197),(887,3547417),(888,864776900026572833),(890,3416349),(891,16644292638),(892,7674638256168789745799),(893,3023135),(897,136905573982361),(898,3547423),(899,129207784546474),(900,2434136757675242934504849286643736),(901,68009641239055374371422353),(902,3187015),(903,3219763),(904,9298240006267967332491),(905,71633024244755130426712096),(906,19647258394225192691089440),(907,10551974491763392094230),(908,100617193595030),(909,1022435325195247754),(910,14942313105852063088706),(912,12765583798203610259485),(913,3350845),(915,819751900950143110),(916,3416379),(917,1008893184392421393),(919,12986944727088460570656),(920,711649014735487006),(921,80273610948710),(924,1134993977180651599),(925,1022420482056929455),(926,3547457),(927,6715317487941540298785),(928,136905507012789),(930,129205167055014),(931,702641815480746012),(932,12215058456),(933,15052993570294320398402),(934,1053922586415644778),(935,1917155),(936,136355885326525),(937,119311441518770),(939,11806208973589243486237),(940,8965959893570219761815),(941,3481935),(942,37887561969263292668491353677217603729),(945,1139547061341257901),(946,16644759648),(947,3449175),(948,9298280542513843822759),(949,1121529911972389045),(950,10588994080701652656157),(951,3514715),(953,76171477306278364961145032),(957,1982567),(958,1558361475654434842),(961,277331515939597768003812868140),(964,65289410557456870878118033),(965,824242854582894678),(967,13892960409),(968,8892357585753643434160),(969,9187564022883134308521),(970,11678310537),(971,4868332949770555592031013840355358),(972,1094475326913101992),(973,8855446014478036377647),(974,14362869824),(975,453113559839192391425502478367),(977,1008911880251703329),(980,1026919683100868776),(982,309520072249192106574746091552),(983,111611974221965),(984,8633923006042299809964),(986,111225787599529900205940815),(987,8707912655866718191784),(988,5050884557558932928429125058838662),(995,53199119393185895722131595),(996,1121529911972421813),(1001,109412398870107956041179215),(1006,100617461899411),(1008,15033876576),(1010,23021327195927062636994912010663819882326988636182),(1015,810742502202212376),(1016,6494033124652764766344),(1025,8412584596254762442891),(1027,8855148809893817745441),(1028,792357796324581029851909455904),(1032,34156139261156903793066016),(1039,9298239982621621100591),(1041,343044507239979073989135290770696922464286),(1043,343044507239979073989135101605219794280480),(1044,5801363422547628973613459480379424),(1045,1089984370125357103),(1049,133605831123122),(1050,133051511152670),(1067,1032515441575152628214060523546),(1068,819735405792378934),(1070,837749804301860922),(1071,58034269170230913495998497),(1072,106115422879917),(1074,927821796849270862),(1075,67706930240863943483523105),(1076,963869287847886934),(1078,981864992377716826),(1079,67707483634178956253610118),(1080,1008886590141939808),(1081,1414228693312036890),(1083,777488611213829415970521333810),(1084,1022423230030520473),(1086,8855364983771751915550),(1091,309519165813032273038830600224),(1092,1121529913449144499),(1093,1135006073687965820),(1095,9003105606939157643476),(1096,2031858),(1097,1094477526070575272),(1103,1139547611231813809),(1108,139104932790485),(1117,1491031),(1144,1031429878388105249),(1162,16912924796),(1164,16107069552),(1165,65893393987040002270527634),(1168,1026919682631073959),(1170,1008919576833032288),(1185,810742502202146832),(1189,869290946961080477),(1212,1053941280395296874),(1224,1103514962096447634),(1228,16644915306),(1238,1080969473349263407),(1240,1026942225639678146),(1241,2031830),(1242,79172957757471),(1243,3383583),(1245,1117015863091576921),(1246,15839617219),(1248,10551947470165694996502),(1251,3383611),(1252,9298276039463033012434),(1256,1026940026280878283),(1258,8412670175645416308881),(1259,100617059246215),(1260,874061838917253948377129148448),(1261,8670739917045080899614),(1263,12282380311),(1265,16644489303),(1266,16644751542),(1267,2031798),(1268,1008911880251637793),(1270,14630723674),(1271,109962371203209),(1272,981870487519322139),(1273,132502896615594),(1274,132506923163821),(1275,139104596893867),(1276,19647258443766438262210586),(1278,136904768675993),(1279,1139547611231568050),(1280,1139543212648317130),(1282,8966144539505473159327),(1283,1121530463808848073),(1284,963850593868234838),(1286,1089973376687399081),(1287,309514329630138468605683433504),(1288,927843788423381039),(1289,132504104542368),(1290,29319845686869884500394006),(1292,3383643),(1293,2892123),(1296,3121499),(1297,1134987379708313724),(1299,9335079445721964413122),(1300,1139531664957218976),(1301,16980418780),(1302,136353267761230),(1303,76472675473257231524511897),(1304,9039985566143269421200),(1305,15033172055),(1306,117659959279646),(1307,96768768712843),(1308,8265069192660271874206),(1309,1139516820342284448),(1310,138552827887740),(1311,12885614656),(1312,3416445),(1313,1121529912374952103),(1316,136354475982944),(1317,14315123807345938333762),(1320,136350045757470),(1321,136353804435486),(1322,136351656951838),(1323,139104933011672),(1325,16309330098),(1328,1058448728581857446),(1330,9150593972441799966753),(1334,1139547611231699122),(1335,3416411),(1337,117661167575174),(1339,16644243480),(1340,1134992872366907451),(1345,7158183480145871257746),(1347,16309330130),(1348,102816149790859),(1349,1117025214578163880),(1350,106115154436265),(1352,837756402579202075),(1353,623996740063539188497021026335),(1354,2040037),(1355,102816619372691),(1356,132505715417264),(1357,3481969),(1358,1135030266030686301),(1359,129206173802669),(1361,3383659),(1362,9298167906338033598497),(1363,6494024117452704669832),(1364,8966176069101918019757),(1365,9298244509318241452204),(1366,102816149790893),(1367,3579078226246335963158),(1368,104576031436796394391986205),(1369,9298276025712023183453),(1370,37783101309053563100954672),(1371,14429585455),(1372,76169447916702588443394204),(1373,8892357580805304344770),(1376,129207784136843),(1377,129205167063215),(1378,1008893187614048303),(1380,12685009069),(1381,1139540462862196909),(1382,11745444009),(1383,1139544860908855477),(1384,96218610188433),(1385,13023883234188380749871),(1386,1080977169931051089),(1387,13087531094),(1388,837769598330101899),(1389,14020088508102268911676),(1390,9335147007963584495797),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,96768768565387),(1394,76171514199740671709274281),(1395,8929061901823508857000),(1397,9187505493132019597506),(1400,136903694622889),(1403,1094477526070542490),(1405,139104060383445),(1409,105565330923584),(1410,9298122867041077305433),(1411,1121530462063894697),(1412,9187577550176570228888),(1414,1085496716571312273),(1417,10551929440923711389721),(1418,1094498968359362743),(1419,10201489432),(1420,27808651527885493341773846),(1422,11806479192865420607517),(1423,1116971880478793759),(1427,8412728726838417309849),(1429,9335174016363987919017),(1430,134702725243050),(1431,29319698112917294823981078),(1432,10551803340134145040406),(1433,104576695564622343550132250),(1436,716157013416132753),(1438,1026921332435419304),(1439,136905506873557),(1440,13577312604388730871887),(1441,8966176068551893532811),(1442,1117005966950203423),(1443,12987052816778924392473),(1444,106114214789265),(1446,97318457368710),(1447,139101174235293),(1448,1085496716772614289),(1451,100617260744872),(1453,106115422724249),(1454,9150512885652569923662),(1456,309517654397557380915957006361),(1459,73450914385104509913620614),(1461,1135039063264878779),(1463,29319808824921777947009053),(1465,123708011675801),(1468,1032515441575152628765896966170),(1469,13356163207),(1470,1094492919233421465),(1473,14161469587),(1474,1121529913046130869),(1476,1139547611231781084),(1478,133603213631638),(1482,869297544366383261),(1483,11677196305),(1484,851278747542053002),(1486,12282380423),(1488,15705227370),(1489,133602944999571),(1491,100617260769454),(1492,1695774),(1494,37782510941182860168790047),(1497,1139544860908806301),(1499,846779546028187787),(1500,7674768860558251925640),(1501,1121528812326428817),(1504,73450582451812417874051225),(1506,16711876725),(1507,12765709898993713274909),(1509,544757697290793403921059741836),(1511,2434178864865468816020628893401122),(1512,29319845722916825407553565),(1514,9335079443521531822237),(1516,14020088509751939129436),(1517,1558361479949549659),(1518,113259362172975),(1521,1139544311555875029),(1523,869298093920854161),(1525,16107880560),(1526,132504104468625),(1527,37783211944481459865616416),(1528,37783211944482009621430304),(1529,65289927314005407328051336),(1530,71032435610616092207415434),(1531,8892357563211104788625),(1534,1139543212648243401),(1535,14362574876),(1537,9150422813660022513722),(1538,133603213631654),(1539,65289816489413132611166344),(1540,1121529913046393045),(1542,2150183021712667094620374800023562),(1543,1139547611030003880),(1544,1139544862318362829),(1545,76473450479740094625972418),(1546,16712106073),(1547,6040436766),(1548,9187505488733838868674),(1549,9187505488733100589209),(1550,7896044216647773003834),(1551,1139539913106604205),(1552,76473302905787504613982402),(1553,11806479192865622130720),(1554,11806479192865622065184),(1555,139104932921525),(1556,1026919682966642856),(1558,842273747780214938),(1559,134706416558269),(1560,1139539913106366621),(1562,76171514204273411079438536),(1565,851282596369686674),(1567,878307482668359705),(1568,102816082665617),(1569,1099011913835520147),(1570,626472924476854024459007885506),(1572,136905506881717),(1574,1134963187700703323),(1575,34155991763780352463994912),(1576,702645114417979425),(1578,106115422855328),(1579,139104932790453),(1580,1139547609687883957),(1581,133055269552158),(1583,76473745654662473696542925),(1584,7895909108658951888924),(1588,111611974123661),(1590,116009685147786),(1591,1058448728716075162),(1592,73450656238788712510881960),(1593,14020088505352482938909),(1594,76169411027718040785748122),(1595,927841589400092719),(1596,819741998902067247),(1597,4464548965583463874585),(1599,8412728729037172129949),(1600,118211325837456),(1601,11806208973589042167833),(1602,851283146058317978),(1603,819734302320672799),(1604,819754099772031030),(1605,136353804828750),(1606,1067482319538225327),(1608,133605831155925),(1609,927841588460568607),(1610,8670879537985821442187),(1611,8892389116999019921583),(1612,132502896590993),(1613,981904030141407378),(1614,100067303571590),(1615,139102986346675),(1616,132502896558225),(1617,106114214781073),(1619,29319845736440270149992480),(1620,8670987648019868237962),(1621,106115020095645),(1622,1094478076094660755),(1623,76472675500278829288685715),(1624,7121294492848293650486),(1625,1121529913046163637),(1626,106114684543121),(1627,103366643761299),(1628,133053122068510),(1630,544755278406032920444406988938),(1631,711654512695975969),(1635,8265082710607321956496),(1636,9298023808193931911324),(1637,873796744135131270),(1638,8966135548799832473746),(1639,873794544776331398),(1640,11806208973588706598929),(1641,73146875099734884410867846),(1642,871584748658467005220858331168),(1643,76473561110659443088392348),(1644,136904768397491),(1645,1876088),(1646,1135020364116910111),(1647,309517351981630540618521763869),(1648,1008885487811289135),(1650,1121528812259319953),(1652,96718677547955175890878481),(1653,873798944165191818),(1655,7600896314770914394139),(1658,113260302041135),(1659,62871743471239490652143663),(1660,13825917006),(1661,128103306305670),(1662,16107618416),(1663,1008893184392683567),(1664,106115020071065),(1666,14362591262),(1667,1753270),(1668,869293696008708198),(1670,100616455315609),(1671,12987070831177165439005),(1673,119861130215514),(1674,554660008826812758685718421535),(1675,113261375897744),(1676,7305658338148569120903),(1678,702630267856855070),(1680,103366643605651),(1683,564559297937638673671957897362),(1684,837768498281513018),(1685,8412526042313250930856),(1686,842261101920067731),(1687,16644964464),(1688,9298140877039728304144),(1689,56523923687580202316316702),(1690,810742502202261534),(1691,864790096045736000),(1692,824256600088977543),(1694,102816283992218),(1695,995415378779332754),(1696,837765749569536138),(1697,1139539913509036205),(1698,1134992874514653275),(1699,9150287705671201398812),(1700,1067478468093370536),(1701,65289927305010855409795206),(1702,9664389136),(1703,73450287285877996604506250),(1705,12322906976431257542726),(1706,968374537145409671),(1707,12986944725439192760337),(1708,711652309310234648),(1709,819734302320672815),(1710,1982678),(1711,16644177936),(1712,1139547611231781052),(1713,53199082463666751790989448),(1714,106115422920864),(1716,96768768680071),(1717,56523923687580201645129758),(1718,71032730812578761746538634),(1719,1058470170803527855),(1720,1058448728514551943),(1722,123709286932626),(1723,136905372663977),(1724,96768768532615),(1726,12215107614),(1727,136905574187175),(1728,1049464069583937707),(1729,12987016787981905813536),(1730,136905574195369),(1731,96768163962911),(1734,139101174456496),(1735,119311441518758),(1736,9150593984537166274607),(1737,12765628834750780792858),(1740,123708011577497),(1741,1139544860908757149),(1742,75264044968212307621019794),(1743,86441406101644783734988825),(1745,16644833376),(1746,8043694749126906568850),(1748,1117015867252736089),(1749,716156463526002742),(1750,106114617516192),(1751,134704335896755),(1752,132506721837229),(1753,9298212923638247186507),(1754,7896134288640320413774),(1756,100617059377297),(1757,139101174358189),(1760,129204428857517),(1762,129204428857483),(1763,8966171581996776964242),(1764,626464157735231702525732356240),(1767,15637799081),(1768,9298280541963685331113),(1769,8929233055652651655215),(1770,1121522216330772632),(1771,58639839069350577686372486),(1772,139104932995265),(1775,7121262966551994310710),(1776,7969808679346547925128),(1777,12987016787981637378080),(1778,981871590655615111),(1780,1121528814205788361),(1781,1008925627905581208),(1783,128105386942614),(1784,8707921672962785788108),(1786,16242032718),(1787,12482961466),(1789,136905574064281),(1790,139101174407344),(1791,9298086833846011830353),(1792,7600761199081552486428),(1793,8412539555311223431340),(1794,4929100957977402469016370397888576),(1795,981899631557959818),(1799,129207985979598),(1800,7158178974346951868550),(1801,16175112368),(1802,1982551),(1803,1026919682631098536),(1804,1121530463741468822),(1805,7121168378859754864656),(1808,7674638263316085186705),(1809,8707921672960638042284),(1810,136125575894832257351907518491613175422997),(1811,139101174227101),(1812,106115020087453),(1813,7158160955549590634634),(1814,7158160955549053763722),(1818,7121199905160819875870),(1820,133602945179814),(1821,1121529913985654965),(1822,9298240006267967209642),(1826,1116991675178483832),(1827,309519165923789311318398599185),(1828,15385147566806989758493),(1829,133055941099616),(1830,13355924648408021327914),(1831,132503701938349),(1832,8043492070650799120522),(1834,132504104689837),(1835,708166386865487349836331925536),(1836,79171682951199),(1837,118209782366361),(1838,1139543211641249949),(1840,1139541010403442861),(1841,1094477526070599854),(1842,106115489980589),(1843,124806650757288),(1846,106115422871725),(1847,106115489980585),(1848,65893947393870761792094364),(1850,68915671624569631903293594),(1852,1094478076094898346),(1853,133603213631623),(1854,8412557571358731862166),(1855,8412557571358731853959),(1856,102816082665638),(1857,100617126535303),(1859,14429896734),(1861,139104932831445),(1863,16711819465),(1864,75263934283211826116313222),(1865,6973711525362110013470),(1867,1657454962584387632),(1868,9298240006267967250602),(1869,100617126535337),(1872,76473745663672971553325268),(1874,1135044011537268916),(1875,58639839069354975732777094),(1876,100617059377302),(1877,846779546028318867),(1878,9298275989428407902297),(1880,927840490828922958),(1881,136350045691951),(1883,139104933011688),(1886,981870484633411611),(1890,1116976276981891161),(1891,264946977058585753522872246294),(1893,11585118260681968443421),(1897,47524079486250547640523421628393324575),(1898,14631223386),(1899,1491059),(1900,1008905284121591904),(1901,9298086840441269624910),(1902,16644980918),(1903,136355684024416),(1905,5801279234161443803774831741747232),(1907,8892258491165993844880),(1908,1008919575893114911),(1909,41875144472763757057525538908229812372),(1910,98967590600806),(1911,139101174407328),(1913,10469695516),(1914,837756401773658159),(1915,1085495067438088337),(1916,981891933634019483),(1917,869298093987979409),(1918,129205167055017),(1922,11806425149670160719904),(1923,927847086958968896),(1925,9298240006267967234218),(1927,37783396411922745173213213),(1928,1103505066156212320),(1931,123159999938607),(1932,1008893734148235281),(1934,16711983320),(1935,711652310853885985),(1936,869298093920878737),(1937,138555110088899),(1938,1099011913835569335),(1941,963857191340261423),(1942,118210050842771),(1943,11806461196059701379097),(1944,100616455266439),(1947,13825138766),(1948,66497856824778177679360139),(1949,133605092679827),(1950,11677589535),(1953,842273197621600390),(1954,9003105606937009897652),(1955,1085496717511073962),(1956,68916594056362102688456841),(1958,435807790716392139002920181894),(1961,864778000075071521),(1963,309514329630138465305336471574),(1965,981904030141407387),(1966,4543774792309250200227002211983496),(1967,131957033476264),(1969,7674696811760307019912),(1970,9335174031210750632114),(1973,11584825526706189361181),(1974,1139547611231649980),(1977,5792966772361025167496),(1978,8412584591307429970059),(1979,8265069192108837552161),(1980,14020088509750865256508),(1982,864777996719628321),(1984,86868264345647),(1987,138555109589116),(1988,16241918016),(1990,1139543210835968173),(1991,37222846487516248237786056321920041104),(1993,794830952076878642830650073119),(1994,1491103),(1995,134702188167317),(1997,132503433502889),(1998,79171682951215),(2001,9335142493365619548306),(2003,1085481872895901865),(2004,37222603133264535107638522633937584175),(2005,40047374898444427758836872034806734993),(2010,133605830647955),(2012,968389929100058772),(2014,856725236946700783730016108570),(2015,58035080944080237218766879),(2018,8412692694742863511746),(2019,1032515439619671655611617468447),(2021,7600743148397011410975),(2022,842270998598467723),(2023,4462655056206179551408873255616652),(2024,1094498968694833299),(2025,1094498968694874259),(2026,133603750527158),(2027,856730678146176996341057290266),(2028,12483739706),(2029,69291121041790809157195973726378098714),(2030,702640712008851484),(2032,12765561280206010277919),(2035,8043645194133748531233),(2036,100066161975343),(2037,8265006119719660691487),(2045,309517351981630540618521722909),(2047,1135030266232520905),(2048,12214992912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088313 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x270449680eb03ed 0xb341d5416b810e 0x24478b81a683c3 0x6cc0f0811083cb) (w 0xd0439686df02d6 0x5ae40081a5029a 0x24b467082cd1969 0x254c0b588450b1a)) (q (w 0x69c469804103ca 0x1f620b5c05b0122 0x1f6439582cd1e32 0x69c1ac83a5059a) (w 0x2d5a0f0c09101aa 0x5ac16f8091043e 0x69c21780d503c2 0x36440d340d58122))) (q (q (w 0x7862c5816b8122 0x7820f2c42f1089 0x35402f41e181aa 0x17e04881e1034e) (w 0x2b140f0c42f034d 0x7de0d38dfd05b2 0x8845ab82eb1c95 0x10bc048805f0b12)) (q (w 0x7820ffc091034e 0x24451c41e18122 0x24b466f88208533 0x234c4a9896b12e6) (w 0x38a421782e9953a 0x69c0ff805f0532 0x374a0ffc05b0122 0x6b42c5832705d6)))) (q (q (q (w 0x69c0ff8eef03ee 0x1e620fbc05f0122 0x18cc1d241ff8442 0x1aa42d984cf1c46) (w 0x3b7c112822103fe 0x24402f81e11e22 0x2443cc81f700b6 0x28e20f0c05f0442)) (q (w 0x2440f085870b0a 0x7de349891283c3 0x26dc09d8663178d 0x1cd442581ff9432) (w 0x12fc5e742998d26 0x179c1b486b904f6 0x1bcc3d9817f02fa 0x212c4ba813b03fe))) (q (q (w 0x2c741cf823f10ea 0x1a24349868f06d6 0x1a4c14c88f30aa2 0x5fe15e81a682fb) (w 0xbcc58a8b8302a5 0x2ffc11a821683ff 0x135c3a7874518de 0x3c9213dce1505e6)) (q (w 0x2d0c4ea8c6d0cd6 0x90c05982171ec6 0xc9c73187df1266 0x21c6028e7b1126) (w 0x26cc5ff884b00f2 0x3854179869309ae 0x69c3a785bb0772 0x135c45d81ff04f6))))) (q (q (q (q (w 0x9ee0be852b1c2a 0xbac33683d71891 0xbc629186ac8533 0x9ee349827b11ad) (w 0x7f419ec2c70755 0x34242ee87408693 0xe6e1d58dad0592 0x2ffc22c85ab0d3d)) (q (w 0x2bac1cd85a903ea 0x25dc4898e150a3e 0xe6e26b89b30d26 0x7d435b855117fd) (w 0x197c1d283ab06b2 0xe6c62486ab1a12 0x135c4d986931c2a 0x125435b439b9482))) (q (q (w 0x154402e8ecb178e 0x135c19d8bff08b2 0x1a24349868f0d2e 0x290453787290dea) (w 0x1760a68b130dfa 0xeac1ac8873174d 0xe6c02e81f5074e 0x201458986fd0e52)) (q (w 0x534683833b0d5e 0x26cc3498bad12d2 0xf54205405d89ae 0x1ad427f85e309c2) (w 0x15342a785d10e96 0x424d8fe10a66 0x1b6c10487550f4e 0x3094641823f04e2)))) (q (q (q (w 0x29043b387351846 0x1bf437f89b714de 0x1a3c34b80eb1626 0x61b0814d0d12) (w 0x3094139823f0e11 0x290439a86b51846 0x1a2434b86fd136e 0xd84349897510ea)) (q (w 0x8244ef89c08413 0x44028dfb0cbe 0x135c68389b30686 0x5344ba891110ea) (w 0x23cc1b08bad12d2 0x82616f869300ba 0xce4172870f0e49 0x3094077823f0602))) (q (q (w 0x1cd44e08b131846 0x82439689c70dbe 0x534344868f0d2e 0x826349805d11e6) (w 0x9c22983eb0e95 0x172409985ad0dae 0x150c2a6854f008e 0x3f8429982f10a46)) (q (w 0x136c07884dd100a 0x2c4c07184df01de 0x1ca436f876f1382 0x21d410483410e5a) (w 0x25a40a689751222 0xd8426b89b3175a 0x9e349805d11e6 0x1ca41a180010681)))))) (q (q (q (q (q (w 0x7bc4028b130dfa 0x5f41b08bff004e 0x2eb44b4805d11e6 0x244443a84d7029a) (w 0x634989751096 0x9e1d38375014d 0x1a4c09380011325 0xe9c21b80828003)) (q (w 0x32d40f382d3059a 0x10da023c3250d36 0xe9c1d58083050a 0x176192869b1692) (w 0xe9a041c76d1661 0x2de449c40a7830e 0x24ec76986850dfa 0x15b40fd83590aa2))) (q (q (w 0xc5449e881b0366 0x1b441d583a5061a 0x5342be89291bfa 0x20fc466857b1256) (w 0xeaa077c57f0b02 0x1bf2078c1e10b4e 0x2dcc0d98ed31c92 0x18e42fd828d0752)) (q (w 0x20fc49e855101e2 0x15ec49588cd0b02 0x123c40d857d1252 0x1d8a078c1e10afe) (w 0x345a078c0f11bb2 0x3c47588a8d0bc2 0x7842bf858101de 0xb2416c8d1681df)))) (q (q (q (w 0x7842c0857f01de 0x2c6416f859c81df 0x208454e81b50106 0x3c64b980eb12a6) (w 0xe0465581f10119 0x1b247458a48811b 0x234078838319ae 0x16142c488451282)) (q (w 0x24b44008f110b1a 0x69c020842f11a6 0x3bc2ff809100be 0x20fa046c5ff00b6) (w 0xedc58a40ef9f96 0x3484078c20d0422 0x154c67a41fb9cf2 0x9c61e483248413))) (q (q (w 0x1d6419342738466 0xc062df8d4885cb 0x195219cc2570545 0x376400143418cd2) (w 0xa6e0d5829a8007 0x27ca1a1c1b51b3d 0x77c17f439b84ae 0x7ce0f9870a83bf)) (q (w 0x3fea0fdc2d703f5 0x384c3c842d78aa2 0xe8e2bf886e85ff 0x1721dac21f0f8d) (w 0x201c414405d804e 0xf5628b8bf28793 0x30320bac22b02e9 0x3240604207840e))))) (q (q (q (q (w 0x326112815e8183 0x10aa0afc3c71f55 0x159c0cb416582ca 0xf5e10f8f4c832f) (w 0x1e4a1d1c58d0745 0x120c0af43eb843e 0xf5e15e83d682bf 0x399a205c4390841)) (q (w 0x3f321bcc37d06f2 0xde4364441982d2 0x162c04381e486f3 0x23404881a702d6) (w 0x7960438e1a82d7 0x1086299864b1c99 0x10a60438dc1034d 0x16fc4c080450d89))) (q (q (w 0x15f44d940458b82 0x3a0b5c16b0857 0x5aa22ccbf51c1e 0x5aa081c2210206) (w 0x35fc05340b5816a 0xeac14280b5062a 0x3e72232c16b074e 0x3caa244c08d0d26)) (q (w 0x69c5a484890b02 0x1194303850f1b5a 0x20c425446582d6 0x1352244c8251326) (w 0x11940fe81e90d26 0x1ec046448f811a 0x12542be87d4892b 0x125623281fd091e)))) (q (q (q (w 0x123c24a857d1081 0x2d2232c46503d2 0x123e43083a506de 0x303c05a8dbb15cd) (w 0x40e0b5889f0206 0x11940b58dfd01a9 0x40e232805b0206 0x5ac232822501a9)) (q (w 0x2d5c21b8768892b 0x10de081816b0d36 0x125421b822101a9 0x33fa21bc46502d6) (w 0x2434046843719d6 0x10de23281a7085e 0x10dc24ac4650121 0x5ac71d80d4886f))) (q (q (w 0x233a06ac14508ca 0x4120a2c8d70d26 0x28c466986ab09d2 0x17c04880411c76) (w 0x14232816b01aa 0x119402d8437001a 0x69c21781e480b7 0x9c0f38089011a)) (q (w 0x123a013c05b02d6 0x9c4013822f058e 0xc547ba402780b6 0x386c041882080bf) (w 0x11c16f80e303e2 0x5ac192832900ba 0x2ae2023c8d30112 0x2d34110821f00fe))))))) (q (q (q (q (q (q (w 0x10bc4b980470472 0x16c0138495034e 0x10dc002810308ca 0x2d34120805e804f) (w 0x1434d8cdb1afe 0x69c2178ce0808f 0xc9402e80a71a4e 0x6cc1d383ab008e)) (q (w 0x1a6c66d808d004e 0x34008846502d6 0x11e0f08027886e 0x2d202dc1fd17d9) (w 0x284c1d58285090a 0x176013816b074e 0x16c046844b1dcd 0x9c023805d03d2))) (q (q (w 0x336c72a810880bf 0x5ac0138dd90d36 0x7a402d8d168113 0xe5c089808d0896) (w 0x376418681f50112 0x11c02e805f074a 0x18ea02dc16b004e 0x17401386ad0b56)) (q (w 0x2260b5805f008e 0x175405a83150ad9 0x11c02e80270112 0x9e0b5805f074a) (w 0x9c10f811316ad 0x7dc024402780b6 0x11e113850f15d6 0x16e2be82d11225)))) (q (q (q (w 0x1aac335805d88fe 0x18e41138479008e 0x130a023c28d050a 0xca434983a315ae) (w 0x69c00589130472 0x1243498bdc80bf 0x17c2a98abb1902 0xa1431c82270cd6)) (q (w 0x2b9c0d382f5051a 0x9c10f8b57044a 0x324427182a880bf 0xa5419f40898caa) (w 0x1dfc39e86e1184a 0x264c4b488d70b36 0x14fc703408d8d26 0x2340d9819b00a6))) (q (q (w 0x331c28484cd0866 0x1d3c2fb844f13a2 0x9c22980430112 0x2b2044c4f5034e) (w 0x23b447a88c715a6 0x37da046c8fd11d6 0x26c404440918002 0xa2c13f8359044e)) (q (w 0xa34142863905be 0x89457380470726 0x1aac013821f16ae 0x17c1ec85d300be) (w 0x11e10f822515ce 0x35742c585891055 0x87c44981a70ef6 0xa1431b4047808e))))) (q (q (q (q (w 0xbfa023c047051a 0x19a452b8b8907b2 0x894023837d15ce 0x2b241468285043e) (w 0x21145a38852808f 0x2e2430b85b080bf 0x28643ba805f0113 0x101419d8721030a)) (q (w 0x203c2a5883f109a 0x213a053c843108a 0x21146c1805f0112 0x2d042e48eb680bf) (w 0x17ec14685b1109e 0x1de454d8b891eda 0x29541278af68113 0x212a05ac5e9026e))) (q (q (w 0x214c41f87970b96 0x9c41b40d5909e 0xd64797868b1076 0x2d441c41038d96) (w 0x21340538fbd080a 0x40c2fd80d50c12 0x2a8c04488530a0e 0x1dfc3ba873d1432)) (q (w 0x203c2a5883f00be 0x20ea02fc843108a 0x214c52a80271e1e 0x3c9441c40898a96) (w 0x197c35583ed09c6 0x21142a580ad17de 0xdac2c188430afa 0x162c40780271076)))) (q (q (q (w 0x29045e285e6814f 0x19ac06e40b58eee 0x2d442ab874f0942 0x11746bb87c31a6a) (w 0x360c2cc884f08a6 0x29c27a8c49016a 0x20fc41e80271076 0x17c42a80890a96)) (q (w 0x203c2c484b90356 0x160c421857d108a 0x162c6be858b0fda 0xd847c98c2480bf) (w 0x29e3888d6c8113 0x18d205ac6251be1 0x182c1c786391b02 0x26d408b40d58e0e))) (q (q (w 0x17c01d8d150432 0xbe402081a7004e 0x2b04388829f0342 0xa341418ca9000a) (w 0x121c129821f0512 0xb7c0d5858b0c4a 0x134c2be8be31812 0x160c6f884a10caa)) (q (w 0x20cc06083cb0b12 0x19d206ecc91078e 0x13cc07186870912 0x40e0d083e3022e) (w 0x32a40278da5000a 0x15f42c585890bf2 0x13408141098b06 0x42413480051582)))))) (q (q (q (q (q (w 0xa4c2be858b0b12 0x20e419b8b60809b 0x211442a812310a6 0x71c7f541038fda) (w 0x10c0208103009a 0x15f42c585830526 0x3e6c0d3404d804e 0x9c1798391009a)) (q (w 0xb7c6048be30356 0x17ec250865509a6 0x32441e388330182 0x37c406e860d08b2) (w 0x1362c185890796 0x3060d9819d020d 0x136604804d13cd 0x166423084530ee5))) (q (q (w 0x40e60489e681bb 0x264c2a484050b71 0x426343811f1376 0xd8406e86bb0eed) (w 0x25844d38549029a 0x39c4cc86750212 0x3767a986f70bd6 0xf8c011800504d9)) (q (w 0x374020810109e6 0x40c01382f31b46 0xf1c2be858b0b12 0x20cc6048c910796) (w 0x13425086550cbe 0x3f5a026cbe30b06 0x68a06ec8550c52 0x40e0b9816f0096)))) (q (q (q (w 0x672084cf3d00bd 0x7b44a541139dd6 0x5ae1da8cf4823f 0x15242978a210555) (w 0x1b2a0b7c92b127a 0x1f5a0f0c37d1cc2 0x1f343e787e9141e 0x2154507883a83cb)) (q (w 0x23320f3c8431072 0x7a641f892b029a 0x188c02f82fb1525 0x162454e82e90212) (w 0x69c02180410b16 0x7f62c180270afa 0x24ac49680891199 0xa2e2a48c7a8433))) (q (q (w 0x206c3fd854b18f5 0x10c495892d1276 0x162402081a70212 0xa56013857d0b06) (w 0x236c40a813b0c05 0x233446888e111b2 0x32a47ae8cf48553 0xa341448301074a)) (q (w 0xf1474783fb1be2 0x69c020821f0bba 0x1cc22385f28557 0x33d40508aa70f5e) (w 0x1ce124824b0402 0x129c27580250281 0x2dac1a3865d09da 0x1cc1d283970e22))))) (q (q (q (q (w 0x290c16e81a70082 0x9241258e3d0d4a 0x15f425282ab08b2 0x1ce2c185890b16) (w 0x5060d983ab1ea5 0x6cc0a083ab0625 0x1b41298df08283 0x1cc67a809f04a7)) (q (w 0xb7422c824b0492 0x160c2c481a70556 0x1162039c58b0afa 0x360474c42ab9b82) (w 0x3e5c7e880e085a3 0xbee0f5892485d3 0x1cc1688dcf0555 0x1ce2c485831c1e))) (q (q (w 0x33e4168c07b2001 0x17ca19bcd7d0627 0xcda19fc4470876 0xb0c19b437d813e) (w 0x385c16e833f06fa 0x1ab460c870704b2 0x160c2c4858b1c1e 0x9641238e1686fb)) (q (w 0x144c4f787070542 0x1ab44fe837d1832 0x3f542c485831c1e 0xdf62c18589014e) (w 0x33d21c9cad904d1 0xb61d28201005a 0x68401682410801 0xd1c5b3834d01be)))) (q (q (q (w 0x139c32e839305ee 0xcfc35684e309d2 0x38f416e80b50782 0x6ac2c18589043e) (w 0x69c2be8041009a 0x17a016c58b06fa 0xd1e06f81a1047a 0x160c2c48007095a)) (q (w 0x15f4020804d0356 0x33da1a6c58b034e 0x37c41e2834d0076 0x9fc1408283071e) (w 0x15f4020825d04fa 0x162422c858b034e 0xa341a3403b8b06 0x17d40068ac1009e))) (q (q (w 0x116401d8ca90bf2 0xdf402081a7005a 0x160c02681ab00e6 0xb64f3857d0b12) (w 0x83412e82731c2d 0x383c3888b6b1952 0x4a6100812880e7 0xe4419f8ac10342)) (q (w 0x6ac16e80b504d2 0x37c2c58027034e 0x3f4c039857d0082 0x160c2c4804d005a) (w 0x6841c78fa8868f 0xa041418173069b 0xd1c13e827f04be 0x162c01381a70356)))))))) (q (q (q (q (q (q (q (w 0x1cc2be804101be 0x160c026802d1fa6 0xfd467a40738b12 0x13c14681a10402) (w 0x3a6410f80051582 0x38f465485f90bea 0x1040d380df00e6 0x1340d585830b12)) (q (w 0xb40138fd30afa 0x60c4b9404f8b16 0x26dc52087750d66 0x42c19440738dfa) (w 0x99422c820d045e 0x17ec2fa89bd04b2 0x160c2c4857d00e6 0x60e12c8f0a80e7))) (q (q (w 0x38c1a3cea908b2 0x3f4c02f807308da 0x160c02780a7005a 0x2b040b940738b12) (w 0x160c54e807286fb 0x1941c840738afa 0x81412981a080cb 0x30403942538226)) (q (w 0x6ac2be80df04a6 0x162c7e9837d009a 0x16242c180a700ca 0x1960168027009e) (w 0x13c0328101068d 0xb62c18589005a 0x13e05383471e89 0x13b402740658082)))) (q (q (q (w 0x197c32a85890b06 0xbcc4f3404f805a 0x4a2053c26900e7 0x3d14013839104a6) (w 0xcfc05387111582 0x38f416e80b50d56 0x19406f84e30cae 0x16242c1857d09da)) (q (w 0x69c32a84a7009a 0x6ac016865f009e 0x8040b540a78b16 0x3a64013828d04a6) (w 0x2b0412f8f450bea 0x13b403280df0e22 0x1342c485830afa 0x13c0d38655094e))) (q (q (w 0x162c0d5802d0cbe 0x9c1a64129814e 0xa0c13e8281095a 0x2e6410e825d0076) (w 0x29c10f81291952 0x19406f804f034e 0x195c32a84ed094e 0x1624016865f07b2)) (q (w 0x6ac2be858b0b06 0x57c67a402d809a 0xf4460c83df0077 0x1342c581a70016) (w 0x3546f8860d08b2 0x160c2c4802d1c1e 0x129c17b865c809f 0xf7c271803a80cb))))) (q (q (q (q (w 0x2c02783d11392 0x32a413480650c7a 0x37c43068459009a 0x160c2c48e0f01aa) (w 0x13e2c5802d034e 0xee27184eb0075 0x2722032cc190d59 0x162c0d380650076)) (q (w 0x13400883d10bae 0x3546f8860d08b2 0xb42c185891c1e 0x2a64356403b809e) (w 0x3d141e886830bae 0x3bf4162804d1faa 0x37c430684590076 0x160c0168e0f01aa))) (q (q (w 0xec1628e9b0b12 0x3546f8860d08b2 0x160c2c48e0f005a 0x35dc1208d8e805b) (w 0x37bc555403b9ba2 0xec4e484ed0e32 0x7a43f2403b843e 0x1724027c32d010e)) (q (w 0x69c4e486ad0282 0x38c08084e909da 0x162460283291c06 0x162c013857d0b06) (w 0xb401d8223043e 0xfa449b4065809a 0x24b449a893d1eee 0x21c50888ff125e)))) (q (q (q (w 0x6cc08180c0814f 0x356053832c8183 0x160c2c483910182 0x69c02180410356) (w 0x12ec013857d0b16 0x15f4117804101be 0xb401d821f1fa6 0xb6c58a403b809a)) (q (w 0x1ab412480648253 0x13427484ed1392 0xee01d83290076 0x19608981b301a9) (w 0x2220a0c2a10081 0x3b6469a8d3711e2 0x1ea44458d290dce 0x155c02781a682bf))) (q (q (w 0x5cc02882050546 0x3040d081a31df2 0x5cc65e404f804e 0x1ac033806f040a) (w 0x32047ae8cca8183 0x177414e83bf07e6 0x13c023828504fe 0x6ac2be85890182)) (q (w 0x162c0138583005a 0x3f4c06f80e30252 0x172401d8a870f52 0x13a432e86ad19f6) (w 0x40402684ed1392 0x9b2027c3290216 0x21dc084810b8672 0x1bf43948a6f01ba)))))) (q (q (q (q (q (w 0x2a7402f862308da 0x19743d482df009e 0x38c08084ed150e 0x15f42c481290652) (w 0x162c0138583005a 0x13b432e404f8076 0x13c19381298642 0x202435085ea82d7)) (q (w 0x2b54152873d1536 0x27cc14f877f0ef2 0x15941eb825719aa 0x7f408b823502b6) (w 0x138c6d786ab1b46 0x160c54e8589076e 0x15f42c582010c46 0x27e208bc2df004e))) (q (q (w 0xa9436c8ebd14f2 0x7f64f9829f0552 0x21943a682d710b9 0x95c3a38a2310da) (w 0x9c11a81fd049e 0x24042ab80a683fb 0x69c084804319ea 0x27243d4865f03fa)) (q (w 0xb7c08b8a870caa 0x1342c4805f02d6 0x13c01d8fd3005a 0x162c3118583153a) (w 0x352a084c57d004e 0x145c4fe83fb0ca2 0x162434183d51cb6 0x10411a8129009a)))) (q (q (q (w 0x1b8a08bc04f0afa 0x34a43738eb114f2 0x381430d89791116 0x18ec14f802704ae) (w 0x24c01980950bbe 0x4bc09887030406 0x1954105849309c6 0x8d408b83d90cae)) (q (w 0x2a7407081090082 0x15f42c585830b12 0x3f4c013802d009a 0x24e02781290076) (w 0x7940f3807b01cd 0x57c15e89e915aa 0x159204acda3054a 0x27cc04a40e184ae))) (q (q (w 0x38414f82a502be 0xf6432b820b0e06 0x9c7e985830b12 0x10411a803b0b16) (w 0x13ca04ac04f0afa 0x145c4fe865107de 0x8d404a86831cb6 0x1342be85890082)) (q (w 0x5ca04ac04f0252 0x2b2414f81a104ae 0x42606082bd01c3 0x45e78e84e3150d) (w 0x30424081090409 0x155c0324109804e 0x10c00584ad156e 0x248408481a70472))))) (q (q (q (q (w 0x6ac2c18589022e 0x162c013857d005a 0x37c049804f0076 0x1967e9804d012a) (w 0xa141468a8b01a9 0x8e402184ad0342 0x9c0608109034e 0x39141b0828a8183)) (q (w 0x1fbc69486e71a6e 0x368c7a980c11116 0x24c04a80df00ca 0x1340d5857d0b12) (w 0x9c7e98583005a 0x2e34027803b0b16 0x1aaa01dc04f0252 0x13e60c84f30ca2))) (q (q (w 0x27242e384e307f9 0x123422483d1009e 0x393c143828906a2 0x162455682551882) (w 0x2b2411381ab0afa 0x1b6453c8fda809f 0x166415487771d7a 0x38456a8a9d00be)) (q (w 0x219c0d580df0fc2 0x15f45648e650b16 0xfcc14f8281013e 0x124c27186ad082a) (w 0x197c3418007199a 0x108c00f804f1e8a 0x8c2c18589000a 0x13401682370016)))) (q (q (q (w 0x87c01d823b003a 0x2a6c3da80dc80cb 0x18043ba87791432 0x24e2cc8cfd19f2) (w 0x25603d81e902dd 0x2b5404981231a62 0xbc09982e905f6 0xa04433809f00ca)) (q (w 0x39942e4858b053e 0x10541f9857d1592 0x333424984e30d5a 0x3d1432f8683000e) (w 0x14211801f009e 0x7401185830b12 0x87c11b823b0016 0x196026802d0076))) (q (q (w 0x2b540f2809503cd 0xbc09982e905f6 0x197c2c1802d0b12 0x1c66684e30926) (w 0x27a4026803b1e8a 0x24a017c57d0b16 0x1f840d08ad5153a 0xaf44f4802f01be)) (q (w 0x105403282a5050e 0x162c25681ab0afa 0x138c3568e650b92 0x3d143418007199a) (w 0x16240028423009e 0x2c00f801d0046 0x2b240268583005a 0x87c01d82370476))))))) (q (q (q (q (q (q (w 0x1962a48ed4805f 0x1a0c0178557066d 0x8c211804f1e8a 0x14005801f003a) (w 0x162c2c482370476 0xec2c1802d009a 0x42c0d3401d843e 0x155c011ccf5003f)) (q (w 0x24c0328914805f 0x160c2c487e1005e 0x742c5802d0afa 0xec7a286831faa) (w 0x232027c5c9009a 0x9fc14f81a71e0a 0x13440d08359050a 0x2f6406e406f80de))) (q (q (w 0x33f2037c06f153a 0x2864520806f005e 0x1dfc3ba87770e7a 0x30643f0859b0c02) (w 0x6ac2be858909ea 0x89c2c58583005a 0x1a0c32f8fd5003a 0x2f416f804d1e8a)) (q (w 0xec6668fb50cba 0x1b64053801e80df 0x188c54e81850552 0x15f42c18589005e) (w 0x3f5400e858b005a 0xec7a286830cbe 0x9fc1d2401f809a 0xbe02082bb053a)))) (q (q (q (w 0x17c2ed823d034d 0x15f42c4801f005e 0x7e01d801d044e 0x19942c4802d0045) (w 0x8e2c5801d003e 0xbe00e802d0215 0x23606f80bd1fa1 0xa343568143009d)) (q (w 0x333408184e3050a 0x8143f081131f6a 0x162c2c1858913d2 0xec7a286830356) (w 0x1040468023003e 0x24e026857d005e 0x33f4027845b02dd 0xfcc04e81b30fc2))) (q (q (w 0x138c3568cfb0bba 0x12b47da8ccd0926 0xb42c58589026e 0x10432f821f0b06) (w 0x1a0c2ab857d005e 0xec7ea804d1e8a 0x25600f809300d6 0x13c35684e300dd)) (q (w 0x1f8467e882708b6 0x44c0d081b306b2 0x24c2ab806b012a 0xbc02081a7011a) (w 0x197c341801f0046 0x160c2c48fd51e8a 0xec02681ab0afa 0x33d474081a6803f))))) (q (q (q (q (w 0x8c62082768047 0x742c5803b0b12 0x36cc4b1401d803e 0x33e42c58c78803f) (w 0x1a547c040238b12 0x2b440d38cf90046 0x162c01d801d0ae6 0x1ec6be40238b12)) (q (w 0x16240118336805f 0x1f82011c58b0076 0x1945ec404f8afa 0x166c3bb8a41122a) (w 0x290c22d865f09ea 0x33e43008cfd1afe 0x9141208aab13ce 0x2c0c7be40658ae6))) (q (q (w 0x6cc2c582410756 0x1946be8573038e 0x160c2c48023009e 0x7401d802d0b16) (w 0x8e0208110803b 0xb67a2866913cd 0x69c01dceb301cd 0xf442a98fa6809f)) (q (w 0x1bdc3cf861e80cb 0xa9408885eb0cea 0xec0d38e030586 0x3aa2037c21f004e) (w 0x24e2be80410202 0x37242f580af0ce9 0x69c70182c3040a 0x6ac03783590076)))) (q (q (q (w 0x162431f801d008a 0x162c013857d0b06 0x134049808d043e 0xd042718b2a80df) (w 0x1ea2037c01d00de 0x29b47b68b89051a 0x9fc14f8294812b 0x29e1ac838d050a)) (q (w 0x12b40d082010889 0x69c11c8795011a 0x1342be829f0082 0xa3c180858b004e) (w 0x2cf405386cb0512 0x11403781ab012a 0x16242c1863f003a 0xa84027404d8652))) (q (q (w 0x1b2c144804d0252 0x1bc04a8b3d014e 0x7402281ab0b16 0x1162c485830c7e) (w 0xb2026c0d111f5 0xd02016c01d008a 0x7600e866909ca 0x11600e84250059)) (q (w 0x1944193801d13cd 0x18ea022c4ed008a 0x2c544f3404f8412 0x7600e802d008a) (w 0xb60b68de51e85 0x11606f82050345 0x10741e586ab0a2e 0x1d3c1de802d00a6)))))) (q (q (q (q (q (w 0x2ab473682bd050e 0x399c2be85830b12 0x193c2c582f305ee 0x1cc1aa81ab003a) (w 0x39c45a88044805b 0x184c21a85dd0876 0x1aa460c85090a26 0x15f42c585830d56)) (q (w 0x17dc21d841c80df 0x92025c28f0096 0x1aac01e84e909ce 0x39c410883c50cca) (w 0x160c2c48053083a 0x15f402083550b16 0x941a583ce804b 0x16ec1dc823700de))) (q (q (w 0x1cc17982f71cce 0x193c016857d0082 0x743a781ab003a 0x9412e874e804b) (w 0x72012c01d1cce 0x27642f5402d8e9e 0xf6545827908c2 0x142428989d10f6d)) (q (w 0x11d401e86ab0d52 0xaac02081a700be 0x2a74311802d153e 0xdc41bd8cc9051a) (w 0xbcc1bc802506b2 0x162c2c185890c9e 0x399c2dd81ab0afa 0x28468b4025803a)))) (q (q (q (w 0x13cc28b82010556 0xf2c32c83e30d06 0x107472884a7078a 0x379402982111c0e) (w 0xdc41bd8285153e 0x162412e83510096 0x7842be858b0b06 0x399c0128d3d0356)) (q (w 0x9600e874f003a 0xaec01ec2ab0e9d 0x160c00e8e670b12 0x9c2c58fe88097) (w 0x162402581a719f2 0x252c011404b804e 0x2e22011c1b30cca 0x239a037cf6d051a))) (q (q (w 0x1ce41f893d0432 0x1cc56a807b03c9 0x79a046c92513d2 0x27a4046884510fa) (w 0x23615282bf057a 0x2564668fc711cd 0x29e3ec8ad503c9 0x27a43658073005e)) (q (w 0xa9415e8289050a 0x10401682ab13ea 0x15f42c585830b12 0x9400e8e670356) (w 0x234733402d8096 0x160c2c48d17007a 0x12c017c025003a 0x11c2046c58b0afa))))) (q (q (q (q (w 0x233447387fb06c2 0xf2057c8b103d2 0x160c0468e67057a 0x2ba01ec01d0b12) (w 0x69c6be8cdd010e 0x942c18589007a 0xb62c5804b005a 0x399c0d5806f13cd)) (q (w 0x368a016c02d003a 0x152c2dc403d80de 0x30c42f583ff104a 0x1a1c3a7806f183e) (w 0x15f40d5803d0a0e 0xe543b183dc811b 0x1b2c2a582850b72 0x30c430883ff105a))) (q (q (w 0x23447d874f183e 0x15f40d5803d00de 0x6ac03786750b12 0x6ac03785830c3e) (w 0x162c0d5806f0dee 0xf60d5806f14ee 0x203404482a50851 0x1fec3fb87ff0fea)) (q (w 0xaf43f4408d9002 0x224043807b034e 0xaf43ec4089854a 0x22467f807b034e) (w 0x2be03d80a68113 0x100c0d389f5057a 0x135c21482a50112 0x162c3d1803d0e9e)))) (q (q (q (w 0x2262c485830afa 0x2f61ce81150351 0x1cdc37e87770b2e 0x239c04a854906c2) (w 0x534044892d127a 0x1e8c01e874f011a 0x16242c1857d0b16 0x10a415e87cc8113)) (q (w 0x233404381a700f6 0x2262c4874f0112 0x21c214817f0fad 0x1624495874f00f6) (w 0x329a044c0890b06 0x17dc2e883ff096e 0xc7436d824f0f4e 0x23411f81e6811b))) (q (q (w 0x197c2fd86ab09ea 0x308c1b486b70d72 0x1ddc39e86e11482 0x211c41885990efe) (w 0x20ec42a83611086 0x1f0a046c8531072 0x114c43e845d16a2 0x1fb41b08c7b011a)) (q (w 0x215409188391076 0x1d3c044883f108a 0x1e8c13785890c7e 0x160c01e858b0afa) (w 0xf417a8e5a807b 0x399c012804b005a 0x37043a74089803a 0x12c016803d0082))))))))) (q (q (q (q (q (q (q (q (w 0x942be801d1cce 0xaf40578072811b 0x27d42c5808d054a 0xb401e80410e9e) (w 0x399c2be80250096 0x1ce2c48583003a 0x40472d864f1c31 0x25615e8dc4811b)) (q (w 0x20ec42782b90f85 0x27a456a807303ce 0x1043a789f50b16 0x94025802d007a) (w 0x160c00e8e670afa 0x38ac14e40738b12 0x368c03982bd012a 0x23412c83b905ea))) (q (q (w 0x15f4020874f13ea 0xb4733804b007a 0xba039c025003a 0x35540448211012a) (w 0x15f4020858b00e6 0x12c016803d0e9e 0xbe00e8e67004a 0x1d3c01786111595)) (q (w 0x12c016803d0082 0x6ac2be8e67004a 0xb66dc8025803a 0x92017c2c31ad1) (w 0x3e47b9403d95a2 0x91475b89e68097 0xf6012802d007a 0x3d5c1b080e91159)))) (q (q (q (w 0x3b547ec874917de 0x1b404f8453122a 0x279c6bf8c190cbe 0x1ce2dd83b909ea) (w 0x1f840398a4313cd 0x15f42c5804b0f46 0x90c2c1821f003a 0x27f44f34073804a)) (q (w 0x90c0398d630402 0x162c6e78ac30542 0x86c016821f0afa 0x371400e83b9005e) (w 0xf601e80250586 0x279a039cc8d0c71 0xf45868065167e 0x741dc802d0b76))) (q (q (w 0xb46be80250586 0x2c1c610402d8b16 0x6ac3348b89167e 0x9400e85bb0772) (w 0xc4a032c9e7007b 0x2260168e870b12 0x39a046c22f1809 0x283c03d893d007a)) (q (w 0x2222057c2b90b12 0x8bc74d83250492 0x357c05786f68183 0x162c4f485830c3e) (w 0x15f422f8d2f0afa 0x30478386750b12 0x1624044808d124a 0x162c016801d004a))))) (q (q (q (q (w 0x91464b402d8afa 0x9401682c50542 0x1f4800402d803a 0x69c2c4803a80fb) (w 0x64a01dc58b005a 0x13c012858b0b12 0x742dd83b90b12 0x17542c5802d034e)) (q (w 0xee01d8025167e 0x13e31c82490c69 0x69c2c5846f1af9 0x16242bc4089805a) (w 0xf401681a7015f 0xf62c5803d0dee 0x79c35682f30ea5 0x17242e582ad10a6))) (q (q (w 0x212c411887d109e 0x162c2c18589108a 0x363a060c57d0086 0x290a068c6ab1afe) (w 0x193c193832509d2 0x9410f801d01a2 0xf405780c081a3 0x69c2be80410f46)) (q (w 0x224068858b005a 0xb600e874f0076 0xee401283eb13cd 0xee0168027003a) (w 0x21e410f8efd072d 0x9401682c1074a 0x1d3c00e857d0082 0x1943a7403d803a)))) (q (q (q (w 0xb4013801d007a 0xb40138064807b 0x35f200ec01d0e9e 0x1962c5802d004e) (w 0x9c01e81c10e91 0x361a01ec065005a 0xd647bc865f1afe 0x290403282d3074a)) (q (w 0x33e467e8d830eee 0x9c012803b13ce 0x152401e8589005a 0x9c2c48cf905a2) (w 0x3b52012c065005a 0x9448a403b804e 0xb401385830076 0xb401387e1003a))) (q (q (w 0xecc62b401d8afa 0x9600e81ab193e 0x1964016c4e31891 0x1d9401dc01d0cda) (w 0xf417587e0807b 0x20ba01ec01d0afa 0x1ec55787e903e2 0x1afc40683a701d2)) (q (w 0x24f427a84e30a2e 0x312442a8963118a 0x162c2c18589004a 0x3e1a032c03d003a) (w 0x740d58065159e 0x19b43388f8680cb 0x3cf2032c01d00ca 0xc541d28089858e)))))) (q (q (q (q (q (w 0x19b451681cb015f 0x162c52a801d0b12 0x2c7a060c01d0cda 0x304429893b015e) (w 0x162c00e85890cda 0x2260448852815f 0xe04236849f11bd 0x2241d2835906de)) (q (w 0x202c0e080e9168a 0x214c4b088c31276 0x22aa060c68b0113 0x3461ac836f06c6) (w 0x21c25e8be7034d 0x196206ac6b106c6 0x22ac176835317b6 0x1ddc50c80d101aa))) (q (q (w 0x70428380ad0eea 0x30445a87f30a92 0x28b404481cb0112 0x2e5c800408994aa) (w 0x8842ee82d90592 0x1afc1d287410a26 0x2bc0448c4909c6 0x160c2c5803d00ca)) (q (w 0x196743801d0b12 0x194044c70313cd 0x19b44f34065815e 0x22600e8089015f) (w 0x30609584e90269 0x196427184ed0265 0x740608317061e 0x742538c428183)))) (q (q (q (w 0xee01d89e681a3 0x245476a83631fb1 0x1aac27a85970eee 0x188c01e803b05da) (w 0x22402f80650b16 0x9454e801d0cda 0xee2be858313ce 0x29e440a836b11c1)) (q (w 0x354176891a81ab 0x162c2c1803b06b2 0x279c33680d1004a 0x30545574025803a) (w 0x23ac3fb881701d2 0x279c012866d115a 0x742c1808900be 0x366a012c065007a))) (q (q (w 0x160c76a403b8ce2 0x3f647e3877680bf 0x13d448a847d015a 0xf402f89e70d56) (w 0x6ac012803b00ca 0x22600e82ed0622 0x222068c1030339 0xc3417780d10366)) (q (w 0x9400e82ed061e 0x35f42c1858b0356 0xb43e440898b16 0x1ca016c01d13ce) (w 0x3f847ec40dd8596 0x400406e8cfc81c3 0x117404381a70e9e 0x1dd42cc8d8308a6))))) (q (q (q (q (w 0x28b206ec0e11432 0x124c27180dd0d56 0x2246be86570cb2 0xb42c4858b007a) (w 0x160c76a801d015e 0x17c2a48914805b 0x9401d803d005a 0x1c0a016c1ab003a)) (q (w 0x30202fc01d0cda 0x68c339806d1e92 0x22411486bf0cb2 0x3c8c06c89e90366) (w 0x19401687a300be 0x9401d858b0afa 0x3647dc81ab003a 0x9401681b30f46))) (q (q (w 0x742be858b00ca 0x1a1c62689ec804b 0x13b4193402d9566 0xee012801d05d6) (w 0x3443bf870508d9 0x17e3d182050aee 0x300c756813b0195 0x1dd42cb8d471d8a)) (q (w 0x2a7423686fd136e 0x12d41b2878280cb 0x1cbc76386b30762 0x3ab4313852f1ef2) (w 0xf9c7628c0316ba 0x29bc50a859708c2 0x26dc3ba86fd1482 0x68409b802d0352)))) (q (q (q (w 0x1bdc02f806500c2 0xc9c54180e30e36 0xc5c3388f231e76 0x19643b5865d0cbe) (w 0x2df43d1803b0d7e 0xf4012802705d6 0x162c2be81ab003a 0x6da00ec5890b06)) (q (w 0x1baa012c1111a02 0xc042fc402d86c2 0x275c0ad403b8be6 0xdc603403d8fba) (w 0x12401386a2806f 0x23b40e787d88093 0x358202fc6f11042 0x27a2032c611153e))) (q (q (w 0x27fa044c1b31b5a 0x1962057c0c7018a 0x19c464f83d91f8a 0x8ac41981708183) (w 0x1ea40048e670026 0x34d2060c0c1001e 0x41a062c2bd0586 0x17c2065c37506fe)) (q (w 0x3760ce835309a6 0x2ecc06e81591ad5 0x3c843d181070ad6 0x32e06281b30196) (w 0xc405f80bb0255 0x3766568c5a8177 0x2ec06e837f1ac5 0x3142be8d6b001a))))))) (q (q (q (q (q (q (w 0x28a05dc031043e 0x3484657812d1362 0x20f41bf884901ae 0x1cc43338d7c81bb) (w 0x188c1bf8bb701ba 0x32c05d8031018a 0x2ee0628d8d0366 0x26c2208c1b0ded)) (q (w 0x35ac06b81350146 0x188c018883d1092 0x32e06281b31b5a 0x56406b811d0339) (w 0x28c41e88491ad6 0x87c6b180c50062 0x3146b5800d0062 0x56406b852081bb))) (q (q (w 0x20f442480dd0732 0x35ac6d68031043e 0x2ec0d980cb018a 0x347538cb88177) (w 0x3c84083830902b2 0x36003883d0366 0x21143d183730971 0x3a4c1178d7c8197)) (q (w 0x41c1bb80c50542 0x1dea065c0cb0692 0x1d3c4258d6b1966 0x376065800d0dee) (w 0x662006c0cb0019 0x984030834f061e 0xbb465c40e182ba 0x37406280e785ce)))) (q (q (q (w 0x32e46aa8c5a81d3 0x15f41728a3481f3 0x1cc4074835101f2 0x3143d1800d01c2) (w 0x32c0d980dd058e 0x3760738350801b 0x344ed8ac3018a 0x36065833b0526)) (q (w 0x32c0068f21020d 0xdc469a400d8366 0xb1c6d683a906de 0x15f46fd8a528197) (w 0x191c42840e1862a 0x4dc55180770fa6 0x2b6c2f286e30f66 0x15f468240e99092))) (q (q (w 0x34cc01e8a348207 0x188c41e857d1512 0x41e0d9800d0196 0x2ee00682210175) (w 0x210a074c55101d1 0x213c42680e90af6 0x20ec42a836b107e 0x276c06e40e98196)) (q (w 0x37619d829301d2 0x2cb41bc830f032d 0xa4c4ed844d06a2 0x3a6424883d0676) (w 0x15f40748add18b5 0x15fc06282cb01ba 0x188c08380c501c2 0x6cc00680cb101e))))) (q (q (q (q (w 0x1b9474c40cb8176 0x2b0c16580c506a2 0x37619d829313b6 0x3e469c815714a9) (w 0x39c1a981590e62 0x36405d8e93176e 0x1872070c00d0196 0x95403582911c9e)) (q (w 0x6cc07080c51a6a 0x32c05d8e9301ba 0xc6433880f881bb 0x3841738a5481c3) (w 0x3645db81590e62 0x20d2070ce93084e 0x109c42980e100ee 0x4aa03bce931092))) (q (q (w 0x276c65b87311ae2 0xfc03b833b0526 0x2edc41e88490596 0x1bda01fc0d91d26) (w 0x378203bcac3084e 0x21245ea82ff0066 0x154c37c40e1907a 0x2ecc657867b0e62)) (q (w 0x36401f807701c2 0x3a4c5db883d1092 0x1de01587f0807f 0x31469a8eab0e62) (w 0x3a4c06e8bb7007e 0x6cc00680bb0196 0xfe1c18b72801b 0x88c5938037144d)))) (q (q (q (w 0x159c2b1856b0442 0x2ee2be8904806f 0x32e2c0857f1a2d 0x10aa01ac0350145) (w 0x3762cf869d14ae 0x1d3a070c6931009 0x39e1ec888f0c0a 0x321a074ca570d39)) (q (w 0x39a07cca350d2e 0x28ac2bd857d0cd2 0x3a428c869d01ba 0x239a06ec57d1366) (w 0x2bac58440e781de 0x3a6334830b14ae 0x3e8a077c0270f39 0x41e13883251612))) (q (q (w 0x426013858d0f45 0x22085ce7b1ab9 0x140858d41152a 0x14540924113846a) (w 0x14a208bca9d01aa 0x47602480d50d26 0xa5c634820f00e1 0x16141c884ad023a)) (q (w 0x38b45bd8eb7040a 0x44c1248a0d1b72 0x1c077800b004e 0x93c002810b1a82) (w 0x1c611a82a10546 0x8d40388cd90649 0x8847af86c08227 0x2c247c7411d846a)))))) (q (q (q (q (q (w 0x61c013811d1942 0x12b4192830f0622 0x1c471682350b0a 0x42c00280070016) (w 0x307404187ec823b 0x4945828c6109fa 0x44c08e80d5022e 0xa84152804901de)) (q (w 0x1c0058e2d0212 0xc9416f832901c6 0x1411a810b0b0a 0xc941758311020e) (w 0x3cc411a800700e2 0x40244071846a 0x24604880488107 0x2fdc4f480831de9))) (q (q (w 0x1c402040838c72 0x235c1f48992820f 0x1a4c488897512d2 0x44e0248beb1742) (w 0x17243628a9b1d2d 0x19a475b85430e02 0x49c00080591382 0xab42c281a51c2a)) (q (w 0x164403881a701de 0x476085804901d6 0x20e2de840b0105 0x5dc3358c15022d) (w 0x814152828707a2 0x18345a886391bd2 0x9c0058083081e 0x1400380ef0b7a)))) (q (q (q (w 0x41c0848071034e 0x16142c684ad0afe 0x2e7417582df0216 0x185c6b04083808e) (w 0xbac00480470106 0x3574041cb9d0b7a 0x48e5bd84510466 0xe442b88045022d)) (q (w 0x3adc3358439054a 0x13c63484f5049a 0x33946bb85d51b0a 0x357471c8083043e) (w 0x114409183290036 0x9c5ce8b7b05be 0x42400380ef0216 0x16342c2857f020e))) (q (q (w 0x19ac6ae401b8b12 0x13e27a86ab008b 0x33a43188b891325 0x19ac3ef8b090d52) (w 0x1cf46fb8e150d26 0x13c519859b0efe 0x37540d381091576 0x3bc0248071020e)) (q (w 0x114c23b85890216 0x6e2bf800b0036 0x42a027c58d1095 0x47402740718b12) (w 0x124349880511ae 0x15fc2c4810717d6 0x25a200dc0710036 0x6e2bf801b03f2))))) (q (q (q (q (w 0x6c0848589020d 0x147a1401b8afe 0x30ec3a88658809f 0x5941308c8480e3) (w 0x132c4b440839bae 0x41e175815281df 0x2cb2084c1950269 0xa434c410b84c6)) (q (w 0x45e07087fc8053 0x47640084130b16 0x48e2a285471495 0x1fc3328cab0fdd) (w 0x4a60138d06824b 0x1a5c13582511155 0x197412d412d8d46 0x50e4ff825a8263))) (q (q (w 0x356a0abcc1918ad 0x57601388b11bbe 0x7412d415f8d2e 0x23cc0dc8bfe82d7) (w 0x15f404781030d26 0x1d3c0ff416f8c46 0xcac0be80490d46 0x49c06e857b003a)) (q (w 0x2ffc0b7801d0af6 0x8844494171803a 0x2bdc179826318ea 0x5de00e8d0682e7) (w 0x3a440298a9f1485 0xc9c32680bf03f6 0xbcc2bd801d180a 0x26cc04881731bca)))) (q (q (q (w 0x15ec00e816f02ee 0x1fda029c17101ba 0x7643ce411d823a 0xbcc0bb4173823a) (w 0x340e3879c82ef 0x362c8801d13d2 0x161c6e381b31a59 0x360bb801d001a)) (q (w 0x2d6c50282c7036d 0x359462a83ab1b5a 0x296c2c881b3001a 0x1b54088400d82ee) (w 0x31420bec5910972 0x6cc0be8b95067a 0x164400e800d02e6 0x740b9400d82ee))) (q (q (w 0x5fe2c8804102fb 0x1ec41b78ca31409 0x296c5ca8c5102f6 0x1ec20bdc5910082) (w 0x5ec25c83730046 0x5dc006804102fe 0x70471a400d8b22 0x12e4088807f024a)) (q (w 0x28f2088c5910366 0x1ddc5208d131ef2 0xd6435485950cbe 0xe9c124812108be) (w 0x181c1d5807f09ea 0x9c2c881b31426 0xe140af83a88243 0x23c7148121140a)))))))) (q (q (q (q (w 0x161c0d9801d1baa 0x164402081110b1a 0xb5c4554125834e 0x344c51e812d1026) (w 0x49408d869704d6 0x9c088858d0b0e 0x340d3801d011e 0x1040b985910082)) (q (w 0x5f2006c591003a 0x484502411b8b22 0x37540d98e291296 0x161c2c6801d0b22) (w 0x1a5c39f41218222 0x23c08d80270242 0x2ad208dc00d003a 0x32c4234814f1a8a))) (q (q (w 0x22fc19787cb06b2 0xaec16482c7074e 0x36b41358a3d054a 0x1a5c0d980270756) (w 0x22ec0474121811e 0x1f7a096c01d024b 0x34145ff891303c6 0x71c0ed81d3025a)) (q (w 0x23c34981210f3a 0x3608d800d003a 0xaf41618fbf0189 0x31670a83cc803b) (w 0xc46fd867902e9 0x69c14f8257154e 0x3c7423d85a7018a 0x37ea08dc0110b46)))) (q (q (q (w 0xaf40ba41218cf2 0x3140d3412d8586 0x4842d18f1d025a 0x3c74008847b0236) (w 0xa040d140c58b46 0x345c695829f1592 0x160434e817101b6 0x35dc0908f1d0b42)) (q (w 0xeac2d1857f0916 0x70c47940db8b4e 0x27d468b411b8fbe 0x16042bd80db08b2) (w 0x15fc2458d770242 0x27cc0ba40db8b46 0x35dc06d8c290196 0x3c742bf81210916))) (q (q (w 0x3c7402e40db8b46 0xfcc2ee41218b46 0x36c09082f10492 0x177474d8d16829f) (w 0xbc41f9814f0b02 0x168c78e805d0afe 0x7dc23f405d81b6 0x345a0afc5a31e3a)) (q (w 0x4cc06b810f1af2 0x1774029824b026a 0x160406e857f186a 0x3a3c2d3814f0756) (w 0x1a8c2d186ad02be 0x17606d857d00ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76170370379994962885828640),(1,1139547611097399374),(4,1026919682631073927),(6,9298280543063196311585),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,2535548817783202240660741470543901),(13,136903090692231),(14,475423383278404302773246763041),(15,9298212975317508284491),(17,8265010634868321919009),(18,8265010639266368323617),(19,1581239),(20,136129065463146919049809389030130734678022),(22,37782916774043986778521632),(23,96218610016391),(26,524949448326766574443886280849),(27,76472860120860646217875609),(29,1058470170803470504),(30,7158160958848662446218),(31,1139534413736353945),(32,15033811097),(33,1008911881928704047),(34,136905641083093),(35,1121528811051475117),(36,14362820694),(37,7932807100959110078600),(38,9150593972440189042721),(39,102816552444043),(41,1094498417395351708),(44,29319845736439718850330655),(45,1843395),(46,1121520016300384400),(47,1008911880117420065),(50,9335174031210683383981),(55,1139547611231649965),(56,614091709883496945490031198354),(57,8892389114248965783727),(59,53199119357155449502834823),(62,100065222451247),(63,106114214764689),(65,4624869766891562727773359695814790),(68,8264929567876005888033),(70,1094477526070583465),(71,14362001441),(72,9298140915528608497696),(73,118209782292633),(74,1058442131310518411),(83,343044507239979073989135416893476788502544),(84,708186330525489717430808944659),(85,1139547611096924190),(86,12987070831177367224352),(87,1139547611231117459),(88,52174511276858908223245567086349860904),(89,73449401725068868234485894),(90,623994324019996184319509495980),(91,127242468005662085500534803),(93,15101091926),(94,6491079201772003606569015998365721),(96,5132051337499854574891833459310760),(98,75264561508567166940749963),(100,4442328080760855366390445851689094),(101,15100919952),(102,1012654900665982928595003260938),(104,4462669911486872350414054800654482),(105,309521584070553912365539541018),(106,1135009371148263485),(110,2072801),(112,10201260056),(115,7600923336368410181665),(116,626472924476817991813362712770),(118,15033688160),(119,1008889886260535383),(120,73449143448125039587704966),(121,10551929453568162258970),(122,87421711753363),(124,7896026205550952505423),(129,15100788766),(130,963857191877664907),(131,73450582451812417874075794),(132,66801121247810366739685512),(133,1103511113872875695),(136,869281599702442017),(137,5111761502069503482040066704269344),(139,14362542104),(140,10604142622),(141,864770300137709599),(142,1008911879848075288),(143,869290946961055897),(144,1121528813467631825),(145,117269494288334069109948482),(146,14362787873),(147,14631485530),(148,1753281),(150,1026919682966675601),(152,124258908258418),(158,8264961087019841667105),(159,1121528814205796553),(160,123157114831001),(161,1139547609016713330),(162,14362820666),(168,1825612478804273427332050008104978),(169,8966135553199758000274),(171,76473745596112928889127093),(173,873798942822842502),(174,7600927852064342982703),(178,8412557569709665673355),(181,1761394),(183,105563720744993),(186,1026919682832433320),(193,9298240006267967234221),(197,8154397715624180719752),(198,9298280512273448853643),(199,71334224208541891988955166),(211,1425454),(219,1008893188419747873),(239,8117283551094550700171),(249,8301958157414907936913),(251,1597527),(253,8965964399369407094918),(255,8966135553199758074039),(259,262473513392659557448776220682),(261,873790146729820294),(262,873792345753075846),(264,124804368777350),(267,1022419930287661190),(269,873791246241448070),(270,873793445264703622),(284,95668787273862),(285,100066833784966),(301,1982578),(312,12550856870),(313,102816619503751),(314,6715331001493094449206),(317,58034269075629479643529248),(332,9187573047676252905653),(333,134156727894237),(339,16242098358),(343,1094498968627798197),(359,824257149844930711),(362,76473745663674068514472104),(376,136904768757913),(380,837769598330101906),(382,1058448728715944075),(386,123616354638624696568184866),(387,15034138720),(399,16912449623),(401,76171514199765411928866988),(405,16913186940),(407,477896845173195353846318374943),(408,57491443542417847953778846112267100186),(414,106114617442449),(415,129207784546445),(417,10551929455767118389273),(427,842273747041968275),(429,102816619511955),(430,1094498968963309715),(461,132502896615563),(470,12027736550504451858438),(471,57491443542417847953778846112267059206),(477,626472924476808986263375126680),(484,708174245916458614943049252976),(489,8966176081197418266670),(492,16376553667),(493,7158178969948368552070),(496,117661570236615),(498,6493974576207536152712),(503,128106930692230),(515,26296350451642499535708185),(516,71031550063315563897413778),(518,13282196222757367775272),(520,14020646961053199835196),(522,131957033336999),(524,986391134678147211),(525,1053963823470985419),(527,76472675437228434505547921),(528,60154584807748857885839356254906302490),(533,2031841),(534,517249969260297448407461202620828797698114),(536,307042076882487431396084695084),(559,1080987069696835665),(569,6678442016945168629896),(573,8412728724089973784721),(584,1080987070167130256),(587,309514329630174497402702397472),(597,981902380739747986),(599,1121529362753675410),(600,1089990970954113170),(601,123157516910679),(632,1008911879848984609),(648,123709622239385),(668,15033327712),(682,123314123386407213708361757),(684,2031845),(686,9335079443522806939842),(687,7674768869354546372753),(698,1135030266232520860),(727,123160000331872),(729,1982691),(730,500915584819723041118006952914951292125218),(731,72846451628423431014703272),(737,8892393620597372199057),(738,123708011577489),(742,129204361732241),(743,76169447853639547732762748),(744,13724918087124272185396),(750,131957033337000),(751,136355079848104),(752,123708011520145),(767,1843278),(771,1121515067424448672),(777,1058458625931321514),(778,1139547611231813799),(780,76171477315285562806427817),(785,1008911880251736097),(789,9335151509912937783469),(800,873798944970449034),(813,66496823744058005491163275),(823,1013416031581216913),(832,1135041812513849524),(844,123314123386405014953541657),(849,14362787926),(851,96768432398367),(863,133604757184693),(871,14351864145614343323654),(875,15089733908562725388294),(877,15089887040847405711394),(878,1445717610041507888),(880,3547451),(884,14499591248083033849922),(886,4612122915974116999197),(887,3547417),(890,3416349),(893,3023135),(897,136905573982361),(898,3547423),(902,3187015),(905,71633024244755130426712096),(906,19647258394225192691089440),(907,10551974491763392094230),(908,100617193595030),(910,14942313105852063088706),(913,3350845),(915,819751900950143110),(920,711649014735487006),(921,80273610948710),(924,1134993977180651599),(925,1022420482056929455),(926,3547457),(935,1917155),(939,11806208973589243486237),(940,8965959893570219761815),(941,3481935),(942,37887561969263292668491353677217603729),(948,9298280542513843822759),(949,1121529911972389045),(958,1558361475654434842),(964,65289410557456870878118033),(965,824242854582894678),(967,13892960409),(970,11678310537),(973,8855446014478036377647),(974,14362869824),(977,1008911880251703329),(980,1026919683100868776),(982,309520072249192106574746091552),(986,111225787599529900205940815),(988,5050884557558932928429125058838662),(996,1121529911972421813),(1016,6494033124652764766344),(1025,8412584596254762442891),(1032,34156139261156903793066016),(1039,9298239982621621100591),(1049,133605831123122),(1067,1032515441575152628214060523546),(1068,819735405792378934),(1071,58034269170230913495998497),(1075,67706930240863943483523105),(1076,963869287847886934),(1080,1008886590141939808),(1086,8855364983771751915550),(1091,309519165813032273038830600224),(1093,1135006073687965820),(1095,9003105606939157643476),(1096,2031858),(1097,1094477526070575272),(1103,1139547611231813809),(1108,139104932790485),(1164,16107069552),(1185,810742502202146832),(1189,869290946961080477),(1224,1103514962096447634),(1238,1080969473349263407),(1240,1026942225639678146),(1241,2031830),(1243,3383583),(1248,10551947470165694996502),(1258,8412670175645416308881),(1259,100617059246215),(1265,16644489303),(1266,16644751542),(1268,1008911880251637793),(1272,981870487519322139),(1274,132506923163821),(1275,139104596893867),(1278,136904768675993),(1280,1139543212648317130),(1282,8966144539505473159327),(1283,1121530463808848073),(1284,963850593868234838),(1292,3383643),(1293,2892123),(1297,1134987379708313724),(1300,1139531664957218976),(1303,76472675473257231524511897),(1305,15033172055),(1306,117659959279646),(1307,96768768712843),(1309,1139516820342284448),(1310,138552827887740),(1311,12885614656),(1312,3416445),(1313,1121529912374952103),(1320,136350045757470),(1321,136353804435486),(1323,139104933011672),(1328,1058448728581857446),(1330,9150593972441799966753),(1335,3416411),(1337,117661167575174),(1352,837756402579202075),(1354,2040037),(1355,102816619372691),(1356,132505715417264),(1357,3481969),(1358,1135030266030686301),(1361,3383659),(1362,9298167906338033598497),(1363,6494024117452704669832),(1364,8966176069101918019757),(1366,102816149790893),(1367,3579078226246335963158),(1368,104576031436796394391986205),(1377,129205167063215),(1380,12685009069),(1382,11745444009),(1386,1080977169931051089),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,96768768565387),(1394,76171514199740671709274281),(1397,9187505493132019597506),(1400,136903694622889),(1403,1094477526070542490),(1405,139104060383445),(1410,9298122867041077305433),(1412,9187577550176570228888),(1417,10551929440923711389721),(1418,1094498968359362743),(1419,10201489432),(1427,8412728726838417309849),(1431,29319698112917294823981078),(1433,104576695564622343550132250),(1436,716157013416132753),(1442,1117005966950203423),(1446,97318457368710),(1447,139101174235293),(1463,29319808824921777947009053),(1468,1032515441575152628765896966170),(1473,14161469587),(1474,1121529913046130869),(1476,1139547611231781084),(1478,133603213631638),(1486,12282380423),(1488,15705227370),(1489,133602944999571),(1492,1695774),(1500,7674768860558251925640),(1501,1121528812326428817),(1504,73450582451812417874051225),(1506,16711876725),(1509,544757697290793403921059741836),(1512,29319845722916825407553565),(1514,9335079443521531822237),(1525,16107880560),(1527,37783211944481459865616416),(1528,37783211944482009621430304),(1534,1139543212648243401),(1535,14362574876),(1538,133603213631654),(1539,65289816489413132611166344),(1543,1139547611030003880),(1544,1139544862318362829),(1545,76473450479740094625972418),(1547,6040436766),(1548,9187505488733838868674),(1549,9187505488733100589209),(1553,11806479192865622130720),(1555,139104932921525),(1558,842273747780214938),(1559,134706416558269),(1565,851282596369686674),(1567,878307482668359705),(1570,626472924476854024459007885506),(1572,136905506881717),(1575,34155991763780352463994912),(1579,139104932790453),(1580,1139547609687883957),(1583,76473745654662473696542925),(1584,7895909108658951888924),(1591,1058448728716075162),(1592,73450656238788712510881960),(1593,14020088505352482938909),(1595,927841589400092719),(1599,8412728729037172129949),(1601,11806208973589042167833),(1604,819754099772031030),(1605,136353804828750),(1608,133605831155925),(1609,927841588460568607),(1610,8670879537985821442187),(1612,132502896590993),(1613,981904030141407378),(1614,100067303571590),(1621,106115020095645),(1624,7121294492848293650486),(1625,1121529913046163637),(1626,106114684543121),(1631,711654512695975969),(1637,873796744135131270),(1639,873794544776331398),(1640,11806208973588706598929),(1652,96718677547955175890878481),(1653,873798944165191818),(1655,7600896314770914394139),(1660,13825917006),(1664,106115020071065),(1666,14362591262),(1667,1753270),(1670,100616455315609),(1671,12987070831177165439005),(1673,119861130215514),(1676,7305658338148569120903),(1678,702630267856855070),(1685,8412526042313250930856),(1690,810742502202261534),(1692,824256600088977543),(1694,102816283992218),(1695,995415378779332754),(1697,1139539913509036205),(1702,9664389136),(1703,73450287285877996604506250),(1705,12322906976431257542726),(1707,12986944725439192760337),(1708,711652309310234648),(1710,1982678),(1719,1058470170803527855),(1722,123709286932626),(1723,136905372663977),(1737,12765628834750780792858),(1740,123708011577497),(1742,75264044968212307621019794),(1748,1117015867252736089),(1749,716156463526002742),(1750,106114617516192),(1752,132506721837229),(1754,7896134288640320413774),(1756,100617059377297),(1762,129204428857483),(1767,15637799081),(1772,139104932995265),(1775,7121262966551994310710),(1777,12987016787981637378080),(1781,1008925627905581208),(1786,16242032718),(1787,12482961466),(1789,136905574064281),(1791,9298086833846011830353),(1792,7600761199081552486428),(1795,981899631557959818),(1800,7158178974346951868550),(1803,1026919682631098536),(1804,1121530463741468822),(1808,7674638263316085186705),(1809,8707921672960638042284),(1810,136125575894832257351907518491613175422997),(1811,139101174227101),(1812,106115020087453),(1822,9298240006267967209642),(1827,309519165923789311318398599185),(1835,708166386865487349836331925536),(1836,79171682951199),(1837,118209782366361),(1838,1139543211641249949),(1843,124806650757288),(1847,106115489980585),(1850,68915671624569631903293594),(1852,1094478076094898346),(1853,133603213631623),(1854,8412557571358731862166),(1855,8412557571358731853959),(1857,100617126535303),(1863,16711819465),(1869,100617126535337),(1872,76473745663672971553325268),(1874,1135044011537268916),(1876,100617059377302),(1877,846779546028318867),(1883,139104933011688),(1899,1491059),(1901,9298086840441269624910),(1902,16644980918),(1905,5801279234161443803774831741747232),(1908,1008919575893114911),(1910,98967590600806),(1913,10469695516),(1915,1085495067438088337),(1917,869298093987979409),(1918,129205167055017),(1922,11806425149670160719904),(1925,9298240006267967234218),(1934,16711983320),(1935,711652310853885985),(1942,118210050842771),(1947,13825138766),(1948,66497856824778177679360139),(1950,11677589535),(1955,1085496717511073962),(1965,981904030141407387),(1970,9335174031210750632114),(1973,11584825526706189361181),(1974,1139547611231649980),(1988,16241918016),(1990,1139543210835968173),(1994,1491103),(1997,132503433502889),(2023,4462655056206179551408873255616652),(2026,133603750527158),(2030,702640712008851484),(2035,8043645194133748531233),(2047,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2088313 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3146658641054d 0x134c09781350056 0x3742be86810786 0x168c6fd805d0b4e) (w 0x11ec34780ba818b 0x96c6fd80c50cf2 0x2ee02e85a31e3a 0x37ec335805b08f5)) (q (w 0x168c05d805d1e3a 0x17634786a280b7 0x1aac2be80450241 0x37c06840458b46) (w 0x14c33582f50722 0x87c3038325180a 0x10546ae8d070442 0x3742bd85810bba))) (q (q (w 0x16c2d385a10afa 0x3a3c2d186ab0d5a 0x6fc3df4045808a 0x70c3f6405b8f86) (w 0x1a8a02dc05b03aa 0x10aa05dc04903fe 0x9c03e4045808a 0x1f60138cf9059a)) (q (w 0x96a062c2eb04b5 0x19b412d40d185da 0x36e32a825a81af 0x96a087c65904b5) (w 0x19a412d41218c9e 0x53e251825a825f 0x96a0afc63f0961 0xbcc12d41718952)))) (q (q (q (w 0x5de335825a82e7 0x96a0bdc2f504b5 0x18fc2d9417d9486 0x61658a825a82ff) (w 0x96a0c3cb8904b5 0x2e8c12d41938ed6 0x6861e9825a832f 0x96a0d5c83304b5)) (q (w 0x312412d41b9911e 0x756449825a8397 0x96a0f0cc9104b5 0x18fc61741e39966) (w 0x79e73d825a83cb 0x96a0f4ce7904b5 0x186412d41f1980a 0x7f675b825a83f3))) (q (q (w 0x96a100c7c904b5 0x2aa412d4209988a 0x8667b6825a841f 0x96a111ca5704b5) (w 0x54c12d4229970a 0x8ae5bc825a82a7 0x96a119c63f0ed1 0x3d9412d42359a9e)) (q (w 0x8f631f8d5c846f 0x96a126cbc104b5 0x18fc4484251940a 0x96631f8df484a7) (w 0x96a12fc3bb04b5 0x18fc7c442618c2a 0x9a61ae825a84c7 0x96a135c63f1db9))))) (q (q (q (q (w 0x3f5412d40b38166 0x9de44f825a84db 0x96a13ccaf704b5 0x3a8412d427f98e2) (w 0xa0e1ec825a8503 0x96a143c2af04b5 0x1afc12d42898eb2 0xa3614d825a8517)) (q (w 0x12ba147c63f1d49 0x215c12d42938c7e 0x3c6078825a852b 0x96a14bcb8d04b5) (w 0xa6412d41fb83f6 0x1be037825a8533 0x96a057c0af04b5 0xb5412d406580ca))) (q (q (w 0x306060825a8537 0x96a046c08d04b5 0x41c12d40e981d2 0x1c6038825a820f) (w 0x96a153c63f1321 0x14c12d41ff83fe 0x36006825a80a7 0x26ca05dc0bb04b5)) (q (w 0x108212dc25302d6 0xaf400742a9880a 0x99464e42ab8586 0x1d3c0a942af800a) (w 0x3ce2162c2f90573 0x884607405180a2 0x9ac287805c8593 0x1fc6588efa80bb)))) (q (q (q (w 0x7040ec8837115a 0xea47148dde80ff 0x22b43e588130712 0x7640eb81cd106e) (w 0x20da135c1b30382 0x204c0da82cd8b02 0x1fcc13588b70ad6 0xe9c1c18dde836b)) (q (w 0x1f4446426b996a 0x32241c38a3b0752 0x22dc2bf8037007e 0x22bc13587cb03a2) (w 0x22da01bc1b50366 0x74e0e9807d81ba 0x20da168c1bb00f9 0x74c45682d1006e))) (q (q (w 0x20dc71388ac806f 0x15ac45b81c503b6 0x36aa169c0371026 0x62c04e81b100c2) (w 0x1a2462b88c28317 0x36ac030809b025a 0x1e2216ac8b90362 0x26c416a8189035e)) (q (w 0x162c35180410316 0x22bc5ea80330ad6 0x2d3c45640339172 0x1f2c0198189827a) (w 0xdc409856b05a6 0x622019c1b3036a 0x322201bc0dd0366 0xc413a841f145e)))))) (q (q (q (q (q (w 0xf946d541898056 0x62e51781b1025a 0x22e409687f11911 0x9d40d7802f08e6) (w 0xdc0c480410316 0x22e406e80330366 0x22b41358836806f 0xdc40981d305a2)) (q (w 0x73403e40378366 0x62601b87f31026 0x389c45681d900f9 0x6260c480370fe6) (w 0x62441b81c100f9 0x1f201bc0370fe6 0xdc3e58837038a 0x22da0c4ce2700fb))) (q (q (w 0x62445681db0b02 0x1f601b87cb00fa 0x36646d6815d1119 0x15fc01f8a291912) (w 0x73c3f988b7115a 0x1f440981c903a2 0x6cc01980370f96 0x6ec7ca88368067)) (q (w 0x341a01bc8b71026 0x16b201bc0370afa 0x2c9a01fcb270212 0x31dc446407d83e6) (w 0xa1421e80a08213 0xc540bb8c8907a2 0x22bc45c810f00e2 0x36b464440719876)))) (q (q (q (w 0x22b40aecd011296 0x16343c7857f027a 0x5720c4c0370366 0x1c20aec0370366) (w 0x3ffc69f81990d1e 0x2ce40ef80610106 0x22bc45c827510b2 0x162c35185870366)) (q (w 0x76c3e580f50066 0x574456813d116e 0x1c601b80d90082 0x1c401580fb0255) (w 0x76c3e581b301b2 0x574456813d116e 0x1c9a015c0370082 0xac0ba812d00ee))) (q (q (w 0x76c3e581b31172 0x1040ae88ad116e 0x2a9c42c402b806e 0xc40178acd0586) (w 0x4f43e580f50056 0x1040ae88ad03b6 0xae01b81b3116e 0xc404e806d007d)) (q (w 0xdc0d988af1172 0x624649802b008a 0xfe0158581106e 0x160441b81891925) (w 0x1a3c0e540718056 0x20e351851113ca 0x35d204ec5230395 0x17414540fb818e))))) (q (q (q (q (w 0x1f403681a301f6 0x1762cf8b270a36 0xac2c081890211 0x22bc45c805c80fb) (w 0x364038802b0366 0x20c644405d806e 0xac2be807d057a 0x16b203ec071007e)) (q (w 0x22bc45c805d0eba 0xac02280370366 0x322202ec07d00e2 0x1c403e805d1c42) (w 0x6cc0158045007e 0x1714456402b806e 0x1fcc2c08837037e 0x6fc166403f8056))) (q (q (w 0x1fcc01f8ddf115a 0x6f4166403f8056 0xac3f9803f0f96 0x1f2c6ef807e807f) (w 0x22dc0ec88ad03ae 0xdc01587f3007e 0x17624980da807f 0x7044568e29106d)) (q (w 0x1fcc01b88b703b2 0x1c62c0803f0056 0x20dc0df8cab1159 0xac3f9803f00e2) (w 0x170a015c1b3006e 0x397201bc5d30906 0x185c113803717aa 0x9601289e8806f)))) (q (q (q (w 0x2c008885f1219 0xce3488032807f 0x5a038c6890099 0xca03ec871038a) (w 0x36b469a4033804e 0x374019862280ff 0x3c1415686dc8067 0x4bc5fe8a068107)) (q (w 0x104206dc6090412 0x1de454d87b50bfa 0x166207dc7771482 0x25cc3f48dff03a2) (w 0x35456f88fc8213 0x4f654a85588257 0x62600580150219 0x30c086801b1365))) (q (q (w 0x1a4c399418b8b12 0x62c07f878b0333 0x25c09a418b8186 0x385c3a78106812f) (w 0x25c14f8a371b8a 0x15fc08280411b72 0xe409a4097827a 0x1404b84911f36)) (q (w 0x12ac26383c71936 0x41402080c302be 0x160c5857f0b12 0x1d3c0c881811929) (w 0x3c06281070632 0x80c7cd85df1b62 0x4f41e380270922 0x25e19082b88073))))))) (q (q (q (q (q (q (w 0xe404c82a11b8a 0x326c22880050d56 0x57c25584c5098e 0x162408280410186) (w 0xa8a002c18b0afe 0x1420b8055012e 0x62c082857f0082 0x1614061858902be)) (q (w 0xe60f5865a800b 0x161425583c714e5 0x1427780c30042 0x4ac06a88c6800b) (w 0x160028d068043 0x1202ac07d0e61 0x200a002c58d0b12 0x4f41e8407d827a))) (q (q (w 0x26609e855c812f 0x4a061c13d15d5 0x4f40074013827a 0x2609e8008801f) (w 0x304a062c13d1831 0x4f460d4105827a 0x4ae09e87a8820f 0x2b820afc13d1b39)) (q (w 0x4f46954181827a 0x64609e8e748317 0x39f20d1c13d1cfd 0x4f470b41b1827a) (w 0x6ee09e8250836b 0x16da0e4c13d18fd 0x4f40ba41cd827a 0x73e09e827e82eb)))) (q (q (q (w 0x27520b2c13d02c9 0x4f43dc41d1827a 0x75e09e829a83a7 0x3a2060c13d0181) (w 0x4f409640e9827a 0x55e09e8156825b 0x36a0efc13d0555 0x340403f40db827a)) (q (w 0x9c203fc1ed023e 0x1a4c488413d8346 0x6e20f5c16b1206 0x1a3448841b983c2) (w 0x7ce1af8f6a83db 0x82a0f5c1ed03d5 0x6ae1e181ab02f6 0x7b63ce826302d5))) (q (q (w 0x3360f580e50199 0x54a101c16b0b1d 0x5840ac821702d6 0x8320a9c1e702e6) (w 0x566133825d0346 0x49a0d1cdcf03f9 0x17640e4420982d6 0x14c29186ad0b5a)) (q (w 0x148c303820b8b02 0xaa106c041008a 0x9c09242278d2e 0x6f441d412582d6) (w 0x16e02d87f70f9e 0x6cc4728bb90185 0x9c451a41bd808a 0x30c0368bcb0722))))) (q (q (q (q (w 0x87c0de81bf107a 0x91c120858100b6 0x88457885190b3e 0x39c6ac80dd0366) (w 0xd2036c5810afe 0x1aac2d681770ad2 0x6f62c08d58806b 0x30a01ac0450069)) (q (w 0xd601a80c38abe 0x1140d981bf11ca 0x9462c0805b00a6 0x6f4128883d0069) (w 0x69c073805b00da 0x1604022857f00a6 0xd609281b302d6 0x1e8c07681d903d9))) (q (q (w 0xd60928035023a 0x1aa474781770a4d 0x373c15082430146 0x6cc0b584f10586) (w 0x20f461f87f880db 0x14c02d82c30186 0x6cc0368581008a 0x1ab202dc035024a)) (q (w 0xd601a805b1b9e 0x239405281c3002d 0x40c0ca800b0022 0x160402285ad0416) (w 0x301c09980b90282 0x5dc1258249026a 0x1aac303817d0d5a 0xd40d9821f0442)))) (q (q (q (w 0xfe00a803e802f 0xb0c01880a303a2 0x1040d982030112 0x121c572826c80b7) (w 0x26c0fe8441020e 0xc46e78db90146 0x36b402d858d0a4a 0x147429181b30082)) (q (w 0x1f42036c035002e 0x22648688e503b6 0xf6c66782650589 0xa8456680f50462) (w 0x22474d822102d6 0x36b402d806d00be 0x147429181b30082 0x1c62036c035002e))) (q (q (w 0x34259409b81fa 0x86a052c16b011e 0x29415783e11a32 0x2240fe80f50136) (w 0xb0c123824900be 0x16c2c6806d0482 0x149429180411b5a 0x6cc01a80170a3a)) (q (w 0x5ac683401782d6 0xd41178d0c806b 0x7fc683405b8082 0x1b63a7805f8122) (w 0x5ac02080170346 0x7f4048408980b6 0x5ac00b8dcf1dfa 0x16e020808900b6)))))) (q (q (q (q (q (w 0x7bc10583b900bd 0x1ab41248d9900a6 0x160406e80450a46 0x16e00b816b00b6) (w 0x160406e801700d9 0x9ec18f405f82d6 0x160406e80018002 0x1b60b58209002e)) (q (w 0x1a8c420808d1e79 0x160403680491252 0x2982036c57f02d6 0x7d42d2839702fa) (w 0x8841608dad1cde 0x178406580dd043e 0x4a202fc05f00da 0x1d3c12f406d82d6))) (q (q (w 0x5ac0f082808113 0x296111874f0137 0x341c021808317d5 0x9842e4829d0342) (w 0x17ec2f7835903fa 0x13242608afb0432 0x26c0368017078e 0x37ac052810504ee)) (q (w 0xa0c0b5805b00be 0x7f2041c223025e 0x88c041852707ee 0x20e02f805b02d6) (w 0xcaa052c16b0371 0x1d3a05cc08302d6 0x7fc0b9823505fa 0x5c0b980908187)))) (q (q (q (w 0x32e01a816b0106 0x93c5f7879b0e29 0x2441a9835b06b2 0xc8c05f865f0086) (w 0x6240e986a9034e 0x8b41228241045e 0x6c0658325064e 0x5c104821f0406)) (q (w 0x2e427a808300da 0x16c02f8deb006a 0x5ac06140bf82d6 0x1eb44b440c3832e) (w 0x10c4d680d50d26 0x2a640d380a3033a 0x90411781af035a 0x8841c88325064e))) (q (q (w 0x32e1fc83f1043e 0x25a2073c1130085 0x1a4c5f58ba11c8e 0x3a6c15282c3014e) (w 0x87c05a80e7034e 0x32c090858d09ea 0x15c40cb822101be 0x12432f81770a4e)) (q (w 0x16c6f580bf0186 0x20c01a80b902d6 0x82400b805f00da 0x2fc401688d2814f) (w 0x10c0ce8a9d01aa 0x69c2fd81af035a 0x3e6c09f82a50e32 0xefc1f880a70646))))) (q (q (q (q (w 0x5dc293857101be 0x13d400b86a90cbe 0x30c1c881970172 0x16c02f8deb017e) (w 0x1b4041803502d6 0x37da016c21f0442 0x117c0218beb110e 0xa8405181a7135a)) (q (w 0x9142438329035a 0x17642ea824b0492 0x30c024802d0b92 0xd405c80bf0b1a) (w 0x16c00b816b1bd6 0x2faa016c06d00be 0x844d6845f1022 0x10fc2218051013e))) (q (q (w 0xcfc2c68ceb0bf6 0x39c0488e231c7a 0x1240fb81a70086 0x37c0fb8e9b012e) (w 0x5ec09080490722 0x92c124832503e2 0x35dc356817d0bb2 0x5c10f822102d6)) (q (w 0x20c036805f00b6 0x5e01686ab02ee 0x5ac4f28021806a 0xfdc0c08612805b) (w 0x88c4fb80e90e9e 0x4bc037828d03fa 0x10e4548280806b 0x2b2402b841b033d)))) (q (q (q (w 0x19c10181dd02aa 0x73a028c04104ae 0x5ac059837706f6 0x364c02889f080af) (w 0x24cc0ad88d7039e 0x16340cb80c30532 0x2e84000874f1226 0x840b5804113ae)) (q (w 0x164400685490a56 0x1dd450c8693004e 0xd6409b822a80b7 0x19e0b9820f1a7a) (w 0x16ba036c0ef128d 0x1a245a240838af6 0x161c2c1804914a2 0x7cc473409f8b0a))) (q (q (w 0x22c4193802705be 0x1b8438b80f301c6 0xc76d40a38e0a 0x29e2cd859909ea) (w 0x4241b38bc50d6d 0x2d627a85930006 0x150c0018c5f020d 0x2d46878597127a)) (q (w 0x240440d80a708a6 0x29e34782228007 0x166c2cc84f51db6 0x1dfc3dd800308be) (w 0x233440d8cef0146 0x1242c2852b182e 0x15ec2c381b70b06 0x3472001c09f0106)))))))) (q (q (q (q (q (q (q (w 0x28e39c855b1fba 0x166c2cc84f5014e 0x161c0db858508be 0x304408340b58af6) (w 0x1a3c09782230506 0x2d42c385430146 0x124041809f0006 0xafc7c640b98b06)) (q (w 0x2fe6bb8c571286 0x1adc181868f0ba1 0x2fc08483670032 0x1f143ed871d0f4a) (w 0x117422a87cd0f86 0x13e427b84531c02 0x2e42cb859909ea 0x1242c287bb016a))) (q (q (w 0x1042c381b70b06 0x27c34d80830af6 0x324a05ac1eb0006 0xb7c07980e3064e) (w 0x1f6c00c81390e2e 0x37fc3e687c30f8a 0x660f58e0108ba 0x161400c80a30b31)) (q (w 0x161c0db85830092 0x1c1400180830af6 0x13d40534019816a 0x6dc2c180490b36) (w 0x27c041857b0b0e 0x26462f40a38032 0x2fc3e88525020e 0x28c2298ad508ba)))) (q (q (q (w 0x15ec02085850032 0x66001809f0106 0xc9c3e782df03e5 0x3cc0718c93004e) (w 0x1f0c3e081390e2e 0x1ec68240998f9a 0x1c1437080990006 0x6dc04180190efe)) (q (w 0x161c2c180490af6 0x1a4c72b40038b0a 0x6dc2c180490033 0x20e2c3857b0006) (w 0x117404cc4fd0b35 0x27e4228c170fda 0xac415a8e2502f1 0xd7c6688c830116))) (q (q (w 0x26dc39a86fd0dea 0x1ec04f408b83d6 0xc04189b70eea 0x15ec2c18049036e) (w 0x239a051c52b0b0e 0x119c49e808b1bb2 0x26456a8d0f08c6 0x24bc43188cd19de)) (q (w 0x28c4968db50ff6 0x6dc2c180490b0a 0x1dd4001857b0b0e 0x1faa045c083136e) (w 0x22c4108e010132 0x161404189b70eea 0x161c0db85830092 0x3ba2041c0030af6))))) (q (q (q (q (w 0xc04f85850132 0x14ac2c3857b036e 0x322a045c5830092 0x27c0458ee908ba) (w 0x6dc02485850a56 0x15ec00180830b0e 0x1ec529408b8b06 0x16143bf87051dc6)) (q (w 0x20c2c381b70092 0x27e2c1857b0006 0x22c4008d570ff5 0x16140418da9013e) (w 0x15ec2c381b70b06 0x160c0248d4d0006 0xe7c19a83048007 0xd7c3ab8c83080e))) (q (q (w 0x21d44ba88f30aaa 0x26344c981eb1bb2 0x1cd422b845b0d26 0x26dc3ba8d0f0b2e) (w 0x2152041c5830092 0x161c2c2887d0156 0x22c0418df68117 0x1244db87751a1e)) (q (w 0x2a4458940838b06 0x20ea04fc0491072 0x63c15282d917a2 0x1ddc5208c730bf6) (w 0x22c2ad8d0f06ce 0x20c1e4809f0686 0x160c02485870b0a 0x124779845b0006)))) (q (q (q (w 0x160c02480e10b06 0x1dfc38280188007 0x1242c380030b36 0x91413840038b06) (w 0x1a47e740198d5a 0x314284856f06fe 0x1ccc12286ad051e 0x24c13982711e5a)) (q (w 0x3cf2034cc2d1226 0x1a4776819104aa 0x4ec46b8825185a 0x160c4258959029a) (w 0x8f41298ed70b16 0x8fc0584069826e 0x1cf4370839f073a 0x6a404080cc8107))) (q (q (w 0x20403a846a8117 0x24e0f586d680eb 0x1b3a04fc1eb0dd1 0x7ac21840a383d6) (w 0x2ae0f5842c814f 0x1a62058c1eb02a1 0x7ac09140b583d6 0xa60f580288173)) (q (w 0x5ac006809b0085 0x54c13c400d8e9e 0x26e0b582868087 0x932029c58100a5) (w 0x1cc3a740bf82d6 0x3162c1832a80e7 0x203447e80230b9d 0x7040e38aa50fd2)))))) (q (q (q (q (q (w 0x15f44b98855038a 0x64c5c18c9a8047 0x8340fc40cb8396 0x5641bd83771116) (w 0xc9c54b80b30512 0x5cc49381f103ce 0x6fc0b7880d0086 0x9c47e81a50366)) (q (w 0x35610f81d48167 0x207c0438ef71279 0x1fa4021824f0e2a 0x88412280790732) (w 0x79c1168239169a 0x23f41ac80d503e2 0xc9a03cc1a7004e 0x3560b981e703f6))) (q (q (w 0x44a8407980f2 0x24f42c2858912c6 0x4c2000c1a5004e 0x2b0c3a7801f0efa) (w 0x29bc39a839f054a 0x106437e89b712c6 0xd5c09b8a230352 0x38c144835904f2)) (q (w 0x5cc0f3832701aa 0x403c802711fa 0x215406280c28003 0x7644b940018002) (w 0xa5c07e880d0b02 0x2cc42a802711fa 0x7bc09940018002 0x275c153879500a6)))) (q (q (q (w 0x3fc2918b9d0652 0x96c00380271bf6 0x1a4c78f8090800f 0x16042bd80dd0092) (w 0x12451f80070afa 0x4f2003c57d004e 0x14c021874f04ba 0x15f42bd802703fe)) (q (w 0x1e2be823d000e 0x1d200fc65f00b9 0x2e404f80a30ec2 0x20e202ec5450a8e) (w 0xea03ac8c7038e 0x1a4c504403b9cce 0x1ccc346873302d6 0x1a4c2be8a0880f3))) (q (q (w 0x5403c40b38e66 0x160c08c8202802b 0x1e62be858b0b12 0xe2c62c856f02ad) (w 0x9f414283548187 0x37e6a1818281ab 0x162c2c182590405 0x28a073c57d0b12)) (q (w 0x30c77640e9828e 0x244c4128e5d1776 0x1624101868d04a6 0x264c2be858b0b06) (w 0x160c2c482030d1a 0x80a061c57d0b16 0x162c2c185891232 0x30c3ef40ed8afa))))) (q (q (q (q (w 0x2b42a1854b01da 0x1624101868d0b2e 0x30e2be858b0b06 0x214072805d075d) (w 0x1a3443a80690352 0x1dd43828a1908ae 0x80c22980c30efe 0x15f42c585830b12)) (q (w 0x39a02ec0e700f2 0x1624101868d00d2 0x30e2be858b0b06 0x264a072c68d0fbd) (w 0x73401b898b1666 0x235a01bc9131dda 0xc9c16f82e7068a 0x326412d824f006e))) (q (q (w 0x38c0d38ea901ca 0x1e406181a9010e 0x1624101868d01ce 0x1c142be858b0b06) (w 0x1dd450c877f0dc2 0x7cc46b40378b36 0x69c32483ff1ade 0x21c29785311316)) (q (w 0x1a4412854b1562 0x3b401b868d02fe 0x1dfc3ba86e11432 0x1624101805d0b36) (w 0x39c03c858b0b06 0xde2be802703da 0x262c12782a90689 0x2ab42e686a711ae)))) (q (q (q (w 0x21c0d38eed025a 0xca4119832680bb 0x69c754805d0592 0x1a40d4808701c6) (w 0x2864551825b0fbe 0x1dfc3ba87050dc2 0x1e401b86271bc6 0x1624101868d01ce)) (q (w 0x1ec2be858b0b06 0x18b201bc0e700f2 0x1d7c3d08d53014e 0x4544e0836c80bb) (w 0x1c141cf83a10666 0x6a202ec05d0e7a 0x10340a3862f0df6 0x84c10a80cd0126))) (q (q (w 0x1c8c3c083ad00ba 0x2e405a809f0e1a 0x140c2a4854b0a8e 0x214040845b0a0a) (w 0x1ab444285b480bb 0xe7c1d08333066a 0x1de42e4873d1536 0x1742cc8c4f0efe)) (q (w 0x17622d850509ea 0x24e2cc8a1b075d 0xb8406780b70dfd 0x28c36d81a9093a) (w 0x151c05c80b50052 0xacc43a80690126 0x204042805d056e 0x1414342868d08b6))))))) (q (q (q (q (q (q (w 0x264c500898a80bb 0xffc049c17f131a 0x29bc3ad85331aa6 0x6a424e86fd0e02) (w 0x152404080290146 0xa628280b90a8e 0xeb4014814b01d1 0x21428280b90e1a)) (q (w 0x9c0f6805d0d1a 0x1624101807901ce 0x135c2be858b0b06 0x80c3468875006e) (w 0x15f42c585830b12 0x21d403483308053 0xa42cc87751432 0x80c34680e700f2))) (q (q (w 0x15f42c585830b12 0x24a014c0370a0a 0x14c432183ff0156 0x29bc520852f1b26) (w 0x1a34034808b0dfa 0xa42c98455016a 0x135c01381ed00ba 0x39c01b85030a0a)) (q (w 0x160c2c4820300f2 0x1a3443a857d0b16 0x162c2c185890406 0x16241018ed70afa) (w 0x25642be858b0b06 0x160c2c482030d1a 0x1a344ba857d0b16 0x162c2c185890406)))) (q (q (q (w 0x2e0c14940298afa 0x27f428b83ef09e6 0x2c5c020810113ae 0x162c2c185890406) (w 0x3b5c12d80290afa 0x16242c1858b0406 0x14e410140298afa 0x15f42c585830b12)) (q (w 0x27a2014c029006f 0x2202ec2bd0576 0x217c00e802f00ee 0x1040d9862313d2) (w 0x32fc197807e805f 0x36b41d482c700ba 0x71c0f6405d8366 0x15f4020805d00f2))) (q (q (w 0x17601480370b16 0x1aac034c6850099 0x160c101805d03ca 0x15f42c580290b12) (w 0xce019857480f3 0x1a203ecdad00f9 0x1f403c807f8a2e 0x160c2c482030066)) (q (w 0x10401481b30b16 0x80a019c05d0afa 0x15f42c4858300fe 0x6d203cc58b0052) (w 0xa7c0cd803101b2 0x1840d98ae310ce 0x34a030c62313d2 0x1524015804d05c6))))) (q (q (q (q (w 0x396c3558075026e 0xe2c1bb80390046 0x7406c830d062a 0x27a4564807900c2) (w 0x16241018fe70c46 0xdc014858b0b06 0x1741ac857d0082 0xcf40db40238066)) (q (w 0x6cc2c5802300fa 0x1742be80410052 0x9c348815c8047 0x1c0c034402b8082) (w 0x27a4020801d062a 0x80c01b805d0056 0xa42be85830b12 0x1c0c532401d8b16))) (q (q (w 0xac18683151cb6 0x160c2c4820300ba 0xce2be858b0052 0x12c0188ac90315) (w 0x8c0208033005e 0x17401589e90c46 0x160c2c48203006e 0x742c580290afa)) (q (w 0x15f408887a2803b 0x162c0148037003a 0x240078054803b 0x3e349806c8013) (w 0x1d3a011c01d0ffa 0x634708402980ca 0x59c0b4821c8057 0x8f2015c02b1a7a)))) (q (q (q (w 0x1bf405e402f803a 0x31841b582950e6e 0x163c420801b00ae 0x9c4748905011e) (w 0x72c4348d3d026e 0x12435181730032 0x13d46d48223160a 0x8c27e801d127e)) (q (w 0xc40d783268063 0x640e588691a7a 0x13f402486a302e6 0x7427a8da90046) (w 0xae0f3802a8063 0x6443482230062 0x1a8c02489050396 0x746d484f509fa))) (q (q (w 0x250200cc02f0046 0x3e00e8019001e 0x1aaa00cc90d0055 0x15c02940238216) (w 0x24140138031800e 0x15ec00e86a30092 0xde06e80908067 0xe62bd801d0b02)) (q (w 0x85c69e404b801e 0x5cc0ff8053039e 0x7401380070396 0x73a026c57b00be) (w 0x22c40e580f90cde 0x7434b8a3d04f6 0xcc2bf858101ba 0x13419d857b00be)))))) (q (q (q (q (q (w 0x15ec00e8d1300ab 0x13d412d804b009a 0x28fa025c02f001e 0x13600e808f004e) (w 0x23c113804b037e 0x1604081801d0096 0x384047400f801e 0x3e007804b003a)) (q (w 0x23c51f86931e3d 0x2072025c581003a 0x163c557801b00ae 0x24fc00b80331282) (w 0x1a8c0d2825b001e 0xce00e89050092 0x18ac14b813d0219 0x4bc0a1823702e2))) (q (q (w 0x1a8c024817304b6 0xa2479e405d803a 0x4f4193810d06b6 0x1a8c0248173034a) (w 0x7401985851252 0x96c019805d0056 0x1a8c0248905034a 0x38c14b402b803a)) (q (w 0x7435180490056 0x2e0c0af402b805e 0x740e581931bd6 0x2c24037403384b6) (w 0x17612d801d025e 0x7401981cf0122 0x96c0178017034a 0xde0d2801d006e)))) (q (q (q (w 0x88c0a180af1935 0x165c4a9405f803a 0x17c0008a9d04f6 0x4dc58989b70eea) (w 0x6c0e780571a7a 0x694007858f0066 0xcec12d80170056 0xdc0ff83b902e6)) (q (w 0xee4018802f003a 0x7400b803703fe 0x302000c02f04b6 0x309c6f5853507ee) (w 0x740eb81cb0326 0x2faa00bc57b04b6 0x36c2e481870e26 0x25a449981fd1612))) (q (q (w 0x1614007801d0112 0x96c09782830af6 0x14dc014828c8037 0x4bc00d801700de) (w 0xfdc04b401784b6 0x64c6f586a9029e 0x3bb448981cb01ae 0x6e2bd825b003a)) (q (w 0xb0c014c07b1a99 0x24cc04381a71d36 0x216c05840318d26 0x1bbc61180a9119a) (w 0x2cbc3bf873d0e0a 0xce37680eb0132 0x1ccc10282571931 0x96c0238e830192))))) (q (q (q (q (w 0x9a415f89130af6 0xbc0d289f50e9e 0x21c0d3825b0006 0x15ec4b485851266) (w 0x3ec1034003801e 0x20c0a483350666 0x116c3bf8b2f0066 0x21c0018beb1bc6)) (q (w 0x235c499897506c2 0xc400d826f12d2 0x3ac12d800f003a 0x7b42c2852b0d2e) (w 0x1a4c00b80c50af6 0xe000802f0056 0x24cc138822f1e79 0x6e34985850036))) (q (q (w 0x26dc3ba8d0f17fd 0x34f409b81611626 0xc0b9801b0032 0x42bd8017018a) (w 0xbc12d800f003a 0x74683802b0d26 0xe00e80ca8003 0x1d3c6378f5b0045)) (q (w 0x74068820103c6 0x14b400f86b6802f 0x740008d048033 0x17dc0318e068037) (w 0x11c12786390522 0x33a404182a50fbe 0x25d446b8361092e 0x1cf403380490d26)))) (q (q (q (w 0x1524056877f0eee 0x9bc18d800f0656 0x73c4fa81a70c1a 0x96c010801d0006) (w 0x28645208018803f 0x1dd43bb840506c2 0x1524056893311ae 0x745d0832b0d26)) (q (w 0x1d3c05d81ff0e9e 0x74007801f0033 0x65c20481a6803f 0xd8424b8f05054a) (w 0x1240fb869311ae 0x1cf42a48beb00ce 0xcac05687770efe 0x3c00c800f003a))) (q (q (w 0x8400e8003039e 0x74093801f04b6 0xc0e7805d03da 0xbc12d8021003a) (w 0x1604183801b0b02 0x3412007c01d0036 0x400e800f0b0e 0x3c00e8d06801f)) (q (w 0x6600e8d04801f 0x60008ba9001d 0x23c02681d91465 0x746838001003a) (w 0x7409480010096 0x400e81168003 0x4400580148003 0x47c00980088017))))))))) (q (q (q (q (q (q (w 0x6cc6d68025036e 0x1040d9833d0002 0x2dbc40940098002 0x1a5c68988b71156) (w 0x740a2400f8092 0x150c03780908027 0x840e7804900b2 0x96c0098003003a)) (q (w 0x740248a33005e 0x122009c01d024e 0x341a00ac01d13c6 0x742009c01d0026) (w 0x6e050874f0356 0x4c00e80710091 0x17741658072803f 0x147405286a903a2))) (q (q (w 0x40e580d70a4a 0x8ea011c02f0042 0x1ac2e68a370036 0x4b40e782a100ee) (w 0xfc00f80210046 0x4c0d9816f13d2 0x80c0008041003a 0x52009c019005e)) (q (w 0x73a00ac013004e 0x400e8d01023e 0x74007401b805e 0x8400d8009004e) (w 0x104009802f002a 0x4c0138a350002 0xc6834009803a 0xe017825b003a)))) (q (q (q (w 0xa0c00180350375 0x84004801d025e 0x662007c02f04b6 0xbc00089d7032e) (w 0x341c009c01d0092 0xc0dd839b003a 0x402080090042 0x166200ac25b005e)) (q (w 0x117c093832b00b6 0x3c2c14f800d057a 0xc9c70c82570242 0x402080fd0026) (w 0xc0dd801d0092 0x54017825b0042 0x3c54e80090b1a 0x4a006c01d1a0e))) (q (q (w 0x386409080df00a2 0x402080fd064e 0x96c01080030376 0x242c68015005e) (w 0x28cc00e8d07001a 0x13a001c01d0092 0x31c002816d0362 0x1d3c0858c6f021e)) (q (w 0x884112809b01a2 0x2b240f44005805e 0x5b2004c255005e 0xa7c06a82851d56) (w 0x73c12a8009009e 0x16002802f003a 0x842006c02f0119 0x5cc69c827902c6))))) (q (q (q (q (w 0xbc000801d03fe 0xbc0028202801f 0x1600180010082 0x140b2800f1a0d) (w 0x8400b81cf04aa 0x104017801d04b6 0x1cea002c0030002 0xbc04d80d106ee)) (q (w 0x73c0048d06801f 0xc002800f003a 0x1601780010082 0xc002800d0059) (w 0xe0008041005e 0x4ac01d853b0261 0x3cda002c02f1cce 0x7402485850052))) (q (q (w 0x3d1c2ee40098006 0x149408382650d52 0x8840e5803d01ae 0x40018041005e) (w 0x8740bd8640801b 0x44eb802f012a 0x3c6dc8004801f 0x40018041001a)) (q (w 0x242c38018800b 0xc005825b000a 0x5d2002c01d1a0e 0x39640ef8db9146e) (w 0x12434989330e66 0x9a41148585003a 0xc01780050e9e 0x4020825b13ae)))) (q (q (q (w 0xc00e85871a0a 0x9e2002c01d1a0e 0x84407881850a7a 0x3dc14b4009805e) (w 0x5cc20c8d390012 0xc0008041005e 0xe00e80051a0e 0x99c32040058072)) (q (w 0x5cc02183b90e9e 0xbc000801d03fe 0x14c68380030af6 0x74002802f0006) (w 0x344c28880548013 0xbc000801d13ca 0x9c00280030af6 0x1a4c08d40058012))) (q (q (w 0x27d406f83b9001e 0x3cf400e8005011e 0x27400e8021039e 0x4001857b005e) (w 0x72400880b28013 0x11429185ad0ba6 0xbc400380050366 0xb3a005c0030002)) (q (w 0xfec10e813304ae 0x14c00585dd077e 0x27400e8021039e 0x1c00281b30a46) (w 0x1d3c05f817b05e2 0x4001857b0012 0x17fc79e802f04b6 0x6400e8d070006)))))) (q (w 0x89a000c0030b02 0x140478001004e 0x3a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h59 h92 h95 h111 h115 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2088313 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,Z826,Z1854,Z2761⟩,⟨⟨(R u7 Z315 7),Z4011,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1108 82),Z2055,Z3016⟩,⟨⟨Z548,Z4080,Z548,Z548⟩,(R u18 Z1290 18),Z2233,Z3464⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,Z1538,(R u127 (R u111 Z2418 111) 127),Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),Z1903,Z2802⟩,⟨⟨(R Z403 u71 71),Z4029,(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2093,(R u59 Z3080 59)⟩,⟨⟨Z595,Z4099,Z595,Z595⟩,Z1381,Z2267,Z3559⟩,⟨⟨Z722,Z4164,Z722,Z722⟩,(R (R Z1631 u31 31) u64 64),(R u111 Z2463 111),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3970,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z997 82),(R u98 Z1944 98),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z446 65),Z4047,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R u98 Z2145 98),Z3222⟩,⟨⟨Z626,Z4115,Z626,Z626⟩,(R (R Z1470 u31 31) u61 61),(R Z2327 u125 125),Z3632⟩,⟨Z784,(R u98 Z1731 98),(R u98 (R u82 Z2587 82) 98),Z3896⟩⟩,⟨⟨⟨Z275,Z3992,Z275,Z275⟩,Z1063,Z2025,Z2966⟩,⟨⟨(R Z510 u66 66),Z4064,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1245,(R Z2192 u47 47),Z3339⟩,⟨⟨Z654,Z4131,Z654,Z654⟩,Z1504,Z2365,Z3690⟩,⟨Z806,(R Z1793 u115 115),Z2700,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),Z1874,Z2781⟩,⟨⟨Z353,Z4015,Z353,Z353⟩,(R u82 Z1115 82),Z2059,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,(R u18 Z1303 18),Z2252,Z3489⟩,⟨⟨Z704,Z4152,Z704,Z704⟩,Z1542,(R u127 (R u111 Z2425 111) 127),Z3806⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3957,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z914 82),(R u34 Z1911 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4033,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1187,Z2109,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z606,Z4103,Z606,Z606⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2275,Z3591⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2474,Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3974,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),Z1955,(R u59 Z2928 59)⟩,⟨⟨(R u65 Z452 65),Z4051,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1217,(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,Z1479,Z2332,Z3639⟩,⟨Z788,(R u98 Z1737 98),Z2647,Z3900⟩⟩,⟨⟨⟨Z282,Z3996,Z282,Z282⟩,Z1070,Z2031,Z2992⟩,⟨⟨Z518,Z4068,Z518,Z518⟩,Z1264,(R u111 Z2203 111),Z3405⟩,⟨⟨Z664,(R Z4135 u115 115),Z664,Z664⟩,Z1513,Z2370,Z3733⟩,⟨Z813,(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3942,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z866 65) 82),Z1886,Z2788⟩,⟨⟨Z394,Z4019,Z394,Z394⟩,Z1126,Z2063,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z565,(R Z4091 u115 115),Z565,Z565⟩,(R u82 Z1323 82),Z2256,Z3496⟩,⟨⟨Z711,(R Z4156 u115 115),Z711,Z711⟩,Z1548,Z2435,Z3813⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,Z949,(R u34 Z1922 34),Z2897⟩,⟨⟨(R u1 Z423 1),Z4038,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1196,Z2116,Z3177⟩,⟨⟨(R Z615 u92 92),Z4107,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1404,(R (R Z2300 u47 47) u61 61),Z3604⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 (R u1 Z1668 1) 34),(R Z2537 u115 115),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1038,(R (R Z2007 u71 71) u119 119),Z2948⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,Z1224,(R u98 Z2161 98),Z3318⟩,⟨⟨Z643,Z4123,Z643,Z643⟩,(R (R Z1495 u95 95) u125 125),Z2339,Z3653⟩,⟨Z792,(R u98 (R Z1745 u66 66) 98),Z2671,Z3905⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4000,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),Z2043,Z2998⟩,⟨⟨Z530,Z4072,Z530,Z530⟩,Z1273,(R u111 Z2214 111),Z3445⟩,⟨⟨Z668,Z4139,Z668,Z668⟩,Z1528,Z2376,Z3741⟩,⟨Z817,(R u98 Z1836 98),Z2736,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3948,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 (R Z900 u2 2) 18),Z1898,Z2795⟩,⟨⟨Z399,Z4024,Z399,Z399⟩,Z1156,Z2076,(R u59 Z3042 59)⟩,⟨⟨Z581,Z4095,Z581,Z581⟩,(R Z1337 u92 92),Z2261,Z3540⟩,⟨⟨Z718,Z4160,Z718,Z718⟩,Z1552,(R (R Z2459 u47 47) u64 64),Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3965,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z966 u115 115),(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u34 Z2126 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z621,Z4111,Z621,Z621⟩,Z1418,(R u111 Z2306 111),Z3617⟩,⟨Z780,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34),Z3878⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,Z1053,Z2017,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,Z1228,(R u59 Z2173 59),Z3327⟩,⟨⟨Z650,(R Z4127 u115 115),Z650,Z650⟩,Z1500,Z2344,Z3682⟩,⟨Z796,Z1765,Z2693,Z3909⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4007,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1094 18),Z2051,Z3007⟩,⟨⟨Z542,Z4076,Z542,Z542⟩,Z1282,Z2228,Z3458⟩,⟨⟨Z692,Z4144,Z692,Z692⟩,Z1533,Z2381,Z3761⟩,⟨Z821,(R u98 Z1840 98),(R (R Z2752 u119 119) u125 125),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3933,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z827,Z1855,Z2762⟩,⟨⟨(R u7 Z317 7),Z4012,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1109 82),Z2056,Z3017⟩,⟨⟨Z550,Z4081,Z550,Z550⟩,(R u18 Z1297 18),Z2236,Z3465⟩,⟨⟨Z701,Z4149,Z701,Z701⟩,Z1539,(R u127 (R u111 Z2420 111) 127),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z909 82),Z1904,Z2804⟩,⟨⟨(R Z404 u71 71),Z4030,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2096,(R u59 Z3081 59)⟩,⟨⟨Z596,Z4100,Z596,Z596⟩,(R (R Z1388 u92 92) u95 95),Z2268,Z3561⟩,⟨⟨Z723,Z4165,Z723,Z723⟩,Z1646,(R u111 Z2466 111),Z3842⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3971,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z999 82),(R u98 Z1948 98),(R u59 Z2915 59)⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u98 Z2148 98),Z3223⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,(R (R Z1471 u31 31) u61 61),Z2329,Z3633⟩,⟨Z785,(R u98 Z1732 98),(R u59 Z2596 59),Z3897⟩⟩,⟨⟨⟨Z276,Z3993,Z276,Z276⟩,Z1064,Z2026,Z2977⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,Z1248,(R u111 Z2197 111),Z3341⟩,⟨⟨Z656,Z4132,Z656,Z656⟩,Z1507,Z2367,Z3697⟩,⟨Z808,(R Z1795 u115 115),Z2710,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R u65 Z859 65) 82),Z1875,Z2782⟩,⟨⟨Z369,Z4016,Z369,Z369⟩,(R u82 Z1119 82),Z2060,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z558,Z4085,Z558,Z558⟩,(R u18 Z1306 18),Z2253,Z3491⟩,⟨⟨Z706,(R Z4153 u115 115),Z706,Z706⟩,Z1545,(R u127 (R u111 Z2427 111) 127),Z3808⟩⟩,⟨⟨⟨Z172,Z3958,Z172,Z172⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4034,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1190,Z2112,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z612 u92 92),Z4104,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1393 u95 95) u123 123),Z2276,Z3594⟩,⟨(R u111 Z754 111),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2479,Z3855⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3975 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1012 82),Z1958,Z2932⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,Z1218,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,Z1481,Z2333,Z3641⟩,⟨Z789,(R u98 Z1739 98),Z2652,Z3901⟩⟩,⟨⟨⟨Z287,Z3997,Z287,Z287⟩,Z1072,Z2034,Z2994⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,Z1265,(R u111 Z2207 111),Z3412⟩,⟨⟨Z665,Z4136,Z665,Z665⟩,Z1516,Z2371,Z3735⟩,⟨Z814,Z1824,(R (R Z2726 u55 55) u61 61),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3944,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z886 18),Z1887,Z2789⟩,⟨⟨Z396,Z4021,Z396,Z396⟩,Z1129,Z2064,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z569,(R Z4092 u115 115),Z569,Z569⟩,(R u82 Z1331 82),Z2257,Z3521⟩,⟨⟨Z713,(R Z4157 u115 115),Z713,Z713⟩,Z1549,Z2446,Z3816⟩⟩,⟨⟨⟨Z185,Z3962,Z185,Z185⟩,Z951,(R u34 Z1924 34),Z2898⟩,⟨⟨(R u1 Z424 1),Z4039,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1197,Z2117,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z616 u92 92),(R Z4108 u115 115),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1406,(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z777,(R u98 (R u65 Z1689 65) 98),(R Z2538 u115 115),Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3979,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1046,Z2011,Z2958⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,Z1225,(R u98 Z2163 98),Z3321⟩,⟨⟨Z645,Z4124,Z645,Z645⟩,(R (R Z1496 u95 95) u125 125),Z2341,Z3661⟩,⟨Z793,Z1746,Z2690,Z3906⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4004,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),Z2044,Z3001⟩,⟨⟨Z531,(R Z4073 u115 115),Z531,Z531⟩,Z1274,(R Z2220 u123 123),Z3451⟩,⟨⟨Z670,Z4140,Z670,Z670⟩,Z1529,Z2377,Z3756⟩,⟨Z818,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),Z1899,Z2799⟩,⟨⟨(R Z400 u71 71),Z4025,(R Z400 u71 71),(R Z400 u71 71)⟩,(R (R Z1176 u71 71) u95 95),Z2077,Z3071⟩,⟨⟨Z587,Z4096,Z587,Z587⟩,Z1341,Z2262,Z3543⟩,⟨⟨Z719,Z4161,Z719,Z719⟩,Z1606,(R (R Z2460 u47 47) u64 64),Z3829⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3966,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z967 u115 115),(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4044 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1210,(R u34 Z2131 34),(R Z3202 u61 61)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,Z1447,(R u111 Z2313 111),Z3618⟩,⟨Z781,(R u34 Z1723 34),(R u98 (R u82 Z2577 82) 98),Z3879⟩⟩,⟨⟨⟨Z249,Z3985,Z249,Z249⟩,Z1057,Z2019,(R Z2962 u123 123)⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,Z1230,(R u59 Z2180 59),Z3328⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,Z1501,Z2345,Z3684⟩,⟨Z797,Z1770,(R Z2695 u115 115),Z3910⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4008,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1095 18),Z2052,Z3010⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,Z1285,Z2229,Z3460⟩,⟨⟨Z693,Z4145,Z693,Z693⟩,Z1534,(R u127 (R u111 Z2411 111) 127),Z3762⟩,⟨Z822,(R u98 Z1841 98),Z2753,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3934 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z828,Z1866,Z2776⟩,⟨⟨(R u7 Z318 7),Z4013,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1113 82),Z2057,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z554,Z4082,Z554,Z554⟩,(R u18 Z1299 18),Z2241,Z3467⟩,⟨⟨Z702,Z4150,Z702,Z702⟩,Z1540,(R u127 (R u111 Z2422 111) 127),Z3801⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3955 u115 115),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z910 82),Z1905,Z2805⟩,⟨⟨Z405,Z4031,Z405,Z405⟩,Z1182,Z2102,Z3111⟩,⟨⟨Z598,Z4101,Z598,Z598⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2269,Z3582⟩,⟨⟨Z724,Z4166,Z724,Z724⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u111 Z2468 111),Z3848⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3972,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1000 82),(R u98 Z1949 98),Z2922⟩,⟨⟨(R u65 Z449 65),Z4049,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z630,Z4117,Z630,Z630⟩,(R (R Z1473 u31 31) u61 61),Z2330,Z3635⟩,⟨Z786,(R u98 Z1735 98),(R u59 Z2602 59),Z3898⟩⟩,⟨⟨⟨Z277,Z3994,Z277,Z277⟩,Z1065,Z2028,Z2978⟩,⟨⟨Z513,Z4066,Z513,Z513⟩,Z1259,Z2200,Z3357⟩,⟨⟨Z658,Z4133,Z658,Z658⟩,Z1509,Z2368,Z3703⟩,⟨Z809,(R Z1796 u115 115),(R (R Z2721 u55 55) u61 61),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z862 65) 82),Z1877,Z2783⟩,⟨⟨Z391,Z4017,Z391,Z391⟩,(R u82 Z1120 82),Z2061,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z560,Z4086,Z560,Z560⟩,(R u82 Z1319 82),Z2254,Z3493⟩,⟨⟨Z707,(R Z4154 u115 115),Z707,Z707⟩,Z1546,(R u127 (R u111 Z2428 111) 127),Z3809⟩⟩,⟨⟨⟨Z173,Z3959,Z173,Z173⟩,Z917,(R u34 Z1917 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4035,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1191,Z2114,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z613,Z4105,Z613,Z613⟩,Z1400,(R (R Z2297 u47 47) u61 61),Z3595⟩,⟨(R u111 Z757 111),(R u34 (R u1 Z1663 1) 34),(R Z2487 u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3976,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1021 u92 92),(R (R Z1979 u47 47) u55 55),Z2946⟩,⟨⟨Z460,Z4053,Z460,Z460⟩,Z1222,(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨⟨Z634,Z4121,Z634,Z634⟩,Z1490,Z2335,Z3642⟩,⟨Z790,(R u98 Z1740 98),Z2653,Z3902⟩⟩,⟨⟨⟨Z288,Z3998,Z288,Z288⟩,Z1074,Z2040,Z2995⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,Z1268,(R u111 Z2209 111),Z3417⟩,⟨⟨Z666,Z4137,Z666,Z666⟩,Z1525,Z2374,Z3738⟩,⟨Z815,(R u98 Z1826 98),Z2732,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3945,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z890 18),Z1888,Z2793⟩,⟨⟨Z397,Z4022,Z397,Z397⟩,(R u7 Z1132 7),Z2065,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,(R u82 Z1332 82),Z2258,Z3536⟩,⟨⟨Z715,Z4158,Z715,Z715⟩,Z1550,(R (R Z2456 u47 47) u64 64),Z3823⟩⟩,⟨⟨⟨Z186,Z3963,Z186,Z186⟩,Z960,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1199,(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z617 u92 92),Z4109,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1411,(R u111 Z2303 111),Z3614⟩,⟨Z778,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34),Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3980,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1051,Z2013,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z483 u2 2),Z4058,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1226,Z2166,Z3323⟩,⟨⟨Z646,Z4125,Z646,Z646⟩,(R (R Z1497 u95 95) u125 125),Z2342,Z3670⟩,⟨Z794,Z1751,Z2691,Z3907⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4005 u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1088 18),Z2045,Z3003⟩,⟨⟨Z539,Z4074,Z539,Z539⟩,Z1277,Z2223,Z3452⟩,⟨⟨Z671,(R Z4141 u115 115),Z671,Z671⟩,Z1530,Z2378,Z3758⟩,⟨Z819,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),Z1900,Z2800⟩,⟨⟨(R Z401 u71 71),Z4027,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R Z1177 u95 95) u119 119),Z2083,(R u59 Z3074 59)⟩,⟨⟨Z588,Z4097,Z588,Z588⟩,(R u59 Z1345 59),Z2265,Z3553⟩,⟨⟨Z720,Z4162,Z720,Z720⟩,(R (R Z1629 u31 31) u64 64),(R Z2461 u64 64),Z3830⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3968,(R Z193 u66 66),(R Z193 u66 66)⟩,Z970,(R u98 Z1942 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1211,(R u34 Z2132 34),Z3220⟩,⟨⟨Z624,Z4113,Z624,Z624⟩,Z1455,(R u111 Z2315 111),Z3619⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3881⟩⟩,⟨⟨⟨Z261,Z3986,Z261,Z261⟩,Z1058,Z2020,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z506 u66 66),Z4062,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1231,(R u59 Z2186 59),Z3335⟩,⟨⟨Z652,Z4129,Z652,Z652⟩,Z1502,Z2361,Z3686⟩,⟨Z804,Z1779,(R Z2696 u115 115),Z3911⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4009,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1103 82),Z2053,Z3013⟩,⟨⟨Z544,Z4078,Z544,Z544⟩,Z1286,Z2230,Z3462⟩,⟨⟨Z694,Z4146,Z694,Z694⟩,Z1535,(R u127 (R u111 Z2414 111) 127),Z3763⟩,⟨Z823,Z1850,Z2755,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),Z1867,Z2778⟩,⟨⟨(R u7 Z320 7),Z4014,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1114 82),Z2058,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,(R u18 Z1302 18),Z2242,Z3488⟩,⟨⟨Z703,Z4151,Z703,Z703⟩,Z1541,(R u127 (R u111 Z2424 111) 127),Z3803⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u82 Z912 82),(R u34 Z1910 34),Z2859⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1184,Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z604,Z4102,Z604,Z604⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2271,Z3589⟩,⟨⟨(R u7 Z726 7),Z4167,(R u7 Z726 7),(R u7 Z726 7)⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u111 Z2470 111),Z3849⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3973,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R u59 Z2926 59)⟩,⟨⟨(R u65 Z450 65),Z4050,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z631,(R Z4118 u115 115),Z631,Z631⟩,Z1478,Z2331,Z3637⟩,⟨Z787,(R u98 Z1736 98),(R u59 Z2608 59),Z3899⟩⟩,⟨⟨⟨Z281,Z3995,Z281,Z281⟩,Z1069,Z2029,Z2989⟩,⟨⟨Z517,Z4067,Z517,Z517⟩,Z1262,(R u111 Z2201 111),Z3375⟩,⟨⟨Z663,Z4134,Z663,Z663⟩,Z1510,Z2369,Z3719⟩,⟨Z811,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3940,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z864 65) 82),Z1881,Z2787⟩,⟨⟨Z392,Z4018,Z392,Z392⟩,(R u82 Z1121 82),Z2062,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z564,Z4090,Z564,Z564⟩,(R u82 Z1322 82),Z2255,Z3495⟩,⟨⟨Z710,(R Z4155 u115 115),Z710,Z710⟩,Z1547,(R u111 Z2430 111),Z3810⟩⟩,⟨⟨⟨Z176,Z3960,Z176,Z176⟩,Z948,(R u34 Z1918 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4037,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1192,Z2115,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4106,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1401,(R (R Z2299 u47 47) u61 61),Z3596⟩,⟨(R u111 Z763 111),(R u34 (R u1 Z1666 1) 34),Z2488,Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3977,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,(R u111 Z1986 111),Z2947⟩,⟨⟨Z462,Z4054,Z462,Z462⟩,Z1223,(R u98 Z2160 98),Z3317⟩,⟨⟨Z639,Z4122,Z639,Z639⟩,(R Z1494 u95 95),Z2337,Z3652⟩,⟨Z791,(R u98 Z1742 98),Z2654,Z3903⟩⟩,⟨⟨⟨Z293,Z3999,Z293,Z293⟩,Z1076,Z2041,Z2997⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1271,Z2211,Z3439⟩,⟨⟨Z667,Z4138,Z667,Z667⟩,Z1527,Z2375,Z3739⟩,⟨Z816,(R u98 Z1828 98),Z2733,Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3946,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z894 18),Z1894,Z2794⟩,⟨⟨Z398,Z4023,Z398,Z398⟩,(R (R Z1151 u31 31) u55 55),Z2070,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,(R u82 Z1334 82),Z2259,Z3538⟩,⟨⟨Z717,Z4159,Z717,Z717⟩,Z1551,(R (R Z2458 u47 47) u64 64),Z3826⟩⟩,⟨⟨⟨Z187,Z3964,Z187,Z187⟩,(R Z965 u115 115),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z429,Z4041,Z429,Z429⟩,Z1200,(R u34 Z2125 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,Z1413,(R u111 Z2304 111),Z3615⟩,⟨Z779,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3982,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1052,Z2016,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z486,(R Z4059 u115 115),Z486,Z486⟩,Z1227,Z2170,Z3325⟩,⟨⟨Z647,Z4126,Z647,Z647⟩,(R (R Z1499 u95 95) u125 125),Z2343,Z3680⟩,⟨Z795,Z1752,Z2692,Z3908⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4006 u115 115),(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1089 18),Z2047,Z3004⟩,⟨⟨Z541,Z4075,Z541,Z541⟩,Z1280,Z2224,Z3456⟩,⟨⟨Z681,(R Z4142 u115 115),Z681,Z681⟩,Z1532,Z2379,Z3759⟩,⟨Z820,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),Z1901,Z2801⟩,⟨⟨(R Z402 u71 71),(R Z4028 u115 115),(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2088,(R u59 Z3075 59)⟩,⟨⟨Z592,Z4098,Z592,Z592⟩,(R u59 Z1351 59),Z2266,Z3555⟩,⟨⟨Z721,Z4163,Z721,Z721⟩,(R (R Z1630 u31 31) u64 64),(R u111 Z2462 111),Z3831⟩⟩,⟨⟨⟨Z194,Z3969,Z194,Z194⟩,(R u18 Z981 18),(R u98 Z1943 98),Z2912⟩,⟨⟨(R u65 Z443 65),Z4046,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1212,(R u34 Z2137 34),Z3221⟩,⟨⟨Z625,Z4114,Z625,Z625⟩,(R (R Z1469 u31 31) u61 61),(R u111 Z2317 111),Z3620⟩,⟨Z783,(R u98 Z1730 98),(R u98 (R u82 Z2586 82) 98),Z3895⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3988,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1059,Z2021,Z2965⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1235,(R u59 Z2190 59),Z3337⟩,⟨⟨Z653,Z4130,Z653,Z653⟩,Z1503,Z2363,Z3688⟩,⟨Z805,Z1781,(R Z2697 u115 115),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4010,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1107 82),Z2054,Z3015⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,Z1288,Z2232,Z3463⟩,⟨⟨Z695,Z4147,Z695,Z695⟩,Z1536,(R u127 (R u111 Z2416 111) 127),Z3764⟩,⟨Z825,Z1852,Z2756,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
