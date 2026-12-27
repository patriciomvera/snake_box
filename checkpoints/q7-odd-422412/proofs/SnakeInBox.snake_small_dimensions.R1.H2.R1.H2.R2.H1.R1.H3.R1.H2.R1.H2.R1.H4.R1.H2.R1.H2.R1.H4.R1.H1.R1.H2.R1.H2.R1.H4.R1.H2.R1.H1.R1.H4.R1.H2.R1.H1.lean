import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483076154) (lf 90119) (lf 90119)) (lf 7315234859) (lf 1089990970954113170) (lf 3187075)) (node (node (lf 113811198697611) (lf 136355146301546) (lf 113811198697611) (lf 113811198697611)) (lf 11437260579666835849238) (lf 51133398229021) (lf 3211591)) (node (lf 119307817394327) (lf 21475885112) (lf 1630362445917470762) (lf 3408249)) (node (lf 1876141) (lf 6241755211) (lf 66528306159701) (lf 126454307012636))) (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 97318524510375) (lf 12617969311018801217558) (lf 3490073)) (node (lf 3422740499) (lf 8120639541) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 12550627467) (lf 56630151028807) (lf 68726792478765) (lf 3441023)) (node (lf 100616656707719) (lf 114912858300559) (lf 9150688575524852891828) (lf 14362632278))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 66526426882073) (lf 3506479)) (node (lf 46731190542357) (lf 32439015923739) (lf 57731273482279) (lf 3408231)) (node (lf 10805797015) (lf 7047159881) (lf 8855504637150434525356) (lf 133050571571216)) (node (lf 12416524455) (lf 14027448525) (lf 70926621024345) (lf 16912769148))) (node (node (node (lf 24740957888523) (lf 15705350250) (lf 24740957888523) (lf 24740957888523)) (lf 7852171315) (lf 52232909905995) (lf 3506491)) (node (lf 12282175639) (lf 139100906021037) (lf 66527500755017) (lf 3375473)) (node (lf 352291) (lf 99739700883462732043010058) (lf 64329148555315) (lf 128653061865496)) (node (lf 58827026554891) (lf 63228026216531) (lf 139104664527037) (lf 12214362166)))) (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 14564368595) (lf 3293443)) (node (node (lf 13892968591) (lf 138554572243056) (lf 13892968591) (lf 13892968591)) (lf 12416639155) (lf 6376087639) (lf 3440973)) (node (lf 1269787) (lf 811075) (lf 130307900334251) (lf 3506553)) (node (lf 30239724216359) (lf 100344827939109294114947084) (lf 68727597867061) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 13825253454) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 14564384979) (lf 3391773)) (node (lf 10403094675) (lf 8120639513) (lf 1089999767986790562) (lf 3359067)) (node (lf 8043618171440365453450) (lf 98530627489893313900199942) (lf 62129722466349) (lf 83572547584016)) (node (lf 6715398561535624495238) (lf 936862535504150670) (lf 2039991) (lf 1335397))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 14564384969) (lf 3277107)) (node (lf 954862087250813074) (lf 11584834533905444192282) (lf 1612345848116068390) (lf 3211625)) (node (lf 10738679958) (lf 15638012103) (lf 13577380161132188991568) (lf 10200834072)) (node (lf 15637815465) (lf 16174948559) (lf 13872528070710125068344) (lf 113261375242286))) (node (node (node (lf 918828891648401546) (lf 16242221170) (lf 918828891648401546) (lf 918828891648401546)) (lf 12148170901) (lf 12765570287955625000986) (lf 3408193)) (node (lf 12282159239) (lf 1135011022429847708) (lf 108807456308923179341512744) (lf 3482023)) (node (lf 1400995) (lf 113813212455051) (lf 1666395641519685682) (lf 138548666662936)) (node (lf 102816082665643) (lf 102157552558725185994768402) (lf 16980476092) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 13825065027) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 1098997070630109332) (lf 3449251)) (node (lf 1225023080250851336) (lf 100617327796375) (lf 1769680) (lf 3457359)) (node (lf 50031738724379) (lf 1745097) (lf 129758144512170) (lf 3375485)) (node (lf 56628540203047) (lf 14027432077) (lf 139104664576213) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218677297294) (lf 14564384919) (lf 3309861)) (node (lf 14161207443) (lf 101717107875993) (lf 893029) (lf 3490139)) (node (lf 1279038238836817932) (lf 118211393151111) (lf 139104396091627) (lf 102264245534736)) (node (lf 8486322024707295297670) (lf 1712209) (lf 1892567) (lf 15704342563))) (node (node (node (lf 11476770955) (lf 128657491050586) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 14564368537) (lf 3424567)) (node (lf 30238247673875) (lf 102816351084699) (lf 15504007367) (lf 3391851)) (node (lf 10805813401) (lf 14027399305) (lf 132507057856721) (lf 102264782405656)) (node (lf 1400875) (lf 16174948553) (lf 16712016089) (lf 15369355310))) (node (node (node (lf 43431850270727) (lf 16913309820) (lf 43431850270727) (lf 43431850270727)) (lf 16443187381) (lf 14698561738) (lf 3522881)) (node (lf 1253401) (lf 516143) (lf 136905372803273) (lf 3424627)) (node (lf 10773348927599370633250) (lf 129206509461643) (lf 16443662515) (lf 100066027552796)) (node (lf 102816082649227) (lf 133605361361107) (lf 210015311609918) (lf 131953610063926)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 25841409253391) (lf 52232775720983) (lf 3383707)) (node (lf 7674566190327676371080) (lf 1515577) (lf 1859683) (lf 3277139)) (node (lf 12550643867) (lf 1876181) (lf 68727060930667) (lf 3539325)) (node (lf 88859811084653856798556166) (lf 12322848423588720623630) (lf 139104933028021) (lf 1335363))) (node (node (node (lf 900803498022609030) (lf 119861129461846) (lf 900803498022609030) (lf 900803498022609030)) (lf 797232803100295312) (lf 1777753) (lf 3522857)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 1941733) (lf 3162467)) (node (lf 103914654638235) (lf 1035941177416278150) (lf 139104127639725) (lf 15369109520)) (node (lf 7046897705) (lf 44535523123217) (lf 2039929) (lf 16241680498))) (node (node (node (lf 11476885643) (lf 138553095848026) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 9150562459341049888920) (lf 3359035)) (node (lf 47832446984211) (lf 103366643761306) (lf 1908841) (lf 3539307)) (node (lf 10805813401) (lf 58829174317131) (lf 132506990739632) (lf 119856968712216)) (node (lf 32438613270539) (lf 1728595) (lf 2072701) (lf 133052584837166))) (node (node (node (lf 11745239183) (lf 136354877866086) (lf 11745239183) (lf 11745239183)) (lf 1499191) (lf 120410617757850) (lf 3227973)) (node (lf 48932092846089) (lf 175930450886712) (lf 9150666052578913616040) (lf 3178869)) (node (lf 1417385) (lf 1053962173263995018) (lf 16309182643) (lf 117658213859356)) (node (lf 6862972516324592599178) (lf 133605361344659) (lf 8658034801) (lf 12482797626))))) (node (node (node (node (node (lf 548871) (lf 15369453626) (lf 548871) (lf 548871)) (lf 7315234829) (lf 1744981) (lf 3195139)) (node (node (lf 11745222791) (lf 138554169589866) (lf 11745222791) (lf 11745222791)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3342663)) (node (lf 7969714099905612644488) (lf 581699) (lf 1630362445917274154) (lf 3424633)) (node (lf 1876149) (lf 6241787981) (lf 66528306159669) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 97318524510351) (lf 12617996333166656798742) (lf 3522841)) (node (lf 3422773267) (lf 66524279119897) (lf 133606435250403) (lf 3473751)) (node (lf 14698111115) (lf 56630687948871) (lf 59930564993069) (lf 3473791)) (node (lf 100617059360903) (lf 114912858267791) (lf 2040051) (lf 14630469667))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 66526426865689) (lf 3522863)) (node (lf 117108257235091) (lf 1414164371814629418) (lf 57731273252903) (lf 3424615)) (node (lf 10805797007) (lf 7047028745) (lf 9298226494919463764140) (lf 136349106503696)) (node (lf 15637749927) (lf 132505178595533) (lf 66527500640313) (lf 100067235512366))) (node (node (node (lf 24740957921293) (lf 16107044965) (lf 24740957921293) (lf 24740957921293)) (lf 11363716797751741530132) (lf 52232909905947) (lf 3522875)) (node (lf 14429659287) (lf 139100906021021) (lf 66527500754985) (lf 3408241)) (node (lf 417827) (lf 99740291233316286277107722) (lf 64329148424243) (lf 131951596797976)) (node (lf 58827831861259) (lf 50033618214931) (lf 16980541676) (lf 113261912113206)))) (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 16443416787) (lf 3326211)) (node (node (lf 7600842263877932630150) (lf 136355683172466) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101717107859607) (lf 6376087631) (lf 3359055)) (node (lf 50029725442067) (lf 630857) (lf 130307900137643) (lf 3539321)) (node (lf 56628003282983) (lf 14027432139) (lf 112434676557187076642734132) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 15369617486) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 119311441748119) (lf 3522845)) (node (lf 12013707411) (lf 66524279021593) (lf 1876069) (lf 3391835)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 68726792233005) (lf 85771570872336)) (node (lf 8486322024707362447522) (lf 114363102478478) (lf 1990887) (lf 1876131))) (node (node (node (lf 5033517067) (lf 14630559834) (lf 5033517067) (lf 5033517067)) (lf 63225878437907) (lf 16711885015) (lf 3391797)) (node (lf 954862087519248530) (lf 103916399648939) (lf 1612345298024710182) (lf 3309929)) (node (lf 10738679950) (lf 13490512009) (lf 1657395039200706664) (lf 10939990040)) (node (lf 12416524425) (lf 14027448465) (lf 13872528070709319761976) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 16443154611) (lf 12765570287955624935450) (lf 3440961)) (node (lf 14429642887) (lf 1135011022027194524) (lf 108807751488355205353373736) (lf 3539313)) (node (lf 1466531) (lf 129207314784459) (lf 1666395090623021106) (lf 10469269532)) (node (lf 129204361732267) (lf 120410953392339) (lf 1056863) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 1761367) (lf 3482023)) (node (lf 1225023080250834952) (lf 12282388631) (lf 1769632) (lf 3490127)) (node (lf 10404224881745549475850) (lf 1876169) (lf 129758144315562) (lf 3391869)) (node (lf 56628003266567) (lf 1062963875027697804) (lf 139104664576181) (lf 12215148598))) (node (node (node (lf 13745036271623) (lf 133054732320846) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849709) (lf 14430134423) (lf 3326245)) (node (lf 12013756563) (lf 136901614297257) (lf 958565) (lf 3539291)) (node (lf 1279072873654468628) (lf 127007486173319) (lf 132507057873101) (lf 113259361976336)) (node (lf 1384489) (lf 62127843434573) (lf 1892535) (lf 15704809578))) (node (node (node (lf 10403045515) (lf 131956025983066) (lf 10403045515) (lf 10403045515)) (lf 133603213615283) (lf 16711885001) (lf 3473719)) (node (lf 47830433718291) (lf 846779546229620890) (lf 15504007335) (lf 3441003)) (node (lf 1319069) (lf 15638143177) (lf 132507057660081) (lf 10201096216)) (node (lf 32438747504683) (lf 14027399313) (lf 16711884985) (lf 126455514972206))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 12685058197) (lf 120410617757850) (lf 3547567)) (node (lf 13745439023113) (lf 4228341815) (lf 136905372803241) (lf 3473779)) (node (lf 1384611) (lf 129207314768011) (lf 134706483716307) (lf 102265050841116)) (node (lf 129205167055019) (lf 120410819158163) (lf 8658067577) (lf 133053121708086)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 1360121175480811558) (lf 52232641470487) (lf 3457297)) (node (lf 7674638256168252850316) (lf 3825655833) (lf 63229100089443) (lf 3342675)) (node (lf 14698127515) (lf 125358554317000) (lf 62129722712141) (lf 3359103)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 136905641074869) (lf 13825064995))) (node (node (node (lf 900812294115631238) (lf 14362124374) (lf 900812294115631238) (lf 900812294115631238)) (lf 1080961228892078224) (lf 66526426882133) (lf 3309867)) (node (lf 1220629) (lf 1116994424628740248) (lf 2007269) (lf 3309923)) (node (lf 720662262378037388) (lf 1035945575462789254) (lf 139104396091597) (lf 126453501706256)) (node (lf 7046766601) (lf 62127843434513) (lf 70926621122649) (lf 16643981347))) (node (node (node (lf 13624369291) (lf 15435874405) (lf 13624369291) (lf 13624369291)) (lf 6863008549520194945170) (lf 1794139) (lf 3391803)) (node (lf 47832446984199) (lf 102816283967642) (lf 66528037642343) (lf 3178861)) (node (lf 10805780625) (lf 58829979639883) (lf 132506990543024) (lf 10201374744)) (node (lf 58827831877675) (lf 50033618231379) (lf 1711438235534524524) (lf 136351119769646))) (node (node (node (lf 13892722831) (lf 138553901154406) (lf 13892722831) (lf 13892722831)) (lf 34638307581975) (lf 68725718605909) (lf 3260741)) (node (lf 10330573028832560988180) (lf 175930450886712) (lf 1925227) (lf 3309941)) (node (lf 1482921) (lf 1053962173398212746) (lf 1099011914909499570) (lf 119857237147676)) (node (lf 8633913991695816810658) (lf 1089990970954121427) (lf 1056889) (lf 113262180548666))))) (node (node (node (node (node (lf 548883) (lf 126456320278586) (lf 548883) (lf 548883)) (lf 1351139264859291660) (lf 6241820755) (lf 3227907)) (node (node (lf 13892706439) (lf 133057014022256) (lf 13892706439) (lf 13892706439)) (lf 101717107957927) (lf 68725718556701) (lf 3244363)) (node (lf 7969822190145161576596) (lf 614467) (lf 1630361895557480490) (lf 3449251)) (node (lf 1026919682631073954) (lf 7315529805) (lf 68727329415221) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 117661569302606) (lf 10134610055) (lf 10134610055)) (lf 97318524477583) (lf 12617996332616565440534) (lf 3244315)) (node (lf 5570453523) (lf 3825541145) (lf 1053968771944571042) (lf 3490135)) (node (lf 14698373275) (lf 47834057990151) (lf 68727060930637) (lf 3506559)) (node (lf 127005875364007) (lf 113813078204559) (lf 2040039) (lf 14631067738))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 66526426767385) (lf 3162419)) (node (lf 810733705035423890) (lf 1414164371814629402) (lf 1612345848116297798) (lf 3457383)) (node (lf 10805764239) (lf 14027399367) (lf 9298240007367613317292) (lf 138548129792016)) (node (lf 12416589993) (lf 14027448521) (lf 13872528070710125199448) (lf 102266258800686))) (node (node (node (lf 42333143965709) (lf 16108003440) (lf 42333143965709) (lf 42333143965709)) (lf 12416622771) (lf 50033349713947) (lf 3350935)) (node (lf 12282159251) (lf 851282596235411612) (lf 66528037642313) (lf 3441009)) (node (lf 811043) (lf 120410416455883) (lf 1666395641519816786) (lf 133051108442136)) (node (lf 90067113590792198824411146) (lf 63227757748243) (lf 139104597409980) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 16443449557) (lf 3350935)) (node (node (lf 44531361898505) (lf 138554706460786) (lf 44531361898505) (lf 44531361898505)) (lf 12416639143) (lf 6376054863) (lf 3408207)) (node (lf 32437539397643) (lf 11953940565911115726914) (lf 129207851638955) (lf 3187075)) (node (lf 56628540153895) (lf 15906480331) (lf 139104933028083) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 96768768688270) (lf 14564384967) (lf 3178789)) (node (lf 10403111059) (lf 101717107974297) (lf 827491) (lf 3440987)) (node (lf 51129237069845) (lf 113812943986823) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 8486285992611741450374) (lf 114363102445710) (lf 1990871) (lf 15435874339))) (node (node (node (lf 9597722763) (lf 15369715802) (lf 9597722763) (lf 9597722763)) (lf 92484965266054652776169490) (lf 14564384921) (lf 3359031)) (node (lf 954862087519273109) (lf 103916399648923) (lf 15638257891) (lf 3342697)) (node (lf 10738647182) (lf 14564335817) (lf 1657395039200706640) (lf 95667712540696)) (node (lf 15637881001) (lf 16174948557) (lf 16712114409) (lf 119858445107246))) (node (node (node (lf 25839664226315) (lf 16644874360) (lf 25839664226315) (lf 25839664226315)) (lf 12685090997) (lf 12765570287405265141786) (lf 3473729)) (node (lf 14429905047) (lf 516155) (lf 136905372803303) (lf 3359091)) (node (lf 1859747) (lf 129207314800843) (lf 16443662563) (lf 10940022812)) (node (lf 102815948431499) (lf 133605092925651) (lf 1056831) (lf 126456051843126)))) (node (node (node (node (lf 89070240874630) (lf 14630469699) (lf 89070240874630) (lf 89070240874630)) (lf 15906349229) (lf 52232775721043) (lf 3514795)) (node (lf 97317584773261) (lf 12282290327) (lf 1704096) (lf 3539279)) (node (lf 10537361555) (lf 1745101) (lf 129207784521898) (lf 3416479)) (node (lf 56628540137479) (lf 1695823) (lf 134706483601589) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 136353267253326) (lf 22541666230281) (lf 22541666230281)) (lf 97318524493969) (lf 14430036119) (lf 3211559)) (node (lf 14161240211) (lf 136901614297241) (lf 1876195) (lf 3318163)) (node (lf 1279072873654468620) (lf 1035945575865450695) (lf 132507057873069) (lf 117657408552976)) (node (lf 3825541159) (lf 44535523155985) (lf 1761463) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 133055537627226) (lf 11476787339) (lf 11476787339)) (lf 102816619585683) (lf 14564270233) (lf 3506487)) (node (lf 30238247673863) (lf 103366643826858) (lf 15503777959) (lf 3457387)) (node (lf 1319065) (lf 1663051) (lf 132506789224625) (lf 113259898847256)) (node (lf 25841543503883) (lf 16174948497) (lf 136905641238745) (lf 128654538260526))) (node (node (node (lf 9731956875) (lf 131956831289446) (lf 9731956875) (lf 9731956875)) (lf 16443220149) (lf 14698561690) (lf 3178821)) (node (lf 48929945346057) (lf 4228309039) (lf 8855486620552901755048) (lf 3506547)) (node (lf 1417379) (lf 981897982156300426) (lf 16309313747) (lf 10469531676)) (node (lf 129204361715851) (lf 133605361377491) (lf 8658067569) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 1360121175480811534) (lf 12617996333166656897094) (lf 3522833)) (node (lf 1204243) (lf 8120639543) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 12550627475) (lf 1630279) (lf 62129722712109) (lf 3383707)) (node (lf 96218610196615) (lf 12322848423038629232654) (lf 139104664330421) (lf 13825761358))) (node (node (node (lf 900812294652502150) (lf 15369683030) (lf 900812294652502150) (lf 900812294652502150)) (lf 1466419) (lf 66526426882121) (lf 3391789)) (node (lf 15944596496403) (lf 1116994424628641944) (lf 1892455) (lf 3342691)) (node (lf 846764701413228692) (lf 1646665) (lf 139104396091565) (lf 128652524994576)) (node (lf 10920940896786378440712) (lf 62127843418129) (lf 66528306077785) (lf 16644333688))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 8929043885775664726162) (lf 52233044189267) (lf 3440955)) (node (lf 10268893331) (lf 139100906021045) (lf 62129454243913) (lf 3309933)) (node (lf 1335331) (lf 50033081278475) (lf 132506722107568) (lf 15369175064)) (node (lf 32438747488267) (lf 63227757764691) (lf 1711438235534524508) (lf 138550143057966))) (node (node (node (lf 11745222795) (lf 131957099724906) (lf 11745222795) (lf 11745222795)) (lf 11437260579666835947558) (lf 51133398294557) (lf 3293509)) (node (lf 10330573028832560988168) (lf 21475885118) (lf 59930565173291) (lf 3252619)) (node (lf 1876137) (lf 1679437) (lf 2007157) (lf 10469810204)) (node (lf 8633859947400709554314) (lf 981902380739747986) (lf 1056881) (lf 117660227125306))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655343566906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 7852499029) (lf 3260675)) (node (node (lf 113811198697607) (lf 136355548954736) (lf 113811198697607) (lf 113811198697607)) (lf 101717107957911) (lf 68725718491165) (lf 3342667)) (node (lf 7969822190145161576584) (lf 680003) (lf 130307900334283) (lf 3473785)) (node (lf 1368103) (lf 7315628109) (lf 68727597867093) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 119860592590926) (lf 11208351879) (lf 11208351879)) (lf 96218744414351) (lf 119311441748167) (lf 3375389)) (node (lf 10134659219) (lf 8120639529) (lf 1089997568963535010) (lf 3539287)) (node (lf 120409073868939) (lf 56630151012359) (lf 68727060930605) (lf 3539327)) (node (lf 127005338427527) (lf 114363102478534) (lf 2040023) (lf 1876003))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 14564384981) (lf 3195187)) (node (lf 954848893111279762) (lf 1414164371814563866) (lf 1612345848116297766) (lf 3506535)) (node (lf 10403111055) (lf 14564270279) (lf 1974385) (lf 85772107743256)) (node (lf 11879653513) (lf 132505178595529) (lf 13872528070710125199416) (lf 11677491246))) (node (node (node (lf 774704907479523466) (lf 16241279077) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685058227) (lf 12765570287955625001034) (lf 3375425)) (node (lf 14429642899) (lf 1135011022429913244) (lf 66528037642281) (lf 3457393)) (node (lf 1368227) (lf 129206509478091) (lf 1666395641519816754) (lf 136349643374616)) (node (lf 90068884478223274941366282) (lf 63228026183699) (lf 16980541628) (lf 119858981978166)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 14564368533) (lf 3416479)) (node (node (lf 10035389073414974177288) (lf 138555109113976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12416639127) (lf 14564335777) (lf 3440975)) (node (lf 50029725442059) (lf 1679561) (lf 129758144512202) (lf 3219847)) (node (lf 30239724199943) (lf 15906513101) (lf 136905641320661) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 96768768655502) (lf 119311441649815) (lf 3195173)) (node (lf 12013723795) (lf 136901614297269) (lf 860261) (lf 3473755)) (node (lf 51129237069837) (lf 127008023109831) (lf 110016824881924623227781164) (lf 100065222246416)) (node (lf 8486322021408760414342) (lf 113813011087502) (lf 1990839) (lf 15436374118))) (node (node (node (lf 10403029131) (lf 126458467762266) (lf 10403029131) (lf 10403029131)) (lf 102816619602099) (lf 16711885013) (lf 3408183)) (node (lf 1237015) (lf 103916399583387) (lf 15638257831) (lf 3359083)) (node (lf 10335993998) (lf 15638077641) (lf 1657395039200673872) (lf 100065759117336)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 16712114393) (lf 11677769774))) (node (node (node (lf 43431850270731) (lf 16912449637) (lf 43431850270731) (lf 43431850270731)) (lf 12416622741) (lf 120410684874907) (lf 3506497)) (node (lf 7896026202252887867526) (lf 516151) (lf 132506789404841) (lf 3391859)) (node (lf 368681) (lf 120410416439435) (lf 16443662547) (lf 95667980976156)) (node (lf 129205167038635) (lf 118211795902611) (lf 778303) (lf 128655075131446)))) (node (node (node (node (lf 1105927) (lf 1876035) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 52232775721031) (lf 3547567)) (node (lf 114910844690577) (lf 828762948696850582) (lf 14497218720) (lf 3162451)) (node (lf 10537361547) (lf 1876173) (lf 1941613) (lf 3506557)) (node (lf 88858040197222780681601030) (lf 12322848423588720623686) (lf 139104933028053) (lf 12483584058))) (node (node (node (lf 40133852274697) (lf 138552290541646) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 972895731106496662) (lf 3309863)) (node (lf 14161436819) (lf 136901614280857) (lf 1908965) (lf 3514795)) (node (lf 88521223397517) (lf 963883583378350214) (lf 139104127639757) (lf 119856431841296)) (node (lf 7046766631) (lf 62127843434569) (lf 1117025763931635894) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 136354072559706) (lf 13624270987) (lf 13624270987)) (lf 133603213631667) (lf 16711884953) (lf 3522871)) (node (lf 47832447000599) (lf 103366643826842) (lf 1044962122311188646) (lf 3506539)) (node (lf 1319057) (lf 50033081294923) (lf 132506990739664) (lf 117657945423896)) (node (lf 58827026571307) (lf 8855378520966094717072) (lf 1121530463204868280) (lf 131953073193006))) (node (node (node (lf 9731956871) (lf 133056342933606) (lf 9731956871) (lf 9731956871)) (lf 9002857885867424759956) (lf 14698496154) (lf 3195205)) (node (lf 48932092846103) (lf 21475344440) (lf 9150634525732254580904) (lf 3539315)) (node (lf 1482915) (lf 1053955576194228362) (lf 16309313715) (lf 113260167282716)) (node (lf 129205167022219) (lf 120410953375891) (lf 1056893) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 16241279043) (lf 4764917767) (lf 4764917767)) (lf 1360121175480778766) (lf 12617996333166656897046) (lf 3424537)) (node (lf 1812127763) (lf 66524279136281) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 14698111123) (lf 47834058006599) (lf 68726792478797) (lf 3408255)) (node (lf 127005338443943) (lf 114912858300615) (lf 9298276040563618513076) (lf 14362001443))) (node (node (node (lf 900812294652559497) (lf 126458199326806) (lf 900812294652559497) (lf 900812294652559497)) (lf 32439284441139) (lf 48934106505241) (lf 3359023)) (node (lf 29139004497941) (lf 1116994424494424216) (lf 57731273482311) (lf 3359079)) (node (lf 846764701413228684) (lf 5973286983) (lf 139104127393965) (lf 131951059927056)) (node (lf 11879653543) (lf 62127843385361) (lf 66528306077753) (lf 16912449571))) (node (node (node (lf 15944059559947) (lf 15704342629) (lf 15944059559947) (lf 15944059559947)) (lf 1482805) (lf 51133398278171) (lf 3473723)) (node (lf 10268893319) (lf 103916399599773) (lf 62129454243881) (lf 3285391)) (node (lf 319523) (lf 58829174300683) (lf 1990771) (lf 126454038577176)) (node (lf 58827831894059) (lf 63228026200147) (lf 1711438235534458972) (lf 102266795671606))) (node (node (node (lf 13892706443) (lf 133056611369066) (lf 13892706443) (lf 13892706443)) (lf 11437260579666835947542) (lf 68725718605901) (lf 3342661)) (node (lf 101715631349911) (lf 175930450886712) (lf 1630362445917470794) (lf 3375481)) (node (lf 1482925) (lf 5436448843) (lf 68727597867123) (lf 15369207836)) (node (lf 8633913990596238000266) (lf 1089988771796639890) (lf 3162371) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224618183090989 0xeaa449c34d0635 0x1afa44ac3af068a 0x225e33386bf8e3a) (w 0x19c244cc71d0ccd 0x227617f889b8c2e 0x19ac44fc7050e05 0x228e38286e49143)) (q (w 0x1c7431f47038e06 0xbc417787c2914b 0x22a626d854e914f 0x17c2455c4db0b89) (w 0x1c6c2f847258e4a 0x1bfc457c619115b 0x22ce38e86fe9163 0x196245ac6bf0dfd))) (q (q (w 0x228417f48b78e3a 0x1b1245dc5c91173 0x22fe26588bd8c26 0x18fa458c8b11155) (w 0x1932460c2ff1132 0xdb423848c39166 0x224e1c58892918b 0x1c7437048c7875a)) (q (w 0x153c465c71b1193 0x22b2466c4db0be2 0x1c22456c61905da 0x199c17e47098c2a) (w 0x17c438d8619119f 0x8c2469c2ed11a3 0x64410d48d583e6 0x233e45288ce91af)))) (q (q (q (w 0x230410d48d9843a 0x236e06f814c9183 0x237617682ef0fbd 0x872463c8c7075d) (w 0xbb43e248df83be 0x52471c2f111c3 0x532472c16b04b2 0x1c3432248e782ae)) (q (w 0x23a6076814e8c8b 0x152a475c29d04f9 0x136c476c5cb0e06 0x23c62f9851911df) (w 0x1864479c66705f5 0x82410585e491eb 0x23e645b866691ef 0x155a47dc2fb0586))) (q (q (w 0x199c17b48fd8a62 0x102444948ff8c32 0x11dc23a8493092a 0x240e298850e9203) (w 0x2092482c455092d 0x5240a580e30112 0x2426044814a920f 0x1f4485c7a10029)) (q (w 0x1f0c04487e2921b 0x1e4c03e8014921f 0x18fc10f49118f86 0x244e17682fc8c7f) (w 0x18fa48ac6e90d21 0x244c31fc6670c32 0x246635b8692922f 0x184432846418c82))))) (q (q (q (q (w 0x1c4c38a86689237 0x1aa248fc2fd123b 0x185433049218e3a 0x196e38a865a8cc3) (w 0x52330c6610d61 0x248438847a58f4a 0x249617882fc9247 0x249e42c84891091)) (q (w 0x52494c7c10029 0x183433f47978f2e 0xe9a495c633061a 0x1c842f8492d865e) (w 0x1252308c611125f 0x1154228831b0782 0x22441349318926 0x123441c49338f9a))) (q (q (w 0x1c4c2ee49358916 0x24e64988824926f 0x24ee244848b107a 0x24f63d2807f104d) (w 0xc6a49fc435075d 0x12243f349418782 0x122442649438fca 0x1eac00a4945907a)) (q (w 0x48c00a47ab8636 0x1e8441c8947823e 0x19324a4c48b091a 0x1c242e4494b8e3a) (w 0x253644d89128e13 0xa044a7c94b0ccd 0x185630a865492a3 0x254e25c84bb0bc5)))) (q (q (q (w 0x255624a84711126 0x1a724abc7050d41 0x256e37f89598e3a 0x1baa4aec5c90846) (w 0x19c44afc54f0c2e 0x25863c980148ce3 0x190a4b1c6e90e45 0x1a9c10f89658c2e)) (q (w 0x1c2638486a492cf 0x108c4b4c9570d1d 0x25b614e884692d7 0x1c54389496f8fca) (w 0x186432c82c492e3 0x25d648989738cce 0x53a4bbc8990d39 0x1fc0a549798112))) (q (q (w 0x224116497b8242 0x20f43d0818492fb 0x25fe33a830c8f43 0x1f0643887c10309) (w 0x8c24c0c66905f9 0x18343194983852a 0xdbc23b460d82e2 0x261605884748c67)) (q (w 0x5224c3c07d0295 0x262e08e898981ba 0x1e4e3ef8793002a 0x53a4c6c66f05f9) (w 0x1f43e4498f824a 0x4743d2499180fe 0x8aa4c9c1250242 0x1f40a7499583e6)))))) (q (q (q (q (q (w 0xbbc48749978242 0x47400a499985e2 0x7cc289499b8242 0x25464a88300933b) (w 0xbf24cfc4a30a21 0x1c7434549a18c7e 0x1aae38a86aa9347 0x269e23489a58d3e)) (q (w 0x1a724d4c5fb108d 0xf2444449ab91fe 0x23fc32649ad906e 0x22f435148ff8502) (w 0x1a3a4d8c4c9135f 0x69411849b38e0a 0xeac19d805d136b 0x213a4dbc081075a))) (q (q (w 0x524dcc87707c2 0x1e7400a49bb8f1e 0x2040f8822c8f3b 0x6b60b381ac937b) (w 0x156c2ac834f09ed 0xd341a9855c937f 0x270e30986e69383 0x271610482150a25)) (q (w 0x271e25c838f0a89 0x1bfc4e4c71d0d9d 0x273638185ca9397 0xccc1d649cf8a92) (w 0x186432c82c693a3 0xaf40bd82ba93a7 0x1c0430789368577 0x24de2bf82bd8b92)))) (q (q (q (w 0x27562f785eb1171 0xbfa27ec4fd0bb5 0x18fe2f785eb0c7e 0x1c1437849d78322) (w 0xbe24edc65d13b3 0x1bb24eec5ef0bd6 0x278633389df8e3a 0x15742ac838f0a85)) (q (w 0x1b3a4f1c17d039a 0xb5a367c2fb1132 0x71411c489984aa 0x279e198803093cb) (w 0x177448ec91d05f5 0x27ae19883ae93d3 0x1bfa4f6c6ff0b95 0x12e42a149ef916e))) (q (q (w 0x16c42d688768a87 0x20fc2d5884493e3 0x136c4e749f393e2 0xb5a4e7c5eb0a32) (w 0x1c02132c26504da 0x4940a5470192e2 0x25ce4b982fa93eb 0xb5c16d820903f9)) (q (w 0x27de03f80851336 0x18b44fcc70d0bfd 0x7844fdc171000e 0x13642e349fd83ae) (w 0x28062c085c893ff 0x280e30c87110bb9 0x9fa502c7150ddd 0x1bfc32785c90832))))) (q (q (q (q (w 0x1bb437786190c1e 0x1722307c5ef0bd6 0x106c20a827f1186 0x17bc2f5860f0ad2) (w 0x15fc2d28846882b 0x106e4f98849107e 0x183e2f785eb11e5 0x1b02376c25513ed)) (q (w 0x211a377c6ef0e2a 0x20fa461c8790b62 0x230e46185a50b4e 0x27de2d185a71089) (w 0x27dc44585ad108d 0x1f942d7884493ef 0x16d42d687f2940f 0x17ac46c4a07940e))) (q (q (w 0x1a504c1df0bde 0x27ca2ffc6010bfe 0xd1419d4601848e 0xebc1d585b31417) (w 0x24007836f01de 0x1b8e4b886e2941b 0xeb2506ca0d029d 0x26140a74a0f805a)) (q (w 0x48c5064a11823e 0x284e2bf8568941b 0xa0432686190c1d 0x28562f7829b0c1f) (w 0x282e1d78a0b0755 0x7fa50bc8f50c99 0x247c2ee4a19840e 0x8c450c822e9437)))) (q (q (q (w 0x285e50b827e9433 0x17bc2f5818712a1 0x5a41184a1d819e 0x286650c8a1f82ce) (w 0x288614d829d0ecd 0xbec511c8f9058d 0x6aa512c5ef0bd6 0xd4401f41ab82ce)) (q (w 0x1f6a0d5c1ab13ce 0x1f0a1a8c80d03be 0x49423a49e7853a 0x28a602e82da944f) (w 0xb22515c3c70635 0x198a164c5ef048e 0x15fc2ee46178c2e 0x20942d38834945b))) (q (q (w 0x28c61b6850e945f 0x129a519c0cf029d 0x53251ac16d096a 0x16c28a4a37810a) (w 0x145c2884a3980b2 0x7441634a3b83a2 0x18641188659147b 0x28fe1b683ae8cb3)) (q (w 0x290602a80570a29 0x290e123857f0829 0x1442522c4db0b95 0x23243454a478a62) (w 0x2926309866c9193 0x8c2525c57d0bc5 0x8ba526c18703a2 0x17ac4b94a4f805e))))))) (q (q (q (q (q (q (w 0x7cc11649738bde 0x292652486e694a3 0x91c4b94a5385fe 0x178a52bc7fb14ab) (w 0x169c3f24a598a62 0x19b417e4a5b8b52 0x184e373861314bb 0x297e2d285a3094d)) (q (w 0x29862d785b3094d 0x214044899b03f1 0x5a40a4814d00b2 0x2996058814894c7) (w 0x9fa533c40d0b41 0x145c525494f929e 0x13fa535c56514d3 0x1ba436a46cf8d9e))) (q (q (w 0x178a32fc65f14db 0x8b2537c5e904ea 0x8b2538c20b0422 0x17a4539c209041a) (w 0x6fc1164a7594e2 0x6fc01581ae94ef 0x8c253cc22d0462 0xb1253dca1900b2)) (q (w 0x197c1634a7d848e 0x178a32fc1df0a06 0x1c543684a7f8a2e 0x145c2be85e48da3) (w 0x2a0e1f884709503 0xeb2542c40b07fd 0x154c2a04a87878e 0x37c06e80149513)))) (q (q (q (w 0x230c24d89f69517 0x2a3e2f58912951b 0x13fc37887050da5 0x61c26b46f18aca) (w 0x2a4e28b84fe9523 0x1a5a54ac5170aad 0x2a5e33a86978e1a 0x20da54cc30d07d2)) (q (w 0xf242484a9b8afe 0x21404489ba953b 0x1f24041879c953f 0x14c499811f153e) (w 0x236a550c14d0292 0x47c3cb48db810a 0x2a9622085ca9547 0x177a553c5eb1489))) (q (q (w 0x74416d4aa98a32 0x2ab617582d69557 0x2abe042802b029d 0x1b0a558c5190a99) (w 0x2241d54ab38e0a 0x1724459868a956b 0x156c0e484f68d17 0x112418d48b38aae)) (q (w 0x54c24a4ab7888e 0x2aee229831a9573 0xafa55ecab7086d 0x50c24a4abf82f2) (w 0x2af655e84750716 0xb6a560c4410b91 0x29ac27f4ac3847a 0x2b16536850294d7))))) (q (q (q (q (w 0xea24a0c3c51281 0xeba03dc3cb00f6 0xf241d34ac78112 0x190e4af86429593) (w 0x257e3d284891215 0x21323a5c74b0029 0x177a565c82b0916 0x19d2566c6190e22)) (q (w 0x27e6186800713f2 0x2f401bc0370066 0x2b3e07d80fd0182 0x2b4611f824513f5) (w 0x2b4e41a848b10ad 0x1e720b9c1730029 0xc6a56ac7a50916 0x122c3f14ad787a2))) (q (q (w 0x122c3ac4ad98fce 0x12244124adb8eaa 0x20aa56ec935104e 0x242a56fc83d091a) (w 0xb6a570c79d091a 0x24ac0b8425784ae 0x27be4f78aa69257 0x2b8e24a834d0925)) (q (w 0x2102572c40d0bc5 0x1cca573c82f091a 0x1f2a399c735091a 0x20c2574c7c9091a) (w 0xb12575c843091a 0x12243ff4aed8c2e 0x4443bc4aef8ffa 0x6443ec4af19072)))) (q (q (q (w 0x9fc140824710ee 0xbfc33386190c9a 0x213a30cc5ef0bd6 0x1f32326c83f0912) (w 0x1d62579c7cb0912 0x1d3257ac7570912 0x1d7a57bc7c30536 0xa0c57b829b0322)) (q (w 0x177a57bc5ef04fe 0x2be62f585190906 0x2bee421848910a5 0x1d603a81570295) (w 0x3ba252c4b50949 0xd1c19b4afd8162 0x262e0aa898a95ff 0x1c7a580c36d074d))) (q (q (w 0x1c7e2f884670d56 0x2c0e01a82ab01f9 0x129e2d685b1094d 0x2c161ab835d13f1) (w 0x11d4238805b06ed 0x2c262fb82fa960f 0xb5a45dc5fb1175 0xb042b54b0b824a)) (q (w 0x2b343544b0d8a0a 0x146427f4acd88ce 0x8c1a5803c961f 0xf8c1ed89f88047) (w 0x1154228831a807b 0x2c4615482fe8697 0x2b5a55dc44f1575 0x1ba43574ad7879a)))))) (q (q (q (q (q (w 0x1b5628284670daa 0x2c4e135827505a9 0xeaa53bca770461 0xea58ac05b00a6) (w 0x23d438d403b8396 0x14dc28748f58be2 0x2c6608d814a962f 0x184613f86110ca1)) (q (w 0x185613f86150d49 0x1ba4328c7230be1 0x14c43ee4b1b8d22 0x17e42f987d7163b) (w 0x2c860df81ac963f 0x2c8e472820b03f1 0x108a33fc67f0619 0x1b1213dc4cb04f6))) (q (q (w 0x136c26285f112c6 0x22d42e546c58fae 0x1f4c3eb84db098a 0x1b143e948b593ce) (w 0x1c5e35b87168d8b 0xe601c82bb039d 0x15dc28a80551645 0x15141058514839f)) (q (w 0x258e18a85910ada 0x554082803b0205 0x10e4220874d0186 0x172a01dc9e70b96) (w 0x2a2c3a68441053e 0x1f0c03f80150076 0x1b9c37487070b5e 0xf2c3eb84db0a92)))) (q (q (q (w 0xec42d187db1592 0x1f2c19d83af074e 0x1f4c28b878f0b5a 0x30e35b86a48077) (w 0xb6a472c1f711c9 0x266e17987c51336 0xe2545caed0e4d 0x154c1ea818502aa)) (q (w 0x124424985350aa2 0x1e3c2ca840d12c6 0x7e201cc5af0fa2 0x99c165825b001e) (w 0x145410585450bce 0x126445a4ac98af6 0xc543e8878f1592 0x53c0aa80ee916b))) (q (q (w 0x7e40078a390296 0x15ec28a81cf11ca 0xec41cb41cf8b5e 0x11440aa8b05092e) (w 0x36c262874d09c2 0x108c36180d901ae 0x1c8434986a50e0a 0x1f1c39285f10d6e)) (q (w 0xc8c20187cf0f1a 0x14244cd80db8916 0x14d40e784990aee 0x1f6c1918039116a) (w 0x1f242d687cb0b46 0x1f0c3e987cd0076 0xe63c785af0362 0x1d3401dc1550925))))) (q (q (q (q (w 0x73e21c81b18882 0x1f2c2d187db0072 0x152201cc4710b5a 0x136c392c8ab0e06) (w 0x176a472c7d30fae 0xc8c1cb86930e2e 0xec447283c90f92 0xd543e985170922)) (q (w 0x2bcc2d187db0f96 0x1f74206857d0b5a 0x1f2c20681b10b22 0x6c62d187db0b5a) (w 0x108a32bc6730cad 0x15c3e483231466 0x1842349ca3906e2 0x104238bc0d7053e))) (q (q (w 0x266e38b874d08a2 0x1a8434980150156 0x1e3c2f887210e0a 0x1f6c2d687cb0f86) (w 0x15ec453823d0b46 0x1522349c7d30b5e 0x2bcc3494ac98762 0xe428381b10b5a)) (q (w 0xec40aa84968d27 0x2bb63e48323072e 0xdc400a80ab0821 0x1c8c374869115da) (w 0x229c1aa878f0be2 0x1a4c21c84410e9a 0x1f4c57981b10af6 0x1f2c2d780390a0e)))) (q (q (q (w 0xe62d187db0b5a 0xe423a878f128d 0xeac01483a68073 0x35c14f895c8d27) (w 0xc8c01d874d0882 0x2bcc4b18a9d0f92 0x1f0c3e987d10362 0x1f6c2d687cb0b5e)) (q (w 0x6c6206857d0b46 0xe5c22080d712d5 0x124401d83b10e9a 0xdb43e48ae90646) (w 0x10340d8847106aa 0x1f2c2d787c30fa6 0x6c62d187db0b5a 0xc8c3e48085075d))) (q (q (w 0x16bc3e988b5063a 0x6c42d187db0f96 0x1a4a45ac5ad0072 0x5540a449478792) (w 0x1c5c067874d12bb 0xb444f388a70c22 0x1f0c2bd8515047a 0x1f6c2d687cb0b5e)) (q (w 0x1b0413d46118b46 0x1c4c2ef427b8d3e 0x1dbc13d84830e2a 0x142406d82db0232) (w 0x145c30884990aee 0x1f7419185a30fb6 0x1f2c2d787c30a62 0x126406d427b8b5a)))))))) (q (q (q (q (q (q (q (w 0x1f140fc82f30a2a 0x14d44a387c904f6 0x243e9878f116a 0x1f6c3e585af0f86) (w 0x1f3401c81b10b46 0x1f2c0e785ad15e6 0x36e2d685a30fb6 0x1c7437f89e70b95)) (q (w 0x142645c85ca84f7 0x1f5c26d89e7114e 0x5543a646118fa6 0x229c0a687170e27) (w 0x2454f83ad005a 0x1f2c2d787c30016 0x8f42d187db0b5a 0x1f6c2d786110792))) (q (q (w 0x18462d68af30b46 0x1d3445ac15511b5 0xdd42bd86110882 0x2418a80db0a0e) (w 0x168c3ed85ad0f96 0x11c406dc0390362 0xbcc134899a8c23 0x11d409287c504b6)) (q (w 0xdb42bd8ae9047a 0x6c406d86110a0e 0x168c3e187cb0fb6 0xe400585af0b5a) (w 0x1f6a01cc5ab0f1e 0xe601c8b1f0b46 0x36e1d386930675 0x1c6a0d8c44b0921)))) (q (q (q (w 0x1162134c5f104f6 0x9ee248849502aa 0xc6c1c785ad0b46 0x124201cc7d10072) (w 0x4943e24611871e 0x22e646585f08f1f 0xc3435c870d0ce9 0x13141db85870942)) (q (w 0x1bfc36385491156 0x1a9438e86b70dc2 0xc8c26d841d0d3a 0x1a9626d84c48ceb) (w 0xecc35088a30a91 0x136c1918675083a 0x19d61aa85148767 0xeca33cc6790619))) (q (q (w 0x1f743e48ae9039e 0xe3429b838f01b6 0x13ec3e7878d0f8e 0x2c7c3e587d30a2e) (w 0x1c4a1d9c7d70fb6 0x279c2e587138882 0x152437386e90e0e 0x102424984910762)) (q (w 0x1f5c26d83b30636 0xf6428b855f0fa2 0x16bc2d587d30072 0x1f6c58f85ad0f96) (w 0x229c17d43b38b46 0x107434e871d0cce 0x1f244f38323039e 0xfc42048af3153a))))) (q (q (q (q (w 0x2c7c1d985330636 0x168c3e987cb0fb6 0xf642d585af0b5a 0x178a01cc7d10072) (w 0xbcc3c743b38b1a 0x17d41d987dc85e7 0x2c1406c84248d3b 0xd9c06d40d9807a)) (q (w 0x1e3e18d89410dcf 0x238a451c36b08e1 0x13742a748cb824a 0xf8c1ed8019160a) (w 0x1c74370841d0846 0x1c8438286a10e36 0x1ba4348839b072e 0xc321edc3230e46))) (q (q (w 0x6dc27543e38cfa 0xc32275c4c50996 0x1adc358467d952e 0x1c6e54585f08d63) (w 0x1c763e988b10fad 0x23363eb88cd0fa5 0x22ca4b1c2a91175 0x1741ba496b8792)) (q (w 0x1b0a4cdc5110a1e 0xaa447a49b39366 0x2bca54bc74d1517 0x16442f14aed918a) (w 0x2c8e2f987dd163f 0x1b12592c5e30fb9 0x116c4cd8499114e 0x1f4c3e48323062a)))) (q (q (q (w 0x74411e82c2964f 0x19cc288857b0cc6 0x17c436287270932 0x11d417981250f8a) (w 0x16bc3e18b270f9a 0xc8c01c85a30fb6 0x1f4c2d687cb0f92 0xd741ab80d88cc7)) (q (w 0x132c1cb84e1032a 0x1a843618691098a 0x1c8439187050dd2 0x266c24c88a70be2) (w 0x1f3c3c687c708b6 0x168c3ed85af0f86 0x1f241918403062a 0xe5a06cc5ad0f96))) (q (q (w 0x11d41aa82f31636 0xec406c87cd08e2 0x1f2419186631166 0x16bc3e187d30fa2) (w 0xe42d185ad0f96 0x198e2d788a681b3 0x1f2c2d781cf04d2 0x1f6c3eb84db0b5a)) (q (w 0x3644b587d30b46 0x3662d180390fa2 0x25fa134c0bb0821 0x1ae41ed870d076e) (w 0x1c7436285870942 0x1f3c3c687c70be2 0x229c3eb87d30646 0xdf427d83b7839e)))))) (q (q (q (q (q (w 0x2b5c45943db8f92 0x228c3e683db0d23 0x157c3c785e30fba 0x16b43e585af0072) (w 0x36418d85a30fb6 0x2bb457440d98fa2 0x1a86191839687b7 0x1f5c0e788a71161)) (q (w 0x1f6c3e585af0fa6 0xf6c06c857d0b46 0x1a2c1cb46c38b5a 0x1f2419189e7039e) (w 0x1b0c45983b10792 0x1f2c2d787d30fa2 0xd542be85a30fb6 0xf6c06c856d0a1e))) (q (q (w 0x1f5a06cc0390b5a 0x3642fc8b230d22 0xe43e885a30fb6 0x73e276855681b3) (w 0x22a206cc5ab01b1 0x280c35443db8762 0x17e43ed456d88d2 0x5b4252468b8d3a)) (q (w 0x6a60b381a8894b 0x12a22d0c4bb0b41 0x5ac12e44a982da 0x7e60b481f884bb) (w 0x7fa0fdc16903f5 0x5a40fe41ff82d2 0x6be0b381ae83fb 0x96a2cfc4bb0b3d)))) (q (q (q (w 0x12e42a0425b82d6 0x13d625b84f48a83 0x151227cc4b709f1 0x12dc27b45458972) (w 0x1a4603f8a9e89ef 0x297a34ec4bb14cd 0x5b453046a982da 0x129e0b684a68d87)) (q (w 0x79a179c2f505e5 0x17e445541e782c2 0x13a625784e88d8b 0xd821b1c30506c5) (w 0x12cc2c54361860a 0x9360b1824c8b17 0x14ba0cbc15f032d 0x12c4296452f8962))) (q (q (w 0xfa618383e88a5b 0x6620f2c16103c9 0xc0c195419982be 0xca618183288657) (w 0x127224fc165093d 0x594250449d82ca 0x1c7625c8a888943 0x29e2390c2ef11d5)) (q (w 0x1fc5064723943e 0x23ae0b089fc9157 0xf24b5c3051609 0x17dc468403d860e) (w 0x1bb600986ec93fb 0x1a304c609000d 0x180c003460b8c16 0x181630280068c07))))) (q (q (q (q (w 0x5c2003c607000d 0x18bc0b846078c5a 0x5c631881708c5b 0x8120dec6390379) (w 0x192c13142058c7a 0x18be33b830c84c7 0xe22186c67b0619 0x1c9c2f843898d12)) (q (w 0x18a638a86288be3 0x98a102c7150409 0x1c1430f42638e2a 0x186e374861a8c3f) (w 0x1872310c6b70c41 0x19cc311461d8ce6 0x18ae339862a8c47 0x1ae20dec6730379))) (q (q (w 0x1c3c32346318e1a 0x180e38786028c73 0x18ba316c70f0c59 0x1bf4302462f8e1e) (w 0x18f637e86788c0b 0xc32003c6df000d 0x1ad4304430d8dbe 0xf8e35a83e28c13)) (q (w 0x52305c6650c15 0x5dc00a416782ce 0x5b60b6801482ef 0x520aec15d0029) (w 0x5ac00a416982d2 0x5d60ba801482d7 0x52323c7990029 0x1ebc00a464b8f52)))) (q (q (q (w 0x19ce3dc80148ccb 0x5233bc7b70029 0x1ef400a46798eda 0x563d980148cf7) (w 0x612006c00d0309 0x4c0c240118022 0x616184849e8027 0x128224ec3090939)) (q (w 0x12b40c2449f8612 0x1276256849c830b 0x12a224fc4ad093d 0xe3c38e44a1896a) (w 0x1a262fc88a88953 0x1bb235ac009136d 0x26bc26246b78112 0x2a7445388cc8d73))) (q (q (w 0x1f6c4cd83b10be6 0x16bc2d185750922 0x102c57985e30fba 0xc6c1f883ed0812) (w 0xfb606c80390fa2 0xeda36fc3b10d11 0xdac1c587cd1166 0x1f7457487c90be6)) (q (w 0x1f2c3c787db0a1e 0x16b42d185750bc6 0xc541be85af0ade 0x13ec2af87d107da) (w 0x1f6a01cc0d90072 0x16ac01c40d98bf6 0xede1ad86a08073 0x146459243ed8f92))))))) (q (q (q (q (q (q (w 0x1f5426d85490a2e 0x1aac34646a18072 0xec41e483ec8dd3 0x5e427b855c8ddb) (w 0x22cc27bc5430422 0x245437688cc8dfb 0x1f343e58af30ca2 0xec43ee85f30fa6)) (q (w 0x340b547058922 0x1a843eb470d8022 0x1c3e1d883cd0d43 0xfb61d883c107d9) (w 0xbf238ac35b0e3d 0x138c495471d9136 0x1640fe44e189c2 0x1c9e10482ea8e3f))) (q (q (w 0xb6c16b820903f9 0x1e6600780b50edb 0x107a3d4ca490a99 0x1a2c3eb47af92b6) (w 0x36a345c38f079a 0x1bb435047b386ca 0x1f2c01c87d50762 0x2bcc3e685a30fb6)) (q (w 0x164438246a18b5a 0x16b401c87d5081a 0x1c5a382c5a30fb6 0x11442bd874d047a) (w 0x1c1435084910812 0x22bc32886e1122a 0x1f0c3e984a50cc6 0x168c3ed87cb0b5e)))) (q (q (q (w 0x16b457987d10636 0x168c3ed85fb0072 0x1a8644f85ca8cc7 0x279c382ca530d11) (w 0x1f4c1d883c90fae 0x1c5e2d187db0b5e 0x9fc48d866b1621 0x1d342bd80d7047a)) (q (w 0x12444f38451081a 0x16b43e584a50e2e 0xe458385a30fb6 0xc6c1f8847505e6) (w 0x16bc3e186630fa2 0xbce2d187db0bf6 0x9ea331c9690739 0x229c328891507da))) (q (q (w 0x168c3e585af0fa6 0x16b457982f3062a 0xe601c87d50f9a 0x1f5c1f6c53b1165) (w 0x1a2c2f985f90fba 0xbcc2d187db0fa2 0x15bc45c870e8d17 0xe2c1e0847115d2)) (q (w 0x229c2d187db0b5a 0x1a2c01c827b0b5e 0x16b42d182f3062a 0x269423640398fa6) (w 0x1a2e02b837885e7 0x150a387c3ad074e 0x1c5e2ab855d0422 0x178c2f382150a81))))) (q (q (q (q (w 0x1ee61d8854c8f6f 0x1ef6192831f13f1 0x22a607480e502d9 0x153245cca491225) (w 0x1aca466c3bb1386 0x2c41fe49af8e3a 0x279e10889e4936f 0x4fc05382730191)) (q (w 0x1af2064c1490276 0x1540fe413f8c16 0x28363d482fc9407 0x142250fc6e908d9) (w 0x26ea52fc55709b2 0x29860088013001a 0x4a2533c8a10601 0x1b4427f4a798016))) (q (q (w 0x13bc10682389513 0x14ec2ab855b0bd2 0x2c162be88ba953f 0x12e280804b06c1) (w 0x11d21b0c5191419 0xe2c2384a0d87b2 0xe62d580389637 0xe6a591c3c90929)) (q (w 0x119a038c071064e 0x248c2344b278dd2 0x2cae2d88af29653 0x2bca544ca890d19) (w 0x4442b64b2d8b4e 0x2cbe44d83008adb 0xcec1d64b318e32 0xde4599c0570012)))) (q (q (q (w 0xbfa59bc0db166b 0x3944dd4b3992ee 0x120c50d4b3b81d2 0x82c2a24a1b8afe) (w 0x2cfe2878b3d8a2a 0x136c34482a91399 0x1d343e987cb0882 0x229c0aa85b30b6a)) (q (w 0x124c3eb83b111a2 0x23924e6c7db0922 0x59a5a0c57f0a32 0x120c15e4b43804e) (w 0x299c2e542bd8afe 0x16cc3e982a909b6 0x11443a68a8b114e 0xc6c3eb89cd0872))) (q (q (w 0x1b324e6c7db0fa2 0x1592274c4e90c16 0x2c744cd46cd940a 0x1bb42e487d50afe) (w 0x1a8c4ac89150dfe 0x1f243e98323083a 0x12541e485b30d86 0x10e422d82a9114e)) (q (w 0x1f2c1f084510e9a 0x1f643e8831b088e 0x15fc45d46ed8072 0x2a2a58ec2a914cf) (w 0x124c228874d0dda 0x27343ed87d10636 0x54c15e876e8ddb 0x5543a684410552)))))) (q (q (q (q (q (w 0x2d1e298899a968b 0x1a8c48a83b70faa 0x1b0c3e98323083a 0x1f7424883b10b66) (w 0x5543a68441168a 0x1f2422d87d1114e 0x1f4a5a4c3e1153a 0x35c19187c30b66)) (q (w 0xaa459c841f083a 0x2d2438981550e9a 0x1c4e54e87c907c2 0x1b7259cc5b5114d) (w 0x2a5a296c52d07c6 0x1c4c3e58b3902aa 0x1a8a36ec0390fb2 0x107427f871394da))) (q (q (w 0xf841ad83230936 0x2a5c59b87c8952f 0x14c43ea85b30fa6 0x2d143ee85e30a2e) (w 0x116c01c87d9114e 0x1f2c247840d0872 0x1f4418d86dd088e 0x1b74228874d1516)) (q (w 0x1f4418d89cd0dda 0x15c4dd46dd8fb6 0x5240a583f301d2 0x229c465847708ea) (w 0x27365a087d68ddb 0x23943ea85171461 0x15fc2d986c3139a 0x11041d888a70fa2)))) (q (q (q (w 0x11da472c1550e9a 0x4942a089cd86da 0x1f742f385e3042a 0x1f2c513840b11ca) (w 0x55c24883d70b6a 0x1f6437688e3114e 0x23963e8831b0072 0x2c3a518c0770299)) (q (w 0x15fc24d86c51396 0x102446584749397 0x1f4418d88e51517 0x239636e87cd0fb6) (w 0xd5459bc12508ed 0x1a8c48a83971673 0xc8c51383d9083a 0x1d342da87cb0882))) (q (q (w 0x1f2447181550762 0x1f4c54e86ed0922 0x239454588a70b66 0x1f343ed87d10636) (w 0x26ea36ec8d10dba 0x11be2378b150d26 0x294a376c3b10929 0x5543a683db0552)) (q (w 0x1f5c2f784930922 0x1f4c24587c9153a 0x1f0a472c7cd1656 0x1f142da82a914aa) (w 0x2ba40aa81250e9a 0x90413e4a8b8212 0x16cc30681870f86 0x1394273867f09ae))))) (q (q (q (q (w 0x1f4c28e851b09b2 0x270c1ed87b90a9e 0x2774333866d1296 0x12840aa874d0552) (w 0x23141cf87d70faa 0x11c423a8a8b153a 0x100c3c687c70f9e 0x124c3ec88e50bde)) (q (w 0x2c921edc4910762 0x17243dc857f0a2e 0x19ac336889f1386 0x1f5c154844113ba) (w 0x2ba40aa8a9d0e9a 0xf6c20583eb0f96 0x1f6447284930922 0x1836074814c87b7))) (q (q (w 0x27243ee8a7f09fd 0x22ec2b086670afe 0x1f6c154897305f6 0xd542f780390fb2) (w 0x42409287d50f8a 0x11c423a8aed0e9a 0x11442068af315d2 0xf6c21c84470812)) (q (w 0x1f4418d80390dba 0x120c2b643db8fb6 0x1b762bf87dc8adb 0x149e29385251255) (w 0x1ee61ed85a9114d 0x155a472c9fd0fb9 0x1a0c19549e793ce 0x29fe2cb87b68d07)))) (q (q (q (w 0x11da3dcc7b911a1 0x178a545c3550212 0xd542384aed8b2e 0x2cfa595c3d9164b) (w 0x19c417f4b3f86da 0x2ba25a2c4d91683 0x247c57c4b498b4e 0x19c417e491f8bde)) (q (w 0x91c4a789dc8ce3 0x8f41b6876c929f 0x252c0928af708ee 0x277430c86670f8a) (w 0x22ac3a6829b01ae 0x169c3e187cb02aa 0x2d2459685a50b52 0xf6c22787b90926))) (q (q (w 0xf6e01c87d10636 0x168230cc2750bd1 0x2764356476d84ea 0x178c3b685e88f73) (w 0x29863e88a608edb 0x1f541ad849b09fd 0x1a5257bc5170a62 0x2b943b64af99136)) (q (w 0x2d262d888b2965b 0x155a5a5c35b0fa9 0xe725a6c349068a 0xc9619284230032) (w 0xe5a5a7c4a30a1d 0xdda1c1c3830702 0x2941f44b51871a 0xd8a5a9c5670aca))))))))) (q (q (q (q (q (q (q (q (w 0x11e1cd8397008e 0xd8e1c3838109fd 0x11da1c0c67d16a5 0x168233ec12706e6) (w 0xb840fe4b5584d6 0x1740fe4b5785b6 0x2d6e133825c96b3 0x23f25aec2db05b2)) (q (w 0x9fa5afc34d06a6 0x2d41ff4b61853e 0xdac4518b6388ee 0x2b5c24a4b65862a) (w 0x2da6191841c96cf 0x15123ccc0b70f31 0x2dae28a850f03de 0x2db65b384470925))) (q (q (w 0x11da5b7c3d90ad1 0x3c05a8b7186ee 0x153a5b9cb0707fe 0xb845304b758776) (w 0xf641aa8a6a96ef 0x155a535c47508ee 0x2d8c2384b798a66 0x14e44e285e896c7)) (q (w 0x2dee1b58b16938b 0x2df629c82e10bd1 0x16645bfc2dd0bcd 0xb64059825c9703) (w 0xc541ed4b8385aa 0x22e42a74b858622 0x1d3406b87c29173 0x2da25c3c2b30572)))) (q (q (q (w 0x2b5c5bc4b6987c2 0x43c23e89f896f3 0x2e2e1c684709713 0x2dda5c6c53d0bc9) (w 0xc545b14b7784da 0x10245b14b8f967e 0xd1c06d4b91918a 0x10244624b93874e)) (q (w 0x2e5e1c685e2972b 0x7e25ccc36516c5 0x9842c54b9b8416 0x23122c5c5650ad6) (w 0x29fc18d4b9d8816 0x2e7e576831a94ff 0x1db25c7c36d171d 0xeaa5d0c31b0a6e))) (q (q (w 0x2d42374ba380aa 0x11be1b688c508ee 0x131a5d2c62f0d01 0xeaa5d3c4e3031a) (w 0x12c5874ba986aa 0x2eae1a483a68097 0x155a5d6c3710755 0xf0c5154baf871a)) (q (w 0x1b9e18786e69457 0x14c45af8ae50635 0x24b434583ac9763 0x16c0a5468b865e) (w 0x13da5dac3af1767 0x99c12d44f7871a 0x2ee65d78716976f 0xb6a27bc4f71165))))) (q (q (q (q (w 0x19241264bbb84b2 0x2ef60e885048c93 0x1bda5dfc3f308e9 0x30c37a489d913a) (w 0x159438e86f69783 0xc5429d876c9787 0x78e0f189fa978b 0x15020d4c1bf0351)) (q (w 0xcb41d64bc7862a 0x2f2e1f0841e9793 0x5225e6c3e10839 0x26942124bcf81ca) (w 0x19841634bd188ce 0x2f4e2258b628cc3 0xc3c1a38b5f0e1d 0x2f5e29b85e297ab))) (q (q (w 0x1f5a5eccabb0baa 0x2f764688bdb8bfa 0xc8c5b4849b0d71 0x13b45ec87d30faa) (w 0x1f2c3ec855709b2 0x2aec22580390a76 0x12443e8843908a6 0x17925ecc7c90f9a)) (q (w 0x2f6406c4bdf8b26 0x2f665ee88e511a2 0x1b5a5f0c5510bc5 0x1f541db8be39232) (w 0x178c52c87cb15ee 0x165c2d287d30b4e 0x1f4456b83b10f92 0x3641e880390fb2)))) (q (q (q (w 0x1f344728bdd17b2 0x1b3434f4af791a2 0x2f662fe88d08d9b 0x14ec2ab85d50bc5) (w 0xf042fe87d717cb 0x2bdc46887d11576 0x124446880d911ca 0x2f6e1e48bda97cf)) (q (w 0x2bde57b88d117ce 0xc6c5f3c409160d 0x1f5a5f4c53b0a62 0x178c2ea85fd0aae) (w 0x113c01c8b63071a 0x1f442298abb0896 0x234457b85f70fba 0xe45f48b2c8bab))) (q (q (w 0x175406c4be98fa2 0xe2c5b14beb91a2 0x2fb655d844b089e 0x1f6c5f485f90fad) (w 0x2fac1a6803917da 0x23443e885f70fba 0xf0455d4be995ee 0x2fa43e885d517d7)) (q (w 0x12442eac8d101b2 0x1bc30486fa97d3 0xe6c038858b0492 0x195c48a8a0504fe) (w 0x109435386a30d3e 0x9b43e18a61170e 0xc8c24d83d90532 0x1f5458385d70b52)))))) (q (q (q (q (q (w 0x14f42a887d90fa6 0x16942f38a590f96 0x169c5cf872d0072 0xf541e884030b2e) (w 0x17645ee8ad7079a 0x1f1c3e885b911ca 0x1f242ea8af70f1a 0x234406c8be90762)) (q (w 0x3645ed849081b3 0x53206cc8d10baa 0x17b449b45d581c2 0xd4c0e484f88df7) (w 0x16242c3852691cb 0xac0588166926f 0x2e1e0f882d895ef 0x5225edc11512c1))) (q (q (w 0xaa43fa4bdd82a6 0x2fb60f982da97d3 0xc025f7cb2f0d29 0x139c2934bf18552) (w 0x45c5ed4bf389ca 0x2fd60fb82da97b7 0x244a524ca491561 0x49423c4a239446)) (q (w 0x2fe64c788dc97ef 0x2fee16c826705b5 0xb6c53982670019 0x8b411881bf05b2) (w 0x4c008896097fb 0x8940d44bff8fd6 0x345ff41a9804e 0x133e267822a9803)))) (q (q (q (w 0x7cc4ce85530459 0x301620483fc9807 0x301e53b81af0461 0x269a604c2670bcd) (w 0x2e424d3cbcd07c2 0x2d42384b9186da 0x2de455d4c0b88ee 0x54c0a54b79889e)) (q (w 0x11d2607c119181b 0x2241d64c118812 0x3056016833a9827 0x26646098bf9068e) (w 0x11da60bc8a70fc6 0x53c035839d06aa 0x1fd41548ace9833 0x1dc42d183b500de))) (q (q (w 0xe5c1ce874f0e5e 0x4040ab815307fe 0x11dc48080b106aa 0x1e443f087eb08ea) (w 0x188c60884390fd2 0x245460c80cf0d4e 0x17bc46e81250d46 0x3064506841c9833)) (q (w 0x4942f784390646 0x305260cc41311ba 0x305c5fc88c7069a 0x104c60c87e31332) (w 0x23740928c110fd6 0x2af40a74999897a 0x10a4218842d08f2 0x2fb41bb4abd824a))))) (q (q (q (q (w 0x11d423b830f016e 0x20c488815508b2 0x53c0a4808900fa 0x24425fcc1251822) (w 0x26160928083130a 0x261423a8a1107fd 0x1fb42d585a517f2 0x304455e87e51332)) (q (w 0xbc446e87eb024a 0x10244db4985914e 0x67c16e8bfe9333 0x128415e84d70fee) (w 0x1c224dbc5ab0fe6 0xc8c2bd84230afa 0x1c263f684a50b6e 0x1dc460987e3136e))) (q (q (w 0x303c2478353068e 0x10e43fa84590552 0x1f9c46e85ef0bda 0x26144cc80cf0fca) (w 0x229c53981010e9e 0x231c1a6833a957b 0xd541ad87e3156a 0x107c3518a6d0a0a)) (q (w 0x1fcc3f683e10936 0x1fac55e85a30b4a 0x1f9c45385ef0872 0x1fbc06787e5130a) (w 0x12942bd85b6957b 0xf843d785ca97f3 0x16ac4db87f309b2 0x1dc41d58aff17f2)))) (q (q (q (w 0x1fd41548c0f091e 0xc542068379089e 0x29cc0e881f3157a 0x3c05782d705b6) (w 0x17bc2f684390016 0x1f943f388a711ba 0x1d3c4c28999019e 0x27b23d7c14b0202)) (q (w 0x107c26c89ed92b2 0x1fcc25083e109ae 0x2cbc3534abd8b56 0xde260ac5ed17ff) (w 0x305e60983af0716 0x126c5b487130a09 0x168c2d287f30fda 0x108a60cc35b0872))) (q (q (w 0x2af43f68323182a 0x1f8c60c87f50552 0x7440f987ef182e 0x24015802d17fa) (w 0x4043a787af01de 0x17b421c87eb0296 0x1f9c45388dd0bde 0x40606787e5130a)) (q (w 0x1fd41548abd0e11 0x1fbc60b87e31832 0x8c40e882d103e6 0x37c015802d0e9e) (w 0x40409080ad12c2 0x23742f785ed0872 0x33c3f287e7114e 0x1162080c9851332))))))) (q (q (q (q (q (q (w 0x2af45fc840d15c6 0x1fbc60c87f50552 0xb6c0e8822703e6 0x2bfc3c980af0e9e) (w 0x20c0a28911028e 0x404044890f00fa 0x17b421c80cf1332 0xbc417688dd0bde)) (q (w 0x1f944c287e7114e 0x13642ac87f08203 0x2fbc1ce47098a2e 0xd6c2f785ed00d6) (w 0x1ebe15489850fce 0x10741da806f0079 0x256439783b7073a 0x1bfc0ab833d1346))) (q (q (w 0x15f420685c908b2 0x30144b08bf9002e 0x53c0a6811d05a2 0x1e443a782a90f5e) (w 0x4042f684390fd2 0x229c46e81f106b6 0x1fbc0e88c190fea 0xc8c2f789850fce)) (q (w 0x1e4a01ec7e50fda 0xf40aa814d0106 0x23740f8810105da 0x262c488403d914e) (w 0x5540a647938106 0x17223c9c7930f5f 0x227c3fb85031502 0x1abc35682bd14da)))) (q (q (q (w 0x464167846d0ee2 0x17bc2f684390212 0x7444c287e711ba 0x2a062f387f69333) (w 0x2e43b882cb057a 0x103c206840902a6 0x2bfc26b835308b2 0x5240418911044e)) (q (w 0x1d3c1548999029e 0x1fcc25083e10f26 0x30643fa803d0b56 0x17bc2f6843903a2) (w 0x1f9445382f111ba 0x1f9c3f1835b0202 0x133a01ec7ef130a 0xb8400989b70392))) (q (q (w 0x16dc15482bd0fee 0x133e3f987eb0fea 0x198e191866316d1 0x169426781530ee1) (w 0x1e4c3a786630fda 0xb6c16c87f304a2 0x2bfc08e8bbb0292 0x10e403580831222)) (q (w 0xbc446e85ef0bda 0xd6c08087e5114e 0x1fbc4c287e70fc6 0xbcc5b444cf807a) (w 0x269420e42f387c2 0x94c16a479388da 0x1fdc53a800d05ba 0x1aca129c7eb0906))))) (q (q (q (q (w 0xaa4129846b165e 0xbcc3f985a30fea 0x69c3f681550e9e 0x4740df877112c2) (w 0x8c408481210232 0x133c0a7814d045a 0x10e43f1835b007a 0x229c46e85ef0bda)) (q (w 0x4043f289850fce 0x22d422c403d8fde 0x133e2d1857b081a 0x269c2e784831501) (w 0xb3c26787f30b6e 0xbc252823105a2 0x258418e83470666 0x47460b8771180a))) (q (q (w 0x53c08481210232 0x17bc21c803d0112 0x26143f388a711ba 0x304a01ec1010fca) (w 0x25844ccc02f091e 0x5341188121023a 0x26de0f98089029e 0x1fb451a867505e5)) (q (w 0x2ff41188109034e 0x157c0f987eb0106 0x48408e89609503 0x28d433a8662957b) (w 0x19d62af84390fda 0x1454288838d06e9 0xaa44c5874e95ff 0x15ac37b889b0602)))) (q (q (q (w 0x16943fa8aff0932 0x1f4488823d0cea 0x2af40a782db00d6 0xf844db87e31502) (w 0xbc42f785ed0872 0x4043f289850fce 0x2374453803d03e6 0x145c1aa899c8ceb)) (q (w 0x1ac44b885df08d6 0xb7436386c10fee 0x6fc00684cb04a6 0x29441188a73030e) (w 0x46455e87710106 0x15dc16a82db0212 0x1fb40f987eb0932 0x16c0a742538b56))) (q (q (w 0x2a0628a8aff00fa 0x1f9c3f1832304a6 0x94e2d587ed03e6 0x301c0a689990461) (w 0x1fcc2d582530112 0x40401e81f30cea 0x23742f785ed0fca 0x2a0201ec985114e)) (q (w 0x2d22080c1f3136e 0x145c3f8848f0892 0x29b426384ff09b6 0x1fac23586af117a) (w 0x281c24d85a70fea 0x94e2d887ed0826 0x2adc0ab8bc50475 0x94c24187f714ea)))))) (q (q (q (q (q (w 0x305c3b887e306b6 0x48408c81bf030e 0x53411682310212 0x10b42d387e7029e) (w 0x129c21881010fde 0x131a129c5ad0fd6 0x136c1808675912e 0x15743a787f10552)) (q (w 0x169c3fa848f089a 0x129c08087ef0936 0x1fb42098a070fd6 0x61c55e84310292) (w 0x20c0d781c30352 0x17bc46e898504a6 0xf42d888a70bda 0x2cb44e48a928353))) (q (q (w 0x83418082eb0cce 0x6a43a7822b0552 0xb64128844d02a6 0xd6c55e814905b6) (w 0x94c48780831222 0x1f9c17885ef0bda 0x1fbc24d85a70fea 0x1fac25384310202)) (q (w 0x237445389850b5a 0x16c43f68413140e 0x136c35041a9807a 0x14ec28287f10da6) (w 0xaf41c9835b0fee 0x1dc403387e306f6 0x123c0a981571826 0x10b43f385ed0872)))) (q (q (q (w 0x10c408087ef0936 0x104c5038985094e 0x7c40e885b10fda 0x237445381a903d2) (w 0x1d3c15487eb156e 0xf42d387f5089a 0x20c08e89108203 0x10c4080814d0292)) (q (w 0x237417888a7007a 0x4063f58c00807b 0x8a0d4c3cb0929 0x8e04c809b038e) (w 0x6ba04cc4db0a11 0x8442f4409b89aa 0x3ba129c20d04a3 0x2cf21bdc02d086a))) (q (q (w 0x156a216cb4f0946 0x84c0344431841a 0x1682034c13b027a 0xfa09ec56f0816) (w 0x83c033403f8396 0x10d612385668427 0x5aa251c6ef0ac9 0x26fa284c0af004a)) (q (w 0x2772350c1790466 0x190c10f46ef9136 0x17bc2f589748c87 0x17ac14d8a16921f) (w 0x266612389858bde 0x8344dbc26705d5 0x2a06057816a942f 0x301c0d7817903fd))))) (q (q (q (q (w 0x301c02c8a939432 0x2d3e14d8950967b 0x31e13b840f018d 0x244a13bc1f116b9) (w 0x28844a84a499492 0x8c24a8c5ef0bd6 0x301a5fec16902ce 0xeb41d5832f00ba)) (q (w 0x2ed603f8bb4865f 0x284123813f093d 0x132c0ef81dd0032 0x86c10f828104fa) (w 0x199c452894b0d7e 0x6442f785eb05fe 0x2144e8413f8536 0x300606b8a1493a3))) (q (q (w 0x2e6e28a8b9b0a1d 0x132a602c0e70291 0xf642b54c15863a 0x64c0c589fa9833) (w 0x307624d85649837 0x183a60fc2470ad1 0x30860c8860f8bde 0xca61818ba50651)) (q (w 0x23025d2c24704f9 0x12b44fd4c2383be 0x155c4324c258612 0x9f2613c4b70972) (w 0x1512614c6671296 0x156c4044c2b842a 0x47c058814e985b 0x30c608d8476985f)))) (q (q (q (w 0x30ce07480e51215 0xb5a61ac1870c7d 0x3c0774b5796ae 0x7744fd4c378012) (w 0x1c042ed4c3983a6 0x2a1e1968a868e03 0xf1c38b83490759 0x30f61e3833a9877)) (q (w 0x30fe0aa8c0115e9 0x310606e80df0f49 0x229410f806b0299 0x1d6462082fd0cce) (w 0x12242f785eb1802 0x14fc2f44c43987e 0x249c47e8378988b 0x297c2bf84d9071a))) (q (q (w 0xf244a385c90b96 0x2643358afb113e 0x1934154844105fe 0x16bc2d9885710aa) (w 0x2b742f785eb0b52 0x311e244815515ea 0x172407d857d04d1 0x10044a0848f0882)) (q (w 0x274444f861f10ae 0x193433585a50b56 0x35c14d819105fe 0x2c6238943187e) (w 0x2b744a285ef0bd6 0x9a6244815515ea 0xd0c30586830841 0x172c07e806d0ac6)))))))) (q (q (q (q (q (q (q (w 0x744220821d1176 0x227c30f885710aa 0x16ac16d88a512b2 0x8f4333866b0b4a) (w 0x63c4c282ff0c9a 0x30fc06b829b0322 0x1e8c49a85ef0bd6 0x1cdc0aa8af5102a)) (q (w 0x30d2200c48902ae 0x53c14b82a900d6 0x16a4072825510ae 0x12244c984010fce) (w 0x100604e815515ea 0x21440ef849b0a01 0xf2452f88fd0a2e 0x172c57d892709b2))) (q (q (w 0xaa4220809914ce 0x16cc42b88550c9a 0x17bc2f585a90b5e 0x2152341c48915ba) (w 0x261432682470b56 0x250c61f80d70322 0x19ac4e4889f0d06 0x100457789130cce)) (q (w 0x55457a826912be 0x2362134c4890bd6 0x18b430181d500da 0xd0c210832b0d02) (w 0x17242e580fd0ac6 0x19ac4ac889f0c3e 0xbfc12482410cce 0xa742f785eb130a)))) (q (q (q (w 0x310457a844101ae 0x20543d1884b126a 0x16ac42a8189031e 0x2b7413481a90e6e) (w 0x64432685a510ae 0x2bba036c4891886 0x214084899314aa 0x2b74036814d0292)) (q (w 0xa742d5885504d2 0x64432685a510ae 0x1252036c4891886 0x250a0d4c49317d6) (w 0x61c48b406d80da 0x2cc4c9829715de 0x21449e8bcf01ca 0x24d42f785eb00d6))) (q (q (w 0x3944af432b95ba 0xcac0a6440181d2 0x1224134806d0802 0x64c0c58c3880db) (w 0x25cc31f824311b2 0x17bc2f585af10aa 0xa6440a87a31096 0x274084806b00da)) (q (w 0x24d449e899315de 0x52456e814d010a 0x62e32684890802 0x64e42a857f10b1) (w 0xaea0c5c5b30315 0x12542e983c10696 0x62c4a28add0926 0x64461f418b80da))))) (q (q (q (q (w 0x16a42d289430c9a 0x1572195c18b04d3 0xaea2b1c3c913ce 0x2bec04c864d0b66) (w 0x11042e584d90ac6 0x19ac44f832b10ae 0x55c0aa8af505fe 0x17ac03682990316)) (q (w 0x85c2448add0bde 0x17fc294860680db 0xcc05f80bd0a9a 0x2b3c07e80fb077a) (w 0xdc4505418b8bd6 0x1474102432b8012 0xea2294c1d700c6 0x2aec22983690676))) (q (q (w 0x2b7403f8009128a 0x158e134885686d3 0x158c2e9c5eb1549 0x17ac17f866b113e) (w 0x12240aa8af50bde 0xd2419d456389b2 0x1a062d488568693 0x158c14d82a90fce)) (q (w 0x158e244815515ea 0xc2c05e803309d1 0x2b3c07d80fd0316 0x12f458a8a331606) (w 0x122440a87a31096 0xc2e220807f0082 0x140c27f81d71849 0x2fc05e8033152a)))) (q (q (q (w 0xd5451980fb01fa 0x214457d8a0b162a 0x193419584db09c6 0x10400487a30616) (w 0x1dec56e806d00fe 0x2724220856302a6 0x19b44e1861f0cce 0xbfc335889f0ba6)) (q (w 0x17bc0ab87370bd6 0x122413488570552 0x1f9a019c15515ea 0x19340c580d70b66) (w 0xf2457d809909ce 0x187c4e185d30066 0xbfc335866d113e 0x9a442b84410552))) (q (q (w 0x5543bd873715ea 0x17bc2f5815302ae 0x122440a87a31096 0xce56e806d0082) (w 0x124a134c0cf0299 0x13a6019830b8872 0x62c310866f13b9 0x20543d1884b09d2)) (q (w 0x1fc01982690082 0x62e2448add00da 0x62c2b1c6ef0dd5 0xda61b484968317) (w 0xda41e2833b1769 0xda656e80090b4a 0x62c1b482a910ad 0x62e019806d0912)))))) (q (q (q (q (q (w 0x19ac30f84e901f9 0x9a42f58913054a 0x240a5899315de 0x2c8c57d818b006a) (w 0x1224036807f0066 0x8c03d418b95ba 0x13c0c587370796 0x1224078814b00b6)) (q (w 0xcc56e806d00fe 0x1ee1a3833a8047 0x62e56e807f1765 0xf04134c34b0925) (w 0xeac4a28add092f 0x122401187590316 0xcc56e806d00fe 0x62e08b814a8047))) (q (q (w 0x1fc01980230ef6 0x8e2448add00da 0xcec019c4d50461 0x310406f8bb500b2) (w 0x24d4499814b029a 0xf14244802315e6 0x26d419d406d95ba 0x245da8059186e)) (q (w 0xb1a26ac14b029a 0x135c14f864d13de 0x6a421c88e510ae 0x7cc2868aef0926) (w 0x8bc5638c1703a2 0x250c015802d0462 0x2bd426a84010f4a 0x2b408485ef00da)))) (q (q (q (w 0x24cc579814d0296 0x251424489350046 0x2b741e48afb078a 0x2c5401687a480db) (w 0x52c056806d075a 0x24d42448933029a 0x2fe2036cadd0046 0x15f42d5857b0a1a)) (q (w 0x110453388bb10aa 0x250c14d85ef0b72 0x1b4244815515ea 0xcec229849089ab) (w 0xeac26a88570b4a 0x8c4998add075a 0x61c1188489126a 0x2c24333894b0502))) (q (q (w 0x250c14d80cf0bde 0x2a044af80b10802 0x2b7457983ad005a 0x2bd449a80231266) (w 0x1356036848902aa 0xe3419d85a50ed9 0x7cc1bc830f062a 0x21544cc8aef05b6)) (q (w 0x135449381410756 0x2a042008943019e 0x24d449983ad005a 0x1b4244815515ea) (w 0x135656e802315e6 0xde42868b050af5 0x1c8c19d8441061e 0x13542d185ab10ae))))) (q (q (q (q (w 0x2a044a180b10536 0x17bc016840112be 0xeac036815515ea 0x24cc56e8af3075a) (w 0x135649a84890046 0xbec0c386590ccd 0xa6c2f785eb1802 0x133c24d885489d3)) (q (w 0xff44e485050922 0x129417f83150cce 0xb440f9885106f2 0xbc326823103a2) (w 0x264c08e89d1065a 0x17ac14d84e915de 0x1b40aa8af50bde 0x2b741d58355075a))) (q (q (w 0x24cc26a814f0212 0x8c57989350912 0x8ec2f484f687fb 0xde40e285a9071a) (w 0xb3c0f981e9052e 0xbc118822f05a2 0xeac4c989d1065a 0x2bba196c14f075a)) (q (w 0xff43f3832d151e 0x1b44a28add02ae 0x24d4244893309aa 0x1242267c02315e6) (w 0x188619d84e9868e 0xb1c0e88231034a 0x2c2678667116e 0x1f9c1968aef0252)))) (q (q (q (w 0x13540a7810907fa 0x54c0ab89450bde 0x2b7457983ad00da 0x24d424480231266) (w 0x8c414a8c36865b 0xcb402d805d029e 0x2bcc49a89330756 0x5542448add0046)) (q (w 0x2284553432d80da 0x17ac154844105fe 0x193434083fd8bde 0x61c60087e7034a) (w 0x55457a802315e6 0x2b7419683c915f6 0x2142267c06d0912 0x2bbc4e181f31562))) (q (q (w 0x216417f89990cda 0x165c06b829b10aa 0x16a42eb89430b1e 0x55457a85ef0bd6) (w 0x123c4a289410762 0x8ec0e481c515f6 0x1b40ab8231040e 0x133c117832d0792)) (q (w 0x8c4998add15e6 0x249a26ac9350912 0x145c49b858f8bc6 0x17242a684e50afa) (w 0x19b444f89c30ba6 0xaa422082ff0cd6 0x8ec0d984d510ae 0x133c118822f040e))))))) (q (q (q (q (q (w 0xcb41d883c915f6 0x1b40ab815515ea 0x20540118af31266 0x17ac244884b0f46) (w 0x8e56e89350bde 0x17e02f806313f5 0x1b608580bd0265 0x155a196c49b0acd)) (q (w 0xe3428a44cf89e2 0xdac23b44d58a22 0x13c608c814886d7 0x22222e9c5350a21) (w 0xe7232cc5f70bfa 0x1a0e41888750646 0x13542888c2b05b1 0x22862d787d88ddf))) (q (q (w 0x7960f286090c75 0x21a4008800d0ce5 0x44006879691cb 0x20c0a649179006) (w 0x47c4c4493381be 0xeec2ad87f0926f 0x1ba41cc493d8762 0x26262f7846b0dd3)) (q (w 0x279e1d883bb1859 0x8b411580531685 0x27ee1ad880693df 0x1fda547c013122d) (w 0x2aa254ac4830bd2 0x171a552c4831662 0xe3c2a14aef8e02 0x5da2a1c5590aba)))) (q (q (q (w 0x2bfa581c07d0106 0x7041154b058d86 0x22fc3574b31838a 0x2ece1708b829687) (w 0x309611881eb1431 0x53a350c53d0d41 0x29cc16c4c2b8106 0x16cc3324c2d83d2)) (q (w 0x3fc488814a986b 0x257407080df01ba 0x24ca07fc2ef05e2 0x229c3ef8abd02aa) (w 0x244607f82ef05da 0x8c24aec5e90b3d 0x3843d74c398346 0x14d44df4c3f9222))) (q (q (w 0x60458245358302 0xf8450f839c9883 0x1ff440588050646 0xd6c2da85af0b66) (w 0x1fec3ff8c41100e 0x4242f7811d023e 0x2444044807d00d6 0x5d417680ff187e)) (q (w 0x287e61f808300fa 0x1f745bb853f0bc9 0x40c21c834b057a 0xa645c280cb0b42) (w 0x1f643b787db0302 0x31060a180210b5e 0x38415882ad0bda 0x232c3e68911056a))))) (q (q (q (w 0x46408e81211376 0x287c17880ff11c6 0x232e48880e10f5e 0x287e08e88030025) (w 0x298407080830f5d 0x24842364c4385e2 0x54180835b0cce 0xf84044879d15fe)) (q (w 0x264c2d786730462 0x1e84621816d02ce 0x245c09081250b6a 0x17b44658a61143e) (w 0xbc417682990bde 0xac415680ff0212 0x310c0b448cb9222 0x245e02c82ed143e))) (q (w 0x7a43e68c41187d 0xbc42f681250232 0xac4465891701c2 0x3fc48882ad056a) (w 0x20c53d4a1f8016 0x287c47181eb0346 0x244415682b1122e 0x50fc8cb01fe)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(17,119861129502807),(25,1040440927074992270),(27,16617053857904989653505839888341221385),(28,133604085973038),(29,1769625),(30,119309225943094),(31,900821640501395593),(35,6775141880085588885621298107613254),(37,60154260313955814260865013033078472780),(47,16616688715103144019930474951534026758),(52,61661120465599488792330378),(54,10478165015062468829203),(56,100949106390483070995275783),(58,10335953035),(61,1035947225669755014),(76,38690090848697359949873208),(77,896316392680513670),(97,3514711),(99,4949445266094360177438531419046034),(100,7822140149515227955340),(108,95663820357678),(109,8486466158589753508040),(127,101715161587775),(128,819754099772031030),(158,136355885244596),(159,2089323418942223355135155673251865),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194621209362531),(197,87971467477131),(201,9298249004114326233178),(203,10846928735012546469894),(204,10847144907794660253702),(212,136904500175008),(213,2564878375396853967686837950728964239877324935),(214,1035923583082487942),(215,1035927981128999046),(216,16711868624),(222,15975348772982795583496),(231,1121528814205984976),(241,145657469730894100294040714567449183404038),(242,1338782648789837784812605715595270),(243,10994736874783114616842),(252,837765199746654346),(253,1053944579064430763),(254,1053937981860438154),(255,1053944578930204810),(258,1878060421261639692),(265,797222905616375946),(294,11289668611578937106450),(296,139100838830253),(297,16979992749),(299,1094477526070542490),(301,837769598330101906),(302,1089971177462849682),(305,15385107005820423782420),(306,102816753819802),(308,125358017085593),(315,73146911988719982226849931),(317,1117010369560838344),(349,136351858475160),(350,316950433453550337364429570077),(356,94904920018759747295854618),(377,2332732148481149351820365128089626),(389,1310809),(390,14794739153262386675778),(402,846851935645522180025751257095),(404,247614002861602096447494873094),(405,8671005660219421343883),(406,13651113095330943262770),(407,532377088673105276788441964678),(420,1049465171377447046),(421,125358889861273),(424,9150422825756194070571),(432,4722929494952654798910),(433,1630361895557636173),(436,9187460451084606201951),(437,129207314784410),(445,896316391606640786),(448,503637179181652529255754080857739783372866),(449,12322848430735546228806),(452,126941195970631135958482956),(473,139104933011692),(475,826976288808761382545797021775),(493,918844286824349742),(497,14942313105852063088706),(500,12470404365078758055954),(502,626472622171585122908373622984),(510,4464621029226829242393),(512,8043744287073070301279),(522,299616552599009877521965965362),(525,1135024761694109782),(534,76171292834334579537576138),(536,1085497266528559277),(538,13651113095330338922551),(567,8670956117324985647150),(587,1026935627898421401),(590,194620672491619),(591,194621209395299),(592,16242262243),(593,1616856045618741330),(594,15705358563),(595,15302680791),(596,1067481768574460076),(615,1121528814205796553),(618,129207784546474),(624,20106703344301110340738612848971055138),(628,13960290503),(629,7302553858654636807934968194465862),(632,102815075901590),(634,1080992019110232232),(635,5111781311226121239412233716981960),(636,1117024664621220008),(638,114852675792886373519482923),(644,98416425296010),(659,20771479616325677961960456857401491490),(660,126034686140896751493816337),(662,2271899778577775247328590166507564),(663,13429788193594314162220),(666,74962293205222904917500072),(672,1080994218401956012),(673,9298244509318241452204),(674,1135039063399170220),(689,24763949112),(694,316950433268988321034756644893),(709,921139219441970303187357958226),(711,9003074077343450366047),(719,1135043461982863540),(720,1117027414004367540),(745,1085496717980573866),(746,100616052613262),(760,237503102304318),(767,14351864145614343323654),(768,459414444951658547),(769,14499438098204019736582),(770,14647012050793696149510),(771,14315123789751604543522),(772,14942159955973048975366),(773,15089733908562725388294),(774,100616052523143),(775,427872754617073686),(776,15906570445),(777,24764219454),(778,12654745688531666354198),(779,3547451),(780,139104664518837),(781,3481873),(782,3547409),(783,3449113),(784,1035945575999660166),(785,3547417),(788,3416349),(789,3547421),(790,14499591230488700059682),(791,14499591248083033849922),(792,3187043),(793,120410416038027),(796,3219763),(798,14647165200672710262850),(799,427872754080202766),(800,2744623),(801,316946806048744553038152515598),(802,3186995),(803,80273610948675),(804,14757656497436332810258),(805,80273610948709),(806,1035947775424774239),(808,233105055793214),(811,3547447),(812,16913399937),(813,3416379),(815,32644945066127222806798362),(816,1562783159517790234),(817,2332732148481149351820365128089614),(818,1035908187906162790),(824,576522881690370110),(825,1089951383434608754),(826,1445712661903589414),(827,1080944184179867760),(828,702641815480746012),(829,1116972981198831736),(830,129207314636939),(831,15052993570294320398402),(832,119859049332826),(833,6774919088359350094984720541106190),(836,1657391190909968464),(837,70730683825120790760251596),(840,113809252540462),(841,114363102478471),(843,3187027),(846,1117027414004408500),(848,76473708761179824573505709),(850,13208413754460270772294),(852,16711975139),(853,3416411),(856,3514715),(858,64685206127272410331078795),(859,8634008574435555172495),(860,1544791853705740358),(863,3383655),(865,15302680759),(866,13872496542763753201752),(870,1544798451580813394),(871,38689611206327096018714680),(872,3416427),(874,264948790558054204299589271594),(878,9297942706013082640430),(879,1657439569958543463),(881,3121521),(883,8671005660219488985293),(884,12802463769505168965646),(886,1310801),(887,76171182131347188388020378),(888,35063092006408789468790858),(893,37783396492987540009639992),(894,5111781311226121239412233716990152),(896,1697927436652413036),(897,3088753),(898,38690090848697359413002296),(900,6715407537944660877366),(902,8412526043962317013138),(903,8634058125577939419334),(905,2974039),(906,316944992291134308760995618878),(907,9298244509318241714380),(909,4722789855323438333978),(910,29059186750),(911,1053937981860438171),(912,1396182408629731366),(913,8486322025257252348046),(914,2596448045819939095722619451408464),(915,1135011022027186332),(921,963883579619401744),(933,684627416971264024),(950,1139547061408858324),(967,71032878431571747421151432),(969,232760233695066539720165605402),(971,837749804301860922),(972,1053958323832209555),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(980,1445725856714293328),(981,7822338331537795268742),(983,10268885134),(985,69521315265630145689002184),(987,1139544862251368652),(988,3039579),(990,16617114724944771795730637837180223498),(992,1135006073687965820),(1096,196819561537603),(1097,1026940026280878283),(1098,113813011112078),(1099,2941249),(1100,846779546565034131),(1101,3547457),(1102,203967997395000),(1103,3449209),(1104,100616991817774),(1105,129207314825421),(1106,3383599),(1107,12215238719),(1108,124806851911818),(1109,986405980031090827),(1110,227057741840443),(1111,227057741840446),(1112,316949224343254281396377288766),(1113,74962293209726508034818248),(1114,13892788359),(1115,3383611),(1116,576522881690370107),(1117,544999332492329016),(1118,3481959),(1119,1914086473058533414),(1120,4722645736836022222886),(1121,8053899350),(1122,129207314825423),(1123,8412692695292820635790),(1124,3023183),(1125,101716235329599),(1126,15680308985535077670929),(1127,20335034430),(1128,8590704702),(1129,8590704699),(1130,1058448728514674830),(1131,11142297325370740170794),(1132,576494840318345230),(1133,113810192146567),(1134,12483739711),(1135,11142315339769518088206),(1136,102266258841646),(1137,12483674175),(1138,8929034874177625145458),(1139,10067517582),(1140,118209782169742),(1141,2170465435547780508135207559380998),(1142,38690090848700109802897464),(1143,38690090848700109735788600),(1144,37783396483988588098945080),(1145,226507985764408),(1146,70375052918840),(1147,139104596893867),(1148,2629947),(1149,4722645738485893709866),(1150,1139543212648366288),(1151,279253966913847318),(1152,125359023718554),(1153,1139543212648317130),(1154,114362699481241),(1155,6457081086411386044494),(1156,113811198836890),(1157,963850593868234838),(1158,7895994673756424421462),(1159,52230762151962),(1160,101717040635967),(1161,21475885115),(1162,3481935),(1163,453140462386782008187687215167),(1164,3514703),(1165,3449143),(1166,209465555533880),(1167,38690238422652149119541277),(1168,3383643),(1169,3121499),(1170,21475885103),(1171,1135026967227105375),(1172,1134987379708313724),(1173,2028448957264014187371642338213922),(1174,1040449725382910154),(1175,230906032537662),(1176,125358218412185),(1177,96218006102151),(1178,119861129502799),(1179,120407261913235),(1180,8412679155903011405902),(1181,963858291455942747),(1182,71333338764784021524627473),(1183,968387732895359118),(1184,125358554357967),(1185,981902378725531702),(1186,125908712865887),(1187,132505044336775),(1188,963855541401804879),(1189,3383607),(1190,29059186747),(1191,34760122474550209836146710),(1192,9150269659933791535126),(1193,2072805),(1194,9335038908926667669664),(1195,3449175),(1196,3383639),(1197,3088727),(1198,9150688575525389566132),(1199,8043744266731232739423),(1200,819735405792378934),(1201,544999332492328985),(1202,3547439),(1203,1544768760202969102),(1204,2810191),(1205,2028466290842674116885172300431366),(1206,1117010361103884343),(1207,1117010367546572857),(1208,3416445),(1209,427874403951722522),(1210,576494841123717146),(1211,2810177),(1212,113811198787734),(1213,113812004143243),(1214,113811266068650),(1215,14315123807345938333762),(1216,27918336062),(1217,824254950485975182),(1218,427872204525608982),(1219,96218006110347),(1220,227808473242741080245412249614),(1221,12550611091),(1222,28723642430),(1223,120409073827982),(1224,78624410157102),(1225,102814740168794),(1226,1058448728581857446),(1227,102816082477195),(1228,4243179011357081280534),(1229,8707921672962785788108),(1230,1062978718233223343),(1231,1094504467595583658),(1232,576494840318312462),(1233,3383631),(1234,2842967),(1235,284754622187009192525403045914),(1236,136353804197974),(1237,23018848312),(1238,1135022013384884302),(1239,23287824446),(1240,1544791853705510950),(1241,2941263),(1242,1040432130981970062),(1243,1135011021960085660),(1244,8929260079443331440723),(1245,783706608773414958),(1246,932347939015483531),(1247,74962293209726508034556072),(1248,132505715417264),(1249,3481969),(1250,139103993151661),(1251,1135039063399211180),(1252,3383659),(1253,309521584070648513799190675530),(1254,129207314800794),(1255,2535600816102068336287974356025400),(1256,127007553347719),(1257,1860020734924242970),(1258,25300820024),(1259,3800457151938784780302),(1260,3449203),(1261,3039547),(1262,21475614776),(1263,3383667),(1264,3039553),(1265,76171219020309195453202601),(1266,833263249520951440),(1267,71333486338736611201073169),(1268,4722929496600915460152),(1269,968387732895285383),(1270,12655042961844489355320),(1271,792729753094414482),(1272,14429339750),(1273,7651246166),(1274,120409073909902),(1275,8053997654),(1276,2028448957264014187361744988487686),(1277,8633913946059842347066),(1278,8389378110),(1279,13873000952519625441336),(1280,113643749955256794804297784),(1281,1053937981860438159),(1282,3416435),(1283,7651115062),(1284,481937390890770446),(1285,8486466158039661658246),(1286,14698102867),(1287,936862532081139847),(1288,14698045582),(1289,13651153631026661179442),(1290,427872203720302614),(1291,1135011021960126620),(1292,8633913992245169733770),(1293,38690238458685343916343325),(1294,752184157274570807),(1295,101715094331455),(1296,136349642858551),(1297,576494841123651610),(1298,427874403951656986),(1299,14698561723),(1300,914333540640047243),(1301,1085492868750647503),(1302,14020102025499160502364),(1303,113257751429198),(1304,87970997739655),(1305,10335928343),(1306,16242229475),(1307,113810192121991),(1308,129207784136843),(1309,129207783759915),(1310,1414224295399743514),(1311,1058466322848465038),(1312,129207784038539),(1313,309521584070567438007828676663),(1314,113643749955255696299327544),(1315,1139543212648317098),(1316,4722929494952654798907),(1317,16980476021),(1318,96216797241383),(1319,896313094615187591),(1320,1058448728581857422),(1321,202868485767224),(1322,4243179011357148635162),(1323,510087515479367775317572116506),(1324,139104597450987),(1325,16710811702),(1326,28455206974),(1327,596758433233332617564522004536),(1328,810743601982406702),(1329,932339692342608022),(1330,116009215410323),(1331,4612231017210124419128),(1332,16979501165),(1333,916185046192895401651203825762),(1334,3481963),(1335,16980476085),(1336,130303873360014),(1337,103915594293390),(1338,139099966382222),(1339,96218677321870),(1340,8043618171440365387911),(1341,8633913992245169840270),(1342,11585073226335566356506),(1343,76473745650166571388731592),(1344,98416425255046),(1345,133605361361098),(1346,1103514963975757970),(1347,1085481323139809415),(1348,1508765255978467402),(1349,14697455643),(1350,65977879126102),(1351,8412553066109837049914),(1352,1044962122311188519),(1353,579425458483194356599268393094),(1354,71333560152741101678542877),(1355,2332744531810993868252225357930575),(1356,2028463815567242959403672777801746),(1357,9298086821201158496334),(1358,16175005903),(1359,76473450461714700194660496),(1360,720658409791799342),(1361,8080511659036887793722),(1362,38690238422652148850819101),(1363,113643491664804369251631160),(1364,14020102025498623565916),(1365,102816283836459),(1366,76169226528751006384357530),(1367,113810661916807),(1368,13577380167729594327120),(1369,3449191),(1370,114363102478511),(1371,125358889951436),(1372,1704093),(1373,136904500256972),(1374,842273196279382070),(1375,1116994424494465176),(1376,113643749955257344492765209),(1377,102815746965555),(1378,1914089222441615402),(1379,113813011087535),(1380,13577744960948678787176),(1381,125908712800351),(1382,316950432973840416405763801162),(1383,3122240455364105195389349438561857214248787978),(1384,16616688732438838669006218255830958086),(1385,1117012568180719711),(1386,8043708237934213775455),(1387,132506453704913),(1388,981897980679020598),(1389,981897978665754648),(1390,119861130412127),(1391,125908444364895),(1392,7896134285344537362527),(1393,1646752),(1394,139104060383445),(1395,1053959974374162527),(1396,963883581632667694),(1397,1080981572138434655),(1398,139104932954325),(1399,38690238458685894813351992),(1400,8043744272225300602907),(1401,981902378188660782),(1402,981902376712265752),(1403,116009685147786),(1404,2744641),(1405,1080983771698561119),(1406,7896156823134823178374),(1407,8670987648019868237962),(1408,1058466322915647686),(1409,99517547561103),(1410,71032804599555056316268682),(1411,1053962723422486732),(1412,175930249560120),(1413,120409141239986),(1414,7505387856700126030729720984199195),(1415,13356005721448725102666),(1416,1441222257623416857),(1417,134702725243050),(1418,114363102093451),(1419,1139539913509281994),(1420,120407261945998),(1421,120410617815245),(1422,4612231017210124419097),(1423,139104530301141),(1424,1035925232752582790),(1425,16174932128),(1426,14698561611),(1427,12359741918334014865482),(1428,14056842373115293614106),(1429,14697521227),(1430,1139547061408858329),(1431,29059186744),(1432,101716571013289),(1433,69521130771167260804972683),(1434,4746653365566915466453483746058440),(1435,14698496187),(1436,14698373195),(1437,824254399454986286),(1438,579425458483194356600140841094),(1439,76171182131347190535807180),(1440,4722875446807511941176),(1441,1562805702123634726),(1442,8596759261228730662968),(1443,76473450479738995181469900),(1444,74962293209725407650775240),(1445,8633859902864313901102),(1446,132506990485703),(1447,4722645736285662289942),(1448,1067481768373346442),(1449,916177787583101432530488442964),(1450,1117027414004367539),(1451,76473192009122789901680778),(1452,1053953924913266859),(1453,1089975025887764626),(1454,8929066404872709161106),(1455,1139543212648243401),(1456,93696215411453015573602326),(1457,1089991520709935306),(1458,1090000317138518221),(1459,132506453704864),(1460,846785747288966696202599587919),(1461,76171182131347189529133243),(1462,132506453729440),(1463,1666447868389384242),(1464,8634062628077853425802),(1465,73148646149317541506957516),(1466,13577380161131920351249),(1467,76471531802160004332847150),(1468,9187564045425740382425),(1469,1139539913509396685),(1470,139103993028781),(1471,139104597008565),(1472,139104932552885),(1473,8929070911221921120426),(1474,117109666349102),(1475,846779546028163211),(1476,136128400889713847613745612530154444308486),(1477,130306826453197),(1478,1139544862318100653),(1479,623994928667413969166757707983),(1480,8929282597998942666959),(1481,8486479672687237652682),(1482,1058466323519676623),(1483,139104597156043),(1484,8929210537655790067917),(1485,8670987639222433071242),(1486,1103511116020621519),(1487,9335174027361922941128),(1488,76473708765686172980248776),(1489,936862535503929483),(1490,93695994050526330485137446),(1491,13208413748962376736809),(1492,114363101986891),(1493,1049453076279804105),(1494,1058460275534053515),(1495,1085495067505434827),(1496,9335137998015148269772),(1497,76473487157030168680571050),(1498,113812742340747),(1499,851282596369686674),(1500,9298244509318241714379),(1501,1094477525197996179),(1502,1630397080533745738),(1503,120410818691219),(1504,3039575),(1505,4722888963654916128830),(1506,1139547061408899277),(1507,1080994218402029740),(1508,936862535436583047),(1509,103367400751576146292432918),(1510,103367400751576146292432966),(1511,100616052621459),(1512,232760536037201907819716591638),(1513,9187568540228267966666),(1514,76473450403172853042766025),(1515,139104597401805),(1516,7584071742),(1517,819741454247182390),(1518,10537353366),(1519,1139544312226742453),(1520,1139544862318469329),(1521,2974031),(1522,9335174030109963845837),(1523,8634062634125771784396),(1524,1116992766971658265),(1525,1121521666105155791),(1526,1058448728716075162),(1527,22482518072),(1528,175930451370009),(1529,20771641885508748347590385332159676450),(1530,1058448728715903115),(1531,120410617757883),(1532,614092012594657280801826586802),(1533,102816485294234),(1534,788210208669253766),(1535,23019388984),(1536,427889797047304217),(1537,72846451542859436610936974),(1538,118208238665875),(1539,8486322025257252274310),(1540,139104596959411),(1541,14698496147),(1542,10537353358),(1543,12550643854),(1544,120411087610010),(1545,114363102445743),(1546,1612398074918617126),(1547,70730204160225930346872970),(1548,1666447868322136114),(1549,17115838850114959986196219847254360074),(1550,13651113095330943262802),(1551,13651113095329265180727),(1552,3800457151938784780310),(1553,38689574110155523683115046),(1554,6862977020473640075402),(1555,15369633904),(1556,11843088949288446083110),(1557,96217603424391),(1558,842269349196808334),(1559,120410684416142),(1560,14698496157),(1561,963870935705796694),(1562,824239005419749478),(1563,963870386017198219),(1564,824254950485901447),(1565,76171219020321291960393870),(1566,72846267097940547285344390),(1570,139101979771053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c471828d1849 0x16448882ad0562 0x203a146c0ff1196 0x279c47b89890906) (w 0x1fec1ad85af12ba 0x1ac03c80890e62 0x201c3b987ff051a 0x1e5c0f58115023e)) (q (w 0x16408482ed11c6 0x245c10582070412 0x244415682b50562 0xa3650f88cb01fe) (w 0xa3408e81e91375 0xab41788917143e 0x232c02c89110562 0x2b5c2ae40ff81fe))) (q (q (w 0xab62988558851b 0xe5a158c0d5159d 0x29ec0a542b586b6 0x24461ad83989197) (w 0x245e24984390b95 0x30124c4c5b511b9 0x169c15d49e7823a 0x30aa50fc5b501fe)) (q (w 0xfdc23a4c0581d6 0x7c40928c0502d2 0x30fe1788a60980b 0x53a620c12505b1) (w 0xe72621c0eb0052 0x20ca593c5ef164e 0x15fc43f4a9b9536 0x1d142bf8740988f)))) (q (q (q (w 0x52c02a82d89893 0x97416d4c4b8242 0x52c28482d6989b 0x7cc57f45099896) (w 0x313e17787ec9897 0x3146177803d0925 0x16da629c5ab17f1 0xe4424a4c5589ae)) (q (w 0x4ee053813b00d2 0x1fca1c8ca6508e9 0x16ac2524a6585de 0x316613885e698af) (w 0x124a614cc2905f1 0xf4c18d4c5b88ae 0xac11743cf879e 0x7ac2e943d3804a))) (q (q (w 0x31762fa854a83d7 0xaac15184450a4d 0xaae26d854a8547 0x317e20e8969072d) (w 0x1866298861914b1 0x17962cc82dd0bc9 0x165c630cad70921 0x31961ad846a98c7)) (q (w 0x13124d9c9b30989 0x77c28044a38946 0x1906320821e98cf 0xeaa322c6450c0d) (w 0x5fc1744c6986da 0x22fc32842e785ce 0x3fc08242e98936 0x20342208750820b))))) (q (q (q (q (w 0x1f6c22087ca8ca3 0x1f0c3a685a90b6a 0x1d3c2da8756917f 0x1fd4220874e98d7) (w 0x22403c83d698db 0x13e61a784f898df 0x31c63a584410cf5 0x20c07481a30061)) (q (w 0xc4418a83d698e7 0x47c091816698eb 0x31e602a822a98ef 0x8ba197c081065d) (w 0x2f042b54c7998f2 0x8ba5e0c3e11796 0x30ea0e1c1c90386 0xde444a4c3b861e))) (q (q (w 0x89c16d4c7b861e 0x39412a814f18fb 0x126c5a1846c98ff 0x59a5a1c5ef06b6) (w 0x53c640c121023a 0x321617787e49907 0x321e06e80df12c1 0x1b0a354c4b50d51)) (q (w 0x12d425346c3896a 0x8e2098022894f 0xf2254c2110951 0x3b4619403d85de) (w 0x26e017809a9867 0x244a643c0e1190d 0x17d45584c898bee 0x1c36009870c9563)))) (q (q (q (w 0x28b21e3c3c7099d 0x17d455444cf8be6 0x2aa62448bca945b 0xeda350c1810d41) (w 0x122c5b443b78916 0x2f2e1a68bd496d3 0xaf25eac5f90555 0x169c5a442bd8be6)) (q (w 0x288e1768a229917 0x2922197c009065d 0x5840f24a498bfa 0x14d60bc853483cb) (w 0x22c21c8c11f0721 0x123419248b18bf2 0x1ece18787b2864b 0x247a50dc5f31435))) (q (q (w 0x17dc4f4491f8bea 0x17d62fa88b893d3 0xbca293c4b10a4d 0x12243c942f38916) (w 0x22e62448bd08f27 0x23625e8c4af17e5 0xbbc5a748d985e2 0x2fce0af8c1a969f)) (q (w 0x2a92270c4af09c1 0x123462f4aa58bfa 0x2f4e2278bd29837 0x297a62fc2f10131) (w 0x17ec5884a5f8bf6 0x2f362448bcc991b 0x2492647c5f71445 0x3c13b49258bee)))))) (q (q (q (q (q (w 0x1c56245871484ef 0x198a4d3c489134d 0x22460b4663891a 0x234e2fb88d2982f) (w 0x317a54bc48d152d 0x15c45aa4c5f8bfa 0x2a3e4018a8e8ae3 0x28ca5aac9e9101d)) (q (w 0x2453c4a3380d6 0x147428d892a94f3 0x31e410581fe9923 0x1af424f420b8456) (w 0x2ad461e8ac6893f 0x12dc25c8558987b 0x20dc191887a9927 0x5ec2d981ac992b))) (q (q (w 0x325e08a8bce835b 0x326660b8c7b0675 0xc8c26d89ed0845 0x223a4f6c5ef0bda) (w 0x124264dc87b09b6 0x3276188831507ae 0x7e264fc0e10291 0x3286288850f00ba)) (q (w 0x2ff2543c085150d 0x25e2651c0e501d2 0x22458a805d1306 0xdb450c4ca5956a) (w 0x32a61f08792994f 0x283a473c07911cd 0x13542a24a0f810e 0x136c44545458a22)))) (q (q (q (w 0xb942f34cab90ee 0x68c0748296995b 0x44009867a995f 0x2122658c86d001a) (w 0x1412659c8450afe 0xf842b24cb586b6 0x32e60aa88be996f 0x2e3629e895d1719)) (q (w 0xca265dc4db16e9 0x110c15143298886 0x21a42bf88708547 0x15fc4724cbd90da) (w 0x44009867b1252 0x20ca65fccbd001a 0x2212660c7410776 0x215a661c8890afe))) (q (q (w 0x175a662c7890906 0x293c1d74cc789b2 0x15fc3fa4a4f810e 0x315c2bd4cc98fe6) (w 0x31b663687e498af 0xd3e27a834f1755 0x171a27ac48f1725 0x2fc02f4bab89b6)) (q (w 0x4ce09a8133017a 0x1b8e51686e31561 0x2aa2665c9c31561 0x11642484ccd8882) (w 0x17a45e385a0999f 0x2ca42674bc78bce 0x2ca61f085ef0906 0x1442128c251178d))))) (q (q (q (q (w 0xc025e3c5450422 0x91c13f4cd18cce 0x335616e82d699a7 0x19c62f785eb0ce1) (w 0x335e07280e90e95 0x3366009800d02d1 0x4c008800d0f39 0x6443f14cdb9056)) (q (w 0x238406c4cdd905a 0x197e176865e91c3 0x20ca66fc247100d 0xbb45d24ce180e6) (w 0x9c0ff822c974b 0x24443f14ce38012 0x1b4428149118fde 0x4c006866499cb))) (q (q (w 0x2392673c85d0022 0x64443c48e58026 0xbb438d4ce98fea 0x294e5298bd48e37) (w 0x79a33ac67505f1 0xbb416182c50092 0x307e1f08c1e83cf 0x33ae2fe85fb110d)) (q (w 0x336a676c29d11e9 0xe6a15bc2b70572 0x55448242b98646 0x2afe0bf8abe920b) (w 0x3222330c66108d5 0x52238cc7191136 0x2240a64cef9866 0x14240a44cf181c2)))) (q (q (q (w 0x33ce1b985148a13 0x66267ac96f05f5 0x2e9400e81e702de 0x22dc4a58cd3048e) (w 0x2114659843482df 0x11742028a9883cf 0x1916322824c886b 0x141254cc0790295)) (q (w 0x22dc4e482c71516 0x33de1b689469517 0x33e611b82330f41 0x33ee4598b4d0759) (w 0x15aa67ec0871215 0x18ec0b743e987d2 0x12602486090c6e 0x1bf438b83531539))) (q (q (w 0x176441e83c90f66 0x231c1b78cfc82df 0x1ecc18d83471726 0x2504248863b907a) (w 0x15f462b83f907e2 0x210c28c84db15de 0x17dc41e884702de 0x25ba0b7c83f09f6)) (q (w 0x24742ed46fd8b46 0x2bbe1d88a48923b 0x33f60848c0d15e1 0x7441188a770135) (w 0x25e267fccfd058e 0xb140678d018212 0xbb44a588b719a6 0x5444834d03848e))))))) (q (q (q (q (q (q (w 0x293a483c10915e2 0x31a461e850f0aa6 0x122682c08906da 0xb14161809f003a) (w 0x252c45b8cd3174a 0x91c17682fb0cce 0x304c6348cfe803b 0x17d2024c08905da)) (q (w 0xec41e4884309b6 0xbec33388b70092 0x12641f85f705da 0x301c004802f182d) (w 0x33f416381d10462 0xbb445b816f0beb 0x12442085a30112 0xbb4479855f13ee))) (q (q (w 0x11d2024c7fd0bee 0x242c4a4816f87f2 0x199c457808300fa 0x19fa67fc5f705f6) (w 0x14ac5678443088a 0x182c2ff8607040a 0x25440ca818d00be 0xb04086814f019e)) (q (w 0x19ac30f86690212 0x8fc17685f705f6 0x15f4063418d848a 0x17a063c4391176) (w 0x2ec24c8131174e 0xfc42ca84110af6 0x47c06a80c718c2 0x8cc0a782810f42)))) (q (q (q (w 0x8b43918187037e 0x63416381d10462 0x1d5c15d877905ce 0x55c0aa81530e6a) (w 0x1e7c41e883b1026 0x157c4fb85a30bb2 0x18a435f88b71296 0x22bc56e8cff0cd2)) (q (w 0x20942fb82fb0cce 0x8fc176883f0092 0x31e3f287fd048a 0x52c39181091479) (w 0x53a0c6c2ed029a 0xb14067823f8212 0x33fc0c680c704fe 0x2b7445b894b104a))) (q (q (w 0xbb417d8667115e 0x1243f287fd0bee 0x1e40ab818c818f 0x210c26d8b750e6a) (w 0x19b445b89c3018e 0x17dc17682fb0cce 0x124412883f0ffa 0x242a024c55f13ee)) (q (w 0x232c391802b00b2 0x1bf402440c7815a 0x154c24840498b56 0x2d942888bc71576) (w 0x30620c6c5d9107a 0xaee42084750936 0xaec115818d0b6d 0x2b740c3810903a2))))) (q (q (q (q (w 0x340c5d282c50586 0x252c45b89df115e 0x17dc17682fb0cce 0x20fc3f28845048e) (w 0x3744af418d946a 0xcac38d88b50f5e 0xaee1ca8089120e 0xaec160cadd11a5)) (q (w 0x34145c742bb8bee 0x55449b42e7946a 0x14ae041807d1216 0x55449989490295) (w 0xb9c412852b11a6 0x2a4a15dc5d90576 0x234c0aa88b506d2 0xb063fe82c10112))) (q (q (w 0x5543d780c70295 0x91c15d82c10a56 0x63414d8757108a 0x6344b787e50ffa) (w 0x13f40f340c78ffa 0x22dc4ef89710586 0x7417d86670cd2 0x17dc176879f1026)) (q (w 0x176420d8845048e 0x12f410b88c3053a 0x1ff43f28049018e 0x2b7404485f4803b) (w 0x12617688b7115e 0x2e62063c3c10f65 0x1f4540418d862a 0x79e49981490296)))) (q (q (q (w 0x5540f3810912e9 0x17dc00e823d05da 0x2dc23a41e78ffa 0x53c041807d1216) (w 0xbb4578827f019e 0x3ba15dc109047a 0x5240a580af0106 0xb1408482bb02a6)) (q (w 0xbec333894b116e 0xbb40f387570536 0x17dc00e823d0fca 0x15f44ff401d8ffa) (w 0x178c2ac884712de 0x22b43fe41e78766 0xaee3fe89130cce 0x24e2160c2ed0be1))) (q (q (w 0x270c2a6883d0776 0xbfc11a866d0e6a 0x145c108896f0f42 0x179c2f4858d0b26) (w 0x164456b42358bfa 0x171c534854a85cf 0x211a20dc4db06d3 0x61c11544fd8b46)) (q (w 0xe3c1a5452b83a2 0x17ec62d88468a97 0x11d42be8b6e8b2b 0x15c48545f58bce) (w 0x30c449b8b191266 0xb043fe460782a2 0x54430388391276 0xb063fe82ed0e3a)))))) (q (q (q (q (q (w 0x136c62b8a591085 0x11642e585910812 0x168c21c883f108e 0x54c2498ae30b56) (w 0xa6c17d866b113e 0x91c42282c10eae 0x1f943fe82ed047a 0x2432303c01d1092)) (q (w 0x3760a4814b01ba 0xbb4162810917b9 0x1ff4176827f019e 0x199c4a588b70fca) (w 0xb043ab829b05f6 0x1f943fe82ed0c0e 0x181e22784928583 0x211c421815316ce))) (q (q (w 0xb0441e85fb0bfa 0x210c2a984948583 0x20fc28b88470556 0x21242d585e30b46) (w 0x244c33689c3003a 0xb0417282750ffa 0xbb453e46fd841a 0x1ecc37e88448f67)) (q (w 0x1f944898667116e 0x8dc42146fd8ffa 0x84411a87a11197 0x1bf42f385e90b26) (w 0x37408487b3108a 0x21243f282ed1266 0x199c45b8155003a 0x5542ca87fd1226)))) (q (q (q (w 0x125422883ce846b 0x30dc1bb45958926 0x78a37ec477029e 0xb1c00b824503b6) (w 0x1bf40848949058a 0x2c0c31d84e3104a 0x12421c83f90b96 0x210462b84910812)) (q (w 0x14c42a9853b0576 0x211c28b82ab1086 0x16ac2d185e3107e 0x21243cf883b1026) (w 0x227c33388b7003a 0xbdc33689c30cd6 0x1d5c17687e50536 0x9d412f87fd046a))) (q (q (w 0x83416082e504ce 0xe3429883768093 0x178c23b823b00fa 0x2bc406788e7029e) (w 0x1ecc6818cd30212 0x5ec13a8049108a 0x74424820d05ca 0xbdc33388b71296)) (q (w 0x1d5c17687e50536 0x1263fe82c1046a 0x211c3d082ab1195 0x16342c985170422) (w 0x16ac2f385e9107e 0x4242fa8af083b7 0x76c42282470f66 0x22dc00e88490092))))) (q (q (q (q (w 0x19b44e1866713be 0xbb43f2829b05ee 0x1ff416082350eae 0x4245358af08093) (w 0x20fc42287b30936 0x272445b85a50b46 0x1e8430c884113be 0x211c4218233046e)) (q (w 0x2bf20edc5fb0bfa 0x5240a58475004a 0x1220f1c10915e2 0x199c00e884903b6) (w 0xbb43f2829b05ee 0x1ff416082350eae 0xb940bd81ae8093 0x76e10a820b19c6))) (q (q (w 0x7442481e70a62 0x13f20f3c0490582 0x20fc0f388430836 0x227c00e88490b56) (w 0xbec33689c30cd6 0x1f940aa87570536 0xb0a11ac7fd05da 0x21141238ba50a56)) (q (w 0x199c4a588b7046a 0x5543ab829b05f6 0x1243fe87e505da 0x168c44d8cf4846b) (w 0x1ff417681e70e16 0x227c48b41e78b56 0x25bc26d82fb0cd6 0x79c42185a3108e)))) (q (q (q (w 0x1ff417685ab107e 0x252449c41e7846a 0x24cc06e81090e36 0x295438d40dd907a) (w 0x3743ab81e30536 0x8d40f38845048e 0x78e3fe82c10fca 0x171c26d8c611085)) (q (w 0xbec21c866b113e 0x1634423896f1176 0x179c41f857d0b22 0x2124176883d0b56) (w 0x79e0f187fd003a 0x1ecc56e81090be9 0x22dc4ef88af1a06 0x91c17682fb0cce))) (q (q (w 0x1d5c0aa80dc846b 0x211412382350536 0x21243f281e303ce 0x156206ec7fd003a) (w 0x76a0f1c5e10b9a 0x16940f185e314b2 0x78e10482e483b7 0x179c2cb85cf18c1)) (q (w 0x17f4423884303b6 0x74424883d0bf6 0x7606e80490582 0x1eca024c5f91755) (w 0x234c42440dd8cb6 0x64446141db8ffa 0x8d60aa8c5a83cf 0x2e9a15dc29b0eae)))))))) (q (q (q (q (q (q (q (w 0x914568860b093e 0x87e00c821e8583 0x5c424e85830acd 0x14c42ad441b8d76) (w 0xb0410f8280893f 0x74c452894b0d7e 0xbe4460866703ba 0xbb43cf883b1026)) (q (w 0xbb461181910bf6 0x30a210fc1910bf6 0x91c10f42c185da 0x87e0c885fb0582) (w 0x13f60ab83d50929 0x211c4b7821f0c01 0x1ff43f2801d0f96 0x182420d89f28a57))) (q (q (w 0xb0c04f81dd03a6 0x22dc4ef827f058a 0x204c17c86671296 0x87c176879f1076) (w 0x17ec1608189031e 0x6240ef88fa8313 0x25bc2fd82ed0a56 0x1f9400e87cb108e)) (q (w 0x54c59141898ffa 0x152c596421f95ba 0x622160c4950926 0x79c5d242f98b46) (w 0xbb417b86671296 0xaec3f287cb0b72 0x1f943fe82f9108a 0x236200ec189003a)))) (q (q (q (w 0x77c161418983be 0xaee24d856a83cf 0x156217cc8cf0435 0x88c14b89bf039a) (w 0x42411e814f044e 0x7d464782c31866 0xbb441e851103a2 0x742d78a350ffa)) (q (w 0x22dc4b885db0a2e 0x106e2fb86670cd2 0x14ae56e815519e1 0x14ac5b2834b0075) (w 0x106c17d82a90eae 0x1ff42fb82ed107a 0x106e00e85af108e 0xa8c24981550ead))) (q (q (w 0x176c36285c70872 0x19a43358971113e 0x136c3cf883b1026 0x106c151c8431912) (w 0x21242fb85af1966 0x76c00e88470ffa 0xcfc2e2441b907e 0x14842708435098a)) (q (w 0x1014052824306c6 0x307419684cf0bb6 0x27244ef8971113e 0x199c334866b0d7e) (w 0x32cc19fcc890936 0x20ec40985af108a 0x1ff442485f70f3e 0x20fc0ed801d108e))))) (q (q (q (q (w 0xaaa1b1c41b1082 0x1f2a202c66d1386 0xd8e00e85b306c6 0x14d220dc5af0039) (w 0x14866508511040e 0x148428b87190bb5 0x28d410b87fd0bee 0x21242fb883f0546)) (q (w 0x106c65983630ffa 0xa8e00e85b3108e 0x1e7c41d8813067d 0x16cc41f433f8bee) (w 0xa8c420833f06c7 0x76c20d88451966 0x743fe8849108e 0x54c03e8cee83b7))) (q (q (w 0x1ff40848af119fa 0x16a40ed42a3803a 0xf2467d41db803a 0x14c429b83d6867f) (w 0x199c2fd89128837 0x1ff442385fb115a 0x124c0a982e48a6b 0x1a8430c8bb10bd2)) (q (w 0x16a429a454b8a62 0x22419f4535803a 0x2b745bd854a867f 0x1b0c2d9883d067e) (w 0xcfc56e454b803a 0x102c583433f907a 0x2f143b68a9d0b1b 0x152c19f8b2d0bc6)))) (q (q (q (w 0xcfe00e85af0b66 0x1afc1638a4d098d 0xbb417d8667116e 0x227c16285c70ac2) (w 0xbec333866b116e 0xa8c04487570552 0x1ff41768add0a56 0x136c2d788450bd6)) (q (w 0x210c00e85b3107e 0x211c0ed8535067e 0x1e41d08c748547 0x11c409c82e514ea) (w 0x124c13a840b08ea 0x17a42f1876d0922 0x16bc19f82a3165a 0xa8e29a81db003a))) (q (q (w 0x1ac3338cfd13a5 0x17ac17688d91226 0x55449d42c583be 0x8244ae88f6867f) (w 0x1b0c650851102fe 0x1ff42d782c51082 0x1f2c29a81db003a 0x1484583452b8546)) (q (w 0x2f14361813d153a 0x742d785b3165a 0x9d62f485e304ea 0x16cc24886df107d) (w 0x19b44e185af165a 0x14ac13a88431226 0x76c00e87fd0546 0x9d642385350bd6)))))) (q (q (q (q (q (w 0xf2455a8ca506f1 0x2772151c5310a76 0xa8c42185eb080a 0x145c00e85b3107e) (w 0x1d5c1548add04ea 0x76c29a8839067e 0xb1442042a3908e 0x294c1b142c58a62)) (q (w 0xa8c3e582c51086 0x20e419f87570552 0x76c00e87fd05da 0x145c42385350bd6) (w 0x226c64642a384ea 0xd543ab84ff0db2 0xf2454e8b930696 0x2c0c0a742c5907a))) (q (q (w 0xb940d1829518ee 0x124c2a981530416 0x102c20485e70922 0xb145838b7307e6) (w 0x14ec29e88410936 0x211c3fe82ed0a62 0x16bc42282750a2e 0x76c15185b3107e)) (q (w 0x184c155420b803a 0x16cc41f820b1086 0x17ac00e87fd05da 0x9d428b88470a6a) (w 0x20fc24d82c48417 0x226c58887568557 0x319c20486d90076 0xaac24d8b0716e6)))) (q (q (q (w 0x16bc2d98845107e 0xbb4298853b1082 0x14d42f5801d0ffa 0xa8c13a8517108e) (w 0x82e10587cb03b6 0xaa43ab81550581 0x16bc2d9883f14a6 0x9d428b820b1086)) (q (w 0x1ff4176883d108e 0x14d42f581db003a 0x16520edc01d0b52 0x1cc46c415b82b6) (w 0x54c08d89008417 0xa8e665866c84eb 0xaae3c3857f0f15 0xb6a162c0730439))) (q (q (w 0x8c21b1c2d70e4e 0x2fa43a74087810e 0xbc43a644059442 0x14ae0088cd88a43) (w 0x2d4229ac86911c9 0x158602e854b8a16 0x1f4a2cac2f11375 0x1f343e487d916d2)) (q (w 0x176e2ff86da8b9b 0x17d63d989db183d 0x180625984af0b89 0x2b0a309c1d111b1) (w 0xd44440463b8212 0x153e5e8854e86a3 0x44e30286250225 0x20c2302c2f117b1))))) (q (q (q (q (w 0x32c2312c82f0a32 0x268232dc101053a 0x4c33b46db85e2 0x27e236fc011001a) (w 0x14ec0e743dd87ba 0x1c2e103852a8dfb 0x2eac40647198392 0x1b7a38dc8051012)) (q (w 0x136c3af46df90ca 0x20dc31285de8e4f 0x211c65985dc915b 0xdb45cd48af9092) (w 0x232e2988ca09183 0x1632467ca410655 0x179c2f485a10a7e 0x153e2a7854c8a7f))) (q (q (w 0x311a2c6c5170a25 0x3a451848d38a32 0x23ee208831a91cb 0x20d2483c11f179d) (w 0x1d02486c74300e6 0x1fc0a7491799c2 0x24ee0708cd69273 0xb0a163c2ed058d)) (q (w 0xbb446f42c385da 0xae624682b891bf 0xad24a4c26d18b1 0x17f45ba42b58916) (w 0x25be17882fe92a3 0x2e324bacc93137d 0x102464e49a182fe 0x274e08e8c7e937f)))) (q (q (q (w 0x1982296c4b10a59 0xc1c21a466185da 0x276e1778cec886b 0x334a2a7c5f30a9d) (w 0x122c63249ff85da 0x79e17681e69463 0x2f0251ec5910f6d 0x17ec4ed44898912)) (q (w 0x29361768a8a93b7 0x5a2529c05708ed 0x2dc2534c0e901ca 0x29ae23a83ff062a) (w 0x29a453ec16b05b5 0x5245e7802514a6 0x1592545c1250296 0x227c4ec85c5097e))) (q (q (w 0xf8423489a70d5a 0x12445ce8c74897f 0x16862f3869d0b42 0xb52549c49b0911) (w 0x19443fe4ac38512 0x2b46088878a8ca3 0x2bc63ff84830ee5 0x6b613381ad052d)) (q (w 0x108c5548323109d 0x2104220876095fb 0x1e04088884e9623 0x2f5438186c49633) (w 0x146438086c49647 0x1f743e988bf0afe 0x1f643eb87db0faa 0x26560cd89948e03))))))) (q (q (q (q (q (q (w 0x2c8a5a8c25502d5 0x1922591c5190afe 0x11043af4007800e 0x11045914649907e) (w 0x203c4058809100a 0x1ff640387510ffa 0xf8a591c0810655 0x3e42e24b6f877e)) (q (w 0x187444f80910b8e 0xeec5ba86eb0dca 0x3e61de8b6e8123 0x31722e2c2230755) (w 0x68c63b46e58a4e 0x2dc60e882c296df 0x14aa131c0bf04c5 0x66c63c4b8d83d2))) (q (q (w 0x2e960b485449733 0x1d2a5d5c2a918bd 0x274c14b4bc18552 0x271a4e9c25501ca) (w 0x8b428983ab0422 0x2060fa83710102 0x8464e989970ced 0x149a5e8c2f10fad)) (q (w 0x14225ecc7b11036 0x184c16d4bdd8232 0xb5c12a81688c27 0x46433c4be985b2) (w 0x7d46794c19823a 0x7cc12a82da9847 0x30c603e88e89853 0x25e2623c3450671)))) (q (q (q (w 0xdb45054c5781ca 0x474090867a98b7 0x174e2e989b698bb 0x53a4dbc151193d) (w 0x290462fc2db0526 0x1745d14c6583ee 0x6b613281ac9747 0x29f215dc3e10575)) (q (w 0xc6a53ecc2903e6 0x8dc5cc43ed87da 0x237e46f87609733 0x232c52382091341) (w 0x26861c688b29197 0x1c3c1d3830f062e 0xc541e183ec98cf 0x8dc0cd822a8787))) (q (q (w 0x31e602e847698ef 0x2fa263fcc4117d2 0x5ac5ab4b87970e 0xc6418884f696af) (w 0x9ae1358c089913 0x2a8a604ca2b074d 0x1afc60a4aa385da 0x16c0298a0a982b)) (q (w 0xf761f283dc80a7 0x323624689730ff5 0x2aea472c15711c9 0x245354c8f86ca) (w 0x32340ed4c9d8016 0x26fe4df83fe991b 0xa9c2e584170991 0x18245f9817109c6))))) (q (q (q (q (w 0x227c16381dd03a6 0x90c12588b70d7e 0x244c48786670cd6 0x23e416341d38bd6) (w 0x90e0e88a2283bb 0x2ba40d180830462 0x1e6c419882d03a6 0x20d441488110ff6)) (q (w 0x5c2f581db091a 0x16cc2d781090b52 0x2bac4658a9a8497 0xaa422083fd1176) (w 0x123441a882d0eaa 0x32740aa81db0106 0x17bc1258149029e 0x16bc36180e90b52))) (q (q (w 0x291c54d424b8b66 0x227c10e8ac103a2 0x25bc333866b114a 0x1d541fe82a915d6) (w 0x17ac2468835105a 0x14c457544178bde 0x145c10a8bd505d6 0x8740e88c410a22)) (q (w 0x199c33688a51386 0x31ac41f82a912de 0x184c1278417108e 0x20c0aa815315d2) (w 0x263c5458c9d00d6 0x16bc2d9824b024a 0x9e42f785eb0d86 0x21f2125c0e90b52)))) (q (q (q (w 0x2204439876107fa 0x13261fe8750882f 0x1d32271c809100a 0x1f5c3ed87d307fa) (w 0x126c52686668c13 0x2a2e2f5888b1226 0x1d243ad81d30ec9 0x77c54583fd0ea6)) (q (w 0x221c0e988848e93 0x1d243da881d10c6 0x2034264880883a7 0x77c51141d383a6) (w 0x18242f581d3100a 0x9b414b41d3882e 0x179c10a82e504ce 0x11642068c8915ca))) (q (q (w 0xf241d68491005e 0x23040e98a87128e 0x1ebc2d480170012 0x76c0848a3702a6) (w 0x3a4042814f024a 0x92c2d785b30d86 0x132617285a083a7 0x251c5c7823b02f6)) (q (w 0x8bc6128a1906da 0x1b0c2d781d30346 0x28dc0a78153024a 0x3a4472824b010a) (w 0x28d20e9c5a90012 0xdb451f8b9b0666 0xb3c2f3424b8012 0x16861b68515167e)))))) (q (q (q (q (q (w 0x8bc11881c51719 0x22041a88a8a8c13 0x1f721a8c80d10f2 0x74a3a4c7d914ce) (w 0xca42e541d38b6a 0x19ac35f889f098a 0x27741de83bf0cce 0x17bc2f584db1682)) (q (w 0x26841bc43298552 0xca457d89470792 0x244208c7b0936 0x211c49a8945002e) (w 0x2b7404280231076 0x270c1b443bf8c9a 0x19ac3368849113e 0x17ac26d89dd1436))) (q (q (w 0x286c49343698bde 0x2a1c1e488b30a62 0x19341df836915f6 0x1de415485b3140e) (w 0x1cd43d7815315ea 0x211c4728085146e 0x251456e84011072 0x16a400482790bde)) (q (w 0x20b20e9c1d30046 0x20c21b4c84f0916 0x64a1dfc8530916 0x74a0c9ca9b0916) (w 0x17bc5aa41d38b6a 0x249447c81e68803 0x10820f3c88f101a 0xaa422082ff12ee)))) (q (q (q (w 0x24e2210c5ef0bd6 0x7c416d475b8246 0x136c1548b409183 0x2a9a472c5ef0bd6) (w 0x49c23b48f993aa 0x5fc10a853e924b 0x2c1c1f5876d0a82 0x17bc15489e88a7f)) (q (w 0x2e4c4e18ac8926b 0x272c36283550e0e 0x136c28c85eb0872 0x32f428c87248d8b) (w 0x136c2f5886110e2 0x1c961d888e48e0f 0x5fc10a869d0bcd 0x2e442a0469d965a))) (q (q (w 0x6360c68b2d0d3a 0xff4375894d0ea1 0x5540ed85eb0d12 0x63424883b10926) (w 0x2ff45ab494d8b5e 0x11d41b783a1185e 0x25de248812508ee 0x19924d0c11f177d)) (q (w 0x74c4bb894d1156 0x25044d0849302aa 0x254c2d7818d0922 0x316c0a189cc9157) (w 0x74c0c684931156 0x48c31948ab8b5e 0x19ec45586768c67 0x63424889411342))))) (q (q (q (q (w 0x16d44a985af03a6 0x2d8a0c6c5a90c66 0x2b82455c315071a 0x253660584770246) (w 0x20b41fec3fd0ea9 0x22c53e81db091a 0x47c4838a1102ae 0xd2c2a0837315c2)) (q (w 0x254c596869d1156 0x16bc0c6894d15d6 0x12343aa497783a6 0x29f415481db1397) (w 0x284444d808b13ba 0x153457086eb023e 0x1db45b9851706e6 0xe2c0aa815718ea))) (q (q (w 0x25dc24884930762 0x6344a68aeb0bd6 0x20d2375c1d30b5e 0x27564238977891a) (w 0x16d42d4818d0dd6 0x19cc2bf86c4831b 0x19dc33d80150cca 0x62438046c59252)) (q (w 0x76c1a887fd082e 0x315c0aa806b0d6e 0x1b1408f89071422 0x2e3c0e982790bd6) (w 0x18cc2d78a35031a 0x2f0463889ce8313 0x242c33d80150cca 0x28421a8c9290cee)))) (q (q (q (w 0x5541a88c0b0742 0x62424884930762 0x6345c781d30c66 0x6262da85af146a) (w 0x1d42d789bf08e9 0x74c0c48ae10246 0xc3c1c58cce80eb 0x20b41fe883486a3)) (q (w 0x32cc04846b7891a 0x211c412875709b6 0x1ac39986b7107e 0x241c0a7815502ae) (w 0x16bc2f580e5023e 0x1d40c48aeb031a 0x76a03ac5a90b6a 0x53c02e829305b6))) (q (q (w 0x8c0e980531416 0x184a048c07f00ea 0x1ac57981db04aa 0x8c2f5814f18ae) (w 0x62408e81da8313 0x8c61981d31216 0x21da048c0750122 0x2420c4c87b14ce)) (q (w 0x16d456e40918b6a 0xfb203ac0750122 0x2ee2048c4470892 0x2420c6c4f7096e) (w 0xa5a048c3c90896 0x11644e08b2113ca 0x11d460883ff016e 0xeb46098143028a))))))))) (q (q (q (q (q (q (q (q (w 0x12541a5807b0d3a 0x254c2d48a9d09fa 0x16bc06383c903a6 0xd4c5dc44f780ea) (w 0x1a765c9836d031a 0x2a72362c57f1269 0xf2427b85a90d3a 0x2ec463344f780ea)) (q (w 0x1bae5e5807b0786 0x2a72380c1f30471 0xf240e985a90dd6 0x1ff627b894500ea) (w 0xd2419d830f0e2d 0xaa415e434998ce 0x20e410f8779120f 0x10e41a58af50046))) (q (q (w 0x1b9c54e8927128a 0x74c2d488470692 0x8c42280750792 0x87e27b87fd0b5e) (w 0xd2625b84b90aad 0xf241a480910921 0x87e2da821e8123 0x2ec4583840916e5)) (q (w 0x1d42d485af178a 0x13de10f8adf15ba 0x20d23fecc8916e5 0x1234419883714ce) (w 0x30a414b81db0532 0x22c05b89c1044a 0x268450884750636 0xdcc57080e5023e)))) (q (q (q (w 0x10e456f85ef0ffa 0x253427e85a909ee 0x1d40e98add0b5e 0xc541a84225843e) (w 0x12544a68155044a 0x87c2d48add03a6 0x20d458e8754844b 0x76c2468833106e)) (q (w 0x25da1a8c5ef02aa 0xd461a881db0882 0x124227bc29305b5 0xd444e54225844a) (w 0x29321a8c15503b6 0x1fec333849b03be 0x123417e882d1066 0x8c416d8ae903b6))) (q (q (w 0x2b9c0a782950526 0xdcc02b805d0246 0x17ac4d0894d15c2 0x2b7c1128ad70bde) (w 0x1d456e85af03a6 0x122c3ff4075843e 0x122c41b41d38ff6 0x64c45d421f90b2)) (q (w 0x1d62da8074844b 0xa561b78b1508e5 0x1ff61b78b1508ed 0x2eb230bc617058d) (w 0x614025494d80fe 0x3e431e86bb0d0a 0x270c4568ab1090e 0x13942c389c912e2))))) (q (q (q (q (w 0x22ec33386690cda 0x11044ee8a6711da 0x1d543bb87330552 0x17ac0aa815302ae) (w 0x2bac56e845b0bde 0x189457388111052 0x1f32025c48d106e 0x1dea0c2c7c90916)) (q (w 0x258a312c7770916 0xe3c596463d8bde 0x124c342c44b156e 0x1d62d980748d77) (w 0x2472414c5ef129d 0x2c1a456c5ef0bd6 0x184429f48ed9636 0x6445a7453f8eda))) (q (q (w 0x2cb42148b8a8c23 0x14fa48ec5a7156e 0x16740f1453f95ae 0x253e16785e883c7) (w 0xd9455b49778a22 0x217438388649397 0x279614e8c208e0f 0x1fb206ec0dd0c9d)) (q (w 0x1d43f8874f11ca 0x29361b789248c9f 0x8742a681d10b19 0x1bdc37989651386) (w 0x331a2c6c5ef0bd6 0xa742b14a8b8532 0x1ea63d489dc9593 0x2ada58dc367156d)))) (q (q (q (w 0x158c5584b1d8a66 0x3072590c3b10ac7 0xc6a44ec3d9113a 0x112c2248b5590da) (w 0x1f6c67486da96af 0x19d236dc0750bd6 0x136c2f785eb0322 0x28243ef4675853a)) (q (w 0x2e360c488789413 0x1d43f78a090f85 0x1d3c66489629413 0x1d42f787f70fea) (w 0x17bc4eb818892c7 0x2e3c4eb8878971f 0x1f7c1dd8a48971f 0x1fdc3f187ef0e5e))) (q (q (w 0x330c45d4b918fe2 0x2eb647c8b9b8bde 0x2ee64458a551019 0x2e445108b8d175a) (w 0x1d42f78109024a 0xeec4724b8d82ae 0x1fb4397874f1723 0x1d43f887e30fea)) (q (w 0x29544044bbf82ae 0x29544024bc1910a 0x17bc1124bd590ee 0x17bc29d8a5e844b) (w 0x13e02780669843 0xac262bc1910e41 0x49428440018002 0x3124466866c8563)))))) (q (q (q (q (q (w 0x17ac45d82fb1536 0x10e411248cd8bde 0xd2458e8a5e98b7 0x62258ec4390bde) (w 0xfd44514c67975a 0x111c4a98ba1156e 0x24746458b8c98d7 0x10e458383171716)) (q (w 0x12542d885ad089a 0x319a5c5c42908ea 0x2c7621c85ef163a 0x2e2c63588a316ae) (w 0x10a42d885ad088e 0x228e03a844d080a 0x2cb41df851711dd 0xda455b82251842))) (q (q (w 0x10144518acb15a6 0x1d42f585ad0b62 0x22ea451c44d0872 0x2142477c5ef197a) (w 0x23325c5c82f0916 0x55c2f788bb11a6 0x15342c18c90971b 0x139c27285c91402)) (q (w 0x19b45a0889f1386 0x20dc4ee83bb0cd6 0x1efc411886f0e8a 0x2e6c5c6888d1106) (w 0x30860ab85ef0bd6 0x146424e8b5310fd 0x25fc45686310d2e 0x322625785bd09b6)))) (q (q (q (w 0x234c2bf8cc10a91 0x3222469c5eb0b8e 0xeec1514c899036 0x1ddc395878313ba) (w 0x3122151c7850f16 0x22b42de8a9b12a2 0x1242395c157119a 0x90413148a39146)) (q (w 0x1e8c42a852704c7 0x111424184e7102a 0x8942ee85c70886 0x19a44b885eb0326) (w 0x17bc584866b113e 0x87c03a8ad9053a 0xc541f88b068a4f 0x9ee451827a919b))) (q (q (w 0x2bac0aa83fd0095 0x233413d404b891a 0x2baa1fec8a315ba 0x15ec2838a5f0d6e) (w 0x494646801d047a 0x11c423a84050212 0x5541f8840d0b56 0x124424a827b0872)) (q (w 0x228c56e80750bde 0x312606b898494bf 0x20da1feca5f07f9 0xff44ea4a5f891a) (w 0xc545f343fd9146 0x228c56e849104f6 0x20cc52b87e284f7 0x494202801d091a))))) (q (q (q (q (w 0xd2c20484750212 0x2b7456f80750922 0xff413d8b650636 0x9ee4518adf15ba) (w 0x17bc0aa84051611 0x315c43a43fd80ea 0x2a9461348a38fe2 0x213443088710efe)) (q (w 0x21fc552885494af 0x27a4155857f1986 0x2e3c4b142ab8bde 0x2ad41d5874900d6) (w 0x16b413d85ef031a 0x10e403a8155080a 0x10e42d88189175a 0x17bc0aa84050922))) (q (q (w 0x62624a85ad00ea 0x25c42ef85171691 0xff45528669110e 0x5543c48cc51442) (w 0x1fd442b85eb02a6 0x624440888f00ea 0x288452b4189892a 0x1d43f5815302aa)) (q (w 0xea20c4c189092a 0x25bc0358667182a 0x2ad43eb819113ae 0x1d2603a87f10bd6) (w 0x126c3a4838d1659 0x1d26442887d10ea 0x160c1f1852902e1 0x1f4c27284e71402)))) (q (q (q (w 0x20643d6873b10ee 0x2a9c30085cb0f02 0x19a4335889f0b92 0x14a62f785eb05fe) (w 0x2ff44bc811d1679 0x304c1978331085e 0x1f52197c0750112 0x14a43b088731756)) (q (w 0x90426f88ea885f 0x86c13e84c701a2 0x33a4000849b169e 0x1d9c3c4874310f2) (w 0x208443588811116 0x1afc30f87f50f76 0x10bc3ed88a51296 0xcbc17f86670cd6))) (q (q (w 0xdf404884050e92 0x2adc0a981570b62 0x124424a8439089a 0x9ec03a85ef0bd6) (w 0x2d3a13ec1890b5a 0x1ce4194819501aa 0x17ac0aa81570eba 0x65603a87eb0956)) (q (w 0x2174432849b092a 0x2184434868b0122 0x62413e831710da 0x9ec20983950b5a) (w 0x214c24182aa8313 0x1f6a13ec7851112 0x10da155c87913ae 0x1e02194c33101d6))))))) (q (q (q (q (q (q (w 0x2c72217c8771436 0x24b42d684471742 0x1134202827b1636 0xaac3fa452980ea) (w 0x113403a84050a52 0xeac0358ab5125a 0x2172155c27b1636 0x1b7c2d8829f11f2)) (q (w 0x21b43f583490eba 0xaac0c1817d0302 0x1d42488439089a 0x5d45d241898312) (w 0x109c0a183a88557 0x272c24a847108ee 0xea6248818904f6 0x65411c855d10c9))) (q (q (w 0xe54430832f0936 0x21740c0817d0826 0x31ac0ab84b70b62 0xa7c434849511de) (w 0x21b43f5875d0b5a 0x124421c844d0752 0x6260c4827b00ea 0x2a9c28b88b315f5)) (q (w 0x19ac4b8889f0bbe 0x1de424183fd0cd2 0x10e42f5815312da 0x251403a89430922) (w 0x193401188471072 0x16ac49384950312 0x241bc432f8312 0x2bec5d886eb01b6)))) (q (q (q (w 0xbec335889f154e 0xcfc22c896d062a 0x17ac2d5864d065e 0x124421c827b0bde) (w 0x211c41c89451286 0xcbe03a81890046 0x54c4b682bd0ef1 0x1fc48543a9908e)) (q (w 0x1252213c3ab0d26 0x250c24884390752 0xcbc42280751072 0x2102294c1890046) (w 0x7440c7851511d6 0x1ac26888d90c7e 0xeac1d38af3013a 0x250c2f58ab5084e))) (q (q (w 0x8c41d881300ea 0x2c5461b814e831f 0x1d43878379074a 0x1ac0ea88d8884f) (w 0x1c840a781990bfe 0x44bf863702e2 0xef407c823d015e 0x474272854d05b6)) (q (w 0x142c4af8afb013a 0x63c213894d1762 0x9ec2db84bd13a2 0x2bd441d88130f3e) (w 0x2cb428b8403062a 0x55c39a81530ef2 0xcbc42288bb0b06 0xb8416e87a10366))))) (q (q (q (q (w 0x270c30f86671296 0x19ac44f85cb0cda 0x116420685e705f6 0x17bc00e8839067e) (w 0x14a4493849512da 0x17ac03a8943128a 0x10e40c48023108e 0x138c0f340af8922)) (q (w 0x29ec1ed8417121e 0xcec017869d047a 0x741d685ab17f2 0x11d408481250286) (w 0x2e5418a80750bd6 0x1034204827b015e 0x62424a815508b2 0x290c54740f98922))) (q (q (w 0x5cc4948177024a 0x19cc4b081751216 0x10144e889a108ea 0x1164204829500ea) (w 0x12440c4849502aa 0x63e057827b01f2 0x17bc0c7869d18cd 0x101424881890872)) (q (w 0x3e403a849502aa 0x20320c7c0af04f6 0x1d9c06b8999144e 0x63c42387f51116) (w 0x55422c840901f2 0x12440c48075092a 0xccc5fc40f9815e 0xb941d6826702ee)))) (q (q (q (w 0x179c29e81250286 0x10344d087b708ea 0xc545ca8ae50812 0x18cc0a9815508b2) (w 0x9ec03a80f9092a 0x2be05784910312 0x275c265849b122d 0x122c42a40f98322)) (q (w 0x112424841899066 0x66656e818f815e 0x1d43f889d70fad 0xea4283858e83ab) (w 0x20fc4f9857109ae 0x18fc4eb8613030e 0xeb4579806b0286 0xd1c609870f074e))) (q (q (w 0x17ac248843906a6 0x20e40cc8311061e 0x241457a829f003a 0x211c03a8943015e) (w 0x66624a8023031e 0x1fd43ed8ce90c1d 0xeec37141e780ea 0x222466185dc84cf)) (q (w 0x22144cc880884f7 0xcbe36e87d8852b 0xe9e54d8b911985 0xaaa1d4c5ef13d1) (w 0x15d423c416d82da 0x27ca155c3731482 0x16ac35b88251976 0x270c2af89d50bd6)))))) (q (q (q (q (q (w 0x55c39989dd0cda 0xef603a8155080a 0x27ca20bca5f1091 0x1c5c575804b11e2) (w 0x2b9c248843906a6 0x1dda025c417061e 0xb6a213c779091a 0x11dc23a850b0af2)) (q (w 0x9143054449824a 0x1d5400080d7130a 0x19fc031820503b2 0x1f8c3fd882d09c2) (w 0x7424688110f36 0x145c2ef84870892 0x172c2ab85870b12 0xd4c57588bb0c02))) (q (q (w 0x16ac24883bd0872 0x17bc2f5855f0096 0x1ccc4ea80af067a 0x1d40aa840502ae) (w 0x227c33489710332 0x109c1fe866b0c3e 0x60c7841702a6 0x30bc05b8bed0115)) (q (w 0x11d41ff804b8016 0xd445b98373024a 0xc44187800116c6 0x6640c78157015e) (w 0x11dc67c8b588003 0x740928cd505b6 0x130c21041d980ea 0x20b43aa80d71802)))) (q (q (q (w 0x172c0ec848d0fc6 0x270417d866b113e 0x179c3db85e3042a 0x2c1c1ec856f0af2) (w 0xc3c03a85ef0bd6 0x2baa0ecc5ab0872 0xc3c0ec83bd1762 0x55420289d50626)) (q (w 0x300441241d980ea 0x15341dd87e30eaa 0x61c4ee866d1386 0x14c428384d715d6) (w 0x2cb45b985b70a2e 0xc3c2f581d916c6 0x10140ab87330622 0xd1c1a9807502aa))) (q (q (w 0x66405780010922 0x20ca000c495031e 0x20fa0ecc845091a 0x275c33242058d6e) (w 0x11d41fc869112c2 0x231c03580850286 0x16ac3198491068e 0x66405783130622)) (q (w 0x1d40aa84050002 0x1d3446f8750848b 0x183c33380d7114a 0x1e6400e8a0905fe) (w 0x135c0c3816708ea 0x55420285ef0bd6 0x1ac250835300ea 0x231c0a1807f010a))))) (q (q (q (q (w 0x16dc1898311068e 0x12441a38b011826 0x40cc80af048a 0x1f5a000c075031e) (w 0x424a40af9146 0x1f9424687e28003 0x12343ab418f80ea 0x168c00041998eaa)) (q (w 0xc3e2d38adc848b 0x123406b89990ff5 0xdce0c78075003a 0x272420b85190a05) (w 0x173c57586670bc6 0x88c0e8855b05f6 0x2dc617879905b6 0x11d4455835507fe))) (q (q (w 0x2b9c1b9812508ee 0x113c55d829b16ca 0x2b740c7819903b2 0x17ac0d8849115be) (w 0x9140aa80010bde 0x724103870087f3 0x7262ad85110aae 0x7cc3e5819105f1)) (q (w 0x177c28b851103a2 0x1d400e85ef0bd6 0x7fc0bc809a85f3 0x304c579409b9432) (w 0x131c2628191063a 0x155c32684d90936 0x25c42ef8517039e 0x199c3348afb0d7e)))) (q (q (q (w 0x17ac2418b09154a 0x211441c83f90bde 0x8c0a98779048a 0x2bd403a89430536) (w 0x108600081b102aa 0x16942f1838d09e9 0x2aec21088490b9e 0xfe401189451082)) (q (w 0x108600084910362 0xa6c28c849b0d9d 0x254c42e88650f82 0x1d741a4886110d2) (w 0x60c0be81810fd6 0x16945b18355191e 0x1d42f785eb0842 0x6c41fc824502aa))) (q (q (w 0x10860008491089e 0x109e4a285a50f1d 0x1084213836d16c5 0x6c4248844f08a6) (w 0x1254000824507f2 0x158a0d8c7250003 0x41d881551442 0xfe65908000848b)) (q (w 0xe0201dc44d0075 0x147c24189df102a 0x199c22284430962 0xff411288ad0752) (w 0x62401181530c4a 0x2b6414f8193043e 0x273a1c0cad300ea 0x2db424983bf0872)))))))) (q (q (q (q (q (q (w 0x41d8829f0702 0x1d456c8acb15ba 0x87c0c4849b15a6 0x1a6c4ef83e88703) (w 0x20543d1860b0cce 0x354088810d05f6 0x91c4cc8a5501a2 0xfa601185ef0bd6)) (q (w 0x2b7407380eb15a9 0x109e1f784368843 0x108456e833915aa 0x8c4254894e8893) (w 0xbc07c8185045e 0x418e8c430052 0x1d456c8b8b15ba 0x23ac4f781848053))) (q (q (w 0x13fc0e8830505b6 0x92428b85530a02 0x178c2598583047a 0xf6420585650ad6) (w 0x277c5d38029086e 0xfa40e986bf1392 0x6c41df8ad70806 0x124c0a9862502ae)) (q (w 0xa7c0008acb0d0a 0x126c56e803b15b6 0x1d456c81891716 0x112447980170016) (w 0x2b5c2f785eb0842 0xe0434281b1077e 0x2b4c14f80011596 0x16c41b4803b15b6)))) (q (q (q (w 0x2b6456e85ad1716 0x28cc4f2402980ea 0x48413b818513ae 0x100c1f481d30052) (w 0x18940d883bf15ae 0xe04342849302a6 0x126c01d8adb053e 0x16b42d8818906d2)) (q (w 0x2e2c56e800115a6 0x169c03a8ad91596 0x6c456d402995ba 0x2b4c2d8803b06d2) (w 0xa41e883bf15ba 0xa656e85a70002 0x221a07cc1b110e5 0x401483c904fa))) (q (q (w 0xfe407c8880830b 0x17bc2f58b411936 0x3c420280010762 0x54c0c280f980ea) (w 0x3c603a80f1080a 0x111c55b870716ad 0x16c41e083b10872 0x2a920c2c0010792)) (q (w 0x1d843a787631442 0x5543a387690eb2 0xa41e4807502a6 0x254c4a0427d8002) (w 0x41e483c1147a 0xfa624d83e88703 0x21f443a87851012 0xf2403a88850fe2))))) (q (q (q (q (w 0x10860a980010052 0x1e04402811117a9 0x2032224c153109e 0x136c440878907d2) (w 0x112421081531956 0xec42f785eb1682 0x1fb21f4c4210002 0x10841f487f50362)) (q (w 0x44452a43e980ea 0x11360d8875c8843 0x16c42d680f104f9 0x474090867681e3) (w 0x8f4555850484fb 0x277c60e832d08c2 0x23cc196c49b1392 0x102c1f4832904fa))) (q (q (w 0x17bc2f589410806 0x254c03a8405091e 0xf0407887b70afa 0x214c43e85ad110a) (w 0x5543b185b110ea 0x118600080290792 0x146c1f1826302e1 0x270c0b8c54d0a3a)) (q (w 0x1eb4131c4e509ce 0x27c442d88731032 0x2d04334866d0f02 0x17ac4ee81b10c9e) (w 0x16c400083b10bde 0xf041e487b70afa 0x199a23cc0010052 0x222c62e89dd065a)))) (q (q (q (w 0x11e4440885710f2 0x54c2d885ad07d2 0x15f403a8155080a 0x102c194840308c2) (w 0x3c43db89531282 0x424783c10792 0x1c143af40f18052 0x101423080f10ece)) (q (w 0x1d42f785eb02aa 0x3c62d880010762 0xf04196cab70925 0x61424943e98002) (w 0x118607885ad0052 0xf042498953156d 0xa407884610002 0x118614e83f881e3))) (q (q (w 0x210442380751286 0x8c01483c915f6 0x11e607889270002 0x2d02245c96d13b9) (w 0x1de4334866d04c6 0xa7c24981530916 0x1edc57a857d081a 0x11e451e833f108a)) (q (w 0x210457d89410806 0x20e43cf88131076 0x3c442389451286 0xec403a85ef0bd6) (w 0xa41e483c10046 0x17ac1b040f18002 0x98e00083b10bde 0x6a21b0c5a701e1)))))) (q (q (q (q (q (w 0x247c41c41a982a6 0x41e48afb1082 0x3c44a281a90ef2 0x6a61b080230052) (w 0x25140d48a7f1091 0xf241e280f106c2 0x401180290782 0x3c621c8a668053)) (q (w 0x330c60e89e107f9 0x221c43e888510ea 0x23b41ec83eb15ae 0x16c42d680290002) (w 0x124c21488ec8353 0xa400081a906c3 0x2b5c1f588ec8353 0xa400081a91112))) (q (q (w 0x196c44e88ec8353 0x21844348cbd10ba 0x6a40c1817d0302 0x17bc2f585ad0b62) (w 0x6a6014800100ea 0x10a643f8a491015 0x149428c84851911 0x2e3439584cf09ca)) (q (w 0xa8c014845b11a6 0xa8e2a3815702a6 0x10a415182631101 0x199c4ef80010762) (w 0x19ac44f866912e2 0x10141fe866d1386 0xb6a151c15500ea 0x122e620847996b6)))) (q (q (q (w 0xe2c1fb837700ba 0xa8c092847708ea 0x104c014800100ea 0xfe443f42a38352) (w 0x1d420283f88987 0x13464808028899f 0x270c27385bd02e1 0x110c334866d1682)) (q (w 0x1da461089dd088a 0x17ac0a981550f16 0x151c00083b10bde 0x21bc41187bf1106) (w 0x1d43fb829d111a 0x4151836082e3 0xd82151c5ad0052 0x6a4014800102e2))) (q (q (w 0x5c6151888f0b5a 0xfd41f586850a7d 0x40b8895311da 0x268433b41718052) (w 0x2adc1f583290c66 0xf141e483c10636 0xfe400a41a98002 0x61419484051252)) (q (w 0x18cc2d681a900ea 0xc6c4d083eb0076 0x5c400083c50782 0x50419641858052) (w 0xe7c0c2891d086e 0xc6c1f5847108ea 0xf141e080290b5a 0x2cf20c2c00102e2))))) (q (w 0x52c0a6812501d6 0x65433a87d10112 0x14d42d8885d0936 0x1fac43088650b5a) (w 0x60c0be818110da 0x5c41ca83c9030a 0x104c014800100ea 0x1718b4e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1704031),(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(14,117660227911766),(17,14630510679),(20,15705260127),(25,1040440927074992270),(27,16617053857904989653505839888341221385),(28,133604085973038),(29,1761433),(30,14564114495),(31,900821640501395593),(35,6775141880085588885621298107613254),(36,13872496542763753201720),(37,4766908538373787431675869749444746),(39,774704908217745549),(41,8486466158036507517062),(47,16616688715103144019930474951534026758),(52,61661120465599488792330378),(54,10478165015062468829203),(56,100949106390483070995275783),(58,1499231),(61,1035947225669755014),(64,9298240006266692165771),(67,932341341542989959),(72,1139543212312682703),(76,38690090848697359949873208),(77,579416089308092343225110610058),(87,767595368392434672892147269682),(97,3514711),(99,1035948325181448397),(100,7822140149515227955340),(108,95663820357678),(109,8486466158589753508040),(110,1400682709990694938),(120,8006449944471538221112),(124,76171477274750962170060825),(127,12416393279),(128,819754099772031030),(130,7969714099905612644415),(137,163425615864559321056148537350),(153,386577386038278509654456906192164514570246),(157,48362825755861677396590730),(158,136355885244596),(159,2089323418942223355135155673251865),(173,15302074513),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,9298240006262598221958),(183,133605360877715),(184,15705235551),(185,92918531571846),(186,95117554827398),(187,99515601338502),(196,1089990970416447583),(197,87971467477131),(198,623996742093032377856596467912),(199,117661569376310),(201,76171255841751290015031391),(203,10846928735012546469894),(204,963883580156272664),(213,2564878375396853967686837950728964239877324935),(214,467997858884264306003884032134),(215,1035927981128999046),(216,544997684231790617),(222,15975348772982795583496),(225,128104850071694),(228,72846488553454369890590864),(231,1121528814205984976),(233,981897980947456058),(234,72541969148275190896459790),(236,1089988771393192031),(237,14362820694),(238,176475576025114),(241,76473597954592049942847644),(242,163425616307353245215308726278),(243,74961887102073227461459990),(245,1085496717980590253),(252,837765199746654346),(253,1053944579064430763),(254,1053937981860438154),(255,1053944578930204810),(258,614087780616310746168905482335),(261,576504186167181329),(264,594267742928275589939755794544),(265,797222905616375946),(271,1135026966690234463),(274,623994927855626567801660702776),(282,2039961),(287,10067492891),(289,94016834592794),(290,74959341230710826317111351),(293,599234011486632664189098901639),(294,11289668611578937106450),(296,626472622208523650349258932401),(297,16979992749),(299,1094477526070542490),(301,837769598330101906),(302,1089971177462849682),(305,68727060914271),(306,102816753819802),(307,4612194984015327518737),(308,125358017085593),(309,16980025523),(314,15302615197),(315,8929066404873044705419),(317,940910601112829796524198068316),(318,1080966725309087856),(326,1085495068847669424),(330,599235521425994181610370703382),(341,8966176086142133330059),(342,1139543212648366256),(344,120409141239968),(346,12322906976431257542726),(347,9187406391946964574286),(348,12322888959833724805134),(349,111829881547431942942285874),(350,37783396492986990253768733),(352,9335169527060830093465),(353,172627285393450),(354,11142189238979146366993),(355,172627285327898),(356,94904920018759747295854618),(371,9335156016812576768209),(372,316947410622438425180156444710),(377,284757342233196325944452268058),(380,63143096725653942005971671304603615287),(389,1310809),(390,14794739153262386675778),(391,136903829078111),(402,103375480398456633684475911),(405,8671005660219421343883),(406,125358755643552),(407,9298248979925070422062),(415,117658012606555),(420,16175112400),(421,125358889861273),(423,8855486620551492485288),(424,623996742129835780815851888735),(433,9298001285247925452954),(436,1035947774887903327),(437,129207314784410),(441,7896134307333226094617),(445,896316391606640786),(448,1139544312092680287),(449,12322848430735546228806),(452,126941195970631135958482956),(456,14698152083),(467,41875590804622416702044246613057282065),(468,563013731471818808),(473,139104933011692),(475,100949254004974105169363023),(478,74962366897610412434268255),(479,1080983771161690207),(481,626472622171585122908306514120),(483,1121528814205788361),(487,125358554357905),(489,96768768532615),(493,918844286824349742),(494,19109680895795185690677187267669344262),(497,14942313105852063088706),(500,1026938926433304671),(502,626472622171585122908642083016),(508,563012083009708088),(510,1441288231005954143),(512,76169189346986847711477816),(514,136351656902713),(522,299616552599009877521965965362),(523,1135024767666978911),(525,76473302905777058850865296),(528,34760122605154599029891101),(531,7969961830873688096915),(532,73148646000649818958864464),(534,76171292834334579537576138),(535,599232498004699061706822475838),(536,1085497266528559277),(538,247616723276773655335487995922),(548,4908912642395095600450019858513975),(550,8449293399430372581471),(560,4612231016111888130103),(567,8670956117324985647150),(572,73146985798218124566413458),(580,34760233285634986286137366),(581,73148092602862547139510418),(587,1026935627898421401),(590,194620672491619),(591,1139543212648169648),(592,16242262243),(593,35063091988392191936053318),(594,15705358563),(595,1859799),(596,130307833077937),(607,174244678790001011511763133071718060056602),(609,73148645725924194308055096),(612,344406966300796463752028759899251590529168),(615,9150269676430358831199),(616,1053967667868942431),(618,129207784546474),(624,2454431560583041301546289728946210),(628,13960290503),(629,7302553858654636807934968194465862),(632,102815075901590),(635,842273747041992855),(636,1117024664621293736),(638,1974417),(644,103366643679386),(656,95667712679960),(659,41875590750153054973469503417521250329),(661,1026919682631098536),(662,277331515939597768003812868140),(663,13429788193594314162220),(666,1089970077414260850),(672,1080994218401956012),(673,9298244509318241452204),(674,9298240006267967209642),(677,1067466375008968842),(679,7464236255727811446930857741680674),(688,130305953980587),(694,316950433268988321034756644893),(709,921139219441970303187357958226),(710,918622540994648088207887294478),(714,783706608773414975),(719,1135043461982863540),(720,4949502225542595383057993164087451),(738,7674777890848593273003),(742,6937183316949163745137512682283054),(745,623994626251451072032072351900),(746,100616052613262),(749,13466420430076284846086),(754,1139547610761617589),(760,237503102304318),(762,35063091929836598069747738),(767,14351864145614343323654),(769,14499438098204019736582),(770,7584071727),(771,16711852192),(772,68915671633582329186009230),(773,15089733908562725388294),(774,100616052523143),(776,4722830383870988460054),(778,12654745688531666354198),(779,238048227180570),(780,139104396075189),(781,3481873),(782,3547409),(783,3449113),(784,1035945575999660166),(785,3547417),(786,981897978934190108),(788,3416349),(789,3547421),(790,14499591230488700059682),(791,14499591248083033849922),(792,3187043),(793,14698537099),(796,3219763),(797,102815746121755),(798,544999332962304025),(800,1508739963184005134),(801,316946806048744553038152515598),(802,2028384577732141402395546015252498),(803,80273610948675),(804,8486466127797655748697),(805,80273610948709),(807,72544035363765327065907254),(808,9150548933144977547322),(811,3547447),(812,16913399937),(813,9150404814659709632569),(815,3984978645767281827866),(816,28413151371721600143802394),(817,284757342233196325944452268046),(818,1035908187906162790),(824,62129387069520),(825,1089951383434608754),(827,1080944184179867760),(828,702641815480746012),(829,1116972981198831736),(830,129207314636939),(831,15052993570294320398402),(832,119859049332826),(833,6774919088359350094984720541106190),(834,9335142497765746729169),(836,1657391190909968464),(840,113809252540462),(843,3187027),(848,9335169526511208620205),(850,13208413754460270772294),(852,2040035),(853,3416411),(856,3514715),(858,64685206127272410331078795),(860,1544791853705740358),(861,9335142497765612462240),(863,3383655),(865,1859767),(866,4612231017210594426905),(870,1544798451580813394),(872,3416427),(874,264948790558054204299589271594),(877,9150620984139798274062),(879,1080962878159519856),(881,563012083009683536),(882,61147023387112470661561340508800090146),(883,8671005660219488985293),(884,12802463769505168965646),(886,1310801),(887,76171182131347188388020378),(888,35063092006408789468790858),(893,37783396492987540009639992),(894,9335174030110903369933),(897,3088753),(900,6715407537944660877366),(901,1026919682966642856),(902,1026919683100868776),(905,2974039),(906,38689574245281106435366974),(908,1049464069583937707),(909,7626800101776549144912080545464376),(910,29059186750),(911,1053937981860438171),(913,8486322025257252348046),(915,8486186887577791701016),(917,500937519698341847111850181835391125676088),(921,963883579619401744),(933,684627416971264024),(941,120410416005259),(950,1139547061408858324),(967,71032878431571747421151432),(969,27506309415048039130251290),(971,837749804301860922),(972,1053958323832209555),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(980,4722875449007541977144),(981,7822338331537795268742),(983,10268885134),(985,1414193508872806426),(987,1139544862251368652),(988,3039579),(990,16617114724944771795730637837180223498),(992,1135006073687965820),(1022,120410483581067),(1044,4243179011357148635158),(1096,196819561537603),(1097,1026940026280878283),(1098,113813011112078),(1099,2941249),(1100,846779546565034131),(1101,3547457),(1103,3449209),(1104,100616991817774),(1106,3383599),(1107,12215238719),(1108,124806851911818),(1109,1090001416650145997),(1110,563013732344258616),(1111,940910601334199779887437021270),(1112,36574286196931022201487422),(1113,74962293209726508034818248),(1114,13892788359),(1115,3383611),(1116,27808651550416138681237526),(1117,544999332492329016),(1118,3481959),(1119,783709904019308590),(1120,842270998598467723),(1121,8053899350),(1122,129207314825423),(1123,8412692695292820635790),(1124,3023183),(1125,626472622208528154501192302766),(1126,1094503367010066638),(1127,8671005666816961405067),(1128,8590704702),(1130,1058448728514674830),(1131,11142297325370740170794),(1133,113810192146567),(1134,12483739711),(1136,102266259095598),(1137,12483674175),(1138,4464621029226829185049),(1139,11745280145),(1140,118209782169742),(1141,2170465435547780508135207559380998),(1142,1053962723422511310),(1143,623996742129903288074910761016),(1144,37783396483988588098945080),(1146,70375052918840),(1147,139104596893867),(1149,73752887684682973137404052),(1150,1139543212648366288),(1151,279253966913847318),(1152,125359023718554),(1153,1139543212648317130),(1155,37783396492986990253547545),(1156,113811198836890),(1157,963850593868234838),(1158,9150512881256066572303),(1160,6774904225824438227951665614864398),(1161,21475885115),(1162,3481935),(1164,3514703),(1165,3449143),(1168,3383643),(1169,3121499),(1170,120410080764043),(1171,1135026967227105375),(1172,1134987379708313724),(1173,2028448957264014187371642338213922),(1175,230906032537662),(1176,125358218412185),(1177,96218006102151),(1178,4612231017760350240793),(1179,120407261913235),(1180,113809789468811),(1181,100615448510488),(1182,71333338764784021524627473),(1183,968387732895359118),(1184,125358554357967),(1187,132505044336775),(1188,16980058293),(1189,3383607),(1190,129206576603275),(1192,1657386792259280913),(1193,2072805),(1194,9335038908926667669664),(1195,3449175),(1196,3383639),(1197,3088727),(1198,9150688575525389566132),(1200,819735405792378934),(1202,3547439),(1203,1544768760202969102),(1204,2810191),(1205,2028466290842674116885172300431366),(1208,3416445),(1209,427874403951722522),(1210,9150670557827942449320),(1211,9335115480016876953755),(1212,113811198787734),(1213,113812004143243),(1214,113811266068650),(1215,14315123807345938333762),(1216,27918336062),(1217,824254950485975182),(1218,427872204525608982),(1219,96218006110347),(1220,14429929535),(1221,12550611091),(1222,28723642430),(1223,120409073827982),(1224,78624410157102),(1225,102814740168794),(1226,8670811988390934077609),(1227,102816082477195),(1228,4243179011357081280534),(1229,8707921672962785788108),(1230,1062978718233223343),(1231,1094504467595583658),(1232,14698586259),(1233,3383631),(1234,2842967),(1235,34760011924706101771681818),(1236,136353804197974),(1237,23018848312),(1238,1135022013384884302),(1239,23287824446),(1240,1544791853705510950),(1241,1508763056686776390),(1242,1040432130981970062),(1243,100615851294873),(1244,8929260079443331440723),(1245,783706608773414958),(1246,932347939015483531),(1247,73148867487726778214138000),(1248,132505715417264),(1249,3481969),(1250,139103993151661),(1251,1135039063399211180),(1252,3383659),(1254,129207314800794),(1257,842274297670394003),(1258,1117010369157464159),(1260,3449203),(1261,8120942647),(1262,21475614776),(1263,3383667),(1265,76171219020309195453202601),(1266,4464575988829824344086),(1267,118210050654355),(1268,563013731270246456),(1269,968387732895285383),(1270,2454451367623817491130021256298518),(1272,14429339750),(1273,7651246166),(1274,120409073909902),(1275,8053997654),(1276,2028448957264014187361744988487686),(1277,8633913946059842347066),(1278,8389378110),(1279,11437499272096421175318),(1281,1053937981860438159),(1282,3416435),(1283,7651115062),(1285,8486466158039661658246),(1286,14698102867),(1287,936862533691826311),(1288,14698045582),(1289,13651153631026661179442),(1290,427872203720302614),(1291,1135011021960126620),(1292,8633913992245169733770),(1293,4612231017210325745693),(1294,752184157274570807),(1295,14429921343),(1296,136349642858551),(1297,70372703944730),(1298,427874403951656986),(1299,14698561723),(1300,914333540640047243),(1301,1085492868750647503),(1302,1711436585461702748),(1303,113257751429198),(1304,12765628834750780792858),(1305,10334953487),(1306,16242229475),(1307,113810192121991),(1308,129207784136843),(1309,129207783759915),(1311,1058466322848465038),(1313,309521584070567438007828676663),(1314,113643749955255696299327544),(1315,1139543212648317098),(1316,563012083009585211),(1317,16980476021),(1318,120410416308363),(1319,932356185352691847),(1320,1058448728581857422),(1321,120406859178123),(1322,4243179011357148635162),(1324,139104597450987),(1325,16710811702),(1326,28455206974),(1328,810743601982406702),(1329,932339692342608022),(1330,133053121708095),(1331,4612231017210124419128),(1332,100616790794378),(1333,599233709255209296722970951818),(1334,3481963),(1335,16980476085),(1336,130303873360014),(1337,103915594293390),(1338,139099966382222),(1339,96218677321870),(1340,981886983818403975),(1341,8633913992245169840270),(1342,71031291808897980798419078),(1343,76473745650166571388731592),(1344,98416425255046),(1345,133605361361098),(1346,1103514963975757970),(1347,132505044328583),(1348,1508765255978467402),(1349,1121530462130217017),(1350,65977879126102),(1351,837768498281513018),(1352,1044962122311188519),(1353,284758551601751309691830812694),(1354,71333560152741101678542877),(1355,284758853980834210783664201807),(1356,96218006110353),(1358,16175005903),(1359,76473450461714700194660496),(1360,720658409791799342),(1361,8080511659036887793727),(1364,12618090910408166268950),(1366,76169226528751006384357530),(1367,113810661916807),(1368,1657393389933256784),(1369,3449191),(1370,114363102478511),(1371,125358889951436),(1372,1704093),(1373,136904500256972),(1374,842273196279382070),(1375,136351858401432),(1376,113643749955257344492765209),(1377,846779546699489450),(1378,1914089222441615402),(1379,113813011087535),(1380,202868016275511),(1382,316950432973840416405763801162),(1383,3122240455364105195389349438561857214248787978),(1384,9297861642867312123931),(1385,1117012568180719711),(1387,132506453704913),(1388,981897980679020598),(1389,981897978665754648),(1390,119861130412127),(1391,125908444364895),(1392,7896134285344537362527),(1393,1646752),(1394,139104060383445),(1395,1053959974374162527),(1396,963883581632667694),(1397,1080981572138434655),(1398,139104932954325),(1399,941321049181347899),(1400,8043618171438351753274),(1403,116009685147786),(1404,2744641),(1405,1080983771698561119),(1406,6937153602757642903437406078885910),(1407,8670987648019868237962),(1408,1058466322915647686),(1409,99517547561103),(1410,71032804599555056316268682),(1411,1053962723422486732),(1412,175930249560120),(1413,120409141239986),(1414,7505387856700126030729720984199195),(1415,13356005721448725102666),(1416,8634040080387332194393),(1417,134702725243050),(1418,114363102093451),(1419,1139539913509281994),(1420,8486484144393913065499),(1423,139104530301141),(1425,8671005660219421614219),(1426,14698561611),(1427,227808473316528056540720521230),(1428,309521584070549423609587408922),(1429,14697521227),(1430,1139547061408858329),(1431,29059186744),(1432,101716571013289),(1433,69521130771167260804972683),(1434,4746653365566915466453483746058440),(1435,14698496187),(1436,14698373195),(1437,824254399454986286),(1439,76171182131347190535807180),(1440,4722875446807511941176),(1441,19109822912278910582534009236425588762),(1442,8596759261228730662968),(1443,76473450479738995181469900),(1445,8633859902864313901102),(1446,132506990485703),(1448,842273747645841542),(1449,916177787583101432530488442964),(1450,1117009269512274040),(1453,1089975025887764626),(1454,8929066404872709161106),(1455,1139543212648243401),(1456,93696215411453015573602326),(1457,1089991520709935306),(1458,1090000317138518221),(1459,132506453704864),(1460,103367400792108542938767439),(1461,76171182131347189529133243),(1463,986388935453499547),(1464,172634801659954),(1465,73148646149317541506957516),(1466,13577380161131920351249),(1467,76471531802160004332847150),(1468,9187564045425740382425),(1469,1139539913509396685),(1470,139103993028781),(1471,139104597008565),(1472,139104932552885),(1473,8929070911221921120426),(1474,117109666349102),(1475,6936818045462168944774),(1476,136128400889713847613745612530154444308486),(1481,8486479672687237652682),(1482,1058466323519676623),(1483,139104597156043),(1484,1085468127255666827),(1485,623994928666900496128752156728),(1486,1103511116020621519),(1487,9335174027361922941128),(1488,76473708765686172980248776),(1489,114363102224523),(1491,13208413748962376736809),(1492,114363101986891),(1495,1085495067505434827),(1496,9335137998015148269772),(1497,76473487157030168680571050),(1498,113812742340747),(1499,851282596369686674),(1500,614091406360364581020833865754),(1501,1094477525197996179),(1502,1630397080533745738),(1503,614090803521155598050967412790),(1504,599235521425994181610438058010),(1505,4722888963654916128830),(1506,1139547061408899277),(1507,9298240006267967250602),(1508,936862535436583047),(1509,9335137988668561154249),(1510,12618090910408166268998),(1511,100616052621459),(1512,131953073193023),(1513,1121529362820833482),(1514,599232499111400109041227587610),(1515,139104597401805),(1516,4746393366420488496021469271588904),(1517,819741454247182390),(1518,103366643679389),(1519,1139544312226742453),(1520,1139544862318469329),(1521,2974031),(1522,9335174030109963845837),(1524,6936818045460759527558),(1525,1121521666105155791),(1526,1058448728716075162),(1527,22482518072),(1528,175930451370009),(1529,2089335797133173826439968242941962),(1530,1058448728715903115),(1531,120410617757883),(1532,614092012594657280801826586802),(1533,102816485294234),(1534,788210208669253766),(1535,23019388984),(1537,72846451542859436610936974),(1538,986406528444915883),(1539,8486322025257252274310),(1540,8892357580805170086086),(1541,14698496147),(1542,10537353358),(1543,12550643854),(1544,120411087610010),(1545,114363102445743),(1547,8634058125027579388042),(1548,842258351731556380),(1549,26599578134329822517215302),(1551,111829918476942290041921591),(1553,1058470171944280203),(1554,6862977020473640075402),(1555,15369633904),(1556,8670811988390866796691),(1557,96217603424391),(1558,842269349196808334),(1559,120410684416142),(1560,968374536943911051),(1561,100615448510550),(1562,824239005419749478),(1563,963870386017198219),(1564,824254950485901447),(1565,9298244509316563935374),(1566,72846267097939447437975686),(1567,810743601982406719),(1568,120409141239978),(1569,118210855911559),(1570,139101979771053),(1571,1035942827086372998),(1572,427889797047402521),(1573,71032730812578761746538634),(1574,73146911988722732079726738),(1575,126456051843135),(1576,12215124031),(1577,614092012926716688527107997874),(1578,614091408057942482793086238886),(1580,139100838895797),(1581,623994927855676154128550846520),(1582,1116995522328051832),(1583,842273747041992846),(1584,132506453737684),(1585,9335174032310597877976),(1586,8670987630975894372491),(1588,1058466322915647630),(1590,9150548930945954291766),(1591,8855378519866314449039),(1592,74959009283906837427200087),(1593,891813343278465159),(1594,1080981022584717456),(1595,1085468127255675049),(1596,120408000118923),(1597,8634058125027780444298),(1598,6899884020519520125071),(1599,8080520683831348641926),(1600,102815545647238),(1601,842264949606695046),(1602,117659958689855),(1603,84122774093878),(1609,16175112368),(1610,9298194954321929101383),(1611,100616052646035),(1612,4746653365566915461932287771361414),(1614,73148646149317541103878279),(1615,100616052621465),(1617,824254949210833034),(1619,542280306608377477140784988298),(1620,34759975017706604842237978),(1621,9150675058121249792105),(1622,9335151481872773906588),(1623,828762948696924295),(1624,1116991675178483832),(1625,9298249001915302977622),(1626,13355924648408021327914),(1627,13651113095330339184727),(1628,783714851821633582),(1630,1135043461781430389),(1631,76171477310752275358351477),(1632,8929151952371149840465),(1636,9150675031733708955702),(1638,103367622207080622914215958),(1640,27649900600),(1642,1139513522210095258),(1645,927840490828922958),(1646,8486430115490425069607),(1647,8633913959255793655859),(1649,70729023428980979902242951),(1650,1878060425422651434),(1651,1035926881885814886),(1652,9150620988537844391975),(1653,16644964481),(1659,1085496717511090311),(1664,113811198754843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53a0c2c8650635 0x2b84077819580ae 0x4944d08c9d08ee 0x5c403a815506a2) (w 0x1fea077c029119a 0x102447641a99486 0x2b7c56b80ef0926 0x3be0b880290002)) (q (w 0x11dc12e8a2915c1 0xdcc09282dd193a 0x124c2f381550332 0x23b44d08409150a) (w 0x2b5c46681d901de 0x2b7c014800100ea 0x28841fc40ef82e2 0x916122818e8547))) (q (q (w 0x5c45738aef0001 0x49400e848d0ff6 0xa403a824509a2 0x3bc5758adf15ce) (w 0x16ac324424582e2 0x1db42f1857d1176 0x19b44e1854d0a2e 0x288463a89dd0362)) (q (w 0x17ac0aa81570332 0x27540c783b10bde 0x91420b80ef15d6 0x3342077c1710002) (w 0x77c16388b7053a 0x123449987fb15d2 0x47c091801d15c2 0x102422c8109024a)))) (q (q (q (w 0x3bc57184931202 0x2b9c4ea8adf11da 0x403a85eb031e 0x314a077c1710052) (w 0x22ec11e83f10afa 0x35c22089851736 0x17bc0aa87631442 0x221c0b888430052)) (q (w 0xf240c280750fe2 0x3bc00083c1078a 0x21c0158a36848b 0xf140e881df0072) (w 0x8f45b040398002 0x10345fc8763019e 0x124c2d588db146e 0xe4163865d1236))) (q (q (w 0x11d408481251012 0x1d43f885ef07e2 0x2684319867710fa 0x6140b88887048a) (w 0xf2401483c1078a 0x1fc201cc00101de 0x1d400083c9053a 0x290c4fa880883bf)) (q (w 0x21401c888503be 0x91431989a10cee 0x210c1ca8029135a 0x1d43f8888702e2) (w 0xf041e283c9030a 0x202201cc00101de 0x105423a8247024a 0x77c442857d0816))))) (q (q (q (q (w 0x61401c83810f6e 0x1d442188870fe2 0xf241e081710052 0xe600080ef078a) (w 0x133c0efca43100d 0x5c400e80390986 0x2ac2122c29d00ea 0x3e2163c0010762)) (q (w 0x270c16387610b56 0xa7401c89dd0cda 0xb1c1fc87ee858f 0xb1e01c8075080a) (w 0xca60aa84970001 0xca443084610fd5 0xe40778075058e 0x220419482a2858f))) (q (q (w 0x1d416387f510da 0x1fba163c03901de 0xe403a8245099e 0x77c43f4245858e) (w 0x7401c829d08c2 0x9a20efc07502e2 0x9140aa81df0fd6 0x407783c100ea)) (q (w 0xa8c01c41df858e 0x77c44080750fea 0x25044d0867b116a 0x18cc00081df10da) (w 0x22320efc02901de 0x3e44c282470b56 0x7406b880f0072 0x1d40ef87f702e2)))) (q (q (q (w 0x24a445a81df0ed2 0x77c43889411342 0xa407786330002 0xc6c226885c81f3) (w 0x2d120efc3f10b56 0x41d885ef0bd6 0xfc40ef8b54848b 0x77c2508c5483bf)) (q (w 0x55457b8405048a 0xe841cf814b029e 0x3e4092847508ee 0x5c401480750c66) (w 0x407783c50782 0x10644ff40398072 0x17243a787650ea2 0x3e603a85eb1582))) (q (q (w 0x227c07c8bb90fe9 0x74333866b1296 0x424092840513ba 0x102c249847502aa) (w 0x25041c0857d081a 0xf2401c89530f6e 0x403a80ef0782 0x266201cc1710052)) (q (w 0x202444280ef81ae 0x3e603a87f10ec6 0x31220efc2630ec1 0x740ef826319be) (w 0x1f7a122c07502e2 0x10a412287ef1492 0x91600083b100ea 0x1da440780ef1119)))))) (q (q (q (q (q (w 0x7407c82450fee 0x2b5a077c07502e2 0x2b7c0148001119a 0xfe457540f982e2) (w 0x63c14d8ae701f2 0x20a40ec40f982e2 0x1fec06b829b01f2 0x12340c78199082e)) (q (w 0x3e603a8171003a 0x3ba122c5a30071 0x3e412280010792 0xddc61b819481df) (w 0x403a84770716 0x3e6014812502e2 0x199c16d89c91779 0x126c17d8195847a))) (q (q (w 0x221443a829b130a 0x17ac3f8887d0ec6 0xd541e480750bde 0x16942d1814f019e) (w 0x49400084770742 0xe407780f90052 0x270c5ec854c848b 0x1374624866d0482)) (q (w 0x21cc33889dd09be 0xa6c26182631082 0x16941d885eb03be 0xe42d183ff0806) (w 0x423b83a1185e 0x3bc09280f908ea 0x77e12281710052 0x1fbc3388a8b07f1)))) (q (q (q (w 0x123c1d8807503be 0xe40a585a3150a 0x423b83a1185e 0x3bc09280f908ea) (w 0x77e12281710052 0x277424d81951891 0x1da4446887b0536 0x77c3fb88831092)) (q (w 0x11dc1aa85a30b4a 0xa403a80ef024a 0x762014c03902e2 0x66401c83730b46) (w 0xf1453f40ef82e2 0x254c00083c10792 0x3e407741718072 0xe411a802902e2))) (q (q (w 0xe62d68adc8053 0x6a2077c37303b1 0x27540ec848d053e 0x1d40c78417003a) (w 0x277c21a8a1281f3 0x34422284b1090e 0x89445689350cce 0x17bc3128b091332)) (q (w 0x64c14f821f0046 0x1d456c8189048e 0x17bc078417183a6 0x124c03a8ad9053e) (w 0x2b4c10f817102a6 0x169c56d80390312 0xfc420840f195ba 0x123c1de8aeb15ae))))) (q (q (q (q (w 0x8c20b8cadf0002 0x74457481958106 0x16ac512879d19ba 0x2404084811f0246) (w 0x123456f807502e2 0x187c07d80bb030e 0x285431e866b0afa 0xa7c06b85ef1612)) (q (w 0x105c4ea8441031e 0x16b400e848d0ff6 0x16b40cc807501e2 0x111406a89f88177) (w 0x27c0868485090e 0x9ec5cd8785052a 0x1ed440e88631782 0xbec334897102a6))) (q (q (w 0x2dc204fc5ef0bd6 0x145c4f88511048e 0xec404f872b11ca 0x199c45b80290002) (w 0x17ac17d866d1386 0xb0a04fc4a70bde 0x221c123854d1476 0xec45df809f1116)) (q (w 0x199c45b80290002 0x17ac17d866d1386 0x16c403a84050bde 0x27e05d80f9094e) (w 0x1ecc5ea881f027d 0x8c445683db1992 0xce4288802f0a2e 0x10dc0b081d1063a)))) (q (q (q (w 0x4240a18141144a 0xf3456b83eb08ea 0x16c4253809f07a2 0x17ac17d8667116e) (w 0x3e407880290bde 0x123c03a84050176 0x3d4049409f8002 0x130429682810406)) (q (w 0x1a5c5a9849d11ca 0xe1c4bf85c70c62 0x252c4ef889f0c36 0x10044568443088a) (w 0x299c333866b0cda 0x1cc44058b090afe 0x20343ef88010ff2 0xec42f785eb013e))) (q (q (w 0x116c01484fb0002 0x2ec07c841301e2 0x27e0ab8075080a 0x15ac56b83a70939) (w 0xf641f586bd0ad2 0x199c23a860b13be 0x34406a8109021a 0x91c4148a5505f6)) (q (w 0x1d143c5880f111a 0x223c3fb87bf1046 0x17ac0a98157013e 0xa427d80010bde) (w 0x101405d80f901e2 0x299c405409f80ea 0x3d62f78a25101a 0x1fdc4078a551119))))))) (q (q (q (q (q (q (w 0xe3c28981d101ea 0x10e42238ab71126 0x27c48084930212 0x3e407880290002) (w 0x27e03a84050176 0x25cc33f810d0c15 0x11141c380d101aa 0x22b4414877f0886)) (q (w 0x17bc0a9863d13d2 0x91c40b87a70956 0x23ba068c0750fd6 0x21a406884930872) (w 0x21b44388cbd1006 0x2ec03a8405013e 0x4245068a12813f 0xbec333897313be))) (q (q (w 0x1d9c2f785eb080a 0x1d9403a874f048e 0x2ec04f87690ea2 0x2ee2d1809f81e2) (w 0x2b7a06ac5a701dd 0x3540cc40ef8b4e 0x27e04f80bb0b4e 0x2bac2d581b10409)) (q (w 0x6644ea83f115ae 0x4942d6847515be 0xe604f80010072 0x1a644cd849916a5) (w 0x205418689df079a 0x120c1c38667077e 0x111428b84b10a4e 0x22b41d48b090886)))) (q (q (q (w 0x124c0a98625044a 0x8c01480010bde 0x2b6414f8189043e 0xa7c62d819300ea) (w 0x1d456d8ad915a6 0x7dc0b440bb8072 0xa403a8b5b05b6 0x3c60f9808a81ab)) (q (w 0x8743eb81b10fa5 0xbfc36d8667114a 0x263c0e881f300d6 0x16c425384330dde) (w 0x42f785eb15ae 0x3d61f58029024a 0x60c0c0825d1559 0x19c42d8872681f3))) (q (q (w 0x2b5c07a87630ece 0x1d40a9840501f2 0xfac09280010762 0x10ac0a440f587ee) (w 0x49423a80f50926 0x7cc1058ae881eb 0x284c11e82db03a2 0x199c22089df104a)) (q (w 0x55c39983fd1176 0xa7c01485ef0bd6 0x24044ea857f031e 0x2b7c0cc841703b2) (w 0x49423a83d901ea 0xe604f80390176 0x174c62040bb8b46 0x3d6092802905b6))))) (q (q (q (q (w 0xf6c1058cdd0435 0xf4407a81d103e6 0x403a85ef0bd6 0x3d6014812506d6) (w 0x1bbc00580f11421 0x199c45280f5137e 0x105c399829b1612 0x55c2d3818f0332)) (q (w 0x19f423a890102a6 0x2ec51a830f024a 0x27c01c80ef0b4a 0x231201cc0290bde) (w 0x10b425a878f07e2 0x74011836d167e 0xf0401480750b5a 0x401c83c50792))) (q (q (w 0x15345e087f0813f 0x145c17f866d1386 0x4a402c83710a26 0xec42f785eb0212) (w 0x1d400083c90052 0x120c36240bb82a6 0x19cc33d89290cf2 0x279422440ef8f4a)) (q (w 0xf6c06781e70c9e 0x17ac03f8081029e 0xf241e080290762 0x27c0008039078a) (w 0x1d2a078c075080a 0xe405d80f101de 0x1d42028153013e 0x1d7406888688177)))) (q (q (q (w 0x21b44388cbd1006 0x143c0bf89c681a3 0x10dc208839f0b3e 0x4a40a080a9016a) (w 0x8c00e83c90052 0x4247815300ea 0x3ac042814e81df 0x10dc1d1814e81e3)) (q (w 0x2ec07ac0e707de 0x8c00e803901e2 0x2ee000848f00ea 0xe405d8a3901dd) (w 0xc6a05dc09f0052 0x16c425380bb01a2 0xe41e283c1080a 0x8c00e809f0002))) (q (q (w 0x3ac3d540bb80ea 0x143c531837101ce 0x60418c84b90a8a 0xa405d84a707d2) (w 0xe41e283c90782 0x1d4011801d0002 0x1d2c14d84208177 0x1e5c33989610cf2)) (q (w 0x2ea068c0750f4a 0x1d4011801d0b4e 0x2141998a3e8177 0x28d43198c0b02da) (w 0x27c05d836d167e 0xe41e483c10052 0x6c44fb409f8002 0x16b43ab8afb13e6)))))) (q (q (q (q (q (w 0x401c83c90abe 0x39c21340bb8046 0x7cc5e38a5081df 0x213c217887a81f3) (w 0x17bc674864f0322 0x54c05d83b100ea 0x17ac1ed85b10b4e 0x2dac1d080f9078a)) (q (w 0xa404f84a70782 0x43600080390792 0x5040bc81ab02e9 0x7443778545023a) (w 0x199c452810d0436 0xdc407c83db05fe 0x16c45b584050742 0x17bc2f584a70b4e))) (q (q (w 0xf141e583c100ea 0xa401c80010792 0x1aa417c410d813e 0x19a4461884712e2) (w 0xa6c4ee8a1b0906 0x1f9441c89270ef2 0x54c0868757108a 0x8c01480750bde)) (q (w 0x3ac51b410d8176 0x41e489e702da 0xe404f897b0052 0x904370854e827f) (w 0x163410e8567114a 0x2dac1ed81d10932 0x1ac1d0808905b6 0x4740a4814b1502)))) (q (q (q (w 0xec42f785eb1216 0x21144bd83c50782 0x2bec49380750fca 0x250420188130f3e) (w 0xe41e4809f107a 0x4fc65980010052 0x5c601180bb021a 0x303c3bc84830751)) (q (w 0xa7c6598171010a 0x1f9405d8757108e 0x4fc493883900ea 0xe404f8023021a) (w 0x33c30883da8177 0x2dac1d0814d01f2 0x2ec2dc86a91186 0x43409f87570fca))) (q (q (w 0xf0403a85eb0046 0x41e4809f078a 0x273205dc0290072 0xe404f80bb024a) (w 0xec56e40398052 0xec01c409f8072 0x41e682688177 0xaac0a5410d82aa)) (q (w 0x190a09fc0290246 0x2a843d78cdd00d6 0x136c09f879d01be 0x168c2d589d5105a) (w 0xec403a85ef0bd6 0x55449b845b0002 0x43656f810d15d6 0xa40868b6504d1))))) (q (q (q (q (w 0x123456f803902aa 0x1d404f80bb003a 0x41c13780ca821b 0x2b82065c0210206) (w 0x52406f80d5027e 0x43409282b11316 0xe40aa809f0176 0x262c4bd816c813f)) (q (w 0x1d446d80bb003a 0xf24014803902aa 0x9a205dc001013e 0x2ec0118b3f096a) (w 0x55404f83c10792 0xe601480010072 0x6c41df83cd168d 0x169c2d88ad306d2))) (q (q (w 0xa401c8001094e 0x204fcadb15ba 0x27a05dc0390d76 0x296204fcadd0076) (w 0xa44a9800105ce 0x168c1de41038072 0x4362d6810315d6 0x141c2f38bb70af5)) (q (w 0x2c7c2c883f11506 0x49408f85a308b2 0x43457184931202 0x27c4a980750b5a) (w 0x11d2086c0390052 0xb9209fc1410866 0x14c4465895d0d42 0xa401c8a590c32)))) (q (q (q (w 0x4243d48bc082db 0x5b400083b10bd6 0x1324014417182a6 0x75443a41898072) (w 0xbfc33689c30a9a 0x53c03581891606 0x14e421b817107ee 0xf5c3b683450a2e)) (q (w 0x17ac0b68c75177e 0x434283b10bde 0x2dec2d8815702a6 0x1d42d38405094e) (w 0xa44a980bb027e 0x2ee04f810d0072 0xfdc3b6850b0915 0x49423b847507d6))) (q (q (w 0xa403a85a70176 0x2ee0868039013e 0xa45428a59137d 0x19f423a804b0072) (w 0xa40ab8373024a 0x27fa025c1d9013e 0x123406b87fb01ba 0x4944ea801d053e)) (q (w 0x124c4808abb0212 0x6640ec8b650096 0x254c03a80bb031e 0x43401c8029013e) (w 0xe44a982748097 0x2f5c2b98b168177 0x31d41eb89551126 0x5540ad8ae30926)))))))) (q (q (q (q (q (q (q (w 0x254c0008103021a 0x37601c8029013e 0xb042498b651575 0x37402581550076) (w 0xa401c809f12a6 0x136c56485488097 0x2c7c4f989f70a2e 0x20f43f28afb1282)) (q (w 0x1d42f5855f0b5a 0x12c1e480390762 0x32aa04fc0230002 0x270c38d85490592) (w 0x19ac33688b7113e 0x17ac5e089dd0cce 0x402583c90762 0x1fb40d8874e81bb))) (q (q (w 0xf2403a87f50fe2 0x372081c0010096 0x143c2be81d10a2e 0x2a41cf84110a2a) (w 0x28e409483ef01de 0x54c4a084a70212 0x1a140818075080a 0x41e0832d013e)) (q (w 0x16c4025802912a6 0x37601c803b0b4e 0x178c2f481e30a21 0x342086c0290072) (w 0xec1cf837101de 0xf0419681531282 0x27c4a986850096 0x34601c80010052)))) (q (q (q (w 0x4fe0258145127d 0x53c4bc807f03f1 0x14e40688515027e 0x129c06e80f1021a) (w 0xf0419681531282 0xe401489530002 0x25dc01c40d18096 0x1a2413e40dd8052)) (q (w 0xf241d8866518ba 0x43608e80010096 0x24c09880f30ec5 0x2794124824100be) (w 0x1e144428875015e 0x1ed440e88630e7e 0x29dc1ed854d110e 0x43400b800d0366))) (q (q (w 0x252c31489c30c36 0xbec33386690cda 0x10dc20585e705ba 0x17bc2f58515073e) (w 0xf141e583c90762 0x1d420281531282 0x169c2d886850206 0x28e40848b7d0076)) (q (w 0xf0419681410286 0x37428b89530002 0xa40258039094e 0x142c4f58168801b) (w 0x50c08e80dd001a 0xf0419684a71472 0xe401489530002 0xe7c077400d8096))))) (q (q (q (q (w 0x416c851501aa 0x12c0788029094e 0x7dc07a81688077 0x34400680f10076) (w 0x12c00086851282 0xe40148953013e 0x159422e8132801b 0x3740b98499002e)) (q (w 0x1e7c0848121023a 0x27c422883b1026 0x199c4ef81530ef2 0x1e842be86690c52) (w 0x139c00e8b7d0b3a 0x145c2f18597108e 0x277433689c30a9a 0xa6c5a089410052))) (q (q (w 0xcfc3ab80750fca 0x1cd41d884931072 0x20f41e48afb0796 0x12c01c8023001a) (w 0x762f585ef0002 0x4d403180651255 0x159c231845d0482 0x20ec409879f0aca)) (q (w 0x1de4201809f108a 0x18a433389df02a6 0x139c272857d0cd2 0x145c2f18597108e) (w 0x277433689c30a9a 0x1f9414d8b411282 0x20e419f875700ea 0xf2c39a83b10926)))) (q (q (q (w 0x3441e83c915f6 0x402580390046 0x135a01dc5eb0bde 0xe841cf814f143a) (w 0x7401d84990a1e 0x145c2f185970b6e 0x19b426c89c30a9a 0x17ac14d89dd1682)) (q (w 0x1f9404f83b10bde 0x20f44a083c915f6 0x1d4014804b0002 0xe441c833f0eae) (w 0x1ea200ec023001a 0x2cb44238517053e 0xcfc3ab801d17d6 0x20f43f2883915f6))) (q (q (w 0x17ac011809f001a 0xf2401c83b100ea 0x92a006c0010096 0x5dc017823b045e) (w 0x50c1728a3f02f6 0x2e741f884930bce 0x254c0928941172a 0x11dc23889c50c66)) (q (w 0x341b680bb1816 0xe402583c90796 0x2162000c0010052 0x17dc42c400d95a2) (w 0x40888660803b 0xa63558a308047 0x20d201cc35b161d 0x17ec42b403b8bf6)))))) (q (q (q (q (q (w 0x17e00088d08097 0x223a031c17b05c9 0x1812032c5f70bf6 0x54c5ee40758002) (w 0x27e0f881688127 0x24ba057c00113b5 0x1ba423340bb8002 0x1072068c00106b6)) (q (w 0x423540d58002 0x3be000846881bb 0x108a078c00108cd 0x421240f38002) (w 0x40e000841e81eb 0xe62086c00108d9 0x41cd41318002 0x4fe0008396826b))) (q (q (w 0x27f20adc0010739 0x4566416d8002 0x626000856c82e3 0x11a0c7c0010be1) (w 0x403840478002 0x64e000838280e3 0x1b5206cc00101b1 0x434141998002)) (q (w 0x6ae00082e88353 0x24420d8c0011161 0x447041b38002 0x75600084be83a7) (w 0x23d20ecc00115f9 0x9411840018002 0x9612a829102d6 0x1a540efc89b05ed)))) (q (q (q (w 0x79e5f28aba83c7 0x2a72101c5f71119 0x17445d7420588a6 0x2a74105c3c91576) (w 0x169c2d2820501b6 0x1242102c3c910d2 0x79e101886903ce 0x54c434860715ad)) (q (w 0x78e2f681e2843b 0x1ac039860901b1 0xb940e081e30572 0x175c14c826d0a6a) (w 0x178c2f385510a7a 0x21a42dc85ed13ee 0x169443b83b11066 0x1cc11680d883c7))) (q (q (w 0x165c0f1421f80d6 0x113c1ea8741040a 0x79c10e886915ae 0x30c07941e38406) (w 0x80e2fb884883cf 0x325443d86b901a9 0x83c09b804e840b 0x13e2ad8393012a)) (q (w 0x40a09bc5f70fed 0x1da210ec5ed0c2a 0x17dc43d42258bee 0x9164d880d4846b) (w 0x8a124c5f710e1 0x2340ad40238906 0x6444b380f2811b 0x1d12125c5ed01ae))))) (q (q (q (q (w 0x9762fb883700e6 0x98e19189b302b5 0x3d2134c5f7106d 0x168c0f1426f87b2) (w 0x9ee2fb888284eb 0x266a10ec0d70439 0x175a14ac3cd0aa2 0xf3437e429f96f2)) (q (w 0xaae29e84308547 0x1f62158c12117e9 0xa4c158407580ea 0xa4e3618c4b132e) (w 0x432160c15309e1 0x2b02161c56b0f72 0xa2416d42c792b6 0x8a650b82288513))) (q (q (w 0x7c46168a770021 0x159413086448593 0x5aa173c2ed0ad6 0x82416d825514a6) (w 0x289a0b5c12518fe 0x2da2174c5e7150a 0x320a17cc2b912d2 0x235460b42fb834e)) (q (w 0x265c04482fb0666 0x2fa40d6836285f7 0x33405c42ff84aa 0x68c64140cd87f6) (w 0xc3e1ad8b26861b 0xeb2194c57f1581 0xcc6198832d8286 0x16c421b8c470921)))) (q (q (q (w 0xd161f0810c867f 0x19455d83cd1571 0x82a1a8c6590492 0xd8603286590492) (w 0x112c1b085a501b5 0x19455d83cd08a6 0x9121b0c6590492 0x11cc0c3801d07c2)) (q (w 0x1f402883ff0462 0x2540338239001e 0xe4c26c84f3041e 0x157c2ab804f0ab6) (w 0x80c227843904ea 0x2aec1e684950896 0x13e32c824900ca 0x220c54b8bd30039))) (q (q (w 0x325402785170a66 0x10e413a855f10f6 0x9a41a8844b0406 0x9240328abb06c2) (w 0x13e03285a50cb2 0x114028c5db0a5d 0xc9427f85050402 0x1b0448c80c30da2)) (q (w 0x131413183e50d8e 0x126c2ab84d9040a 0x10e42a382751106 0x9a441187bf06fa) (w 0x73c64a887b06aa 0x2aec1e6804f071a 0x112c10186590492 0x722033c36100ca))))))) (q (q (q (q (q (q (w 0xbcc006880f09fa 0x28d40338b65003a 0xd541c681cf10f6 0xd441b08269009e) (w 0x80c21c82750abe 0x19455d83cd0896 0x362fb86590492 0x1962027c5a9026d)) (q (w 0x892033c00d153a 0x203a04ac0d702aa 0x3424842058bee 0x8960678148841f) (w 0x3d4027c095009d 0xc8c15c868f12ae 0x9a41018065046a 0x1ac24983b100ce))) (q (q (w 0x83c03285a5001a 0x740a18474848b 0x124c12283d907c2 0x34032865904ea) (w 0x15f414f42458406 0x28144ff8c1f0532 0x3d4353869f0cae 0x92400e829507c2)) (q (w 0x169451a820f00ce 0x25432c82750abe 0x124c03285a9026e 0x3d2131c203001a) (w 0x2454061813f1656 0xa7a14ac6530caa 0x8dc2aa852b0b36 0x36411781eb0462)))) (q (q (q (w 0xa0c14c81870322 0x91c131829513fe 0xec403382690bda 0x914124820f15ae) (w 0x157c2d28a35046a 0x4dc04a865904ea 0x3424980650b52 0x97415c41eb8406)) (q (w 0x294435180d9122a 0x266c1f0855301ea 0x19c13485ed003a 0x83c1e683d50762) (w 0x169451a8235048a 0x25432c82750abe 0x124c03285a9026e 0x7ac1028203001a))) (q (q (w 0xd5460180d884c7 0x17b415c813f04ba 0xec403382690406 0x289a12ec65907aa) (w 0x1a3c4ab80f507b2 0x7ac102826304ba 0x8d42d48137012a 0x83c10180650b4a)) (q (w 0x7ae0068493048a 0xc8c11a85a500c9 0x19c134820303d6 0xc8c2d2823483d7) (w 0x15ac1238136848b 0x2cdc1ec85a9040a 0x4fc00e8355160e 0x1b0448c8a05056a))))) (q (q (q (q (w 0xc8c24d84c50d8e 0x9d426c84ed046a 0x19c134820300ca 0x196410783cd0762) (w 0x4fa11ac1eb04f6 0x27fc48a82051672 0x25407a82950d46 0x175c14c85a9026e)) (q (w 0x2c1c24983d90816 0x80c006806504ea 0xf341d8806704d2 0x1964107824915ae) (w 0x124a04ac23503d6 0x1a3c4ab80f5009e 0x25400e83e1056a 0x34032865904ea))) (q (q (w 0xec403382690406 0x9140f5827b041e 0x19c134820300ca 0x765f981e4801b) (w 0x3603285a70019 0x16c42d3809119d5 0x17ec406404f801a 0x19e2fd888a80cb)) (q (w 0x7f2048ca9d19d5 0x81c5d183790b8a 0x4de2fe8184812b 0xf0409b831914fd) (w 0x2441e4800d078a 0x7ae2fe8884830b 0x1d8a0c2c1850921 0xbdc14d820382aa)))) (q (q (q (w 0x64410d88a50cce 0x8162fe85ed01b2 0x5ec136834f0bad 0x21d410281f305ca) (w 0x2442d485a50fe2 0x17f400688f703a2 0x178c285849302a6 0x342cb81850bce)) (q (w 0x12441e283c1026e 0x8ec52742058122 0x73c373420f82f6 0x73e1e38a2b0636) (w 0x2440e7859714b1 0x341028531009e 0xf241a44185830a 0x6161028185039f))) (q (q (w 0x2022102c5a90121 0x27fc13f810d0c76 0xbdc333894b1242 0x7ac28a83e106aa) (w 0x17b435485a30f6e 0x214c0488597030a 0x5543b180d70536 0xf0409b800d0926)) (q (w 0x13c4218491078a 0x81454e85fd0fe2 0x7e410782e4830b 0x14542d0813902d2) (w 0x14e42f384771816 0x2e7c2cb88cf06da 0x254c1e2813714fe 0x342488493018e)))))) (q (q (q (q (q (w 0x13c0c286a90b4a 0x33aa048ca9d0122 0x1e6465640c788a6 0x8e40bd8173027a) (w 0x2a1c0a1808908ea 0xc4c18888c71382 0x31c1a985570a7a 0x125422983471602)) (q (w 0x616048800d069a 0x32c20fcc5fb1101 0x2ae40c242058bf6 0x2f2c048834d06de) (w 0xc4c1a380c71812 0x616048800d0622 0x11d41e4832d0929 0x2441b2831b0812))) (q (q (w 0x2862107c185039e 0x197c0bb80d9005e 0x2684513806505ca 0x17b40fc84950272) (w 0x179c57285170812 0x4e6084800d081a 0x4e210dc23101b1 0x83c1cf83a5089e)) (q (w 0x2b94204853d08ea 0x61404881cf0636 0xdbc1b28355001a 0x254c55d413986da) (w 0xd9409c8ceb041f 0x2d8a09cc00d0122 0x8e622782358b46 0x4e4048804f19d6)))) (q (q (q (w 0x2440278238848b 0x5dc10242398272 0x302c0b9c17502e6 0x8e41e489470ffa) (w 0x87209cc139048a 0x222c3fa840507c2 0x2e42d585b3047a 0x11443b38143028a)) (q (w 0x17ec21c8409081e 0x564109855a8173 0xc6c22c853b0726 0x17ec05c884682b3) (w 0x24403f817302b2 0x36c4a381390096 0x3424a83ab009e 0x2e61e481cf030a))) (q (q (w 0x113c06d82a30635 0x6140e780b90792 0x2e6006804f0122 0x2e4a06dc3c1026d) (w 0x33ac22780db0b4a 0x614048804f0172 0x34c00f80508173 0x3c41c381d703c2)) (q (w 0x13fc2828aa9179a 0x1bd453680c30d62 0x33aa00fc3e10de6 0xd9c5d88137089e) (w 0x2e40c28091001a 0x1e4c0168d0080a3 0x10e4609831d00f6 0x1441e18b3482b3))))) (q (q (q (q (w 0x34675886d0792 0x2e409c8185009e 0x82c04841758bf6 0x15920bbc0b902ea) (w 0x176406c801f1496 0xf8443e881d0f6a 0x7ac1f0849b02b2 0x214c43a876310fa)) (q (w 0xe341d981771086 0x342f680511576 0xd5409c8439009e 0x24422b85fd0172) (w 0x7e2fe8c2702ea 0x113c00f83c901b5 0x7e0ba81850122 0x4440a985fb0f11))) (q (q (w 0x179c2d9847881b7 0x36c3c94159801a 0x5640ed806507c2 0x16ac03341758abe) (w 0x125418e817502ef 0x15c02d83c9075a 0x33ac025800f00ba 0x1034227805106f2)) (q (w 0x10e40278319062a 0x2e41aa81390122 0x2a7c0064051803e 0x29bc102405799d6) (w 0x13bc02b82330273 0xd2c1c6855b0aae 0x33ac22c81cf0792 0x614048804f001a)))) (q (q (q (w 0x13e028801f0172 0x214a028c5fd1011 0x169402740578bfa 0x17f43b1401f803e) (w 0x2462fe8842809f 0x2e600f81570929 0x7aa00fc3cb003d 0x7c05c41758b46)) (q (w 0x2e63588a30803f 0x117c2c584070de1 0x61627f86d313b2 0x75e0fe805d1249) (w 0x7e20f0c5cf0bc5 0x2aec01d420b9576 0x78c0334213803e 0x17ec55d887883c7))) (q (q (w 0x345728b668473 0x91c10e4245891e 0x17ec20287f50ece 0x9166498244843b) (w 0x8dc10781390019 0xf3400682450466 0x83c25c8aba841f 0x8740324245879a)) (q (w 0x135c0cf820505ba 0x341f08c1b063a 0x17ec461419f8b66 0x157c25085e7033e) (w 0x12f41d88439001a 0xb940078068833f 0x5da034c25b0166 0xd2c2a8853d033e))))))))) (q (q (q (q (q (q (q (q (w 0x2c1c025835b081a 0x7c2478b670812 0x14c41058213048a 0xf3410784b9001a) (w 0x9c03e8166833f 0x964165822d0456 0x179c13585af00d2 0x154c29e83d50af6)) (q (w 0x2d9c204840f081a 0x12941e684b9091e 0x341078531033e 0x78c54b89a8843b) (w 0x12c0cf8239043a 0x2d9c55b8409160e 0x14c4109820b048a 0x3410784b90a2e))) (q (q (w 0x123c1e68439003e 0x24343208130833f 0x135c0c385ed0bf6 0x145c2a88a970472) (w 0x67c06c83d5003e 0xf8460d831d0bda 0x84c1ad83b11352 0xf340068bb10416)) (q (w 0x2c1c0258b2d0872 0x111c2278bb10942 0xf3400f800d0632 0x254c006419f83c6) (w 0x2b5c204819e841f 0x1b0c629419f841e 0x894079421d8af6 0xedc166868f12ae)))) (q (q (q (w 0x16bc11c80690646 0x9ac10984390b56 0x14f4025821d001a 0x26a41058b070bce) (w 0x1034204840f163e 0x9d45b38ab71762 0x123c107819f0abe 0x341d883cd07aa)) (q (w 0x35c3fa4069803e 0x9fa0cfc5fb0ece 0x83e2f687f5080a 0x3cc35386570bf6) (w 0x16bc11c8323033e 0x10e410e823d0b56 0x84c2288409081a 0x3418c83151762))) (q (q (w 0x89622784471352 0x56426b800b066d 0x744277855d037e 0x2a5c28182050472) (w 0x179c28b853d05ba 0x42406d8065165a 0x1a7c53686ab021a 0x103418884390d46)) (q (w 0x84c1ad8069092a 0x78c1f084a10416 0x12c22389a9044a 0x102418c8bb1160e) (w 0x113c006801f062a 0x2aa42d9819e82b3 0x5645b4823908a2 0x10e422389a90426))))) (q (q (q (q (w 0x2c1c025822503c6 0x3400f84091762 0x56618a8319089e 0x2be39780af0e85) (w 0x12c54b85171659 0x2adc11c89a916e6 0x7c01d8439001a 0x60410241bf83f2)) (q (w 0x1fd2105c18302fa 0x195c14082138bf6 0x10140cf8aa90d4e 0x135c02585b3030e) (w 0xd4c1a389a916e6 0xc6c55b834b0942 0x82c5e28bb1037e 0x10e400f800d0bda))) (q (q (w 0x2aec0dfc1e302b2 0x345f2800d12a6 0xfb20dfc1bf00d2 0x82c0ac800d097a) (w 0x1a40df855f04ea 0x17ec43c41e386a6 0x13bc1558204844b 0x9d403481e3044a)) (q (w 0x6fc2f48a6f0abe 0x78e0348557001a 0x8e2122c3230495 0xec21c82450b56) (w 0x2adc4d48213003e 0x6fc2af82750416 0x7c27e890c8473 0xd2c11c8766848b)))) (q (q (q (w 0x157c13a82450416 0x78c29d85af037e 0x17b406c81bf001a 0x26ac06a42398bf6) (w 0x8942d78323080a 0x9ac10e83d90b56 0x270411b82050b26 0xd2c18d89a90472)) (q (w 0x78c29e853b156e 0x340ac84390bda 0x9d4105801f0076 0x14aa0f1c1bf0abe) (w 0x186427785e9041a 0x14c447e849f133e 0x1a40f18b5f07da 0x9d4105800d02b2))) (q (q (w 0x1fc2034c1bf0abe 0x5662fe88750b66 0x6fe03485a319d5 0x78e03485a519d5) (w 0x79211cc5fd10e9 0x2c34100801b0146 0x132c02184890a0a 0x6a424d8323152e)) (q (w 0x22f448a881d10ea 0x43450286a314da 0xf84081869f0d56 0x7c0f185fd06b6) (w 0x6fc0f582170872 0x1a4675844b0122 0xbcc035823e8037 0x35c0ac81a98cc6)))))) (q (q (q (q (q (w 0x6fc0f5801b019e 0x13c22580910872 0xd6c0348ceb08ae 0x55c1e784948037) (w 0x1cc331817482b3 0x8e42fe81590e7e 0xd6c00d80d903c6 0x112c04884390bda)) (q (w 0x33ac2278137062e 0x78200dc069018e 0x1b3406a4175871a 0x31c0ba8136837f) (w 0x1a40068ceb089e 0x33ac227844b046a 0x6e034801b00ae 0x5d600f85fd1061))) (q (q (w 0x17f443e853703c1 0x31c675844f026e 0x1a40ba801b001a 0x1a64b480f48037) (w 0x362063c1570925 0x144035887d11aa 0xae415a81870322 0x195c48a828113fe)) (q (w 0x35c07a86a70d46 0x16a43f885ed0536 0x169411c83230bfa 0x7ac2d3809107c2) (w 0x17f41018ceb0b46 0x6c24984910762 0x12044fc405780ae 0x7c0ab8c74826f)))) (q (q (q (w 0x78600d84930922 0x27fc1ec8a2700a1 0x13c14d80d701ea 0x1a3c32b895702aa) (w 0x2d8c1aa813f0d2a 0x2440f5832303c2 0x169c2d187f10472 0xec402b85a90b4a)) (q (w 0x33ac00d84910926 0xb8c049404f8bfa 0x14600681db0ef2 0x27e202bc1530925) (w 0x4fc098832100de 0x120424883b100e2 0xd6c48c86b11462 0x10400e828080e3))) (q (q (w 0x19ec20282470482 0x39c07580e3041e 0xc741938437019e 0xc1c1ec801b0bda) (w 0x4e200ec86b0426 0x3642ac86a1046e 0x132c2628ce909b2 0x13fc28b8201003a)) (q (w 0x1b5c32a86c70a0a 0x21ac3c4874300e2 0x17ec1ad8a8d0f76 0x15c0638b4703f2) (w 0x16c42538bc5044a 0x342f685a70b6a 0xc1c027801b003e 0xf7c1f0855f08b6))))) (q (q (q (q (w 0xe2c0e4401d87ce 0x34298850f168e 0x165c2eb4041803e 0x15642ab81c515ae) (w 0x17945d987a109e6 0x141427f81d10a2e 0xd6c54680710dae 0x1cd446180411082)) (q (w 0x31c2d485b90d52 0x20f43cf883b00a2 0x3400e89a903b6 0x116c183804f0036) (w 0xf9c1ef83e10abe 0x14140e88b5c803b 0x644140865314da 0x3ac0b9827701b2))) (q (q (w 0x84c2f680cf01ce 0x56c28b8a8880a3 0x310c19c806b169a 0x14421b814f063a) (w 0x89402081f90936 0x16d42d884a7080a 0x124c06d806502aa 0x6c00f89a9018e)) (q (w 0x4242af845b009e 0x1c60ef86d880a3 0x318c2f1851709fe 0x10414d8841151a) (w 0x5543ab86a914b6 0x76c41e80c70926 0x13c00d800d0bda 0x119402885a70b72)))) (q (q (q (w 0x116c1ec83e1003a 0x10658f8c60803b 0x3400d820b00ce 0x246027801d04ea) (w 0x874055826b0189 0x104c63085910822 0x15c24981550a62 0x34048801b00ce)) (q (w 0xf6400e82750416 0x16b44d44091809e 0x7413a80670122 0x13344ba401d809e) (w 0x5e41298a47055a 0x18642f482e50412 0x12441c58b070a62 0x12c02b8471144e))) (q (q (w 0x24600d801f001a 0x24e2808be30571 0xb6c0a781d100d6 0x47405580a70936) (w 0x314428884f1072 0x14f41398b0705ca 0x178c2f38a590a2e 0xec41e68ad70822)) (q (w 0x169413a8057003e 0x740488c630b4e 0x13c249815507b2 0x140200ec00d0036) (w 0x1242038c1d100e2 0x344a9801b003a 0x14ec2988b06803b 0x3c02e8c4c814f))))))) (q (q (q (q (q (q (w 0x38e2a88490818b 0x204c19380430bfd 0xec41db82b50262 0x28c0c286f90922) (w 0x15ac08680f102c6 0x276448c86b10b4e 0x126c27f86d30dae 0x230a09cc35b0b72)) (q (w 0x12441d882b50f7a 0x42c087847d0902 0x2464358810d01e2 0x1e043d6885b06b6) (w 0x23ea085c81900ae 0x2d6c2f080b70156 0x201416d82d90b52 0x2ae25c81091632))) (q (q (w 0x1abc48a821f0261 0xf442a980ab021a 0x13f4248873b0762 0x7442d2853b00ae) (w 0x4e408586d70a06 0x16e42ec85ed06b6 0x9d42af85a50a2e 0x3400d804f003a)) (q (w 0x13c25c8c608157 0x26ac07a410b8036 0x20e409cc0d70646 0x16a42d382990fce) (w 0x1d6408585970bae 0x2ac427849302aa 0x742d280e30bda 0x2ae006801b009e)))) (q (q (q (w 0xa643f781391081 0x165c2eb85a90b4e 0x124c0aa876118c2 0x12e42f680ab10e6) (w 0x742d280e30a62 0x2ae006801b009e 0x49459b80c514d5 0x179c2eb826d05ca)) (q (w 0x16a42cb89a107d6 0x38c05580a718c2 0x7c25c853d0a62 0x157c006801b00ae) (w 0x318202bc04f04ea 0x3457685e30976 0x15e02b804f0036 0x3d4140831d1521))) (q (q (w 0x17b41098405033e 0x2ba053c91b12ae 0x140c09881d1043e 0x16cc05386d30d1e) (w 0x554063801d0bda 0x2ae00d80570926 0x2ac062c5b11351 0x44a071c35b00ae)) (q (w 0xc8402180db026e 0x58c0518303064e 0x4fc098810d01e2 0x276448c86b10ad6) (w 0x1bc436986d70966 0x38c112849b09fe 0x7e4250851706b6 0xec42a885530806))))) (q (q (q (q (w 0x12446308a590bc6 0x13c1058493003a 0x12c2af800d0036 0x144086404380ae) (w 0x1ac420583b1076e 0x1bd43b68491122a 0x1bc42b285170de6 0x2d1c0fc835b0936)) (q (w 0x6c00f84bd146a 0x13c2af8bc5003a 0x15f402b804b001a 0x1cc09840a38086) (w 0x8dc34780af01b2 0x8142778559014e 0x36c03285b305c2 0x31c00e85ed00a2))) (q (q (w 0x6c027849302aa 0xd6c2af84a1001a 0x26a2028c05703f2 0x8142d884ef014e) (w 0x19400685b305c2 0x14408685f50d5a 0x124c0aa801d0bd2 0x16cc109857d0036)) (q (w 0x157c25080a3044a 0xec402581f906b6 0x13c56b859d0816 0x3402180570416) (w 0x15442a980aa80a3 0x28c11280510a2e 0x7e41ad855f0942 0x13c1d880570096)))) (q (q (q (w 0x15c0518225018a 0x36416280ae80a3 0xdd4289899d03a2 0x9fc032823d0562) (w 0x16c44d4819f13fe 0x159437b89650cae 0x1442988b470932 0x16cc10984050922)) (q (w 0x7c2f680a3044a 0x124c0aa80c7003a 0x15c2af8bc50036 0x10c2be800d009e) (w 0x22f436484ea8087 0xc141ac86f30c5e 0x159425785c10682 0xc8c25181bf0de2))) (q (q (w 0x86410d40518936 0x1404035818703a2 0x22f453682b90996 0x28e19185ed122a) (w 0x16ec3b380f705ed 0x19b435180f501aa 0xc8c24d80510146 0x55400e85470bda)) (q (w 0x6c02780570926 0x4243d9806480a3 0xd5432e8477166e 0x16cc0558213014e) (w 0x15442a98051044a 0x26a40fc84a10a2e 0x102c1f58a590bc6 0x124463083b10806)))))) (q (q (q (q (q (w 0x157c021845b0122 0x82c2498155003a 0x3400d804f00ae 0x14602b81770087) (w 0xedc0cf832300d1 0x16b402585af1352 0x124463083b1119a 0x124c0aa801d003e)) (q (w 0x19c00d804f0416 0x15c0fc82250086 0x14c4020401d80a2 0x82c0218067003a) (w 0x3400d804f00ae 0x1060eb81fa803b 0x175a021cc630bc5 0x12442f3826d17c2))) (q (q (w 0x20ac021404b8b32 0x7c01d801b001a 0x23fa021c01d02ea 0x2cc2027c7e319ba) (w 0x35c02780d900e2 0xa6415b87e30eaa 0x336c2eb8a2f0b52 0x10c28b853d0aa2)) (q (w 0x2964416882f0936 0x318402585970b4a 0x9d42fd85ed0922 0x5d400f882b0076) (w 0x36006801b003a 0x6e00682990001 0x3d200ec00d0001 0x3402f401f87c2)))) (q (q (q (w 0x6e00d85d68077 0x266a021c8a701b1 0xea025c50f0716 0x344c6404f85de) (w 0x15e0068bc280a3 0x2602032c0c300a1 0x1c7434a4067801a 0x1c65628a5c80d3)) (q (w 0x2460068c8500bd 0x1c2051c1551261 0x1c7c16a407186b6 0xd6c08640a785ae) (w 0x1f9c3f187ef07c2 0xf402f40ab8fe6 0x29aa057c00d153a 0x2c00485a70b46))) (q (q (w 0x241ca8a6a818b 0x29143f640c78016 0xeda06dc7f50bf2 0x16943fa406980d2) (w 0x55461b40e38fda 0x2fb40158a8081ef 0x9dc4b0410b91aa 0x44e2d680eb01ce)) (q (w 0x7c413b85ab0e45 0x4e65138c98826f 0x4e20b1c0890b56 0x42c08989610162) (w 0x2af44bc8089026e 0x1f9c5ff8aa88273 0x16946368405144e 0x2c40b187f30272))))) (q (q (q (q (w 0x42c6438961001a 0x33c08981370122 0x44e0448abd12f2 0x4e62aa81c30475) (w 0x58e2d584a109ad 0x1fc20b9c3c5173d 0x1fdc55881758792 0x14144e486e102e6)) (q (w 0x1fac3f985b70936 0x25020b9c7ed0762 0x1fc447887f7163e 0x1fd46368405015e) (w 0x58c3f681730b46 0x42c3f784a90272 0xd541c589790fd6 0x2240a58097075e))) (q (q (w 0x101404c8174815f 0x26600687f518da 0x1dc457680230fed 0x1fac04c81531282) (w 0x1fb2011c7e705da 0x142c09c802309ae 0x1f7c50c8a3f0a1a 0x25c0e88355015e)) (q (w 0x283c04383af040e 0x3ac06f802d07a6 0x2244bc814b155e 0x70c27c40238012) (w 0x2662d284d70aaa 0x340e881091445 0x2460b81f30fbe 0xb401580870046)))) (q (q (q (w 0x2240928ca6815f 0xb41d780af01bf 0x8c00480890056 0x2be0068a22805b) (w 0x21c46a81d10fbe 0x4e604480230212 0x2e0c07c857705a9 0x8ec0bf8b7d14e6)) (q (w 0x7cc52880970792 0x4e40178c13033a 0x3e6044802d029a 0x28fc07c81530251) (w 0x2c0048139005e 0x224016814d0046 0x338c2548a6e805b 0x28640ce8a750202))) (q (q (w 0x29243f840f98012 0xec407c87f70792 0x1f7c50c802f1826 0xb43f780890012) (w 0xf2437187f081f3 0x17a454a87f70762 0x1f9c08c87710952 0xb3c3f78089045e)) (q (w 0x49460b802f010e 0x8c07c802d0012 0x1fc42d1818c8273 0x140c24d85190fe6) (w 0x1fdc3578a6d0a0a 0xd542f48a9501ba 0x4e404a83ab071a 0x21c11781d1059e)))))))) (q (w 0x1dc4199802f0fda 0x4643f38c1718f6 0xb43f780f9024a 0x22400480230212) (w 0x47 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8590442552),(3,1338782651207984607975840436797446),(6,129),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(13,1121530463204868158),(14,507960),(15,12618090910408099020822),(17,932345190168977462),(18,56524034381555443589898378),(20,15385066493217537122330),(25,1040440927074992270),(27,16617053857904989653505839888341221385),(28,109412398870107956041179215),(29,62),(30,14564114495),(31,900821640501395593),(32,1053962721006289067),(33,12215238702),(35,827043686533867342118183862342),(36,13872496542763753201720),(37,8707921672962785812686),(39,55),(40,3506238),(41,8486466158036507517062),(43,522480785270915134),(47,1048638),(49,851282595698516124),(50,2809918),(51,3407934),(52,316944992623171196288982704190),(54,10478165015062468829203),(56,38689611206323248063561770),(58,133052584837233),(61,1035947225669755014),(64,9298240006266692165771),(67,932341341542989959),(70,100948294666186534225584137),(72,14362787926),(73,2190765187496243285937433220562958),(76,571996610170284746407102693518),(77,579416089308092343225110610058),(79,842269349062525062),(81,15302516889),(83,8633923006042299809964),(85,7018312956572696246452328841265178),(87,3959767066),(92,15827788350986566361114),(93,28186771518),(97,3514711),(98,9187532511430510329991),(99,73148646149317537614061647),(100,7822140149515227955340),(101,4381525409328206670678544033636487),(102,329429556983314167756427346892381201023123),(104,32342160285473544417697806),(106,1540279456911474758),(108,11677450286),(109,931005871429744064899861381174),(110,1558296054712582170),(111,66196326490274405834514570),(113,100063612026934),(119,1558296054712647706),(120,1558296054712647754),(121,1540279456911376406),(122,1540278906820018198),(123,963870386621177995),(127,12416393279),(128,819754099772031030),(129,1540279456911474710),(130,7969714099905612644415),(133,71031291772857638706069642),(134,1558295504352788506),(137,7637794319713375928374),(152,1504246261309063182),(153,386577386038278509654456906192164514570246),(154,1504246261309030414),(155,56523997470041351514079371),(157,48362825755861677396590730),(158,136355885244596),(159,1504246261309063238),(172,15302557841),(173,1504245711217672206),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,8080516178032026837126),(182,1024062),(183,133605360877715),(184,38690238400125904376971338),(196,38690238436154151035953181),(197,87971467477131),(198,623996742093032377856596467912),(199,28992077886),(201,1504253408134668358),(202,96218677297287),(203,10846928735012546469894),(204,32342381650910976496189482),(212,371416772203367158193119158346),(213,38689869460746876463071270),(214,467997858884264306003884032134),(215,1035927981128999046),(216,4464634545523806371902),(217,827014676003959742973000204302),(222,15975348772982795583496),(231,16175112399),(233,12483674158),(234,21270102391357545350548015330831818778),(236,846820508149126327687409426454),(237,14362820694),(238,176475576025114),(243,1932092624492609558),(254,1053937981860438154),(255,1053944578930204810),(264,594267742928275589939755794544),(276,623978908149531051570102501518),(289,94016834592794),(294,11289668611578937106450),(296,626472622208523650349258932401),(299,1094477526070542490),(306,102816753819802),(307,4612194984015327518737),(311,1540347076876484630),(318,1080966725309087856),(324,842274847426166938),(326,1085495068847669424),(329,8670951612624504545455),(342,1139543212648366256),(346,12322906976431257542726),(348,12322888959833724805134),(349,111829881547431942942285874),(350,37783396492986990253768733),(352,12550643862),(353,34760233285631686878838810),(355,103670111943436653801439257),(356,68915671611061580860604555),(371,503637012723911955489638223225871143288850),(372,76473487301162949479456914),(377,284757342233196325944452268058),(380,284757342233196325944519417870),(381,69823509795508911151956103),(383,41874475130959381266519405330233901190),(389,1310809),(390,6899906538517656944782),(391,264946977058599275319421034510),(402,103375480398456633684475911),(404,930969599781064652067789275161),(405,8671005660219421343883),(407,9298248979925070422062),(408,7933036814227859529863),(415,7969961829224957526150),(418,12765664862997775466522),(433,9298001285247925452954),(445,896316391606640786),(452,126941195970631135958482956),(456,14698152083),(489,96768768532615),(493,918844286824349742),(494,19109680895795185690677187267669344262),(497,14942313105852063088706),(514,136351656902713),(525,76473302905777058850865296),(567,8670956117324985647150),(595,1859799),(618,129207784546474),(624,2454431560583041301546289728946210),(628,13960290503),(629,7302553858654636807934968194465862),(635,842273747041992855),(644,103366643679386),(656,95667712679960),(661,1026919682631098536),(666,1089970077414260850),(672,1080994218401956012),(673,9298244509318241452204),(677,1067466375008968842),(688,130305953980587),(714,783706608773414975),(742,6937183316949163745137512682283054),(746,100616052613262),(769,14499438098204019736582),(772,68915671633582329186009230),(773,15089733908562725388294),(774,100616052523143),(779,238048227180570),(780,139104396075189),(782,3547409),(784,1035945575999660166),(785,3547417),(789,3547421),(790,14499591230488700059682),(791,14499591248083033849922),(796,3219763),(803,80273610948675),(804,8486466127797655748697),(805,80273610948709),(808,9150548933144977547322),(813,9150404814659709632569),(818,1035908187906162790),(825,1089951383434608754),(827,1080944184179867760),(828,702641815480746012),(829,1116972981198831736),(832,119859049332826),(840,113809252540462),(848,9335169526511208620205),(850,13208413754460270772294),(852,2040035),(853,3416411),(856,3514715),(858,64685206127272410331078795),(863,3383655),(865,1859767),(872,3416427),(879,1080962878159519856),(881,563012083009683536),(882,61147023387112470661561340508800090146),(886,1310801),(893,37783396492987540009639992),(897,3088753),(900,6715407537944660877366),(901,1026919682966642856),(902,1026919683100868776),(905,2974039),(906,38689574245281106435366974),(908,1049464069583937707),(909,7626800101776549144912080545464376),(933,684627416971264024),(941,120410416005259),(950,1139547061408858324),(967,71032878431571747421151432),(969,27506309415048039130251290),(971,837749804301860922),(974,927821796849270862),(976,963869287847886934),(978,981864992377716826),(983,10268885134),(992,1135006073687965820),(1022,120410483581067),(1096,196819561537603),(1098,113813011112078),(1099,2941249),(1100,846779546565034131),(1101,3547457),(1103,3449209),(1104,100616991817774),(1107,12215238719),(1108,124806851911818),(1109,1090001416650145997),(1111,940910601334199779887437021270),(1113,74962293209726508034818248),(1116,27808651550416138681237526),(1118,3481959),(1119,783709904019308590),(1120,842270998598467723),(1122,129207314825423),(1124,3023183),(1130,1058448728514674830),(1131,11142297325370740170794),(1134,12483739711),(1137,12483674175),(1139,11745280145),(1140,118209782169742),(1141,2170465435547780508135207559380998),(1152,125359023718554),(1153,1139543212648317130),(1155,37783396492986990253547545),(1156,113811198836890),(1157,963850593868234838),(1161,21475885115),(1162,3481935),(1164,3514703),(1168,3383643),(1169,3121499),(1172,1134987379708313724),(1177,96218006102151),(1180,113809789468811),(1181,100615448510488),(1182,71333338764784021524627473),(1184,125358554357967),(1187,132505044336775),(1188,16980058293),(1190,129206576603275),(1192,1657386792259280913),(1193,2072805),(1195,3449175),(1196,3383639),(1200,819735405792378934),(1202,3547439),(1205,2028466290842674116885172300431366),(1208,3416445),(1212,113811198787734),(1214,113811266068650),(1216,27918336062),(1217,824254950485975182),(1219,96218006110347),(1220,14429929535),(1221,12550611091),(1222,28723642430),(1223,120409073827982),(1224,78624410157102),(1225,102814740168794),(1226,8670811988390934077609),(1227,102816082477195),(1229,8707921672962785788108),(1232,14698586259),(1233,3383631),(1234,2842967),(1235,34760011924706101771681818),(1239,23287824446),(1242,1040432130981970062),(1243,100615851294873),(1244,8929260079443331440723),(1245,783706608773414958),(1246,932347939015483531),(1249,3481969),(1252,3383659),(1257,842274297670394003),(1260,3449203),(1265,76171219020309195453202601),(1270,2454451367623817491130021256298518),(1277,8633913946059842347066),(1281,1053937981860438159),(1282,3416435),(1283,7651115062),(1285,8486466158039661658246),(1288,14698045582),(1292,8633913992245169733770),(1295,14429921343),(1297,70372703944730),(1299,14698561723),(1302,1711436585461702748),(1304,12765628834750780792858),(1305,10334953487),(1306,16242229475),(1318,120410416308363),(1320,1058448728581857422),(1321,120406859178123),(1326,28455206974),(1328,810743601982406702),(1330,133053121708095),(1332,100616790794378),(1333,599233709255209296722970951818),(1334,3481963),(1336,130303873360014),(1337,103915594293390),(1338,139099966382222),(1339,96218677321870),(1340,981886983818403975),(1341,8633913992245169840270),(1342,71031291808897980798419078),(1344,98416425255046),(1346,1103514963975757970),(1351,837768498281513018),(1353,284758551601751309691830812694),(1354,71333560152741101678542877),(1355,284758853980834210783664201807),(1356,96218006110353),(1358,16175005903),(1361,8080511659036887793727),(1364,12618090910408166268950),(1368,1657393389933256784),(1369,3449191),(1370,114363102478511),(1374,842273196279382070),(1375,136351858401432),(1377,846779546699489450),(1379,113813011087535),(1383,3122240455364105195389349438561857214248787978),(1393,1646752),(1394,139104060383445),(1400,8043618171438351753274),(1404,2744641),(1407,8670987648019868237962),(1410,71032804599555056316268682),(1411,1053962723422486732),(1412,175930249560120),(1413,120409141239986),(1416,8634040080387332194393),(1417,134702725243050),(1418,114363102093451),(1425,8671005660219421614219),(1426,14698561611),(1427,227808473316528056540720521230),(1428,309521584070549423609587408922),(1430,1139547061408858329),(1431,29059186744),(1432,101716571013289),(1433,69521130771167260804972683),(1435,14698496187),(1437,824254399454986286),(1439,76171182131347190535807180),(1441,19109822912278910582534009236425588762),(1443,76473450479738995181469900),(1445,8633859902864313901102),(1448,842273747645841542),(1453,1089975025887764626),(1455,1139543212648243401),(1457,1089991520709935306),(1460,103367400792108542938767439),(1463,986388935453499547),(1465,73148646149317541506957516),(1466,13577380161131920351249),(1467,76471531802160004332847150),(1471,139104597008565),(1472,139104932552885),(1474,117109666349102),(1475,6936818045462168944774),(1476,136128400889713847613745612530154444308486),(1481,8486479672687237652682),(1483,139104597156043),(1484,1085468127255666827),(1488,76473708765686172980248776),(1489,114363102224523),(1491,13208413748962376736809),(1492,114363101986891),(1498,113812742340747),(1501,1094477525197996179),(1508,936862535436583047),(1510,12618090910408166268998),(1511,100616052621459),(1512,131953073193023),(1517,819741454247182390),(1519,1139544312226742453),(1521,2974031),(1524,6936818045460759527558),(1526,1058448728716075162),(1527,22482518072),(1528,175930451370009),(1531,120410617757883),(1532,614092012594657280801826586802),(1533,102816485294234),(1534,788210208669253766),(1535,23019388984),(1538,986406528444915883),(1539,8486322025257252274310),(1541,14698496147),(1542,10537353358),(1543,12550643854),(1544,120411087610010),(1545,114363102445743),(1548,842258351731556380),(1553,1058470171944280203),(1554,6862977020473640075402),(1556,8670811988390866796691),(1557,96217603424391),(1559,120410684416142),(1560,968374536943911051),(1561,100615448510550),(1562,824239005419749478),(1564,824254950485901447),(1565,9298244509316563935374),(1566,72846267097939447437975686),(1567,810743601982406719),(1568,120409141239978),(1570,139101979771053),(1573,71032730812578761746538634),(1575,126456051843135),(1576,12215124031),(1580,139100838895797),(1582,1116995522328051832),(1583,842273747041992846),(1586,8670987630975894372491),(1588,1058466322915647630),(1590,9150548930945954291766),(1591,8855378519866314449039),(1592,74959009283906837427200087),(1593,891813343278465159),(1595,1085468127255675049),(1596,120408000118923),(1597,8634058125027780444298),(1598,6899884020519520125071),(1600,102815545647238),(1601,842264949606695046),(1603,84122774093878),(1609,16175112368),(1611,100616052646035),(1612,4746653365566915461932287771361414),(1615,100616052621465),(1617,824254949210833034),(1620,34759975017706604842237978),(1623,828762948696924295),(1626,13355924648408021327914),(1627,13651113095330339184727),(1628,783714851821633582),(1631,76171477310752275358351477),(1632,8929151952371149840465),(1638,103367622207080622914215958),(1642,1139513522210095258),(1650,1878060425422651434),(1651,1035926881885814886),(1659,1085496717511090311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb60448033180d 0xeac016805d0135 0xdea019c089075a 0x16449c898702aa) (w 0x224016809b001e 0xde204ac0230226 0x17404dc9611422 0x22404a83af0716)) (q (w 0x3e601181130066 0x16c5da80f71271 0x3e460385b10136 0xcc04a83af0716) (w 0xce01181130112 0x52c04ac0970475 0x14442a98a7114ee 0x304c1188c0709a6))) (q (q (w 0xcc044802d12fa 0x2540a6409b8046 0x154c4b0809b015a 0x304c288837114e2) (w 0x29dc01684d3075e 0x2244be8c070462 0x2ba016c0330046 0x74408987df0212)) (q (w 0x77204ac023005a 0x343f389130222 0x1f7c0a98771118a 0x2544bc814b0162) (w 0x25840e881130112 0x8c019802d03ea 0x2bfc4d780aa8047 0x16ac2d884d30122)))) (q (q (q (w 0x8c1188a77035e 0x1f7c46e81110486 0xb63f3800d001e 0x3ec055812d01e1) (w 0x1a9c34f86230d56 0x31b420283e1199a 0x16ac2d287f30fea 0x1f8c1ad80910e9e)) (q (w 0xb1a019c7e70fde 0x10145fc80f30afa 0x1d3c00687f518da 0x1c4c65a40958122) (w 0x1fcc1f0849b01ea 0xc8c04a809b8b46 0x1fbc0e880330fda 0x2c408582db0122))) (q (q (w 0x53c0678a8101ce 0x1f9c0168abd1316 0x284400780230fc6 0x256176803a805b) (w 0x4dc4cb40ad8fbe 0xb44b080ad157a 0x16ac0638032805b 0x2ffc07940338fc6)) (q (w 0x340628c6d080a 0x23415a40af8122 0x1a8c311891501fa 0x31b420280f30d4e) (w 0x26c1ad80910e9e 0x1fb419180af0fce 0x1f8c08587ef0066 0xce04880cf0012))))) (q (q (q (q (w 0x74401988dd00bd 0xac006872f0462 0x53c0aa815701d6 0xce01680230296) (w 0x2360848a230fbd 0x145c4c68a950171 0xb3c3f787e700e2 0x3404688d5024a)) (q (w 0x314408480230fc6 0x8c40e880330282 0x2363b8802d0056 0x136415280350379) (w 0x1fc431585430266 0x120c51882670d66 0x1e443f087e90fee 0x145c54a40358fde))) (q (q (w 0x24844e48a310a06 0x2e04202409b86b6 0x1fca057c00d0602 0x140c24d851717be) (w 0x164c2db40b18a0a 0xf6421b8b810bce 0x1ac44c0810d007a 0xd405886d70da2)) (q (w 0x7a4167835b0202 0x294411687ef03a2 0x2dfa01ac7ed0212 0x88453a81011626) (w 0xc0415281328163 0x1acc44d862b0173 0x2c43fb84831462 0x1e443f087e90fde)))) (q (q (q (w 0xc02058c00d0e5e 0x24419184cb112e 0x126435484a7080a 0x1fb401a80b11896) (w 0x61c0d3819d005e 0x42400b80090fc6 0x1f9c3a7800d0e5e 0x26c33380ae805f)) (q (w 0x2be24180b8806b 0x145c3468a950051 0xeec2a6831d056a 0x8dc0e387f10062) (w 0x2bc3fb80350e16 0x26c33386270dc2 0x23540e882cf0fde 0x1f9c0178231045e))) (q (q (w 0x343a780ad024a 0x23447387af0e5e 0xb400b80330212 0x1e443f087e90fd6) (w 0xa63b880230fc6 0xa40a18c510075 0xbe2bf8188805b 0x1254571841b1659)) (q (w 0x3332019c0ab0926 0x1fd43f98033134a 0x2632019c11108b6 0x1fda01ac32303ce) (w 0x1fcc01983e1005e 0x1f8c01a87ed0b56 0xbe00687f518a2 0x1fac01789010fcd)))))) (q (q (q (q (q (w 0x6ca017c149019e 0x145c4c6893d1232 0x1fbc1c887e700e2 0xb6c5f681d10446) (w 0x34636802f0fbe 0x1ac3b880230fc6 0x2a0462880790e5e 0x39c0488c870e9e)) (q (w 0x1f44b0802d0292 0x192017c0290106 0xc2c079403398a2 0x16943f683230066) (w 0x33c0738091005e 0x258401187e30292 0xb4014808300fa 0xce1d88490805f))) (q (q (w 0x32d436b89190366 0x1fb43f7849b0fc6 0x7cc2098a070b62 0x1ac0e88c050fce) (w 0x169c2028001007a 0x8c04a87df02aa 0x1c60178029001a 0x1c416d80b7067d)) (q (w 0x1f44b08001007a 0x1f7c00681450106 0x1014014802d012a 0x8c01781550b4e) (w 0x12441c58b7280e3 0x258423a83f3166e 0x2543ef808300fa 0x1c40118029005a)))) (q (q (q (w 0x4bc01b808e811b 0x1874355810d021e 0x1a54346847d0902 0xcc1ad813101a2) (w 0x1fbc04687e707c2 0x1f8c3c887e10fd2 0x5543a7809d00d6 0x1cbc01780710122)) (q (w 0x20c4b0877100f2 0x157c011802900fa 0x101459786f68067 0x312c24c86a90ad6) (w 0x8f4006845b07c2 0xdc23a87e6806f 0xcc01bcbed016e 0x1f7c038809102aa))) (q (q (w 0x2584016802f012a 0x8c014807d0106 0x172c06d87088067 0x1a3c368889f0a06) (w 0x1f9c1ad815b0d1a 0x88c19187ef02de 0x31b420281d103e6 0x168c5dd87ed0fea)) (q (w 0x3403587e30b56 0xed45c4408d8122 0x2ac38a8325063e 0xf841ad8bcd0366) (w 0x1e443f087e908b6 0x30c48c87f30fc6 0x23e3f7898d0d62 0xe3409882231279))))) (q (q (q (q (w 0x2dc5b9835505b6 0x1f9c23a8c11166e 0x1ac01187e3011e 0x258404e80790e5e) (w 0x10e4048808300fa 0xf401b898d1232 0x24404687f30066 0x3404a87df00e2)) (q (w 0x2584016802f02aa 0x1dc4014807d0106 0x31b401a40298046 0x16ac2d187ed001a) (w 0x20c09d8960805b 0x52c4c38a990292 0x242017c02902a6 0xc8c071402d805a))) (q (q (w 0xce1f080f5199a 0x1fcc01986170d4d 0x24411881d1005a 0x1d3c06780eb0056) (w 0x20c49987e7029a 0xbc0848bdb0236 0x314401187e30fbe 0xca015c02902a6)) (q (w 0xb405d87f312ae 0x39c3f3874f0122 0x344b080cf190e 0x261c0a489010106) (w 0x31440158119181e 0x1f8c3f5802902a6 0x9f45c340238046 0xb8436f40298346)))) (q (q (q (w 0xa60cd802905ba 0x66c36f826d0421 0x68c13e402b8346 0xbe0b68888805b) (w 0xc8c24183e1061d 0x1ac0b5883110a6 0x16d40a789791086 0x28d4288887d005e)) (q (w 0x1e140168257110a 0xac10a820905be 0x22240d288750346 0x68c5c340298052) (w 0xa60d1827d0052 0x8ac598820d0dbd 0x16a415f402b84da 0xa4015402d84da))) (q (q (w 0xbe1ad81a88057 0x11dc09e8b9706ed 0xbac017885308ea 0x25e4418814902a6) (w 0x110443a802b059e 0xacc43e88870b66 0xb40bc81c5132a 0x9b43b185b51086)) (q (w 0x265c2d7888501fe 0xb2c0ca86768057 0xa4015829704aa 0x126c161402b932e) (w 0x21d4084887d06b6 0x26d40a788d51062 0x95433b8083010e 0x214c1f08997047a))))))) (q (q (q (q (q (q (w 0x16d4421802b1882 0xb601485af110a 0xa40168ac3052d 0x30ac33b402d8056) (w 0xce4cb825505a2 0x182415e89491111 0x1104041878510a6 0x221c13e8119024a)) (q (w 0x3fc2d4876305ae 0xb401982970532 0x221443285b51086 0x17c01580290b5e) (w 0x9f44604029801a 0xa407280e90cee 0x8c403e80248057 0x96014802b0522))) (q (q (w 0xa401281f114d1 0x114422a8ba0804b 0xae119870c8053 0xb61278c770456) (w 0x7a019c00d0069 0xb84622401f8646 0x1f4c54987cc806b 0xde3ec87cb0faa)) (q (w 0xf603f81f10461 0x1442038c0751109 0xeec09a407583e6 0x704132852a80ff) (w 0x26f41e98166811b 0x32a2047c089045e 0xc41d5831d06aa 0x1f6c14b84410396)))) (q (q (q (w 0xb3453085a90342 0xbb43e282dd05c2 0x2f243c740318212 0x2f241ed409b9282) (w 0xbb43e280a7006a 0x1f442f68b851282 0xd545c98490806b 0x15ac37a86b1021a)) (q (w 0x1f5424d8035047a 0x1f2c1f080310136 0x1a444dd814d0662 0x48408e87cd1676) (w 0x1d343ec8109024a 0x17b45c289410146 0x1f142d987d30fa2 0x110401b403185da))) (q (q (w 0x1f2c17487db0656 0x23a406785a91676 0x8f412a8691029e 0x1f44051874d05ae) (w 0xc417687c50b66 0xb2c3488c5e806b 0xde17687c504aa 0x26e0a78ba31675)) (q (w 0x280c59d846f0199 0xb6c04d89910d22 0xb8c17080370b6a 0x2504018803505ba) (w 0x1f242f680a3170a 0x16bc17687c50fa2 0x1f6c19781d48063 0x16d42d48cb90f96))))) (q (q (q (q (w 0x1f7424185ed0fa6 0x1dbc2d787d9029a 0x48459d86910232 0x424092811d0f9a) (w 0x16cc17687c50f86 0x2ea407840358f86 0x33c554869f0d56 0x17b45c2894107c2)) (q (w 0x1dbc45f84830fa2 0x1f1452687cd02a6 0x3b43e587dd05da 0x394348814b1676) (w 0xde3e188a10f86 0x6b404dc15306c5 0x2143488be904aa 0xdc0a48939029e))) (q (q (w 0xde3e182ed0f8a 0x53c04282ff0d21 0xdc4db80e11272 0x1f0c3e48031006a) (w 0xbc417782ed0f8a 0xb4c539823a8063 0xde1778022806b 0x13a435a40858062)) (q (w 0x22404ec0ed1946 0x16d403d40a39826 0x202450c8a9d034a 0x29e04482ed14f2) (w 0x2a742ab85d108b1 0x28b405385b5004a 0x248418a838d0e22 0x2c5406e8c7b06f2)))) (q (q (q (w 0x28c4bc87af0212 0x304c095808908b6 0x29e27d8ab506aa 0x7142d488b30475) (w 0x8bc0f482d1195e 0x68c17d8087071a 0x264c4268c7b06f2 0x2c5455a8089024a)) (q (w 0x2dbc3ff40ab92f2 0x25e458a80ab1432 0x274055c08905da 0x304c04484fb014e) (w 0x21443fe8ca2813b 0x264a053c0890156 0x1ffc4bc88d50346 0x29c4a68c691946))) (q (q (w 0x2352053c08905da 0x16cc31040ad861a 0x25e40568a790b6a 0x4ac044894d1946) (w 0x2ba058c45b1826 0x1acc00b889b0c56 0x4743b080dd17fa 0x265c4bc87af0212)) (q (w 0x217c3d8881b0146 0x17b417680b1100e 0x29c55a83550112 0x328c05640a3813a) (w 0x28c39e8731129a 0x27604482ed013a 0x328c59181f51369 0x432051c08901da)))))) (q (q (q (q (q (w 0xf841aa85dd1246 0x10440ed8a0b0afa 0x29e405a80a90b6a 0x28d459f87ff0252) (w 0x250440580810b66 0x42424788030b5e 0x28c4bc814d015a 0x176404485ed05da)) (q (w 0x3262040c3c90782 0x25e45fe811f0b6a 0x32ba057c0891946 0x7a4168823b038a) (w 0x68c043822f1432 0x21e0448ca312f2 0x21e04385b3015d 0x2be40386e31011))) (q (q (w 0xf453b82910069 0x265c047812103e2 0x21c00780af006b 0x2741d883c90102) (w 0xc4044808505da 0x22401a403d8256 0xc741374035801e 0x11cc067895903b6)) (q (w 0x1d6c3708c31158e 0x2bc4558812306de 0xf2401a88071012 0x21401882ed0762) (w 0x1ec54e80348103 0x1ff407689b50ffe 0x20460980ab1746 0x22404282ed0012)))) (q (q (q (w 0xf24055407b8062 0x21403d8ca3010e 0x2cfa03dc0310112 0xf041e48af10d86) (w 0x13ec05180a7015a 0xbb401e848300f6 0x17640188089010a 0x4843b9403d8256)) (q (w 0x22417689090316 0x30f461d8b3280f7 0x7c401a89b50792 0x28c03d81530ee6) (w 0xbb407480ed1946 0x21401e85d90112 0x16a40c640358062 0x31ec17d83c9128e))) (q (q (w 0x49408e8679010e 0x54c3b98997015a 0xf401a8979029a 0x21404482ed0bb2) (w 0x16a422c40358062 0x251c1bc8315153a 0x4740438c7b17fa 0x25e42da80ad024a)) (q (w 0x179a01ec0890f5e 0x33dc542823b00c6 0x286461280df08e2 0x68c53c85b5045e) (w 0x5340a989790016 0x1042031c5af0112 0x2504247871b0afa 0x1ab4609889f0792))))) (q (q (q (q (w 0xaa43c9810d063a 0x203432883e106aa 0x16d42d481db1416 0x2a8c05a80a90ffe) (w 0x202c2d9806317fa 0x200c3a8880f0b5e 0x5342f682ed007a 0x25e408480890f5e)) (q (w 0x26d42da833a807b 0x16c02c8ac7112a 0x2244bc803d0012 0x282c02e89828013) (w 0x328c07485b3007b 0x2600480ed0112 0x16e09081f109ed 0xc404280350011))) (q (q (w 0x1644da80528013 0x2e8c04b822e806b 0x242401e89b5034a 0x3a40768ca3006a) (w 0xc400488e70112 0x179c41b4009810a 0x9c441a8441057a 0x3fc30485a90eaa)) (q (w 0xb3c4198caf0532 0x68c11885af05a2 0x4644138bfd0eee 0x20944158125023a) (w 0x21417687fb0b6a 0xd60a780090062 0x2cb42ac8c6f0921 0x1b6201ec3150622)))) (q (q (q (w 0xf428b8501165e 0x20cc24d8299019a 0x7445f6882f0b5e 0x54c1b180ff0446) (w 0x7342da85ed0b52 0x226410482650a56 0x20b45e7882b0512 0x95401889d30b66)) (q (w 0xbb400487fb023a 0x152c3b64053810a 0xd8c0298b371342 0xa241328bcf02a6) (w 0x9544e985af0b52 0xd4041879d023a 0xc417680090ff6 0x1fec0188997010a))) (q (q (w 0x1e7201ac2ed0012 0xd407480e500b6 0xc404280090ff6 0x3a40a7400985da) (w 0x49401ac0830063 0x16e0908c1880a7 0x235a02ecb7703a5 0x2c9c004406385ea)) (q (w 0x2062f9832880f7 0xa2042c9ed0011 0x2d0c004402988ae 0x23e09082c8810f) (w 0x1db204bc30707b9 0x49c529403d807a 0x23e03e808e813b 0x155a051c1271181)))))))) (q (q (q (q (q (q (q (w 0x14cc025855b0e32 0xaa4406404b89aa 0x12c5a340a78ea2 0x32d45f1815a8097) (w 0xae11b802a8157 0x262057c32301a9 0x56a04cc50d0442 0x19455440b180d6)) (q (w 0x2d60068a5c80cb 0x1a9205bc35b0261 0x13fa05cc3230936 0x131a062c37f070a) (w 0x2012063c1b9036a 0x2fc2068c8070936 0x199206dc66f001a 0x384499898b132e))) (q (q (w 0x20c33240dd82aa 0x5240a6811d01bf 0x246405b40e3932e 0x140c2ae86d70762) (w 0xc5401e85170a82 0x3340e88223039a 0x21ec66a82db057e 0x16e43248abf057a)) (q (w 0x54c3c080dd0b6a 0x274c14c825501c6 0x16bc43b814f00d6 0x21cc004835b08b6) (w 0xbc43e9811d1852 0x3361768805189e 0x334073c5a910f1 0x22ac3b640cd989e)))) (q (q (q (w 0xfcc6738b730566 0x2c2c23a826d05d6 0x30a4066884f02d6 0x47412a814f0b5e) (w 0x241ca866513a6 0x54c4cb8c4f0b6a 0x201417887d301c6 0x36c3af40cd85da)) (q (w 0x42408686b101ba 0x20fc2d789b9029e 0x14c427835b0b6a 0x20c05688730012) (w 0x201417887d3019a 0x313c0738c4f05da 0x219c65b883a80a7 0x33625984ad1096))) (q (q (w 0x984050c0a1000d 0x25604a880281b7 0xa8415385c30dc9 0x394074867881bb) (w 0x2de03980b681c7 0x1dbc3a689070fb5 0x3ae17888a081cf 0x16cc076c023114d)) (q (w 0xbbc07640f785de 0x3240268b3a81db 0x2e1460789b70292 0x17b4471811902a6) (w 0x20c3cb404d85e2 0x1832064c14b130e 0x54c0a640f98106 0x45c3cb80e90106))))) (q (q (q (q (w 0x1e5a080c11505da 0x3940a7410b8062 0x42e08082ed0216 0x20c3cb8153192d) (w 0x42e46e82ed0216 0x404085807d1819 0x1f4607410191ba 0x43e16081008217)) (q (w 0x1a8c48a80b1181d 0x19cc1ad83e101ea 0x312c2d78323002a 0x39407488a91866) (w 0x241ca810f019e 0x2c622d81010216 0x54c6078c9701bd 0x40401b810b0162))) (q (q (w 0x28cc45c40b181ee 0x31c180407b80f6 0x22f44ec806d05ce 0x1abc356889b0c56) (w 0x3c40b882010d66 0x120c17785ed0332 0x1b6004835b0936 0x13aa063c155193d)) (q (w 0x1b2c3688ab30072 0x56c1f1868d0d1e 0xbc035843f0882 0x11ec23f849b029e) (w 0xd6c19183e100f6 0xf8403640398012 0x312c2d780150ce6 0x30cc49d815d0c96)))) (q (q (q (w 0xe5422d86651152 0x3a407280f70012 0xb6c148822880db 0x1f40f88121170e) (w 0x1b4071407b81d2 0x1b605885d900f6 0xd6c37a86b101e1 0x19cc00a82bb07c2)) (q (w 0x8f412a86651216 0xa5c113814e80f7 0x1ec16d836304ca 0x116c2d78a351896) (w 0x1ee2da8009072a 0x19cc59485a90cf5 0x42408e890b0b5e 0x16d405880f700f6))) (q (q (w 0x1ee241806d0bb2 0x3bc45783e110fd 0x19a449089711462 0x16a414c83010cce) (w 0x16d400485ed052e 0x20c05681a30b5e 0xb4411840df8212 0x20c0d1848301be)) (q (w 0x53c2ec806d00f6 0x1ee036807b0106 0x1df401c80c70e8d 0x1e1c62587830eea) (w 0xe5422d85af146a 0x1e042da8779132e 0x161405040398012 0x3d42b2856b008a)))))) (q (q (q (q (q (w 0x255c4ec815b196a 0x1abc356891514da 0xf841ad849b021a 0x16bc05687870f06) (w 0x42402d80170106 0x1dd43bc83230072 0x265c03d87810ed6 0x2417685b500da)) (q (w 0x8c05880f705de 0x16bc405403985de 0x1b62d4880c80b7 0x23742d7880b0afe) (w 0x194203dc2ed0072 0x202c5b480a182aa 0x16a42da85af03b6 0x1ec2ee871112b2))) (q (q (w 0x3dc40280090bda 0x116c1768af111ba 0x237203dc0b10072 0x1bec02d40ad8b5e) (w 0x2bc44068651014e 0x23742da80b108b6 0x32202dc03905da 0x16a402d40c9979e)) (q (w 0x1b202dc03911ba 0x202c2da81db1652 0x4240a440df85da 0x16c07080ad01be) (w 0xe446e877300f6 0x1f6a01cc2ed0162 0x424594805b8b52 0x1dbc2da8c9f0f96)))) (q (q (q (w 0xbc402185af0fb2 0x39a03dc1550072 0x10c17785a9117e 0x1ee01c82f100f6) (w 0x1ec17880eb0085 0x134021407b8072 0xe603d82f10072 0x1ec2026c8c916e9)) (q (w 0x1ee0b08165196a 0x211414c8bef0571 0x16cc2da89d310ee 0x330401d82ef0fe6) (w 0x1f403c88330ce6 0x3403580890106 0x1fcc0188b868113 0x1104042403185de))) (q (q (w 0x2240a740ad8552 0xbbc05187f314d2 0x202c16d854700e2 0x223401c885505da) (w 0xa5c044860880e3 0x1fcc0f8819b14d2 0x14ac17882ef0fb2 0xb6c104807119aa)) (q (w 0xbb4405886905ae 0x2e1c041803080e3 0xbc417787d90fe6 0x19ca044c2ed1016) (w 0x1d92058c08300fa 0x16a443b888b015a 0x53c4da80cf01c2 0x16d412a88450162))))) (q (q (q (q (w 0xbbc3ec82cb0fe6 0xbb440582f10112 0x2c461c407180e2 0x4843ec87f30ce6) (w 0x2cc16882f105de 0x1c4044c2ed1016 0x22344a48608815b 0x2c401c81a3195e)) (q (w 0x1f643f988550ce6 0xbbc0928121023a 0xbb4405886905e2 0x14d2038c0ad00e2) (w 0x824132822313c6 0x29ac16d89d3185e 0x215458580a308ea 0x241ca888d0072))) (q (q (w 0x221417787f30b6a 0xbc43ec8bed00e2 0x3392051c2ed1016 0xae442a868d06b6) (w 0xa341d885171342 0xa5c0e6855d0ab2 0x8dc0cd806b0162 0x7445348535029e)) (q (w 0xb5c16d808f05c2 0x16cc43b80a319aa 0x244348bed10fe 0xbbc3f985b5108a) (w 0xbb44058071110a 0x3162051c2f10fb2 0x22341188609059e 0x19cc01c81a3195e)))) (q (q (q (w 0x48408e88550162 0x1f643f980a3024a 0x202c43482f105de 0x22604480a385da) (w 0xac01882cb0459 0x21a412a824f0162 0x22405182ed1016 0xae5328071110a)) (q (w 0xae01582f10fb1 0xac17e4031831e 0xae00680311136 0x600685bf0001) (w 0x1162018c04d00fd 0x1362988b5f15ca 0x1fd2038c00d031d 0x22612b807f809e))) (q (q (w 0x2c044803516b5 0x95403f408985b2 0x23a03fc0890cf6 0xb6c436807f17f6) (w 0x3172044c1f300ff 0x226044808f8106 0x215c48c835b02b5 0x15842808c0b0dae)) (q (w 0x73404d803d0a2e 0x226413681490a56 0x126c19181d10446 0x2afc015887900fe) (w 0x211c07f85af0b66 0x9542da89d301ca 0x23c33d82ef0fea 0x241ca808300fa))))))) (q (q (q (q (q (q (w 0x224440886d00d6 0x17e006805f007b 0x203a03fc09d14d5 0x16bc01540898072) (w 0x26e2d6802a811f 0xc02051c5a30055 0x342e440ad801a 0x2ce00685ca8163)) (q (w 0xaa06fc55f07fd 0x157c2db402b8b56 0x39e2af8a3481c7 0x2ea075c55f0ed9) (w 0x345c240bb801a 0x3c62af8b7281df 0x2e8207bc55f16c5 0x340d541018abe))) (q (q (w 0x43e2af8cbe8217 0x1732088c55f04a1 0x3403441138abe 0xa62af802880d3) (w 0xc2066c55f0199 0x157c03f400d801a 0x1fe57c80ac8063 0x17a08ac20109c1)) (q (w 0x8a00ec01d053a 0x2b202fc04f0b6a 0xe43e641179136 0x1ffa08dc7dd01b2) (w 0x2da2044c2ed0112 0x159400486f50186 0xf8440280d100ae 0x2c62be80b0824f)))) (q (q (q (w 0x23aa003c261000d 0x32d45d3810b064e 0x42e17a849b0322 0x1e72021c5b30085) (w 0x264c1a2801506b6 0x72094c109023a 0x16cc2d2802305de 0x16cc01b803a803b)) (q (w 0x48c3cb40238086 0x1a44304037823e 0xc5c25a882b1336 0x1faa021c84d0972) (w 0x12ec00d406985de 0x6e2d48069096e 0x13fa032c0651099 0x218428c849b164a))) (q (q (w 0x73c59f83d910ca 0x255c368882b0206 0x1f0405d80670066 0x1d7406b806512a6) (w 0x1a400d843908ae 0x16a467380910fd6 0x60c05185a50b4e 0xc5c0c0817d096a)) (q (w 0x104c01180e28037 0x2c22011c2790036 0x60c038889b0cb6 0x9e400d818102fa) (w 0x60c0c0817d0f82 0x10f406e80488067 0x6c444f89c30876 0x339c3d080bb016a))))) (q (q (q (q (w 0x23c2d985b5021e 0x205c3d380330fd6 0x5f43e0801b10da 0x4fa019c1830302) (w 0xc8c48a80f706aa 0x16cc67380b50086 0x6040be8183011e 0x12dc2ab83b10632)) (q (w 0x21940e7882b0972 0x252024c4130066 0xc8c09f8355166e 0x12dc2ab83b10086) (w 0x2d448a882b0972 0xc7404c80d88087 0x4c409f806b00e6 0x3dc07883550a22))) (q (q (w 0x12e418c8317096a 0x196015882b0762 0x266c01180b710c1 0x21740158065109a) (w 0x12d405a89150086 0x1ce41d88c93062e 0x12e425b855707aa 0xcc43281cf1056)) (q (w 0x8e02487eb0826 0x18c015c05f01b1 0x12e425a851103a2 0x16c467385b50fd6) (w 0x25940c1817d0302 0x42c015404380e2 0x2941208b07109a 0x126c02b856707b2)))) (q (q (q (w 0x2764368804310c2 0x43c05d80671566 0x16c404d87eb19ce 0x20ac011883d0b6a) (w 0x60c0198865039e 0x12ac18b818102fa 0x6e00d886d102e 0x16d461f807501e1)) (q (w 0x200c1ca884d011e 0xbb4004803900d2 0x12d40c187c10036 0xc6418b818102fa) (w 0x4c00dc9530972 0x4600d80108027 0x2c12011c01b0201 0x6c146402b8036))) (q (q (w 0x10e00d86088067 0xb2024c01b02b1 0x6c046402d8036 0xa600d802880bf) (w 0x1f8200dc01b0095 0x1f82025c04f011e 0x1f82031c04f0b66 0x2242032c04f0b6a)) (q (w 0x30c55980d50b7a 0x208402880570176 0x206403288130b52 0xc0c3e382f100c6) (w 0x13c3f083070612 0x444840518096 0xc2402b80bb1566 0x191a000c04b060e)))))) (q (q (q (q (q (w 0x3844c58933132e 0xbb43fc805102aa 0x93202bc04f0fc2 0x65c2c186350c72) (w 0x22442b2856b036e 0x1a7c45e8a050996 0x1d4c22080d50d46 0xbb42da881300ae)) (q (w 0xc2418188190002 0x1f8418380050006 0x20840288217009e 0x13c3f085b30096) (w 0x602787e10b52 0x53a001c0251011 0x544284400580ee 0xc5e840258232))) (q (q (w 0x16a43ef400385da 0xda025c2ef05da 0xbb43ef80c901f2 0xbca027c8e305de) (w 0x124c047804d13f6 0x26d440280851012 0x394074879700b2 0x5340538651019e)) (q (w 0x16d40ed80090baa 0x203402780890ffe 0xbbc3ef80c90212 0x1942026c2ed11c6) (w 0x51c2da8439020a 0x20c03e87970152 0xbbc3ef80c9009a 0xbe2028c2ed11c6)))) (q (q (q (w 0x2014028808f0dda 0x24026806b0b66 0xbbc3ef85b503b6 0x136176804f0ffe) (w 0x131465a85810229 0x201c0688127152e 0x29b445e83230f2a 0x241f080af0d46)) (q (w 0x13e00082ed100a 0xad2028c04b0099 0x201c068804f018a 0x1a84547825f0c32) (w 0x116c044832311c6 0x2da43518a6d122a 0x16e417688050012 0x25440ab8730809f))) (q (q (w 0x1f7c027800309b6 0x1a8c4e1805105de 0xbb4402800916d2 0xbb417787df00da) (w 0x240c37d880e809f 0x4fc02383550326 0x11e27d800905da 0x11c1da83b9012d)) (q (w 0x1e54004860b0d0e 0x11e00082ed1002 0x11c0378b2502b5 0xbb43ff800907b2) (w 0x15e08b86a6808f 0x15c06a83e5008d 0x16a440680a700fe 0xdc00b81a314f6))))) (q (q (q (q (w 0x1ffc17787df029e 0x8c201bc8e305da 0x22f4265818718f2 0x3cc61186a301a2) (w 0xdc06781411946 0xc8c07382ef0fbe 0x1cc44718009100a 0xbb43ff815502ae)) (q (w 0xd5403f815a806f 0x1e5c02580a71816 0xdc035808300fa 0x201419188e302aa) (w 0xde17687ff0012 0x136c059870312a1 0x24176880d014e 0x55439885a9008f))) (q (q (w 0xdc001880502ae 0xbb43ef8051009e 0xbb4050404f85de 0x76c02785a900af) (w 0x14417787df1312 0xbb43ef808f05da 0xbb43ef85b305de 0x16cc3ef404f85de)) (q (w 0x1cc2028c2ef05da 0x15c0ab8155008e 0x201402585b5009a 0xbb43ef800300a2) (w 0x6c044404785de 0x76c02b803708b6 0x16d4025804d0d86 0x241ca8051011e)))) (q (q (q (w 0x2e640bc81ff02f6 0x13c471804718ee 0xde17682ef0fbe 0x11e01b809d131d) (w 0x32d2025c98f006d 0x13635187cd14da 0x3cc0e881ed0082 0x1f2c00480cf09ee)) (q (w 0xbc43ea80370242 0x11c01787cc8083 0xc8c3ea849b0082 0x319400482f10f96) (w 0xbbc09080c7117e 0x39c3e985b5006e 0x106178808f0b66 0xa023ca27006d))) (q (q (w 0x1f3400d82f90776 0x3bc06f80470236 0x1ac0138297049e 0xe54002814f0e5a) (w 0x1f4c2da87cb006e 0x2cec2d980e70012 0xbbc45f80410b2a 0x179a002c2f1011e)) (q (w 0xb3c4ac86ff0162 0x49408d802b0226 0x148445f82a9000a 0x1f2c01b82ef072a) (w 0x1f6c00485b30b6a 0x104178808f0b52 0xa406587ae800b 0xbc408d80ef02aa))))))))) (q (q (q (q (q (q (w 0x6c17180248037 0x6e17880370236 0x1400d8125018d 0xbc459d808f006e) (w 0x263a002c0410b2a 0x241ca81250062 0x843d7401b806e 0x10e445f8cb9020e)) (q (w 0x1f5400d87cd005e 0x10459d8595000a 0x1f2c1778009011e 0x16cc17887d30b6a) (w 0x53c0ab808a800b 0x3c072811d179e 0x241ca80050016 0xbc3d24005806e))) (q (q (w 0x29f463880150036 0x23c004814302aa 0x16a433285b51216 0xdc4e989970b66) (w 0x442005c0050106 0xb44166822b005a 0xe414b8929049e 0x4944c98c810526)) (q (w 0xe54041800b0292 0x144cb89d30012 0x2e2d4808f006e 0xdc11882d1052d) (w 0xc34005814f000a 0x2e00280370016 0x144e9809f09ed 0x3e00580e9006e)))) (q (q (q (w 0xa4c179835b0029 0x264c619866518e2 0x3c0848121024a 0x3a4070808f0b52) (w 0x16cc00289d30016 0x1601b8009072a 0x23c00f89a50251 0xa2c0a3899311aa)) (q (w 0x241ca80cf01d2 0x2e01b8121000a 0x6402280d3000d 0x32d407a82bb0aca) (w 0x29b44ab89d902b6 0x126c35786ad122a 0x5409483e106b6 0xbb44c9815d0e96))) (q (q (w 0x47409082ef072a 0x40048323006e 0x159402280da800f 0x126c65a82bb02b6) (w 0xc8c17782ed06b6 0x3e00083e10012 0x287c58885a91101 0x3a00ac00501fe)) (q (w 0x1ab448a8a6d13b2 0x21c1a2815f0d5e 0xf84004832306b6 0xcd401f8c72801f) (w 0x11f44b5833d11ce 0x5406989a705e6 0x217c3d887610f06 0x4640848a1f001e))))) (q (q (q (q (w 0x1c00b800b0646 0x48425e80e71896 0x241ca8037024a 0x1cf2007c00501fe) (w 0x1e0c00a8acf11ce 0xd5c1ad835d0ec2 0x281403d810d019a 0x1a7c3118a6d0d56)) (q (w 0x3c00f86a70d46 0x42450f829907c2 0x39c625800b0232 0xdc0928121097a) (w 0x1407f8009072a 0x148c1c4400b8002 0x1841af8193018a 0x18d4301862f0c5a))) (q (q (w 0x30405e8343032e 0x132c26281bb017e 0x22f453680fd01f6 0x1a8c4ab8623122a) (w 0xbc417781d90d4e 0x126c0048323097a 0x1104340400f8002 0x49400280ff0eb2)) (q (w 0xa640564015806e 0x1142824019800a 0x18d4301835f02b6 0x132c26281b7032e) (w 0x199c4d186bf1392 0x5400780d30032 0x1dec3ac88510936 0x5c00587a31096)))) (q (q (q (w 0xe540738c4b000e 0x3fc14c82f105de 0x4640928121000a 0x2419184bd006e) (w 0x8a003c08f0002 0x34c4b5833d0b52 0x188c024872d159e 0x11f41ae86a701de)) (q (w 0x269c1798b690902 0x1f3c00483230532 0x148400b82f10f1a 0x6000800501fe) (w 0x1484178844100b5 0x2d2a005c00501fe 0x23c00582f30002 0x165408d87cd0ede))) (q (q (w 0x4241788009000e 0x46408e81250242 0x16cc0294001806e 0x48461a400781d2) (w 0x40038037023a 0x10c16e8c588003 0x68c01c8849006e 0x1f2c48588390106)) (q (w 0x484092811d0002 0x1450f803705e2 0x53a003c0350003 0x27c16d400b8002) (w 0xdc00580e5050e 0xbc43e580070002 0x1b62005c005143e 0x2441c8cb5022e)))))) (q (q (q (q (q (w 0xa240e888410532 0x140008037143e 0x26842b080ea801f 0xb041b1800f1816) (w 0x242c2d482650512 0x241ca8b511866 0x1f453e88410936 0x1f2c00380010016)) (q (w 0x1450f803705e2 0x287c2d9883f011e 0xd6c055400b800a 0x1574001400f8012) (w 0x2c4417c83b10776 0x3fc50f80090e7a 0x3a00ac00b000a 0x2c19180150936))) (q (q (w 0x136c00640158012 0xec4049400d8012 0xc2ac855d0a2e 0x214439b849b001a) (w 0x54004800b0646 0x1b1c06180ae802b 0x1cf439480b90882 0xfcc0198003001a)) (q (w 0xc8c00a847507b2 0x1ac00580ff0012 0x7342d4803d00f2 0x401b82650026) (w 0x5a40728053000a 0x1c0e88223003a 0xdc0f981f103d2 0x99401b4013811e)))) (q (q (q (w 0x4c0218001000a 0x132009c005006e 0x23c02581130936 0x1f4c0058009072a) (w 0x11042d9828f05e2 0x3fc29081d10016 0xdc0fb87d5000a 0x4200ac01305e2)) (q (w 0x543ed82b3055e 0x1401b82f103da 0x2cec0a740118026 0x4c00082f10022) (w 0x1bfc26d80b28023 0x44c15689590006 0xa6400483950236 0xbc43e9800b000a))) (q (q (w 0x340ab872c802b 0xf645fb400d85e2 0x25640ad80af06aa 0x1f7404086ff1346) (w 0x5240068003055a 0x7140e687db002a 0xa640f78c3f0566 0x23c00280ff0a42)) (q (w 0x1f4c1918001006e 0xe004800b05e2 0x3c44c80310f99 0x1f540fe849b0412) (w 0x7440028a1f072a 0x4402a808f00d6 0x401b801305e2 0x26004800b0646))))) (q (q (q (w 0x30fc22082b30fb5 0x1f4c00481ef0006 0x3fc290800b006e 0x15459d806b000a) (w 0x99400982f10022 0x400280370b66 0x2616d80368007 0x1401b80030511)) (q (w 0x31f464140038002 0xc1458285000e 0x1e0008037000a 0xdc178805d05ad) (w 0xc14281c10002 0x17a005c007000a 0x2c08d8b0b0412 0xc14280070012))) (q (w 0xdc17880050002 0x3b01da 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h79 h97 h110 h111 h112 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4057,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1083 18),(R Z2116 u97 97),Z3318⟩,⟨⟨Z342,Z4160,Z342,Z342⟩,(R Z1366 u59 59),Z2338,Z3644⟩,⟨Z598,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z2968,Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1156,(R Z2194 u59 59),Z3437⟩,⟨(R u1 Z420 1),(R u32 Z1407 32),Z2513,Z3719⟩,⟨(R u79 Z658 79),Z1752,Z2762,Z3883⟩,⟨Z951,Z1988,Z3015,Z3996⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,Z1239,Z2233,Z3542⟩,⟨Z472,Z1464,Z2598,Z3786⟩,⟨(R u79 Z751 79),(R u34 Z1813 34),Z2802,Z3915⟩,⟨(R u82 Z998 82),(R u112 Z2039 112),Z3088,Z4016⟩⟩,⟨⟨⟨Z255,Z4144,Z255,Z255⟩,(R u18 Z1297 18),Z2287,Z3595⟩,⟨(R u79 Z544 79),Z1535,Z2655,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),Z1874,Z2921,Z3935⟩,⟨Z1039,Z2076,Z3221,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),(R u98 Z2145 98),Z3325⟩,⟨⟨(R u79 Z346 79),Z4164,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u123 Z1371 123),(R u63 Z2394 63),Z3674⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),Z2733,Z3863⟩,⟨Z922,Z1929,Z2978,Z3959⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),(R u123 Z2199 123),Z3452⟩,⟨(R u65 Z437 65),(R u32 Z1413 32),(R Z2539 u97 97),Z3733⟩,⟨Z669,Z1768,Z2769,Z3895⟩,⟨Z964,(R Z2006 u111 111),(R u127 (R u123 Z3051 123) 127),Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,(R u112 Z2254 112),Z3559⟩,⟨(R Z509 u66 66),(R Z1473 u61 61),(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1828 98),(R Z2880 u55 55),Z3920⟩,⟨(R u82 Z1009 82),(R u112 Z2045 112),(R Z3094 u59 59),Z4022⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4148,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1322 82),(R Z2299 u61 61),Z3615⟩,⟨(R u79 Z555 79),(R Z1550 u96 96),Z2670,Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R (R Z2935 u59 59) u61 61),Z3939⟩,⟨Z1051,Z2086,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4079,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R Z2166 u110 110),Z3333⟩,⟨(R (R Z378 u16 16) u24 24),Z1381,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3684⟩,⟨Z628,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z3873⟩,⟨Z935,(R u98 Z1944 98),Z2997,Z3983⟩⟩,⟨⟨⟨Z139,Z4110,Z139,Z139⟩,(R (R Z1181 u95 95) u119 119),(R u123 Z2206 123),Z3495⟩,⟨(R u65 Z447 65),Z1428,(R u34 (R u18 Z2560 18) 34),Z3739⟩,⟨(R (R Z692 u16 16) u30 30),Z1790,Z2781,Z3902⟩,⟨Z969,Z2011,(R u127 (R u123 Z3061 123) 127),Z4007⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4128,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,(R u112 Z2262 112),Z3575⟩,⟨Z515,Z1490,(R u123 Z2634 123),Z3803⟩,⟨(R u79 Z804 79),(R u98 Z1838 98),Z2897,Z3924⟩,⟨Z1023,(R u112 Z2054 112),(R u123 Z3105 123),Z4027⟩⟩,⟨⟨⟨Z307,Z4152,Z307,Z307⟩,(R u82 Z1329 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3619⟩,⟨Z565,(R u63 (R u32 Z1562 32) 63),Z2690,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),Z1894,(R u123 Z2942 123),Z3944⟩,⟨Z1063,Z2096,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1141,Z2177,Z3341⟩,⟨Z401,Z1394,Z2488,Z3703⟩,⟨(R u79 Z647 79),(R u98 Z1742 98),Z2755,Z3879⟩,⟨Z940,(R Z1982 u55 55),Z3004,Z3991⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4114,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1229 u96 96),Z2223,Z3515⟩,⟨Z455,Z1440,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z700,(R Z1795 u97 97),Z2788,Z3911⟩,⟨(R u18 Z985 18),Z2018,Z3071,Z4012⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4132,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,Z2273,Z3589⟩,⟨Z528,(R (R Z1497 u95 95) u125 125),Z2647,Z3809⟩,⟨(R u112 Z816 112),Z1855,(R (R Z2907 u119 119) u128 128),Z3930⟩,⟨Z1031,Z2064,Z3177,Z4031⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4156,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z585,(R u32 (R (R Z1628 u24 24) u30 30) 32),Z2699,Z3842⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R u123 Z2954 123),Z3950⟩,⟨Z1070,Z2109,(R u63 Z3269 63),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4058,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1095 18),Z2117,Z3319⟩,⟨⟨(R u79 Z343 79),Z4161,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1367 u59 59),Z2339,Z3651⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z2969,Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4101,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1158,(R Z2195 u59 59),Z3439⟩,⟨(R u1 Z423 1),Z1410,Z2525,Z3721⟩,⟨(R u79 Z659 79),Z1763,Z2763,Z3884⟩,⟨Z960,Z1991,(R u127 (R u123 Z3045 123) 127),Z3997⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,Z2239,Z3543⟩,⟨Z489,(R (R Z1469 u30 30) u61 61),Z2604,Z3787⟩,⟨(R u79 Z752 79),(R u34 Z1815 34),Z2804,Z3916⟩,⟨(R u82 Z1000 82),Z2040,Z3091,Z4017⟩⟩,⟨⟨⟨Z261,Z4145,Z261,Z261⟩,(R Z1311 u30 30),Z2289,Z3596⟩,⟨(R u79 Z545 79),Z1536,Z2656,Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2922,Z3936⟩,⟨Z1043,Z2077,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3327⟩,⟨⟨Z349,Z4165,Z349,Z349⟩,Z1375,(R u63 Z2396 63),Z3680⟩,⟨Z625,(R u34 Z1719 34),Z2736,Z3864⟩,⟨Z924,(R u98 Z1932 98),Z2991,Z3960⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1177 u95 95) u119 119),Z2200,Z3458⟩,⟨(R u65 Z440 65),Z1414,Z2541,Z3735⟩,⟨Z671,Z1769,Z2773,Z3896⟩,⟨Z965,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4125,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1254,(R u112 Z2255 112),Z3564⟩,⟨(R Z510 u66 66),Z1478,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1829 98),(R (R Z2881 u24 24) u55 55),Z3921⟩,⟨(R u82 Z1010 82),(R u112 Z2046 112),(R Z3096 u59 59),Z4023⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,(R u82 Z1323 82),(R Z2300 u61 61),Z3616⟩,⟨(R u79 Z556 79),(R Z1552 u96 96),Z2673,Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,(R (R Z2938 u59 59) u61 61),Z3941⟩,⟨Z1053,Z2091,(R u63 Z3235 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),Z2170,Z3335⟩,⟨(R (R Z379 u16 16) u24 24),(R u123 Z1383 123),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3686⟩,⟨(R Z639 u15 15),(R u98 Z1737 98),(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨Z936,(R Z1955 u110 110),Z2998,Z3984⟩⟩,⟨⟨⟨Z146,Z4111,Z146,Z146⟩,Z1212,(R u123 Z2212 123),Z3496⟩,⟨(R u65 Z449 65),Z1429,(R u34 (R u18 Z2561 18) 34),Z3741⟩,⟨(R (R Z694 u16 16) u30 30),Z1791,Z2782,Z3906⟩,⟨Z970,Z2014,(R u127 (R u123 Z3062 123) 127),Z4008⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4129,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1268,(R u112 Z2266 112),Z3577⟩,⟨Z516,(R Z1494 u95 95),(R u123 Z2635 123),Z3805⟩,⟨(R u112 (R u79 Z807 79) 112),(R u98 Z1839 98),Z2901,Z3926⟩,⟨Z1025,(R u112 Z2055 112),(R u123 Z3107 123),Z4028⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,(R u82 Z1331 82),(R (R Z2324 u110 110) u111 111),Z3620⟩,⟨Z567,(R u63 Z1566 63),Z2691,Z3839⟩,⟨(R u82 Z901 82),Z1898,Z2946,Z3945⟩,⟨Z1064,Z2097,(R u63 Z3265 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1151 u24 24) u55 55),Z2183,Z3395⟩,⟨Z403,(R u32 Z1400 32),Z2499,Z3706⟩,⟨(R u79 Z648 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,Z3880⟩,⟨Z948,(R Z1983 u55 55),Z3007,Z3993⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4116,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1234 u96 96),Z2226,Z3524⟩,⟨Z459,(R Z1443 u96 96),(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨(R Z719 u110 110),(R Z1796 u97 97),Z2793,Z3912⟩,⟨(R u18 Z986 18),Z2021,Z3083,Z4013⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4141,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1282,Z2276,Z3591⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),Z2652,Z3810⟩,⟨(R u112 Z821 112),Z1866,(R (R Z2909 u119 119) u128 128),Z3932⟩,⟨Z1032,Z2065,(R (R Z3199 u30 30) u61 61),Z4032⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4157,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1358,Z2335,Z3637⟩,⟨(R Z588 u16 16),(R u32 (R (R Z1629 u16 16) u30 30) 32),Z2700,Z3848⟩,⟨(R u82 Z907 82),(R Z1904 u97 97),(R Z2963 u125 125),Z3951⟩,⟨Z1071,(R Z2111 u97 97),(R u63 (R u32 Z3271 32) 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4059,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1100 u24 24) u30 30),(R u34 Z2122 34),Z3321⟩,⟨⟨(R u79 Z344 79),Z4162,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1369,Z2348,Z3665⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),Z2972,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1161,(R Z2196 u59 59),Z3445⟩,⟨(R u1 Z426 1),(R u32 Z1411 32),(R Z2537 u97 97),Z3722⟩,⟨(R u79 Z660 79),Z1764,Z2767,Z3885⟩,⟨Z961,Z1997,(R u127 (R u123 Z3049 123) 127),Z3998⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,Z2243,Z3553⟩,⟨(R Z506 u66 66),(R (R Z1470 u30 30) u61 61),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R u79 Z755 79),(R u98 Z1826 98),Z2805,Z3917⟩,⟨(R u82 Z1007 82),(R u112 Z2042 112),(R Z3092 u59 59),Z4018⟩⟩,⟨⟨⟨Z262,Z4146,Z262,Z262⟩,(R u82 Z1316 82),Z2294,Z3613⟩,⟨(R u79 Z550 79),(R Z1547 u96 96),Z2664,Z3828⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,(R (R Z2933 u59 59) u61 61),Z3937⟩,⟨Z1044,Z2080,(R (R Z3225 u125 125) u128 128),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),(R u98 Z2157 98),Z3328⟩,⟨⟨Z360,Z4166,Z360,Z360⟩,(R u123 Z1376 123),(R u63 Z2399 63),Z3682⟩,⟨Z626,(R u34 (R Z1729 u2 2) 34),Z2745,Z3866⟩,⟨Z926,(R u98 Z1937 98),Z2992,Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2204 123),Z3488⟩,⟨(R u65 Z443 65),Z1423,(R u34 (R u18 Z2551 18) 34),Z3737⟩,⟨Z678,Z1779,Z2776,Z3900⟩,⟨Z966,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127),Z4005⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4126,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1256,(R u112 Z2256 112),Z3572⟩,⟨(R Z511 u66 66),Z1479,(R u123 Z2622 123),Z3800⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1836 98),(R (R Z2883 u24 24) u55 55),Z3922⟩,⟨(R u82 Z1011 82),(R u112 Z2051 112),(R u123 Z3099 123),Z4024⟩⟩,⟨⟨⟨Z303,Z4150,Z303,Z303⟩,(R u82 Z1325 82),(R Z2302 u61 61),Z3617⟩,⟨(R u79 Z557 79),(R u63 (R u32 Z1557 32) 63),Z2678,Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,(R u123 Z2940 123),Z3942⟩,⟨Z1057,Z2093,(R u63 Z3236 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4083,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1120 82),Z2171,Z3337⟩,⟨Z393,(R u123 Z1387 123),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3688⟩,⟨(R u79 Z645 79),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨Z937,Z1958,Z3001,Z3985⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,Z1214,(R u123 Z2216 123),Z3500⟩,⟨(R u65 Z450 65),Z1430,(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R (R Z695 u16 16) u30 30),(R Z1793 u97 97),Z2783,Z3907⟩,⟨(R u18 Z972 18),Z2015,(R u127 (R u123 Z3063 123) 127),Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1273,(R u112 Z2267 112),Z3578⟩,⟨Z520,(R (R Z1495 u95 95) u125 125),(R u123 Z2640 123),Z3806⟩,⟨(R u112 (R u79 Z810 79) 112),Z1852,Z2904,Z3928⟩,⟨Z1026,(R u112 Z2057 112),Z3111,Z4029⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4154,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1332 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3632⟩,⟨Z574,(R u63 Z1571 63),Z2696,Z3840⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),(R u123 Z2952 123),Z3947⟩,⟨Z1065,Z2102,(R u63 Z3266 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1153 u24 24) u55 55),(R Z2191 u59 59),Z3399⟩,⟨Z406,(R u32 Z1401 32),Z2511,Z3716⟩,⟨(R u79 Z656 79),Z1746,Z2757,Z3881⟩,⟨Z949,(R Z1984 u55 55),Z3010,Z3994⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4117,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1235,Z2231,Z3528⟩,⟨Z460,(R Z1445 u96 96),Z2594,Z3774⟩,⟨(R Z720 u110 110),Z1799,Z2794,Z3913⟩,⟨(R Z995 u24 24),Z2027,Z3085,Z4014⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1285,Z2277,Z3593⟩,⟨(R u79 Z539 79),Z1533,Z2653,Z3816⟩,⟨Z830,Z1867,(R (R Z2910 u119 119) u128 128),Z3933⟩,⟨Z1037,Z2067,(R (R Z3200 u30 30) u61 61),Z4033⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4158,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1363 u59 59),Z2336,Z3639⟩,⟨(R Z590 u16 16),(R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32),Z2707,Z3854⟩,⟨(R u82 Z909 82),Z1905,Z2965,Z3953⟩,⟨Z1072,(R Z2112 u97 97),(R u63 (R u32 Z3273 32) 63),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4060,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),(R u34 Z2134 34),Z3323⟩,⟨⟨Z345,Z4163,Z345,Z345⟩,Z1370,Z2349,Z3670⟩,⟨Z616,(R u34 (R u1 Z1668 1) 34),Z2732,Z3862⟩,⟨Z917,(R u34 Z1922 34),Z2977,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,Z2198,Z3451⟩,⟨(R u65 Z434 65),(R u32 Z1412 32),(R Z2538 u97 97),Z3724⟩,⟨Z664,Z1765,Z2768,Z3886⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4002⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,(R u112 Z2250 112),Z3555⟩,⟨(R Z507 u66 66),(R (R Z1471 u30 30) u61 61),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨(R u79 Z761 79),(R u98 Z1827 98),Z2859,Z3918⟩,⟨(R u82 Z1008 82),Z2043,(R Z3093 u59 59),Z4020⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4147,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1319 82),(R Z2297 u61 61),Z3614⟩,⟨(R u79 Z551 79),(R Z1549 u96 96),Z2665,Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,(R (R Z2934 u59 59) u61 61),Z3938⟩,⟨Z1046,Z2083,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R u98 Z2158 98),Z3331⟩,⟨⟨(R Z375 u16 16),Z4167,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u123 Z1377 123),(R u112 Z2479 112),Z3683⟩,⟨Z627,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3868⟩,⟨Z934,(R u98 Z1943 98),Z2994,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1180 u95 95) u119 119),Z2205,Z3489⟩,⟨(R u65 Z446 65),Z1424,(R u34 (R u18 Z2557 18) 34),Z3738⟩,⟨Z680,Z1789,Z2779,Z3901⟩,⟨Z967,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127),Z4006⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4127,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1262,(R u112 Z2261 112),Z3574⟩,⟨Z512,Z1481,(R u123 Z2629 123),Z3801⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1837 98),(R (R Z2884 u24 24) u55 55),Z3923⟩,⟨Z1021,(R u112 Z2052 112),(R u123 Z3100 123),Z4026⟩⟩,⟨⟨⟨Z304,Z4151,Z304,Z304⟩,(R u82 Z1328 82),Z2320,Z3618⟩,⟨Z562,(R u63 (R u32 Z1560 32) 63),Z2680,Z3835⟩,⟨(R u18 Z890 18),Z1893,(R u123 Z2941 123),Z3943⟩,⟨Z1058,Z2094,(R u63 Z3246 63),Z4045⟩⟩⟩,⟨⟨⟨⟨Z88,Z4088,Z88,Z88⟩,Z1129,Z2175,Z3339⟩,⟨Z399,(R Z1388 u95 95),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3697⟩,⟨(R u79 Z646 79),(R u98 Z1740 98),Z2753,Z3878⟩,⟨Z938,(R Z1979 u55 55),Z3003,Z3986⟩⟩,⟨⟨⟨Z159,Z4113,Z159,Z159⟩,Z1215,(R Z2218 u111 111),Z3505⟩,⟨(R u65 Z452 65),Z1436,(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨Z699,(R Z1794 u97 97),Z2787,Z3908⟩,⟨(R u18 Z974 18),Z2017,(R u123 Z3068 123),Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4131,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1274,(R u112 Z2268 112),Z3579⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R Z2643 u119 119),Z3808⟩,⟨(R u112 (R u79 Z812 79) 112),Z1854,(R (R Z2906 u119 119) u128 128),Z3929⟩,⟨Z1027,Z2060,(R Z3123 u128 128),Z4030⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4155,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1337,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3633⟩,⟨Z575,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),Z2697,Z3841⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),(R u123 Z2953 123),Z3949⟩,⟨Z1069,Z2103,(R u63 (R u32 Z3268 32) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1154 u24 24) u55 55),(R Z2193 u59 59),Z3434⟩,⟨(R u1 Z417 1),Z1404,Z2512,Z3718⟩,⟨(R u79 Z657 79),Z1751,Z2761,Z3882⟩,⟨Z950,Z1985,Z3013,Z3995⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4118,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1236,Z2232,Z3536⟩,⟨Z471,(R Z1446 u96 96),Z2597,Z3784⟩,⟨(R Z721 u110 110),(R u34 Z1801 34),Z2799,Z3914⟩,⟨(R u82 Z997 82),Z2030,Z3086,Z4015⟩⟩,⟨⟨⟨Z249,Z4143,Z249,Z249⟩,Z1288,Z2283,Z3594⟩,⟨(R u79 Z543 79),Z1534,Z2654,Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,Z2912,Z3934⟩,⟨Z1038,Z2070,(R (R Z3201 u30 30) u61 61),Z4034⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4159,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1364 u59 59),Z2337,Z3641⟩,⟨Z597,(R u32 (R (R Z1631 u16 16) u24 24) 32),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2966,Z3954⟩,⟨Z1074,(R Z2114 u97 97),Z3317,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
