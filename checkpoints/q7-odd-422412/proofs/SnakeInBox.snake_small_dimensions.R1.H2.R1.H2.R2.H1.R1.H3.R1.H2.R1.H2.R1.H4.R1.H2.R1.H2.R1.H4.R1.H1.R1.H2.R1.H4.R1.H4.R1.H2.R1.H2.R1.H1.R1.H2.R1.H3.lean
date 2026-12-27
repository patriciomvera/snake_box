import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3539325) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 811075) (lf 136905372803303)) (node (node (lf 97316510998665) (lf 10603749406) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 16175079629) (lf 1666395641519816754)) (node (node (lf 119307280507029) (lf 15369420854) (lf 119307280507029) (lf 119307280507029)) (lf 8929061900174174208146) (lf 53332287348821) (lf 3187075)) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (lf 1414163272302936090) (lf 123709890977997) (lf 3293509))) (node (node (node (lf 10134560903) (lf 128652524994576) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 127008023060679) (lf 7181459499)) (node (node (lf 12013707411) (lf 12482723875) (lf 12013707411) (lf 12013707411)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 112434528969722038816768052)) (node (node (lf 17044376608779) (lf 128655343566906) (lf 17044376608779) (lf 17044376608779)) (lf 16443154581) (lf 119311441764505) (lf 3490073)) (node (node (lf 53328528793617) (lf 138553498501216) (lf 53328528793617) (lf 53328528793617)) (lf 68723570860077) (lf 8265136760400524181660) (lf 3391835))) (node (node (node (lf 614411) (lf 123155503644696) (lf 614411) (lf 614411)) (lf 11879653513) (lf 1908937) (lf 132507057873101)) (node (node (lf 954862087519248530) (lf 16107044899) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849705) (lf 6241820755) (lf 9298276040562678857908)) (node (node (lf 102814874558603) (lf 138551351017536) (lf 102814874558603) (lf 102814874558603)) (lf 100617327796375) (lf 9150593986187708924056) (lf 3227943)) (node (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 1859683) (lf 3178857))) (node (node (node (lf 918828892453707914) (lf 117658213859356) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417261) (lf 1679437) (lf 876591)) (node (node (lf 100615985504407) (lf 11677769774) (lf 100615985504407) (lf 100615985504407)) (lf 63225878454323) (lf 9003002018649834406036) (lf 68727329235005)) (node (node (lf 86322065875085) (lf 15435874382) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184567) (lf 1810525) (lf 3359035)) (node (lf 319523) (lf 35738222010417) (lf 7047274535) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 11953940565911115726914) (lf 136904835915945)) (node (node (lf 11879456905) (lf 123155906297886) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 15101141137) (lf 134706483716275)) (node (node (lf 119309428007063) (lf 133053121708086) (lf 119309428007063) (lf 119309428007063)) (lf 7852171315) (lf 66526963769431) (lf 3293443)) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 121510733455517) (lf 3342667))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 117661167575174) (lf 130307900137643)) (node (node (lf 14161207443) (lf 1335374) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 133605361361107) (lf 136905641320629)) (node (node (lf 32437539397643) (lf 138550948364346) (lf 32437539397643) (lf 32437539397643)) (lf 30239992635415) (lf 136903762043081) (lf 3359007)) (node (node (lf 53328528777241) (lf 15705350250) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 9298167940976408625308) (lf 3244381))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 15637749897) (lf 15638012041) (lf 130307900154029)) (node (node (lf 47830836387863) (lf 16643981347) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 5973385237) (lf 1693419988130267192)) (node (node (lf 120407194820747) (lf 15033172035) (lf 120407194820747) (lf 120407194820747)) (lf 66524279136309) (lf 1558296054712582170) (lf 3309867)) (node (node (lf 88521223381137) (lf 138554169589866) (lf 88521223381137) (lf 88521223381137)) (lf 1581243) (lf 1089997568963535010) (lf 3244397))) (node (node (node (lf 5301739527) (lf 126454307012636) (lf 5301739527) (lf 5301739527)) (lf 7315234859) (lf 1679563) (lf 13503521123394619293742)) (node (node (lf 118208171532435) (lf 131953073193006) (lf 118208171532435) (lf 118208171532435)) (lf 63225878437907) (lf 1540279456911376406) (lf 1711436585126035516)) (node (node (lf 103914386137229) (lf 16643981390) (lf 103914386137229) (lf 103914386137229)) (lf 106115288703129) (lf 53332555816989) (lf 3522875)) (node (lf 1368227) (lf 1441187618913452064) (lf 128108608643239) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 102264245534736) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 1745101) (lf 8855486620552901755048)) (node (node (lf 3422724115) (lf 131951999451166) (lf 3422724115) (lf 3422724115)) (lf 401455) (lf 123158994157712) (lf 134156727894194)) (node (node (lf 119309428007049) (lf 12482797626) (lf 119309428007049) (lf 119309428007049)) (lf 12685058227) (lf 66526426882073) (lf 3514795)) (node (node (lf 18144022470681) (lf 138553095848026) (lf 18144022470681) (lf 18144022470681)) (lf 12550824091) (lf 139103322218709) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 95667712540696) (lf 92919001391241) (lf 92919001391241)) (lf 3288670217) (lf 7047159881) (lf 129758144315562)) (node (node (lf 7748434236364146507923) (lf 14631067738) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 120410953375891) (lf 139104933028053)) (node (node (lf 50029859659787) (lf 119859653066816) (lf 50029859659787) (lf 50029859659787)) (lf 1396146674501730326) (lf 123709622493337) (lf 3522847)) (node (node (lf 35736342700049) (lf 16643981413) (lf 35736342700049) (lf 35736342700049)) (lf 103916399599773) (lf 1585320401323098144) (lf 3440993))) (node (node (node (lf 909820593553113227) (lf 86871887822876) (lf 909820593553113227) (lf 909820593553113227)) (lf 90068884478223274941366282) (lf 50033081278475) (lf 9298226494919463764140)) (node (node (lf 30238650327047) (lf 100067235512366) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607913) (lf 16443416787) (lf 136905641238713)) (node (node (lf 6862900449933387776138) (lf 16107044931) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 66524279136297) (lf 121510733373595) (lf 3162419)) (node (node (lf 123705863938193) (lf 136355683172466) (lf 123705863938193) (lf 123705863938193)) (lf 1532087) (lf 893029) (lf 3309935))) (node (node (node (lf 3154370571) (lf 136349911810076) (lf 3154370571) (lf 3154370571)) (lf 7315365933) (lf 1810637) (lf 7584161841)) (node (node (lf 118209782145159) (lf 102266795671606) (lf 118209782145159) (lf 118209782145159)) (lf 133602945179827) (lf 118211661586583) (lf 139104127525053)) (node (node (lf 8117288054694580748428) (lf 14362124374) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184553) (lf 68725987057741) (lf 3440961)) (node (lf 368681) (lf 12953559201) (lf 127558852591782) (lf 3539321)))) (node (node (node (node (lf 319495) (lf 117657408552976) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 1630279) (lf 7315742795)) (node (node (lf 3422773267) (lf 11677319203) (lf 3422773267) (lf 3422773267)) (lf 97318524510375) (lf 63228026216531) (lf 68727597867123)) (node (node (lf 7969822186296669536392) (lf 123157785346106) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 66526426767385) (lf 3244303)) (node (node (lf 18144022437905) (lf 128657893703776) (lf 18144022437905) (lf 18144022437905)) (lf 35738222026805) (lf 139103322218653) (lf 3490135))) (node (node (node (lf 1138699) (lf 10201096216) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 14564270279) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 15435874339) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526737) (lf 1089988771796639890) (lf 9298276040563618513108)) (node (node (lf 87421711769739) (lf 128655746220096) (lf 87421711769739) (lf 87421711769739)) (lf 101717107957911) (lf 136904298930329) (lf 3260709)) (node (node (lf 88521357631641) (lf 128658296356966) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472885) (lf 15101305049) (lf 3162467))) (node (node (node (lf 112710479093899) (lf 102265050841116) (lf 112710479093899) (lf 112710479093899)) (lf 129205167055019) (lf 129206375243915) (lf 925775)) (node (node (lf 84023517546404981246148614) (lf 11677581358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8855301943827497320616) (lf 14564368533) (lf 136905573990584)) (node (node (lf 1286173) (lf 14630469710) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 120960977617050) (lf 3408183)) (node (lf 123708011454617) (lf 1499295) (lf 1941733) (lf 3424627))) (node (node (node (lf 5301985311) (lf 95668115193886) (lf 5301985311) (lf 5301985311)) (lf 15906218155) (lf 15906480269) (lf 132506990739632)) (node (node (lf 84628054252200188107210772) (lf 117659958689846) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133602945163411) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 8117414157133615890572) (lf 131955757547606) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405433594024) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 1417379) (lf 869298094524989600) (lf 66527500755017) (lf 3391869))))) (node (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 630857) (lf 132506789404873)) (node (node (lf 9731940489) (lf 10603839518) (lf 9731940489) (lf 9731940489)) (lf 15906349229) (lf 15101173905) (lf 1666395641519685682)) (node (node (lf 101715631349911) (lf 126456051843126) (lf 101715631349911) (lf 101715631349911)) (lf 8929061901273685835922) (lf 66526426882133) (lf 3195139)) (node (node (lf 2080595991) (lf 14630559834) (lf 2080595991) (lf 2080595991)) (lf 1414162721943142426) (lf 139103322218715) (lf 3342661))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 118210990497927) (lf 7181262891)) (node (node (lf 14161191059) (lf 12483584058) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 120410953392339) (lf 112434676557187076642734132)) (node (node (lf 32437673631771) (lf 131953878499386) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424759956) (lf 123709622509769) (lf 3522841)) (node (node (lf 53330676293663) (lf 15435874405) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 9298167940976811344028) (lf 3440987))) (node (node (node (lf 2885902347) (lf 15369175064) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 1646729) (lf 132507057873069)) (node (node (lf 1237015) (lf 16107462768) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 7852433491) (lf 2039929)) (node (node (lf 120407060603019) (lf 639043) (lf 120407060603019) (lf 120407060603019)) (lf 12282290327) (lf 1794139) (lf 3309863)) (node (node (lf 123705863954585) (lf 131957099724906) (lf 123705863954585) (lf 123705863954585)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3211625))) (node (node (node (lf 2080514059) (lf 119857237147676) (lf 2080514059) (lf 2080514059)) (lf 3288703019) (lf 6241755211) (lf 843855)) (node (node (lf 118208171548823) (lf 15369355310) (lf 118208171548823) (lf 118208171548823)) (lf 32439284424723) (lf 1761367) (lf 1711436585663037532)) (node (node (lf 103914386186389) (lf 15704342606) (lf 103914386186389) (lf 103914386186389)) (lf 101717107875993) (lf 53332555817045) (lf 3391803)) (node (lf 352291) (lf 35738222010401) (lf 6913024039) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 1679561) (lf 136905372803273)) (node (node (lf 11879587985) (lf 15369224222) (lf 11879587985) (lf 11879587985)) (lf 26941189349415) (lf 16174882961) (lf 134706483585203)) (node (node (lf 101715094446217) (lf 136351656640566) (lf 101715094446217) (lf 101715094446217)) (lf 4094107701) (lf 53332287348761) (lf 3326211)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 139103053766861) (lf 3162451))) (node (node (node (lf 891803995751907463) (lf 85772107743256) (lf 891803995751907463) (lf 891803995751907463)) (lf 3825541159) (lf 126457260597382) (lf 129207851638955)) (node (node (lf 12013756563) (lf 14362001443) (lf 12013756563) (lf 12013756563)) (lf 35737416605713) (lf 120410819158163) (lf 139104664576213)) (node (node (lf 50031738724379) (lf 12885450816) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 119311441666201) (lf 3408159)) (node (node (lf 35736342732817) (lf 16107044965) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 1843297) (lf 3318163))) (node (node (node (lf 11476885643) (lf 133051108442136) (lf 11476885643) (lf 11476885643)) (lf 8560118009301034123400) (lf 1663051) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 16644333688) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 7852433429) (lf 1693419988130136120)) (node (node (lf 120409073901723) (lf 827459) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558569) (lf 1558295504352788506) (lf 3326251)) (node (node (lf 106113677893785) (lf 133057014022256) (lf 106113677893785) (lf 106113677893785)) (lf 1581239) (lf 1089999767986790562) (lf 3309933))) (node (node (node (lf 3154370577) (lf 128653330300956) (lf 3154370577) (lf 3154370577)) (lf 4094042157) (lf 14832738507) (lf 1974385)) (node (node (lf 118209782145171) (lf 133052584837166) (lf 118209782145171) (lf 118209782145171)) (lf 92484965266054652776169490) (lf 1540278906820018198) (lf 139104664527069)) (node (node (lf 121508719730837) (lf 16912449614) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184565) (lf 68725718605901) (lf 3350935)) (node (lf 1400995) (lf 1441187618913386528) (lf 127008828350631) (lf 3449251)))) (node (node (node (node (lf 73735) (lf 105562780467216) (lf 73735) (lf 73735)) (lf 88859811120685952419553314) (lf 1876173) (lf 9150634525732254580904)) (node (node (lf 1812127763) (lf 133051511095326) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 131955087179920) (lf 134156727763122)) (node (node (lf 6789122479188201341064) (lf 12482887738) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170901) (lf 66526963769429) (lf 3547567)) (node (node (lf 18144022470673) (lf 15033213024) (lf 18144022470673) (lf 18144022470673)) (lf 102816351084699) (lf 123709890928797) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 7047028745) (lf 1062978719843958954)) (node (node (lf 10182981059645284720658) (lf 15033172003) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446929) (lf 133605092909203) (lf 139104933028021)) (node (node (lf 50031738740763) (lf 123158187999296) (lf 50031738740763) (lf 50031738740763)) (lf 1396146124410372118) (lf 136903762026649) (lf 3178789)) (node (node (lf 53328528744465) (lf 16644874360) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021037) (lf 193520556802080) (lf 3490145))) (node (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 99740291179273090748661770) (lf 9298240007367613317292)) (node (node (lf 47830836371463) (lf 102266258800686) (lf 47830836371463) (lf 47830836371463)) (lf 132503030800529) (lf 14295916693) (lf 136905641107641)) (node (node (lf 8043618172539944263826) (lf 16643981379) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 66524279136281) (lf 120410684874907) (lf 3277107)) (node (node (lf 123708011454621) (lf 138554706460786) (lf 123708011454621) (lf 123708011454621)) (lf 1532079) (lf 958565) (lf 3482023))) (node (node (node (lf 5301854219) (lf 138548935098396) (lf 5301854219) (lf 5301854219)) (lf 7315234829) (lf 1941709) (lf 16175177961)) (node (node (lf 6715326495144419672198) (lf 105565330604086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133603213615283) (lf 118761685926086) (lf 139104597410012)) (node (node (lf 8117414157133615939732) (lf 15369683030) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 53332555702301) (lf 3506497)) (node (lf 434221) (lf 12953526449) (lf 127008761233574) (lf 3187075)))) (node (node (node (node (lf 581639) (lf 123154966773776) (lf 581639) (lf 581639)) (lf 127004935774343) (lf 47834058006599) (lf 7315742763)) (node (node (lf 5570256915) (lf 11678277678) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 63227757748243) (lf 66528306159669)) (node (node (lf 7969822190145161576584) (lf 12483076154) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443187381) (lf 103972048106303450790821912) (lf 3178773)) (node (node (lf 35736342749209) (lf 131956428636256) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 139103053717661) (lf 3539287))) (node (node (node (lf 106507) (lf 10201186328) (lf 106507) (lf 106507)) (lf 12416524455) (lf 15638012103) (lf 68726792233005)) (node (node (lf 99516339658901) (lf 15436374118) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 1089990970819895442) (lf 9298276040563618513076)) (node (node (lf 120407194837147) (lf 131954281152576) (lf 120407194837147) (lf 120407194837147)) (lf 12416639143) (lf 136903761928345) (lf 3309861)) (node (node (lf 88521357631633) (lf 131956831289446) (lf 88521357631633) (lf 88521357631633)) (lf 106115557073053) (lf 15101304993) (lf 3260771))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 129204361715851) (lf 129207314768011) (lf 925743)) (node (node (lf 87421443301523) (lf 117659421818926) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 16443482325) (lf 136904768684216)) (node (node (lf 85837127663781805736280084) (lf 15033172046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 120960977551514) (lf 3424567)) (node (lf 123708011454609) (lf 1433759) (lf 2007269) (lf 3506547))) (node (node (node (lf 9961593105863934033926) (lf 100066161770526) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 12685025453) (lf 5302214727) (lf 1990771)) (node (node (lf 84628054252200188107210760) (lf 119858981978166) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 133603213598867) (lf 118761685827734) (lf 1139544861982818492)) (node (node (lf 1302559) (lf 133055269191766) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 1482915) (lf 581699) (lf 66527500754985) (lf 3416479))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 696393) (lf 132506789404841)) (node (node (lf 10805715085) (lf 117658348077086) (lf 10805715085) (lf 10805715085)) (lf 15906218125) (lf 16174915729) (lf 1666395090623021106)) (node (node (lf 101715094462601) (lf 128655075131446) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 48934106603545) (lf 3227907)) (node (node (lf 1288047087694594070) (lf 15369715802) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12685107379) (lf 123709890977949) (lf 3211591))) (node (node (node (lf 11208417415) (lf 133050571571216) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 127007083520135) (lf 130307900334283)) (node (node (lf 10403111059) (lf 12886237248) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 133605092925651) (lf 139104933028083)) (node (node (lf 50029859676187) (lf 133053390143546) (lf 50029859676187) (lf 50029859676187)) (lf 1499191) (lf 136904298930391) (lf 3391773)) (node (node (lf 18143888220177) (lf 15436914790) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311925) (lf 9298167940976811278492) (lf 3490139))) (node (node (node (lf 5033517067) (lf 126454038577176) (lf 5033517067) (lf 5033517067)) (lf 12416524425) (lf 15638143177) (lf 139104127639757)) (node (node (lf 17044108140563) (lf 16241279011) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 6241853525) (lf 66528305946681)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 1558296054712647754) (lf 3424553)) (node (node (lf 123705863954577) (lf 133056611369066) (lf 123705863954577) (lf 123705863954577)) (lf 7084401006900703232156) (lf 133606435250403) (lf 3309929))) (node (node (node (lf 5301739531) (lf 123155772080156) (lf 5301739531) (lf 5301739531)) (lf 4094009387) (lf 7315497035) (lf 843823)) (node (node (lf 118207768879239) (lf 126455514972206) (lf 118207768879239) (lf 118207768879239)) (lf 63225878470707) (lf 1540279456911474758) (lf 1711436585663037500)) (node (node (lf 103914386186381) (lf 16107044942) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297257) (lf 53332555817037) (lf 3440955)) (node (lf 417827) (lf 11806208974138999439392) (lf 6912794663) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 95667175669776) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 1745097) (lf 136905372803241)) (node (node (lf 792721505079361672) (lf 126454441230366) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719403) (lf 16175079569) (lf 133605898215603)) (node (node (lf 119309428007061) (lf 138550679928886) (lf 119309428007061) (lf 119309428007061)) (lf 4094074901) (lf 66526426882121) (lf 3350935)) (node (node (lf 87971601793174) (lf 133055537627226) (lf 87971601793174) (lf 87971601793174)) (lf 103916399583387) (lf 121510733389981) (lf 3277139))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (lf 7046766631) (lf 1646665) (lf 129758144512202)) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 133604958691475) (lf 139104664576181)) (node (node (lf 32437673615379) (lf 12885540928) (lf 32437673615379) (lf 32437673615379)) (lf 1396146674501828646) (lf 136903762043033) (lf 3440927)) (node (node (lf 53328528777233) (lf 16108003440) (lf 53328528777233) (lf 53328528777233)) (lf 103916399665309) (lf 53332555800609) (lf 3375457))) (node (node (node (lf 13624369291) (lf 136349643374616) (lf 13624369291) (lf 13624369291)) (lf 1400875) (lf 50033081294923) (lf 139104396091565)) (node (node (lf 30238650327059) (lf 16912449571) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833297) (lf 14564368595) (lf 1693419987324829752)) (node (node (lf 120409073868947) (lf 15435874371) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 121510733439179) (lf 3211569)) (node (node (lf 123705863938201) (lf 136355548954736) (lf 123705863938201) (lf 123705863938201)) (lf 1581231) (lf 827491) (lf 3342701))) (node (node (node (lf 5301854225) (lf 131951865233436) (lf 5301854225) (lf 5301854225)) (lf 3288702989) (lf 15906480331) (lf 7584194665)) (node (node (lf 118208171532423) (lf 136351119769646) (lf 118208171532423) (lf 118208171532423)) (lf 92487031301390908245950482) (lf 119311441748167) (lf 139104664527037)) (node (node (lf 121508719730829) (lf 119861129461846) (lf 121508719730829) (lf 121508719730829)) (lf 136901614280857) (lf 68725718605853) (lf 3375425)) (node (lf 1466531) (lf 1441187618644951072) (lf 127558852821190) (lf 3473785)))) (node (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 1876181) (lf 9150666052578913616040)) (node (node (lf 3422740499) (lf 136350046027806) (lf 3422740499) (lf 3422740499)) (lf 385067) (lf 1728595) (lf 133605831098546)) (node (node (lf 7969714099905612644488) (lf 117660227125306) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154611) (lf 66526963769417) (lf 3383707)) (node (node (lf 35736342749213) (lf 15369764960) (lf 35736342749213) (lf 35736342749213)) (lf 846779546229620890) (lf 139103322218701) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 7046897705) (lf 12101532535098123534344) (lf 129207784521898)) (node (node (lf 10182981059645553156114) (lf 15033720928) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91882494582086001678942224) (lf 133605361344659) (lf 136905641074869)) (node (node (lf 50031738707979) (lf 15369502784) (lf 50031738707979) (lf 50031738707979)) (lf 12416639155) (lf 136904298930377) (lf 3195173)) (node (node (lf 53330676293657) (lf 16912449637) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021021) (lf 193520556769312) (lf 3514795))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 129205167038635) (lf 129207314784459) (lf 925803)) (node (node (lf 47832447049751) (lf 105564793733166) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607889) (lf 14832836821) (lf 136905574121688)) (node (node (lf 8043618172539944263818) (lf 16912449603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023605) (lf 120960977617098) (lf 3309875)) (node (node (lf 106113677861009) (lf 138555109113976) (lf 106113677861009) (lf 106113677861009)) (lf 1532063) (lf 1876195) (lf 3359091))) (node (node (node (lf 3154370567) (lf 10603487262) (lf 3154370567) (lf 3154370567)) (lf 11879686315) (lf 1679501) (lf 132507057856689)) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 133602810945683) (lf 972895731106496662) (lf 139104597409980)) (node (node (lf 8117414157133615939724) (lf 126458199326806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614182553) (lf 68725987057693) (lf 3522881)) (node (lf 10773348927599370633250) (lf 12953460897) (lf 1908841) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 15369109520) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 56630687948871) (lf 59930564976683)) (node (node (lf 5570453523) (lf 12214255651) (lf 5570453523) (lf 5570453523)) (lf 11879702695) (lf 63228026183699) (lf 68727597867093)) (node (node (lf 7969822190145161560200) (lf 15369453626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685058197) (lf 123709622509781) (lf 3277077)) (node (node (lf 53328528793625) (lf 133055940280416) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026781) (lf 139103053652125) (lf 3293529))) (node (node (node (lf 221195) (lf 117657945423896) (lf 221195) (lf 221195)) (lf 15637749927) (lf 13490512009) (lf 110016382146554406048989228)) (node (node (lf 117108525703317) (lf 15704342563) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 1744981) (lf 9150688575524852891828)) (node (node (lf 102814874558611) (lf 133053792796736) (lf 102814874558611) (lf 102814874558611)) (lf 12282388647) (lf 9150593986187843240136) (lf 3326245)) (node (node (lf 123705863954589) (lf 133056342933606) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472877) (lf 15101272225) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022219) (lf 119860459298954) (lf 876647)) (node (node (lf 118207768879251) (lf 119858445107246) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 14832803989) (lf 1121530463204868280)) (node (node (lf 85837127663781805736280076) (lf 827470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 990912328639266970) (lf 3506487)) (node (lf 7084274890716363292816) (lf 864793395251757214) (lf 1892455) (lf 3539315))) (node (node (node (lf 1187857) (lf 102265185058846) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 647243) (lf 64329148424243)) (node (node (lf 84122774184073) (lf 123157516910646) (lf 84122774184073) (lf 84122774184073)) (lf 6863008549520194945170) (lf 118211594469526) (lf 1139544861982818492)) (node (node (lf 18144022454295) (lf 136353804124246) (lf 18144022454295) (lf 18144022454295)) (lf 1414163272303001642) (lf 105181121531399715324264476) (lf 3227973)) (node (lf 1417385) (lf 614467) (lf 108807751488355205487820872) (lf 3441021))))) (node (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 696397) (lf 136904835915977)) (node (node (lf 11879456909) (lf 119857371365406) (lf 11879456909) (lf 11879456909)) (lf 8707709976289488486540) (lf 16175079625) (lf 134706483716307)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (lf 3825639475) (lf 53332287348809) (lf 3260675)) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (lf 12685107371) (lf 139103053766869) (lf 3457353))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 127008023044231) (lf 130307900334251)) (node (node (lf 12013723795) (lf 639011) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 118211795902611) (lf 136905641320661)) (node (node (lf 32437539397651) (lf 136351925076026) (lf 32437539397651) (lf 32437539397651)) (lf 31339772796951) (lf 123709622509721) (lf 3490077)) (node (node (lf 35736342732825) (lf 15704342629) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 9298154428528259072156) (lf 3539291))) (node (node (node (lf 10403029131) (lf 128653061865496) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 14564270217) (lf 139104127639725)) (node (node (lf 30238650343447) (lf 16241680498) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849681) (lf 7852466261) (lf 1693419988130267224)) (node (node (lf 120407194820755) (lf 14630469699) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 1558296054712647706) (lf 3244331)) (node (node (lf 123708011454623) (lf 136355146301546) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697964) (lf 1053968771944571042) (lf 3342697))) (node (node (node (lf 2080514055) (lf 15369207836) (lf 2080514055) (lf 2080514055)) (lf 3020251149) (lf 7315628109) (lf 647215)) (node (node (lf 118209782161559) (lf 128654538260526) (lf 118209782161559) (lf 118209782161559)) (lf 63225610002451) (lf 1540279456911474710) (lf 1711436585662906428)) (node (node (lf 121508719763613) (lf 16241279054) (lf 121508719763613) (lf 121508719763613)) (lf 136901614297241) (lf 68725987057755) (lf 3506491)) (node (lf 811043) (lf 1441187618913452080) (lf 128108608643271) (lf 3375481)))) (node (node (node (node (lf 89070240874630) (lf 100065222246416) (lf 89070240874630) (lf 89070240874630)) (lf 56628540203047) (lf 1876169) (lf 132506789159081)) (node (node (lf 1812111379) (lf 128653464518686) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 131956429390024) (lf 134156727894226)) (node (node (lf 119309428072601) (lf 105565599039546) (lf 119309428072601) (lf 119309428072601)) (lf 12416622771) (lf 48934106505241) (lf 3449251)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (lf 12550824107) (lf 139103053766813) (lf 3293523))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 7047028807) (lf 129758144512170)) (node (node (lf 14161436819) (lf 14630469667) (lf 14161436819) (lf 14161436819)) (lf 35737416572945) (lf 133605361377491) (lf 134706483601589)) (node (node (lf 32437673615371) (lf 117660629778496) (lf 32437673615371) (lf 32437673615371)) (lf 1396146674501828630) (lf 136904298930389) (lf 3490079)) (node (node (lf 53330676293661) (lf 16242221170) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021045) (lf 193520556802136) (lf 3408225))) (node (node (node (lf 13624500363) (lf 138548666662936) (lf 13624500363) (lf 13624500363)) (lf 58827831894059) (lf 58829979639883) (lf 8855504637150434525356)) (node (node (lf 47830836371475) (lf 16912769148) (lf 47830836371475) (lf 47830836371475)) (lf 106114751733905) (lf 14832804051) (lf 136905641238745)) (node (node (lf 120409073868939) (lf 15704342595) (lf 120409073868939) (lf 120409073868939)) (lf 66524816023607) (lf 121510733439131) (lf 3244337)) (node (node (lf 106113677893777) (lf 138554572243056) (lf 106113677893777) (lf 106113677893777)) (lf 1581215) (lf 860261) (lf 3285391))) (node (node (node (lf 5301985297) (lf 133051376877596) (lf 5301985297) (lf 5301985297)) (lf 7315267629) (lf 13758980237) (lf 7584194609)) (node (node (lf 118209782210711) (lf 138550143057966) (lf 118209782210711) (lf 118209782210711)) (lf 92487031319405306755432466) (lf 119311441649815) (lf 139104664395965)) (node (node (lf 6936696433977169445004) (lf 123159664394326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288604825) (lf 68725987057749) (lf 3408193)) (node (lf 1859747) (lf 12953559225) (lf 127558852821158) (lf 3506553)))) (node (node (node (node (lf 188423) (lf 9664315408) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 125358554317000) (lf 1925227)) (node (node (lf 5570224147) (lf 138549069316126) (lf 5570224147) (lf 5570224147)) (lf 385063) (lf 63228026200147) (lf 2007157)) (node (node (lf 7969822190145161576596) (lf 119859250413626) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685090997) (lf 66526963769369) (lf 3211535)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 1548349) (lf 123709890863261) (lf 3424599))) (node (node (node (lf 900812294115631238) (lf 105563317338136) (lf 900812294115631238) (lf 900812294115631238)) (lf 89464347826477860678582280) (lf 1646791) (lf 1941613)) (node (node (lf 86321931657363) (lf 1876131) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 981902380739747986) (lf 139104664330421)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 101717107957927) (lf 123709622395033) (lf 3227941)) (node (node (lf 53330676293649) (lf 16913309820) (lf 53330676293649) (lf 53330676293649)) (lf 106115557138589) (lf 1585320401323098144) (lf 3539297))) (node (node (node (lf 95118293049483) (lf 100066027552796) (lf 95118293049483) (lf 95118293049483)) (lf 129204227498123) (lf 120410282221707) (lf 925799)) (node (node (lf 47832446984199) (lf 11677491246) (lf 47832446984199) (lf 47832446984199)) (lf 7084346957107568115856) (lf 16443449557) (lf 136905574121656)) (node (node (lf 8043618172539877081226) (lf 14362001486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 66524816023593) (lf 990912328639266970) (lf 3359031)) (node (lf 123705863905425) (lf 1499311) (lf 1908965) (lf 3391859))) (node (node (node (lf 5301854215) (lf 10940039198) (lf 5301854215) (lf 5301854215)) (lf 12684992683) (lf 15906611405) (lf 16175177905)) (node (node (lf 1253401) (lf 12214452278) (lf 1253401) (lf 1253401)) (lf 133603213631667) (lf 118761685926038) (lf 139104597278908)) (node (node (lf 8117414155484147122316) (lf 128657222615126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084382990303170461848) (lf 68725718491165) (lf 3547567)) (node (lf 1384611) (lf 106115557171377) (lf 66528037642343) (lf 3375485)))) (node (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 98531217785703672605851654) (lf 7181459531)) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 102157552558725185994768402) (lf 68727597867061)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 16443220149) (lf 136903762043093) (lf 3211543)) (node (node (lf 35736342749201) (lf 136354475212896) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311931) (lf 9298167940976811344076) (lf 3359067))) (node (node (node (lf 352267) (lf 119856968712216) (lf 352267) (lf 352267)) (lf 12416589993) (lf 1777865) (lf 139104396091627)) (node (node (lf 954862087250813074) (lf 15704809578) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524493969) (lf 5973385299) (lf 9298262528114529304756)) (node (node (lf 120407060603027) (lf 136352327729216) (lf 120407060603027) (lf 120407060603027)) (lf 12282388631) (lf 8265118743802991411352) (lf 3162407)) (node (node (lf 88521357598865) (lf 136354877866086) (lf 88521357598865) (lf 88521357598865)) (lf 139101174472861) (lf 123709823844512) (lf 3342691))) (node (node (node (lf 918828891648401546) (lf 10469621788) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 128656552321162) (lf 876623)) (node (node (lf 87421443301511) (lf 123156980039726) (lf 87421443301511) (lf 87421443301511)) (lf 32439284441139) (lf 16443416725) (lf 2072701)) (node (node (lf 103914654638235) (lf 1876046) (lf 103914654638235) (lf 103914654638235)) (lf 106115288719513) (lf 120410617757850) (lf 3522871)) (node (lf 1335331) (lf 1581121) (lf 7047274595) (lf 3277173))) (node (node (node (lf 1140957193) (lf 105563719991326) (lf 1140957193) (lf 1140957193)) (lf 15906250925) (lf 647239) (lf 1666395641519816786)) (node (node (lf 101715094462613) (lf 12214640694) (lf 101715094462613) (lf 101715094462613)) (lf 8929061901273753084066) (lf 1777753) (lf 3162371)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 1414163272303001626) (lf 123709890978005) (lf 3260741)) (node (lf 1482921) (lf 680003) (lf 108807456308923179341512744) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23524ebc4af09e5 0x204a154c2a90566 0xa9e154880d054e 0xaa64e6865912d1) (w 0x276632b865912c1 0x23924edc43f082d 0x23a24eec9bb0cb6 0x27764ee86570cca)) (q (w 0x1db4394c8030e51 0x1db24f0c18513bf 0x145c42449e39006 0x6124f2c9cd1336) (w 0x1c4c3ba49e78266 0x27a63f587e88eeb 0x10fc2a049eb8ee2 0x27be2e285ec93db))) (q (q (w 0x1ec24f8c52b082d 0x16d44f9c7e90fd6 0x16d24fbc6cb13eb 0x1ca43d649f98346) (w 0x27f640187e693f7 0x1cea4ffc8030ec1 0x10240fa87810f56 0x27f64fe87569403)) (q (w 0x276a501c23d0c29 0x1c4c3984a0588d2 0x262c2b4886c8e63 0x282606a89e6940f) (w 0xe744364a0b8346 0x21e412c887c941b 0x284607284fa941f 0x284e32a865d1375)))) (q (q (q (w 0x28560d1819f1035 0x285e0f682fb001d 0xcb23a8c7f30ea1 0xe7c1f34a19869e) (w 0x287618d86c09437 0x287e21b843f09f5 0x1bd2510c30f05f9 0x1db2511c27704f2)) (q (w 0xfa41be8a2593fe 0x2502513c1a3073e 0x28a649889330b06 0x16fc515c4cd1409) (w 0x1df2516c55b0ab2 0x28be20487a90fca 0x8742f74a318af2 0x28d629686da9467))) (q (q (w 0x1eba51bc6a50d25 0x1b5251cc7f90ff6 0xf3443c4a3b8c16 0x7344444a3d879e) (w 0x290638a87f6947f 0x1dcc3d9c7b50f65 0xfac522c5b31487 0x1c3e387875a948f)) (q (w 0x1dba3adc9fb0b65 0xfac524c7f90ff6 0x2936401879e9497 0x1c443b34a4f8f5a) (w 0x1d8e3fd876294a3 0x29443d24a538e56 0x22c6458800e94a3 0x3a52aca4d0fed))))) (q (q (q (q (w 0x22940074a57919e 0x22d645a800e914b 0x105a451c8a3001d 0x27c252cc5950b22) (w 0x290c1f549f18a42 0x176c1e286f494b7 0x297610282070bb2 0x54e0aa800902a5)) (q (w 0x55620b88b7001d 0xcc23abc8030ead 0x27ac36548b793fa 0x29863ab876c94bf) (w 0xb741bf4a638662 0x299e388875c94cb 0x1bca534c72f0662 0x1e5a535c5d90bb6))) (q (q (w 0x29b639687978fd6 0x1f9c537c8030f25 0x29ce387872c94e3 0x25f244fc89f001d) (w 0x29d649788f9069e 0x242a53bc58b082d 0x29e647e88f90a12 0x1fe253dca6f0f59)) (q (w 0xdcc08e4a7d8ff6 0x1c46388872e94ff 0x267a397c52d0db1 0x2a0647e8933069e) (w 0x22b64b988ad0411 0x1bd2541c7790811 0x822542c5d90bb6 0x220a467c9b7119e)))) (q (q (q (w 0x24b2543c8910cb2 0x2a2e49d8a898cb2 0x1c360fa870d0e79 0x1b6239ec0a90ab1) (w 0x9643184a8d8d4a 0x2a3e055800e84b3 0x1a42548c7630eb1 0x17143174a938d4a)) (q (w 0x2a5e2438a58952b 0x1e5454cc7fb0f41 0x2a7635286d49537 0x2a7e4bc860112e9) (w 0x2a8610b86050be1 0x2a8e472860111d1 0xc7426e816b0181 0x224432a888e954b))) (q (q (w 0x22343318882954f 0x220c32f888e9553 0xe7c1ce88729557 0x21541d488ee955b) (w 0x2ac6333892c955f 0x226c0074ab391aa 0x255c3318974956b 0x22a6454800e956f)) (q (w 0x2ae62ea85db0d1d 0x2aee29084a709ed 0x2af633c84410c25 0x247c446812310d1) (w 0x175c2ed86d6957f 0x270c33088e89583 0x196c32a88e69587 0x18c42e54ac39586)))))) (q (q (q (q (q (w 0x14244764ac5809a 0x19844cc4ac791b6 0x15b44c04ac991be 0x18c2565c8651342) (w 0x194a566c2770506 0xfb2567c5d908e6 0x1fac3ec4ad1854a 0x1f52569c7650fb3)) (q (w 0x1a043b68ad59006 0x2b6631b867895af 0x2b6e0fe820306f1 0xfa256ec23f05ad) (w 0x2b863738adf9492 0x1d62524ca490dcd 0x2b963eb8ae38ff6 0x16da520ca410fa9))) (q (q (w 0x176432845b793e6 0x2b9e3ab87f68ca3 0x1bfa574ca2506fd 0x43998aeb8fe6) (w 0x17d43644aed83ea 0x2bc628b86ca95df 0x1f5a579c6991129 0x1f5434047d78ff6)) (q (w 0x111c01b47d58e2a 0x271c1a7893895eb 0x2bce579889695ef 0x1bfe38086ff0001) (w 0x22d2380c6990d05 0xd3c4264af9828e 0x28941c04afb869a 0x235257fc3e915fb)))) (q (q (q (w 0x23c2580c8d1069e 0x1c4c3b44b03869a 0x1da61a98af08e27 0x17260f785d50b91) (w 0xdfc578c9ff0fed 0x12c0268634960b 0x2c1658286e6960f 0x2c2633c84410921)) (q (w 0x18ba585c34f07d9 0x1a5c3404b0d8c7e 0xe5c37b4b0f8dea 0x2a441964b118d2e) (w 0x2c4e31f86f29523 0x1a1258ac34f10fd 0x161c53b4b1785ca 0x1af258cc55514ef))) (q (q (w 0x29841974b1b89ae 0x27c406e84f4963b 0x2224035881a963f 0x2c8e34b86f69643) (w 0x2c9637c831f0de5 0x232593c2e506fd 0x136c37c4b29859e 0x1e2e3f9878a9657)) (q (w 0x208a596c69912d5 0xa9e15388e9054a 0x157a597c353127d 0x16042ad4b31895e) (w 0x2cd62c084169667 0x216a59bc5810aa9 0x22dc3644b398746 0x9401484fc916f))))) (q (q (q (q (w 0x2cf626a84169677 0x24fa59fca1f09ee 0x2d0634b86990daa 0x105a5a1c06f1259) (w 0x111c20b4b4589ae 0x148c20b4b4789ae 0x9ec1e24b498a3a 0x2d362a984f69697)) (q (w 0x13ec2348437082d 0x105c26a8558969f 0x14d629a841696a3 0x1e825a9c439082d) (w 0x133c20b4ae395c6 0x1b6c18d86be96ab 0x15fc59a4b578daa 0x2d6e28886ca96b3))) (q (q (w 0x18425aec1890b7d 0x184636a86d9048e 0x1ba2417c82f001d 0x1de238ac7150fee) (w 0x1de6204800115d6 0x2bae377831f0d81 0x2d7e02b83bb02dd 0x2d8627b84cf0b7d)) (q (w 0x105a0fbc1f7001d 0x176c5ab4b63890e 0x11c42df4b658daa 0x2da621f85be96cf) (w 0x15525b5c4d70de5 0xd344184b6d899a 0x17542e34b6f91a2 0x2dc621c84288b8f)))) (q (q (q (w 0x16925b9ca5b0b61 0x13da2d1c5a30822 0x27c450845a5895e 0x2dde26d868e96eb) (w 0x15625bcc4a90ab2 0x160c37b4b7b8b0a 0x1b5412386d896fb 0x13f421c84f6848f)) (q (w 0x2344035880e96ff 0x2e0e1c386f49703 0x16c2536ca6d09cd 0x2e1e0c28b8593f6) (w 0x2e262af846b0ab1 0x1a525c5c0c90309 0x1fec3954b8d85ee 0x151c571832e971f))) (q (q (w 0x1de2571c49905ca 0x17c2228c44d08a2 0x1a3a5c8c441086e 0x294c1c04b938b8a) (w 0x2e5e29284f6972b 0x15642aa804d08bd 0x2e6e1d483e89733 0x124a5ceca5f07d1)) (q (w 0x104420685bf03a2 0x1c5638a879e973f 0xb4433c4ba18a8a 0x13a453d85b49747) (w 0x1e865c787a0974b 0x2e3e29b8531082d 0x2d8a29ac52f0a69 0x4942a44b638902))))))) (q (q (q (q (q (q (w 0x27ec2da4ba7889e 0x2eae09181849753 0x2eb620b84a308b9 0x2ebe40281931055) (w 0x16c25d8c5670a91 0xda5d9c547149e 0x1dac3c44bb5848a 0x2ede00084530e16)) (q (w 0x18525dcc6450c59 0x1abc35382090c86 0x2ef60c783e89777 0x299e1978a670f31) (w 0xcba5dfc06d1019 0x2f060c28a7394e6 0x17ba5d4cba90309 0x2f1610c8bc38c0a))) (q (q (w 0x15b41cb817710a9 0x21525e3c6e30dca 0x1e0c2044bc9876a 0x2f2e08b88308f07) (w 0x2f0a5e6c02f0225 0x2f0e10486530436 0x2eec2f680290bdd 0x1abc3558bc303fa)) (q (w 0x2f3e20885c50d1e 0x23525e8c0e71061 0x1eb42d94bd3947a 0x2f5e33986d497ab) (w 0x2f6646a839f11a5 0x1e625edc66311c9 0x97450b47998f6a 0x239433188d897bb)))) (q (q (q (w 0xbf4004825e97bf 0x2f8e036887897c3 0x75c0e18be5901a 0xdfc57886e897cf) (w 0x2fae21584f297d3 0x2e6a5f6c3d510f1 0x1d7a5f7c7b70eea 0x9c27b475f8eee)) (q (w 0x12345f24bf189e6 0x2fd61a286c897e7 0x21e451e83d517b1 0x2fde1d1837e97b3) (w 0x194c1048bc505f9 0x2fe62e2827917ba 0x88a5fdc33311a1 0x17145dd85ef0682))) (q (q (w 0xcfc1058bfa97fb 0x7f432986050bde 0x1fe43fd875917fa 0x18d4024804d178e) (w 0x30c053800f17f2 0x2f3c208863709ee 0x1abc34b889b11c6 0xb7426d84df09ae)) (q (w 0x1a3c35588ef0d2a 0x17b23fccbdf0b8a 0x7f45dd8bc78852 0x1d7c1994bbb8b8a) (w 0x8243028bc697f3 0x23743fc8bbb0ca6 0x226c4718bcf0822 0x171434786ab0d5e))))) (q (q (q (q (w 0x13454747f997be 0x136c3fc8b790aaa 0x17145e7868f0d2a 0x1fe6471889b17be) (w 0x1b6a547cbf117d5 0x19044ee436586ca 0x2eee47187f9082e 0xa410c8bdd17c1)) (q (w 0x1b0430485ed0bde 0x1a5431a83150412 0x19245dd85c50d1e 0x1fe420b846d0c8a) (w 0x16ca3fcc8e31136 0x2eee2a38a4f949e 0x105a5e3c0d50309 0x112c5d04bcf88e6))) (q (q (w 0x2f863cb84e69743 0x8ec36d4beb8f62 0x18d25fdc6090bde 0xcd43484bfd84be) (w 0x182410c85ee97ff 0x1aa417886909803 0x301632c88d89807 0x301e40187ad0b5d)) (q (w 0x1df42044c098f3e 0x17bc01484288efb 0x1854606c5ed1817 0x301c3c94c0f83fa) (w 0x3014474479389ca 0x17b450185f2980b 0x301e30086d49407 0x17ca5fec45d17f9)))) (q (q (q (w 0x2ff400184290446 0x181410482f105e6 0x134434885c5181a 0x190420b84a9094a) (w 0x238c44d8c050c86 0x1fe65ef85c50ff2 0xe0c5fec13317b1 0x1a943794c1186fa)) (q (w 0x305655788d49827 0x2cda60bc3d511a5 0x1a5c3734b3788aa 0x306e09985489833) (w 0x15523c0c7810811 0xc543604c1d88aa 0x2f4a60fc68f0d2a 0x2a3a610c19d036a))) (q (q (w 0x3744184c238a4a 0x309627f851709ee 0x4cc0928bc911a5 0x309e28f8a8e9793) (w 0x68446a82d51019 0x30444694c298346 0x304616e824d071e 0x1e92615c5330db1)) (q (w 0x53c2af4c2d8f6a 0x2fb65f688d2985f 0xcba3cfc9e30f3d 0x4ac5f649e381aa) (w 0x2f42704bed824a 0x30ce2c386f29863 0x11725f7cbef0b61 0x30d6317862d009e)))))) (q (q (q (q (q (w 0x2354580835917a1 0x27ae4f583e897a3 0x30de35585910de5 0x23ba61cc48d177d) (w 0x15842b38c3b8de6 0x30fe06a88d0987b 0xa8c620c5f50cf1 0x97c5f88c0e9887)) (q (w 0x15640558393001e 0x136c353804f08ba 0x1a54347841109ae 0xe2413b825e981f) (w 0x12340c38be4988b 0x236422e85590b7e 0x135c26d8c0f009e 0x1a3c471889b0822))) (q (q (w 0x303e234841697cb 0x171431688e317ca 0x2f963fc8bdf152a 0x47c1c9838311a5) (w 0xe4e16e824d16f2 0x303456385f50d8d 0x1d941c94c4791da 0x2fc462387e90fd6)) (q (w 0x226c5bc80ab001e 0x1a9c26b86950d2e 0x1044027845d0d1e 0x2ff45d8439391be) (w 0x1ed43fb87a50dce 0x234c3b087671006 0x1d862b3838f1822 0x171431683931529)))) (q (q (q (w 0xe4e5f28bdf0ff2 0x237437c876111dd 0xe4c20b845508d6 0x1a5c4718be511be) (w 0x13c622844b0d1e 0x2a542e286950c5a 0xe4e44d87f917be 0x171a3b0c3591739)) (q (w 0x7b418045c783de 0x88e0f482228603 0x1ae2112c1e90449 0x176c35e46b98bb6) (w 0x1afe2ed86be8d7b 0x97a2e5c1ef0b95 0x7b4181425f83d6 0x1aee2ed86ba8607))) (q (q (w 0xbf217fc1ed05fd 0x176c50e42fd83da 0x1b062ed86c08f4b 0x1852327c5d90c9d) (w 0x176432946158bae 0x184e2eb86128ca7 0xa9a3f4c1ed1441 0x176c5a342a787be)) (q (w 0x226e2ed8b1a9007 0x94250ec4db15d5 0x173c2fe425183c6 0x17fe2e785fe8bfb) (w 0x1a8a229c3fd08a5 0x174c35046a38ba6 0xbbe0f282ee8d43 0xbaa176c1e505d9))))) (q (q (q (q (w 0x174431e42eb83ca 0x12861ff84a08c7b 0x85224fc3ff093d 0x784109421583c2) (w 0x107e1fd841e8427 0x2aea2e1c1e70b85 0x164c5cf4a2181ba 0x2bae1fe8bb69577)) (q (w 0x1142562c1ef1589 0x1c5e143fd87fa 0x1c26384800088a3 0x2385c70b0001) (w 0x1c1400047038e06 0x638380008e0b 0x7d2383c73303e9 0x1cdc0fa47338e6a))) (q (q (w 0x1cde39c81f48e6b 0x8da0fac73b03e9 0x1dec20442378e8a 0x10263bf84088e73) (w 0x19a221ac7870869 0x1fec39246698fa2 0x8de3f582368e4b 0x1c8221ac7d30869)) (q (w 0x1ed439347218f6a 0x1c8e3bb87228e4f 0x1cfa39dc7f30f71 0x1fd4381473f8fe6) (w 0x1cce3fa87328e07 0x1d0239cc7f50e71 0x1f9438247418fca 0x1cd63f287348e0b)))) (q (q (q (w 0x1eea3a2c7e50ef9 0x1f3c00047778f9e 0x1cde3e787368003 0x1e3a204c7cf0811) (w 0x1eac3ce477b8f56 0x1c263d587088efb 0x1d2a3bfc7ab0f01 0x1dac385474b8ed6)) (q (w 0x7a60f4800e8e17 0x3a0fdc1fb001d 0x77c00741ef83de 0x7ae0f5800e83bf) (w 0x3a0f6c1ed001d 0x21dc00741f983f2 0x1e0645d800e8ed7 0x3a3c3c8c7001d))) (q (q (w 0x214c007478f9186 0x1eae465800e8f3b 0x3a3dac8bf001d 0x1c104400f9016) (w 0x2e0058208800f 0x170a006c00d0411 0x172a104c5cd0802 0x176c50e45c38baa)) (q (w 0x1ee60258ac48b97 0x1dfa228c5d908a1 0x97a281c50d0a06 0x12a422e47bb8596) (w 0xbf23e7c04f082e 0x11a43e747d18442 0x18b44718393152a 0x1f3e5ef87f90b8a)))))))) (q (q (q (q (q (q (q (w 0x2fda3e9c76306fd 0xce43f447e58256 0x1fae32e88e68673 0x1fce005800703d9) (w 0x1a423fac39d07d1 0x23623fdc4b7015e 0x202e43c880d00da 0x17e62fc85fb1401)) (q (w 0x28f22fdc3c911a5 0x1dd41f5485380da 0x21e41ec88d090ef 0x22ee27380c90196) (w 0xdfa3aac7090ea9 0x29c427348bf873e 0x48c1bf48c38d96 0x2f8a465c39d118f))) (q (q (w 0x1f4c3954a01830e 0x28760928bc68fa7 0x1a52562c4cf16ed 0x234258dc69109a2) (w 0x197c46c4b478796 0x2e7e32f88e696ef 0x239a3e7c8d90f9e 0xa0c3274b7796ee)) (q (w 0x1ba452a85488c9f 0x2ede1d1856d0256 0x2e9a5e1c6a7180d 0x2154557856d0e2a) (w 0x1c5643c88d50dbe 0x2c00680071569 0x2f7e24a8692974f 0x4945c54be585ba)))) (q (q (q (w 0x7640e9883110aa 0x14445f04bf7831e 0xf2c61f4be18e5a 0x5144694bfd947a) (w 0x2e6c1f48855073e 0x215409d88789823 0xd6460881a70336 0x30fe34b868e9823)) (q (w 0x13f2622c3d111a5 0x14bc5e14c49884e 0x313653e86e69897 0x214e24688531019) (w 0x151c2a4849d07f9 0x313e3ba83e887fb 0x2e6a628ca550a8d 0x18dc61a4c539492))) (q (q (w 0x1fdc33f86e30b82 0x151c3d18a4d0fb2 0xe8c626872a98ab 0xf240c988d3030a) (w 0x6ac6294c4d947a 0x313446a8bd1155e 0x126446d84f70186 0x2fb432f88e718aa)) (q (w 0x23bc34c88dd10aa 0x32c4614bed91b2 0x12345f6880c9187 0x13544768c050ac2) (w 0x15fc2c98591099e 0x1f3c47588e3082e 0x2f5c61a87ea97db 0x301c2e488e50afe))))) (q (q (q (q (w 0x105c26a84db0f9e 0x1fae5f68c0511c6 0x1b9a5f6c7a10a8d 0x31361d1812b18a2) (w 0x1c52628c9df07d1 0x13aa0e2c1c503b6 0xb945e047158832 0xea452586e698a7)) (q (w 0x1bda525c6990ada 0x9e43294c55876a 0x2f2a62cc63518af 0x23541a28bd106b2) (w 0x316e3f585be9797 0x12645fb80c917c1 0x76441881c710f2 0x299e1728a6697c3))) (q (q (w 0x234446984e706a6 0x13fc1e583c917fa 0x230e1a988c297ef 0x12642988bf71061) (w 0x238c20b851d11b6 0x31125fbc7cf11d6 0x230c5ce88d1073e 0x2e7a622c3590d32)) (q (w 0x317e3798c5d8c7e 0x6c4630cc4511de 0x235424688d9101a 0x236c418849917ee) (w 0x13fc28e853109ae 0x1fac471841718b6 0x30143e788eb11da 0x318e31f8c3497ef)))) (q (q (q (w 0x31962888be71061 0x1b2a633c47b09c9 0x1dd43f383e91622 0x23bc45d879b14de) (w 0x2f9c4188359188a 0x12645f088d518ca 0x2f8a45dc8d9031e 0x1dfc3e54b118386)) (q (w 0x71c5f14be18c7a 0x13dc5ae8be297cf 0x1fac246880d11b2 0x23ac3f588bb11b6) (w 0x2c4446c48bb8f9e 0x17fa588c48d101a 0x29225f1c7330f86 0x21545578b9b0ada))) (q (q (w 0x1a640368879037a 0x29261ac818f0dbe 0x23bc45d84d118bd 0x235458888311492) (w 0x105c246880d17ce 0x23ac3f588d911c6 0x30145fb85bd0f9e 0x29455a48bb91da)) (q (w 0x134524c4f717e2 0x128c5fbc5550ab2 0xcbc33e86ca988b 0x20c4288876098bf) (w 0x6f40e18aaf0ec3 0x1b7c34c806d10f2 0x70c3b04aaf831e 0xe5c34b8c3910f2)))))) (q (q (q (q (q (w 0x23bc31f86f90de6 0x2e645f388d5155e 0x63c46c87cf11d6 0x1fac246880d0b7e) (w 0x20c42888c608ec3 0x13445f388d51622 0x238c20b8761092a 0x63c46c87cf11d6)) (q (w 0x1fac246880d0b7e 0x1d8462288da8ec3 0x1fac4718417180a 0x1d8645d88dd11da) (w 0x3042557c1991715 0x214c46a835914be 0x2e6458988ef0d32 0x20c4602855911b2))) (q (q (w 0x13fc266853109ae 0x105c45d88dd0ec2 0x23ac47687eb11c6 0x39455a47618f9e) (w 0x11945754853963e 0x297e2b68c4c9177 0x316a575ca7d0dc9 0x238c20b87610a5e)) (q (w 0x2c7e32c88e89623 0x202e602848d1015 0xb943b689ff0fc9 0x234c4688b6f07d2) (w 0xf645ec885511aa 0x6f40e181c707aa 0x202c5f3c18f02f6 0x237458887cf11d6)))) (q (q (q (w 0x191c18b8ba69017 0x91c36c86f30dee 0x23ba608c8e30d62 0x14bc3f58c111016) (w 0x202e47184170ec2 0x124c55d86390389 0x105c29788d911d2 0x2fca0e2c76111c6)) (q (w 0x23ac58881c517ce 0x193a0e2c8d90f9e 0x1ac437986f717ae 0x14bc3f581c511de) (w 0x239c47184170ec2 0x15620e2c8dd1016 0x28042ac4639823e 0x198c4728c0709a2))) (q (q (w 0x2c44602848d101a 0x1fac0e287610a5e 0x71646c88e3082e 0x13da327c6b10de5) (w 0x1a5c36c4761892a 0x15b42a347eb868a 0x1a6461d480b824a 0xc7c37c4a018d2e)) (q (w 0x2f9e18f86bc9623 0x1be25f9c47d0a91 0x18b25f3c6f317ce 0x17145ed4c1188d6) (w 0x30ee234862c9873 0x1fe461c8c4d986a 0x23ac5bbc8d916ee 0x2e9e4718ba698b7))))) (q (q (q (q (w 0x1242630c1af16e5 0x3196302867905a6 0xf0c5d3866311ca 0x1be442a86b70822) (w 0x15842b48c3d17ce 0x237c46c8c5d0cf6 0x151423d879298d3 0x3014634847b9812)) (q (w 0x236446f88db0932 0xf0c6328ba68f27 0x1be4632c6b70822 0x239c31f8b1317ce) (w 0x23a4331865f11ca 0x15842b488550cb2 0x31a633d88d911be 0x2342635c2350bfd))) (q (q (w 0x31b61ec88d305ca 0x1bd45e488791706 0x2b5433f86850d2e 0x18c42d785c10f5a) (w 0x15142a3844b0c5a 0x2e9a5c1c65f11ce 0x9ec5e58c6f9746 0x2f9c37c84df0d6e)) (q (w 0x18fc33c88ed1626 0x137416a8bca98e3 0x31c423884170922 0x1b1c36585f50cf2) (w 0x31c631f88ed11c6 0x30c4688bd1065d 0x21e427b83d9147a 0x1a5c33e86f51792)))) (q (q (q (w 0x1ec43af89e918e2 0x18fc476867b0f6e 0x2e0c2d78bf3092a 0x197c473863f1812) (w 0x1e4c634865911d2 0x1e4e47788d911be 0x316a5e8c49908f5 0x23523c9c8dd0f26)) (q (w 0xe5c1df8bcb07d2 0x30f45f386f909be 0x15a442a856111da 0x89c2ff86c89813) (w 0x1dc45d38bcb13d2 0x137c35b83bf0786 0x2f9c50086f91812 0x23a4473863f1626))) (q (q (w 0x1f0c33186590cbe 0x16b42b4873910aa 0x235c47085610aca 0x19ec2898515158e) (w 0x38c27b4bcb91da 0x166c2ce84169813 0xefc634c6f9187b 0x65c0d1885511aa)) (q (w 0x47c0c64c7191c6 0x167461a4c738a8e 0x1a1434185c11402 0x215463987a30fb2) (w 0x235446981af05ca 0xf6451e83d511a2 0x21e40718c09092a 0x280631f88dd18e2))))))) (q (q (q (q (q (q (w 0x4945e48c6910a9 0x239c31f8bf311c6 0x293432c88e90cbe 0x17043424bc98f5a) (w 0x112c172862d18e7 0xf542a288d111a6 0x21e4604849507b2 0x1eb45268ad51792)) (q (w 0x23a432f88e70c7e 0x28042d98c758cb2 0x196432f88e911ce 0x2b1c46e88d91796) (w 0x280647685171062 0x5fe604817f10f1 0x2f2e35584a51861 0x237c3c98a0118b5))) (q (q (w 0x3174477479391de 0x2dae26a8b6a9403 0x105c618c47117cd 0x238c33d8a0116d6) (w 0xb345d34a0191de 0x316a63cc2d318ef 0x1e4c60288d91402 0x28065b58be68f27)) (q (w 0x12ea602cbfd11a9 0x316e27d84f30152 0x17d45fa4c7b8842 0x30a446a867907f2) (w 0x9c431e4bf58346 0xff263ec6e30dce 0x1f2431e43fd802e 0x320630185ec98ff)))) (q (q (q (w 0x103463d4c838842 0x150c2d5879318f7 0x1af2642cac709fe 0x72c37a82d70406) (w 0x1684045823902ce 0x180c5f386790be2 0x31d4205840d0842 0x16ac642818f0b66)) (q (w 0x2b1c27f867b0a86 0x145c418866311ca 0x239c477863f11da 0x59e32c88e90cbe) (w 0x234446a82e50bf5 0x13dc43c80e70346 0x19fc34084951812 0x151424a817e8bf7))) (q (q (w 0x1ef43bf844d1762 0x235c47085fb0412 0x5fe3fb8ad5185a 0x5fa226c6370dc6) (w 0x1704340417f8d32 0x234c4688c3505ca 0xf241e5848515aa 0x2fd446a880d0fce)) (q (w 0x1a645ec81a30342 0x5fc37385fb872e 0x1a644738543089a 0x1b9c31b85fa82ff) (w 0x150c0bf87ff0dc6 0x151a0bfc69911ce 0x310c1f6444d892a 0x234c1e88b010d92))))) (q (q (q (q (w 0x279a2fdc8d5073e 0x17ea1fec13307fa 0x2f641fe88d30792 0xff634c889911c2) (w 0xff2580c47d1761 0x27a437186e70c6e 0x1dd43988a4d14fa 0x1edc3d687af0f62)) (q (w 0x198c32f817f0b66 0x70460a417f8d32 0x7245df41c18372 0x21e4580812510aa) (w 0x293453e86e70382 0x63c2d987ad0f5e 0x59c36f869902fe 0x145427f865911d2))) (q (q (w 0x145c4188ac70a26 0x39c111416791da 0x13e411c802502ff 0x19e463a84211722) (w 0x239432f88e70c7e 0x180c63a41c18cc6 0x70633188e50382 0x7044f885211861)) (q (w 0x2e0c24a867b11c6 0x23a431f87ad149a 0x197c47381670cb2 0x31ec47241c191de) (w 0x62427b43fd8cc6 0xff43c98bc910f2 0x27b21fec8ef0a86 0x12540e083fd16d6)))) (q (q (q (w 0x16ac3d68a4d1706 0x23bc31f81670cf6 0x197c473865911d2 0x59c5e888db0b5e) (w 0x17fc2018c7c8383 0xc2c38687c70f9a 0x1b1c3658271046a 0x29f44f486e30dce)) (q (w 0x1a642d787af0f62 0x226447081c107fb 0x197c331865911da 0x1034632416782ce) (w 0x18fc5f386f30df2 0x198c32f88e511ce 0x159c2b488ef10aa 0x196447481670ac2))) (q (q (w 0x17b20b3c5ab0cf6 0x39c27d41c18842 0x13e621084fa8807 0x2f6c3c9c5c51905) (w 0x239c47587f913db 0x1e4c4724b018cbe 0x2c7c2a1866316ee 0x23ac563865f11ce)) (q (w 0x110433c4b8382ce 0x28462138a10977f 0x198c47285c51875 0x238c1c984a5082e) (w 0x23a40b388eb1602 0x23a447589ed0cb2 0x27b65cf81670cb2 0x2f6c580c5c5183d)))))) (q (q (q (q (q (w 0x238c31f87f9081a 0x1964474816711d6 0x27b446d847b092a 0x30d25e4cb9f1706) (w 0x150c1c9840b1872 0x2e7c23d849511d6 0x59c4f688db1792 0x38c0c6447b9706)) (q (w 0x196462e88e893db 0x18b25c1c56711de 0x2e445bb4bc98b8a 0x2f6c30286790472) (w 0x1be41e183c1174e 0x150c5c1865911d2 0x23bc2b488550ac2 0x11ec0b388eb0ace))) (q (q (w 0x1aac252868e82cf 0x2dde21085f088f7 0x2e0e17886ad0d21 0x104433c8c790921) (w 0x1b1c2fa8be7081a 0x1be43798697063e 0x6bc5e94bf591da 0x4ec0c64c15832e)) (q (w 0x27ba618c18110f2 0x2f6261cc7f90c06 0xf8c46a83f91852 0x30c0c78c3087c7) (w 0x10dc4f74c3189d2 0x2e9c20b86051887 0x9dc18f86ab08aa 0x1be43798a951792)))) (q (q (q (w 0x156a62ec8e30c7e 0x31d60a18c6588b6 0x109460f84b5156a 0x238c3fc8c39081a) (w 0x197c4738c5d0b8a 0x105c254839298f3 0x109455a4c8591c6 0x180c60f89ef096a)) (q (w 0x13c22a8c85081a 0x215463c8a951792 0x171462e88ef0aea 0x197c473856111c6) (w 0x15ec60a85b498f3 0x235c47087450f52 0x17d413d86788af7 0xb41228435174e))) (q (q (w 0x13a40618115022e 0x63c61088310836 0x4ec2ac402d8b6a 0x21542da8c7110f2) (w 0x1ecc016857b0ae6 0x1f9c3f687ef14de 0x135c26f840d09a2 0x1bcc5f38bf5063e)) (q (w 0x16ac477863f0df2 0x237456388db0ac2 0x1b1c63586ca805b 0xb945a388d4848b) (w 0x51443c88d30346 0x16d424a85590276 0x2b543d986810cfe 0x82412287e70fde))))) (q (q (q (q (w 0x1ce43bf87c30f7a 0x19ac2b088d711c2 0x15d442a86990ae2 0x18942ae44358cbe) (w 0xe7c4698c47028a 0x27a43728bfd11aa 0x236c3d787b114fa 0x68c602457b8c6e)) (q (w 0x16d42ac813b10f2 0x125456388db0af6 0x2b1c46d84e509d2 0x63c1a283e28af7) (w 0x1b942da86cb072e 0x29bc53e87b10fce 0x106c2bd87950f2e 0x158431b8435085a))) (q (q (w 0x23ac34c8ac711b6 0xb42ba885511da 0x197c47388dd18f2 0xf8e0b3866311ca) (w 0x1ecc2da847f1861 0x1ce43e182450fde 0x1a6433588d711c2 0x2ff42fd443590aa)) (q (w 0x15ee476869911b6 0xa8c2bd83eb1809 0x27a436385f50cf2 0x16d43db87b10eea) (w 0x23b434c8ac711b6 0x10d420d84e91862 0x23ac2b88ac711b6 0xb42ba885511da)))) (q (q (q (w 0x197c47388dd18f2 0xf8c0b3866311ca 0x1ce43e18244886b 0x17ee0548ab48af7) (w 0x18bc13a83d504bd 0x125422d867f0b82 0x21e409d85590ab6 0x17d433c85b51852)) (q (w 0x1f5c3d887e70d8e 0x10d43ca879714de 0x15d434c885507c6 0x23b463c88eb005a) (w 0x198c4728ac70ac2 0x59c46e865f11ce 0x18fc62e8be6805b 0xb425e856f11de))) (q (q (w 0x198c472865f11ce 0xb62b0816711ba 0xf8e33f85c10bd9 0x127a016c02d163d) (w 0x276340867f013a 0x1a642bd87e715aa 0xe4a21aca830f16 0x82225ec4af0f26)) (q (w 0x10d63bf84350f7a 0x116c22a89f11491 0x15ee47185550ab2 0x1f0e32084550c59) (w 0x128c33f84170b82 0x3084418857b092a 0x1fbc56a87b30b6a 0x17c23f6c8e30fce))))))))) (q (q (q (q (q (q (q (q (w 0x4fc55a84271676 0x29262aa855908b6 0x21e403684851019 0x105c22a855b0276) (w 0x1b1c2fa8a490946 0x215421a842d0fda 0x238c2ba85710d32 0x138c2b088d711c2)) (q (w 0x197c47384bd11d6 0x198c472865911d2 0x135c622443591ba 0x1fb631f8b1317ce) (w 0x1fb4477856f0869 0x239447488e7097a 0x23b433186590cbe 0xb42b0816711ba))) (q (q (w 0x12c40a18ab4886b 0x2a59dc5550ab6 0x10845ba4b47876e 0x115422d8417156a) (w 0x284459d4bfd91c6 0x15ec62284b117fa 0x198c32f88e511ce 0x158446e857510aa)) (q (w 0x15ee28b883109fe 0x197c47487ed11cd 0x15ec4778b3b8cb2 0x237401685610cf6) (w 0x15ee476843502ce 0x23aa5fbc4af17ed 0x10d427f8bf70af6 0x59c46e8561005a)))) (q (q (q (w 0x197c33183fc805b 0x1fbc3d985ae87fb 0xff4477863f17ea 0x2264470865f11ce) (w 0x19ec47485ab11da 0x31ba21ac02d0cb2 0x9ec5b988d50772 0x1c2a2bdc2a3072e)) (q (w 0xf8c24d806900ca 0x1bd434b82450f8e 0x6b456a89e90af6 0x16bc40687ad0f62) (w 0x10dc5df88550916 0x29dc2c7842d0c06 0x239447388ef0c7e 0x238c331865f07fa))) (q (q (w 0x23b444c88d711c2 0x23a446d816711ba 0x19621a802d0cb2 0xc2c11a842d17c5) (w 0x1b1c3658c4704e2 0x226447086e30dce 0x3212034c8e511da 0x30e43018bc908aa)) (q (w 0x125461f43e393de 0x29f44f484e500d2 0x1eb43d787b114de 0x236c62e88ef0b5e) (w 0x239c1f184190b8a 0x23ac33188e50cbe 0xb432c88e900ca 0x1fe2034c16711ba))))) (q (q (q (q (w 0xff62a68bc9086e 0x1a41fe84370725 0x197c47288e707c6 0x23ac32c88e90cc6) (w 0x1960b388dd00ca 0x82463e84070139 0x1cd43bd873b0f92 0x8d418581f50e0e)) (q (w 0x1b8c36386cb04e2 0x2b5453e89e90dce 0x16bc3d687af0f62 0x138c44c88e10d32) (w 0x197c47384bd11d6 0x2374474866311ca 0x8d6012822280d3 0x17c411c8a1f0686))) (q (q (w 0x29dc5df84210c06 0x1a44778b3b0c7e 0x197c47288e7097a 0x237447688e30cc6) (w 0x50c2d4406991d2 0x108427943e39662 0xb432c806887fb 0x16c2032c16700ca)) (q (w 0x1eda034c6e71472 0x10341c94407989e 0x2c1221ac8e31602 0x215446983a305ca) (w 0x157c08f8143029e 0x2ad4073845b11a2 0x13fc61284f717e2 0x126e34c85171062)))) (q (q (q (w 0x82463e8a410139 0x2a0c3de87cb0f16 0x68440644bd8efe 0x38c2d988790916) (w 0x13ec33f87db0f66 0x105c64184210b82 0x125425184bd08c2 0x238447186170936)) (q (w 0x142428a84ff11ae 0x145c41888dd0a26 0x2e7c2ee86990cd6 0xf8a230cbdb11d6) (w 0xe4c22d840b081a 0x2fc455a8b9f095e 0x11842578bf7184a 0x13fc01685ab0dbe))) (q (q (w 0x1940b388dd158e 0x8e40bf402d91da 0x2efc5ba84fb0be2 0x29dc2c584210c06) (w 0x5fe31f88e30fda 0x1be41c6827704bd 0x214c27a438d8ab2 0x238c1c68a77086e)) (q (w 0x128c2a68be6871b 0x18bc22a845b071a 0x18fc0bf85c90c5a 0x20c456384ff173e) (w 0x237447680650a2e 0x5fe01688ef02ce 0x13cc53b842117b5 0x23bc0bf84af17ee)))))) (q (q (q (q (q (w 0x2b1c27f88e3005a 0xb6032816711ba 0x2c7a032c1431661 0xc4125402d805a) (w 0x156c025863482cf 0x10ec2f7417f88b6 0x2fac2d8438d8be6 0x11861ce8c6087c7)) (q (w 0x30d224dc31f0d81 0x12f62e28bc908d6 0x1be22bdc42709f5 0x10dc279438b8716) (w 0x1f1e3ad81848ef7 0x1bd23e4c43f0ef5 0x12e23f6cc350d0e 0x2cdc3fcc55b015a))) (q (q (w 0x214e208858108aa 0x23a2476c8e316c5 0x237a55ac65916c6 0x23b6206802d11da) (w 0x237c563c4810389 0x47c532402d805a 0x12da582c5590d26 0xb259dc45d0012)) (q (w 0x16fa016cb1f11da 0x2b1a476cb630a3a 0x10dc62d4ac7890e 0x2b1c58f4beb881a) (w 0x1d860618760958f 0x2f9a5fac4950d05 0x117c2ad4bf78c96 0x2e6425c8009015a)))) (q (q (q (w 0x14cc2688c0688bf 0x15642ad8455082e 0x30163d985b297fb 0x215460ac7670aea) (w 0x2ff408f813b06fe 0x238c1ec88d105ca 0x21e433188e517b2 0x2dbc2034bfd805a)) (q (w 0x23545ec83d90b6a 0x2ff4418850b147a 0x10fc5ab4bfd90f2 0x238c5fe840d0c16) (w 0x305c01688eb11de 0x2ff658f88df10f2 0x116c0c680df0bf5 0x20c409d85590ab6))) (q (q (w 0x63c0d781b510aa 0x237c5fe85fb97a6 0xa8c56c4bd390f2 0x1dd453e83eb0dd2) (w 0x2b662d987b70f5e 0x180451e88d517b2 0x2c7c5fec02d17b6 0x105c29d8b56982f)) (q (w 0x20c442a858d0b12 0x28f446a8c21035e 0x105a612c8e30c02 0x2f6a618c58d0b12) (w 0x305c612c02d184a 0x315a61cc8ef0ac2 0x30fe316863508ee 0x237c5e98c39163d))))) (q (q (q (q (w 0x30e6294841697a7 0x128c2ad8b5708aa 0x18044718a490276 0x21542ba8ad89493) (w 0x292647786011492 0x311639a874704a1 0x23545ec8a4917b5 0xb44778879147a)) (q (w 0x2f66076857a9493 0x21e42fd8a49163d 0x29263008ad88bf7 0x17ec2b08c1711dd) (w 0x2b6646f8bd311b6 0x17ec56c8c25163d 0x17ee46f8bd311b6 0x8fc2ad8a050db5))) (q (q (w 0x9ec1e28ba70276 0x1be433c86b10d66 0x238c31f8b130c02 0x21e451e8b1f07aa) (w 0x2b6646e8bdb005a 0x18fc5df82a3148d 0x6bc469839d163e 0x21e451e88d507aa)) (q (w 0x158453b858f10aa 0x237c47185fb15b2 0x28e437445fb91ba 0xa41114a398b66) (w 0x2b6632586f2948f 0x17b25e9c3d518d9 0x13ea523c5ef148e 0x2e7a60bc4210a52)))) (q (q (q (w 0x13445ab45fb8bf6 0x28ac612c601180e 0x28ae47185590ab6 0x2fec36d833b148d) (w 0x115420b433b8bde 0x10e4276851f0aaa 0x17bc014833b16e2 0x31dc2484c478bda)) (q (w 0x1894627c679047e 0x103420886b50aaa 0x301c5ab86db184a 0x30964718601188e) (w 0xfb462bc3450dad 0xb5450288d509ae 0x238c31286790546 0x19e461485b51486))) (q (q (w 0x12e2614c4ff0c4a 0x155405684cd1872 0x1b440684851852 0x18045158c47184a) (w 0x198c32c88e511d2 0x12e646f802d11c6 0x28ae294851f082d 0x12e646e84b90bf5)) (q (w 0x18d4324804b04bd 0x181c0e04c258c5a 0x17b421c8c0c8383 0x14ec29984169853) (w 0x125431c8bc69873 0x317626d8b56988f 0x276a630c601180e 0x31844edc4d508e2))))))) (q (q (q (q (q (q (w 0x31b601688e318d7 0x31be206860b16ad 0x2f6a63bcb55151d 0x1fac1f44c6d98da) (w 0x2c7a3f5c39f0dce 0x2e9a25cc4b918da 0x1acc36d827b047e 0x2c4c30086f90cf2)) (q (w 0x1fe42aa4c6d8c7e 0x191c56686f88ff3 0xb46368b1e98f3 0x3216322841698fb) (w 0x21dc46a4c878df2 0x2e9c2da8ba30f6e 0x31c41cb82a304f6 0x10fc37c86790d66))) (q (q (w 0x13fc31f8b130c02 0xb463e8b1f10ef 0x31f61b986da98e3 0x17ec46f8c7117b5) (w 0xb2c46a4c718972 0xa8c11f83ed174e 0x2c7c644c345177e 0x1b5436d86b30dd6)) (q (w 0xb44718a770c0e 0x323647189da9917 0x1dd46468c8b17b5 0x21540cb85b30f6e) (w 0x12e463885610b1e 0x12e62fd88df11ba 0x15622fdc39f07d1 0xe7c1f54855827e)))) (q (q (q (w 0x1dc1748aec91bb 0x1c4c1f4837f060e 0x12e45cf42e98eea 0x2ee622a8bb88973) (w 0x31c635983af0ded 0x322e0ce80c91749 0x3236206844116ad 0x2e9a25ccac70971)) (q (w 0x1ad462783750c86 0x301c6378b570db6 0x196447288e90c02 0x2d5a647c8e30cc6) (w 0x239447484110c02 0x238c3318659191e 0x142c418802d191f 0x12e4477856717a2))) (q (q (w 0x1ffa648c8df11d6 0x313c31b86e3180a 0x1b6c34b86b50822 0x18046038c2116ae) (w 0x2394474883118f6 0x238c3318659191e 0x324446d88ef11be 0x150c46f88ef0ace)) (q (w 0x1afa5abc02d0972 0xf0c37c4c8f863e 0x3222649c6471923 0x23540db85b31486) (w 0x2e9c24582cb101a 0x1acc11f8471189e 0x301c33c85610db6 0x237c31f8c6d0c02))))) (q (q (q (q (w 0x2c7e5ab8b1f005a 0x183433c823f0db5 0x2c7c5ed4b578c7e 0x313e13a82d6963f) (w 0x71620684110389 0x2a8e33186591545 0xb2636c5e70c59 0x71455a4c899546)) (q (w 0x7165cf88e3163e 0x1964474806d17f9 0x236c29688310366 0x12e42b384ff17a2) (w 0x20340e2802d11d6 0x28ac32c88e9090a 0x13fc5e888db11c6 0xb447584b90ace))) (q (q (w 0xe7c5b9480d838a 0x23a44ed8876956b 0x71401688e30cb2 0x23a243bc80d11de) (w 0xfb432c82a30cf2 0x30842da87b70eea 0x14b4322883116de 0x71427f88e31456)) (q (w 0x4d43bc48e3805a 0x152c04980d70836 0x1e6461684e709ca 0x15942b186850fb6) (w 0x30a424c8bd10b82 0x234446988e311b6 0xf645e983d511aa 0x238443b8879147a)))) (q (q (q (w 0x23ac25c889911ae 0x203447781c509fe 0x319a06bcb9f1912 0x170434287db0f32) (w 0x238c46d8c290932 0x28f41ec8bd311aa 0x113c473887710f2 0x13fc47584b901ae)) (q (w 0x322440688ef038a 0x35e5638bdb11be 0x10e461484ed0725 0x291a09ac9ef0b8a) (w 0x12d434a41c597f6 0xcee2e2833a8727 0x292225cca771825 0xa0c37b480d873e))) (q (q (w 0x2266063818490ef 0x234e23b846d0aa9 0x28aa46fc58b1825 0x105a470c4af11a6) (w 0x158437448e388e2 0x2a8c09a8bda91d3 0x4d606b802d173e 0x237e51588e111bd)) (q (w 0x239a470c495151d 0x197c55188e50676 0xb406b81350cc6 0x35e02d808c805b) (w 0x304a09ac64d0de9 0x1a3a472c4170c96 0x17140e047fb8ff6 0x23be320841691cf)))))) (q (q (q (q (q (w 0x1d32563c27904bd 0x1a8a58fc2b50e66 0x2dbe33f86850612 0x1bd25cfc6b1082d) (w 0x110436a4bd38c8e 0x29dc327841697b7 0x2ff6618855a8c9f 0x308620b864517cd)) (q (w 0xfb2633ca771625 0x1b9a644c6cd0ce2 0x10342d04c958d32 0xab4158870c992f) (w 0x1dfc3f086a09933 0x1f862358b3c8d43 0x326e25286a70d1d 0xcea64ec4b309ed))) (q (q (w 0x2dac20b433b8c02 0x14f264fc63f087e 0xbf2650c40b0822 0x18145d14ca38622) (w 0x2d562358b54994b 0x16d24fac9f50d8d 0x1ecc2da4ca78f5a 0x215625a88549953)) (q (w 0x17c2655c4cd0975 0x1e643ed4cad8472 0x2fde2088bf6995f 0x32c630483750db5) (w 0x632659c49909cd 0x12642724cb5826e 0x32e634c8b9c996f 0x1fe265dca510701)))) (q (q (q (w 0x32f629a85250b02 0x236265fca591841 0x1acc36c402d805a 0x330e4ed86d49983) (w 0x1ab437b4cc58de6 0x33263af8330998f 0x1b6a665c1510ab1 0x135c35f4ccd86e2)) (q (w 0x17a668c6d7199f 0x4ac2a34cd388de 0x280e2e28a0299ab 0x335e01280a903d1) (w 0x3366482865f11ed 0x227a55ac5671569 0x149c27d4cdb826e 0x2fbe2ba8bee99bb))) (q (q (w 0x337e1d4857516e5 0x20ca670c3591215 0x242c53c851701c6 0x171431a4ce38b56) (w 0x339e1d186e899cb 0x23da66dc13919b5 0x1b415a4ce980f2 0x1c2a3a6c7330e9a)) (q (w 0xfa2675c12d025e 0x2372676c355074a 0x105a677c39f15fa 0x1182678c5970b26) (w 0x1b440744618ad2 0x34005889e99e7 0xa742f84cf59202 0x33d60038cf499ef))))) (q (q (q (q (w 0x21ec478819f11b9 0x1a3a67cc3db07a6 0x105c67dc4d7099a 0x23da67ec5c50f86) (w 0xf6c43d4cff80da 0x2344681c06d1a03 0x1214681880e9a0b 0x199c4688659120e)) (q (w 0x27bc5e889089a07 0x13fc28f860111f2 0x196448386631206 0x240421f8d03082e) (w 0x34261cf8c949a0f 0x2e4c47988f11212 0x341c48583cd07a6 0x159c2d787af14fa))) (q (q (w 0x2344331890309fe 0x2c4c48684cd0cce 0x105c26b8659120e 0x24044ed843f1a06) (w 0x23e42b38bd09a0f 0x24045c789f111fa 0x98c1744bd189fe 0xfa41c0822f00e6)) (q (w 0x1edc3ba871311ba 0x23c40d189f9073e 0xf6c1e988f310f6 0x23d42ac811f079a) (w 0x199c46888ff113a 0x242426684ff11fa 0x2434331890319fa 0x135c32c89071626)))) (q (q (q (w 0x276c21f8d03082e 0xf3447942e99202 0x1cb44f486cb06b2 0x1a641ed887b155e) (w 0x23e4419880f023e 0x2e3c24685591216 0x2434174852f1692 0x13fc67e8b131212)) (q (w 0x241c331890313b6 0x135c33388d10cb2 0x10fc6818417099a 0x123467942e99202) (w 0x33f632c8907155f 0x23ec67e8d0711f9 0x199c4688d0105d2 0x33f62e28cfa85d3))) (q (q (w 0x29b624c8a6d13cd 0xba666c82e911ed 0x18c2681c4cd096d 0xf3c4794d0788e6) (w 0x6dc686c87b1a17 0x29ec4fc4d0f8342 0x344630d86e494f7 0x44a59ac4d51669)) (q (w 0x2b42aa4d13862e 0x1be44864d158ab6 0x34661e086f69a2f 0x2d8a68dc3cf10f5) (w 0xe5c68b4d1d8a5e 0x1edc3ba83eb11ba 0x23cc47881b70b6a 0xa8c1628259101e)))))))) (q (q (q (q (q (q (q (w 0x19e44ed8469090a 0x199c46884ff0c82 0x240c3008d1d11fa 0x241432c89070cc6) (w 0x96648088f70cbe 0x23e447e8c8b1a01 0x96461c8a2b1066 0x106427f89011a3a)) (q (w 0x234432c890705d2 0x33e212cc8f70cce 0x6dc2da87b70eea 0xb1416388f3101e) (w 0xf4c6654c8b8546 0x9c01181130392 0x10a447d8003000a 0xd6441989f117a2))) (q (q (w 0x242434c86cb068a 0x241417484ff19fa 0x242c33189030cbe 0x133426c84d504b2) (w 0x2344480843f082e 0x27e44f988f70cce 0x135c589890d09fe 0x241c480841709aa)) (q (w 0x23dc32f89050cb2 0x5ec2d5843f0922 0x332e10b85ee97a3 0xf3443d8bd111e5) (w 0x23dc33388d107b6 0x33e61cf8cb897a3 0x322c4868bc91841 0x31b433c4c219202)))) (q (q (q (w 0x24044ed84691842 0x2f44208864105d2 0x241c33388d104b2 0x241433189030cb2) (w 0x13fc21f88f70cbe 0xf6c557887a84b3 0x96447e866711a2 0x96647b8659120e)) (q (w 0x2e3a174c90119e9 0xedc1744aaf8906 0x27c0bc4bd18776 0x9fc37c409f82ea) (w 0x171462c4c2184f6 0x111420b4c599792 0x171467e8c2918db 0x227c50b83929917))) (q (q (w 0xbcc3548690942f 0xda41b782e899eb 0x345e0d688509a03 0x347e10582a30541) (w 0x1b52690ca770ab1 0xb943404c5d98ba 0x19fc57283309a47 0x1b5436d8697068a)) (q (w 0x13cc66b84fa9a4b 0x7f415d8abc9a4f 0x34ae23484909a53 0xfb2696cafd07d5) (w 0x29c0f64a6394c6 0x156c26788e29a5f 0xc5417e4d318abe 0x34d634a868f1a67))))) (q (q (q (q (w 0x13f427b84390855 0x34e625786949a6f 0x12bc34783150d29 0x34ec17e86949a77) (w 0x2e245a84d3b895e 0x298e1a68a6296a3 0x17b42f9823d0445 0x34fe09c818c9a7b)) (q (w 0x34f257cc14915f1 0x2a441bf4d418842 0x18d4563862c9523 0x350e22285f0958f) (w 0x351627b8b7f16a1 0x16826a3c421082d 0x352637b86f508ee 0x1a0a6a5cad30d05))) (q (q (w 0x2b044d94d4d85ca 0x353e172832c9583 0x354620085cd15d9 0x354e222843b09f5) (w 0x206a145c28b06f9 0x1bbc6474d5580de 0x13dc2108b508ddf 0x12a46904b5189fa)) (q (w 0x18042f74d57882e 0x23be21f88ee9ab3 0xe3c31786470fe5 0x1b543f4830f0bae) (w 0x1fea6adc6d9048e 0x1bdc2ec854d1456 0xe3c1c2862f0c6a 0x3576352868f0d22)))) (q (q (q (w 0x1fa41038c6d0dad 0x356c6ae8c6d85fa 0x1a94348868f015e 0x18cc1c482fc9ab7) (w 0x1bcc37a846b0622 0xecc37a43898c8a 0xc3c2eb87f30c8e 0x1b6412386d50fd2)) (q (w 0x18cc67d8d5a8c67 0x1a4434780af0712 0x176450243898d4a 0x31b41c7862f0c6a) (w 0x33ec348868f015e 0x18bc23686348c67 0x18cc2398c3a98db 0x1bc03c88088c67))) (q (q (w 0x220c03588169877 0x139a61dcc3b1ab7 0x6844094d5d81aa 0x2cca6afc93310fe) (w 0x48c42f4b3388aa 0x21b26b0c9131106 0x358e49188910246 0x34f26b2c6430c5d)) (q (w 0x359e22e80030852 0x105c64d84a907a6 0x18d46368d650c22 0xc3c3f987e904aa) (w 0x1b542eb82470db2 0x1a4434780af0c66 0x326e61d802c8c23 0x18cc36a84410c21)))))) (q (q (q (q (q (w 0x24b403c887e8c23 0x2c00387868c67 0x1c4514787935e 0x228e006891d0016) (w 0x35a62a784cf0975 0x222c003800b0ed5 0x22926b5c88b001a 0x24d4003800b001a)) (q (w 0x1a4458d87a49adb 0x19e423986509adf 0x16de2db86ca8ca3 0x8ec187833706f1) (w 0x35ce1c684289ae3 0x17ba6bac5c50be5 0x133c25b4d778b8a 0x2cae59586bc9af3))) (q (q (w 0x18ba43bc8770de5 0x35f61298d7b8c8e 0x21ca35dcb2b0d75 0x2162595c5670ad2) (w 0x19e26bfc9190ad2 0x11d40bc4d818c7e 0x12cc69b4d838b2e 0x218c2ba89909b0b)) (q (w 0x2cb44b34b2b9656 0x16fc5b385a6965b 0x362635286f49b0f 0x186046847500c1) (w 0x169a5efc69717bd 0x2b2a6c5c40b081a 0x362c5b44acb9656 0x158427f85be9657)))) (q (q (q (w 0x2fc40794d8d8d96 0x122420b4d8f89ee 0x19cc2474d918906 0x35aa6c9c4730882) (w 0x29dc2d04d9584f2 0x136c61e847114b2 0x36661298d649b2f 0x21e26cdc1430ab5)) (q (w 0x367e1eb8d9d8cb6 0x12426d0cc3b10f1 0x8fc33c4da38822 0xc6c18786909b4b) (w 0x36a621b85ec9b4f 0xb4c6b54dab8c1e 0xcc08a4dad859a 0x2d8a6d8c1d51b5f))) (q (q (w 0x8e41fc4db3881a 0x2c6c20b4db58476 0x18fc5888b129b6f 0x1bd46cb86f89623) (w 0x36e630086789b2f 0x2efc24582bb1b41 0x17a41504da18c9a 0x19e413b8d651b77)) (q (w 0x34a46cb827b1b7b 0x29643798b630d62 0x193461d88791b42 0x2aaa6dfcaab1116) (w 0x1244695847118f2 0x27d26dfcda11b7e 0x112c5664dc18a12 0x1eb45268aab0a92))))) (q (q (q (q (w 0x6bc2b4812b0b66 0x371602681509b87 0x20b451085551a42 0x27d42848517110a) (w 0x225444586790bea 0x161c37984d10d2e 0x6bc6e188870c9e 0x12342428889082e)) (q (w 0x21f4428887f1b7e 0xecc1e1827b077a 0x19344458da11b2e 0x1acc1d786f49b43) (w 0x370e32e888e9b7f 0x19cc6614dc7911a 0x1acc6388dbf1116 0x1b6c3758da498e3))) (q (q (w 0x222c4ed860d048e 0x36fe65487729987 0x21fc41681b507d2 0xd141b88375072e) (w 0x13fc30686d70dee 0x82c2f7888c9b93 0x29bc19884e90bca 0x32c0da8ca70eae)) (q (w 0x30e4442882d069a 0x18fc32585c31456 0x329e43d84ff1116 0x36fc1f582a30cf1) (w 0xe5c1da8851035e 0xf4427f8ca70df2 0x330c6e486a50c1a 0x329c1e4887e994f)))) (q (q (q (w 0x329c68e8888994f 0x17bc5544ca79116 0x1a94661c23b0b86 0x329c5ab82470db6) (w 0x31c66388d6b0c1a 0x18345ab8cc30db5 0x1b52653c2470d4a 0x296437b4cc38d66)) (q (w 0x372e52283e89b93 0x158461e8851073a 0x372444481b50dee 0xdac1b6887f105a) (w 0x1acc4458345062e 0x18fc37a4dc98c16 0x330c6e486d89b9b 0x21f46538d6b0d66))) (q (q (w 0x2c4c6e14c7198e2 0x276c300888d0d9e 0x276a653cc711116 0x16d2661cc711116) (w 0x2d8c44481b714b6 0x222c6cb8b6b072e 0x202443f843f09fe 0xa8c6d682d10cee)) (q (w 0x1dd462b83e88cef 0x315e0da85b50f6e 0x315c43f83710dad 0x222435886f7072e) (w 0x30e429a8417105a 0x222c33b86790c96 0x31c46b5843f09fe 0x1bca33bccc3194e))))))) (q (q (q (q (q (q (w 0xc5c36b4c578d66 0x330c33b86b30dee 0x188c2a44677994e 0x329e227854898e3) (w 0x1e52661c48b082d 0x142154dad94fa 0x340a6e1c4bb18b6 0x2bc19a86d91456)) (q (w 0x189423686110d22 0x17145ff861088db 0x340e6cf889097ff 0x27ba6cfc567110d) (w 0x2b1a6e4c4450872 0x86410b82fd0012 0x1aa45ee8d6b1b9f 0x37462e2868f0d2a))) (q (q (w 0x17ba6e9cbfb1ad5 0x196c4484dd58c12 0x18146e785ee9baf 0x316413c8bdd1ad6) (w 0x373e2e28bc90c6a 0xa14141817710a1 0x225c31b8653176e 0x17bc3028a869bb3)) (q (w 0x17146b5825f042e 0x104460f4ddb809e 0x2d4425e845d0df2 0x94c523843b0852) (w 0x29c6ed81fd04ee 0x2bc17a82f90156 0x18a42e2888b000a 0xf5c12f4ddb809e)))) (q (q (q (w 0x11a422e4ddd83fa 0x21e26f0c04f1bbf 0x35ac1298de38cce 0x1a3c35782fd1bba) (w 0x378422a84170952 0x222c6ed876b084a 0xe3c02788830b8a 0x10a400284b69bb7)) (q (w 0x109c259876a9bbb 0x105c22a8ddc9bc3 0x30d425a876a9bcb 0x37846f2840b084a) (w 0x13c6ed86951636 0x376e2e2888b0c52 0x379e25a845b0ed5 0x2d442144b3b9676))) (q (q (w 0x37a600280ab014e 0x30340fe8d650c29 0x37a43b5842708a2 0x12a434786af0d56) (w 0x105c58d862f08b6 0x222c6ed8c6d086e 0xbdc5234de98b8a 0x18546ec887d07a6)) (q (w 0x2b143178d6b1aca 0x222c63684171636 0x85c6f14deb8b8a 0x7f432986050bde) (w 0x1a3c35784df1bd6 0x13421484a508f6 0x37a4443845d0006 0x18bc6368437082e))))) (q (q (q (q (w 0x1714445844b1bb6 0x1abc6e74ddb9106 0x2c6c252847b0d1e 0x2f3c6e7c5c50822) (w 0x2f2444580030852 0x321460f4bcf9bb6 0x222c2138de11b9e 0x32166ed8bc90b8a)) (q (w 0x105c6ee8645183d 0x19cc62c4dcf8b8a 0x2a1a6eec4111792 0x373c6ee8de98c7e) (w 0x222c5e78c85181a 0x2f3e6ed8bc90b8a 0x1a3c35786ab08a1 0x2a1a228c4110952))) (q (q (w 0x10a422884170f86 0x18d45e482791116 0x11465e785c51bb6 0x1144598804b1909) (w 0x17146ed8635179e 0x220c12d8de288a3 0x2f3e2e28ddb0c6a 0x307c05586eb0ab9)) (q (w 0x321625a868f0d2a 0x20b46e7c5111185 0x125466b80a30232 0x21ec56382fb0d2a) (w 0x35ac11d8219042e 0x18d45e482790d5a 0x2b1a6eec6970b8a 0x230c43d821d07a2)))) (q (q (q (w 0x28c08c882d0a22 0x307c3d2849519ae 0x32143fd86971bba 0xe344428bcf0ed6) (w 0x10e42108425087a 0x376c5e48451081a 0x11462e2888b112a 0x2f2431a82791ba5)) (q (w 0x102c21c84251676 0x114435486a70b8a 0x2f243048d949187 0x105c6f28c0d18da) (w 0x17144458de11186 0x230e22886a90d4e 0x18242f780291ba1 0x17145e482791ad6))) (q (q (w 0xbe43b54bcf88a2 0x32162f78a470052 0x105c6368469179d 0x114435486a71116) (w 0x36645434bcf8b8a 0x374c2e281fd190a 0x1a545e784390c0e 0x11442e286a91186)) (q (w 0x1a4417886109187 0x3792642c5c5179f 0xf5c36c8ac719fa 0x1a4405782fd066a) (w 0x184219ac5c50d1e 0x1094642833505ee 0x1a446f080af0ed6 0x171444588c30d1e)))))) (q (q (w 0x288c54a433588a2 0xbc46008d6b0c8e 0x171435283890d22 0x222c236868e9187) (w 0x95c317863508b6 0x11b62e28451066a 0x181c1c683370db5 0x11b435384170872)) (w 0x30046b5825718da 0x114419a888b05e2 0x3378b8a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(22,1425454),(48,53199082463666751790989448),(50,8966104026352293486731),(52,37783211944482009621430304),(78,916177787583101432530488442964),(79,8117414157133615882380),(107,6494033124652764766344),(154,1139544862318100653),(169,981886983952629915),(170,7822338331537795268742),(179,70124486732194071539032209),(191,1058470172011749515),(224,1121523315976626377),(226,75264192600716640590938286),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(260,194620672491619),(265,10847144912193109426215),(266,10847144907794660253702),(273,819750800968704134),(274,1035927981531652230),(282,819750800968704151),(283,127243279689435022388150280),(290,931039717331005828323848421448),(291,136905573990569),(296,10994736874783114616842),(300,14564114486),(303,837765199746654346),(325,94902890714777104454901799),(339,1080959577744744497),(340,16644964472),(372,819754099772031030),(373,11289668611578937106450),(374,11289920813158069854226),(375,11289920815357093109778),(382,837769598330101906),(383,1089973376620331187),(384,1089973376486105234),(385,1089973376620322962),(410,73450914551744291786539038),(411,601709892007889252061975658526),(412,837771247530205330),(413,75264598474127207284015278),(434,1121523865061089449),(452,9335174031210683580598),(453,9335115471767922434203),(454,127008761258150),(457,1094498968963268755),(497,29319845722928921511723030),(510,1040450275608510665),(513,972895730301067417),(515,1589806406616678432),(516,14794739153262386675778),(527,12027736546106405347334),(538,623996742166823858300951838766),(550,1558361475721682970),(552,74962366992199751054901278),(553,12175328513094859710474),(559,73148646153823890047664332),(560,29319808829428677921341469),(573,1139544311555875029),(589,1135043461982617789),(591,12470404365078758055954),(592,12470512453668838203410),(604,76473745663678469782593736),(606,8966180598543021744346),(636,1040450275608436886),(641,122408203798455938494070850),(666,1121521666642092236),(701,1040450275608019079),(721,1135030266232520860),(722,1094495120471548054),(731,36574286124867380446691360),(737,16242262243),(739,15705358563),(740,16242229475),(741,136355885326525),(764,20106703344301110340738612848971055138),(765,11806479192865622130720),(766,13282196226605860044872),(767,13282160193960348811304),(776,9187577560622870315190),(777,1117020816129196200),(778,1117024664621220008),(793,105563719991343),(796,120960977616923),(798,13429734148749316948012),(807,76473745632148873740386504),(808,9298244509318241452204),(809,1135039063399170220),(820,14905473672996545216558),(827,9335174030106943537182),(848,2434178864865468816033824912195636),(849,13724936103172250435636),(860,1135043461982863572),(861,9150688575525389566132),(862,1117027414004367540),(863,1135041812513849524),(864,1135043461982617780),(887,1103514964445528253),(895,14351864145614343323654),(896,13651153631026661179442),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,14942159955973048975366),(901,15089733908562725388294),(902,15089887040847405711394),(903,3449143),(904,3514655),(905,3547451),(906,1540340479806816278),(912,3514649),(913,3547417),(914,3416349),(915,3514653),(916,3383583),(919,1121530462063755417),(920,3547423),(921,14499591230488700059682),(922,14647165183078376472610),(923,14794739135668052885538),(924,14499591248083033849922),(925,3187043),(926,990912324880752787),(927,3186983),(928,3252519),(930,14647165200672710262850),(933,3350827),(934,18611220377559431438428876180721778719),(936,3186995),(938,11326598117525976858630),(939,3383607),(941,157786428899360),(943,3547447),(944,118761684885527),(945,3416379),(948,13872496542762679066649),(949,711649014735487006),(954,3547457),(955,3285347),(956,2028448957264014187361744988487686),(957,118761685926089),(958,3318105),(959,14942313105852063088706),(960,1035908187906162790),(961,15052993570294320398402),(963,8929034874177625145458),(965,3187027),(967,1080944184179867760),(969,8966203116541158547657),(971,3449175),(972,3514711),(974,702641815480746012),(975,2842945),(976,2842911),(978,1135043461982617785),(981,1116972981198831736),(985,3514721),(986,1053922586415644778),(988,8929287106547042967691),(989,72844901912760708811284618),(993,1085496717980950733),(995,3579082699059637731350),(996,14430126281),(999,133604085973038),(1000,69822329082286605218234503),(1001,1292566082363998234),(1002,1860050425496748082),(1003,3416435),(1004,3449203),(1008,1026942225639629000),(1010,11585118278274758623261),(1012,837771247731761298),(1013,7708108006276379231926934898696224),(1014,626471110829865676385589756092),(1017,8412526043962317013138),(1018,11806208973589243494429),(1020,8929215044004330766538),(1021,9003105606939157643476),(1025,134704738697353),(1029,12765709898993713274909),(1030,5050916748228279694518374927654944),(1047,684627416971264024),(1065,8929282601297611768013),(1066,1094495670428213395),(1083,139104597278893),(1100,10551785325735635533849),(1101,1117027414004408500),(1103,819735405792378934),(1105,8412553066109837049914),(1106,864771402066083904),(1108,80273610948686),(1110,963869287847886934),(1112,981864992377716826),(1114,1008886590141939808),(1115,36574286156372784414244886),(1117,269902967976462551764787347462),(1119,11585118263981107462170),(1121,76473745663677920227606558),(1123,11584825526706189361181),(1125,11584848044704326213661),(1127,1135006073687965820),(1129,130306826453197),(1134,11806479192865622065184),(1135,76473745663674071132086487),(1136,1035946675981058131),(1137,125359158362312),(1138,626472924476876542457211945160),(1139,9187573052624927908041),(1140,1711489362825150524),(1142,8892357587952868188320),(1143,8892398125847609549012),(1259,1094495120471548102),(1260,1884273),(1261,15302631641),(1262,16108011694),(1263,2629919),(1264,1445673074652561430),(1265,11437373169657520209951),(1266,9150666047626010296409),(1267,10551947470165694996502),(1268,3449209),(1269,1697892797673570336),(1270,968361891486449817),(1271,1094503917638443206),(1272,1026940026482163865),(1273,3088737),(1274,4464634540575601393696),(1275,4464634536726706454560),(1276,1585320401054474271),(1277,2892063),(1278,3088695),(1279,3383611),(1280,9335169527061367455961),(1281,614091710584585833374241325254),(1282,125358889926859),(1283,8855419025868775497821),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1286,8855139778499468304443),(1287,8670739917045080899614),(1288,1040450275608043655),(1289,16108011627),(1290,1008885485730537503),(1291,601707171482019217629267410998),(1292,11437526296992653131814),(1293,11806479192865622130736),(1294,86441553801710807428620317),(1295,14430052502),(1296,118211795427475),(1297,139104596893867),(1298,2629947),(1299,309514328670813196232205615135),(1300,8154325639884241059904),(1301,1121521666105204940),(1302,8412728728488691105946),(1303,12876277769596593307714),(1304,2028478672963555933725056765018140),(1305,1044962122311065775),(1306,1121523864993988761),(1307,1139547611231568050),(1308,4612172460519632371744),(1309,1121530463808848073),(1310,12952387614),(1311,5940563246797531381790),(1312,3121523),(1313,2892097),(1314,176478126571552),(1315,8560329705972183711912),(1316,5050916748228279694518374927663136),(1317,309521584070549411513952895005),(1318,3383643),(1319,190771777732640),(1320,2842939),(1321,2580767),(1322,3121499),(1323,1134987379708313724),(1324,1139536065151606984),(1325,1589806406616612896),(1326,1139536612692541596),(1327,4612208486017445355549),(1328,2629943),(1329,19647073926779507122053142),(1330,1414228693312036890),(1331,12654984380961251581974),(1332,1292563883072208918),(1333,16980418780),(1334,284753715345052498618726211606),(1335,3383639),(1336,3088727),(1337,1292563883072307222),(1338,9150548936445525671993),(1339,1139536064883155144),(1340,9150593984536427307062),(1341,1544788004408139807),(1342,3416445),(1343,75263602133733207933354120),(1344,9150593972441799458873),(1345,14315123807345938333762),(1346,16980418748),(1347,16107421726),(1348,12885827648),(1349,16107700288),(1350,1139547611231617208),(1351,1035946675981140168),(1352,18136064262251954405949466),(1353,1139547611231699122),(1354,1094504467595583658),(1355,1139543212178546909),(1356,3416411),(1357,2842967),(1358,1139547611231748312),(1359,9187528005075795230806),(1360,1085494517078286505),(1361,1121524411997478958),(1362,121508719665298),(1363,131957100101662),(1364,15436333086),(1365,15704768542),(1366,1134992872366907451),(1367,1026944424662474897),(1368,12885426223),(1369,12886327360),(1370,309514329630174497402702397472),(1371,15436791894),(1372,16309330130),(1373,1080987620124303517),(1374,74962293209726508034556072),(1375,8486340030308973068315),(1376,15369437304),(1377,16108044462),(1378,133605831188693),(1379,8670987639222433071242),(1380,128657894260832),(1381,1135030266030686301),(1382,129206173802669),(1383,138554573168812),(1384,11806208971939372072977),(1385,3039547),(1386,3383667),(1387,1445719259778662450),(1388,1139544862318362829),(1389,1116998273120780461),(1390,7084382987553988771984),(1391,1715907196183052320),(1392,37783211921949166198521888),(1393,2332704912893443004169322554933270),(1394,3039543),(1395,3121463),(1396,1445688469694595098),(1397,1878069771875745852),(1398,2028404384168011861222355525255174),(1399,1693481561117065272),(1400,3121467),(1401,9298275992726473170974),(1402,977373487780929670),(1403,9150639008432972570679),(1404,8265127720761850642528),(1405,1116976274834137143),(1406,1445688469694529562),(1407,19647258443769736394440730),(1408,623996742166823858302160109778),(1409,6863008486290155315225),(1410,777500098112323837167787278395),(1411,129207784136843),(1412,8892393616199057277072),(1413,11806461178466844147744),(1414,1139543212648317098),(1415,111834973429807369564209202),(1416,1139543212648267957),(1417,1139544862318485724),(1418,7084261359569871495198),(1419,13651108582383788974135),(1420,9335079442422691348680),(1421,133605831123122),(1422,1445686270402904086),(1423,2271877479334687806636249575604240),(1424,1008893187614048303),(1425,139102986403957),(1426,139104060407989),(1427,11585073225236054728730),(1428,7121204408759574691976),(1429,9298172442926029996188),(1430,1135040155125456974),(1431,9150449786876590481433),(1432,1094495120404332698),(1433,1058469622188712090),(1434,8412728729038447386824),(1435,1058469622188753101),(1436,7084252354570109820987),(1437,40380067268126095450029945103601156126),(1438,1026942225639637192),(1439,8412710711340798935190),(1440,70125667395848190443806784),(1441,105557411618833),(1442,1103507267595632840),(1443,68915893012521213693763723),(1444,1026944424662982860),(1445,7084401006900703273116),(1446,8080646800015419990166),(1447,8412688193342796292246),(1448,69823878784448976383066262),(1449,1026940026280837319),(1450,1026942225236975816),(1451,9335174030111171870889),(1452,1026944424931451080),(1453,13872496542762007986201),(1454,1013430876934234263),(1455,58337054090517623562469515),(1456,8302007728900605739158),(1457,132506453811412),(1458,9298280542513307254996),(1459,123709555318944),(1460,123709823721632),(1461,139104060383445),(1462,990912329109119178),(1463,921139219441970303187357958226),(1464,119311374540934),(1465,29319845722916825407553568),(1466,8412683683694915035271),(1467,1044962121573015718),(1468,1094498968963555482),(1469,1013430326775750810),(1470,1139544861244612796),(1471,118211594494102),(1472,819750799357165599),(1473,1139544311555612853),(1474,1292586425544015904),(1475,29319845722898681519357974),(1476,120410617782426),(1477,10551929440923711389721),(1478,1094498968359362743),(1479,1026944424662892697),(1480,15503794342),(1481,1099011915513651410),(1482,1292566082363932698),(1483,1121520016703504534),(1484,1053963273782313164),(1485,11806479192865420607517),(1486,36574286084320138514333728),(1487,9335174032309725266120),(1488,61357597517900201402712124),(1489,1085497268139204777),(1490,3579064714900315308054),(1491,810743601982406702),(1492,3579064684661128249366),(1493,10551803340134145040406),(1494,68916704768357243251392650),(1495,5756068777307792465944),(1496,12765709902292852490266),(1497,29319845736440270149648410),(1498,900821639964467334),(1499,4612172457219889520669),(1500,1139539913509396685),(1501,3579082731498653351962),(1502,1441240395807162424),(1503,132506990485680),(1504,16926990841650492131721238),(1505,9187573055923462799573),(1506,1085494518957400233),(1507,10551929453568162258970),(1508,1094504467595583690),(1509,626471110239484295984830455961),(1510,55616491349509745386070151),(1511,9187577560622870315189),(1512,7121294492848293650486),(1513,1139544861915447469),(1514,226505905635360),(1515,1121530463809020120),(1516,1040450275608092807),(1517,136905573990601),(1518,8966176068551625236614),(1519,133602609111123),(1520,2271899778577775247328590166507564),(1521,2271889873848535090615370251567138),(1522,134156726722611),(1523,9335169527061367455956),(1524,37782916774041237999468570),(1525,1089990971088363721),(1526,1292583676697788442),(1527,37782510927659966457446429),(1528,118761685926023),(1529,1558296054712623130),(1530,1666447868389384242),(1531,9335169527061703000269),(1532,1950088878576943126),(1533,1121523315976634537),(1534,8412701696994047139994),(1535,9187577560622870356153),(1536,1121523315976364201),(1537,1121529913046130869),(1538,235851754471456),(1539,1121530463808970968),(1540,972895731106177177),(1541,8560329705974331408583),(1542,1044962122311319752),(1543,125358554308808),(1544,1062978719844114637),(1545,1139547611231781084),(1546,1418702608608264221),(1547,1121523315238314134),(1548,1711502556964552764),(1549,12765561280205473407007),(1550,1058466873409683661),(1551,76171477315282266889027794),(1552,139102986313901),(1553,9187514500331140169928),(1554,71032730754029767500349595),(1555,9187514494833447813320),(1556,1044962122311344342),(1557,1121530461929537689),(1558,3514715),(1559,986403780672577675),(1560,1026942225773822109),(1561,1139544861982810325),(1562,1062978719844090060),(1563,1139544312227045589),(1564,1121521666105114777),(1565,10604380207),(1566,1139536064882999453),(1567,9298240006267967611082),(1568,132506990280809),(1569,1094503917638443209),(1570,2150183021712667094620374800023562),(1571,708168201471382084932696539167),(1572,1040449725516660871),(1573,9187573055923462873301),(1574,129758144512218),(1575,7084346957107501006992),(1576,1292568831210225696),(1577,284744042757759830836367278102),(1578,1139544860908806301),(1579,1139547610761887925),(1580,76171292834334579537576138),(1581,8929206035155875692742),(1582,76171514204269013838307544),(1583,7626953570371634206016490371997718),(1584,623997044361412295409798979800),(1585,9335137998015014060236),(1586,1058466873409224843),(1587,76473561187229983676522696),(1588,9335115476166841434269),(1589,76171514204273961842016477),(1590,129207784546474),(1591,76171514204273961640591561),(1592,12765628834750780497946),(1593,1666456664415027250),(1594,1058466873409249419),(1595,69521647338553068435898568),(1596,1139539913106604205),(1597,8929264583050610270409),(1598,1121523865061171353),(1599,14610325769466728251436),(1600,1085494518957547718),(1601,1085494518957662409),(1603,76473229087281614337671356),(1604,931027628072796158036596424736),(1605,73450914551760238665187532),(1606,9298280542513038819529),(1607,1135041812513849533),(1608,1139540462862180509),(1609,1139539913106366621),(1610,14020088512500852293692),(1611,8265136760399987286172),(1612,123616834470152191827386402),(1613,11678236816),(1614,1094493471136465043),(1615,9335137998015148269772),(1616,1117015867454570701),(1617,851282596369686674),(1618,1085497268072095913),(1619,12765628834750780792858),(1620,235851754438688),(1621,1089990971155439762),(1622,1044962120431968425),(1623,3039575),(1624,1121523315305160857),(1625,12618090910408166268950),(1626,720663362091008147),(1627,12618090910408166268998),(1628,309521584070535900715876286496),(1629,1562782060006162458),(1630,616567287988934789903635087562),(1631,626472622208501129055070486728),(1632,1139547609419415733),(1633,1085492868750606481),(1634,9335174031760506552548),(1635,1139544311153000629),(1636,1950089428668301334),(1637,1044962122311000233),(1638,1121523865061171369),(1639,1135041812513890484),(1640,76171514204269013099806900),(1641,914325292021031050),(1642,12765561280206010277917),(1643,116009685147786),(1644,15704965174),(1645,6715331001493094449206),(1646,1013428126947156118),(1647,37782510927659965920575517),(1648,9150404751430072582169),(1649,74960116147105199498666038),(1650,1094503917571096746),(1651,14020088505352482938909),(1652,100059182391327),(1653,123615100291544634567647238),(1654,11806479223652350337056),(1655,37781330205425513064038426),(1656,1026944424931295389),(1657,819734302320672799),(1658,1121529913046163637),(1659,1044962120431968431),(1660,309521584070535900715809177632),(1661,133605831155925),(1662,1094503917571219669),(1663,100059182260241),(1664,7121276478450052571190),(1665,131953677549598),(1666,819698566514982929),(1667,129206375235754),(1668,114852565094406981989965883),(1669,100066228961334),(1670,100059853537310),(1671,819708462119526417),(1672,14020088509751536091179),(1673,57128423418805974448898184),(1674,120960977551507),(1675,5829873742162616893457),(1676,1139544860908757149),(1677,106115086336030),(1678,1121528813669064921),(1679,96218676338727),(1680,9335079442422691332250),(1681,13651113095330338922551),(1682,5050894460773731803735194545209366),(1683,972895730300936330),(1684,74962293209726508034547885),(1685,123158927048848),(1686,19647258443765338347929626),(1687,98416425255046),(1688,1026941125121343642),(1689,1103484175502434450),(1690,8966135548799832473746),(1691,1035946125889290374),(1692,1094498968963571890),(1693,73450582456316567458594962),(1694,8523413684433464967302),(1695,720663362091008139),(1696,69823804979450584575099014),(1697,1040450824424702118),(1698,8412701704141543784598),(1699,8523422700980582056135),(1700,76473561110659443088392348),(1701,1418697662014308402),(1702,13651113095329265180727),(1703,11437499272096421175334),(1704,245127845437653925773738852358),(1705,128107534688406),(1706,1008885487811289135),(1707,76473524235186243397812378),(1708,1121528813870399654),(1709,86871082909743),(1710,12617969311018801094687),(1711,8265006123021417054241),(1712,837756402579128347),(1713,8855274911783164182555),(1714,1085496717980573866),(1715,4685796233235646154122844997861550),(1716,1089992620019769490),(1717,810742502202261534),(1718,864790096045736000),(1719,9298276039463032791218),(1720,1116998273120755879),(1721,8523413693230698774662),(1722,1094503917571063974),(1723,1094503917638443174),(1724,995415378779332754),(1725,1139539913509019818),(1726,1139539913509036205),(1727,8264979100320718872634),(1728,1139543212648366256),(1729,8301958174457740894356),(1730,8966153565944704819334),(1731,76170628652458287555674268),(1732,1139547611231781052),(1733,1135028616763613340),(1734,113647328799250780338757688),(1735,65289927304997658451706002),(1736,125359426797713),(1737,15906709728),(1739,1139540463399272636),(1740,1085496717980590253),(1741,990912328102027403),(1742,95668115742750),(1743,8043492053604476100638),(1744,1139543208487010334),(1745,123159598137488),(1746,1085497268139139241),(1747,133605830893749),(1748,127558852821193),(1749,1085494518957547689),(1750,3121495),(1751,65289410570967669760229521),(1752,65289410719586457463455889),(1753,132506453811401),(1754,869298093518282912),(1755,8966144564796388343986),(1756,1121528814205984944),(1757,8597223194668955984042),(1758,596758434229920705695758803117),(1759,176478126538784),(1760,4464634540575601385504),(1761,599232500292505206097327055048),(1762,7490215850328657715346),(1763,128658296782878),(1764,1094503917571219657),(1765,3579082717203525992480),(1766,1139544862318485692),(1767,4464634531228745654297),(1770,1121523315976249510),(1771,131951998918686),(1772,2810220605469944627126655724819068094706573342),(1775,14631395466),(1779,601709891565221448482181660702),(1780,1139541013624504350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e430383d30389 0xbf45ee8c6d082e 0x171444586a70d52 0x114419a80090006) (w 0x171419b8611066e 0x9e456741c588a2 0x105c2108b3a866f 0xc445863518da)) (q (w 0x71458d8695066a 0xcdc5e4446d8b8a 0x230c19a846d009e 0x10fc5fd433788a2) (w 0x35ac19b8641082e 0x11b402782571792 0x7143488b1b0d52 0x17144458451066a))) (q (q (w 0x19043018416838b 0x18542058c58866b 0x1aa419bc6ad066a 0x35ac17886911636) (w 0x96c12b8bc91a7a 0x8f44458003009e 0x7144f785c50be6 0x2bc10f876a88a3)) (q (w 0x33d4347869104be 0x87c12f446d8d52 0x1a4405782f30ed6 0x1abc19b48c38d1e) (w 0x18a46b5846d1186 0x17cc11e888b04f2 0x11440e289ef0b8a 0x8741e8825e866f)))) (q (q (q (w 0x2f7633388829677 0x28fc0b94c8590f2 0x4ac2b0856710a2 0x21fa51fc54b0a8a) (w 0xd3c08b888903b2 0x1b1c36484ff0a12 0x20b451f87a313d2 0x2b444388851b9e)) (q (w 0x283c3b58de70966 0x21ec6428289043e 0x225c24a8cd71676 0xc6c19086ad183e) (w 0x225434b86af063e 0x222c101846d1186 0x27bc2fa85c50be6 0x2f242258451038a))) (q (q (w 0x340c69e446d866e 0x12dc36080050c02 0x11b46b5825309a2 0x7142f989ef047a) (w 0x1f443b548c38b8a 0x230a507c0af0fa3 0x1b3c20b84551a4e 0x1a4458d86c10c0e)) (q (w 0x2f24228888b141e 0x35ac36f8255066e 0x17142f9823d08da 0x34f219bc1c513de) (w 0x17cc3e8800505f2 0x230e2b086f88fa3 0xcdc44b8da11bad 0x95443c87d10d2a))))) (q (q (q (q (w 0x11442368d6b04a6 0x27bc2e285f3047a 0x37a43174337838a 0xbf2228c5c5066e) (w 0x11b6101821d07a6 0x103436086911b3a 0x27bc2f9823d0c2a 0x194c1018891038a)) (q (w 0xcdc317845118da 0x1a9c30848798b8a 0x7144f78607082e 0x222c2e2833718da) (w 0x1f440268dd8941f 0x221c50782f710fa 0x1a3c23684a909a6 0x105c3538ac51636))) (q (q (w 0x194c10188790c0e 0x7142f989ef1116 0x18d42258c6d0c5e 0xbde22885c5066e) (w 0x1dac024804d02ed 0x2edc4288d67043e 0x21f425284a9110e 0xbcc18883130d1e)) (q (w 0x2b1458d86af05e2 0x180c6b283351ad6 0x222c228889705ee 0x7144f785f3047a) (w 0x18dc31a844b18da 0xbde2e283370c5e 0xcd46b582f51635 0x17cc11e888b1aca)))) (q (q (q (w 0xcdc31781c513de 0x280a228c2f70b8a 0x105a236c40d0d4e 0x191c2368c1f0c0e) (w 0x2bc17a868f1ad6 0x27bc2f9823d1116 0xcdc636862f038a 0xbde22882f70b8a)) (q (w 0x11b66b586470d81 0x11b410186ad0ca5 0x1a4458d84170c0e 0x18bc636845105ee) (w 0x27bc2f9823d066e 0x71644585c5038a 0x1bf217bc34309f5 0x20d219bcc3d0786))) (q (q (w 0x18521a1c9270a22 0x144442044518882 0x142c4cf446d8a12 0x20f2236c46d109a) (w 0x20b23e8c96f0a2e 0x2bc18048798a2e 0x124a180c3150d16 0x25f2507c40d0822)) (q (w 0x255a236c46d0fa2 0x1b923e8c83b0a16 0x115c2ab4a3f9482 0x10ec5474b3b8b02) (w 0xedc6b54bb789e6 0x11e402f4cf58776 0x5e437c80471acf 0xb2c6b54d9582e6)))))) (q (q (q (q (q (w 0x123461d4d9d85a2 0x29c19f8d329ba3 0x33ec25284f70d1e 0x7144494d339636) (w 0x1b5c26b88ee9ba7 0x1a12477c6db0ca2 0x376624c8cb3195e 0x1e2244cc1911131)) (q (w 0x6dc44447898e96 0x1be250aca151012 0xb545c04ddb8c8a 0x378632d89069bbb) (w 0x23441e7887b1bba 0xb3c1744ddd879a 0x16145164de38592 0x341e2348d069bcb))) (q (q (w 0x21ea6f3c5bf171e 0x2e061e683cf1702 0x4726f4c021006d 0x33fc4074deb8176) (w 0x1ade35b841699ff 0x14bc36c84db0b7d 0x1bdc2398b449bdb 0x2d1621f89db1b2e)) (q (w 0x45418b818b02dd 0x2cd26f7c0bb1bd6 0x37c44f4b358a46 0x136c3774df181b6) (w 0x35a60568d688ddf 0x3772669c04919a5 0x199c5514ddd8796 0xd7e1af8d009547)))) (q (q (q (w 0x37c250aca151abd 0x1aac61940e181c2 0x1fce00687f29867 0x2f2a3dcc5d50f71) (w 0x10fc5f54bcb8a42 0x31be2078c6e97d7 0xcd2680c1e71aa1 0x2ae460f43358bb2)) (q (w 0x1a862e986a0983f 0xcda66fc1af19bd 0x6e46f74337840a 0x17e62e785f88373) (w 0x2f2a65ec52f1979 0x8146944bcb8b36 0x1c1438c807a9a53 0x26840cb88728e33))) (q (q (w 0x228e48e88a29aa3 0x357e58d86c10d21 0x37be001800502a1 0x15626f8c3a915c1) (w 0x17146054df38ac2 0x176461a4c0b93de 0x37de2ea84131beb 0x37e62eb85d90cf1)) (q (w 0x18526fdc1a910b5 0x32526fec5ef071a 0x13c12f4dff94aa 0x97a700c62f0c5a) (w 0x2a545e4804f04ea 0x381618f86d69c07 0x194a703c3a31929 0x1bda704c62f18da))))) (q (q (q (q (w 0x343d54e0b878a 0x38364d980070016 0x25fa6b9cd730be5 0x13da707c97b0d32) (w 0x2940794e1189a2 0x202c52a86e69c27 0x3856313867894ab 0x385e32686bb0269)) (q (w 0x13ca70cc5971691 0x1a644db4e1b8a9a 0x1e1a4dbc9b3135e 0x343d58a570d32) (w 0x1eae4db80070016 0x1c005800d03dd 0x340f449b78baa 0x387e26886be9c3b))) (q (q (w 0x38864e786991395 0x388e438856d131d 0x389626984d10645 0x1a3a713c6991215) (w 0x12bc5f84e29895e 0x30be22d8c2e9c57 0x17c2716c6bb0de9 0x135436c4e2f884e)) (q (w 0x39c4164e318d62 0x38d63eb86809c67 0x35ca6f9c4951be5 0x290464a4e378432) (w 0x151c5ef86e69483 0x38e632b888c97bf 0x224c71dc1c5111d 0x333e66786da9c7b)))) (q (q (q (w 0xb941974e3f8dae 0x28fe51f86809c83 0x12e025804f1661 0x47c24a8d4b0705) (w 0x1ed26a5c55b0aaa 0x26a4006800b000e 0x3400381ea9c87 0x2c00388a89c8b)) (q (w 0x19e2723c95f001a 0x1b6a724c6d70dda 0x392e3618ac1168a 0x1ac420b864b1b2d) (w 0x192c71884169c9b 0x182c72686f50dee 0x38c63618ac11c96 0x392e33286611371))) (q (q (w 0x291a726c12310c5 0xf345d34e4f8c02 0x2c347218661174f 0x2c00389b703d6) (w 0xef43618ac1001a 0x1b5a560ce310772 0x4cc7264e518d4a 0xb443068e489c9b)) (q (w 0x16fa560ce311582 0x19345d34e3194b2 0x1984560837106d6 0xdac31f864d1c86) (w 0x1e02724cac106e2 0x19944d24e538cca 0xdac72980071cab 0x2a729cac106e2))))))) (q (q (q (q (q (q (w 0xdac1b88e531caa 0xfdc33c4e539582 0x3924729800d0bae 0x1bd4560836b06e2) (w 0x3924729800d0bb6 0x393c560837106d6 0xdc44db83610512 0xdac5d38ac106d6)) (q (w 0x4d21b0cac106e2 0xb2c56086790da2 0xd867248361077a 0xdae412806f12cd) (w 0xfde06a80c71079 0x2c00680071169 0x5cc023805e8da3 0x4cc4284ac182f2))) (q (q (w 0x32447c4ba78256 0x206a724c3f71066 0x3a729c199033a 0x26543684e558016) (w 0x3400387808da3 0x1e1a3c0c9a50016 0x12bc6a24787801a 0x10ec22289d69caf)) (q (w 0x10dc21f89d68877 0x275c2f38bb6888b 0x10ec20b87e1158a 0x12bc2ac8b891662) (w 0x1f8606a83308877 0x13da598c1231131 0x9546bd4e599a5e 0x35566aa895a9af7)))) (q (q (q (w 0x396e1a6819b07d1 0xdf41bf804304a1 0x5bc02e859e9cbb 0x12646a64e5f82e6) (w 0x1cd41a382129a9b 0x18f433783e70456 0x1d1c3a587410f9a 0x10c134846704a2)) (q (w 0xdfc1be86e70526 0x17443ba87130fee 0x1a0451f87dd15aa 0x1b52109c1e1073e) (w 0x258a3a0c5db0bae 0xb623a5c6670cc2 0x2417e42d9847e 0xea42b68a548f9b))) (q (q (w 0xdb41ba8e4694ab 0x398e65d85489cc3 0x399647c8e4918a5 0x399e4bb865512f1) (w 0x18f2734cc930c9a 0x15bc3bf463d8f96 0x15c42b787828f97 0x39b622d86349cd7)) (q (w 0x1f2a737c5150b69 0x8a410a47cb8ae2 0x39740f882149ce3 0x39041728d4f003a) (w 0x852739c9ff0eae 0x1540b74e75803a 0x39e624a867e9cef 0x39ee4bd8e0f1a45))))) (q (q (q (q (w 0x85273ec5c512e9 0x39fe00e87070e7e 0x357a740c2531529 0x8e45234e838406) (w 0x3a1e60287669d0b 0x1714744c65712e9 0x3a3630086d69d17 0x27e2747c65712f1)) (q (w 0x29d436c89f989fe 0xdf43b387b3144e 0x3252748c92f073e 0x25f453a8e0f1b1a) (w 0x1b626c6c97b0dbe 0x7346c68e938a72 0x1d944f48e9112de 0x1db472d883d0fee))) (q (q (w 0x25ec172837d13fe 0x3a5647c892f073e 0x25dc34885c5156d 0x34400c83309d2f) (w 0x1d5c4ff838119d6 0x2b8428a876d1cd6 0x25f453a8b9d07d2 0x23e44558971128a)) (q (w 0x3a6649781a3073e 0x17146eac2171ba9 0x1aa44568ab71d37 0x93474b86971d32) (w 0x31fa74bc97704a6 0x19bc2b88c7f8e6a 0x1a5c37286e704de 0x1db43fb8e9107d6)))) (q (q (q (w 0x27fc1a2834b068e 0x25ec172837d144e 0x22ac4b881a31d2e 0x934497839f11f2) (w 0x206403689569d2f 0x25d4747848d1d33 0x25dc44286910b8a 0xa7c5b18dfc9d1f)) (q (w 0x25dc4b98ab70b8a 0x3a760ff86a90d5e 0x2adc2e28e9b1abd 0x94c36f8e9d115a) (w 0x221474b896f1d1e 0x2ef46c64e8f92ee 0x3a4a5dec92f14ea 0x91a6c6cbbd06da))) (q (q (w 0x1d944f48bbd0a72 0x1db472d883d0fee 0x25ec172837d13fe 0x3a7647c892f073e) (w 0x27a474e8d8d1159 0x396c41e87f70eca 0xb941be89ff0eda 0x23e4497839f12f6)) (q (w 0x19bc0c783ea9b1b 0x17bc29c8a9f0b7e 0x17042b0829f177a 0x1a5c34086e50dce) (w 0x20f455b85dd1b1a 0x1f643b687f71cb6 0xdf43b289ff13d2 0x25bc747897b05ca)))))) (q (q (q (q (q (w 0x24bc1cf88f91d2e 0x25dc129824d110a 0x363632f8956977b 0x2ec25dec915177a) (w 0xcd46214e8f8266 0x17143208b1b082e 0x3a5e4b98ab7152a 0x25e47458e831c11)) (q (w 0x25e2741c6df1d2e 0x3a5e4ab8e8b8cb2 0x184435488ad0c86 0x2adc54a85c51d36) (w 0x1efa741c9771d06 0x39ec00e820919d6 0x2b5450c8e4106fe 0x22ac4a2875713fe))) (q (q (w 0x25ec172839f0dbe 0x119c3378be09cf7 0x1b9413784c50862 0x286c36586c9192a) (w 0x39ec3b687e70fee 0x25144be8a751c1e 0x24bc1cf86df12e2 0x1a12707c8f912f6)) (q (w 0x17043c8849f893e 0x7406685ef19d6 0xcb4720837f0416 0x1db43ab89ff15aa) (w 0x29241f4856f0ace 0x1804172839f0346 0x1f743af8d4e9cf7 0x30342e086810426)))) (q (q (q (w 0x34746038c6f0d2e 0x25143008e7b12de 0xb9436f88ab12e6 0x39ca109c5dd12f6) (w 0x10c38487430e92 0xdfc00e80cd1ce7 0x27fc1968e411cf7 0x289c1f4876d0eae)) (q (w 0x3a76172839f0346 0xcb47208e7b06f9 0x39ee172875713fe 0x63c33788e91bcd) (w 0x396c1f48a1b107a 0x25bc73d876d0fee 0x251410989791d3a 0x25ec1cf88ab12e6))) (q (q (w 0x84e4bb8ab70bba 0x23a632084550c61 0x1b6c2b38c3912da 0x379e4b986011492) (w 0x3a5a73dc65912ad 0x379e1cf81a31bce 0x14e436d8e7b153d 0xd3441e8de712de)) (q (w 0x17747078213068a 0x23e44bb892f156e 0xa2474188850427 0x16fc2c98d909bcf) (w 0x2184707c483171e 0x36346f34e7b9032 0x3a0e00c83329bcf 0x2ef648a8bbd1bcd))))) (q (q (q (q (w 0x67c0ca8e7b12dd 0x20f44b9818f0346 0x747394de78336 0x353c1bf837d0126) (w 0x1db43ab89ff1c82 0x12da049c2e507d2 0x1522739c6951636 0x24a30ec6e90c3a)) (q (w 0x2ef2049c65f0cc6 0x312c5b14bbd87b6 0x29f454c8bde9cf7 0x3a762ba85b297bf) (w 0x3a1e0998e8706fd 0xf345de4e9f8ace 0x3a660e48e98977b 0x1b6c15985dd153d))) (q (q (w 0x75c29c8819156e 0xd1453a8e9d12de 0x1ecc3b683e907d6 0x48c1bf876713fe) (w 0xe7c16e8e9910c2 0x396a74cc915125e 0x20f4724834d163a 0x379c4974e9d91f2)) (q (w 0x37ac01080f49d43 0xbd4189830f022e 0x1410b8d728043 0x322c01082fd115a) (w 0x25e42e287c31b32 0x2adc32f865912ee 0x3a7474c897312ae 0x24bc1cf8e9f12da)))) (q (q (q (w 0x2ef416e88851d42 0x30541bf4021922a 0x8443083138246 0x2214750892f073e) (w 0x8648a8bbd05ba 0xd2c1a382ab15d9 0x6141f483eb019a 0x19c03187110eda)) (q (w 0xe7c1bf876713fe 0x4cc6f2896c80cf 0x383c40c8067023e 0x22ac4b98971128a) (w 0x29d46f68d90982b 0x20643b683e9068a 0x48c1bf806713fe 0x844b78c1510c2))) (q (q (w 0x25c44a28ea11d32 0x3a7447c88ab12e6 0xb74497839f110a 0x45a010c915177a) (w 0x3a444b781d70a72 0xfa40338a751032 0x21843b68123032a 0x9341be8e9513fe)) (q (w 0x28418a830f0426 0xc0c17f8d8d014e 0x25c44a28e9d0042 0xb7414488f91156) (w 0x2454497839f177a 0x34437f4021910a 0x84e12682a080cf 0x27fc195837d0416)))))))) (q (q (q (q (q (q (q (w 0xd3472d876d0eae 0xcae47c883d1c92 0x825dec2a307d5 0xe8c189402187b6) (w 0x30562b387c68627 0x25d2010c3cd0041 0x195432b89771aee 0xb04121823912f2)) (q (w 0xf041e188ac9bdb 0x3a563028d809d23 0x193437c8bbf1879 0x25d43238e809d33) (w 0x25e432a865712ee 0x2bba740c9731d32 0x19e44be8a750d2e 0x1a4a577cc130de6))) (q (q (w 0x4cc3b68a4d089a 0x163c1a2896d07da 0x2ec37b83230ac2 0xa8c15d88ad0d5a) (w 0x5ba226cded1d22 0x2dc07a4e9f84fa 0x85c2e2838c9d43 0x3a2c03d4ea392ea)) (q (w 0x1ee144807d058e 0x2c4a752cbbf14ed 0x1b642e38c3908e2 0x39443528a930c02) (w 0x3a9e4b9834514ea 0x3aa64bf8ded1d21 0x1a5c352876912f9 0x25b42c78ea90dee)))) (q (q (q (w 0x1dc439489e913ce 0x25fc4b783ed0eda 0x37f2754c2a3069a 0x25dc4ba85c51526) (w 0x11344bc86550cae 0x25fc48a829d1bda 0x1136442892f0042 0x18946c6cd8d12ed)) (q (w 0x25d2755c6f30d22 0x25e42fa85f71996 0x1a1c4be8aef0d92 0x3aac34b86a50dda) (w 0x4cc4b6855b0ab2 0x19744bb45f7823e 0x25d432b89791b02 0xe02376c217047a))) (q (q (w 0x25b2577c9ff0426 0x2bbc09985f70b1e 0xfa43b6877113d2 0x17de74886ed125e) (w 0x39444bc86091d11 0x17dc1a28a751d4e 0x17bc55b45f79d22 0x4cc4b685590d0e)) (q (w 0x1bb42fa8aef023e 0x1ab44be88ad0d92 0x3a2637b86970d4a 0x3a24755c5610b65) (w 0x1dc43b989e90f66 0x3a2674083e90eda 0x1b6437b853b1879 0x3a241a28a750d4a))))) (q (q (q (q (w 0x17de49789730bee 0x25dc32e8b9112e9 0x25cc325863f082e 0x25dc7518c869d13) (w 0x3a244bc86550cae 0x1aac35688ad0dda 0x321e4b986f70df2 0x195432b8ea312ed)) (q (w 0x1bac4568bbf12f2 0x12545dd4ea38d5a 0x25b40998ea30d26 0x321c2b0858f187a) (w 0x25cc2fb83971d02 0x14c45b18e8a8bef 0x16640e685bf12ae 0x11344b985f712de))) (q (q (w 0x844bf8885122a 0x3a4466388ac889b 0x3aa42cc8c211bda 0x17de47c888512fe) (w 0x1d0c10a85dd156d 0xcc409780190e12 0x1db4171875715de 0x396c74e82270dda)) (q (w 0x22ac4a283971d22 0x844bf8289122a 0x23e441e834d1c92 0x2eee7408c868033) (w 0x17dc010897f0032 0x8441e88851c92 0x28dc2364019922a 0x1eb42a385b1092a)))) (q (q (q (w 0x279c39587291532 0x16644b6896f0266 0x392400c85610b1e 0x22144978915089a) (w 0x363200cc02112fe 0x39f44bb444d9626 0x25e2610c6550cae 0x11363488c21089a)) (q (w 0x2a0c059857302b5 0xb7c01f86ff0e36 0xdfc1c080cd01a2 0x1ca44ff87251756) (w 0x1454289876d0ede 0x25f453a8b9d07d2 0x251422686970d4a 0xe7447c88ab12e2))) (q (q (w 0x15ce07b8123125e 0x11343558b631d2d 0x21844b9857312de 0x6448a802112fe) (w 0x17f411b444d910a 0x197440c8b9d00fe 0x101426484cb0caa 0x1c5c059825100f6)) (q (w 0x1c6c3e087070e92 0x99c37f87090e06 0xca401f82df064e 0x5740ad80cd01a2) (w 0x1c945d5837f0702 0x1dbc3b8872913fe 0x25c44a283eb0eda 0x48c1ce82891156)))))) (q (q (q (q (q (w 0x221449788f90546 0x13242d8407b8ac2 0x160c38d896f0166 0xec16f896d0dfe) (w 0x5740ad80cd01a2 0x1ecc5d5837f19aa 0x1ca44ff8a4d0e4a 0xfa43b6876f0ee6)) (q (w 0x125461089791d4e 0x22ac4a286930d22 0x48c497839d11f2 0xa1a03fc56101ee) (w 0x1bb40ae88ad00a6 0x1dbc5778725053e 0x1bac53a83e90eda 0x1fc35286ad0b96))) (q (q (w 0x1584091892f073a 0x25fc07b844d00f6 0x6443088850042 0x2d142df4053922a) (w 0x48c394889880f7 0x1fc3b68e5a80ff 0x2214430883d073a 0x245400c8053125e)) (q (w 0x130c351401991f2 0xe5c37b897e80a7 0x2ce39f870680ff 0x39042f0822d1cfd) (w 0x25f453a86c91432 0x25ec17288ab12e2 0x24bc1cc839b11f2 0x1954649897682b7)))) (q (q (q (w 0x17bc1218a9f115a 0x170410585e312ea 0x4bc01f8382846f 0x99e06680d11a02) (w 0x8dc6a783330696 0x1a5c340815b0d66 0x27fc56a89e900fe 0x25fc3b687710eae)) (q (w 0xe6c47c897b05ca 0xcca03fc92f0732 0x2b54340823704ce 0x25ec172875713fe) (w 0x99e27f85b4846f 0xb7e4b782430db6 0x101615d8c931ccd 0x1eb420282df1159))) (q (q (w 0x1bdc34b86b3046e 0xfb41a28a750696 0x25fc14488f900fe 0xe641cd83970546) (w 0x2c44456407f925e 0x197c4bc89770582 0x25fc4ab84050cb2 0x25dc31f8db8846f)) (q (w 0x196432f8a7512f2 0x25144ab8ab70126 0x844bf82891156 0x24544bd88f9125e) (w 0x1f9c10487d48127 0x19c464c86c90f7e 0x25c44be8a7507da 0x195c32a892f1156))))) (q (q (q (q (w 0x195432b820885bf 0x1c1c744873b12f2 0x1ac445682270dda 0x27a4340815b0d66) (w 0x1db43b8875715aa 0xb9414488ab12e2 0xe641cd88f912f6 0x36320adc697125e)) (q (w 0xb9416f89790c7e 0x24bc1cc88f912f6 0xe5c37b86970df2 0x376c61c8cb085bf) (w 0x195432b897712ea 0x22b43768e8912f2 0x56c16f86b30d62 0xe5c37b86f91cd2))) (q (q (w 0x25fc48a89730126 0x30e436d415b8042 0xb7e1ba864b0c1a 0x64010823702b5) (w 0x1b644fc896e82b7 0x195415a44059d26 0x18bc3a7806312ee 0x98413b87351a02)) (q (w 0x22ac4b886f9078a 0x193445642b58b82 0x82216fc97305be 0x195432b8c990f7e) (w 0x1a0415a82df12f2 0x34420286970d66 0x29d41a58347019a 0xfa41f58bab068a)))) (q (q (q (w 0x25fc14488ab12e2 0x1d943ec87b30042 0x1d9c38889ff0eda 0x23e44bd82e506fe) (w 0x24bc430839d0246 0x22140ad82b5922a 0x8dc430415b8032 0x1db44ff837f0246)) (q (w 0x221449782a307d6 0x21541e082fc846f 0xdfc099896d1776 0x29d41f4876d13fe) (w 0x24bc010897f122a 0x3084347444d85ba 0xbf416f80af12f2 0x1a9460986f70782))) (q (q (w 0x844bf8093089a 0x29d435284048127 0x1ecc3b683e9068a 0x48c1bf876713fe) (w 0x8dc0498861056a 0x24bc010897f122a 0x24e0ad82dd110a 0x8de18883150ded)) (q (w 0x5dc37e81c91acd 0x284101831502e6 0xc0c17f80090156 0x7241428d66856b) (w 0x2ac050817302ee 0x1a241808d350012 0x218415a86f70df2 0x56c0498397073a))))))) (q (q (q (q (q (q (w 0x24bc010897f122a 0xb9400c897a8127 0x6647c891505ba 0x39241518b1d07c9) (w 0x23e441e834d110a 0x2cc2050c8850656 0x2fd20adc1230fa6 0x25b45be85590d2e)) (q (w 0x1d6408f81330fae 0x25ec03f8e411cca 0x2214724897f0bee 0xe5c47c883d069a) (w 0x24bc050839d10c2 0xe5c5dd897e80ff 0x24bc050839d10c2 0x8400c809300fe))) (q (q (w 0x18e4732407f922a 0x1bdc34b8683092a 0x1c443eb89e712da 0x25ec720875d0eb2) (w 0xd34050839700fe 0x2454049883d1c92 0x24bc010897f11f2 0x25ba03fc019110a)) (q (w 0x163c2cc896d1d0e 0x2ba2049c561110a 0xec37f40a18246 0x1c1c5d580cd01a2) (w 0x1c9c388815d04da 0xd2c1a3837f0ece 0x25c44a283eb07d2 0x158449788f91156)))) (q (q (q (w 0x24c43080a10246 0x294460d403b910a 0x1bfc01f80410706 0x4cc0c280cd01a2) (w 0x16c424b851a8127 0x1ca454c87ad0a8e 0x2a344bd80930e56 0x14ec38381f50efa)) (q (w 0xd1453a834f0696 0x23e44558971128a 0x24bc099842d01ee 0x206424589788143) (w 0x24c38382af0562 0x1d6c4558971128a 0x25bc52280a107da 0x163c61e859912da))) (q (q (w 0xe6c1ce839910c2 0x24bc47c89730076 0x1f1a01dc561110a 0x16644b6896f0266) (w 0x56a049c5610b1e 0x39240498861073a 0x6403f803b107a 0x844bf88f9122a)) (q (w 0x22146f38885125e 0x14bc2df4019925e 0x1a5c589402196c6 0x1fe26c81788077) (w 0x1bda049caaf0b7d 0xf6c00c40a18d4a 0x56e4ff8b268033 0x1c4c593426d8eda))))) (q (q (q (q (w 0xf3400c42858f6e 0x236c33389568033 0x348a00cc019056b 0x19d452342df8d2e) (w 0xd44106832c85ff 0x19e0668066841b 0x822180c6371b71 0x1a12195c7070e76)) (q (w 0x1f8c104868100a6 0x1c1c386873b00a7 0x10162e2838887cb 0x7d4104869b0d01) (w 0xbf4348442d8f7a 0x125e53b86f6889b 0x130e03a80710e11 0x14a264c6ab0ded))) (q (q (w 0x392444240538f7e 0x159c0998bde8a37 0xad41eb80188a5f 0x14ee2e28d72856b) (w 0x14be0998a650a5d 0x9fe13a827f0c61 0x1bd22b9c4851985 0x193a2f1c31b062e)) (q (w 0x2ec0b945f78f86 0x18e62458c688bfb 0x16fa1c9c2f90725 0x75c04946898a6a) (w 0x1a8e2c98b628127 0x5e21adc35b1bd5 0x23bc33c46ed80b6 0x271432f89668dfb)))) (q (q (q (w 0x1c9e1a788568e2f 0x263a39ac75505dd 0xba23a7c9d50ace 0x1a0a1d6c3ad0762) (w 0x1b44ad47558932 0xfec1ff84ea8efb 0x79404c873487f7 0x1f0615783ec8e6b)) (q (w 0x2a9c44881c51c71 0x3545398bc68fa7 0x1f8e036896a8fab 0x2aa2324c6490c61) (w 0x184240ccaab038a 0x36e2346c68b0d1a 0x2e9241ec28304f6 0x256a20dc41b0a0e))) (q (q (w 0x19544b248998cce 0x1f8c41448ab8cbe 0x112622480368fc7 0x202a456c06d1049) (w 0x19944b048ef8932 0x198c4d248f98cce 0x25c60928b8692df 0x25a24b9c6090be1)) (q (w 0x33a443d497780f2 0x2bec670883292fb 0x2bec5978836938b 0x3924065882c93f3) (w 0x197c4234a6589c6 0x9546b24a739076 0x29d65a1881284ab 0x391254fc0791125)))))) (q (q (q (q (q (w 0xdb436c4aa78016 0x15a45c24aaf8d66 0xb4c3f94a1d943a 0x106465b4ab7859a) (w 0x25c62b4897095d3 0x1e1a577c63f1335 0x196c4b24787935e 0xd3c4074afb8cce)) (q (w 0x1e44484b1d904e 0x2d0e22d8630965f 0x25845c2c2d31d29 0x1d2c3328afb1c8e) (w 0x367c44b4b878cce 0x21b4092898a9777 0xccc149838297eb 0xe0414683ea9837))) (q (q (w 0x30860bd8c3a851b 0x244c634c07910f9 0x31a6634802c990f 0x217a661ce3d1119) (w 0xe02663c9590256 0xfac3b689ff052a 0xa4414a8cee99c3 0x1d9c1464ce98266)) (q (w 0x180436d428d8ee6 0x25b406a88fa99df 0x348e53087e09a03 0xfb26b3cbf90f35) (w 0x16c0ba4d239a46 0x1c0068e549b1b 0x37b618a87f29b3f 0x38e64ee85c51585)))) (q (q (q (w 0x5c2722c397050d 0xf0c6c64e5580ba 0x162405e81709b1b 0x399e05d81129ccb) (w 0x39a605d83c102e5 0x39f60a1813f1151 0x201a06cc71f01b1 0x1b6238fc1af036e)) (q (w 0x1b3273fc36d0d52 0x452740c34f0a12 0x21c2743c4d509ba 0xd3c4b447278e4e) (w 0x2f408e4e8991ee 0x1c006879c9d17 0x343c74e918016 0x217a749c00b000e))) (q (q (w 0x12643424e97835e 0x16c1434e9d85ca 0x19e41418650850f 0x27242b389889d47) (w 0xf1c14081709d4f 0x1a4405787e89d53 0x200437340af8d1e 0x3abe1ba89b69d5b)) (q (w 0x216a2aec4950ab9 0x13fc5744eb1832e 0x3ace13a8aa695d3 0x223a75ac3bd1c2d) (w 0x1e44434eb780f2 0xee44db4eb992b2 0x6844034ebb877a 0x2cbc4b24ebd832e))))) (q (q (q (q (w 0x3afe3f98e72965f 0x244a760c4cd0a79 0x354444b4c6998d2 0x3af468b88089aa3) (w 0x3af60cb8baa9a2f 0x3b0e414806d112d 0x306a762c19310c9 0x1cac39687630e1e)) (q (w 0x28760cb8a1c9837 0x3b1e0d1819d106d 0x3b260d181b51059 0x3afe00689b71d7d) (w 0x3400580071161 0x6740cb882a9163 0x20b40d488509d97 0x18fc65241a99d96))) (q (q (w 0x3a4e4d68e92994b 0x3b2e41d851712d1 0x367a458c9851161 0x145c4ea4d9f903a) (w 0x15d44b54ecd909e 0xb547494ecf90be 0x6cc4164ed18592 0x6744024ed38342)) (q (w 0x2112769ced31012 0x1e44964ed58a16 0x73c16483f89daf 0xeec1db88b09db3) (w 0x2a4e3f98a929db7 0x380275ac2031d69 0x279c75c4edd8c7e 0xeec76c4eb9990e)))) (q (q (q (w 0x24a409989909db3 0x3b86238859e9dbf 0x3872771c3bb168d 0x2f4a70ec00b000e) (w 0x35fc48b4bd3877a 0x226c70886bc9dcb 0x3b9e0e781729c23 0x13be01384ef16e1)) (q (w 0x3ba60e58ee307f1 0x2ca2775c125122d 0x1b44134eed8062 0x219c7484eef92d2) (w 0x115461f87f89d23 0x142c4bc4ef18822 0x142c48a4ef39092 0x1bc4b44ef5906a))) (q (q (w 0x175c21d4ef7904e 0x29961928a648877 0x36ca768c2cf1da1 0xd8475a4db3881e) (w 0x3be62098b629d6b 0x323255ecdf91579 0x80c70b4c8d881e 0x2f862e88be09c2f)) (q (w 0x383a63fc5d118fd 0x65c1894e0f8392 0x3bee10285728627 0x1bf274cc2051d31) (w 0x10fc64646fd9bf2 0x25c60cb8970991b 0x3a625f7c1af17dd 0x1f0c7784e998786))))))))) (q (q (q (q (q (q (q (q (w 0x368e2068da29de3 0x1ada77ec279154d 0x81c53b86f717ee 0x3c06134837c9dff) (w 0x3c0e48b856d10b1 0x20b2782c199100d 0x6444394baf975e 0x6444364f07912e)) (q (w 0xedc3684f099122 0x2ebc0c88f049e17 0x3c362988b629e0b 0x4ac4c34f0f8b7e) (w 0x142448c4f1190d2 0x198c4b24915922a 0x25824ddc9d91376 0x27024ecc81f00da))) (q (q (w 0x256a789c9c90cba 0x25aa78ac9970cc6 0x198c40f4f178cc6 0x3b144444f1980da) (w 0x25fa68bcd171036 0x247a4bfc9a10a12 0xb2762c9210cba 0x3c244244f1b87ae)) (q (w 0x3c760c888649e13 0x259240fc06d103d 0x159c4c34f1f80da 0x3c8e03688229e43) (w 0x29341bf8be519a9 0x1b44494f2593fe 0x3ca625785549e4f 0x2d82463c3a3118d)))) (q (q (q (w 0x2d862418d911692 0x351a1fec3fd082d 0x381a795c4fb16ce 0x197c4b04e078ada) (w 0x3c5e78b89c09e5b 0x26dc2ec87f30d21 0x20225e9cbd30dea 0x3c145d78851034a)) (q (w 0x248c32b891e975f 0x25e4284899a9e0b 0x1df440d4f2f939a 0x3cc648a89268efb) (w 0x244c799c06d1021 0x2e9c72688869e6b 0x3ce60d085b49e6f 0x3cee4e68657137d))) (q (q (w 0x21fa79ec1eb1c11 0x204a79fcec71d92 0x6d441a41b38366 0x136c3494f41921e) (w 0x39de0e48e769e87 0x156c24a856107c5 0x30b414643e38abe 0x157e0d98836851b)) (q (w 0x3d1605b81c90225 0x13fc28484f70569 0x3ac6758887e9e8f 0x39b27a4c0310015) (w 0x12943494e6d84b6 0x3d360e4816e9e97 0x1ec43ba89e91911 0x2142644c5b50f6e))))) (q (q (q (q (w 0x3ac675881af0346 0x3d3e49681a31105 0x22327a8c58f0ab1 0x44a7a9c9370346) (w 0x1daa57ac11715ea 0xb27aac8a50346 0xd5c3e04f579c96 0x3d5e1eb8f568f83)) (q (w 0xf5c7acc8f90059 0x2c3413b8e169eb7 0x2c346af4f5d9dba 0x7bc0f581fb03da) (w 0x3d861ac8b5a9ebf 0x3c6a7b1c6431a51 0x9dc76e4f658cca 0x1a640344f67961a))) (q (q (w 0x3a963788ea480d3 0x3da648f86631225 0x1a24dccf2d1371 0x198c42f4f2d8746) (w 0x197433189629ed7 0xf6c01649b99372 0x3dbe18b83c49edb 0x3dc605580ad0d29)) (q (w 0x3dce0db81b51009 0x1e727bac1a31ad9 0x2b142cf4f77835e 0x216c0d688129ef3) (w 0x68c49a41ad8e3e 0xe7c297471f9116 0x19744e34f7b8ec6 0x21dc7054f7d937e)))) (q (q (q (w 0x3dfe0cd883a9c17 0x1a527a5c6ab1e95 0x15527c0c2f90966 0x134c08a4f8388ae) (w 0x3e1e64684929f0b 0x15527c1cf831731 0x28027c4cb9908b6 0x28062928b4908e6)) (q (w 0xb256fcadf0dc9 0x3e3661d8f8b879a 0x3122569cad3164d 0x299428d4c498186) (w 0x27f64fe8e408a37 0x2b1460f8b55187d 0x3e3e0d5880494cb 0x32fc5a484af166d))) (q (q (w 0x2e6259bc51d14d6 0x20ea7c8c4110952 0x6c44034f938a22 0x3a464e4f95834e) (w 0x3e3e7c7882a993b 0x2b8279ec1f91e79 0x3e661d48f978d32 0x3cf27cdc42309e9)) (q (w 0x5246324f3d83de 0x351e6a389d698cb 0x16fa7cec6011851 0x70c2df4f9f8a4e) (w 0x2f0c2528c229f43 0xddc36d4fa38a4a 0x301c5fd86010d6a 0x3e9e4d684169f4b)))))) (q (q (q (q (q (w 0x34d27d4cb591f21 0x357a7d5ca8f0b8a 0xc640604fad85fa 0x3e3a060c1150236) (w 0x197c4904f8f9f2a 0x27e44794f959226 0x24e432f892c9f5f 0x22ac32c89c29f63)) (q (w 0x67c0ca88069387 0x3ed609985469f67 0x20727dbc9e70f42 0x12344af888b00da) (w 0x3eee2c98fb996c6 0x22227decda31dc1 0x394e76988411ca6 0x24e2769cf4f12b5))) (q (q (w 0x24c27a7c9990346 0x6dc40b4fbf8346 0x221a7e0c95b125a 0x3d3c4474fbf9f7e) (w 0x3f1603c802c9f87 0x113e2278ba71cc5 0x3f1e443819510c5 0x216c41b819110fd)) (q (w 0x3f2e0cd882a9f93 0xf6c7e6c74b0059 0x11dc56285a69f9f 0x361a7e8c4bd0b8a) (w 0x3f4454784cf0b76 0x3eb27e9cd8b1b0f 0x1a8c10385d50e82 0x32747e783d91fa6)))) (q (q (q (w 0x1a5c7924fad86f6 0xe8c2fd8ae10eda 0x3f566748f1a9fa7 0x29527ebc1951d12) (w 0x1b6c34b860111c2 0x3f4c1a28fd70db2 0x374401648e1832a 0x331c470892d079a)) (q (w 0x25ac4ac888310be 0x6541a78fd291c3 0x223c43589c7120a 0x29565d383d70cbe) (w 0xe7c75b824f089d 0x29547d18fb8889f 0x362c470844f005a 0x113e7d88fad0ac2))) (q (q (w 0x2384227865f1311 0x113e2b08fad1b16 0x113c52ac3cd1f99 0x1b42468828889f) (w 0xf347e24eb7912e 0x23842278eb69f47 0x361c6c58fad0ac2 0x31c4f0444f9b16)) (q (w 0x17546fa48e19cb6 0x361e331898693c3 0xb26fac9e10d45 0x3eb47dd4eb78cce) (w 0x10342cf444f889e 0x6c440d4fad8816 0x3eaa7b9cf731082 0x12f447c4fab993a))))) (q (q (q (q (w 0x3eac267859f08ee 0xdec1ed802d07b2 0x3eae7e7844f1f5a 0x3ada7ddc3db1565) (w 0x3f5e4b58fd387b6 0x25627dec44f1f79 0x17ea7ecc9890cbe 0x3a247bd8fdb8ede)) (q (w 0xa347da4fdd92b6 0x133c2cf428d8266 0xb7434b869308e2 0x1c4c3fb837f0dce) (w 0x4cc65387a7149a 0x1942653c5611e9e 0x19463008bc31df6 0x3f6a7efcfbf1301))) (q (q (w 0x24144e38f7b069e 0xf5c7ee865f1332 0x3b4a7edc74b005a 0xe7c40c8fdb194e) (w 0xb1c3288fd91f62 0x3ef43a589b9005a 0x3de2328cfab089e 0x329e25e85c508ee)) (q (w 0x15847bd87af0b65 0x24b433189369ef3 0x3de60d18f789ef7 0x3de47decd8712b1) (w 0x329c5548f151ef6 0x19462278fab0ca2 0x32ee0998cbb1f69 0x3b4c7bcc65f1e9d)))) (q (q (q (w 0x22247d1895a9f57 0x3f6e1e582fc9f47 0x295465388f91f15 0x2722328c44f0ca2) (w 0xd927eec96b0cbe 0x198c4e04fe18c1a 0x25ac2278fdd194e 0xf6447b444f8ca2)) (q (w 0xff655c83fc8ca3 0x258a4e0c0791e35 0x113c455c8ab1386 0x30fc24a8ba09387) (w 0x171431b8ac5183e 0x2e862b089bb097a 0x24ea7f1c92d073e 0x3f8c5d08659073e))) (q (q (w 0x26ea5d0c9c3089e 0x7f411a4fe3994e 0x29941c683cd1e56 0x12f42e289e10ca6) (w 0x3f440e985970b26 0x270c22783cb1376 0x113c4e18fe31742 0x262c32c8958846b)) (q (w 0x8d611a844f1743 0x3f4465385d919e1 0x8d44e184bd11ce 0x14ba11ac44f1376) (w 0x179c347452f8ec6 0x270e27988e78daa 0x3f8e4e7865912d5 0x273a11ac44f046a))))))) (q (q (q (q (q (q (w 0x6547e5444f8cb2 0x3f6e2598fda9f97 0x27327f2c5b90469 0xa6c0164fe78cb2) (w 0x13547f28ee09fd3 0xf3c7d14235846a 0x3f961e68eb69f47 0x69c1ac824f15fd)) (q (w 0x217c41d8963073a 0x2bfe4968969198e 0xb447083d711ed 0x20ec4418aff073a) (w 0x2bfe4968cc710be 0x3f3c11a85911f71 0x220c0cf8816998f 0x331c4554fb9925a))) (q (q (w 0x3fae2118b74998f 0x175410085d7148d 0x13dc24a828c9fdb 0xa361eb80e7005a) (w 0x27fc5268c710701 0xa3474483e90eda 0x220c769839d15fe 0x2e9c496885f12c6)) (q (w 0x168426d8f24851b 0xd3c1f484850eda 0xe7403689051042 0x21ac4e38f4f07ae) (w 0x1d2c40c865f005a 0x15845d3828d1f62 0xa367e78cc71fb2 0x24cc43281951111)))) (q (q (q (w 0xa344554aff9d62 0x34d40538694851b 0x287c61e4c7189ee 0x6142d980c3132a) (w 0x1cc43d68fab0ac2 0x12547da87a7149a 0x26e440c83fd0266 0x16747e78cc70ac2)) (q (w 0x3f6411a828d0b36 0x256c32f8998851b 0x29a65348184998f 0x3eae05b80dd0229) (w 0xf6c20b83d91a81 0x2f642ec847708f6 0x3d626a0c4bd0b8a 0xa346a08fef87b6))) (q (q (w 0x30c7db4ff1846a 0xff4210849509f6 0x2d8c4dd43fd838a 0x164452e841707fa) (w 0x8d41bd85610b2a 0x196457784bc9fe7 0x8d47f9895b1e2a 0x105a577cff1051a)) (q (w 0x176423b847b07fa 0x8d42b084bd0b8a 0x3fce31f8bbe87fb 0x16641468d411e29) (w 0xff478a4ff5846a 0x8d457785991fea 0x11ec2d04aef851a 0x11de25e85c508ee))))) (q (q (q (q (w 0x1e4c7fac6591335 0x121c4dd4ff792b6 0x8d44c28a591a82 0x23ec1a78a689ff3) (w 0x13ec10582f70186 0x263c2e28421071a 0x3fe44438e4d1b0e 0x24c44c08a590b32)) (q (w 0x8d4577898512b2 0x102c64b4985851a 0x325e23885a095df 0x3fe65478d87899e) (w 0xa3411a847715de 0x11327fdc9850b56 0x30f410385d50bb6 0x2fe447d444d87b2))) (q (q (w 0x82c17b87b70186 0xe342d982dd09f6 0x1bac61e86910842 0x12f42e283fd0bb2) (w 0x257a1fec2350ac2 0xf044db496f92de 0x3d8c16087ed186a 0xb431f87c91fe6)) (q (w 0x1c1a5fcc8f91376 0x2fe461e4f6386aa 0x8d42ce896f17f3 0x26147fd8ff107fa) (w 0x29647fc43fd851a 0x26162438aee92df 0x18fc52e84bd12de 0x29642208c429fe3)))) (q (q (q (w 0x26ec25e84770bb2 0xa3411a837b1fe2 0x30f47fb8f149887 0x8d46218599132a) (w 0x3dcc2af4ff1851a 0x8fc12082d3023a 0xf040b583c3136e 0x105c3e48ff30fda)) (q (w 0x63c31f8c3513c2 0x9062cd859d0b56 0x30f438f8c9d0899 0x1fcc0198dea889b) (w 0x3cfc4f7823d1ae2 0x191c3758691142a 0x17146a084210be6 0x103c2d5818f097a))) (q (q (w 0x9041bd844d1376 0xa341fe8ff11886 0x110452c4241846a 0xa3635286d50e82) (w 0xa343528d871385 0x325a1fec2350482 0xa341fe85c708f6 0xce21fec2350482)) (q (w 0x171c5db86910966 0xff461e86071aa6 0x1b543a08a8d06f6 0xce611a82410d4a) (w 0x2eaa1fec6a517fd 0xf12226c39d18a2 0x35245aa8317159a 0x1a941bd828d15de)))))) (q (q (q (q (q (w 0xa362678a8d0e82 0x157e7b9855f1265 0xa3461e860b1375 0x2a3419c83fd176e) (w 0x90435286d50e82 0x3f6c3484241846a 0x296410385d51572 0xce652a8240851b)) (q (w 0x16544f0848712dd 0x25ba1fec63f097a 0x12f41fe8aef1bee 0x176c20b43fd8c7e) (w 0xa362c88595051a 0xe3427d80251a79 0x2bea4b7c5c50842 0xce41e6802d07fa))) (q (q (w 0x105a1fec2350482 0x18fc4f087ed0f92 0x8042ed8bd28fdb 0x2bec01649c3840e) (w 0x166c1df87ed1573 0x9041e683fd0b3a 0xdfa120c339046a 0x148c52c4339974e)) (q (w 0x1fb674b892c87fb 0xdec52e83fd192d 0x297611a824109aa 0x276c4af865f1351) (w 0x278464f4b558482 0x29742ce8b5517a7 0x24ea621c241046a 0x310c4554a0d941a)))) (q (q (q (w 0x266c32c895a993b 0x35266e489ba9a83 0x19644d645418a82 0x15044f88d7192be) (w 0x310c12084d5193a 0x8d452e859d0b32 0xa3252eca550a83 0x11c464f428d8a46)) (q (w 0xa344ad89951fea 0x8d4120854114ba 0x1964436428d86f6 0x327626a8c969887) (w 0xa3614685ab0482 0x2f4c4e18d491879 0x2974146859d077e 0xa362a08241046a))) (q (q (w 0x90414685251939 0xce45f285468a83 0x29343db8713174e 0x4ac79243398f5a) (w 0x16744f08c3c9387 0xa342948b550a82 0x1f3a11ac2350482 0x362c7ca83d30e96)) (q (w 0x69c4284241846a 0xa367e48fcb105a 0x37dc2388b4918ed 0x362c2d182411fa2) (w 0x15062678f428483 0xf4c2d1c2351f29 0xb3416988a28f9f 0x1f3e3e78fcc93c3))))) (q (q (q (q (w 0x25ca52ec13d03dd 0x87c2f94973842e 0x50452e4b55884e 0x2f4e32c878e94bb) (w 0xf3401683cf190d 0x31de48e86a297cb 0x90463b8ca71ed1 0x248a63bc2350f9e)) (q (w 0x244c63b8c878cb2 0x32761e98c77846a 0x9042cb8df50f9d 0x299470c896e9a93) (w 0x35244dd85c51fda 0xf4464e82410f9e 0x13545474a6598ee 0x3eb47708c77899e))) (q (q (w 0x1f3c5328c9d994e 0x21f46c88f3294cb 0x329e292874107b6 0xb403784891021) (w 0x164c11a8913194e 0x904292874119e2 0x35263a08b62994f 0x9e40a083b10729)) (q (w 0x30fc61a845d0ca6 0x10dc36a84f30d0e 0x33c46a485970882 0x329c2c985250e82) (w 0x1dea13cc2410f9e 0x1d0467882790d1a 0x9043e78a650a4a 0xf641eb8c688483)))) (q (q (q (w 0xf4411a824104f3 0x9063e78c9d0482 0xf6c43e84891e65 0x29644898eb71226) (w 0xe5611a8241123a 0x11dc2388c770b41 0x168c1ca824115de 0x244c3c98c86872b)) (q (w 0x90411a891d187a 0x167448e8bf88763 0x168c1ca83b10482 0x37244b74395846a) (w 0xe542028f688763 0xe5612082350b46 0x165e1ca83d31f99 0x17641e983b1082d))) (q (q (w 0x11dc25e847b0b2a 0x11de1ca82410b8a 0x12f642881ab1011 0x3d622d1c659120d) (w 0x165c23b839507a6 0x1f3e3f6895a88ef 0xf4c01683b111f1 0xed45428c3d0b2e)) (q (w 0x9061208477072a 0xe564cf81a31129 0xec647e81a310f5 0x365a1daccf310f5) (w 0x165e54284778c7e 0x9023f6c9b71525 0x90211ac23504f2 0x30ea11ac23507a2)))))))) (q (q (q (q (q (q (q (w 0x3ecc25e4241811a 0x370a48ec48d097b 0x25be11a8a8f18ee 0x271a532cb2d12d1) (w 0x1f92549c9690cbe 0x31ea596ce0715e2 0x32525fcccf11c32 0x1522578c37f15e2)) (q (w 0xcc2527c47d149e 0x1dd43af83ed1a3e 0x18043268cce98d3 0x25ba64ecdb91d1a) (w 0x1834666496f96b2 0x7fc306837119a2 0x29ac472437186c2 0x392428d887a91cb))) (q (q (w 0x329e2ea8b628a37 0x1a942c885830ff6 0x1b543058a58999b 0x1a9466685250e82) (w 0x3326664879a999b 0x333e24086731869 0x30ea528ca5119a9 0xf2c00c4cd1879e)) (q (w 0x352678f88229a3f 0x3caa6c3c2a10059 0xc6c70f4d8b899e 0x5c26e1cc0719de) (w 0xf4c0164df580aa 0x1d863b0854a9bef 0xdda5fcc58517f1 0x1bc7b64e198636)))) (q (q (q (w 0x1ae0358f1a9c93 0x149c2df8d8b09ed 0x3a5e0eb8d8b81ce 0x1e1e20b86b50f0d) (w 0x22b278fc469091d 0x26c3bc4f25858e 0xd8c0b3409b8982 0x301a0b3c2190c0a)) (q (w 0x190c6dc42198d62 0x612260c2cd06c7 0x23e06280f9011e 0x259a062c9db0229) (w 0x2f42b947798cce 0x3d0e32d89ca9e57 0xf6c3bcc77911d5 0x3ece0d188931f5b))) (q (q (w 0x259a7e4c59b0ae5 0x276c08e4fcb8cb2 0xf343bc4fd182e2 0x3ece7d98fdb927a) (w 0x5e27f6c3cf1125 0x196c4754ff1810e 0x3fe64e583cd1fef 0x3fee7d9899d091a)) (q (w 0x3fec41281991fd9 0x64c7f64ffb9096 0x14c42df8cf110de 0x121c2468b63104a) (w 0x3ecc4ce818f135e 0x166403d4fed9ff6 0x3fb67f68ff880f7 0x33c42438fcb1395))))) (q (q (q (q (w 0x26744d781ab10de 0x20947f6893d1f66 0x224c1ed8ff69ff3 0x26bc707886f032a) (w 0x3fb449e8fb3133a 0x12344e54ff79ff2 0x3ecc4ce8ff91fee 0x26744d780929fef)) (q (w 0x23aa7fbcff71f66 0x67c44983db06d6 0x3fb449e8ff7104a 0x26742468f4286d7) (w 0x212c0d888251f66 0x3db47f6893d06d6 0xdac425819b1126 0x5c21b5cfed127a))) (q (q (w 0x35727a1c0550272 0x66441b4fb3988e 0x2d6e34c8b5a9fdb 0x3fde07680e91149) (w 0x1f527fcc06f0059 0x32da7fdc2e50246 0x12642a54ffd8f32 0x1b6418b86f69fff)) (q (w 0x32bc27550018d66 0x2b4e5698d4c995f 0x152a33bc6771129 0x347460347a18f42) (w 0x4016235845ca007 0x1f52803c2e51245 0x15f2804c2e50266 0x23ca287c50f145e)))) (q (q (q (w 0xe022bec8370196 0x3eba138c27104d2 0x15842a249c5938a 0x3ebe2ca8bf6945f) (w 0x2a4271ace350f29 0x7442df4a9185ca 0x3c6c479500b8b32 0x403e1728332a01b)) (q (w 0x40462cc81bd0b7d 0x2ede6038bb70da9 0x1172718c4871c61 0x176c5b150138012) (w 0x405e3008c0ca02b 0x32422fbc63f0bed 0x947504c918c9a 0x28d4125811d0236))) (q (q (w 0x3f8416983750062 0x2d5c2e14ea18c1a 0x3f863068a9d17f6 0x405660382192029) (w 0x1dcc3d988c30b65 0x3f0415d88d915a2 0x40546dc881712b6 0x391c3268efb107a)) (q (w 0x1acc7f08219125a 0x230e6778345180e 0x1382568c4990a8d 0x405618e81fb0956) (w 0x24cc48c87f510c9 0x18346d286dca033 0x406e32e89989b4b 0x1b54379860b14ed)))))) (q (q (q (q (q (w 0x23e46cc88d8a03b 0xce42d9501f9372 0xecc3e783db1226 0x26dc19b895912b6) (w 0x40741cb8561199a 0x362460985e30c16 0x2d5c5468a9d0d4a 0x26e431f895f0b92)) (q (w 0xce646188f911b2 0x17dc2f1860b0db9 0x2c4c6d290051c8e 0x1b7631f862d12be) (w 0x391c30682c11b01 0x2c3412d86dd0d66 0x23e446c8339203e 0x298a19cc8c31372))) (q (q (w 0x238236ec0c70336 0x36a460648c38336 0x2386744892c91b3 0x298e28880c909cd) (w 0x118c229878904a1 0x3ed42a58265008a 0x1c4c616838306fe 0x4cc34287dd0fb6)) (q (w 0x22ac2e289ba808b 0x1e262b68bde88a7 0x217a5abc19b1715 0xf544424bdf832a) (w 0x347a606cde7056a 0x24be606892f0792 0x30362438cf11e1d 0xfb268fc5670b61)))) (q (q (q (w 0x2dc0b84da5948a 0x379e03c8df69b53 0xcc200cc3d30031 0xc5c7024e89852e) (w 0x40762f386d49c0b 0x386636a8e190db5 0x407e049848914b1 0x30325f1c23317c5)) (q (w 0x199c46d4c0d839a 0x156200cc9570032 0x12da345c68b0722 0x153e267854f015a) (w 0x15223bbc7770ea5 0x36da30cc6e90c32 0x236e4f785c5086e 0x357472086c51a99))) (q (q (w 0x1e5c3d3875f01aa 0x1b1624c87a30fb2 0xed60ed81c70769 0x255e28085070f05) (w 0x2bb252fc69914bd 0x8c4009826b061a 0x3ec1f6808f01f2 0x23e2438b588027)) (q (w 0xfa415582af1ec5 0x148c59b423187d6 0x15546e2855884d7 0xabe0ca87f48557) (w 0x1e3a009c01307d1 0x398a075c0eb01e2 0x3f1c49840f1873e 0x13a46808886861b))))) (q (q (q (q (w 0xd3c4874523996e 0x4cc4914aed924e 0x3b1c4994b379316 0x36de2338c7e996f) (w 0x1d8c53e8d1106f9 0x7f43268abc9a23 0x231e52988c6957b 0x13a2598c2e51662)) (q (w 0x37160658a6794ce 0x327c19c4e638a22 0x390453085fa9d8f 0x279c09987609ec7) (w 0x13ac25f84a08ec3 0x196c01644a189d2 0x2a7a7e3c3cd097f 0x11545fe4a9f9fa6))) (q (q (w 0x4cc38b886f131a 0xd344618bef023e 0x14a4515899d1096 0x13fc4d785250a5a) (w 0xf5c4848fd31126 0x23ac1e6893d073e 0x11fc2744bef953e 0x242406a902194de)) (q (w 0x16d44ce50239126 0x1eb472d884b0a72 0x2fbc4bd90230eda 0xf5c49e8909073e) (w 0x224c54f88eb079a 0x23ae27f836b1fa6 0x24f637c82770c5d 0x33ba0fac39903e9)))) (q (q (q (w 0xd3c42589d11872 0x2a7e4d78345069a 0x18346cc8c6d0f0d 0x33bc36d86d90b92) (w 0xd3c4e888eb18de 0xf5c48489af068a 0x3c946c0478793a6 0x2c4c34b86c90bea)) (q (w 0x3eb444989af14ee 0x25ea5f7c77113d2 0x2fbc4c68a090ec2 0x2dac54f821913a2) (w 0x3eb4449836b0822 0x2c342e483d71212 0x1ca431f86310896 0x26bc607876d149a))) (q (q (w 0x33da3b0c63f0c62 0x2dae21b8ff30c06 0xa8c2348a9f07d9 0x2c2a54fc36b1b02) (w 0x180415089d10546 0x2dac3b08a9f0bd2 0xdac58686310b92 0x1d8631f83d71212)) (q (w 0x36e42e485f71899 0x17de7f9863f135e 0x4cc34b8c671319 0x27fc4f483810d92) (w 0xd3c1f4876d0ee2 0x11dc1cb85f713a2 0xa6c7f98d810bea 0xdac4d78761049a))))))) (q (q (q (q (q (q (w 0x24244b38fad1126 0x35427545f787ae 0x17cc4bd84190ec3 0x18ac22a8495175a) (w 0x21bc6188bfd0ab2 0x4cc09189bd131a 0x29bc1c08663023e 0x3eb444989af13fe)) (q (w 0x36da437c24d12ce 0x1a5c37286e704de 0xd3c4e888eb0db2 0x17ec1a2822f068e) (w 0x23143b687f711ba 0x21ba1b5c39f06d6 0xf5c484825b053e 0x23167d68f2690df))) (q (q (w 0x26342258e8f1339 0x133c25186350126 0x27c427d84f70bd6 0x25ec06180c71096) (w 0x104410587e10662 0x209416385730542 0x26bc4378787118a 0xf5c4848fad1126)) (q (w 0x1d5c2fb89d3073e 0x259c33189bd149a 0x1e1c24588ac8f0f 0x24242fb89d306d6) (w 0x272c7d6889307ae 0x224c7e2861712ce 0x3f2c38b89671f5a 0x6121b5cfdb124a)))) (q (q (q (w 0x1cf22fbc7310186 0x7246d74717814a 0x209655d848e8f0f 0x11da425c40b1fd5) (w 0x111c59e486f9fe6 0x5ba223c113022e 0x14dc65f413d827a 0x22c7f845318a62)) (q (w 0x1ac45a986da8117 0x2f408c45378dae 0x23163ec8680915b 0x2224475c19b196d) (w 0x1a22484cf3f1082 0x1a26678848303a2 0x12ea492cef31335 0x2eec444496789a2))) (q (q (w 0x263638f899492f7 0x28524cec4411e3d 0x36424d7c18f011a 0x81473d49bd8e82) (w 0xd743548e8c9397 0x10fc5b1853e86bb 0x37e47468cef09ae 0x142c06584e88a7f)) (q (w 0x2a7e53784ea93a3 0x2eaa585cc2d0a8d 0xb5464d48c7918e 0x3dfc44142c5858a) (w 0x10343588496967b 0x2dae28485b096a7 0x34825f7c5090b69 0x3bf2607c40d0946))))) (q (q (q (q (w 0x160c2df4c678bb2 0x3d4457f4cb78386 0xb3c1b783f899ef 0x21fc0c988129b5f) (w 0x3be26dbc4bd10b6 0xd8419c4e7b8822 0x23ae07b88ea8673 0x2fda6d7c1d51b5d)) (q (w 0xb4c0b34e8f8b16 0x3be60dd8f4282cf 0x276a5a9c41516a5 0x10546074efd9bf2) (w 0x31763a08c5c981f 0x3ae26cbca851b2d 0x2ee47784eb982f6 0x31de2068c769de3))) (q (q (w 0x2f8a622c1e31889 0xd4c7314be38b9e 0x3b1e1b08ec69cc7 0x3a82298c5390a61) (w 0x192c37c4ea18392 0xc7e18f90149e3f 0x148a04dc3ff0135 0x1034412452389c6)) (q (w 0x212e207884a904b 0x9aa64ec2031939 0x1044412426b8a4a 0x16e62dc8a00904b) (w 0x1a500c52d1c55 0x32da792c36f06d2 0x14242db4cb78a72 0xecc1d789b69e4f)))) (q (q (q (w 0x2c5658a887a9e87 0x13ca521ca4316d5 0x74c2df4f7f8d0e 0x3f2e09588649f5b) (w 0x12042668c9f1731 0x1c02535ca6b16c6 0x3f6e44388950932 0x2462775ce4d1dd5)) (q (w 0x1a9c4734f419e82 0x6a478e884091cf 0x3fae0928a4e9e3b 0x24827a7c3cd1e9d) (w 0x3f64527813307a6 0x3fc6333802d0cbe 0x3a9c2b48e9910d5 0xb415d8f4f1fe2))) (q (q (w 0x197c7ec88ab0cce 0x194c61a4f4f998e 0x40563208c4c9fe3 0x55c0a9804702f1) (w 0x3aa6754817282a7 0x46408b81d5006d 0x2564099891283ab 0x1f3412f50239106)) (q (w 0x12cc17d86948f9b 0xc1e1838734a04b 0x22521cac395127d 0x2bb44784735962a) (w 0x24ec1a789cc95db 0xaf464d5027920e 0x40a680a8c62857b 0x192c2b984370921)))))) (q (q (q (w 0x135c360502b8cf2 0x2841418c12a05b 0x40be1a785fa8507 0x3eaa818c0dd1e89) (w 0x159c4b5503393e2 0x2c606e80b0a06b 0x2ab442c83a91251 0x40de3568d18955b)) (q (w 0x25620a9c15302e5 0x198c4df5035a06a 0xe1437b503992d2 0x13cc21b84170d56) (w 0x18b46338634a077 0x5240a388a48c6b 0xe7c17289d298cf 0x22324e9c3810706))) (q (q (w 0x206a81ec90301aa 0x6b443289330356 0x19622d8064835b 0x13da81fc5350db5) (w 0x2b346c450418a5a 0x2fec31a4acd8c8e 0x1aa45e750438b8a 0x2940f786948d53)) (q (w 0x116c27b85591a5e 0x2f3e79484af17e2 0x6fe01781bf0229 0x3112822c6a90c69) (w 0xdfc1be804304c6 0x87 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,239478555724302879372056982676053456799775627191435274),(12,14362787926),(16,9187564041576979857568),(22,1425454),(29,1139543212648267893),(33,52174349017582079009859655311515041832),(34,19109802617489906538005272892369387551),(37,1094495120404078731),(41,8276139231400080858977336694308914),(48,53199082463666751790989448),(50,8966176086146227085451),(51,117570471175457090184601610),(52,309521584070576447957808676896),(53,12281176081),(61,9335079445719749492893),(63,66498926925102680015872140),(69,8117414166479464726673),(71,1085492869623161051),(73,1026944424863801489),(77,2028471242300489109506482273075206),(78,916177787583101432530488442964),(79,8117414157133615882380),(80,1139547611231649980),(87,9003105606937009922230),(88,64987511238522682488291475),(89,10884029392041627942946),(96,534854175943384603354314457224),(98,68916925899574505666412680),(107,6494033124652764766344),(108,118477903405421912725274630),(112,716156463526002742),(117,8855405529915917942896),(120,309512818472836928721450778650),(154,1139544862318100653),(158,56826413324833400558870668),(169,4462669911486872350414054800654482),(170,7822338331537795268742),(173,15237528551830545948698),(179,8892371075658583056529),(191,1058470172011749515),(212,711654513232846881),(214,1008911880117420065),(217,7084198295981418356761),(220,65288672696703320975310984),(223,65287861012938631364616327),(224,1121523315976626377),(226,1094503917570736158),(234,4381495708741934918596408827347078),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(250,1000285777286429109445917474850),(251,92918531571846),(252,95117554827398),(253,99515601338502),(260,194620672491619),(262,11437526291494759424041),(265,96768768655403),(266,10847144907794660253702),(268,9335174030110903435477),(273,819750800968704134),(274,1035927981531652230),(280,7870367244415686452791706793541649),(282,133605495619799),(283,139102986346675),(288,6493974576756956397615),(290,931039717331005828323848421448),(291,136905573990569),(296,10994736874783114616842),(298,1085496717980688557),(300,14564114486),(303,837765199746654346),(307,193528609906720),(309,76473229073770815925461207),(310,11843327642267988451354),(312,1414190210337841178),(316,12483747898),(319,129206173704365),(321,1139547611231649965),(322,13023919262985399754778),(323,71333560125763489681875089),(325,94902890714777104454901799),(326,864778000343957537),(339,1080959577744744497),(340,16644964472),(341,66499000698567076326113426),(343,11806208973589243486237),(346,14362820694),(350,869292046204256400),(354,132504104607902),(364,8855301948225745174700),(367,13651694059682269716535),(372,819754099772031030),(373,11289668611578937106450),(374,11289920813158069854226),(375,11289920815357093109778),(379,972895730301067431),(382,837769598330101906),(383,596758736313779134917015617704),(384,1121528813869989997),(385,1089973376620322962),(387,282270278373169389826809610246),(390,8043645194137707954209),(393,4612122900030191558685),(399,544759813944144032382082695302),(405,262474119626695491017844785186),(410,8892398125847945208020),(411,9335151509361906786461),(412,1139547611097399374),(413,75264598474127207284015278),(417,9150422813659485626426),(429,65288746582760457151651976),(430,9187573055923462529205),(431,869296444452053046),(432,139104932995265),(433,9187564045425672847533),(434,1121523865061089449),(437,16241868914),(440,1121529364297031849),(452,9335174031210683580598),(453,9335115471767922434203),(454,127008761258150),(457,1094498968963309715),(458,9150593972440189042721),(470,6973711533059362496566),(472,8264961087019841667105),(474,8301904127963744034870),(497,542278793642921171429886263318),(498,4125806661722910743014263376384913609589063714),(507,963853886832238615),(509,188022327369750),(510,9335079445721964552407),(513,972895730301067417),(514,9335174031210683621558),(515,1589806406616678432),(516,14794739153262386675778),(525,3579060206902842753046),(527,12027736546106405347334),(534,549957784193497929607120731413282958934050),(538,623996742166823858300951838766),(541,1094502817254269082),(546,133605361377481),(547,564567458592767445992035500180),(548,1049431081818857606),(550,19647221536757595215470614),(551,138554572243023),(552,136355549880488),(553,16309420259),(559,73148646153823890047664332),(560,29319808829428677921341469),(566,1117015867252736089),(571,9335137998015148130492),(573,1139544311555875029),(587,9335151504965135564988),(589,1135043461982617789),(591,7505328435577908255056601729613842),(592,846853145309220564801958363154),(604,76473745663678469782593736),(606,711654512695713825),(607,1425521),(608,9187564045425672822929),(609,14942159963120948469778),(612,1139544311153205436),(631,14564253847),(636,1040450275608436886),(641,122408203798455938494070850),(647,168796671290074395025922142542957067337753),(653,963870386419859479),(657,846816880043695580120248672326),(663,1032515439619671655611281924127),(664,76473487373228242582053017),(666,1121521666642092236),(667,76473745614134474224230584),(669,8966176092743229816966),(671,75264524642103368145567896),(672,133605495578802),(679,121510397894811),(686,990912328102002771),(687,1008911879848984609),(697,132506453704849),(701,1040450275608019079),(702,7084369463005371957271),(715,1139543212648104124),(721,131953609793590),(722,1094495120471548054),(731,36574286124867380446691360),(732,9335142497766283616471),(737,16242262243),(739,15705358563),(740,16242229475),(741,136355885326525),(753,139104060121269),(763,1950141653927059482),(764,2454431560583041301546289728946210),(765,11806479192865622130720),(766,66497856869815823421882521),(767,13282160193960348811304),(776,9187577560622870315190),(777,1117020816129196200),(778,1117024664621220008),(780,940939006552453628518105317402),(782,7708172341677700124820318760296474),(793,105563719991343),(794,1058470170803470504),(796,76473450484243692306800785),(798,14905473674646081077292),(804,1058458625931321514),(807,76473745632148873740386504),(808,10670948406),(809,1135039063399170220),(820,14905473672996545216558),(827,9335137963375833579550),(836,9187505493130878361745),(837,9039999091788108751027),(838,9187573052623585460403),(848,297140974714950986839901093940),(849,1085492869623160989),(852,1121529913650462901),(859,9335156008563756302517),(860,1135043461982863572),(861,9150688575525389566132),(862,1117027414004367540),(863,1135041812513849524),(864,1135043461982617780),(866,859166961513258265664530341919),(872,1008905284121591904),(878,2398324453952576544793),(886,66497856833787026402869393),(887,134706416558269),(894,76171514199765411257778348),(895,14351864145614343323654),(896,13651153631026661179442),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,14942159955973048975366),(901,15089733908562725388294),(902,15089887040847405711394),(903,3449143),(904,3514655),(905,3547451),(906,1540340479806816278),(907,120960977133715),(908,193138595101796551330933850118),(911,1031429878388105249),(912,3514649),(913,3547417),(914,3416349),(915,9150404801458388541468),(916,3383583),(919,1121530462063755417),(920,3547423),(921,14499591230488700059682),(922,9150449851754554531870),(923,14794739135668052885538),(924,14499591248083033849922),(925,3187043),(926,990912324880752787),(927,3186983),(928,16711983320),(930,14647165200672710262850),(933,1916975),(934,18611220377559431438428876180721778719),(935,9298276025712023183453),(936,3186995),(938,13651113095329869389874),(939,3383607),(941,157786428899360),(943,3547447),(944,12617964804669589348383),(945,3416379),(948,13872496542762679066649),(949,711649014735487006),(954,3547457),(955,2908467),(956,16241770610),(957,118761685926089),(958,123154966773791),(959,14942313105852063088706),(960,1035926881885814886),(961,15052993570294320398402),(963,65289410557456870878118033),(964,1032515441575152628214060523546),(965,3187027),(967,1080944184179867760),(969,8966203116541158547657),(971,3449175),(972,3514711),(974,702641815480746012),(975,2842945),(976,1292583126337929242),(978,1135043461982617785),(981,76171477310752275358351477),(985,3514721),(986,1053922586415644778),(988,1090000867430719627),(989,72844901912760708811284618),(992,11806461178465904492561),(993,1085496717980950733),(995,3579082699059637731350),(996,14430126281),(997,122408351372412926619615298),(998,56221766037669437796352171),(999,1008911880116879393),(1000,963853889651286094),(1001,133606770196510),(1002,26296202859679909463449626),(1003,3416435),(1004,3449203),(1008,11437373169657520111647),(1009,138548129792031),(1010,11585118278274758623261),(1012,837771247731761298),(1013,7708108006276379231926934898696224),(1014,76473745663674068514472104),(1017,1026919683100868776),(1018,11806208973589243494429),(1020,8929215044004330766538),(1021,9003105606939157643476),(1025,134704738697353),(1029,12765709898993713274909),(1030,5050916748228279694518374927654944),(1036,16308748318),(1039,1035907085978165279),(1042,131955892592797),(1047,684627416971264024),(1054,1121528813870096557),(1061,118210990121095),(1065,8929282601297611768013),(1066,1094495670428213395),(1079,9335137998015148032176),(1083,139104597278893),(1084,5829855740962542395422),(1100,15033172015),(1101,1117027414004408500),(1103,819735405792378934),(1105,837768498281513018),(1106,864771402066083904),(1108,80273610948686),(1109,1966314),(1110,65289853400914029070958728),(1112,981883686357368922),(1114,1008886590141939808),(1115,36574286156372784414244886),(1117,269902967976462551764787347462),(1119,11585118263981107462170),(1121,2398346975798534291481),(1122,1896079222515712050),(1123,37781108803955435071840278),(1125,11584848044704326213661),(1127,1135006073687965820),(1129,130306826453197),(1132,127558852821206),(1133,73450914556265488298115250),(1134,11806479192865622065184),(1135,76473745663674071132086487),(1136,1116998272918601785),(1137,125359158362312),(1138,76473745663681218024734920),(1139,75264598429080764441837767),(1140,1085496717511073962),(1141,1008911871862104089),(1142,8892357587952868188320),(1143,104576695600647841765384221),(1148,1884207),(1156,1008911880251703329),(1162,8265105217604838694970),(1166,8892344040316050350113),(1170,8855446079355061403737),(1175,14362001441),(1182,9335115480016877224109),(1195,123314123386405015691821122),(1203,1103514964244193426),(1207,69521647356570215791648968),(1208,3579078226246335963158),(1209,1121523314097250473),(1211,136347495292959),(1213,9298167939323516395550),(1214,100066161770543),(1215,9298167937122211668057),(1218,1085489020862537884),(1222,1031447472856350753),(1230,131957033533643),(1239,67706930240863943483523105),(1243,124806650757288),(1244,1917158),(1245,1966310),(1246,1121520016770629777),(1248,12281569311),(1249,1022612225890252600466699935773),(1250,1116998272919207993),(1253,9187573055923462873261),(1256,12618009843414642122777),(1257,777502515926371432365142917146),(1259,1094495120471548102),(1260,126453501706271),(1261,15302631641),(1262,16108011694),(1263,2629919),(1264,8892168412026620747834),(1265,11437373169657520209951),(1266,9150666047626010296409),(1267,10551947470165694996502),(1268,3449209),(1269,1697892797673570336),(1270,968361891486449817),(1271,1094503917638443206),(1272,1026940026482163865),(1273,3088737),(1274,4464634540575601393696),(1275,4464634536726706454560),(1276,1116998270905163831),(1277,2892063),(1278,13909362977973501091862),(1279,3383611),(1280,9187573043827760636039),(1281,614091710584585833374241325254),(1282,125358889926859),(1283,8855419025868775497821),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1286,8855301932278463569979),(1287,16107872400),(1288,1040450275608043655),(1289,16108011627),(1290,1008911880251637793),(1291,601707171482019217629267410998),(1292,11437526296992653131814),(1293,11806479192865622130736),(1294,29319808829440772280672285),(1295,14430052502),(1296,118211795427475),(1297,139104596893867),(1298,2629947),(1299,309514328670813196232205615135),(1300,8154325639884241059904),(1301,1121521666105204940),(1302,8412728728488691105946),(1303,1558366973212639306),(1304,2028478672963555933725056765018140),(1305,1044962122311065775),(1306,1121523864993988761),(1307,1139547611231568050),(1308,4612172460519632371744),(1309,1121530463808848073),(1310,12952387614),(1311,37783212025555599678210098),(1312,13688047119174080364604),(1313,11843354684208932642848),(1314,176478126571552),(1315,8560329705972183711912),(1316,5050916748228279694518374927663136),(1317,309521584070549411513952895005),(1318,3383643),(1319,3579082731498452025370),(1320,11621863147636018077725),(1321,2580767),(1322,1917121),(1323,1134987379708313724),(1324,1139536065151606984),(1325,1589806406616612896),(1326,1022419930287661190),(1327,37783396492986989851140125),(1328,2629943),(1329,12618117929806504124441),(1330,1135043461780512846),(1331,284752808613717738307371589654),(1332,16926990787607296603275286),(1333,9335137992517053276377),(1334,284753715345052498618726211606),(1335,3383639),(1336,3088727),(1337,15704719384),(1338,105562780467247),(1339,1139536064883155144),(1340,9150593984536427307062),(1341,1544788004408139807),(1342,3416445),(1343,75263602133733207933354120),(1344,9150593972441799458873),(1345,14315123807345938333762),(1346,16980418748),(1347,16107421726),(1348,12885827648),(1349,16107700288),(1350,1139547611231617208),(1351,1035946675981140168),(1352,34758831188952601950732314),(1353,16644915320),(1354,1094504467595583658),(1355,1139543212178546909),(1356,3416411),(1357,2842967),(1358,1139547611231748312),(1359,1860034480363323414),(1360,1085494517078286505),(1361,136904835448911),(1362,121508719665298),(1363,1026919682631098536),(1364,15436333086),(1365,15704768542),(1366,1135009371148263485),(1367,1139547609419391129),(1368,12885426223),(1369,12886327360),(1370,309514329630174497402702397472),(1371,8892357563211104788625),(1372,1966254),(1373,1080987620124303517),(1374,9335169526511208628397),(1375,8486340030308973068315),(1376,544755279439118145865691332752),(1377,16108044462),(1378,133605831188693),(1379,8670987639222433071242),(1380,128657894260832),(1381,1135030266030686301),(1382,9335174031210683383981),(1383,138554573168812),(1384,12765664863547799822362),(1385,287236849089221411937397956634),(1386,3383667),(1387,1445719259778662450),(1388,1139544862318362829),(1389,1116998273120780461),(1390,7084382987553988771984),(1391,37783211994006760236449824),(1392,37783211921949166198521888),(1393,2332704912893443004169322554933270),(1394,3039543),(1395,3121463),(1396,12618550336945597931607),(1397,1878069771875745852),(1398,9150449853955188408377),(1399,1008927827197239452),(1400,309521584070553912365539541018),(1401,9298275992726473170974),(1402,455612715245090992391564951686),(1403,9150639008432972570679),(1404,8265127720761850642528),(1405,1966127),(1406,1445688469694529562),(1407,1008911880251736097),(1408,623996742166823858302160109778),(1409,6863008486290155315225),(1410,777500098112323837167787278395),(1411,129207784136843),(1412,8892393616199057277072),(1413,1932094823784398874),(1414,1139543212648317098),(1415,111834973429807369564209202),(1416,1139543212648267957),(1417,1139544862318485724),(1418,7084369466306188484638),(1419,13651108582383788974135),(1420,9335079442422691348680),(1421,133605831123122),(1422,9150404794861318774800),(1423,2271877479334687806636249575604240),(1424,1008893187614048303),(1425,139102986403957),(1426,139104060407989),(1427,11585073225236054728730),(1428,7121204408759574691976),(1429,9298172442926029996188),(1430,37783396492986988307562525),(1431,131951999451183),(1432,37783174879836731571675161),(1433,1058469622188712090),(1434,8412728729038447386839),(1435,8855419042361449373723),(1436,7084252354570109820987),(1437,8302021236950171861131),(1438,711652309243273249),(1439,8412710711340798935190),(1440,70125667395848190443806784),(1441,1062978719373934731),(1442,139103523512508),(1443,68915893012521213693763723),(1444,1026944424662982860),(1445,7084401006900703273116),(1446,8080646800015419990166),(1447,8412688193342796292246),(1448,69823878784448976383066262),(1449,1139547609620979900),(1450,1040455773166362759),(1451,10551929459065653248025),(1452,1026944424931451080),(1453,113643639274792352479641625),(1454,1013430876934234263),(1455,58337054090517623562469515),(1456,8412728725735952531601),(1457,132506453811412),(1458,9298280542513307254996),(1459,123709555318944),(1460,123709823721632),(1461,12987052816778924843040),(1462,990912329109119178),(1463,921139219441970303187357958226),(1464,119311374540934),(1465,29319845722916825407553568),(1466,8412683683694915035271),(1467,1044962121573015718),(1468,1094498968963555482),(1469,1013430326775750810),(1470,1139544861244612796),(1471,118211594494102),(1472,106115087073334),(1473,1139544311555612853),(1474,9335137998015349203089),(1475,1139509673315147823),(1476,120410617782426),(1477,10551929440923711389721),(1478,1094498968359362743),(1479,1026944424662892697),(1480,15503794342),(1481,1099011915513651410),(1482,1292566082363932698),(1483,1121520016703504534),(1484,1053963273782313164),(1485,11806479192865420607517),(1486,36574286084320138514333728),(1487,9335174032309725266120),(1488,16107913306),(1489,1085497268139204777),(1490,3579064714900315308054),(1491,711654509138894875),(1492,3579064684661128249366),(1493,10551803340134145040406),(1494,68916704768357243251392650),(1495,711654513233231905),(1496,12765709902292852490266),(1497,29319845736440270149648410),(1498,900821639964467334),(1499,9187577559522083528914),(1500,1139539913509396685),(1501,9298140884736309698590),(1502,1441249191900184608),(1503,132506990485680),(1504,16926990841650492131721238),(1505,9187573055923462799573),(1506,1085494518957400233),(1507,10551929453568162258970),(1508,1094504467595583690),(1509,9335146994218279608473),(1510,55616491349509745386070151),(1511,8966176086696251818199),(1512,7121294492848293650486),(1513,1080944184179867727),(1514,226505905635360),(1515,1121530463809020120),(1516,1040450275608092807),(1517,136905573990601),(1518,10603585566),(1519,702604427185627167),(1520,277331515939597768003812868140),(1521,277330306866150144393750085666),(1522,12953534522),(1523,9335169527061367455956),(1524,37782916774041237999468570),(1525,133055538454729),(1526,1292583676697788442),(1527,1585333595798167584),(1528,118761685926023),(1529,1558296054712623130),(1530,8855419025868774957083),(1531,9335169527061703000269),(1532,73148535509391543813988509),(1533,1121523315976634537),(1534,8412701696994047139994),(1535,9187577560622870356153),(1536,1121523315976364201),(1537,1121529913046130869),(1538,235851754471456),(1539,1121530463808970968),(1540,972895731106177177),(1541,8966176093294126874824),(1542,1085492869622636697),(1543,1139531116678127770),(1544,1062978719844114637),(1545,1139547611231781084),(1546,37782510941152621719928854),(1547,1121523315238314134),(1548,1711502556964552764),(1549,86742604520875811462660118),(1550,1058466873409683661),(1551,9298276039463033012434),(1552,9664061471),(1553,9187514500331140169928),(1554,71032730754029767500349595),(1555,9187514494833447813320),(1556,1044962122311344342),(1557,1121530461929537689),(1558,3514715),(1559,1058466323049701515),(1560,1026942225773822109),(1561,1139544312226996437),(1562,1062978719844090060),(1563,1139544312227045589),(1564,1121521666105114777),(1565,10604380207),(1566,1139536064882999453),(1567,9298240006267967611082),(1568,132506990280809),(1569,131951864963100),(1570,262473513392659557448776220682),(1571,708168201471382084932696539167),(1572,1040449725516537879),(1573,9187573055923462873301),(1574,129758144512218),(1575,7084346957107501006992),(1576,1292568831210225696),(1577,284744042757759830836367278102),(1578,1139544860908806301),(1579,1139547610761887925),(1580,76171292834334579537576138),(1581,8929206035155875692742),(1582,9298280542513307295960),(1583,7626953570371634206016490371997718),(1584,623997044361412295409798979800),(1585,9335137998015014060236),(1586,1058466873409265803),(1587,8080538682834816122944),(1588,1072108970797933207916078432278),(1589,76171514204273961842016477),(1590,129207784546474),(1591,9298280542513911234761),(1592,73450582442805770187129014),(1593,1666456664415027250),(1594,1058466873409249419),(1595,126458670014677),(1596,1139539913106604205),(1597,8929264583050610270409),(1598,1121523865061171353),(1599,277331515939561726010775109666),(1600,1085494518957547718),(1601,1085494518957662409),(1602,11678236702),(1603,131953878229050),(1604,36574175444400737622622240),(1605,73450914551760238665187532),(1606,138555177189577),(1607,1135041812513849533),(1608,1139543211641249949),(1609,1139539913106366621),(1610,14020088512500852293692),(1611,1008927827197329564),(1612,123616834470152191827386402),(1613,11678236816),(1614,75264561580636857687212205),(1615,9335137998015148269772),(1616,1117015867454570701),(1617,851282596369686674),(1618,9335137998015349399721),(1619,132506386702548),(1620,235851754438688),(1621,1089990971155439762),(1622,1044962120431968425),(1623,1670883296013762582),(1624,1121523315305160857),(1625,12618090910408166268950),(1626,720663362091008147),(1627,9335174021314004639897),(1628,309521584070535900715876286496),(1629,27808651527886044909617183),(1630,75264561522086766345658570),(1631,626472622208501129055070486728),(1632,1139547609419415733),(1633,711631420401696798),(1634,9335174031760506552548),(1635,15705309280),(1636,1544765462204956694),(1637,1044962122311000233),(1638,9335174031211086225629),(1639,8892389117548709028058),(1640,12953190447),(1641,111611974123661),(1642,12765561280206010277917),(1643,116009685147786),(1644,15704965174),(1645,6715331001493094449206),(1646,1013428126947156118),(1647,4612122915974116933661),(1648,19647258443765338683473946),(1649,74960116147105199498666038),(1650,1094503917571096746),(1651,14020088505352482938909),(1652,37782289463144991374442527),(1653,123615100291544634567647238),(1654,11806479223652350337056),(1655,1121528813870317752),(1656,1026944424931295389),(1657,819734302320672799),(1658,7121294485151041167390),(1659,626465367804920604102992543777),(1660,309521584070535900715809177632),(1661,133605831155925),(1662,1094503917571219669),(1663,100065222246431),(1664,8043744286519219970071),(1665,131953677549598),(1666,819698566514982929),(1667,15772262570),(1668,114852565094406981989965883),(1669,100066228961334),(1670,100059853537310),(1671,819708462119526417),(1672,126035128903319903525101618),(1673,57128423418805974448898184),(1674,120960977551507),(1675,1008893188419747873),(1676,1139544860908757149),(1677,106115086336030),(1678,1121528813669064921),(1679,12987070831177367224352),(1680,9335079442422691332250),(1681,215421213946507966182341214239),(1682,5050894460773731803735194545209366),(1683,972895730300936330),(1684,9150670557827942441133),(1685,123158927048848),(1686,19647258443765338347929626),(1687,98416425255046),(1688,1026941125121343642),(1689,1094498968695120058),(1690,8966135548799832473746),(1691,1035946125889290374),(1692,1094498968963571890),(1693,73450582456316567458594962),(1694,8523413684433464967302),(1695,720663362091008139),(1696,16107962464),(1697,1040450824424702118),(1698,8412701704141543784598),(1699,601708682971479263127449272524),(1700,131951059927071),(1701,544759813427198308464242081834),(1702,111829918476942290041921591),(1703,11437499272096421175334),(1704,9298167906338033598497),(1705,128107534688406),(1706,123154966773807),(1707,76473524235186243397812378),(1708,1121528813870399654),(1709,86871082909743),(1710,12617969311018801094687),(1711,9298276039463032750258),(1712,837756402579128347),(1713,8855274911783164182555),(1714,1085496717980573866),(1715,1544764912113598486),(1716,133055739748507),(1717,810742502202261534),(1718,864790096045736000),(1719,9298276039463032791218),(1720,1966309),(1721,1040455773099180166),(1722,1094503917571063974),(1723,1094503917638443174),(1724,995415378779332754),(1725,1139539913509134509),(1726,1139539913509036205),(1727,8264979100320718872634),(1728,1139543212648366256),(1729,8301958174457740894356),(1730,8966153565944704819334),(1731,96768433111086),(1732,1139547611231781052),(1733,69823878811470572335399065),(1734,76472675437228434505547921),(1735,65289927304997658451706002),(1736,125359426797713),(1737,15906709728),(1738,626464157735231702525732356240),(1739,139104060244156),(1740,1085496717980590253),(1741,990912328102027403),(1742,8892199937224012447774),(1743,810742502202146832),(1744,1139543208487010334),(1745,15034130576),(1746,3579082717203257491488),(1747,133605830893749),(1748,66496823744058005826723980),(1749,1085494518957547689),(1750,3121495),(1751,869298093518168209),(1752,65289410719586457463455889),(1753,16175079625),(1754,869298093518282912),(1755,864778000343892001),(1756,1121528814205984944),(1757,8597223194668955984042),(1758,596758434229920705695758803117),(1759,176478126538784),(1760,4464634540575601385504),(1761,76171514204273961841918163),(1762,284752808613717738307371589657),(1763,128658296782878),(1764,1094503917571219657),(1765,3579082717203525992480),(1766,1139544862318485692),(1767,4464634531228745654297),(1768,132506251935791),(1769,1058472916629209118),(1770,1121523315976298665),(1771,131951998918686),(1772,34760233285634986286137366),(1773,1139539913106628796),(1774,12953460790),(1775,14631395466),(1776,131953609588783),(1777,7121262966551994310710),(1778,8412728727934975844506),(1779,12550004767),(1780,900812294585450633),(1781,65288783476248604570755208),(1782,1103507265045233832),(1783,837756402579759239),(1784,37783211921949165929889821),(1785,120406858768467),(1786,66496823744058005491163275),(1787,1531950),(1788,16175112368),(1789,7084252339176946802713),(1790,9150666051479267508390),(1791,12802603403636021887036),(1792,8707921672960638042284),(1793,73450951463264431780536494),(1794,136904768463029),(1795,114852565094406981922807837),(1796,9298240006267967209642),(1797,76473561092630749182853276),(1798,1116991675178483832),(1799,1026944420635943057),(1800,9150688575523980214422),(1801,6715326496793754263686),(1802,8892389116999019921579),(1803,9335169527061702738093),(1804,75264192533143952200892568),(1805,8154447287659701821638),(1806,1026919682631073959),(1807,1135041812513841332),(1808,9298249016208954138736),(1809,9150566931049000927325),(1810,7859263338288086687922),(1811,9150404784419448447030),(1812,1099011914909573335),(1813,1094495120471548039),(1814,9335169527061367193780),(1815,1044962121572728967),(1816,9335137994166656237728),(1817,7932924197298468274200),(1818,1544798451580813362),(1819,8523413693229625057414),(1820,133606770761902),(1821,1094501713648107550),(1822,1040418382992457758),(1823,9298280542513306992820),(1824,11437499272096421175318),(1825,1053941280395296874),(1826,8707655931444491026493),(1827,98967590600782),(1828,10670956561),(1829,15705358383),(1830,981870484633411611),(1831,75264524642109965081100456),(1832,1139547611231748280),(1833,1008893188151312417),(1834,66498483964537087903039633),(1835,8966144560948835467414),(1836,7969961829223145488518),(1837,11806208974138932191257),(1838,777516413555760094553181634604),(1839,41875225666782005104206695762565955729),(1840,1121498023584800846),(1841,36574249186331140179812377),(1842,66196547657538609962229900),(1843,55617266144289887205113992),(1844,76472675473257231524511897),(1845,123315045737123898500644930),(1846,1058470171944280203),(1847,1585333595798052896),(1848,10847144909444330348550),(1849,8966135553199758000274),(1850,10847144907794660253719),(1851,56825306493165181198278795),(1852,1666447868389384290),(1853,16175079629),(1854,986374640459890766),(1855,1121529912375025817),(1856,113643491624268673533354039),(1857,1396146124410241031),(1858,70126220951324129169359015),(1859,8154420235271450837128),(1860,1396146674501804054),(1861,65289853400915678606860424),(1862,1121530463808970936),(1863,9335169527061702992077),(1864,810742502202245148),(1865,1080962878159519856),(1866,9335137998015349260457),(1867,69823878811470572335341713),(1868,1139543208688459933),(1869,9187573052624927580329),(1870,111829881506892948957519927),(1871,56826044448500371395133588),(1872,616566985314505793359047762065),(1873,9298244509318241558704),(1874,76473450448211049077776560),(1875,9298212975316300472413),(1876,5111711971772808855189187672096916),(1877,193528878342176),(1878,1945623766286172220),(1879,9187500967539676381337),(1880,864778000343506977),(1881,1026919682966642856),(1882,1139543762806513837),(1883,1425487),(1884,86446239720557494717898774),(1885,1139535513248047272),(1886,10551974491763392094230),(1887,73450656238788712510881960),(1888,9150593986187843231944),(1889,1134993977180651599),(1890,128658297012282),(1891,76473745654670720771915854),(1892,711652310518341665),(1893,1116976276981882958),(1894,9298275989428407902297),(1895,1134992874514653262),(1896,869293696008462448),(1897,1008911880251097121),(1898,8486186877131357364311),(1899,105557411618847),(1900,869295894763380881),(1901,8043649714780571410522),(1902,76473450479738993033724076),(1903,9298140900131283918875),(1904,1135030266232520916),(1905,8412584596254762442891),(1906,8265123232005697019962),(1907,66498041368780108440174737),(1908,564558995374124356240726499467),(1909,8043618171432042995739),(1910,7121204408760111603852),(1911,136349106503711),(1912,8929282601847367581901),(1913,8855401009271242760281),(1914,7896044216647773003834),(1915,136349106503727),(1916,8117283551094550700171),(1917,132505379643537),(1918,132505983983792),(1919,626472622208528145703354466485),(1920,11585046203638290464813),(1921,8043618171438351753274),(1922,131956831895610),(1923,9297870667660967288857),(1924,8855148809893817745441),(1925,67706967192906584519057504),(1926,1085492869623128217),(1927,8892357587952867737753),(1928,8486484144393913065499),(1929,138554170458236),(1930,15436873824),(1931,16913318012),(1932,126453501517855),(1933,1499182),(1934,8264852999535111446559),(1935,1139543211641512124),(1936,8486484127351483146333),(1937,1080943082922958879),(1938,8412584594056007590023),(1939,36574286124867380379582496),(1940,1094495670428688586),(1941,8892357550564976009361),(1942,2535600816706162261670368614023197),(1943,9150666047630171045977),(1944,9150593984536695742522),(1945,837748700830187551),(1946,102264245534751),(1947,981871590654828571),(1948,1585320401054195729),(1949,136355549855864),(1950,9298240006262598221958),(1951,864778000075071521),(1952,8265006138415116664865),(1953,1139535512979595432),(1954,55616380669045303061651592),(1955,7748470262960195641433),(1956,68915413320603656676008073),(1957,1139544310817661106),(1958,56825306493165181198278796),(1959,8634085152670979055647),(1960,1139531116342124698),(1961,8486367051903113371681),(1962,58034269170230913495998497),(1963,15705358519),(1964,1884334),(1965,1884343),(1966,626472622208528154501192302766),(1967,74962367019223544285446278),(1968,13872496542762008059929),(1969,309519768837001462063827255318),(1970,1499239),(1971,76473450479738993235148974),(1972,15436562490),(1973,10469826588),(1974,1302574),(1975,7084401006901038776476),(1976,133605830647955),(1977,1008889889078911009),(1978,58035080944080237218766879),(1979,47153494035810483368894497),(1980,8634085138371019284511),(1981,15436611648),(1982,136355147202680),(1983,9039999095636198351046),(1984,1094498968694874259),(1985,1053963273782313099),(1986,65289853522512868277403784),(1987,9298280542513844027536),(1988,990912328639283339),(1989,1581102),(1990,12953305232),(1991,702645114417717281),(1992,1094503367077224661),(1993,684613669787197518),(1994,15704997946),(1995,309521584070553915114385768480),(1996,309521584070553915114117136413),(1997,7969961829224621981831),(1998,9187564043226314383574),(1999,1013430876867133593),(2000,1013430876934234265),(2001,15033966688),(2002,5050916748232006472816148891484312),(2003,1080980472493310064),(2004,73450877644759643230740680),(2005,65289927079803932852248712),(2006,1013430876934512797),(2007,9335169527061703041229),(2008,15705047104),(2009,6937292252650342671580691286982687),(2010,12765561280206010277919),(2011,27808651527885493341773846),(2012,864777999538044961),(2013,12886204480),(2014,15436824666),(2015,8043645194133748531233),(2016,1008911879311573025),(2017,8634085138376321482785),(2018,11677589535),(2019,1581169),(2020,9335137994166387318929),(2021,8264843959346414444571),(2022,1917102),(2023,1917087),(2024,4624844999929863632463913146220680),(2025,1302607),(2026,55312968343251016309014559),(2027,16912736380),(2028,15705260122),(2029,7505105637502890508614596360028190),(2030,16913350780),(2031,8265123235304366096417),(2032,9335174030110903435433),(2033,16913399932),(2034,1581135),(2035,136355548954703),(2036,11879669806),(2037,29319845736435318991872029),(2038,7084234306634415071249),(2039,1884319),(2040,76171182131347190468673708),(2041,1139543212648112304),(2042,131956428505167),(2043,7932964730244871307328),(2044,11677589521),(2045,284752505349182113926925770781),(2046,15827824379233628250182),(2047,12765664862997775466522),(2048,1139547609688113333),(2049,9187577559523090268385),(2050,121510666264714),(2051,8855274888140710928435),(2052,284753715308032908034016804895),(2053,1139534415279661201),(2054,105557411676206),(2055,11437499272096353927190),(2056,1139534415279677597),(2057,119860459298963),(2058,1085496717980942541),(2059,9187564043226314358984),(2060,792349332072929274772731658272),(2061,128657893679200),(2062,9187577554025263595719),(2063,1139536065151049873),(2064,1860035030454755350),(2065,981886983951990811),(2066,1094498968694907027),(2067,9150666030035837517881),(2068,1139543212648317146),(2069,626470506219350394582536347824),(2070,1135043461982658740),(2071,96718677800160054364004384),(2072,64986551913254707258335368),(2073,564565645203929936007949082760),(2074,1135026959375114318),(2075,1139544311152943261),(2076,16644882552),(2077,42041764556798808640669956646861496499),(2078,8486322015906839584791),(2079,9187523509180333392056),(2080,1121514518809354390),(2081,75264598447103409489789108),(2082,9187573052624592257192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a077c0ef1c65 0x35aa719cc3d1e3e 0x242278fc2b9057e 0x5146f25047879a) (w 0x28c62338a30a093 0x4f2344c4890d11 0xbc06b413d816e 0x36442468824a097)) (q (w 0x413e2418b49209b 0x21fc428828d1735 0x276c1b28d6aa0a3 0x1f4c1ae86011396) (w 0x196c78d43659116 0xd946358d028fa7 0x41421b2c88b14b2 0x272e43f882d06b2))) (q (q (w 0x202401682a51495 0x362c74b83d7031e 0xa961e5887f1116 0x187c104877705d5) (w 0x151c2a2867f0132 0x221c24c8fdb14be 0xa944424099912a 0x177444383550132)) (q (w 0x1fdc56a8a4d064a 0x21fc1d48895192a 0x123444840998796 0xf9c1f48671097a) (w 0x27a44e580990d92 0x325440087fd0eea 0xf2c43f83a915e6 0x26644a889710a2)))) (q (q (q (w 0xf5c152c6610059 0xd9404c88931c76 0x222c5ac8a5919e2 0x71455540998ac2) (w 0xbae1728b2c838b 0xbac43e83d31909 0x33c4428809910f6 0x22544498b59110e)) (q (w 0x225c54381c518d6 0x373a04cc88b14b2 0x26455441c58932 0xd9626d8b628133) (w 0x20ea1f3c3d31d89 0x329c63144bd8cc6 0x160c2ca85911372 0x151e3cf85488a8b))) (q (q (w 0x24d22a2c5451375 0x222c4338195079a 0x407c146461f8b32 0x187e30f8599079a) (w 0x166430f83cd1b6d 0x2e7c228461f9936 0x19c610281fd0882 0xc6608d83190229)) (q (w 0x21623bbc65f10d5 0x29623cfc125174e 0x1e7c48b47fd926a 0x2fb40c2479f9c9a) (w 0x224e3528246910b 0x24b23bbc77710bd 0x24c24e5c85f073a 0x203a525c83f069a))))) (q (q (q (q (w 0x390a596c8f3033e 0x224c3f64b9f8cbe 0x329e1608e9497db 0x24c44c78f61107d) (w 0x654436496d92da 0x13fc68f4d039122 0x2cf659e892c9b17 0x12646598a9b19a9)) (q (w 0x209c80f899e9537 0x69c0d581af109a 0x146c248279366 0x31be33d8c6e9367) (w 0x36e249ec6471279 0xc5c3f64cd588e6 0x28454688930e82 0x1fb62e28f708e83))) (q (q (w 0x2bf61ce8afd055d 0x3616252852109ed 0x10846e48d270719 0x33ec72c4d278b8a) (w 0x132271dc4a51636 0x1f0c80a44c98b36 0x2be05786d89c9b 0x222272cc1a710c9)) (q (w 0x327a74bc8fd0faa 0xf4c4874f619d1e 0x41463db85b49fb7 0x31c3af8e411fb5) (w 0x23cc49f851720a2 0x20dc2d588eb138a 0x23ac28b85b49fb7 0x1d7c74448eb8b56)))) (q (q (q (w 0x3f6c01688eb0f6e 0x23cc49f8837018e 0x39445248eb938a 0x12245ac4e8981ba) (w 0x1d0614187409fb7 0x304631f8c1118c5 0x35646dc82391c9d 0x112612484488473)) (q (w 0x24ec411819f1121 0x2cb6596887aa0a7 0x24d44098c0d1fd9 0x201440e8c0c9fdb) (w 0x20767f6819b033e 0x3ed624c86c51f69 0x105a7f6c6991a99 0x155267eccfd1b92))) (q (q (w 0x12bc2488d2b08e2 0x37c0c65055888a 0x2fc18e8174a0af 0x152a05fc00900aa) (w 0x45218ec4990266 0x2d5c4245059899a 0x279a5abc891166e 0x39124efc5fb13be)) (q (w 0x39161f683e90546 0x219a82cc4d320b1 0x24d649a888b032a 0x2474621cc4310bd) (w 0x217a48ec3df15fe 0x19bc51c505b8cb2 0x328c2e586928cdf 0x34f42788d348b97)))))) (q (q (q (q (q (w 0x10dc7bf8c829473 0x28ac5e18c07082e 0x35627bfcdf919aa 0x17ba82ece1d136e) (w 0x12945474e859d0a 0x14945b1848720bf 0x103428f905ea0c3 0x1dee3bd8a8ea0bf)) (q (w 0x13ca831c1bb1a7d 0xeec006501da03a 0x239c2795065876e 0x31c2473ca2b082e) (w 0x13f2833c4f30bce 0x1a3c34985e7014e 0x419c2f39024a0d3 0x419e83486cf09e6))) (q (q (w 0x1d3a76aced5132d 0x23b2834c5611622 0xf4c1b5506b811e 0x121c5ac8f0e86d7) (w 0x41b604780209e1f 0x41be1d9864d0df1 0xcc21b5c36b0ef1 0x3a94589477986a6)) (q (w 0x41ce30088d8a0e3 0x32b283acdbf11b9 0xf5c46a42438486 0x4ac42d48d58796) (w 0x41de32c8848995b 0x210c5b190799076 0x41f61e98834a0f7 0x20d283dc51d20f5)))) (q (q (q (w 0xea41d188370792 0x41fe036882c8753 0xdac34b84af1609 0x42060378830960b) (w 0x41fa841c3d71389 0x12f44225085837a 0x3d967b28844897b 0x20b2842d0851055)) (q (w 0x2e6c0368837038e 0x41fa5cdc18f0eea 0x1234402883b038e 0x20dc8418df0838f) (w 0x15b40c78699038e 0x4204427884d06d6 0x421424688051076 0x71e24688051076))) (q (q (w 0x235407781ab1755 0xbac40088330e62 0xb483e80c31c0e 0x133c41584f70cce) (w 0x21340e388ed0b26 0x210c5b1907b1076 0x213c1b5848d100a 0x2e6c1d48eac81df)) (q (w 0x201441d90850ada 0x41ec2df884f091a 0x301c63083450d2e 0x12f442180ef19de) (w 0x1c5c41740efa0f6 0x128c27b8bf11f12 0x41ec077883f16b2 0x1204243884316c6))))) (q (q (q (q (w 0x2d748128d8e81df 0x17146998b8d158a 0x3bc25284f714e6 0x41ec42184bd16c6) (w 0x71e2c1823481df 0x40ec053833f05f9 0x3d2c252823709ee 0x71e0e38b630902)) (q (w 0xcfe83d884301de 0x2c4458981891c21 0x86483f865f108e 0x150c63d8a5916c6) (w 0xcfc42180ef1c62 0x62683d84bd1076 0x13dc5f880a5105d 0x12042518c0f1f12))) (q (q (w 0x41ec421858316c6 0x62441f40ef81de 0x3be077848d100a 0x16fa0c4c6591075) (w 0x3bc83c433f8b32 0x17143e18c8a81df 0x20c4333883a8753 0xdaa417c3db1057)) (q (w 0x2d7620c88319aea 0x2a0a078c56701e1 0x3be22b1c5630aca 0xe241b540bf817e) (w 0x21044178ec88713 0xb941458d4e905f 0x20ae1e6882a8517 0x2f3a5c6cd3906d5)))) (q (q (q (w 0x14bc1b54b9b99fa 0x38c41fe88ec8a5f 0x38c42c18a6a87fb 0x2f3e1e7888e94d7) (w 0x37b269ccf0d1c61 0x31c07745db8bb6 0x363e2c185589aeb 0x365a34ac69506d5)) (q (w 0x3ea41b54d97977e 0x1ee1df807a9bdb 0xdaa6f8c3c91c01 0x35d41fb4a37946e) (w 0x26ce4d9836a9aeb 0x36dc544848d1275 0x65448e4ead95fe 0x24b248eca871d5a))) (q (q (w 0x2640494bdf97be 0x24d66db8935090e 0x36dc57f848d1239 0x35481087ac923b) (w 0x2a6453e86189d93 0x256467489128c33 0x15f2674c07912d6 0x20da2bec0cb105e)) (q (w 0x6dc0074f0d905e 0x3dd478f4f4b914a 0x24ea78fc2b9057e 0x2cc442f4b5796ae) (w 0x25ac41d88f71226 0x37a408b4b319106 0x7fc6f580bb0886 0x20240cd88049bd3))))))) (q (q (q (q (q (q (w 0x6c40cf882c900b 0x333c6054805900a 0x4cc45f48098b8a 0x2c043578b92917f) (w 0xb941a380429eeb 0x11fc5d24043845e 0x142e064850b174b 0x1aa254aca9506d5)) (q (w 0xf3c4484fa98b8a 0x334416a8afaa043 0x299481a85b699a3 0x21e643c8894a077) (w 0xdaa257c4af06d5 0xbcc1b542f185e2 0xbd617a836a85e7 0xdaa357c6af06d5))) (q (q (w 0x1a441b546ad8d5a 0x1a3e347836a8d23 0xdaa349c69306d5 0x19ec35c45c58b8a) (w 0x1af633d86bc8d73 0x170a35fc67b0d7d 0x1a1c1b545c38cf6 0x12ee33d84ba8d0f)) (q (w 0xdaa352c6a506d5 0x12941b546ab8d56 0x12a6254836a894b 0xdaa256c4ad06d5) (w 0x12cc1b544b5896a 0xc0e33d83028967 0xdaa353c6a706d5 0xbe41b542fb85f6)))) (q (q (q (w 0x1ee633d87b885f3 0x226a2e4c67b0b91 0x19ec5b2489b8cf6 0x2de65bc836a96cb) (w 0xdaa60fcc1f06d5 0x30dc1b54c139826 0x2c06580836a986f 0x316a5f3c67b17cd)) (q (w 0x2f0c1b54c5b8cf6 0x312e625836a9787 0xdaa23dc47b06d5 0x27bc1b547938f26) (w 0x2f2e5e5836a93df 0xdaa21ac43506d5 0x2c6c1b54ac5958a 0x30ce619836a9637))) (q (q (w 0xdaa630c67b18c1 0x2f241b5433b8676 0x31ee33d8c7a9793 0x117a4ebc9d706d5) (w 0x237c1b5445f8cf6 0x1fe633d87f891bf 0x2faa646c67b1919 0x1fec1b54beb8cf6)) (q (w 0x214e33d88528ff7 0x2fda65fc67b197d 0x280c1b54bf78cf6 0x33ee67d836a9407) (w 0xdaa65ec67b1979 0x34ec1b5485590aa 0x1846308836a9a77 0xdaa62ccc5906d5))))) (q (q (q (q (w 0x19ec6474d579aae 0x285e50b836a991f 0x1bba62ec67b18b9 0x322c1b546ef8cf6) (w 0x1aee33d86ba9917 0xdaa6b4c67b1ad1 0x369c1b54bff97fe 0x37266e4836a9b4f)) (q (w 0xdaa6b7cd6f06d5 0x302c1b54d5f9abe 0x38ae715836a9817 0x385a714ce2906d5) (w 0x19ec7104e178cf6 0x1eae33d87aa9c43 0xdaa6c4cd8906d5 0x19ec7164d339a66))) (q (q (w 0x3946728836a9c5b 0xdaa69acd3506d5 0x12e41b5404b8096 0x10ee21d836a8973) (w 0xdaa222c44506d5 0x2841b54e579cae 0x2a36546836a8143 0xdaa701ce0306d5)) (q (w 0x300c1b54b839706 0x39ce739836a9807 0xdaa202c40506d5 0x3a6c1b54ce599ca) (w 0x206640c836a9d37 0x384271cce3906d5 0x2e4c1b54e118cf6 0x3bfe33d8efe9727)))) (q (q (q (w 0x3bc275ac67b1d69 0x3e041b54ef18cf6 0xe4e1c9836a9f03 0x3d727c3c67b1f0d) (w 0x19ec7474f5d8cf6 0x3d7e7af836a9d1f 0xdaa2dcc67b0b71 0x8d41b54f719ee2)) (q (w 0x31c6638836a846b 0xdaa7c8cf9106d5 0x270c1b54f299e52 0x351e6a3836a9387) (w 0x2992346c68d06d5 0x19ec1b84a658cf6 0x370e33d8dc286e3 0x3eba64ec67b1939))) (q (q (w 0x3afc1b54faf8cf6 0x2a7654e836a9d7f 0xdaa666cccd06d5 0x19ec70f48e591ca) (w 0x236e46d836a9c3f 0xdaa6bbcd7706d5 0xd741b5468b8d16 0x38fe33d8e3e86bb)) (q (w 0x32aa3c4c78906d5 0x19ec2984cab8cf6 0x2806500836a8a63 0xdaa4b3c67b12cd) (w 0x2b341b542838506 0x2fb65f6836a959b 0xdaa821d04306d5 0x1aa41b55037a06e)))))) (q (q (q (q (q (w 0x274e33d89d28d53 0xdaa449c89306d5 0x40941b5406580ca 0x4116822836aa04b) (w 0xdaa264c4c906d5 0x19ec6354d279a4e 0x1fb63f6836a98d7 0xdaa67eccfd06d5)) (q (w 0x239c1b545cb8b96 0x28e651c836a91cf 0xdaa830d06106d5 0x38ec1b547418e82) (w 0x16962d2836a9c77 0xdaa6c2cd8506d5 0x3dfc1b55055a0aa 0x2be057836a9eff))) (q (q (w 0x3d8282fd05f06d5 0x419c1b54f618cf6 0x2fe633d8bf8a0cf 0xdaa29dc53b06d5) (w 0x71c1b545418a82 0xea61d4836a838f 0xdaa5cdcb9b06d5 0x114c1b54e7f9cfe)) (q (w 0x2026404836a88a7 0xdaa7bacf7506d5 0x19ec81d436b9f52 0x2c7658e88128cf7) (w 0x248a7d4cfdb0125 0x6d40d94fdb941a 0x10547128e1c8367 0xd3c7cc44158976)))) (q (q (q (w 0x22ac30089b89c4b 0xe8c30e83809f33 0x2a30ec12b0ada 0x1f9215cc2bf0572) (w 0x1d5c72042bf94a2 0x29467ca87e58eda 0x1be437b864b0d6d 0x55c0ba46b7840e)) (q (w 0x7646ba503b813e 0x20be0da882ea0f7 0x248c83ec6591225 0x21ac0cb888ea0ff) (w 0xefc376835ea103 0x420e0cb8d1a8ddb 0x1fe25b6cb6d0ff1 0x1fe2842c41108aa))) (q (q (w 0x421e20884550b16 0x1b92844d01f101d 0x28c634c8c951462 0x23da6eecddd07f1) (w 0xdcc6ee4e499c92 0x6740d1883311e6 0x1b94137870ca117 0x42360b4808c8e1b)) (q (w 0x423e0ce81b51a19 0x215c0d381911a19 0x423c47e85992123 0x422447e50939066) (w 0x24040d781ab2113 0x65c0c99088a12b 0x42544798d1b1202 0x23f2844d0931a37))))) (q (q (q (q (w 0x422442b85991a1e 0x23447e48de09a1f 0x35a468c90107b6 0x37741b4835f1bc6) (w 0x23441d888f3077e 0x1664687880f0066 0x424c8448857187a 0x35a468c18f1202)) (q (w 0xd7c6f18d0f8216 0xefc6ee83690dda 0x23440c783b111e6 0x168a376c901203e) (w 0x378605e88f70ae6 0x8fc08950899202 0xf041e180e105d2 0x23484481791df2))) (q (q (w 0x5945a281bea127 0x3840c68cdb02c2 0x2d16480909300aa 0x336c6c68e6905d1) (w 0x1bb45a2802f0062 0x215a376c8d1031e 0x20ca376c6ed1a36 0x402a5a2c6ed2122)) (q (w 0x23cc0da88fd04b2 0x2d143768833079e 0x23f403d88f29a37 0x346c43d819d0336) (w 0x24043768833168a 0x4346c1407b831e 0x23f42df8ddd171e 0x6640d083bf1066)))) (q (q (q (w 0x63c480887b165a 0x392403d880f11a2 0x3432376c07b101e 0x1bb442b81930356) (w 0x23f203dc07b101e 0x23da376c8572106 0x203c24688d18b46 0x215c3768193165b)) (q (w 0x2cb2376c3cf10f6 0x23cc0d788fd0356 0x111a376c8570dda 0xec2596c41109ba) (w 0xfe444f88f320ae 0x63c0b48161016e 0x4725a2c6ed00aa 0x21c0c78b4504b2))) (q (q (w 0x2e3c7458d90810f 0x63c4808475010e 0xedc6f140878dda 0xec477c80e0968b) (w 0x276c0458b4511e6 0x63c480811d0226 0x2347078de10dda 0x1bb40c78901010e)) (q (w 0x2342b982d8810f 0x2d16055869285b3 0x2dc0b09057113d 0x9640c780e1022a) (w 0x3642686c6ed00aa 0x383c1d84d1b817a 0x16c1af88f31a1a 0x343604386ed1202)))))))) (q (q (q (q (q (q (q (w 0xc5c174823f0119 0x1a242c98adb02f2 0x360e376818f1202 0x3d341e3c27b078d) (w 0x4e404683d50372 0xf7c6c183b101c2 0x964376807b031e 0x6e604380ff1a1a)) (q (w 0x63c1b48de30119 0x3d3413d82d89b07 0xec406f8cdb07b6 0x23cc0dc808d1b22) (w 0x63c48080ff1b06 0x21e68680870dda 0x63c04390890229 0x1bb2043c6ed04b2))) (q (q (w 0x238a0dcc9011c1e 0x240434985cb0d4e 0x36b465942d99946 0x1b644858ce3192a) (w 0x23ec6bc82d90dde 0x6477c85611862 0x3f407180e101b6 0x6340618107020a)) (q (w 0xeb447983b119b6 0x63c480839717a2 0xcc376807b121a 0x23f40438031005e) (w 0x39dc07042d98372 0x63c66d818d01fa 0xb64043802f0dda 0x23cc0828ddc81c3)))) (q (q (q (w 0x63c0dc80e10762 0x1b2a1d6c08705b2 0x13dc53c85af13e6 0x35a47138117068a) (w 0x242c03d890d04b2 0x23f4070887b2116 0x5bc1d685610372 0x172e0c782d90dda)) (q (w 0x1a4c52e80ab0fd1 0x11c420b84db158a 0x14f2471c6ed1202 0x153c47181d5165a) (w 0x63c376816f1202 0xc401785cb046a 0x63c47e887b2116 0x3841d888f305b2))) (q (q (w 0x24043768c310372 0x7561d680870066 0x17402d835f088d 0x1bb40c7890103aa) (w 0x6e407083b111e6 0x378c1fc41d5875a 0x1bb40c780bb0216 0x2041af83f8875b)) (q (w 0xeb40ea817900b6 0xb6407083b111e6 0x1bb40c780870372 0x2342070cb810103) (w 0x23cc0db88fd181a 0x203c376890101c2 0x346c08a40818102 0x342a070c05d171e))))) (q (q (q (q (w 0x203c0cc887b0362 0x24042df8cf10912 0x20441986ed031e 0x423c47e41b184b2) (w 0x20604088330362 0x6c648082592099 0x34120dcc39707d1 0x23dc0d8880f00de)) (q (w 0x240c32b890680df 0x7562c282348363 0x1dda16cc3d3148d 0x3a921afcfd90ad2) (w 0xeb61418d8904f6 0x6b4793834f14e9 0x6477b8d55005a 0xb437a8697088a))) (q (q (w 0xb3416582bb04f6 0x15843268325177e 0x81453b85830b1e 0x14f613d8abc8763) (w 0x172e32683b10df2 0x646638dc11525 0x34ac2fa81ad1e52 0x2efc33c857316c6)) (q (w 0x9dc34b85cb152a 0x324443b83bd04f6 0x81419283b10df2 0x8141d6864d1866) (w 0xaec7fc43ad8c9a 0xb433383388763 0x29dc5df82bb13b6 0x15722e5c64d040a)))) (q (q (q (w 0x2c344dc455d823e 0x1be441e82770b92 0x172e2e583ad0c9a 0xeb42e5853d1c2d) (w 0x2f9c2688b988caf 0x3a3c1028a7710ee 0x385c13d864d177e 0x36f2376c3ad0b96)) (q (w 0x9ec37686570c9a 0x1dde1d685cb1c2e 0x172c70b83b307b9 0xeb475a83250eee) (w 0x1db40ad89269067 0x11b45598e45173a 0x61c0c58a6b022e 0xde44198d21023e))) (q (q (w 0x3ad40fe83250406 0x3d8414083b3072e 0x134426f869704ee 0x41c45df8e8f082e) (w 0x9ec10286ed0c9a 0x1ddc1d685cb1c2e 0xb433388e082b7 0x1f3a0c5c325030f)) (q (w 0x63c53587cf8cce 0xb4279818b02b6 0x41c420b84d10eee 0x1bb43178f610bce) (w 0x9dc32b8bbf0cf2 0x3a3c70b83c304f6 0x8141d68eb50b96 0x2b94720415b8c9a)))))) (q (q (q (q (q (w 0x30c7ec8f951a9a 0x80c1bc8019022e 0x25b20c5c1fd064a 0x1d5c3cc87e71966) (w 0x11b42be8e410eba 0x640c7818b1e82 0xaec7e6418b864a 0xeb61e18aee86f3)) (q (w 0x38c475a815b0315 0x2f9a0c5c18f040a 0x10343268e17075a 0x6b22bec15b075b) (w 0x1af420b8337090a 0x3ad432682050406 0x24fc41388708b97 0xcdc7e78afe8caf))) (q (q (w 0x15f42e584df066f 0x38c475a864d0316 0xcda0c5c18f040a 0x8147188eb50c9a) (w 0xeb40c58697031e 0x63c0ad82051c62 0xcde1e18e168317 0x226c43b820513b5)) (q (w 0x38b20c5c2030316 0xb21d6c2030766 0xa84718857d8f9e 0x18bc68385e9193e) (w 0x9ec13b8d81157a 0x8140c58e170786 0x19341d6818f1d6a 0x172e15d8eb68317)))) (q (q (q (w 0x365a376c2cb1f82 0x1bb637687778c9a 0x209e32682cb1b2d 0x1bb637682cd0eed) (w 0x1bb23bbc595082d 0x81437a86ab16c6 0x2d8a376c18b0c9a 0x20ce3268205186e)) (q (w 0x24741ed802d0f9e 0x62c37683c3077a 0x15f61ed857c8317 0xff41de83c315fe) (w 0x1be2376c18f040a 0x1bb43268e17046a 0x61a0c5c15b0316 0xc94413818b07b6))) (q (q (w 0x68c4378fb0830f 0x81450a8735059a 0xc94413818b1502 0x209c4fc8d39030e) (w 0x61e0c5818f040a 0x195c57f834f1f75 0xf0c0c782051a72 0x61c0c583bd13f2)) (q (w 0xf0c1b0857c830f 0x2a5c010418b830e 0x62c57f4657831e 0xd8410283c30cae) (w 0x36e44dc418b830e 0x6b416686ed90de 0x61c1b0818b040a 0x30f464847358c9a))))) (q (q (q (q (w 0x3db2471c2050916 0x172c376496d8cc2 0x32442ce8c390672 0x193410281b51e1a) (w 0x61c1b087350316 0xce41d886ec8b97 0x8141d8c59d1872 0x172c0d98f0d1026)) (q (w 0x62c1b0873511c6 0x24e20d9c1870c9a 0x172c0d98c9312da 0xd8439a88e3142a) (w 0xec464841b3830e 0x6cc40d89331ee6 0xd84102873511c6 0x195c0c3864d0316))) (q (q (w 0x393a0c5c205030e 0x6ce0fe8db90576 0x36242e48c111371 0x377a1d8c3c30c9a) (w 0x2e4413f82230006 0x6cc61e82bb0b86 0x7f419283b11b72 0x19346c4815b040a)) (q (w 0x32021d8cc910786 0xec419b45cb886e 0xec615d802c866f 0x23e21bcc3791d31) (w 0xaec759802d152a 0x7f4101837910de 0x19341e18337040a 0xde61de8826866f)))) (q (q (q (w 0x246448a8a1d10f9 0xc9400c8859122e 0x4662248118877b 0x195e3f08d4f10f9) (w 0x4ac3fa839d04d9 0x262443589391242 0x1cd62fa86cc8ddb 0x37da40dc2bb0549)) (q (w 0x209e48f8d7b1c96 0x19940168d9907cd 0x26e21f3c5c9104e 0x209e332802d1b32) (w 0x26fc33c86171f31 0xd2c1a782a307ca 0x1db43fa83eb068e 0x2c9c3b289ff0fb2))) (q (q (w 0x24dc45c89a3073a 0x1b7c4138f1110d2 0xcdc0c5864d04c2 0xb942e4815b06f2) (w 0x32b449843e787ce 0x11dc4c286f8904f 0x8140d9883d0b86 0x16cc48c44778c9a)) (q (w 0x1a5c3798561152e 0x1dcc4f487b30d92 0x2bb448783e90ee2 0x238e33c85f5124e) (w 0x16cc48acfcb1301 0x1dcc4ff87b3164e 0x4ac14249378eda 0x4064498885b0b66))))))) (q (q (q (q (q (q (w 0x263a142c93707d2 0x209c393834f0256 0x16cc3db8713164e 0x2a5c19282851502) (w 0xe5c13d88e30ac2 0xcdc23b83ad1c2e 0x62c1bc83e702b6 0x4ae19282050c9a)) (q (w 0x24b4142c9eb0d91 0x1b2249bc8e112d2 0x27a40368eef163a 0x368479b8b270eca) (w 0x24dc333802d07b6 0x238c33c85f5091a 0xeb470b839704f6 0xf9c0ad833708ee))) (q (q (w 0x814326818b06f2 0x4ac43b8697064a 0x1d942e088c4930b 0x3cdc7a78b2718c6) (w 0x199c01683db1b42 0xe5c13d88e305ca 0x62c1bc83ad1c2e 0x11dc5fb864d040a)) (q (w 0xc940ad833707ce 0x261409588770d2e 0x4ac43b8697126e 0xe5c13d86790bea) (w 0xc941f384771c2e 0xcdc0c5815b0c9a 0xd3c142412b86f2 0x3bf43318338850b)))) (q (q (q (w 0xa147d843398506 0x17d41bc818b1526 0x365c13b8a950cf2 0xeb6095864d157a) (w 0x1504566901305f9 0x11c405785a10b8e 0x36e414186a513b6 0x8141018325075a)) (q (w 0x4ac19b815b0c9a 0x136c64b40af86f6 0xcdc0ad82838dea 0x1934057827b0df2) (w 0x9ec6208284815f 0x193483786f9124e 0x206c62043ad8316 0xf9e4938921050a))) (q (q (w 0x19341f383b30505 0xeb419b818b02b6 0x2e4c29e43e7815e 0x168435584cf1b9a) (w 0x56c1d683e708e2 0xeb6057812b066e 0x243c1d982830df1 0xcdc0ad864d075a)) (q (w 0x247a141c0af06f2 0x20f41d9827b0672 0x2bc1418d89075b 0x372a057c12b0c9a) (w 0x243c48c83ad15da 0x3a0441342838766 0x2a4c38989e906fe 0xa0c2d987b70f62))))) (q (q (q (q (w 0xb740c583790ac2 0x19e42fa84cf0d26 0x8d400c8a23152a 0xcdc23885a1157a) (w 0x1934379813504f6 0x4ac057869702b6 0x25b44cc43ad864a 0xeb454089151d2e)) (q (w 0x2af454a82350032 0x1684267869305ba 0xa0c13d8a2308e2 0x1bcc2b0833702b6) (w 0x2bc34b81350c9a 0xc940c583790256 0x40641a28a8c875b 0x21944e1876d13b6))) (q (q (w 0x158414182051302 0x4d41d9864d0de6 0x261c4e18bd48767 0x20f41d9833910d2) (w 0x158413d8283075a 0x2bc34b86f3026a 0x62c0ad864d064a 0x20cc0958379066e)) (q (w 0xd9437a40af8256 0x2bc1cb82050df2 0x1bd426d8c970c9a 0xcdc05783970df2) (w 0x1ba2057c64d02b6 0x1ce439983a10c76 0x10bc00f841f0f0a 0x39d4196401f845a)))) (q (q (q (w 0x3de4555412b865e 0x15ca0c5ced3026b 0x166c116ca15131a 0xb546fc85728507) (w 0xda41b7800c866f 0x2945428339888e 0x394c02f80b702de 0xefc03d8187066e)) (q (w 0x167414183cb06c2 0xa0e004818f0b36 0x2654445819710cd 0xd967da8692866f) (w 0x2a443083c910b2 0x240028d2f01ba 0xce21bcc36110e2 0x161c43183790172))) (q (q (w 0xde62b0857309b6 0x24bc1e483650779 0x267c19c8d2f01ba 0x133c26d85871302) (w 0xde42b981970172 0xcdc00285611e3a 0x240c78d17090a 0xf2c03d8361030e)) (q (w 0x1a4a1b2c28315fe 0xf241de85091536 0x30c69780dd125e 0x136c2c38339110e) (w 0x6a42b980b9099e 0xd9433b888910a2 0x1ec0c38337090a 0x2bfc68b83cb06c2)))))) (q (q (q (q (q (w 0x63c00280090506 0xbc08e40b98ac2 0xdbc00542839e4a 0xee47a4433986d2) (w 0x1dac19c83f9023a 0x15cc26a84dd0506 0xcdc05c88890352 0x61c0c78d1705aa)) (q (w 0x2bfc1e5807b06c2 0x2c124811c86cb 0x2a941dc8efd0cf2 0xde619c83f90de2) (w 0xeb645a81970f39 0xde41d6802f00c1 0x1ec0c383651e3a 0xcdc1e5836105aa))) (q (q (w 0x2e40c78aff1a2e 0x3c9433087b480c3 0xf3443783f9005a 0x684007433785aa) (w 0xb441fc400f916a 0x2ec0078f25000e 0x55c19b805f02de 0x16742c780b9031e)) (q (w 0x61c03083c9077e 0x3e1e5807b06c2 0x47411a843d18b5 0x2ec22380f513e2) (w 0xde420b82d10016 0x63c00780030672 0x16742c7859b0172 0x1ec1b0818700c2)))) (q (q (q (w 0x3f24729400f8796 0x3e007805f80c2 0x3c0abc5731429 0x55a007c0610b36) (w 0x37a20abc0610b36 0xcde16a8d9d06d2 0xde41fc8f250ed5 0xd9421f833686cb)) (q (w 0xefc02f807b030e 0x105c0ab83cb06c2 0x166c05c818f001e 0x2a12007c0610b3a) (w 0x3c4ca871f077e 0xe34446400f80c2 0x88a02fc20b041e 0x375c51e40619b6a))) (q (q (w 0x1861e5806080f7 0x266a05cc4391a85 0x3c48481579f8e 0x2eba0c3c17b0b32) (w 0x5ec78e820f8912 0xcde0bd8f1d14b2 0xcdc421819110cd 0x6440ce81868323)) (q (w 0x61c32d8848830f 0x24241e6802d001e 0x61e0bd81910b32 0x6462cc83cf001d) (w 0x644810865b1479 0x3eec4844191830e 0x3f4c4ad43378b32 0x3c3419b81b506cb))))) (q (q (q (q (w 0x6462cc81911212 0x24ca19bc1b51cb1 0xcde78683371bf6 0x1ff40d284891025) (w 0x64419b885b106e 0x210c0d3886686f3 0xde47c783371b22 0xde60c883370b22)) (q (w 0x83c04c43ad879e 0x83e0c88187075a 0xf3c0d4c1a91111 0xde40c38191041e) (w 0x6b41e78d16830f 0x367c0d58e908323 0xf6c55c41ab9ada 0x83e3bb8487035b))) (q (q (w 0x6442c881ab0402 0x81c10741ab879e 0x6ae0c881ab0b22 0x16440d58205041d) (w 0x187c0c841ab8322 0x19647d341918356 0x164480f895f091a 0x6440c384890b2a)) (q (w 0x55e0cb81568323 0x1ec0ab8fc710d9 0x1ee0c8800f15fe 0x29da0abcd8f19ed) (w 0x395a0c8c901088a 0x34ec5c68f71014e 0x241432e89028357 0x234c1c58b88841f)))) (q (q (q (w 0x14945a48c1f0b02 0xde667d8b8d095e 0x6ac5c6868b1c51 0x30bc107438b9202) (w 0x28ac7158d47113e 0x2e3417d84af1712 0x16a217dc9010356 0x307c17d814508e2)) (q (w 0x16ac48081ab095e 0x17dc59f4145958a 0x5142d8858b0f6e 0x38ac27f837911fa) (w 0x53c0a58a1710f6 0x24040d584af0102 0x64460f41458ac2 0x52e2578ac505f6))) (q (q (w 0xe2c0a5811f0289 0x52e08f8ba8828b 0x23dc0a7c6631205 0x33640a285c50323) (w 0x24047d48cf2828b 0xde604085b485f7 0x18fc61985cb082d 0x302a1c5c5c50f86)) (q (w 0x1b1c60f85f5081a 0x12545c986970716 0x1ec453789e909ca 0x242c53c83790f5a) (w 0x6448085c520e6 0x17ea1bcc5ab028a 0xde40a743ad868a 0x28ea1bcc659120e))))))))) (q (q (q (q (q (q (q (q (w 0x18fc25c86a5087e 0xde417d88fc8767 0xbee0a2817b0a36 0x176c0028d991a79) (w 0x12a458d8b931a6a 0x168c3e18603082e 0x171441889ef047a 0xbec20c841d1206)) (q (w 0xbee0a280191202 0x1b642d98345080d 0x9121bcc5611dfa 0x23fc3e58e270f8a) (w 0x3352122c90b11ea 0x1b4c44d43b9858e 0x244c6778c86877b 0xb941a28aed1ed2))) (q (q (w 0x1f421f3c3330662 0x1a646e744078cb2 0x27547318928883b 0x3fb220fc90d109e) (w 0x3ddc452442f9482 0x1d8c1be8f94888b 0x1f6a23bc3330eb2 0xb946b344b9980a)) (q (w 0x137627f82591966 0x139666385091525 0x417229ec7d112b5 0xaec6778c070636) (w 0x3f8470c42bb8582 0x16063a7899e8a83 0x22ac1608b9f1c8d 0x16461a783e88b0f)))) (q (q (q (w 0x166e80b8f9d18dd 0x16865568b391281 0x257a2e5ca430b21 0x123416b45f78cc6) (w 0x80610282011bf2 0xb4100865b1359 0x17dc2f789a48403 0x30222ebc5d70baa)) (q (w 0x18bc2c345f78a4e 0x8046b88df90532 0x8142ea82070bae 0x199c4af42018bb2) (w 0xb1c2484207805a 0x804209840f1bf2 0x14246444201840e 0x8046b84207869e))) (q (q (w 0x17541e68df08403 0x26a410085d9040a 0xa941e68200840b 0x81680f8201840a) (w 0x1b3214ccf551169 0x34b2207c4e714e2 0x4cc3d04413823e 0x406c4cb45d593ce)) (q (w 0x12402681708baf 0x1360e48df48093 0x17522ecc1a31275 0xa9c1f5461f8896) (w 0x18be4bf89d4854f 0x16862d08aad121d 0x5c231dca7b09cd 0x23ac43f468b8396))))) (q (q (q (q (w 0x1bc61e989108da7 0x1260c7804915fd 0x3db238fc54d1af1 0x2d1c0a947338cb6) (w 0x3b640468471059e 0x8040a0814300b2 0x8044f881cb1f1a 0x41c4f880591fa2)) (q (w 0x72c07a81010212 0x8041e5800301e6 0x41e0188f8c8203 0x41c0794739823a) (w 0x3b8a083c3cb0006 0x1ae4191474f8402 0x1ae64eb83030b1e 0xb6a3bbc4bb0469))) (q (q (w 0x5bc02b8055079a 0x4140838ee90e9e 0xf2c00180f30396 0x2d7c19c41078402) (w 0x3cc0e58107023a 0x80408083cb0006 0xadc76c8c9a820f 0xaf215bc1cb07f2)) (q (w 0xfe415b800b1b5e 0x41c05d80ff0396 0x8041e5800301e6 0x5a45948f8c856f) (w 0x41c07e82b70e9e 0xf2c00180f30396 0x58c19c8738820f 0x8040e583bb0e9e)))) (q (q (q (w 0xaf6100904e856f 0xb6e08283f30119 0xb6c1fc8cd11f15 0xadc02381cb1f1a) (w 0xc0798101020e 0xd420b40478796 0x8943bd824b094a 0x40610089f111b6)) (q (w 0xd601a80310921 0x89420b8c7518f5 0x47412580bd02d6 0x19044f88101006a) (w 0xc1e58ba31d46 0xfe41df83cd181a 0x8040e5836f05a2 0x2a3c269811c806b))) (q (q (w 0x40610089f1082e 0x92408084851875 0xbf401a86050c1e 0xf2c0ff836f0792) (w 0xd61e6802d0396 0x5e43dc81430469 0x184c02c8d3d02de 0x13bc29689f10a56)) (q (w 0xc22486751bd6 0x5e2080c2010176 0x37ac4f889db00b2 0x80405d8003006e) (w 0x13cc35c8776806f 0x14ac560811d087a 0x28d401b840b081a 0xb2c00580bb0202)))))) (q (q (q (q (q (w 0xf2c77483c905aa 0x8043a783cd0396 0xb2c02b8240806f 0xd401b81050672) (w 0x72c02383cd005a 0xf2c00180f501e6 0x3f143b540358402 0xf3401a80e51152)) (q (w 0x3c9406b8c3a806f 0xf34016803701ea 0x80408281cb0796 0x1a643174037858a) (w 0x326a023c6c90d9a 0x15e24283cd079e 0x281202cc201082d 0x80452c41018402))) (q (q (w 0x5ae10089f0820f 0x29da112c2011459 0x8045ba42418402 0x92e1008b488493) (w 0x2eb215bc201169d 0x8045b142c58402 0xb4610085348597 0x3216dc2011601)) (q (w 0x804005400d8402 0x1e10080068017 0x193a1f9c20118c1 0x80451544178402) (w 0x11261008c9e887b 0x237a277c20111d9 0x8044ed45358402 0x184e1008c308c1f)))) (q (q (q (w 0x3312317c201197d 0x80461c46418402 0x19d61008d1c8c9f 0x32f235cc2011405) (w 0x8046a247398402 0x1e861008c3c8f0b 0x1fca3fec2011a61 0x8046ab47f38402)) (q (w 0x209e1008b189037 0x2d42419c2011a41 0x80464548438402 0x219e1008d9090c3) (w 0x395a445c201167d 0x80431c488d8402 0x24e10080928c73 0x2a9a44dc2011c1d))) (q (q (w 0x8045b0489f8402 0x234e1008bfc918b 0x2ada2dcc2010b71 0x8046a348db8402) (w 0x238e1008b5891bf 0x400a475c20119e1 0x8042b948ed8402 0x125e10084968ae7)) (q (w 0x3afa062c2010189 0x80479549018402 0x247e1008fc8922b 0x38c24afc20112dd) (w 0x804606496d8402 0x26161008eb292df 0x23a223c201088d 0x804763408f8402))))) (q (q (q (q (w 0x26361008e1c930f 0x379229bc2010a6d 0x80429849958402 0x26961008f248a63) (w 0x38ca4d4c20117d9 0x80482449ad8402 0x270e100902a937f 0x1a224edc201207d)) (q (w 0x80463546898402 0x27c61008cfc93d7 0x4172473c20111cd 0x80483249f38402) (w 0x280e100906093f3 0x41c2502c2011e1d 0x8048364a178402 0x28ae1008f609447))) (q (q (w 0x82516c20120d5 0x8041fe40218402 0x28ee1008fa887fb 0x71a51ec2011bd9) (w 0x8045cd41c78402 0x290e1008bf89483 0x3dd252cc20114d5 0x8044374a5d8402)) (q (w 0x1a8e10086a290df 0xae21d4c2010751 0x80407042b98402 0x29ae100904c81c3) (w 0xa0a538c2012065 0x80419c42838402 0x6ae10081aa8673 0xe2a53ac2011669)))) (q (q (q (w 0x8041d9438b8402 0x80610082ba8767 0x1de215dc30f1add 0x354226430f8196) (w 0x125451b444d832a 0xa943328cc28ef3 0x197c4a14a77805a 0x2a16036881494f7)) (q (w 0x2a36309813f02e5 0x1e6c3988bab0de1 0x2a12378c0d507f6 0x128c2ac4a85891a) (w 0x30c2b087c6952f 0x128c51084f70556 0x230c41c85730a42 0x5ec1e6892b073a))) (q (q (w 0xf4c4888123032e 0x15a47f5483990ba 0x25240cb8839128e 0x21740368815150a) (w 0x21740cb86f1128a 0x32ea378ca851292 0xe7c6368567049a 0x6ac4958059128e)) (q (w 0x17143c983cd1a66 0x20e61e9891107fe 0x237242ec3cd1255 0x24ac1cf85fb0086) (w 0x1f743ba8713079a 0x100441c82e50d0a 0xa2419283ff1296 0x2a144a483d31222))))))) (q (q (q (q (q (q (w 0x124241cca7b129e 0xa741008d070172 0x18fc6dc82c70536 0xa8c1cb886e9297) (w 0x2a6e1a783ed0b22 0xe5c3d0803b0509 0x19e44378ff30bea 0x2c5c54a403b8c7e)) (q (w 0x1db456a803b0536 0x24ac4a589531536 0x20e44aa863f079a 0xffc20083d31222) (w 0x1bc45428a7b129e 0x20e60d1885c8de3 0x24441ff8401162d 0x17145bc857287ff))) (q (q (w 0x2444504894707fe 0x20545e3811f07a6 0x1e5403687310fae 0x251406a83fb0f36) (w 0x2a144a488390de2 0xfee4a18a7b129e 0xe0a1ffc0791285 0x136c5204401852a)) (q (w 0x1e4c3e18e2900b2 0xffc46b46f18b8a 0x199c4a143fb87f6 0x22041ed88d707ff) (w 0x198c4a643fb87f6 0x250a1fdc94307f6 0xfee1fd89510cb2 0x1e4e2e283d30355)))) (q (q (q (w 0xfee1fd83d711e9 0x10f240ac3a90675 0x20e6352874115b2 0x156242ecd8b0fd5) (w 0x235a440c455058a 0x11721fdc3ff07f6 0xc541c7863518da 0x8f434786951a6a)) (q (w 0x1714002800313de 0x1ae218ac8310442 0x103458d868d199e 0x1ae21ffc9ef0b8a) (w 0x12dc69380590902 0xc002831507fe 0x16218ac8310442 0x4114353868d88d2))) (q (q (w 0x171418a86110c0e 0x20c411089ef047a 0x31b42208058862b 0x20c41e9829f1a66) (w 0xc542e28d3d13de 0x34d41ff84b691af 0x3394636845d0012 0x34f441883d3053e)) (q (w 0xffe46b83150b8a 0x20c42e2833d0d29 0x171419e8b1a91af 0x12da19ec3ff1062) (w 0x27c446b833d05ee 0xffc41885c518da 0x102c62c42f78012 0x2e0c58d83350c2a))))) (q (q (q (q (w 0x2f2431a82f11806 0x8f42e282f7009e 0xbc61ff883113de 0x102c1e8845d158d) (w 0x27bc11e85c50c2a 0xbc441883ff043a 0x181c3469044843b 0x87211ec23d0b8a)) (q (w 0x20c42e2823d199e 0xbe40f4421d93de 0xffc178821d1636 0x8762e28831062a) (w 0x31b411ec43700b1 0x1b62178c21d0b8a 0x31b44f886a717fe 0x302a17bc5c505e2))) (q (q (w 0xbe632981fd0c2a 0x129422e80030851 0x103410e8c6d19ca 0x374218ac5c505e2) (w 0x332c69a843507aa 0x35942ed8bc50c0a 0x171434782f11636 0x34d219ec2f7062a)) (q (w 0x37f430a834105b2 0x194c17c81fd09ee 0x31b44f88a95067a 0x17141788b1b081a) (w 0x3394809831505ee 0xf1216cc5c518da 0x16fc1f883851576 0x191c35586f7046e)))) (q (q (q (w 0x2c6c56282d9161a 0x2a5463689f105e2 0x1aac70542d98b8a 0x124c02c900b03b6) (w 0x76e2df8237086e 0x2b1437582350ff5 0xb642e2838f03b6 0x87432289f10c7e)) (q (w 0x76c58d823c83b7 0x313410e85c50c8a 0x171462641db8b8a 0x20241c78d32843b) (w 0x10342088b1b18b2 0x87431481db0b8a 0x11cc02c423785b2 0x3162178c237043a))) (q (q (w 0x18a40ed840b0596 0xbc411b82d9043a 0x8763038e1883b7 0x61211bc2351071) (w 0x1a6c5f142d998a2 0x162178c6cd0d96 0x180c2f842f78d6a 0x109c2bd8cd7058a)) (q (w 0x12c43c242c597e2 0xcf62518058862b 0xe162ad8d1502a1 0xb21c7c84b00b1) (w 0xaf440243f1965e 0x222a1ffc909051a 0x222a21ac59f099e 0x2e540c2459f867a)))))) (q (q (q (q (q (w 0x1f8401e83068bb7 0x1cc43af8bc70666 0x66443f403d87f6 0xc1e40288371026) (w 0x20d230ac1330bb5 0x1dd455a83ed1606 0x3692314cd1f0f6e 0x17146af468d836e)) (q (w 0x268415e88288d37 0x225c783819d0332 0x1644f884f88333 0x171480a86b889f3) (w 0x1ae436786108d73 0x20c427e8221095e 0x109c69389f113de 0x1ae62e280030af6))) (q (q (w 0x13e432284691791 0xb6a23dc5c508f6 0x171400484b31c76 0x273481789228d9f) (w 0x1bae4e7893b120e 0x27c427c84a509ed 0x13c2398bc889f3 0x31b435c86cf03d6)) (q (w 0x2a404c5c509f2 0x20e62e28c011806 0x34d427686a92085 0x95c12e88391a7a) (w 0x1ae4004845904b6 0x20242e284f918da 0x7f43e6425788f6 0x35dc17a829f0446)))) (q (q (q (w 0x40947c090670d2a 0x202412b81eb0966 0x171427c8c6d0d72 0xa244ee425788f6) (w 0x6ee0dd8cb488b3 0x103425184d7151d 0x1ab45c9447b991e 0x1a5c34844d794ba)) (q (w 0xf0c14344f985ba 0x1a4676a8974850f 0x3cb2354cda316c9 0x3b2454345758aea) (w 0xa9c49d47cd8b6a 0x20266a98b76854f 0x2cba1f8c3d307e1 0x20c241cc02d07aa))) (q (q (w 0x1ae635c8025084e 0x10413987090c79 0x1ba404b801708ca 0x614405854902ba) (w 0x1ca4526872514fa 0xfec2b6876d0ede 0x2cbc78d8906812f 0x24ec7ed88c282bb)) (q (w 0x409a139c891079a 0x2f1c15789792082 0x1d9c4ff87110eda 0xf3449d8d031196) (w 0x29408f82731092 0x21b40a38891015a 0x53449182e5027e 0x28ec411414d920e))))) (q (q (q (q (w 0x3c240cb81931336 0x24ea232c86d1122 0x1fb4455463d879a 0xf5c0a647259376) (w 0x3e2a0a6c7251572 0x6742db4725965e 0x29d44e6899b06a6 0x202e2b084ff0a52)) (q (w 0x11940ce85851335 0x237c4dd48d79122 0x1a5c26d80591016 0x29c44888490d26) (w 0x2e2444680e901ba 0x23d625a814d0ab2 0x2242488cec912c9 0x3bcc2d88911035a))) (q (q (w 0x12d40a685590ac2 0x244648388f512f2 0x1d6e4cd85610eb5 0xd141b985fb1275) (w 0x5343ad85589257 0x1dd4495475b896a 0x1edc4e78033023a 0x3d4430980b70392)) (q (w 0x1d6c5e38d630b66 0x224432789230ac2 0x156447a89791336 0x352425a814d1712) (w 0x266c48881ad1122 0x3064349475b920e 0x231c39582dd14fa 0x24461d180d51756)))) (q (q (q (w 0x1dd41e783db054d 0x2f6c34b86e71002 0xe8c48888910912 0xb44471886d139e) (w 0x2e243ad85851b1e 0x12d40a685590ac2 0x241c47a89791246 0x24ec0198a7e854f)) (q (w 0x2dc0d081a31046 0x1614424899b0c9e 0x224423288d70c26 0x2e24153818f035a) (w 0xa9e25a814d0ab2 0x47405387a50d25 0xcc05b81cf0f0e 0x73c08480c48747))) (q (q (w 0x1d6e81686928213 0xfe460f82c31c71 0x111c053875b076e 0x2dc01983a30212) (w 0x179400f4109839e 0x27a418784e90d9a 0x1a7c3af8a6f14fa 0x1ebc3d88ec90d3a)) (q (w 0x2dac79387b70f5a 0x26ac46088d706a6 0xfec44880d50ac2 0x21240848d48803f) (w 0x162430989cf003e 0x5342ac8b891ea2 0x22444e68923096a 0x23d4797899b12f2)))))))) (q (q (q (q (q (q (q (w 0x2eac4fd8b6a803f 0x266c00f886d08ca 0x12d40a685590ac2 0x224406a89cd1246) (w 0x273a00fc8f512f2 0x363c43684651222 0x224449185610b0a 0xe7c7a889ce8213)) (q (w 0x24ec0d185cb1fb6 0x2244084899b003e 0x12d40a685590ac2 0x273447a89791246) (w 0x7e48382a7035a 0x7c1c983d71c71 0x4261e98838803f 0x142c424401f803e))) (q (q (w 0x73e4cd81a312f2 0x22444368465118d 0xc3e3338df6854f 0x3d8a1d1ce211399) (w 0x172e1a680c70336 0x222a34ecd6304e5 0x27044b2469f81ba 0x1ebe57d8f1a8f4b)) (q (w 0x3823d2c7a51121 0x334c2ad40838106 0x5cc0b882810106 0x20e05b81cd0b0a) (w 0x89446581d91275 0x273c39585830ec6 0x21b423282a71756 0x1cf404140e19122)))) (q (q (q (w 0x248c0a680e10b0a 0x74479140838212 0xb2070c965132a 0x3846b1807904e6) (w 0xb9406a80831092 0x25940a687a5120e 0x224400f81091246 0x1f34483408392f2)) (q (w 0x24940ce893b0796 0x22444b28849039e 0x162070c99b12f2 0x184c2ac90850956) (w 0x163c6498e92839f 0x1b6c5b286d50636 0x5340e7840d0c0e 0x9ce4dd88ab003e))) (q (q (w 0xa0675e8a531195 0x21b44dd8cb104e5 0x3cbc1e6893b0502 0x248c172899b09fe) (w 0x25e406a801f0212 0x1f32139cafb005a 0xda474944658346 0x119431e44ab86de)) (q (w 0x25e4448896504e6 0xb404180e11336 0x202a041c15d15f6 0x108427985290746) (w 0x241c34e8f510c26 0x210c34f80eb1092 0x2bec01685591712 0x2404184b11376))))) (q (q (q (q (w 0x2244084801f029a 0x20e3f287f4803f 0x95a00fc1ad003d 0xaf44bc40eb81d2) (w 0x26ec0ed88aa8213 0x22420aec01f029b 0x1ae41181ad00d6 0x22444c58fd51245)) (q (w 0xf2c49d801f035a 0x1414287427387a2 0x17543cb846309ce 0x2d5c064872d1f6e) (w 0x22444c589ab0932 0xe8e1fd88491246 0xe8c4bc82bd00d5 0x5642d581ad003e))) (q (q (w 0x9cc1e883cb02ba 0x1ac1028d4880d7 0x6b44488273139e 0x212444d905280d7) (w 0x6b4448806b0336 0x3522035c3cb1276 0x9ce0d688911136 0x22421d1c3cd1571)) (q (w 0x2cda231c1ad1a92 0xfc64488b8b07e2 0x224400f83c9166d 0x11f44b24465835a) (w 0x66c49d84651ffe 0x1e543988a9907e2 0x35d427f8cb30f36 0x1ac48381ad1122)))) (q (q (q (w 0x262c0ae82731092 0x4242318a6b003e 0x2cdc629406b88c6 0x283459341099246) (w 0x2fd41e98923079a 0x7c0d6889100d6 0x2fd40c2872b0ec6 0x6b4448801f00d6)) (q (w 0x1c9449d42739572 0x1ac1398d0307e3 0x75c462406b835a 0x3544bc8d750186) (w 0x3c8c0d6889100d6 0x1ae0d6889112ca 0x57403587af120d 0x409c06a82d880d7))) (q (q (w 0x1e920aec93b120e 0xb743bc41d7835a 0x13fc491837f1aba 0x2843a08c55072e) (w 0x281c2b389cf0d4a 0x1cac3b1898b0ac2 0x2f1c3e3872d0f2e 0x9ce4bc80d51336)) (q (w 0x7c13981a307e1 0x75c483806b1336 0x1d6a139c1ad1122 0x3d1408e80a9014e) (w 0x2dc6d78031077e 0x36521f8c1ff0396 0x347c2b089cf077e 0x2f1c39487ad0b62)))))) (q (q (q (q (q (w 0x287443688230342 0x45c650880288c7 0x1abc72f80a51e8a 0x3a4c17a83230d5a) (w 0x2dc23183f113f2 0x3cbc50e886d0396 0x262c035899b04e6 0x25e40eb8907003e)) (q (w 0x3a7a17ac1ad1122 0xeec57a83f9014a 0x1417a81fd1db2 0x287443681cb016e) (w 0x1ac4cd82731e5e 0x75c483801f1316 0xbd60d6889112f2 0x1b02191c0d51751))) (q (q (w 0xcc231c4db0f42 0x2ac05680c50d26 0x16c0bc816f014a 0x27e419181a11046) (w 0xbd41b783690956 0x287443680b70396 0x1ac4cd82731e5e 0x75c483801f1316)) (q (w 0xbd60d6889112f2 0x241c49d81a30645 0x21240ce832288cb 0x9cc797846505ea) (w 0x266c0d6889112f2 0x9ce0eb890700d6 0x1b2c34b84530d1d 0x12cc2da87b113d2)))) (q (q (q (w 0x9cc035899b139a 0x262c527896485eb 0xc8e00f806b1336 0x13dc81d847902d5) (w 0x21241e480dd0396 0x409c1a983bf0df2 0x281c2b382f5139e 0x262c00483230ac2)) (q (w 0x1ac4cd81ad003e 0x273413984b3120e 0x8d404f42f583ae 0x684411805d003e) (w 0x12cc06e84f702d6 0x21b40ce884904e6 0x266c0d68891032e 0xc8e17a818f00d6))) (q (q (w 0xeec4fc84ab07e1 0x2124411886d0646 0x6740d081971276 0x6b444882f50346) (w 0x13da17ac06b1336 0x13fc4f2832381ba 0x9cc259806b05ea 0x273c0ce8c1485eb)) (q (w 0x29c06e8a371092 0x262c27f84f70186 0x1ac4cd81ad1122 0xbd400f82730966) (w 0xefc461893a87e3 0x15844e780a1072e 0x21b43d685b11a3e 0x31c0c289710e52))))) (q (q (q (q (w 0x14b419140a1833a 0xbd41f880a11092 0x75c48382730966 0x6b4448801f1316) (w 0x140a035c06b1336 0xfec38240a187f6 0x61fd800083af 0x1c2a139c3fb0e11)) (q (w 0xfec3a242f587f6 0x10261fd840887e3 0x2a0a232c3fb0efd 0xfec3c1447987f6) (w 0x140e1fd86fe8957 0x1a82282c3fb0e05 0xfec675450f87f6 0x17e61fd85f88c7b))) (q (q (w 0x1f2a347c3fb17c1 0xfec735469d87f6 0x130e1fd84c28d3f 0x4a033c3fb00cd) (w 0xfec4ab401387f6 0x1ab61fd87188d43 0x28c22b1c3fb0ac5 0xc6c1de43fb87f6)) (q (w 0x1abe0bd8f1c877b 0x1e7a360c1591dd5 0x2401a46ff82f6 0x6a635781a8806b) (w 0x35e2357c5ab105d 0x29d413547038eee 0xed61e583b484d7 0x82382c1971fd5)))) (q (q (q (w 0x67428546a38d46 0x1c261b38cee8a17 0x1c2e50a881d1b6d 0x1c662aa8b6d1b85) (w 0x2ed408b472593d6 0x1cf626684d320b2 0x24e4490902f138d 0x23ca3a0c9c9120a)) (q (w 0x1dd43af83e9065e 0xcca3a2c4eb0f36 0x1cc17a42e785ce 0x1dde25785588eb7) (w 0x68c6a880351281 0x399a3bcc8970b56 0xb3c16488cf134a 0x2504017805d011a))) (q (q (w 0x35440d081a31052 0x1dfe44b818f1342 0x1dfc3c1c52716cd 0x63c52b884b00b2) (w 0x1e7e0cc884f1b0a 0x5e4345849b1689 0x250402e8471016e 0x35440d081a31052)) (q (w 0x164293852d1342 0x1e7c2598b7f09ee 0x213c6c28897031e 0x1e0c427449b8332) (w 0x27a259c18f0332 0x23452b803113f2 0x68c4a0818f0efe 0x20a402e819d109e))))))) (q (q (q (q (q (w 0x354444b89a10342 0x12fc4e7468b88e2 0x1a2c4a082d50586 0x26840d088290346) (w 0x295a259c8970966 0x2f405180590846 0x8c5108a568147 0x28c3c3811500b2)) (q (w 0x63c6a884fb09ee 0x63c46284b302d6 0x13d2051c199109e 0x110c21b8fab0976) (w 0x3eb42c288eb0b26 0x68443989411342 0x28c4148193033e 0x12cc0cc884f02d6))) (q (q (w 0x28e44b818f0936 0x317a0c9c14311a5 0x70c5024199869e 0x108e30086a88387) (w 0x126e55f86631ac1 0x12ce7bd8f691a5a 0x66c4cd889b1091 0x224468190530346)) (q (w 0xbc3c744bf9276 0x72408b811b016e 0x9b613683ea89eb 0x24ec7ed8d631a06) (w 0x31c08445939246 0xfc622468b869a 0x3c45cb8d408d53 0xbd42a58053092a)))) (q (q (q (w 0xb94331807308fa 0x61406680c3002e 0x262c460826312ca 0x16443b287d9185a) (w 0xc948138bc7056a 0x1db41f4834707be 0x2c9c3b3871113fe 0x14e59b892304da)) (q (w 0x1c1c58f806300cd 0xa441a5834700a6 0x1c443b6818507d2 0x2c9c136876713fe) (w 0x2cdc49188c11356 0x18c27a882280a7 0x30c033852d0072 0x23045e38185056a))) (q (q (w 0x185c33286a88073 0x1f5c1c183e51356 0x1c1c01c872b0ec6 0xd141a59027069e) (w 0xb9419288c11356 0xe643458849166e 0xe7c1ef8fdb0736 0xe6491861700a6)) (q (w 0x1ecc2738df30b61 0x3c63b6877314de 0xcbc27acca90eb9 0x32a2332c0c7033a) (w 0x19f45d946a9833a 0x102417781310aca 0x1c6c38e87510a06 0x5404884cb016a))))) (q (q (q (w 0x67407d80f90866 0x1c8c82840158612 0x1da43668331002a 0x199435487ef0eba) (w 0x5628b819d018e 0x2464b483531075 0x3dc2d583db208d 0x3de1e78c84816b)) (q (w 0x6d4559819d016a 0x2f4c45440b5816a 0x3de1e680f681f3 0x3ee2e282ff1c05) (w 0x199c07b81a1102d 0xb207bc3cd005a 0x24ea0dac37d0526 0xf6c50a42ef8e66))) (w 0x3a7424c8cae85ff 0x184c5c10b8a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9335137991967364071457),(9,29233222134314316329594321042099601097795785900042),(10,164713282907300581937537245383196120678425),(12,14362787926),(15,131956093378672),(16,1121528813467697312),(22,1425454),(26,869281600038428811),(27,596745436432356660694647758994),(28,326710122738502948880034163708071736770591),(29,5132046387853694033956232042569760),(30,71946777681972486200700469567958466566),(33,427413762655321143917864083924467887513646),(34,19109802617489906538005272892369387551),(35,7626810007714493832351594782195768),(36,554663636010172039685301428257),(37,986406527370879090),(38,66496713050082214595928203),(41,326707297479799010224456539914513796038687),(43,16174915777),(44,14228750536),(47,68311725110943160459386910),(48,7121289984850552684678),(50,8670956121169920614514),(51,14351814606019314769930),(52,309521584070576447957808676896),(53,1080944732324888602),(55,123707273224246),(61,1139532212364083233),(63,66498926925102680015872140),(64,12214255649),(65,284745856257174233466464870422),(67,6715303973296984735777),(69,8117414166479464726673),(71,132506252452059),(72,1116976275706552375),(73,123709823328401),(75,436943330585811472800078864689718490275866),(76,1013431425616298014),(77,2028471242300489109506482273075206),(78,916177787583101432530488442964),(79,8117414157133615882380),(80,14942407690241203429452),(81,76170259447324546872344609),(87,139104395567159),(88,64987511238522682488291475),(89,10884029392041627942946),(90,6509830169),(92,127008157278374),(95,4462655047742924050855373231497355),(96,534854175943384603354314457224),(98,8154181540642708160648),(107,6494033124652764766344),(108,118477903405421912725274630),(112,8855446079355464384624),(117,8671010164365583343730),(119,123709487775768),(120,794823699591872109683300106262),(123,106112536551457),(124,131951194357894),(125,4888642616120845792193195579605106),(128,14564360395),(131,139103322218696),(132,39881261899389527615064919489227513878),(140,576945347090337350419834077318),(149,767611684168065468537604784168),(154,8634085138376321261601),(158,56826413324833400894414988),(162,986406528108871734),(165,5718927560394475298838),(166,131956496613490),(167,126456051654710),(169,4462669911486872350414054800654482),(170,7822338331537795268742),(171,76472638710391065552306209),(173,1139543211574140983),(174,41210936123061253803760776063729524762),(179,8892371075658583056529),(181,119311441690777),(191,1058470172011749515),(195,139103053217825),(196,10201473048),(197,1053965470993203233),(200,15436529718),(201,986399382491603083),(204,7626953570371634206016490975977494),(212,1008893188419813409),(213,8338914727845095194738),(214,1966239),(216,131956831862838),(217,75264524664630714949877933),(218,11585338937614069547047),(220,1441255788969918496),(221,716158662482223249),(223,65287861012938631364616327),(224,1121523315976626377),(225,1085491219952558233),(226,36574286205931623916429337),(227,9335137992516784808050),(231,581898015048859899945064489075),(234,1013431426622922866),(235,1787947744971800582),(237,1058472921126355058),(239,80273610948643),(244,91819019944070),(245,94018043199622),(246,98416089710726),(247,124804368777350),(250,1000285777286429109445917474850),(251,92918531571846),(252,95117554827398),(253,99515601338502),(256,9187564043225642967215),(258,139103321661585),(259,36574175444400187866800160),(260,194620672491619),(262,11437526291494759424041),(263,128658296979510),(265,96768768655403),(266,10847144907794660253702),(268,9335174030110903435477),(270,616563963000100890667562369176),(273,819750800968704134),(274,1013430877135569050),(278,8892339566405653610529),(280,7870367244415686452791706793541649),(282,121510666362994),(283,9335174030110031011954),(284,75264524664630714949877934),(286,14228750535),(288,139103053766856),(289,127006882013353),(290,4192877687674215211631825992392432482469347382),(291,136905573990569),(292,968386083359498375),(293,123709622509772),(296,10994736874783114616842),(298,1085496717980688557),(299,1058472920454709362),(300,14564114486),(303,837765199746654346),(307,193528609906720),(309,9335110970919221928151),(310,284745856294081232413839851546),(312,1414190210337841178),(313,1823976541990764550),(316,12483747898),(319,129206173704365),(320,29318849468124207614500886),(321,534848433988481306033139097735),(322,36574286156377732552253472),(323,76473265746556739791331473),(325,6369444173129812637842476311650351),(326,864778000343957537),(332,67706930159792552986853409),(338,1425515),(339,4868320570371933720248125938352150),(340,16644964472),(341,66499000698567076326113426),(343,11806208973589243486237),(346,14362820694),(347,972895731240755350),(348,810745251450986635),(349,9298276030114432458866),(350,123709487816849),(351,37782326473739374294351901),(354,596756922371597863262438375559),(357,16175079636),(360,136904298930380),(364,19647258430245742634549270),(365,76171477279255118197964914),(367,13651694059682269716535),(371,11437499269896189689875),(372,819754099772031030),(373,37783396492986988307603485),(374,11289920813158069854226),(375,131954281537600),(376,511804786755282129721090455014657052999714),(377,102816485367922),(378,1841990940500246534),(379,1121531011081502901),(380,41875712499089411993539923866178617458),(381,4766908530817115286564888622915607),(382,837769598330101906),(383,1008911881392488481),(384,1121528813869989997),(385,837769598262722675),(387,864778000075456545),(388,4766938253766190357717882698653718),(390,8043645194137707954209),(391,1531983),(393,4612122900030191558685),(394,986406526230118547),(396,7969808679346279465096),(398,104576326557677776622018591),(399,544759813944144032382082695302),(401,972895731106128019),(405,262474119626695491017844785186),(410,8892398125847945208020),(411,1008911880117485601),(412,869296444452053131),(413,75264524660127114651353202),(414,986406530055766216),(415,1139534415279685789),(417,9150422813659485626426),(429,65288746582760457151651976),(430,9187564043223428407410),(431,1053962170041901149),(432,139104932995265),(433,9187564045425672847533),(434,15033688160),(437,1121525515335147634),(440,1121528811319795827),(444,5050924178894372086485868834422816),(450,66499000662538279307149450),(452,9335174026812032729202),(453,9335137998015349612658),(454,127008761258150),(455,968390481808662663),(457,1017933924591100018),(458,9150593972440189042721),(465,1966273),(468,72846451641947976275509362),(470,11806749441829015871520),(472,132503030833198),(473,9335174030111171895410),(474,1013416029835616310),(476,9187564043224904753297),(478,134704738541683),(483,9298023808194401697969),(497,542278793642921171429886263318),(498,4125806661722910743014263376384913609589063714),(499,6288081825264291465718382450753558),(504,1787984033285242952),(505,76171514199764863985320051),(507,963853886832238615),(509,517249969361716922252418954640481151582236),(510,1139543211977138336),(511,7932964729695182004257),(512,1414162721943183386),(513,972895730301067417),(514,9335174026812368273522),(515,963853890725093465),(516,1805998431794724936),(519,36573843362474465589395478),(521,46848273857044879218393120),(522,36225742939086399965909053313461141619),(523,9335174027361318961352),(525,3579060206902842753046),(526,37783396492984790827851801),(527,5111781294601472406989464989786182),(529,623997044324473767417009537139),(534,549957784193497929607120731413282958934050),(535,2535600816705977789725482202652727),(538,76170591772482038731997334),(541,1049459124130234482),(542,136903762043084),(546,58034195383254618657792033),(547,66800678634040638034854036),(548,1139543212648243404),(550,26296534919090934823247901),(551,138554572243023),(552,136355549880488),(553,16107987058),(556,16108011567),(559,70730278001254219290083443),(560,29319808829428677921341469),(561,9150688563978101489821),(562,1824012830304206920),(566,1117015867252736089),(571,579412155650027063224675123222),(572,1747451636638908488),(573,76171366576266080935190643),(587,1139544860841803964),(589,1035930179481075739),(591,7505328435577908255056601729613842),(592,846853145309220564801958363154),(594,118211795902578),(596,120410819158130),(597,1837523629186318408),(598,117112149532786),(599,120410953375858),(601,4665429634035850269335508341833760),(602,120410684416114),(604,203965917265952),(605,981901281160478835),(606,15436283928),(607,1080969474289303585),(608,9187564045425672822929),(609,1823983689890258962),(612,1139527816330846322),(619,9150643533480057020530),(622,537320987417808517285672173590),(626,1117021365481447511),(631,1085491220020125856),(634,170980568399904),(636,124252666609715),(641,1751918947952836614),(642,1769933346462318598),(645,436896997912600601),(647,36272091640008665385730100),(653,963870386419859479),(657,846816880043695580120248672326),(663,1032479775902164654429017956383),(664,9335110970919087186035),(666,9335174018015335997554),(667,9335174025161289031864),(669,8671010163816297185394),(670,1008923974476439630),(671,75264524642103368145567896),(672,5132066196709777698117437411999896),(674,139103657795805),(675,1445706064028319770),(679,121510397894811),(686,990912328101421083),(687,1008911879848984609),(689,14315123814493904920648),(697,16174973073),(698,309521584070576445756839034909),(701,1040450275608019079),(702,1008911880318844961),(704,9298276029017134923869),(707,1053941280730898604),(712,11806461178467179749408),(713,4868253730072366973605221719531568),(715,1139543212648104124),(717,76171514199764864320847987),(719,8154447287109207785622),(720,1135012671697158205),(721,131953609793590),(722,986407080079573106),(731,36574286124867380446691360),(732,1139534415347245171),(737,15705333875),(738,129208120270962),(739,15705358563),(740,15436898419),(741,37783174906860529969782809),(746,27506087995559712257204246),(747,128658297323616),(748,8855301908088200896543),(749,18136064199188913963876374),(753,139104060121269),(763,1013428127752511641),(764,299613227610234533879222730786),(765,11806479192865622130720),(766,66497856869815823421882521),(767,13282160193960348811304),(775,1810649),(776,9187577556224219463794),(777,121510733349021),(778,27505276271257128777539606),(780,126035128862779262621941786),(782,940939013525403961419945697309),(783,61356343022191452939870230),(788,30908242676918713102727459530913218592),(791,76473708734155476956676211),(793,105563719991343),(794,1058470170803470504),(796,9335137998562219237521),(797,29319698144469982288011286),(798,15089702383366206349318),(800,1139547611298889960),(804,1058458625931321514),(807,136903761952921),(808,10670948406),(809,1135039063399170220),(811,767579045237236939775961128998),(820,14905473672996545216558),(823,37783101264017565484982304),(824,9335156015162772258989),(826,136905372737753),(827,9335137963375833579550),(829,41875712444584986988392238206501191712),(835,134705409843314),(836,136904298438801),(837,39881261899389527615105451885873848345),(838,3579082717203257491473),(839,33853944816845430664527916),(840,8486511197880870289497),(841,134154512908402),(842,124258908258418),(845,76171477279255116050219122),(846,14942425704640249831496),(847,15053106169082507141192),(848,15052993577442018517068),(849,1121528813467205789),(850,139104933027954),(851,136905641074802),(853,139104664330354),(854,23575750736072334194589702),(855,83569393803297),(859,9335137989766931775669),(860,1058472920454586482),(861,9150688572223633391731),(862,1117027411990839411),(863,1135041810500321395),(864,981886975428763675),(866,859166961513258265664530341919),(871,623996741871657929922768322674),(872,1008905284121591904),(873,614076294640216613692354863168),(878,2398324453952576544793),(885,6490995069910590485377454237941792),(886,38884340917427581238689006064270499872),(887,134705007009907),(888,8892389116448727556210),(894,76171514199765411257778348),(895,981886983817388059),(896,13651153631026661179442),(897,995415378645115026),(898,3579082731498452017181),(899,14315123789751604543522),(900,9187564043225643016345),(901,8892195421527541555231),(902,67964488909673283996701188193312374818),(903,3449143),(904,3514655),(905,3547451),(906,1540340479806816278),(907,120960977133715),(908,5111783787106089084667397584535667),(911,995413179554685074),(912,3514649),(913,3547417),(914,623997044324473764668096725107),(915,9150404801458388541468),(916,3383583),(919,1121530462063755417),(920,3547423),(922,1693481561116835896),(923,14794739135668052885538),(924,9187491979034602586227),(925,3187043),(926,527426234951974958342899630214),(927,3186983),(928,6490995069910369124448569723273248),(930,31905163512812197951481212663652155414),(933,1916975),(934,18611220377559431438428876180721778719),(935,869298643206905995),(938,13651113095329869389874),(939,3383607),(941,15089792455358753685510),(943,3547447),(944,12617964804669589348383),(945,3416379),(949,711649014735487006),(954,3547457),(955,990912328974418034),(956,76168156486968898338168865),(957,126458334470354),(958,123154966773791),(960,1035926881885814886),(962,986406529988247702),(963,65289410557456870878118033),(964,1032495794575179479080858001434),(965,3187027),(967,1080944184179867760),(969,71032915284528045936205938),(971,3449175),(972,3514711),(974,702641815480746012),(976,139103053611165),(981,76171477031524700146016371),(983,1966263),(985,3514721),(986,1053922586415644778),(988,1062974317032202355),(989,72844901912760708811284618),(992,11806461178465904492561),(993,1085496717980950733),(996,14430126281),(999,1008911880116625441),(1000,963853889651286094),(1001,1499249),(1002,26296202859679909463449626),(1003,3416435),(1004,3449203),(1008,11437373169657520111647),(1009,138548129792031),(1012,837771247731761298),(1013,7708108006276379231926934898696224),(1014,1058472916428152946),(1017,98968060395688),(1018,11806208973589243494429),(1020,8117553798412569755763),(1021,9003029041347177382002),(1022,120410080870554),(1026,711652313672458273),(1028,1040449724912812182),(1030,5050916748228279694518374927654944),(1034,616566986015761324875837718642),(1036,10604134430),(1037,9335038901779036323954),(1039,1035907085978165279),(1042,131955892592797),(1043,1139531116342493384),(1045,12953255960),(1048,1058472919313989746),(1049,1139531116342476954),(1054,1121528813870096557),(1061,118210990121095),(1065,8670983144970533838963),(1066,990912325082046578),(1070,517287690242628605853346771535619414253600),(1072,8671010165468786425970),(1075,15101231249),(1079,1139543212648005808),(1083,139104597278893),(1084,9150296712870456139806),(1088,581898317464849823625718743178),(1090,27808651527870649867649046),(1094,986406526230118514),(1097,1139547609419292786),(1100,15033172015),(1101,123705595469969),(1103,98967590625448),(1105,837768498281513018),(1106,864771402066083904),(1108,80273610948686),(1109,1966314),(1110,65289853400914029070958728),(1112,981883686357368922),(1114,1008886590141939808),(1115,36574286156372784414244886),(1117,269902967976462551764787347462),(1119,94905288935630121780789279),(1121,2398346975798534291481),(1123,37781108803955435071840278),(1125,11584848044704326213661),(1127,1135006073687965820),(1128,16107618358),(1129,986399382491603098),(1130,12281446446),(1132,127558852821206),(1133,1085466478256726161),(1134,11806479192865622065184),(1135,69823546729544850863652978),(1136,1116998272918601785),(1137,123709890977992),(1138,76473745654662473360932978),(1139,75264155635162102235725938),(1140,1085496717511073962),(1141,123709890822301),(1142,1121530463808970977),(1143,104576695600647841765384221),(1148,1884207),(1152,8043744285425212391538),(1156,1008911880251703329),(1162,1085453832127946897),(1166,105563720744993),(1167,1139543211708227729),(1175,14362001441),(1178,596755108097167994210222350366),(1179,614076294640027436117242904608),(1182,1139539913509404845),(1199,8486515705333084250312),(1203,1103501769634365555),(1206,1139543211977146528),(1207,132506251927705),(1209,1121523314097250473),(1211,136347495292959),(1213,9298167939323516395550),(1214,100066161770543),(1215,9298167937122211668057),(1218,98967926169768),(1219,9335174030111171772494),(1222,98967590600871),(1226,1013430323420307610),(1230,131957033533643),(1234,869296444452053127),(1236,9335174016363585175666),(1238,9335137985368885264541),(1239,67706930240863943483523105),(1241,1035946121862733938),(1243,124806650757288),(1244,1917158),(1245,1966310),(1246,1121520016770629777),(1247,1013430325232271517),(1248,12281569311),(1249,76473450466227096385020080),(1250,1116998272919207993),(1253,864776895597092923),(1256,12618009843414642122777),(1257,777502511240898437642916806682),(1259,986407080079966322),(1260,126453501706271),(1261,1121523865665241272),(1262,16108011694),(1263,309512515282083774287235506198),(1264,8892168412026620747834),(1265,11437373169657520209951),(1267,10551947470165694996502),(1268,3449209),(1269,9298280541963484373107),(1270,968361891486449817),(1271,1058473471284658290),(1272,1058472920589369458),(1273,9187564043223227007144),(1274,4464634540575601393696),(1275,4464634536726706454560),(1276,869298643206906003),(1278,13909362977973501091862),(1279,3383611),(1280,9187464955233519591538),(1281,9187564042676491444338),(1282,1085491219952566425),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1286,8855301932278463569979),(1287,16107872400),(1288,1040450275608043655),(1289,16108011627),(1290,1008911880251637793),(1291,76473561187229983072297136),(1292,11437526296992653131814),(1293,11806479192865622130736),(1295,14430052502),(1296,118211795427475),(1297,1121528813467689120),(1298,2629947),(1299,309514328670813196232205615135),(1300,8154325639884241059904),(1301,76473708761182572748939379),(1302,1085491219953016992),(1303,1558366973212639306),(1305,1044962122311065775),(1306,1121523864993988761),(1307,1139547609016713330),(1308,38386042735230309766337391595998986354),(1309,123709756219537),(1310,8634089656823047585906),(1311,37783212025555599678210098),(1313,8523409193480435769459),(1314,176478126571552),(1315,8560329705972183711912),(1316,5050916748228279694518374927663136),(1317,8043645190834743615543),(1318,3383643),(1319,3579082731498452025370),(1320,97024930938033243708383254),(1321,2580767),(1322,1917121),(1324,1139543211977171104),(1325,1589806406616612896),(1327,37783396492986989851140125),(1328,2629943),(1329,12618117929806504124441),(1330,1135043453391888462),(1331,284752808613717738307371589654),(1332,16926990787607296603275286),(1334,284753715345052498618726211606),(1335,3383639),(1336,64987289796530653948436616),(1337,15704719384),(1339,95668115750942),(1340,9150593984536427307062),(1342,3416445),(1344,9150593972441799458873),(1347,16107421726),(1348,12885827648),(1349,16107700288),(1350,66196068168295132548989075),(1352,34758831188952601950732314),(1353,16644915320),(1354,1062978720179241074),(1355,990912328974901402),(1356,3416411),(1357,792358098593123057195991621664),(1358,1139547610493419634),(1359,1860034480363323414),(1360,1085494517078286505),(1361,136904835448911),(1364,15436333086),(1365,15704768542),(1367,1139547609419391129),(1368,12885426223),(1369,12886327360),(1373,1080987620124303517),(1377,16108044462),(1378,124259646742642),(1379,8670987639222433071242),(1380,128657894260832),(1381,1135030266030686301),(1383,138554573168812),(1384,12765664863547799822362),(1385,287236849089221411937397956634),(1386,3383667),(1387,1445719259778662450),(1388,1139544862318362829),(1389,1116998273120780461),(1390,7084382987553988771984),(1391,37783211994006760236449824),(1392,37783211921949166198521888),(1393,2332704912893443004169322554933270),(1394,3039543),(1395,3121463),(1396,12618550336945597931607),(1397,1878069771875745852),(1398,9150449853955188408377),(1400,309521584070553912365539541018),(1401,9298275992726473170974),(1403,9150639008432972570679),(1404,8265127720761850642528),(1405,1966127),(1406,19647221536763092773609498),(1407,1008911880251736097),(1410,777492843671939859775008243771),(1411,129207784136843),(1412,8892393616199057277072),(1413,1932094823784398874),(1414,1139543212648317098),(1415,111834973429807369564209202),(1416,1139543212648267957),(1417,1139544862318485724),(1418,7084369466306188484638),(1421,124259109585010),(1423,2271877479334687806636249575604240),(1424,1008893187614048303),(1425,139102986403957),(1426,139104060407989),(1427,11585073225236054728730),(1429,9298172442926029996188),(1431,131951999451183),(1432,623978001565770236149292228686),(1433,1058469622188712090),(1435,8855419042361449373723),(1437,8302021236950171861131),(1438,864778000074915873),(1440,70125667395848190443806784),(1441,1062978719373934731),(1445,7084401006900703273116),(1446,8080646800015419990166),(1449,1139547609620979900),(1450,1040455773166362759),(1453,113643639274792352479641625),(1454,1058472917166080071),(1458,9298280537014675341427),(1459,123709555318944),(1460,123709823721632),(1461,12987052816778924843040),(1462,8117553800061971415155),(1463,921139219441970303187357958226),(1464,119311374540934),(1465,29319845722916825407553568),(1468,1017933926604423282),(1469,1013430326775750810),(1470,1139544861244612796),(1471,118211594494102),(1474,9335137998015349203089),(1475,1139509673315147823),(1477,10551929440923711389721),(1478,1017933926738837618),(1480,15503794342),(1481,1099007517198532722),(1484,1053963273782313164),(1486,36574286084320138514333728),(1488,16107913306),(1490,3579064714900919287830),(1491,711654509138894875),(1492,3579064684661128249366),(1496,12765709902292852490266),(1499,9187577559522083528914),(1500,1139539913509396685),(1501,9298140884736309698590),(1502,1441249191900184608),(1503,132506990485680),(1504,16926990841650492131721238),(1505,9187564043225643262066),(1507,10551929453568162258970),(1508,1062978720179503218),(1509,9335020892325443477618),(1510,55616491349509745386070151),(1511,128655813328926),(1515,1121530463809020120),(1516,1040450275608092807),(1518,10603585566),(1519,864776895596863519),(1521,277330306866150144393750085666),(1522,12953534522),(1523,9335169523761758765171),(1524,37782916774041237999468570),(1525,119861197480051),(1527,1585333595798167584),(1528,118761685926023),(1529,1558296054712623130),(1533,1121523315976634537),(1538,235851754471456),(1539,1121530463808970968),(1540,972895731106177177),(1541,8671014676764995158130),(1543,1139531116678127770),(1545,1139547610761887858),(1547,1121523315238314134),(1548,1711502556964552764),(1549,86742604520875811462660118),(1550,1058466873409683661),(1551,9298276030116244635762),(1552,9664061471),(1553,9187514500331140169928),(1554,71032730754029767500349595),(1555,9187514494833447813320),(1556,1044962122311344342),(1557,1121530461929537689),(1558,3514715),(1561,1139540462795399282),(1562,1062978719844090060),(1563,1139540463198052466),(1565,10604380207),(1567,9298240006267967611082),(1569,16107405340),(1570,262473513392659557448776220682),(1571,708168201471382084932696539167),(1572,1040449725516537879),(1573,9187564043226247241842),(1574,129758144512218),(1575,7084346957107501006992),(1579,1139547610761887925),(1581,8043753311868605218931),(1582,9298280537015010918515),(1585,9335137998015014060236),(1586,1058466873409265803),(1587,8080538682834816122944),(1588,1072108970797933207916078432278),(1590,129207784546474),(1591,9298280541962477576307),(1592,68312278770055771986509938),(1593,1666456664415027250),(1594,1058466873409249419),(1595,126458670014677),(1596,1139539913106604205),(1597,8523377665534265466995),(1598,1121523865061171353),(1599,277331515939561726010775109666),(1601,1085494518957662409),(1602,11678236702),(1603,131953878229050),(1604,36574175444400737622622240),(1606,138555176853619),(1608,1139543211641249949),(1609,1139539913106366621),(1610,14020088512500852293692),(1612,123616834470152191827386402),(1613,11678236816),(1614,75264524642086874934255731),(1616,1117015867454570701),(1617,851282596369686674),(1618,9335137998015349399721),(1619,9335137998015349252265),(1621,981904029939548275),(1624,1121523315305160857),(1625,12618090910408166268950),(1626,720663362091008147),(1627,9335174021314004639897),(1628,309521584070535900715876286496),(1632,1139547609419415733),(1635,15705309280),(1636,1544765462204956694),(1637,1044962122311000233),(1638,9335174030110500823154),(1642,1121528813870227632),(1643,116009685147786),(1644,15704965174),(1646,1013428126947156118),(1647,4612122915974116933661),(1648,19647258443765338683473946),(1650,1058472919582457970),(1651,14020088505352482938909),(1652,76170370253843043344187423),(1654,11806479223652350337056),(1655,1121528813870317752),(1658,7121294485151041167390),(1660,309521584070535900715809177632),(1663,100065222246431),(1664,8043744286519219970071),(1668,114852565094406981989965883),(1671,458091013654947857162178830481),(1672,126035128903319903525101618),(1673,57128423418805974448898184),(1674,120960977551507),(1676,1139544860908757149),(1681,215421213946507966182341214239),(1682,5050894460773731803735194545209366),(1684,9150670557827942441133),(1685,123158927048848),(1686,19647258443765338347929626),(1687,98416425255046),(1689,1017931727581429874),(1690,8338874179505261527154),(1691,1035946125889290374),(1694,8523413684433464967302),(1695,720663362091008139),(1696,16107962464),(1701,544759813427198308464242081834),(1703,11437499272096421175334),(1708,1121528813870399654),(1709,86871082909743),(1711,9298276030114096889970),(1712,837756402579128347),(1713,8855274911783164182555),(1716,121510196109427),(1717,810742502202261534),(1718,864790096045736000),(1721,1040455773099180166),(1722,1013393482733314071),(1723,1058473471284396146),(1726,1139539913509036205),(1727,8264979100320718872634),(1728,1139543212648366256),(1730,968391028141899890),(1731,96768433111086),(1732,1139547610761625714),(1734,76472675437228434505547921),(1737,15906709728),(1740,1085496717980590253),(1741,990912328102027403),(1745,15034130576),(1747,124257230561394),(1748,66496823744058005826723980),(1749,1085494518957547689),(1751,869298093518168209),(1752,65289410719586457463455889),(1753,16175079625),(1755,864778000343892001),(1756,1121528814205984944),(1757,8597223194668955984042),(1759,176478126538784),(1761,76171514199764863649734771),(1762,284752808613717738307371589657),(1763,128658296782878),(1764,1058472920589344882),(1766,1139544862318485692),(1768,132506251935791),(1769,1058472916629209118),(1770,1121523315976298665),(1772,34760233285634986286137366),(1773,1139539913106628796),(1775,14631395466),(1779,12550004767),(1781,65288783476248604570755208),(1783,837756402579759239),(1787,1531950),(1790,9150666051479267508390),(1791,12802603403636021887036),(1792,8707921672960638042284),(1794,136904768463029),(1795,114852565094406981922807837),(1796,9298240006267967209642),(1798,1116991675178483832),(1800,9150688560678224183411),(1801,6715326496793754263686),(1802,8892389116999019921579),(1803,9335169526508390031475),(1804,75264192533143952200892568),(1805,8154447287659701821638),(1807,1135041810433212531),(1809,9150566931049000927325),(1810,309521584070553915114050027549),(1815,1044962121572728967),(1818,1544798451580813362),(1819,8523413693229625057414),(1822,1040418382992457758),(1823,9298280537012527595635),(1824,11437499272096421175318),(1825,1053941280395296874),(1826,792352958149339777467081490464),(1827,98967590600782),(1830,132506923581645),(1831,75264524642109965081100456),(1832,1139547610493157490),(1834,66498483964537087903039633),(1837,11806208974138932191257),(1838,777516413555760094553181634604),(1840,1121498023584800846),(1842,66196547657538609962229900),(1846,1058470171944280203),(1847,1585333595798052896),(1848,10847144909444330348550),(1849,8338910223695174844530),(1852,1666447868389384290),(1853,16175079629),(1854,986374640459890766),(1855,1121515066619011186),(1856,113643491624268673533354039),(1857,1396146124410241031),(1858,8560329705972183736494),(1859,8154420235271450837128),(1860,7932964726946336424000),(1862,1121530463808970936),(1863,9335169526510470668403),(1864,810742502202245148),(1865,1080962878159519856),(1866,9335137998015349260457),(1869,9187537021625127215218),(1870,111829881506892948957519927),(1872,616566985314505793359047762065),(1875,9298212975316300472413),(1876,5111711971772808855189187672096916),(1877,193528878342176),(1878,864778000343236641),(1879,9187500967539676381337),(1880,864778000343506977),(1883,1425487),(1884,86446239720557494717898774),(1885,1139535513248047272),(1888,9150593986187843231944),(1889,1134993977180651599),(1890,128658297012282),(1892,13023797680640209903647),(1893,1116976276981882958),(1894,9298275989428407902297),(1895,1134992874514653262),(1896,869293696008462448),(1897,1008911880251097121),(1899,105557411618847),(1900,869295894763380881),(1901,8043649714780571410522),(1902,76473450479738993033724076),(1903,9298140900131283918875),(1904,1135030266232520916),(1906,8265123232005697019962),(1907,66498041368780108440174737),(1910,7121204408760111603852),(1911,136349106503711),(1912,8670987648570161209459),(1914,7896044216647773003834),(1917,132505379643537),(1919,626472622171535567917967384691),(1920,11585046203638290464813),(1921,8043618171438351753274),(1922,131956831895610),(1924,8855148809893817745441),(1925,67706967192906584519057504),(1926,1008911879848075288),(1929,138554170458236),(1930,15436873824),(1931,16913318012),(1932,126453501517855),(1933,1499182),(1935,475423383278404302773246763041),(1936,8486484127351483146333),(1939,36574286124867380379582496),(1940,990912328974811250),(1943,9150666047630171045977),(1944,9150593984536695742522),(1945,837748700830187551),(1946,102264245534751),(1947,981871590654828571),(1948,1585320401054195729),(1949,136355549855864),(1950,9298240006262598221958),(1951,864778000075071521),(1953,1139535512979595432),(1955,7748470262960195641433),(1957,58033826439365945212018721),(1958,56825306493165181198278796),(1959,8634085152670979055647),(1960,1139531116342124698),(1961,8486367051903113371681),(1962,58034269170230913495998497),(1963,15705358519),(1964,1884334),(1965,1884343),(1966,626472622171607639805522198643),(1967,74962293205176722878677106),(1969,309519768837001462063827255318),(1970,126456119361560),(1971,76473450479738993235148974),(1972,15436562490),(1973,10469826588),(1974,1302574),(1975,7084401006901038776476),(1981,15436611648),(1982,136355147202680),(1983,9187564043225575850098),(1985,1053963273782313099),(1986,65289853522512868277403784),(1987,9298280541411915989107),(1988,990912328639283339),(1989,1581102),(1990,12953305232),(1991,702645114417717281),(1992,1053963273782337650),(1993,684613669787197518),(1994,15704997946),(1995,309521584070553915114385768480),(1997,7969961829224621981831),(1998,9187564043226314383574),(1999,1013430876867133593),(2000,1013430876934234265),(2001,15033966688),(2002,5050916748232006472816148891484312),(2007,9335169526510873321587),(2008,15705047104),(2009,6937292252650342671580691286982687),(2012,864777999538044961),(2013,12886204480),(2014,15436824666),(2015,8043645194133748531233),(2016,1008911879311573025),(2017,8634085138376321482785),(2019,1581169),(2022,1917102),(2023,1917087),(2025,1302607),(2026,55312968343251016309014559),(2027,16912736380),(2028,15705260122),(2030,16913350780),(2031,8265123235304366096417),(2032,9335174030110903435433),(2033,16913399932),(2034,1581135),(2035,136355548954703),(2036,11879669806),(2039,1884319),(2040,76171182131347190468673708),(2041,1139543212648112304),(2042,131956428505167),(2043,7932964730244871307328),(2045,284752505349182113926925770781),(2046,15827824379233628250182),(2048,1139547609688113333),(2050,121510666264714),(2051,8855274888140710928435),(2052,284753715308032908034016804895),(2053,1139534415279661201),(2054,105557411676206),(2055,11437499272096353927190),(2056,1139534415279677597),(2062,75264635322574959376261330),(2065,981886983951990811),(2066,1017931725836279922),(2067,9150666030035837517881),(2068,1139543212648317146),(2070,1135043461982658740),(2071,96718677800160054364004384),(2072,64986551913254707258335368),(2074,1135026959375114318),(2075,1139531664151781490),(2076,16644882552),(2077,4462669911486872350414054800588938),(2078,8486322015906839584791),(2082,9187537018878160076914),(2085,53199119357155449502834823),(2089,8855301933380123099169),(2090,1008926727483818098),(2091,720663361889706119),(2092,7859263322892843270280),(2093,10469908508),(2095,1121522765482598514),(2097,716158662482206859),(2100,614091105937131996633853861981),(2105,1121528813870399702),(2106,37782510927659966658904096),(2107,131951596527640),(2108,16107372568),(2109,8301904116411758010391),(2110,12483174458),(2111,16107651130),(2112,8633787881006215995425),(2114,8670960626972396986483),(2115,9335110967620351402099),(2118,57128238951367436309504136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc0168667102d 0x285217fc5ab01ee 0x3dc17f81b71f76 0x6ec42f41b78b56) (w 0x36c1ed802d0cce 0xbfe7e988a881b7 0x25a47208ae71929 0x20f4730443391c2)) (q (w 0xe5c37784331d1a 0x2b142b944338ac2 0x244c4b584330b8a 0x5c41ea80c3123e) (w 0x154831891502de 0x204333885f0272 0x63c1ed83d9005a 0x36e78680db05fe))) (q (q (w 0x40d40b8c39f15e1 0x39846e6896912d6 0xc6408983bd062e 0x3ec00382e50176) (w 0x244c01782d3059a 0x25a4172817081f7 0x14cc672896b206a 0x377c12f8597037e)) (q (w 0x35c0b2816100b2 0x3ec046848b090a 0x199c489885f0276 0x21c01683d5023e) (w 0xbc1ec83db20ae 0x6bc06d800301be 0x16ac05a8f0d1f76 0x34d2001c18f036e)))) (q (q (q (w 0xc0d640878b8a 0x36e2ec88908007 0x37e06a847f0611 0x41420a8397147d) (w 0x148427d84f31682 0x250417280df0032 0x2d478681a3121e 0x15cc10b8081011a)) (q (w 0xf4c2e283030b82 0x190c31b8d8107ae 0x19e431281931f7e 0x122c12d82a10bd2) (w 0xb1c758818f00aa 0x199c016865901b6 0xc0db85ab1da6 0xb941cf8be881f7))) (q (q (w 0x21fc43e88971776 0x64c028811f01f6 0x19e46c086370c4a 0xa841e985c50bd2) (w 0x122c12d83d70102 0xb41638eb100aa 0x196406d81b70cce 0x14600185ab1da6)) (q (w 0x39b46268d930bd9 0x3b4c333802d00a2 0xf9a028c0030b56 0x30c3bc86e915ce) (w 0x18dc2b08435072e 0x3134631804d02de 0x14846998e6d160e 0x2f402884290bd6))))) (q (q (q (q (w 0x82c242848b0ae6 0x1541eb82a10102 0x3c340c78f5504b6 0xb1c1e98eb1016a) (w 0xb40db865901b6 0xc2d58ed30cce 0x6041c1887c80a3 0x29bc32b84e90652)) (q (w 0x1fc43f3875f0e26 0x369c2ac86cd023e 0x14240038c4d068a 0x19cc0898e8720b2) (w 0x9c1ca85f50c0a 0x35642f7892f0832 0xbc1e98b550be6 0x63c2b980bd2096))) (q (q (w 0x93475880b51e1a 0xf5c040821f0542 0x196406d82c700a2 0x3b4c333802d036e) (w 0x103a013c0030b56 0x15546f58495068a 0x2bb207dc61316da 0x12646ec840f05ca)) (q (w 0x30c28480fb1f7e 0x1c124802b125e 0x17d430285e7072a 0x18ac31386791b72) (w 0x20401385c10b8a 0x121424582a107ae 0x144017821f2096 0xb406d82c707a6)))) (q (q (q (w 0x63c76986670cb2 0x16ac05a8f0d036e 0x21f2013c0031d62 0x2502015c90f0346) (w 0x3602028c8970346 0xf0c0bc40fb858e 0x193c08e410580b6 0x1547aa416186ea)) (q (w 0x3a8435a89f282df 0x26dc31a4171980e 0xa8470a88d88303 0x64e30282170582) (w 0x3d4c2d586631da5 0x5bc04641938326 0x1484538811501ca 0xc424280bd0326))) (q (q (w 0x28541608eb11e7e 0x8b20b7c18f0b56 0x5bc2b941938b56 0x2d0a0b7c5ab142a) (w 0x27f436541af84b6 0x6fe8038906836f 0x85e66a843d180d 0x8b63008c9d0df9)) (q (w 0xe7c0998a4f1259 0x335421e8cee84bf 0xc5e0638bc08607 0x40d478b86631e41) (w 0xc0c18d82168653 0x159c22790348607 0xd4c18b43bd9742 0x28942c8435385ca)))))) (q (q (q (q (q (w 0x19c2b143c3964e 0x1ecc0398e6f07a7 0xf662b388cd136a 0x1b22207c5691809) (w 0x1dcc3f783ed17c6 0x2c444944415980a 0x1ada219c5610ace 0x243a21ac3c10f42)) (q (w 0x362265c9310266 0x1cc4f380770a0a 0x394017831881b3 0x14ce05a882a8a0b) (w 0x3c2a2b2c0ef1081 0x3e8a2ecc3f91db2 0xd469745338a66 0x14ce15e85328bd3))) (q (q (w 0x95c2f5c4f11061 0x18ae2e28a468be7 0x6a47e3848d1e11 0xb461d83cf0a66) (w 0x7520d4c3cf079a 0x2cba0eac8eb17d6 0xf3401685338cb6 0x7da332cf8d091a)) (q (w 0x44a0fbc0e5006a 0xdbc81881f7211a 0x6a41678daf0062 0x287c0aa41f7831e) (w 0x23419c89a500ba 0x2f408580ff01ae 0x32085c3f902a6 0xda408580b7020a)))) (q (q (q (w 0x233a082c3bf07f2 0x42a0aac3b70776 0x233c167c05b013e 0x4140aa83f906d2) (w 0x4160c781a903ee 0xfe41b482cf1161 0xeec16743399db6 0x159c2ec83690da2)) (q (w 0x6a433281050672 0x4162b081f7031e 0x23a4563816b1699 0x19843c787b5006e) (w 0x227c1e6802d0cb6 0x6a41b489b7134a 0x7e2167c143027e 0x50c1678339a096))) (q (q (w 0xfe408281f7027e 0x13ea167c1a9031e 0x43407f8059086e 0x5d4773805d017a) (w 0x63c0d483f9059e 0x9a463f40ff8ac2 0xd4430d866d04d3 0x1b2c36386e50692)) (q (w 0x1c4c3f387f706fa 0x1eac38087dd15aa 0x387c39782e51c1a 0x2a8c73e42cf892a) (w 0xd461e6852d18fa 0x17d42ef85ef0f01 0x38343d586c70d02 0x1d944f487d906a2))))) (q (q (q (q (w 0xb3c2ac811f164e 0xb940ef85ad07de 0x263436885710356 0x5544db88a3000e) (w 0xedc1dd874f13f2 0x41407f8397077e 0x6a41e580810ac2 0x6d207fc1f70cca)) (q (w 0x1d7c3898333079a 0x3254578880102fa 0x3cf44f9847a820b 0xb439786610f6a) (w 0x5f600383cd06e6 0xb940be81051c19 0x5544db88a30356 0xeec67a874f13f2))) (q (q (w 0x6a41cb83bf076e 0x3fc0fb83cb0102 0xb43338e4681ff 0xfe41b481f7079a) (w 0x4160d4818f01fe 0x50c0ba8a1f0c25 0x41402d8339006a 0x4160c780ff0352)) (q (w 0x2dc546852b1b61 0x6a407f810501ba 0x44427b40ff831e 0x40ec7a680c5015a) (w 0x37405b800d00b6 0x133c381400d8012 0x54c307815309ee 0x13dc381810a818b)))) (q (q (q (w 0x3406280bd021a 0x3a4a062c3f906d2 0xd401b81f91f8e 0xda400680c501ca) (w 0x7dc0c781a907f2 0x1e4454400d81fe 0x27e400383cd005a 0xedc1dd8cf50e9e)) (q (w 0x361e481f7001a 0x40c201bc0e51799 0x183c0bc40898112 0x7ec01a8055022e) (w 0xda405d80370112 0x22632d8ed0806f 0xb40c781a9006e 0x1a5201bc00d0586))) (q (q (w 0xedc04440c5892a 0x34161802d006e 0x3047c284f6801b 0x19940cb8fa2806f) (w 0xb4333885e8113 0x360068089079a 0xaaa044c3cd1909 0x169421080dd0482)) (q (w 0x222060c4af13ae 0x14b4557400d801a 0x834195868081ff 0xb407b8b20820b) (w 0x36332800d079a 0x357a085c42100b1 0x32088c1ef03da 0x32ac27e400d879e))))))) (q (q (q (q (q (q (w 0x199c7e0415589f6 0x3e845ec895e82fb 0x2320d4c84b0a4e 0x95c3a541b588ea) (w 0x3fbc0efc3db005a 0x4ec3e741f781da 0x3fbc21381f702aa 0xf6c016818d0352)) (q (w 0x3b4002800d031e 0xcdc2778afa8353 0xf6c6b4813b005a 0x6a4006818f031a) (w 0x3b4213815509fa 0x3fbc07681df000a 0x204c0d2885a81db 0x3d4c4cb41559f1e))) (q (q (w 0xae0158918831b 0xa340d4c2bd060d 0x149c47585be83bf 0x63c1838a151b6e) (w 0x7de22180ed001a 0xbc48482bd0519 0x7de076800d03ee 0x77e076800d03bd)) (q (w 0x161447587031f35 0x45400280bd0b7e 0x63c0ef852701ca 0x394293803703ee) (w 0x7dc002818f03be 0x19543188fc2806f 0x8fc4c2847308d2 0x1640da85050236)))) (q (q (q (w 0x2f42b984bf1096 0x24240fb80e5022a 0x63c0068a1515fe 0x12fa08ac0ed006e) (w 0x15cc76981b58cb2 0x242450a81150a42 0xde00680ed006e 0x3b6258813f0aad)) (q (w 0xdc0768d9b0531 0x266a08ac00d15fe 0x3b4c50a86590ae6 0x64c06d41df801a) (w 0x3476981df0cb2 0x3457f81150b12 0x4fc0ab80a2822b 0x242400480dd0962))) (q (q (w 0x2682051c00d15fe 0x17c23b405180a2 0x39c040807905ca 0xb408d824f0186) (w 0xcc04682b9047e 0x5ac02c83970016 0x3b4c6c68fc30b86 0x5d43bb80bb017a)) (q (w 0x1240a1845b08ae 0x14414c858f00aa 0x242401b818f0146 0x340158a1515fe) (w 0x2ec1e34049822a 0x17e02a804d02ea 0xcc04684371c36 0x115c732816b00b2))))) (q (q (q (q (w 0x2bfc484818f00aa 0x23636f800d142a 0x1634309803314e1 0x5cc1888ea88147) (w 0x2dc25880b10146 0xdc0c7808d0532 0x3450a8aff1212 0x4fc14c408d8dbe)) (q (w 0x454024808d0286 0x12601b800d15fe 0x1242c2818f1f3d 0x236024800d0352) (w 0x28e1468a3b1b6d 0x126024808d001a 0x23607481470629 0x28b44338f8f05dd))) (q (q (w 0x340c785bf0afe 0x2cec7c788a48163 0x2c428e824b10ce 0x38c5bd808d006e) (w 0x3ba058c00d0f0a 0x319c3ce81a70bee 0x3405881490276 0x3e2058c08d006e)) (q (w 0xdc0a48d6909de 0x2c4257818f011a 0x27b44338f8e81cf 0x219c40940e9831e) (w 0x216c4f680ef034a 0x26540c7800d01d2 0x63c05884a301ce 0x39e0c789ec8163)))) (q (q (q (w 0x3c34074c0b51131 0x39c1ed802d022b 0x39e02480b1001a 0x52409d844515f1) (w 0x12404680b101ce 0x15f2024c037001a 0x6ec45a408d801a 0x38c3578ff68163)) (q (w 0x199c45440e7801a 0x14840168c09094e 0x229208dc03707b6 0x39c08d86af0376) (w 0xd940468037001a 0x38c05a8f0c8237 0x234006811b20c6 0x4e405f40b586ca))) (q (q (w 0x2fc0c38ee0817f 0x2fe0c780e301ce 0x418c01b81bb05fd 0x23402480b5017e) (w 0xdc83180b0816b 0x452058c08d016a 0xf6c01680b101c6 0x32d445a40b1801a)) (q (w 0x157c0718d3f006e 0x3d2a05ac18f001a 0x63c69f80b5196a 0x342af80e3006e) (w 0x2bea046c08d0162 0xf6c016808d1cf6 0x2d60ea85be8163 0x133c02c40bf8496)))))) (q (q (q (q (q (w 0x38c2fb8a1f01cf 0x38c0aa80ee81c7 0x92c2df800d017e 0x23402480b1031e) (w 0x2c424681ac8163 0x65443e408d811a 0x19645ef40b190b2 0x3448e40e3950e)) (q (w 0x46e15e808d022b 0x149c024818f0169 0x23408d83071b6e 0x36a425d40b5801a) (w 0x46e208847108ea 0x3b4c0a1c3d71d6d 0x51e006808d016a 0x259c2088b13091d))) (q (q (w 0x15cc0da41558976 0x3b4c50a89090a42 0x32520bac00d02af 0x1c4c3fb88bf12f6) (w 0x1a6434187dd15aa 0x13dc12b849505ca 0x1d8c45f4193873e 0x390401387591112)) (q (w 0x13c4043834f05ca 0x24240c980c301ba 0x2040248fdf0056 0x64e006808d00a2) (w 0x164247864302e1 0x2f402641a588e6 0x26ba0d3c57313d6 0x11c4026805f01fa)))) (q (q (q (w 0x31343dc81a7091e 0x2bfc02a8909031e 0x13c414c8087142a 0x64c1ca81a501ba) (w 0x10ac024814702ea 0x2bfc50a8437006e 0x23405a800d1212 0x46c05684ba80ab)) (q (w 0x370c247841100bf 0xe5402a84f704ae 0x2bfc484818f0326 0x5d421b80370856) (w 0x2d40068049028e 0x2d47698135011a 0x313202ac08d001a 0x6946498cb1136e))) (q (q (w 0x209207ec7a1155e 0x3ee5f383dd01f6 0x3ea08dc0db1335 0x3f462685c50bce) (w 0x3b4c3d0865f1f86 0x285421b80370856 0x2d4006890915fe 0x123a07dc049011a)) (q (w 0x3f0c07d84730c7e 0x23476981470cbe 0x2d421b8055001a 0x3432c811a80ab) (w 0x242402a85210ae6 0x3405a8ed3142a 0x2d40ab4055811a 0x2a4207dc00d011a))))) (q (q (q (q (w 0x54c1058a81072e 0x133c15081551b86 0x122c1638081094a 0xf5c48a81330ae6) (w 0x96c27988891336 0x6347e1802d004e 0x1964331865f0cce 0x3f7c0158909031e)) (q (w 0x3ec02a8ed30092 0x285457f80370532 0xde006808d016a 0x3ec01b80dd09f5) (w 0x23405a890900aa 0x196449d4037801a 0xdc50a85730093 0x23400680b51da6))) (q (q (w 0x3ee0068f7a80ab 0x288407ec0271f61 0x34484893301f6 0x2d401b8055011a) (w 0xb41eb8080806f 0x236331818c80ab 0x3744d940b59da6 0x1640568e5481f7)) (q (w 0x37405b8a2109ee 0x46e78f802c815b 0x3b4a09ac2c70059 0x51e0068037061e) (w 0x21fc01b8de71259 0x26fc05f4155801a 0xffc2938b67022a 0x51c01b800d031e)))) (q (q (q (w 0x3601b83d502aa 0x3f0a01bc1fb0221 0x390a088c5ab1f9e 0x4441dd83b71dda) (w 0x3a9c2174115831e 0x51e2ac86931312 0x328c21f8059099a 0xf2c482800d125e)) (q (w 0x27241d58921072e 0x51a0aac111077e 0x40b40aa80a70152 0x4740898161138e) (w 0x5b40b4816500ba 0x390c1b78031022a 0xedc1dd89211392 0x63c1cb83ab077e))) (q (q (w 0xf2c482800d125e 0xb5456140a78222 0xda4089c3f90586 0x36bc0c7805b1c86) (w 0x44a08ac111014e 0x51e08880a7031e 0x1fa406a8e410d25 0x4e40a0888f1242)) (q (w 0x1ed209cc345120a 0x1b2c34b81392096 0x1edc3d8875f13d2 0x5e42b0854f0b5e) (w 0x4541e5818f1e9a 0xdcc4e38509068a 0x390c164800d125e 0x29c6d7814706d2)))))))) (q (q (q (q (q (q (q (w 0x390c1648d0f0222 0x36bc0c7814706d2 0x118a09cc111014e 0x2b8c30786930f0e) (w 0x24141a2837306d2 0x47c2a785610796 0x262406a81131e9a 0x4fc05580a5111e)) (q (w 0x27c7a68921026e 0x45409c80b7027a 0x34497818f014e 0x27e08883cb120a) (w 0x27c423819d179d 0x6845e7409f8222 0x27e088809f1042 0x44404f83cf2101))) (q (q (w 0x29e0998ba8813f 0x2ae2b886a10b69 0x44e06a87571d05 0xb44b18079179d) (w 0xe5c2c84115879a 0x1edc34b87750dee 0x27c09bc5b513ee 0x27da08ac1151272)) (q (w 0x158408a89c90d32 0x198c3484115813e 0x4f630382408273 0x24ca0a0c9730059) (w 0x11fc6e241478da6 0x55e2e2902882ab 0x5862b0903706bd 0x16d20b2c20b16b9)))) (q (q (q (w 0x66427341699d92 0x5b64f4870f0f2e 0x5d60168ce91565 0x4a0c6c43f0b2d) (w 0x1c8c1a68b8b0262 0x228448d87750e62 0x29b43cd88f1121e 0x4a098c0c91966)) (q (w 0x4bc39087110eda 0x39045e0875d0eae 0x23ec48b834d05ca 0x4c445789831262) (w 0x135403f40c98192 0x16c77d883d1786 0x27cc32c8e9280ff 0x9cc3a141319c8e))) (q (q (w 0x126448b4193842a 0x666340867f05ca 0x3904021c3e10085 0x3cc40b48912833b) (w 0x5b43d88bee8343 0x6406a816912d2 0x69e7648bee834b 0x6a65d4855d0c75)) (q (w 0x9b43b681130c79 0xe7c1728c9911ba 0x49609288848227 0x1d7c389819d11b9) (w 0x2c446b5419d8eea 0x6ee06a900e836b 0x24120eac0d514d9 0x371c81e80d50cba))))) (q (q (q (q (w 0x23ec477885683bf 0x35409241f780de 0x49648588711c46 0x30b40fb847f0ec1) (w 0x1a6433f87db0f32 0x215a0fbc499024a 0x15b478180a103aa 0x37fc56841fb8ad6)) (q (w 0x173410487bd03f6 0x4940fb86ff0b42 0x1bc42b41258932 0x7de1cf8a5f0786) (w 0x148a0fdc39f15a5 0x35fc442420d89fe 0x1c6b942158dfe 0x93e3b68bbc8497))) (q (q (w 0x96e1cf852f0e55 0x10a2146cdbf205d 0xa347ca42a18816 0x13947d88a9319b2) (w 0x35417d88f68573 0xa36284828c8587 0xb5a059c0b30255 0x373431c86bb03fe)) (q (w 0xb2631f8e1710de 0xb3e6488b25136d 0x242c4ea839f164d 0x25bc6ba42d7927e) (w 0xbee2de81c685df 0x71a15ec2bd1e65 0x28246ba82b50a4e 0x66c4b7883e838f)))) (q (q (q (w 0xbfe498817b061a 0xc364cf8581149d 0xc3e6638ea7149d 0x228c3b984331809) (w 0xb40578ca71536 0xc4632f89210cce 0xe941d385150829 0x1a642b38ae10b6e)) (q (w 0x23c457683111252 0x2464450890f124e 0x3832188c66b0bba 0x293c65380af20d2) (w 0xb44cf8a931216 0x2bc42b43158cce 0x15a458882cf1d22 0xcae31f8a4f0ac2))) (q (q (w 0x219421a852b18f5 0xe7442089b7056a 0xf0c1a980af01be 0x40a4653832b11fa) (w 0x37e0998667005a 0x14542b1807300cd 0xb941a78bc1022a 0x22f44d38cd9149e)) (q (w 0x4cc32f80df198e 0x35b42b08b2480cf 0x2bc527863f194e 0x19c47989331f62) (w 0x4cc333802d062a 0x2ca033c1430622 0x1d741f68d4f0452 0xe6c1cc83d90ee6)))))) (q (q (q (q (q (w 0xb941a783c31782 0x159c46689b5121a 0x2ce0998667149e 0x23f406fc39f0785) (w 0x2ce09980b31342 0x250408ac567149d 0xc34059832b9266 0x50c188813300ce)) (q (w 0x11f42a540678bba 0x4cc1eb80810d8a 0x24bc01583950932 0xb40bd8067001a) (w 0x16ec4b640678cce 0x3ebc4db84491622 0xc468148ca7015e 0x20d40e282bd0569))) (q (q (w 0x3c0c71241c592de 0x24a434c81c510b2 0x249c49088f10622 0x199c016865f121e) (w 0x242a0e2c14300ce 0x360215eca930622 0xba45a582771b76 0x1bc2dd8b110df2)) (q (w 0x3ebc224831112da 0x9de31f9029194e 0xd4c376896f108d 0xaf413b8cd915ee) (w 0x9de333802d0cbe 0x30b44b78e2317e5 0xb5c2e58767109a 0x4cc49f890b13aa)))) (q (q (q (w 0x200439880d8857b 0x4940fb8e07093a 0x1bc44e890d10ae 0x4cc32f8359069e) (w 0x243404b885681b3 0x16841e183e9113a 0xbbc5e041258266 0x364092806f05ca)) (q (w 0xaf4099865f0cd6 0x20dc4b7885a81b3 0x23cc4a0835305d6 0x4cc13b82bd01b2) (w 0x19c2ee8143038a 0x496246870a81b3 0x19e0bd806701b2 0x36648c81a10569))) (q (q (w 0x3d7c40889150099 0x95c35c80dd00da 0x5441a80d9046a 0x293c382811f0dfe) (w 0x2bb40ab89290ace 0x2284493892111e2 0x3c6c32f89191236 0x361200ac66700ce)) (q (w 0xb6415a88470186 0x4dc1cb84e50a2e 0x181455089c30992 0xd7c0b08e430b0e) (w 0x33645278af70ac2 0xc547a78cc71f62 0x3c6c016865f02ae 0x54099866700ce))))) (q (q (q (q (w 0x23f408a890c809b 0x95c2f58c7081bb 0x29a427f897f0416 0x50e4d085c51752) (w 0x30c06a82570569 0x5844ef814282c3 0xc3a0a1c34f0266 0x50c19541a18cbe)) (q (w 0x13418680dd0342 0x19c78d80150266 0x1ca40e340158cce 0xe7415782d90eda) (w 0x1324165404d8266 0x25bc42388c3072e 0x3e54099804d10d6 0x25c4b7886a809b))) (q (q (w 0x1d041cf89df1aea 0x2bdc099804d1fba 0x3ec47ca88bd19b2 0x19ac78d801503b6) (w 0x5603386670cbe 0x55c088848d1331 0x26340548318809b 0xcc16d84b71996)) (q (w 0x10346e48603071a 0x3d206ec5c51b32 0x47408b802f0152 0x135c05d82bb1d82) (w 0x37460586051202 0x24247e185c51b32 0x123448e800d031e 0x5438583d7009a)))) (q (q (q (w 0xb432f817b00ce 0x202421a40158cce 0x30c680820b10c6 0x27fc7208d4f1196) (w 0x2a6c4db876d0eae 0xb9481480af194e 0xfea026c8fb069e 0x29f4360863d0d3e)) (q (w 0x3441e18431098a 0xa145ce8ae10ede 0x1a648178f63073e 0x23ec1a7804d1322) (w 0x245c4c188af07ae 0xbfc7ef404d931e 0x17ac043406782f6 0x95c35c86cf0416))) (q (q (w 0xa343ab82b50662 0x16441a781610eda 0x26441eb839f11f6 0x1340ed81571302) (w 0x24c47ec898f00ce 0x199c0168015122e 0x23dc817896a802b 0x136496891312d2)) (q (w 0x165c151839719c1 0x100c63d85e71b02 0xb481484ff1d96 0xe5c164406787ae) (w 0xa542308d2d10be 0xb44ad892d0522 0x142403382b481bb 0x244c49683d701ba))))))) (q (q (q (q (q (q (w 0x256c4b4817b2046 0x1d2c78d4067802a 0x356a033c06701bb 0x19c1eb802d091a) (w 0x1e82033c01502f6 0xb2437c829d1722 0x384207ac63f0076 0x320c3d086f7086a)) (q (w 0xad406180f50b86 0x1f545e083971396 0x23dc47082e50786 0x24b4489902312d2) (w 0x7d2088c01502f6 0x9cc11887c10736 0x14240ea411d8a06 0x19e03381108287))) (q (q (w 0xe7c1eb83c311ed 0x408c4b4896b02ea 0x19c0bd892d1226 0x40dc4db4067802a) (w 0x188c2a341119922 0xd7c42f8afd055e 0x2f2c76541a192c6 0x181455089c3026e)) (q (w 0x68481b85871c8e 0x258c152896912b6 0x68611a80af02ae 0x6860d082fb07f9) (w 0xe5c2648b911359 0x29a416c885f0416 0x68415a80d5089a 0x1d2c78d88f711c2)))) (q (q (q (w 0x24b4489902302ae 0x686033801502f6 0x7164968fd512d5 0x217c81a896f12b5) (w 0x29f44b1861d0c32 0x20ec0b089ff149a 0x230c4ef876d0ede 0x71447b88e1009a)) (q (w 0x244c811896b073e 0x19c00a817b125a 0x19e00a89590342 0x2cf4769896f17bd) (w 0xb3c7ae41a182f6 0x540d041c58c7e 0x27044ad401580ce 0x71e00a87ae80cf))) (q (q (w 0x2b425d84d302a5 0x7d60e484f718f6 0x1bec0bc83210d79 0x5ac290864500ba) (w 0x1b441181c903ea 0x30c15a8a4f0ac2 0x1f544248397141a 0x1a2c1e188ab0212)) (q (w 0x5ec4839027037e 0x196400a8fe70266 0x542ee8fe70166 0x1a3403183d28167) (w 0x1e840fa88170566 0x13fc28a80c318f6 0xe5c4e582b512d6 0x37c6448bc11076))))) (q (q (q (q (w 0xb941a983c3040e 0x229c4b488f711c2 0x5ec059896512ba 0x540e3907f0266) (w 0x545d080151a82 0x7d64e089128167 0x27040fbc7d312c9 0x124c507805e8463)) (q (w 0x7341028c7b09ee 0x273c06182b50a62 0x4243ea8849141a 0x1a2c1e180df1156) (w 0x4cc4839027037e 0x5405981c720fe 0x17e00a8fe70cb2 0xad42cc81cd1f3d))) (q (q (w 0x1f544e5883b12d6 0xb941e1835301be 0x17c4b488f711c2 0x540e3907f0266) (w 0x17e00a8ba10166 0x17c00a817b097d 0x19e0d180668167 0x17c0bd86591da5)) (q (w 0x1f4c05941c78166 0x29940fd896a84ef 0x196459e8fb9040a 0x24bc0bd907d0266) (w 0x9dc0408ba1001a 0x17c00a80b3038e 0x17ca02fc0151516 0x29c5348f2f0416)))) (q (q (q (w 0x409c4558161010e 0x25944cd89c1120e 0x2cdc035898b1246 0x540a6805f002a) (w 0x29e32c806b80be 0x29a4278820b1061 0x114c0b0825718e2 0x322415a84ff1156)) (q (w 0x256c47b88e1040e 0x5ec053902312d2 0x5402f806b0fa6 0x1ae02f8015029a) (w 0x2a2a053c2070569 0x3b4a035c01500d6 0x540bd81db1fea 0x68c455806b00be))) (q (q (w 0x2a2a02fc01500d6 0x326a00ac05f002a 0x16ca02fc17b07ae 0x39942b9406b8ae2) (w 0x20ca059c1c900b6 0x3fcc02c8a1709a2 0x27d20e3ce8f10de 0xaac2fa87171e8e)) (q (w 0x2e1c13d8c911b02 0x2c4437c869709a2 0x122c12080591626 0x199c4b48e8f0c7e) (w 0x9de104809c83f7 0x18f43df87910156 0x15bc03a82950702 0x2b5453e87b30dce)))))) (q (q (q (q (q (w 0x1db43b7877313fe 0xe7c30b854307d6 0x7ec532896b0522 0x199c4ae88a712b6) (w 0x9e402f83d7005a 0x17e00a85dd02f6 0x1d62ff869d0f89 0x163c42b8a451535)) (q (w 0xe5c1ce86f90ac2 0x60c19741fb8c7e 0x33fc172834f0786 0x9ee068827284f3) (w 0xfac3b6875704f1 0x17c3be8eef03f6 0x18fc58482a31e6a 0x9ea13cc0151d1e))) (q (q (w 0x9cc3a4427b825a 0xa76068828d84a2 0x1d0c2168ae50255 0x37c0c18f62855f) (w 0x5ec67f8ec3069e 0x17c79a82791dde 0x19a4097827a8307 0x23844b580df1ec6)) (q (w 0x3bbc0c188a711ee 0x17c33586170bba 0xfea0c1c2791e6a 0x1dbc262843114fa) (w 0x60e610818284f3 0x2c444f08e951145 0x9ee0ad848b0482 0x11e43de878b04ed)))) (q (q (q (w 0x1ac737851308ca 0x2b544f487b30d96 0x1db43b8877309c6 0x150c2ee83ed01b2) (w 0x1a6448c891b002a 0x8cc03a42bb924e 0x32e457082850a2a 0x1a7c2d940758d32)) (q (w 0x39bc03982f5057b 0x22dc3d880cd01a2 0x8cc11486c913d2 0x246c03e866b163e) (w 0x24a41d383a51142 0x1a6415d80750cce 0x2bb448c827b1252 0x246c489892711e2))) (q (q (w 0x19ac00a86170bba 0x383215dc18300be 0x56c01682c9994e 0xb3e4b4890b00f2) (w 0x13cc47e8a7913e9 0xba42fa8d7d0bce 0xb41638ca71b02 0xb3c1e188f700f2)) (q (w 0x13441cb8559023e 0x2c4c58886f90d2e 0x28ac245824100b2 0x9ca167ce8f0c7e) (w 0x1a1410487bd00ee 0x185c2b08559092a 0x2b543d985b305d7 0x1dcc08f812f025a))))) (q (q (q (q (w 0xb9446e826d0eda 0xbac37442ef873e 0x2c7c3ec87f704de 0x10c1a3876513fe) (w 0xe7c1728617045e 0x10e096812f023e 0x289c7b182630539 0x185c097812d0086)) (q (w 0x127a021c2ef05ca 0x1efc3c8856f0412 0x1dc06682f50b66 0x1f640c28bc700e6) (w 0x1d9c3b287110f66 0x185c2a1804305ae 0xb944ea88c91362 0x10e4b480791216))) (q (q (w 0x14243de878d04ed 0x15bc122869d0812 0x1ecc64a806b1cde 0x1dcc56a8a7d13d2) (w 0x23fc3b6876f0ee2 0x18f415e42458d32 0xe04737827780ee 0x20043ff87130f66)) (q (w 0x2c7c13782630dca 0x33b446e85fb045e 0x24341cf8699048a 0x150c2ee88ff113a) (w 0x220446942458c2e 0x84c4e9429d98ea 0x2024309829d023e 0x82c06182b510e6)))) (q (q (q (w 0x286472089e31196 0xfb43b6875713fe 0x17f2109c34f05ca 0x2cc2d988cf0ac2) (w 0x39bc1788ecd0392 0x1d743ab87b30fce 0x2c7c11382291a9e 0x17741cb839b0732)) (q (w 0x23341a7807d0cd6 0x48c439811f136a 0x98c13982ae8167 0x39041be801d0452) (w 0x1db43ab89ff1432 0x4bc09680b30b22 0xd3c17286170bba 0xa32059c9b5119a))) (q (q (w 0x1d643b189d300e6 0x34458f82291a9e 0x2f041cd8399019a 0x26d410980b30786) (w 0x1f43358617119a 0xd3c172802d058e 0x2ce17a869e80e7 0x78c06885150b9e)) (q (w 0xa14570812f025a 0x37c5138f631972 0x1cc109c39f0d32 0x1e412282e5069e) (w 0x1f415d82cf0086 0x54335805f0306 0x15c404d40738bba 0x4bc06887010a2a))))))))) (q (q (q (q (q (q (q (q (w 0x3d8c56a8cb915c2 0x1db4172839f01be 0x23dc4708a6512d6 0x1cc4ae88a7009a) (w 0x1f433585dd0086 0x17c0c182bb059e 0x48c13c4043802a 0x40bc65c828515c2)) (q (w 0x2a041cf869901be 0x264c4cf89a111fa 0x60c15d82cf0086 0x10e00a854300be) (w 0x1cd42f8405fa0fe 0xad42bd842709fe 0x87c72089e30186 0x1e3c016875713d2))) (q (q (w 0x31d457d876d0ee2 0x5ec2c983ed0b1e 0x2bec7384073803e 0x1a143ee875f1432) (w 0x9cc3df87430412 0x12543c780110c7a 0x358c7a8858f18ea 0x5ec08f812f025a)) (q (w 0x4600f88c10c2e 0x1e3c2138ddb0491 0x212415a858f18ea 0xd4c3ea8397141a) (w 0x409c03980110786 0x5400f81bf120e 0x270432c85dd1fce 0xa7200fc05f0086)))) (q (q (q (w 0x15ec404858f1cfa 0x232c10580c310be 0x1d5c4ff8d4f1c82 0x2c8c04e407d85ca) (w 0x82409587590fae 0x163c39d873f0f16 0xe5c1cc89cb0e0e 0xfb42c882ad0562)) (q (w 0x13fc289807d0eda 0xb941038c89056a 0xb41eb88f711c2 0x2574453896915f6) (w 0x150c2ee801f12ca 0x17c02180150c2e 0xbbc1cf8074803f 0x26ac4839027139e))) (q (q (w 0x270432c8fe71182 0x17c02180150bba 0x19b4575407d803e 0xf5c02689370ede) (w 0x25ac57d839f005a 0x7c03e896514ca 0x10c6a0805f0086 0x7d406c88f0803f)) (q (w 0x321c00f80150de2 0x1ecc13b8bc68087 0x23743b687730e52 0x143c386405f8836) (w 0x1ac11783470d42 0x29f43b687ad07d2 0x1f6280872b0e52 0x2763c88a6f0941))))) (q (q (q (q (w 0x4b413b863d0f5a 0x1f45e3807708fe 0x27541cf805f174a 0x106c4d888c91216) (w 0x1f62848ba480bf 0xad44e082c300be 0x542a1838b0de2 0x3f9a02fc043003e)) (q (w 0x6ac15a82c300fa 0x171400a805f1382 0x18f404e405f803e 0x1db403b847f025a) (w 0x2a04161902f05b2 0x1e401683d711fa 0x1bc44d082b5073e 0x7c00a85430716))) (q (q (w 0x17c4cf88b30086 0x3c2021c05f1fea 0xa441f582950826 0x8c456805880bf) (w 0x22a41108831071a 0x2dcc42f856118ea 0x17141c989f119be 0x20ec02f80c30522)) (q (w 0x14241cf834506b2 0x2fba011c96912d6 0x1f63b9805f8f66 0x8c78d409d8bf6) (w 0x25ac15a809d11c2 0x543e1838b0de2 0x8e4b489130b8a 0x34bc6bb8b070875)))) (q (q (q (w 0x95c35c8b8d0682 0x8c0fb409d8b8a 0x36600f804312b6 0x36447b81ab014d) (w 0x25a44ad802312ca 0x5400f85c50086 0x8e06a8f62803f 0x2efa021c0d502d9)) (q (w 0x18fc12086310536 0x1f743af83e6814f 0x17c434080c30416 0x320c21085c109f6) (w 0x216c30986030a56 0x29c4a086990626 0x29e48788f305ca 0x229206cc63f17cd))) (q (q (w 0x93463a88e9071e 0x1a641898d4b10b6 0x155425180d91282 0x24fc00a80a71a2a) (w 0x29e48788f305ca 0x142406a814b07c5 0x23cc0a380a7056a 0x5ec76b802d11aa)) (q (w 0x7c499893f002a 0x13dc25888a4814f 0x52e0b58e89058a 0x52c15a8509034d) (w 0x3b5c46a88f3028e 0x5ec053845508b6 0x24b4499893f002a 0x69c47940a7803e)))))) (q (q (q (q (q (w 0xad42848ed711aa 0x24fc00a80a70de2 0x12400f892d1266 0x25aa00fc01f125a) (w 0x5ec6e840a78cce 0x51e00f83d7005a 0x25bc0a8414b8462 0x13dc7c487171c26)) (q (w 0x1474251855917e2 0x54604782cb0822 0x5b6471848b1ddd 0x56e0ad8b110591) (w 0x231c426896f10e1 0x5b40ad89d50b96 0x25dc06a82e5005a 0x56e15a89271216))) (q (q (w 0x14342bb809b153d 0x48403b847f0eda 0x164416c8cb915c2 0x228448d85a110b2) (w 0x26e494869901aa 0x10c20e872d188d 0x26c4b78343106a 0x9ec79940439252)) (q (w 0x244c4788aed0086 0x5440ad808f056a 0x5400f817b0296 0x2b6c05281188087) (w 0xf141558def0cf2 0x15640af8b4b03ba 0x1be426884df091a 0x28ac06c8b131622)))) (q (q (q (w 0x21ca04dca590c7e 0x29642b87270046 0x48c1e1848d19fd 0x107a052c5a1014a) (w 0xfdc7b1896b08fe 0x2944b7806f138a 0x56c04780430136 0x5400f8151056a)) (q (w 0x2e42021c14b02f6 0xadc317845b19ae 0x9ac607855b0ab2 0x466021907e814b) (w 0x168409183c311a1 0x542c285831886 0x1b410288068243 0xf0c1a9839d01de))) (q (q (w 0xd4c077415b8b46 0xf0a0b6c06f039a 0x5b40ad88f71396 0x9ac05285bf023e) (w 0x48c1e185a2814b 0x113a0adcc430b42 0x12c479e416d9ec6 0x3374293842709ee)) (q (w 0xd3c0b680c31aea 0x7c0ad806f18ea 0x19b43724183802a 0x1dbc1cf8a7d050a) (w 0x23dc0268a6512d6 0x484052818312ca 0xaa400a801f0232 0x1ca052c14b0086))))) (q (q (q (q (w 0xb943ea86590022 0xad483f85a3069e 0x10c2ee82a9014a 0x205a008c0150296) (w 0x26541f681d10566 0x217c3ab811f0eda 0xb947fd8e410faa 0x259447b88e101aa)) (q (w 0x29415a907f0022 0x5400f814b0086 0x3541a7816c8023 0x25aa039c15b00de) (w 0x1cc47b88e10046 0x29415a907f0022 0x7c0a580430552 0x38dc8058dee8023))) (q (q (w 0x1104228881b0926 0x17145dc89f111b2 0x1c7c16d4023813a 0x10e2e2857f187e) (w 0x37f417c81fd1c01 0x3cf422a8221071a 0x17141c9809d158e 0x8c021817f07ae)) (q (w 0x7c04e8393028e 0x442e2817b002a 0x12a43f680868047 0xb2c039c5c516f2) (w 0x16422088d8813b 0x572052c5c51772 0x5ec2d086591ac6 0x20c453787148233)))) (q (q (q (w 0xb4375821f0eda 0x31d479e8afb0cb2 0x125425a80430232 0x1cc04e80a505b6) (w 0x17140d582b50586 0x7c00a80110046 0x1f840b284ea8233 0x1343b6875714de)) (q (w 0x125408c88f711c2 0xb0c03980a505b6 0x171401181ab056a 0x3b5c008c0150022) (w 0x7c0a880488047 0x296008817b002a 0x28a408cc8c710b5 0x4862d585430b0a))) (q (q (w 0x20dc4e2851102a9 0x25020a3c8f3127e 0x5ec04d896f0232 0x243c47982e50242) (w 0xad406a81470092 0x8c46a88f3014a 0x24b4487801f002a 0x27402440238022)) (q (w 0x7c49680230296 0x142008c011002a 0x7e2b0800f1a12 0x1b42011c0670021) (w 0x19e5888c91194e 0x98c15784670141 0x32541be86e50d96 0xe7c34c8a1b0466))))))) (q (q (q (q (q (q (w 0x7c0338051008e 0x1d8c53e876d0fce 0x1d643ab899b005a 0xb944f186590cce) (w 0x3b4c01180811502 0xac49786170bba 0x22cc0068aff072a 0x440bd81a31326)) (q (w 0xb47368298803f 0xcd44f78667084a 0x12d42a68bc9187e 0x184c2c4858f05b6) (w 0x35a011c5c515fe 0xd6c34d86d111b6 0x15ca017c02f02ce 0xe2c1d4802f00e6))) (q (q (w 0x31d442a88b51fea 0x63c00a8ed30046 0x5ec50a8aff1212 0x7c008800d0346) (w 0x8e0bd8124803f 0x414a017c5850125 0x2cf2023cfb90cb2 0x66c023802f20ee)) (q (w 0x440bd80a30046 0x36a00fc01f002a 0x285430986590916 0xbe496893302f6) (w 0x2c446488b851ad9 0x2a40198d12808f 0x15640e78ea902e6 0x11c07e813f016e)))) (q (q (q (w 0x2854484800d031e 0x5ec756802f1266 0x12400a8011003e 0x3f2017c01f125a) (w 0x16242c782db096a 0xcc42a80fc8067 0x24cc0bd8ead002a 0xbe017801f0022)) (q (w 0x4400f80231515 0x7e06e8011805e 0x336466384e50349 0xd3c7cb402f856a) (w 0x168466c8a931fba 0x170c0178c830482 0x7c00a85610022 0x3f32019c0111156))) (q (q (w 0xbc2e186031466 0x22ac00885c31906 0x4400a80330c26 0xbe008817b0316) (w 0x320c747833d1731 0x14240d240338b86 0x22f40594047856a 0x84c7ee4049934e)) (q (w 0xb941a780470066 0x331c7ca80dd19b2 0x4400a88ab1526 0x440bd818b005e) (w 0x12ac28985b4805f 0x3ec2023c06b1cde 0x2ea2017c011005e 0x14606a85090246))))) (q (q (q (q (w 0x442033c0111525 0x1ae2c783dd1542 0x3e0c0f681ef1719 0x26e257858f10aa) (w 0x30204ec0111f29 0x1dcc42387b304ce 0x48c1ce87f51186 0x197c1a7817b10d6)) (q (w 0x26c213806a8143 0x11a4413406b8356 0x30c0608b7f02d6 0x272c46182d91076) (w 0xd3c257817b1ac2 0x5140bd806b0142 0x344066875a80d7 0x22f4023827705b2))) (q (q (w 0xd3c32f8e6f134e 0x40bc3b987b3073e 0x339c30d8afc808f 0x5ec42f8d611d9e) (w 0x28675587768137 0x47c73e8c4905b1 0x11c4b1809b0142 0x1dbc3b98a7d0f66)) (q (w 0x1ac7ee839f205e 0x11e0a284af069e 0x2e9442f858f026d 0x33641a780d5089a) (w 0x27402382b50a12 0x54008802f003e 0xae47ee406b80ce 0x27402382b500d6)))) (q (q (q (w 0x19c0178011002a 0x22ac0088cc7003e 0x440bd818b0022 0xbc0088fb0805f) (w 0x11e51d8c3a805f 0x19e017808f0029 0x3546b0847f0e89 0x3364172834f0786)) (q (w 0x2df41cb8a931f2a 0x117c15a849509a2 0x5ec74780331732 0xbc00f8011002a) (w 0x3444435406b80ce 0xf0c34c876f0246 0x33647ee82e50b22 0x1ac2d08a931f2a))) (q (q (w 0xfa2035c01f0022 0x134422f408f94a2 0x3a3c0198b7d1732 0x3e547b18fdc8067) (w 0x35d404783970066 0x1ac037896f138a 0x7c008802f002a 0x7e00888ab00ce)) (q (w 0x446d98a3d0595 0x22ac00a801f005e 0x560088fb10022 0xbc00a80231155) (w 0xf5c7ae40158022 0x540c880150b92 0xf1200fc0151372 0x15cc2a88def063e)))))) (q (q (q (q (q (w 0x18fc0e3886f1612 0x547b440239456 0x3c540fd84b2805f 0x8c15182c71dde) (w 0x2bc5dc832502f6 0x40a47ae81af003e 0x2c34126863f0c5a 0x8e01780150b92)) (q (w 0x227c160803b2071 0x40a4011858f1622 0x542e48f5d161a 0x544dc801f015e) (w 0x1bfc7728548803f 0x544dd4023922e 0x13200fc01f0067 0xd3c3ba83d7029e))) (q (q (w 0xb464a8ae11002 0xe7c81c869911f2 0x1d2033cf691e2e 0x22e448182ef069e) (w 0x1ae1cf86631346 0xb942f087571431 0x258447b89370eda 0xca47ad806b009a)) (q (w 0x3c5434c839f00ce 0x547b48f172072 0xce019866b003e 0x7e00a801f1e26) (w 0x19e00a80331ef9 0x10c40688d110091 0x2b843b7812f025a 0x37c1428cf91ec6)))) (q (q (q (w 0x83c172834f205e 0xe7c03386991eae 0x540198ec5003e 0x7e00a80330bae) (w 0x2112019c0152071 0x165a024c86912de 0x57c7a84067890e 0x3641e284d1189a)) (q (w 0x19c2a28b131622 0x3ebc6cc844912da 0x542e4863f1eba 0x19e00a8f17003e) (w 0x26ec03380151371 0x18dc56f4067802a 0xd647b289c480d7 0x9c409983fa80df))) (q (q (w 0x10c40ee868f02b2 0x29f44f486c9091a 0x174423385bf13fe 0x1dbc3b88561098a) (w 0x2b8456f84ff0eda 0x5ec0378cf90bf6 0x1a6430b866b0b56 0x78c134406f873e)) (q (w 0x1b9437384670966 0x19ac46e876f14fa 0xd5c1aa839f0d32 0x98c4ae8c4480eb) (w 0x126c1c08f19007e 0x23e389817b11f2 0x31fc0f281e70d01 0x1b94373846704de))))) (q (q (q (q (w 0x123404787dd1002 0x185c335817b00ea 0x19c017839f0d32 0xd5c1aa8015003e) (w 0x17e44ec40758066 0x123413881e505c2 0x27a424d837f0d92 0x1db43b8846713fe)) (q (w 0x17ec5708adf098a 0x1bc4b7807519f2 0xcc34c802f073e 0x19c00f801502f6) (w 0x6c2019c0151372 0x277479d834f07ae 0x4cc091857880df 0x1a3c1f882710f52))) (q (q (w 0x27a4364866d0862 0x1dc42e8846713fe 0x2b8456f84c50eda 0x284c0378cf90bf6) (w 0x3cec34c8f05073e 0x7c2d580670066 0xfc45d401f802a 0xe0c5d886e301a2)) (q (w 0x1c4c61687f7030a 0x1f743ed8ad50e62 0x7c7bd40338ace 0x18c08e401f802a) (w 0x174c2e886e480c7 0x1be61b82ca80cf 0xb0401d82590ef5 0x1be44db8687078a)))) (q (q (q (w 0x18fc11a8b111626 0x26e481488f9005a 0xd3c0a788e08077 0x1dd40dc8dcc80eb) (w 0x2fbc4fb87b70d2e 0xec15a850900ea 0x3c5431f802d1a52 0x7c7ad89b911f2)) (q (w 0x18c407403b802a 0x33c0698775113a 0x2ea43db85d301aa 0x18e2848bef13ee) (w 0x26e4037c63f00dd 0x26ec00f80150076 0x5478b80152072 0x23e08f80f08077))) (q (q (w 0xad4161850900c6 0x15cc0fd83e920aa 0x18fc0378c331e2a 0x40e44dc8f5b00ea) (w 0x7c01d8015005e 0x5478b80151376 0x14bc3b7804c8077 0x7c0ba839f07ae)) (q (w 0xbc7de8133149e 0xec36f80150652 0x1244b78f6a80c7 0x7cc17688c31aea) (w 0x43a3875304a2 0x25401f809703ae 0x27fc45f838103ca 0x17ec4ef876d002e)))))))) (q (q (q (q (w 0x18c78a83d700ea 0x5d430b8fbd0266 0x544dc903911f2 0xec1cf86df003e) (w 0x544dd866b005e 0x23a463b85a88003 0x2402580650556 0x158460c4017895e)) (q (w 0x47c16e87770d26 0xfe25782d9065e 0x13fc3098b051739 0x16945bf8d371bde) (w 0x51401f80c3111a 0x1d5c1cf817b095e 0x1dbc53e876d13fe 0x23c16c403f8bf6))) (q (q (w 0xad416185090097 0xf5c03a85fb007e 0x481c839f1e2a 0x5400f802f0076) (w 0x61408f83e280c7 0x540318f5880cb 0x14240ef804a80c7 0x6ac817834f056a)) (q (w 0x171c2eb8f57041e 0x540bd903900c6 0x4017803b073e 0x298c41d404b803e) (w 0x7442ac8f19092a 0x126c4ca896f0b0a 0x29bc16182d9023e 0x17ec01f876d056a)))) (q (w 0x23e401683d700ea 0xec1cf80152072 0x5ec00f8001005e 0x26ec00a89b90096) (w 0x547bd4001802a 0x5478a40018002 0xfc0010346 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116998273186660383),(1,8671010151721199214625),(3,98967590600839),(5,98967590600843),(6,1761313),(7,9335137991967364071457),(8,9150643533478849101855),(9,29233222134314316329594321042099601097795785900042),(10,1117019714067316767),(11,343044673616614768745893196732674589417586),(12,14362787926),(15,9150593972442067640351),(16,1121528813467697312),(17,856722215074999740898906423327),(19,8671010151720326799393),(21,8265006138415519318049),(22,1425454),(25,2274316929346837185779800220073788976749412770332700524562),(26,869281600038428811),(27,9298275986130812846194),(28,326710122738502948880034163708071736770591),(30,71946777681972486200700469567958466566),(33,343045836792535510081774765780566616981618),(34,19109802617489906538005272892369387551),(35,1013430323286057007),(36,8892366595144202551320),(38,792357796619728951528634564640),(40,299610809168186892725269028893),(41,326707297479799010224456539914513796038687),(42,3624255521),(43,16174915777),(44,14228750536),(47,1932110767105695776),(48,7121289984850552684678),(50,5801311425435917693062990772035606),(51,208915598712892),(52,309521584070576447957808676896),(53,71633467020638500919115808),(57,71032915284526946693070962),(61,1139532212364083233),(62,1445722007349682208),(63,616566985867926131068355354738),(64,12214255649),(65,284745856257174233466464870422),(67,71032915243979706371031154),(68,12953305118),(69,8117414166479464726673),(70,8486511185786644848673),(71,794823697488902752330318045206),(72,1116976275706552375),(73,123709823328401),(76,1013431425616298014),(79,128649974784033),(83,16912449583),(85,1010265462141132823407740248096),(86,4462664967887481000125215976611985),(87,139104395567159),(88,6862900449927347257377),(90,1035951072483721249),(92,127008157278374),(95,8302016736099256500381),(98,124256760250451),(100,36225357568351563639451569706118668313),(112,8855446079355464384624),(113,8855301933380928413729),(115,121510196510920),(116,123148456697881),(117,8671010164365583343730),(118,8117553798961654112403),(119,123709487775768),(120,794823699591872109683300106262),(122,23112760260770772661238221772779503024629979996192),(123,106112536551457),(124,131951194357894),(125,1035946122064060530),(127,1139547609352282265),(128,14564360395),(130,276895188119542529707702894009510433681369394770706466),(131,139103322218696),(132,39881261899389527615064919489227513878),(133,1040449725651321031),(137,37361029557394780168056576227783341733437218488351),(138,4612122917624323768346),(141,475423383278327734429534240801),(149,767611684168065468537604784168),(152,1121523312889266344),(154,132503030603822),(156,8486511197880870182991),(158,9335174025712856965339),(160,1121523314097201198),(161,2454456317570696583682623694700575),(166,131956496613490),(169,4462669911486872350414054800654482),(171,9335137998015349604466),(176,71032915135853724371771415),(179,8892371075658583056529),(180,29319698144468332349489183),(181,119311441690777),(183,596758130411793599123986063393),(184,41377110001513574599895724425747832977),(186,76170370280931170084716575),(190,1008911879311319073),(192,1058456975187476648),(195,139103053217825),(196,10201473048),(198,1139543212648243388),(200,15436529718),(201,252553672137058329290067755014),(204,916141522391061676920597569591),(206,589389831027239135962893374267281216110614),(208,1085473068547317791),(212,36558212231945481790115630299211882518),(213,8338914727845095194738),(214,1966239),(215,1062978719373975691),(217,75264524664630714949877933),(218,626470506329994801637519245342),(219,299616552598978336931411582998),(221,93695994163116321102151711),(224,1121523315976626377),(225,1085491219952558233),(226,42041866001037801539708846796757508211),(231,581898015048859899945064489075),(234,284753715345052498620269723679),(237,1058472921126355058),(244,91819019944070),(245,94018043199622),(247,124804368777350),(252,95117554827398),(256,9187564043225642967215),(260,194620672491619),(262,846816881335075775312286113862),(266,37222805907832086584262199461485469718),(267,9187577559523090161840),(268,9335174030110903435477),(270,616563963000100890667562369176),(273,819750800968704134),(274,1013430877135569050),(278,76171514199764861501964403),(282,121510666362994),(283,9335174030110031011954),(284,75264524664630714949877934),(286,14228750535),(288,139103053766856),(289,127006882013353),(291,136905573990569),(293,69823804974935439404499110),(295,1855580357618270240),(298,1085496717980688557),(299,1058472920454709362),(300,14564114486),(301,710615365687965782955581202463),(303,3894532158230787802892022227140639),(310,284745856294081232413839851546),(313,1823976541990764550),(315,479138343840596640478675509683914316963867),(319,129206173704365),(320,29318849468124207614500886),(321,534848433988481306033139097735),(323,76473265746556739791331473),(325,6369444173129812637842476311650351),(334,71032509456158425533882522),(336,117661503119494),(338,1425515),(339,4868320570371933720248125938352150),(341,66499000698567076326113426),(346,14362820694),(351,37782326473739374294351901),(357,16175079636),(360,136904298930380),(364,19647258430245742634549270),(365,76171477279255118197964914),(367,13651694059682269716535),(371,11437499269896189689875),(372,819754099772031030),(375,175867882701268327598532385651151541585783679541837855),(377,102816485367922),(379,1121531011081502901),(382,837769598330101906),(384,1121528813869989997),(385,9187564043225575891120),(387,864778000075456545),(388,4766938253766190357717882698653718),(393,4612122900030191558685),(395,16926990841650492131721241),(398,104576326557677776622018591),(401,972895731106128019),(404,1135033564565086301),(411,1008911880117485601),(413,75264524660127114651353202),(415,1139534415279685789),(425,299616248301339463385859964953),(430,9187564043223428407410),(432,139104932995265),(433,9187564045425672847533),(437,1121525515335147634),(440,1121528811319795827),(444,5050924178894372086485868834422816),(450,66499000662538279307149450),(452,9335174026812032729202),(453,9335137998015349612658),(454,127008761258150),(465,1966273),(470,11806749441829015871520),(472,132503030833198),(473,9335174030111171895410),(474,1013416029835616310),(476,9187564043224904753297),(478,1135039062123225181),(481,299616248522722925113529073690),(497,542278793642921171429886263318),(498,4125806661722910743014263376384913609589063714),(505,76171514199764863985320051),(510,1139543211977138336),(512,1414162721943183386),(514,9335174026812368273522),(515,963853890725093465),(519,1932097572563058717),(523,9335174027361318961352),(529,623997044324473767417009537139),(535,2535600816705977789725482202652727),(542,136903762043084),(547,66800678634040638034854036),(548,1139543212648243404),(550,26296534919090934823247901),(552,136355549880488),(556,16108011567),(566,1117015867252736089),(587,1139544860841803964),(592,846853145309220564801958363154),(598,117112149532786),(599,120410953375858),(602,120410684416114),(604,203965917265952),(606,15436283928),(607,1080969474289303585),(608,9187564045425672822929),(609,1823983689890258962),(613,8043645209524696244251),(619,9150643533480057020530),(622,537320987417808517285672173590),(631,1085491220020125856),(634,170980568399904),(636,124252666609715),(645,436896997912600601),(653,963870386419859479),(657,846816880043695580120248672326),(663,1032479775902164654429017956383),(665,16107421743),(666,9335174018015335997554),(667,9335174025161289031864),(669,8671010163816297185394),(670,1008923974476439630),(671,75264524642103368145567896),(672,5132066196709777698117437411999896),(690,118207701319704),(697,16174973073),(698,309521584070576445756839034909),(701,1040450275608019079),(715,1139543212648104124),(717,76171514199764864320847987),(719,8154447287109207785622),(720,1135012671697158205),(732,1139534415347245171),(737,15705333875),(738,129208120270962),(740,15436898419),(741,37783174906860529969782809),(746,27506087995559712257204246),(749,18136064199188913963876374),(753,139104060121269),(756,7121249443657142165638),(765,11806479192865622130720),(775,1810649),(776,9187577556224219463794),(777,121510733349021),(778,27505276271257128777539606),(783,61356343022191452939870230),(788,30908242676918713102727459530913218592),(789,71032952232041246404968562),(793,105563719991343),(794,1058470170803470504),(797,29319698144469982288011286),(798,15089702383366206349318),(800,1139547611298889960),(804,1058458625931321514),(807,136903761952921),(808,10670948406),(809,1135039063399170220),(811,767579045237236939775961128998),(823,37783101264017565484982304),(824,9335156015162772258989),(826,136905372737753),(827,9335137963375833579550),(829,41875712444584986988392238206501191712),(835,134705409843314),(836,136904298438801),(839,33853944816845430664527916),(842,124258908258418),(845,76171477279255116050219122),(849,1121528813467205789),(850,139104933027954),(851,136905641074802),(853,139104664330354),(854,23575750736072334194589702),(860,1058472920454586482),(863,1135041810500321395),(872,1008905284121591904),(878,2398324453952576544793),(888,8892389116448727556210),(895,981886983817388059),(900,9187564043225643016345),(901,8892195421527541555231),(904,3514655),(905,3547451),(907,120960977133715),(908,5111783787106089084667397584535667),(913,3547417),(914,623997044324473764668096725107),(916,3383583),(919,1121530462063755417),(920,3547423),(923,14794739135668052885538),(924,9187491979034602586227),(926,527426234951974958342899630214),(933,1916975),(934,18611220377559431438428876180721778719),(935,869298643206905995),(938,13651113095329869389874),(939,3383607),(943,3547447),(945,3416379),(949,711649014735487006),(954,3547457),(960,1035926881885814886),(964,1032495794575179479080858001434),(969,71032915284528045936205938),(971,3449175),(972,3514711),(976,139103053611165),(985,3514721),(989,72844901912760708811284618),(993,1085496717980950733),(996,14430126281),(1000,963853889651286094),(1002,26296202859679909463449626),(1003,3416435),(1004,3449203),(1008,11437373169657520111647),(1009,138548129792031),(1012,837771247731761298),(1013,7708108006276379231926934898696224),(1014,1058472916428152946),(1017,98968060395688),(1018,11806208973589243494429),(1020,8117553798412569755763),(1021,9003029041347177382002),(1022,120410080870554),(1026,711652313672458273),(1028,1040449724912812182),(1030,5050916748228279694518374927654944),(1034,616566986015761324875837718642),(1036,10604134430),(1039,1035907085978165279),(1054,1121528813870096557),(1065,8670983144970533838963),(1070,517287690242628605853346771535619414253600),(1072,8671010165468786425970),(1075,15101231249),(1079,1139543212648005808),(1083,139104597278893),(1084,9150296712870456139806),(1090,27808651527870649867649046),(1097,1139547609419292786),(1100,15033172015),(1101,123705595469969),(1103,98967590625448),(1105,837768498281513018),(1108,80273610948686),(1109,1966314),(1112,981883686357368922),(1119,94905288935630121780789279),(1121,2398346975798534291481),(1123,37781108803955435071840278),(1128,16107618358),(1132,127558852821206),(1135,69823546729544850863652978),(1136,1116998272918601785),(1137,123709890977992),(1138,76473745654662473360932978),(1139,75264155635162102235725938),(1140,1085496717511073962),(1142,1121530463808970977),(1148,1884207),(1156,1008911880251703329),(1166,105563720744993),(1175,14362001441),(1178,596755108097167994210222350366),(1182,1139539913509404845),(1206,1139543211977146528),(1207,132506251927705),(1213,9298167939323516395550),(1214,100066161770543),(1218,98967926169768),(1219,9335174030111171772494),(1222,98967590600871),(1226,1013430323420307610),(1230,131957033533643),(1236,9335174016363585175666),(1243,124806650757288),(1244,1917158),(1245,1966310),(1246,1121520016770629777),(1250,1116998272919207993),(1256,12618009843414642122777),(1261,1121523865665241272),(1265,11437373169657520209951),(1267,10551947470165694996502),(1268,3449209),(1269,9298280541963484373107),(1271,1058473471284658290),(1272,1058472920589369458),(1273,9187564043223227007144),(1279,3383611),(1280,9187464955233519591538),(1281,9187564042676491444338),(1282,1085491219952566425),(1284,86441553801713007995387935),(1285,708131022280062442320593084447),(1287,16107872400),(1288,1040450275608043655),(1290,1008911880251637793),(1292,11437526296992653131814),(1293,11806479192865622130736),(1296,118211795427475),(1297,1121528813467689120),(1303,1558366973212639306),(1306,1121523864993988761),(1307,1139547609016713330),(1308,38386042735230309766337391595998986354),(1311,37783212025555599678210098),(1313,8523409193480435769459),(1315,8560329705972183711912),(1316,5050916748228279694518374927663136),(1317,8043645190834743615543),(1319,3579082731498452025370),(1321,2580767),(1322,1917121),(1324,1139543211977171104),(1325,1589806406616612896),(1328,2629943),(1330,1135043453391888462),(1331,284752808613717738307371589654),(1335,3383639),(1337,15704719384),(1339,95668115750942),(1342,3416445),(1347,16107421726),(1348,12885827648),(1349,16107700288),(1354,1062978720179241074),(1355,990912328974901402),(1356,3416411),(1357,792358098593123057195991621664),(1358,1139547610493419634),(1364,15436333086),(1365,15704768542),(1367,1139547609419391129),(1368,12885426223),(1373,1080987620124303517),(1378,124259646742642),(1379,8670987639222433071242),(1380,128657894260832),(1381,1135030266030686301),(1383,138554573168812),(1385,287236849089221411937397956634),(1386,3383667),(1387,1445719259778662450),(1388,1139544862318362829),(1390,7084382987553988771984),(1391,37783211994006760236449824),(1392,37783211921949166198521888),(1396,12618550336945597931607),(1401,9298275992726473170974),(1405,1966127),(1407,1008911880251736097),(1411,129207784136843),(1413,1932094823784398874),(1414,1139543212648317098),(1415,111834973429807369564209202),(1417,1139544862318485724),(1418,7084369466306188484638),(1421,124259109585010),(1426,139104060407989),(1427,11585073225236054728730),(1429,9298172442926029996188),(1432,623978001565770236149292228686),(1433,1058469622188712090),(1449,1139547609620979900),(1450,1040455773166362759),(1453,113643639274792352479641625),(1458,9298280537014675341427),(1459,123709555318944),(1460,123709823721632),(1461,12987052816778924843040),(1463,921139219441970303187357958226),(1464,119311374540934),(1465,29319845722916825407553568),(1468,1017933926604423282),(1474,9335137998015349203089),(1480,15503794342),(1481,1099007517198532722),(1484,1053963273782313164),(1488,16107913306),(1490,3579064714900919287830),(1491,711654509138894875),(1499,9187577559522083528914),(1500,1139539913509396685),(1515,1121530463809020120),(1518,10603585566),(1522,12953534522),(1528,118761685926023),(1533,1121523315976634537),(1539,1121530463808970968),(1541,8671014676764995158130),(1543,1139531116678127770),(1545,1139547610761887858),(1547,1121523315238314134),(1549,86742604520875811462660118),(1550,1058466873409683661),(1551,9298276030116244635762),(1553,9187514500331140169928),(1554,71032730754029767500349595),(1555,9187514494833447813320),(1556,1044962122311344342),(1557,1121530461929537689),(1561,1139540462795399282),(1562,1062978719844090060),(1565,10604380207),(1567,9298240006267967611082),(1570,262473513392659557448776220682),(1573,9187564043226247241842),(1574,129758144512218),(1575,7084346957107501006992),(1579,1139547610761887925),(1581,8043753311868605218931),(1582,9298280537015010918515),(1586,1058466873409265803),(1588,1072108970797933207916078432278),(1590,129207784546474),(1591,9298280541962477576307),(1593,1666456664415027250),(1594,1058466873409249419),(1596,1139539913106604205),(1597,8523377665534265466995),(1598,1121523865061171353),(1606,138555176853619),(1609,1139539913106366621),(1616,1117015867454570701),(1618,9335137998015349399721),(1619,9335137998015349252265),(1624,1121523315305160857),(1625,12618090910408166268950),(1627,9335174021314004639897),(1632,1139547609419415733),(1635,15705309280),(1636,1544765462204956694),(1637,1044962122311000233),(1638,9335174030110500823154),(1642,1121528813870227632),(1644,15704965174),(1655,1121528813870317752),(1660,309521584070535900715809177632),(1663,100065222246431),(1674,120960977551507),(1676,1139544860908757149),(1681,215421213946507966182341214239),(1682,5050894460773731803735194545209366),(1685,123158927048848),(1694,8523413684433464967302),(1696,16107962464),(1701,544759813427198308464242081834),(1703,11437499272096421175334),(1708,1121528813870399654),(1712,837756402579128347),(1717,810742502202261534),(1718,864790096045736000),(1722,1013393482733314071),(1723,1058473471284396146),(1726,1139539913509036205),(1728,1139543212648366256),(1731,96768433111086),(1732,1139547610761625714),(1740,1085496717980590253),(1745,15034130576),(1749,1085494518957547689),(1755,864778000343892001),(1756,1121528814205984944),(1761,76171514199764863649734771),(1762,284752808613717738307371589657),(1766,1139544862318485692),(1768,132506251935791),(1769,1058472916629209118),(1770,1121523315976298665),(1772,34760233285634986286137366),(1773,1139539913106628796),(1779,12550004767),(1787,1531950),(1792,8707921672960638042284),(1794,136904768463029),(1796,9298240006267967209642),(1804,75264192533143952200892568),(1807,1135041810433212531),(1815,1044962121572728967),(1818,1544798451580813362),(1822,1040418382992457758),(1823,9298280537012527595635),(1824,11437499272096421175318),(1826,792352958149339777467081490464),(1827,98967590600782),(1830,132506923581645),(1831,75264524642109965081100456),(1832,1139547610493157490),(1837,11806208974138932191257),(1838,777516413555760094553181634604),(1846,1058470171944280203),(1849,8338910223695174844530),(1852,1666447868389384290),(1853,16175079629),(1854,986374640459890766),(1855,1121515066619011186),(1856,113643491624268673533354039),(1858,8560329705972183736494),(1862,1121530463808970936),(1863,9335169526510470668403),(1869,9187537021625127215218),(1870,111829881506892948957519927),(1879,9187500967539676381337),(1884,86446239720557494717898774),(1885,1139535513248047272),(1893,1116976276981882958),(1895,1134992874514653262),(1897,1008911880251097121),(1902,76473450479738993033724076),(1903,9298140900131283918875),(1912,8670987648570161209459),(1914,7896044216647773003834),(1919,626472622171535567917967384691),(1920,11585046203638290464813),(1930,15436873824),(1931,16913318012),(1933,1499182),(1939,36574286124867380379582496),(1940,990912328974811250),(1944,9150593984536695742522),(1947,981871590654828571),(1948,1585320401054195729),(1950,9298240006262598221958),(1953,1139535512979595432),(1964,1884334),(1966,626472622171607639805522198643),(1967,74962293205176722878677106),(1969,309519768837001462063827255318),(1971,76473450479738993235148974),(1972,15436562490),(1974,1302574),(1975,7084401006901038776476),(1981,15436611648),(1983,9187564043225575850098),(1987,9298280541411915989107),(1988,990912328639283339),(1989,1581102),(1992,1053963273782337650),(1993,684613669787197518),(1994,15704997946),(1998,9187564043226314383574),(2000,1013430876934234265),(2001,15033966688),(2002,5050916748232006472816148891484312),(2007,9335169526510873321587),(2008,15705047104),(2009,6937292252650342671580691286982687),(2012,864777999538044961),(2013,12886204480),(2014,15436824666),(2027,16912736380),(2028,15705260122),(2030,16913350780),(2031,8265123235304366096417),(2032,9335174030110903435433),(2033,16913399932),(2034,1581135),(2036,11879669806),(2039,1884319),(2040,76171182131347190468673708),(2041,1139543212648112304),(2046,15827824379233628250182),(2048,1139547609688113333),(2050,121510666264714),(2052,284753715308032908034016804895),(2054,105557411676206),(2056,1139534415279677597),(2062,75264635322574959376261330),(2065,981886983951990811),(2066,1017931725836279922),(2068,1139543212648317146),(2071,96718677800160054364004384),(2074,1135026959375114318),(2082,9187537018878160076914),(2090,1008926727483818098),(2092,7859263322892843270280),(2093,10469908508),(2095,1121522765482598514),(2105,1121528813870399702),(2106,37782510927659966658904096),(2108,16107372568),(2109,8301904116411758010391),(2111,16107651130),(2114,8670960626972396986483),(2115,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ec0d086630091 0x5400f819b032a 0x600a8f7b0002 0x18fc32086b10ae5) (w 0x236428f8218802b 0x263200fc6010ae6 0x27c461a8bfb0c86 0xdac2e28d771c9a)) (q (w 0x1ac402c402f8c02 0xd2c15883ec8077 0x12e31f8c12807f 0x156c6e184550879) (w 0x38ba031c9eb0ab2 0x387c27b406f8442 0x1d666a8217087a 0x1804031806f1cf9))) (q (q (w 0x25661f855a80df 0x25e08f829d1ac1 0x102c206852911bd 0x3b7413a886e8137) (w 0x309a04ecf67161a 0x14a463740a18946 0x1a9429a8bb68147 0x170c00f40a5895e)) (q (w 0xba200fc601002a 0x38641b68db90c9a 0x9647f08cef0402 0x1ac6dc40a98c02) (w 0x8041cf83450d2e 0x9644868cef180e 0x82c24a8d2480d7 0x305c2f884f30186)))) (q (q (q (w 0x3dba059c6070842 0x138432386d902c6 0x1ac45a98c0f0946 0x2de1208059082e) (w 0x2ee421e8bb90382 0x1c5c7c481ee8183 0x407427b8bf109b6 0x181c02c40cf8946)) (q (w 0x34aa067c0cf16ca 0x11c41ee8f290772 0x26e04d84af11ce 0x169a068ca0103dd) (w 0x16fc5b380bf099e 0x2fe061907b09ee 0x34e11581e10325 0x33fc2df848911c5))) (q (q (w 0x265206bc8f7076a 0x128c08540d983a6 0x5ac06dc4f709f6 0x4b4069833281bb) (w 0x30aa069c2e51c82 0x1e647d940df8d4e 0xccc309875d0e22 0x217c61d82970916)) (q (w 0x14406a82e50a12 0x199c57d88f712d2 0x3ce2028c17b0796 0x34c356875d0f66) (w 0x3e2a069c12d025e 0x5a2028c2b500a2 0x14448988f11e62 0x14615a83cb0b56))))) (q (q (q (q (w 0x23f207ec1d91409 0x35e1e5825901ae 0xd4c08f80d91ac1 0x25a44ad80fd1076) (w 0x3660bd866715f6 0x3e2a085cf9312d1 0x1445f280d701b2 0x180c6d5862a80a3)) (q (w 0x1cc3e1805901af 0xb43a580d98b8a 0x4461e583a3079a 0xd601a80e51151) (w 0x23a422a824d1a95 0x15d442f858d14aa 0x3747478a6512d6 0x25a406180c71076))) (q (q (w 0x4661e588f705ca 0x5ac06e80ad0069 0x122c30981cb090a 0x1c4404b8184806b) (w 0xccc245875d0c26 0x15d442f8c3b052e 0x23dc172896912d6 0x1441d181190796)) (q (w 0xb43a5817b0222 0x2e440128060812f 0x36c4378eff07ea 0x32942248e471d76) (w 0x25c74780af1eba 0x444028802d0e96 0xf341e588f70746 0x217c01a8c3a804b)))) (q (q (q (w 0xb940bd896b0626 0x2e4201ac3cb11ee 0x3aec0728eff0446 0x3d7465280dd1c8e) (w 0x1d2c01a8e8f015e 0x9476583a3005a 0x44402883cb11ee 0x967f28913079a)) (q (w 0xd652181d309dd 0x3f42b283531ac2 0xf2c47b896912b6 0x44402880250746) (w 0x965f28fe502f6 0x5ca028cca113e1 0xf2c1f787e90fda 0x2c6c0e580bd022e))) (q (q (w 0x412030c5c5158a 0xd243db83a10ebe 0x19ec2d880690066 0x257481a8a6512d6) (w 0xb944ac8969114e 0x2ec2ce84468067 0x329472381c50bc6 0x33401980af0c7e)) (q (w 0x1d2c15285dd0186 0x408c1a9883b0396 0xf2c47b802502f6 0x199c57d891312d2) (w 0x306c75c4069805a 0x5ec33390231226 0x3aec3ed8b0e812f 0x3294814840f0b82)))))) (q (q (q (q (q (w 0x1a4019885f0c7e 0x25643a582a50bba 0x33457d817b2046 0x9448982e5012e) (w 0xf2c016866711ee 0x54c018874e8067 0x1cf482c84cf1152 0x15c02c8a21017a)) (q (w 0x1002018c4f70396 0xc442f840f0ece 0xcc27f8c7b0af6 0xad441d80970186) (w 0x408c172814306a6 0x244c47b896912b2 0xf2c016866715f6 0xc61e6802502f6))) (q (q (w 0x40d416e80c51109 0x17140b08157012e 0x1d2c47b89592046 0x3e2c0bd866715f6) (w 0xc601283cb0062 0xce05f85271ae9 0x23da02bc0311f45 0x3e2a034c3cb1fca)) (q (w 0xb9401280d5012e 0x41ec1fe40ad80d2 0xad47c580970066 0x15c03482e5015a) (w 0xce5f283a3004a 0x295202bc14d1a81 0xc40198fa303b6 0x183c8424025804a)))) (q (q (q (w 0x34aa018cc7d0c9e 0x18946dc8c8d05aa 0x1b842d8403386c2 0x1f5c3d68b270d02) (w 0x47c39587290ec6 0x14f401983e300ca 0xd844b585c112b6 0xf2c47b80d505ca)) (q (w 0x1940e98a2280cb 0x354463885f0062 0xdc43008a47056a 0xe8c1b0896b0e96) (w 0xf2c47b82e5004a 0xc601686671226 0x16466a87bb11d1 0x155442f84a318ea))) (q (q (w 0x25ac4ad80330626 0x244c1e588f705ca 0xce1b080a313d6 0xcc07e80351661) (w 0x291c333874b0062 0xd840bd83cb005a 0x941d183710c02 0x14b463e4031879a)) (q (w 0x35406382b51076 0x244c47b82e5012e 0xc47c583cb0cce 0xc601283a30c02) (w 0x1d2c01786f11029 0xe8c1e68033805a 0xafa012c0250062 0x163c03d40318ada))))) (q (q (q (q (w 0x9943108c44806b 0xc74020822b0616 0x2a647208b270706 0x1e542e6875f0e26) (w 0x13746598dd90f36 0x3449780d509fe 0x106099808105ca 0x3e2c032c17b0a65)) (q (w 0x1ee5b4849280d3 0x25e152809f1591 0x22a426683bb0505 0x63c0e7855902e6) (w 0x2b605e8c75001a 0x2fe3ac87630801 0x2fe05f82970375 0x421402c80ad023e))) (q (q (w 0x65c42f848b0c26 0x3a44ad883b01ee 0x204172800d125e 0x25c01686670796) (w 0x24ba056c02500d2 0x204172800d017e 0x199c05690230796 0xf34012817b005a)) (q (w 0x3163338912815b 0x6da056c0ad17c9 0x25a453280910216 0x63c52c8a2301fa) (w 0xf2c040800d125e 0x3e2c17280be8123 0x5ec7f280912046 0x24bc1e5808101aa)))) (q (q (q (w 0x2b40348025001a 0x27c4cc406997ca 0x27e2e280d68123 0x171403987c300b1) (w 0x190c14185e8815b 0x30d458d80bd00c2 0x20ec42f848500b2 0x3a4028819701ee)) (q (w 0x27c056802f1f46 0xb404b86670b8a 0x340c7817b0796 0xf341d18069004a) (w 0xf3406c81da804b 0x1a41e583a314aa 0x961e68f59004a 0x2c1a028c4b10645))) (q (q (w 0x15542ad849518e6 0x186028876b08b6 0x1a6258871709ed 0x2f64b4903516d5) (w 0x14f2030ca1100c1 0x2cac04c40bf8272 0x26635180211446 0xb2063c2530059)) (q (w 0xb0401640d7843e 0x36e14483dc81b3 0x2b7206ec29f0059 0xa2419d40e58512) (w 0x3de1448a4681d3 0x2b1a07ec2891849 0xa2469e41058512 0x4466cc802c8217))))))) (q (q (q (q (q (q (w 0x380208bc2891c9d 0x3a6c01641198512 0x276144809c823b 0xb2090ce6d0059) (w 0x3754016412398d2 0x4be5aa802c824b 0xb209bc289189d 0x332c01641399afa)) (q (w 0x51614482388287 0x3a120a3c2891471 0x804016414b8512 0x53e1dc802c829b) (w 0xb20a8c28914ed 0xa240ba41538f26 0x5660d7802c82ab 0xb20adc2890c55))) (q (q (w 0x329c016415d82de 0x25e144809682bf 0x27a019c2890065 0x2a4016409f8512) (w 0xb6035802c8153 0x162035c00d125d 0xec36c41638c16 0x26dc125403b8c0e)) (q (w 0x170474e85c482cb 0x42c150845c82d7 0x94044416d820a 0x45544025879e) (w 0x10bc0354089804a 0xe7c443897b15c2 0x3db4044416f912e 0x5d62b990548113)))) (q (q (q (w 0x2220bdc63f1866 0xcfc48e408991f2 0x120c183417f831e 0x5fe0bf853905a2) (w 0x18ca0c1c66f04d9 0x1a24408418b804a 0x2c643e80b1033e 0x16142bf88671b6d)) (q (w 0x9442982d10b7e 0x243a0c9c00d031e 0xc5a058c0250162 0x27fc7804195869a) (w 0x294c45f41978d1e 0x1fdc42e419b9412 0x1d9c4ff87b30eda 0x37c0b186da833f))) (q (q (w 0x1acc6e640df8c9e 0x3644c28163872e 0x105c1268ff306fa 0x6963e1863f161a) (w 0x10f463780a100b1 0x10342b9881e834f 0x18fc4c384170cc6 0x1ad472341af8f86)) (q (w 0x31bc36d80590c1a 0x6c641d864f0db2 0x16430686b50f01 0x13fc36c8c6f0db6) (w 0xd140d8866302d2 0x642e580d51ec6 0x2aa40d781a71e2e 0x947b48f151ef6))))) (q (q (q (q (w 0x1f0c19281110112 0x9405a89bb0b92 0x69e0128f7a8223 0xca478b819f117d) (w 0x69c78a8aa91f7a 0x40a40448f6905ca 0x2d44dd85c90222 0xe5c6e64111804a)) (q (w 0x26140b183ea835f 0x3fcc3b682a301b2 0x2c340d2841713fe 0x3d8a06cc7c30c7e) (w 0x4420b1c34d0196 0x3ec06841119eda 0x5e1d981ab002e 0x3461f48a6113c5))) (q (q (w 0x844250863d0f21 0x1d5c53787e10bca 0x3541f482d90eda 0x176c08f87fc81f7) (w 0x102c4748455049a 0x141c13b8960834b 0x1ecc07880fb00ce 0x47c09681e514fa)) (q (w 0xb64068876f0ee6 0x69406f834507d2 0x3c5400b801901aa 0xe7c2a18f6d1552) (w 0xc944dd83b31e2e 0x947bd80890222 0x417c0ba40179ed2 0x396c04788c280cf)))) (q (q (q (w 0x2fc28d8ba51076 0xe7c00b80670032 0x3c5419283b31e2e 0x2aa47b480251ef6) (w 0x2244dd81111eda 0x1ca41278378802f 0x304c6c48a0b072e 0x8dc31f86a50032)) (q (w 0xc9c0c24067864a 0xdfc3b7872b0bf6 0xca41cf819f0a5e 0x3ef409980671e2e) (w 0x3dec7b48aa9002e 0x4447b680251e2a 0x3db405a80891376 0x40a200bc8f9004a))) (q (q (w 0x2f5c626406781b2 0x308c16580a109a2 0xb9403385250146 0x25bc41d408f8b92) (w 0x126024866310be 0x2aa4050c0d5118d 0x2d625e80490386 0x3ef424c80310091)) (q (w 0x23c00c8163016a 0x3da417280671e2e 0x26ec0448325034e 0xc647c85c9002e) (w 0x342025cccd0095 0x19e1cf80b5069a 0x258443481d1103d 0x12f2047c0fb089a)))))) (q (q (q (q (q (w 0x23c1a2834d01be 0x69403381e505c6 0x3c5c1cf85431446 0x3db440c80d50096) (w 0x230c3c4804880cf 0x282409982dd0e56 0x640338fbd0336 0x206478b839f1406)) (q (w 0xc940128f6d1ef6 0x26ec00b80310096 0xc647c8f690112 0x63c3518fef1239) (w 0x2244dd80170062 0x445434017804a 0xc67b68025002e 0x12644a8af302dd))) (q (q (w 0x57c07a83c11ad5 0x12e43f8895015e 0x21e456a856100c1 0x33e43b68ae109fe) (w 0x2bcc024902f073e 0x225458a804b112e 0x2224172887f064a 0x18603e8a9a8097)) (q (w 0x19e2848cf9112e 0x23a42cf8a9700b1 0xdf4105824d1012 0x3cdc3ab89ff1432) (w 0xf0c3b680c3023e 0x21441ce87f50106 0x2c5403380190096 0xb9443f8325112a)))) (q (q (q (w 0x3c0da404b9112 0x122c0e7400f815e 0x9c0078049027e 0x3450a8aff02ba) (w 0x225458a88890096 0x6d2007c87f064a 0x9e057859902be 0x131428c8467032d)) (q (w 0x33e456f8ae10eda 0x225c579902f073e 0x185c4b7882d004e 0x9e17288950cd6) (w 0x1d2409581f11cb9 0x286400e82730e86 0x4a4093875713fe 0x1fd404183c30eda))) (q (q (w 0x185c0138851073a 0xb9443a88950bba 0x9e2468804803b 0x74013896f1269) (w 0x2c5443e887f001e 0x5c0088325112a 0x3e7b68031004a 0x16e4808401d95f6)) (q (w 0x1c4c1458a1a804f 0xc61cf87750ebe 0x1260128ab1001d 0xa4c34b81af06f9) (w 0x27fc56a8a190d02 0xb9454d876d0eae 0x12404e85c112d2 0x3c00e86671226))))) (q (q (q (q (w 0xdf41498a188097 0x1db41cf875713fe 0xc94012804d12d6 0x25a400782e50cce) (w 0x199c02489130096 0x3140074049801e 0x3b4c001895a8097 0x124007804d8cce)) (q (w 0x25b2033c017004a 0x1fc203ecfaf0892 0x20ec4b58b5b0062 0x2562041c34f0386) (w 0x1a6401887dd0eaa 0x2ac41a7808312d6 0x199c172806b1106 0x199c4b4818f00fa))) (q (q (w 0x7402480670096 0x3c01280170022 0x447b68dd2801f 0x760078017004a) (w 0x1ae412b80eb028d 0x27457d40318b8a 0x5c007801d0b8a 0x3c0d68dd2803b)) (q (w 0x12601280170022 0x3dc0ff82fd0d35 0x2b416d8603096a 0x374c7b685c500e6) (w 0x374a025c0250022 0x19e01280111f76 0x2e4c0ff84ad05f9 0x1b2c2fa869701ee)))) (q (q (q (w 0x64284834f1d02 0x940088dd30062 0x5c2e28b1b064a 0xa3c196407d801e) (w 0x1fc43ba875f07da 0x171458d82dd00fa 0x3c0088dd31eda 0x1f61a78025002e)) (q (w 0x1fec34b90351e4d 0xc400c85c500fa 0x747b686670096 0x3c0088dd3064a) (w 0x256c1a78025002e 0x374c7b6866700ce 0x3c02480250022 0x199c4b44049802e))) (q (q (w 0x446e98f6d0092 0x12600b800f004a 0x109410d845113dd 0xdc22a8059071a) (w 0x12d40218c65020a 0x76c039804b05b6 0x747b680310092 0x171401280111ba6)) (q (w 0xc60078325002e 0x27a419684f90d95 0xde3db87b10ebe 0x374c7b680031131) (w 0x3c01880250022 0x154c1124049802e 0x12d40218c65020a 0x76c039804b05b6)))))))) (q (q (q (q (q (q (q (w 0x3400e8f6d0092 0x374c2e28031031e 0xc940128011001e 0x94544400f802e) (w 0x1ac42f38c5a8023 0x76296872f146a 0x4601280111275 0x3862018c64f155d)) (q (w 0x34a021d001027a 0xb9453381950036 0x2e9483f88a71076 0xc4021801b89fe) (w 0x442ee80d50262 0x2ee406d8139024a 0x3c00b80c10032 0x1265438325004a))) (q (q (w 0x4cc172819520f1 0x4c45d0907f01fe 0x22c2025c017001e 0x41fa033c8a32012) (w 0x2abc27f8ba103aa 0x32441a407d801e 0x20e00c80251dea 0x260c457803f07c9)) (q (w 0xe6c09987d70eda 0x3443ea87590eae 0x1f404182e51c82 0x3540848067060a) (w 0x185c192804b0032 0x49436f86c30bba 0x2a1c09c8017001e 0x9406d80110092)))) (q (q (q (w 0x2e9441d403f864a 0x4c4660803109fe 0x12600b800f01aa 0x1246b580311059) (w 0x4940608bb90032 0x3c00b80db0272 0x187a033c325004a 0x228c45881810932)) (q (w 0x292c0ea80828113 0x224660807d09fe 0x94025801901aa 0x5c0078125064a) (w 0x19c54383450272 0x36c01f8345069a 0xfe0088325004a 0x9421e80b3016d))) (q (q (w 0x502025c017001e 0x31e40f789b7084e 0x564592838501da 0x12c322858b08aa) (w 0x94007801701b6 0x41fa033c5c1064a 0x181c3ee86d505be 0x191c06384170246)) (q (w 0x3c018864f0262 0x177400d407d802e 0xc9400c80d5002e 0x181c32384168037) (w 0x6c0218e190262 0x35484385c100fa 0x4401f80670032 0x94007801701b6))))) (q (q (q (q (w 0x101c533401b864a 0x14dc1ba907f01c2 0x6c30481410832 0x19c00c80d5210e) (w 0x3c00b80db007e 0x20ea00dc325004a 0x1b6c27f864f02d2 0x10e32384170c0e)) (q (w 0x12430485370281 0x6c1a2834d0086 0x94007801701b6 0x421c19280190022) (w 0x6e543803f00ce 0x31ec80080e72039 0x622021c6b3087a 0xe5c37f80531186))) (q (q (w 0x191459286f50f42 0x1acc07f80430816 0x10e00b800f0c2e 0x1ac443b84cf2039) (w 0x12621e8c7b00b2 0x3914172869715ad 0x11ac237907f10ee 0x191c06386310092)) (q (w 0x1f62e08017001e 0x65483c852d1961 0x2e8483f813305ca 0x41e2044c00f002e) (w 0x1f41a2834d003a 0x3c0218089136e 0x408c3ea401d802e 0x8542ce8d188087)))) (q (q (q (w 0x245c04184990062 0x10a03ec6b30032 0x10e06a81090cb2 0x75443187a11a31) (w 0x330436b84ff0c0e 0xb941408043068a 0x6406a86b300fa 0x4401f801b003a)) (q (w 0x94007801701b6 0x28bc649407d864a 0x8e48b80230932 0x1e9c01182e50085) (w 0x112c00c80d50246 0x7406386470c62 0x36c008801b007e 0x19fa021c325004a))) (q (q (w 0x1f645b78cb3098e 0x12643d187df0f2e 0x246c48b80230e6e 0x8e13086df1142) (w 0xee327803b0db5 0x2262358c9310bd 0xec52584990ba9 0x8c17282810112)) (q (w 0xd2c1a380390cb2 0x18c42258043068a 0x17043618647018e 0x6c00e801901aa) (w 0x5c06d8011007e 0x8e1928025001e 0x126465884ff0c75 0x5c00789170106)))))) (q (q (q (q (q (w 0xe6192801901aa 0xe6c1cc87d707c9 0x3443ac8983115e 0xe41728e410612) (w 0x1b7c36185dd0c2e 0xc9400e801901aa 0x3c0a08419044e 0xb9471a4043802e)) (q (w 0x1a5c27f80390a46 0x10c1a286d70db6 0x26dc30481410832 0x7400c807d0046) (w 0x94007801701b6 0xfc2e08011064a 0x191437a401b8036 0x7635983c10062))) (q (q (w 0x8e0a08ae91961 0x6e6a0801b150d 0x57c4f986b30c81 0x6c30080af0c7e) (w 0x3c192802501b6 0x1704025401b802e 0x5c00780250182 0x18246148bfa8073)) (q (w 0x10e0d6801a807f 0x17bc2f6823b0a6d 0x296c558404b8c12 0x6341cb88990b6a) (w 0xa8c0728cef09fe 0x18040578d81002a 0x9400d8f6d0086 0x36a00dc017001e)))) (q (q (q (w 0x68c6b540038006 0x242457f801d1ada 0x10e7b681250272 0x5c01283250005) (w 0x5c00780250086 0x324c75740438036 0x3484380350076 0x31c1434035803a)) (q (w 0x1e6401189b70c8e 0xd47ef816b0fb6 0x242457f801d0236 0x947b6802b142a) (w 0x6c0358017001e 0xcdc0c38d18803b 0x24c2011c6b30062 0x5c012890f02d6))) (q (q (w 0x10c001801c80fb 0x6c00b8325004a 0x3dc30384168007 0x8c36881390c8e) (w 0x760068ef10096 0x18b4592804f2009 0x8e011864518da 0xfc368865b0271)) (q (w 0x3c192801d0046 0x9400d800d002e 0x2bfa00ec0031336 0x3c0d68909006a) (w 0x74012801b002e 0x3db402288888047 0x260424c865b0cb2 0xb9400e85c10046))))) (q (q (q (q (w 0x185c00189191336 0x3db2001c01b00d6 0x180400a8a1502fa 0x3c012801b0006) (w 0x26340b24003802e 0x24f4168804b2002 0x942c18bb90182 0x2c22e8634802b)) (q (w 0x7630381068037 0x6c35990010daa 0x227a00dc2d10096 0x31b408c8b25024a) (w 0x5400d86450b2a 0x24f400e80f6802b 0x5600a81fd0272 0x4004592864505a1))) (q (q (w 0x1ac45c880588037 0xb444ed82470476 0x4ec1e2401d8c12 0x214c5998ddb00ce) (w 0x5401289b7003a 0xc2c1801b064a 0x41fa011c00f002e 0x1d643eb868105ca)) (q (w 0x32dc1a2820b0cae 0x386436d80191722 0x16416880390c0e 0x31e434b86b108aa) (w 0x8c0fe80af10ee 0x542e080250b06 0xc9400b800f0006 0xb44018821c8047)))) (q (q (q (w 0x26dc00d8595020e 0x3c00e80028037 0x35d430a401d802e 0x9345d0907f150e) (w 0x11a40138cb10c62 0x191473d80230a4a 0x16546ed83c5072e 0x5400d801d03fe)) (q (w 0xc9400b800f0006 0xc2483f4027804a 0x5c658851b1742 0x8341928019001e) (w 0x9406d81410832 0x6643ed87991cf6 0x191437986970032 0x1704011801d0b2a))) (q (q (w 0xc9400b8003002a 0x7473d81ad001e 0x5c00780150036 0x6e0018025064a) (w 0x6e00d800d004d 0x41fc7d08ba715a5 0xe5c3388e191742 0x324c43b86f90d2e)) (q (w 0x191c05781fd004a 0x6c024801905a2 0x3c00180150046 0x2c2a00ec325002e) (w 0x1f6c7b68499174e 0x66457d8ba120fe 0x41c30386d50d2e 0x6400e85610b32))))))) (q (q (q (q (q (q (w 0x542e082d10092 0xc9400b800f0006 0x5600d80af0046 0x542ca846918f1) (w 0x17ba001c0030036 0x46431680dd133a 0x5c0018e090ca6 0x1a458381e8802b)) (q (w 0xa44f5843d00c6 0x18046ac85ed0b36 0x5c001800f002a 0x3f409781ea802b) (w 0x25461f8d15160e 0x1f0c22a8c6d1de2 0x560018017002a 0x6e0288a1103dd))) (q (q (w 0xbda00ec43d019d 0x1b6c36c89b70c0e 0x41e41a2864f1962 0xe7c0d185cb01a2) (w 0x41fc5458a8705ca 0x947b68d411fc6 0xc00a801d0032 0x2bec1928017001e)) (q (w 0x323409a84908047 0xc6c4db40279b72 0x13fc6588cef180e 0xac2858169106a) (w 0x9448c891310fa 0x1552014c00f002e 0x1c92015cdc307e6 0x7401380318c4a)))) (q (q (q (w 0x199c1368912804f 0x47c2d083371562 0x133426c85590116 0x381435a8c070c9e) (w 0xb4c4f58059136e 0x36e464684910546 0x5401180270c02 0x9400b800f0006)) (q (w 0x3c011801d0062 0x8e00a80170006 0x172c83c852d0035 0x3f8c83f8a8b150e) (w 0x5c00780251eda 0x416c153401b8006 0xb94013c0d50142 0x2bfc7f1907f150e))) (q (q (w 0x64842858d1eda 0xc9401281590036 0x2b3c01180150006 0x90a00acafb0006) (w 0x4dc60e87f909da 0x12144f5802b1fd2 0x115400a88e919aa 0x3c01280230822)) (q (w 0x60a00ac003002e 0xef412f80530266 0x35047f18a8b150e 0x41fc30b80251742) (w 0x2a1a00dcf6d0006 0x3db40088d410346 0x8e57d80150036 0x137c0bb808502e5))))) (q (q (q (q (w 0x10f402c8c070846 0x18a2015c0a313d6 0x2d9415184ff0a5a 0x1804015841119aa) (w 0x159c52485a1072e 0xa42cd402b804a 0x293c08f802b0032 0x8c0078017064a)) (q (w 0x159c4898025121e 0x245c00189291232 0x452014cf6d002a 0x2504498892d0996) (w 0xae012887f1266 0x1804211817116c9 0x193c0a787e28063 0x654565884f0062))) (q (q (w 0x25ac4c88edf149e 0x5c01188971342 0x54015802905ca 0x6201ac00f0006) (w 0xc427f852d02d2 0xc4c2e58863107e 0xc94443898112b2 0x159c406403985ca)) (q (w 0x1db41d68a34807f 0x66c4ff88410032 0xfc44488bf0b96 0xc9401580350072) (w 0x8c30080150006 0xa4172800f002e 0x193c01840299eda 0x28544848aff029e)))) (q (q (q (w 0xc01280291eda 0xa600780170046 0x33bc658836d13e5 0xc053402b8c9e) (w 0x10445b240318052 0xd6300802b0a5a 0x199c4ad90351019 0x940188ab1018a)) (q (w 0x54001800f002e 0xa402680290046 0x12e200ac017004a 0x2504498807d0ace) (w 0x72011c0251266 0x7e4090845b0c92 0x41e429680511422 0x31c7b68a870b96))) (q (q (w 0x41fc7f18afb1516 0x5c0078003002a 0x2ac2d9401d804a 0x229c0ce81130f6e) (w 0xd1c06a865912ba 0xa6172839f01a2 0x26ac4b2874d05dd 0xd1c1a580291182)) (q (w 0xe7c172861701a2 0xc67b68a868053 0x7400c82610052 0x2a2c6a08fe3064a) (w 0xc00a85dd20fe 0x7657d8025002e 0x6e00e8afb0035 0x16845658b731131)))))) (q (q (q (q (q (w 0x43400c81790046 0x3a341bb852d021e 0x23a45b286bf09fe 0x9d44f584911b46) (w 0xa8c1d882cd04fa 0xd8c41e8c8d0366 0x9400d86010c86 0xc00b800f064a)) (q (w 0x6e00a81fd0406 0x350457d81a30061 0x9fa00dc01b0022 0xd8c64682cd1a56) (w 0xc00b800f0036 0x40439c4015802a 0x161434485bf141e 0x30c7b18fe28037))) (q (q (w 0x3bc79e834d0af6 0x161463a852500d2 0x3e1a00ec01b039a 0x6c0e8801d10a6) (w 0x56423980ce8037 0x14450880f90242 0x762d585250aca 0x172c00e80270031)) (q (w 0xb9400d8fe3150e 0x3c00b832520fe 0x6e00880150006 0x1fac40b85610125) (w 0x14e43b687f70566 0x196483c89ff04da 0x14c2e588bf0266 0x2e847f18a87073e)))) (q (q (q (w 0xc30b907f05ca 0x6c008800f002a 0x6b4192802501b6 0x17041808a3e8037) (w 0x38647d285a1047e 0x1b443f8fa1037a 0x2504496881305ca 0x1a5c1928025121e)) (q (w 0x33bc0108b6511da 0x19d40018c5d091a 0x6c00780170c02 0x189c6c3401d802a) (w 0x36e409881250476 0x33bc18d814d06c6 0x6c00a867511da 0xc9406d8017001e))) (q (q (w 0x2b7c7eb4023804a 0x168411f8db90c6e 0x8c7d081bd1c32 0x33bc0108345003a) (w 0x23b433a8c5d0d2e 0xc94012801b0c02 0x3c00a8003002e 0x7655d89bc8037)) (q (w 0x3ee400e8afb0081 0x2e8454380e30cb2 0x940588193097e 0x6c0078015064a) (w 0x8200ecafb1eda 0x8e300867518ba 0x5400d818f003a 0xe00b800f0006))))) (q (q (q (q (w 0x18dc36d834515bd 0x218402c8a950c0e 0x4c434b8455018e 0x17141b58611208a) (w 0x54c7f1839f023a 0x101483f8a8b00e6 0xc9400b8003001e 0x96c4f34015804a)) (q (w 0x5402b8ba11fc6 0x3c20280251516 0x38f483f8161064a 0x2bec00b80030c2e) (w 0x46200acafb1eda 0x68c6a0401b8ca6 0xc30b8e3d0022 0x467b68015002e))) (q (q (w 0x11542c2868900f5 0x76c7b69045123a 0x1714012811d0022 0x3c0018015031e) (w 0x52404a4011802e 0x7f400d401d88b6 0x115402c860702b6 0x1014039801d020a)) (q (w 0x80c7f8401b8b8a 0x39cc25b82fd0822 0x5b200ec5c5010e 0x171400e80050012) (w 0x1400d80da800b 0x9400a800d0022 0xc9400b800f080a 0x1a9c11e40058006)))) (q (q (q (w 0x180430889ef1c9a 0x3c00185c5000a 0x142001c325002e 0xc45540058a5a) (w 0x940008aaa8013 0x1d2a007cf6d0006 0x14fa007c00f0006 0x3f8411d803b087a)) (q (w 0x51408b814b0c96 0x8da008c6010bde 0xd147464015814a 0x27cc10586b31a9e) (w 0x2bc2e181250bde 0xc4dc40178c02 0x32c66489d08037 0x20fa00ec919106a))) (q (q (w 0x5c6e2875d1ffa 0x192c21e8019003a 0xdb424b860f18ae 0x3a3427f8439068a) (w 0x27cc3598e05180e 0x17b40a1820b0832 0xc942e185ef0022 0x3c30080af0006)) (q (w 0x183c47240178012 0x82c51b80b9099a 0x2a744f187e105ba 0x643008e51068a) (w 0x19dc27a8325002a 0x13fc36180af1eda 0x5c0018cc7153a 0x3c004801b0c02))))))))) (q (q (q (q (q (q (w 0x150200ac0030e96 0x180424082d10056 0xc9401280150036 0x560078009015e) (w 0x17b44b680d716e1 0x170c00b85ef0022 0x340c78003064a 0x3c00d8601002a)) (q (w 0x183c56c400d8012 0x25c7b689088023 0x2a74008802b05a2 0x6c300800d0d4a) (w 0x94057800f002a 0x1d2006c0090006 0x14941818fa50206 0x46839822d0596))) (q (q (w 0x16c26f81c902f1 0x301c2118b65107a 0x56300852d006a 0x1400a8dc30555) (w 0x172c2cd8a730a5a 0x2400d800f0b86 0x3ec4555800d1fba 0x160018f95004a)) (q (w 0x5343438cd51731 0x4040d44015980e 0x354839801509fe 0x1404d8f910032) (w 0xfc4068fd90ac2 0x2aac7d88cc71f2a 0xc19280251fba 0x3c00d800d0012)))) (q (q (q (w 0x3db476940059eda 0x9400280910cbe 0x16001874b0006 0x84292814d0021) (w 0x462e189eb0b36 0x1d2c0088c4b0595 0x3400d800f000a 0x9419280030012)) (q (w 0xc78d887a8007 0x152002c0250002 0xc46840098006 0x12006cafb1e36) (w 0x9400088830cce 0xc012900c8003 0x3c6c0018190800b 0x3c6c478400f91f2))) (q (q (w 0x3c6c05440118006 0x560068003004a 0x1400a8f1b0059 0x1600680030022) (w 0x46000800f0316 0x14006801f1875 0x1f4200ac001001e 0x23dc00684ff0e12)) (q (w 0xa8c83a40178006 0x5c38c86251b72 0x3b3c2b0806f0b36 0x23dc4ad896b101a) (w 0x543a581550cce 0x9400280c50022 0x3400780010006 0x53478d82588023))))) (q (q (q (q (w 0x336200ac00d0006 0x3dfc46c85c51e36 0x343008003002a 0x400680110066) (w 0x37440024011801e 0x34000800f0022 0x3c33380048023 0x1600888830002)) (q (w 0x1e40d040098012 0x340128005001f 0x262004caa90012 0x1740bc401182fe) (w 0x27ac3278e050176 0x2bfc1b38cef1c7e 0x2040c780251212 0x7c3008003000a))) (q (q (w 0x8c000800d0012 0x4002818f003e 0x42004c00d0012 0x340128a150e16) (w 0x59c4f94011831e 0x2424046835d00fe 0x2448e86a31da6 0x140c780810022)) (q (w 0x3400180250002 0x1942002cf6d0003 0x400180050cce 0x2001c37b0003) (w 0xebc000400585e6 0x3612e80008013 0x2008c3d10001 0xf5400040159bee)))) (q (q (q (w 0x6e1c88000802f 0x200ec3c90001 0x3d0c000401f870e 0x8e12a80008043) (w 0xf2012d0250001 0x379c00040038006 0xc03b88e08003 0xe06a875f0fc2)) (q (w 0x52013c6330029 0x334173402991f2 0xc63a58014805b 0x391a019cbdd0029) (w 0x122c2cb8009170a 0xa400a80791876 0x2bec01880af0066 0x2bec00a4009802a))) (q (q (w 0xe64be8014806b 0x130401540098012 0xa5c14886dd1076 0x744968afb090a) (w 0x5403c8c3b0052 0x13dc1048e788057 0x130c06184ff0f7a 0x27a401683310d96)) (q (w 0x1db43b8875715aa 0x7449688e107da 0x25a445386170bba 0x2384691402d80f2) (w 0xb400c801d125a 0xac53282970522 0x54004802900f2 0x18ca004c01517ba)))))) (q (q (q (q (q (w 0x243a5402b803a 0x260088039002a 0x3a015c02b0029 0x5401a802b07be) (w 0x2600b80330012 0x171412b802501e5 0x1e6c001897c801f 0x42c105841909d2)) (q (w 0x542e28dd30a76 0x34aa001c0190012 0x7c3e486310ae6 0x2c4c37c86ab0d0e) (w 0x18fc0bd9029046a 0x1ae4007401f8012 0x241c58156801f 0xae00a803511f2))) (q (q (w 0x5401a8f9d01d1 0xb6004800f0b8a 0x103400386051815 0x17140118c1f09ae) (w 0x229c009883a800f 0x1dd4398872312ba 0x139c3cd807100f2 0x2bec0138007092a)) (q (w 0xb44e2846d0006 0x374c01580151212 0x24007851b0032 0x374c03280148007) (w 0x143f940078012 0x302c02c86051636 0x1c01187c3013e 0x1714007800303b6)))) (q (q (q (w 0x440148009002a 0xe00b80150e96 0x21ec44480611129 0x60008968800b) (w 0x2c6a001c01d0005 0x162007cb790036 0x3c00a87c3013e 0x4400380090b8a)) (q (w 0x843238d88801f 0x2473f88931352 0x3c01440138006 0x540038458801f) (w 0x304c3078012800f 0x4e31f80090712 0x3c7bd800902ad 0x4c000401b800e))) (q (q (w 0x1dcc02f895a8003 0x44be8a9b00f2 0x6c00a801f0032 0x7c00c4001800e) (w 0x4c000887f000a 0x240174001800e 0x1600780070052 0x256c4b590350dc5)) (q (w 0xccc3ac8a7d00f2 0x18dc3028d770416 0x2a5434b800b05ba 0x345c984d70d2a) (w 0x30c0858f5f09e2 0x5412b86b9004a 0x2e00485c50046 0x142405e8297006d))))) (q (q (w 0x1e44ad88e112d2 0x3c00a800b0032 0x17140028001000e 0xa400a897d0012) (w 0xa000c0110066 0x160008015008e 0x2400281db0051 0x2ac400a40018002)) (q (w 0x68c44c8014800b 0x540a88001000a 0x226c7dc40058012 0x14001801500f2) (w 0x540a88001123a 0x7400b80310012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h7 h55 h59 h61 h95 h97 h103 h104
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3879,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),Z2678⟩,⟨⟨Z391,Z3967,Z391,Z391⟩,(R u82 Z1119 82),(R u104 Z2051 104),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z595,Z4043,Z595,Z595⟩,Z1286,Z2224,Z3318⟩,⟨⟨(R u7 Z729 7),Z4124,(R u7 Z729 7),(R u7 Z729 7)⟩,(R (R Z1471 u31 31) u61 61),Z2357,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z1780,(R u55 Z2713 55)⟩,⟨⟨(R u65 Z440 65),Z3985,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1178 u71 71) u119 119),Z2089,Z2989⟩,⟨⟨Z620,Z4060,Z620,Z620⟩,(R u82 Z1334 82),Z2253,Z3437⟩,⟨⟨Z786,Z4140,Z786,Z786⟩,Z1509,Z2377,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1008 82),(R u104 (R u98 Z1837 98) 104),Z2782⟩,⟨⟨(R Z510 u66 66),Z4009,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1215,(R u34 Z2122 34),Z3017⟩,⟨⟨Z652,Z4078,Z652,Z652⟩,Z1381,Z2275,Z3501⟩,⟨⟨Z809,Z4157,Z809,Z809⟩,Z1545,Z2488,Z3793⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3950,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1076,Z1905,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z544,Z4026,Z544,Z544⟩,Z1242,Z2166,Z3196⟩,⟨⟨Z702,(R Z4108 u103 103),Z702,Z702⟩,Z1427,Z2329,Z3589⟩,⟨(R u18 (R u1 Z833 1) 18),Z1617,(R u55 Z2601 55),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3897,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 (R Z1729 u2 2) 34),Z2682⟩,⟨⟨(R u104 Z398 104),Z3972,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1129,(R u104 Z2055 104),Z2947⟩,⟨⟨Z601,Z4047,Z601,Z601⟩,(R u18 Z1297 18),Z2229,Z3325⟩,⟨⟨(R u95 Z756 95),Z4128,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1478,Z2362,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3917,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R (R Z1794 u97 97) u103 103),Z2736⟩,⟨⟨(R u65 Z447 65),(R Z3994 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,Z2096,Z2995⟩,⟨⟨Z626,Z4064,Z626,Z626⟩,Z1355,Z2257,Z3460⟩,⟨⟨Z790,Z4144,Z790,Z790⟩,Z1516,Z2381,Z3745⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1012 82),(R u98 Z1841 98),Z2789⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,Z1222,(R u34 Z2132 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z659,Z4085,Z659,Z659⟩,Z1398,(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨⟨Z814,Z4161,Z814,Z814⟩,(R u127 (R u95 Z1583 95) 127),(R Z2538 u97 97),Z3813⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3955,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1083 18),(R u104 (R u98 Z1932 98) 104),(R u55 Z2829 55)⟩,⟨⟨Z551,Z4030,Z551,Z551⟩,Z1254,(R (R Z2195 u47 47) u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z714,(R Z4112 u103 103),Z714,Z714⟩,Z1432,Z2333,Z3596⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1629 u31 31) u64 64),Z2624,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z937,(R u98 Z1739 98),Z2696⟩,⟨⟨(R u1 Z414 1),Z3977,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 (R u7 Z1139 7) 55),(R u104 (R Z2059 u103 103) 104),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z611,Z4051,Z611,Z611⟩,(R u82 Z1319 82),Z2233,Z3337⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,(R u95 Z1485 95),Z2367,Z3706⟩⟩,⟨⟨⟨Z184,Z3922,Z184,Z184⟩,(R u18 Z982 18),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z455,Z3998,Z455,Z455⟩,Z1200,Z2103,Z3003⟩,⟨⟨Z633,Z4069,Z633,Z633⟩,(R (R Z1366 u31 31) u59 59),Z2262,Z3467⟩,⟨⟨Z794,Z4149,Z794,Z794⟩,Z1534,(R (R Z2458 u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3940,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1046,Z1867,Z2804⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,Z1226,(R u98 Z2151 98),Z3112⟩,⟨⟨Z665,Z4095,Z665,Z665⟩,Z1403,Z2311,Z3553⟩,⟨⟨Z818,Z4165,Z818,Z818⟩,(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2560 18) 34),Z3824⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3959,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1094 18),(R u104 (R u98 Z1942 98) 104),(R u55 Z2866 55)⟩,⟨⟨Z558,Z4034,Z558,Z558⟩,Z1265,Z2211,Z3223⟩,⟨⟨Z719,Z4116,Z719,Z719⟩,Z1438,Z2343,Z3616⟩,⟨(R u18 Z890 18),(R u95 Z1635 95),(R (R Z2645 u119 119) u123 123),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1746,(R u55 Z2703 55)⟩,⟨⟨(R u1 Z423 1),Z3981,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1156,Z2076,Z2966⟩,⟨⟨Z615,Z4056,Z615,Z615⟩,(R u82 Z1328 82),Z2243,Z3385⟩,⟨⟨Z782,Z4136,Z782,Z782⟩,Z1501,Z2371,Z3722⟩⟩,⟨⟨⟨Z194,Z3926,Z194,Z194⟩,(R u82 Z997 82),(R u98 Z1827 98),Z2755⟩,⟨⟨Z489,Z4005,Z489,Z489⟩,Z1211,(R Z2114 u97 97),Z3012⟩,⟨⟨Z646,Z4074,Z646,Z646⟩,Z1370,Z2268,Z3493⟩,⟨⟨Z804,Z4153,Z804,Z804⟩,Z1539,(R u104 Z2472 104),Z3765⟩⟩,⟨⟨⟨Z282,Z3945,Z282,Z282⟩,Z1064,Z1888,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z536,(R Z4022 u103 103),Z536,Z536⟩,Z1230,(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z671,(R Z4104 u103 103),Z671,Z671⟩,Z1413,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨Z822,(R u127 (R u95 Z1598 95) 127),(R u98 (R u82 Z2586 82) 98),Z3837⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3963,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z588,Z4039,Z588,Z588⟩,Z1277,(R Z2220 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z723,Z4120,Z723,Z723⟩,Z1442,Z2351,Z3632⟩,⟨(R u82 Z902 82),(R Z1658 u128 128),Z2655,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u34 Z1719 34),Z2679⟩,⟨⟨(R u104 Z392 104),(R Z3969 u103 103),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u82 Z1120 82),(R u104 Z2052 104),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z597,Z4044,Z597,Z597⟩,Z1287,Z2226,Z3319⟩,⟨⟨(R u7 Z735 7),Z4125,(R u7 Z735 7),(R u7 Z735 7)⟩,(R (R Z1473 u31 31) u61 61),Z2358,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,Z1781,(R u55 Z2716 55)⟩,⟨⟨(R u65 Z441 65),Z3986,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,Z2091,Z2991⟩,⟨⟨Z621,Z4061,Z621,Z621⟩,Z1337,Z2254,Z3439⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1510,Z2378,Z3737⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3933,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u104 (R u98 Z1838 98) 104),Z2783⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,Z1216,(R u34 Z2125 34),Z3071⟩,⟨⟨Z653,(R Z4079 u103 103),Z653,Z653⟩,(R u95 Z1384 95),Z2276,Z3505⟩,⟨⟨Z810,Z4158,Z810,Z810⟩,Z1546,Z2511,Z3794⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3951,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1077 18),(R u34 Z1910 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z545,Z4027,Z545,Z545⟩,Z1247,Z2170,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z703,(R Z4109 u103 103),Z703,Z703⟩,Z1428,Z2330,Z3591⟩,⟨(R u18 (R u1 Z836 1) 18),Z1618,(R u55 Z2607 55),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3899,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1735 98),Z2690⟩,⟨⟨(R u104 Z399 104),Z3974,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1130,(R u104 Z2056 104),Z2948⟩,⟨⟨Z605,Z4048,Z605,Z605⟩,(R u18 Z1299 18),Z2230,Z3327⟩,⟨⟨(R u95 Z762 95),Z4129,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1479,Z2363,Z3697⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3918,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z972 18),(R (R Z1795 u97 97) u103 103),Z2745⟩,⟨⟨(R u65 Z449 65),Z3995,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1196,Z2097,Z2997⟩,⟨⟨Z628,Z4065,Z628,Z628⟩,(R Z1362 u31 31),Z2258,Z3462⟩,⟨⟨Z791,Z4145,Z791,Z791⟩,Z1529,Z2435,Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3937,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1021,Z1852,Z2793⟩,⟨⟨Z522,Z4014,Z522,Z522⟩,Z1223,(R u34 Z2137 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,Z1399,(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨⟨Z815,Z4162,Z815,Z815⟩,(R u127 (R u95 Z1586 95) 127),(R Z2539 u97 97),Z3816⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3956,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z2859⟩,⟨⟨Z554,Z4031,Z554,Z554⟩,Z1256,(R (R Z2196 u47 47) u59 59),Z3220⟩,⟨⟨Z716,(R Z4113 u103 103),Z716,Z716⟩,Z1433,Z2337,Z3613⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1630 u31 31) u64 64),Z2636,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z939,(R u98 Z1740 98),Z2697⟩,⟨⟨(R u1 Z417 1),Z3978,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u55 Z1142 55),(R u104 (R Z2060 u103 103) 104),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z612,(R Z4053 u103 103),Z612,Z612⟩,(R u82 Z1322 82),Z2235,Z3339⟩,⟨⟨Z779,Z4133,Z779,Z779⟩,Z1490,Z2368,Z3716⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,(R u18 Z983 18),(R u34 Z1815 34),(R Z2751 u125 125)⟩,⟨⟨(R Z483 u2 2),Z3999,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1202,Z2106,Z3004⟩,⟨⟨Z634,Z4070,Z634,Z634⟩,(R (R Z1367 u31 31) u59 59),Z2265,Z3488⟩,⟨⟨Z795,Z4150,Z795,Z795⟩,Z1535,(R (R (R Z2459 u40 40) u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨Z247,Z3942,Z247,Z247⟩,Z1053,Z1875,Z2805⟩,⟨⟨Z530,Z4018,Z530,Z530⟩,Z1227,(R u98 Z2152 98),Z3113⟩,⟨⟨Z667,Z4099,Z667,Z667⟩,Z1404,Z2320,Z3559⟩,⟨⟨Z819,Z4166,Z819,Z819⟩,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2561 18) 34),Z3830⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3960,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1095 18),(R u104 (R u98 Z1943 98) 104),(R u104 Z2897 104)⟩,⟨⟨Z559,Z4035,Z559,Z559⟩,Z1268,(R (R Z2217 u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z720,Z4117,Z720,Z720⟩,Z1439,Z2344,Z3618⟩,⟨(R u18 Z894 18),(R u95 Z1637 95),(R (R Z2646 u119 119) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z953,Z1751,(R u55 Z2704 55)⟩,⟨⟨(R u1 Z424 1),Z3982,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1157 95),Z2080,Z2969⟩,⟨⟨Z616,Z4057,Z616,Z616⟩,(R u82 Z1329 82),Z2247,Z3412⟩,⟨⟨Z783,Z4137,Z783,Z783⟩,Z1502,Z2374,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3928 u103 103),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z998 82),(R u98 Z1828 98),Z2773⟩,⟨⟨Z497,Z4006,Z497,Z497⟩,Z1212,(R Z2115 u97 97),Z3013⟩,⟨⟨Z648,Z4075,Z648,Z648⟩,(R u95 Z1372 95),Z2269,Z3495⟩,⟨⟨Z805,Z4154,Z805,Z805⟩,Z1540,(R u104 Z2476 104),Z3771⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,Z1065,Z1898,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z539,Z4023,Z539,Z539⟩,Z1231,(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z694,(R Z4105 u103 103),Z694,Z694⟩,Z1423,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨Z823,(R u127 (R u95 Z1599 95) 127),(R u98 (R u82 Z2587 82) 98),Z3840⟩⟩,⟨⟨⟨(R u7 Z323 7),Z3964,(R u7 Z323 7),(R u7 Z323 7)⟩,(R u82 Z1113 82),(R u55 Z1970 55),Z2912⟩,⟨⟨Z590,Z4040,Z590,Z590⟩,Z1280,(R (R Z2221 u111 111) u123 123),(R Z3228 u125 125)⟩,⟨⟨Z724,Z4121,Z724,Z724⟩,Z1447,Z2354,Z3633⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),Z2656,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u34 Z1720 34),Z2680⟩,⟨⟨(R u104 Z394 104),Z3970,(R u104 Z394 104),(R u104 Z394 104)⟩,(R u82 Z1121 82),(R u104 Z2053 104),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z599,Z4045,Z599,Z599⟩,Z1288,Z2227,Z3321⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4126,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u95 Z1474 95),Z2359,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3915,(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,Z1782,Z2732⟩,⟨⟨(R u65 Z443 65),Z3988,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,Z2093,Z2992⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,Z1341,Z2255,Z3452⟩,⟨⟨Z788,Z4142,Z788,Z788⟩,Z1513,Z2379,Z3739⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3934,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1010 82),(R u98 Z1839 98),Z2787⟩,⟨⟨Z513,Z4011,Z513,Z513⟩,Z1217,(R u34 Z2128 34),Z3087⟩,⟨⟨Z654,Z4081,Z654,Z654⟩,Z1394,(R (R Z2297 u47 47) u61 61),Z3510⟩,⟨⟨Z812,Z4159,Z812,Z812⟩,Z1547,Z2525,Z3799⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3952,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u18 Z1081 18),(R u34 Z1911 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z547,Z4028,Z547,Z547⟩,Z1248,(R (R Z2191 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z705,(R Z4110 u103 103),Z705,Z705⟩,Z1429,Z2331,Z3593⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1627 u31 31),(R u55 Z2613 55),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u98 Z1736 98),Z2691⟩,⟨⟨(R Z400 u71 71),Z3975,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u55 Z1133 55),(R u104 Z2057 104),Z2958⟩,⟨⟨Z607,Z4049,Z607,Z607⟩,(R u18 Z1305 18),Z2231,Z3328⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z4130,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,Z1481,Z2364,Z3703⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,(R u18 Z974 18),Z1799,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3996,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,Z2100,Z2998⟩,⟨⟨Z630,(R Z4067 u103 103),Z630,Z630⟩,(R (R Z1363 u31 31) u59 59),Z2259,Z3463⟩,⟨⟨Z792,Z4146,Z792,Z792⟩,Z1532,Z2448,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3938,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1023,Z1854,Z2794⟩,⟨⟨Z524,Z4015,Z524,Z524⟩,Z1224,(R u98 Z2145 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z663,Z4091,Z663,Z663⟩,Z1400,Z2307,Z3546⟩,⟨⟨Z816,Z4163,Z816,Z816⟩,(R u127 (R u95 Z1588 95) 127),(R u34 (R u18 Z2551 18) 34),Z3817⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3957,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1088 18),(R u98 Z1937 98),(R u55 Z2860 55)⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,Z1259,Z2198,Z3221⟩,⟨⟨Z717,Z4114,Z717,Z717⟩,Z1436,Z2339,Z3614⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3904,(R u1 Z91 1),(R u1 Z91 1)⟩,Z940,(R u98 Z1742 98),Z2699⟩,⟨⟨(R u1 Z420 1),Z3979,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u55 (R u7 Z1145 7) 55),Z2064,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,(R u82 Z1323 82),Z2240,Z3341⟩,⟨⟨Z780,Z4134,Z780,Z780⟩,(R Z1498 u125 125),Z2369,Z3718⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,(R u18 Z985 18),(R Z1824 u40 40),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z484 u2 2),Z4000,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1205,Z2109,Z3007⟩,⟨⟨Z638,Z4072,Z638,Z638⟩,(R u95 Z1368 95),Z2266,Z3489⟩,⟨⟨Z796,Z4151,Z796,Z796⟩,Z1536,(R (R (R Z2460 u40 40) u47 47) u64 64),Z3763⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,Z1058,Z1886,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z531,Z4019,Z531,Z531⟩,Z1228,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z668,Z4101,Z668,Z668⟩,Z1407,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨⟨Z820,Z4167,Z820,Z820⟩,(R u127 (R u95 Z1595 95) 127),(R u98 (R u82 Z2577 82) 98),Z3833⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3961,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1103 82),(R u104 (R u98 Z1944 98) 104),Z2898⟩,⟨⟨Z564,Z4036,Z564,Z564⟩,Z1271,(R Z2218 u111 111),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z721,Z4118,Z721,Z721⟩,Z1440,Z2345,Z3619⟩,⟨(R u18 (R Z900 u2 2) 18),(R u95 Z1640 95),Z2647,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,Z961,Z1763,Z2710⟩,⟨⟨(R u1 Z426 1),Z3983,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1160 95),Z2083,Z2977⟩,⟨⟨Z617,Z4058,Z617,Z617⟩,(R u82 Z1331 82),Z2250,Z3417⟩,⟨⟨Z784,Z4138,Z784,Z784⟩,Z1503,Z2375,Z3730⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3929,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1000 82),(R u98 Z1829 98),Z2776⟩,⟨⟨Z498,Z4007,Z498,Z498⟩,Z1213,Z2117,Z3015⟩,⟨⟨Z650,Z4076,Z650,Z650⟩,(R u95 Z1378 95),Z2270,Z3496⟩,⟨⟨Z807,Z4155,Z807,Z807⟩,Z1541,(R u104 Z2479 104),Z3773⟩⟩,⟨⟨⟨Z288,Z3947,Z288,Z288⟩,Z1069,(R (R Z1900 u97 97) u103 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z542,Z4024,Z542,Z542⟩,Z1235,(R u98 Z2161 98),(R Z3123 u128 128)⟩,⟨⟨Z695,(R Z4106 u103 103),Z695,Z695⟩,Z1424,(R Z2327 u125 125),Z3578⟩,⟨Z824,(R u95 Z1600 95),Z2594,Z3841⟩⟩,⟨⟨⟨Z353,Z3965,Z353,Z353⟩,(R u82 Z1114 82),(R u55 (R u7 Z1974 7) 55),Z2922⟩,⟨⟨Z593,Z4041,Z593,Z593⟩,Z1282,(R (R Z2222 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨⟨Z725,Z4122,Z725,Z725⟩,(R (R Z1469 u31 31) u61 61),Z2355,Z3635⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),Z2668,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u34 Z1723 34),Z2681⟩,⟨⟨(R u104 Z395 104),Z3971,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1126,(R u104 Z2054 104),Z2946⟩,⟨⟨Z600,Z4046,Z600,Z600⟩,(R u18 Z1290 18),Z2228,Z3323⟩,⟨⟨(R u95 Z753 95),Z4127,(R u95 Z753 95),(R u95 Z753 95)⟩,(R u95 Z1475 95),Z2361,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1792,Z2733⟩,⟨⟨(R u65 Z446 65),(R Z3993 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,Z2094,Z2994⟩,⟨⟨Z624,Z4063,Z624,Z624⟩,Z1344,Z2256,Z3456⟩,⟨⟨Z789,Z4143,Z789,Z789⟩,Z1515,Z2380,Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3935,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),(R u98 Z1840 98),Z2788⟩,⟨⟨Z518,Z4012,Z518,Z518⟩,Z1218,(R u34 Z2131 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z657,Z4083,Z657,Z657⟩,Z1395,(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨⟨Z813,Z4160,Z813,Z813⟩,Z1548,(R Z2537 u97 97),Z3800⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3954,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u18 Z1082 18),(R u34 Z1922 34),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z548,Z4029,Z548,Z548⟩,Z1251,(R (R Z2193 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z713,(R Z4111 u103 103),Z713,Z713⟩,Z1430,Z2332,Z3595⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1628 u31 31) u64 64),Z2623,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3901,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z935,(R u98 Z1737 98),Z2692⟩,⟨⟨(R u1 Z411 1),Z3976,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1136 55),(R u104 (R Z2058 u103 103) 104),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z610,Z4050,Z610,Z610⟩,(R u82 Z1316 82),Z2232,Z3333⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,(R u95 Z1484 95),Z2365,Z3704⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,(R u18 Z981 18),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z3997,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1199,Z2102,Z3001⟩,⟨⟨Z632,Z4068,Z632,Z632⟩,(R (R Z1364 u31 31) u59 59),Z2261,Z3465⟩,⟨⟨Z793,Z4148,Z793,Z793⟩,Z1533,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3939,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1038,Z1866,Z2802⟩,⟨⟨Z525,Z4016,Z525,Z525⟩,Z1225,(R u98 Z2148 98),Z3111⟩,⟨⟨Z664,Z4093,Z664,Z664⟩,Z1401,Z2309,Z3547⟩,⟨⟨Z817,Z4164,Z817,Z817⟩,(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2557 18) 34),Z3823⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3958,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R u55 Z2863 55)⟩,⟨⟨Z557,Z4033,Z557,Z557⟩,Z1260,Z2205,Z3222⟩,⟨⟨Z718,Z4115,Z718,Z718⟩,Z1437,Z2341,Z3615⟩,⟨(R u82 (R u65 Z866 65) 82),(R u95 Z1633 95),(R (R Z2642 u119 119) u123 123),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3906 u103 103),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700⟩,⟨⟨(R u1 Z421 1),Z3980,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u55 (R u7 Z1148 7) 55),Z2070,Z2965⟩,⟨⟨Z614,Z4055,Z614,Z614⟩,(R u82 Z1325 82),Z2242,Z3384⟩,⟨⟨Z781,Z4135,Z781,Z781⟩,Z1500,Z2370,Z3719⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3925,(R Z190 u66 66),(R Z190 u66 66)⟩,Z995,(R u104 (R u98 Z1826 98) 104),Z2753⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,Z1210,(R Z2112 u97 97),Z3010⟩,⟨⟨Z645,Z4073,Z645,Z645⟩,Z1369,Z2267,Z3491⟩,⟨⟨Z797,Z4152,Z797,Z797⟩,Z1538,(R (R Z2461 u40 40) u64 64),Z3764⟩⟩,⟨⟨⟨Z281,Z3944,Z281,Z281⟩,Z1059,Z1887,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z532,Z4020,Z532,Z532⟩,Z1229,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z670,(R Z4103 u103 103),Z670,Z670⟩,Z1412,(R Z2324 u111 111),Z3572⟩,⟨Z821,(R u127 (R u95 Z1597 95) 127),(R u98 (R u82 Z2583 82) 98),Z3835⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3962,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1107 82),(R u98 Z1948 98),(R u104 Z2901 104)⟩,⟨⟨Z565,(R Z4038 u103 103),Z565,Z565⟩,Z1274,(R (R Z2219 u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z722,Z4119,Z722,Z722⟩,Z1441,Z2349,Z3620⟩,⟨(R u82 Z901 82),Z1643,Z2652,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,Z1769,(R u55 Z2712 55)⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1166 95),Z2086,Z2978⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,(R u82 Z1332 82),Z2252,Z3424⟩,⟨⟨Z785,Z4139,Z785,Z785⟩,Z1504,Z2376,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3930,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1007 82),(R u104 (R u98 Z1836 98) 104),Z2781⟩,⟨⟨(R Z509 u66 66),Z4008,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1214,(R u34 Z2119 34),Z3016⟩,⟨⟨Z651,Z4077,Z651,Z651⟩,(R u95 Z1379 95),Z2271,Z3498⟩,⟨⟨Z808,Z4156,Z808,Z808⟩,Z1542,(R (R Z2484 u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3949 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,(R (R Z1901 u97 97) u103 103),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,Z1236,(R u98 Z2163 98),Z3177⟩,⟨⟨Z700,(R Z4107 u103 103),Z700,Z700⟩,Z1426,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z830,Z1606,(R u55 Z2595 55),Z3847⟩⟩,⟨⟨⟨(R u7 Z354 7),Z3966,(R u7 Z354 7),(R u7 Z354 7)⟩,(R u82 Z1115 82),(R u55 (R u7 Z1977 7) 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z594,Z4042,Z594,Z594⟩,Z1283,Z2223,Z3317⟩,⟨⟨(R u7 Z726 7),Z4123,(R u7 Z726 7),(R u7 Z726 7)⟩,(R (R Z1470 u31 31) u61 61),Z2356,Z3637⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2670,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
