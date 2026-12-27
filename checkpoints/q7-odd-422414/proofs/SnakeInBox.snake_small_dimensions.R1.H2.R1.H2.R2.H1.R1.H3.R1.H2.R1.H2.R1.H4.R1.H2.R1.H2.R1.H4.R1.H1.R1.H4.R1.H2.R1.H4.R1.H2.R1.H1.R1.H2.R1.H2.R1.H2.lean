import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 155655) (lf 106114751766673) (lf 53332555817045) (lf 86871082516496)) (node (lf 82209907429036952849072136) (lf 1116998273120764072) (lf 7315480619) (lf 138552827412566)) (node (lf 8043492070650799079562) (lf 696393) (lf 136905574121656) (lf 8043492070650799079562)) (node (lf 160532187676712) (lf 123159329702032) (lf 3375425) (lf 160532187676712))) (node (node (lf 11208351879) (lf 133602945163411) (lf 139103053766861) (lf 1785946)) (node (lf 10403111059) (lf 102816283967642) (lf 202317119488048) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 5973286921) (lf 139104060407996) (lf 6936696433977169445004)) (node (lf 7046766631) (lf 14564368595) (lf 3457359) (lf 7046766631))) (node (node (lf 13624270987) (lf 12685058197) (lf 1585320401323098192) (lf 102265185058846)) (node (lf 118209782210711) (lf 106115557187741) (lf 13724918087124272185396) (lf 118209782210711)) (node (lf 720663361889681550) (lf 13691871370) (lf 3490065) (lf 720663361889681550)) (node (lf 102815948431499) (lf 119311441748119) (lf 3539297) (lf 102815948431499))) (node (node (lf 2080514063) (lf 101167352037526) (lf 15638225095) (lf 117660227125306)) (node (lf 87421711769747) (lf 9298023808193998979228) (lf 942135) (lf 87421711769747)) (node (lf 88521357631633) (lf 183623811121166) (lf 3309863) (lf 88521357631633)) (node (lf 8707709976289488486540) (lf 136904298930389) (lf 3539313) (lf 8707709976289488486540)))) (node (node (node (lf 1204363) (lf 105564995944592) (lf 51133398294557) (lf 117657408552976)) (node (lf 7674638247921714299016) (lf 1414163272303001626) (lf 199018181902378) (lf 133055940280416)) (node (lf 1286173) (lf 1745101) (lf 2072701) (lf 1286173)) (node (lf 12081004712) (lf 133605092925651) (lf 3522881) (lf 12081004712))) (node (node (lf 13356032135) (lf 1089973376486105234) (lf 139103322218701) (lf 2064508)) (node (lf 14161240211) (lf 35738222026781) (lf 134706483716275) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 3195139) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 16443449557) (lf 3359067) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 3825655847) (lf 1585320401054597152) (lf 123155906297886)) (node (lf 1269787) (lf 103916399599773) (lf 139104664576213) (lf 1269787)) (node (lf 87421510402190) (lf 14832738507) (lf 3375389) (lf 87421510402190)) (node (lf 7315267629) (lf 118761685926038) (lf 3342697) (lf 7315267629))) (node (node (lf 122891) (lf 66524816023607) (lf 1859783) (lf 136351925076026)) (node (lf 102814874558611) (lf 1441187618913452064) (lf 8121131113) (lf 102814874558611)) (node (lf 123705863954577) (lf 663629) (lf 3457327) (lf 123705863954577)) (node (lf 166029477330958) (lf 1117015867454554312) (lf 3342711) (lf 166029477330958)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 68725987057741) (lf 136349106503696)) (node (lf 1812127763) (lf 103916399648923) (lf 139104127393965) (lf 138554706460786)) (node (lf 85837127663781805736280076) (lf 14430052551) (lf 1711436585663037500) (lf 85837127663781805736280076)) (node (lf 1324087979945549830) (lf 133605092909203) (lf 3227973) (lf 1324087979945549830))) (node (node (lf 2885804043) (lf 7852236853) (lf 139103053652125) (lf 105563585773596)) (node (lf 30238650327047) (lf 68723570860061) (lf 134156727894194) (lf 30238650327047)) (node (lf 1288047087694594070) (lf 15638143177) (lf 3326211) (lf 1288047087694594070)) (node (lf 15637815465) (lf 16443416725) (lf 3539291) (lf 15637815465))) (node (node (lf 112710479093899) (lf 3691307031) (lf 123709823844512) (lf 102266795671606)) (node (lf 32437673615379) (lf 139101174472885) (lf 1135043461982863540) (lf 32437673615379)) (node (lf 53328528793629) (lf 15906513101) (lf 3490079) (lf 53328528793629)) (node (lf 12684992683) (lf 53332287348809) (lf 3506539) (lf 12684992683))) (node (node (lf 87420906365067) (lf 136901614297269) (lf 127558517047462) (lf 123158187999296)) (node (lf 102815008776339) (lf 106115557171361) (lf 8121032761) (lf 102815008776339)) (node (lf 123708011454621) (lf 6510223377) (lf 3309875) (lf 123708011454621)) (node (lf 4362477585) (lf 1558296054712582170) (lf 3391869) (lf 4362477585)))) (node (node (node (lf 9597689991) (lf 133603213615283) (lf 123709890977997) (lf 1490998)) (node (lf 5570256915) (lf 103366643826858) (lf 7315529777) (lf 5570256915)) (node (lf 121506572230797) (lf 1646665) (lf 139104664395965) (lf 121506572230797)) (node (lf 100066833784966) (lf 1089990970819895442) (lf 3293511) (lf 100066833784966))) (node (node (lf 10403029131) (lf 12148170901) (lf 9298167940976811278492) (lf 133051376877596)) (node (lf 118208171532435) (lf 68723839311901) (lf 2007157) (lf 118208171532435)) (node (lf 88521357615255) (lf 1663051) (lf 3547567) (lf 88521357615255)) (node (lf 8560118009301034123400) (lf 5973401623) (lf 3408225) (lf 8560118009301034123400))) (node (node (lf 774704907479523466) (lf 100617327796375) (lf 1859683) (lf 123157516910646)) (node (lf 50031738740763) (lf 139100905906333) (lf 991347) (lf 50031738740763)) (node (lf 35736342732817) (lf 15906480269) (lf 3309861) (lf 35736342732817)) (node (lf 15906250925) (lf 136903762043093) (lf 3408241) (lf 15906250925))) (node (node (lf 86871083442310) (lf 136902151184565) (lf 16712016073) (lf 119861129461846)) (node (lf 120409073901723) (lf 106115490054320) (lf 136905641238745) (lf 120409073901723)) (node (lf 1008911880453079196) (lf 123709085524113) (lf 3473723) (lf 1008911880453079196)) (node (lf 3288702993) (lf 120960977617050) (lf 3539325) (lf 3288702993))))) (node (node (node (node (lf 141838208024582) (lf 106114751733905) (lf 53332555817037) (lf 100065222246416)) (node (lf 114910844559503) (lf 1531963) (lf 199018853187658) (lf 123159932829786)) (node (lf 8043618172539944263826) (lf 178126521466952) (lf 136905573990584) (lf 8043618172539944263826)) (node (lf 1417385) (lf 1728595) (lf 3408193) (lf 1417385))) (node (node (lf 13355835527) (lf 133603213598867) (lf 139103053766813) (lf 1835104)) (node (lf 12013723795) (lf 1548349) (lf 1990771) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1139544861982818492) (lf 8117288054694580748428)) (node (lf 3825606697) (lf 14832804051) (lf 3490127) (lf 3825606697))) (node (node (lf 11476885643) (lf 16443220149) (lf 12986944727638820388896) (lf 105563719991326)) (node (lf 118209782145159) (lf 139101174472891) (lf 139104933028083) (lf 118209782145159)) (node (lf 87971601793174) (lf 14631395466) (lf 3522833) (lf 87971601793174)) (node (lf 11544125578) (lf 119311441649815) (lf 3195235) (lf 11544125578))) (node (node (lf 2080514063) (lf 100617260679318) (lf 15638225063) (lf 119859250413626)) (node (lf 87421711769739) (lf 1581121) (lf 712759) (lf 87421711769739)) (node (lf 106113677910173) (lf 183623408467982) (lf 3326247) (lf 106113677910173)) (node (lf 166029477363750) (lf 136904298930377) (lf 3342709) (lf 166029477363750)))) (node (node (node (lf 9799024774) (lf 105564995911824) (lf 51133398229021) (lf 119856431841296)) (node (lf 7674638256168252850316) (lf 1414163272302936090) (lf 1941613) (lf 136354475212896)) (node (lf 33537051025421) (lf 14228750536) (lf 68727329366077) (lf 33537051025421)) (node (lf 1368103) (lf 133605361361107) (lf 3547567) (lf 1368103))) (node (node (lf 109960827576454) (lf 4094074931) (lf 123709890863261) (lf 86871887822876)) (node (lf 14161436819) (lf 68723839311931) (lf 134706483585203) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 3227907) (lf 8117414157133615890572)) (node (lf 12416524455) (lf 14564368533) (lf 3391835) (lf 12416524455))) (node (node (lf 1155085) (lf 3825655831) (lf 12986944727638820388896) (lf 133051511095326)) (node (lf 32437673631771) (lf 139100906021037) (lf 139104664576181) (lf 32437673631771)) (node (lf 1318945) (lf 15906480331) (lf 3359007) (lf 1318945)) (node (lf 7315365933) (lf 118761685827734) (lf 3359083) (lf 7315365933))) (node (node (lf 2080497671) (lf 66524816023605) (lf 1859751) (lf 138550948364346)) (node (lf 120407060603027) (lf 1441187618913386528) (lf 8121131097) (lf 120407060603027)) (node (lf 123708011454623) (lf 6510223433) (lf 3506479) (lf 123708011454623)) (node (lf 166029074677774) (lf 1794139) (lf 3187075) (lf 166029074677774)))) (node (node (node (lf 4764852231) (lf 11289920813158069854226) (lf 68725987057693) (lf 138548129792016)) (node (lf 3422740499) (lf 103916399583387) (lf 16913375436) (lf 138555109113976)) (node (lf 103914654638235) (lf 118210990497927) (lf 1711436585662906428) (lf 103914654638235)) (node (lf 12282306727) (lf 133605361344659) (lf 3293509) (lf 12282306727))) (node (node (lf 2885902347) (lf 93091568025198314593337364) (lf 9298167940976811344076) (lf 117658213859356)) (node (lf 47832447049751) (lf 68723839311925) (lf 134156727763122) (lf 47832447049751)) (node (lf 1288047087694594062) (lf 14564270217) (lf 3350935) (lf 1288047087694594062)) (node (lf 12416524425) (lf 1761367) (lf 3244381) (lf 12416524425))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 123709823778976) (lf 105565330604086)) (node (lf 50029859659795) (lf 106115557073053) (lf 1117027414004367540) (lf 50029859659795)) (node (lf 35736342749201) (lf 14027432077) (lf 3522847) (lf 35736342749201)) (node (lf 15906218155) (lf 66526963769431) (lf 3539307) (lf 15906218155))) (node (node (lf 87420906365063) (lf 106115288719529) (lf 1908841) (lf 133053792796736)) (node (lf 120407194820755) (lf 106115557105825) (lf 8120901689) (lf 120407194820755)) (node (lf 123708011454609) (lf 663569) (lf 3473717) (lf 123708011454609)) (node (lf 532529) (lf 1558295504352788506) (lf 3416479) (lf 532529)))) (node (node (node (lf 10134560903) (lf 133602810945683) (lf 139103322218715) (lf 1523770)) (node (lf 10134659219) (lf 103366643826842) (lf 202317388120144) (lf 10134659219)) (node (lf 121508719730843) (lf 7047028807) (lf 139104597410012) (lf 121508719730843)) (node (lf 1384489) (lf 5973385299) (lf 3342663) (lf 1384489))) (node (node (lf 11476770955) (lf 16443154611) (lf 9298154428528259072156) (lf 136349911810076)) (node (lf 118209782145171) (lf 68723570810909) (lf 68727597867123) (lf 118209782145171)) (node (lf 88521357615247) (lf 745547) (lf 3383707) (lf 88521357615247)) (node (lf 1400875) (lf 5839151175) (lf 3473761) (lf 1400875))) (node (node (lf 918820095555379338) (lf 101167352135846) (lf 23757471843) (lf 136351656640566)) (node (lf 50031738707987) (lf 7084401006900703232156) (lf 991319) (lf 50031738707987)) (node (lf 53328528777233) (lf 8707854109071898132620) (lf 3326245) (lf 53328528777233)) (node (lf 12684992653) (lf 123709622509769) (lf 3457393) (lf 12684992653))) (node (node (lf 86871016292486) (lf 136902151184553) (lf 16712016041) (lf 123159664394326)) (node (lf 120409073868947) (lf 106115490054304) (lf 136905641107641) (lf 120409073868947)) (node (lf 1008911880453062800) (lf 123159329734856) (lf 3506491) (lf 1008911880453062800)) (node (lf 4362477609) (lf 120960977551514) (lf 3383707) (lf 4362477609))))) (node (node (node (node (lf 1138823) (lf 105564995944616) (lf 68725987057755) (lf 102264245534736)) (node (lf 6493974569610265067656) (lf 33539064422427) (lf 199018853187626) (lf 136354072559706)) (node (lf 8043618172539944263818) (lf 1679561) (lf 1121530463204868280) (lf 8043618172539944263818)) (node (lf 1482921) (lf 12470512451469814947858) (lf 3473729) (lf 1482921))) (node (node (lf 11208417415) (lf 837769598330101906) (lf 139103322218709) (lf 1982578)) (node (lf 14161207443) (lf 35738222026805) (lf 64329148424243) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 3162371) (lf 8117414157133615939732)) (node (lf 7046832169) (lf 16443416787) (lf 3539279) (lf 7046832169))) (node (node (lf 13624369291) (lf 1499191) (lf 1585320401323098144) (lf 117658348077086)) (node (lf 819742003734659206) (lf 103916399665309) (lf 136905641320661) (lf 819742003734659206)) (node (lf 87971601793166) (lf 7315628109) (lf 3277079) (lf 87971601793166)) (node (lf 4094009387) (lf 118211661586583) (lf 3342691) (lf 4094009387))) (node (node (lf 139279) (lf 1515577) (lf 1908935) (lf 123157785346106)) (node (lf 102815008792731) (lf 35738221944865) (lf 1684412238985347126) (lf 102815008792731)) (node (lf 123705863954589) (lf 1712209) (lf 3359023) (lf 123705863954589)) (node (lf 1360113478563840014) (lf 1008925627905638600) (lf 3211639) (lf 1360113478563840014)))) (node (node (node (lf 1105927) (lf 1466419) (lf 68725718605853) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 1024109) (lf 138553498501216)) (node (lf 51129237069837) (lf 1630279) (lf 68726792364093) (lf 51129237069837)) (node (lf 3691323431) (lf 133605361377491) (lf 3178821) (lf 3691323431))) (node (node (lf 109962438189190) (lf 4094107701) (lf 139103322218653) (lf 100066027552796)) (node (lf 116560313360530) (lf 68723570860085) (lf 133605898215603) (lf 116560313360530)) (node (lf 1302559) (lf 15638077641) (lf 3260675) (lf 1302559)) (node (lf 12416589993) (lf 16443482325) (lf 3473755) (lf 12416589993))) (node (node (lf 86321394720907) (lf 3691405351) (lf 123709890961569) (lf 136350046027806)) (node (lf 50029859676187) (lf 139100906021021) (lf 139104933028053) (lf 50029859676187)) (node (lf 18144022470673) (lf 13758980237) (lf 3408159) (lf 18144022470673)) (node (lf 7315234829) (lf 118211594469526) (lf 3391851) (lf 7315234829))) (node (node (lf 122887) (lf 66524816023593) (lf 15235342503) (lf 117660629778496)) (node (lf 102814874558603) (lf 1441187618644951072) (lf 8121131065) (lf 102814874558603)) (node (lf 106113677893777) (lf 663625) (lf 3522863) (lf 106113677893777)) (node (lf 1450033) (lf 1558296054712647754) (lf 3219847) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 102816619602099) (lf 105181121517887267174711324) (lf 1277980)) (node (lf 5570224147) (lf 102816351084699) (lf 16913375404) (lf 5570224147)) (node (lf 121506840682651) (lf 14430036103) (lf 1711436585126035516) (lf 121506840682651)) (node (lf 11342766215) (lf 981902380739747986) (lf 3342661) (lf 11342766215))) (node (node (lf 5033385995) (lf 12416622771) (lf 8265136760400524181660) (lf 119857237147676)) (node (lf 10256777044238822162438) (lf 35738221912093) (lf 1099011914909499570) (lf 10256777044238822162438)) (node (lf 1288047087694561294) (lf 15638012041) (lf 3482023) (lf 1288047087694561294)) (node (lf 15637881001) (lf 5973401683) (lf 3318163) (lf 15637881001))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 123709555343520) (lf 117659958689846)) (node (lf 32437673615371) (lf 139101174472877) (lf 1135041812513849524) (lf 32437673615371)) (node (lf 53328528793617) (lf 15906611405) (lf 3178789) (lf 53328528793617)) (node (lf 12685025453) (lf 66526963769417) (lf 3285391) (lf 12685025453))) (node (node (lf 79174434898054) (lf 136902151184567) (lf 8121032745) (lf 136352327729216)) (node (lf 102815008776331) (lf 106115288670369) (lf 66528306077785) (lf 102815008776331)) (node (lf 864779649745649808) (lf 6510223377) (lf 3359035) (lf 864779649745649808)) (node (lf 401425) (lf 121510733439131) (lf 3473789) (lf 401425)))) (node (node (node (lf 13355786375) (lf 102816619585683) (lf 123709890977949) (lf 1572928)) (node (lf 10403094675) (lf 103366643761306) (lf 202317388120112) (lf 10403094675)) (node (lf 121508719763613) (lf 7047094345) (lf 139104597409980) (lf 121508719763613)) (node (lf 3288670247) (lf 6241853525) (lf 3359055) (lf 3288670247))) (node (node (lf 10403045515) (lf 12685090997) (lf 9298167940976408625308) (lf 138548935098396)) (node (lf 100615985488007) (lf 106115557187765) (lf 68727329415253) (lf 100615985488007)) (node (lf 88521357582479) (lf 120410282221707) (lf 3375377) (lf 88521357582479)) (node (lf 483371) (lf 5839151127) (lf 3490145) (lf 483371))) (node (node (lf 1171471) (lf 101167352135830) (lf 1982691) (lf 138550679928886)) (node (lf 50031738707979) (lf 9298023808194401697964) (lf 991287) (lf 50031738707979)) (node (lf 53330676293661) (lf 183623811153990) (lf 3162407) (lf 53330676293661)) (node (lf 15906349229) (lf 136904298930391) (lf 3482023) (lf 15906349229))) (node (node (lf 1187857) (lf 864792845495992488) (lf 136904835670185) (lf 133055269191766)) (node (lf 120409073868939) (lf 106115489988768) (lf 136904835801273) (lf 120409073868939)) (node (lf 368681) (lf 114912656949392) (lf 3522875) (lf 368681)) (node (lf 3288670225) (lf 120410617757850) (lf 1179664) (lf 3288670225))))) (node (node (node (node (lf 1204359) (lf 97318323159184) (lf 53332555816989) (lf 105562780467216)) (node (lf 7674566190327676371080) (lf 1414163272303001642) (lf 199018852991018) (lf 138553095848026)) (node (lf 8043618171440365453450) (lf 1745097) (lf 136904768684216) (lf 8043618171440365453450)) (node (lf 1482925) (lf 120410953392339) (lf 3506497) (lf 1482925))) (node (node (lf 13355901063) (lf 1089971177462849682) (lf 123709890928797) (lf 2031736)) (node (lf 12013756563) (lf 35738222026797) (lf 134706483716307) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 3187075) (lf 8117414157133615939724)) (node (lf 7046897705) (lf 14832836821) (lf 3162451) (lf 7046897705))) (node (node (lf 13624500363) (lf 3825655859) (lf 1585320401323032608) (lf 119857371365406)) (node (lf 963857191810515078) (lf 139100906021045) (lf 136905641320629) (lf 963857191810515078)) (node (lf 87971601760398) (lf 14027432139) (lf 3244315) (lf 87971601760398)) (node (lf 4094042157) (lf 118761685926086) (lf 3309929) (lf 4094042157))) (node (node (lf 2080497675) (lf 35737953558569) (lf 1908903) (lf 133053390143546)) (node (lf 120407194837147) (lf 1441187618913452080) (lf 2039929) (lf 120407194837147)) (node (lf 106113677910161) (lf 6510223437) (lf 3408175) (lf 106113677910161)) (node (lf 166029477363726) (lf 1117012018962530504) (lf 3252619) (lf 166029477363726)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 68725987057749) (lf 133050571571216)) (node (lf 1543675923) (lf 103916399648939) (lf 893005) (lf 136355683172466)) (node (lf 85837127663781805736280084) (lf 1468220762355195910) (lf 1711436585663037532) (lf 85837127663781805736280084)) (node (lf 3691307015) (lf 120410953375891) (lf 3195205) (lf 3691307015))) (node (node (lf 1812062219) (lf 7852204085) (lf 139103053717661) (lf 102265050841116)) (node (lf 1237015) (lf 68723570860077) (lf 134156727894226) (lf 1237015)) (node (lf 10551681742394114621454) (lf 14027399305) (lf 3293443) (lf 10551681742394114621454)) (node (lf 11879653513) (lf 14832803989) (lf 3490139) (lf 11879653513))) (node (node (lf 95118293049483) (lf 3691405335) (lf 123709823844560) (lf 138549069316126)) (node (lf 50031738724379) (lf 106115557138589) (lf 139104933028021) (lf 50031738724379)) (node (lf 35736342749213) (lf 14832771277) (lf 3473695) (lf 35736342749213)) (node (lf 11879686315) (lf 1777753) (lf 3457387) (lf 11879686315))) (node (node (lf 253967) (lf 106115288719541) (lf 1630375) (lf 119859653066816)) (node (lf 120409073885339) (lf 106115557171377) (lf 8121032793) (lf 120409073885339)) (node (lf 123705863938193) (lf 794705) (lf 3162419) (lf 123705863938193)) (node (lf 401449) (lf 1558296054712647706) (lf 3375485) (lf 401449)))) (node (node (node (lf 4764917767) (lf 133602945179827) (lf 123709890978005) (lf 1294366)) (node (lf 3422773267) (lf 846779546229620890) (lf 15906472108) (lf 3422773267)) (node (lf 103914386186381) (lf 117661167575174) (lf 139104664527069) (lf 103914386186381)) (node (lf 12282290311) (lf 1089988771796639890) (lf 3211591) (lf 12282290311))) (node (node (lf 9597722763) (lf 12685058227) (lf 9298167940976811344028) (lf 123155772080156)) (node (lf 100615985488019) (lf 68723839311917) (lf 133605831098546) (lf 100615985488019)) (node (lf 1288046537603203086) (lf 8560262142083443769480) (lf 3514795) (lf 1288046537603203086)) (node (lf 15637749897) (lf 5973401671) (lf 3375457) (lf 15637749897))) (node (node (lf 112711552966797) (lf 101717107859607) (lf 1013430876934635680) (lf 119858981978166)) (node (lf 50029859659787) (lf 139101174472861) (lf 1135043461982617780) (lf 50029859659787)) (node (lf 53330676293663) (lf 14832738445) (lf 3195173) (lf 53330676293663)) (node (lf 11879686285) (lf 123709622509781) (lf 3375473) (lf 11879686285))) (node (node (lf 86871083442314) (lf 136901614297257) (lf 1621361843598065704) (lf 138551351017536)) (node (lf 120407194820747) (lf 869298094524989600) (lf 66527500640313) (lf 120407194820747)) (node (lf 1008894837821505680) (lf 123709085556881) (lf 3391803) (lf 1008894837821505680)) (node (lf 4362477613) (lf 120960977617098) (lf 3506557) (lf 4362477613)))) (node (node (node (lf 10134610055) (lf 133603213631667) (lf 139103053766869) (lf 1753174)) (node (lf 12013707411) (lf 846779546229620890) (lf 202317387923504) (lf 12013707411)) (node (lf 121508719730829) (lf 7047159881) (lf 139104597278908) (lf 121508719730829)) (node (lf 3825541159) (lf 7852433429) (lf 3408207) (lf 3825541159))) (node (node (lf 11476787339) (lf 16443187381) (lf 1843297) (lf 100066161770526)) (node (lf 118208171532423) (lf 106115557187757) (lf 68727597867061) (lf 118208171532423)) (node (lf 87421577519247) (lf 14631403723) (lf 3457297) (lf 87421577519247)) (node (lf 352267) (lf 5839052823) (lf 3514795) (lf 352267))) (node (node (lf 1140973575) (lf 828762948696850582) (lf 1908963) (lf 105565599039546)) (node (lf 85231410240267290920763402) (lf 9298010295745849426076) (lf 942167) (lf 85231410240267290920763402)) (node (lf 53330676293649) (lf 183623811153934) (lf 3211559) (lf 53330676293649)) (node (lf 15906218125) (lf 136903762043081) (lf 3506545) (lf 15906218125))) (node (node (lf 82209907429036952849072140) (lf 1116994424628740264) (lf 136355079848104) (lf 136353804124246)) (node (lf 6862900449933387776138) (lf 106115221553312) (lf 136905574121688) (lf 6862900449933387776138)) (node (lf 434217) (lf 123159329734800) (lf 3350935) (lf 434217)) (node (lf 4362477585) (lf 1810525) (lf 85771570872336) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x181a34ac1f50c19 0xd7234bc1f503e6 0xcac185469986de 0x1a762fd854a8d37) (w 0x1a86098869f8b02 0xbaa351c5fb0b01 0x36409846a58d3e 0x162629c85888d4f)) (q (w 0x154417685370b0d 0x1aae06c86648d53 0x1122356c5fb0ac9 0x7c00546af82ae) (w 0x1a742db46b18146 0x15d235ac1350d67 0x1a8c2b245758bf6 0x1ae6132825c8d6f))) (q (q (w 0x2a35dc38d07ed 0xd1c34d46bd8082 0x1b062fd85d68d7f 0x154a361c4db0c4d) (w 0x16fc2a046c58a72 0x6ec14e45418bbe 0x1b2635685d68d8f 0x153a365c1f305d9)) (q (w 0x1a2a366c5690bba 0x36409946cf89b6 0x136c271865a8da3 0x19fc26e86548da7) (w 0x6f40f346558da6 0x183236bc6410dab 0x128236cc15702a6 0x175c176844909ee)))) (q (q (q (w 0x2a27bc5810b6e 0x17ac2b746db8446 0x15be0c082130aaa 0xb9a36ec0c10291) (w 0x8fc26b46df8556 0xc8c19583ca8dc3 0x1b9623783ca8dc7 0x892373c6cd0265)) (q (w 0x74c28e46e9846a 0x15d42c046eb83a2 0x1bbe0b581468ddb 0x19bc338841b0ced) (w 0x114c1d086be8de3 0x1bce1fd83f908a2 0x4d237ac4c30965 0x16e234fc2eb0d3e))) (q (q (w 0x16f237bc5f10be6 0x1bee2c386f98b7e 0x17742d046fd888e 0x168e2df85a28b43) (w 0xb440c446ff8ad6 0x1c0e35984468e03 0x1c162f885f30b05 0x1c1e07480ed0015)) (q (w 0x16dc384c5fb0b51 0x1c3616b812a8e17 0x15da387c5370af5 0x1c4e2a687118be6) (w 0x17ba387c70f0b5d 0x38c00547158e12 0xbfc0ea82de8e2f 0x1094185471985f6))))) (q (q (q (q (w 0x76417e471b8852 0xf1a38ec2d50a42 0x14d42b4471f871a 0x1614390c1e90ad3) (w 0x14ec2b281e88e47 0x41400481028acb 0x41607b800a8207 0x834144472581e6)) (q (w 0x114c35f83f68e4f 0x136c34946bf8836 0x1b042a547298d02 0x128429c85e08a97) (w 0x19b427186528e57 0x18fc27186448e5b 0x1cc629c856c8e5f 0xc2a399c4e30cb9))) (q (q (w 0x17cc2f847358842 0x14de29b85508be3 0xc0a2a8c6cf0cf5 0x136c33446cf8b1a) (w 0x137432646618cc2 0x14cc2ad47378c7e 0x130c28145338302 0xbe40e782988ab7)) (q (w 0x155c0c04739857e 0x1cee161829a8aaf 0x16da39ec03f0541 0xbaa39fc1e90d5a) (w 0x3c400547418df6 0x1364339474381ea 0x137433a47458cea 0x137434546758ca6)))) (q (q (q (w 0x137c33947478cb2 0x87c31246738cda 0x1d2e26184b08e93 0x2a3a6c0430015) (w 0x1c8c175474f843a 0x1d4e07981428ea3 0x16dc3aac5fb0b39 0x16aa3acc3610eaf)) (q (w 0x130c27f475b8be6 0x1d7e2d0854e8ebb 0xaa431e476186c2 0x1aa409a47638556) (w 0x1d9e2d083608ecb 0x1da60f486cd0269 0x1dae15e82150531 0x1a0a3b6c5350bb5))) (q (q (w 0x1dbe31b868d081a 0xa2a2fdc5fb0b95 0x1dce1588771837a 0x1dd60c1818704fd) (w 0xbb23bbc1f105d9 0x29c11347798e46 0x2123bdc299053a 0x172a3bec03b007e)) (q (w 0x1a8c2e5477f8d82 0xff41a483408b97 0x87414d46a387f2 0x144c38282e88f03) (w 0x1e162fd85ee8f07 0xb7a3c3c3870615 0x2e40054789847a 0x4123c6c0bf0f17)))))) (q (q (q (q (q (w 0xa6a082c0a1017e 0x6223c7c235047a 0x7440e14791839e 0x14923c9c29b0542) (w 0x60400185550bd6 0x1e5e0de81ea8f2b 0x1e660f386b705d5 0x149629385250005)) (q (w 0x149e05e80b70015 0x159a2ecc5f10bb1 0x15de2bb879b8be6 0xa2a134c2690c4d) (w 0x6f4334479d8dda 0x1e8611b82268f3f 0x1b1a3d1c0470015 0x14e42be47a58546))) (q (q (w 0x15f62ba85ee8a73 0x16723d3c4130a1d 0x14d42c2459d8d82 0x107c39a45358bb6) (w 0x1b061d484d28bb7 0x1cd616382cb0311 0x173a3d4c0fb07f1 0x15e62bc87ab8bba)) (q (w 0x90c28d47ad8912 0x90c26947af8a42 0x121a3d8c5210a36 0x15e414547b3837a) (w 0x17cc2e64579890e 0x1ede11b82248f6b 0x14823dcc3a5072d 0x1b240f347bb8916)))) (q (q (q (w 0x17363cd85cc8d93 0x169a3cdc3ad0a41 0x2322c6c58d0bd6 0x5ac30b43338666) (w 0x1ef624685148b4f 0xff23dfc4d70961 0x123424f47c1871a 0x1f1620c830a8f87)) (q (w 0xf323e3c2b10c61 0xc2a3e4c0250052 0xea418547cb874e 0xf5c1ed830a8f9b) (w 0x1f460ea82da8f9f 0xc2a3e9c16508a5 0x83413147d587c6 0xa060c182808faf))) (q (q (w 0xc2a3ecc1bd0cbd 0x8fc26a47db8746 0x1f1211fc4ff0a0e 0x60c10447dd882e) (w 0x12e427f42098416 0x11cc283420b88e6 0x8d413e47df84ca 0x1f8e0d885068fc3)) (q (w 0x1f9628f81dd092d 0x1cac2b647e78a36 0x14ec2f785148adb 0x80c01680868a77) (w 0xbea395c0710116 0x1fa63748225046e 0x14643f5c24309ad 0xf241d184508fdb))))) (q (q (q (q (w 0xbec0d6827e8fdf 0x1c40a247f185fa 0x1fd6169812a8fe7 0x11423fbc21f04c5) (w 0xc2a3fcc455069e 0x87c15047fb86f2 0x1ffe15f829c8ffb 0x2006229832b08a1)) (q (w 0x512401c3a90a35 0xc5a402c07102d2 0x1d042224317864a 0x10dc1848438900f) (w 0x10e61ba8448886f 0x6222efc5bf0bbd 0xe341e448098356 0x20361d684ae9017))) (q (q (w 0x203e27f81b50a05 0x204605d80c30015 0x204e1fe834907f1 0x2056053829101fd) (w 0x153240bc21f096d 0xddc22945f38be6 0xf741e4481982e6 0x20760ee851a9037)) (q (w 0xfe41fb80450681 0x20860ee8188903f 0x134a411c2b905d1 0xdf2412c23b0956) (w 0xc1c227845102de 0x3e414d48278612 0xfb429d85a89053 0xd7c3ab84408a77)))) (q (q (q (w 0x123424145a986de 0x74194802c9057 0xca62f985aa803b 0x16ae06c83f10d4e) (w 0xfc22f9c3e10fa9 0x16b23eac33b019a 0xfb42e7c5cf0bba 0xa62416c33b0912)) (q (w 0x1122417c23b0486 0x20c609986b38d66 0x1852419c0cb0261 0xb241ac5fd029a) (w 0x66046808b0032 0x16f241bc40507e1 0x7ec24e45bd8bbe 0x20e610f84b08bbf))) (q (q (w 0x51223ac4750bbd 0x1d5c1ae45df81ce 0x9ec0c4483b8892 0x1ace3598130907b) (w 0xbea1b5c36b0891 0x1654181483f85ae 0xf1c01383c88b2b 0x210e15882889083)) (q (w 0x113a422c36f093d 0x1c2c223484787ba 0xd541a8844e9093 0x622426c30b1097) (w 0x9cc12d484f84ee 0x214e052825c90a3 0x215626382170961 0x143a2c8c5910605))))))) (q (q (q (q (q (q (w 0x146a42bc49b0bb2 0x36414648598986 0x131c10b84b290b7 0x217e06c83f090bb) (w 0xc0a430c3e90791 0x8ec26b45938b26 0x1fe226bc4af096e 0x154c09a486382d6)) (q (w 0x111a2a9c58b015e 0x18c432c35f0eae 0x16362c6830290cf 0x16ba434c7590891) (w 0x3f41fe45af8b7e 0x146e212851a8b7f 0x51a435c0a30015 0x4ca436c143007a))) (q (q (w 0xc341b0486f80c6 0x18c3b0813290e3 0x21d613a850290e7 0x1fb243bc2e30d2d) (w 0x109c41347ed875a 0x14be2978002904f 0xa298c5310005 0x14ac00145298a52)) (q (w 0xe29680028a57 0x602296c5550301 0x15cc11941818ab2 0xc0e2c783028467) (w 0x13922aac5e509c9 0x177429f44e58bd2 0x150e2c585428a7f 0x170a2acc5eb0ab9)))) (q (q (q (w 0x17b4294455d8bda 0x155e2f685568a53 0x14aa181c5ed0605 0x179c2c8452b8bce) (w 0xe2ea80028ae7 0x14ba2c5c5b50b31 0x16d42c9452f8b6a 0x158e2bf85628b1f)) (q (w 0x2092298c57f0a61 0xd4424b457f874a 0x164e11c80ac8b23 0x167a2ccc4c70311) (w 0x33c421459f8eb6 0x170e12a86e88b6b 0xba22eac1d50311 0x10c0e145dd8552))) (q (q (w 0x2405487928bcb 0xa1614284868bcf 0xfea2f4c535093d 0xe8c40645eb867a) (w 0x12c41d284b68bdb 0x20963af8132901b 0x1f9428d484386c6 0x1f9615b85328a37)) (q (w 0x33c28a871507e1 0x2a43cc2b1081a 0xdc091487b832e 0xbf243ec0e3028a) (w 0x14d4175487f85a6 0x10343ea48818556 0x221605283949107 0x12da443c0ab0729))))) (q (q (q (q (w 0x904056488988b2 0x50c09181270136 0x116c29885c48137 0xddc0b784528483) (w 0xfc0e1488b8856 0x17a62f482ea911b 0x12ca447c5d90a21 0x20941af48918706)) (q (w 0x224e0318373104b 0x222610683831111 0x225611080b704b9 0x1ae244bc0bd0015) (w 0xb0c29046b9841a 0x226e18a800a9133 0x211c1c6834707ed 0xe441e6489d8832))) (q (q (w 0x228618a83cc913f 0x228e0f682a305f9 0x14ea452c7050a25 0x20f2453c48d0676) (w 0x12941f7483d84f2 0x622252c5130b6a 0x2bc1e545b58402 0x1cc038800a9153)) (q (w 0x22b62c785c69157 0x622457c073028d 0x75410348b1859e 0x1442459c2ff05f6) (w 0x123424d48b58be2 0x22e611e8188916f 0xfea45dc4cd0fcd 0x129245ec3390192)))) (q (q (q (w 0x1282252c40d019e 0xfba45fc2ed0a6a 0x81a460c0cd081a 0x27405648c384e6) (w 0xf3204ec12b024e 0x16341c248c58046 0x163619d83ec870b 0x1102463c013061d)) (q (w 0x10c418548c98df2 0xe9c40148cb885e 0x123428748038f62 0xc341c183c6919b) (w 0xe62467c69907da 0x23461e583c7014a 0x231e1af88c706b9 0x234e2648389095d))) (q (q (w 0x2a46ac1a90311 0x16cc20a48d7814a 0x30c45044158ae6 0x16ce19283e88ae7) (w 0x2ec25983cd0752 0x236629985c89143 0xf1a46dc0730015 0x1bdc22248dd8622)) (q (w 0x1bec22248df8a26 0x65c13148e185d2 0xa8416581c291c7 0x239e161829c91cb) (w 0xa72474c3150795 0x4c23d0c2a10f42 0x29c12e47038e06 0x179e05585e691d7)))))) (q (q (q (q (q (w 0x23b6183832311a1 0x23be183831111a1 0x2a41a0c34107f5 0x23c640f83970012) (w 0x96a404c23d1011 0x1d7c1af48f3843e 0x23de29985e291eb 0xf2a47cc0bf11d1)) (q (w 0x22b423b43138626 0x23ee13a82f8915b 0xac422386f70a29 0x8d411446f78826) (w 0x65c47ec26304c2 0xf7c1e548ff817a 0x17443849018622 0xc2a438c1490796))) (q (q (w 0x23a2481c3df07b2 0xeb411f49058186 0xe9c1a7869a920f 0x242615582e88d37) (w 0xbaa075c0eb07f1 0x95c0cc490b8556 0xf2c23880250356 0x95e29785608357)) (q (w 0xc44486c1ab0a0d 0xc1c196823e921f 0x1e063c0800a9223 0x126a489c21d04c5) (w 0x16ec3b6850f0416 0x1352105c5b90be2 0x9dc28349158486 0x2d248cc47b122f)))) (q (q (q (w 0x1ac001c0030a8a 0x151644084a0816b 0x64c440c2150311 0x247638583f09237) (w 0x233e3aa8709119d 0xc06260830108ed 0x247e1aa834b07ed 0x4aa490c42110b1)) (q (w 0x247c481492383ae 0x2b40944925871a 0x24a610f829a924f 0x12ca495c36f116d) (w 0x2482496c4c70432 0x12c2490c903124a 0xbe2443c4af110e 0xac42524925857e))) (q (q (w 0x22ee45d830a894b 0x1412497c0a30535 0x16f424f493184ca 0x1c0616a87009267) (w 0x14ca49ac3070869 0xc020fbc1f703f6 0xc0629985c90bc6 0xbea2f1c16d05f5)) (q (w 0xd243e5493784ea 0x130647b84c09273 0x23de1c880bb0791 0xbf249dc3910791) (w 0x88c150493d82c6 0x25062de8448927f 0xe4c07549438936 0x25161d0839881d7))))) (q (q (q (q (w 0x251e23d82770a01 0x12824a4c309092d 0xdd421c894b8b7a 0x253e05b8142929b) (w 0x140a387c70f0515 0xf8c38d4951899e 0x147a4a9c45508a6 0x9ec28349558996)) (q (w 0x25660ec851c92af 0x140c17d83ad1229 0x257601b805892b7 0x13524afc2bd0311) (w 0x258e28089618752 0x24ce1ba89330871 0xfba4b2c2030b69 0x11cc2504967819e))) (q (q (w 0x235e01288d692d3 0x242a3acc7590881 0x19724b5c4050dfa 0xac428a496d8572) (w 0x25c629a87c292df 0x144a4b9c6b703cd 0x8be15982e9045e 0x25d606980d70a5d)) (q (w 0x25de21584270615 0x25b43164979889e 0xa724b6c42b0852 0xb3414e497b81de) (w 0x25fe169818892fb 0x24742204981859e 0xe841ca491d81b2 0x1f161d387c49307)))) (q (q (q (w 0x221210dc21b0969 0x1c2c1f643a18742 0x1d5c1af4885888a 0x21fe100887e8eaf) (w 0xbea4c2c2230535 0xcd400c4987859e 0x12c24c4c08d036e 0x143a4c5c219098e)) (q (w 0x29c14c44f589ea 0x7d40f3498d853a 0x26460678772931f 0x1ef24c9c0cd0265) (w 0x15f615887730afa 0x18aa4cac5db07f1 0x241c27f49978572 0xf1c46b83ca920f))) (q (q (w 0x26662b681e891af 0x1b263e181bd0d91 0x266e18583a707f1 0xf2a4cec79d05d5) (w 0x8ec112499f928a 0x6224d0c4b7095e 0x2e43a949a383a6 0x26961c684b68ea7)) (q (w 0xe34257823b096d 0x7160e28794934f 0xe344d38225096d 0x266e409899a8f2b) (w 0x25c60ff89711215 0xbaa4d3c5770515 0xa1a4d4c2a902b2 0x173424349ab8aee)))))))) (q (q (q (q (q (q (q (w 0x26b605c81428b9b 0xc2a4d7c0f70289 0x16f422549b18622 0xd5421a444b8f86) (w 0xa444d9c51f0a3a 0x7d430249b58962 0x12e4447849c936f 0x223e283850308e6)) (q (w 0xf2a4dcc6b703c5 0x9f24ddc331064e 0x140c407823d05e2 0x245628c8914937b) (w 0xf341e483111335 0x270618883ca937f 0x270e073842307f5 0xfea472c8e50535))) (q (q (w 0x27162df83970746 0x125a4e3c5270291 0x272617c851d03b2 0x98412d80bd10d5) (w 0x83c15682869397 0x27360d888b2841f 0x6224e7c4910a41 0x130c41c49d183c2)) (q (w 0x194037860093a7 0x275e1b984a093ab 0x250a4ecc3dd0c45 0x1d5c224494386de) (w 0x138c30f49db86de 0x18da4efc61913bb 0x55430349e18572 0x18a24f1c6710c86)))) (q (q (q (w 0x279e31089e5880a 0xd7a4f4c3750bf9 0x1bc32149eb86de 0x27be07c82a093db) (w 0xe622cfc59f06bd 0xd7a4f8c3f50746 0xcec3e1859d8b3a 0x1b824fac37313e7)) (q (w 0xa624fbc4b1101a 0xb2c3bd49f9847a 0x27ee1d183948ef7 0x125a3cdc79b09a5) (w 0x29c13149fd83a6 0x8d611a89f893ff 0x18f2268c79b09a1 0x19923cdc405080e))) (q (q (w 0xe3408349f98e86 0x280e13781889403 0x116a502c75506bd 0xd72299c5330b8a) (w 0xcec1af435d8676 0x281e07089ac8b8b 0x10ac22983530255 0x26b607889ac9413)) (q (w 0xa63e48029133d 0x1f3a3c5c78b0291 0x267c2b947c98696 0x3d407c800b0046) (w 0x282e13c8188933f 0x21ac506c0750291 0xc241cc886090d7 0x9cc5014861860a))))) (q (q (q (q (w 0x18d420986869407 0xfc14e479b8f36 0x10ea507c0f5028a 0xa6a508c4510ff2) (w 0x1472358c1450d62 0x6b43c84a138986 0x1ac650786b0942b 0x224250bc355092d)) (q (w 0xc1c21d48918972 0x1e6c3b74a19860a 0x286650c88008edf 0x147a50dc27b05fd) (w 0x31250bc51d142e 0x1fea50ec3c91082 0xc141c04a1f86ee 0x10c14d437f86fe))) (q (q (w 0x28861b784468703 0xbe24bdc2cd12f5 0x11407f4a238586 0x289e19d8646944b) (w 0x11fa514c33b07e1 0x6d627e81b50662 0x15c40c8817f0425 0x4404b852f0ac2)) (q (w 0x78c0f382870516 0xb9c2c086ad0aea 0xbc145417f837a 0x1604356857503ce) (w 0x5fe0de82e702fe 0x191a109c1bd0909 0x11e4185447f880a 0x14be13a892489fb)))) (q (q (q (w 0x188a2b0c2750a0d 0xbfa1e9c62707a6 0x27fc4a7457184e6 0x2ac11449ff816e) (w 0xdf2515c23b0956 0x113c516c3070612 0x187a517c907047e 0xb540c44a3187a6)) (q (w 0x96c05182289467 0x125c2914a3584c2 0x1b72291c309084a 0xc9c2834a378e86) (w 0x141c5184a39878e 0xfe43b74a3b879e 0x6844564a3d87fe 0x18040af8648947f))) (q (q (w 0x107437946d98db2 0x29063e784548de7 0x1122521ca1f040d 0xf6c3e24a4586de) (w 0x16460ec85908f8b 0x24521d0c3c10741 0x2a44f84915875a 0x1b6636c89e293e3)) (q (w 0x28e2476c32b11d9 0x1c47f49e387be 0x1cae002872a91ff 0x1de03b800500f1) (w 0x1efa03cc1670e55 0x7c462472b901a 0x1400380fe8f7f 0x231615c878281ff)))))) (q (q (q (q (q (w 0xbe251cc6f90889 0x184a523c26f05a2 0x9bc17c4a4986e2 0x29361698a029497) (w 0x982527c23704b9 0x9c44274a51803e 0x294e2f887bc909f 0x3844a74a558b72)) (q (w 0x1216246848494af 0x296632481730c01 0x253a52dc36f06e6 0x51252ec0b711d6) (w 0x58c41f4a5f81c6 0x236646c8476907f 0x261a530c46b0961 0x90c280498782c6))) (q (q (w 0x29961b9860c94c7 0xfca475c0b711d5 0xcec2444a678676 0x29ae1d283c894d3) (w 0x4bc47ac33b11e9 0xcd619a802c825f 0xa6a536c0e90015 0xaf40c3876b0bca)) (q (w 0x29be10f89f68ed7 0x23ca2e7c5cf0911 0x10ac3e74a718326 0x124c02d81e094e7) (w 0x2062a0808080b7 0x12ba2a0c3a509a9 0x29545104a75871a 0x29e607783fa94ef)))) (q (q (q (w 0x17663de85d90f85 0xa8414e82c91101 0x804101888094f7 0x29fe10f829894fb) (w 0xa5e16080e9052d 0x87c479802504b9 0x2a0e39c81889503 0x1472542c3dd018d)) (q (w 0x27c428f44d189a2 0xc943e54a878afe 0x7823e5c3c9079a 0x25242694a898072) (w 0x29424a4ca1709a2 0xcac2834a518042 0x85426a4a8b865a 0x29440054a8d843e))) (q (q (w 0x25240ec84d0951f 0x2a4e0fa86009523 0x98254ac0bb04b9 0x144a48dc25d1236) (w 0x1582448c3ef1122 0x30c130496392c6 0x14044b08506952f 0x9ec54cc47b12c3)) (q (w 0x282c13d85009537 0xb1c14d4a0b8a02 0x2a7e13e8502953b 0x4d2550c72305cd) (w 0x179c25943bf877e 0x207640e851e9547 0x19419d87570885 0x1d5e06586348887))))) (q (q (q (q (w 0x1b52552c1330da2 0xa1a2e6c1bd0b9a 0x130c2804aa7837a 0x15e60de85789553) (w 0x198c30284070885 0x1a0a221c62f0cca 0x3643ab4aab8676 0x16ae19d85aa8eaf)) (q (w 0x1472556c2c30531 0x1f6c4204aaf8586 0x2ac6059861e8fb7 0x17f2559c1bd0ca1) (w 0x138430c4ab582b6 0x189255cc625156f 0x2af63138abb89b2 0x2aec34784e10cb5))) (q (q (w 0x2b0626c868a957f 0x2b0e06780d90c55 0x1862562c0cd0c5d 0x1b343684ab19562) (w 0x13643444ac783ce 0x2b2616882fa8d13 0x1bfe0f386ff06bd 0x2b1a565c4d90cd1)) (q (w 0x28e42b54acd80c2 0x2b460678614959f 0x56c21f83710885 0x26fa0adc62f0c0a) (w 0xcc438f4443871a 0xcac38f4ad3864e 0x118438f4ad58646 0x2b4c18589390bda)))) (q (q (q (w 0xe341fc88130f82 0x288403786b495a7 0x2b66037836295af 0x1b8256dc16705f9) (w 0x7c0a14add8752 0x2b860f982ea95bf 0x96a571c1a108ed 0x11ec4ab4ae584ea)) (q (w 0x1da6037876892af 0x274601f803713a1 0x84a573c1ad0409 0x6bc1024213891a) (w 0x29fa574c08b010e 0x12ca575c2bf0382 0x28c1e44aed843e 0x2bc610082fc95df))) (q (q (w 0xfc2140c1870501 0x764045470f8e1e 0x6f456641df83be 0x1f9615987e4959b) (w 0xdaa358c6b10285 0x26ac0f1436b87aa 0x12ec25f85329357 0x12fe0d388d88977)) (q (w 0x78c0f380110321 0x13d627a84408023 0x16143b6836f0f85 0x1564008453385d6) (w 0x220412d45598a5a 0x2bd6276851095e7 0xc3a57bc405088d 0x22257cc5310b36))))))) (q (q (q (q (q (q (w 0x38c3f9401d803a 0x2bf6275851295f7 0x1e0c2fb84f31471 0x13ac47047838a26) (w 0x1222276c78309da 0x15d42fd828b117a 0x35606a85248f07 0xe52470c1ff13ad)) (q (w 0x224251cc4b7101a 0x2bda448c5f10eb6 0x287c22a4af786ea 0x364202870295ff) (w 0x2c0e19487d49603 0x4aa582c40712cd 0x130c28f412b8756 0xba41238288960f))) (q (q (w 0x78c12682869613 0x2c2e19d8578850f 0xa1e3568575050d 0x1b7c12382491355) (w 0xa1e15582870b02 0x14b4068c0d101a9 0x1b7e20c85f281ab 0x6244d5c27905f5)) (q (w 0x6c0424b0d9302 0x2c460fa87c2961f 0x114c22a842b0be5 0x2c560f681e89627) (w 0x11da58bc0ab0449 0x72c24f849d063a 0x1c6c22841cb838e 0x2c6622e847088ef)))) (q (q (q (w 0x224258dc6cd03cd 0x364393840501b2 0xaac0f985328e4f 0x51403885268a67) (w 0x136433e4b1d8286 0x2c1c19888ca8cfb 0xd7a58fc55b1552 0x13c424e4b2180ca)) (q (w 0x8dc11e825a9647 0x2c9e274849c964b 0x1eca594c06f0da1 0xddc2f947b38676) (w 0x2cb61bc871a9657 0x1b52563c06f158d 0x2bc24d3c1bd134e 0x1a3a597c1890e02))) (q (q (w 0x1122598c4db09be 0x74417046b58d6a 0x7aa599c29b0542 0xd82366c1350d9a) (w 0xeb45464b35877e 0xe9c19883e4966f 0x1862198c5030a02 0x9a430e4b3984d2)) (q (w 0x2ac6558861684d3 0x221a59dc06f0269 0xad40c04b3d8986 0x1b2c175826d04d6) (w 0x1943cc426b83e6 0x7cc422426d83e2 0x21160328606856b 0x2cfe15a85bd1441))))) (q (q (q (q (w 0x28825a0c1f313d9 0x20da4a5c36f1296 0x11fc32748378676 0x288437d86ca88ff) (w 0x2d1658189929687 0x264a5a3c3ff088d 0x64c51a4b498d8a 0x62c13282609697)) (q (w 0x18ea5a6c1e905da 0x4025a7c62d09ba 0x2a725a8c005000e 0x18e254ec1891102) (w 0xae43494b538826 0x92c3b44b558c76 0x9442b247698492 0x160458445658b02))) (q (q (w 0x2c262a6869d0e22 0x264295854701bd 0x37e078887a8133 0x14ae598867d0cfd) (w 0xa6a2a3c4731255 0x175c4b4467d8432 0x1cce39986808cff 0x48a4b4c4230a41)) (q (w 0x1d9a598c2dd03b6 0x131c2804767861a 0x2d66254850096af 0x216a5adc1510c61) (w 0x173c42f485b837a 0x1c5428745cf837a 0x2d7e21a852096bb 0x4ca5b0c2c31291)))) (q (q (q (w 0x2d242d84b638196 0xcec06688929693 0x1a1426e865696cb 0x2da623d870096cf) (w 0x2dae0c382d1142d 0x1a4c31d89910d09 0x1b243094b6d8cd2 0x13743494b6f8c0a)) (q (w 0x151c3274b718cba 0x299403286c896e7 0x2d244414b758c1a 0x6140c382069693) (w 0x194426e866896ef 0x6e60c581b896f3 0x17fa5bdc4131441 0x2df60fa86050196))) (q (q (w 0x18725bfc2bf15e1 0x55c30b4b8182ae 0x186c59486169707 0x137c3124b858c42) (w 0x187a5c4c61f170f 0x16d42fe46c38d86 0x54430a4b8b82aa 0x20c25c6c61702a3)) (q (w 0x186c037836f0196 0x3643344b8f8c2a 0x27a42234b918d0a 0x2546138895093d3) (w 0x18445c9c4db0c11 0x2e5e26d861e972b 0x2e6633c84db0d09 0x17f256dc20115b5)))))) (q (q (q (q (q (w 0x2ad430a4b9b80ca 0x2b6e16a8ada956b 0x104c31d4b9d8312 0x27964f289e8973f) (w 0x192a5cfcb9f0d25 0x4ca5d0c64d09b2 0x2dec30a4ba380de 0x1854065861a96f7)) (q (w 0x286a5d1c6171746 0xbfa5d2c20302da 0x23cc4b14ba782da 0x9cc0c281a90362) (w 0x18f403789929753 0x17f40aa86169757 0x18ec26d8632975b 0x2e644c88632975f))) (q (q (w 0x2db426d86610e52 0x2db6032860a9323 0x182c5b681f503d1 0x2ece1b784409763) (w 0x1dbc4c8857b0df2 0xebc0564991887e 0x2b5a090c121024e 0x21540c443af815e)) (q (w 0x5b410082f6976b 0x1ad61b786b4976f 0xb5c2f14bb993aa 0x2d2e0c28b4a8bc7) (w 0x23cc39c846b1769 0x2c1a39cc275043e 0x2ed626183310e02 0x8040ec896902ed)))) (q (q (q (w 0x12da4b4c2fb05f2 0x2ef65728bbb88d6 0x1c7a5acc45f16b1 0xf325dfc56108ca) (w 0x2f0e1308bc188de 0x13e412c83c308e1 0x2ef45ac8a75177e 0x2eec12d4a75871a)) (q (w 0x1b841d4871e96b3 0xe344fb84b308d2 0xc241d6881e9777 0x7d43644bbd8dc2) (w 0x2f160308375177f 0xbec17c820302ed 0x2f1e0c1818505be 0x2b941d084670ac1))) (q (q (w 0x9825e4c27504ba 0x21d428083c108ce 0x2f2613a8bc91456 0x2f2e2b08465078d) (w 0x2eda4f2c9e50c41 0x11b41e64bb785a6 0x2f3e1d484b4979b 0x2e9e1018ba7178d)) (q (w 0x2f1e33580d90d0d 0x2edc0b688b105f5 0x112e0fa844a9163 0x214243fc16d10fd) (w 0x28c45224bb78326 0x2c34e80c30b6e 0xa6c06480a10262 0x1ce40c482bf15d6))))) (q (q (q (q (w 0x87c3b5843f015e 0x9d42358a6e8e73 0x29be10f825d0fee 0x32c2be47398e72) (w 0x2d4c3484bd18826 0x2f4e26c861096a7 0x1bc4ed4bd58c1e 0x98c05589be93b7)) (q (w 0x23f413180a711fa 0x2f660de866a97af 0x1ad2348c4d90d21 0x8543b546b580de) (w 0x220453e852e8ed7 0x1dac233896297b7 0x29f44924bdd84ea 0x2f865418bdf9102))) (q (q (w 0xb043988b1505f1 0x22cc22481770b82 0x2f7c21f89d506de 0x2c5612e82610316) (w 0xc5447481b508e1 0x87412981c10016 0x2b92129c29b053a 0x2bc35a4bdb97b6)) (q (w 0x9cc0c1891b17bf 0x16dc1b88a0497c7 0x18243b689d697cb 0x14bc5e5854f03da) (w 0x275444083a5026a 0x1dac5ed8ae509aa 0x11cc13a850317ba 0x135605783cf0ac2)))) (q (q (q (w 0x9d426a8bdd04c1 0x4541fa8b5089ab 0x12bc53a83a087eb 0x119c22f8bb504c2) (w 0x130c554855b08f6 0x1c044b4818894eb 0x9840c9825d042e 0x19e419d89da976b)) (q (w 0xc1451989c897cf 0x2f0c4698a2b07d2 0x11ac5da8be70796 0x98410b819308de) (w 0x10fc53a8bdf04ba 0x11a446983e89393 0xc961e483cd064a 0x285a469c2d512d1))) (q (q (w 0x16cc1e6495992b2 0x23d45c245b38792 0x207a47ac06f0c42 0x14842698491074a) (w 0xc444544b858a3e 0x1b0453584d2976b 0x29ae482800a89a7 0x226417e83f50015)) (q (w 0x2bc469891a87eb 0x234e21f86b517ce 0x2bc5dc820317c1 0x8741cc4bb98ed6) (w 0x246c12e8bc312d2 0x256426688d31772 0xb0c21f827511f6 0x134c3e5851e91a7))))))))) (q (q (q (q (q (q (q (q (w 0x954543852b1237 0x12440e9829911ce 0x2a444a484d11446 0x234e3b582c311a6) (w 0x76453d81151131 0x2f6c4408177039e 0x255c2b0846715ca 0x25a616188fb126e)) (q (w 0x239c12a8a870791 0x28c451181d30532 0x25a4548894909a2 0x10fc3b588d3079e) (w 0x6a444048d38586 0x25a6511825d04c2 0xfd25dcc27514e9 0xa6c0e781d30152))) (q (q (w 0x87c5758a7f102e 0xf0c18b43f58586 0x12a42388027804e 0x11ec1308ae50a02) (w 0x1cfa18bc19312ae 0x1cfe030843903ea 0x189a5edc1d9040d 0x22c430a4bdf89b2)) (q (w 0x18a45e28bd10bfa 0x90c47d48b18c36 0x2f142fe4bd196ee 0x22c25e2c61b0c52) (w 0x22c65e2843f174e 0x185a5d3c3750f85 0x21fc5e248b19162 0x9cc13781890c2e)))) (q (q (q (w 0x2bf42224bc59162 0x15ec2ba86f90bde 0x32c15884130ee6 0x189c5e281510c2a) (w 0x9d430b861b0c52 0x15b436a48b19162 0x186c26d89c909de 0xbe40f682fb0296)) (q (w 0x17f41ba861700c2 0xb5c58f86270bc6 0x19fc2b0456d9162 0x1cfc0f483cf0d5a) (w 0xdd40308a350316 0x2ddc2b6862517be 0x178c0a581ed0bfa 0xb5c30b82fb05f2))) (q (q (w 0x108c35d456d9162 0x2b3437f86210672 0x18426d861f037a 0x7d41ba84d90c4a) (w 0x62443f85fd02aa 0x9bc13a82730c4e 0x22c430b861b0ada 0x22c421f8bb88adb)) (q (w 0x153c3b3871e8bc7 0x1bc1b7813311ea 0x187c4e4867f879e 0x1854065815109b6) (w 0x22c430d86170ada 0x2e3a2f1c5e30c4e 0x6242678875079e 0xbec17c81770402))))) (q (q (q (q (w 0x185c0a888b1087e 0x1c042f18b4b0ada 0x2f7c2f188b11696 0x2e3a2f1c5e30c4a) (w 0x54426d861f0cfe 0x185c2b686150196 0x178c13a86270c36 0x178c13a86271576)) (q (w 0x178e0fa894c8adb 0x19fe41986a70c69 0xc5c39fc76b1505 0x13523b3c275043e) (w 0x2ea42fe893309be 0xbec17c816d03da 0x123431282750582 0x1356314856d0ece))) (q (q (w 0x2bc1e78be31629 0x2dec1b78ad70416 0x104c2b6848d04ea 0x189c31484d50c2a) (w 0x64c10f873e8417 0x2bac0c444d591e6 0x189c16089368e7f 0x15b4105814b02a2)) (q (w 0x189453887388417 0x22c6105856d09b2 0x9cc10587391575 0x2c3a39cc56d1162) (w 0x14c0cb87f7003e 0x3a45c581890016 0xa6c3b58bb701da 0x5542fe814b043e)))) (q (q (q (w 0x1ce455d81510582 0x2a0a8c20b0ada 0x1b9c0f3420b8e7e 0x226408a88e68dcf) (w 0x288c1038bdb039e 0x5de16182fb02ee 0xbec0a584df11a5 0x18942b681510586)) (q (w 0x10fc0bb81a911e6 0x5de2b681511446 0x804101876b0311 0x5442b68a2302ee) (w 0x1ce60fa86e682ef 0x29fc14d81bb0192 0x2aec03082c3043e 0x15b413a862702aa))) (q (q (w 0x1fda0aac17702a2 0x226423583ff075e 0xb0c53f83f503a6 0x17f443f8b8d1576) (w 0x9cc0c4862702aa 0x5440bb826f04ea 0x2f220a8c6170ada 0x13645a94155871a)) (q (w 0x1b243144177973e 0xdbc0f6861b075f 0x272c071814500ba 0x58c459819305fe) (w 0x1945df456d82a2 0xdbc20985ff0e7f 0xbe415187bc9163 0xdbc45887c303da)))))) (q (q (q (q (q (w 0x18bc209844a9163 0x112e1b788b10c0a 0x184c5ec8065131d 0x1cc43b685f10896) (w 0x11242e085bb0b72 0x7b4250444b86de 0x17c428982a305f2 0x111c2dd85b90eda)) (q (w 0x9845158139147a 0x28ec239846704b6 0x12e40a8843f0c52 0x22c40aa8bca9163) (w 0xdbc22583cf0a06 0xc5c459856d156a 0xc5e1ba85fe82ab 0x28c406086e504c1))) (q (q (w 0x55422588b1879e 0x15b455a8151087e 0x112e24686f682ab 0x1402469cb110bfd) (w 0x17fa47ac96317a2 0x2954222494d8bc6 0x184a4c7c4130562 0x178c30249c98bc6)) (q (w 0x25364a689c9131e 0x144c2fb86f913d1 0x18a430a84130562 0xf3c28184b90c36) (w 0x2ad447a8473129a 0x234a4a6c1550ada 0xac43de4317862e 0x16e43b685f1062e)))) (q (q (q (w 0x186c0bb84450b76 0x1a443494317956a 0x10fc4a688b1062e 0x5560aa856d02a2) (w 0x50c0a380e3151d 0x18443b68b10862f 0x112439484db0b76 0x225444b83168adb)) (q (w 0x22560b38afb062f 0x225e21f8a311321 0x85c592824314c1 0xbfc100821785be) (w 0x55444a816705f6 0x1c44d7489582a2 0x2c0cb89ca9163 0x124c1a881de91a7))) (q (q (w 0x2f445741df892a 0x295c57d800a929b 0x26460b3898f929a 0x14024d7c15102aa) (w 0xb7c592824308ce 0x59c49b82ff0402 0x55444a89af157a 0x3040a3415582a2)) (q (w 0x295c00542df9156 0x48244ac15102c6 0x38c0a28037149a 0x26be0b18a5704de) (w 0x27260aa82750d85 0x624169892305f9 0xfa405683050866 0x27241e587bf0712))))) (q (q (q (q (w 0x9cc13a826f087e 0x8c0a180e714ae 0x22540b180bd028e 0x22560a88155135e) (w 0x19842b6873f0c11 0x225455a836f0e52 0x55413a843f1462 0x1cfe0a880c10adb)) (q (w 0xf342d9846d179d 0xe4447b82630b67 0x10fc2b6800b0442 0x248e39f815504ea) (w 0x1a1a4d7c7b30c69 0x17ec4d7896f0f66 0x25be2dc85f10b6e 0x27da515c0f70885))) (q (q (w 0x2a2251ec26308d6 0x6244e886dd0086 0x1dbc4f2896f0916 0x10fc2b6861b1456) (w 0x2ad4139826f02a2 0x55417a82f1112a 0x11c239fc9230e7e 0x15cc0da8923895a)) (q (w 0x98c2b68905062a 0x1cfc05e8155032e 0xf403a473f82a2 0x1c500857292df) (w 0x50c0a3803d12de 0x22540a8856d0182 0x3cc4a7456d8e7e 0x1cfe4a688b10016)))) (q (q (q (w 0xcbc016489582ce 0x225a042c0850116 0x5442b68991112a 0x27fa197c15504ea) (w 0x8841c888f70b66 0x10fc19780c105be 0x15b40b3815504ea 0x1294342432f82a2)) (q (w 0x1a4c31d868f094b 0x62c5eb456d8cd2 0x1942e0873103d2 0x5dc5ea89e903ea) (w 0x52c0b1852b0182 0x5440aa8275065e 0x199c158863882ef 0x13a434884d90a26))) (q (q (w 0x14e438485f10ada 0x17042db85b90bc6 0x10fc3b7844517aa 0x1c242db89e489d3) (w 0x18841e4838312ce 0x13a41e786150c36 0x14ac06081770ede 0x52c0a88163087e)) (q (w 0x5de0aa8275065e 0x3040a1896f028d 0xdc4bf812089d3 0x295c00580e3028a) (w 0x23fc274852a8adb 0xcbc0aa827502a2 0x25342b6417782ee 0x9d4295432f82ce))))))) (q (q (q (q (q (q (w 0xf3c1b787588adb 0x2a41e683c9061a 0x51c3a9805d0ede 0x272406082df0286) (w 0x9cc0bb8167065e 0x54421f815504de 0x5de032861082ab 0x2bea0dbc1b70669)) (q (w 0x61454d432f82c2 0x16ce5c58b80866b 0x293a28dc4250a35 0x88c55145e3847a) (w 0x5360a68b648d1f 0x72a3accb7d1525 0x9d44b1417d82fa 0x22560b185de8397))) (q (q (w 0x244228dc4c90a35 0x267c0a3432b8656 0x29ba44bc9ad0286 0x1354178829b0272) (w 0x73c3ff4911843e 0x2f745794963924a 0x5544888963066a 0x2444295497f82a2)) (q (w 0x25fe0a8897f02aa 0xe5c1d183090681 0x3d446943418d46 0x5544bf839781e2) (w 0x257c47d497f82a2 0x24442b6897e92bf 0xbfa488c15502a2 0x244429588f5139a)))) (q (q (q (w 0x25343a18b1c91eb 0xaf45d4818892ff 0x5444bf88f49323 0x55426a891102aa) (w 0xbf247ac56d09ab 0x280c15f8a7f039e 0x55448884d511ea 0x1ffc0c9818889ab)) (q (w 0x2c01f821504c2 0x30412e821d14a2 0xa451b48f58dba 0xa6060813b01f2) (w 0x98412e821d11ea 0x94c44648f58182 0x244636e80c1053a 0x16c0c4497f88ba))) (q (q (w 0xa44308263052a 0x25fc07c80f501e2 0x59c0b180c1087e 0x9d417a826f04e6) (w 0x5540a888f505e2 0x3040aa889709aa 0xa6a02dc15109aa 0x280c15f8aeb01be)) (q (w 0x16c10f87f704ba 0x5440aa84d50182 0x13440ec8b6080b7 0x288c0aac2c30ed6) (w 0xff45af42f580b6 0xc144e5804713fa 0x141c3dc84cd07ca 0x8740d481b10a02))))) (q (q (q (q (w 0x239c14d89630312 0xe5c51181630586 0x10fc51182f516ee 0x15b40a8816700b6) (w 0xbf449b815485eb 0x55602d82c305ea 0x181217acb771521 0xcbc00543979266)) (q (w 0x135613a8b4a87cb 0x1941af848103c9 0x17042db87310eaa 0x18141cb843906ea) (w 0x1cc40de81e283cb 0x7941b784490b82 0x7b451a818b02ce 0x13540c482d505f2))) (q (q (w 0x14ac13a815102aa 0x137c30441e580b6 0x175c25083750c1e 0x11cc0de81e30d5a) (w 0x7b40f2861b1476 0x62c0c482d505f2 0x59c13a843f146a 0x16c0aa852b09aa)) (q (w 0x2ddc52541e582a2 0x59c0f2839785a2 0x28d20f2c05b02a2 0xbfc16882d511aa) (w 0x79226ac275126e 0x55429584d50296 0x11ac51c415580b6 0x4e407c80f104c6)))) (q (q (q (w 0x796161821f0536 0x13560bb80651725 0x2e542b6c1f50da9 0x1704398866109aa) (w 0x1ee61b7844909ab 0x5540f281670296 0x10fc0a88a3100b6 0x16c0aa843f1772)) (q (w 0x21860e781c283cb 0xb0c53f82fd141e 0x5540f287b9112f 0x15c23dcc15100b6) (w 0x9bc56442038406 0x20fe41f8ab48ae3 0xffc1b784d50881 0xb5c17e82070e3a))) (q (q (w 0x1ee441f8273156a 0x79444b843f1462 0x13560a8805b02aa 0x1c7656d82030311) (w 0x7942b8815109aa 0x10fc0aa8bb900b6 0x27c43e5415580b6 0x147c17c83551222)) (q (w 0x134c17a84d108ba 0x79616183970182 0x29fc14d804301bd 0xb0c0f2821f0fee) (w 0x21aa06fc1670182 0x8a40f2c009014e 0x1cc403281e885eb 0x2f540fa84390b82)))))) (q (q (q (q (q (w 0x23fc17a82630316 0x59c1cb814b0182 0x54402d815501be 0x13563858a208873) (w 0x23fc17a86e504c5 0xe5c0608439079e 0x16c0aa80df02ce 0x28cc4d942f582a2)) (q (w 0x97413084ab0326 0xc941c4838d072e 0x26bc21a87ba8873 0x2ec41f48b05060a) (w 0x15fc131818b0dca 0x17ec21c82f11366 0x17042db87310e12 0xe241b7815b0892))) (q (q (w 0x3041928383071a 0x37c0b381630296 0x55417a843f02a2 0x16dc4f4415b80b6) (w 0x188458284070e12 0x186c1e48383071a 0xbd40ad83cf0c2a 0x554060805b01be)) (q (w 0x5440b381630296 0x874014896281bf 0x304130825d12d2 0x8a400381e48053) (w 0x30413a825d0052 0x9d453a8167072e 0x55402d843f01be 0x22ac461402982a2)))) (q (q (q (w 0x26b417d82fd03b2 0x37e2b882c309a2 0x37c47f871d12dd 0x3040a181470ae2) (w 0xf452e8a8e81bf 0x56e0608143028e 0xb5c28e8bdb05f9 0xe3413181070956)) (q (w 0x22ac00587bf0042 0x3040a18147007a 0xc920f2c15b04e6 0x37c44b81e50722) (w 0x15c40c440df8182 0x56c13a80de8453 0x54402d81550052 0x37e3118029887e))) (q (q (w 0x134447381d316c1 0x11ac13141518586 0x106c08080a107ea 0x10c0e181d31132) (w 0xb0c10f8a7f0536 0xfdc1108a248203 0x1dc20aac4b707f2 0xbd6151854d0e22)) (q (w 0x18ba192c0cf0c79 0xa5a1fac663081a 0x4ac2284297843a 0x20d430b412b884e) (w 0x14760ea89908873 0x72e0c281b10395 0x1c7622886c10a3d 0x1b9a3b8c3730d91))))) (q (q (q (q (w 0x33c2be47b98196 0x115419980188f97 0x20d659281888667 0xb0c53f879105f9) (w 0x152c3e1483f8ae2 0x225e13782fa8a97 0x230e0b3816b0d29 0x22a2097c0cd025d)) (q (w 0x30437748a9861a 0x1bbe02e80610c9a 0x1b1446ac0af1675 0x244643f818891eb) (w 0x41a499c0c90885 0x1a22436c14310da 0x152c09a49698052 0x2f5432581f506e6))) (q (q (w 0x6224b7c9d509b2 0xf5c1cc80fd12c6 0x64c3b586e51786 0x87413081970016) (w 0x5cc4b780af04ba 0x1b0c0a5896902d6 0x32443746e58d22 0x1f0c2f082530d8a)) (q (w 0x62432581f506e6 0x25bc05784d917aa 0xa4311816b02e6 0x9cc137845d0296) (w 0x1b0c372862905e2 0x192e0fa877084a7 0x275426c8bd50cce 0x1a240b581730d22)))) (q (q (q (w 0x2d2a129c2530052 0x2ec10546e584e6 0x29bc5db876b0186 0x2dd4332420b843e) (w 0x59c461868d0ee3 0xce435d496f82d6 0x15f42bc83ff0ede 0x192415880cb091a)) (q (w 0x2f0a2bcc6370cca 0x1f0c1c685e111ea 0x18140a683730cc6 0x224247ac62f136e) (w 0x32c3b94891881a 0x1dce552854d0e22 0x1ed43b9848d135d 0xa223b9caa50a9a))) (q (q (w 0x17fa4bfc2b10196 0x1c442b4897f0ada 0x83459d854d0a9e 0xe345e18b59015e) (w 0x275430b88f50ee6 0x1f2e20687ca8adb 0x190447ac62b0c8e 0x1db4593850e9323)) (q (w 0x264c2a6854f0be2 0xfd4331848d00c2 0xfd631789b70c0a 0x52c2bc81730ad9) (w 0x94c105802912de 0x184373456d8d86 0x32c0b9861303ea 0x2f64346899f8c9e)))))))) (q (q (q (q (q (q (q (w 0x25bc2b6866b0c7a 0x94c10580290296 0x230c3b8456d8d86 0x21ba461c16b02ce) (w 0x2eec36282551266 0xdcc3e183f50bc2 0x185c0a58605136e 0x25be23483cc9267)) (q (w 0x2eec5de8255095e 0x27543b989c9871a 0x15e40b986171266 0xa4461856d0296) (w 0x15b636182530416 0x2f64346816b133d 0xa42b6866b0c7a 0x1b0c129820b0296))) (q (q (w 0x15b65bf818884a7 0xddc50f87cf0fdd 0x15e62bc868c8fdf 0xbec17f81d5042d) (w 0x1c50087be842f 0x2b7425a48c3807a 0x23dc11083cd08da 0x230c005839113fe)) (q (w 0x3040a18147007a 0x27543b983f49187 0xbd455243f59322 0x7b44db875905fa) (w 0xfd621c83f485eb 0x193c309814d0d0d 0x4da1fac3f50c7a 0xc3430d87610eae)))) (q (q (q (w 0x287c3e78389078e 0x2bc061808500ba 0xccc1b283770fde 0x16d417e878903b6) (w 0x15e4139826f1322 0x27241fa86290052 0x2aec10582171186 0x25a2042c2530d86)) (q (w 0x15cc00541db82e2 0x3b4344812b0732 0x73c14b812101de 0x9cc137820703ae) (w 0x76c17d802905fa 0x9bc13989110582 0x82c16081db05f6 0x188a0edc0850d86))) (q (q (w 0x85e014808502e2 0x30452b87170285 0x1364333425391fe 0x123419d85cc852f) (w 0xa5e4ea82970c42 0xa5c26c81f50c1d 0x199c5df860e852f 0x1074229836509b2)) (q (w 0x27540148689052e 0x1b0c04282530d22 0x622129c1db042e 0x1b9414bc981112e) (w 0x94c43f81db042e 0x21fc14b4253810a 0x6d44918262852f 0x1efc4748197062a))))) (q (q (q (q (w 0x50c07181470016 0xcce060815b14ae 0xf0c1e2882709ad 0x152c09b43c588e2) (w 0x114c09183650192 0x1f3c056842b00a2 0x11a425683c707ae 0x18a40578771078a)) (q (w 0x30c00589d50c2e 0x21440d882610442 0x22cc16781ed0326 0x4de19982fb05fe) (w 0xf1630289f50cc5 0x28243e789c10615 0x27dc1c88255015a 0x1b221fac6e1095e))) (q (q (w 0x12cc1d0845506ca 0x12b451e457984aa 0xfd42348579079a 0x81c0eb812b0dc2) (w 0xccc4ea826f05de 0xc2a0ebc2731392 0x75c17e42ef91ba 0x27543b883c51302)) (q (w 0xa409b82731392 0x2c2a0ebc6c30666 0x182c151848d01b2 0x7b44db81f505fa) (w 0x4dc30b89c903ae 0x18a436183330052 0xa410182968053 0x2140ed821704a6)))) (q (q (q (w 0x43408585d88053 0x1b142a1886f00fe 0x7d41b987c30bc2 0x18ec32689d50c22) (w 0x52c0b8816b02e6 0xa60148626810b 0x230a086c8ff09d1 0x135a09bc15b0666)) (q (w 0x40c841d78bda 0x6742ab856f0abe 0xa2c0f581c70456 0x15a40de86d510b6) (w 0x3642a6854f0e22 0x954543891a8003 0x249424889a3155a 0x25242688a910306))) (q (q (w 0x546161876b02a2 0x5520cec41b1709 0x1bbc37341558836 0x1e7c31d86110196) (w 0x85e106885a83b7 0x76a0aac38d02a9 0x28a20edc61103ea 0x94e510822b8e16)) (q (w 0x191a14bc0cf080e 0x2ca2199cac30eae 0xf1603780018002 0xbec5488273107d) (w 0x9ce2b882c305fa 0xa408081510d85 0x40606f817102d6 0x53416a819d0cc5)))))) (q (q (q (q (q (w 0x190431786050312 0x18e40fa87b882a3 0x2e840ed84d917aa 0x5440cec9d5037a) (w 0xe5c0b8814b0dca 0x37c0b5802902e6 0xfda0edc1010d86 0xcec323838d0836)) (q (w 0x296c54986ff0672 0xe5e0b5817313aa 0xfd63ab87390c15 0x11a402288110799) (w 0x106c0aa83f907ee 0xf141fa4155871a 0x5c40a581bd072e 0x5ac0b989d50946))) (q (q (w 0x1b0c0ed861b02aa 0x9140b581710202 0x432080c0df0052 0xa43618571173a) (w 0x10b40a8410d8dca 0xb5417e871d0402 0xb5c38e41518312 0xb5457841db885a)) (q (w 0xe5c21c819c872f 0x4340a881db0312 0x1b0c2b880df0dca 0x436014810104e6) (w 0x7941c88bc113fd 0x80c59741518182 0x76e19d86fe833b 0x1804549864706e6)))) (q (q (q (w 0x1d5c37341e593aa 0x27540de81e505ea 0x54430d81550872 0x37c08082730d86) (w 0x1482086c029021a 0xb5c22982fd0b22 0x6740864151885a 0x37c080857102a2)) (q (w 0x87454a41018052 0x23dc11088a0821b 0x2e0c32141518722 0x2d040f541559702) (w 0x5844a7419d83c6 0xa741658a9c84e7 0xbd40e08a9c85eb 0xfc4be817a85eb))) (q (q (w 0xfd60a4814300e2 0x1e62268c0e50d61 0xa8414d81bb0546 0x157e4dc82ea8aaf) (w 0x12822b7c5890d95 0x13c42b745799282 0x7cc22485790b82 0x13bc27988be8af3)) (q (w 0x2d6c321459183e6 0xbb427884a08b6b 0x18e61c484b28c1f 0x18aa333c0bb1225) (w 0x16d62da815d02ae 0x4a211cc2390251 0x7c436a43b18762 0x101415584ec8d13))))) (q (q (q (q (w 0x1a2634485fc89db 0x2712348c06f0da9 0x1e0414e80470012 0x1bbe05588528d93) (w 0x1c2e33b84130c61 0x1c5e05380a9096d 0x1c9a38ec15f0bf9 0xa22393c7110556)) (q (w 0x161c2bd82e90d72 0x1ae60b281468af7 0x26a239cc20d154d 0x18e23acc1bd0f3a) (w 0xe4425b46398992 0x87447247618442 0x2407e89c48ed7 0x1e0619e83f68ee7))) (q (q (w 0x1e261fd838f0d79 0x1b72195c32b06f9 0x3dc2f5479d814e 0xcf407e83fa8bd7) (w 0x1b2c0f987228f73 0x2c408889e8e47 0xe3c3d447ef88ba 0x1e063c0881e8f53)) (q (w 0x1cf241fc1f30939 0x1cf651b821f01ea 0x1c82274c2df09d1 0xdcc4b8472183ea) (w 0x1974301865110a3 0x192e032864a90a7 0x216e34986110cd2 0x17f202cc03900b1)))) (q (q (q (w 0x2fc457489782b2 0xc241c5881e913f 0x230e4d6800a9143 0x185246ec0b91275) (w 0x7fc2ec4897912e 0x246e15c87bc91cb 0x12c2491c9b10e3d 0x1f86281880f0fc2)) (q (w 0x2496317891b0cd5 0x2c1a499c7630c35 0x114249dc4c3137a 0xae4472494182d6) (w 0x25a629a82e6929f 0x25f630189710ca1 0x194a4c8c0f51009 0x15f4316426984d2))) (q (q (w 0x28a4343457d8cba 0xc961928686933f 0x184219fc349067d 0x18524d8c60309ba) (w 0x7c1e549b982b2 0x1f2c33b401f8046 0x18824e0c6310cde 0x3641f747cb8f96)) (q (w 0x180a4e2c6a70652 0x1940bb89c989ba 0xfb42d887310daa 0x111a4e5cb670676) (w 0x57c22349cd8296 0x19ba0afc68d0cee 0x188a4e8c6470eca 0x55c33749e5975a))))))) (q (q (q (q (q (q (w 0x27c60aa862293d3 0x18341558a6511c9 0x1c543de48e58ce2 0x1924155885f0e2b) (w 0x27de33886831556 0x280605785af0af5 0x1ef24f4c9e90c8d 0x1f2c30a48a39146)) (q (w 0x33c158870e8f97 0x1854310833b0e1f 0x19bc15587bc9407 0x17de46485f69413) (w 0x1ef2464ca0906de 0x17de155836f0bee 0x17dc321836f1239 0x1bfa2fbc8c90676))) (q (q (w 0x9e44c3491d80ca 0xcec1428a28930f 0x1f0a142c5fb0e12 0x9b42ff48a39146) (w 0xaac19d81bd0e1e 0x28ce00f800a8e1f 0x28ee18283070865 0x2a9c244888907d9)) (q (w 0x1c242ba833b037a 0x2f9422344898bf6 0x188a444c37100ca 0x57c309471d8e3a) (w 0x184a0afc68d1492 0x28a251eca491642 0x292e4378a498652 0x29362c0869d1651)))) (q (q (q (w 0x1d1c2d58a011451 0x11640eb4a0181b2 0x13744288610949f 0x2146141867510a6) (w 0x4dc0b2870f1381 0x1c3e14183ff10a2 0x33c428c7151451 0xe0c45348538556)) (q (w 0x109c2158a5585de 0x19d41558853169e 0x1c3c0a5813710a7 0x214a387c3ff0506) (w 0x5a409b485387fe 0x1c3e42982830e1e 0x109c21582ab14a9 0xffc38788f50c86))) (q (q (w 0x214e0a985fc8e1f 0x23d62d687ab0f65 0x36452ac48d1452 0x1c3e31083ff0e1e) (w 0x1d54537c30d06b9 0x1ef41c185ef078e 0x1d1c53ac36f114e 0x216c27688e4950f)) (q (w 0xa0c09b814b02c2 0x4de15583ff150e 0xdbc27584ef10ad 0x2882276c64d091a) (w 0x13b439381570b72 0x10dc09b89f70bee 0x24aa09bc61d07fe 0x23242fa876d09de))))) (q (q (q (q (w 0x4dc3418a090d0a 0xbf209bc3ff0e1e 0xa8c3b687c303da 0xd941f6853b0b5a) (w 0x5c417784550706 0x21e45a784270856 0xffc080848d0676 0x13d446c44ed826e)) (q (w 0x126c3e1831f034a 0x16dc2eb85ef0882 0xabc1b7848d050a 0x4045438747055a) (w 0x126e09b83ff09da 0x126c276c10116cd 0xde422a4137826e 0x14ee1c882248937))) (q (q (w 0x109c21584fd09fd 0x1c3e24485ee8bef 0x129c48647278f7a 0x25dc17784790622) (w 0x109c21588578bee 0x23623e5c1370f96 0x11644d0485b863e 0x17ec1e4882b0182)) (q (w 0x1ef445385ef0706 0x239646e82830676 0x110449581a510b5 0xdbc2db85d70f86) (w 0xabc338848d050a 0x23940d2c2ab055a 0x29d44fb428589ce 0xffc3e581a5050a)))) (q (q (q (w 0x170a142c13709ce 0x2d7451442ad8146 0x1dc02445c3891a 0x17b422f84fe80ef) (w 0x129c0d547cb875a 0x6ae23c83111516 0x10ec18582ef0bee 0x5ac43184550f96)) (q (w 0x12c242dc137050a 0x21d427f87e908be 0x1c3e387851291cb 0x38c4fbc8f90015) (w 0x12e438782a30242 0x1f2c219835711ca 0x58c46e828307fe 0xa1442d8437130e))) (q (q (w 0x123447a470f826e 0xffc5618a548f97 0x6ac22a485b8e1e 0x5c44bb85f705de) (w 0xa1442d84270856 0xd5c4c441ab826e 0x11842574285869e 0x1dfc2a345f789fe)) (q (w 0x151e324848d0f66 0x116429c82170961 0xcec51485cf0b62 0x13fc2a3821781b2) (w 0x185c06c85c28a8f 0x6ac1ff85470972 0x14ea09bc70f026e 0x140c25784b104f2)))))) (q (q (q (q (q (w 0x5c458941ab90ea 0x9ec3f18a1a8a77 0x170e2fb83c68a8f 0x18822e7c3a3075a) (w 0x217a09bc629026e 0x18520abc1571092 0x6f4501470f829e 0x1dfe09b8a7307fe)) (q (w 0x4dc1d38a3b07d1 0x69439347e38efe 0x6944648682834b 0xf3c1ff87e309ce) (w 0xb7a0d2c77f026e 0x24443b847e394ae 0xbf417d81ed04f6 0x261c14187270546))) (q (q (w 0x1d1a13dc16307d2 0x12343d947278202 0x19243e5885e8ee3 0xcec1d383ff04f6) (w 0x9ee51d84370d06 0x11042db85fb0ee1 0x9ec1e783ff06de 0x69409b877f0c42)) (q (w 0x69619d882a826f 0x9ee3418b290c91 0x268209bc1370c51 0x1dfe46e83c90182) (w 0xf2c34b80c11395 0x5a417783110706 0xe0c34b89ca8f97 0xc8c37183c70182)))) (q (q (q (w 0xffc3e58455143e 0x4dc38d84250852 0x16241548ae08dc7 0x27142d8862b0c86) (w 0x2bc3108ac307de 0xbbc18883830796 0x52c24d84388f97 0x10a41ff86e30f96)) (q (w 0x4dc216871b084a 0x19d40ae8b4e8dc7 0xa5c3a347cb8e8e 0xaa42bd4849969e) (w 0x16dc51086710c6e 0x3241f787090b5e 0xe0c0bd80710dba 0x3041e484e90016))) (q (q (w 0x188447c88dd1092 0x23e446e84e88b5f 0x16bc0a587cb10b7 0x16da2d7c6e307fe) (w 0x1d1c19d8a21119e 0xf2c18888ca8f97 0x217e1ff87cb0182 0x1864464c4dd0c4d)) (q (w 0x217c0a5885b119f 0x4dc2d786e30c42 0x19241548a008b5f 0x2b0c12986710c6e) (w 0x18dc0a7864884a7 0x94c2dac5b50ce2 0x2bc2bd8b6684a7 0xdbc51087030df2))))) (q (q (q (q (w 0x1a0c32382a90eae 0x16d4129866f0c6a 0x94e2d786e307fe 0x19244658bb50b55) (w 0x13542c6457b87fe 0x10bc17783830af6 0x10be1ff81370862 0x94c2d786e313e2)) (q (w 0x1db40f9860e84a7 0x28842e085bb0b12 0x19bc34189e906de 0x1b8c2d782530d0a) (w 0x10b4311425387fe 0x15ee182893489ab 0x1c6a189c0c30625 0x16ae26184ff08f2))) (q (q (w 0x16be06084650795 0x18e44d9823d04f9 0x13fc2ad85af0dd2 0x16be46e84c3101e) (w 0x241414280770015 0x1bac1ab817904fa 0x26cc11e82db03aa 0x170c1c883a3086a)) (q (w 0x13fc2ad833f101e 0x16ac2d781030986 0x1de141813704a6 0x13fc03b84791195) (w 0x1de09b82530986 0x40e5b382170e6d 0x85e1e384690efd 0x18843a38ab50f95)))) (q (q (q (w 0xd3c1ab800b00f2 0x23e410b83a3086a 0x2374080828307fe 0x4041ff810280f3) (w 0x4dc03b871b00f2 0x2d9c0de882c80f3 0xe0c081c4b108b2 0xc8c06083c7044a)) (q (w 0x23740b5845510da 0x31210bcb6b0506 0xf2442084b30146 0xe44112810284a7) (w 0x2dac14182530706 0x1e42bd82170202 0x1e603b813707fe 0x10bc0a5877505ed))) (q (q (w 0xb5c4ac893d142e 0x1dc03c842d0202 0x1dc0808b67026e 0x52c424862080f3) (w 0x1fb438d81010fe2 0x4dc03b80790996 0x21b406087f08207 0x2374081857b02d6)) (q (w 0x132c3f680770506 0xd7a10bc13700f2 0x1ecc03781e70932 0x1eac39b833b037a) (w 0x16c42d687310b42 0xe0c3108ac307de 0x40c080830505de 0x132403b83ff042e)))))))))) (q (q (q (q (q (w 0x1fc2081c13700f2 0x1bc4f5421782c6 0x168439387370676 0x85c310858d0b5a) (w 0x1dc1ff82ef0706 0x10b426587ed0992 0x1e409b81030862 0x126a03cc0770202)) (q (w 0xe8c1e3410382e6 0xd5423c84610616 0x203c0d587011426 0x1dc03c84c309fe) (w 0x1c6a03bc1370506 0x15ec1f4407987b6 0x4dc03b8079074e 0x85e09b84d50357))) (q (q (w 0x165c06e80db0a51 0x1a644638a290026 0x11042db87550e12 0xc6419d836f0b52) (w 0xf3c1ff83b307d2 0x6ac2168077074e 0x4e3108217026e 0x16da06dcb3905d9)) (q (w 0x27641e78bb30912 0x130c1d389b30546 0x4dc03b801307ba 0x11ec50540dd87fe) (w 0x37431041ab8312 0x4c1ef81371196 0x1c3c30b401380ee 0x11640d240778c3a)))) (q (q (q (w 0x17bc1c185fb09ae 0x197c15c8925114e 0x2d3a06ec66b0c5e 0x160c2f88b711236) (w 0x4de33a8b3905d2 0x19d44b684dd16a9 0x52c09bc3ff026e 0xbac5298582842f)) (q (w 0x2c0c5d5425383e6 0x214213ec63d0c9e 0x94c3188643019a 0xe0453f428584fa) (w 0x2c39e82850546 0x85c47b8905043e 0x37421d8a110296 0x85e21b83ff0026))) (q (q (w 0x26b427480c111c5 0x70c140810c85ef 0xa6c5a880430016 0xbdc14282a314fe) (w 0x37421d8137043e 0x85c22683ff0026 0x26442fe4137886e 0x56630a81590016)) (q (w 0xf341c188a70c51 0x26b40ac8315017e 0xa1633a870f0c2e 0x2fc0a38073112d) (w 0x56633a89ad02b2 0x19d438789970c9d 0x1da0acc28502b2 0x4dc0ac821f05ee))))) (q (q (w 0x37421b8217089a 0xf1a06ec3ff0026 0x17b41eb813788d2 0x37621b80dd0746) (w 0x18820acc0130c35 0x137432840dd81ba 0x37400986690052 0xf1c23481d68053)) (w 0x2140a689c883af 0x5cc13e8b4f0e6e 0x10dc1ff814b02d6 0x10b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34457743432180413594066958),(1,3173083187703512645638),(8,11143157508501051621416),(9,1094496220117393467),(12,62871522110316105037914252),(14,62871485216827956612153484),(15,118761685377159),(19,14564253847),(20,623996742166760800759678714012),(44,774704908217745549),(45,138551418609761),(59,105563720744993),(60,1139534415615697111),(64,111526358554691710335696904),(66,5111781305180901678870251003150427),(76,25087350714439489479065606),(77,66498742218955219549765772),(78,66498742345067554189582476),(90,25993897509698721928044554),(104,1751932692720738310),(106,17833574498879822037737478),(109,11807033199941621514272),(110,623996742166760800759678763164),(111,15033966775),(117,1094495670428213395),(127,837756402579759239),(128,16644579511),(129,1013428676904624273),(130,986406526565703831),(134,968376736571383955),(144,56826155070416369027793036),(149,8301994203254759858316),(151,27506014019416839705247758),(155,124809067028690),(166,50029859676177),(168,9150679558429120848019),(170,105563720261665),(171,240188176272882659873069162527),(172,1094496220117393594),(173,968375087236645023),(175,106394770294012396300107868),(187,136349106503695),(190,1657522583018905645),(191,34456784205994930714624048),(192,222104838832168),(206,1360192651185700902),(210,199019994038363),(213,1121530460587327660),(218,15638143161),(219,15637487750),(220,8560118009301033877543),(226,18438037404183536125165574),(229,76171514204247570341306537),(235,76171477315278417927266514),(237,409871549777395726),(239,1135037408963862670),(242,981871589849382942),(251,224854490382385),(257,869295344739156113),(260,12886352016),(261,9298253506069518573751),(263,11585118260682304167978),(265,199019994038331),(269,9003105606938620502163),(276,9334921796641973665952),(277,194069977063450),(279,114859759342597481028821024),(281,128150416794022560659816468),(282,102816753819818),(284,66497856869826268782346380),(287,9298280542513307254996),(288,513464784553852934),(297,563000535318757408),(299,162179173138438),(308,1116998272918487097),(309,14906410429962892083229),(310,292766963946749969),(313,6752224489640446550161),(317,86446461225662594498912288),(318,76168156509478647990280224),(320,136352328261805),(323,4611978784842451386410),(331,436899195593687069),(342,102266997989527),(346,202317388062785),(367,7932924198398517723281),(375,972895731240812748),(378,9334894775043940892811),(379,7932942225442686107807),(384,36272091640020208646979624),(385,216059672625224),(393,972895730502393991),(395,73449032767654550889013386),(402,9298140883638609731611),(404,2842911),(405,9298280542511763652752),(407,87421711687819),(408,9187577550176570228920),(409,981871590654828571),(410,1135044011536949417),(415,14832845003),(416,8929210537651897254026),(430,183624549400646),(437,1585333595798052896),(447,15034097808),(450,34457559077345613054541842),(459,1139516820207960209),(464,119861331779735),(471,1134951090522292238),(472,74054823978158554413744268),(479,10551929462364255281166),(482,4206267508811085643807),(489,136354474958935),(498,716158662213771398),(506,626465366808692823189036908683),(522,37480131907821365445066780),(539,1135030266232520860),(540,86871888756769),(545,1094495120403939478),(549,4612122911575667638301),(570,1657391190574112809),(571,1139534415280013472),(575,9298140884736309698590),(578,199019994038314),(594,63145348291007673556275872826944610333),(605,4612231018310374096936),(607,4427691495237410521132),(608,36272091640008663774887976),(616,846779545021571229),(617,9150688575523980214422),(619,9298276039463033012434),(626,1837534626315943990),(628,7932924198398517723270),(630,136354073157722),(634,7708187196958688130282974519984208),(635,124523823969265791388745760),(638,136904835760332),(653,1139544311488749772),(654,76171513983568989845381297),(657,9335151503315465371820),(658,213856219643910),(659,100615985488010),(661,16644980950),(662,213308745809960),(663,9187347846252058771629),(664,224851335921670),(665,563003284097818656),(666,3023169),(667,3514655),(668,3547451),(669,1121520016233603229),(671,3481873),(672,1135041812513841332),(673,3547409),(674,37782769146048201573662752),(675,1121515067424448672),(677,157788307849264),(680,136354475982944),(681,1950141653927059470),(682,1765477032278016054),(683,56523849801464234482335758),(684,91275891863478035177357352),(685,1139547611231617208),(686,3219811),(687,2398346971950981890080),(688,1121523865061171383),(689,3350823),(690,1445685720177106958),(692,3481903),(694,7121285484549527306385),(695,238048629948448),(696,1139516820879220896),(697,118211594346631),(698,3383611),(699,2580783),(700,4464548963385447292960),(702,76169041953176591647817754),(703,136355885244595),(708,3547457),(709,3318087),(710,190221686366290),(711,222656742391880),(712,544984488548507680),(713,116560246251666),(714,224306009833544),(716,1121531013698519208),(718,202865264640014),(719,190770636734478),(720,3481935),(721,3514703),(723,123708011454494),(725,9335174031210012451032),(729,6641625096034969722911),(730,1008911880251736097),(734,3023201),(735,986403780672577675),(737,9187577560621595156690),(738,183624549400590),(741,2974017),(742,486429445646057486),(743,9187573044927339880661),(746,103915929870504),(748,563000536325390384),(749,139103053766856),(750,11806208973589243494429),(751,986376289995956366),(753,103916131229846),(754,11544125595),(755,14161502355),(756,3984857043629607616544),(757,990912328303370379),(758,133605831188693),(760,3416445),(761,136904298930380),(763,9187577560621595115719),(765,3383659),(775,111232981865732597925412896),(796,1139544310817661106),(805,8389091345),(810,16644751542),(816,136353804664890),(819,968376736504135827),(825,133055269830720),(826,136352328237120),(830,1094478076094881946),(831,86446239585456102966550550),(836,1360166256665649166),(839,134156727574675),(840,166030215610399),(842,123154966773809),(843,12886081585),(844,183624952004678),(845,14832836817),(846,3383583),(847,19647258394216945615552526),(848,1445673074652561430),(849,120410617364618),(850,1292568831210160160),(851,10551947470165694996502),(852,1292568830941724704),(853,8264979067335235330075),(854,3383599),(855,12986944725439260139551),(856,846779545021571226),(857,29319698112917294823981078),(858,436897544514297878),(859,2629935),(860,1013397337870090382),(861,1094495670428688586),(862,111610229284998),(863,76472860111866094232944800),(864,1117027414004408500),(865,2031830),(866,3547423),(867,103366643630123),(868,599229175598801197092744413318),(869,175926222979104),(870,1549697656571709014030),(871,213310893555784),(872,10551947470165694996494),(873,16644489303),(874,166030215610382),(875,11142671176915900153870),(876,1008911880251637793),(877,1094477525801844870),(878,968374535870169230),(879,1121520017106231513),(880,1135043461982617785),(882,1089977225179488425),(883,1771076599854733148174),(885,139104596893867),(886,2629947),(887,116010826260627),(888,8154325639884241059904),(889,1013430323420307610),(890,1139547611231568050),(891,37782916796570231252451357),(892,3514721),(893,2892097),(894,1445708812874547232),(895,360328655341436942),(897,29319845686869884500394006),(898,3121473),(899,102814874558598),(900,3383643),(901,9298023790046486437952),(902,76472675527300427052908684),(904,3416379),(905,2580767),(906,190773656780860),(907,133605830647955),(908,76169447916704787734986908),(909,139103322218696),(910,123154966519841),(911,1094495120471548102),(912,233648771178510),(913,292764764655058958),(914,120407194820742),(916,138555109851260),(917,9298276039463032750258),(918,117660630564928),(919,117659959279646),(920,3547439),(921,138552827887740),(922,139100906021032),(923,136351656951838),(924,172635338539067),(925,1139516821147631770),(926,73450176483814163774267526),(927,986388934446801041),(928,1589806406616612896),(929,102815008776326),(930,136355683762240),(931,136354475720800),(932,102816619585650),(933,1139547611231699122),(934,94018647244934),(935,842273747645841542),(936,2398346971950713405454),(937,986406526632845459),(938,3383631),(939,981870484633411611),(940,19647258443765337475465233),(941,3416411),(942,1139547611231748312),(943,2744607),(944,1094498968694874259),(945,1134992872366907451),(946,19647110820264355939139598),(947,1121529910831571127),(948,256735418551369759),(949,9334894775043001311370),(950,3481969),(951,1135030266030686301),(952,199019993980987),(953,8929210537655118815371),(954,136351858475181),(955,1441187618644819985),(956,2398328957552203923470),(957,76473487157030168680571050),(958,6494024117452704669832),(960,120960977617035),(961,124829708428945092982038570),(962,3121515),(963,986406530055766216),(964,66499000721098818089771142),(965,7932816108707785031814),(966,118208171532426),(967,102816753819802),(968,98967926169768),(969,102816283836554),(970,73450582456316567458594962),(971,166030215528462),(972,2398346971950981840910),(973,1135026963334570077),(974,7932924208843878195342),(975,136351925076011),(976,8929066404872709161106),(977,111611907031174),(978,102814672461867),(979,14020088509751603503133),(980,990912328974688403),(981,3481963),(982,173179658649642),(983,139104060407989),(984,9335169527061367455956),(986,3416427),(987,851282596369686674),(988,990912328303599755),(989,139102986403949),(990,208915598639164),(991,118211594018951),(992,1094495120404332698),(993,202318528774192),(994,1013431426891849943),(995,7084252354570109820987),(996,1067476821309317323),(997,614085967301408849407893004320),(998,134704738697416),(999,123709622509772),(1000,7084401006900703273116),(1001,1013430876397363357),(1002,1558296054712229917),(1003,100616455241779),(1004,105565599039531),(1005,8154433776310325674119),(1006,123709890977992),(1007,136903694032953),(1008,75264635376617605148704950),(1009,7932924198398517813393),(1010,1842040971433844776),(1011,139104597278924),(1012,7121280982050149761170),(1013,1135043461982617789),(1014,136355885326525),(1015,8375790192247954292870),(1016,9150454358654328406176),(1017,720663361889640587),(1018,66498041301227763498385548),(1019,1094477526070509718),(1020,123709555318944),(1021,1013426478418329745),(1022,1094477526070542490),(1023,869297544030929050),(1024,123709823721632),(1025,9335169527061367455961),(1026,1013397337668722827),(1027,29319845722916825407553568),(1028,103916265373863),(1029,1094495120471548054),(1030,133605831123122),(1031,136905573990569),(1032,118209782145162),(1033,120410617782426),(1034,6973675491067398676618),(1035,1094498968359362743),(1036,1013430876196315281),(1037,1121520016703504534),(1038,139104597278893),(1039,120960977617100),(1040,130304812941480),(1041,11806479192865420607517),(1042,2951812335760220307470),(1043,123709555384477),(1044,986391685037965471),(1045,199019994038346),(1046,441403347124764714),(1047,134702725243050),(1048,29319698112917294823981070),(1049,10551803340134145040406),(1050,851280946431066278),(1051,1558314197057232922),(1052,1099011914909311159),(1053,3579064711052293357600),(1054,136902151184556),(1055,202317388120129),(1056,118761685926023),(1057,2730433392477196206094),(1058,105562780467215),(1059,1121520017039089872),(1061,130307229155533),(1062,1067476821242183880),(1063,136901614297260),(1064,563000537063587866),(1065,79169199546399),(1066,1121529913046130869),(1067,5050921698178590417475668484391069),(1068,1139547611231781084),(1070,1121529911972389045),(1072,11879669898),(1073,1013428677173059743),(1074,3579082725450802528270),(1075,29319845686892974311727121),(1076,3579064711052024610830),(1077,6604650535400831533190),(1078,65893320078456071998587026),(1079,1288047087694594065),(1080,100953275899622720009322576),(1081,2951794321361710825489),(1082,1121530462130938039),(1083,9664208945),(1084,4612172457219889520669),(1085,100616522317962),(1086,8117288055794293702795),(1087,106114483200145),(1088,842273747646120104),(1089,1558314196654088221),(1090,29319845736440270149992480),(1091,9003105606939157643476),(1092,436899746356133905),(1093,123708816728209),(1094,11544125583),(1095,75263602093181566812913712),(1096,1032515441575152628214060523546),(1097,333283966692048913),(1098,986394431937814670),(1099,85771571175457),(1100,1139540462862344379),(1101,118210855846026),(1102,9187573047126564462797),(1103,968361891486376071),(1104,133605428519125),(1105,114861530536310719229165648),(1106,1445724207648047164),(1107,563000537063768124),(1108,118761684787223),(1109,87420973490319),(1110,4427691501835755520040),(1111,720663361621205127),(1112,986376289995858059),(1113,869295894427861136),(1114,1878069771875745852),(1115,202318528970832),(1116,103916265373864),(1117,1139547609688015048),(1118,120960976511003),(1119,3837283091039662768160),(1120,12765709898993713274909),(1121,7932942212797027139718),(1122,37783211921949165929889821),(1123,12323893262000872570952),(1124,2031671),(1125,139103053611165),(1126,208915598835804),(1127,2031798),(1128,8929206035155875692742),(1129,828762947421618314),(1130,157240296472607),(1131,972895730300936330),(1132,4427691495237074911272),(1133,716152614832693386),(1134,1094493471136538771),(1135,37783211944482009621430304),(1136,202317119365137),(1139,1139516821147566234),(1140,118761685434503),(1141,828762947421692051),(1142,1089990971021205705),(1143,1089990971088363721),(1144,8929215044004330766540),(1145,1094477526137757862),(1147,1094493471136735379),(1148,118761685508231),(1149,1121502422705299632),(1150,8929061901822569136274),(1151,1089973376687267975),(1152,136903627710614),(1153,136903762043084),(1154,118761685704839),(1155,9298280542513307295960),(1156,11806479192865622130720),(1157,11806479192865622065184),(1158,9187523508080217874630),(1159,9187523508080217874633),(1161,842273746773524627),(1162,134706416558269),(1163,1121523865061089449),(1164,136903694672041),(1165,1711436584052072477),(1166,360328655341436945),(1167,130306826453197),(1168,9335174031209609765079),(1169,8966104026902922166476),(1171,544757697290793402271590924428),(1172,1094478076094898330),(1173,202318528970849),(1174,1121529911972421813),(1175,846779544618852499),(1176,1121530463204868153),(1177,1135009371148263485),(1179,1121502422705299616),(1180,121510599155912),(1181,76473745663669672883962017),(1183,1094477525197996179),(1184,1013430876934512799),(1185,486445940870938656),(1186,1089990971155439762),(1187,136905573720233),(1188,9335169527058145902764),(1189,468427693734887456),(1190,824246703410520199),(1191,4612100393577933414417),(1192,1139547609419407541),(1193,1139547610023592096),(1194,1139544311153000629),(1195,136903694753961),(1196,139104597016753),(1197,623997044361322215168565248160),(1198,774704907479539853),(1199,75262753556496865457176744),(1200,9298280542513306992820),(1201,869297544769151130),(1202,106114953126033),(1203,12765561280206010277917),(1204,1661864000654606384),(1205,309514329630138468605683433504),(1207,124808999878806),(1208,4612046342135665131537),(1209,176474837827598),(1210,1824007878944710662),(1211,123709890822301),(1212,1013428677374443677),(1213,1139531114798727325),(1214,460568706052179215056523149344),(1215,11585118260681968443421),(1216,106115557032093),(1217,981904030141407378),(1218,1094478076094660755),(1219,1121502422235340957),(1221,1121529913046163637),(1222,103366643761299),(1223,824246703410618513),(1225,10551947455322220896270),(1226,1139531116342476954),(1228,468418344933179406),(1229,986407629500252314),(1230,19647258443765338347929626),(1231,12766281925968196763674),(1232,8966135548799832473746),(1233,130304208887976),(1234,1094498968963571890),(1235,270248416456687630),(1236,11806208973588706598929),(1237,1121502422705283232),(1238,968376734960574611),(1239,13356424579853637345308),(1240,136351656837136),(1241,76473561110659443088392348),(1242,42041784876348427154792627861454028955),(1243,102264245534769),(1244,85766269313041),(1245,128107534688406),(1246,9187577545776375972001),(1247,986406529988247702),(1248,9298140903431966556219),(1249,1139531115805270173),(1251,824246153319137418),(1254,1585355586030764112),(1255,1139531665762648237),(1256,4422040710327040279385151723716622),(1257,9335174031210079281335),(1258,10604380175),(1259,202317119225873),(1261,436897547332878367),(1262,1753143),(1263,1753270),(1264,8264843975289668640829),(1265,1121514518809747640),(1266,123155906691105),(1267,138553095626845),(1269,183624952004622),(1270,105563719991311),(1271,986391134678106271),(1272,123158188507169),(1273,562999986569478158),(1274,562999984421740558),(1275,972895727683518602),(1276,8264857502583775559738),(1277,995415378779332754),(1278,15906472107),(1279,824250002012627091),(1282,227054520451086),(1283,968361891486474387),(1285,1121530463204679852),(1286,5866758252255289360518),(1287,846779545021571211),(1288,76170628652458287555674268),(1289,1139547611231781052),(1290,101716906614955),(1291,139104597016748),(1292,9298172442926029996188),(1294,7969961829223346978962),(1295,123709286916241),(1296,193520556802080),(1297,1139516821147680944),(1298,7490215850328657715346),(1299,119857371242526),(1300,190221686366234),(1301,8966104026349407748235),(1302,14295900304),(1303,76171514204269013636939920),(1304,136354475982937),(1305,972895726811078794),(1306,8929061902373466046630),(1307,7932942225441410891910),(1308,8966135553199758000274),(1309,1135030266232520905),(1310,12323560027517237338186),(1311,4427691501835755520039),(1312,1013428127618662560),(1313,8301989711201145553064),(1314,193520556769312),(1315,1139516820879220912),(1316,157786093346842),(1317,3394610754722914844689),(1318,1445705512124678175),(1319,9298276039462697451619),(1320,101167351849095),(1321,229256563753020),(1323,824246703410618515),(1324,7121168378859754864656),(1325,869283249372405790),(1326,828762947488833683),(1327,720663362090942603),(1328,134156727500967),(1329,1121523863249158325),(1330,123154966773841),(1331,190221619183642),(1332,199018182041642),(1333,972895729294131338),(1334,842259452384067718),(1335,183631797248080),(1336,1094477526137757865),(1337,1013431426757615773),(1338,65289926922144956451348540),(1339,563003285909766176),(1340,990912328102273181),(1341,6899906535768945041562),(1342,7121285486199533084817),(1343,1094478076094898346),(1344,1094477526137757831),(1345,7121285486749356015784),(1346,75263934283211826116313222),(1349,136903225057464),(1350,9298262511619103187123),(1353,86871082672158),(1355,968375087236694151),(1356,9298280542510085734569),(1359,75264635255001721230229672),(1360,2398346976349431054350),(1363,172627352576050),(1364,1139547611231748280),(1365,123159932829771),(1367,1139544861982597307),(1368,117659959279639),(1369,102266795638827),(1370,85771571437601),(1371,1491059),(1372,1982646),(1373,1982585),(1375,16644980918),(1376,136354475171936),(1377,711654509138894875),(1378,6862891406993494630427),(1379,3357573160184251154463),(1381,136351925035066),(1383,1364644019581943840),(1384,85768014356507),(1385,1094502817254269082),(1386,1094495120404390089),(1388,183623408467999),(1391,720663361889624199),(1392,175926223011872),(1393,1621361843598065703),(1394,1121502422369714342),(1395,105565532856492),(1396,62871226944392128122437772),(1398,1099011913835569335),(1399,972895731106341011),(1402,14020088512500382269497),(1403,12987070831177366765585),(1404,3173164278885084381190),(1407,1013428677642551441),(1408,309514329630138465305336471574),(1411,1139547611231649980),(1412,86742825904327642453377050),(1414,9187347838004714799261),(1417,1121520016233332893),(1419,950361788171845811),(1420,133056477839526),(1421,157783140155406),(1425,1657391190574047280),(1426,103916131229862),(1428,1288079525166710815),(1429,1121520016837714065),(1430,1139534415615631505),(1432,41875144472763757057525538908229812372),(1433,76169411027718040785748122),(1434,100955857867288848145571854),(1435,9298262516566905512115),(1436,136351656190009),(1437,157232310509590),(1438,76473745663672971553325268),(1439,486442092244508704),(1441,436899745752350752),(1442,3394610754722914869262),(1443,1585388571379499040),(1444,4612095863587745275918),(1446,792372905794208187097280675854),(1447,136351656935452),(1448,981871590655615111),(1451,1121529913448792245),(1457,10551803340134145040398),(1459,136354073067610),(1460,1139547610560340157),(1461,139104597057717),(1462,119856431841295),(1463,76169189473079387987509262),(1464,138555109589116),(1465,13577938673460035985438),(1468,136351925583930),(1473,86867928686625),(1475,1982551),(1476,1982678),(1478,86871888371745),(1480,9150566947541339070491),(1482,136353804320784),(1483,1753209),(1484,136354073329754),(1485,1179663),(1489,1288131758613823520),(1490,1121502421430018193),(1491,1657393388859031569),(1494,86871083065377),(1495,136353804419100),(1504,118211594215574),(1507,9298140900131283918875),(1510,1022435327007318166),(1512,9187582036731216961680),(1513,136349106462736),(1517,130304007536784),(1519,2031731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85e1d183d703ad 0x2c3de82a3141d 0xf342fd80bf0bde 0x135c22c84691056) (w 0x6ec11a4285935a 0x1eac3f882fb090e 0x229c2d683198546 0xcec142838307da)) (q (w 0x85c1ff8b71091a 0x85e21b820b010a 0x1f542d683190e29 0x2d3c39b848d0676) (w 0x82c042821716e2 0x188406e802907fe 0x18141b9894e8053 0x216335862f0cbe))) (q (q (w 0x37619d83731239 0x17fa105c6970c0e 0x6ec10588c501ba 0x12dc43582650092) (w 0x11a409e81390a0e 0xf1c1e484b908ca 0x1a5c47c814b0b86 0x1604384858c81bb)) (q (w 0x229a10bc2b905d6 0x85c3a1820b0f4a 0x3741c186150d2e 0x160206ec8f90296) (w 0x18a210bc065140a 0x1cf400540dd81ba 0x5a406e8084850b 0x27d42ff408587ba)))) (q (q (q (w 0xc6615c8ae081bb 0x144c1c184b90b85 0x160c38485f10b1a 0x185415c83190b02) (w 0x190c4f68b488633 0x21413e83190c62 0x52c19f801307fe 0xf742e7843b06ae)) (q (w 0x2b82042c4370052 0xc6615c891b0e0a 0x21434386350cde 0x173a042c14b07fe) (w 0x534302432387ba 0x24fa1c0c62f0c82 0x3240f28a1d0376 0x163451487d50706))) (q (q (w 0x264c52d835e83cb 0x16c42d686c50b42 0x52c4ea833b03ca 0x17fc0fa80dc83cb) (w 0xe043b389d503ca 0x1fa06ec14b04fa 0x1b142a181330216 0x7d424f85d90bc2)) (q (w 0x191c305848d06e6 0x275406e86870c6a 0x218c0b9814b07ba 0xc8c21d8a11010a) (w 0xa41ee801307fe 0xcec4444029886e 0x3761b88866810b 0x262085caef1439))))) (q (q (q (q (w 0xfb4514802f00be 0x16dc3aa870906be 0x180419d8371088e 0x26c419d80dc805f) (w 0x292a02fc747005e 0x7c410f85570192 0x19c4306864900be 0x2924099409993aa)) (q (w 0x216042860681bb 0x18620f2c6db0f25 0x30c3fb427d89ba 0x10c5364323832e) (w 0x13421c0ca7f1252 0x12ea217c2c102c6 0x17bc0d2850f08ea 0x16b4384876d0f56))) (q (q (w 0xcec45383ed056e 0x29cc177443b891a 0x24aa230c4270856 0x1be42eb85ef09ea) (w 0xdbc24685d10bf6 0x11d452781a488eb 0x10ec1c184610cca 0xffc335865f0cd2)) (q (w 0x16b43d581a48877 0x11645b8833b07da 0x82a23ac38307fe 0x79c356858105ce) (w 0x6cc3be869713aa 0x6ec538826515ce 0xb2408e82a10312 0xe0407682a3058a)))) (q (q (q (w 0x11d419180c10fde 0x118418884ad0796 0x36a230ca7312ee 0x6ec33a81e70d6e) (w 0x5bc14e869713aa 0x52c08e811502ca 0x27540dd81da81b7 0x2a820edc6b1053a)) (q (w 0x12402e86751672 0x76c151811f051e 0x3b40cc81850e56 0x11c40c588d7004a) (w 0xd9450f832d0d2e 0x118421380db08aa 0x29cc4bb83110796 0x20e43f68380804b))) (q (q (w 0x118401280db8646 0x17e36c805e804b 0x17c0c181cf0031 0x3b407281150386) (w 0x4241ff829b0532 0x514574805e8033 0xb2408e82a1111a 0xd3c1ab80190236)) (q (w 0x75c1d184ad0866 0x9451d810907fe 0x4c014833f0876 0x17e1d383e88033) (w 0x10ec0128a3b0032 0x660098029067e 0x275404c87990109 0x6ec3be86970db2)))))) (q (q (q (q (q (w 0x62417b8ae70366 0x4743f788f30ffa 0xa8c08d82c50592 0xc8c1c0846908d6) (w 0x4241ff8019043e 0xa419f843b004a 0xf9438e40198026 0x26647c86750f96)) (q (w 0x2643a381550f95 0x135c1c880db07d2 0x9451d80190bda 0xa400983ff0876) (w 0xf7442b4019867e 0x1f0a012c4270856 0x1be42eb8a2105ca 0x2661b785d10bf6))) (q (q (w 0x1a340d287850f79 0x188c06e802e81b7 0xdbc04c85d88333 0x197c33281a503e6) (w 0x17ec53440998cd6 0x52c31184450b6e 0x3b414e81210376 0x75e1e784590016)) (q (w 0x75e0eb80e91309 0x75a0edc33b06c5 0xd5c496802507fe 0x27540cc41d79206) (w 0x32408a80870db2 0x193a0ccc10907fe 0x1b142fd8b3b034a 0x188c22285c10b6e)))) (q (q (q (w 0x6c0cc81210296 0x1efc1e680af017e 0xd5c0eb8007062a 0x4dc1e789030d36) (w 0x9422c8099125a 0xffc00980290032 0x6660dd882c826f 0x116438381d7853e)) (q (w 0x4cc0178648853f 0x16c436c89d50d8a 0x32408a83ef010e 0xa6c172c10907fe) (w 0x23e4474801f0036 0xcb6246868c85ef 0x120c19681550889 0x1c243d585b70676))) (q (q (w 0x32407283ef0b5a 0xa7c17b83cf03ae 0x12b4219834f06ae 0x26409b83830746) (w 0xa400c802508b2 0x57a09bc3ff0026 0x76c3aa85b714ea 0xa8425683c7061a)) (q (w 0x2c02e888d065e 0x116406d88dd028a 0x42c004879283af 0x664150410b943a) (w 0x2640858383095a 0x75c1ff84590026 0xffc22c80130132 0x213c0c9825a8333))))) (q (q (q (q (w 0x2640cc81d7843e 0x6661ff801308b2 0xa7e2db87550b89 0x51402e836f0882) (w 0xa840dd8a6885ef 0xd8e22285b70bf6 0xf3402e830d03b5 0x1b6c14780c50092)) (q (w 0x16dc3aa83630446 0xcec44241db888a 0xbdc0aa81db0706 0x2b8433b41db88b2) (w 0xf3c0ed80da8447 0x46c151833f0332 0x6240eb811d023e 0x26409b82c9058a))) (q (q (w 0x4c014802508b2 0x2120ccc01907fe 0x1b644ea802f0d3e 0x2ba40a280af0d2e) (w 0x21043df83cd0d36 0xc543c980db095a 0xb2408e8199000a 0x4dc151811b023e)) (q (w 0x4c1ff84590132 0xa400c80250212 0x36e19183808133 0x183419d8a651239) (w 0x78c13281b8823f 0x17042c4873105da 0x11ec08f836f139a 0x6ec0e0820b0312)))) (q (q (q (w 0x82434b802b0db6 0x58414d829d0296 0x1f82015c0e50d62 0x66650e81378956) (w 0x6e638389850536 0xbb20edc1f31295 0xac0dc42098492 0xffc012861b1316)) (q (w 0xb9409b829a8373 0x23a400f83830036 0xd3c0dc88f91082 0x36c012861b06ae) (w 0x1c7412940db8c36 0x21209bc68d0ce2 0x19da042c4470e82 0xdbc042871d14ea))) (q (q (w 0x1b6c1978697026e 0x4de0a2888d0542 0x1a3445383830215 0x2ba453a86128217) (w 0x6e60dd803f04da 0x66600481990541 0x2ba410586d90371 0x7940cc81bb007e)) (q (w 0xb2415181370216 0x4de48c81888217 0x42e164898b0216 0x62446b847b08e1) (w 0x4740858005062a 0xd3c06d811b0592 0x9430d898b06ae 0x1c1c0f240db87fe))))))) (q (q (q (q (q (q (w 0x62c53784708217 0x1cc43aa836f033a 0x188c22285c10b6e 0x7040a5818908f6) (w 0x2414e81210376 0xf3c4c5810b0e0e 0x1112015c98b0056 0x188c0aa81998456)) (q (w 0x6e61e780c901ca 0x17408f8acf03cd 0xa7434b81490376 0x82e0a58161017e) (w 0x11c45b9806f0b89 0x672115c36f0316 0x1d543b6822b0d8e 0x17042db85bb0e62))) (q (q (w 0x52c1058623088a 0x1c18a81b90242 0xd5c01283ff0056 0x57a015c3cf1316) (w 0x15ac2f886f90a26 0x11c40c581e90ace 0x12bc34b847b0972 0xf0c1d0832f0312)) (q (w 0x5140a181e500ba 0x1ef4111415f9316 0x17042dc85890be2 0x57c3118155088a) (w 0x6542384155879e 0x55418a818908f6 0xa8c08d82c9023a 0x186c4c580db0056)))) (q (q (q (w 0x28ec04c85ed0866 0x4c1ff8019004a 0x1fc200cc6210052 0xb0417d87070f1e) (w 0x11543ba8a428057 0xbec0d6842714e6 0x4045bc82c105fa 0x16c5bc409982e2)) (q (w 0x22242fe405b8cca 0x52c0b6833b0e8e 0x16c16083810056 0x641ff80130132) (w 0x21c5d6402b8052 0x7c1a7801b0f96 0x1d1c51d87db11d2 0x45408c805f07fe))) (q (q (w 0x258a00dc3231476 0x70c10c818304fe 0xb0400d829d0536 0x4c02d8323000a) (w 0xa404c805b085e 0x13b401580130032 0x1a5408f401b8032 0x275414f84468057)) (q (w 0x5b4015805b86de 0xec10c81210296 0xa744c2829b0376 0x17e16087070216) (w 0x5b414e81bb0055 0x372015c2c1022a 0x21fc14e89e50192 0xbf417d883d039e))))) (q (q (q (q (w 0xffc324806f0056 0x5b402d402b8582 0xba02dc3ff0296 0x25944ea89e50266) (w 0x9e451485b10d8a 0x324430829c805f 0x16c17e82fb005e 0xffc02f80050056)) (q (w 0x186c21782c10212 0x6400d8621004a 0x2bb2009c0290026 0x2a7a00cc3a3075a) (w 0xe8c1d6892d101e 0x965a286308037 0xa61bc816908a9 0x1922015c3dd0b55))) (q (q (w 0x1a0c31b860d029a 0x96012866e805f 0x22200dc3a70035 0x2aa457381b31156) (w 0x236a02dc45f0312 0x26d41d0814907ea 0x5ec4de805b095e 0x130c4d982cb058e)) (q (w 0x201c042866e80bf 0x26634b8ab506de 0x2aac38e82170eed 0x264338860d14ca) (w 0x2aa427f8265079e 0x16e261845f00b6 0x26d43f083a10285 0x1a3c02f805b095e)))) (q (q (q (w 0xb2c16382a307fe 0xd5c1a784c31366 0xac0ac801b086a 0xba02dc013119e) (w 0x2b9c0d9808d0132 0x11ec4078aa9079e 0x16c39a81790986 0xa8c165834f06ae)) (q (w 0xffc00d89b3086a 0x233c01584c302b2 0x3144dd401b8026 0xae0b5871b16a2) (w 0xac4d983a30b85 0x2564473898d05fa 0x13fc40782791346 0x2abc1aa89030ab6))) (q (q (w 0x130c0ac801b0586 0x13fa00dc013119e 0x10c4261890308f2 0x4c467801b1196) (w 0x29fc189874c8037 0x1fb438d80791252 0xfb2015c7611072 0x1a5c4e8833b0b3e)) (q (w 0xcdc1b28a1f13aa 0x285c16381890366 0x2bc132828100ee 0xf2c1c184a711e6) (w 0x11ac22f88f7050a 0x1e4191831105de 0xffc214802b0e36 0x56400d80190026)))))) (q (q (q (q (q (w 0x16e1408a808057 0x10c53f405f8386 0x21431040439252 0x234017836f0d2e) (w 0x6b40d985b502f2 0xb2c530818911e6 0x10c1518519058e 0xffc19182850016)) (q (w 0xd5c1a7821f0026 0x5640158019086a 0x6c01581510036 0x29fc021805e8033) (w 0x56400c82cd0702 0x6a00cc01b0026 0x62200cc0190202 0x10c16382cb03ae))) (q (q (w 0x2bb41c883230016 0x6c00c81590986 0x29cc47740138026 0x1664443401992ee) (w 0x267c192866a8037 0x4c43538ac48057 0x1b2c2b28764805f 0x1bc0f9876903e6)) (q (w 0x21615c851280bf 0x6204cc8a906c1 0x6f437f4019883a 0x160448540db8676) (w 0x175417f410b8d3a 0xc3a08ac203126e 0xed41c2411986da 0x1bc1b0411b8736)))) (q (q (q (w 0x3be0778a7a823f 0x31a0a8cb1b0269 0x78a0aac0050012 0x67c0e24159833e) (w 0x79c0488033002a 0x1cc409a813303d2 0x14c20afc22d0d8a 0x79c04880150066)) (q (w 0x1ab459d813303d2 0x15e2019c06f0d3a 0x5642ac416d8b22 0xbb40af82ea832b) (w 0x1cc45a6415f8b12 0x38c091419d8b12 0xeac2c9419f809a 0xa7414d803b0252))) (q (q (w 0x21a20dcc0ed0012 0x7cc40341c586de 0x3e41fd41cf880e 0x87405082a083af) (w 0x85e13b825c8417 0x24a412e81d11011 0x88e10f87f70ffa 0xfca115c30d023d)) (q (w 0x2ce4134427f8652 0xa1620d88f084d3 0xa7e0b48a1f08a5 0x1142160c27111a5) (w 0x11da162c42d02de 0x2092172c1690052 0xfdc4ca83390192 0xce4064884285df))))) (q (q (q (q (w 0x1b4217bc3f7132a 0xd7a13fc0d904fe 0xffc2d0844f06ca 0xcec09980dd0a9e) (w 0xc9607a82f4861f 0xbe33f802f0cc5 0x8d626782350a05 0x127a194c1f3117d)) (q (w 0xef4098433783fe 0x80c1cb8228867f 0x137c30f420382e6 0x192414b86468453) (w 0x298a1b1c62b0c82 0x9240f14379847a 0x9262c4873105da 0x8160c281870409))) (q (q (w 0xbe21c0c27916ad 0x1bc4b9438584f2 0x28821cbc1f30d96 0x2004185439b880a) (w 0xe9e0b988191142 0xeb60c384cf142d 0xa621dac1ff174d 0x26da1dec29b0bca)) (q (w 0x7ae0f481eb037a 0xbea03cc0791005 0xfe21e1c2fd142a 0x17721f4c3f7144a) (w 0x1a84174414f829e 0x1d1c060855087db 0x78e0f981e287eb 0x9d449b851d05fd)))) (q (q (q (w 0x10ce389897e8857 0xad221ac2a503ed 0x1604570443b8a6a 0x11d62ce849e88c3) (w 0x2407d85e70d45 0x120e050892e88ef 0xdea21dc43b15c1 0x594400437b904e)) (q (w 0x12264f5868c890f 0x12660ff86a510dd 0x87c3a780c31711 0x27c453e82fe8187) (w 0x1f0a24dc14b13ca 0xb2c4e744ab83e6 0x240c06344bb8852 0x133e0768a7a8993))) (q (q (w 0xec659b83b11519 0x19b434083190c65 0x87c5c44319970e 0xe941cc44d18182) (w 0xa741ac89fc8733 0x10b40768521024e 0xbec26880c300ee 0x115a1d2c2550296)) (q (w 0x14402684c90656 0x140768977024e 0xe944b0847900ee 0x30c10a821d043e) (w 0x9540a582fb09a2 0x13612a84d10936 0x141c23e88cb124d 0x132421881b8824f)))))))) (q (q (q (q (q (q (q (w 0xec50b84cd024e 0x3b417a829d0306 0x13e458c4127800a 0xc2421089b30373) (w 0xe940dc851e874b 0x6e600284c9004e 0x13f410a8491026d 0x6e42838503099a)) (q (w 0x30c2688215024e 0x95410f821d04b2 0x37434141378a42 0x19221d2c94b0c92) (w 0xe961d2806f1296 0x24640c481e103da 0xa7406480fd0072 0xffc2838473009a))) (q (q (w 0x9640dc85030a2e 0x85412a8127026e 0x87c06184d1043a 0x108648c82f4826f) (w 0x49c0dc8137052a 0x96410a821d043e 0x49e26882550186 0x1b2409bc3c10b7d)) (q (w 0x29ea0dcc00501fa 0x87c4b081b10f22 0x30c076821504aa 0x7860e081e084b3) (w 0x78414ac47b0311 0xd540dc843704b2 0x140c264834906ae 0x30c002821d166e)))) (q (q (q (w 0x85412a896109a2 0x2b20dcc21f024e 0xec409485030756 0x2a6212cc215043a) (w 0x87c093821504aa 0x5e40ef869686af 0xe940f682f903c2 0xf407e80390ede)) (q (w 0x704239829d0192 0x13c12c417992c2 0xd5c0c4817901da 0x30c10a821f0372) (w 0x49c026825509a2 0x3b642380c6809f 0x211c1e383650455 0x2cec2a785a1018e))) (q (q (w 0x2a142818541015e 0xcac4234127800a 0xbe453e8179818e 0x140c5468309166e) (w 0x14268804f150a 0x95410f821d0186 0x7cc246888e8373 0x190c315864f0572)) (q (w 0x140c59b804d024e 0x14268804f150a 0x87c10e82150186 0x2a3441381b904aa) (w 0x95410e8a850a06 0x13c26880c3000a 0x27f41a880ec809b 0x13429084d1000a))))) (q (q (q (q (w 0x3b610e80c3009e 0x31c1ee89e31099 0x3b414e80fd0732 0x87c28f8521099a) (w 0x13440618005043a 0x31e026804f04aa 0x1c6c1f184790a0d 0x954027804d018e)) (q (w 0x10dc09b8772809b 0xd2423d82f5099e 0x140c28084c9150a 0x1502027c005122a) (w 0x132448c850305ea 0x31e00287b907f2 0x3b64a283990a05 0xf1c15f85b50631))) (q (q (w 0x3b448c84650312 0x13c063876f0a0e 0x13440268291051e 0x87c10e82150186) (w 0xa44061842104aa 0x76c32140ed809a 0x1bc34f41378c92 0x27b401241b983e6)) (q (w 0x2bc2da81370372 0x13c063876f0546 0x13440268291051e 0x2584239821d0186) (w 0x9610a8255043e 0x258401287ff0529 0x9540268291051e 0x19c2012c21f042a)))) (q (q (q (w 0x2cec35a869d08c2 0x18ac0e78646826f 0x16d409b86490c86 0x3b41e780250586) (w 0x13c06382a3015e 0x13440268291051e 0x87410a82550186 0x2a6453d4025843e)) (q (w 0xa4410a8025059a 0x87c12a804d051e 0x13c0a58450804b 0x2a14026828f0522) (w 0x30c00284d1004a 0x31e12a821f043a 0x191c570840d1149 0x49c321862b0c9e))) (q (q (w 0x1454285030972 0x31c0028a85104e 0x15041fc8a8d0546 0x8540028a850a06) (w 0x1344147804f004a 0x87c10e82550186 0x5e2063c04d0522 0xc24063842b02e6)) (q (w 0x145428503151a 0x1341478291009e 0x87412a80c309a2 0x2462027c025043e) (w 0x9402782f5150a 0x1410e804d0522 0x2b62012c4d10186 0x19c2026cb3b0ebe)))))) (q (q (q (q (q (w 0xdbc532404f93c2 0x31e1db83608187 0x2c4a076c33b1049 0x49e213816f143e) (w 0x114422983e10ff5 0x5bc093c88b024e 0x5e60b482de826f 0x1a74066833f1181)) (q (w 0x160430b81b98e12 0x7341cf84c0839f 0x43c042822f0a2a 0x6e42a485ef0222) (w 0x136c26f8617019a 0xae417581a3081a 0x2160e7861d1046 0x116453f81bb0909))) (q (q (w 0xfac10f83b31472 0x174c5c3892901d2 0x2c54082650ade 0xb24494804301d2) (w 0x18740428615170e 0xd82074c4e30c32 0xc7425f410f86e6 0x12342558111893a)) (q (w 0x7cc3658ae10566 0x1a742c0854f0eda 0xadc34f41b9826a 0x18fc0f98ab10372) (w 0x1bc27183b309b6 0x6a0dcc4e30c7e 0x29437786e1042e 0x20e440b8a39101a)))) (q (q (q (w 0x7cc2af401b843e 0x7360dd82a30316 0x1ff40e681550fed 0x87c1de83b30f26) (w 0x1a843264155970e 0x99442780af05d2 0x14120e6c8f30fee 0x20bc2f1885d0742)) (q (w 0x1c1c0c4863b047a 0x7340cb819308c6 0xa8c0aa80c90526 0x2e1c10f84db077a) (w 0xecc5c385090036 0x10c0e18a7e8037 0x3a400d81b882ab 0x186c30e808507d6))) (q (q (w 0x24dc161842a8037 0x3a62618958810b 0x1ef20dcc4331065 0xb5c49b41cd8ede) (w 0x15c408a41cf82e2 0x80447d411584ea 0x2bc0dc41db85aa 0x9d45728261041a)) (q (w 0x9bc59282fa8373 0x7865b1861483bf 0x8060f4856b0a6e 0x98210ac1e10c35) (w 0x9d45728217804a 0x82c0e884828457 0x966241800a84ab 0x2410582550385))))) (q (q (q (q (w 0x88c23587168417 0x82e10f820b04c6 0x27f424b81870ef5 0x3ee07d876a84ab) (w 0x11c3f3857f0541 0x106c1fc83fb0f72 0x85c12d426f81fa 0x3ee00480fa842f)) (q (w 0xa3e18383871329 0xa4618589030625 0xa4e4d2838d1799 0x189214ac4790bb5) (w 0x130c25742b389c2 0xb7e184851a85af 0x9ca18cc4190bd5 0x5840cf427381c2))) (q (q (w 0x9660218258833f 0x1daa18ec0050e79 0x954249433f8012 0xd26183837a84ab) (w 0xbba100c4390401 0x9c48b42ef8bb6 0x64c13b826108e2 0xc241a4402788f6)) (q (w 0xd261e78a4484c3 0xc2c28f83551425 0x130c23d84790e6a 0xf34079889a86af) (w 0xdee1c68a2b0886 0xfea1c3c7810015 0x1e620d80790f92 0x19021cfc17108a1)))) (q (q (q (w 0x10242c743a18b9a 0xb444aa43a58816 0xeae2cf83f085a3 0x1b9201bc0370241) (w 0x40413a847b1552 0x156c2338a348243 0x9d41ee850712a2 0x2f6c50943b18202)) (q (w 0xb540ed8a3505f2 0x8ac13a81870306 0x4840c441db8202 0x118c42a8b888457) (w 0xde4121887507ba 0x24dc0ea818903be 0x77e080827505fe 0x6c428084a9004d))) (q (q (w 0xbfc0d481cb15ca 0x6c608081df04ea 0x1c842a741cb8b4e 0x4040dc8b630316) (w 0x5c40a5861500c6 0x72e0d881cb0c52 0x5c40a5854b0429 0x18c0fa866b06e6)) (q (w 0x72c0d8816b0c82 0x153c2b481ea8397 0x6e40c589d516c6 0x17fc302861314b2) (w 0x52c080843f0396 0x6c40b8817302d6 0x6c40b985fc8373 0x2f445468a828397))))))) (q (q (q (q (q (q (w 0x64c28085610752 0x77e0808275042e 0x7a435685d713ad 0x77c23981cb0316) (w 0x9d40dc821713aa 0x6c40b581730202 0x404297895e8363 0x72c0f681b08397)) (q (w 0x9d40dc82170326 0x119c28341b18202 0x2f6c290844d0373 0x21416181a902e6) (w 0x6c40808275042e 0x6a65098b86810b 0x27541008bdb0c8a 0x5ac0b982f30c36))) (q (q (w 0x4840f68101039e 0x72e04281b10762 0x62c0e581151165 0x214090810104ea) (w 0x80c10341158362 0x214090811503b6 0xb5411540858362 0x21447d8a471446)) (q (w 0x37c08082750362 0x37e1b7844a810b 0x184a080c06f0c91 0x1bc032864f02ce) (w 0x48615684b2822b 0x17da0d8c0850c39 0x2cc409241cb898a 0x1a1c1e2866a824b)))) (q (q (q (w 0x25ac30541cf8c9e 0x76e30286070c26 0x9fa0efc0d914cd 0x193c343866b0676) (w 0x80e02083428403 0x122410ac33b0d0d 0x2c1c41088588457 0x192407686828487)) (q (w 0x9d61cb864881db 0x9fe4ea86970dcd 0x77658381dd10b1 0x76a156c7ad0515) (w 0x2302179c60d06de 0x5844a642f98706 0xc4e189800a8687 0x145411781c90a59))) (q (q (w 0x72617582e90346 0x16243b68b2305cd 0x287a173c5f90bea 0x20043e6426184c2) (w 0x982162c42d058a 0x9864458a410f9e 0x14821d4c0850c31 0x6a21d8c1d503b2)) (q (w 0x18920d4c1d503b2 0x6a430f43b79426 0x2344188871a8353 0x7540ec8a130352) (w 0x6a61d8841b084a 0x198c0668ac30c5d 0x6a43f841d58eae 0x2140c382d505fa))))) (q (q (q (q (w 0x766261880e8353 0x2ae21d8c08513bd 0x54c24c43f1810a 0x27e04f81228813) (w 0xcda091c969093d 0x206c5c4433786e6 0x944c6881d0732 0xb2c29081d30532)) (q (w 0x22ec2f983128817 0x133420580fd050a 0xa744c6881d0976 0xa16165852103a6) (w 0xa642bf84bb103d 0xa14165852103a6 0x7cc24f4313903a 0x1036142852a8817))) (q (q (w 0x1a1431d806f025d 0x133c31284d90c9a 0x134c05781391022 0xd940a58313081a) (w 0xa14360844f08a2 0xa7440e8183030e 0x4be165852103a6 0x1c6c142c7cf11dd)) (q (w 0x4bc20d84bb1712 0x2c509805a825f 0x29fc021820b03a6 0x16e04282cb025e) (w 0xf0a097c7c10025 0x74e14d829d0432 0xc7c19080810941 0x156c0ec88b88103)))) (q (q (q (w 0x6f414341d9960e 0x188c0ae861c8433 0x25dc3e9415d8c2a 0x7660ee81d8850f) (w 0x187214dc2bd0cf9 0x2b7c2ef42cb90a6 0x1a5c3e1431381ce 0x7c4030815e8643)) (q (w 0xb2e165861680c3 0xb6a206c12700ed 0x88a210c51f103a 0x205c51c80a9014a) (w 0xa0412f4425843e 0x1b2c37d8a448503 0x10ce5b48a0a8857 0x50607180710281))) (q (q (w 0x10de1b288470185 0x2c2221cc1d90c51 0x484281444d8556 0x4861c484c50792) (w 0x1eda10dc3910435 0x130c16b84b10722 0x1c64009887c8713 0x13ec0058813015a)) (q (w 0x12cc37a8903098e 0xf6409e813f0fd2 0x4fe05c80bf0782 0x18d222bca5f0e31) (w 0x237c158835f0676 0x11142db87550456 0x6f453442b18ede 0x17ec158846196da)))))) (q (q (q (q (q (w 0x30c3b784450b6e 0x59c09c881308cb 0x12e427d845702c6 0xe0411284b30dea) (w 0x240c22c845f0016 0xf041ee83cf1342 0x232409f80b9017e 0x187c27086250506)) (q (w 0x12c209cc24509c6 0x50c070813f844a 0x29c25a445782c6 0x51c01e81070722) (w 0x1741b044678286 0xc3411280a70292 0x138c30f83cd096a 0xa0c2708625048a))) (q (q (w 0x4fe1c8813e88fb 0x11242db875508f9 0xa0c09c83cf027e 0x189412284e30c3e) (w 0x119c0b380c309c2 0xdec1ee828308ae 0x138431281391192 0x4fe12284e30c3e)) (q (w 0x52406488cd133d 0x1c242f882b100ba 0x59c2db85b90186 0xa0c3b78719088a) (w 0xd6c041837e8563 0x80c1698117092a 0x50c0a382fb05fe 0x130c27d82b102c6)))) (q (q (q (w 0x240c1ee813f0972 0x4e41e7837b0026 0x1894271861f1192 0x25741ad408389c2) (w 0x1141ad413f8406 0x4fc0a48059020e 0x1141688494808b 0x86c233816706fe)) (q (w 0x20c0c384c7130e 0xa0c1bd89030026 0x189409c88c907ba 0x116271861f09c2) (w 0x15e0b180570fe9 0x1ef202cc6f7135d 0x118411580590a16 0x11943aa85fb0be2))) (q (q (w 0x59c2db85b90186 0x15c3b7886d088a 0x129c0568a0b03ba 0xe0423483cd0722) (w 0xdec481801308be 0x189409c804508b2 0xf741e7828309c2 0x138c30f88c907b2)) (q (w 0x18845688288808b 0x162429c82e9048e 0x270422287630b82 0x11cc4a140598ede) (w 0x2c1c210848b06f2 0x4c02c84c310b2 0x23241ee83cf0506 0x189402284e30c3e))))) (q (q (q (q (w 0x414409408389c2 0x8e2082c38d06f6 0x2812083c2250f6e 0x1242db80650672) (w 0xb740e8844903b6 0x4a409e80c30d2e 0x131c0568125033e 0xf741e786f50966)) (q (w 0x38c08383c1008a 0x2e405f800b00a2 0x240c08280830026 0x138431288c907b2) (w 0x91414184e30c3e 0x17ec23086d480a3 0x11242e085b70e62 0x502083c0c30d2e))) (q (q (w 0xf741e7810702c2 0x4140418459008a 0x138c30f88c91206 0x49602884e10c4a) (w 0x2c0838161115d 0x116402283dd079e 0x41409280510106 0x138431288c91206)) (q (w 0x25ba041c4e30c3e 0x189402880830722 0x146271861f09c2 0x20e31489710bf9) (w 0x12da083c389160d 0x1541c880e1013e 0xcbc44f89030016 0x1894009805902c2)))) (q (q (q (w 0x23241ee83cf09c2 0x14402284e30c3e 0x3cc05c89be80ab 0x15202cc38d0f2a) (w 0x14402c8013020e 0x138431282831192 0x15612284e30c3e 0x1db404183210ced)) (q (w 0x15406184490b76 0x14402c8013020e 0xa0c2708625008a 0x187c46483dd079e) (w 0xf74311824509c6 0x11646484e30c3e 0x240c18581cb078d 0x1560b28a5680a3))) (q (q (w 0x98202cc2cd14fd 0x14c291408382de 0x222c50f82c50256 0x2a029c42d08a6) (w 0x27e44f832f140e 0x3ce22888190be5 0x2192083c9ab0785 0xff41fc833907fe)) (q (w 0x16dc5a383f6824b 0x4cc412869d0672 0xfea094c1250192 0xdc0a2412b8836) (w 0x4e6042827c806f 0x26e4175413f8c4e 0x14842c482a3059a 0x11d41af848b0b4a))))))))) (q (q (q (q (q (q (q (q (w 0x5060f9837300ca 0xe940cfc58104d5 0x209406e869d06da 0x1dc03780cd1326) (w 0x222c14f86150c2e 0x187419d81410bfa 0x162c019819e81bb 0xbda0a0c1f30b36)) (q (w 0x2aec1c682ef0232 0x185c03b806f0282 0x46630a861d0766 0x3e43c6844300f1) (w 0x70c006897b0232 0x188423b826f0016 0xf5c38d84bb01ba 0xf6c3e7813f0c4e))) (q (q (w 0xf043fb400d87ba 0x10c3f58aed14c2 0xc8c10f820b0016 0x137430c84d90c4a) (w 0xf7431383d7001a 0xaac0de82ac801b 0x135c30e80c908b2 0xe3404283391336)) (q (w 0x137431286190d76 0x189c1eb850909b2 0x1f74006861b07ba 0x60c00e404387b6) (w 0x1f441e6807b02ea 0x284392811305b6 0x1afc29087af0016 0xd341a585731336)))) (q (q (q (w 0x1aec1c6833d068e 0x136426e86250c32 0xf7431383d70f9e 0xb8c1ed87dd001a) (w 0x187200ec0430c52 0xf74313801d0272 0x10e1ee813e803b 0xd9450f8b9b0dfd)) (q (w 0xaa4067875880f3 0xa1c14f86150bfa 0x1ec563861680f7 0x7cc03c84530296) (w 0x3430d83d7037a 0x1c6c00e86210676 0x10e021861d07b6 0x48a03cc0830bf9))) (q (q (w 0xaac0ff82e715ea 0xdcc26e86190362 0x21e430a80830bfa 0xcec0218629091a) (w 0x3430d801d0c42 0x27da006c3dd0c4e 0x1d200ec00d01e2 0x1f400e8149000e)) (q (w 0x740a48a330f1a 0x230a00ec78d001a 0x742fe8169113e 0x18940978450803b) (w 0x104060861909c2 0x3d400681450286 0x24ec3144043803a 0x1d5409785d70f86))))) (q (q (q (q (w 0x138446488710c4a 0xdcc30e81f30c32 0x6742d2887080f7 0x10409e837300f6) (w 0x3d430e81f300ba 0x8240f4407b8296 0x14fc356858500fb 0x7cc1b9807f0a7a)) (q (w 0x12c03286190c3a 0x1cc403e40498092 0x1941af85a50b12 0x7cc024833906e6) (w 0x1882024c6190c3a 0x1f041b980650b8a 0x138412486250b4a 0x6ec023861903e6))) (q (q (w 0x52c03d8a370092 0x3d440285fd0086 0x1874006801d000a 0x10e2d581d8803b) (w 0x18940f982190c52 0x187400684e11192 0x12630c801d0c36 0x12e00984171245)) (q (w 0x17a203dcad50fb9 0xffc22783650902 0x267438483f312ce 0x7fc4d482a90b02) (w 0x52c1c186210c2a 0x32407b80e30bfa 0x1b740bc81470792 0x186c30e80490182)))) (q (q (q (w 0x1260068009003a 0x21c40a5819d0b49 0xaca03ec0c10286 0x36c310407f8f82) (w 0xdcc03e861900fe 0x1c401e85fd10ee 0x34024805d0082 0x7600e861b0c3a)) (q (w 0x7c0a1816900e9 0x52400e878d001a 0x27da024c01d0f1a 0x743c683c90152) (w 0x114200ec049001a 0x642284049885a 0x74006814b00ee 0xc4108800280fb))) (q (q (w 0x25fc001c28b001e 0x3e065883316c6 0xd942a28473145d 0x642fe844f03fe) (w 0x15d400786150106 0xaac57085810d3a 0x187400683b30c52 0x189c270801d0c2e)) (q (w 0x3e312807d09b2 0x18740ff87bb093d 0x28603085e08063 0x17f422783650062) (w 0x1874041842d05b2 0x62403e801d0c2e 0xc6006891912a2 0x20cc5b180030511)))))) (q (q (q (q (q (w 0x2b842c0869d0aea 0xc430a82a90196 0x1864313807d001e 0x18741d984e109b2) (w 0x186c312801d0c2e 0x185c0a980788007 0x3e30e801d00ee 0x1a22018c4290095)) (q (w 0x178430785810d5a 0x287c2fe89d500c2 0x189c018844f06ca 0xc007804305be) (w 0x3400e86170c36 0x202a018c61d03e6 0x2ca459d8621015e 0x18a448585810d3a))) (q (q (w 0x185c30e81f30062 0xc007861b003a 0x294c2a64003801a 0xffc428400f8262) (w 0x3a018c6290c42 0x1dc18883cb015e 0x34018841d0fba 0x18a41ff801d0c2e)) (q (w 0x18a41ff8252801f 0x7430e841d00ee 0x136411f86268063 0x25dc21388d1064e) (w 0xc431080cd0c2a 0x7430b800d0c4a 0xce40264031801e 0x202c3e0830d015e)))) (q (q (q (w 0x1dc06686210e3e 0x32400e86170c2a 0x1074009404b801a 0x3c018804b009b) (w 0xae40268614801f 0x64314861d001e 0x18a400782b90c2a 0x10a4142400f8c3a)) (q (w 0x4c007841b0e36 0x233a007c00f0836 0xc6006800f03b2 0x164290884b13f9) (w 0x18e450f8175059a 0xc00e8031043e 0x3c0068451089e 0x148442584968063))) (q (q (w 0x7450f8175059a 0x3c0068451089e 0x2f7a001c00300b6 0xc4312800f1176) (w 0x2ae40018309060e 0x2843e140038062 0x7cc2f4403183fe 0x17f404186150572)) (q (w 0xd940a5848d0062 0x185c30e844f08a2 0x3c0018629003a 0xbe43104003801a) (w 0x7609f8002801f 0x151c0d482350311 0x952018c2c3020e 0x21444c893b1096))))) (q (q (q (q (w 0xacc20d80128097 0x186400680310096 0xc600e8003010a 0x120a025c3f10005) (w 0x202c50e89e305e2 0x21400687dd071a 0x12c001816b003a 0x4a026c04b0026)) (q (w 0x9e42b6405980f6 0x151c02c895b0656 0x3402684550ff2 0xc6018801d0006) (w 0x534310889d1245 0x17f430b804b145a 0x113c0b9816b0c2a 0x740188451073e))) (q (q (w 0x3a00ec003001a 0xc343ad83c70e3e 0x32c43788730a9a 0x185431485fd0c2e) (w 0x24ec0a5817302d6 0x3402c8451073e 0x7430d8003010a 0x21430c82b306ca)) (q (w 0x4bc159400f8006 0xf1c05280c501fe 0x21cc19c830d0796 0xdcc03180cb104a) (w 0x5ac30a85fd0c2e 0x115429d814b02e6 0x1864006800f089e 0x7430d8003010a)))) (q (q (q (w 0xc04286191192 0x39416686b0801b 0x186404f89dc801f 0x5745c1814b131e) (w 0x7638e862305c6 0x1872018c9a50c49 0x52c4d5801d027e 0xbf2025c01d0c3a)) (q (w 0x23240a58ba50b66 0x185c04286190096 0x7430e814b013e 0x2e94464404b8c46) (w 0x12c16982cf0312 0x7430e80850c32 0x2c020807e8097 0xc4c3a9889501ce))) (q (q (w 0x21430c804b13ca 0x1060a5801d0c3a 0x22c444f87530015 0x52c0208b8d156a) (w 0xf3c21c40418c46 0x23241b784411146 0x1c243b685b70bde 0xfc40098a290b5a)) (q (w 0x188420380850c32 0x1c40a280c90c46 0xeaa025c89f0016 0x33c02e836f0676) (w 0x26b405c861b028e 0x18545c684070096 0x188c00e861d0296 0x2c32025c0410c42))))))) (q (q (q (q (q (q (w 0x1842026cba510fe 0x3430f405980c6 0x18e25b862480c3 0x189203cc2c30779) (w 0x117c554407b81d2 0x3ca03ec6250e96 0x1fe0b98953165a 0x28631284c30355)) (q (w 0x182052c4cb16d5 0x1bd431240c58166 0x3a6009885881bb 0x279200ec01d0c39) (w 0x10fc0a58b8d009a 0x41e4e0865e81ff 0x44e06c82ab0511 0x189208cc38d0c49))) (q (q (w 0x12cc3124123898e 0x4e6251845c825f 0x89a09ec4ad0c49 0x130c312413f8946) (w 0x5361c586248283 0x18920a9c3930c49 0x1314312415d8722 0x67e11086248307)) (q (w 0x1d120d4c4a30ce5 0x1f0431241ab8946 0x76e42c86248397 0x1892101c7f70c49) (w 0xb7c312420990ba 0x86e44e86248423 0x234210fc4a30f61 0x128c47f42218946)))) (q (q (q (w 0x89e4908624844b 0x189211ac4a311d9 0x1e5431240eb81d6 0x8fe25188fc8473) (w 0x241a123c9d30c49 0x1d2c31242498946 0x986540862484ab 0x2522135c8f30c49)) (q (w 0x128c19a426f8946 0xa16576862484f3 0x1892156caa90c49 0x110c31242b195a6) (w 0xae634786248567 0x14aa162cb070c49 0xc5c31242cd8946 0xb4631c8624859f))) (q (q (w 0x189216cc31d0c49 0x128c55f42dd8e2e 0x4e009862485bf 0x1892171c8a10c49) (w 0x248c31242e78d76 0xbde46e862485df 0x2c620f2c1e50c49 0x1ff431242f98946)) (q (w 0xc46251834085ff 0x189218bcb3d0c49 0x1d7431242d785ae 0xc861d38624863b) (w 0x1892191c9290c49 0x2244312432786ae 0x88e11186248657 0x1e8212cc2590c49))))) (q (q (q (q (w 0x128c4a2432f8946 0xa4e1498624866b 0xe62105c20b0c49 0x774312433d8946) (w 0x90e121862483bb 0x18920e9c1d30c49 0xa6c312415582aa 0x14602886248537)) (q (w 0x18920ecc1d90c49 0x41431241218242 0xd062128624820b 0x189200cc4a30031) (w 0x29431240438086 0x3a60748624814b 0x77a1a3c31b06b9 0x44424f434b8706))) (q (q (w 0xd361b7883a8223 0xd5e18583530135 0x1bca053c0a7025d 0x19406d412f81ce) (w 0x3ae075838686b7 0x160a097c165025d 0x21455b435d916a 0xb7405182b286f3)) (q (w 0x187a018c2390062 0x1f1c33b40a39206 0xffc51042399266 0x10142468b3e85bb) (w 0x8e4499865e86f7 0x197c22586768473 0x2bda1bfc6310ce2 0xe061ba87c30b7a)))) (q (q (q (w 0x1fe21c3c6d10c41 0x107c45d438982e2 0xe3623582028717 0x4ca1c8c43d103d) (w 0x27a033c06701ae 0xd0c1f240d782c2 0xd457c434384e6 0x20c404880170636)) (q (w 0x1bc4ed86b5038a 0x1aa4099401786de 0xe3c05d89be806b 0xe4e0398148871f) (w 0x1f8a1ccc0f9017e 0x11ec15643a582c2 0x1c1398a0c874f 0x38605b80e10012))) (q (q (w 0x1122139c8190f9d 0x24221d5c5a5018e 0x114a1e1c4050dfa 0x1c321ebca410852) (w 0x4b40ea43db8862 0xf9604287e883ab 0x9fa01bc009006d 0x94c335427f825a)) (q (w 0x25c430142538cbe 0x1cb44be873287e3 0x19721f9c61f09c6 0xfc6329865107e2) (w 0x210a20fc11907f1 0x79a212c215178e 0x9720f8c1f100ca 0x9863a4826104b2)))))) (q (q (q (q (q (w 0xe82092c1190249 0x4a21d0ca27091a 0xc7c25f412986de 0xbac1768a45045a) (w 0x1702213c5810b6e 0xdbc1b0442982be 0x19bc06c865e8863 0x1b4405a86a68873)) (q (w 0x21416f40b580ce 0xc4c35e83fc8887 0x1d4c08c80e7112a 0x4861ec81208627) (w 0x52c0a38a5f0f19 0x186407f88c888af 0x12c55a40ff810a 0xf401b404b887e))) (q (q (w 0x7c0c4800b05a6 0x52c22b8a070a8e 0xf607f804b130e 0x11042db870907dd) (w 0x45c1ed862113ce 0x50c1c182fb0192 0x2c3c687bf107a 0x240c056887d00ae)) (q (w 0x261c01e83cf07b2 0x10fc02083790026 0x17f4503845706e2 0x3fc0a5804b013e) (w 0xf604286191192 0x2a020c00d0c45 0xa0c4d689f90fe6 0x9cc228404b913e)))) (q (q (q (w 0xf601e804080af 0xf3204fc15d014d 0x36a053c3cb066a 0x3400e40ff86e6) (w 0x11b4031403d807a 0x6bc016406393fe 0x25da045c0870116 0x1f3c2288013046a)) (q (w 0x6be1bb87ce822f 0x3b208bc1171481 0xc1c17740ed8202 0xda11ac90300a2) (w 0xde0b1898101c6 0xbd20acc1a302b1 0xa5418e40fd81fa 0xa9c17541a383b2))) (q (q (w 0x8041dd842484e7 0x1ec17e4201825a 0x1aac341407b85aa 0x194406f862c8507) (w 0xa5641b866481bf 0x36a169c03d0599 0x2b04037836f03e6 0x12fa16acacb0c42)) (q (w 0xa943b688e10636 0x10242a78035054e 0x1b440ff837310e6 0xd606c80590c22) (w 0xaa402cca4d15c1 0xb3401a80830c76 0x188416a8acb09b2 0x14e0b78052806b))))) (q (q (q (q (w 0xd630e82d30069 0x5be1b784270941 0x186c0ffc2450789 0xbee02f865a85ab) (w 0x13dc1f684350b29 0x100420184f307aa 0x1a9c38186b30d3a 0x25408d431b81b2)) (q (w 0x16dc0ef8a4506d6 0x2562a6869d0eb6 0x1a6415285a10465 0xc34049808f03ee) (w 0xf2c45f80b50b2a 0x13bc27584f307aa 0xc6c05784dd079e 0xdbc0ab84030802))) (q (q (w 0x1c241a583cc811f 0x29141a685b7061a 0x55c2018095011e 0xbec18d80af0676) (w 0x19543698b7906de 0xd431082d50e8e 0x91401a83c4811f 0x14c30540358c36)) (q (w 0x754278868713ae 0xe5c2f082a30556 0x6f40af87990dce 0x198c34281f300de) (w 0x18ea01ac08f006a 0x16040418269029e 0x233a041c6550d3a 0x1e7c1454035806a)))) (q (q (q (w 0x24e001861e811f 0xd601a81b10ce9 0xd404ac03d0d85 0x2d60f98690806b) (w 0x111a08dc03d0ca9 0x5ba0a7c3670822 0x55e2c082730bae 0x2b842c08575011d)) (q (w 0x23e33480cb0552 0x3aa065c06f0251 0x32a0b7c1190846 0xd45cb80cb8232) (w 0xaca0efc62717be 0x1b9c2a880af0192 0x4040de81f302a2 0xd430d81df025a))) (q (q (w 0x40609689f117be 0x6c2058c0b10269 0x40608086750202 0x1a4c147848b043d) (w 0xaac15280c90222 0x1e6437385e1054e 0x7cc1cb801902be 0x23c3cf863b00de)) (q (w 0xd426c82cd0cd2 0xa0200cc1b10202 0x205416d80bb0526 0x5bc3d7852107d2) (w 0x207c2b98781123e 0x1b0c20d8119083e 0x4b401a80190202 0x10643e282ee811f)))))))) (q (q (q (q (q (q (w 0x1b8412f4151882e 0x20440cf809f0526 0x107c3c080eb07d2 0x4642b9815105c6) (w 0x160435680b4813f 0x198439482ab15c2 0x64080808f013e 0x660d8812d006a)) (q (w 0xf9c024408f85a6 0x107401e814b1002 0x22f44d3404980ee 0x123403781f30b9a) (w 0x107439486610556 0x10741718049007a 0x40400c808f00ee 0x660d8812d006a))) (q (q (w 0x314098404985be 0x32444986110106 0x544173841f0672 0x19545bc827d0c32) (w 0xd402480190202 0x6600c811b0c3a 0x1a2a01ac35d05d1 0xdbc02040498252)) (q (w 0x99419440838452 0xc3411084cd0a06 0x2ca42a785a106c2 0x23e310806f0c36) (w 0xc3408f856f0b49 0x13fc13284cd0442 0x23e04784730a0e 0x17040f9806f02bd)))) (q (q (q (w 0x3b204fc3cf0d5e 0x4b4047809f0506 0x20e00c80830452 0x1a0c34682ab00b1) (w 0x7ec176408f8cca 0x2ca434e8156813f 0x186c31084e703e6 0x20e00c8083011e)) (q (w 0x4c16282a300b1 0x187c2d080c680b3 0x1bc02c854f1062 0x188430d80d91652) (w 0x69202cc62306de 0x15742db845b0bf6 0x101400d8555088e 0x64273812d0cd6))) (q (q (w 0x22da00dc1ff048a 0x4c205ac303063e 0xee403586cf01a2 0x2d42aa83ab07a2) (w 0x1abc223814f081e 0x162434e876d0df2 0x2b842c085850b0e 0x6c33186870556)) (q (w 0x139c122808f06de 0x6e00c808300b2 0x722047c267013d 0x14942e3818102fa) (w 0x27e069822f12ea 0xa52035c06b0161 0x19c047806b013e 0x1b14384876d0be2))))) (q (q (q (q (w 0x16dc2dd85b90b12 0x194420284470b82 0x92c58040678cd6 0x19c30c86290786) (w 0x188402c836f09ce 0x19e00d80190106 0x44a035c44d0d4d 0x92c12789090dda)) (q (w 0xa0c346865900d6 0x6c03386650d06 0x6e00c808300b2 0x170436280990269) (w 0x178202cc5b70eaa 0xf7c487406782be 0x7cc03384a080d7 0x154c1e4406780de))) (q (q (w 0x7141b083cf0b4a 0xdbc033408386de 0xf3c486406788e6 0x170408f8a45061a) (w 0xdbc0f9815f0b4a 0x64033813900de 0x89c0d140678452 0xc1c1ef82ee811f)) (q (w 0x17041d54099860a 0x1bc1b781f302be 0x6c03380cb0c3e 0xe2408b401b8c46) (w 0xbe062802f02e2 0x224c308817300ad 0x13745b3833b1722 0x195422180850026)))) (q (q (q (w 0x15e0428619010a 0x5cc22881030fb9 0xc84449861080cf 0xfe41fb80c90672) (w 0x9f432a811902a2 0x15e02b8443010a 0xa32017c3dd005d 0x1bc0f5824d037a)) (q (w 0x11440b9839f03aa 0x153438883dd0026 0x187c017854f0ad2 0x27e02b837909c6) (w 0x198c33588830c5d 0xe7c2a6875b013e 0xf74009802f0086 0xde402b84e30c3e))) (q (q (w 0x8d2017c0850c32 0x277c04fc1190436 0x13840178057010a 0x352017c0850c32) (w 0xa34553820f055e 0x9340c7818d0456 0x153c36687110b42 0x2cec03781bd0a9a)) (q (w 0x7742194057805e 0x9ea058c141058a 0x15ac29b85a30862 0xc34096806f0f2e) (w 0x66205ac0af0796 0x188c31480d9080a 0x94405a83cf0c42 0x4c058802f00ae)))))) (q (q (q (q (q (w 0xea446489dd0c36 0x12202bc3a909c2 0x1bc13e86550232 0x15c270802f010a) (w 0xc3404186228093 0x2cc30f8119079a 0x15c037802f015e 0x84c346408389c2)) (q (w 0x23c22c81290cca 0x187c3da81190062 0x20c09a84e30a9a 0x15c042802f00de) (w 0xbe1d484e10092 0x1864018c03d13b9 0xbe042802f0093 0x15e03386df01e5))) (q (q (w 0x11cc033c30d05f1 0x7a44eb810f0316 0x114c400837c8107 0x2ce01786168163) (w 0x95416b80ab07c9 0x181457b866a8157 0x33c2be40b58cc6 0x7b41c040c58c5a)) (q (w 0x32e0fa8380818f 0x294464807b0141 0x1ec50540a189c2 0x1ee055814108be) (w 0x134055c64b0c01 0xdbc327844b0c56 0xe42067c02f0c82 0x4841898119020a)))) (q (q (q (w 0x138446480cf13ba 0x31c17e40cf8142 0x29dc02682a30c02 0x191c23f83630c9e) (w 0x114474404d805e 0x19ac063c78d0016 0x1812068c4e30c3e 0x31c065c6630196)) (q (w 0xdc06884e30c3e 0x114065866a806f 0x35c4c3803712ae 0xde271861f140e) (w 0x1db42f888a30055 0x16dc2dd85b90e12 0xdc3cd836f1442 0x28406788c9009a))) (q (q (w 0xae04286190c46 0xde12a8b1705ad 0xedc1aa84e30145 0xc7450582f103ba) (w 0x50401b845f055a 0x23240158085014a 0x192c2ff404d89c2 0xc02050c62f0c7a)) (q (w 0x1ef40fe81f90576 0x17c445b87c30f4e 0x111c2dd85b90eda 0x1814246841306ea) (w 0x3dc09240a38cd6 0x2c14b81150d0e 0x23e417b80c30896 0x139c05080a3008a))))) (w 0x59c0b184e30c3e 0x2324026802b0166 0x15c62309c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34457743432180413594066958),(1,15101255872),(6,1843415),(7,1139513520800653469),(8,11143157508501051621416),(9,121510666362994),(11,3874253153027144024095),(12,136352328269855),(13,8265006138409277980703),(14,15033958433),(15,118761685377159),(18,1121499123834839191),(19,136904365760681),(20,1013428676904345745),(21,1008912431885770784),(23,12953534495),(24,450593),(25,1860211499453382687),(26,37783211994006760236449824),(27,76473745587089785239273586),(30,1761313),(32,1761376),(33,1139547610023657586),(34,977368534273679392),(36,1490977),(37,67707778840632030810742880),(39,8265006121920630620221),(40,9187446938089654124658),(41,1139534413400613009),(42,1013410532143898771),(43,9187491979032991629457),(44,106695673542748769691623438),(45,1139534413333717165),(47,35737819152415),(48,1843286),(49,519994967311695602942043381874),(51,127554489835591),(53,1121523865732440265),(59,105563720744993),(60,1139516821147631788),(61,9335174003719604011122),(62,1139547607271882866),(63,1139547610023469201),(64,26901551294266455890206734),(65,111233499189737434659299342),(66,1581239),(69,62871522038245865408266374),(71,1139547609620996210),(73,15101067350),(74,2031649),(76,1121516718168547442),(77,66498742218955219549765772),(78,66498742345067554189582476),(79,1121520016971980914),(83,8043748798918967836787),(85,711647914350829598),(88,1013430876128936080),(90,871585958027161600006392594464),(97,15033565265),(98,76169041953176593795342390),(107,118208171581585),(109,409871550515642382),(110,1139547609016713330),(111,56221765929553354757160992),(112,100615985537171),(116,9335174027361251942514),(119,8080516178031825715357),(125,1139531114798833811),(126,9335038892432046751883),(127,409860004905099278),(131,9298140903433980575808),(133,10588994084000791658528),(134,968376736571383955),(135,183623139598350),(136,111225603109543673692815404),(140,120410953375858),(145,136905640812658),(147,1121520013012082833),(148,8080619713534993096718),(149,1139534415481356442),(151,123709756268701),(155,136904298438801),(156,1859699),(158,124808731189362),(159,819754100241612915),(160,139104933027954),(166,120410819158130),(169,120410684416114),(170,846779546565181554),(171,124523787075769397229781024),(172,166030081343529),(173,968375087236645023),(174,118211661160562),(175,15975173128198677585934),(182,544988886595018784),(187,136349106503695),(188,8302003207705168330897),(191,34456784205994930714624048),(193,136905641074802),(202,91276002552951875981115434),(206,130872972157190267312799758),(207,100617327632498),(209,1139547609621004402),(212,117660630016064),(213,136352327688256),(215,1013429227600093329),(216,1499200),(218,15638143161),(219,15637487750),(220,136903694680231),(229,986406529451376754),(230,114857251031329094979526716),(231,623987673119901088177629610016),(233,7121289991996908454002),(235,990912328102273183),(236,1139547609688113266),(237,1139547610761887858),(238,1139547609687761010),(240,10552240204141474078734),(241,166030618214438),(242,842257801975742578),(248,166030618214417),(256,623987673119747945443830784014),(257,842273746773524594),(258,12886384817),(260,1121511768218574962),(261,102816619323506),(264,139103322153074),(266,138553095848011),(267,1121499123901980838),(268,562985691509088304),(272,8043753311868605218931),(273,842273745968218226),(274,837770146676269171),(276,1753203),(277,12323560071504010903566),(284,1135012671697158205),(287,6863013045421294633075),(288,513464784553852934),(289,9335174018562608398450),(291,9335174021861613166706),(292,9298280537015010918515),(297,76169411023166054727106592),(298,1139547610090455154),(299,162179173138438),(300,6936818045460558168178),(304,846779546632380530),(308,136352328237113),(309,842274297670320242),(310,292766963946749969),(311,9335169497370795016307),(314,67705675501927828115767328),(316,1135044008248418419),(319,7084198265742701092890),(322,1098993770350174322),(323,1013424278790725789),(328,9187446939189165613191),(331,436899195593687069),(333,869297544567668850),(335,1013430876665798801),(342,1139547610493157490),(344,1049459124130234482),(345,986406526230118514),(346,202317388062785),(348,134152969150578),(352,9187302806955639324810),(354,1139547609687883890),(357,105563720646689),(358,16644751475),(359,55617339931267281823285362),(360,1139528917520367730),(364,7932942225441410867314),(366,193528878342176),(367,16644489331),(370,1139534415279677585),(377,5111721883151362353668155370635280),(378,9334894775043940892811),(380,127556637737075),(383,842273747041992818),(385,216059672625224),(391,68010046756607893960867854),(392,8080637759277235257459),(395,76473745587107379573063794),(396,1013430326440222859),(398,1139547610493419634),(401,846779546565034098),(402,9334894775043940933771),(403,9335174025711581618290),(404,468418346074177568),(405,1032495794575179479080858001434),(406,138553498378336),(407,6899902032168378056819),(408,9187577550176570228920),(409,981871590654828571),(410,981904029939548275),(411,202317387800593),(414,1103501769634365555),(415,1139513522344116371),(416,8338910223695779127410),(417,100615985537169),(419,1504260006009765961),(420,193528609906720),(427,544757698065646727009542578330),(429,409871550515642385),(445,563003285842698272),(447,623989486730117557385377087520),(450,1121502422705283248),(451,10552519427318371049486),(453,9335174018015067472072),(454,1022419932032450674),(455,986406528176308371),(457,716157013214765191),(460,8080642281019676958855),(461,1585335794821455904),(464,65893320069430173797433358),(466,968374535870193809),(467,1139547607271809138),(468,1581110),(470,139104932561077),(471,1134951090522292238),(472,1753281),(474,1657393388859170833),(475,1139547610761625714),(478,103366643826860),(479,10551929462364255281166),(489,136354474958935),(491,1139534415212970144),(504,623979815102181690471885488160),(505,623986464415568535110386581536),(506,1117015863561740384),(517,202317387923521),(518,75263934170622935413432353),(522,37480131907821365445066780),(527,990912328974418034),(528,76473561092630749182853276),(532,13023694076405149327374),(533,436897546729095200),(535,106115422740637),(539,1121517267923894353),(540,8043645209524696244251),(541,486442090432528416),(579,1013430875927601309),(594,63145348291007673556275872826944610333),(597,202318528774209),(626,1837534626315943990),(628,7932924198398517723270),(659,100615985488010),(665,563003284097818656),(680,136354475982944),(687,2398346971950981890080),(689,3350823),(692,3481903),(697,118211594346631),(698,3383611),(699,2580783),(708,3547457),(720,3481935),(738,183624549400590),(741,2974017),(749,139103053766856),(755,14161502355),(756,3984857043629607616544),(760,3416445),(761,136904298930380),(805,8389091345),(816,136353804664890),(819,968376736504135827),(842,123154966773809),(843,12886081585),(846,3383583),(847,19647258394216945615552526),(849,120410617364618),(854,3383599),(860,1013397337870090382),(866,3547423),(869,175926222979104),(874,166030215610382),(875,11142671176915900153870),(878,968374535870169230),(885,139104596893867),(888,8154325639884241059904),(892,3514721),(895,360328655341436942),(900,3383643),(901,9298023790046486437952),(909,139103322218696),(913,292764764655058958),(914,120407194820742),(916,138555109851260),(918,117660630564928),(919,117659959279646),(920,3547439),(922,139100906021032),(924,172635338539067),(925,1139516821147631770),(927,986388934446801041),(929,102815008776326),(932,102816619585650),(936,2398346971950713405454),(938,3383631),(950,3481969),(951,1135030266030686301),(952,199019993980987),(956,2398328957552203923470),(960,120960977617035),(961,124829708428945092982038570),(963,986406530055766216),(964,66499000721098818089771142),(965,7932816108707785031814),(969,102816283836554),(972,2398346971950981840910),(974,7932924208843878195342),(975,136351925076011),(977,111611907031174),(980,990912328974688403),(988,990912328303599755),(990,208915598639164),(993,202318528774192),(1003,100616455241779),(1004,105565599039531),(1006,123709890977992),(1007,136903694032953),(1010,1842040971433844776),(1011,139104597278924),(1014,136355885326525),(1017,720663361889640587),(1026,1013397337668722827),(1033,120410617782426),(1044,986391685037965471),(1048,29319698112917294823981070),(1050,851280946431066278),(1055,202317388120129),(1058,105562780467215),(1059,1121520017039089872),(1063,136901614297260),(1080,100953275899622720009322576),(1084,4612172457219889520669),(1085,100616522317962),(1086,8117288055794293702795),(1088,842273747646120104),(1094,11544125583),(1099,85771571175457),(1103,968361891486376071),(1109,87420973490319),(1110,4427691501835755520040),(1115,202318528970832),(1119,3837283091039662768160),(1123,12323893262000872570952),(1124,2031671),(1126,208915598835804),(1127,2031798),(1129,828762947421618314),(1130,157240296472607),(1132,4427691495237074911272),(1141,828762947421692051),(1148,118761685508231),(1152,136903627710614),(1154,118761685704839),(1157,11806479192865622065184),(1161,842273746773524627),(1176,1121530463204868153),(1180,121510599155912),(1184,1013430876934512799),(1185,486445940870938656),(1187,136905573720233),(1190,824246703410520199),(1193,1139547610023592096),(1195,136903694753961),(1205,309514329630138468605683433504),(1211,123709890822301),(1212,1013428677374443677),(1217,981904030141407378),(1226,1139531116342476954),(1228,468418344933179406),(1230,19647258443765338347929626),(1231,12766281925968196763674),(1238,968376734960574611),(1249,1139531115805270173),(1251,824246153319137418),(1255,1139531665762648237),(1258,10604380175),(1262,1753143),(1263,1753270),(1270,105563719991311),(1271,986391134678106271),(1272,123158188507169),(1273,562999986569478158),(1277,995415378779332754),(1292,9298172442926029996188),(1295,123709286916241),(1296,193520556802080),(1299,119857371242526),(1302,14295900304),(1304,136354475982937),(1310,12323560027517237338186),(1311,4427691501835755520039),(1314,193520556769312),(1320,101167351849095),(1324,7121168378859754864656),(1326,828762947488833683),(1327,720663362090942603),(1333,972895729294131338),(1340,990912328102273181),(1341,6899906535768945041562),(1349,136903225057464),(1353,86871082672158),(1355,968375087236694151),(1363,172627352576050),(1365,123159932829771),(1369,102266795638827),(1371,1491059),(1388,183623408467999),(1392,175926223011872),(1393,1621361843598065703),(1407,1013428677642551441),(1417,1121520016233332893),(1426,103916131229862),(1429,1121520016837714065),(1433,76169411027718040785748122),(1434,100955857867288848145571854),(1437,157232310509590),(1439,486442092244508704),(1441,436899745752350752),(1461,139104597057717),(1463,76169189473079387987509262),(1482,136353804320784),(1484,136354073329754),(1489,1288131758613823520),(1495,136353804419100),(1504,118211594215574),(1513,136349106462736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13633484a50d25 0x2861ee80131281 0x28e54989d50dad 0xaa052c03d0c3d) (w 0xae04286190062 0x191c39784e1011d 0x2144ea8a9301b6 0x18041b986411192)) (q (w 0x138403d40b3805e 0xac03f80b302d6 0x15c055407b9192 0x18ac09380aa80af) (w 0x15c3238a2710f2 0x296202bc64f091a 0x190432780570c96 0xac03d843f005e))) (q (q (w 0x27c4ee402f9192 0x15e01588c909c2 0x232427080a113b9 0xea402b802b005e) (w 0xac00c86168057 0xbe015861c8033 0xb2a02bc02b0039 0x1de0a58077024e)) (q (w 0xe2a033c18b00cd 0x6bc1eb407b860e 0x44203fc16905ca 0xeb2055c48d056e) (w 0x91412a8037046e 0xb740ed403789c2 0x10ec2c3848b0df2 0x122c59f40b395c2)))) (q (q (q (w 0xa8c16283b707fe 0x12041af40b38166 0x7c419b806506e6 0x32e015801a818f) (w 0x1cb4418808f0871 0xf3c065836f13da 0xac096845f063a 0x13844648037048a)) (q (w 0x19c40de82748197 0x117c15682650196 0x186c270802b025a 0x192201bc8c9006e) (w 0x4a065c6430166 0x11430f81d90346 0xac01b80cb09c6 0xc446484e10c36))) (q (q (w 0x186c0f982190c52 0x138c0304031805e 0x10e44f6830e806f 0x11601586430cde) (w 0xc2030c0c70c25 0xde30c8031806e 0x1ea065c3b50c15 0xdd41f8407b8612)) (q (w 0x33e018802b0c06 0x292068c02b0fb1 0x8b405540a589be 0x260c4fd81d88157) (w 0x67c0a980dc81a7 0xac00d861681ab 0x19c1b0401b805e 0x464094406783d2))))) (q (q (q (q (w 0x1ae23c806a81b3 0x37a00bc0171285 0xc432e80cf01ae 0x1e7413140cf8036) (w 0x79c0c5805d047e 0x55c356879f03c6 0x13640d5866903e6 0xdc00d80c10056)) (q (w 0x37e3c4899481af 0x3ae39285db0dba 0xd0c34b88450dfd 0x19bc14b833b0c62) (w 0xdbc32f80d101d6 0x3ae06089010056 0xdfc32583430c0d 0xdbc11280eb0cee))) (q (q (w 0xdc00d802b0cbe 0x176c06f40eb81ae 0xd14286841481bf 0x127c0408109073a) (w 0x5ec3a88449088e 0x22ac0c580c316de 0x50c1f5802b047e 0x1740ce85e10b82)) (q (w 0x240439286dd01be 0x7cc00d82250182 0xe3c06b803701d6 0xdc00d82250e4a) (w 0x8fc23780a68103 0xf3c21540d78182 0x23ac05482650792 0xd2443840a98182)))) (q (q (q (w 0x6742d285c101bf 0xdbc05486dd00ba 0x2a60f980c101ae 0x2b842c386f91441) (w 0x35e015876f0472 0xdc07580810151 0x20631182290036 0x2a61d383310485)) (q (w 0x46415985730e49 0x5640d0832881d7 0x158c356801103c6 0x19a4272879f02ae) (w 0xbc0f9836f02da 0x461d980810062 0x33a075c0c101d5 0x20401780110166))) (q (q (w 0x2d44b580ca819f 0x16942e085e10456 0xe941798065033a 0x3ac1b780b301ae) (w 0xbc0f980cf0182 0x20400d802b0022 0xa9c0de81948023 0x16243988ae1045a)) (q (w 0x10ac522861b0b82 0x4430f803107a6 0x18a2008c02f03e6 0x4430d80b30a66) (w 0x463118081005e 0x7cc48585cb0ee1 0x15d439c825a8037 0x157c2c082650316)))))) (q (q (q (q (q (w 0x6f40f98ae102fe 0x114c18483568103 0x107407380b1090e 0x5a439f40b182ca) (w 0x6742d2835e8167 0x7cc302837300ca 0x31e0638604816b 0x2cc1d2804d0c75)) (q (w 0x2f4c0bb8082809b 0x1c242f8876d009a 0x161435685750eaa 0x1a4c48585810b06) (w 0x19a416681f3006e 0x270c31d404d89b2 0x36c15483390d0a 0x5dc1b9826d0dfe))) (q (q (w 0x13403f879f17a6 0x7cc26c82cd0cd2 0x57403183cc809b 0x5a4031c179033e) (w 0x304331833b016a 0x1fe01b866101d6 0x18e0b480c100c5 0xa8c1548053175d)) (q (w 0x2e6400d80810e52 0xdc01880b300c6 0x64017804d00fe 0x1f5c144401b8022) (w 0x18d41b9835a80a7 0xc404082a90bfe 0x4f4238406383e6 0x842b981b504c6)))) (q (q (q (w 0x13a40ad801f0046 0x18c07081650d72 0x7e00880eb0182 0x1a1415480b1175d) (w 0xdcc03280db0102 0x7c30f8b9509b6 0x7cc026807f0036 0x440188037005e)) (q (w 0x6f44ce40198032 0x1f7c250401b83e6 0x7e2c085d70d96 0x4401584df0125) (w 0x7c01986168043 0x11442381f306ca 0xf7404f84e50026 0x6427380310766))) (q (q (w 0x782019c0210022 0x1a745d1404580de 0x8e40178ae10b02 0x64010802b0086) (w 0xb1411c404d8022 0x902031c02b0546 0x2a9c4ce8783012e 0x1b5c034806d037a)) (q (w 0x1ab42ba861b008a 0x7cc57085810d3a 0xf8c3ee8063005e 0x4400c8137009a) (w 0xce41fd40458042 0x192c37f80c90de2 0x181c068837304fe 0x4421f865f0c86))))) (q (q (q (q (w 0x2754015869707d6 0x1d5459a80a280d3 0x187c00f869d0d5a 0x275401586970066) (w 0x1b600c804500d2 0x1154227841d02e9 0x44015806d06ca 0x1694087406d808a)) (q (w 0x1fe1df85fd02be 0x242c15182c500c1 0x15a42d0858115c2 0x1fc2a7869d0eda) (w 0x185c03fc9d50c36 0x1a403683e30fba 0x187c01580450d2e 0x4400c80210066))) (q (q (w 0x27b4000866e808b 0xc4015865f0c86 0x8e438d80628003 0xccc00d40638056) (w 0x1341f180630c36 0x640228001026e 0xe1a00dc0210022 0x27540f9861b0216)) (q (w 0x10c0e783a1009b 0x11400081f30062 0x275401080110032 0x3fc30040698036) (w 0x1b64ea86410c8e 0x1fc026871b0401 0x275403483e300da 0x11400081f30036)))) (q (q (q (w 0x4401080330c3e 0x1f7422840018032 0xa7a00dc1690052 0x6c1f083e30fba) (w 0x99423988be8037 0xd940f9850309fe 0x2bfc22a81070306 0x4dc0b4802b0086)) (q (w 0x8400c80010036 0x31432b40298022 0x1c6c12981070102 0xf8c14f806307fe) (w 0x4dc00d802907c2 0x4400c80310056 0xfca014c0210002 0xc4015860306e6))) (q (q (w 0x4400c809f0052 0x192c33b40338042 0x116015865f0c0e 0x1d543b68081018d) (w 0x2b842c085850d5a 0xcc034c045009b 0x4bc01880430472 0x8400080110032)) (q (w 0x9b2019c0290056 0xac32986031566 0xf8c03180290062 0x84000812f0066) (w 0x1082036c0110032 0xac0a080d50582 0x18c18c806d00d2 0xcc1f185f30fba))))))) (q (q (q (q (q (q (w 0x4400c8031025e 0xce01480210002 0x31c03082ab0a25 0x160c2c285f10eda) (w 0x13fc13284b90d96 0x11e454586ad0eaa 0xd941ff8977003e 0x1a5c0b28b1308a2)) (q (w 0x8402180450056 0xa400880190002 0x13611c804c803f 0xc40218045003e) (w 0x8400c80370056 0x20d200fc0110052 0x774162846b128e 0x10e18b81410e36))) (q (q (w 0x2f40cb8053018d 0x1ab42ba87550eda 0xa8c2c085850016 0xb04132809d0d96) (w 0xd5c06480e3059e 0x5944bb828706a6 0x10c026803701c2 0xf841f185f3005e)) (q (w 0xcc01b801f07ba 0xc401580210052 0x600080190022 0x2008c02b13e2) (w 0x10340084019812a 0x400c814b0056 0x401582ca8023 0x287c04340118022)))) (q (q (q (w 0x140428181b707c2 0x287c50c808a803f 0xe400f81830282 0x297400580710fe6) (w 0x7e4a681270036 0x861728b2b12a5 0x99430d81f302fd 0x8e4052801f020e)) (q (w 0xac00d81270042 0x15c01886190296 0x6e00080190022 0x2c05e8a51028d) (w 0x25dc1a9809b01c6 0x28b402a8a8b06fa 0x10b41d7401f9626 0x52c52f887d00ba))) (q (q (w 0x1b542bb828c8043 0x98c064805d041a 0x2f40cb8143028e 0x1a5c0de80210016) (w 0x28b400f8271015a 0xac02a8b1306ca 0x6400880570c36 0x6c0a580310c32)) (q (w 0x225c30e40118002 0x4015801b0022 0x4606082b28003 0x200cc2bd0001) (w 0x3e4000401b858e 0x8607a8000803f 0x2014c0e50001 0xa64000402b81e2))))) (q (q (q (q (w 0xc614e8000805f 0x2019c2a10001 0xb0c00040378e92 0x10e15f80008073) (w 0x2022c21d0001 0xb24000404d8382 0x1563a1800080a7 0x202bc2030001)) (q (w 0x91c00040618bce 0x1a6489800080c7 0x2036c9ad0001 0x29ec000407f9102) (w 0x20e13580008103 0x2043c2850001 0x1cd4000408b8572 0x25e17a80008127))) (q (q (w 0x204dc10d0001 0x2ccc000409d8f72 0x28e2178000813f 0x2056c7930001) (w 0x29e400040b383ca 0x3163338000816b 0x2063c2ff0001 0x75c00040cb81de)) (q (w 0x34619f8000819f 0x206ac3250001 0xc8c00040d7877a 0x3863d4800081b7) (w 0x2071c2170001 0xc9c0004025804a 0x39e111800081cb 0x2075c2590001)))) (q (q (q (w 0x20a400040ed865e 0x3c6105800081df 0x2079c0fb0001 0x74c000405b80b6) (w 0x3de0aa800081eb 0x207cc29b0001 0xd0400040fb8e76 0x40616c800081ff)) (q (w 0x2007c00f0001 0x1e4000410393de 0x4161c6800080f3 0x2083c3990001) (w 0x3f4000410984c2 0x6025800081fb 0xc2025c01b0311 0x8ec5b540318086))) (q (q (w 0xe12021c18700f2 0x1d5403340198032 0xca42c084730d5a 0x95a033c1f30d96) (w 0x64c07140798122 0x6c455b409184ee 0x62c13287788217 0x26e05d80690136)) (q (w 0xf3c07980fd14d5 0x17042e28a450cde 0xbe2086c0850b4a 0xc544828a97036a) (w 0x34404b800b032e 0x43436281330192 0x25c04881aa812f 0x27b4338836f0352)))))) (q (q (q (q (q (w 0x6e40714097810a 0x291403383cf04ca 0x273c14840d186de 0x3f403d85db0016) (w 0x1ee04983ad0312 0x88419e83a30a3d 0x13401740fd878e 0x15cc1e6800b004a)) (q (w 0x2b6418680fd066a 0xeb40c4807b1556 0x16942e080d10126 0x26c09c806b004e) (w 0x672012c06f03e6 0x94013c6c511aa 0x312012c1f300de 0xbe05d80611782))) (q (q (w 0x9655b8025012d 0x137c33d842901a1 0x25c01281f300de 0xc7c4564025956e) (w 0x12841ce848f034e 0x19c22484470816 0x57c1b785c10bc2 0x7cc03784d90d16)) (q (w 0x2adc04b802500c3 0x2d43d180ca804b 0xffc385866f01c2 0x241402c8a210736) (w 0xdbc2468017079e 0x1bc04286770ce2 0xd24283407b8766 0x26642b584730df2)))) (q (q (q (w 0x994071818b03d2 0x1bc1b7806780ce 0x2ac391409783e6 0xd2055c1f30ea2) (w 0x12f42e482650fca 0x28fc57181a101c6 0xdb41b480ab0316 0x57c2f0840b107e)) (q (w 0x7cc04b832d0d1a 0x1bc04884e700f6 0xc5417c40358452 0xd455b407b832e) (w 0x1840d54025804a 0x9655b8025010a 0x16c03f804b01ad 0x1e0404e8786806b))) (q (q (w 0x25e431e404b8fba 0xd7c1878365019a 0x169402582150d0e 0x12e037800b02be) (w 0xd942398249108d 0x178424684ab107e 0xf74025806f02be 0x1ac04d890503e6)) (q (w 0x7cc037813907ba 0x12f43f285108097 0x2b8c0d08a3f0b92 0x2ac41f836d06d2) (w 0x1a04030c48d0956 0x9c2f085f90096 0x1bc08581f309be 0x94048803509ce))))) (q (q (q (q (w 0x1e4099404b956e 0x6fc00a869d0322 0x1e643a8869f0b02 0x66c13782a305d6) (w 0x91402d8035030a 0x1a4a00ac1f300de 0x17842fc801500c2 0x7cc037802709b2)) (q (w 0x12c0128ab70216 0x960f98066802b 0x185a00dc01b0759 0x11c0194015802a) (w 0x52013c6a307fa 0x41c0054015814a 0x5400f80f30622 0xd618a80a68067))) (q (q (w 0x234a025c02f0016 0x17413289c711d6 0xdbc20380251686 0x19b433c867b0c66) (w 0x35429380330096 0xce55b80150122 0x540198161001d 0x18240328024801f)) (q (w 0x96061866d0cf6 0x1ec48281b511a5 0x354012802f0016 0x3c00a8ab70122) (w 0x61c0e1400f89be 0xbe05680ed027e 0xce00a80750f15 0x17406081f30339)))) (q (q (q (w 0xfc040817a8097 0x1b74274800b00e2 0xfe26f861f0122 0x17413287230361) (w 0x1a44e3825d0316 0xfc0048045016e 0x6d447c8024807f 0x271c1c9802305f2)) (q (w 0x1c0cb80bd11a6 0x2adc00a803f000a 0x2d0c33d402389be 0x234c13280350352) (w 0x137c00a85270016 0x7c014802b0ede 0x3c55b80230042 0xb7c007c01d002a))) (q (q (w 0x37a012c1b10047 0x16942e0868b06de 0x30436e804b09b2 0x940078015059a) (w 0xac01a40258046 0xb3405e8035803e 0x8c010802b0016 0x740078015004a)) (q (w 0x8e05f8034801f 0x214021813f01f5 0x81c00c8188804b 0x51201ac2790033) (w 0xd201fc1671156 0xc400c4035809a 0xcc16f8279006a 0x540428025007e)))))))) (q (q (q (q (q (q (w 0x59c03a4019801e 0x2405c806d0292 0x8a400780150032 0x3c042802e8013) (w 0x1e0048007000a 0x227a004c01500aa 0x8c003400f82ce 0x341148009002a)) (q (w 0x32407340078452 0x1c59d8133015e 0x504054400980de 0x56003808e801b) (w 0x18744f8805f0c31 0x664ef80030c2e 0x41407283c109fd 0xb4403180dd0282))) (q (q (w 0x20a011c007006e 0x1b2c0f482650316 0x1874012c00703e6 0x153c34e85690b02) (w 0x27c400c800900de 0x1604012402f8c2e 0x1bc2a7869d0ad2 0xbc03b80098012)) (q (w 0x22012c0190c3a 0x187400c8025012a 0x149c07340098c2e 0x40a00cc007003e) (w 0x22c42780d30dd6 0x50400d800d01ba 0x10aa006c007006e 0x965188623003a)))) (q (q (q (w 0x4ec03880730165 0x6cc0d6808d0112 0x17a423d8437055a 0xa8c0c4835906a2) (w 0x122c28f81dd0fce 0x6c00a80e90026 0x1c0f9803d0282 0x60c4988b428037)) (q (w 0x204c18583ff1272 0x72c04c841f0562 0xf4003801f0232 0x18a41bd8620805f) (w 0x188c00d803d005e 0x6e4ef80090c3a 0xce4067833b0c41 0xc7c1818597118e))) (q (q (w 0x22fc1ff8345073a 0xdbc5a182b5148a 0x16043aa81f30766 0x16143b685870df2) (w 0x24311803d0d96 0x9400d82690c3a 0xc30e801b04d2 0xfd2001c61913ba)) (q (w 0x64c04182650856 0x1c00680d51462 0x81401680888037 0xb84182834f030a) (w 0x4740bd801b087a 0x9c0678145029a 0x744023888d0076 0x39c00e8011000a))))) (q (q (q (q (w 0x7c00c810301de 0xc01b861d0012 0x8c0064005800e 0x15c015887a801b) (w 0x4608080c1015a 0x1c00180370012 0x28c421585508037 0x4240c980928047)) (q (w 0x6c01182650106 0xc30e8009001a 0x13c195400d800e 0x160c5a186370d06) (w 0xa413282ed0ede 0x39c12e81f30192 0x18a401b80c10047 0xdc0114025800e))) (q (q (w 0x1400680070c52 0x8e004861d0006 0x48c10489830a09 0x244041818908c6) (w 0x2e52013c0ff109e 0x11ac592809f0686 0x6ec0e8826d004e 0x149c1518021018e)) (q (w 0x8c05e80b701d6 0x24006802501fe 0x1c00180370c3a 0x42002c01d000a) (w 0x1f2006c007006e 0x4aa008c037109e 0x7c00c8103008e 0x9b200ec007006e)))) (q (q (q (w 0x840638b950376 0x15c3f68527053e 0x3fc1ca846b010e 0x3dc1518011003a) (w 0x16c07882110036 0x1c001861d0012 0x62c5924011800a 0x2c434b82e10abe)) (q (w 0x20140dd81d10546 0x7c00c810301de 0x27a00cc007006e 0x8f4427802100a6) (w 0x20c05e80eb0a4e 0x6e01b846b00ae 0xa8c402826d1729 0x31c06d80ad0376))) (q (q (w 0x15a00ec007006e 0x84015852710f6 0x6407f801b003a 0x240038011001a) (w 0x1600280030c3a 0x36c0a281d11119 0x225a006c007018e 0x340148055129a)) (q (w 0x187400180050296 0x5400940038012 0x233c002c007058a 0xc1d88039010a) (w 0xe6c06c86208013 0xecc00b83cf00b2 0x27741b7806f000e 0x3402089dc801b)))))) (q (q (q (q (w 0x18640048629091a 0x2600180850c2e 0x26408c881300a1 0x59c000400d800e) (w 0x1601c80048003 0xc2006c01f0019 0x23e40598189009a 0x4600380f912ae)) (q (w 0x17415181cd0455 0x28f2009c14501ea 0xd1c3054015842a 0x71c0f781f511b2) (w 0x23343e188b70462 0x59c06180150f7a 0x1d543b685f10026 0x11142db85bb0b72))) (q (q (w 0x1dbc2738011079e 0x1400380a3001a 0x7d41f7860a8023 0x30c1e687c30706) (w 0x2c00780bf062a 0x16ec384876d133e 0x840158a210b6e 0x343b780110192)) (q (w 0x27ca005c0050146 0x30c34a860d00ca 0x2c34686830002 0x244ee8005001a) (w 0x282000c8c90006 0xc4ee8007001a 0x186400480011192 0x2140248003010a)))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h59 h61 h76 h95 h115 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u23 := (R (R (R Z3922 u12 12) u76 76) u87 87)
  have u39 := (R (R (R Z3928 u12 12) u76 76) u103 103)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have u56 := (R (R (R Z3936 u12 12) u76 76) u120 120)
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1222,Z2330,Z3897⟩,⟨Z378,(R Z1446 u76 76),(R u53 Z2710 53),Z4123⟩,⟨Z666,(R u34 Z1720 34),(R (R Z3119 u123 123) u128 128),Z666⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2062 u103 103) u120 120),Z3614,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z126 65),Z1277,Z2363,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u65 Z443 65)⟩,⟨Z718,(R u34 Z1814 34),(R (R Z3227 u125 125) u128 128),Z718⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3684,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R (R Z2456 u47 47) u64 64),Z3965⟩,⟨Z557,Z1529,(R Z2989 u50 50),Z557⟩,⟨(R Z772 u111 111),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3397,(R Z772 u111 111)⟩,⟨Z1057,Z2200,Z3764,Z1057⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z1392 u95 95) u123 123),(R u115 Z2623 115),Z4054⟩,⟨Z645,Z1552,(R u63 (R u59 Z3031 59) 63),Z645⟩,⟨Z805,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3505,Z805⟩,⟨Z1126,Z2261,Z3832,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1232 u87 87) u120 120),Z2336,Z3907⟩,⟨Z402,(R (R Z1470 u31 31) u61 61),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4138⟩,⟨Z671,(R u98 Z1739 98),Z3177,Z671⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2093,Z3619,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1286 u81 81),Z2369,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u65 Z450 65),Z1503,Z2947,(R u65 Z450 65)⟩,⟨Z722,(R u98 Z1829 98),Z3319,Z722⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3733,(R u82 Z997 82)⟩⟩,⟨⟨Z244,(R u59 Z1350 59),(R (R Z2460 u47 47) u64 64),Z3972⟩,⟨Z618,Z1534,Z2997,Z618⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1936 98),Z3451,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1089 18),(R (R Z2219 u111 111) u123 123),Z3800,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z1401,(R u119 (R u115 Z2632 115) 119),Z4063⟩,⟨Z650,(R (R Z1629 u31 31) u64 64),(R u59 Z3073 59),Z650⟩,⟨Z812,(R u56 (R u39 Z2014 39) 56),Z3540,Z812⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2275 u76 76),Z3857,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,Z2343,Z3916⟩,⟨(R u1 Z417 1),Z1479,Z2799,Z4166⟩,⟨Z695,(R u115 Z1780 115),(R (R Z3199 u61 61) u64 64),Z695⟩,⟨(R (R Z941 u17 17) u51 51),Z2106,Z3635,(R (R Z941 u17 17) u51 51)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2375,Z3946⟩,⟨Z529,Z1510,(R (R Z2960 u123 123) u125 125),Z529⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1839 98),Z3327,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3741,(R u82 Z1009 82)⟩⟩,⟨⟨Z282,(R u59 Z1361 59),(R (R Z2484 u111 111) u128 128),Z4034⟩,⟨Z630,Z1539,(R Z3013 u114 114),Z630⟩,⟨Z781,(R u98 Z1943 98),Z3465,Z781⟩,⟨(R u82 Z1107 82),Z2228,Z3808,(R u82 Z1107 82)⟩⟩,⟨⟨Z328,Z1424,(R (R u115 Z2644 115) u123 123),Z4070⟩,⟨Z656,Z1644,(R u59 Z3080 59),Z656⟩,⟨Z819,(R u39 Z2020 39),Z3560,Z819⟩,⟨(R u23 Z1190 23),(R (R Z2300 u47 47) u61 61),Z3874,(R u23 Z1190 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1268,Z2357,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),(R u56 Z2875 56),(R u1 Z424 1)⟩,⟨Z706,Z1799,Z3222,Z706⟩,⟨(R (R Z964 u81 81) u87 87),(R Z2115 u97 97),Z3649,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2379,Z3958⟩,⟨Z551,Z1516,Z2965,Z551⟩,⟨Z751,Z1852,Z3339,Z751⟩,⟨Z1021,(R u59 Z2180 59),Z3759,Z1021⟩⟩,⟨⟨(R Z294 u66 66),Z1381,Z2488,Z4041⟩,⟨Z634,Z1546,(R u63 (R u59 Z3019 59) 63),Z634⟩,⟨Z791,(R u98 Z1950 98),Z3495,Z791⟩,⟨(R u82 Z1115 82),Z2252,Z3827,(R u82 Z1115 82)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z1433,(R u115 Z2681 115),Z4114⟩,⟨Z660,(R (R Z1654 u95 95) u128 128),Z3111,Z660⟩,⟨(R Z826 u76 76),Z2055,Z3594,(R Z826 u76 76)⟩,⟨(R u56 Z1198 56),(R (R Z2325 u111 111) u125 125),Z3879,(R u56 Z1198 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1225,Z2331,Z3901⟩,⟨Z389,Z1447,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4124⟩,⟨Z667,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3120 u123 123) u128 128),Z667⟩,⟨(R u82 Z906 82),Z2064,Z3615,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1280,Z2365,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u65 Z446 65),Z1500,Z2912,(R u65 Z446 65)⟩,⟨Z719,(R u98 Z1826 98),(R Z3229 u128 128),Z719⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3686,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),(R Z2457 u47 47),Z3966⟩,⟨Z558,Z1530,Z2992,Z558⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z1904 u97 97) u103 103) u117 117),Z3399,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2205,Z3767,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1393 u95 95) u123 123),(R u115 Z2624 115),Z4055⟩,⟨Z646,Z1606,(R u63 (R u59 Z3037 59) 63),Z646⟩,⟨Z806,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3506,Z806⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2266,Z3849,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1233 u87 87) u120 120),Z2338,Z3908⟩,⟨Z403,(R (R Z1471 u31 31) u61 61),Z2753,Z4139⟩,⟨Z679,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3195,Z679⟩,⟨Z917,Z2096,Z3620,Z917⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u18 Z1293 18),Z2370,Z3940⟩,⟨(R u65 Z452 65),Z1504,Z2948,(R u65 Z452 65)⟩,⟨Z723,(R u98 Z1836 98),Z3321,Z723⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),Z3735,(R u82 Z998 82)⟩⟩,⟨⟨Z247,(R u59 Z1351 59),(R Z2461 u64 64),Z3978⟩,⟨Z621,Z1535,Z2998,Z621⟩,⟨Z777,(R u98 Z1937 98),Z3460,Z777⟩,⟨(R u18 Z1094 18),(R (R Z2221 u111 111) u123 123),Z3801,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z318 39),Z1407,(R u119 (R u115 Z2633 115) 119),Z4064⟩,⟨Z651,(R (R Z1630 u31 31) u64 64),(R u59 Z3074 59),Z651⟩,⟨Z813,(R u39 Z2016 39),Z3542,Z813⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2276,Z3866,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1259 u17 17),Z2345,Z3917⟩,⟨(R u1 Z420 1),Z1481,(R (R (R Z2800 u114 114) u117 117) u120 120),Z4167⟩,⟨Z700,Z1781,(R (R Z3200 u61 61) u64 64),Z700⟩,⟨(R u115 Z952 115),Z2109,Z3639,(R u115 Z952 115)⟩⟩,⟨⟨(R u1 Z211 1),Z1311,Z2376,Z3950⟩,⟨Z531,Z1513,(R (R Z2961 u123 123) u125 125),Z531⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1840 98),Z3328,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),Z2170,Z3745,(R u82 Z1010 82)⟩⟩,⟨⟨Z287,Z1369,(R (R Z2485 u111 111) u128 128),Z4035⟩,⟨Z631,Z1540,(R Z3015 u114 114),Z631⟩,⟨Z785,(R u98 Z1944 98),Z3467,Z785⟩,⟨(R u82 Z1109 82),Z2229,Z3809,(R u82 Z1109 82)⟩⟩,⟨⟨Z331,Z1425,Z2647,Z4076⟩,⟨Z657,Z1646,(R u59 Z3081 59),Z657⟩,⟨Z823,(R u56 (R u39 Z2021 39) 56),Z3568,Z823⟩,⟨(R u56 (R u23 Z1191 23) 56),(R (R Z2302 u47 47) u61 61),Z3875,(R u56 (R u23 Z1191 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1271,Z2358,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z434 65)⟩,⟨Z707,(R u34 Z1802 34),(R (R Z3224 u125 125) u128 128),Z707⟩,⟨Z970,(R u34 Z2119 34),Z3651,Z970⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),Z2380,Z3959⟩,⟨Z554,Z1519,Z2966,Z554⟩,⟨Z752,(R u53 (R u39 Z1866 39) 53),Z3341,Z752⟩,⟨Z1023,(R u59 Z2184 59),Z3761,Z1023⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z4048⟩,⟨Z637,Z1547,(R u63 (R u59 Z3024 59) 63),Z637⟩,⟨Z792,Z1955,Z3496,Z792⟩,⟨(R u82 Z1119 82),Z2254,Z3829,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z1438,(R u115 Z2682 115),Z4115⟩,⟨Z663,(R (R Z1655 u95 95) u128 128),Z3113,Z663⟩,⟨(R Z829 u76 76),(R (R Z2058 u103 103) u120 120),Z3595,(R Z829 u76 76)⟩,⟨(R u56 Z1200 56),(R (R Z2326 u111 111) u125 125),Z3881,(R u56 Z1200 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1230 u87 87) u120 120),Z2332,Z3902⟩,⟨Z400,Z1455,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4131⟩,⟨Z668,(R u98 Z1735 98),(R Z3121 u123 123),Z668⟩,⟨(R u82 Z907 82),(R Z2088 u33 33),Z3617,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1282 u81 81),Z2367,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u65 Z447 65),Z1501,Z2922,(R u65 Z447 65)⟩,⟨Z720,(R u98 Z1827 98),Z3317,Z720⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3688,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R (R Z2458 u47 47) u64 64),Z3970⟩,⟨(R Z559 u76 76),Z1532,Z2994,(R Z559 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1922 34),Z3427,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),Z2211,Z3774,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z1394,(R u119 (R u115 Z2626 115) 119),Z4056⟩,⟨Z647,Z1620,(R u59 (R Z3042 u51 51) 59),Z647⟩,⟨Z807,Z2011,Z3536,Z807⟩,⟨(R (R u23 Z1152 23) u55 55),(R Z2271 u76 76),Z3852,(R (R u23 Z1152 23) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1235,Z2339,Z3909⟩,⟨Z405,(R (R Z1473 u31 31) u61 61),(R u56 (R u53 Z2755 53) 56),Z4140⟩,⟨Z680,Z1746,Z3197,Z680⟩,⟨(R u23 Z922 23),Z2102,Z3632,(R u23 Z922 23)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u18 Z1299 18),Z2371,Z3944⟩,⟨(R (R Z509 u66 66) u76 76),Z1507,Z2958,(R (R Z509 u66 66) u76 76)⟩,⟨Z724,(R u98 Z1837 98),Z3323,Z724⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3738,(R u82 Z1007 82)⟩⟩,⟨⟨Z275,(R u59 Z1356 59),Z2474,Z3979⟩,⟨Z622,Z1536,Z3003,Z622⟩,⟨Z779,(R u98 Z1938 98),Z3462,Z779⟩,⟨(R u18 Z1095 18),(R (R Z2222 u111 111) u123 123),Z3803,(R u18 Z1095 18)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z1412,(R u115 Z2636 115),Z4068⟩,⟨Z652,(R (R Z1631 u31 31) u64 64),(R u59 Z3075 59),Z652⟩,⟨Z817,(R u56 (R u39 Z2017 39) 56),Z3543,Z817⟩,⟨Z1182,(R (R Z2297 u47 47) u61 61),Z3868,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1262,Z2354,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u1 Z421 1),Z1490,(R (R (R Z2801 u114 114) u117 117) u120 120),(R u1 Z421 1)⟩,⟨Z701,(R u115 Z1792 115),(R (R Z3201 u61 61) u64 64),Z701⟩,⟨(R u115 Z953 115),(R Z2112 u97 97),Z3641,(R u115 Z953 115)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2377,Z3951⟩,⟨(R Z536 u12 12),Z1514,(R Z2962 u123 123),(R Z536 u12 12)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1841 98),Z3335,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1011 82),(R u59 Z2173 59),Z3756,(R u82 Z1011 82)⟩⟩,⟨⟨Z288,Z1370,(R (R Z2486 u111 111) u128 128),Z4039⟩,⟨Z632,Z1541,(R Z3016 u114 114),Z632⟩,⟨Z786,(R u98 Z1948 98),Z3488,Z786⟩,⟨(R u82 Z1113 82),Z2240,Z3823,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1427,(R u56 Z2665 56),Z4077⟩,⟨Z658,Z1649,Z3085,Z658⟩,⟨(R Z824 u76 76),(R u56 Z2031 56),Z3589,(R Z824 u76 76)⟩,⟨(R u56 (R u23 Z1192 23) 56),Z2309,Z3877,(R u56 (R u23 Z1192 23) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1273,Z2359,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z437 65)⟩,⟨Z713,(R u34 Z1811 34),(R (R Z3225 u125 125) u128 128),Z713⟩,⟨(R u18 Z971 18),(R u34 Z2128 34),Z3680,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),Z2381,Z3960⟩,⟨Z555,Z1527,Z2971,Z555⟩,⟨Z755,Z1887,Z3392,Z755⟩,⟨(R u53 (R u23 Z1038 23) 53),(R u59 Z2186 59),Z3762,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4049⟩,⟨Z638,Z1548,(R u63 (R u59 Z3025 59) 63),Z638⟩,⟨Z793,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3498,Z793⟩,⟨(R u82 Z1120 82),Z2255,Z3830,(R u82 Z1120 82)⟩⟩,⟨⟨Z353,(R Z1441 u76 76),Z2693,Z4121⟩,⟨Z664,(R (R Z1656 u95 95) u128 128),Z3117,Z664⟩,⟨(R u18 Z890 18),(R (R Z2060 u103 103) u120 120),Z3596,(R u18 Z890 18)⟩,⟨(R u56 Z1201 56),(R (R Z2328 u111 111) u125 125),(R (R Z3895 u12 12) u76 76),(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1231 u87 87) u120 120),Z2333,Z3903⟩,⟨Z401,(R (R Z1469 u31 31) u61 61),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4132⟩,⟨Z669,(R u98 Z1736 98),(R (R Z3122 u123 123) u128 128),Z669⟩,⟨(R u82 Z910 82),Z2091,Z3618,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1285 u81 81),Z2368,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u65 Z449 65),Z1502,Z2946,(R u65 Z449 65)⟩,⟨Z721,(R u98 Z1828 98),Z3318,Z721⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3697,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u59 Z1345 59),(R (R Z2459 u47 47) u64 64),Z3971⟩,⟨(R Z560 u76 76),Z1533,Z2995,(R Z560 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1932 98),Z3445,(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R (R Z2217 u111 111) u123 123),Z3799,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1399,(R u119 (R u115 Z2627 115) 119),Z4062⟩,⟨Z648,(R (R Z1628 u31 31) u64 64),Z3071,Z648⟩,⟨Z811,(R u39 Z2013 39),Z3538,Z811⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2273 u76 76),Z3854,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,Z2341,Z3915⟩,⟨(R u1 Z408 1),Z1478,(R u56 (R u53 Z2756 53) 56),Z4165⟩,⟨Z694,(R (R Z1770 u33 33) u51 51),(R (R Z3198 u61 61) u64 64),Z694⟩,⟨(R u23 Z934 23),Z2103,Z3633,(R u23 Z934 23)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2374,Z3945⟩,⟨Z512,Z1509,(R (R Z2959 u123 123) u125 125),Z512⟩,⟨(R Z746 u47 47),(R u98 Z1838 98),Z3325,(R Z746 u47 47)⟩,⟨(R u82 Z1008 82),(R u98 Z2161 98),Z3739,(R u82 Z1008 82)⟩⟩,⟨⟨Z281,(R u59 Z1357 59),(R (R Z2482 u111 111) u128 128),Z3980⟩,⟨Z628,Z1538,Z3004,Z628⟩,⟨Z780,(R u98 Z1942 98),Z3464,Z780⟩,⟨(R u82 Z1103 82),Z2223,Z3806,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z1421,(R u119 (R u115 Z2639 115) 119),Z4069⟩,⟨Z654,Z1643,(R u59 Z3079 59),Z654⟩,⟨Z818,(R u56 (R u39 Z2019 39) 56),Z3553,Z818⟩,⟨(R u56 (R u23 Z1189 23) 56),(R (R Z2299 u47 47) u61 61),Z3873,(R u56 (R u23 Z1189 23) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1265,Z2356,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u1 Z423 1),(R Z1494 u95 95),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u1 Z423 1)⟩,⟨Z705,(R (R Z1794 u97 97) u103 103),Z3220,Z705⟩,⟨(R u115 Z963 115),(R Z2114 u97 97),Z3644,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1319 82),Z2378,Z3952⟩,⟨Z550,Z1515,(R (R Z2964 u123 123) u125 125),Z550⟩,⟨(R (R Z750 u31 31) u47 47),Z1850,Z3337,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R u59 Z2178 59),Z3758,(R u82 Z1012 82)⟩⟩,⟨⟨Z293,Z1375,(R Z2487 u128 128),Z4040⟩,⟨Z633,Z1542,(R Z3017 u114 114),Z633⟩,⟨Z787,(R u98 Z1949 98),Z3489,Z787⟩,⟨(R u82 Z1114 82),Z2250,Z3826,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z1429,(R (R Z2671 u50 50) u51 51),Z4078⟩,⟨Z659,(R Z1653 u95 95),Z3091,Z659⟩,⟨(R Z825 u76 76),Z2052,Z3591,(R Z825 u76 76)⟩,⟨(R u56 Z1197 56),(R (R Z2323 u111 111) u125 125),Z3878,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1274,Z2361,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u65 Z440 65),(R Z1498 u125 125),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u65 Z440 65)⟩,⟨Z717,(R u34 Z1813 34),(R (R Z3226 u125 125) u128 128),Z717⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3682,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),Z2435,Z3964⟩,⟨Z556,Z1528,Z2978,Z556⟩,⟨Z761,(R (R (R Z1899 u97 97) u103 103) u117 117),Z3395,Z761⟩,⟨(R u53 (R u23 Z1039 23) 53),(R u59 Z2190 59),Z3763,(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨(R u39 Z307 39),(R Z1391 u123 123),(R u119 (R u115 Z2621 115) 119),Z4050⟩,⟨Z639,Z1551,(R u63 (R u59 Z3030 59) 63),Z639⟩,⟨Z797,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3500,Z797⟩,⟨(R u82 Z1121 82),Z2257,Z3831,(R u82 Z1121 82)⟩⟩,⟨⟨Z377,(R Z1444 u76 76),(R (R Z2699 u114 114) u120 120),Z4122⟩,⟨Z665,(R (R Z1657 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),Z665⟩,⟨(R u18 Z891 18),(R (R Z2061 u103 103) u120 120),Z3613,(R u18 Z891 18)⟩,⟨(R u56 Z1202 56),Z2329,Z3896,(R u56 Z1202 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
