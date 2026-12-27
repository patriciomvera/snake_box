import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2209313 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129207314768011) (lf 2039929) (lf 141838208024582)) (node (lf 237595) (lf 16443416787) (lf 3359035) (lf 237595)) (node (lf 4094042157) (lf 139103322218653) (lf 3416479) (lf 4094042157)) (node (lf 172627352502298) (lf 130307900137643) (lf 131957099724906) (lf 172627352502298))) (node (node (lf 9597722763) (lf 1504253957890457670) (lf 14020102025498824769596) (lf 9597722763)) (node (lf 8117414157133615939732) (lf 118761685827734) (lf 3244363) (lf 8117414157133615939732)) (node (lf 166029477363726) (lf 1843297) (lf 136349106503696) (lf 166029477363726)) (node (lf 1548449) (lf 139104127639757) (lf 1548449) (lf 1548449))) (node (node (lf 5301739535) (lf 15101173905) (lf 3187075) (lf 5301739535)) (node (lf 123705863938193) (lf 1117015867454554312) (lf 3342685) (lf 123705863938193)) (node (lf 417811) (lf 16242262243) (lf 126454307012636) (lf 417811)) (node (lf 127007486189767) (lf 132506990739632) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 12013723795) (lf 133605361361107) (lf 3490079) (lf 12013723795)) (node (lf 3825606697) (lf 68725718605909) (lf 3244397) (lf 3825606697)) (node (lf 3825623063) (lf 136905372803303) (lf 123159932829786) (lf 3825623063)) (node (lf 1663051) (lf 66528306159669) (lf 1663051) (lf 1663051)))) (node (node (node (lf 9799024774) (lf 1679437) (lf 13872528070710125068344) (lf 9799024774)) (node (lf 6107127827) (lf 14564368533) (lf 3506491) (lf 6107127827)) (node (lf 12684992683) (lf 8265136760400524181660) (lf 3441023) (lf 12684992683)) (node (lf 8389107765) (lf 1062978719843958954) (lf 138554572243056) (lf 8389107765))) (node (node (lf 13624270987) (lf 13893198023) (lf 139104597410012) (lf 13624270987)) (node (lf 2214813711) (lf 53332287348809) (lf 3457359) (lf 2214813711)) (node (lf 7583703085) (lf 12987084341976450662432) (lf 1753174) (lf 7583703085)) (node (lf 103366442483872) (lf 1080994218401956012) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 5301723143) (lf 16174882961) (lf 3293443) (lf 5301723143)) (node (lf 1417385) (lf 12765570287955625000986) (lf 3514795) (lf 1417385)) (node (lf 16241811602) (lf 1612345848116068390) (lf 138548935098396) (lf 16241811602)) (node (lf 127007486173319) (lf 1666395641519685682) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 14161436819) (lf 133605092909203) (lf 3326245) (lf 14161436819)) (node (lf 12416524455) (lf 123709890977997) (lf 3539313) (lf 12416524455)) (node (lf 170428060712982) (lf 136904835915945) (lf 136354072559706) (lf 170428060712982)) (node (lf 58829979639883) (lf 13724936103172250435636) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 11208351879) (lf 1679563) (lf 136905574121688) (lf 11208351879)) (node (lf 120407060603019) (lf 12617996333166656897046) (lf 3350935) (lf 120407060603019)) (node (lf 12684992653) (lf 6510338127) (lf 1179664) (lf 12684992653)) (node (lf 12685058205) (lf 62129722712109) (lf 12685058205) (lf 12685058205))) (node (node (lf 7453250302387237781643) (lf 13893214353) (lf 25636634718) (lf 7453250302387237781643)) (node (lf 1288081172622163982) (lf 123709622509781) (lf 3342675) (lf 1288081172622163982)) (node (lf 11216124826914660876304) (lf 1859683) (lf 1917034) (lf 11216124826914660876304)) (node (lf 1745097) (lf 1657395039200706664) (lf 1745097) (lf 1745097))) (node (node (lf 113259295359110) (lf 1728595) (lf 3482023) (lf 113259295359110)) (node (lf 1368103) (lf 120960977617098) (lf 3342691) (lf 1368103)) (node (lf 7852236853) (lf 127558852821158) (lf 126457662455886) (lf 7852236853)) (node (lf 1646665) (lf 134706483585203) (lf 1646665) (lf 1646665))) (node (node (lf 188435) (lf 1089990970819895442) (lf 3506479) (lf 188435)) (node (lf 368683) (lf 121510733455517) (lf 3342709) (lf 368683)) (node (lf 8120639529) (lf 1080992019110232232) (lf 131956428636256) (lf 8120639529)) (node (lf 12175328519691929477130) (lf 139104664576213) (lf 12175328519691929477130) (lf 12175328519691929477130)))) (node (node (node (lf 13356032135) (lf 1941709) (lf 136904768684216) (lf 13356032135)) (node (lf 119857170497674) (lf 119311441748119) (lf 3293509) (lf 119857170497674)) (node (lf 3288686607) (lf 778331) (lf 123154966773776) (lf 3288686607)) (node (lf 16980091037) (lf 13429788191944845393964) (lf 16980091037) (lf 16980091037))) (node (node (lf 112711552966797) (lf 16175079631) (lf 8658034801) (lf 112711552966797)) (node (lf 2214830097) (lf 136903762043081) (lf 3391835) (lf 2214830097)) (node (lf 16174686377) (lf 194621209395299) (lf 2064508) (lf 16174686377)) (node (lf 47834058006599) (lf 16175177961) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 10403094675) (lf 12470404365078758055954) (lf 3359007) (lf 10403094675)) (node (lf 11275657350) (lf 120410617757850) (lf 3391851) (lf 11275657350)) (node (lf 12685090997) (lf 66528037642343) (lf 138552290541646) (lf 12685090997)) (node (lf 15638012103) (lf 134156727763122) (lf 15638012103) (lf 15638012103))) (node (node (lf 10134634630) (lf 6241853525) (lf 3506487) (lf 10134634630)) (node (lf 11544125578) (lf 139103322218709) (lf 3187075) (lf 11544125578)) (node (lf 136351858458792) (lf 1630362445917470762) (lf 128658296356966) (lf 136351858458792)) (node (lf 129206375243915) (lf 1135043461982863540) (lf 129206375243915) (lf 129206375243915))))) (node (node (node (node (lf 1138823) (lf 981897982156300426) (lf 66528306077785) (lf 1138823)) (node (lf 6107144219) (lf 14295916693) (lf 3391803) (lf 6107144219)) (node (lf 7315267629) (lf 139103053717661) (lf 3359103) (lf 7315267629)) (node (lf 172627352436762) (lf 129758144512202) (lf 136355146301546) (lf 172627352436762))) (node (node (lf 10403029131) (lf 1504253957890457614) (lf 14020102025498287898684) (lf 10403029131)) (node (lf 8117414157133615939724) (lf 118211594469526) (lf 3342667) (lf 8117414157133615939724)) (node (lf 166029477330958) (lf 12987084341976450695256) (lf 138548129792016) (lf 166029477330958)) (node (lf 1515681) (lf 139104127639725) (lf 1515681) (lf 1515681))) (node (node (lf 5301739535) (lf 16174915729) (lf 3195139) (lf 5301739535)) (node (lf 15100813469) (lf 1794139) (lf 3318163) (lf 15100813469)) (node (lf 942131) (lf 1892455) (lf 128653330300956) (lf 942131)) (node (lf 127008023060679) (lf 1990771) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14161207443) (lf 133604958691475) (lf 3522847) (lf 14161207443)) (node (lf 7046832169) (lf 68725718605853) (lf 3285391) (lf 7046832169)) (node (lf 3422871575) (lf 132506789404873) (lf 126458467762266) (lf 3422871575)) (node (lf 50033081294923) (lf 68727597867093) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 2617368583) (lf 6241755211) (lf 13872528070709319761976) (lf 2617368583)) (node (lf 221195) (lf 16443482325) (lf 3522875) (lf 221195)) (node (lf 11611234445) (lf 9298154428528259072156) (lf 3473791) (lf 11611234445)) (node (lf 8389107757) (lf 129207784521898) (lf 138555109113976) (lf 8389107757))) (node (node (lf 11476885643) (lf 113813011087502) (lf 139104597409980) (lf 11476885643)) (node (lf 2214780943) (lf 66526963769431) (lf 3490127) (lf 2214780943)) (node (lf 7583703081) (lf 15101305049) (lf 1785946) (lf 7583703081)) (node (lf 630857) (lf 1135037413930401964) (lf 630857) (lf 630857))) (node (node (lf 647183) (lf 16175079569) (lf 3326211) (lf 647183)) (node (lf 1482921) (lf 12765570287955624935450) (lf 3539297) (lf 1482921)) (node (lf 3825639475) (lf 1612345298024710182) (lf 117661569302606) (lf 3825639475)) (node (lf 963883583378350214) (lf 1666395090623021106) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 117110136348821) (lf 133605361344659) (lf 3408175) (lf 117110136348821)) (node (lf 15637749927) (lf 139103322218715) (lf 3391859) (lf 15637749927)) (node (lf 170427658059798) (lf 136905372803273) (lf 138553095848026) (lf 170427658059798)) (node (lf 50033081278475) (lf 139104933028083) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 13355835527) (lf 14832738507) (lf 136905574121656) (lf 13355835527)) (node (lf 85772310036618) (lf 12617996333166656798742) (lf 3547567) (lf 85772310036618)) (node (lf 15906349229) (lf 794719) (lf 85771570872336) (lf 15906349229)) (node (lf 16980091061) (lf 68726792478765) (lf 16980091061) (lf 16980091061))) (node (node (lf 86321394720907) (lf 15101190345) (lf 8658067577) (lf 86321394720907)) (node (lf 1288081172622131214) (lf 136903762043093) (lf 3424599) (lf 1288081172622131214)) (node (lf 11879686289) (lf 63229100089443) (lf 1966192) (lf 11879686289)) (node (lf 1745101) (lf 13577380161132188991536) (lf 1745101) (lf 1745101))) (node (node (lf 1187857) (lf 63228026200147) (lf 3514795) (lf 1187857)) (node (lf 335911) (lf 990912328639266970) (lf 3424615) (lf 335911)) (node (lf 12416622771) (lf 127558852591782) (lf 128656685744206) (lf 12416622771)) (node (lf 7047028807) (lf 133605898215603) (lf 7047028807) (lf 7047028807))) (node (node (lf 5838659603) (lf 5973385299) (lf 3522863) (lf 5838659603)) (node (lf 7181017131) (lf 139103053766861) (lf 3252619) (lf 7181017131)) (node (lf 1405189058262892584) (lf 1117024664621220008) (lf 133055940280416) (lf 1405189058262892584)) (node (lf 120410416455883) (lf 139104664576181) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 1812062219) (lf 1679501) (lf 2072701) (lf 1812062219)) (node (lf 1286173) (lf 118211661586583) (lf 3342661) (lf 1286173)) (node (lf 3288653839) (lf 6376054863) (lf 126453501706256) (lf 3288653839)) (node (lf 139100905906333) (lf 139104396091627) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 918828891648401546) (lf 15101190289) (lf 8658034785) (lf 918828891648401546)) (node (lf 6509830173) (lf 136904298930389) (lf 3473755) (lf 6509830173)) (node (lf 16174686353) (lf 133606435250403) (lf 113260167282716) (lf 16174686353)) (node (lf 56630687948871) (lf 132507057856689) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12013707411) (lf 12470512453668838203410) (lf 3408159) (lf 12013707411)) (node (lf 1384489) (lf 1810525) (lf 3441003) (lf 1384489)) (node (lf 12416622741) (lf 66528037642313) (lf 119861129461846) (lf 12416622741)) (node (lf 1777865) (lf 133605831098546) (lf 1777865) (lf 1777865))) (node (node (lf 14362534034) (lf 7852466261) (lf 3522871) (lf 14362534034)) (node (lf 128654404575370) (lf 123709890928797) (lf 3219847) (lf 128654404575370)) (node (lf 4093992987) (lf 1630362445917274154) (lf 131956831289446) (lf 4093992987)) (node (lf 129207314800843) (lf 1117027414004367540) (lf 129207314800843) (lf 129207314800843))))) (node (node (node (node (lf 1204359) (lf 1053955576194228362) (lf 13872528070710125199448) (lf 1204359)) (node (lf 6107144219) (lf 14832836821) (lf 3440955) (lf 6107144219)) (node (lf 7315365933) (lf 139103053652125) (lf 3383707) (lf 7315365933)) (node (lf 172626681348122) (lf 129758144512170) (lf 138554169589866) (lf 172626681348122))) (node (node (lf 10403045515) (lf 1504253957890424846) (lf 139104664527069) (lf 10403045515)) (node (lf 8117414157133615890572) (lf 1777753) (lf 3408207) (lf 8117414157133615890572)) (node (lf 166029074677774) (lf 106390194929471084095537184) (lf 1277980) (lf 166029074677774)) (node (lf 1450145) (lf 139104396091597) (lf 1450145) (lf 1450145))) (node (node (lf 122891) (lf 16175079625) (lf 3227907) (lf 122891)) (node (lf 15100813457) (lf 50033349713947) (lf 3375457) (lf 15100813457)) (node (lf 12081062034) (lf 1612345848116297798) (lf 131951865233436) (lf 12081062034)) (node (lf 127008023109831) (lf 1666395641519816786) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12013756563) (lf 133605361377491) (lf 3178789) (lf 12013756563)) (node (lf 7046897705) (lf 105181121517887267174711324) (lf 3375473) (lf 7046897705)) (node (lf 170428060811302) (lf 132506789404841) (lf 128657491050586) (lf 170428060811302)) (node (lf 58829174317131) (lf 68727597867061) (lf 58829174317131) (lf 58829174317131)))) (node (node (node (lf 4764852231) (lf 7315497035) (lf 136905641238745) (lf 4764852231)) (node (lf 745499) (lf 14832803989) (lf 3178813) (lf 745499)) (node (lf 15906218155) (lf 9298167940976408625308) (lf 3506559) (lf 15906218155)) (node (lf 8389107741) (lf 1941613) (lf 8389107741) (lf 8389107741))) (node (node (lf 13624369291) (lf 15101190349) (lf 139104597278908) (lf 13624369291)) (node (lf 1812127759) (lf 66526963769429) (lf 3539279) (lf 1812127759)) (node (lf 7583703057) (lf 15101304993) (lf 1835104) (lf 7583703057)) (node (lf 178126521466952) (lf 1135039063399170220) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 113809185431691) (lf 1080987069697327304) (lf 3350935) (lf 113809185431691)) (node (lf 1482925) (lf 12765570287405265141786) (lf 3162467) (lf 1482925)) (node (lf 4094107701) (lf 128108608643271) (lf 119860592590926) (lf 4094107701)) (node (lf 1035941177416278150) (lf 134706483716307) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 116560313360530) (lf 981902380739747986) (lf 3440943) (lf 116560313360530)) (node (lf 15637881001) (lf 123709890977949) (lf 3424627) (lf 15637881001)) (node (lf 1515577) (lf 136905372803241) (lf 126458870415456) (lf 1515577)) (node (lf 12175256455500821782538) (lf 136905641320661) (lf 12175256455500821782538) (lf 12175256455500821782538)))) (node (node (node (lf 11208417415) (lf 15906480331) (lf 136905573990584) (lf 11208417415)) (node (lf 119857237680274) (lf 12617996332616565440534) (lf 3178821) (lf 119857237680274)) (node (lf 15906218125) (lf 6376087639) (lf 113259361976336) (lf 15906218125)) (node (lf 12684992669) (lf 68727060930637) (lf 12684992669) (lf 12684992669))) (node (node (lf 95118293082253) (lf 16174932169) (lf 8658067569) (lf 95118293082253)) (node (lf 1288081172219478030) (lf 123709622509769) (lf 3490135) (lf 1288081172219478030)) (node (lf 16174686381) (lf 194620672491619) (lf 1982578) (lf 16174686381)) (node (lf 14228750536) (lf 1657395039200706608) (lf 14228750536) (lf 14228750536))) (node (node (lf 11879456909) (lf 63228026216531) (lf 3547567) (lf 11879456909)) (node (lf 319495) (lf 120960977617050) (lf 3457383) (lf 319495)) (node (lf 12685058227) (lf 127008761233574) (lf 131955220676686) (lf 12685058227)) (node (lf 1646791) (lf 134156727894226) (lf 1646791) (lf 1646791))) (node (node (lf 188423) (lf 6241820755) (lf 3178801) (lf 188423)) (node (lf 352267) (lf 121510733389981) (lf 3375481) (lf 352267)) (node (lf 16711622837) (lf 1925227) (lf 136354475212896) (lf 16711622837)) (node (lf 129206509478091) (lf 139104933028053) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 2885804043) (lf 15906611405) (lf 14020102025498824900700) (lf 2885804043)) (node (lf 6936696433977169445004) (lf 118761685926086) (lf 3211591) (lf 6936696433977169445004)) (node (lf 2886000655) (lf 778327) (lf 128652524994576) (lf 2886000655)) (node (lf 1548473) (lf 132507057873101) (lf 1548473) (lf 1548473))) (node (node (lf 1171471) (lf 16174932113) (lf 8657969249) (lf 1171471)) (node (lf 6509830161) (lf 136904298930377) (lf 3490139) (lf 6509830161)) (node (lf 1466419) (lf 15705358563) (lf 119857237147676) (lf 1466419)) (node (lf 12027736546106405347334) (lf 16175177905) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 14161191059) (lf 120410953392339) (lf 3440927) (lf 14161191059)) (node (lf 3288670247) (lf 68725987057755) (lf 3457387) (lf 3288670247)) (node (lf 16443187381) (lf 66528037642281) (lf 123159664394326) (lf 16443187381)) (node (lf 1908937) (lf 2007157) (lf 1908937) (lf 1908937))) (node (node (lf 14362534022) (lf 14564368595) (lf 3178809) (lf 14362534022)) (node (lf 1417261) (lf 139103322218701) (lf 3375485) (lf 1417261)) (node (lf 3422904347) (lf 1630361895557480490) (lf 136354877866086) (lf 3422904347)) (node (lf 120410416439435) (lf 1135041812513849524) (lf 120410416439435) (lf 120410416439435))))) (node (node (node (node (lf 1204363) (lf 1053962173263995018) (lf 13872528070710125199416) (lf 1204363)) (node (lf 221203) (lf 16443449557) (lf 3473723) (lf 221203)) (node (lf 11879686315) (lf 9298167940976811344076) (lf 3408255) (lf 11879686315)) (node (lf 1548349) (lf 129758144315562) (lf 136355548954736) (lf 1548349))) (node (node (lf 11476787339) (lf 12322848423038629232654) (lf 139104664527037) (lf 11476787339)) (node (lf 2214813719) (lf 53332287348821) (lf 3440975) (lf 2214813719)) (node (lf 1450033) (lf 12987084341976450695200) (lf 1687630) (lf 1450033)) (node (lf 12685090977) (lf 139104396091565) (lf 12685090977) (lf 12685090977))) (node (node (lf 122887) (lf 15101141137) (lf 3260675) (lf 122887)) (node (lf 160532187676712) (lf 12765570287955625001034) (lf 3490145) (lf 160532187676712)) (node (lf 16241819827) (lf 1612345848116297766) (lf 136349911810076) (lf 16241819827)) (node (lf 118211393151111) (lf 1666395641519816754) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 14161240211) (lf 120410953375891) (lf 3309861) (lf 14161240211)) (node (lf 11879653543) (lf 123709890978005) (lf 3482023) (lf 11879653543)) (node (lf 170428060811286) (lf 136904835915977) (lf 131956025983066) (lf 170428060811286)) (node (lf 58829979623499) (lf 13724936101522781667380) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 10134610055) (lf 7315628109) (lf 136905641238713) (lf 10134610055)) (node (lf 120407060603027) (lf 1761367) (lf 3309885) (lf 120407060603027)) (node (lf 15906250925) (lf 6510338139) (lf 3539327) (lf 15906250925)) (node (lf 11658900734476825231388) (lf 68727060930667) (lf 11658900734476825231388) (lf 11658900734476825231388))) (node (node (lf 13624500363) (lf 16174932173) (lf 139104060407996) (lf 13624500363)) (node (lf 1288081172622163990) (lf 66526963769417) (lf 3277139) (lf 1288081172622163990)) (node (lf 62125695639569) (lf 123709823844512) (lf 1884262) (lf 62125695639569)) (node (lf 1679561) (lf 1974385) (lf 1679561) (lf 1679561))) (node (node (lf 79174434898054) (lf 1080977173958426768) (lf 3449251) (lf 79174434898054)) (node (lf 12081004712) (lf 120410684874907) (lf 3309923) (lf 12081004712)) (node (lf 7852204085) (lf 127558852821190) (lf 123159127523406) (lf 7852204085)) (node (lf 1035945575462789254) (lf 134706483716275) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 1237015) (lf 1089988771796639890) (lf 3457327) (lf 1237015)) (node (lf 1400875) (lf 139103053766869) (lf 3309941) (lf 1400875)) (node (lf 8120639541) (lf 132506789159081) (lf 128657893703776) (lf 8120639541)) (node (lf 12175328513094859710474) (lf 136905641320629) (lf 12175328513094859710474) (lf 12175328513094859710474)))) (node (node (node (lf 13355901063) (lf 1810637) (lf 1121530463204868280) (lf 13355901063)) (node (lf 119857237680266) (lf 119311441748167) (lf 3227973) (lf 119857237680266)) (node (lf 3288686631) (lf 6376087631) (lf 119856431841296) (lf 3288686631)) (node (lf 16980091053) (lf 68727060930605) (lf 16980091053) (lf 16980091053))) (node (node (lf 112710479126669) (lf 13893181585) (lf 8658067553) (lf 112710479126669)) (node (lf 1318945) (lf 136904298930391) (lf 3359067) (lf 1318945)) (node (lf 11879653521) (lf 194621209362531) (lf 2031736) (lf 11879653521)) (node (lf 1630279) (lf 1657395039200673840) (lf 1630279) (lf 1630279))) (node (node (lf 11879587985) (lf 63228026183699) (lf 3383707) (lf 11879587985)) (node (lf 843815) (lf 120960977551514) (lf 3178857) (lf 843815)) (node (lf 16443154611) (lf 1908841) (lf 136353267253326) (lf 16443154611)) (node (lf 14564270279) (lf 134156727894194) (lf 14564270279) (lf 14564270279))) (node (node (lf 712727) (lf 7852433491) (lf 3424567) (lf 712727)) (node (lf 876587) (lf 139103053766813) (lf 3449251) (lf 876587)) (node (lf 16711622825) (lf 1630362445917470794) (lf 138553498501216) (lf 16711622825)) (node (lf 129207314784459) (lf 139104933028021) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 2885902347) (lf 1695823) (lf 14020102025498824900668) (lf 2885902347)) (node (lf 8117288054694580748428) (lf 118761685926038) (lf 3342663) (lf 8117288054694580748428)) (node (lf 166029477363750) (lf 778319) (lf 131951059927056) (lf 166029477363750)) (node (lf 1548465) (lf 132507057873069) (lf 1548465) (lf 1548465))) (node (node (lf 139279) (lf 16175079629) (lf 3162371) (lf 139279)) (node (lf 10805813393) (lf 1117012018962530504) (lf 3539291) (lf 10805813393)) (node (lf 434227) (lf 16242229475) (lf 123155772080156) (lf 434227)) (node (lf 118211393167559) (lf 16175145137) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 10403111059) (lf 133605092925651) (lf 3473695) (lf 10403111059)) (node (lf 3825541159) (lf 53332555816989) (lf 3506539) (lf 3825541159)) (node (lf 16443220149) (lf 13282196226605859799080) (lf 126458199326806) (lf 16443220149)) (node (lf 15638143177) (lf 68727597867123) (lf 15638143177) (lf 15638143177))) (node (node (lf 1269787) (lf 14832804051) (lf 3309881) (lf 1269787)) (node (lf 4094009387) (lf 123709890863261) (lf 3391869) (lf 4094009387)) (node (lf 172627352502314) (lf 130307900334283) (lf 138553901154406) (lf 172627352502314)) (node (lf 129206509461643) (lf 1135043461982617780) (lf 129206509461643) (lf 129206509461643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8822c6c12d0a31 0x76c0da458f8622 0x164e0ea822a8b23 0x11622cac03f0241) (w 0x23405744598a0a 0x16660ed82c08b2f 0x158a2cdc33b069d 0x1164262459d811a)) (q (w 0x115c281843088b3 0x167e28284c488af 0x13142d0c5050a05 0xca619485a38862) (w 0x1352240c5050901 0x168427a44d588a2 0x16960fd82d08b43 0xdca2d3c1dd06e5))) (q (q (w 0x8442c845a981d6 0x140c28284e48b57 0x8c411b81b48b5b 0x8de22a84628463) (w 0xe6424b84f309c1 0x35c08f4399835a 0x13862868430892f 0x118c21884550a1d)) (q (w 0x11bc273845e88c7 0x16c604680b08b5f 0x4822d9c5ab0455 0x76c15045b581ee) (w 0x16bc05845b783aa 0x16ee0a981448b73 0x16aa2dec1990145 0xb5419785bf84fa)))) (q (q (q (w 0x132426345c185ae 0x12a627384a88b87 0x11c4255c4c90955 0x171e0c980ce8b8b) (w 0xc9a227c44f08ed 0x141425b445988b2 0x12de229848888ef 0x116c282c5010905)) (q (w 0x12de25b84bc8b93 0x126a23bc47709f9 0x172e23481ad089a 0xbe42e6c2330369) (w 0x17322e7c32f05fa 0x142421845cd85d2 0xbf417c81b48a13 0xbcc0f982d68ba3))) (q (q (w 0x1756132829c8ba7 0x5a2228c45108dd 0x1c04a45d782da 0x8b40da4095812e) (w 0x176609e8180812f 0x12ca23cc45308f1 0x113c22e44b389ee 0xedc22a84e88bb7)) (q (w 0x118423c816a89d3 0x11bc273850a88f3 0x1776091846f8862 0x6d22efc45508e5) (w 0x140427f42f385e6 0x118622984608bc3 0x114e22984c7064d 0x11a2263c4950359))))) (q (q (q (q (w 0xb52226c0c7089a 0xfac20a446980c6 0x17961f583d68bc7 0x17422f3c33b0709) (w 0x140425c45e9848a 0x17b61f584108bd7 0x8942f7c4a908bd 0x10dc21985748be3)) (q (w 0x10e421e85748be7 0x17de21a85328beb 0x13dc25345f98a72 0x17ee0fe82d0894f) (w 0x17f62b6843b0af9 0x17fe09185af0165 0x1432300c0810a81 0x118c059450d8992))) (q (q (w 0x15c421d85868c07 0x8641d645f58bea 0x63407b81828c0b 0x32406681788c0f) (w 0x182e27b84ec8c13 0x844103460d890a 0xf0410c83aa840f 0xb6410982048757)) (q (w 0x35c2b1460f85aa 0x184e189852c8c23 0x119430ac4f9087d 0x13aa30bc0c70002) (w 0x3dc09244eb8a02 0x110421f80008c33 0x73e0ea81ce887f 0x8aa220c3df0791)))) (q (q (q (w 0x140423541cf839e 0x9c07c44838906 0x187611a81b48c37 0x122a30fc05f0011) (w 0x120427e445588aa 0x122e0fd822a8903 0x188601380290715 0xbca311c39b0709)) (q (w 0x139c26e42f385de 0xfea313c4870c4b 0x18a6217842902be 0xdea315c1430301) (w 0x140426c462d81ee 0x18be0aa814489b3 0x136a1dec3bd0751 0x5fa26dc4ed09ee))) (q (q (w 0xa2c21744ed88aa 0x173617385cc8c63 0x7ec16c4633865e 0x18de1c784228c6b) (w 0x6d231cc3ff07ad 0xa8c14f81bf0562 0x13de27b84d28c77 0x6d231ec1c50455)) (q (w 0xa140da463f85d2 0x85c320c5b7053e 0x16fe2df82a08c87 0x6d2322c2870369) (w 0xa8a323c2b1056a 0x7540da4649838e 0x193615e81b48c97 0xff2327c1d70369)))))) (q (q (q (q (q (w 0x1946208841902ba 0xa72329c2e70c7d 0x3b41b846558452 0xea232bc411082a) (w 0x10a432cc42d0226 0x25e11980968cb7 0x1252239c4e908e5 0x12560d680010c2a)) (q (w 0x13a609f81410c2d 0xcba30ac2450369 0x6cc15f865d842e 0x91c0da465f835e) (w 0x172e2e580c68cc3 0x10a2331c1db065d 0x35c2974665850e 0x19a6132829e8ccf))) (q (q (w 0xb54335c28b07a9 0xbac216466d84c2 0x104407684148cdf 0xa8c0eb829e8ce3) (w 0xb6410982d48ce7 0x19de280845a8ceb 0xf7c21885a10811 0xc962d183248813)) (q (w 0xb1c2d0c5eb0a0d 0x7ac24a42c78862 0x7541a941e383c6 0xadc14f41eb83ba) (w 0xb440168204892b 0x176c05945a385aa 0x304127467982ce 0x3060d981b1065e)))) (q (q (q (w 0xdda33dc1390781 0x19dc25c4377871e 0x193615d864c8973 0x12ea30ac23f0c29) (w 0x2ba26ec4dd09ce 0x97410144e78102 0x2e42924677836a 0x714151467d8a22)) (q (w 0x1a0616e82ca8cff 0x59a341c3a10705 0x5dc06745db8bb6 0x10c428684b48d0b) (w 0x141c218450d8526 0x1a2608680f88d0f 0x141a345c2dd0649 0x10c427fc4ff0a02))) (q (q (w 0x6b2283c41d0a03 0x4341c5449b8936 0x167c191468d875a 0x132425a45038a06) (w 0x10c427f8422896b 0x143603b850c89ff 0x6142cfc4550a1d 0x124c23d468f8862)) (q (w 0x10c40b3850f08f7 0x13fe0c684fe8927 0x5e14e8017053d 0x19240e3800f0455) (w 0x1a4e0c681808d23 0xa7234ac47b02d5 0x195a34bc017039a 0x1dc0574699856e))))) (q (q (q (q (w 0x16b62d684308d37 0x106234ec3590689 0x1a7e1b4835101d2 0x1a8610180030395) (w 0x72e1a880190395 0x16a41aa46a3869e 0xd8420845a9869e 0x1a9e1f584288d4b)) (q (w 0x1aa607781e1070d 0xb42355c08d0309 0xb2a356c1f705d2 0x12640d646af811a) (w 0xf6c0ab83fe835b 0x40c1cc449987aa 0x1ac615b86968733 0x10c2359c10701f1))) (q (q (w 0x132425e45038a06 0x13262cf8430897b 0x80a2cfc07702cd 0x1ad61c28383005e) (w 0x134a264c4c90301 0xbe421444a7894e 0xb2235bc3f109a7 0x16922d0c4310b42)) (q (w 0x174421446b985ce 0x1af60e2829c8d77 0x2c235fc0410161 0x165a360c0410be2) (w 0xc3c34045978632 0x30617d80c08d03 0x1b02345c30f0d15 0x112400046c1863e)))) (q (q (q (w 0x112e22580008893 0x2221c4430001 0x111c0004445888a 0x111e23280c68003) (w 0x10c2063c467018d 0x142c21844658a1e 0x119e27c84cc8863 0x1112221c4fb0885)) (q (w 0x138c000444589e6 0x112626184488003 0x112a0d6c4c30359 0x8641de444b8922) (w 0x124618e869a877b 0x1432261c4370d15 0x17ac25244cd863a 0x138e0428692894b))) (q (q (w 0x33a279c5ad0769 0x9fc33544f98272 0xf5c14083da89f7 0x14362f780b08a17) (w 0xb2a269c65909a5 0xb8c042842308ee 0xfb43524423831a 0x17be2f586868a1f)) (q (w 0x9b232cc06304d9 0x112c268466b80d2 0xf62349c3370d17 0x1434111469b84a2) (w 0xe3c279450d8082 0x1b0e15d850e89e7 0x1b162708461015d 0x1a120f1c25703c5))))))) (q (q (q (q (q (q (w 0x4341d6425782ea 0x1b1e03782a08d0b 0x1b2619883dd0789 0x187a365c39b0d69) (w 0x172a366c29f002e 0xec21cac397072a 0x56406746cf8b5a 0x112c24f81bc8da3)) (q (w 0x196e1fa865a893f 0xb22369c251053d 0x1b236ac08305c6 0x16605280a300b2) (w 0xb1a36bc0130545 0xc140da42c783d2 0xa1433246d98606 0x9c236dc6290ccb))) (q (q (w 0x1b76150829d00c6 0x1b7e0e18363069d 0xf02370c335078d 0xcec24c46e383ba) (w 0x1b9619d83828933 0x1b9e1f8825f07a9 0xe0a374c0630011 0xb02375c39d03ee)) (q (w 0x4ec0d442c183ae 0x1bbe0e1829c8ddb 0xd42378c157019d 0xffa379c35503b2) (w 0x84c35a43ff8362 0xa72109c33b0dca 0x116405746f583aa 0x1be60ed86f48def)))) (q (q (q (w 0x1bee35a83cd0855 0x9be16b806704dd 0x1bf630a82b1065d 0x1bfe0d881d50db9) (w 0x1c060d881c30db9 0xb5a369c06f0da5 0xcd41e2470383c2 0x1c1e00786e88e0b)) (q (w 0xbd617a82f10369 0xe0c1c5821d0d09 0x114e22984e08d0b 0xd441a7801901b1) (w 0xe761ce83828e13 0x1c2e15c82b30369 0x1a8a386c367069d 0x1942351c34f03ae))) (q (q (w 0x1c3e1b086a50516 0x1c4614282170b21 0x1c4e0d8836b0ca1 0xb52137c26f05a1) (w 0x6642174715811e 0x1a0e0fb86828e2f 0x194238cc01500f1 0xf12328c1b103ba)) (q (w 0xff238dc5090c16 0x94c0f1471d82be 0x1c7e33880ce83c7 0x10b234fc69f0e11) (w 0x85c0da47218226 0x1c961d3842a8e47 0x19ae1ea866b07ad 0xd3a393c00300f1))))) (q (q (q (q (w 0x9f42d24729838a 0x6ae0d581bc8e57 0x6f60d883f50cad 0x6d2396c2810369) (w 0xe8c215472f87ea 0x196e32d81b48e63 0xb5a399c1dd0821 0xe84314473585ea)) (q (w 0xa143954629836a 0xe760fa839c8e57 0x171a39bc3df0841 0x6c418445c7832e) (w 0x1cee03b80b28e73 0x6d230ec22f0c39 0x1cf61cd81db0cca 0x1c5233dc3650cf5))) (q (q (w 0x9f4138426b84d6 0xa8403186bc8e2b 0x17c33f473f838a 0x77c2d4474180ce) (w 0x7043864743869e 0x1d1610c81b48e1b 0x60a3a3c2550521 0x17443144749896e)) (q (w 0x171c10e842a8c53 0x77c1b6840d036a 0xe94397440d850a 0xdb42e3842f085a) (w 0x68c20c472f86d6 0x137e25584de8e97 0x60a27cc13509f1 0xe9c12b474d88aa)))) (q (q (q (w 0x1d46116864c8e9f 0x1cba3a9c1770831 0x43c215440d881a 0x104c14383fc8e5f) (w 0x1d5604282c887fb 0x1ba22d4c33b0b51 0xcec1c546e9802a 0xd6c1ae83948eaf)) (q (w 0x21c045844a86bb 0xbfc17d81b4872b 0x1d6e17c842e8eb3 0x1d76143827d07a9) (w 0x554216475f8676 0x18fe142863e8ec3 0xafa32cc27d0cb1 0xcec34647638cc6))) (q (q (w 0x77c0da468d8dca 0xcec3af86a30ecb 0x284088803a8d47 0xc640584111813e) (w 0x120431b47678106 0xb523b4c18d0c0e 0xf7420b476b85e6 0xa7437482a0882f)) (q (w 0x11ce23981228edb 0x1dbe0da828505a9 0xb6416b827f0e45 0x1dce0ab81448ee3) (w 0x33a3bac3db07aa 0x9941ed4777821a 0xf540ab83da8ef3 0x3fc30b477b84ca)))))) (q (q (q (q (q (w 0x1dec0a283da81ff 0x19d43b7477b84ca 0xd5407580d88edf 0x1a2c19c477d869e) (w 0x192413e82a08673 0x120c0bf41c7838e 0xe2c34483828907 0x1a2e0ef83528d13)) (q (w 0x1dbe14f86730edd 0xd2a3bfc1c506a9 0x7543b84781836e 0x70c0da47838456) (w 0x1e1e0e2877c8f0b 0x47a1e4c4eb0791 0x50c0b247898bbe 0x18f42df867e8f17))) (q (q (w 0xa5c2d945bf838a 0x7141a9478d84fa 0x77c0ec82a08f1f 0x1e4e06b83348f23) (w 0xe220d3c1a70829 0x1e560fb82d7043a 0xd52241c4830249 0x185a3cbc0110026)) (q (w 0x15b23ccc0f101ea 0x9843b5479b81ae 0xa1c209479d836a 0xd44384869f01d2) (w 0x4fc0c4817e850f 0x1e8617d80968f3f 0xcba345c1c10d15 0x16ec20a47a38ea2)))) (q (q (q (w 0x16ec3b284128f4b 0xf5403487a50ecb 0x10aa3d3c3eb07ae 0x1e9a3d4c3a10c5e) (w 0x1a43d487a50eba 0x1e9e1f583d707aa 0xf5c1ea80690ec9 0x8541c547658eba)) (q (w 0x7e407c47a9870a 0x33410c838303f3 0x1a43b287a9028a 0x14523b2c3d707aa) (w 0x180a3d5c04b007e 0x1dc14847ad8096 0x1ec6040853a8f5f 0x1e923d9c0810a89))) (q (q (w 0xf5c1ea80690eca 0x19e603b86788ecb 0x11921d8c43d0761 0xcec1aa44ed89da) (w 0x1ed619d83508f4b 0x10a21fdc63107f5 0xfec1fc46318e42 0x1134268833687f3)) (q (w 0x8860f4822087f7 0x33a390c2150c8d 0x197418547b782ea 0xfac21547b9865e) (w 0x1ef610e83a88f77 0xc2a34dc3dd0d35 0x10b23dfc1af0362 0x1e23dec42b0f7a))))) (q (q (q (q (w 0x19823e0c29f002e 0xbcc18446618482 0xa2c36c82170ba2 0x80404882d68f87) (w 0xdbc0ea834e8f8b 0x1f1e0d8861486df 0x1f2607480e70351 0x1f0e21587c3085d)) (q (w 0xf2a3e5c3610781 0x13641bc47cd8c16 0xb2a3e7c0f70d0e 0x129c1a247d183d2) (w 0x1b7400281cc868b 0xe3c36747d384e2 0xcec3b246cf886a 0x1f5e07b83788fab))) (q (q (w 0x75e0ef81d70b35 0x14b23ecc3670369 0x93a3edc5370556 0x14a23eec1b10366) (w 0x92c3d547db8fb6 0x1843b947df8472 0x1d7412f829f07aa 0xdb41d547738a16)) (q (w 0xa740ec84188757 0x1f861d0842e83b3 0x25a3f1c2ed0b81 0xa2c19747e58562) (w 0x19123f3c2bb082a 0x1c443e1842d0432 0xad431f464583b6 0x43e08783bc8fd3)))) (q (q (q (w 0x1aba1dec2990cb1 0x10cc39b46598632 0x18de21a86368d5f 0x1d1a39bc31d0f5d) (w 0xc6436a4315862a 0x1afe18f86be8dab 0x16c237fc1db0dfd 0xc7439d45b18632)) (q (w 0x1d1e21e83268e77 0x1da20ecc2b903b1 0x3241d54769886a 0x102621984088757) (w 0x1432281c43d0a05 0x1403e450d863e 0xc44111407b80f6 0x1d1e188874680fb))) (q (q (w 0xb1a281c3110a05 0x2ec2a442c7862e 0x142c31c47af8aee 0x1b5e00786d68c73) (w 0x24e00180050125 0x72a3f5c2db05a9 0xd1a0e5c59b0676 0x7ec3c147ed8666)) (q (w 0xbc08680fa8fdf 0x7a421140fb8702 0x15640dd857e821b 0x129e25382248847) (w 0x1fc61a886f306e5 0xe141c1802f01f1 0x1b9401786b28fe7 0x634357402f8bce)))))))) (q (q (q (q (q (q (q (w 0xc0ff81ce8d67 0x158418a855c8feb 0x7a41be455d8ae6 0x1fde02f80788ae7) (w 0xdf23fcc4770841 0xfe439244dd89ba 0x76c20c43a7874e 0x9443f547fb83ba)) (q (w 0x10cc28086ae8fd7 0xb2434d84208a03 0x115c25e84fd0d37 0x5dc20947fd89c2) (w 0x20060a181668fff 0x1ede20987ff0f6d 0xd8434f82870c9d 0x1a7e18c852a850f))) (q (q (w 0x149a3ffc6130b9a 0x1ffe3ff8803863e 0x1542402c38b0a61 0x109c1e0480781ae) (w 0x191420c48098826 0xe961d287c29017 0x1052406c3f5036a 0x202c1b5880d081a)) (q (w 0x202e040853c881b 0xf1a406c0b10b62 0x50c19987d709b6 0x203e1b0870889b7) (w 0x150a408c5c70819 0xfac20948138102 0x153c0f48560902b 0x202e046880a902f)))) (q (q (q (w 0x204409c836d1011 0x1d3e3a7840d881a 0x1032404c5d1065d 0x103c392481184ae) (w 0x65c09a840d0782 0x14a21e0c74f1022 0x8c01d440d80ee 0x144201dc0a50142)) (q (w 0x1714111440f807e 0x7841bd45c58242 0x1e242324725871a 0x1e26132876e8e9f) (w 0x20460ea81db0ba9 0x3fa40cc4350861 0x76091811f003a 0x5aa07fc16d0351))) (q (q (w 0x53c063481b8282 0x12c2a7481d81be 0x27401b8306903f 0x12d42ae48218142) (w 0x208e1c787d68abb 0x892412c061053d 0x10d427948278376 0x1d263a482ca89e7)) (q (w 0x20a6046803f0161 0xcda0afc15f0c71 0xf941fd4639899e 0x35c1a343fb87be) (w 0x22c21f482b86b2 0x1d363a68464905b 0x5aa0fac1f5070d 0xb22417c06f01a2))))) (q (q (q (q (w 0x1fe612883dd0ff2 0x1a6e2f085eb0d35 0x170617680c30b81 0x20c61f781750829) (w 0x1d52419c075087d 0x1914197483585be 0xfa613b83e8906f 0x20e630a82bb065d)) (q (w 0x1afa41dc3eb0859 0xb7c229483d88c6 0x20fe19887d685bf 0xcec2cd839d050d) (w 0xd2c0e9835e850f 0xeec38441d3868e 0x5c4069816486bf 0x21c0a0868e82e3))) (q (q (w 0x494056816a8777 0x35406986169083 0x5fc045818b1082 0x177c3cf83bb0d1e) (w 0xeee232845508f6 0x1b8230bc0871059 0x1c441946e1903a 0x20b6174864c903b)) (q (w 0x3d406a80d309d1 0xabc191483381e2 0x13b607b84ec855f 0xcd41e383e90795) (w 0x111c226846709e2 0x113619d87a687d3 0x31c19a83e1078d 0x11422443e1899e)))) (q (q (q (w 0xfc421644f1808e 0x210e23180b48f4f 0x1a6a422c5af0241 0xe5234dc2dd011a) (w 0xac3c140498092 0x1a6a423c38b0c42 0x5fa2ecc08d0bb2 0x77c36c469b81ee)) (q (w 0x77e2f188151076 0x101c205827b07cd 0xf9e0f4862c84f7 0x492203c2470ba1) (w 0x1242205c0b30b5e 0x1d922d7c0770bb6 0x144a1e8c3d107a6 0x12c05943d3807e))) (q (q (w 0xa1e1b082868bb7 0x7d2316c3eb0cd5 0xfac38f41f58742 0x16b62d683b68e3f) (w 0x1b122eec0d70bb9 0x4f42644815811a 0x212e1b084189093 0x28a426c4610ecd)) (q (w 0x1404c484f806a 0x66c42748518006 0x213e07b85828337 0xb22429c1430991) (w 0x15520f1c2cb03c6 0x16ea42ac553071e 0x215e1ea83d700d2 0x104a42cc681031d)))))) (q (q (q (q (q (w 0x18340c2485b87de 0x3dc355460d8796 0x3dc26e86588d57 0x107623b841c89bb) (w 0x160a23bc0d70fd9 0x21762c285810782 0x14f402580bb1019 0xda42e3485f8a9a)) (q (w 0x2ec05e851290c3 0x3340c987bc8a27 0x219611b80b090c7 0x120a433c0f70b01) (w 0x4b428a448381ee 0x20435f45158aaa 0x21ae05d84e690d3 0x1492436c0b90a7d))) (q (q (w 0xe6c33d486f8176 0x21c604685688cf7 0x1b2439c0bd0a21 0x27604e80a3051a) (w 0x28e05f81330351 0xa363d687b10d89 0xe223d8c39b0fe5 0x42c01c81150406)) (q (w 0x42e2d8856a8073 0x15aa051c1950145 0x85c1834115811a 0xfc04685168713) (w 0x14ea057c0b3015e 0x169c39447698ed2 0x21d60e282a08b4f 0x1cc2397c72f0f79)))) (q (q (q (w 0xb041514731832e 0x7142d942c1853e 0xe8c1fc873090ef 0x2fc05043f9832e) (w 0x16b61ac85ac90f3 0x21ee27385970a79 0x48243ec38f0a0d 0x18dc2b345b98b72)) (q (w 0xc6e18d882690ff 0x20d2110c3170441 0xc4c4354827861e 0xfe606683f8906b) (w 0x134a157c43b055d 0x3341d344d385f2 0x19e618e8678874f 0x1eb2189c3130ded))) (q (q (w 0xc7c41e46f7863e 0x176618785d8863f 0xaba16fc30f05bd 0xc5c3e842af8622) (w 0xc461f884d2861f 0x20a20edc1db0ca1 0xc5c0f143198632 0xc5e21b85d883c7)) (q (w 0x1472269c38f0add 0x176607b8867025a 0x1852328c0850a91 0x2e43b347ad85ce) (w 0x148c2b58549007e 0x1f462d5826e8ecf 0x1462414c18d0a49 0x15c2289c51310da))))) (q (q (q (q (w 0x6dc363483d8b1a 0x21ae09e84e28d8f 0x1ca43bf80eb0b4d 0x1ca613282d08b4f) (w 0x21b60c680810301 0x1aca377c6ef0369 0x4f435542e385c6 0x2206231880c8d67)) (q (w 0x1532441c28b07b1 0x7ec3444885902a 0x222612f83d8910f 0x1ec43118109074d) (w 0x188c08487b0874f 0x1d860ab87609117 0xb60168025039d 0x19e032806707b5))) (q (q (w 0x14a20e7c4fb060d 0x72419f431d863a 0xc0fd848b0d12 0x223632386128393) (w 0x140e382710c91 0x6bc1d086ba838f 0x1aee1f888888c93 0x18ea444c3ed0d31)) (q (w 0x18ee116809704be 0x93a32ac65505a1 0x804168488f83b6 0x97404b48918b46) (w 0x225612f86bc9127 0x195244bc1f30c8d 0x200c309822d111a 0xc7440186131126)))) (q (q (q (w 0xc4404b431d8d3e 0xc72309c239045a 0x9842d1431d8ffe 0x1e142ea46558366) (w 0xd4407383aa8d3f 0x1ac2073c80f06c2 0xeae15b850f04be 0x69e1f581a71075)) (q (w 0x9fc14586bd0d31 0x8441024785856e 0x1ffe30a8532840b 0x13a2401c6530ca9) (w 0x1b2407c0f501e2 0x76c33b406d80ba 0x10e4219858883b7 0x1946328856a8cef))) (q (q (w 0xa8243fc87f0ac9 0x161a009c013001e 0x432446c433086a 0x14c4293852b071e) (w 0x145a086c31d0a66 0xc7440a86030082 0xb22442c31d110a 0x1852164c31d011a)) (q (w 0xc74270489985f6 0x21ce439852c9137 0xc740f4808d0e91 0x2140c68748913b) (w 0x227e0f48749863a 0x159c29e838f09fd 0x18da27fc31d111a 0x13f41bd830f02f6))))))) (q (q (q (q (q (q (w 0x138422b8625097a 0xc741c784351032 0x43608685428c6f 0xc9240cc30f0a61) (w 0x21243fe4325863a 0x13ec18547fd863a 0xc2e109833b043a 0x1852424c24b0a2d)) (q (w 0xcb43dc43ab8756 0x2286185869704fe 0x203244ec0f71139 0x202c02586070b92) (w 0x10cc3434607863a 0x3dc2f587490a8e 0xc7404681e9061e 0x63421987fc8e93))) (q (q (w 0x2343a485430b06 0xb6c3df85270756 0x181c05c88488757 0x149c1d585650a7a) (w 0x8dc12587668757 0x15ac328830f097e 0xb6c29383ab0b0a 0xeae44c87bf1142)) (q (w 0xc1e0d781b1060d 0xc7406b846f0249 0xcec10e81ce88df 0x143c1c441cf8426) (w 0xcf427d83888c0f 0x17ac40c46078c0e 0xc7404682db0d0e 0x181c2f946518a4e)))) (q (q (q (w 0x1a5a2f9c3ab0ca2 0x17ac303c2c904a2 0x1d9e18e87498d0e 0x17cc0e7830705b6) (w 0xeac29645f38756 0x11ba1d5c5f3086e 0x14aa2f9c04b01ee 0x18da1d5c5390756)) (q (w 0x20fc1ea463783d2 0x141c1ee82c904a2 0x13642f588550aa6 0x1ff618e888d0d0e) (w 0x1ff429886370a65 0x1ff631283e68c6f 0x18de1d582db0c6d 0x172c1fd81e506ed))) (q (q (w 0x1b3c279812f06b2 0x91c43f85170316 0x17841f283e303a2 0x1a1c43e875909b2) (w 0x159c44682db09fe 0x4be18e85650ad2 0x140c43e84030d9d 0x15940978561063a)) (q (w 0x18dc2a685670ad2 0x4be1d5888d05b6 0x74634385eb0591 0xc2c3a4437784a2) (w 0xeac44682db0f7e 0x5121f1c31d025e 0x94416443e584d2 0x17ac3ac81d5053a))))) (q (q (q (q (w 0x223416d83e30d0e 0x181a1f1c31d0756 0x1a1c2f5830705b6 0x223409783e3039e) (w 0x4be295831d0756 0xbec17f87d90821 0xfee399869887c7 0x100e2aa87690aa5)) (q (w 0x16042a28867113d 0x70c1e6834e89ff 0xf8c3ac86ef06ce 0x172e03085ba87c7) (w 0x76614f81d907b6 0x23435887f90cad 0x178618e82db0f7e 0x10761c7841d061d))) (q (q (w 0x181e05a806f0b6d 0xb6c201889d0219 0x1ff425d410d811a 0x13fc2a1830f071e) (w 0x2340868403031a 0x4361d582db0616 0x43417d82ff07c5 0x141418b410d825e)) (q (w 0x115435983d685ff 0xc3c26e84bf0662 0x1942185c08d03d2 0xf92086c10d039e) (w 0x10541ea83d702ea 0x151420e8542839f 0x2342f0818d0a76 0xddc0ec431785b6)))) (q (q (q (w 0x73c1ee83170eb2 0x43409782db067a 0x17820ecc31d0756 0xeac097810d1052) (w 0xe40ca809c862f 0x1e4001885104ae 0x16dc14e8269079a 0x30c3ac87fb03aa)) (q (w 0x7641fd83ef062e 0xe6086812f0756 0x1d9a04ec31d03a1 0xb6c0868039060e) (w 0x14e429583ab0bee 0x43633b858a8073 0x15c2097c32b0071 0x4bc1c441d989a6))) (q (q (w 0x150a01cc039050a 0x17ac18e82c70eaa 0x115a097c31d0d0e 0x163c29f4257863a) (w 0xc3c14e8085036e 0x4bc2f584ab04a2 0xc740f4868709c2 0x1534413853a858f)) (q (w 0xc7419343078a9e 0xc5e10b8308861f 0xc9e2b788170cb1 0xa7c3ba806107b5) (w 0x17ac229832686ef 0xb6c193c31d0d0e 0xe3e1cd86e28713 0xcec10e86e70611)))))) (q (q (q (q (q (w 0x9fc18b43ab8426 0x6bc39c43e38d2e 0xf8e2e883e287cb 0x84c1f1824507c9) (w 0x17bc3aa43e38736 0xeda1fdc31d0a7e 0xd6415683b10732 0x15142a082af0a06)) (q (w 0x12f43aa83070a8e 0x115c27084c509ca 0x153a156c31d0642 0xe662b785610616) (w 0x159c2aa830b0b01 0x217c21d84628763 0xc9c201c31d0ad2 0xc2c42e43278732))) (q (q (w 0xc9a20ec43b0aae 0x100c20e832790de 0xebc20d82db0732 0x15a222bc0390bd2) (w 0x10761cc843b083a 0x153a231c5c90309 0x134e2fa856f058e 0x17d416d83270731)) (q (w 0xc9e01c84570ba2 0xe662ab84390aa9 0x13762c184390b01 0x13fe2b484390acd) (w 0x5c1ec806100f1 0x12c4214503853e 0xc7404e854d1016 0x137418585688a7f)))) (q (q (q (w 0x1bc29f84390732 0xf5c19e81c30542 0x140c1288269028a 0xcf2185c8630762) (w 0x6bc1ea83b18dde 0xc2c19345038362 0xc2e01c82db08ae 0xcf42db871903d5)) (q (w 0x15942f98562864f 0x138425e82c90a9a 0xc9c36f8457863a 0x106c16d83af083a) (w 0x140c13482510602 0xc9e18580390db2 0xe2405b86090351 0x17d40cc872f0f7a))) (q (q (w 0xe4193830b0602 0xe243e785648713 0x17d40a283d70662 0x140c134832710c6) (w 0x664215838d0db2 0xc7401c830b0602 0x153c21d855684d3 0x9a41f887228617)) (q (w 0x18541f243278072 0xe413483f1064e 0xc742f78306864f 0x14ec05d828c860f) (w 0x20d42a14389863a 0xc7427082c708c2 0xb1e2fa84d30712 0x1bc16384030ac1))))) (q (q (q (q (w 0x17d409742c7853e 0x159c05d8746825f 0x131409785610a7a 0xb1c128830704ae) (w 0xe416d85d10bea 0xec41bb412f864e 0xc1e04e852a858f 0x12ec254804b0445)) (q (w 0x137427f82c903d2 0xb1c12883070732 0xc9c097831d035e 0xe413483f105b6) (w 0x213c21d856e825f 0x10ec2b0430781ee 0x11ac2f582c90ad2 0x12c06b8307024a))) (q (q (w 0x1b7c22b85fd0616 0xc742fa81d0860f 0xf3418381d18a56 0xfc416d82c704a2) (w 0x4bc36c83050602 0x1df2097c2690072 0x70c37982a1002a 0x2e444042698676)) (q (w 0x1534025853d0a2e 0x1bd4128809d063a 0x10e42bd409d848e 0x17c405a42c78afa) (w 0xa7c14e806f036e 0x8dc3034307863a 0xc1c12882c9097e 0x2741cc84ff011a)))) (q (q (q (w 0xb6c2e882470f56 0xc7401c812f07c6 0x17d415683fa813b 0x217c05d8458855b) (w 0x82415685610a7a 0x1a5c128827f0612 0x2741f283ab0bea 0xdd420d82db07c6)) (q (w 0x27618e8039025e 0xe6c37d86f90369 0x155434e8550855b 0x23405a804b0aae) (w 0x1384284846109ee 0x129c34e4307863a 0x15a42b385630096 0x6dc19883070a9a))) (q (q (w 0xa7c14e837700de 0x9a418082ad0bea 0xc141818199036a 0xc740978039013a) (w 0x9a412881d084d3 0xc141818199055a 0x4bc16d809d0602 0x9fc14e409d8072)) (q (w 0x8741b3834d036a 0x171c39887bb067a 0x19c40e78175019e 0x2741f585e30822) (w 0xad42e8409d8072 0xe404e852d025f 0xc841428598839f 0xc5a0e7c1cf013a))))))))) (q (q (q (q (q (q (q (q (w 0x2740e782b7050a 0x9a618e832283a3 0x33c19e83690f6d 0xe436c81d0855b) (w 0xe604e81cf0572 0x43204ec4330a6d 0x20ac297410d911a 0x74636a853a839f)) (q (w 0x1f02182c0d70a35 0x9fc4414307904a 0xc2e18e84528613 0x15642a9885506f1) (w 0x89618e8224862f 0x73a191c3310d11 0xa1434b41cf8662 0x35c2bd428584fe))) (q (q (w 0xd36038844a864f 0x16821b4c04308e5 0xe6c3e14377863a 0x1a5c14287d28713) (w 0x120427142858072 0x120435742e385c6 0xc7405943998302 0x2c618e80b08167)) (q (w 0xb2a05ac31d0169 0xc7414942cb863a 0xa5618e82948527 0xb32148c31d0521) (w 0xc7411142cd863a 0x89e18e82268447 0x17fa1d5c31d0c05 0xc7420443b1863a)))) (q (q (q (w 0xf9618e84e687c7 0x11921fdc31d0925 0xc742844403863a 0x107618e86868813) (w 0x1a3a218c31d0861 0xc743624453863a 0xca618e832888af 0x171222cc31d0e35)) (q (w 0xc742834465863a 0x120618e880c88e7 0x1322249c31d0a01 0xc7427944a7863a) (w 0x132618e84ec8977 0x1d3a1ddc31d0775 0xc742ee44d3863a 0x138e18e874c89c3))) (q (q (w 0x214a273c31d10c9 0xc742dc44ed863a 0x102e18e840a89e7 0x2ba280c31d10f5) (w 0xc7414640af863a 0x140e18e85ac851b 0x176a283c31d1029 0x213444d431d863a)) (q (w 0xa1632982848a13 0x5dc1fe836d0ea5 0xdb61e080cb06da 0xcba1fec4b50525) (w 0xaec1f684150346 0x152a29dc5350c2a 0x19e42af453f8cf2 0xc6c0dd83448a9f))))) (q (q (q (q (w 0x19f43ef853f0a9e 0xd5c0b6813d0496 0x10541ec83310a52 0xbec13f84fb0822) (w 0x8e401c83ed0d86 0x85c0da853b0a6a 0x14ec329853b048a 0xd1629d832b048a)) (q (w 0xadc29dc63f0fa1 0x1f1c3f3871d082a 0x14ea29fc3c10342 0x14ee15d82b7057a) (w 0x117c40384a90445 0x78407780b30816 0x1ac41688385081a 0xa043d583b90b46))) (q (q (w 0x194c30a82390366 0xefc0d480b7018a 0x14ec38984150832 0xf0c19f83c10a7e) (w 0x194c41c440b868a 0x153e0d1853f8f8e 0x153c205853b1095 0x1ad2205c3450786)) (q (w 0x7421dcc23f0772 0x152c2ac854d04aa 0x14ee205852a83a3 0x6dc35286c9069d) (w 0x12cc18a8295054a 0x165c22d845d09d6 0x2dc1478361081a 0x15021a7c34504aa)))) (q (q (q (w 0x74421181bb0daa 0xa5411c8255051e 0x116c22e85eb0966 0xf0412a834f0b2e) (w 0x2dc06183450816 0x746147853b081a 0xa0430a428f8a52 0xa7c0d182b7082a)) (q (w 0x1052147c28f056e 0x18c13882810346 0xd141e1840b077a 0xd843a5428f851e) (w 0x5c14e8713039a 0x14a41a283c30782 0xadc29441cd83a2 0x8e414781d1039a))) (q (q (w 0x74602080b2839b 0x1bfa147c6c70449 0x3dc232434f85d6 0x1e1404b436183d2) (w 0x83c1da43bd8466 0x83e26284e5061e 0x106420a836b0e59 0x896025822486d7)) (q (w 0x2c2211c79106e1 0x211405944658102 0x152e06f811e8a77 0x1a922a7c2670cfd) (w 0xe7c3e5455f87ea 0x15602a80a48b03 0x162e05a82370805 0x20da2c7c8330245)))))) (q (q (q (q (q (w 0x8641c345998602 0x16b607b84528b43 0x88a2cac12d0b29 0x81c11544a5894a) (w 0x50c04085ae840f 0x5660ac842c8b5f 0x12b225cc4b90599 0x86432d44ad89ce)) (q (w 0x17160a181848b73 0x88a2edc2451011 0x78403f84ad895a 0x89a2eec2d10ed6) (w 0x7a425645e183c2 0x17be01f80b0895b 0x1ad20c1c5c90305 0x1f0a2f8c3830422))) (q (q (w 0x10d42ac45f3871a 0x17f625a82948bef 0x2d21e4c3c90839 0x2e418f45ff8096) (w 0x180e0ba885a863f 0x6d2303c6250861 0x31412086550cc6 0xfdc3de46378476)) (q (w 0x12ac44d43f7819a 0x48c2ec81248c7f 0xa9c154849a8bb3 0x4be09786da8937) (w 0xff60dd83fd1135 0x11ca10dc21b013d 0x181c1be447387be 0x194604685668c0f)))) (q (q (q (w 0x114a32bc6950805 0x172405a44538286 0x96a2e4c86d0102 0x96e149829504e6) (w 0x42621781090709 0x1fea149c33f074d 0x211a0d1c6630346 0x17c234438583f6)) (q (w 0xe9e025807c80bf 0x13ca126c0c10499 0x15c02a4469807e 0xfd4327841880ab) (w 0xfc1d840578826 0x90c11e86b487eb 0xc943f582908487 0x173a20cc4090966))) (q (q (w 0x1d440de44f38ea2 0x8442d041bd812e 0x105414082708b43 0xc01642718e2a) (w 0x193e108822a805b 0x16362b8858d0761 0x155232dc3eb0e5d 0x10e429b45f78bee)) (q (w 0x119429246778a66 0x11a604084688cf3 0x14e22abc4330aad 0x9743b5409d813a) (w 0x9841ec46878362 0x6cc188468f87e2 0x17ee2fd88908623 0x2222107c43d041d))))) (q (q (q (q (w 0x6c411846958362 0x140e21c85028d33 0x76a126c1b10499 0xbcc2ee41db8422) (w 0x11ce219847285e7 0xee22eec43d0651 0x6cc12643b98472 0x10b410e87ba849b)) (q (w 0xc43b876c8d3b 0x1e1c3bf8797038a 0x164e2c987448d4b 0xbac097872105ad) (w 0x1abe061832e825f 0x1ecc21c80810a8d 0x148421c851e8d63 0x9f439e85a28d67))) (q (q (w 0x15aa361c615047e 0x14822b5c5690866 0xb2a362c5230866 0xc6c2b144a5894a) (w 0x10e42a2455b8ab6 0x10d42a246c78a8e 0xc6c29445498a92 0x9401487708637)) (q (w 0x17e02f80088053 0x14b22e5c5cb07b1 0x8c05246c990de 0x1532011c099012a) (w 0x60c2404095811a 0x20c29540999016 0x29605482228107 0x2c2367c08d09c5)))) (q (q (q (w 0x44c35346d988c2 0x137c11141139076 0x1a9e31f807c89bf 0x155236dc2dd0ab1) (w 0x94436a46df8096 0x8e01180a08dab 0xe2a36dc6db0a99 0x1d921c5c3830eee)) (q (w 0x187c16a43ef87de 0x99400b8201053e 0xfbc1c5461f8e52 0x1984125824c8717) (w 0x904323824d8476 0x1af413f80968dc7 0x1be6388870e8ddf 0x19f2171c14305c5))) (q (q (w 0xbe43ec46fb8602 0x16bc292471385fa 0x1c660f482228b5f 0x1c6e28e80b90a85) (w 0x138a338c3eb0ce1 0x6dc112472181ee 0xe6c35b86148e47 0x5660ae81588e5b)) (q (w 0xd1a039c0731035 0x4221a3c0e501be 0x19c436841098746 0x19a338c83b0bc6) (w 0x1db437946d18676 0x70e19d81c303ae 0x1052181c3030f4d 0x3dc24b473390ae))))))) (q (q (q (q (q (q (w 0x164639585908e73 0x89a3a4c75b0c51 0x99436b474d8956 0x44e08986708e9f) (w 0x75e3af81d70369 0x147a338c7a10f45 0xca42ae4751807e 0xfac34e455d9136)) (q (w 0x29605282ca8d3b 0xb2e1a880ed0fe1 0x18e21a8c14b07c1 0x3dc2da849709e2) (w 0x13c4237833687c3 0x4ac22380c708ce 0x3dc41183e10252 0xcf443087b687c3))) (q (q (w 0x18b4324842d0c62 0x193415d83eb05fa 0x18b632781b485fb 0xe430e87111129) (w 0xa7c2e584148c63 0x1a5a2e5c25f07da 0x71431646398dea 0x1ee414584108c5b)) (q (w 0x2e42f7428b865e 0xcbc120864c8823 0x11442c784688c93 0x221a2c7c46508be) (w 0xe3c1c4464f870a 0xcbc377824e8713 0x23405a438f8c8e 0xac404b85268ddf)))) (q (q (q (w 0x35c09683688deb 0x1bd432382410a22 0xadc29b83590872 0xda615887ff0a5e) (w 0x124a3a9c2b10c29 0x84c29a8493831a 0x194c10e85390a4a 0x87616d85d10eb2)) (q (w 0x111c12984670e09 0x4161ef810506ba 0xb840d6818b018d 0x182c0a6810508e6) (w 0xd6c07284390812 0xd740d68350820b 0x108420f82e1072e 0x95c27e83df020a))) (q (q (w 0x39421c84090c16 0xcc43a140e586b6 0x1ab41288297078a 0x182c20280e50a56) (w 0xf8c12b840909ea 0x824152853507be 0xda41a183750c8e 0x14cc15b85370872)) (q (w 0xa5c24c40e58ea6 0xadc20d80e50b52 0x1d4c1b482b1056a 0x179c08481f881cb) (w 0x18a41d0833b0706 0x87415880e50a72 0x14dc37a821f06d2 0x39615a8647056e))))) (q (q (q (q (w 0x904288812d0975 0xac432386150a66 0x1daa082c0e50a62 0xad415b812f04ca) (w 0x10bc10a87288213 0x1c8422981870a6a 0x14e4084807f01ee 0x3942988647020a)) (q (w 0x1ffa082c2b50ca6 0x14dc15881050872 0x4b41b04105856e 0xac402186150a66) (w 0x14ac07285310dea 0x191c1208511020a 0x63444c852481cb 0x1442082c2db0842))) (q (q (w 0x314293852510d2 0xcbc11c86af016e 0x95c11b84fd020a 0x14e421980e50806) (w 0x97c31c41058a6e 0x14d4084c2390c2a 0x14e4072810507be 0x91414241058a6e)) (q (w 0x6b60e6832e825f 0x394097810501ca 0x10c28441058472 0x92c28882390a4e) (w 0x2dc29b85390866 0x4bc3578524825f 0x882097c0e5065a 0x124c29241f98c7e)))) (q (q (q (w 0x4bc37e82db05f6 0x14e429a86150a6e 0x4bc38781ac825f 0x17a097c0e5020a) (w 0x97414f80170bf6 0x394097852b0ca6 0x5e11f82450c2a 0x14c440181f90a55)) (q (w 0x1dca02fc4330a4e 0xa740db805f0676 0x5c287825f0a6e 0x41411c8615048a) (w 0x18c200bc0e50a72 0x1840a2405f85d6 0x1aec12f8761053e 0x5c084805f0c2a))) (q (q (w 0x234256405f81ca 0x2dc29586cb0a62 0x6cc02f833f0bb6 0x149c12585110082) (w 0x39400b86150472 0x41412e82f2820b 0x6c42ed80b70082 0x92c28882390a4e)) (q (w 0x41607280170c2a 0x97434385fb0d99 0x3941758615047e 0x6843a44109802e) (w 0x10425685310736 0x149c2ed80b7011a 0x18542af852b0472 0x424380824b0a22)))))) (q (q (q (q (q (w 0x39400b805f020a 0x17e3f78526802f 0x17b2082c5e70a69 0x194a084c1130e26) (w 0x1b5429541139022 0x44e0898038825f 0x106020828f03a1 0x18e418f82650105)) (q (w 0x175409740838a4e 0x116c0db85eb053a 0x144404086bf0d82 0x2dc06285250a72) (w 0x44c19786af034e 0x1e2097c52701ca 0x1b7403182d70126 0x6dc0f082a1053a))) (q (q (w 0x1f7404086c10a1a 0x2dc06285250a22 0x149c072832f0d5e 0x93a049c12f002e) (w 0x69e10b888f069e 0x10d40c6808509d9 0x1744292852b0a72 0x69c12386e30ca6)) (q (w 0x14cc09785350126 0x6342534085802e 0x1cc419e4093886a 0x4241f5871f0e66) (w 0x50c04941099062 0x6f434a85390a6a 0x149404080970a66 0x5c04283bd0d5e)))) (q (q (q (w 0x113c400409381ca 0x9c429a845d02da 0x1bc12e825f0a02 0x24c39f88750d7a) (w 0x25c19786af016e 0x5c0728085077a 0x2dc283852a810b 0x1af41c7806f04ba)) (q (w 0x25c116823b10ea 0x14cc21c80e50466 0x24e0428537002e 0x174429582e30a71) (w 0x314292832f0ca6 0x3940d887dd0182 0x3060428537002e 0x7742db882f06a5))) (q (q (w 0x2dc020412f83aa 0x1444097824f0cba 0x11ec25580c10cc2 0x50c201889b046e) (w 0x14dc21c80e50a6a 0x14cc0498527010a 0x10428840c1802e 0x8dc25580b7018a)) (q (w 0x44c201889b065e 0x39404985270182 0x14dc00b85330872 0x1bc31d4093810a) (w 0x149428883e50106 0x39405b80c3018a 0x10e40498403046e 0x5c29980850a6e))))) (q (q (q (q (w 0x14e443585248107 0x173c29587590612 0x44c2e68233012e 0x100c22a8083065e) (w 0x21429b843901ca 0x1492041c0170a66 0x1d6429c852b05c6 0x14dc11985cf0b9a)) (q (w 0xcbc0418535010a 0x110429c40c181ca 0x18e437f825105d6 0x182c29a8143050a) (w 0x14dc21c80830812 0x5c2998093010a 0x20e06080e5065e 0x20c062812d0a21))) (q (q (w 0xd6412b84e5076e 0x14cc21c80930a5e 0x5e0428537002e 0x16f2041c7a50a69) (w 0x3dc1dd408585ee 0xc407783ba8127 0xc604985310402 0x188419887cd0811)) (q (w 0x10dc04985310062 0x9440a180850a72 0x1e43c4876f0a6a 0xc00380330122) (w 0xcc43ca870a8063 0x94422083cb0a6e 0x18d2009c6d70026 0x4c004805104ce)))) (q (q (q (w 0xb640f082228027 0xbc42d5405184ce 0x21616c82d50f82 0x14dc19881db0d11) (w 0x21412884410796 0x1fbc293804b00a2 0x14e429a81430026 0x182c44d84ab0062)) (q (w 0x50c1dd80ef0812 0x4e29c84370a6a 0xbd40db85e105a1 0x162c03786730546) (w 0x1b5c0e485270096 0xb3c19183ca80a3 0x23c004805104a2 0x12ac305801300fe))) (q (q (w 0x14d40a1889b0812 0x4e29c84370062 0x5ac2c5817d08dd 0xa8c293806f0096) (w 0x35c1a581b70916 0x1dec198833b0a5e 0x11ec13280050e9e 0x14621884d50806)) (q (w 0x9ac042c81105e9 0x14e421b80510012 0x1ca2009c0310026 0xdf412481e105ea) (w 0x50c29a87790662 0x10c40498625027a 0x5041f0405181ee 0x177c3128143027e)))))))) (q (q (q (q (q (q (q (w 0x23e20184310126 0xcf41bf87170025 0x14ca060c26b0ef6 0x21406040e5811e) (w 0x10dc0498530810b 0x1a9a060c5390026 0x149c299804b087a 0x136c29881fb0c46)) (q (w 0x10b41c680fb07ba 0x30417b8199085e 0x21429a833f0286 0x1832042c52f03c2) (w 0x1a2429880f70666 0x1fc29a833f0286 0xb4416b872904a2 0x1de429a40fb8a5e))) (q (q (w 0xcf409e81430227 0x3ec17b80130182 0x392042c031010a 0x4c21b853100a2) (w 0x114c29a40138a72 0x78416b872900fe 0x146218862506f6 0x10f429b83c10a65)) (q (w 0x3dc02840c18876 0x3960eb861e80a3 0x193c0f083a70a4d 0x182c1e383310d12) (w 0x50c44d84090956 0x14c43f080e50a6a 0xe341ee80c100a2 0xbdc0cc842f085a)))) (q (q (q (w 0x21cc01880850026 0x4e05b852d0d92 0x14e2018c1790351 0x111a028c4370182) (w 0xbfc29a4085829a 0x146028852c8183 0xeac1e9808108ad 0x8e436185da81cb)) (q (w 0x3dc29840fb85d6 0x5e601c86fc825f 0x147a0c6c5570ab1 0x10aa0d3c523086a) (w 0x4e40678157021e 0x54c27c410f826a 0x6f60e6809c835b 0x2342b587e30a49))) (q (q (w 0x14140c2807f0102 0x1b1401f812108d6 0x104a0e4c12f037a 0x43c0d681c9077e) (w 0x4ec09a80510de2 0x43e093813d0272 0x17e20d6c0170a51 0x11a435941c9821e)) (q (w 0x2dc06180c50d8e 0x1acc09b87f083a3 0x125c20880d1058e 0x12242288461023e) (w 0x1b1c3588185090e 0x196c1e785f50b32 0x6943978157028e 0x4bc093810f0392))))) (q (q (q (q (w 0xb2c163410f827a 0x113c0b280d101ae 0x5b43588185090a 0x14ca08fc1a90b32) (w 0x3140e886b3025a 0xf3c1f88615023e 0x189c355411f827a 0x17a426e84ff06f2)) (q (w 0x10ac2168331071a 0x1a408f866f07aa 0x4f40978147028a 0x118c240411f821e) (w 0xcb40d441579016 0x43c08f81530ec2 0x1a743268108823f 0xf041fb8147030b))) (q (q (w 0x6bc1d2411f823e 0x47e08f8050834b 0xfc2fb823b034d 0x1c6a0e4c7df0096) (w 0x55c40584a503d2 0xb6c3d687590ad6 0x8e40c6824b048a 0x194088867c83a3)) (q (w 0xcbc2dd8289000e 0xea0edc0b70352 0x1abc0d486090512 0x1a40a4403b8186) (w 0xec0ab85a30caa 0x92c30a81d103b6 0xee09e823f0472 0x6a41e18153028d)))) (q (q (q (w 0xee01d81cd068a 0x14ec09685c90b11 0x72401d85f88293 0x4bc087811f00a2) (w 0x1d6410d81b48077 0x2e40a4410f8ff6 0x19840d3803f034e 0x14a403b810f0a92)) (q (w 0x68408687e7092a 0x19843d5410d833a 0x2e404c410f8c26 0x52635986c7023f) (w 0x52424a82fd0bc5 0x43c33086130c1e 0x16c08681990622 0x1c030806500d2))) (q (q (w 0x4bc0ce862f028e 0xec0aa8187027a 0x2e4206853a80b7 0xf0c0a3410d807e) (w 0x16c01d8155068a 0x51e33e8678821f 0xb52087c10f0139 0x19f404c414985d6)) (q (w 0x5240c3824b025e 0x18bc034819900ca 0x1f7c01d810f00b6 0xf5a01dc05100b6) (w 0x5fc0a1853502be 0xfc092846b0a0a 0xec09786c501ae 0x16e1a1833d030e)))))) (q (q (q (q (q (w 0x1c7420a87111071 0x16c1a287e70786 0x16e02881bd033a 0x1962bf84330af9) (w 0x8e42a880430e31 0x158c0bf84870952 0x146c2bc853f0286 0xd141e1834101ce)) (q (w 0x16c0c3812f039a 0x119202dc09d00a2 0xfc04080b90306 0x144125805a80d3) (w 0x2e60de805080b7 0x494236844f0f15 0x39c3338345025e 0x2741a283c30682))) (q (q (w 0x72405c81a902da 0x185202dc05100b6 0x4e406781750fce 0x16c02881bd026a) (w 0x39e001877c8173 0x43e2c284330b05 0x6ec29a81790a51 0x7a42b982270666)) (q (w 0x1bf418d41558586 0x5e61ed853482bf 0x5542b587ad02bd 0x12ac11c818d0086) (w 0x125c235847109b2 0x14409381bd00ca 0x16c09d86c5025e 0x1c22032c0b9021e)))) (q (q (q (w 0x18541df88030682 0x87c02183610ad6 0x4ec36281270272 0x1f1c05c810f00b6) (w 0x632021c05100ca 0x14405c80430472 0x14411c85268087 0x19626f837a80b7)) (q (w 0x14205cc2450f85 0x262087c0430bd2 0x47c29e41398e36 0x4e403281e90a2e) (w 0x16c09787df0496 0xe340cc818700a2 0x196021810f0852 0x262087c61500a1))) (q (q (w 0x43c33285db016e 0x4bc03284270fbe 0x10c0cc818700a2 0x1940d080fa80cb) (w 0x176a032c04300a2 0x202c2e240998c8a 0xa041f885a30a6a 0x116c17c8505085a)) (q (w 0x87c0a381a50c2a 0x19404c80c50186 0x10c02d80510096 0x200c29a4043825e) (w 0x4bc0a1815680b7 0x266274817e80cb 0x484182812d064d 0x3ee021812f024a))))) (q (q (q (q (w 0x1eac01f84f3034d 0x43c37d8064821f 0xbac02181dd0e96 0x174415e82470602) (w 0x10bc0d185b880cb 0x1440c2853500ca 0x101c32440658086 0x1c8c28a410f818a)) (q (w 0x12a407d812106aa 0x120c24380d108a2 0x14d41a0814302fe 0xab207dc043025e) (w 0x3ea08fc5e507d6 0x68427940fb8f56 0x64c08f818701f6 0xee01d8065032e))) (q (q (w 0xec2a180690a39 0x1940cc8187025e 0xee028810f00a2 0xc2032c3f310c5) (w 0x6b2018c1970266 0xec33b406980ee 0xee02185f90086 0x1b7429a85af0a51)) (q (w 0x1fec0ea810902da 0x10e17585d10656 0x6d207dc1990b31 0x43433180ef0b42) (w 0x14442928043025a 0x3ec33e8533002e 0x17e408784f30fba 0xee414540438076)))) (q (q (q (w 0x1be419f86150576 0x102c41c88990786 0xec02183c1068a 0x14d40a683e88087) (w 0x3c422681670302 0x13ac22780810b1e 0x116c22e852f0a0a 0x1cec21a80d301ae)) (q (w 0xfc096853b0762 0x14cc2fc8529081a 0xdd400b85110a4a 0x31405b84010076) (w 0x10e02181cd0186 0xe6c05c4109813a 0x10c29b84390a66 0x2e608481930076))) (q (q (w 0x492086c0970425 0x12fc22886590d52 0xfc18c84e708be 0x35c01d86b30cfa) (w 0x314018410f858e 0x1adc405810d021e 0x13fc18082db07f2 0x33c1d1842f05d6)) (q (w 0x10c2e3803b0172 0x4d40cb83888063 0x2e401d8031019e 0x19da018c043013a) (w 0xc401d80430cf6 0x1cb414940318212 0x10c08480310cee 0x1bb443940318076))))))) (q (q (q (q (q (q (w 0xc4028403b816e 0x10e02586ee8063 0x292028c6d91135 0x12c028409d83d2) (w 0xee40e540518062 0x47432b40a58676 0x2e601884530286 0x14d2084c33b07dd)) (q (w 0xf6429a410d84ca 0x47e19d8534821f 0x14d2097c3c30681 0xfc429a4135879a) (w 0x51e12f85348273 0x14d20aac2610a69 0xc41da415784c6 0x59e01883b282bf))) (q (q (w 0x9a20c1c031061d 0xfb429a41858062 0x64e01883aa831b 0xc920cbc3c3067d) (w 0x19b429a41a38062 0x69e01883fa834b 0x13320d6c6b70a69 0xf0c36e41bd8062)) (q (w 0x73637385348393 0x95a0e8c59b0a69 0xc420141db8062 0x7a6018840883bb) (w 0x226a0fcc0310839 0xc421842018062 0x84e27d85348413 0x115a10ac50b0a69)))) (q (q (q (w 0x1b9429a421b8062 0x8861e1826e843b 0x14d2113c66b0a69 0x1d7429a42338b52) (w 0x9163bd85348483 0xca2124c7650a69 0x1a3429a42538062 0x97e3ce853484af)) (q (w 0x14d2130c6a30a69 0xc422c42638faa 0x99e2f2853484cb 0xc2a0e5c1cb0a69) (w 0xc418942698062 0x9be3b9853484d7 0x129a138c7750a69 0x204429a42818062))) (q (q (w 0xa2e3c48534850b 0x14d2147c0310991 0xbc29a41df83be 0xa4e2268534805f) (w 0x9ea143c2870a69 0xc416f427b8062 0xa763ab8534852f 0x1382156c03109a5)) (q (w 0xc437b42b58062 0xaf601884e28577 0xa32163c03109d9 0xc4283428d8062) (w 0x71e1e181c68597 0x14d2033c0670a69 0xc423740398072 0xb86394853485bf))))) (q (q (q (q (w 0xdda171c69f0a69 0xc444242f38062 0xbee1e8853485f3 0x14d217ec3c306d9) (w 0x18dc29a42ff9062 0xc2e01884528603 0xff2187c7b50a69 0x180c29a43118062)) (q (w 0xc6601886068627 0x162a18dc0310831 0xf0c38a431f8062 0xc9601883c88647) (w 0x16b2194c68f0a69 0xc4367432b8062 0xcee1c58534865b 0x14d2181c3030a69))) (q (q (w 0xc439041c38386 0xd063688534867f 0x14d20ebc1d70a69 0x19a429a43458b96) (w 0xd3e30985348697 0xd4601883c30ab9 0x24a184c3090a69 0xc404740938062)) (q (w 0xc601880e4811f 0x14d2032c0650a69 0x42429a40a5814a 0x1584155856881cb) (w 0xd562da85308213 0xd6e2ba88270a8d 0x1fb205ac4790169 0x50c0d3435986b2)))) (q (q (q (w 0xd8605d854286bb 0x78a1b4c1430655 0x80425e85c3055e 0xb4413e822083c7) (w 0xc5425981e88443 0x1e843f286ae855f 0xdb63d0832e862b 0xad21bbc0c30ce1)) (q (w 0xd6c2b4437b807e 0xdf63e480d886b7 0x158205cc0b9063d 0x48a1bfc53d0176) (w 0x207422380d30256 0x40409040ab8156 0x48e0bd814d031e 0x5fc14780f10dc1))) (q (q (w 0x1124267848f0246 0x2a404380d701aa 0x2e40d3816b0116 0x115423d85df0286) (w 0x48e0f4860b03ba 0x5443c58793078d 0x112405584cf029a 0xb1c18580f101ea)) (q (w 0x1d403880a70656 0x177c23d860b0246 0x29e0a181dd03d2 0x44c03380610515) (w 0x4b41bd4061848a 0x44e04684b880cf 0x165a091c03f0325 0x17f410041138226)))))) (q (q (q (q (q (w 0x146c23b851c82a3 0x4b609683f4848b 0xdee03d81470461 0x159c30880bd0259) (w 0x21cc29682cb0a2e 0x54041837b00de 0x1e40a3829b0c3a 0x44a00ac07b00c6)) (q (w 0x14ac11581e100de 0x18c1288079001e 0xb1a089c07b0536 0x61c011412d811a) (w 0x14ac43780b7025a 0x44c031827f0506 0x5414c829b0392 0x12dc166412d80f6))) (q (q (w 0x8c0c3808d0c56 0x78409685610d92 0x2dc03c800f0456 0xa0c03182510226) (w 0xa6c00a81c904fe 0x2ca00ac07b0532 0x16340c184cb046e 0x32430282f70a26)) (q (w 0x7ac16d80d101b2 0xa40cb82d7070e 0x7ec1c28025004e 0x8c4004848b007a) (w 0x974245800f0c3a 0x18c0378015021a 0x8aa00ac07b0536 0x8e03d829b0e0e)))) (q (q (q (w 0xd5c13284170a41 0x1474122833306b2 0x35c0f484f700ce 0x1d4405e80b2804f) (w 0x9a033c51f0ae2 0x77423d80d70bae 0x15b405e8122804f 0x9e03380270a36)) (q (w 0x8c43c3820108c2 0x1bc30e80230006 0x4bc12e829904a2 0x8e00a807b021a) (w 0xa64128806f004d 0x1ba43bf820108c2 0x54097802303fa 0x97430e807b021a))) (q (q (w 0x1ec12e823100f6 0x9e03187268047 0x19e28e808f0a45 0x18c004800f040d) (w 0x9c00a80230536 0x5c03d400f80f6 0x7f43c1400f801e 0x8e046831e802b)) (q (w 0x21d2013c7ab063d 0x1c2c031c6bd001e 0x18c395861c80f3 0x190c037826a80f7) (w 0x44e08f864e81b3 0x47c03182410d49 0x4b63fb86748247 0x16ca06cc2db01b1))))) (q (q (q (q (w 0x60e0e280630562 0x72608f800504e1 0x85417d83b90465 0x7ae0e8811f0362) (w 0x70c0da823f0465 0x140e481eb04da 0x8440da40038006 0x9241b3833b031a)) (q (w 0x744075811f0006 0x47c3be40038106 0x1ea432540038006 0x98a002c003023e) (w 0x72a075c005031a 0xdcc00c800903fe 0x47c1d680c90fe2 0x6411c86a08033))) (q (q (w 0xa740828157028e 0x140d880030f52 0x9c200cc0eb023e 0x6600c80eb823e) (w 0x6400382290405 0x47c00187a9053a 0x10b40d0832e8033 0x1410980190272)) (q (w 0x1608f87a903ae 0xcbc0ea80c5049d 0x109401c82268033 0x10b200cc0190426) (w 0x6d42e881390342 0x47c00c81c10b9e 0xc1d081d70736 0x25e04b85f08033)))) (q (q (q (w 0x6608f8019035a 0x1ad204bc11f012d 0x87404b81b30452 0x292001c003023e) (w 0x6cc12b823904de 0xe0400c811f0362 0xa04bc0050006 0x95a052c0970e8a)) (q (w 0xe0400c81af0c2a 0x29404b80050006 0x161b183528007 0x14a200cc08d0a55) (w 0x25e0db81c5037a 0x127a052c147053d 0xaa400d8089001a 0xabc0c9821b02a2))) (q (q (w 0x12ac111400d84aa 0x61c0bf40898402 0x4e636f831e820b 0xc9c0ee847b02d1) (w 0x55e05d829682a3 0x63603183230cfd 0x4820d0c23703b9 0x19c28f417b82f6)) (q (w 0x54026887280cf 0xddc1418762835b 0xbb4169809f0d5e 0x2dc00a802103fa) (w 0x54026867d035a 0x27e176867c8043 0x6b404f889305a5 0x5402681fd0042)))))))))) (q (q (q (q (q (w 0x3c2db80288043 0x3e0fe82d9002a 0x5401e80770325 0x3e00785290042) (w 0x14643cd803f0169 0x181411e851301b2 0x4f40a2806f019a 0x1ae417783090c82)) (q (w 0x164c10c82e1021a 0xe141c387f5032e 0xac03f81fd000e 0x5600780250122) (w 0x5419e80610059 0xda42984021801e 0x3c00a807f0042 0x3c04886c8802b))) (q (q (w 0x8411d867c8043 0x86a010c00f0122 0x18f4294807f00ee 0x3c01281fd002a) (w 0x43416a400f8042 0x860288526802b 0x7e0bf801f0301 0xb7410085c30309)) (q (w 0xba012c5390a56 0x802014c11f06be 0xbca015c1bb0e9a 0x82c134402d80fe) (w 0xbe10084ab0446 0xbd2026c2b30689 0x13402c8039050a 0x62407a80aa816b)))) (q (q (q (w 0x774163830b0bbe 0x90a055c0a70172 0x14cc2c0839f032e 0x2341b485310156) (w 0x26c29580fd0266 0x5d40c8803a81b3 0xb1a07ac2fd019e 0x29e05380ab0316)) (q (w 0x2ae09b81770351 0x3f6299808d014d 0x21cc29580d901ea 0x23c29840d98136) (w 0x14e4299837101ca 0xbfc0ef803b0572 0x32c0ba81910626 0xc84009886f01b2))) (q (q (w 0x14e406081f88197 0x2ac060c1870332 0x14ac05b80cb019e 0x4c43780d910e6) (w 0x8c405a40ab8642 0x3340ca8035009a 0x4c05b80d90156 0xd6437832110e6)) (q (w 0x6a2026c6090145 0x2ae29581370182 0x14c403284bb0a71 0x14c2032c5330246) (w 0x1c640f0838d043a 0x149c025807d02be 0x12ac281852f00ca 0x14ac0ed820109ca))))) (q (q (q (q (w 0xec29981a9024e 0x14dc05580cf0322 0xd402680b70026 0x196190886f10e6) (w 0x3e410181351009 0xdc01982c107ce 0x10b402c806f071a 0xe40218159085e)) (q (w 0xc0c026852b0a4e 0x118431282310332 0x66418182010412 0xc844398013016e) (w 0xce032803510de 0xde0ae8153021d 0x1e3c13781cf0a65 0x33c0768231047a))) (q (q (w 0x944348837d006e 0x13432c82c903c2 0xb74032887310de 0x4c29580330a72) (w 0x13dc10084bd0642 0xd429b80b703d2 0x284128802c80b3 0x2082016c15b006e)) (q (w 0x51c03682f300fe 0xffc087403784a2 0xc3c01b83070d2e 0xb406780ed01d2) (w 0x12ac25e809d0a62 0xe40128201054a 0x13405b80590a4e 0x194439886f006a)))) (w 0x14ac019853905ba 0x1940ce83210026 0x4b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,1058472921126355058),(2,1085494517279801510),(6,284757040223115861970487869462),(7,14698537099),(9,123160000913441),(10,990912328974418034),(11,1843415),(12,1785883),(14,747734221765796387574675292166),(15,172627352502283),(16,13824688154),(17,6107086862),(18,118205151191073),(19,113259361550358),(20,8892389116445908598898),(21,463918595677175822),(23,436892599731879950),(24,85771570905110),(26,136903626858529),(29,1085490668116574241),(32,100955858448327420265365521),(33,157236270325782),(36,224855429701647),(40,5301862426),(42,8117414166479464726673),(43,9335174025161289031864),(45,70730462468694406227099762),(47,1058466319291236430),(48,124259512541298),(49,127008090284239),(51,1135039063197351952),(52,1843223),(57,170430141087763),(60,1121523315238363340),(61,8892389116448727556303),(62,1504255607157899278),(65,1058472919313989746),(66,1747430194349965352),(68,5302206478),(71,8389533803),(73,8389484594),(74,119860592492571),(75,127007486173272),(76,94902890647218711393550342),(79,1013431426891251745),(81,101166680875153),(82,972895731307430002),(83,517976081769398298),(87,1288149349859328022),(88,157232310468622),(89,157232310435854),(92,7717732374),(99,222104838832168),(115,127008761233547),(117,1058472920119132274),(125,139103321718941),(126,1080927138594693148),(127,103365905481785),(130,172636009545770),(132,9150593986729276547159),(133,10552672637123050078222),(134,120410953375858),(136,544755278406032920444406988938),(137,1058472920723611762),(138,138553095847963),(143,129208120270962),(150,986403780873609350),(151,15705333875),(156,1080977167782985750),(164,1139534415481421978),(168,1080990361922764822),(170,120410819158130),(171,6510305309),(179,1657386792527921200),(184,170432422887465),(188,124258908258418),(189,1360120625791983630),(193,1040455223410811022),(198,69823509831548701609443443),(201,2147663886),(203,15436898419),(205,76472675437228434505547921),(208,287),(209,53332488683552),(210,1017933926604423282),(211,3758506006),(213,12027736546106740891654),(227,8043748803866770071667),(230,1139534964968824946),(233,891425031574052344718489354278),(236,8855491120847081283680),(237,413),(238,432),(241,299616249703458678612812840966),(244,420),(250,1139539912234213546),(252,416),(256,428),(258,128656686538890),(263,15200626076826045120544),(266,124259109585010),(269,2147696662),(272,8117553800061971415155),(274,22415007814),(280,14228775057),(283,3547423),(294,123709554925713),(297,6510280736),(301,846853145309220564801958363154),(303,9335038901779036323954),(304,71032915275520298536501362),(307,1139547610090455154),(312,124258907996274),(317,931043344219167655751412285492),(320,4026941466),(323,9187564045425673101426),(325,986406526230118514),(326,113260166905878),(327,7181140018),(328,1540279456911474710),(329,1139547610694869106),(330,1540278906820018198),(342,3221569574),(346,6912606222),(349,5301862422),(350,4026875930),(355,7718010906),(357,6107168790),(367,6912557070),(368,990912328974811250),(369,69823546729544850863652978),(377,50583642456090),(378,121510733349021),(380,981897978128367638),(384,8634089657373205602418),(385,1139527816330846322),(386,126453501190160),(389,7717863450),(391,1058473471284396146),(392,463919145969901590),(394,123709488226461),(395,896344759624742151614636867626),(396,58830449360938),(397,66194370657973198062354454),(398,157235464634390),(399,1745010702),(402,63779392602162),(403,131956831289383),(404,1139531116543623282),(405,7181058074),(406,6107398186),(412,4206335084793312657414),(415,7181139994),(416,1058472916428152946),(419,1612345298024603689),(421,986407080079573106),(422,224851671465990),(423,1139539363686375538),(424,67707889642668919229775894),(426,166041959661582),(429,104581233990652157318070354),(430,7717978134),(432,1053928081825996833),(436,7718395930),(437,9187564034978970435768),(438,1013428677307007133),(439,1085494518957547689),(443,136904298848413),(447,1008926173768138785),(452,1139543212648005808),(458,27447746566),(460,37783396492987538130485274),(462,1085496717980852429),(498,157232310493206),(519,1179663),(529,8855486620552029077654),(543,213856219643910),(545,216055242899462),(546,218254266155014),(548,222652312666118),(549,224851335921670),(551,3449143),(554,3547451),(560,3514655),(562,157232310493198),(573,3547447),(576,1288149350664634382),(581,1058466322848465038),(584,157236001505306),(587,166033168400426),(589,1837521980254511180),(597,3514703),(602,3514711),(606,3514715),(609,563003285842886688),(611,213310893555784),(620,3416427),(628,229707772936142854),(632,27179237391),(635,3449191),(640,1288149350664634390),(649,123155772473377),(671,1121528813467689120),(677,1360118426768850985),(679,8523382168583599734931),(685,100953792421997815033094158),(712,1058466323519627468),(713,1067469673812541582),(714,166033839439889),(718,126458467762203),(719,170430141235250),(720,15772262570),(722,1058466873409683663),(723,9150666051479267893455),(728,157236269940750),(730,166033436835854),(735,1040449725315334286),(736,123709756252314),(745,1139531116141191322),(748,11142914413083662532622),(750,62128917250080),(751,3547439),(759,157232310468625),(761,139101644226669),(767,157235464585238),(768,126454307012635),(773,3449203),(776,126458467663911),(778,16175079636),(779,26105569286),(780,166033436753934),(781,11544125583),(782,16174973135),(785,1139543212648317098),(790,8523364152535823220878),(793,1013430327178813600),(804,1121520017038639249),(806,136904298930380),(807,129207784661199),(808,131956025983003),(809,123709890977992),(815,1117016417008984224),(816,15101231249),(817,123709823721632),(830,10470162465),(831,1040449725517127830),(832,12765709902292852490266),(833,1139539913509396685),(834,9298240006267967611082),(836,129207784521866),(837,1040450824827379878),(841,4206317070394803175430),(844,13893181585),(845,172630506700850),(850,1040455773166665935),(853,172630506954802),(854,1058469622188753101),(868,15033663521),(873,118761684885527),(875,118211594018951),(877,9298140911124588765262),(880,67133519155187911042231414372339908647),(881,123709487816849),(885,1085496717980950733),(889,127008761258150),(894,1085491220020125856),(897,120960977158219),(900,127558852821160),(902,1121523315976560841),(907,139104060407965),(909,1053928084376207393),(914,1630433370859986986),(922,986399382491603098),(923,188022394642514),(924,166033437286448),(925,157236001505294),(926,1139543212648243404),(928,1040449725315375251),(929,9150666051479267909830),(931,12987016787981905813536),(936,131951059927055),(960,1612398074918617126),(961,986402131404865678),(965,170432020283430),(966,977399330801049742),(967,1044962121573064870),(971,127008760782983),(972,234210822807764998),(973,126458870366247),(975,172631714603050),(981,13825605647),(983,1135030261869674529),(984,1139543212648317100),(985,131951865233435),(994,1058466873409249419),(995,16175079625),(1003,199018853261410),(1005,136354475982937),(1007,16175079439),(1009,1013430323420307610),(1012,1013431426891849943),(1015,1058466322848104590),(1017,129758144512172),(1024,170432020283414),(1027,126457662259239),(1029,14631010331),(1031,28040432517126),(1033,128653330300955),(1038,26105536522),(1039,123159127523343),(1041,1630371792169033826),(1046,1121520017106231513),(1054,1080987065535692849),(1056,11438341440277997469723),(1061,1121528813870317752),(1068,57495520299320238845096499909224529946),(1079,10469777441),(1080,136354072559643),(1081,15033565217),(1084,8117414155484147122321),(1093,1139543212648317117),(1099,8302021240799134081227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209313,get4 s2209313 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209313 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2340a182dd0731 0xb60c381990a72 0x14dc0f1807506b9 0xec07e4033811a) (w 0x21bc016809b0642 0x21bc04d80a6806f 0x4c295808d004a 0x8f429340398642)) (q (w 0xe2429c82dd0066 0x14cc09d83690a62 0xb4439808d0072 0x9401b816d10de) (w 0x4c29580350a6e 0x5c29640138642 0x60440782bc802f 0x1c22012c1dd08aa))) (q (q (w 0x4c00b402d823e 0xce1b0856e8027 0xd62b880bb0a89 0xa8a01bc0bd00cd) (w 0xbca01cc2a10f1a 0x5aa01dc21b0da6 0x3842a5404d8286 0x196188852e80b3)) (q (w 0x132036c08d0ac1 0x17742bd404d80ee 0x1244006806c813b 0x14a4100846100ee) (w 0x10e0218562801b 0x102050c08f0ac9 0x2340284041854a 0x2ae129852c814f)))) (q (q (q (w 0x149a05ac1b704b5 0x102053c52b014e 0x80412982370956 0x1fc028404183ba) (w 0x5541a080ea8183 0x1c0a065c11f034a 0x1fc00a40cd85ee 0x560d1821b05b6)) (q (w 0xc6a06cc28b0a51 0xaac072c21b00fe 0x86a076c07701d3 0xd32024c1930092) (w 0x5aa024c04900ea 0x1bc00a40f582fa 0x71408682a50546 0x3b4294401580c6))) (q (q (w 0x1b8c3d540ed802a 0x80423080b3051a 0x3e615d85268167 0xb9c17487e905c5) (w 0x884048820481fb 0x246176832f0fc6 0xb82087c5ef0a21 0x3f603180fd112e)) (q (w 0xde2091c2a504a5 0xde209ac0f30726 0x362079c0f30206 0x187206cc06f00ee) (w 0x6d2081c33d039a 0x8bc0df873d014a 0xea052c1030072 0xee16e84c3054a))))) (q (q (q (q (w 0x6ec01582c50529 0xb540aa86608057 0xb92081c2ed00fe 0xb5a09dc4c1005e) (w 0xae417141458d0a 0xe220a3c1af0362 0x222c31187b1020e 0x4ee13c813a820f)) (q (w 0x54e138834105a9 0x3e2059c0690165 0x2ce059852900ee 0x3e619782470ca5) (w 0xa340acc07f0b81 0x31407c415b8436 0x14e4046803a818b 0x14b207cc52b0a5a))) (q (q (w 0x9e417240b38166 0x4c404785dd0e8e 0x18642da80d30202 0x11d404481f1051e) (w 0x185c04584a30982 0x1440178465072a 0x131423085df0096 0x76c10081dd0082)) (q (w 0x14a403a82c30286 0xaec05980a700ee 0x30414540898a4e 0x1dc2948089014e) (w 0x149c15d852700de 0x15dc0ec87d68113 0x6641ef810a814f 0x13c1988879078a)))) (q (q (q (w 0x1b40d182db0d4a 0x2c42408871062a 0x1d0402e84610c16 0x71c10081e9000e) (w 0x9f412882a5031a 0x16fc01e80630cfe 0x22403780770a52 0x1684064861a809f)) (q (w 0x1a2c03d859106e6 0x1e5c008812f0f1e 0x13c007854f0012 0x1dc29480630b7e) (w 0x1b2004c08900de 0x18c0c182a504a6 0x1b415583508023 0x2ba027c5290436))) (q (q (w 0x21c4008804f0476 0x64c10d8461007a 0x13e00480890402 0x1464097823d0b4d) (w 0xf401f848b0306 0xa941298193038a 0x103a02ec08900c6 0x19a03dc2a5018a)) (q (w 0x8ec12882390292 0x1fbc296807b0e6e 0x12d401e803f00fe 0x22410081930436) (w 0x24027805d0a52 0x2ce23f817280f7 0xa3c02c84f1029a 0x50c400808701ee)))))) (q (q (q (q (q (w 0x14c412985290556 0x177c01e807f0fde 0x7740c9821b089e 0x13c02e808903d2) (w 0x14aa004c07b0012 0x14a42df803d0b62 0x126a027c06f00ee 0xe542b3811b041e)) (q (w 0x1340b6800b1096 0xd4403682a51002 0x442948377001a 0x64c10d8501007a) (w 0x22410f8343009e 0x113c100846103b6 0x2aa005c00903d2 0x3603182a5056e))) (q (q (w 0x2404480770a52 0x18c159862c8023 0x17623e8172809f 0xa3c06f814d087e) (w 0x50c4008087009a 0x13c2948531008e 0x1fc3f7812f0e1a 0x64c10d803d0036)) (q (w 0x7a4227800b0022 0x2604480090802 0x148419881a50461 0x14c407b80ed0632) (w 0x1fc3c187ef03c2 0x1cec248803d007e 0x68429480090112 0xd3c033400b8a5a)))) (q (q (q (w 0x1fbc008c23b0472 0x124401e803f00fe 0x2429480890e76 0x14b2005c00b0342) (w 0x22400480fd002a 0xb2c295400b8016 0x14a403b800b002b 0x2c09180628017)) (q (w 0x2e00580170112 0x5e07b86930631 0x78404380638a62 0x11c03f87830fde) (w 0x64c10d803d0036 0x24044834300ee 0x19fc36b812c8037 0x51c03c810d009e))) (q (q (w 0x24044801b0a52 0x1dc00a40098016 0x3400480158a52 0xb2004c0890016) (w 0x6d4005c36306de 0x3608f80cb0dd6 0x49c08b81050351 0x31441686488037)) (q (w 0x27c331824e805b 0x112426886e0809f 0x5fc043839501e2 0x50c163869b003e) (w 0x77422a81e90c16 0x2a40bd401f81aa 0x13400d801f0172 0x113c2ef845502da))))) (q (q (q (q (w 0x2dc0f481dd034e 0x50c009852900ee 0x1e60048343003f 0x8c203dc8730011) (w 0xbd2055c2d502aa 0x50403140b98d32 0x14c2031c16d034e 0x18c0d48187067e)) (q (w 0x55406582d103c2 0xc7c02380450462 0xd0c05c80ab00fe 0x4c2948077016e) (w 0x152031c0790012 0x8c417880cf00d6 0x18c09b8133033e 0x185c042859e80ab))) (q (q (w 0x4a406a84e90132 0x22c090861901ba 0x177c0f4844f0152 0x4c29481dd08aa) (w 0x208c3d7406381ee 0x8c410a83290662 0xcc031832b027a 0x7e426c8055006a)) (q (w 0xce00480790226 0x14c401b80cd002d 0xd542ec883d01aa 0x1fc054808b010e) (w 0xde28981dd0bbe 0x5042c981e1002d 0xbdc0cc842f0606 0xfc28e80670656)))) (q (q (q (w 0xc7c01e8047008a 0x44c0198513006e 0x4c29480770686 0x452019c0790012) (w 0xde04686510142 0x1f5c04b820d0935 0x78419b822b014e 0x13c42258017099e)) (q (w 0x13641a1832b0282 0x114023803d03f2 0x167a02ac077063e 0x3540d484e902da) (w 0x664093812b0252 0x194401b83550c32 0x113c05b80a90116 0x14a40ee85df03d2))) (q (q (w 0x8c2033c5310026 0x19c02a81990606 0x1e401980130a52 0x1f5a035c0090a62) (w 0x1a6426783370be6 0x1540a0818709e2 0x202c355832d063e 0x14c407b806b06fe)) (q (w 0x1e401980770686 0x7e426c81dd08aa 0xce00480130a52 0x1fcc1c681670a65) (w 0xd5c364811f0146 0x5b4068801b061e 0x85409e859f02d6 0x1154019811f0462))))))) (q (q (q (q (q (q (w 0x7a40ee84e5089e 0x14a403b80b703b6 0x1ec03c80090026 0x79415384c68037) (w 0xc5c05381b90e6e 0xb6419b825b04a2 0xe540f084d10962 0x186406a80170c2e)) (q (w 0x1fc054808b010e 0x12d429880f700ee 0x13640ee85df0402 0xb0c009852903f2) (w 0x17fc04785588067 0x1dc01980558272 0x14a410084610a62 0x18c01a40338026))) (q (q (w 0x5c0f082d705ee 0x22c043861901aa 0x7742ef807f0152 0x1ae2ff8526806b) (w 0x1dc1a18033006a 0x1184298801b00f2 0x2400985290402 0x1dc01b80548067)) (q (w 0x4c294820108c2 0x19e033880a80ab 0x804230803300d6 0x24009852900ee) (w 0x5f409240338036 0x6d437980d102d6 0x1fc054814503ee 0x177c0f4844f00ee)))) (q (q (q (w 0x1ac009852903ba 0x804230811f00ee 0x1cda03dc0130a52 0x4f40bc82510fb6) (w 0x6d437980d102d6 0x113c03d82930d06 0x1dc10081e9096a 0x32c08f80130a52)) (q (w 0x1e4019801b0012 0x6dc073868880f7 0x1b403e822503c2 0x3aa042c0a9012a) (w 0x7841288689000e 0x156436d868105e6 0x153410084bd023e 0x12ac042806a800f))) (q (q (w 0x14a403b820108c2 0x47c00d80090026 0x6e03d80790066 0x1cd40aa82170619) (w 0x78411a82d905ae 0x21c30c80d5002e 0xd0c03f80a90116 0xce0ee85df0a62)) (q (w 0x78425780b50455 0x1140a080170002 0xc7c195803d008e 0x1ee10084b500ee) (w 0xcc2e9823504bd 0xd0c161807b00fe 0x14a4298801b00f2 0x1462019c0090026))))) (q (q (q (q (w 0x8ac11e80970936 0x5c22581e103ce 0x11c022803f0282 0xc7c195807b007a) (w 0xcc00c80770686 0x6c03c80130a52 0x6d2019c0090a62 0x55410b81b7000a)) (q (w 0x12c416c82d704b6 0x35400b839503c2 0x22c043861901a2 0x1dc1a1807f0152) (w 0x177c10084b50a62 0xb0c009852903ba 0x6c03c807700d6 0x4c294820108c2))) (q (q (w 0x3ca002c0330012 0x11d42688131066e 0x37406a8617072a 0x1b41aa8619017a) (w 0x7742ef85310152 0x1403581f909b2 0xd0c10084610066 0x24009852900ee)) (q (w 0x1600d83af00f2 0x6d2005c11f0015 0xce08f80cb0dd6 0x6a404681870501) (w 0xd9404b80290212 0x5b4068830f0106 0x85409e81a702d6 0x2dc143839d036a)))) (q (q (q (w 0xcc0f4844f00ee 0x6c03c811f0016 0x240098529000a 0x17fc003881e8053) (w 0x11840148019063e 0x41c00580330402 0x14a403b8005023e 0x6c03c80090026)) (q (w 0xcc44118532800b 0x19343a185390a62 0x18cc1528097045a 0x7e426c80b7069e) (w 0xc7c01f8010800f 0x4c2948077006e 0x1e40048007069e 0x18c38d4007800a))) (q (q (w 0x9c03f87e30a66 0x4c2948077016e 0x17fc04788128017 0xbb429985270a72) (w 0x1dc005830105d6 0x14100846100f2 0x1c00480130a52 0x1542ff85528017)) (q (w 0x8042308077006e 0x1aa008c0130a52 0x4407d801b9016 0x80423080070016) (w 0x4c2948077016e 0x1a22003c0050012 0x1f8c3e28153059e 0x2e001811f05da)))))) (q (q (q (q (q (w 0xb4062865f04c1 0xc089800b0cfa 0x2400980b7000e 0x6d2003c00500f2) (w 0x14fc3e3865f00b6 0x1f7c011852a8017 0x2c009852900ee 0x2400980b70472)) (q (w 0x26002800700f2 0x1c004800d0005 0x15fa001c00500f2 0xda442080d70126) (w 0x7a422780f70286 0x1c5a002c1dd0bbe 0x66c1d4400785ee 0x165417b80070a36))) (q (q (w 0xc9c06b85d30a82 0xda4420807f0102 0x7a422780f70286 0xc00281dd0bbe) (w 0x165405f851a8013 0x20419380d70a82 0x240a183691082 0x7a4227853101ee)) (q (w 0x2600181dd0bbe 0x2743a3804b0275 0xc9c06b88070092 0x2104040808b0f36) (w 0x3dc004814306d2 0x7a422781db098a 0x1420d81dd0bbe 0x1616180030a62)))) (q (q (q (w 0x14a400f80d70099 0x184442040098026 0x140a183690d56 0x113c2ef84550012) (w 0x3dc00181e903ba 0x23c2bf40058a62 0x4a4274816a8017 0x2c39c80d70256)) (q (w 0x1e7c059400d8116 0x162427880e900b2 0x3dc006857102a2 0x177c0f4844f0a62) (w 0x21c03b81dd08aa 0x118439d80470922 0x1c9416b400d8402 0x13a2003c2f7000e))) (q (q (w 0x1ecc008c12b0252 0x150439c80d702d6 0x22c023800d000e 0x124439d83e500fe) (w 0x14a429880f700ee 0x804230800500c2 0x7742ef81e9089e 0xc19e81f909b2)) (q (w 0x2e005857a801b 0x5a200fc0f705be 0x1ce406b812701fe 0xcfc0c3800b0047) (w 0x7a4227801f0152 0x2e05b81dd0bbe 0x3dc05482df0069 0x96c0d581ec803f))))) (q (q (q (q (w 0x12bc250849d002e 0x422284430046 0x11c0228141030e 0x17fc18f832b067e) (w 0x2dc03b800b003e 0x12d422785df001a 0x8040f481dd08c2 0xcf416180610a52)) (q (w 0x600285310006 0x36328808f0229 0x5e07b80110559 0x15c42c4803b0acd) (w 0x1d40b18045002e 0x86c19580b10a52 0x804230800d0922 0x21040238010801b))) (q (q (w 0x194439c80d705be 0x113c07b859d0116 0x5e0ee85df03d2 0xd6c13d80e309d1) (w 0x944080818f0136 0x5e4156848f09de 0x58402284f104ce 0x1d409e813f02c6)) (q (w 0xcac19f80b100e2 0x3420d80170436 0x80427a8461097a 0x3dc001833d03b6) (w 0x3600080050a62 0x2ec3eb8391031d 0x123c2b6857b066e 0x106c2788023099e)))) (q (q (q (w 0x61c22785df09b2 0x2c18f813f0282 0xcfc0f481dd03f2 0x14a403380770656) (w 0x400680b70026 0x62988003000a 0x962002c0030a5d 0x361e583c704ee)) (q (w 0x5e2b1803b0afd 0xe5425181f100f9 0x2b403a8527005e 0x7e04582010956) (w 0xa615d880702d5 0xa41618375003d 0x50c00081970c9e 0x8400181e9089e))) (q (q (w 0xc0cb80010c9e 0x108c02b8038803f 0x3e429380db03ea 0xc000840102e6) (w 0x2162016c16d00de 0x15a4107815703de 0x5c43cc402f8b0e 0x12840a6802d005e)) (q (w 0x11143c5847d091a 0x3c408e8119087e 0xf4022852901de 0xb1c185807100ea) (w 0x14410d80b10922 0xdd40a1801f0032 0x12f423081db0002 0x7e0f4844f0402)))))))) (q (q (q (q (q (q (w 0x15540be8011092d 0x11c3f780290aa2 0x3640c982bb007a 0x7a4227807f0116) (w 0x149a016c1dd0bbe 0xa940d182db0b4a 0x1bc294834b021a 0xb4028821b0922)) (q (w 0x1e02017c20108c2 0x14bc019c03901ae 0x11429483390042 0x1bc0388075007a) (w 0x6410d80b10922 0x41ba801f005e 0x7a427b820108c2 0xb400c401f8006))) (q (q (w 0x7c29640218006 0x35c07a82de803f 0x1dc0548005005b 0x4c0f4844f0a52) (w 0x22017c01f000b 0xb201ac1e9089e 0x4c29480770152 0x12601a801e806f)) (q (w 0x9427481010039 0x1cc09f8339068e 0x14bc06b816b02d2 0xc7c025c047008a) (w 0x13dc2ef8049005e 0xdd40f481dd089e 0x14a403b80030002 0x252000c01f0026)))) (q (q (q (w 0x36429485170082 0x15fa00fc07f00ee 0x35c3008093000e 0x1fc04688410c22) (w 0x113c07b83690286 0x13640ee85df03d2 0x64a017c00303f2 0x158a00fc7ab003e)) (q (w 0x1fc05680d905be 0xb540b6836a8083 0x7cc0b48521054a 0x14a407280e905ea) (w 0x18411a8783060a 0x64c057803d007e 0x23400f80410062 0x118407b833d00fe))) (q (q (w 0xc0f4844f0402 0x804230810f005e 0x14a4074805c803f 0x4fc0b4861701c2) (w 0xa4403873900c2 0x7a42278551012a 0x118418e81dd0bbe 0x1040c980470402)) (q (w 0xc07b802f011a 0xec0c74049847a 0x6dc01c403b82ae 0xec2b1854d0692) (w 0x1234080813101c6 0x2074156806108ea 0x1bc294803d008a 0x1244058813f02c6))))) (q (q (q (q (w 0xcac028833f0436 0xbc00f80530092 0x8040f4846109ee 0x3dc001833d075e) (w 0x68a00fc0010a62 0xc9412c827304ea 0x3c407080c7029e 0x35c16f82b50f16)) (q (w 0x1344258800d066a 0x1d405683950892 0x21c045808d0286 0x360f4860b089e) (w 0xa40b5864f0c21 0xa403b800c8053 0xdd404681e9089e 0x149a006c143032e))) (q (q (w 0x14a402880f90c9e 0x65c083800d00ee 0x86c0018001003e 0x36001801f001a) (w 0xd1c063816f03a5 0x7a422784f702ca 0xce40be80f109ae 0x158c020881d0892)) (q (w 0x23404580d90c22 0xa603a807100fe 0x14400b80330a4d 0x2c401e81e909ee) (w 0xd2a00bc20108c2 0x294293402f8246 0x11419c802f002e 0x80423080b1007a)))) (q (q (q (w 0x1d4038806f06ea 0xc02880770a52 0xdd41d780030052 0x25411e8516802f) (w 0xf415d805e8053 0x64c01f80290326 0x5c046807f0576 0x86c000801f001a)) (q (w 0x400f800d002e 0x5e01a800d8a5a 0x134409883370269 0x185c1ca857f08ea) (w 0x167406980d5000e 0xdc09086190c02 0x113c07b807f0152 0x13640ee85df03d2))) (q (q (w 0x1542003c00303f2 0x61c011851b047a 0x177c003833f0bfe 0x7a40ee8461089e) (w 0x41d785310402 0x14a403b8003016e 0x5c00680bd0026 0x16002800c8003)) (q (w 0x113c27b85df0095 0x1dc0f481dd063e 0xdd400280130a52 0x3400180170002) (w 0x1603480018a5a 0x193c003c0190436 0x86a006c003032e 0x36002800d0042)))))) (q (q (q (q (q (w 0x22200bc15b0001 0x1400b400d801a 0x340008239002f 0x6601a800d800e) (w 0x7e319822d0b21 0x441a3801d0049 0x5a40b583390296 0x1d4428d830500e6)) (q (w 0xc7c0228047007e 0x13dc11d852b011a 0x7740f485df08f6 0x7c294807706ea) (w 0x3400c80b70026 0x411c80030002 0x149c15280648023 0x14a403b8001018a))) (q (q (w 0xcba00cc0030026 0x13a00ec0b7013e 0xa9414882510d5a 0x2dc0008019003a) (w 0x80425a852900ee 0x6600680130022 0xc442ff81030c01 0x40628527054a)) (q (w 0x804230852900ee 0x150200ec0030026 0x1fc04080370b82 0x400e87ab063e) (w 0x77423d852900ee 0xc7a00ec0030026 0x92c3d5867d02b2 0x14a403b80010032)))) (q (q (q (w 0x66008800d0026 0x149c15283110085 0x8042308077049a 0x14a403b801a803f) (w 0x4410084610032 0x156a010c00d0026 0xc7c2ce80950056 0x4010801f0f56)) (q (w 0x12ac00c852900ee 0x4c0088201096a 0x442006c003001a 0xafc144821b00fe) (w 0x14331823b0cbe 0xbb41bb836d062a 0x3e00780010186 0x14000823b0061))) (q (q (w 0x2c298400f801e 0x77423d8009069e 0x1dc001800d0002 0x2e00780130a52) (w 0x2400e400f802e 0x77423d800b001e 0x2e00082390013 0x198c30a809100b5)) (q (w 0x2406182ed0dfa 0x36006800b0002 0x400580690519 0x92c33e400b801a) (w 0x4004800d0016 0x234207831e8013 0x4034823b0a56 0x1b8c00a400b8012))))) (q (q (w 0xbe2006c0010012 0x2c004800d000a 0x2c004801e800b 0x1400985290006) (w 0xb42ce40018002 0x77423d80270f56 0x4c29480770002 0x2c0018009000a)) (q (w 0xe00480068003 0x804230800b0035 0x24000852900ee 0x30026) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h23 h32 h55 h59 h61 h76 h95 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u96 := (R (R (R Z3925 u12 12) u32 32) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u27 := (R (R (R Z3923 u12 12) u76 76) u91 91)
  have u29 := (R (R (R Z3924 u12 12) u76 76) u93 93)
  have good : Claims4 f s2209313 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1898,Z3071,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z2151 98),Z3589,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u18 Z1087 18),Z2371,Z3875,(R u18 Z1087 18)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2736,Z4158,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1979 u40 40) u55 55),(R Z3200 u61 61),(R u65 Z221 65)⟩,⟨Z720,(R (R Z2221 u111 111) u123 123),Z3665,Z720⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2435,Z3916,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z2787,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨(R u15 Z309 15),(R u104 Z2052 104),Z3318,(R u15 Z309 15)⟩,⟨Z818,(R Z2275 u76 76),Z3749,Z818⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3955,(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1778,(R (R Z2907 u119 119) u128 128),Z1778,Z1778⟩⟩,⟨⟨(R u65 Z446 65),Z2096,Z3465,(R u65 Z446 65)⟩,⟨(R u18 Z981 18),Z2335,Z3813,(R u18 Z981 18)⟩,⟨(R u27 Z1344 27),Z2678,Z4124,(R u27 Z1344 27)⟩,⟨Z1852,Z2969,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1905,(R Z3094 u59 59),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z631 15),(R u98 Z2158 98),Z3595,(R u15 Z631 15)⟩,⟨(R u82 Z1107 82),Z2377,Z3883,(R u82 Z1107 82)⟩,⟨(R u29 Z1507 29),(R Z2751 u125 125),Z4164,(R u29 Z1507 29)⟩⟩,⟨⟨(R u65 Z233 65),(R u104 Z1985 104),(R (R Z3224 u125 125) u128 128),(R u65 Z233 65)⟩,⟨(R u15 Z726 15),Z2228,Z3684,(R u15 Z726 15)⟩,⟨(R u23 Z1186 23),(R Z2460 u40 40),(R (R Z3929 u12 12) u76 76),(R u23 Z1186 23)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z2802 u114 114),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R u104 Z2056 104),Z3325,(R u15 Z318 15)⟩,⟨(R u82 Z906 82),(R Z2299 u61 61),Z3763,(R u82 Z906 82)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R Z2619 u55 55) u59 59),Z3960,(R (R (R Z1287 u81 81) u91 91) u93 93)⟩,⟨Z1791,(R (R Z2935 u59 59) u61 61),Z1791,Z1791⟩⟩,⟨⟨(R u65 Z452 65),Z2106,Z3496,(R u65 Z452 65)⟩,⟨(R u82 Z998 82),Z2357,Z3832,(R u82 Z998 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2682,Z4131,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨Z1866,(R Z2991 u50 50),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u104 (R u98 Z1932 98) 104),(R (R Z3118 u123 123) u128 128),(R u65 Z126 65)⟩,⟨Z653,(R Z2193 u59 59),Z3613,Z653⟩,⟨(R u82 Z1119 82),(R u63 Z2390 63),(R (R Z3895 u12 12) u76 76),(R u82 Z1119 82)⟩,⟨(R u96 Z1538 96),Z2757,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z244,(R u104 Z2041 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z244⟩,⟨(R (R u15 Z748 15) u31 31),Z2250,Z3706,(R (R u15 Z748 15) u31 31)⟩,⟨(R Z1208 u32 32),Z2488,(R (R Z3935 u12 12) u76 76),(R Z1208 u32 32)⟩,⟨(R u98 Z1736 98),(R (R Z2880 u40 40) u55 55),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z2064,Z3335,(R (R Z352 u79 79) u87 87)⟩,⟨Z917,(R (R Z2323 u111 111) u125 125),Z3774,Z917⟩,⟨(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),Z4108,(R u18 Z1306 18)⟩,⟨Z1799,Z2948,Z1799,Z1799⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R Z2115 u97 97),Z3542,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2362,Z3849,(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u27 Z1403 27),(R Z2696 u114 114),Z4137,(R u27 Z1403 27)⟩,⟨(R Z1877 u33 33),Z2997,(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u104 (R u98 Z1943 98) 104),(R (R Z3122 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R (R Z670 u79 79) u93 93),Z2200,Z3639,(R (R Z670 u79 79) u93 93)⟩,⟨(R u23 Z1132 23),(R u63 (R u15 Z2398 15) 63),Z3909,(R u23 Z1132 23)⟩,⟨(R u96 Z1542 96),(R Z2778 u50 50),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z293,(R u104 Z2045 104),(R u63 Z3269 63),Z293⟩,⟨(R u15 Z779 15),Z2257,Z3735,(R u15 Z779 15)⟩,⟨(R u96 Z1226 96),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3939 u12 12) u76 76),(R u96 Z1226 96)⟩,⟨Z1751,(R u104 Z2897 104),Z1751,Z1751⟩⟩,⟨⟨(R u65 Z437 65),(R Z2086 u33 33),Z3460,(R u65 Z437 65)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R (R Z2328 u111 111) u125 125),Z3803,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨(R u82 Z1325 82),Z2652,Z4113,(R u82 Z1325 82)⟩,⟨(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u34 Z2128 34),Z3578,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2367,Z3866,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R (R Z1444 u76 76) u91 91),(R (R Z2722 u55 55) u61 61),Z4153,(R (R Z1444 u76 76) u91 91)⟩,⟨Z1888,(R Z3013 u114 114),Z1888,Z1888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1900 u97 97),Z3085,(R u65 Z24 65)⟩,⟨(R u15 Z622 15),(R u98 Z2152 98),Z3591,(R u15 Z622 15)⟩,⟨(R u18 Z1089 18),Z2374,Z3880,(R u18 Z1089 18)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z4160,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1982 u40 40) u55 55),(R Z3201 u61 61),(R u65 Z225 65)⟩,⟨Z721,(R (R Z2222 u111 111) u123 123),Z3670,Z721⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2456 u40 40),Z3917,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z2788,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩⟩,⟨⟨(R u23 Z310 23),(R u104 Z2053 104),Z3319,(R u23 Z310 23)⟩,⟨(R u96 Z819 96),Z2276,Z3756,(R u96 Z819 96)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2594,Z3956,(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1780,Z2912,Z1780,Z1780⟩⟩,⟨⟨(R u65 Z447 65),Z2100,Z3467,(R u65 Z447 65)⟩,⟨(R u18 Z983 18),Z2339,Z3823,(R u18 Z983 18)⟩,⟨(R u27 Z1355 27),Z2679,Z4127,(R u27 Z1355 27)⟩,⟨Z1854,Z2977,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1910 34),(R Z3096 u59 59),(R u1 Z100 1)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u98 Z2160 98),Z3596,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z1108 82),Z2380,Z3884,(R u82 Z1108 82)⟩,⟨(R u29 Z1509 29),(R (R Z2752 u119 119) u125 125),Z4167,(R u29 Z1509 29)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2010 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R u65 Z237 65)⟩,⟨(R u15 Z729 15),Z2229,Z3686,(R u15 Z729 15)⟩,⟨(R u23 Z1189 23),(R u104 Z2472 104),(R (R Z3930 u12 12) u76 76),(R u23 Z1189 23)⟩,⟨(R u34 Z1719 34),(R Z2804 u114 114),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R u104 Z2057 104),Z3327,(R u23 (R u15 Z320 15) 23)⟩,⟨(R u82 Z907 82),(R Z2300 u61 61),Z3764,(R u82 Z907 82)⟩,⟨(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z4103,(R u18 Z1290 18)⟩,⟨(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨Z504,Z2109,Z3538,Z504⟩,⟨(R u82 Z1000 82),Z2358,Z3835,(R u82 Z1000 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2690,Z4132,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z1867,Z2992,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R (R Z665 u79 79) u93 93),(R Z2195 u59 59),Z3620,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1120 82),(R u63 (R u15 Z2392 15) 63),Z3896,(R u82 Z1120 82)⟩,⟨(R u96 Z1539 96),Z2762,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z275,(R u104 Z2042 104),(R u63 Z3265 63),Z275⟩,⟨(R (R u15 Z749 15) u31 31),Z2252,Z3719,(R (R u15 Z749 15) u31 31)⟩,⟨(R u96 Z1222 96),Z2499,(R (R Z3936 u12 12) u76 76),(R u96 Z1222 96)⟩,⟨(R u98 Z1739 98),(R Z2881 u55 55),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z353,Z2070,Z3337,Z353⟩,⟨(R u27 (R u23 Z922 23) 27),(R Z2324 u111 111),Z3787,(R u27 (R u23 Z922 23) 27)⟩,⟨(R u82 Z1316 82),(R (R Z2645 u119 119) u123 123),Z4109,(R u82 Z1316 82)⟩,⟨(R u34 Z1802 34),Z2958,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u27 Z528 27),(R u34 Z2119 34),Z3543,(R u27 Z528 27)⟩,⟨(R u29 Z1032 29),Z2363,Z3854,(R u29 Z1032 29)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z2699 u114 114),Z4138,(R (R Z1420 u12 12) u32 32)⟩,⟨Z1880,Z2998,Z1880,Z1880⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u104 (R u98 Z1944 98) 104),Z3177,(R u1 Z205 1)⟩,⟨Z671,Z2211,Z3641,Z671⟩,⟨(R u23 Z1135 23),(R u63 Z2399 63),Z3912,(R u23 Z1135 23)⟩,⟨Z1546,Z2781,Z1546,Z1546⟩⟩,⟨⟨(R Z296 u66 66),(R u104 Z2046 104),(R u63 Z3270 63),(R Z296 u66 66)⟩,⟨(R u15 Z781 15),Z2261,Z3738,(R u15 Z781 15)⟩,⟨(R u96 Z1228 96),Z2525,Z3949,(R u96 Z1228 96)⟩,⟨Z1763,Z2898,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z440 65),(R Z2089 u33 33),Z3462,(R u65 Z440 65)⟩,⟨Z970,Z2329,Z3805,Z970⟩,⟨(R u82 Z1328 82),Z2664,Z4114,(R u82 Z1328 82)⟩,⟨(R u104 (R u98 Z1836 98) 104),(R (R Z2964 u123 123) u125 125),(R u104 (R u98 Z1836 98) 104),(R u104 (R u98 Z1836 98) 104)⟩⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R u34 Z2131 34),Z3579,(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2368,Z3868,(R (R Z1074 u81 81) u93 93)⟩,⟨(R u29 Z1455 29),(R (R Z2724 u55 55) u61 61),Z4154,(R u29 Z1455 29)⟩,⟨Z1892,(R Z3015 u114 114),Z1892,Z1892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1901 u97 97),(R Z3092 u59 59),(R u65 Z25 65)⟩,⟨(R u29 Z628 29),(R u98 Z2154 98),Z3593,(R u29 Z628 29)⟩,⟨(R u18 Z1094 18),Z2375,Z3881,(R u18 Z1094 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4161,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1983 u40 40) u55 55),Z3220,(R u65 Z231 65)⟩,⟨Z723,Z2223,Z3682,Z723⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2458,(R (R Z3918 u12 12) u76 76),(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z2793,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u104 Z2054 104),Z3321,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u96 Z823 96),Z2294,Z3758,(R u96 Z823 96)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2615 u55 55) u59 59),Z3957,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1789,(R (R Z2933 u59 59) u61 61),Z1789,Z1789⟩⟩,⟨⟨(R u65 Z449 65),Z2102,Z3488,(R u65 Z449 65)⟩,⟨(R u18 Z985 18),Z2354,Z3826,(R u18 Z985 18)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2680,Z4128,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨Z1855,Z2978,Z1855,Z1855⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1911 34),Z3111,(R u1 Z101 1)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z2161 98),Z3598,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u82 Z1109 82),Z2381,Z3885,(R u82 Z1109 82)⟩,⟨(R u29 Z1510 29),Z2753,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨(R u65 Z238 65),(R u104 Z2039 104),(R (R Z3226 u125 125) u128 128),(R u65 Z238 65)⟩,⟨(R u15 Z735 15),Z2235,Z3688,(R u15 Z735 15)⟩,⟨(R u23 Z1192 23),(R u104 Z2476 104),(R (R Z3931 u12 12) u76 76),(R u23 Z1192 23)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2805 u114 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z330,(R u104 Z2058 104),Z3328,Z330⟩,⟨(R u82 Z910 82),(R Z2302 u61 61),Z3765,(R u82 Z910 82)⟩,⟨(R u18 Z1299 18),Z2623,Z4104,(R u18 Z1299 18)⟩,⟨(R Z1795 u97 97),Z2946,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z2112 u97 97),Z3539,(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 Z1011 82),Z2359,Z3837,(R u82 Z1011 82)⟩,⟨Z1394,Z2691,Z4135,Z1394⟩,⟨(R Z1874 u33 33),Z2994,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R (R Z667 u79 79) u93 93),(R Z2196 u59 59),Z3632,(R (R Z667 u79 79) u93 93)⟩,⟨(R u82 Z1121 82),(R u63 Z2394 63),Z3906,(R u82 Z1121 82)⟩,⟨(R u96 Z1540 96),Z2767,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z287,(R u104 Z2043 104),(R u63 Z3266 63),Z287⟩,⟨(R (R u15 Z750 15) u31 31),Z2254,Z3722,(R (R u15 Z750 15) u31 31)⟩,⟨(R u96 Z1223 96),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3937 u12 12) u76 76),(R u96 Z1223 96)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2883 u40 40) u55 55),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u104 Z395 104),Z2076,Z3339,(R u104 Z395 104)⟩,⟨(R u27 (R u23 Z934 23) 27),(R (R Z2325 u111 111) u125 125),Z3789,(R u27 (R u23 Z934 23) 27)⟩,⟨(R u82 Z1319 82),(R (R Z2646 u119 119) u123 123),Z4110,(R u82 Z1319 82)⟩,⟨(R u104 (R u98 Z1826 98) 104),(R (R Z2959 u123 123) u125 125),(R u104 (R u98 Z1826 98) 104),(R u104 (R u98 Z1826 98) 104)⟩⟩,⟨⟨(R u27 (R u15 Z529 15) 27),(R u34 Z2122 34),Z3545,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2364,Z3858,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u96 Z1433 96),Z2700,Z4139,(R u96 Z1433 96)⟩,⟨Z1881,Z3003,Z1881,Z1881⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1948 98),(R Z3198 u61 61),(R u1 Z206 1)⟩,⟨Z718,(R (R Z2217 u111 111) u123 123),Z3644,Z718⟩,⟨(R u23 Z1141 23),(R u63 (R u15 Z2401 15) 63),Z3913,(R u23 Z1141 23)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z2782,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩⟩,⟨⟨Z300,(R u104 Z2047 104),(R u63 Z3272 63),Z300⟩,⟨(R u15 Z786 15),Z2266,Z3739,(R u15 Z786 15)⟩,⟨Z1235,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3951,Z1235⟩,⟨(R Z1769 u33 33),(R u104 Z2901 104),(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨(R u65 Z441 65),Z2091,Z3463,(R u65 Z441 65)⟩,⟨(R u18 Z971 18),Z2332,Z3806,(R u18 Z971 18)⟩,⟨(R u82 Z1329 82),Z2665,Z4115,(R u82 Z1329 82)⟩,⟨(R u104 (R u98 Z1837 98) 104),Z2965,(R u104 (R u98 Z1837 98) 104),(R u104 (R u98 Z1837 98) 104)⟩⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R u98 Z2145 98),Z3581,(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨Z1076,Z2369,Z3873,Z1076⟩,⟨(R u29 Z1464 29),(R (R Z2726 u55 55) u61 61),Z4156,(R u29 Z1464 29)⟩,⟨Z1893,(R Z3016 u114 114),Z1893,Z1893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1903 u97 97),(R Z3093 u59 59),(R u65 Z28 65)⟩,⟨(R u29 (R u15 Z630 15) 29),(R u98 Z2157 98),Z3594,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1103 82),Z2376,Z3882,(R u82 Z1103 82)⟩,⟨Z1500,(R (R Z2750 u119 119) u125 125),Z4163,Z1500⟩⟩,⟨⟨(R u65 Z232 65),(R Z1984 u55 55),Z3221,(R u65 Z232 65)⟩,⟨(R u15 Z725 15),Z2224,Z3683,(R u15 Z725 15)⟩,⟨Z1182,(R Z2459 u40 40),(R (R Z3928 u12 12) u76 76),Z1182⟩,⟨(R u96 Z1644 96),Z2794,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u104 Z2055 104),Z3323,(R u23 (R u15 Z317 15) 23)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2297 u61 61),Z3762,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R Z2616 u55 55) u59 59),Z3959,(R (R (R Z1283 u81 81) u91 91) u93 93)⟩,⟨Z1790,(R (R Z2934 u59 59) u61 61),Z1790,Z1790⟩⟩,⟨⟨(R u65 Z450 65),Z2103,Z3495,(R u65 Z450 65)⟩,⟨(R u82 Z997 82),Z2356,Z3830,(R u82 Z997 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2681,Z4129,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨Z1860,(R Z2990 u50 50),Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1922 34),Z3112,(R u65 Z125 65)⟩,⟨Z651,Z2170,Z3603,Z651⟩,⟨(R u82 Z1115 82),(R u63 Z2385 63),Z3886,(R u82 Z1115 82)⟩,⟨(R Z1526 u32 32),Z2755,(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u104 Z2040 104),(R (R Z3227 u125 125) u128 128),(R u65 Z239 65)⟩,⟨(R (R u15 Z747 15) u31 31),Z2240,Z3703,(R (R u15 Z747 15) u31 31)⟩,⟨Z1201,(R (R Z2484 u111 111) u128 128),(R (R Z3934 u12 12) u76 76),Z1201⟩,⟨(R u98 Z1735 98),Z2859,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u104 Z2060 104),Z3333,(R (R Z347 u79 79) u87 87)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2320,Z3773,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1303 18),(R (R Z2641 u119 119) u123 123),Z4105,(R u18 Z1303 18)⟩,⟨(R Z1796 u97 97),Z2947,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z512,(R Z2114 u97 97),Z3540,Z512⟩,⟨Z1023,Z2361,Z3848,Z1023⟩,⟨(R u27 Z1398 27),Z2692,Z4136,(R u27 Z1398 27)⟩,⟨(R Z1875 u33 33),Z2995,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u104 (R u98 Z1942 98) 104),(R Z3121 u123 123),(R u65 Z129 65)⟩,⟨(R (R Z668 u79 79) u93 93),Z2198,Z3635,(R (R Z668 u79 79) u93 93)⟩,⟨(R u23 Z1130 23),(R u63 Z2396 63),Z3908,(R u23 Z1130 23)⟩,⟨(R u96 Z1541 96),Z2768,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨Z288,(R u104 Z2044 104),(R u63 Z3267 63),Z288⟩,⟨Z777,Z2255,Z3733,Z777⟩,⟨(R u96 Z1225 96),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3938 u12 12) u76 76),(R u96 Z1225 96)⟩,⟨Z1746,(R (R Z2884 u40 40) u55 55),Z1746,Z1746⟩⟩,⟨⟨(R u104 Z399 104),Z2083,Z3341,(R u104 Z399 104)⟩,⟨(R u27 (R u23 Z935 23) 27),(R (R Z2326 u111 111) u125 125),Z3793,(R u27 (R u23 Z935 23) 27)⟩,⟨(R u82 Z1323 82),Z2647,Z4112,(R u82 Z1323 82)⟩,⟨(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),(R u34 Z2125 34),Z3575,(R u27 (R u15 Z531 15) 27)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2365,Z3861,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u96 Z1438 96),(R (R Z2721 u55 55) u61 61),Z4140,(R u96 Z1438 96)⟩,⟨Z1886,Z3004,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1958,(R Z3199 u61 61),(R u1 Z211 1)⟩,⟨Z719,(R (R Z2219 u111 111) u123 123),Z3651,Z719⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u63 (R u15 Z2402 15) 63),Z3914,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z2783,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u104 Z2051 104),Z3317,(R u23 (R u15 Z308 15) 23)⟩,⟨(R u96 Z817 96),(R Z2273 u76 76),Z3741,(R u96 Z817 96)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3952,(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1777,(R u104 Z2904 104),Z1777,Z1777⟩⟩,⟨⟨(R u65 Z443 65),Z2093,Z3464,(R u65 Z443 65)⟩,⟨(R u18 Z972 18),Z2333,Z3808,(R u18 Z972 18)⟩,⟨(R u82 Z1332 82),(R Z2673 u50 50),Z4118,(R u82 Z1332 82)⟩,⟨(R u98 Z1839 98),Z2966,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z618,(R u98 Z2148 98),Z3586,Z618⟩,⟨(R u18 Z1081 18),Z2370,Z3874,(R u18 Z1081 18)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2732,Z4157,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨Z1894,(R Z3017 u114 114),Z1894,Z1894⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
