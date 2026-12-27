import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211639) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 581699) (lf 66528037642343)) (node (node (lf 43432789794823) (lf 131951865233436) (lf 43432789794823) (lf 43432789794823)) (lf 90068884478223274941366282) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 117110136348821) (lf 12482723894) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 14295916691) (lf 139104597409980)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 68725718605853) (lf 3375425))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 1384611) (lf 12027736542807803314182) (lf 9150666052578913616040)) (node (node (lf 7600842271574581174406) (lf 128653464518686) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879686315) (lf 1695823) (lf 1099011914909499570)) (node (node (lf 10671546503) (lf 113262180548666) (lf 10671546503) (lf 10671546503)) (lf 1089973376486105250) (lf 16443416787) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 16242221170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026797) (lf 139103322218701) (lf 3162443))) (node (node (node (lf 5033287691) (lf 85772107743256) (lf 5033287691) (lf 5033287691)) (lf 88859811120682653817520134) (lf 7047028745) (lf 68727060930667)) (node (node (lf 7674566190327676371080) (lf 14630469667) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702699) (lf 62128917192783) (lf 9298276040563618513108)) (node (node (lf 32437673631771) (lf 126456722931776) (lf 32437673631771) (lf 32437673631771)) (lf 16443187381) (lf 1843353) (lf 3440927)) (node (node (lf 18144022470673) (lf 136355683172466) (lf 18144022470673) (lf 18144022470673)) (lf 103916399599773) (lf 15101305041) (lf 3375457))) (node (node (node (lf 112709673787531) (lf 131951596797976) (lf 112709673787531) (lf 112709673787531)) (lf 11342766217) (lf 99740291233316286277107722) (lf 9298240007368016167084)) (node (node (lf 14161191059) (lf 16912769148) (lf 14161191059) (lf 14161191059)) (lf 62125695688721) (lf 123709085556881) (lf 16712114409)) (node (node (lf 120407194837147) (lf 123159127523406) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 1558295504352788506) (lf 3359023)) (node (lf 53328528744465) (lf 1532063) (lf 2007269) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 8265006124671624741008) (lf 696393) (lf 66528037642281)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 129205167055019) (lf 7315496973) (lf 1990771)) (node (node (lf 17044108140563) (lf 14630469686) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497320616) (lf 14698569875) (lf 1139544861982818492)) (node (node (lf 121506840682651) (lf 126458870415456) (lf 121506840682651) (lf 121506840682651)) (lf 1414162721943142426) (lf 68725987057693) (lf 3506497))) (node (node (node (lf 13355835527) (lf 102264245534736) (lf 13355835527) (lf 13355835527)) (lf 1482921) (lf 15503794375) (lf 1630362445917470762)) (node (node (lf 82209907429036952849072136) (lf 138549069316126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 1504246261309030414) (lf 68727597867123)) (node (node (lf 31337759285257) (lf 15369453626) (lf 31337759285257) (lf 31337759285257)) (lf 4094074931) (lf 16443482325) (lf 3522833)) (node (node (lf 1288047087694594070) (lf 16913309820) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570860077) (lf 139103053652125) (lf 3490127))) (node (node (node (lf 13624254603) (lf 95667712540696) (lf 13624254603) (lf 13624254603)) (lf 783718705347707014) (lf 15638012103) (lf 110016824881924623227781164)) (node (node (lf 7674638256168252833928) (lf 1876131) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 62128917192721) (lf 991347)) (node (node (lf 50031738724379) (lf 136352327729216) (lf 50031738724379) (lf 50031738724379)) (lf 9002857885867424759956) (lf 16711950549) (lf 3178789)) (node (lf 35736342749209) (lf 139101174472885) (lf 106994141352965631956762658) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 86871887822876) (lf 112711552966797) (lf 112711552966797)) (lf 15637815465) (lf 129207314784459) (lf 1974385)) (node (node (lf 12013756563) (lf 11677491246) (lf 12013756563) (lf 12013756563)) (lf 62126769446953) (lf 132505178546321) (lf 136905574121656)) (node (node (lf 120407060603019) (lf 128656685744206) (lf 120407060603019) (lf 120407060603019)) (lf 35737953443865) (lf 120960977617098) (lf 3522863)) (node (lf 88521357631633) (lf 35738221944865) (lf 7047274535) (lf 3178861)))) (node (node (node (node (lf 89070240874630) (lf 3375485) (lf 89070240874630) (lf 89070240874630)) (lf 811043) (lf 1876169) (lf 132506789404841)) (node (node (lf 113810124955787) (lf 102265185058846) (lf 113810124955787) (lf 113810124955787)) (lf 8633859947400709554314) (lf 13758980237) (lf 7718330419)) (node (node (lf 30238650327047) (lf 15435874358) (lf 30238650327047) (lf 30238650327047)) (lf 32439284424723) (lf 1744981) (lf 3227907)) (node (node (lf 103914386137229) (lf 136354475212896) (lf 103914386137229) (lf 103914386137229)) (lf 103916399648939) (lf 123709890977949) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 119856431841296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876149) (lf 127007486173319) (lf 130307900137643)) (node (node (lf 97316511015049) (lf 1335350) (lf 97316511015049) (lf 97316511015049)) (lf 15906218125) (lf 114363102478478) (lf 139104933028083)) (node (node (lf 10268893333) (lf 133053390143546) (lf 10268893333) (lf 10268893333)) (lf 4094074901) (lf 1630359) (lf 3490073)) (node (node (lf 88521357582479) (lf 136354877866086) (lf 88521357582479) (lf 88521357582479)) (lf 35738221912093) (lf 9298167940976811278492) (lf 3277139))) (node (node (node (lf 11476885643) (lf 10201096216) (lf 11476885643) (lf 11476885643)) (lf 3825541159) (lf 14027399305) (lf 139104127639757)) (node (node (lf 1812127763) (lf 15704809578) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 114912858316945) (lf 942135)) (node (node (lf 50029859659787) (lf 15033172035) (lf 50029859659787) (lf 50029859659787)) (lf 3691405351) (lf 15101141145) (lf 3309861)) (node (lf 53330676293663) (lf 139100905971869) (lf 1089999767986790562) (lf 3195235))) (node (node (node (lf 17043571204103) (lf 102265050841116) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 120410416439435) (lf 1657386792527724592)) (node (node (lf 1220629) (lf 11677769774) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 8855446076609906966672) (lf 1711436585663037500)) (node (node (lf 120409073901723) (lf 138552290541646) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 120410617757850) (lf 3359031)) (node (lf 123705863954577) (lf 1441187618644951072) (lf 128108608643271) (lf 3375473)))) (node (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (lf 1859747) (lf 125358554317000) (lf 136905372803241)) (node (node (lf 113811198828687) (lf 119857371365406) (lf 113811198828687) (lf 113811198828687)) (lf 4094009387) (lf 15906611405) (lf 133605898215603)) (node (node (lf 87421443301511) (lf 16643981366) (lf 87421443301511) (lf 87421443301511)) (lf 133603213615283) (lf 7852499029) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 15705350250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102816351084699) (lf 121510733389981) (lf 3211591))) (node (node (node (lf 900812294652502150) (lf 131951059927056) (lf 900812294652502150) (lf 900812294652502150)) (lf 56628003282983) (lf 5436416071) (lf 129758144315562)) (node (node (lf 114910844559501) (lf 12886237248) (lf 114910844559501) (lf 114910844559501)) (lf 1360113478899417126) (lf 53331750412365) (lf 139104664576181)) (node (node (lf 12416393365) (lf 113262583201856) (lf 12416393365) (lf 12416393365)) (lf 12148170901) (lf 2040021) (lf 3391773)) (node (node (lf 10671546511) (lf 138554169589866) (lf 10671546511) (lf 10671546511)) (lf 106115557187741) (lf 193520556802128) (lf 3473755))) (node (node (node (lf 1155085) (lf 10201374744) (lf 1155085) (lf 1155085)) (lf 7046832169) (lf 1663051) (lf 139104396091565)) (node (node (lf 5570256915) (lf 16241680498) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 132506252353743) (lf 8121131113)) (node (node (lf 85231410240267290920763402) (lf 16241279043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1515577) (lf 51133398212635) (lf 3326247)) (node (lf 35736342732817) (lf 1581243) (lf 958565) (lf 3211625))) (node (node (node (lf 43433863553039) (lf 123155772080156) (lf 43433863553039) (lf 43433863553039)) (lf 58827831894059) (lf 981897982156300426) (lf 132507057660081)) (node (node (lf 99516339626131) (lf 131953073193006) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 63228026183699) (lf 139104664527037)) (node (node (lf 8043618172539944263826) (lf 126458467762266) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136902151184537) (lf 68725987057755) (lf 3506491)) (node (lf 106113677893777) (lf 12953526449) (lf 1044962122311188646) (lf 3506545))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3252619) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454609) (lf 614467) (lf 62129454243913)) (node (node (lf 43433863667727) (lf 133051376877596) (lf 43433863667727) (lf 43433863667727)) (lf 129204361732267) (lf 5436448843) (lf 132506990543024)) (node (node (lf 954862087250813074) (lf 12885426230) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030800529) (lf 133605361361107) (lf 139104597278908)) (node (node (lf 33537051025429) (lf 138553095848026) (lf 33537051025429) (lf 33537051025429)) (lf 1414163272303001642) (lf 68725987057749) (lf 3408193))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 13893181639) (lf 1925227)) (node (node (lf 7600842271574514024582) (lf 131951999451166) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12684992683) (lf 44535523139599) (lf 1099011914909499570)) (node (node (lf 711652314142883974) (lf 119859250413626) (lf 711652314142883974) (lf 711652314142883974)) (lf 1089973376418857106) (lf 1810645) (lf 3195149)) (node (node (lf 1302559) (lf 16643981413) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 123709890863261) (lf 3359055))) (node (node (node (lf 2885902347) (lf 86871619387416) (lf 2885902347) (lf 2885902347)) (lf 127005338443943) (lf 12101532530700077023240) (lf 68726792478765)) (node (node (lf 7674638247921714299016) (lf 14631067738) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510351) (lf 53331750412305) (lf 9150688575524852891828)) (node (node (lf 50029859676187) (lf 128655746220096) (lf 50029859676187) (lf 50029859676187)) (lf 12685058197) (lf 2040009) (lf 3473695)) (node (node (lf 35736342749213) (lf 138554706460786) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021037) (lf 15101206689) (lf 3408225))) (node (node (node (lf 112710479093899) (lf 133051108442136) (lf 112710479093899) (lf 112710479093899)) (lf 15637749927) (lf 120410416455883) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 11677384750) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 102814874558611) (lf 13825253454) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136281) (lf 121510733439179) (lf 3408175)) (node (lf 53330676293657) (lf 1433759) (lf 1892455) (lf 3457387)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (lf 319523) (lf 11953940565911115726914) (lf 108807751456828358694338600)) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (lf 129204361715851) (lf 14027432139) (lf 7852679251)) (node (node (lf 17044108140551) (lf 15033172022) (lf 17044108140551) (lf 17044108140551)) (lf 8855234388183685070992) (lf 16309182611) (lf 3162371)) (node (node (lf 86322065875085) (lf 128657893703776) (lf 86322065875085) (lf 86322065875085)) (lf 12685107379) (lf 123709890978005) (lf 3522881))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 1876137) (lf 13490512007) (lf 1630362445917274154)) (node (node (lf 79724190736521) (lf 11677319203) (lf 79724190736521) (lf 79724190736521)) (lf 15906250925) (lf 1504245711217672206) (lf 68727329415221)) (node (node (lf 10330428900450345598996) (lf 126456320278586) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 7852171315) (lf 14832803989) (lf 3211543)) (node (node (lf 1288047087694594062) (lf 128658296356966) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3539279))) (node (node (node (lf 10403045515) (lf 10200989720) (lf 10403045515) (lf 10403045515)) (lf 1035920284480454790) (lf 13490512009) (lf 139104396091627)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 101553310987325458780586000) (lf 991335)) (node (node (lf 32437673615379) (lf 138551351017536) (lf 32437673615379) (lf 32437673615379)) (lf 3825655859) (lf 15101239449) (lf 3195173)) (node (lf 53328528793625) (lf 106115557073053) (lf 133606435250403) (lf 3514795))) (node (node (node (lf 918828891648401546) (lf 10940022812) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416524425) (lf 120410282221707) (lf 62129722695761)) (node (node (lf 14161240211) (lf 113261375242286) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 132506252353681) (lf 2072701)) (node (node (lf 120409073885339) (lf 131955220676686) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 990912328639266970) (lf 3162419)) (node (lf 123705863954589) (lf 1441187618913452080) (lf 6913024071) (lf 3244397)))) (node (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (lf 1368227) (lf 1745101) (lf 136904835915977)) (node (node (lf 113811198697611) (lf 105563719991326) (lf 113811198697611) (lf 113811198697611)) (lf 8633913990596238000266) (lf 14832771277) (lf 7718199347)) (node (node (lf 10256632912558071889926) (lf 15704342582) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 63225878470707) (lf 6241820755) (lf 3260675)) (node (node (lf 121508719730837) (lf 138553498501216) (lf 121508719730837) (lf 121508719730837)) (lf 103916399648923) (lf 139103053766869) (lf 3293509))) (node (node (node (lf 84122371432583) (lf 123154966773776) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631073954) (lf 15503777927) (lf 129758144512202)) (node (node (lf 97317584773263) (lf 12482723875) (lf 97317584773263) (lf 97317584773263)) (lf 8707709976289488486540) (lf 114363102445710) (lf 136905641320661)) (node (node (lf 12416393367) (lf 136351925076026) (lf 12416393367) (lf 12416393367)) (lf 7852236853) (lf 14161600663) (lf 3522841)) (node (node (lf 10805829775) (lf 138553901154406) (lf 10805829775) (lf 10805829775)) (lf 68723839311917) (lf 9298154428528259072156) (lf 3342675))) (node (node (node (lf 13624369291) (lf 113259898847256) (lf 13624369291) (lf 13624369291)) (lf 7046766631) (lf 1908937) (lf 139104127639725)) (node (node (lf 3422740499) (lf 16107044899) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 123709085573321) (lf 843831)) (node (node (lf 50031738740763) (lf 15435874371) (lf 50031738740763) (lf 50031738740763)) (lf 3691405335) (lf 16711753881) (lf 3326245)) (node (lf 18143888220177) (lf 139100905906333) (lf 827491) (lf 3228003))) (node (node (node (lf 43431850270727) (lf 105563585773596) (lf 43431850270727) (lf 43431850270727)) (lf 1400875) (lf 129206509461643) (lf 1657386792259289136)) (node (node (lf 29139004497941) (lf 15369355310) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 8855446076609906933904) (lf 1711436585662906428)) (node (node (lf 120409073868947) (lf 123159932829786) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 1810525) (lf 3211577)) (node (lf 88521223381137) (lf 12953559225) (lf 128108608413863) (lf 3408241)))) (node (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 368681) (lf 1630279) (lf 9150666052579048063176)) (node (node (lf 6420178585566483398790) (lf 123155906297886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094042157) (lf 14832738445) (lf 134156727894226)) (node (node (lf 10671562903) (lf 16912449590) (lf 10671562903) (lf 10671562903)) (lf 133602810945683) (lf 6241820693) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 16107044965) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 139103053766813) (lf 3293511))) (node (node (node (lf 1138699) (lf 133050571571216) (lf 1138699) (lf 1138699)) (lf 30239724199943) (lf 7047028807) (lf 1062978719843958954)) (node (node (lf 114910844559497) (lf 548899) (lf 114910844559497) (lf 114910844559497)) (lf 1360113478899417102) (lf 53331750412361) (lf 139104933028053)) (node (node (lf 12416393353) (lf 119859653066816) (lf 12416393353) (lf 12416393353)) (lf 16443154611) (lf 1745049) (lf 3522845)) (node (node (lf 720663361889681550) (lf 133057014022256) (lf 720663361889681550) (lf 720663361889681550)) (lf 139101174472891) (lf 193520556802080) (lf 3490139))) (node (node (node (lf 9887797121271134789642) (lf 15369175064) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7046897705) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 5570453523) (lf 16643981347) (lf 5570453523) (lf 5570453523)) (lf 26941189333009) (lf 123709085573265) (lf 8121131065)) (node (node (lf 87421711769747) (lf 16643981379) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 1558296054712647754) (lf 3244331)) (node (lf 53328528777233) (lf 1581231) (lf 1876195) (lf 3309929))) (node (node (node (lf 25840603750411) (lf 10469810204) (lf 25840603750411) (lf 25840603750411)) (lf 58827026554891) (lf 1053955576194228362) (lf 132506789224625)) (node (node (lf 117108525670547) (lf 133052584837166) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 12470512450370236071954) (lf 139104664395965)) (node (node (lf 8043618172539944263818) (lf 128657491050586) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 864792845361676440) (lf 53332555816989) (lf 3522875)) (node (lf 123705863938193) (lf 12953460897) (lf 127558852591782) (lf 3539313))))) (node (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (lf 7084274890716363292816) (lf 680003) (lf 62129454243881)) (node (node (lf 87420906365067) (lf 136349911810076) (lf 87420906365067) (lf 87420906365067)) (lf 129205167038635) (lf 6241787981) (lf 132506722107568)) (node (node (lf 954862087519248530) (lf 548918) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607889) (lf 133604958691475) (lf 139104060407996)) (node (node (lf 51131384569877) (lf 15033213024) (lf 51131384569877) (lf 51131384569877)) (lf 1414163272303001626) (lf 53332555767837) (lf 3440961))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 1482915) (lf 127007486189767) (lf 59930564976683)) (node (node (lf 44533509398537) (lf 133051511095326) (lf 44533509398537) (lf 44533509398537)) (lf 15906218155) (lf 1504246261309063238) (lf 133605831098546)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 2007253) (lf 3457297)) (node (node (lf 18144022454287) (lf 16644874360) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311931) (lf 139103322218653) (lf 3408207))) (node (node (node (lf 10403029131) (lf 10200834072) (lf 10403029131) (lf 10403029131)) (lf 127004935774343) (lf 14027399367) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 15033172003) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 62127843434513) (lf 9298262528114529304756)) (node (node (lf 32437539397651) (lf 131954281152576) (lf 32437539397651) (lf 32437539397651)) (lf 16443220149) (lf 1646745) (lf 3490079)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 123709823778976) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 136349643374616) (lf 95118293082253) (lf 95118293082253)) (lf 12416589993) (lf 129206509478091) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 102266258800686) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 132506252353737) (lf 16712114361)) (node (node (lf 120407060603027) (lf 15369617486) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 121510733373595) (lf 3457327)) (node (lf 53330676293649) (lf 105565599940766) (lf 7047274595) (lf 3506539)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (lf 352291) (lf 1679561) (lf 136905372803303)) (node (node (lf 113810124972175) (lf 95668115193886) (lf 113810124972175) (lf 113810124972175)) (lf 129205167022219) (lf 14832738507) (lf 7852679219)) (node (node (lf 30238650343447) (lf 827446) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 133605361344659) (lf 3187075)) (node (node (lf 103914386186389) (lf 131956428636256) (lf 103914386186389) (lf 103914386186389)) (lf 12685107371) (lf 123709890977997) (lf 3547567))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 1482925) (lf 15503843527) (lf 1630361895557480490)) (node (node (lf 97316511015053) (lf 11678277678) (lf 97316511015053) (lf 97316511015053)) (lf 12684992653) (lf 114363102478534) (lf 68727597867061)) (node (node (lf 10330428900450345598984) (lf 128655343566906) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4094107701) (lf 1728711) (lf 3375385)) (node (node (lf 1288047087694561294) (lf 131956831289446) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 35738221977629) (lf 8265136760400524181660) (lf 3342673))) (node (node (node (lf 11476787339) (lf 102264782405656) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 1712329) (lf 132507057873101)) (node (node (lf 1812111379) (lf 15436374118) (lf 1812111379) (lf 1812111379)) (lf 11745452175) (lf 123709085573325) (lf 991287)) (node (node (lf 50029859659795) (lf 13825065027) (lf 50029859659795) (lf 50029859659795)) (lf 3825655847) (lf 16711852185) (lf 3227941)) (node (lf 35736342749201) (lf 139101174472877) (lf 1053968771944571042) (lf 3539297))) (node (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 129206375243915) (lf 1657386792527921232)) (node (node (lf 14161436819) (lf 119858445107246) (lf 14161436819) (lf 14161436819)) (lf 97318524526737) (lf 8855446076609906966728) (lf 68727329366109)) (node (node (lf 120407194820755) (lf 133054732320846) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 120960977617050) (lf 3309875)) (node (lf 88521357598865) (lf 1441187618913452064) (lf 6913024039) (lf 3342701)))) (node (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 1876173) (lf 136904835915945)) (node (node (lf 113810124955783) (lf 10603749406) (lf 113810124955783) (lf 113810124955783)) (lf 8633913991695749628042) (lf 15906513101) (lf 134706483716307)) (node (node (lf 87421443301523) (lf 16107044918) (lf 87421443301523) (lf 87421443301523)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3293443)) (node (node (lf 121508719730829) (lf 15435874405) (lf 121508719730829) (lf 121508719730829)) (lf 12550824107) (lf 121510733455517) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 126453501706256) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 1035941177416278150) (lf 129758144512170)) (node (node (lf 114910844559503) (lf 12483584058) (lf 114910844559503) (lf 114910844559503)) (lf 1433647) (lf 113813011087502) (lf 136905641320629)) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (lf 12416622771) (lf 14094483606) (lf 3244315)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 9298167940976408625308) (lf 3359067))) (node (node (node (lf 13624500363) (lf 119856968712216) (lf 13624500363) (lf 13624500363)) (lf 3825606697) (lf 1646729) (lf 130307900154029)) (node (node (lf 5570224147) (lf 16107462768) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 132505178595529) (lf 1684412238985478198)) (node (node (lf 50031738707987) (lf 15704342595) (lf 50031738707987) (lf 50031738707987)) (lf 3691307031) (lf 1117015867118911640) (lf 3162407)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 860261) (lf 3309923))) (node (node (node (lf 25840603766799) (lf 113260167282716) (lf 25840603766799) (lf 25840603766799)) (lf 58827026571307) (lf 129207314768011) (lf 132507057856721)) (node (node (lf 46731190542357) (lf 126455514972206) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 8855446076609772716176) (lf 1711436585126035516)) (node (node (lf 120409073868939) (lf 14630559834) (lf 120409073868939) (lf 120409073868939)) (lf 106115288604825) (lf 53332555817045) (lf 3359035)) (node (lf 106113677893785) (lf 12953559217) (lf 127558852821190) (lf 3457393)))) (node (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 434217) (lf 56630151028807) (lf 8855486620552901755048)) (node (node (lf 7600842263877932630150) (lf 15369224222) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315267629) (lf 15906480269) (lf 134156727894194)) (node (node (lf 10268893319) (lf 105565599039546) (lf 10268893319) (lf 10268893319)) (lf 133603213598867) (lf 1745107) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 16108003440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 139103322218709) (lf 3342663))) (node (node (node (lf 5033271307) (lf 136349106503696) (lf 5033271307) (lf 5033271307)) (lf 56628540203047) (lf 7047094345) (lf 129207784521898)) (node (node (lf 114910844690577) (lf 13825064995) (lf 114910844690577) (lf 114910844690577)) (lf 1360113478899384334) (lf 62127843434569) (lf 139104933028021)) (node (node (lf 6789122479188201341064) (lf 123158187999296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685090997) (lf 1843401) (lf 3359007)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 1585320401323032608) (lf 3539291))) (node (node (node (lf 86321394720907) (lf 126454038577176) (lf 86321394720907) (lf 86321394720907)) (lf 11879653543) (lf 58829979607051) (lf 139104127393965)) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 132505178595473) (lf 8121032761)) (node (node (lf 87421711769739) (lf 16912449603) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558569) (lf 1558296054712647706) (lf 3309867)) (node (lf 53330676293661) (lf 1581215) (lf 1908965) (lf 3342697))) (node (node (node (lf 43432789794827) (lf 126454307012636) (lf 43432789794827) (lf 43432789794827)) (lf 58827831861259) (lf 1053962173263995018) (lf 132506990739664)) (node (node (lf 99516339658901) (lf 136351119769646) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 14698586323) (lf 139104127525053)) (node (node (lf 8043618171440365453450) (lf 131956025983066) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1116998273120764072) (lf 51133398294557) (lf 3277117)) (node (lf 123708011454621) (lf 106115557171377) (lf 127008761233574) (lf 3342709))))) (node (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 8265006124671624773784) (lf 811075) (lf 66528037642313)) (node (node (lf 113809185431691) (lf 138548935098396) (lf 113809185431691) (lf 113809185431691)) (lf 129204227498123) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 13825065014) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 16309248211) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280084) (lf 15369764960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272302936090) (lf 68725987057741) (lf 3473729))) (node (node (node (lf 11208351879) (lf 9664118800) (lf 11208351879) (lf 11208351879)) (lf 1417385) (lf 113812943986823) (lf 1630362445917470794)) (node (node (lf 82209907429036952849072140) (lf 136350046027806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685025453) (lf 1504246261309063182) (lf 2007157)) (node (node (lf 31337759301653) (lf 12483076154) (lf 31337759301653) (lf 31337759301653)) (lf 3825639475) (lf 1745045) (lf 3490065)) (node (node (lf 17044242358287) (lf 16912449637) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860085) (lf 139103053717661) (lf 3457359))) (node (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (lf 127005338427527) (lf 1646791) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524477583) (lf 62128917192777) (lf 9298276040562678857908)) (node (node (lf 32437539397643) (lf 133053792796736) (lf 32437539397643) (lf 32437539397643)) (lf 16443154581) (lf 2039961) (lf 3522847)) (node (lf 18144022437905) (lf 106115557138589) (lf 1859683) (lf 3473761))) (node (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 11879653513) (lf 113813212455051) (lf 9298240007367613317292)) (node (node (lf 14161207443) (lf 105564793733166) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 123709085524113) (lf 16712016057)) (node (node (lf 102814874558603) (lf 126457662455886) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023605) (lf 120410684874907) (lf 3506479)) (node (lf 88521357631641) (lf 1581121) (lf 7047274567) (lf 3539307)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 417827) (lf 1745097) (lf 132506789404873)) (node (node (lf 113811198713999) (lf 10603642910) (lf 113811198713999) (lf 113811198713999)) (lf 6862972516324592599178) (lf 15906480331) (lf 7718330451)) (node (node (lf 30238650327059) (lf 1876022) (lf 30238650327059) (lf 30238650327059)) (lf 32439284441139) (lf 1089990970819895442) (lf 3195139)) (node (node (lf 103914386186381) (lf 133055940280416) (lf 103914386186381) (lf 103914386186381)) (lf 12685107355) (lf 139103322218715) (lf 3178821))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (lf 1876141) (lf 13893165191) (lf 130307900334283)) (node (node (lf 114908697059469) (lf 442403) (lf 114908697059469) (lf 114908697059469)) (lf 15906349229) (lf 936862535504150670) (lf 112434528969722038816768052)) (node (node (lf 84122774184073) (lf 131953878499386) (lf 84122774184073) (lf 84122774184073)) (lf 7852204085) (lf 1728663) (lf 3424537)) (node (node (lf 1288046537603203086) (lf 133056342933606) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723839311925) (lf 9298167940976811344028) (lf 3162451))) (node (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (lf 3288670247) (lf 15638077641) (lf 132507057873069)) (node (node (lf 5570207763) (lf 15704342563) (lf 5570207763) (lf 5570207763)) (lf 11745419407) (lf 132505178595533) (lf 942183)) (node (node (lf 32437673615371) (lf 14630469699) (lf 32437673615371) (lf 32437673615371)) (lf 3825655831) (lf 16711950537) (lf 3260709)) (node (lf 53328528793617) (lf 139101174472861) (lf 1089997568963535010) (lf 3162467))) (node (node (node (lf 17043571204107) (lf 10469425180) (lf 17043571204107) (lf 17043571204107)) (lf 15637749897) (lf 129207314800843) (lf 1657386792527921200)) (node (node (lf 7748434236364146507923) (lf 123156980039726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 8265082710607389065360) (lf 1711436585663037532)) (node (node (lf 120407194820747) (lf 136353267253326) (lf 120407194820747) (lf 120407194820747)) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3326259)) (node (lf 123705863954585) (lf 1441187618913386528) (lf 6912794663) (lf 3285391)))) (node (node (node (node (lf 2617368583) (lf 3473789) (lf 2617368583) (lf 2617368583)) (lf 1466531) (lf 1876181) (lf 136905372803273)) (node (node (lf 113811198697607) (lf 113260301500446) (lf 113811198697607) (lf 113811198697607)) (lf 3288703019) (lf 14027432077) (lf 134706483585203)) (node (node (lf 10268893331) (lf 16241279030) (lf 10268893331) (lf 10268893331)) (lf 92487031319405306755432466) (lf 5704933397) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 15436914790) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824091) (lf 139103053766861) (lf 3162439))) (node (node (node (lf 110511187435657) (lf 128652524994576) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 1646665) (lf 1062978719843958954)) (node (node (lf 97316510998665) (lf 12885426211) (lf 97316510998665) (lf 97316510998665)) (lf 26941189349391) (lf 1712209) (lf 139104664576213)) (node (node (lf 10268876937) (lf 12885450816) (lf 10268876937) (lf 10268876937)) (lf 12685058227) (lf 1843413) (lf 3375389)) (node (node (lf 10671579279) (lf 136355146301546) (lf 10671579279) (lf 10671579279)) (lf 95509714816837451367415836) (lf 1843297) (lf 3391835))) (node (node (node (lf 7453250302387237781643) (lf 123155503644696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670217) (lf 15638012041) (lf 139104396091597)) (node (node (lf 3422773267) (lf 16241279011) (lf 3422773267) (lf 3422773267)) (lf 26941189365777) (lf 114912858284177) (lf 2039929)) (node (node (lf 50031738707979) (lf 16107044931) (lf 50031738707979) (lf 50031738707979)) (lf 11437233557518980268054) (lf 1794139) (lf 3211559)) (node (lf 53328528777241) (lf 9298023808194401697964) (lf 893029) (lf 3342691))) (node (node (node (lf 43432789811215) (lf 119857237147676) (lf 43432789811215) (lf 43432789811215)) (lf 58827831877675) (lf 1053962173398221003) (lf 132507057856689)) (node (node (lf 86321931657363) (lf 128654538260526) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 1728595) (lf 139104664527069)) (node (node (lf 6862900449933387776138) (lf 15369715802) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136902151184553) (lf 53332555817037) (lf 3391803)) (node (lf 123705863938201) (lf 12953559201) (lf 127558852821158) (lf 3482023)))) (node (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 10773348927599370633250) (lf 56630151012359) (lf 9150634525732254580904)) (node (node (lf 7600842271574581174410) (lf 126454441230366) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7315365933) (lf 8707854109071898132620) (lf 134156727763122)) (node (node (lf 10671546515) (lf 12482797626) (lf 10671546515) (lf 10671546515)) (lf 837768498751226002) (lf 14832804051) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 16241279077) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 123709890928797) (lf 3375433))) (node (node (node (lf 1812062219) (lf 138548129792016) (lf 1812062219) (lf 1812062219)) (lf 56628003266567) (lf 5436416009) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 13825761358) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 44535523123217) (lf 139104664330421)) (node (node (lf 1269787) (lf 15369502784) (lf 1269787) (lf 1269787)) (lf 12416622741) (lf 2040033) (lf 3408159)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021045) (lf 193520556703776) (lf 3318163))) (node (node (node (lf 95117487743115) (lf 128653061865496) (lf 95117487743115) (lf 95117487743115)) (lf 12416524455) (lf 99739700883462732043010058) (lf 9298240007368016167116)) (node (node (lf 12013707411) (lf 16912449571) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 132506252353741) (lf 1693419988130267192)) (node (node (lf 102815008792731) (lf 119860592590926) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 1558296054712582170) (lf 3326251)) (node (lf 35736342700049) (lf 1532079) (lf 1941733) (lf 3359083))) (node (node (node (lf 25840603750407) (lf 128653330300956) (lf 25840603750407) (lf 25840603750407)) (lf 90067113590792198824411146) (lf 1053962173398212746) (lf 132506990739632)) (node (node (lf 117108525703317) (lf 138550143057966) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 16309199059) (lf 139104597410012)) (node (node (lf 8043618172539877081226) (lf 133055537627226) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1531963) (lf 51133398229021) (lf 3350935)) (node (lf 106113677861009) (lf 869298094524989600) (lf 1908841) (lf 3162487))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239a323c5d70c8d 0x20aa4e3c2e105d6 0x271e4e3882505be 0x25bc4e4c4c10949) (w 0x10624e5c9bd1322 0x1d415d49cd889a 0x1cf640e873c939f 0x274e0d489d18f02)) (q (w 0xfba4eac81d0f01 0x54c0d449d793a2 0x276e26884b093b3 0xfc43c5c71f0f15) (w 0xfc438e878893bb 0x202440349df8e8a 0x27860a98924900f 0x10624f1c5cb0be9))) (q (q (w 0x20743b049e58a8a 0x27a60e885be93cf 0x6b44f5c73d0f81 0x27be40e877493db) (w 0x27c645184c91045 0x1d824f9c1e50b7d 0x11bc2b449f593aa 0x27e6131862093ef)) (q (w 0x27324fdc5070ad1 0x27fe25989fd8916 0x1062500c81d0fe1 0x1a92501c4d109ae) (w 0x1c7c3a34a0581d2 0x1c9e3e587268e8f 0xfc2503c9e70fe1 0x15ec4404a0985be)))) (q (q (q (w 0x1fdc3a14a0b92fa 0x7842df4a0d8eca 0x54c0d54a0f8992 0x12d2509c1d11423) (w 0x1b3448849ff93fe 0x1b4c4d84a158d96 0xaea4d8ca151232 0x7344194a1584f2)) (q (w 0xc740084a1783a2 0x20343b54a19842e 0x87c18a87490ed7 0x28761d283ea9437) (w 0xe250fc3410d8d 0x133c20c4a218042 0x289622284351447 0x6b2513ca0d0355))) (q (q (w 0xc7a514c1cb021a 0xa943804a2b866a 0x27bc3c04a2d8546 0x28c6325867c945f) (w 0x1714519c51d13f9 0x1a7a51ac56f0ada 0x27440d64a378d62 0x20543e14a3987de)) (q (w 0xf6c4464a3b9026 0xf3c4544a3d87ba 0x1f2c3e44a3f9126 0x16f4521c7891483) (w 0x1e9a523c3ef148b 0x1f2c3d447a78fee 0x27ac2de47a98ece 0x204c40a87829493))))) (q (q (q (q (w 0x293640e87b49497 0x1c743bc4a4f8f82 0x294e40a877694a3 0x29443dd4a558e7e) (w 0x230e461801094a3 0x4252bca4d1021 0x22e40084a5991c2 0x231e46380109173)) (q (w 0x12b245ac8b50021 0x167420c4a5b885a 0x118c2b74a5d8b42 0x14ec4f24a5f8b2e) (w 0x298652183ee93cb 0xaf43b2c71b0ec9 0xf543804a638f0e 0x8bc11885df0bc2))) (q (q (w 0x1c843b082bc94cb 0x5ec00581788ec3 0x5ee266841882f3 0x232620c88c90021) (w 0xe123b8c81d0ee1 0x178437f4a67861a 0x1b344834a698bbe 0x22c40084a6b92de)) (q (w 0x1da638f87689163 0x204a536c5970831 0x1c743a24a6f902a 0x24f41b089908e3b) (w 0x1e3c20547459216 0x177c2f0870094e3 0x26a4470823294e7 0x223c36688a691c3)))) (q (q (q (w 0x87c38c875294eb 0x176c2f0869c8e33 0x29de4f387c08ea7 0x2522144c2890c71) (w 0x264253cc9030d9a 0x1a7253dc90b0d9a 0x1440084a7d8d62 0x2a062e5863494ff)) (q (w 0x1e8a541ca6307dd 0x2a1e3e08a85903a 0x12ca544c8150f6d 0xbd44df4a8b8846) (w 0x1e9c3a14a8d91fe 0x1a0a548c4a9151f 0x18442fd4a938cae 0x64c0824a958486))) (q (q (w 0x26a082c3430a56 0x2a5e25984ad009e 0x1714256848d0831 0x2a6e23885689533) (w 0x2a761d283a3110d 0x4254fc9df0359 0x22fc0084aa1915a 0x2a8e2cc8198917f)) (q (w 0x2a962ed85e10d35 0x2a9e15e8a0d0359 0x1064512865b0cf9 0x9741318684944b) (w 0x17742f086e89553 0x113422986849557 0x113424584f4955b 0x1fd2557c4b3096a)))))) (q (q (q (q (q (w 0x16044b94ab18e36 0x18e2559c8791326 0x199a55ac2a3055e 0x1f7a55bc5df092a) (w 0x10c42594ab9903a 0xeac13c83869577 0x2afe16e83f0957b 0x1f7a531ca6307e1)) (q (w 0x2b06314866f1402 0xfb43efc9d50fbd 0x89c116837c9587 0x2b1e55c8810958b) (w 0x12ca564c4fd0831 0x177c3324acb896e 0xfb45178384959b 0x2b46406870a959f))) (q (q (w 0x2b4e10f80030e92 0x1a0a56ac27504f6 0x9e415f4ad785a6 0x2b6e058813c95b3) (w 0x27d615d89f507dd 0x1c2e386870b0005 0x12ca386ca6f0fe5 0x5b446347f3805a)) (q (w 0x2b7e40a876295bb 0xd8443247778eee 0x28bc1f64ae186be 0x2b96517838695c7) (w 0x2b9e499827911f9 0x15b2574c35f1201 0x135420c4aeb82e2 0x1c7e38f877a95db)))) (q (q (q (w 0x173e10c85db0b9d 0x18f23bdc9ef1021 0x1bc2577c05100a6 0x4844634af18c7e) (w 0x134027863c95e7 0x2bde325863495eb 0x1e1a3d1ca010f45 0x1bfa38dc7f50e36)) (q (w 0x164c53647f58c96 0x15b2500c5690b27 0x1fdc3f14a6d82e6 0x1c141a286fe95f3) (w 0xc4e189838495f7 0x1f8257ec2790c55 0x18fc3824aff902a 0x183c33e4b01873a))) (q (q (w 0x281e50382ba9607 0x1eba3f0cadf0fc1 0x1e823d7c78f101a 0x117c3c787a1901a) (w 0x264550445f8816 0xeec3814adf812a 0x23e416e8838960b 0x2c2615a82df160f)) (q (w 0x1bd2583c9c7160d 0xd8c4a44b0b8c82 0x2c3628e841886c7 0x19c2587c5070ae1) (w 0x10b425a4b118c82 0x2c5602584b09627 0x15a258bc58d0831 0xeac4394b198b1a))))) (q (q (q (q (w 0xac01785349637 0x2c7e2918418963b 0x12b2590c493089a 0x111c21a4b238846) (w 0x2c9e246856c964b 0x187a594c4630831 0x187e33e868304d2 0x1062595c5250831)) (q (w 0x14d2596c5370a7a 0x7ac2e24b2f885e 0x1064291856c9663 0x2cd62a784189667) (w 0x106259bc63f15ad 0x162c58b4b398a3e 0x5ee269817a8b17 0x1bd2269c8470021))) (q (q (w 0x1e3a390c7211022 0x1e3e205800315a2 0xc46187831115a5 0x211e37d83450d8d) (w 0x1062110c2210021 0x11342e244e589ca 0x2c5e1ce870495a3 0x173259dc5250dfd)) (q (w 0x29842dd45cd8bb6 0x16bc20985b0967b 0x16c626485be8b5f 0x15ba59fc7cb0ff1) (w 0x1a6a5a0c59708d2 0x11bc2564b438a52 0x2d1e2c8856c968b 0x209a5a4c4470a69)))) (q (q (q (w 0x2d364718b4b80ea 0x2d3e249849b0185 0x123c157862f0cc5 0x2d4638186ff0d36) (w 0x6a45a9c9eb0b75 0x2c9e593857096ab 0x6aa5abc8150e7d 0xe940e6838514aa)) (q (w 0x80c27085c496b3 0x2d762e5869a96b7 0x11ea5afc2af0dfd 0x2d862b6856900a6) (w 0x19925b1c3b507d9 0x1c843da46658932 0xc0433f47218ab6 0x129c54385b896cb))) (q (q (w 0x19043134b678982 0x8c225803896d3 0x2dae30686848897 0x27643dbcb570f6d) (w 0x10625abc1530abe 0x2cd25b6c5510a96 0x137c27245498a92 0x116c0a1855e89cb)) (q (w 0x19f41558664966b 0x1fdc3dc46658d0a 0x18b42ad87e38fc6 0x27ac2df4b6f88b6) (w 0x130c5b9c1ab16e3 0x5040d44b7580ee 0x207c0e0884096ef 0x31400e803896f3))))))) (q (q (q (q (q (q (w 0x10b429a401d8192 0x2df62bc855e96f7 0x16ea58ac0531629 0x2e062ae8b7f949e) (w 0x12ca5c1c6510c65 0x2cfc3e44b85811a 0x1824174866e8f93 0x2e1e28388ec967f)) (q (w 0x2e262df8a870949 0x19b25c5cb710351 0x130447c4b8d8982 0x2e463e185ba971f) (w 0x23fc5c9c3c510d9 0x102a5cac5790af6 0xcc09e47958f2a 0x2e6636988e2972f))) (q (q (w 0x292c37a4b9b91ea 0x2e7e51e88e6973b 0x2e8647383a511c9 0xa3a5d1c28d1431) (w 0x2d8a5d2c31f0016 0x12b25d3c7cd0f16 0x12d25d4c4b10052 0x2eae597842f004a)) (q (w 0x223451e83e11741 0x2eb61d583849743 0x2ebe33687c90b71 0x238a1ccc399051d) (w 0x2ece47e8bb18d9a 0x2e6c2e5869b0d66 0x2ede046888c976b 0x19c25dcc9eb0355)))) (q (q (q (w 0x1441cc4bbb8982 0xbc5d18ba48733 0x1b1c30a85f50bee 0x1a9431e833b0466) (w 0x19545cd85cb0d36 0x2ed420c848f0ca2 0x16f25d2c8f3115a 0x13fc20c4bbd949e)) (q (w 0x19541194bbf8c9a 0x2f0629086b50832 0x2c325e1c53f11dd 0x3244124bc58ca2) (w 0x16e42dd84c9037a 0x1bbc40988150f86 0x29fc2b748138af2 0x97440988ed0a1a))) (q (q (w 0x17dc31e824504c2 0x123c24c8495093a 0x2f0420c88ff0c2a 0x22b435385210d62) (w 0x172c5d2863f11e6 0x14b42fa48139736 0x13045d785ff14ff 0x123c24a8a5b11d6)) (q (w 0x172c31f88f30832 0x15e427f8ba51736 0x15ba5e0c8f9174a 0x126432a863d0732) (w 0x172c2818419091e 0x204c5e0869d11da 0x23fc47c8b9b0b96 0x22b44798ba5178a))))) (q (q (q (q (w 0x1f042dc43999786 0x2f0621885fc9027 0x27e62fa89f90bf9 0xe644fc852d1749) (w 0x2efc4798b9b0b96 0x2e821cccba511e6 0x1ac437f4ba582a6 0x9cc22c8638977f)) (q (w 0x2f160a983889787 0x7944124bc791ca 0x2c662348b189793 0x102a5e5c1530abd) (w 0x11a42b447938f26 0x2f3e2e3869a979b 0x1a6c352833b0d8d 0x72c0f18b9e97a3))) (q (q (w 0x129c54385bc973f 0x23925eac07717a7 0x2e4e0a981431726 0x1eea3d7c7af0815) (w 0x5d42b84bd78f96 0xfb44ea87b497b3 0x9cc1ca8bc68f6b 0x2e841c149d5861a)) (q (w 0x9cc1ca89d511ca 0x2e9c2dd49d5861a 0x18cc02a8478974f 0x167437f4bc78c6a) (w 0x23fa5eec6b717b7 0x2f7e2b985790dfe 0xa3a5f0ca5d0dfd 0x1a6a5f1c3910546)))) (q (q (q (w 0x14fc5e84be58a4a 0x2f9420c848d0e0a 0x18cc02a8be311e6 0x2e6c54085cb0d4a) (w 0x2df25f2c8ad0732 0x20443dd86f3174a 0x1dd43bc881d0f96 0x15e41ca89d511ca)) (q (w 0x1dec379477591fe 0x23b438287748f77 0x2ed420c8469091a 0x1a9c4798be511de) (w 0x1545f184590d36 0x2a042e586a50c66 0x1dd645683991736 0x6aa40ec60d0cf9))) (q (q (w 0xd7c1f848ad80ee 0x1dc54881aa91cb 0x28861308a2093ab 0x9222e6c2190b99) (w 0x178436042498426 0x1b0e2f086c28d83 0x1742362c5e10d89 0x85414745d18432)) (q (w 0xa4e10a8292851f 0x92a148c2150521 0x85c191424b8426 0xc8610b83208647) (w 0x287a18fc217063d 0x17843634a1f8bc2 0xa5610a82948d8f 0x186a331c5df0cc5)))))) (q (q (q (q (q (w 0x177430e461b8bba 0x18862ee86208c3b 0x197a333c5df0ccd 0x177c330465f8bbe) (w 0x28ae10b8a2a8cc3 0x2b7a548c3e7160d 0x14a44234adf8122 0x2c1e10b8be2908f)) (q (w 0x1082140c20d0501 0x100c23044218802 0x182e2ea860a88c3 0xc5a357c5d90d5d) (w 0x83c18a4317841e 0x19262eb8648862b 0x9fa27dc40509f5 0x82c120427f841a))) (q (q (w 0x172610885c88483 0x2b5250dc20f1435 0x8bc5124ad5841a 0x1c5638a8002944b) (w 0xa38bc7170005 0x1c44001470f8e1e 0xe38980028e23 0x87a389c749043d)) (q (w 0x1d3410f47498e96 0x1d363a7821e8e97 0x102a10fc751043d 0x1e7c221440b8f22) (w 0x1d3e40286d48887 0x1b523a8c8010da9 0x205439c46d58ffe 0x1cbe404872e8e73)))) (q (q (q (w 0x1cc2392c7f70e49 0x1e3439447318f96 0x1cce3c687328e53 0x1f3a39dc78d0e75) (w 0x20343cb478d901a 0x1d5640687548f23 0x1f4236ac80d0da9 0x203c3914797901e)) (q (w 0x1c3e407870e8e47 0x102a3a4c80f0e91 0x200c3e9440b901e 0x1c4640187108f3f) (w 0xa3a5c8030e95 0x1fbc3a640038fde 0x1e6e3df879a8e9b 0x1e4a38ac7bf0e29))) (q (q (w 0x1dfc3ac47938f7e 0x1d7e3bf875e8eb3 0x1c5a3b7c77f0edd 0x84c00847178efe) (w 0x89611280108427 0x4210cc2190021 0x85c0084215842a 0x88e1118010842f)) (q (w 0x423bfc88b0021 0x236400847bf919a 0x1f3e46a80108f97 0x423e8c86b0021) (w 0x234400847d391ba 0x2600482328023 0x8ca006c00d0465 0x101c2e4400f801e))))) (q (q (q (q (w 0x176c2e842338ba6 0x17462f088468b93 0xc7a3f7c1cf16e9 0x3b41ca828f045a) (w 0x1ffe29f8bb28fef 0x20060768433042d 0x2eb2401ca890f49 0x2410b48058292)) (q (w 0x12342584809801a 0x203e1d183ec901b 0x2f8240ac4990d05 0x195c30f48478cae) (w 0x222e1c0862a90d7 0x23361f7871b0ce1 0x2d0a468c7b70355 0x148435248d58a3e))) (q (q (w 0x2a3c0d545218d3a 0x223246ec4ab11b3 0x13c23e4b438356 0x2e9625984ad16eb) (w 0x19f434282ab1599 0x1c0c1578662975b 0xecc38c4bb597b6 0x1bd452b855e97b7)) (q (w 0x2f8e1d585810292 0x2f3a5f2c5811669 0x2ac43384bcf89ee 0x2fa62e3862697cf) (w 0xfba5f5c4f716f5 0x171c3524bed973a 0x13840fd85c497df 0x296c4754bf18b46)))) (q (q (q (w 0x6725f9c45908b6 0x245504bf5827e 0x1a7a5fbc00d001e 0x2fee1868bf989ee) (w 0x2ff62ff82350bf5 0x1dc46cc8d9094d 0x5f6003817c97ff 0x300603b84c511b1)) (q (w 0x2fbe18684f717dd 0x1992601c77b070d 0xb4c5f64c058c1a 0x183433e86850c7e) (w 0x301e1dd870497db 0x1c1430882a7060d 0x302632b867d0d06 0xfb2605c4330a69))) (q (q (w 0x116c3904c0d8f16 0x1b4447147218c82 0x18fc3414c0f91f6 0x304e4e883ec9823) (w 0x2a8260ac3c50e05 0x159e2b38b151752 0x201260bc6410cd9 0x4fc2b74c198e3e)) (q (w 0x11642b44c1b88b2 0xfc438d8672983b 0x50c2c0855c983f 0x308e1a287049843) (w 0x40a361c3450d85 0x30960d0819d01ba 0x1c12613c0290a69 0x18ca361c6ff0d86)))))))) (q (q (q (q (q (q (q (w 0x2f241f74c29891a 0x19fc33e82d309c6 0x2fa631f8be89793 0x1e244128a4113e5) (w 0x27ce33e8bc909c6 0x27ca5e4c8f317ed 0x2f24308867d096e 0xe741e783d311ce)) (q (w 0x195c5ef87050d72 0x27ce2bd886d0ae6 0x13ea5fbc1dd1679 0x2e5438247af8f5e) (w 0x642104b958ae6 0x30b6040878e9857 0x1062617ca410b71 0x1c14618c5a70b52))) (q (q (w 0x23cc0a18b9310da 0x18cc22c855a9727 0x30ce3ba85cb09ee 0x1fb261ac78b0f55) (w 0x148c59d47ed8e32 0x2b0e56186269677 0x1bba61bc1e307d9 0x183c2fa4c3994de)) (q (w 0x13dc2ae4c3b8852 0x30fe21485f4987b 0x1292620c5cb1875 0x1a12615c4a71856) (w 0x172c5e84c43860a 0x13ec2048c2a988b 0xc38787b10f32 0x156c01f801901b2)))) (q (q (q (w 0x293425284a70abe 0x311e2dc87c1150a 0x18ca624c11b0375 0x13fc34d4c4b8b96) (w 0x3132627c525189b 0x10a42fd4c4d8d6e 0x1934234863298a3 0x14240b48aa098a7)) (q (w 0x118262ac5690ade 0x10625484a50082 0xffa230c4910181 0x1c643ee4c57860a) (w 0x316e015824898b3 0x16ea37bc6f70cf9 0x317e3798c5d9476 0xfb4630ca430b75))) (q (q (w 0x10a422989e298c7 0xa3a633c77518cb 0x5a45874c698546 0x31b623a856e98d7) (w 0x11262fe84490bed 0x2fda637c38f0e09 0xd143634c718746 0x31d625b867c98e7)) (q (w 0x172c625848d178d 0x31e6083853498ef 0xe4c3824c7b8836 0x31f652481a88727) (w 0x31fe22684531461 0x320629b84e50b89 0x320e206860f1759 0x1ff2642c6570d85))))) (q (q (q (q (w 0x9cc1c14c878e32 0x16642ca84189913 0x322e35386e88b2b 0x29bc1f686f306b2) (w 0x16f43e687c30f16 0xa025f6cbed096e 0x2fb23adc74b0eb6 0x28ec37a4bed8c1a)) (q (w 0x28ee2c483ab0b7a 0x1bfa646c02f0491 0x32342fa4c8f8cae 0xd641f84c8d8bee) (w 0x324e2a388489923 0x106264ac64d0c65 0x14e420c4c978c2e 0x184c61f4c998a86))) (q (q (w 0x32463c58c90987f 0x15362a9854d0831 0x1c122a9c07d1859 0xfb2616c653156a) (w 0x5942b64c9b874a 0x327e1d283ee993b 0x106c2968c1d1711 0x2e0e2348b82983b)) (q (w 0x328635e83bf0e05 0x31be5a0865118dd 0x1c12651c5ff0be9 0x329e3298ca587a6) (w 0x2f22654c2a1060d 0x2232655c3d107a6 0xe9459e4cad9726 0x21b46558702995f)))) (q (q (q (w 0x21b2655c5730af6 0x32c62b9857b194e 0x2a2426087c30b71 0xe643068c3311f2) (w 0x114c2bc8cb39736 0x32d62298775170e 0x278c223852d0ee9 0x2ecc65a87759736)) (q (w 0x2e6a65ac8ff181e 0x1a92633c50718ce 0x32d44774cb78a1a 0xe645ef8cb2996b) (w 0x23bc358877508a6 0xe642c98bbe8eeb 0x1dd4476854311e6 0x1dd65d98c0f196a))) (q (q (w 0x23d4623860d171d 0x2eba5c7c8ab11d2 0x2e3a5d7c4c10c82 0x116c60786891732) (w 0x2f7e5d988f70af2 0x1ad43e68c910dd1 0xc0c0f18bc90b76 0x1a1447382d305fa)) (q (w 0x130c47c88251886 0x23a462384b70982 0x2ecc60786891156 0x151c4248b99188f) (w 0x324622d85791766 0x1a1a3dac3a50f69 0x23da659c65b05fa 0x2fb25efcbdf1922)))))) (q (q (q (q (q (w 0x11346414c91874a 0x23bc5ef88fe996b 0x18546554bdf8eea 0x16fa5c7c8f5171e) (w 0x78c1f68cab9486 0xe741e784c111ce 0x27cc381886d11f2 0x311c1ac85730af6)) (q (w 0x2e6447a8b8f0dd2 0x23cc64c85471092 0x1ac447b845b0d12 0x23bc5ef8c0f1766) (w 0x1f242de48e78eea 0x23e430685cc971f 0x17fc3708baf0d36 0x10243054b9991ee))) (q (q (w 0xe5c18f44098d5e 0x1ba434f833501d2 0x311e08681a897bf 0x1d1c53786f31742) (w 0x238c2dd87cd0f86 0x123c2b44ba1973e 0x32cc5e44cb98932 0x130c34388250606)) (q (w 0x1a9c5d04cb3896e 0x151c4248b9917be 0x2ecc64c8b27027e 0x2e66607850711e6) (w 0x23fc5d0c597177d 0x141c64c8cb91732 0x23bc6078bb311e6 0x2e6647388ed0eea)))) (q (q (q (w 0x23e408384c11715 0x17342f8860d0a6a 0x21240e586e10d36 0x31e45c54cbb8a8e) (w 0x30762b6813f183a 0x23e45ef86b51965 0x72c65d8c1d0982 0x212409f8161111a)) (q (w 0x32642a3856d1972 0x1f925efc8f30a0e 0x2f7c4364c1d9482 0x2ecc60788ff0b12) (w 0x239c476877511de 0x32623bacb990ae6 0x2efc5efc5071972 0x23cc5cc85730eea))) (q (q (w 0x303c47388ed1766 0x239e24984188eeb 0x1a7a5ccc4c1182d 0x2e8260bc6b50632) (w 0x2fa5d0cc9917be 0xf142d64bdf80ca 0x32ce3588bbf0e02 0x2efa65dc6590e01)) (q (w 0x30fa65ec4190cae 0x1ffc3ba4c3f8b96 0x32fe00281228eeb 0x212425881cb176d) (w 0x23cc64c854708ca 0x3306134861c976f 0x17d2661c64d0831 0x14744fb4cc5885a))))) (q (q (q (q (w 0x1b456f8b42998f 0x3326152828e9687 0x332e04580871541 0x2232666c6530e01) (w 0x4fc5a14ccf835a 0x334e3e4867099a3 0x333a66ac5950add 0x333e03681070372)) (q (w 0x1b0e20c86510d85 0x331a66bc04d0961 0x119464a4cc78a46 0x15bc2848cd0992b) (w 0x159a668c46f13ee 0x11bc4fb856f01d6 0x336601382488acf 0x336e131842d0966))) (q (q (w 0x16b266ec6a90de5 0xba438c4cdf881e 0xe646194ce185ca 0xc9c50d4c33987e) (w 0x29346198b9a99c7 0x303c63388ed0f82 0x319e22c84b09867 0x16ec3ba8bb711d5)) (q (w 0x16e42648825096e 0x2ede47c88ef1866 0x2f3e5b48bcf0ab5 0x1c643ee87fd0811) (w 0x19b433882590536 0x118c47642598666 0x296c22c8c99179e 0x23cc2f18259096e)))) (q (q (q (w 0x23f434488ab11e2 0x2ac43e08ab9149a 0x1bbc35386f50f8e 0x23fc32087c314de) (w 0x23dc3ba88eb1736 0xcce5cf8c9284b3 0x2edc12c84098b76 0x23f447c8c0f11de)) (q (w 0x10642328c4a84b3 0x23cc61f8c4d0732 0x23ac5cd87dd8b96 0x2fac2ad48ab8eea) (w 0x1d1c2598bf3199e 0x10b43e08a4d0f9a 0x14e466789fe91e3 0x2e7e21688f316f6))) (q (q (w 0x22345c9c4951725 0x332c56f844d09ea 0x156c2ae8459096a 0x10b43e08a4d11e2) (w 0x2e7c27b850b170e 0x23bc19987cd0e8e 0x23dc3ba88eb1736 0x303c47e82591156)) (q (w 0x96647788fd0812 0x962204c48d163d 0x114c4fc42599762 0x23cc2e589e31157) (w 0x321c35748f1885a 0x2e7e23984b0970f 0x2ede27f86b30d35 0x2f3e28681730ae1))))))) (q (q (q (q (q (q (w 0x19f24edc46513b5 0x183452d8beb891e 0x32645cd8bf3899e 0x9643ba88eb11e6) (w 0x2e6e23284ac84b3 0x2842576c4cf15d9 0x13545914c3396a6 0x96612c88fc9647)) (q (w 0x192c63f8b3b0831 0x27764ee87cc990f 0x10b452d8b750965 0x9665d8825896eb) (w 0xc7a5d8c4231749 0x2fac5d64c93866e 0x2d963088b6497d7 0x332c28581170a69))) (q (q (w 0x123459c4ccb8966 0x33963e485be9673 0x336c25b8ce78cda 0x10b466285fd0bfe) (w 0x23d43068cc499b7 0x33a636486cf11fa 0x1f3425a874719a1 0x12dc62a85bf085e)) (q (w 0x21b42b9856708de 0x9642bc88ed0b12 0x31563ba88eb11de 0x1b3c3208cdb11e9) (w 0x23ac62a88f70b92 0x23e447d88ef0eea 0x10c425a48f791fe 0x133c26a8ac898ab)))) (q (q (q (w 0x15cc479856713ee 0x23bc12c857911da 0x23aa2b3c77511d6 0x159c2e4877519d2) (w 0x159e47f88fb11ee 0x940838acb1715 0x2234550842f165e 0x15b409f816102ca)) (q (w 0x21b42b985071536 0x159c3ba88eb0b12 0x96447f857911da 0x143464e456791de) (w 0x23de28e850e90db 0x23fe07580e316f5 0x18cc31a8473051d 0x27de3258cb1172a))) (q (q (w 0x3212455c8ab0be9 0x2c741244aa18826 0x2b2e12e82489593 0x172c4fb87dd11e1) (w 0x23b412c877511d6 0x1f762b38c0f11de 0x23f45df85430731 0x1f7447a85730d96)) (q (w 0xe6612c8567181e 0x12d44ff86b716a1 0x10b44798b7b199e 0x2d0c56f8cac8fbb) (w 0x296c259840d091e 0x23c621688ed16ea 0x238c366854311f9 0x13fc479848b0832))))) (q (q (q (q (w 0x22345c9841893ef 0x12d45a18adf089a 0x13fc28588f113ee 0x10b447688f30fba) (w 0x123c5df85548fbb 0x296c665840d0826 0x16c425b882516ea 0x1f7439e87c10b7e)) (q (w 0x23bc3ba88eb085a 0x303c1cc82590ae6 0x2eca3eec8f90ace 0x23cc3ee89f31932) (w 0x159c607825911de 0x123c25647dd91da 0x150c20c852d092a 0x31343588bbf0d36))) (q (q (w 0x15cc47986cb11fa 0x23ac3ee88f50b9a 0x9642b38c0f0eea 0x2e845d942598732) (w 0x9642b38c0f11e6 0xe663e4867284b3 0x12ca2b3c4c90b62 0x56c0dd4427884e)) (q (w 0x9641998bb28eeb 0x29441c3425991de 0x9663ff82588667 0x2e92361ca5d0d85) (w 0x1f76206844718fe 0x2d5a412c6571931 0x2c8437f48ef821a 0x153e2a78a5c91e3)))) (q (q (q (w 0x1ae438148f38b8a 0x23e629e8a5c91eb 0x27ce20c84990cf9 0x195c37f86e10cf9) (w 0x1b1629286c493ef 0x334c2d84adf8dd2 0x12440354b438992 0x2e4e0a4855c96a3)) (q (w 0x32ba5cac5cb13f1 0x10b44d84bb38af2 0x31fe0ad88b0981f 0x245a5d3c589174d) (w 0x162459e4c858d3e 0xdb448c4c9d876a 0x32be1d183ee995b 0x32c62bc8a45193d))) (q (q (w 0x246a665c5cb0c79 0x134423e4ccf876a 0x14744ff4cd1896a 0x31fa669cb2f085e) (w 0x1aa46424c7f82ba 0x1c6c5884c858d4e 0x33a61b68c6299b7 0x1bca675c3af07d9)) (q (w 0xcbe1d783ed065e 0x33b616a82d90e25 0x33be1d28ae5193d 0x33c60a681510e29) (w 0x33ce2d1859f0831 0xfb267ac57b18e1 0x2a4a67bc39f06ca 0xb6410f4a9389c6)))))) (q (q (q (q (q (w 0x344584cf985aa 0x21ba67dc90f001e 0x333e2d185a1199e 0x2b2a67ec2c50bf5) (w 0x2e02163c027058e 0x2467d4cff8af6 0x328e2e38ca299f7 0x32c2680c3e3111d)) (q (w 0x238a681c1e505ba 0x14dc0bd4d0587c6 0x34260838b7a9a0f 0x12d2685c5cb189d) (w 0xcdc3814d0d8126 0x15bc07585689a1f 0x344e1ed89029a23 0x12ca68ac2430bed))) (q (q (w 0x122c23e4d178132 0x16ec527855a9a33 0x347654384a69a37 0x171267dc90f19f5) (w 0x58c0cd44db89b6 0x314133844a9a3f 0xf1c67d4d218182 0x3e468f4d238796)) (q (w 0x67406e81a09a3f 0x9bc22b801c81bb 0xaac3824d258192 0x98c1254d27854e) (w 0x22c04388b09a53 0x34b622984189a57 0x32de4588a19196d 0xc6618c86b50d39)))) (q (q (q (w 0x1304413808d120d 0x52455e4d2f8992 0x38c58a88b09a63 0xdc41ba8cfa9a67) (w 0x34de0a181aa9a6b 0x215a69cc4990c71 0xd7c3a28d3b8a8e 0x26e04d84b08e8b)) (q (w 0xeac55e877b1615 0x10bc04584b28ef7 0x34fe2c9856c9a7b 0x12b26a0c2350579) (w 0x2c8c5114d4389aa 0x9e45034a23895a 0x122c2774a079622 0x351e57283ee9a8b))) (q (q (w 0x239a6a4c0e5042d 0x147e2b8856f0a3e 0x1a9434d833b063d 0x28162858a0491cf) (w 0x12ca68ccd190965 0x2c9429a4a339466 0x353628386a49a97 0x141c34d833b0d49)) (q (w 0x354614c8ad29a9f 0x141c6a7831f0d49 0x2cce5938b329aa7 0x336e1758cdb193d) (w 0x3556090811f1185 0x17d42fe82630491 0x35660f188549aaf 0x2cba3a2c7451215))))) (q (q (q (q (w 0x5bc56e4d5b8a3a 0x35765a48b3295bb 0xe0a6afc4291aad 0x332431947778eee) (w 0xf7449e4cc98c7a 0x358e22985fa9ac3 0x17f26b2c11f09a5 0x111428f4d67885a)) (q (w 0x1062222c4b50962 0x10b46ab4d698852 0x8fc11c8ad29ad7 0x8fe5c78b108473) (w 0x1c0c38084990b59 0x35be17088289adb 0x13d26b8caab1349 0x12d425884230926))) (q (q (w 0x1774662899689eb 0xb7c4724d738bb6 0x2c4c5198b7a9aeb 0x14b44ff4a33885a) (w 0x10b42fd4d778a3a 0x14d40148b249af3 0x9c01485fc964b 0x14d42148b329af7)) (q (w 0x10342268bb09667 0x5842cd856e9763 0x319e25b8c669afb 0xe0a6bfc60d0bed) (w 0x2972187c30f074e 0x2ab46614d81884a 0x8c469686e89987 0xc7a696c31f1456)))) (q (q (q (w 0x123419b863b0722 0x360e32886ff0e02 0x1c042b183910c75 0x360c64c45638dfe) (w 0x1ac434e869b01da 0x32cc2a0837a8c77 0xc7c38085630776 0x8c411585df1ae2)) (q (w 0x360c36b8c4f0c76 0x1ac434e869b01da 0x99434286668ac7 0x114c374837b044e) (w 0x177c2a6841913fa 0xc641ec86350c7a 0x3b42b18d2d072a 0x18ee627869d0d36))) (q (q (w 0x32ce31a848f0c79 0x14145852d1aad 0x91c40085fc9a5b 0xc7c116828f042a) (w 0x187469680ed072a 0xc7c114840d0c9a 0x20060768cb3072a 0xb2c34185fd0c39)) (q (w 0x122c147852d0582 0x1ba4400863308da 0xc7c5158229045a 0x18ec2068cb3072a) (w 0x18ee34e869b01da 0x200603c80831045 0x200444b8075105d 0x360e26286729a5b))))))))) (q (q (q (q (q (q (q (q (w 0x16fa673c4c119cd 0x32268ec4c11a3a 0x73c4154d8580ce 0x1a6a6c3c93d1126) (w 0x16242dd4d898a0e 0x36360868a9e9b17 0x227a6c7cbb70831 0x129a6c8c88f0da6)) (q (w 0x20c4494d938982 0x243e54d959272 0x22d26cbc9a1001a 0x3666494800d0012) (w 0x12dc26286831229 0x200e40184a69b37 0x1dfa6ccc00f1b31 0x367644e8009001a))) (q (q (w 0x36723d1c7a3094d 0x22e26cec89d001e 0x24fc004800d001e 0x1a742908a1e9b3f) (w 0x1a1424a8acc943f 0x172c2fe4acd8cfe 0x368e2e585f69b43 0x369626184c912d5)) (q (w 0x369e2bc857b110d 0x36a6492857b10e1 0x19fa6d5ca85094d 0x1f5c1194dad8c96) (w 0x116c2524daf8e32 0x36ce22d84a69b63 0x168c2e284970341 0x36de2858d4a9b6b)))) (q (q (q (w 0x11ee2b88b2708f5 0x369c43b85891305 0x36e635887009b4f 0x2fe2331c4990cc5) (w 0x369c5594bf98d4e 0x369e32088a09567 0x198e38086630e05 0x139e27084e70831)) (q (w 0x124c52e85930b59 0x15ba294c5291862 0x36f623a8dbb82d2 0x13c6278840d09e5) (w 0x1dfa279c41309dd 0x16f26dfc0870116 0xc0c6ce4dc18982 0x13946414dc385fa))) (q (q (w 0x308c3fa4dc5881e 0x14a438247f58c96 0x183433f45298e02 0x5de02981769847) (w 0x371e35e83bf0e01 0x16dc2ab85230b59 0x297444d4dc98302 0x30c444c88691b92)) (q (w 0x227434286170b26 0x37266e38ca10932 0x16ea6e5c89d1641 0x210c44981e313ba) (w 0x1ba42a6835906e6 0x27762b986bd113a 0x19dc4ee854f1135 0x12646e58dc905a6))))) (q (q (q (q (w 0x153e44e8ca11b8e 0x1a1a4eec2650d0d 0x2c8430c8265104a 0x1bdc3744dc9913a) (w 0x186444e8b211b92 0x227441286fe8def 0x372e44e88249b93 0x1e245208c750b7d)) (q (w 0xfbc169867e98eb 0xf1443481dd18ea 0x18646e58705073a 0xf644494c758dee) (w 0x137c4fb4c7598ea 0x227463a889b0a92 0x1b4444746f78dee 0x36726e6c8a518eb))) (q (q (w 0x15222a7c54f0dee 0x372237bc89d108e 0x2b5c67a48478dc2 0x195c38083c91126) (w 0x148c44c88690832 0x211c2c98c311642 0x1b846ce86f71136 0x224444e86190c2e)) (q (w 0x372c33e454f8a9e 0x1bde2a7889d1642 0x211e44e89f71931 0x226c0f28a610b7d) (w 0x14a459d839d09ca 0x224c22684b7113a 0x370c18086791046 0x19fa33cc84705a6)))) (q (q (q (w 0x367444e8679104a 0x1bfa2a7c6f70a9e 0x1bdc2a788250d7a 0x116c44c454f913a) (w 0x1bde22d855e8cf3 0x227a412c4e90831 0x5ac2b648478c1a 0x370e1e8870295af)) (q (w 0x9b46e4c4530c41 0xfc1c34dcb8dce 0x9e44f389ef0576 0x374613c86289b9f) (w 0x33226e9c5791131 0x3674121831f0016 0x1a6c35286b51746 0x18542fb4cc98b96))) (q (q (w 0xa0c3108c8c9bab 0x142c3bf4dd7844e 0xb4c0614dd98866 0x376e15f82b91a5a) (w 0x12a426286851145 0x200606188231002 0x18542fb802f1991 0x172c62582a51b3a)) (q (w 0x2e8c1474cc994ea 0x18542fb802f0486 0xbe53a85cb1b3a 0x27244348c190f55) (w 0x3a406f889b033e 0x225c20d877f0a7e 0x1c18f4c19861a 0xa8c14288911832)))))) (q (q (q (q (q (w 0x226440e88a3005e 0x122c246848f0922 0x32cc664845908d2 0x1acc216889d0832) (w 0x172c3528a750d6a 0xbe4548dd90852 0x172c0178dd90d35 0x30662e58562805f)) (q (w 0x2e8c65984470831 0x227435986b5063e 0xbc00580050b96 0x172c31d8a751832) (w 0x1ea46ed4ba394ea 0x223412e82611002 0xa2c0238d9d156e 0x8d444b8273054a))) (q (q (w 0x22746598d689003 0x22362e58ba30a42 0x2bd4216841b1001 0x18542fb80551896) (w 0xbc44682871b3a 0x2e8c34e86b51832 0x97466185cb14ea 0x312c6ce86150bee)) (q (w 0x1ad44468055050e 0xbc5d1869d0a42 0x172c44e8a751832 0x19343078418805f) (w 0x141458d56850f 0x1dfa400c02f0b96 0x1a7414780ed048e 0x29d435a83190d36)))) (q (q (q (w 0xbc2fe8801045a 0x3b418f48018b96 0x22363b487bc81db 0x1a7429086e10d8d) (w 0x3674375828501da 0x172c2fe82631002 0x355a5d1c02f13c6 0x29d2664c31f000e)) (q (w 0x1a945d188a90d62 0xa0c1428cc90d3a 0x17f413188011b3a 0xa0e01789e30b96) (w 0x227453a86131b1d 0xa0c659802f13c6 0x14c0bf402f8b96 0x30c41e987088507))) (q (q (w 0x1c2622786208c27 0x15aa400c45b1371 0x2e4a44ec58d08d6 0x36725d1c4f717ae) (w 0x211a5ebc3cb078e 0x211e4478a750da6 0x33261bb83731b39 0x227c6b4c02f1149)) (q (w 0x1ba42928cc29b1f 0x18645664cc3959a 0x311e0df8c469bb3 0x285c41181e51135) (w 0x243c03389e4942f 0x34cc56d84b09bb7 0x2c844f28d3d091a 0x376c0cb81a1121e))))) (q (q (q (q (w 0xbec67d4adb87fe 0x12442584d338602 0x20c5a680c1120e 0x1c126eec8e300da) (w 0x244c48d8ddf8ca2 0x16ec13c85730b12 0x1cf43b287c10576 0x7140a081ab0e86)) (q (w 0xbfc22584b29bc3 0x20c5a68ddd120e 0xf6c47183fb00da 0x34e2225c3dd111e) (w 0x378448585c50812 0xaec13982791226 0x6fc0d587430eca 0xfec169890f0282))) (q (q (w 0x223c1ed88e307ea 0x212c1ec890107ba 0x34e62a3844b081a 0x24226eec5a30b89) (w 0x243c2b985951866 0x245426089069867 0x8643268ba91bc7 0x15bc688863902d2)) (q (w 0x24226f2ccb308d2 0x16fc2dd8de50af2 0x9e44898ddf1236 0x1d943e082bb04e6) (w 0x6726f2c7430e7a 0x4fc484856f0922 0x30cc6f281ab1422 0x21bc6ee890b0396)))) (q (q (q (w 0xb4c206844b1a72 0xf6c47183f507f6 0xf6448083dd111e 0x241a225c5471096) (w 0x243c036808313fe 0xf7444783db11c6 0x34e63e085ba9867 0x111c6198b530359)) (q (w 0x243c2b985230832 0x3262619c3dd111e 0x18e2225c90f0896 0x13444834de584e6) (w 0x379e4718083169a 0x37840d58bf510dd 0x16fc3e687471bce 0x212c24b890b0396))) (q (q (w 0x2c842a38c990a7e 0xb4c487844b096e 0xf6c47183f507f6 0xf6448083dd111e) (w 0x2fd60ce886e8897 0x6ac6f0c13f0282 0xaa433987fb0e8e 0x209c18581cf0992)) (q (w 0xaa648a82d3169a 0x13242b98b8f0ce5 0x33ec17c88270552 0xaa6699891505a6) (w 0x209a5c7ca410b61 0xb4c15482ff0ace 0x2fd2154cd33122a 0x16409f81410ae6))))))) (q (q (q (q (q (q (w 0x290405381ab0b7a 0x245a393c7270e3a 0x244c5408bf58d92 0x19c413982790c7e) (w 0x1c9c3b387f90576 0x238c5a688270992 0xbe417f8cfa9bcf 0x379c30089109bd3)) (q (w 0x34cc48a82d30552 0x164451a42a99bd2 0x4fc0a0890910de 0x28d648781ab1422) (w 0x26c431f8a81122d 0x21bc1d586f519ba 0x24642c785911236 0x332c4d845918ae6))) (q (q (w 0x1b242af891708b2 0x15cc2c8890902a6 0x144420545919232 0x90431c875713fa) (w 0x180424480150c7e 0x2a433886070c12 0x171425b8673014e 0x9cc13c89130b22)) (q (w 0x1c943b282bb057a 0x1d0c5448a6f1562 0xaa44858a350e7e 0xb4c4868905121e) (w 0xf6448083f507f6 0x2464699891511c6 0xf744478b4d0896 0x566f4882707b6)))) (q (q (q (w 0xaa624584950c71 0x242c205c5411095 0x540e781c70913 0x37a441383dd111e) (w 0x144668385c4802b 0x243c29e8c0f1531 0x16461fd85230896 0x243c300c58d1659)) (q (w 0xc3427b8c848c0f 0x29bc402855d0de6 0x28d439f8a531512 0x246c43783ab037e) (w 0x14f45968a5d1bba 0x54c2b98919121e 0x20c20586071212 0xf6c4718591120e))) (q (q (w 0x223c22583d91202 0xc2a2c8c3fb07ba 0x1642303c4e509ce 0x241a2c8c90f1642) (w 0x243c59046098106 0x20c25889068e4b 0x223c1ed88e300da 0x1a9c1a44a9987ba)) (q (w 0xe1437980f1061a 0x1ce45298a6f030e 0x2a645dc47398756 0x223c48784090b76) (w 0x1644485857307ba 0x15cc2dd4a998e4a 0x32162c8890b1773 0x1b40418a8b120d))))) (q (q (q (q (w 0x32143e687470356 0x223c1ed88e31532 0x3572392c72507ba 0x245c2838c33020e) (w 0x242443785990d92 0x1c9409f81530282 0x24641ec8901121e 0x164448583dd111e)) (q (w 0x312c48947258896 0x116c4d889170932 0x10245b386c90832 0x15cc48c890f0a46) (w 0x245c2e589b09533 0x30ce48986c90c7a 0x15142ca8a991211 0x245456d89070106))) (q (q (w 0x212c437830501fa 0x73c0e581c5104e 0x243c2c8890b0e4a 0xf6c47183f507f2) (w 0xf7444780150896 0x2ea404d459187f6 0xa0a04dc3dd07b6 0x68406e81011652)) (q (w 0x241c58a809b16a2 0xf6448788270fde 0x242c11683dd111e 0x244a04dc13f0b8a) (w 0x3f42aa41018b96 0x342c4d842838a4e 0x5fc1918d3d16c2 0x14741a480e9042e)))) (q (q (q (w 0x11403385550a4a 0x66c0d0809b1bb6 0xf641fa83f90506 0x16442e283dd002a) (w 0x2e4204dc44b07f6 0x246c141c5890e72 0xfd41fc83470e06 0xf644808141002a)) (q (w 0x242c1ee888f038a 0x1c961fd85910b8a 0xa0e0e281410505 0x246c38186b917e9) (w 0x26c43782838506 0xf6448083f507f2 0xf7444780151232 0xfec2c885c51216))) (q (q (w 0xfe4141409b8896 0x24641ec890107ea 0x242c1ee888f002a 0x112c1fd85910b8a) (w 0x20c2608b728507 0x212c0e58a8b120e 0xc140568ddb122a 0x68409f804500d6)) (q (w 0xfd4141886f0336 0x5411683db11c6 0x171448583dd111e 0x26c20683fb0b22) (w 0xfe626085be8507 0xc143e08739922a 0x1fbc0d588270e7a 0x278c6414a998106)))))) (q (q (q (q (q (w 0x26c460789170c1e 0x2a2c695830b0d92 0xf6c4718a99120e 0x3e404d822d0452) (w 0x24641fa83470e06 0x3f442581cb0896 0xa0c00a872510de 0xfec2c885c51216)) (q (w 0x34721a3c3dd111e 0x109c4838a998106 0x1ac18280ad122a 0x15bc22c8049044a) (w 0x4fc0a9819d1212 0x3e442581cb068e 0xa0c392886f01fa 0x1714485809b081a))) (q (q (w 0x24041ed88e307ea 0x223c00a822d07b2 0x1262c883fb07ba 0x125438186bf0831) (w 0x323204dc22d156e 0x26c450389170202 0x26c382891b0d92 0xc1448a8709089a)) (q (w 0x24041fa82d3121e 0x8a4225891907b2 0x12425b8591002a 0x223c1ed88e30106) (w 0x152c303410187ba 0x73c0e3890b1096 0x8b411483db121e 0x1241ee888f002a)))) (q (q (q (w 0x26c44f189168507 0x24644ea841b0d92 0x125c636806a868f 0x4fc0a98de11212) (w 0x1ae41384b7068e 0x1c743938a351215 0x244c13c82bb0ece 0xc2c33d828300d6)) (q (w 0xb4c0418101104e 0x24041ed88e307ea 0x8b4114844b07b2 0xfec1ee888f002a) (w 0x1ae02484b70b22 0x8d44d88c0f0bf5 0x242c3938767057a 0xc2c14184d90cf6))) (q (q (w 0x238c1fa82d3104e 0x112c1ec890107b6 0x223c00a822d0452 0x12425b83fb07ba) (w 0x245a080c06b120e 0x1b244d88c0f172a 0x1c1448d8a071226 0xc1426b89150136)) (q (w 0xfd4169890f0202 0xf6448083db11c6 0x164400a844b1232 0x1ac4838049096e) (w 0x28cc62d85fa8137 0xc1438489b1181e 0x241c04d806d169a 0x54114804900d6))))) (q (q (q (q (w 0xf6c1ee888f0896 0x12545954015921e 0x113459085290e06 0xe8c0ee8a468093) (w 0x45408c88b080d7 0x40650b8d868137 0x347a08ac08d1b7d 0x3c4044283877a)) (q (w 0x112e22687dc868f 0xa1a26bc3e70e89 0x2a945e842878bbe 0x181e20287ae8b23) (w 0x184a35fc1dd1939 0x89c6ec4613845e 0x8e610582388e4b 0x27e04f80050141))) (q (q (w 0x31ba050c1e319d1 0x24a46cc47278b2e 0x1484363869c8e8b 0x1f760128c268f5f) (w 0x20fa0bec00502f9 0x2f8a404c9710986 0x122c23c4a1788b6 0x291e2ef8bc6946b)) (q (w 0x2ade2ee85df0cfd 0x1f0c56dca6f1615 0x2d3632086289653 0x18825a8c1d710e5) (w 0xa3a5e8c5f70892 0x2fd631a863300aa 0x312c02a82a1051d 0x31643054c279502)))) (q (q (q (w 0x316e1a286e898b3 0x31b641984c512c1 0x199e31a8cb30ccd 0x24006800f0fa5) (w 0x116c2b04c6f934a 0x321622d862c9907 0x327633e849d1759 0x1bca665c0e30245)) (q (w 0xe266ecc2114ae 0x1f8c316445788ae 0x341e2d18b2c99d3 0x24006800f0431) (w 0x3c1094d1f8bb6 0x22142c089809a67 0x1df63a6877c9b0f 0x31526ccc4631659))) (q (q (w 0xa244894c55812e 0x37026dfc63f0c82 0x42c38b4b299652 0x37760b5856e9bb3) (w 0x37863e1858915b5 0x2c425ecc47517b1 0x2c7a386cb0b0e1a 0x17ea6f3c535088e)) (q (w 0x208a6f5c5cd0866 0x2fe43794ded85c2 0xbc4504bf98aba 0x185456f402f914a) (w 0xddc3744adf86ee 0x37bc1b98d1e9bdf 0x4846b24def8dd2 0x3400784d29acb)))))))) (q (q (q (q (q (q (q (w 0x37c642d800910b6 0x425afcb5f0e05 0x2664007800d0012 0x3c00482148023) (w 0x3400488be9be7 0x19fa6fac965001e 0x1a126fbc6e90df2 0xc0430c8df98092)) (q (w 0x35c46fc4dfb8456 0x14a43414df98dae 0x1aee35d84190cae 0x1c043818657163d) (w 0x35c46fc86170d76 0x19dc37446bb8dae 0x50443b4b1f8e02 0x37f60d58a111bf3))) (q (q (w 0x323258fcb1f0d75 0x1b4400a4dff8c1a 0x1af40078d971c03 0x37ec58f85e10d62) (w 0x2f2235dc6bb05f6 0x1b446cb4b1f87b6 0x3c68f834714fa 0xf3436b8d711793)) (q (w 0xf3467d86bb0792 0x1ba26b8c6bb0792 0x116c4b94d978d62 0x54c6fc4dfb92c2) (w 0xc0430c8df69bf3 0x2d5a35dc6bb1ae2 0x1b443e54d7188b6 0x19645e48cfa8f97)))) (q (q (q (w 0x1aec1bb83730bbe 0x33ec36987be9793 0x37de35d837306ee 0xdcc1bb86d319f5) (w 0x37dc00489970d76 0x37de35d837706e6 0x37dc00686d3132d 0x1aec1b9837719f6)) (q (w 0x17741fe867e9bef 0xddc5e48df7001e 0x178438086bb06e6 0xdcc5e48df7001e) (w 0xad46ff86bb06ee 0x1aec1b983771a3e 0x1aec1bb8373163e 0x19fc3718cba87fb))) (q (q (w 0xff41e682fb0d76 0x1b4c4d743fd9792 0x240413c89128d77 0x3c00488c68dc7) (w 0x75c40f49af801a 0x54c4344b1f83b6 0x36cc4834bc98292 0x72c4194cbb9226)) (q (w 0x28345084df7838e 0x261c4d74e038576 0x29de53b82ba935f 0x3400780090f7d) (w 0x1ea42534e05932e 0x1d47014e078576 0x382e2838d5c9c13 0x15b458784530811))))) (q (q (q (q (w 0x20c4f64e0d8a0e 0xb7c1f74e0f9b82 0xd7c0e483ec9c23 0x17a4129860a9c27) (w 0x3856041896084a7 0x1b0270bc083154d 0x1d454f46c18a4a 0x1dbc3fe4e1985ba)) (q (w 0xcae19583150d5e 0x1abe58489c71289 0x2854489823d1355 0x28744a1476f857a) (w 0x2e7450e47fd9372 0x2c261328308938f 0xc7a5cec6411ba1 0xe445838e1b8016))) (q (q (w 0x1a9452e86b90e0a 0x33721c8c5e10b22 0x157a66ec3b50b02 0x1cf43964e1d8666) (w 0xac415580c48e5b 0x387e2b9819c8563 0x54c710c0750355 0x389613c8e089c47)) (q (w 0x1e4a713c78b186d 0xebc5ed4e298b06 0x161c2c1879497b7 0x38a62c38e289c57) (w 0x8ca3bbc7770571 0x1ab46d747d58faa 0x91c5e046a98d52 0xaec00b82408d5b)))) (q (q (q (w 0x131c2df40178572 0x160c260845e9783 0x2c445e085790b0e 0x29bc5588a411616) (w 0xfbc3c187870f12 0x161e02e819688bf 0x5e3898755002d 0x2aea5e0c50d14d9)) (q (w 0x15e42de408b8116 0x1c5c3ce84209b5f 0x38be12e8c8c9c5b 0x318a718c46f1751) (w 0x18b2719cc5f0db6 0x27bc55c83871836 0x53e0a7870a9837 0x375271ac60d0dd1))) (q (q (w 0x2cdc1f74dd58486 0x17c42594b378dea 0x1a0a71bc4d90d0a 0x119431c4e3989d6) (w 0x2db271ec64d1c77 0xbac6c14e3f97e2 0x1bd4312855e9b07 0x29bc5448bf89c83)) (q (w 0x36be2648dae97f3 0xfba721c1110e15 0x15e463e4e4585a6 0x1edc59a4e4782a6) (w 0x392e2bd8b929c93 0xb42726c0490b89 0x152c2734e4f848e 0x1ac4381454b8b8a)))))) (q (q (q (q (q (w 0xfb41a583849ca3 0xae41a883829ca7 0x1dda72ac9e713de 0x1e0450e834b069a) (w 0x10623bbc3a51caa 0x39563418aad0932 0x19ba0a5c14b029d 0x43c721414f8c82)) (q (w 0x1fc03d87149c87 0x395e35b870280f7 0x19c4337843d0c15 0x1a0a72cc29b053e) (w 0x13ac2e24e5b8c96 0x80c26d4e5d83e2 0x39562918e5489b7 0x2fe272fc4d90d09))) (q (q (w 0x1112730c57902a6 0x111631e8af500a2 0x39860a98a671cc1 0x18e2731c45b1795) (w 0x18aa732c2a10556 0x9e43208dcf08be 0xb7c1f787811572 0x196c64b445f874a)) (q (w 0x209264bc6830d0a 0x373e64b882589c6 0x338a733c2790705 0x35e1c3838301ae) (w 0x33066cb84531981 0x365c72884531861 0x39a603c84a699c7 0x1922735c4e91605)))) (q (q (q (w 0x13a434247ed8fda 0x2bfc31644e98c1e 0x39be0418a109cdb 0x152a57ec45b15f9) (w 0x1940d0454b8402 0x15e45a98e229ce3 0x19fe661867e9ce7 0x330e4e285791301)) (q (w 0xafa73ac41b0bf5 0xeda506c1ad141a 0x15e437943b78efa 0x195632a86388efb) (w 0x39de15782a71845 0x245232ac2850ca9 0x20e273cc9110c1a 0x36966d2882f0982))) (q (q (w 0x17ea5aac14316a9 0x1fc6784e7b8c2a 0x15e4261895e9cfb 0x1a1273fc5bb0b7e) (w 0x3a0626e86190606 0x212a304c609111d 0x213a656cae1195a 0x39d21b1cae106c6)) (q (w 0x20c0d64e75846a 0x37ce0068df29d07 0x26ba71dc6511c75 0x87a742c3c3077e) (w 0xfbc1b583670762 0xd1a1d8c2df1412 0x2d52743c2fd0606 0x2a944d04b558af6))))) (q (q (q (q (w 0x3a2e16f898c9d13 0xfbc746c6711289 0x1f343e3878b1562 0xb7403c89f49d1f) (w 0x2f9e5f387429d23 0x20aa5ddc2df1775 0x3702749c93900f2 0x2e3274acbbb0f92)) (q (w 0x370274bcdc10f92 0x2df21ccc4c10732 0x15e44184e9988b6 0x374c4544e9b907e) (w 0x22041da89be9ba7 0x22040a1897c9d3b 0x37045218a089d3f 0x39267248d369d43))) (q (q (w 0x340a751c7471a6d 0x3a96413891b0986 0x3a9e4af814910e9 0x1de41f782b7070d) (w 0x1b344424ea98f12 0x15e452c4eab90de 0x3abe032819c9d5b 0xd1a758c309017d)) (q (w 0xed44e24eb38676 0xe741594eb5910a 0x3ae60a989009d6f 0x3aba75dc0670331) (w 0xf440cd4eaf87a6 0xd141ea4ebd81fa 0x2b9c4db43458dfe 0xd341a78e1695cf)))) (q (q (q (w 0x1e041aa87609d7f 0x3b0639581128ec3 0x1cf452987811ca5 0x37ec4c54e538e7e) (w 0x1c4439a81589d87 0x79441040d981b2 0x1b446c7415983ba 0x39b43b147118da6)) (q (w 0x1cd611a82b90b8e 0x363e4b4864112d5 0x1f3a736cb210331 0x3b160068009001e) (w 0x25ea763c1dd10e9 0x662764c9b90af2 0x1062765c3d7055a 0x351440e4ecd9966))) (q (q (w 0x3b4635a86e89d9f 0x2f12769c1c510e5 0x15ec4394bc584f2 0x3b5e32b881c9dab) (w 0x2f2a76cc57b1669 0x1582674c27919d2 0x37ca76dc15108ba 0x1f2a76ec2690542)) (q (w 0x33ec004800d001e 0x3b7e36789108f97 0x1aec48b4ee18da2 0x3a8c3de46bb9dc2) (w 0x3b6676c81c51dc7 0x50c6004ee58106 0xbec68f4ee788b6 0xf341e48d1e9dd3))))))) (q (q (q (q (q (q (w 0x3bb63668c6e9dd7 0x3bbe1b883751a6a 0x3bc64c086cd1211 0x31ba775c6151dd5) (w 0x198a779c3cd0792 0x2f4277ac22d0792 0x37b44514ef78492 0x229c0a08abc9bdb)) (q (w 0x2af649989c5110a 0x3be649782791369 0x3bee48d86cd1389 0x22425f2cee317c9) (w 0x24ba771c9210106 0x7145bb4d6f9ade 0x3bfe388888e9dfb 0x24ca780c5df17e9))) (q (q (w 0x3c164808f038d9a 0x39ca783c8111615 0x78c4a24e73839e 0x72c4274f0990c2) (w 0x39bc4804f0b83a2 0x210a786c9071212 0x26f2787c1d103c6 0x2172788c9150d9a)) (q (w 0x367a789c84b0da6 0x244614f1587a2 0x210278bc00f001a 0x21a278cc1cb038a) (w 0x3c6678c884303ae 0x24ca762c99d1d89 0x3c5a78dc98102a6 0x7844104f1792ee)))) (q (q (q (w 0x220258fcb1f1082 0x210a78ec9bf0b12 0x207a78fc1cf03c2 0x3c7e78f88230396) (w 0x3c864af80791061 0x21d2791cd8f12e1 0x2202792c85303ae 0x1bd2793c86103ae)) (q (w 0x40a794c9711b1e 0x14ae0cb819d0a56 0x3cae0fc82f907fd 0x3cb61e583c71e2d) (w 0x2fd2797c34714f9 0x150c30e4f318c96 0x3cae1e58f2a9e67 0x15e40e58b5313b1))) (q (q (w 0x24d40a989829e6b 0x296c24786829e6f 0x13741828f3996ea 0x3cf624985aa9e77) (w 0x3cfe49586cb1265 0x26da7a0c4130aa9 0x130c41d4abd957a 0x9e44dc4f4392da)) (q (w 0x123c2b74f45926a 0x3d262ee85f49e8f 0x3d2e1dc81f907fd 0x3d363e084c31b55) (w 0x34ca7a7c28d0c79 0x257a699c00d0012 0x6a40418ee302a6 0xf346664f51835a))))) (q (q (q (q (w 0x14d42238554999b 0x3d5621689fe9ea7 0x2b326d4cda91245 0x3d5e11383010c22) (w 0x214a7acc48f1749 0x50c4914f5b8982 0x17bc2544f5d90e2 0x1fc43b48a85057a)) (q (w 0x11d46354f5f8ff6 0x3d86170856698d7 0xffa513ca270575 0x265a7b1c3b903ea) (w 0x2c2c4be4f658d96 0x197c24a82b09ecf 0x2a9470542b18cc2 0xe232fc50702de))) (q (q (w 0x114605f80c508a2 0x198641e807912dd 0x1aba22bc26f08ad 0x46c6b246af856a) (w 0x38362ee8e0c9acb 0x3712777c3791ddd 0x8a456f4dc58822 0x2ed62ce8bb495bf)) (q (w 0x1aa262cc5d518b1 0x73470c46a98422 0x3b9e0e08ee69c33 0x39623f6c5d70fd9) (w 0x83c188421b8436 0x325e1178c968623 0x19fa6e7c22f1b9d 0xe4434d467f956e)))) (q (q (q (w 0x2ed635b8bb48723 0x271a354c5d90d51 0x2adc72a49c7874a 0x373e17e8dce9cab) (w 0x2e9a5aac1c516a9 0x130c2534ba783ba 0x13ce20784f29cb3 0x33fa7b4c2a51be5)) (q (w 0x52443f4cff8292 0x3db6320898a9ed7 0x9e477c82e1106d 0x3dc60e388209edf) (w 0x221a5bccb791085 0x26ba7b9c8a9037e 0x6fc5bb4f75878e 0x2de40df8f709eef))) (q (q (w 0x3de62628a069ee3 0x20f27bdc1bf10f1 0x29346104f7d838e 0x3a6e2648e9a9843) (w 0x12c27bfc273070d 0x2e4a161c6390586 0x27bc526838517f6 0x141c58c8b2c9f03)) (q (w 0x3de61708f789f07 0x3e161d581410709 0x12fe3ce84bf0841 0x9023cec8d50b21) (w 0x1d2450d87570002 0x175c6e84001841e 0xca412780010ba6 0x2f141c382bf0536)))))) (q (q (q (q (q (w 0x1d94107c279142a 0x1cfc3a18a5315fe 0xd1c34e432982a6 0x33343808d1f0bbe) (w 0x21a40e988228e03 0x26023abcf7116f2 0x293c37b4b798af6 0x5242bd8f719b82)) (q (w 0x3e260a486f69f0f 0x3e2e04183291cdd 0x199a7c6c1cf0b61 0x3c3c4494667842a) (w 0x7844154f8f9e16 0x24740f1884c9f23 0x15e462e877c9f27 0x3e5e2608db09f2b))) (q (q (w 0x1c1a2c3c1f30b0d 0x1e2c50447078c7e 0x339667286729f33 0x3e625cfc087173d) (w 0x16fc67287cd0dba 0x1c6c50446dd85be 0x3e467c8884e9f33 0x3e6e07b81f30279)) (q (w 0x1a7a769ced31125 0x7cc0cb4f9d89fe 0x3b5676a893a9f3f 0x3b4c0ee81d110d1) (w 0x24e40e888969da7 0x3e8e2cd856c9f43 0x3e964a081d1113d 0x250c49d8c831271)))) (q (q (q (w 0x22e40e8877e9f4f 0x3ea619c819e8eff 0x41c5268c3d1a95 0x13046e08c7d0f82) (w 0x335e02a8cd6987b 0x38ca435c86b0831 0x1eba6a5c579074a 0x854112821715ee)) (q (w 0x123c30f4fab8432 0x2e94256840d082a 0x2bdc1518f309f5b 0x343e19d8d0e9f5f) (w 0x3ec60f281e3103d 0x3ece45086f7112d 0x1f427dac4dd173d 0x23542d54fb783ba))) (q (q (w 0x21cc0ed882a9f73 0xe94730415982b2 0xf543814fbb94a6 0xc347334fbd96be) (w 0x18e4732828e9f7f 0x356c2878b2e9f83 0x19445f04d5b800e 0x8bc7804be1881a)) (q (w 0x1adc7ce4f018bb6 0x3f0e02784b29f3b 0x19f27e2c46b0ad1 0x15ba7e3c5dd0bbe) (w 0x22aa7e4c46b02ea 0x142453648ab9e92 0x3d267e28b6094db 0x18b2605c1071815))))) (q (q (q (q (w 0x2ed40bd4fc584f2 0x30e27e5c4d9099a 0x12345ba4c398c82 0x335c1474fcd94b6) (w 0x3de603c8f789f9f 0x1c2a7e8c1d9103d 0x2d820a2c145028e 0x20827e9c4130a06)) (q (w 0x21027eac1d503be 0x88c3334fd19fa2 0x84c1108bd08ccf 0x199e10c866697a3) (w 0x2aaa7ebc3b51615 0xdee118822b06f6 0x24b44978fd71269 0x9743924fd990e2))) (q (q (w 0x3f6e6ff860d0bee 0xfaa7eec2eb1051 0xe943864fdf8e36 0x3f8e07081029fc3) (w 0x3f427f2c64b178d 0xd8c4814fd19faa 0x21bc3bd891486c7 0x260a3bdc91b1226)) (q (w 0x3f564dc89710dee 0xe1a23bc48d08ed 0x3d9c4bd4ae395c6 0x1ec412a874c9ecf) (w 0x327c19782970bb2 0xfb4379851509f6 0x25ec73789688e9b 0x33bc3c082790e7a)))) (q (q (q (w 0x190450b47b187de 0x24ec4a189391296 0x2cda50bc94510e6 0x1e0439f8a6f153a) (w 0x70c4104b378e7a 0x54c2ae4821839a 0x199430b8f3e9fcf 0x33cc2cf84e51b8a)) (q (w 0x1b4c4a044e59252 0x13cc79e46179206 0x244c36689b69e7b 0x3fa613c87769e7f) (w 0x215c6fd88ef1135 0x25e2477c90b1316 0x226a7f5c9090da6 0x37de78f88571bee))) (q (q (w 0x26ae48986d31355 0x250a78fcfa112c1 0x24ea7d0c98b03a2 0x295c5854fed83a2) (w 0x37ec44d83a51796 0x24f44c689731316 0x3fb67f688989fdf 0x24ca7d0cfa11141)) (q (w 0x1b4c366892b180a 0x29bc7204ff19252 0x326c3c08783149a 0x33cc1b68ea715c6) (w 0x14f41d2896f10a6 0x257c49c853f0a82 0x25844b4897112ca 0x293437b436d8ae6)))))))))) (q (q (q (q (q (q (w 0x96417b882a95c7 0x21cc4498d31115a 0x34c65e482d3193e 0x34c44438caf1295) (w 0x1ef43c587470e3e 0x221e1698bc90dee 0x22b412c82f71061 0x37e41d28b370f62)) (q (w 0xb4c44c89831276 0x96417b88369a63 0xe9459b87b1115a 0x221c45089b91286) (w 0x33cc1698d311792 0x170429e8fc71caa 0x75443a47b18ae6 0x150429e8cf310a6))) (q (q (w 0x221e4b089651272 0x29344088b0b1e21 0x116c5e48e1c966f 0x22640e188769a63) (w 0x224a7f9ca9d1a62 0x3fd6439884f037e 0x21fa7f9c2791fe5 0x3fd47f988a10386)) (q (w 0x33cc3ab82f704b2 0x150429e8fc71caa 0x9623abc5730b82 0x395470e82f704f2) (w 0x40424983a502a6 0x262c49e8dfb1136 0x1d5c2d5899312e6 0x1d5e44385230ae6)))) (q (q (q (w 0x38727f9c1c91081 0x116c7fbc1490756 0x3fee36989029ff3 0x3ff678981e30c2d) (w 0x217a6accd591275 0x219a7ffc94303c6 0xda44e290018a8e 0xe0431587ed06d6)) (q (w 0x293455c83f11faa 0x1f041d0839f0f16 0x26e42dd8b3d0f9a 0x130411f436b91be) (w 0x2e1a11fcbb3128a 0x234c4cd85150c86 0x2c2c3be86f504aa 0xe061d2832f1936))) (q (q (w 0x251458586411115 0x116c2ad823f0702 0x29343e6878b0dee 0x1f0c53787c11572) (w 0xe947b3423f8b76 0x30bc40c43819276 0x25f41c084c10a2b 0x250c73188928703)) (q (w 0x1e2c5268c9f1276 0x190e2dd87cd0f82 0x8fc5e58d4b1125 0x16ec3e08a4d08b6) (w 0xe1c06a874c8fdb 0x54c4ec8fe7074a 0x1fb445088cf1286 0x1d1c38f8a4d14de))))) (q (q (q (q (w 0x1f343e087c30f16 0x1454585474d8b76 0xe940e888a30982 0x2f2c52785b88a2b) (w 0x14544a288930982 0xe043a68fa108b6 0x222c37b45158b6e 0x1d3655c8a4d08b6)) (q (w 0x16ca3f6ca870b75 0x31dc2e5849911aa 0x222e13c8ff89033 0x2467c2791a61) (w 0xafc2f5824f06aa 0x20c50a81af0956 0x21ec4348bc50c5a 0x1d1c38f87a715f2))) (q (q (w 0x3fdc1d383a90ed2 0x9e446787bd0f72 0x3cfc5e4845b0dee 0x4344e940018d12) (w 0x176c523424f9c26 0x17ae5338bf886ab 0x21ee206840f0b55 0x399c3168bef0ab5)) (q (w 0x29344f7845b04f2 0x2ecc4c548cf9572 0xe9464f8781119e 0x1e47a685bc93a7) (w 0x77c4194a478986 0x20fa533cfb110ae 0x2e1e4b888091cd2 0x2fbe4b08e3312dd)))) (q (q (q (w 0x38cc39f88ad1079 0xe945f78a7b1f76 0x29d453c8ef102a6 0x3b0c5e54bef8202) (w 0x1e0c4238a4d1f76 0x40430b8c9f0f02 0x126434182d31fd6 0x30142e688d50b56)) (q (w 0x15cc7e3866517de 0x1edc37b48479e7a 0x34c617b83e497df 0x31dc2e584991f71) (w 0x1e0c4f785ea9a97 0x28bc64d45eb8f02 0x1b4c4854a2f870a 0x29244564e699312))) (q (q (w 0x124c40a4ec38986 0x54c1998fe6902b 0x3d362e3879c9e7b 0x1c627b3c3db04b1) (w 0x1f5c15f820f046e 0x1c7c57c83a70752 0x8442e982330ed2 0x33a43de87b91c3a)) (q (w 0x116c37b808304f2 0x54c1ed8f3f04b2 0x1a242b985e314d6 0x124c24c861e8423) (w 0x23542d584150ba7 0x84643d82110b9a 0x26c2674c6d31c09 0x399440a4fa19a96)))))) (q (w 0x352c7344fb1891a 0x259c36989069f73 0x400e18288149fef 0x40164d986d31235) (w 0x10079a96 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,337600488032418006034931188452459006091311),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053941280395296874),(10,12953460790),(11,411078048925814595148352666896638757109794),(14,515043509127709532471063355532),(23,1040418382992457758),(32,827043686533867342118183862342),(36,139103523446972),(53,29319845686888028321480733),(61,122406174417886809864421391),(69,1040445877024596103),(77,716156463526002742),(79,927837191354318991),(80,4464548965583463874585),(107,52174511276858908223245567086349860904),(108,1683603422718953213516427619811334),(110,8117414157133615882380),(118,116010960453811),(128,1008911880251637793),(130,121508719665298),(138,932325396946477086),(162,117570471193471488559898630),(165,117570471193471488694116358),(167,13577366650333239771184),(172,864776900026572833),(187,7490215850328657715346),(188,981886983952629915),(189,1026944424327389391),(190,981886983818403975),(263,33069976172687890742095584226902422332824149508110),(264,188591443240229659821189569042059944809453169836253215),(265,91819019944070),(266,94018043199622),(267,98416089710726),(268,124804368777350),(269,111234457600773039487164461),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(281,194621209362531),(284,2089335797133173826439968242941962),(287,2676350781453091663298646080813295471614713888),(288,10847144912192706764806),(292,95668787273862),(293,126455112851590),(295,19647258425742143007178777),(297,1621361843598065703),(300,1425454),(319,10994520702001000833034),(320,10994736874783114616842),(321,8117409665079062012051),(323,8892398125847945208020),(324,1062978718233223343),(327,837765199746654346),(328,1053937981860438154),(329,1053944578930204810),(330,1053944579064422538),(340,129206643695786),(344,76171182140358783877128334),(353,71335294263840300300902575),(355,11879637135),(391,11585118260682304167978),(392,2028404386284037923462673126735878),(393,11585073225236054728730),(394,11289920813158069854226),(395,11289920815357093109778),(396,1121529913046163637),(399,102266662445202),(400,133053390684339),(401,133053390676114),(404,47688366808428672603897123629693132814),(405,36272091640008663909163026),(407,114859759342597481028821024),(409,1562782060006162458),(418,626468994619191869697254850716),(419,1026919683100868776),(426,1058471821144867020),(433,1116998270905221177),(437,188590164147490022488977541198332024912247331899179040),(438,41875428498307495909579507129649684512),(445,136904567160984),(448,39881586497194620857883635696433487931),(456,41210997079242090569428466103955603627),(457,9335115471767922434203),(460,34155991763780352463994912),(472,67132504457827065467285634022837059613),(475,2515266397298923014271456770277404),(508,1585329197751590944),(510,139104932995265),(516,125359158288584),(517,15099936792),(528,1468229558448218118),(531,936862535436583047),(545,15200585535083281694728),(546,71032804635591001771688075),(548,127008761258150),(549,1139543211507310793),(552,435805674616520401644369838214),(555,128103306305670),(559,20771479611373918284407259527203119136),(560,62871706699349633019265160),(571,1053963823470985419),(573,8634062630277010899082),(580,6442893336),(607,123314197101318217859735558),(617,684627416971264024),(619,123151745294393),(621,1013430876330533009),(626,623994626214553097877681578042),(627,1026944424327389329),(628,1085494517279621265),(632,1080987069898670224),(633,1008923428546789520),(634,72543814313632103021019278),(637,1522279351851835410),(648,1026944424864243872),(650,326709956585018344042453872197042524774459),(655,8412701700842472407194),(656,133605831123122),(660,9335115476167445512380),(661,465519862336850895076083253388),(676,136904500322508),(677,1026944424863801489),(678,136904500150425),(679,9335174030106943537182),(681,16617053865335653605904364094353457167),(689,1139547611231772898),(691,4169432588349140631569),(707,56825306493165181198278795),(709,1026944424931451080),(712,9298276039463033012434),(713,1139536064883155144),(714,1026942225773822109),(727,1135030266232520860),(728,1585329197751205905),(740,16242262243),(742,15705358563),(743,16242229475),(744,136355885326525),(745,74962293182703810289180872),(757,794830952076856124832513220634),(768,125359426871515),(771,34458075586179676921987090),(772,927828388281180175),(773,13282196222757367775272),(777,9335151509361906786461),(779,15436611648),(781,1117024664621465800),(782,1080992019110232232),(783,74962293209726508034818248),(784,1117024664621220008),(797,1121530463943221474),(801,318540520795497411495301108545329805262880),(803,13429788191944845393964),(804,13429788193594314162220),(810,1058458625931436205),(815,1094495116645810315),(816,9150512881256066572303),(817,9335151511563211866284),(818,76171219020335037466517712),(819,9298240006262598221958),(828,8043492043707663343646),(831,76171514199765411257778348),(852,37783396502000237560561704),(854,1040455772629491847),(855,1080969473349263407),(861,1982694),(863,563003284097728541),(864,138555110105330),(865,626472622208501129055070486728),(866,138554908754100),(867,1135043461982617780),(874,1751966233396035638),(878,36574175444396339576037408),(881,1053944571010342955),(891,12765628834750780792858),(896,626471413319574983329378107560),(899,1139544860908814445),(900,1117024664621293736),(901,14351864145614343323654),(902,37783101309053563100954672),(903,14499438098204019736582),(904,129203219914782),(905,14315123789751604543522),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(909,3023169),(910,3514655),(911,3547451),(912,309519165923766794971811274812),(913,3219725),(914,9298280541963685331113),(915,1139539913039519931),(916,3547409),(918,2351385),(919,3449113),(920,3514649),(921,3547417),(922,68612701957576669935296554),(924,12987588745133709246496),(925,3547421),(926,3383583),(930,837768498281513018),(931,3547423),(932,14499591230488700059682),(933,14647165183078376472610),(934,1022571117394871315027036971067),(935,1801505829297111094),(936,1765477032278147126),(937,16309330098),(938,3186983),(939,343044673596310074407665941097730189778977),(940,3350823),(941,2150183021712667094620374800023562),(943,3350827),(944,11843057419692470886414),(946,3481903),(948,3547439),(949,3186995),(951,91282533492991351870316558),(952,3383607),(954,5903674262249538740366),(955,37781330205429361757511722),(957,5111761502066994175337067939487770),(958,14020088509750865256508),(959,58034269170230913495998497),(965,3547457),(966,3187043),(967,2028448957264014187361744988487686),(968,3187015),(969,14942313105852063088706),(970,15052993570294320398402),(971,3219811),(973,3318087),(974,9298276039463033086162),(975,3252579),(976,3187019),(977,1661872248267030542),(979,3481935),(980,2744623),(983,9298276039463032750258),(984,2810221966101053266617281525987417577994280992),(986,12802603372845937917984),(987,2842911),(989,1418702609883824188),(991,1035908187906162790),(996,3023201),(997,1089996466230231208),(999,1080944184179867760),(1000,702641815480746012),(1001,1116972981198831736),(1002,222109000056931),(1006,14094033031),(1007,2974017),(1008,2973999),(1009,2974043),(1014,184174707965984),(1015,436892596644823057),(1017,936862532081139847),(1018,1139543212648267957),(1019,950357939344203914),(1022,792357796103220073476047437872),(1023,15100919854),(1024,9298212923638247186507),(1025,1562793056464879630),(1026,11585118278274758623261),(1027,3449209),(1028,9298086833846011830353),(1030,995409880751382670),(1031,11806208973589243494429),(1033,226505905635408),(1034,132505983885488),(1036,623995230714383414939600142492),(1038,1121528814205984976),(1040,702640711069343775),(1042,1085492868750647441),(1059,23021360656574428606888106882423547635589266251835),(1077,626472622171585122908642083016),(1078,1094495670428213395),(1085,1135030266232520905),(1091,8154388727662419492897),(1093,309517351981630540618521763869),(1094,2842927),(1102,8302021236950171861131),(1109,1117024664487215302),(1110,10551893412126692425745),(1112,80273610948662),(1114,837749804301860922),(1116,864771402066083904),(1119,927821796849270862),(1121,981864992377716826),(1123,1008886590141939808),(1124,7822338331537795268742),(1126,34156139261156903793066016),(1127,8377236837509392865375709563412527),(1128,1562766664964194318),(1130,133605831188693),(1132,24181431311140196295327758),(1134,23879015370781403396653070),(1136,1135006073687965820),(1138,11806208971389683367961),(1139,1094498968359354514),(1143,318541518243955752096587785619990089523232),(1144,1139544861982884049),(1145,9335174022963675136160),(1146,1139544311153000629),(1147,133055538421906),(1148,139103523578077),(1151,127007485812883),(1237,15705358442),(1239,1008905284121591904),(1240,2031846),(1251,37782916774043986778587184),(1252,12322934001327489499206),(1253,827018908498896205596313862214),(1254,125358554357964),(1255,11142049619144025038865),(1256,2629919),(1257,2709859083137828121084965594653456608149233696),(1258,24181431293125797785845777),(1259,1292568831210160160),(1260,10551947470165694996502),(1261,1058459725644046478),(1262,8892393620597372297385),(1263,1292568830941724704),(1264,8264979067335235330075),(1265,1094503917638443206),(1266,15302492313),(1267,3383599),(1268,1585320400517603359),(1269,2892063),(1270,1589788262728384526),(1271,3383611),(1272,8855148803293056737310),(1273,72846340947973834312122568),(1274,19647258394225192691040270),(1275,9335174030110165172429),(1276,74962256293719262832951494),(1277,133605428519114),(1278,125358554357963),(1279,1026937277166174350),(1280,9335079442422691348680),(1281,1026937277300465809),(1282,133605830647955),(1283,309519165923712734181814820878),(1284,11806425149669892284448),(1285,8855419025868775497821),(1286,14206428078128464511811598),(1287,1585329197751148561),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1290,11142315338119512449038),(1291,5111761502069282085085689812615227),(1292,1094477525801844870),(1293,282280554095039643588122443794),(1294,11806479192865622130736),(1295,9298276039463032791218),(1296,109962371203209),(1297,8892357580805170086086),(1298,596757225119548087985425981574),(1299,14508844018487257410519054),(1300,10551974489564368805902),(1301,102266997989522),(1302,139104596893867),(1303,309504657079788838461712367642),(1304,1139543212648366288),(1305,1040456872140914830),(1306,981899631557959818),(1307,1139547611231568050),(1308,19647258394216945615552526),(1309,37782916796570231252451357),(1310,12952387614),(1311,6973580914923319853086),(1312,3514721),(1313,2892097),(1314,1445708812874547232),(1315,29319845682389375690997777),(1316,1292586425543950368),(1317,3121473),(1318,3383643),(1319,2892123),(1320,2842939),(1321,3416379),(1322,2580767),(1323,3121499),(1324,1134987379708313724),(1325,127007553347786),(1326,1139536065151606984),(1327,1139531116141191322),(1328,1589806406616612896),(1329,19647110820272602746191886),(1330,1139536612692541596),(1331,1008889889078911009),(1332,16980418780),(1333,16644685902),(1334,120960977428627),(1335,3416445),(1336,14315123807345938333762),(1337,16980418748),(1338,16644292638),(1339,1589797059895312398),(1340,16644571200),(1341,16644833376),(1342,1139547611231699122),(1343,127558852821203),(1344,1094504467595583658),(1345,19647258394225192422604814),(1346,3383631),(1347,2892111),(1348,3416411),(1349,114363102470286),(1350,9298028305192797995054),(1351,2744607),(1352,1080959577744744497),(1353,1139543210634641553),(1354,1085494517078286505),(1355,62871780463815627174445190),(1356,34155733428288629485338655),(1357,990912328639307915),(1358,1134992872366907451),(1359,19647110820264355939139598),(1360,9335169527061703000269),(1361,66196252509633430609363084),(1362,16309330130),(1363,14508844000472858901004302),(1364,132505111175335),(1365,16711983288),(1366,16174882992),(1367,8855446075509857976462),(1368,3481969),(1369,1135030266030686301),(1370,129206173802669),(1371,16175112368),(1372,3383659),(1373,1040445877024571527),(1374,6369300612288459074867893543829551),(1375,11806208971939372072977),(1376,34156139382775536758947882),(1377,267427390867211971266286649376),(1378,136352328261805),(1379,3121515),(1380,115460399235239),(1381,97318457368710),(1382,9298244509318241452204),(1383,19647258443769736931311642),(1384,123709823721632),(1385,2028404384168011861222355525255174),(1386,2170465435547780508135207559380998),(1387,990912328639144093),(1388,11142315338119445266446),(1389,15385147569556775731260),(1390,8265127720761850642528),(1391,9298280542513239957673),(1392,1116976274834137143),(1393,15237492540627860709402),(1394,1445688469694529562),(1395,9150639005139001606187),(1396,837705268711596057),(1397,990912328639144095),(1398,1085492868750647503),(1399,129207784136843),(1400,1711498158918238268),(1401,8264857500385557954656),(1402,129207784038539),(1403,1139543212648317098),(1404,3481963),(1405,139104060407989),(1406,109411771653779054783848495),(1407,3416427),(1408,139102985756733),(1409,1085497268072218825),(1410,1139544860908855483),(1411,851278747542053002),(1412,8855301948225745174700),(1413,14020088508102268911676),(1414,125358487208136),(1415,133605361270938),(1416,13577366650333239574576),(1417,127007486197902),(1418,114363102093451),(1419,139104060407869),(1420,1058469622188753101),(1421,7084252354570109820987),(1422,14094229639),(1423,702645114417979425),(1424,15302631633),(1425,132505044336841),(1426,1035943376841785487),(1427,120410617782426),(1428,309519165923789313519502458912),(1429,134705476894920),(1430,15302664396),(1431,115462613680263),(1432,1013430876397363357),(1433,8523422703179470684310),(1434,104576031414278396255133725),(1435,104883465517562278070419516),(1436,1026942225236975816),(1437,16980476117),(1438,3579082717203525926944),(1439,13577348635934797078569),(1440,1139539913039519898),(1441,4169450602747650113553),(1442,1058466322915647686),(1443,1013430326775750810),(1444,14094508182),(1445,648548036309671951),(1446,13356005721448725102634),(1447,8154384215269987958920),(1448,7084252339176946802713),(1449,157786428899360),(1450,436899193714614294),(1451,27808651491856696322809878),(1452,309504657042854804172140847118),(1453,1013430876196315281),(1454,1099011915513651410),(1455,139104597278893),(1456,8634067138824709456076),(1457,11806479192865420607517),(1458,1085497268072095913),(1459,4169401060405050687502),(1460,13356005721448725102666),(1461,1121528813870252208),(1462,125359426732185),(1463,32342381650910976496230442),(1464,157786428801056),(1465,3579028655864109285390),(1466,8634116677870720508108),(1467,10551803340134145040406),(1468,9150566911255912357917),(1469,127007687565462),(1470,12765709902292852490266),(1471,190771777732640),(1472,3579082731498653351962),(1473,1139539913509396685),(1474,936862535235395729),(1475,827020116169976890161529176111),(1476,3579028681705518579744),(1477,3579028655864109285398),(1478,13577312604388730871887),(1479,1932106369058734097),(1480,228704928890912),(1481,12765561280206010277917),(1482,614091710584585833374241325254),(1483,55616491349509745386070151),(1484,111225787599529900205940815),(1485,1058460275534569670),(1486,109412398870107956040917039),(1487,1058460275534078091),(1488,1139547611231715547),(1489,15828256725347812728861),(1490,8634058125577939419334),(1491,563003284097794077),(1492,114363102478471),(1493,115462614106247),(1494,9298244509318241714380),(1495,37783101309060161311834191),(1496,128657491878089),(1497,37782510941170765541015584),(1498,76473524289237686672859340),(1499,136905506963669),(1500,193528878342176),(1501,111225344855148633803726895),(1502,1562802403186180128),(1503,1139547611231781084),(1504,1094495670428459155),(1505,129758143275051),(1506,94904624852840169098043423),(1507,8707921672962785788108),(1508,711654509138894875),(1509,12765561280205473407007),(1510,1058466873409683661),(1511,1094495119531794579),(1512,74962256293718157952106630),(1513,29319845686895725909377038),(1514,240188175867049786649616834577),(1515,7121294485151041167390),(1516,1058466323049701515),(1517,123617277192009961460531234),(1518,1139544312227045589),(1519,53199119357155448965939336),(1520,9335151508814030446797),(1521,4612172457219889520669),(1522,309517351944682983435171766286),(1523,1292595222710714416),(1524,1630433372470599754),(1525,9298244509318241714379),(1526,5050916748228279694518374927663136),(1527,10588913034053053702170),(1528,123708816728209),(1529,1121528813870244045),(1530,8707921672960638042284),(1531,3579082717203525926941),(1532,1032515441575152628765896966170),(1533,134156726722611),(1534,127006881423399),(1535,24181431311140196295327761),(1536,34155069322960886986653713),(1537,1715904447336759322),(1538,623997044324487282064988283088),(1539,1139540462862344379),(1540,5132046386646391757549858316468368),(1541,127007686975511),(1542,1950094376806318112),(1543,16644694215),(1544,132505111232621),(1545,1292568831210225696),(1546,1139544860908806301),(1547,1121529911972421813),(1548,1139547611231772903),(1549,1022604971449958754996294475818),(1550,2974049),(1551,34155991687204313848217632),(1552,15237573604870793191453),(1553,1121528814205984944),(1554,544757697290793403921059741836),(1555,73450951463264431780536494),(1556,1062978719844114637),(1557,100957333674368742474727496),(1558,1139539913106604205),(1559,235851754471504),(1560,1139536064882999453),(1561,9150494881151275843638),(1562,2744641),(1563,11806353092076122865689),(1564,15385147571206445949020),(1565,132506655146185),(1566,313094007906277538628079981055406839685146),(1567,1121529913650503881),(1568,1094507216374653129),(1569,1085495067505336465),(1570,623996742166823858302160109778),(1571,10551785325185745502233),(1572,720663361889706126),(1573,1094504467595583690),(1574,139104530219221),(1575,16309305557),(1576,127558852616358),(1577,1085496717980950733),(1578,1040445326933483655),(1579,8892199941622528737425),(1580,297137347494716228791800496162),(1581,1121523863249158325),(1582,209463475404832),(1583,4612208489316651335712),(1584,176478126571552),(1585,3579082717203525992480),(1586,133606435250377),(1587,113808983597131),(1588,851282595832750218),(1589,1094503916765421707),(1590,8265069165717538734161),(1591,1116991675178483832),(1592,3579082717203458818077),(1593,1135043461982617789),(1594,10604142622),(1595,73450951463264434129682638),(1596,14094483479),(1597,14093443095),(1598,29319845686869884500394006),(1599,716158662817660982),(1600,1085492869623152800),(1601,12765628834200420999194),(1602,13355924648408021327914),(1603,1139543212648333516),(1604,1414224295265525810),(1605,136904768422005),(1606,1044962122310992040),(1607,1139544862318362829),(1608,5050916748228279694518374927654944),(1609,103916332540050),(1610,1085496717980852429),(1611,9187564032779745624237),(1612,16711975116),(1613,11806479192865622130720),(1614,9298244509318241714317),(1615,11806479192865622065184),(1616,1139547609687875765),(1617,127006881423459),(1618,1139540462862180509),(1619,1139539913106366621),(1620,7084346957107501006992),(1621,176478126473248),(1622,136349642924089),(1623,11806208973588706623517),(1624,309514329630138468605683433504),(1625,129207784546474),(1626,1135039612953878729),(1627,73450582456301171074187318),(1628,130306826453197),(1629,100953939941839588544659470),(1630,626472924476876542457211945160),(1631,711652314142883979),(1632,76473745663680668939780273),(1633,9298276025712023183453),(1634,127558852821199),(1635,129207314849999),(1636,9187347845151808798750),(1637,711653963477475462),(1638,1139544861915488429),(1639,8302030241391251529782),(1640,579421832554398342737652990090),(1641,1026934524561440903),(1642,8412701696994047139994),(1643,114363102224523),(1644,95668787273871),(1645,309519165923712737481087778833),(1646,37783211917454912755327005),(1647,8265136760399987286172),(1648,123616834470152191827386402),(1649,76473745663674069051441309),(1650,4169432588351288246304),(1651,4169450606599229530144),(1652,1035926881885814839),(1653,11806479192865420779552),(1654,117269494144196338226946082),(1655,37781330205425513064038426),(1656,122407096840658888262115334),(1657,1026944424931295389),(1658,3579078213603831447581),(1659,11806208973589042167833),(1660,122105197422654854925770786),(1661,98967590600758),(1662,1044962120431968431),(1663,3579078222949680152605),(1664,11744493598),(1665,309514329630138468605683425297),(1666,10670751790),(1667,125359426871453),(1668,127007687565335),(1669,133606435250389),(1670,932356186829086859),(1671,139102986346675),(1672,120960977551507),(1673,11744575542),(1674,1044962122311000233),(1675,936862535235526815),(1676,70730204160228680669446282),(1677,3579082731498653696032),(1678,4169401053257889218574),(1679,124806650757288),(1680,62871485144761566481203340),(1681,869298643206905910),(1682,70427603630808318149271692),(1683,139102986313901),(1684,128108541042822),(1685,932325396946477110),(1686,927828394320977935),(1687,5866708692315268587574),(1688,8892195436922919960721),(1689,1026919682631073959),(1690,869296444452053046),(1691,10551947455322220896270),(1692,226505905635360),(1693,136904230830104),(1694,114363102011527),(1695,9335079442422691332250),(1696,1360178899908419598),(1697,1085481323207401670),(1698,8265082710607321956496),(1699,19647258443765338347929626),(1700,98416425255046),(1701,623995230714383416589069009102),(1702,133605831172274),(1703,133605831172277),(1704,16616688737389691836617105506075492358),(1705,1094498968963334290),(1706,981872140075745370),(1707,1040455772025503878),(1708,8043645190835213647905),(1709,1089990970483851399),(1710,1026941125657837718),(1711,1040455772226830470),(1712,123155973406784),(1713,127007083511974),(1714,87421308977176),(1715,127008761307302),(1716,1058472916629209118),(1717,1040455772629483654),(1718,76473561110659443088392348),(1719,8855274904080005603375),(1720,264946977058585753522872246294),(1721,15369625702),(1722,96718234826095207838384153),(1723,125358487232654),(1724,127558852665510),(1725,127008760782983),(1726,1139531115805270173),(1727,1121528813870399654),(1728,76473081513331774044364999),(1729,13577312602188029632529),(1730,62871706577752443885592712),(1731,9150566931049000927325),(1732,134156727894235),(1733,1585335794820972573),(1734,160949132097932079029763121166),(1735,8855491110951476633678),(1736,15436333086),(1737,12322934001327489499150),(1738,7600923336362504347663),(1739,1139547611231748280),(1740,1026944424797135051),(1741,8707655880860848537617),(1742,810742502202261534),(1743,864790096045736000),(1744,1094503917571063974),(1745,1094503917638443174),(1746,1080977169931051089),(1747,8633787863964255625246),(1748,8265123232005697019962),(1749,1860030631871332366),(1750,1139543212648366256),(1751,106390084321065885076029457),(1752,12322906976431257542726),(1753,12322906976431257542670),(1754,8301958174457740894356),(1755,8966153560996902494342),(1756,1139547611231781052),(1757,990912328102027403),(1758,1058466873409249419),(1759,61057653761021002545733686),(1760,12987016787981905813536),(1761,1139544860908757149),(1762,9298244509318174744777),(1763,1139547610761617589),(1764,136355549880488),(1765,16108036281),(1766,16241639454),(1767,1121528812594897041),(1768,13355929156955920621615),(1769,9298140884736309698590),(1770,1121523315976298665),(1771,614090803705735664516096958635),(1772,1012654900665982928595003260938),(1773,707149263868633142),(1774,990912328102273181),(1775,1139539913106628796),(1776,106692315775975040330727453),(1777,1080977166776803382),(1778,129758144315435),(1779,1026942225169875094),(1780,869293696008462390),(1781,1053969871388590215),(1782,8855148803289835233310),(1783,9187577554575019221164),(1784,810742502202212376),(1785,1026919682631098536),(1786,927840490828922958),(1787,1008893188151312417),(1788,981870484633411611),(1789,8265123242997524987979),(1790,86446239585456102966550542),(1791,9187564043226314031272),(1792,12953460851),(1793,225322920576877649162462814222),(1794,1035926881885814886),(1795,24181431311148993462222862),(1796,225322920576877649162462814225),(1797,1094500068474699926),(1798,133606300934298),(1799,279803768724178316658479456278),(1800,11806425149670160719904),(1801,11806208974138932191257),(1802,8265069139324829949967),(1803,23878056036510077672480790),(1804,2398328957001978265617),(1805,102266662445195),(1806,27808651491857247890653210),(1807,6936696433977169379421),(1808,10551749296938616569873),(1809,86441553675605619815735313),(1810,264946673646399610962649014289),(1811,15975317252734481530905),(1812,122408351372412926619615298),(1813,123315045737123898500644930),(1814,252561531298705554139634548742),(1815,8560329705971848167591),(1816,1058466322915647623),(1817,37783396411922745173442592),(1818,1121530463808970936),(1819,72846304049984285953097870),(1820,1085497267669303441),(1821,1139539912234213546),(1822,1085496716705767594),(1823,1026944420635943057),(1824,7708172341677700124820318760296474),(1825,117570471175457090184601610),(1826,1441249191900184608),(1827,309514329630138465305336471574),(1828,264946977058585738679398146062),(1829,12765583798204147130397),(1830,9335079445721897205920),(1831,8523188491806907154567),(1832,1139547611231649980),(1833,86742825904327642453377050),(1834,132505983910064),(1835,1139544311153205436),(1836,12322861933837510909966),(1837,1139543212648169648),(1838,1085491220019667089),(1839,1085495068646301872),(1840,8458542304514273450104985848602655),(1841,104576031414278396255363103),(1842,129206173704365),(1843,11585037196439035723823),(1844,15436873824),(1845,1085497268072161425),(1846,68916483177718935928864908),(1847,86441553765684210439553055),(1848,66497856833787026402869393),(1849,37782510941167466200686609),(1850,127558851551271),(1851,1121528813870096557),(1852,1121524407836917814),(1853,1121523314097201318),(1854,1002758937318736161087940681743),(1855,106393515834313753963528209),(1856,1121528812259319953),(1857,10551893420373096783894),(1858,9335061411529963667552),(1859,8892357563211104788625),(1860,15369650290),(1861,8855446014478036377647),(1862,111230030706451772110012464),(1863,874058210368691508877979942944),(1864,23878683284360327426474001),(1865,7600923328665922953231),(1866,279807093454708262015361998880),(1867,34156139369260889183739936),(1868,104576695564622343550132250),(1869,76170370064718250629636177),(1870,9298239962829606625341),(1871,8855419025868774957083),(1872,279803768724178326555694850080),(1873,15975290212992829071374),(1874,5111523776171343925250159546908719),(1875,8043708243427744768027),(1876,1059696320886729280101571313679),(1877,16644276252),(1878,76167713706561583562072155),(1879,76472675437228434505547921),(1880,39880734527046500988218038830977089672),(1881,1103507265045233832),(1882,9298275991627162460221),(1883,8707655931444491026493),(1884,837719562094108699),(1885,66498483964537087903039633),(1886,76472675473257231524511897),(1887,23878388113937700028153887),(1888,14462490561363849658374),(1889,29319845682366284873023505),(1890,1080962878159519856),(1891,7600761173241754034209),(1892,9298212975316300472413),(1893,41875144472763757057525538908229812372),(1894,8670996659617572389034),(1895,5050916749743348250800121921994896),(1896,1121529913448792245),(1897,864778000343506977),(1898,8043645193034236928064),(1899,9335174030110903369933),(1900,32342344752912628957028366),(1901,12765628834200420605963),(1902,1049464069583937707),(1903,15435980854),(1904,1884275),(1905,7600896314764337471503),(1906,32342344752912630030786589),(1907,34156102417216046910119953),(1908,8892353066758370107560),(1909,76473745618639724662497469),(1910,1116991675178483767),(1911,106115288629401),(1912,16644784218),(1913,9335169500120178032760),(1914,9335151511563211907253),(1915,74962256293718159831400582),(1916,8855491099955487432747),(1917,16913465468),(1918,10551974491763392094230),(1919,15771877406),(1920,129207985717422),(1921,136351924568119),(1922,16644522042),(1923,15200680128819680215100),(1924,8855301930079440609313),(1925,864774697848676383),(1926,708167596529302772121315049503),(1927,711652310518341665),(1928,16644964464),(1929,15436283928),(1930,76471642491624498616574016),(1931,981883686357368922),(1932,711654513232846881),(1933,9150566947541339070491),(1934,9298239962829606887517),(1935,8265069192108837552161),(1936,8043708236831480209423),(1937,9298240005716868702286),(1938,7600761203479598972961),(1939,8855139800492855271457),(1940,940910601039015841510602686524),(1941,869295894763380881),(1942,8043649714780571410522),(1943,626472924476817994559859818664),(1944,76473450479738993033724076),(1945,1121528264248836264),(1946,37782510941167465126895638),(1947,9298140900131283918875),(1948,72846414748459278496555184),(1949,72846414748459278429331601),(1950,27808651527886044909617183),(1951,16644915306),(1952,1117015866649149592),(1953,8929151952371149709393),(1954,9298212957725321977899),(1955,1067474072664383642),(1956,8634067138824709456011),(1957,7121285486749087408273),(1958,9298276039462697451619),(1959,1058470170803527819),(1960,5801308950768048777592174132060182),(1961,9150593983438795243670),(1962,1040456872476926094),(1963,9298244509318174482601),(1964,71637488870292356540752070),(1965,7600743167640612773912),(1966,8043618171433854951451),(1967,111527207249060129654824974),(1968,4169432588349073522705),(1969,7121285486749087408281),(1970,15436914809),(1971,1581102),(1972,1067478468093370536),(1973,8633778846318163615771),(1974,8634085101539662078048),(1975,594281947880267333963476230187),(1976,279806791223253364956077490202),(1977,9297870667660967288857),(1978,67706967192906584519057504),(1979,10551803339584254976022),(1980,37783101309046414865981457),(1981,8264843959342521901081),(1982,9150233644879191466009),(1983,1414224295265525786),(1984,8377239354492949303023205873852442),(1985,1094503917369958619),(1986,11585118260681968443421),(1987,279806791223248854758038175773),(1988,104576031414278396255363101),(1989,18943669410329915909079727572120764447),(1990,1585329197751197713),(1991,864778000075071521),(1992,7084234350619175419937),(1993,7084387477404552478753),(1994,4612208489316584226848),(1995,100949475383920686996774982),(1996,13614206068893428342816),(1997,55616380669045303061651592),(1998,139104530112690),(1999,56825306493165181198278796),(2000,623996742166823854453399699662),(2001,1139531116342124698),(2002,8486367051903113371681),(2003,856725237389638869256136818714),(2004,66497856869826268782346380),(2005,74962367019223544285446278),(2006,614091105900292572028834799814),(2007,76473450479738993235148974),(2008,1085496717645291693),(2009,856725236946700783730016108570),(2010,1085496716705276043),(2011,47153494035810483368894497),(2012,623995230714351889742208548960),(2013,1032515439619671655611617468447),(2014,76473561092630749182853276),(2015,11585361481450796834863),(2016,71335294236807155986841738),(2017,936862535571259531),(2018,13355924648406880313391),(2019,16175112400),(2020,990912328303599755),(2021,76473524262212790373720271),(2022,8634116679520659046607),(2023,7674777882052298899627),(2024,702645114417717281),(2025,8966171583096624423118),(2026,856730678146176996341057290266),(2027,114852565058373786924490781),(2028,7707939643711617683618049972248634),(2029,76171514199766513923932334),(2030,6862837375893064073265),(2031,1661864000654606384),(2032,309519165923766788923356307504),(2033,954879131560116373),(2034,76473450479738995181469900),(2035,12765561280206010277919),(2036,37782879758955350617096239),(2037,15436824666),(2038,8043645194133748531233),(2039,326709956706777189055988631770224998973499),(2040,623994626214535076332345704503),(2041,5756068733877083168796),(2042,7084261378817700397089),(2043,15436726350),(2044,309517351981630540618521722909),(2045,12885745728),(2046,1035933477612822561),(2047,8633941001194523336737),(2048,138555176222744),(2049,1085489019990057105),(2050,16913318012),(2051,623995230714351889742208548988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x402649c83a51e51 0x29d479f8b371cc5 0x398e40c89b0966f 0x1eba805c7c31b81) (w 0xc7a806c2310bb6 0x3b0c41a500f8a16 0x3fe2808c1bd03f2 0xdfc4da88811df2)) (q (w 0x2c2c4678810a027 0x1d342608812a02b 0x250c49e874d8c82 0x204e1d28939128a) (w 0x189c5cc841b1945 0x2a1455c8ab11b62 0x19042608811102e 0x1bda40bc45b1616))) (q (q (w 0x398252bcb0b14ae 0x398639f8ca394a6 0x2f1279ac10d1e69 0x434707501786a6) (w 0x369c45150198396 0x406e04182589b4f 0x1b4c48a501d87b6 0x1b4c413501f935a)) (q (w 0x39a48088ec32043 0x40460fc81bd02a6 0x408e0e88bbd1795 0x17aa1b6c88706d9) (w 0xe947558a1d0292 0x395453c8cad05a6 0x19047b548878ae6 0x32b41f589c70bd6)))) (q (q (q (w 0x285c80983a505be 0x15cc1f18259110e 0xdb429f85410b82 0x1ec21f5c5b71032) (w 0x17062db836d0eae 0x170450b83a5166d 0xdb429f857307d6 0x14fc77885b71032)) (q (w 0x177453f8aa486db 0xdb61b68d070bb6 0x3fca1f5c53f1361 0xdb41f545c18386) (w 0x17ae7b289a486db 0xf6c12c83dd0001 0x15cc40c8a6b1de2 0x4032000c36d0a7e))) (q (q (w 0xdb61188aa5201e 0xdb468380011361 0x2462000c37f0a7e 0x1ddc50e877d0db6) (w 0x233c13c87811022 0x29ec53c8f3f074a 0x211a1b6c3e304b2 0x15cc1b6837f1a62)) (q (w 0x39541698a6b1a96 0x148c00085ab0926 0x1d5e1f1825886db 0x3cfc26082df1fc1) (w 0x9647888a7b14f2 0x14547f747b187c6 0x29ac1b687b10a2b 0x46a586890ae6))))) (q (q (q (q (w 0x78c62e436d9de2 0x258449c88532012 0x20667b6898c8f63 0x211e4c690151315) (w 0x8fc4678f071e11 0x78c65848878d12 0x217c260894305be 0x211e4238887136a)) (q (w 0xe044b948139026 0xe0440987568703 0x151c60287b10a2a 0x15cc6a5836d0dae) (w 0x16ac24984150d12 0x2e421b6c0010a46 0xe0644b8f1f1f76 0x26c23d8c28f0c71))) (q (q (w 0x1c7c7df481386da 0x1a9c3e682590d3a 0x78c62f85bb07c6 0x214c4b48887874a) (w 0x399a4e3c9611272 0x13dc186855b14a2 0x1bcc353869b0d3a 0xe9422d88cf1022)) (q (w 0x16ea528c93d1316 0x29fe46787c11ffa 0x1a1c41b81e91a49 0x78c4e982d305ba) (w 0x29441d28a7f10be 0xf8c12c86170b9a 0x1d5a4e9c5cd138e 0x211c3ab4a5194a2)))) (q (q (q (w 0x151c36b8573074a 0x250c7fe823e908f 0x1a244e98a51108e 0x126c24c84930b5e) (w 0x271c36b85230b56 0x204c2a3836d0b9a 0x25ea11fc5730002 0x215449d8973110e)) (q (w 0x151c0008573047e 0x8fe1b685cd1026 0x25844af83811271 0x215c0e488ee8703) (w 0x3952423c93d1136 0x211c7c7864305a6 0x14547f585730702 0x1a242b9823f0702))) (q (q (w 0x429185ab0926 0x8fe409854706da 0x37941c1834b01ad 0x326c37a8255053a) (w 0x17643c5871f14de 0x2cf462f87cd0f86 0x15cc7fe83a50b76 0x1a2473486170a8e)) (q (w 0x12341b68813047e 0x148c00085ab0932 0x96440c8afc847f 0x39a44c583db180a) (w 0x2f2c3dc8af914f6 0x116c2b983dd1136 0x10544b989611316 0xdb629185ab0926)))))) (q (q (q (q (q (w 0x8fc1ee821114e9 0x1d3459b42118002 0x29ac1088f111e7e 0x411f836d07ba) (w 0x2bf2108cef10ae6 0x1c8c3ec43818c82 0x6a408689068a2b 0x54c2dd87cd0e8e)) (q (w 0x15cc42988970396 0x284472c88228bb3 0x26ac3a38a8508b6 0x16ec69687cd0f82) (w 0x400c1ed8df704b2 0x124c20a8573180a 0x228c79a89148c87 0x4064450472390c2))) (q (q (w 0x2ae41c0885f1226 0x1c8c26085b90f82 0x176432183db04b2 0x148c2d5857307ba) (w 0x3c322ecc54706da 0xf6c4bc82590da6 0x40647b34643980a 0x1d1c321897d1212)) (q (w 0x22640e585bb0f9a 0x17644af885507ba 0x15cc1b682110a8e 0x16ac249841506fe) (w 0x84611f85230002 0xdb64af84c112f9 0x17660008fb90421 0x9cc3888d2d1c05)))) (q (q (q (w 0x18e4169801504b2 0x400c72a83db1bee 0x190e24684990926 0x209a388c1cb1145) (w 0x41c08685351a42 0x30f472384f70fba 0x13040e587ef1702 0x407c78981532022)) (q (w 0x126c24986431dfe 0x3fac2b985471fee 0x352c4d885d907ba 0x148c00085af0b56) (w 0x2da2000c23f0422 0x39bc44d421188b6 0x14fc77d423f92e6 0x2dfc5e545d98002))) (q (q (w 0x477d464383a2 0x1a6c37086868e47 0x30141b585cd05a6 0x156c27b89a90cd2) (w 0x260c4b889b908b6 0x78c2dd87c1149a 0xdae2b9854710ce 0xd7c095851709f5)) (q (w 0x1c5c48d81070f66 0x272420d80190a6a 0x13dc1b589bf16ce 0x116c0ab81550ab6) (w 0x237c34489b91faa 0x1ccc4c1897112ba 0x1f045268a850f9a 0x151c43381e30b76))))) (q (q (q (q (w 0x252c39190070ae6 0x148c2d584810932 0x17644d48b211326 0x72c5bf436b8002) (w 0x15cc1ee88a91796 0x25c44c189b908b6 0x1c8c803854710ce 0x42ec899306d6)) (q (w 0xdae1d18e908003 0x3bc47558f891e7d 0x32bc7554517949a 0x77475545d994f2) (w 0x3232391ca7b14f2 0x1d362ed822b0bba 0x38723eccfff1315 0x9e4409c1490746))) (q (q (w 0x211e4c588791bf6 0x226a443c6cd10c9 0x3b4c49e88790386 0x29d40e88a7891bf) (w 0x13a24e9ca7b138f 0x2fa45814a5185ee 0x2be47e38c311876 0x1bdc81187b9096e)) (q (w 0x15cc53c8f3f08b6 0x357c20c4a7f82a6 0x126462685ac966f 0x337a5bfcc770b96) (w 0x2dfc4d84b91881a 0x228a61ec00117d3 0x29ea62ec8970982 0x31b460f4caf8b4a)))) (q (q (q (w 0x24f266fc93d131a 0x1a726afca671f22 0x8c42ed8aa5201e 0x9e45b74de594ba) (w 0x37942f084189d23 0x1c022cec59d0b42 0x1c06118822b0bc2 0x3aac5358ee514e9)) (q (w 0xe126f2ca7b1e7e 0x33d443a4ed39792 0x1f343c585d89dcb 0xb4c46f8a7b0b76) (w 0x2c842b983e31caa 0x24f22ecc37f14ca 0x3b1c49c4847908e 0x16ec28b87c09d8f))) (q (q (w 0x211c28bc72314d6 0x23e42ec82590ae6 0x17661bf800114ca 0x174e5c88b7f0ba5) (w 0x16b42e985d91de1 0x148c1bf8a6511f2 0x465785d38002 0x29ac53f8a748bb3)) (q (w 0x17ea391c3e31362 0x111c61d82d30e6a 0x2c846188e5508a6 0x29ac13c845b0e9a) (w 0x1cd612c89b11e7e 0x174c00085d90e46 0x1c8e1aa8c868bb3 0x3bc2423cab91ba1))))))) (q (q (q (q (q (q (w 0x174c2d487230bb2 0x299447c45d38002 0xdfc0008a7b0bb3 0x26d416f8cf48e47) (w 0x1c8a532c94310fe 0x42ec85730a2e 0x42ec8be906fe 0x4657851786fe)) (q (w 0x8cc106862c8bb3 0x55c0aa87970e1e 0x1bdc20080190f32 0x293455c89c91856) (w 0x2d9c2dc87c1150a 0x3c442f1845b0982 0x5564d88f3f14d6 0x1a242b98555086e))) (q (q (w 0x14b445541578a46 0x27942ed8aa50bd6 0x16a42d285d302ae 0x55e2ec80010a2e) (w 0x15542e9cc651361 0x31dc2f545d98a46 0x55c2ec89e50bbe 0x428b85a90b4a)) (q (w 0x32b41f841579de2 0x29ec29e859c8a2f 0x37922cec37f0002 0x16dc1ed825907ba) (w 0x1cd22ecc59d02ae 0x55c00085d907b6 0x17ac34481548bd7 0xf3c5398c31086e)))) (q (q (q (w 0x40ab85730bb2 0x16dc61e41558b3a 0x30c22cec1550b3a 0x16741e787010ba6) (w 0x3bc40ab800102aa 0xf6c46f88ee82ab 0x387413c825907c6 0x262c43c8dfb0292)) (q (w 0x39520abc5470a7e 0x29f419b83d5054e 0x35b41bf881d0b9a 0x126424980010d62) (w 0x55429f85230b5a 0x233c75383868b3b 0x9e43e687c10e3e 0x3b1c2608f088bb3))) (q (q (w 0x29922f5c5bb0b72 0x2fec2ae47018bb2 0x1f3438f8bc91da6 0xf8c391c7c1149a) (w 0x16742f5870104b2 0x35b41ce81570a8e 0x55429f86b10a46 0x16ea2cec5730002)) (q (w 0x1c064b48f250bb2 0x21fc39ac1491f01 0x3c9a2ecc7c10bb2 0x1c042dd85b90982) (w 0x16741fe8f670bb2 0xe742a3857302ae 0x435885231ada 0x16b20abc1550a7e))))) (q (q (q (q (w 0x75c59e82d3102a 0xe744b9857310ee 0x435885231ada 0x5542a388550a7e) (w 0xd7c484459d9276 0x17663e6878b186e 0xe742b9893b0b76 0x435885231ada)) (q (w 0x151c42a887703ae 0x55429f815712e6 0x365c30a8fea8e03 0x3bd41e68f1706ee) (w 0x35b40ab870107fa 0x554358853f0a46 0x389c3de41578002 0xe741e7855b127e))) (q (q (w 0x29cc27b835908b6 0x2a94555899910b6 0x30c44c3897712ca 0x14fc000857302ae) (w 0x55e0aa85430a8e 0xe1c34f8ba30ef1 0x2ad44d78273066e 0x1ac451886190c72)) (q (w 0x110a1e6c149073a 0x1e5425e841d0c06 0xfbc1f68ce10252 0x3cc07a83cd131a) (w 0x3e043c08737030e 0x262449e814903aa 0x23144b0885710f2 0x1ac429f898512a2)))) (q (q (q (w 0x2e4a07ac39d0a8e 0x2cf443981490666 0x21402881bb037a 0x153c1608307051e) (w 0x1a7c27b852f1e7a 0xb4c68f8273066e 0x18643198639156a 0x1ac41bf8a311cb6)) (q (w 0x78c59e4129873a 0x2104439888105be 0x1c8c1f182590e6a 0x3d409485eb0f82) (w 0x3d61ce85470d62 0x2a247698bfb1fcd 0x6fc11f873f14a6 0x258412c83dd1136))) (q (q (w 0x1ac442b83db10f2 0x21f4369886e8253 0x16ea199c735047f 0xccc3e083dd1e32) (w 0x1ac429f80f50252 0x17aa07ac39d0a8e 0xe7449d859d0bb2 0x3d44b9854710aa)) (q (w 0x12042498499091a 0x1ac42918d6d0b5a 0x15cc000815716fe 0x61a094c1550a7e) (w 0x104079841f028a 0x1fa43f587a10e96 0x2e341cc829d0c8e 0x1cec5428ab10bfe)))))) (q (q (q (q (q (w 0x1f343e087c71b2e 0x13046e0824d06ee 0x33341e4897d1e2e 0x25e40eb812907fa) (w 0x257c4b9885510ee 0x3d44a789751182 0x124c24c848d073a 0x2dfc2d68d6d0902)) (q (w 0x14fc29186eb0ae6 0x5542a380010d62 0x30c2020c1570c46 0x55c02085a906aa) (w 0x600081550a86 0x50c3c08ae31e7d 0x29ac7558a7507de 0x26dc59a88a68083))) (q (q (w 0x1b34526896f110a 0x32b41f88ccf0f02 0x1b3475a40f38ae6 0xb4c53c8041199e) (w 0x210a07ac573102a 0x3fd42e08eab03aa 0x16cc78283e101ea 0x16bc00085230a82)) (q (w 0x16442e3821081eb 0x1c8440884f71572 0x247449783b51fb2 0x2484496893510e2) (w 0x10416f8f108253 0x3a7416f80f28083 0x15cc1f08a790082 0x4a41ef87ff0b66)))) (q (q (q (w 0x16bc07a85730002 0x210c0ea88688083 0x29e42e083e101e7 0x3fd42e080f2828b) (w 0x4a40a2804081e7 0x1062b9800101ea 0x3c42094c3b51df5 0x29ac77d8f3f14ae)) (q (w 0x5140a18eaa828b 0x1504020414594ea 0x2b1c7eb40418b5e 0x21c448e892f0422) (w 0x556490892d126a 0x29e40a281291d55 0x23542e3815507c2 0x42b980f50082))) (q (q (w 0x3c12020cef11cc6 0x4a61ec80f58002 0x50c62340418082 0x22144538919028b) (w 0x292c708415590ca 0x16bc29f804082af 0xcce22d8a468083 0x15542d584151809)) (q (w 0x2f521e6c87b0a46 0xf7c491441d8986 0x110e2dd8a7a883f 0x371420c83df1251) (w 0x36225ec59f0b46 0x156c37b803f00e6 0x1f045428a4d094e 0x1ce22d84c30b7a))))) (q (q (q (q (w 0x1b3449988151931 0x107441482f71202 0x24a42b983e31122 0x24b422d84bd124a) (w 0x7441f1889081b3 0x248448e892501b2 0x3660008041097a 0x225444480731045)) (q (w 0x3f1c60244bd9142 0x107c1ef80d88a9f 0x1d3420c40d98002 0x107e2cf85a31b8a) (w 0x3b0c0d58bef106d 0x250c199882a8b3b 0x2fbc0d543339272 0x16ce5908c048b5f))) (q (q (w 0x1706000892901ea 0x42c25d87910841 0x3a0c25384ab19da 0x1e2c3a38a850a2e) (w 0x212c2dd87cd0f82 0x108648688af0106 0x2a147418c7b0955 0x1f343e084f70e8e)) (q (w 0x3cfc22d85bb1a36 0x29d42b982590106 0x107c1f08a7b14d6 0x129e02080d90b82) (w 0x151c2d584930799 0x107c25383cd8a46 0x3bc2253c0d90082 0x129e25389770b66)))) (q (q (q (w 0x3c7a2d9c41f14f5 0x74453a45c187c2 0x16cc1f089c68bb3 0x36425380011e0a) (w 0xf847f644a78082 0x107c1e684a68b67 0x26c406cc04101b2 0x79420e8072894f)) (q (w 0x249440a82f71052 0x247422d84e50b56 0x22cc490892d123e 0x1040c080010ae6) (w 0xf7c06c85cd11aa 0x24ac369890080e7 0x124c7f8890089cb 0x4323c53f0b56))) (q (q (w 0x129c06c85cd11aa 0x209a39bc3e10e03 0x1d1c69684bd1452 0x3c4c34387cd1d0e) (w 0x1a6c2a386e10b76 0x291c68d84f70d4a 0x39a42e689ab08b6 0x42b982591fee)) (q (w 0x124c20a83190302 0x1c0429f85ab0932 0x173446a8041094e 0x1ce039873701b2) (w 0x3e946c881d11ff5 0x14fc03986879cd2 0x3fac39b80d9094e 0x366094807381b2)))))))) (q (q (q (q (q (q (q (w 0x191a1e6c41f0799 0xf342e688d507b2 0x10406c800107b6 0xf64491407380e6) (w 0x1bbc59f86a881b3 0x2ac457c88110422 0x156c1d987b9149a 0xf36320845b0e42)) (q (w 0x107e2608c2f0fc9 0x249420f8f4d0421 0x24cc1e684f71a0e 0x24b449a891d125e) (w 0x178c2b989291242 0x26741e689a4883f 0x341a1e6c999127e 0xf3468344a78bb6))) (q (q (w 0x178c2b98a6b1df6 0x167c253859109ee 0x58e0b18218879b 0x3472253c3df083d) (w 0x20c79f8f1108b6 0x29ec53c85d914ea 0x129c12c83e114d6 0x104039841f079a)) (q (w 0x13044da43cd8002 0x37041f48b10883f 0x1f9455c8a410fe2 0x2b8c3f843e98982) (w 0x338413f8b110086 0x18ac11987d70ebe 0xecc1d783e916d2 0x116c40b86410982)))) (q (q (q (w 0x24d448e892f124a 0x22cc490892d124e 0x2c2a13fc2b50bc6 0x262c4c68211158e) (w 0x363c31444a79326 0x337a2cfc97112d2 0x12f22ecc93d09ae 0x90c73d44bd8b3a)) (q (w 0x10cc12385fc8b3b 0x15cc1ef827e8c8f 0x14fc03980010d12 0xfa4386427f879a) (w 0x96410882df0982 0x24d448e892f124a 0x35d2354c921125a 0x214c0f186ef98c2))) (q (q (w 0x258449c896b120e 0x8443ef8a088e03 0x262c49e898d09ae 0x59c0b147219326) (w 0x12a422d841e82c7 0x369c74a441f8956 0x20c6ca88a91146 0x16ec3e08a85083e)) (q (w 0x14d40de841b0e42 0x1cde38081230a56 0x1c8420f87a90575 0x106c35781011a5a) (w 0x92401c85fb169e 0x9cc14882a1044e 0x28c34f839b0dc2 0x58c39b800b063a))))) (q (q (q (q (w 0x15cc12c870107c2 0x151c60b85c70a7e 0x28e2ed8c990936 0x40469684bd0e41) (w 0x15cc09f81890182 0x84445141018302 0x2ae474188a91142 0x16ec3e687c10e8e)) (q (w 0x40429581bd0e42 0x48400f82590e02 0x10cc3ee8535020e 0x2c8424d80a3000e) (w 0x21ec60b85471932 0x9fc2e386a90bb6 0x1cc02083cd0a7e 0x217a051c5730002))) (q (q (w 0x40648989b52032 0x58e5b7898b1142 0x6264c587d90b75 0x16ea108c8191325) (w 0x116c31382111f1e 0x293457c87c10312 0x4fc0af855d0f72 0xf8413981628313)) (q (w 0x151c38081890736 0x28c27b869904b2 0x14fc13f85c70d52 0x40398041079a) (w 0x4047d940a38ae6 0x170470841018dee 0x23ac794881b0f16 0x26fa0b1c93912d6)))) (q (q (q (w 0x17ea0c4c94b1c22 0x1ba4296829184be 0x62462f86a70d3e 0x3e3c2dd87cd0f16) (w 0x18541ce83e10716 0x151c38084a70a8e 0xef468f8259073a 0x171c35480a30782)) (q (w 0x403980410a7e 0x28e13f83cd0ae6 0xe6e21982450bf5 0x190474a85471f25) (w 0x2474497892504b2 0xf06490892d126a 0xcca0abc1571615 0x3632199c5bd14c2))) (q (q (w 0x226c42b82df0106 0x24f4485898d09ae 0x12f60868e82894f 0x135e48a88a310c2) (w 0xcb414f834d002d 0x3a8474a8e110baa 0x5e10582df0732 0x1b425387ed083d)) (q (w 0x28642958057037a 0x1a9418e8397072a 0xf846ab841b0a5a 0x151c18c82590e02) (w 0x215c0e484a6883f 0x402253c93d1136 0x129c7c785bb149e 0x406380813f02be)))))) (q (q (q (q (q (w 0x8467282d3169d 0x17d42fe8d7b0bfe 0x1f343a384d70982 0xf8425382090b76) (w 0x1c04080852b037a 0x107c003843304b2 0xc6424d853f0ae6 0x2c2c4a141018a8e)) (q (w 0x29bc0c484d71c22 0x1f343e1878b0e8e 0xf842538f8f0b76 0xe740b1854704b2) (w 0x23542d583c10202 0xf3429f827f0146 0x11dc02080010ae6 0x16cc74a40a380e6))) (q (q (w 0x14fc4b983df11da 0x25ec4be86411de2 0x257c4c189231276 0x1cc00085730146) (w 0x1552080c1290147 0x73c20e4129823a 0x24847718b6682bf 0x116c1ed825907ba)) (q (w 0x2484496892f124a 0x36429f857307b2 0x1cc00080a30202 0x3d8a06cc9b10147) (w 0x14fc06c410186ea 0x16f42f38fa481b3 0x1e9c3e08db10cda 0x293432084c11562)))) (q (q (q (w 0x116c2ad901f0f72 0x407c61c87c282c7 0x13dc34d86a70b76 0x1a1c80289ab02c6) (w 0x3fdc2e68e6907c2 0x36400084e50ae6 0x13941ec80730146 0x28c7f580a30002)) (q (w 0x28e369892a80e7 0x36624c848d0511 0x168c03983551a0d 0x3e8403940418082) (w 0x427241638082 0x62602080731a96 0x3bfc3b480830575 0x39a478785bb0f9a))) (q (q (w 0x9cc30b85471fee 0x205431c82d307c2 0x96424684990ae6 0x29da13fc5ab01b2) (w 0x3bfc2dd82df0106 0x151c2538f8f203e 0x18e413986171fee 0xd5612c857307c2)) (q (w 0xf060f1835f1d41 0x12640b1827f06a9 0x16ac0c480d9091a 0x1cc0208d4b0a46) (w 0x1041ec81888083 0x449488f90083 0x22447718ed880e7 0xd7c71341639242))))) (q (q (q (q (w 0x35b442687cd073a 0x15cc29185470b76 0x2404492887103ba 0x32620c4c6b1123a) (w 0x3c140c4827f8b52 0x403989290082 0x9641ee81628313 0x21c4496892307b6)) (q (w 0x62407a827f0002 0x1cc49289290082 0x306405140738002 0x4480807301ea) (w 0x1d3447c40018082 0x10400083df1362 0x28e1758a9e80e7 0x1cbc3c240f580ee))) (q (q (w 0x1b341ef88fc82c7 0x1cc00083e11bca 0xf8400041899de2 0xf361ef88e286ab) (w 0xf844478ed90106 0x244c484890b10de 0x1cc0008189120e 0x626632841880e7)) (q (w 0x31dc62685a10bbe 0x107602085cb16fe 0x208a039c0731362 0x219220fc86903b2) (w 0x20c5a98a2913ca 0xf8453d86cd114e 0x15cc1ef825914d6 0xf1453985a50b52)))) (q (q (q (w 0x11de000804100e6 0x33ec19285450841 0x13a4181888f0cb2 0x29cc61883e11cd6) (w 0x291c41385e3078a 0x169448583df04b2 0x2a6444743258ae6 0x116c19283e1122a)) (q (w 0x2424483890b1226 0x16941ef825908ee 0x26c402080730002 0xf145398c310ba6) (w 0xc9602080730002 0x10864c881d1114d 0x11de48581d1111d 0xc941f084210d9a))) (q (q (w 0x10403985a50002 0x1d1c3f3407394f2 0x41ec8072864b 0x129e33c88a080e7) (w 0x226a295c2651981 0x262c4c688331dce 0x22d1c97310f2 0xccc49d45b387be)) (q (w 0x1abc58f8da5167a 0x18644ee8d968667 0x20742e68a7d068e 0x32419985a28b83) (w 0x365c584826b0e02 0xcce10382590c2a 0x3b146fa83c11be1 0xefc6cf8e8519f6))))))) (q (q (q (q (q (q (w 0xe2c53e43c18786 0x17041e083330b9a 0xf0c249849b06aa 0x16b41ce86fd077e) (w 0x15cc1bd85231ada 0x1cc29f86b10002 0xcce2d982590082 0xcca1e0cd1f1e5d)) (q (w 0x1ca199c0730a8e 0x299c2ec45a38a7e 0xe644a245b3927a 0x1abc2d98b1f167a) (w 0x299c54145b38e02 0x242c49e8989047a 0x186433e423d8d5e 0x17fc69285b28b83))) (q (q (w 0x21cc75188928b67 0x17ac59e87cd1276 0x3243578d2d047a 0x14ac2d98d9704d6) (w 0xd5446f82070b82 0x124c24d8d1f0a8e 0xe7437e83bf0786 0x168c2918d6d0b5a)) (q (w 0x42b983df04b2 0xccc2b1841d0d62 0x41ec804100e6 0xf14539827e847b) (w 0x1040008073047a 0x116c401855a8003 0x1ce2ff8ce68083 0x270211ec821083d)))) (q (q (q (w 0x246213fc6cd0da2 0x9fc48b83338d92 0x38d432c86c486ab 0x29a465e441d9846) (w 0x14ae17d8c96883f 0x158e3278e650d05 0x168e43e83ab1255 0x24844968e4910e1)) (q (w 0x1dc0d645ad9246 0x174e03a81ac8b67 0x32622ecc46314b5 0x32622f5ca5b09a2) (w 0x356c01284b30916 0x9fc35d842d1342 0x26842318c988cf3 0x28a33cc27f0cf2))) (q (q (w 0x23c6e6883b021a 0x26ec2e48d571a2e 0x119403681e306be 0x3d544fe886317e6) (w 0x14e42a38c99131e 0x10b413f89a10a7e 0x355a343c6790d76 0x326423285c907b6)) (q (w 0x1a1c4a3842d1342 0x19e635d827f0cf2 0xb846728bfd0579 0x28a4452809911f6) (w 0x283c3e687690e8e 0x13444dd883b03c2 0x32644c78a2310c6 0x268429f85390a8e))))) (q (q (q (q (w 0x296c25b842d04fe 0x1aec33c8b1300da 0x28243b08a9e8cf3 0x20c16f8ebf05be) (w 0x1a662a3827e8d0f 0x1aa61a9834f159d 0x2a7c362c76107e1 0x1c861ef82588dfb)) (q (w 0x326239bc53f04fd 0x1d2e6118685092a 0x26ec54f860d05a6 0x9fc4d086870106) (w 0x43433c896d0d76 0x1a6443181c906be 0x183417b874a8ebf 0x1d7c12c827f1342))) (q (q (w 0x220a3a5c6bb1b9a 0xe740788183033e 0x1e2c3998e130256 0x16fc24b813f0f9a) (w 0x268464c8b211716 0x7241af810d04fe 0x27a20c1c69910c6 0x13043afc7891482)) (q (w 0xcc40668ad28ec3 0x28a4095807d0102 0x16fc3e687470e66 0x1d84709810d1716) (w 0x25644cf82e505d2 0x218c0e4835f11ae 0x1cdc4c784c10d32 0xfc23b0c67912da)))) (q (q (q (w 0x7241af87610ebe 0x263c260869910c6 0x26ec33c896d0e6e 0x1a123a5cdcd0e96) (w 0x26ec169860d0306 0x3d0c03b80f5153e 0x1cdc4c7874b1076 0x1aec13f835f0392)) (q (w 0x3734086867912da 0x16fa0c1c69910c6 0x1cde33c896d0986 0x1cdc3a5c53f131d) (w 0x71c0d6873d0f82 0x19e44b6827f00ee 0x1cde34c8863021a 0x20ec62184e31931))) (q (q (w 0x9fc4d0860d0e6e 0x3a0c7b347378d76 0x13042df87cd0e8e 0x9fc29f898f0396) (w 0x218c086867912da 0x251c39b89bb0d32 0x16fa0c1cdcd0306 0x19e44b684c10f9a)) (q (w 0x218c6ba87568cf3 0x251a39bc1830d32 0x1e2c39b876187ba 0x9fc3a581830cf2) (w 0x116c13c8e068cf3 0x1d840f1874a8e6f 0x1a64431827f0cf2 0x11a45f546798306)))))) (q (q (q (q (q (w 0x15bc27e89fd1932 0x25fc44181610ada 0x32442b985790b12 0x1d8630689a11386) (w 0xb4c25b8cab07e1 0x308a3c8cdad1462 0x17dc12e8c990cae 0x18344d087910b92)) (q (w 0x218c0f1876106be 0x251c1f089310d32 0x60c33c89bb07ba 0x17223cbc27f0d76) (w 0x1d843cb8dff0f22 0x251c498835f03c6 0x218c1ee83e307c2 0x26ec30681830d32))) (q (q (w 0x1d2c35d827f0cf2 0x39d4254427f84fe 0x3b5a33cca85057a 0x274464d469989be) (w 0x27440d5474b9422 0x1e463d484a88ec3 0x12a23cbc0870965 0x15dc2de47998106)) (q (w 0x17fc2b347a18972 0x1ea624584ec8acf 0x1f5e74184c116e1 0x146e28d80cd0f1d) (w 0x58e50481630255 0x10c00d82511aa1 0x6ac15e82bb01a2 0xcb43a38769035a)))) (q (q (q (w 0x6c021871684a3 0x6ac15e82bb01a2 0x20c39e89e71d06 0x20741558b6a8037) (w 0x1e3e36a87128557 0xfba3efc25b18b1 0x9463c583f104a2 0x42409580cd0351)) (q (w 0x9fe13f8916819b 0x6823f4cb210191 0x169472640b98172 0x66409b80c88fdb) (w 0x1c1a3ffc067026f 0x5740cc4707873a 0x8a4310480380ba 0xafc11d83108c43))) (q (q (w 0xb6c5298765178a 0x389439f874305ae 0xb5e13c80751c46 0xfb216dc4550071) (w 0x2a1c254431186be 0x20ee26088218b7e 0x2ac41f787071775 0x16fc3e687c70f16)) (q (w 0x3842383c4c105be 0x194464c4863876a 0x11342238b4490ef 0x222617089ce9107) (w 0x39e0b980e708f5 0x22e2452c4590ac1 0x1582462c121023e 0x123423c47b78f6e))))) (q (q (q (q (w 0x235e6c08ba4919f 0x127a1b1ccad06c5 0x1712023c04700aa 0x2d82273c1f109ce) (w 0x962475c6570c96 0x4fc46e42b7856e 0x23b62b48d3f08b2 0x2842477c6591949)) (q (w 0x139247dc1530f6e 0x29541c3476f8ede 0x18cc2458bc691fb 0x3ec41518704922f) (w 0x16f2495c65915ee 0x72412749318ae6 0x24fe2c08bf8849f 0x16ea4a3c4dd0d05))) (q (q (w 0xd041be49598af2 0x116c0af43418dca 0x1b963c08a0886fb 0x1a124b6c0af1cd9) (w 0x3dc0cc49778c22 0x16b66d485ac92f3 0xae219ec33d18b5 0x1e2c3b483f1069a)) (q (w 0x1b161a786c492ff 0x2616114822d0611 0x1d9a4c7c3731da1 0x1d9e17082bd171e) (w 0x26762a5855114b9 0x10624cfc57b0abd 0x80c5ad8fd315a2 0x1af4331420389b6)))) (q (q (q (w 0xb1c25944db845a 0x1a5c1cb856c8cc7 0x1af624684ac8d2f 0x35ba4d0c1ad111d) (w 0x26ee15e82bf1ede 0x33c0d4872d0255 0x267a067c4fb01aa 0xcc4569472d8292)) (q (w 0x4ac12b80130536 0x6b409683f1019a 0x12cc2238408819b 0x5dc2b642578962) (w 0x70c40741778ad2 0x33606683ec8387 0x2472198c3a51c39 0x24ba4cfc93306c2))) (q (q (w 0x24f24e0c97d02a6 0xb7c15c49c39e16 0xa943188292938f 0x10b469482d119ae) (w 0x12c425986850d06 0x1c6c5dd42939a7a 0x1c141518634854b 0xbdc04782928c63)) (q (w 0xa2c31e429389ba 0x10946a1463588e6 0x1d863b083ee8e37 0x1d42648be70355) (w 0x11162378444939f 0x27763a381070351 0x11823d1c7a30ce1 0xa9470844618916))))))))) (q (q (q (q (q (q (q (q (w 0x291e20689e4854b 0x1712527c35f1b19 0x27a0fbc5a503ee 0x2aea04fc82515da) (w 0x2f405c4a55896e 0x2f604184aa8173 0x3222e9c1cd0ba5 0x364c4b84a5d83fe)) (q (w 0x275c4564a619326 0x2c8472a49d785d6 0x26240e5885c94cb 0x7244e1485d913e) (w 0x270e7c788571136 0x29a61f78a4b0ef9 0x152253bc2df1621 0x78c7ad4a7f97e2))) (q (q (w 0x2a666e9889a9507 0x2aae7418a8f0179 0x24e44af82df14d1 0x29a64b5897112c2) (w 0x2b1e6d28c6d1319 0x53a3d4c44f0f51 0x218442f886705be 0x1402f8450829f)) (q (w 0xdf62bc837c80bf 0x264c4b0888b10f1 0x2acc49289731316 0x54c19481aa88a3) (w 0x2b3e21e87de9117 0x19b24f6c06d13d9 0x12ca569c4390876 0x37d2571c4b50916)))) (q (q (q (w 0x186433f4af785f6 0x2bb47e18a228cff 0x2a862cb8aa0963f 0x25c21784630969) (w 0x103c27e8d3e896b 0x13f630c8684881f 0x3140618033040d 0x177e2ef8f68967f)) (q (w 0x140e35b85030d3d 0x26d23cbc797152d 0x3e8c46f4a979ba2 0xbfc1ba83fe968b) (w 0x224c0e0882a969f 0x60a11ec23d10e6 0x1ac434d41838da2 0x7fe0ff8b4e96cf))) (q (q (w 0x200a5a7c4131769 0x10545f0480383d2 0x2a6e54d8f48882b 0x39a5b7c5811ff1) (w 0x72452740e78016 0x299655b8a64949f 0x103a02fc22700bd 0x3f1c332440f882e)) (q (w 0x14a65398528882f 0x3b0a332c1a31ea1 0x8343ad4b71839e 0x1e5e00287968eb7) (w 0x1ffa5bfc6570e09 0xb844e747ff83e6 0x5e00b89c6939f 0x3d2208c411148d))))) (q (q (q (q (w 0x8b420e40f5839a 0x205e2bc8816883b 0x1d82107c153041d 0x223b0c07505ba) (w 0xfe2523c37506e2 0xefc68f4b8d9482 0x12646dc4b8f8786 0x10cc10c4b918e06)) (q (w 0x197c705853502da 0x10cc455465f8a0e 0x2e8e5018d3c9727 0xe3e1c786fb0ad9) (w 0x1bee6b58d7b1ea9 0x1e4a32dc65b0d05 0x1bfa2bec57f0afa 0xf2447a457f8002))) (q (q (w 0x156c09f8e1e8793 0x1e441c47938ac2 0x28ee3208a3a91eb 0x54c5ff4bb58982) (w 0x20cc25089731bf6 0x2f867c9892497ab 0x2f9e78c8f7b10ad 0xd1a093c127030d)) (q (w 0x23442ae41879a1e 0xe947308a1291a3 0x1a0c76e867c97d3 0x2fbe659864d122e) (w 0x2fe642a810d1211 0x5fc0bc80450341 0x5e6765819a808b 0x20ac41f8cb11061)))) (q (q (q (w 0x32c44494bfb9052 0x2ff644c88911152 0x20d2602c1531905 0x386c1474c2fa042) (w 0x37f47ae81aa9873 0x142c18e86a4987b 0x262c5ea892498b3 0x11fa5eac89b12c2)) (q (w 0x32ec4844c5b809e 0x2984400898298c3 0x2bf2400c971137e 0xd1a530ce671602) (w 0x29f47288bbf055e 0x1086210894898db 0x26f24cfc99f1201 0xd8648a894506c2))) (q (q (w 0x2da263dcbef1fc9 0x15e422d881707d2 0x3bc477d8a6b1e7e 0x37021f4ca791e22) (w 0x14943634c1d983a 0x39441578bbe8d8f 0x32461a78c9a9907 0x29ac79f845b0c4d)) (q (w 0xfa453d4cab9de2 0x32be1d2824e87d3 0x190a65ec10d1c8d 0xbac4114cc18af6) (w 0x2ff4666c8931146 0x333e08b8f9a97fb 0x25c266fce151135 0x20c4b54ce18af2)))))) (q (q (q (q (q (w 0xfc453c4d179146 0x24f2694c7cd0f16 0x3bcc3814d3f995e 0x1ae44e24d43938a) (w 0x388c12c4d4b8d6a 0xc1417a8c2f09ca 0x172c1f44d519c6a 0x3ba1f4c5c71362)) (q (w 0xed449a4d5b822e 0x370a6b7ca9d10e2 0x1140cd4d818d72 0x3386670895e808b) (w 0x271449983a50ef9 0x3c8a6c6c9491302 0x363e339866f0982 0x177e31985df0c79))) (q (q (w 0x18ce0b7816d1171 0x15bc02888770c71 0x31a431c405188ea 0x21de32887050c7b) (w 0x1462cb805108d2 0x27ce2918b2113e5 0x20ca634c2c31f9d 0x56443c893d03b2)) (q (w 0x2514260893882b3 0x364e260892e9067 0x13f2638c2d318e1 0x19342e044fd85e6) (w 0x367e35a863a8b83 0x1ae46878b0d0d3d 0x3c29088c8961b 0x341a380091a3e)))) (q (q (q (w 0x1e2c7084009961a 0x12ec71545218f9a 0x1c4a586c5bb0b7e 0x95437a832f053a) (w 0x26c26d2c3ef07da 0x36b62348da99932 0xe141868d4d0b9a 0x265c4fd856d027e)) (q (w 0x2c9c6d44dc38a0e 0x1a7c1868385027e 0x370c2b986f30d4e 0x29bc52989970a0e) (w 0x10c14b875a9b87 0x2c8a021c3850706 0x2c8e2118aed1f86 0x2dfe6188b7f0831))) (q (q (w 0x2cb2601cc030de9 0x2b445954dc597e2 0x14fc53a45a58b4a 0x2cae30689f295a3) (w 0x248c0a18bc910e1 0x196458148719bf2 0x2c0e18089768cb3 0x21925e4c41b0f31)) (q (w 0x24ea6e6c9491c26 0x275a6f2c85506be 0x73441349d7839a 0x37c0cc4df99206) (w 0x381e75c89089bfb 0x270acfdf0ce1 0x1c6db4e1b961e 0x387e5938c989b6f))))) (q (q (q (q (w 0x120e24184870c4d 0x2daa243c6530c61 0x2bb2318cc23092a 0x172c5024653998e) (w 0xe8c57281c29c47 0x38960e6876095cb 0x1e022d3c5a71cad 0xfc412c8847908e)) (q (w 0xb4c16281e30c7e 0x264433e85fb0b8e 0x30ec556844d136e 0x10a4620853d0c1e) (w 0x22144e285a716fe 0xe744d283a3074a 0x296c0004c419292 0x1c142cb848d1c4f))) (q (q (w 0x2dd40004e2b8cae 0x39242838ac89c93 0xb1468f86b90e06 0x2ab432c85fb1552) (w 0x321c214860f1876 0x29cc0248e2b0832 0x29ce6298bee8cb3 0x25fc3f34aad9fb6)) (q (w 0x26e44b881e3190a 0x2b264338f451236 0x260a629cf571dd1 0x28745f04ac99592) (w 0x7744274a1d87e2 0x21e2715c84110ae 0x220c20c487983aa 0x10fc28d4883998e)))) (q (q (q (w 0x146e3dd8386887f 0x1f723ddccf31661 0x15442c54b318a0e 0x192c6148fe48aa3) (w 0x308c12e8dfe8b17 0x13e47164c299afe 0x1bdc2ad8019007e 0x2a145268db3094a)) (q (w 0x37e4447401988b6 0x626685818889f3 0x13bc6a284930ad1 0x3872277c44d0a0e) (w 0x15e40204cc788b6 0x22408c81ba8083 0x40c1a1819c8233 0x1582679c00b00ba))) (q (q (w 0x1abc5884d4582a6 0x1d41284df9928a 0xed443e4dff85ba 0x1ac45c84e1d9366) (w 0x124c2468ba89723 0x326c4e889d89c5b 0x1fce01287f29c93 0xfc41f682d31d6d)) (q (w 0x39565768fac9c9b 0x1a415984990339 0x20ac2d889448567 0xb7c6724e57927a) (w 0x11cc66b86389cb7 0x237c2a080f29cc3 0x18466b80569cc7 0x1860438b1508ce))))))) (q (q (q (q (q (q (w 0x37ba60fc2eb183d 0x42c1b74def9dd6 0x286c38a87730d92 0x34c193821f0e92) (w 0x1cac67b811286df 0x2434385870f0e26 0xb8c1738905115e 0x92c39289b08227)) (q (w 0xb444838cd31466 0xdbc5ac806d00ee 0x1bac311827304fa 0x24341d2876104b2) (w 0x41c48288af121e 0x92e17182e705a6 0x28cc171c5471361 0x1c408981091096))) (q (q (w 0x6ac483806d00de 0x27bc38e8781115a 0xe9412583870ef2 0x3b02037c107121e) (w 0x34c1b7870f06d2 0x27bc0d5838500e2 0x1e0413e82770e7a 0xe9403783ef19de)) (q (w 0x1be48288af121a 0x13dc7f588a50961 0x313c3528d4d15da 0x243c51985cd0d76) (w 0x1b641954071861a 0x1a3428c82eb0cde 0x24543208b0b0de2 0x241c03680d300e2)))) (q (q (q (w 0x2ac445681ab070a 0x1cf44f78a4d14de 0x188c3c087830f0e 0x2452038c107074a) (w 0x327c1f682eb00de 0x2b32037c3a500e2 0x3b841aa860d083a 0x178c3a840718d12)) (q (w 0x189437840d38dae 0x3fac34e85610d4e 0x9fc06985cd1aa6 0x188c375835900e2) (w 0x91c3ee82d081a7 0x24242838a9b1162 0x1bcc31285730ac2 0x24644d886db0de2))) (q (q (w 0xc5406580db01a6 0x24543b5807104fe 0xbac1ac87130e92 0xc3419382d305ce) (w 0x327c1f6827304ee 0x29bc3c08387070a 0x1cfc39e8a531512 0x2434457806f0352)) (q (w 0x964375862306fe 0x6a2037c3a50ec2 0xe940378e530d52 0x48408f87d280df) (w 0x5b40b88d5280e3 0x239a069ce0b0cbe 0x1a7a089c50707c2 0x3c42125cc930ba2))))) (q (q (q (q (w 0x9fc1f68d751882 0x1b344a489b10da2 0x22146e2883c84ef 0x78c0ea81df14f6) (w 0x1f9c3c5827705a3 0x2b9c4a483630c5a 0x24cc1f183dd04b2 0x26dc08985c707c2)) (q (w 0x5bc2b8845908ea 0x46c08f807110ca 0x1b4413f850701a6 0x1c636689a51362) (w 0x44e36689a505a1 0xb460ae80850375 0xb9e07b8ebb13c9 0xb444d281190fa6))) (q (q (w 0x1a545af43158236 0x20944fc830907d2 0x19c12280bf0182 0x10444f285350062) (w 0x56c3e984330066 0x26940008315036e 0x20f4168853b07c6 0x29ec0ee888503ca)) (q (w 0x46c4d880710a82 0xf744a4811310ca 0x1b4413f81bd0d9a 0xdbe0468a328657) (w 0x29ec0f2883d0656 0x44c432811b0a82 0xf744a489a51362 0x1a9c6c641138d9a)))) (q (q (q (w 0x3c4439a8a6f1526 0xb4c16f87c10f86 0x15ec1d18cf50b76 0x6dc18a8eab13ca) (w 0x9641f089331de2 0x44c1ee894907c6 0xdbc000854114f6 0x26c436689a50236)) (q (w 0xc56368827f00e2 0x24cc4db8ae7198d 0x172c57787d28657 0x15ec1d1832b1c46) (w 0x1b4413f8eab02fa 0x1b344998ef11362 0x3294184417d827e 0x2e0441284951986))) (q (q (w 0x13dc12280bf0182 0x279429a803100ce 0x56c3e984330066 0x6ec09f817d05a2) (w 0xdbc4b78001062a 0xf8c1f08ef1134a 0x44c36683dd1292 0x29ec368827f0a76)) (q (w 0x26c4038811b0a82 0x329c7988b928613 0x26dc77d87d30b96 0x1cdc681815d02b6) (w 0x433084c302fa 0x9fc0db8a3312de 0x3bc44d289b10da2 0xb741f0893300e2)))))) (q (q (q (q (q (w 0x25241f18259107a 0x3c420bec6cd07ba 0x2afc1a687670cb2 0x3bec4f3839d0f02) (w 0x2b9c7f48a1513ea 0x26c4368827f136e 0x96416e86cd1266 0x1bec6bd809c862b)) (q (w 0x1b418a85cb15ea 0xc2441e817d0376 0x26944d8854114f6 0xf744a483e307c2) (w 0x9fc29d81130d9a 0x1aa0bec11b0da2 0x25bc16e857b0986 0x28cc53d883d1d56))) (q (q (w 0x6cc0f781ed03ce 0x26944d8811b02fa 0xf8449980711de2 0xf744a483e304b2) (w 0x31942aa406b8d9a 0x5f62db85cb189e 0xae477d835114c1 0xc3c32441b39fd2)) (q (w 0x1e3416f87eb19da 0x8cc0d9829d0f3e 0x26dc5738c8515fa 0x26c436987a102fa) (w 0x252477888db1346 0x1e0455c89ef13ce 0xd8c13b87891482 0xf741f182590226)))) (q (q (q (w 0x1ac43283e11266 0x1c400086cd12de 0x20f20bec6d104fe 0x171c16e8c4f09ce) (w 0x26dc5738c850366 0x3bc44d286d104fe 0x27bc4f3894900e2 0xd8c13b87811572)) (q (w 0xf741f182590226 0x1ac43283e11266 0x112476641b38d9a 0x298c15d823504e6) (w 0x139c41e866105ba 0x29ec0d985cb189e 0x28cc4b7800102fa 0x26944d886d104fe))) (q (q (w 0x1e044f3894900e2 0x964089836304ee 0xf8449983dd07c6 0x5f6366806b10ca) (w 0x6ce6ab853311cd 0x18b44b784591625 0x172c4db8ae7190a 0x48408f81b30b8e)) (q (w 0x26c4368827f02fa 0x1e0455c80711de2 0x964089836304ee 0xf8449983dd07c6) (w 0x5f6366806b10ca 0xd447888c410705 0x2b9c50a82bf05be 0x26c4368827f136e))))) (q (q (q (q (w 0x1b344a482591266 0x274273855483cf 0x1bec6bd8c650002 0x79c2e58af5189e) (w 0x279c4f7817d00da 0x21941b182770f02 0x24cc12c811300d6 0x9fc1f083e307ba)) (q (w 0x1b344d289b10da2 0x290c64d406b80e2 0x1b3403588a680e3 0x5f629f8ac68227) (w 0xb8433982530579 0x34c0da8e1e83cf 0xcfc0d041ed8a0e 0xcf435a81e91c6a))) (q (q (w 0x347c64e8b6f10e6 0x3f6c41282791fd2 0xbf417b837b04b2 0x151c3068303060a) (w 0x155c00082d30a72 0x7be368827f0942 0x1da450a83dd1d25 0x9e47f48c850fce)) (q (w 0x171c0f782d30942 0x3f6a0f7c3e304b2 0x252a0f7c1ef07c6 0x2a145c38a8d11ca) (w 0x16fc3e687c10f16 0xb4c41f880903c2 0x3f6c2e38ac88467 0xc1417b894b04b2)))) (q (q (q (w 0x7bc43389930466 0x19a41bf862308b6 0x107c16985470a7e 0x9fc25085570002) (w 0x1ac2a185390da2 0xf8c6cf8aac83df 0x26e44d485cb1932 0xf8c2198aca8467)) (q (w 0x250a13bc9e31b46 0xa764c587d91766 0x3d5c4c782fb0021 0x107c0f78233053a) (w 0x150c29f85570002 0x9dc16985390a8e 0x1b4413f806b0c1a 0x26640f641ef8942))) (q (q (w 0x2a940f6423392f6 0x39fc41841ed8a0e 0x9643c482f71482 0x24ec6ac8fe9193e) (w 0xbec78b429d85a6 0x260c14e8f57131e 0x7b40008973083e 0x14fc25081ef0466)) (q (w 0x9dc29c85470a86 0x1b4413f806b0c1a 0x3d5c4c78af683df 0x78c5d942338c1a) (w 0x107c4b882331272 0x214c0f689f312be 0x150c29f896512c2 0x9dc16985390a8e)))))))) (q (q (q (q (q (q (w 0x35cc64c41ed8c1a 0x18c464c423397e6 0x7b60f6896504ef 0x7bc13bcab704ed) (w 0x9fc369823303da 0x35fa0f6c06b0da2 0xf920f7cd331a3e 0x263c629423386fe)) (q (w 0x27cc20f85cb0466 0x150c29c860d0e9a 0x1b4413f81ed04ee 0x8cc71785f68467) (w 0x33f2119c2770c1a 0xcd434f829d8a5a 0xdec0f786b51c6a 0x8cc17982ef05ea))) (q (q (w 0x9fc30682770a8e 0x15cc22142338da2 0x3bc4593856d165a 0x1e2409f81531482) (w 0x1b344d28c9f00de 0x148c32c4309839a 0x1a7c18d8c931a1e 0x25241848efb1a96)) (q (w 0xbbc17a883d18de 0x1b4413f82f705e6 0x1b3411988a706fe 0xf22184c2d303da) (w 0xfd463786590a46 0xc561f2830105f6 0xcae59085951c4d 0x32047788e7314f5)))) (q (q (q (w 0x18b422c832b13f6 0x1d8c5298aff157a 0x20f41fd8075142a 0x3fa453c8305196a) (w 0x7b445383151df6 0x26dc2e382d3134a 0x172c1198ae704b2 0x1b341bf86d104fe)) (q (w 0x35dc33b857e862b 0x1bc77d82c9053a 0x1a540e68ef102a6 0xc2441e89490a0e) (w 0x229c18a82f705ea 0x172c4db89a503da 0x1b3411986d104fe 0x19dc6288418853b))) (q (q (w 0x3e7435c8afb191e 0xbcc162818718de 0x31ba0c3cd27134a 0x61c1f283010792) (w 0x320453d43099a4e 0x1b344d281bd039e 0x32cc6278418862b 0x26941398ae70657)) (q (w 0x353c77843359876 0x20f463783151c12 0x29e4182830105f6 0xc2477d83350eee) (w 0x229c1bf86d104fe 0xb4c0f686cd0466 0x1e72184c259053a 0x1bea19ac5070b26))))) (q (q (q (q (w 0xc2419a80010a46 0x8cc4d286d104fe 0xc2614e8c3b0d9a 0x33146b3867b0cc5) (w 0xe9477d4335885a 0x445681871ca6 0x3bc40a9833512de 0x31bc4a48d4f039a)) (q (w 0xbcc17782f5107a 0x9fc14e830905ee 0x1b3411988a70da2 0xe94729418783da) (w 0xc261398388853b 0x27641a9834f145d 0x252419ac3a5053a 0x229c778815307b6))) (q (q (w 0x8cc77d81ed0d9a 0x32041ed842086a7 0xdee36689a5037a 0x20f41ce8e531159) (w 0x252432b8a930e0a 0xd4c62683db0832 0x2694368827f06f6 0x3bc40a98c3b030e)) (q (w 0x7b43668233114e 0x1c145b28ef286a7 0x31341f284190cae 0x1a721e4cc3b134a) (w 0x29ea1f4cc731926 0x23446618d8703fa 0x3bec77886cd037a 0xffc5158a1e87eb)))) (q (q (q (w 0x13dc28583e907ea 0x1b4413f8c4f0b22 0x3bc40a9818706fe 0x7b445382590106) (w 0xfa611986cd12de 0x29ec210829d1425 0x1b344a488a702a6 0xfd41008c8087eb)) (q (w 0x3894127883d10ca 0x3bec1f48949074a 0xd4c12c80830792 0xdfc368827f12de) (w 0x229c7788153134a 0x8060f686cd0466 0x35ac66c802b19a5 0x391c53d43539ace))) (q (q (w 0x28cc25b84d9020e 0x26940f688a70966 0xb3c21686cd0466 0x7b4119837b1de2) (w 0xfa657184188793 0xf2477d8c4d059e 0x33146b3861106a6 0x1b4413f8201085a)) (q (w 0x30ec3668233134a 0x354c502856c8403 0x1b4413f82010a0e 0x32e4340420186fe) (w 0x3f4c5b085f113fa 0x172c07188ff0a6a 0xf2628385690ada 0x2d844fe8cb90d05)))))) (q (q (q (q (w 0x2e2a1fac5691fa6 0x12dc26e8a7b1bee 0x4741fa87f31c6e 0x1f742198535020e) (w 0x2a6c09f83c90fa6 0x269445385070ada 0x1b4413f85cb0d9a 0x2cec6618c7c8793)) (q (w 0x19d44f28a7b1bee 0x133c57684d909ba 0x1b344d288a7096e 0x1b4413f85cb1e72) (w 0x8041e48ef102a6 0x1b3411988a7030e 0x3d6434043f583da 0x27946fb441d895a))) (q (q (w 0x12dc26784dd1716 0xfd472f8a7b083a 0x26942168b7b020e 0x54c368827f0b96) (w 0x61c10083c91de2 0x7b43668233114e 0x107618a8bfe87eb 0x72c221c10d1715)) (q (w 0x29ec366853b10ca 0x107441e882509d6 0x229c0a989a5096e 0x26dc1fa896f08b6) (w 0x1b34368827f0b96 0x61c10083c91de2 0x1a1220ec23303da 0xdec80d4449830e)))) (q (q (q (w 0x3bc40a989d9035e 0x229c0c382010792 0x11d60f686cd0466 0x1cfc57f8c111955) (w 0x17c429a810708ea 0xfd44b7841d0892 0x1b4413f85cb0b8e 0x61c10083c90d9a)) (q (w 0x3a421fac23303da 0x2c0c4b78d430af2 0x29ec2108f3b104a 0xdec640883d04b2) (w 0x269445381bd062a 0x1b342e589b70b8e 0x7b40c383c91de2 0x1a5427f84f70466))) (w 0x804368827f07ea 0x62b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619790),(1,14794586003383372562438),(4,626471110534650209514506518696),(6,1026919682631073931),(7,1026919682631073939),(8,1053941280395296874),(10,12953460790),(11,3568530311641554682739263685392266027726077984),(12,562165579976300144974562315531499812175906),(13,8377647825138995449960361045000223),(14,515043509127709532471063355532),(23,1040418382992457758),(32,309517352166097983006294269966),(33,52174349017582079009859655311515041832),(34,4462669911486872350414054800654482),(35,8707854109071897878667),(36,139103523446972),(40,626472924181670085533894131886),(47,53199119357152700186869899),(48,936862535705043083),(53,16644300855),(55,309517350985362219609727647761),(56,13023964301730452537376),(57,8596691704486682026016),(61,122406174417886809864421391),(69,1040445877024596103),(77,716156463526002742),(79,72846193301957050977468559),(80,4464548965583463874585),(81,279794095989244148338743451662),(92,66498631664601462463430801),(94,12322780866295170981919),(102,29233222134314315883381309761762851770956257607690),(103,6855736721753726293639469788774425),(105,8966158076695788380310),(107,52174511276858908223245567086349860904),(108,1058467422225785007),(110,8117414157133615882380),(115,8634062628076712550547),(118,116010960453811),(121,864778000343957537),(122,34155069282441684479819793),(128,7121285482350571135129),(130,121508719665298),(137,16643448862),(138,932325396946477086),(140,5903674260600472608903),(147,5760432126540293277546574053056535),(148,9150593983438124146823),(155,4462645149058349939759838223540364),(162,10551947467966604615705),(165,117570471193471488694116358),(167,7464550728467797485379706511810584),(170,86447346399161059162128475),(171,309519165923766780676683456544),(172,1008911880117420065),(175,3579082724901046706193),(177,279794095989311702883111190548),(187,66499000698567076326113426),(188,5111711971772808855189187672096916),(189,1026944424327389391),(190,1121528262436192337),(193,16241639479),(195,1085494515668049975),(196,1094503917571309772),(217,601708682897543644950868148358),(225,11806208973589243486237),(243,61151790221315500427210358911792193550),(246,1085494514460090423),(247,75264524642111064458494120),(251,1139534414742790297),(255,869298093518168209),(256,8892371099301504835639),(257,601709589665870997896386060433),(263,4036862325767564787853464871448049601174822926),(264,9298240005718076661856),(265,91819019944070),(266,94018043199622),(267,98416089710726),(268,124804368777350),(269,111234457600773039487164461),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(281,1121528813869031479),(284,2089335797133173826439968242941962),(286,864778000343892001),(287,15436316700),(288,10847144912192706764806),(292,95668787273862),(293,74962366929137810728763538),(295,2398346975798534291481),(296,71946493676246668789299004826024402958),(297,1621361843598065703),(299,1026942225035681934),(300,1425454),(315,136905372786864),(319,1982578),(320,10994736874783114616842),(321,8117409665079062012051),(323,8892398125847945208020),(324,1062978718233223343),(327,837765199746654346),(328,1044962120432033961),(329,1085481322133446801),(330,1053944579064422538),(334,86745039536134485736423450),(338,279807093454649707523289243680),(340,129206643695786),(341,1121528813870252205),(344,76171182140358783877128334),(345,507612242114560930430376452250),(347,95660800303119),(353,71335294263840300300902575),(355,11879637135),(360,5903674262249538723979),(363,145657470237971673661908501195201980801034),(365,92369178402950),(369,1884313),(371,564567154737877463359827370129),(388,1414224295198343194),(391,11585118260682304167978),(392,11806208974138932199449),(393,11585073225236054728730),(394,8892371095992165392417),(395,11289920815357093109778),(396,1121529913046163637),(399,102266662445202),(400,133053390684339),(401,133053390676114),(402,2973983),(404,47688366808428672603897123629693132814),(405,8966176091094767960234),(407,114859759342597481028821024),(408,309512818472836928721450778650),(409,16643940406),(410,309512515282083773737479692314),(414,136904768463029),(416,134703060820136),(418,626468994619191869697254850716),(419,1026919683100868776),(425,8523422707027560218792),(426,2031858),(432,1117024661869035577),(433,136352327991353),(437,195614173428586314130256011281),(438,8855419053355559501905),(439,8523422696578978332817),(446,37782879903088132489469969),(448,896306371543924372040243961903),(455,9335156003616356540603),(456,41210997079242090569428466103955603627),(457,9335115471767922434203),(460,34155991763780352463994912),(461,127558852354183),(472,67132504457827065467285634022837059613),(475,2515266397298923014271456770277404),(480,76473745663674068514472104),(484,5030634338628391713898045029728311),(486,12549799982),(500,8412670174545434951822),(501,1884385),(506,8892371096002298863671),(508,1585329197751590944),(510,139104932995265),(516,125359158288584),(517,15099936792),(519,139102919499930),(520,1646745),(522,1139544861915750605),(523,9298244509318241820880),(527,76473745663681218024734920),(528,9150593972440189042721),(531,936862535436583047),(543,136128400686889749762659555718424179056646),(545,29319402852422124786892825),(546,8670996659618042208395),(549,1139543211507310793),(552,5111746643766496111482519551737903),(555,128103306305670),(559,20771479611373918284407259527203119136),(560,7564079388915934544008),(571,1008893182312103969),(573,8634062630277010899082),(577,1630361895557537869),(579,1139539913509404845),(580,6442893336),(595,8634058098081557733406),(602,986402131606364295),(606,86441110935733452277014553),(607,123314197101318217859735558),(617,684627416971264024),(619,708174243850270131006313193504),(621,9335174029561348718773),(626,15436562490),(627,8412728728488221335697),(628,1085494517279621265),(631,8966126546549923758224),(632,1080987069898670224),(633,1008923428546789520),(634,72543814313632103021019278),(636,864777999537848353),(637,1522279351851835410),(638,1121528812326477993),(641,1139544311086096562),(648,1026944424864243872),(650,2957581),(651,11807033183448947097632),(653,37783211921946417352228890),(655,8412701700842472407194),(656,13023910258534991126560),(660,1139540462124204220),(661,9187564032779745763501),(676,136904500322508),(677,1026944424863801489),(678,136904500150425),(679,76171514199766513923891408),(680,1026944424931451033),(681,16617053865335653605904364094353457167),(689,1085496716772851885),(691,8596691698436079353873),(702,122407429003680743806222365),(707,56825306493165181198278795),(709,76473450479738995382894798),(712,9298276039463033012434),(713,1139536064883155144),(714,1026942225773822109),(718,1121523314097250473),(719,896344759624742151614636867626),(721,8486340029207381065789),(722,76473598022165836770574493),(723,1139544310683238557),(726,38884462676264130927638662805811617806),(727,264946977058585738679398121486),(728,1585329197751205905),(729,10551893412126692392977),(736,9187564045424129581225),(740,16242262243),(742,15705358563),(743,16242229475),(745,10551830369978246414353),(748,1040451924406165709),(751,1058470170803470504),(757,9187519005579498045585),(768,125359426871515),(771,34458075586179676921987090),(772,927828388281180175),(773,13282196222757367775272),(777,9335151509361906786461),(779,15436611648),(781,1117024664621465800),(782,1080992019110232232),(783,74962293209726508034818248),(784,1117024664621220021),(792,1121528813870227632),(793,8080538682834816122944),(794,1058470171138973835),(797,1121530463943221474),(798,71335294236808805858263178),(801,29319845736432572427624479),(803,127008761045127),(809,8892389114799460065487),(810,1058458625931436205),(812,9335147008513139179708),(813,1085481873164337325),(818,708167596529302768272017711126),(819,9298240006262598221958),(828,8377382952218088548518203918508046),(831,76171514199739022441808041),(835,34155069282441135797829663),(843,9039999091788108751027),(844,9335174030110903509197),(854,1040455772629491847),(855,1080969473349263407),(862,995409880751382726),(863,563003284097728541),(864,138555110105330),(865,626472622208501129055070486728),(866,19647073926784454924361742),(867,138555110105268),(874,1751966233396035638),(878,36574175444396339576037408),(881,1053944571010342955),(882,15200626059232449781792),(887,279803768724115270662749421593),(891,12765628834750780792858),(893,8523422707027896033454),(894,160949132097932087276167487502),(896,594278926303804284251211939887),(899,5132053810958133362690667242184736),(900,1117024664621293736),(901,14351864145614343323654),(902,37783101309053563100954672),(904,8855148785700870299673),(905,14315123789751604543522),(906,14942159955973048975366),(907,15089733908562725388294),(908,15089887040847405711394),(909,1085494517682487497),(910,3514655),(911,3547451),(912,1531950),(913,7160294778276284340555670570369083),(914,9298280541963685331113),(915,1139539913039519931),(916,3547409),(918,12765583798203610259485),(919,3449113),(920,3514649),(921,3547417),(922,1022612225890252600466699935773),(923,264946674421302480245042307086),(924,12987588745133709246496),(925,3547421),(926,3383583),(930,837768498281513018),(931,3547423),(933,309512515282083774287235506190),(934,15504023726),(935,1801505829297111094),(937,16309330098),(938,3186983),(939,1302574),(940,3350823),(941,262473513392659557448776220682),(943,1445708812069117983),(944,19647258389713345988214801),(946,3481903),(948,3547439),(951,91282533493061170858680334),(952,3383607),(954,5903674262249538740366),(955,37781330205429361757511722),(957,5111761502066994175337067939487770),(958,14020088509750865256508),(959,58034269170230913495998497),(965,3547457),(967,2434171433598455509787103153422370),(968,1364634672860545038),(969,856711332602670283501880361034),(970,15052993570294320398402),(971,7674777888649368551563),(972,12322785372643577421855),(973,3318087),(977,34156139261164601313984526),(979,3481935),(980,8855486617253091852491),(983,9298276039463032750258),(984,71335294236807155785498762),(986,12802603372845937917984),(987,1292583126337929242),(989,8412728721890346262685),(991,1035908187906162790),(996,3023201),(997,1089996466230231208),(999,1080944184179867760),(1000,702641815480746012),(1001,1116972981198831736),(1002,222109000056931),(1003,34155733428273785071722518),(1004,8634085138375918829601),(1006,14094033031),(1007,297137347494716231541116469282),(1008,2973999),(1009,2974043),(1012,68916925971635947659427976),(1014,9335079445719749492893),(1015,436892596644823057),(1017,114363102060679),(1018,1139543212648267957),(1019,950357939344203914),(1022,792357796103220073476047437872),(1023,544756488992145071750031548561),(1024,6774948801943641015287354764525582),(1025,8117283551094550700171),(1026,11585118278274758623261),(1027,3449209),(1030,995409880751382670),(1031,11806208973589243494429),(1033,27808651491859996669722653),(1034,132505983885488),(1035,571966081251154743316013768764),(1036,8855491120847081283680),(1038,1121528814205984976),(1040,3579028681705249832974),(1042,1085492868750647441),(1049,8855365002463449587776),(1053,4169401053257620783118),(1059,11843296142911737389103),(1070,8486511167094544711713),(1073,96718677764131256539545629),(1077,626472622171585122908642083016),(1078,1094495670428213395),(1080,8043618172539943247899),(1083,626468692387795519981942587530),(1084,8264843959344669401113),(1085,1135030266232520905),(1089,1058471271456170188),(1091,136349642842136),(1092,11142342353119804121105),(1093,18943669410329915171187442776304508942),(1094,2842927),(1102,8302021236950171861131),(1109,1117024664487215302),(1112,80273610948662),(1114,837749804301860922),(1116,864771402066083904),(1119,927821796849270862),(1121,981864992377716826),(1122,864778549764112448),(1123,1008886590141939808),(1124,7822338331537795268742),(1126,34156139261156903793066016),(1127,995415378242396298),(1128,27808651527870649867649038),(1130,133605831188693),(1131,42041582022542434195056071352195342540),(1132,24181431311140196295327758),(1134,23879015370781403396653070),(1135,1008911880251736097),(1136,1135006073687965820),(1139,1094498968359354514),(1141,76473450488742895968469198),(1142,344403642784541989143871934271339628847118),(1143,1139543211641249949),(1144,1139544861982884049),(1145,9335174022963675136160),(1146,8855085735304879267855),(1147,133055538421906),(1148,139103523578077),(1149,27506087995559712257204238),(1150,1292566082363932698),(1151,127007485812883),(1163,8707921672962785812686),(1173,9335137998015013953709),(1176,1585388571379499040),(1183,1032515441575152628214060523546),(1187,1085497266461343889),(1196,1585335794821455904),(1206,564563830191873523129261367439),(1211,1085494517749383337),(1212,66496823744058005826723980),(1215,130868618297737561342558240),(1218,1080969475833340078),(1223,1121529913448865973),(1230,1139536065151049873),(1231,1116998273186873401),(1232,10552249208591949676558),(1237,15705358442),(1239,1008905284121591904),(1240,2031846),(1245,747788327911460538984306098190),(1248,8855419042361449373723),(1249,1008911880251703329),(1251,11142342363015744405542),(1252,12322934001327489499206),(1253,827018908498896205596313862214),(1254,125358554357964),(1255,279807093454505574191325200401),(1256,2629919),(1257,1117015865776390177),(1258,24181431293125797785845777),(1259,34155069282443883503108113),(1260,10551947470165694996502),(1261,1058459725644046478),(1262,1950141653927059482),(1263,1292568830941724704),(1264,8264979067335235330075),(1265,1094503917638443206),(1266,15302492313),(1267,3383599),(1268,1585320400517603359),(1269,2892063),(1270,1589849285690908694),(1272,8855148803293056737310),(1273,1085495068847743176),(1275,9335174030110165172429),(1277,133605428519114),(1278,125358554357963),(1279,1026937277166174350),(1280,9335079442422691348680),(1281,1026937277300465809),(1282,133605830647955),(1283,309519165923712734181814820878),(1284,11806425149669892284448),(1285,8855419025868775497821),(1286,14206428078128464511811598),(1287,1585329197751148561),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1290,11142315338119512449038),(1291,5111761502069282085085689812615227),(1292,1094477525801844870),(1294,6490925728341436600939762757861424),(1296,109962371203209),(1297,8892357580805170086086),(1298,596757225119548087985425981574),(1299,14508844018487257410519054),(1300,10551974489564368805902),(1302,139104596893867),(1304,1139543212648366288),(1305,1040456872140914830),(1306,981899631557959818),(1307,1139547611231568050),(1308,19647258394216945615552526),(1309,309519165923789306921090285597),(1310,12952387614),(1311,6973580914923319853086),(1312,3514721),(1313,2892097),(1314,1445708812874547232),(1315,8412584594056007590023),(1316,1292586425543950368),(1317,3121473),(1318,3383643),(1319,2398324453952106733582),(1320,1085494517279613073),(1321,3416379),(1322,1040445322906624081),(1323,309519165923766794971609792538),(1324,1134987379708313724),(1325,127007553347786),(1326,62871263855890825760309384),(1327,1139531116141191322),(1329,19647110820272602746191886),(1330,16175046832),(1331,1008889889078911009),(1332,343044507239979073989135101605219794280480),(1333,16644685902),(1334,120960977428627),(1335,3416445),(1336,14315123807345938333762),(1337,72846451628441024945823924),(1338,16644292638),(1339,111225787599529898595065903),(1340,16644571200),(1341,16644833376),(1342,1139547611231699122),(1343,1121521666641600657),(1344,1094504467595583658),(1345,62265288029311899844223009),(1346,3383631),(1347,2892111),(1348,3416411),(1349,114363102470286),(1351,2744607),(1352,1080959577744744497),(1353,1139543210634641553),(1354,1085494517078286505),(1355,896341132625372885811989012527),(1356,9298167939323516395550),(1357,1053963273782313099),(1358,1134992872366907451),(1359,19647110820264355939139598),(1360,9335169527061702992077),(1361,66196252509633430609363084),(1362,16309330130),(1363,14508844000472858901004302),(1364,132505111175335),(1365,23879015370789649801011222),(1367,8855446075509857976462),(1368,3481969),(1369,1135030266030686301),(1370,129206173802669),(1372,3383659),(1373,1040445877024571527),(1375,11806208971939372072977),(1376,34156139382775536758947882),(1377,267427390867211971266286649376),(1378,136352328261805),(1379,1080987069696835665),(1382,9298244509318241452204),(1383,297137347494756763937762803746),(1384,15100788766),(1385,1657386792527667271),(1386,2170465435547780508135207559380998),(1387,990912328639144093),(1388,11142315338119445266446),(1389,15385147569556775731260),(1390,8265127720761850642528),(1391,9298280542513239957673),(1392,1116976274834137143),(1393,113813212414094),(1394,19647221536763092773609498),(1395,9150639005139001606187),(1396,837705268711596057),(1397,990912328639144095),(1398,1085492868750647503),(1400,1711498158918238268),(1401,8264857500385557954656),(1404,3481963),(1405,139104060407989),(1407,3416427),(1408,139102985756733),(1410,1139544860908855483),(1411,851278747542053002),(1412,8855301948225745174700),(1413,14020088508102268911676),(1414,1010265462141132823406800551968),(1415,133605361270938),(1416,13577366650333239574576),(1417,127007486197902),(1418,114363102093451),(1419,139104060407869),(1420,1058469622188753101),(1421,7084252354570109820987),(1422,14094229639),(1423,8892357580805170053259),(1424,15302631633),(1425,8892357580805170077835),(1426,1035943376841785487),(1427,120410617782426),(1428,309519165923789313519502458912),(1429,9187564043226448634056),(1430,15302664396),(1431,115462613680263),(1432,133605360787591),(1433,8523422703179470684310),(1434,104576031414278396255133725),(1435,69823878815972524104728710),(1436,1026942225236975816),(1437,16980476117),(1438,3579082717203525926944),(1439,37222603098597377640277616519279640711),(1440,1139539913039519898),(1441,4169450602747650113553),(1442,626465367804920604102992543777),(1443,1013430326775750810),(1444,14094508182),(1445,648548036309671951),(1446,13356005721448725102634),(1447,9335147007963584798933),(1448,7084252339176946802713),(1449,157786428899360),(1450,436899193714614294),(1451,27808651491856696322809878),(1453,1013430876196315281),(1454,1099011915513651410),(1456,8634067138824709456076),(1457,11806479192865420607517),(1459,1139547611231699154),(1460,13356005721448725102666),(1461,1121528813870252208),(1462,125359426732185),(1464,3579082724898160984081),(1465,3579028655864109285390),(1466,8634116677870720508108),(1467,10551803340134145040406),(1468,9150566911255912357917),(1469,127007687565462),(1470,12765709902292852490266),(1471,76473450448206100000374941),(1472,3579082731498653351962),(1473,1139539913509396685),(1474,936862535235395729),(1476,3579028681705518579744),(1477,3579028655864109285398),(1478,1932106369059119136),(1479,1139535512979595432),(1480,1139547611231527100),(1482,614091710584585833374241325254),(1483,55616491349509745386070151),(1484,111225787599529900205940815),(1485,1058460275534569670),(1486,109412398870107956040917039),(1487,1058460275534078091),(1488,1139547611231715547),(1489,1026937277165740167),(1490,8634058125577939419334),(1491,563003284097794077),(1492,114363102478471),(1493,115462614106247),(1494,9298244509318241714380),(1495,37783101309060161311834191),(1496,128657491878089),(1497,37782510941170765541015584),(1498,309519165923789306371334471709),(1499,136905506963669),(1500,193528878342176),(1501,111225344855148633803726895),(1502,1562802403186180128),(1503,1139547611231781084),(1504,1094495670428459155),(1505,129758143275051),(1506,94904624852840169098043423),(1507,8707921672962785788108),(1508,12323321301549594304543),(1509,12765561280205473407007),(1510,1058466873409683661),(1511,1094495119531794579),(1512,74962256293718157952106630),(1513,29319845686895725909377038),(1514,38884462676264130927647717288361721888),(1515,7121294485151041167390),(1516,1058466323049701515),(1517,123617277192009961460531234),(1518,1139544312227045589),(1519,53199119357155448965939336),(1520,8265006138415116664865),(1521,4612172457219889520669),(1522,309517351944682983435171766286),(1523,8264852999535111446559),(1524,601676641603635984366515249166),(1525,9298244509318241714379),(1526,5050916748228279694518374927663136),(1527,596758131740188882953326665908),(1528,123708816728209),(1529,1121528813870244045),(1530,8707921672960638042284),(1531,3579082717203525926941),(1532,981868287690530839),(1533,41875103907943641509919635093391147024),(1534,343044507118220237439298888728319677956126),(1536,34155069322960886986653713),(1537,37782916774041237999403034),(1538,104576031409769848825667615),(1539,1139540462862344379),(1540,5132046386646391757549858316468368),(1541,127007686975511),(1542,1950094376806318112),(1543,16644694215),(1544,132505111232621),(1545,1292568831210225696),(1546,1139544860908806301),(1547,1121529911972421813),(1548,1139547611231772903),(1549,1022604971449958754996294475818),(1550,13392845157603515949088),(1551,34155991687204313848086545),(1552,15237573604870793191453),(1553,1121528814205984944),(1554,544757697290793403921059741836),(1555,73450951463264431780536494),(1556,9187564045975429071022),(1557,100957333674368742474727496),(1558,1139539913106604205),(1559,15436218384),(1560,1139536064882999453),(1561,9150494881151275843638),(1562,2744641),(1563,11806353092076122865689),(1564,6862999541770848927915),(1566,86446239720617418101612558),(1567,1121529913650503881),(1569,1085495067505336465),(1570,623996742166823858302160109778),(1571,10551785325185745502233),(1572,720663361889706126),(1573,1094504467595583690),(1574,139104530219221),(1575,16309305557),(1577,623994626214580122774450634929),(1578,1040445326933483655),(1579,8892199941622528737425),(1580,133605830910099),(1581,1053962173398212751),(1582,8855364983771751915550),(1583,4612208489316651335712),(1584,100953939995946005991702542),(1585,3579082717203525992480),(1586,133606435250377),(1587,113808983597131),(1588,4787230561152038830617377920876715),(1589,1094503916765421707),(1590,626472924476817994562544238760),(1592,6530584301838933647389),(1593,1135043461982617789),(1594,10604142622),(1595,73450951463264434129682638),(1596,14094483479),(1597,626470506330030860124707995828),(1598,29319845686869884500394006),(1599,716158662817660982),(1600,1085492869623152800),(1601,1139547611231649965),(1602,13355924648408021327914),(1603,1139543212648333516),(1604,1414224295265525810),(1605,136904768422005),(1606,1044962122310992040),(1607,1139544862318362829),(1608,96718677547955176427749399),(1609,103916332540050),(1610,1085496717980852429),(1611,9187564032779745624237),(1612,16711975116),(1613,11806479192865622130720),(1614,9298244509318241714317),(1615,11806479192865622065184),(1616,1139547609687875765),(1617,1032515439619671655611281924127),(1619,1139539913106366621),(1620,7084346957107501006992),(1621,109416937314146673645944930),(1622,136349642924089),(1623,37781330205429360616488985),(1624,309514329630138468605683433504),(1625,129207784546474),(1626,1135039612953878729),(1627,73450582456301171074187318),(1628,130306826453197),(1629,100953939941839588544659470),(1630,2535541388330094307793960826036249),(1631,711652314142883979),(1632,29319808766378283138015261),(1633,9298276025712023183453),(1634,127558852821199),(1636,9187347845151808798750),(1637,711653963477475462),(1638,8855301933380122583070),(1639,6789108968389117878408),(1640,579421832554398342737652990090),(1641,1026934524561440903),(1642,8412701696994047139994),(1643,114363102224523),(1645,309519165923712737481087778833),(1646,37783211917454912755327005),(1647,8265069173412978876431),(1648,9298140911124588765262),(1649,76473745663674069051441309),(1650,4169432588351288246304),(1651,4169450606599229530144),(1652,1035926881885814839),(1653,11806479192865420779552),(1654,117269494144196338226946082),(1656,122407096840658888262115334),(1657,4462655047742850250367179798225035),(1658,3579078213603831447581),(1659,11806208973589042167833),(1660,122105197422654854925770786),(1661,98967590600758),(1663,3579078222949680152605),(1664,11744493598),(1666,10670751790),(1667,125359426871453),(1668,127007687565335),(1669,133606435250389),(1670,932356186829086859),(1671,139102986346675),(1672,120960977551507),(1673,11744575542),(1674,1044962122311000233),(1675,8855364983772758269967),(1676,70730204160228680669446282),(1677,3579082731498653696032),(1678,4169401053257889218574),(1679,124806650757288),(1680,62871485144761566481203340),(1681,869298643206905910),(1682,70427603630808318149271692),(1684,13024518314303406080032),(1685,932325396946477110),(1686,927828394320977935),(1687,5866708692315268587574),(1688,8892195436922919960721),(1689,1026919682631073959),(1690,869296444452053046),(1691,10551947455322220896270),(1692,226505905635360),(1693,136904230830104),(1694,114363102011527),(1695,4543735157975533664551676160458777),(1696,1360178899908419598),(1698,12765556771658043711519),(1699,19647258443765338347929626),(1700,98416425255046),(1702,133605831172274),(1703,133605831172277),(1704,389324404928427096436121632593246706466847),(1705,1094498968963334290),(1706,981872140075745370),(1707,1040455772025503878),(1708,8043645190835213647905),(1709,7748434236364347834515),(1710,1026941125657837718),(1711,1008911879848984609),(1712,123155973406784),(1713,127007083511974),(1714,87421308977176),(1715,127008761307302),(1716,1058472916629209118),(1717,1040455772629483654),(1718,76473561110659443088392348),(1719,1135009371148263485),(1720,264946977058585753522872246294),(1721,15369625702),(1722,96718234826095207838384153),(1723,125358487232654),(1724,127558852665510),(1725,127008760782983),(1726,1139531115805270173),(1728,1139544311152943261),(1729,13577312602188029632529),(1730,62871706577752443885592712),(1732,134156727894235),(1733,1585335794820972573),(1735,7464550728467797728579036809797680),(1736,15436333086),(1737,8855274878243026100282),(1738,7600923336362504347663),(1739,1139547611231748280),(1740,1026944424797135051),(1741,8707655880860848537617),(1742,810742502202261534),(1743,1121529913650462901),(1744,1094503917571063974),(1745,1094503917638443174),(1746,64475265903537215234865257122017591328),(1747,8855491084563197567006),(1748,15436906700),(1749,1860030631871332366),(1750,1058472371571876043),(1751,106390084321065885076029457),(1752,12322906976431257542726),(1753,12322906976431257542670),(1754,8301958174457740894356),(1755,1094501167113879699),(1756,1139547611231781052),(1757,990912328102027403),(1758,1058466873409249419),(1759,61057653761021002545733686),(1760,12987016787981905813536),(1761,1032515443494037368939343216699),(1762,125359426347153),(1763,1139547610761617589),(1764,136355549880488),(1765,16108036281),(1766,792356585627693820366824071199),(1767,1121528812594897041),(1768,13355929156955920621615),(1769,9298140884736309698590),(1770,1121523315976298665),(1771,614090803705735664516096958635),(1772,1012654900665982928595003260938),(1773,707149263868633142),(1774,990912328102273181),(1775,1139539913106628796),(1776,106692315775975040330727453),(1777,1080977166776803382),(1778,8043645190834743615543),(1779,1026942225169875094),(1780,869293696008462390),(1781,1053969871388590215),(1782,8855148803289835233310),(1783,626472924513724994056789401772),(1784,810742502202212376),(1785,1026919682631098536),(1786,927840490828922958),(1787,1008893188151312417),(1788,7464521003396424265348751452274735),(1789,8265123242997524987979),(1790,66497524733845255006347404),(1791,8782530966338704681682979587874833),(1792,12953460851),(1793,225322920576877649162462814222),(1794,1035926881885814886),(1795,981886976972283931),(1797,1094500068474699926),(1798,133606300934298),(1799,279803768724178316658479456278),(1800,11806425149670160719904),(1801,11806208974138932191257),(1802,34156139261156903793131568),(1803,23878056036510077672480790),(1804,2398328957001978265617),(1805,1094496219311980698),(1806,9298194926832661831741),(1807,1121521666239381658),(1808,10551749296938616569873),(1812,122408351372412926619615298),(1813,8265006121922442043416),(1814,121509928083591),(1816,1058466322915647623),(1817,37783396411922745173442592),(1818,1121530463808970936),(1820,1085497267669303441),(1821,1139539912234213546),(1822,1085496716705767594),(1823,1026944420635943057),(1824,7708172341677700124820318760296474),(1825,117570471175457090184601610),(1826,1441249191900184608),(1827,309514329630138465305336471574),(1828,309512515282083774287235506198),(1829,12765583798204147130397),(1830,792352958149339777467081490464),(1831,8523188491806907154567),(1832,1139547611231649980),(1834,5030634339535196795101708847538374),(1835,106394327572154627270377504),(1836,12322861933837510909966),(1837,34155991763773754454695968),(1838,1085491220019667089),(1840,1062978718636040331),(1841,105563720744993),(1843,11585037196439035723823),(1844,15436873824),(1846,68916483177718935928864908),(1847,86441553765684210439553055),(1848,66497856833787026402869393),(1849,37782510941167466200686609),(1851,1121528813870096557),(1852,1121524407836917814),(1854,1002758937318736161087940681743),(1856,1121528812259319953),(1857,10551893420373096783894),(1859,8892357563211104788625),(1860,15369650290),(1861,8855446014478036377647),(1862,111230030706451772110012464),(1863,874058210368691508877979942944),(1866,279807093454708262015361998880),(1867,34156139369260889183739936),(1868,104576695564622343550132250),(1869,76170370064718250629636177),(1871,8855419025868774957083),(1874,5111523776171343925250159546908719),(1876,1059696320886729280101571313679),(1877,16644276252),(1878,76167713706561583562072155),(1879,76472675437228434505547921),(1880,39880734527046500988218038830977089672),(1881,1103507265045233832),(1885,66498483964537087903039633),(1886,76472675473257231524511897),(1887,23878388113937700028153887),(1890,1080962878159519856),(1892,9298212975316300472413),(1895,5050916749743348250800121921994896),(1898,8043645193034236928064),(1899,9335174030110903369933),(1900,32342344752912628957028366),(1901,12765628834200420605963),(1903,15435980854),(1904,1884275),(1905,7600896314764337471503),(1906,510078447871619864547312492592),(1910,1116991675178483767),(1911,106115288629401),(1912,16644784218),(1914,9335151511563211907253),(1915,74962256293718159831400582),(1916,8855491099955487432747),(1917,16913465468),(1918,10551974491763392094230),(1919,15771877406),(1920,129207985717422),(1921,136351924568119),(1922,16644522042),(1924,8855301930079440609313),(1927,711652310518341665),(1928,16644964464),(1929,15436283928),(1930,76471642491624498616574016),(1931,981883686357368922),(1932,711654513232846881),(1933,9150566947541339070491),(1934,9298239962829606887517),(1936,8043708236831480209423),(1940,940910601039015841510602686524),(1941,869295894763380881),(1942,8043649714780571410522),(1945,1121528264248836264),(1947,9298140900131283918875),(1948,72846414748459278496555184),(1951,16644915306),(1952,1117015866649149592),(1954,9298212957725321977899),(1955,1067474072664383642),(1957,7121285486749087408273),(1959,1058470170803527819),(1961,9150593983438795243670),(1962,1040456872476926094),(1967,111527207249060129654824974),(1968,4169432588349073522705),(1971,1581102),(1976,279806791223253364956077490202),(1977,9297870667660967288857),(1978,67706967192906584519057504),(1979,10551803339584254976022),(1980,37783101309046414865981457),(1982,9150233644879191466009),(1983,1414224295265525786),(1985,1094503917369958619),(1986,11585118260681968443421),(1987,279806791223248854758038175773),(1989,18943669410329915909079727572120764447),(1990,1585329197751197713),(1994,4612208489316584226848),(1995,100949475383920686996774982),(1996,13614206068893428342816),(1998,139104530112690),(1999,56825306493165181198278796),(2001,1139531116342124698),(2003,856725237389638869256136818714),(2004,66497856869826268782346380),(2005,74962367019223544285446278),(2007,76473450479738993235148974),(2008,1085496717645291693),(2010,1085496716705276043),(2011,47153494035810483368894497),(2014,76473561092630749182853276),(2016,71335294236807155986841738),(2018,13355924648406880313391),(2020,990912328303599755),(2021,76473524262212790373720271),(2022,8634116679520659046607),(2024,702645114417717281),(2025,8966171583096624423118),(2027,114852565058373786924490781),(2029,76171514199766513923932334),(2030,6862837375893064073265),(2033,954879131560116373),(2035,12765561280206010277919),(2036,37782879758955350617096239),(2037,15436824666),(2043,15436726350),(2046,1035933477612822561),(2048,138555176222744),(2050,16913318012),(2053,15348200029416728420384),(2055,1094490720411484339),(2059,777458686794466667999950790679),(2062,106108173934607),(2063,16108011632),(2065,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f465588251821 0x23ec3dc807715f2 0x229c250845b180a 0x172c4db85c7134a) (w 0x8041e48ef10d9a 0x13dc11981ed030e 0x1b4413f83f509fe 0x1b447d437b862a)) (q (w 0x2bb451184b308b2 0xc541bd896f085a 0x3bc41fa84f709fe 0x1b4413f82010792) (w 0x8cc4d281ed114e 0x10220f6c1870d9a 0x10b42568fcd18ca 0x8ce59082018002))) (q (q (w 0x61e0f6818714c9 0x26c40eb85471e25 0xc562a1859483db 0x14fc4c4437b932e) (w 0x26c436981ed0793 0x10766e187c287eb 0x26cc2dd84498b46 0xfd429f8ba11312)) (q (w 0x265c1bf837b10fa 0x15cc0c389b10da6 0x25021bdc6d104fe 0xbec12c83f59fd2) (w 0xb4c0c386d305de 0x227c7398c2e85df 0x24c048808704b2 0xbbc702831b042e)))) (q (q (q (w 0x17345b386a11366 0x2c8412b8feb1356 0x38b429f898914ca 0x27cc37086191932) (w 0x1b4413f837b0002 0x26c42a186d3132e 0x3ec46344475830e 0x299424c84751c7a)) (q (w 0x2c842a18c990812 0x26c4369899706fe 0x9fc1bd8001030e 0x38b464c44758da2) (w 0x3f9c446876e8a33 0x244049889f04b2 0x205425882d300da 0x335c20c8e3d1672))) (q (q (w 0x2bb428c87bf1646 0x11d427b850b09fe 0x15cc1bd8feb0002 0x265c1bf86d104fe) (w 0xdee0c389b10da6 0x227c12c81cf05ad 0x3fac04880931356 0x12c461789891c7a)) (q (w 0x18429f8cd713f6 0x1b4413f84cf08ce 0x61c4ca89531362 0x326401d837b0da6) (w 0x61c4d886d3132e 0xb5e4cb8c988077 0x158c34182c3051d 0x133c71e84650c9a))))) (q (q (q (q (w 0x96418083f488eb 0x289416982c9001e 0x1a6c18d86e10d0a 0x12c43df850b0d4a) (w 0x133c4cb84ad1752 0xdec209841f1366 0x11d42e689ab081a 0xdfc01d86d305ae)) (q (w 0x61c4d886d104fe 0x1efc04a885c87eb 0x35dc27b850b1a36 0x381435a869b0a8e) (w 0x1864341857905de 0x118c5f5848f1fd6 0x26cc4cb83f508b2 0x26242068413083e))) (q (q (w 0x26ac1bd84cf0a7e 0x1b4c16b84750b9a 0x9fc1bf89b10076 0x36da01dc1870da2) (w 0xb5e47386a501ca 0x2174177c3dd1ff9 0x1b4c256c98907eb 0xf746a8889e8a33)) (q (w 0x2ecc3e689410e8e 0x26cc4c4837f12b2 0x1b4413f8539083e 0x1b4c4d8854306f6) (w 0x3faa2bfc2d3030e 0x1b9c370857f179a 0x173432686830cfa 0x1b4413f851905ae)))) (q (q (q (w 0x32642a3803b06fe 0x26c41bd853f132e 0xa3a28cc6d3030e 0x193431c83e3008e) (w 0x116c0a989ab113e 0xdfc68d8b8108b2 0x265c64c803b12ce 0x141c7f5857909ee)) (q (w 0x14e420f89b30a32 0x26242a186d104fe 0x61c4d8837b0a7e 0x26242a383f50da6) (w 0x1b4c0c389b10a7e 0x14e42958ffc808f 0x26c429f89890a8e 0xfd602386d3030e))) (q (q (w 0x318a171c18705c5 0x14fc4c483a506be 0xdec0238c831366 0x1b4c368827f1362) (w 0x61c1718f1307ea 0x15fe1ee89408a57 0x14fc4c485790a56 0xdec0238c831366)) (q (w 0x1b4c368827f1362 0x141c28c452b830e 0x3faa28cc6d104fe 0x14ae0c385190a56) (w 0x2d5c4d584590ac5 0x14ac44f810d1ae2 0x3c4c28c8feb0af2 0x320c4d983f505c6)))))) (q (q (q (q (q (w 0x9fc29f8989008e 0x259c1bd89b10da2 0x11e36981870076 0x26244b381530fdd) (w 0x14e44128c2f0a7e 0x265c02389b10076 0xc42171c1870da6 0x1e2c2bf8311874a)) (q (w 0xbbc4d985bf0f9a 0x150c2a3841f1e26 0x12dc1bd82e3113e 0x1b4c023853f1312) (w 0x9fc0c389b10a72 0x13bc7f542e38da2 0x14fc29c882505c6 0x26c44cb803b008e))) (q (q (w 0x1b4413f86d3030e 0x166422485b88077 0x11a44d989fb0ae6 0x13044cb8c991742) (w 0xec80f86d312ce 0x26c428382d70b9a 0x2624368827f06fe 0x10746c540478da6)) (q (w 0x165443e85a303da 0x2e8423189b313f6 0xdfc02385431932 0x1b4413f89971362) (w 0x26c429f86d31312 0x61e1ee889e808f 0x3c4c1888941197a 0x16e43e6878b0a8e)))) (q (q (q (w 0x13040238feb0af2 0x26244b3803b203e 0x7b636989b10a7e 0x151c369853f0959) (w 0xcf480742d79362 0x17342ff8b670d3a 0x1ac431f865119ce 0x7b48028bbf1ca2)) (q (w 0x14fc64c898905ae 0x1b4413f89670002 0x26c401d901f06fe 0x7b602386d3132e) (w 0x2d9c34e850b1925 0x26414742e38d62 0x16ec73082570e46 0x2efc2b984931862))) (q (q (w 0x11943288ab50c72 0xdfc1ce82e30b9a 0x1ac40f680471fd6 0x32642a186d104fe) (w 0x7b64d886d3132e 0x7b47288c311ad9 0x1b4c4cb85430a72 0x1b4413f86b1008e)) (q (w 0xf2416b85b71362 0x27620f6c6d31362 0x25040c382ef821a 0x1f343c587470622) (w 0x151c16b85bb1e26 0x26c429f89890af2 0x7b44d980471fd6 0x47c5bd40478da6))))) (q (q (q (q (w 0x9e4642859e830f 0x25a403c883683db 0x21020f6cf2103da 0x37941af83850292) (w 0x1e2c38f83ed0696 0x285c2dd8a9d0f9a 0x2a5a16bc03b1566 0x1c043e08e971572)) (q (w 0x3b944af434b8b76 0x282c76a8ce705be 0xcf412c85ff0696 0x39447de83e30c7e) (w 0x416b86b1177e 0x151c29f803b06fe 0x171c1ee81a30226 0x11c368827f0b96))) (q (q (w 0x86428581868697 0x176c7aa80950122 0x47c0b78218830f 0x141c0698b270242) (w 0x324c7d440d38bb6 0x11646d5437b863e 0x29a402b87c100f2 0xf5c15185bf17f6)) (q (w 0x6c456386af073a 0x5e4401819f04b2 0x1a9c35a810307c6 0x14fc01d8a370d3e) (w 0xdec29783dd0a8e 0x48410c806302ba 0x34c1a58001023e 0x14e40c385db1932)))) (q (q (q (w 0x9fc02381a30226 0x1ff202bc37f0da2 0x7b44dd8a15069a 0x1f043c587691572) (w 0x2b1c35785bf0f9a 0xb420cfc03b06fe 0x19c44da41b183d2 0x18fc55c8ab11ba2)) (q (w 0x16fc5df87c10f8e 0x6c456386af033e 0x14fc01d83e304b2 0xd2c2e585c707ba) (w 0x176c64c80d30002 0x68c0898539030e 0x15c368827f008e 0x1abc74785be83db))) (q (q (w 0x9ac0188089158e 0x96430a82450dd2 0xf8c31f8d1f073a 0x2efc6418e511b02) (w 0xd2c1ee853f0076 0x176c64c80d30002 0x68c0898539030e 0x86421985350d2a)) (q (w 0x9fc02b804703da 0xc444df40318da2 0x1e2c01d814f1cb6 0x16fc3e38ab10f9a) (w 0x97c7268eb0829f 0x1ba42fd83591442 0x29347d3814f0bfe 0x16fc3e687c10f16))))))) (q (q (q (q (q (q (w 0xac409f849f096e 0x7a403380890376 0xf8c12c8295033e 0x14d427b86950062) (w 0xec1bf82190866 0xf742a385430a7e 0x15c000834b0b8e 0x14e40c381ed08fe)) (q (w 0x176c64c80d30b96 0x9fc02381a30226 0x208453440318da2 0x1a7c24f86a7096e) (w 0xe741eb82af00da 0x6740dd80f901be 0x67c0f480670332 0xf7429f803b06fe))) (q (q (w 0x7b423f80010b8e 0x34c1a5815b0b96 0x14e40c385db1932 0x106c02381a30226) (w 0x15c018850b0a6a 0x3a320a7c6d104fe 0x1f1c3c58ab107da 0x2b1c35785bf0f9a)) (q (w 0x37c1ac819903d2 0x365c31f849d073a 0x53c5df8e51146e 0x41ee853f0076) (w 0x3264069834b02b6 0x44c29c81870bb6 0x142c29a85f10346 0x1b4413f80570062)))) (q (q (q (w 0x20fa018c757008e 0x326c1f889bf05d6 0x217c66d881e80af 0x15c1af886110ce) (w 0xb8c72840578076 0x56c6fe86a4829f 0x261418f419f8a16 0x2884013869d017e)) (q (w 0x17d42fe8d570dc2 0x19c0cf88e70a5a 0x150c1bf874d1932 0x416b81e90a8e) (w 0x11c01d86d104fe 0x68c08985470a7e 0x67e1f1803107ba 0x5b4552811f1665))) (q (q (w 0x32320f6c5071aa6 0x1ad43708c39044e 0x6245ae86a51966 0x35ac5b3819f1e02) (w 0x68c08980070a16 0x11c01881ed07c6 0x97e368827f06fe 0x14b42fa86e10c75)) (q (w 0x35cc37d426b91ce 0x97c135819e852b 0xf8c14a8001029e 0x11c0f686d30a72) (w 0xdfc0d181130062 0x32320cfc6d104fe 0xa3c5ae82270dc2 0x3264005850b1966))))) (q (q (q (q (w 0x250a12fcf0104d6 0x97c02b894b1bf2 0x1f343e3878b1562 0x53c0cf8ac70b7e) (w 0x9640f682950002 0x1b4c1ee803107c6 0xec1bf86d104fe 0x14e42a3853f008e)) (q (w 0x3582018c1a30226 0x15e3f3878b1aea 0x40a789930702 0x1b4c12c829512c2) (w 0x215c01d898d0a72 0x7b44b9898b0a8e 0x1b4413f837f008e 0x68c089853f0062))) (q (q (w 0x15c316419f87c6 0x37ec1f1825904f2 0x67c2e3818701a6 0x11c368827f1316) (w 0x215c01d898d0a72 0xc44c38c990a8e 0xc60d181130a7e 0xc42e583e304bd)) (q (w 0x11c1bf86d104fe 0xfa2018c1a30226 0x3a02bc42d1ae6 0x14d20cfc3c70796) (w 0x1a6c34f85f101ca 0x4da12fc6e103db 0x15cc5e9413783e6 0x9ae2b8856d08b2)))) (q (q (q (w 0x11643e089310ad1 0x4fc0d588d90e7a 0x13345cd426b84d6 0xac629f8dc8851f) (w 0x2d0a168c1c70b65 0x2a3c6d942d78c82 0xca40a981ae85c7 0xc4673b83d6835f)) (q (w 0x14fc43286cd1095 0x1a0c3c58e448653 0x5242af863f0f7a 0xd2e1d2858117c6) (w 0x1c821bdc6d104fd 0x368413f43c99bfe 0xcc62bc833087d3 0xfd62ba857714e1))) (q (q (w 0x33ca20eccf31005 0x107e0ae88030a4e 0x3264224cb9104fd 0x3c3c42d806b0da2) (w 0x41bd447f9096 0xd6431f8e14895b 0x2a0c16f8001177e 0x1854430827f1b2e)) (q (w 0x3c4c035803b0da2 0xf8c424884b1e1e 0xe7425085571e1e 0x11fc1e983d11be2) (w 0xf9c71583e117c2 0xcaa23fc8571e1e 0x217c1398c3f0b96 0x9fc16f88170eee)))))) (q (q (q (q (q (w 0x1ac01d86d110c2 0x2f8442483a51e26 0x11fc43383e107c6 0x3c3c1f3884b10b6) (w 0x119c64c432b90ae 0x1ac5198b131aca 0x234425885b1e26 0x2b8c0338d2088ff)) (q (w 0x108c5c244ef89a2 0x214a28cca030832 0x299c787832b08fe 0x224269432b90ae) (w 0x35946ae81bb0a12 0x31ac1bd447f90b6 0x218422b8acc86f7 0xb4c16f805f017e))) (q (q (w 0x217c00288671fd2 0x166c207841c80bf 0x21402e837b00be 0x21241f08be108fe) (w 0xcac42a816107c6 0x299c7878e2b1096 0x17e42b81bd07ce 0x5a40918e0b0305)) (q (w 0x212c42d80050016 0x7c230437b87ba 0x2cc42198c990a6a 0xc542b4886d09a6) (w 0x21940c1850710b6 0x7e789884b0d9a 0x7a0c1cd4d04fd 0x210c5f38df706f6)))) (q (q (q (w 0x6f402f884f07ba 0xdee651827e803f 0x241a22bc32910ad 0x25ba23fc82700ee) (w 0x2642269c83d00ee 0x149e453883d039e 0x3202295c58f11ad 0xf74450455f91f2)) (q (w 0x15de2f08eb28ae3 0x15b22bfc10d0651 0x263c2e4458f8b1e 0x9fa2d1c60d1fb6) (w 0x1d341a945d18d4a 0x17861ee888e86a7 0x1fb22fec6b91de9 0x2d6c5964619879e))) (q (q (w 0x192663b827e8c4b 0x197e1ec85cb17e9 0x37da330ca3704fd 0x2efa331c1bd18ae) (w 0x36dc13f46758002 0x19ee1b18b628cef 0x240a295c5a10a55 0x17c42746818da2)) (q (w 0xb4403b82e280bf 0x208c0e4881e85c7 0x77c0e688428d43 0xd441c446a18d42) (w 0x1aa647a896a8d4b 0xbe435cc3dd1a59 0x1b66540827e8d77 0x25a44b881e105ad))))) (q (q (q (q (w 0x1aa4417896110a6 0x14fc2a38da31b2e 0x974132830105fe 0x1a7a0f0c2d304d2) (w 0x19c1e381a10672 0x21d42b9850703f2 0x25646c585bb12be 0x72c1ee889684bb)) (q (w 0x172c6cf42d790a6 0x1fe4520825c8603 0xc042fe8d8f12e2 0xc2c4b5896105ae) (w 0x38d42ff82b11932 0xdcc35a898f0a8e 0x3fdc53581e11bea 0x1aec16982b512ca))) (q (q (w 0x9761ee8a9883c3 0xc2e7718b9d1141 0x171c18580d316c1 0x9742838d4f182e) (w 0x9762b983010b6e 0x16e412e83dd1151 0x1fc43fc8ab91482 0x17fc04184c11b1e)) (q (w 0x114c114861d0602 0xf74451425d931e 0x78404182d304ba 0xc143068c2e84bb) (w 0x97418085fc8617 0x263c229830b0c3a 0x97611481e100f2 0x20c12e81130029)))) (q (q (q (w 0xf7453a425d83c2 0x1aa61ee889a8673 0xc2c4c782290562 0x1e412e8339131e) (w 0x367212ec1e10106 0x97435c82ff07ba 0x78635d81e10106 0x7860f08e0104fd)) (q (w 0x9fa12ec50704fd 0x1ad413f42b18636 0xc6e34e827e8617 0x9fa19cc69b04fd) (w 0x1a8c13f45078d3e 0x172e2e5827e8d37 0x172234eca1904fd 0x1a5413f45c98d12))) (q (q (w 0x143e344850e8d2b 0x9fa34fc6b104fd 0x13fc13f46a38d6e 0x1416282827e89ff) (w 0x9fa286c50d04fd 0x1a24191450b8a16 0xc8634483208647 0x9fa358c6b304fd)) (q (w 0x2c3c13f431d863a 0x173e34485ce8d67 0x9fa2c8c59104fd 0x2f7413f46b5977e) (w 0x1ae65a7827e8d6f 0x9fa35dcc4504fd 0x278c13f46db989a 0x1bce46a827e8dcf)))))))) (q (q (q (q (q (q (q (w 0x9fa380cbb704fd 0x312c13f470f987e 0x1cae5d0827e8e47 0x1b0a3a4cbcf04fd) (w 0x2e5413f46c38d12 0x1d46627827e8e9b 0x9fa3b3cd0b04fd 0x354c13f476b90da)) (q (w 0x1dce6a7827e8edf 0x9fa31dc63b04fd 0x32dc13f43198632 0x1e7653e827e8f1b) (w 0x9fa3cfc7af04fd 0x36e413f47a19b12 0x1fae3448ade8f5f 0x9fa3f6cd9704fd))) (q (q (w 0xe4413f47f9982e 0x1ff6473827e8723 0x9fa404ce0d04fd 0x394413f48159c16) (w 0x2086671827e903f 0x9fa41bcc2704fd 0x2f0413f48419832 0x1f2e34487ca9093)) (q (w 0x9fa42dcb5d04fd 0x3e7413f485d9f06 0x21d63448aa090db 0x9fa43ecfab04fd) (w 0x1a241aa488d940a 0x6000827e86ab 0x9fa452cfd304fd 0x1cd413f48ad93f6)))) (q (q (q (w 0x23565b3827e8e6b 0x9fa101c20304fd 0x263c13f48d79b46 0x1a5e34b827e91cb) (w 0x9fa360c6890d81 0x1a2447b48e7927e 0x140e281827e8d13 0x9fa3a9c75304fd)) (q (w 0xf0413f48f59906 0x23de70d827e8783 0x9fa498cd8104fd 0x316413f493f98da) (w 0x26004827e9283 0x9fa4a4cbe904fd 0x196413f42338466 0x53e0a7827e8cb3))) (q (q (w 0x9fa2d3c5a704fd 0x80413f496598ca 0x7b60f6827e8403 0x9fa0c4c18904fd) (w 0x92c13f4187830e 0x6ce0d9827e8497 0x9fa4b3cfcb04fd 0x97c13f40d381a6)) (q (w 0x2616598827e84bf 0x9fa2fec5fd04fd 0x19d413f465f8cbe 0x9fe180827e8ceb) (w 0x2a8a180c5510a95 0x1f8c315454b83e6 0x18ae5bc89908aa3 0x2a1400c843b1b61))))) (q (q (q (q (w 0x16f432087c11d2e 0x242448a89131236 0x2414457890b120e 0x11ea3f1c6cf0da2) (w 0x39041c3447b84ba 0x261e0a485810756 0x26261e882a319f5 0x1bd24c7c4f71809)) (q (w 0x5fc0ce499794de 0x2b3c337417f81ba 0x197430946718ce2 0xcae0f1832a8c27) (w 0x1a024ccc4c11711 0x1b4448a46818656 0x24547cb8906934b 0x39c469a49a99226))) (q (q (w 0xc2431c49b3879e 0x26e61ee89028613 0xc2448949bb911e 0x52472586f70d26) (w 0x12642b985971212 0x322431c4309891a 0x28ec62f89130d1a 0x1304184891b0756)) (q (w 0x1c7c5268915120e 0x1f343e0881d14b6 0x242c0eb85bb1dc2 0x14fc4258499091a) (w 0x24041aa85471932 0x21bc4878b210ae6 0x278e1ec89028613 0x364431c25910c6)))) (q (q (q (w 0x244c7eb89e293df 0x3b8440e891513de 0x326424c8b211236 0x29bc3e6878b121e) (w 0x212c0eb85bb0f86 0x242c2b9886f0a8e 0xadc64249ef8a7e 0x10ec34783e30732)) (q (w 0x2cd400c8d1b111e 0x244c4d48cbb08b6 0x29345428905115e 0x1b3c2dd87c11572) (w 0x6648a89070982 0x9cc126801713c5 0x195431c82590f96 0x2454483801901b2))) (q (q (w 0x3b84367881d14b6 0x27bc2cb8dc71212 0x16ec3e6878b0ed2 0x1264246890b03ae) (w 0x151c64c853f1096 0x21bc4878b210ae6 0x2fb477040178666 0x3b8206cc3b50b12)) (q (w 0x32e4370852d0bea 0x1c9c2e487050e06 0x3b82126c90f1932 0x2454383890714b6) (w 0x195c24a848f0df2 0x1b841cd8ee0856f 0xf0c67d82b70dfe 0x22c41ec8903049a)))))) (q (q (q (q (q (w 0x242c12c8a6d1f92 0x243c64c8ca10a7e 0xade3188914849b 0x240c59e8e1105a6) (w 0x1f343c5839d0776 0x296c00c43998b76 0x194432b8495091e 0x15ec77083990e0a)) (q (w 0x96400b824d1212 0x75c4878c9907be 0x151c425853f1216 0x54481401790de) (w 0x326448a80d90c62 0x5c48d8ee1121e 0x212c29f890b03ae 0x1e2c431886f0a8e))) (q (q (w 0x5c48d8d8b0f9a 0x14fc425890b03ae 0xd541ef886f0a8e 0x195c6148ee0802f) (w 0x6648d83550b92 0x290452f83f9120d 0x351c3c48909027e 0x245416f8e1119ea)) (q (w 0x21bc1d181dd0032 0x5c371891b1202 0x14fc1aa401984b2 0x641ccc90b049b) (w 0x103429f86c28033 0x524754439b8826 0xfe468e89091482 0x241c22c8469122a)))) (q (q (q (w 0x38ec31c82a91462 0x1bfc1ea82a30dc2 0x19441f38afb0e0a 0x21bc1d181dd06aa) (w 0xb7c15b42a39202 0x15cc5fb8ee105a6 0xe6c48583550546 0xe8c48782590032)) (q (w 0x246c00b890110de 0xa8e00b83088033 0xf8c4848cc1111d 0xf54616845908d2) (w 0x24041518afb0e0a 0x242c32883e7002e 0xa8e437890f0736 0x195c3828e770689))) (q (q (w 0x2fc3f788268613 0x17dc66282cf120e 0x33ec15382ad0dc2 0x375457d87050dfe) (w 0x17d2153c3e3111e 0x296c296890700e6 0x18fc24a848f1972 0x5041848915054e)) (q (w 0x375444782070072 0x242477083e30c8e 0xf9c48085730af6 0x16dc15185c9081a) (w 0xd542a3886f03ba 0x49c77e4073802e 0x1cec1f68d010282 0x16ec3e6878b0e8e))))) (q (q (q (q (w 0xd542a3884b00e6 0x240443783a303ba 0x246c00c8399002e 0x243c64c83548033) (w 0x2c2c0a3875a80e7 0xe0c1c282df05ca 0x1a3448a871f14de 0x3643e687c30d56)) (q (w 0xd546c58c5f04aa 0x7742c48ba70d7e 0x240443783a3121a 0xe640398019002e) (w 0x3662068f408033 0x2ae460d8b011ba1 0x4fc7a38704824f 0x1a441c18389073a))) (q (q (w 0x1f343e0871f024e 0xa54371890707f2 0x243c2c983db04b2 0x244c3678ee11202) (w 0x37846c541278b92 0x49c48d81478756 0x6448180171202 0x21bc126890b03ae)) (q (w 0x150c29c890f1932 0x3f6a093c91306aa 0xa8e1fe863105ea 0x3d546b382cf0529) (w 0x49c4848f87120e 0x244c2e482a3122a 0x242c0eb80171202 0x243c64c886f049a)))) (q (q (q (w 0x6448183550a72 0x1cb2093c6cf1dc2 0x1c7c52683891786 0x1a4c2dd87cd0f82) (w 0xa8e0a48cff0af6 0xf6c15180511211 0x240c00b89010ca2 0x93448581d70032)) (q (w 0x243c1aa8c9910de 0x3e142f04127824e 0x1f3462f871f0d1a 0x246c1d58d8b0b12) (w 0x240443781d7024e 0x242c00c8903002e 0x7142f04017849a 0x49e2a383548033))) (q (q (w 0x209a00bc0171096 0x541ff42a3933a 0x124464c8332854f 0x5ac487819d055b) (w 0xab40cc4309802e 0x147418483bd1fc6 0x5ac4878ddd15ae 0x150c1aa42ad802e)) (q (w 0x5c48782ad0b2a 0x127461242ad824e 0x14e42d487051942 0x243c1aa83c51932) (w 0xf244134309802e 0x240c48288af121a 0x302c458433387b2 0x67409f81670352))))))) (q (q (q (q (q (q (w 0xa0c344833300ce 0x1f343a38ee1002e 0x246c1aa8c9912b2 0x93448582ad1212) (w 0x2a444814283921e 0x11fc3f580a70512 0x209c67d817d0fc6 0x19c034881d14b6)) (q (w 0x164248849d092e 0x15e400b8283184a 0x25643e687291dc2 0xd5429c890f1932) (w 0x212c0e583091236 0x93448582ad1212 0x38446df825880b3 0x2fb468d891508b2))) (q (q (w 0x3e5437a89030d16 0x3b842bc839d0772 0x29bc3e6878b06aa 0x17ea034c9590f86) (w 0xb4c41382351a4a 0xaec44482bf0836 0x96413980830f32 0x13043f182890c72)) (q (w 0x2cac52d8915120e 0x2c8424c848d0936 0x32642a1806900b2 0x3b841aa8769150a) (w 0x15e44ac87cd0f82 0x212c0e583091236 0x243c1568909024e 0x223c126890b002e)))) (q (q (q (w 0x13dc690853480b3 0x3f9c036847f020e 0x242452d8a1113b2 0x32642cc848d0936) (w 0x1f043a38a4d0a8e 0x242c00b85bb0f9a 0x164480888f049a 0x1664878b210ae6)) (q (w 0x212c4818379054d 0x3b82034c1cb03a2 0xd452e405980b2 0x6541e38d231bd2) (w 0x1a44258903104e 0x1640e581d1039e 0x223c126890b002e 0x1661aa890f1642))) (q (q (w 0x1a616982e5056d 0x13b2093cdff13c5 0x2d8420c8537190e 0x22b4226825d0916) (w 0x13840e3882682fb 0x243c59685410652 0x1c1424a89cc832b 0x212c1e7890f0a76)) (q (w 0x7140e5890310de 0x223c0ca890b08ee 0x72c0f189ba832b 0xa0c47c890a8507) (w 0x242a144c90f1096 0x7740ec82a38546 0x70415141d9921e 0x240c2f0890f038a))))) (q (q (q (q (w 0x76614481c183b2 0x6ec060805d0135 0x243c2a28c308547 0xade3658910855b) (w 0xa240ec82ad10dd 0x1940ca8a5c83b3 0x26cc69a8de9026a 0x240c1e782a706e2)) (q (w 0x26740ec81bd08ee 0x25e44584195921e 0x2bc042808918fe 0x122144cc49015f) (w 0xa264878289031a 0x26c67d82650279 0x68440183d107a6 0xa2605780bf0512))) (q (q (w 0x26c0dd818f0091 0x243c057828900ba 0x1c0c1328340815f 0x62c0c7809b027a) (w 0x31c06082a300ba 0x22c2057c0af07ba 0x2140448c7f05ce 0x33ea057c90f015e)) (q (w 0xd463f8eaf1d7a 0x6f40ca80af0066 0x70443740af83b2 0x189448540af815e) (w 0x21bc0ea81d71206 0x2bc42581d9121e 0x1ae442d82b6832b 0x169412689190a3a)))) (q (q (q (w 0x2fc453f84e71cba 0xf7448181e31216 0x212c0ec81bd121e 0x240a0e0c195015e) (w 0x72c0e4890b0c32 0x212c0ca81c1111e 0x2be0de890f015e 0xa9c5b681391b69)) (q (w 0x73c1e7884b1216 0x243c44784f9038e 0xf740578827037a 0x7940ef8488832b) (w 0x2bc41381951206 0x7062a0890a832b 0x21bc0e981db0911 0x2be0578827032a))) (q (q (w 0x6643780191215 0x21bc00c81bf0815 0x102a00cc3dd111e 0x240c0ee890b03aa) (w 0x279200cc86f0032 0x376c0604195921e 0x11da0e9c019037a 0xffc45889030232)) (q (w 0x6f40c8818b01ee 0x65208cc01900ba 0xf1c6f4418b892e 0x11dc401809a832b) (w 0x2c8405c81951206 0x640de890f027a 0x6560de8c488173 0x106448984951f81)))))) (q (q (q (q (q (w 0xf8c2bc844d0e1a 0x5740b08909146a 0xf8448083a5032a 0x37a448a890308ee) (w 0x3fc07e8a03104a 0xb4c71f890b0172 0x74c25b818b017e 0x2bc48d81bd121e)) (q (w 0x22445840b98032 0x1044894195810a 0x14d43a6890909ee 0x1ea41aa861b115a) (w 0xa40128271089e 0x2bc48d890f004e 0x241c48584b700da 0x240c1ff80191a46))) (q (q (w 0x30ca014c1bd08ee 0x24242bc815314ae 0x22c4026804f0ade 0x63448089190052) (w 0x3d2c2a3839d0326 0x223c23b890307fe 0x20944838915032a 0x246c07f80f71406)) (q (w 0x242c05c80b5015e 0x243c0de80191c7e 0x38c01288b08053 0xa4736813d0096) (w 0x640de890f0316 0x333c45840298172 0x6f409e80250032 0x16447b40418172)))) (q (q (q (w 0x21c027804b0332 0x6f4020808500ba 0x11da020c0b90032 0x2d66f489030a82) (w 0x3240338b6d0231 0xa400c81bd121e 0x3dc0ca80b50082 0x6405c804101fa)) (q (w 0x348c3f481a08053 0x243c1b883751bd2 0x10609c8019037a 0x2fc06088251611) (w 0x8040468676816b 0x56c4b6854b0332 0x11dc1f180b5032a 0x1b240208903158a))) (q (q (w 0x151c4f2891900ce 0x6f448785410a76 0xa409c81330032 0x3dc00081988053) (w 0x11dc08d8195102a 0x243c69186c91206 0xaca020c019037a 0x3dc20c88b1009a)) (q (w 0x6f4487819701fe 0x234020404d8032 0x348c020c90308ee 0x13648c8019009a) (w 0x3f47cf83c70081 0x246400c804d19f6 0x348c09d83fe8083 0x10463f84771206))))) (q (q (q (q (w 0xcc01b8019037a 0xa405580b1006a 0x644878e3f0a8e 0x243c71f80188083) (w 0x11dc63f8c48809b 0x640de8d231206 0x10401480350066 0x161c04d40ab809a)) (q (w 0x6f463f81bb025e 0x10401480330032 0x6f402c80338156 0x1064501880c80b3) (w 0x10402c80010a76 0xdc48780190b2a 0x37a41ff40418052 0x640de80fd026a))) (q (q (w 0x2dc69a83fe80b3 0x16402081a100ca 0x2ac01984771206 0x640de8029009a) (w 0x223c0e781c08053 0xce014882707ba 0xcc48181e50381 0x1e8a014c029104e)) (q (w 0x1eea019c64108b6 0xc342834041921e 0x1664878dc4809b 0x77c4dc40198032) (w 0x212c41381c7111e 0x242a00cc0190052 0xa442580190506 0x240c1b180cc8033)))) (q (q (q (w 0x240c1b18c9a8053 0x7f4288409b8032 0x1bb436f40ab9a0e 0x202c48d855b0c4e) (w 0x17fc60a87bd0fce 0x17ec2e386951bfe 0x25c0138d7b11c6 0x142c47d88b11202)) (q (w 0x2414457890d09ee 0x2452013c06d0032 0x2a7c16982eb1e72 0x24240138535020e) (w 0x223c22c8d9908ce 0x1b43dd8a5b1226 0x14dc7aa84cd1736 0xd8c5968d070a7a))) (q (q (w 0xd5460780ab1206 0x209c00c890f1362 0x58a013c91900b2 0x24540cc88e301e2) (w 0x31fc640849707c6 0x243c0f580410242 0x318205ac1070032 0x123c32680a5115a)) (q (w 0x1e9c26f8683025a 0x1d0c48a82d30e5e 0x16cc07a8a9f0e82 0xd8c05a888f08fe) (w 0x16441380191206 0x93401389071096 0x14f44878d07165a 0xb8c2f040a5820e))))))))) (q (q (q (q (q (q (q (q (w 0x1d3445689131212 0x171464084b713fa 0x14d408380a503fa 0x241c4258059104e) (w 0x341c4d8824d004e 0x29629b853d121e 0x244c05ac0790e6d 0xf8c3a688e31522)) (q (w 0x320448084b71206 0x7ac1f0804107ba 0x40a05cc827121e 0x24043c98199077a) (w 0x236447d8a89027e 0x244c65d845b0f4a 0x137c2e184970e9a 0x9344838019096e))) (q (q (w 0x243c6838b2d1362 0x145a078c5370a7a 0x13141758cbb186a 0x6448789150e9a) (w 0x12fc25540f5920e 0x42c3d5801b1976 0x2afc70c8dff0f02 0x24041ef88e305ba)) (q (w 0x2434489845b11f6 0x241c00c8905115e 0x1a0c1608ca88207 0xfa43268cb31552) (w 0xd8c07a81030b96 0x3c42e281fd1206 0x212c02c882708fe 0x246436589b1004e)))) (q (q (q (w 0x14f44878d07165a 0x974484850b09ee 0x223a078c24d014a 0x97448480f10172) (w 0x9c4838059014a 0x243c68389b1049a 0xe741f640a58a7a 0x67405cc90306c6)) (q (w 0x10463f849707ba 0x238a020c01903d6 0x284448083df024e 0x1e2c3a38041111e) (w 0x22bc48684ab0f56 0x1644138019120a 0x14f44878d07165a 0x2944d884330836))) (q (q (w 0x106013890708b6 0x7ac078cc7f0375 0x1de0368077111e 0x24243b58a9b1161) (w 0x341c12689130082 0x14c403b852d121e 0x241c4d880a50866 0x10602c8827004e)) (q (w 0xd8c6cd85ff183d 0xb0468a89151206 0x26241c88bef079e 0x32cc49886510e0a) (w 0x1042e58b190d76 0x14f429b80a50a5a 0x243c4d88b2d1a0e 0x241c02c88270032))))) (q (q (q (q (w 0x238a013c24d004e 0xd5400040419a02 0x14fc2a0802680b3 0x1c0c1c5831e804f) (w 0xec78240779a1e 0xdc41ba800c814b 0x3d608e88c6801b 0x2cda057c6d1015d)) (q (w 0x111c6b14103800a 0x49e22a80c08233 0x62097c11f15e5 0x78c43c41338da2) (w 0x58c5a8893c82c7 0x3c6444d416380be 0x64e2c78b448317 0x165c0cac1891361))) (q (q (w 0x39440a41c1921e 0x3963b78183111a 0x974593890f1b51 0x32e41c98b2683a7) (w 0x14fc59685910b1a 0x75e3a8818304ba 0x3940c186970f41 0x97470f41d9921e)) (q (w 0x37a410341db921e 0x8c23f80c10186 0x41c0368535165e 0x223c00c81a90356) (w 0x16ec3e081710e7a 0x1e34249849b0a8e 0x4fc0b581750b6a 0x97400c859103b6)))) (q (q (q (w 0x16dc48780e50ee6 0x379a011c6f30ae6 0x16ec2cb87cd13ba 0x223c0eb890b0046) (w 0x39412e801902e2 0x74a011c573121e 0x202458e802d0bf2 0x75e12e890f102a)) (q (w 0x22c41ef810303a5 0xc7412e8b2703ae 0x1bcc48780e50306 0x40c09f80228207) (w 0x130463e402383b2 0x207448d89150b12 0x642db85550d6a 0x19ec4814103911e))) (q (q (w 0x1c120e9c01907b2 0x74c48d8c070172 0x640d4873d0f02 0x474081890b0a7e) (w 0x17342198535020e 0x118c234848b120e 0x8c20684131972 0x21bc2b6813f115a)) (q (w 0x974575888f15ae 0x2aec25b8b8a8173 0x15b409f85cb16c2 0x321c6c5891a8207) (w 0x1f5c39e89150f82 0xf7c48388e31d06 0x41c08185cd08de 0x261445680230032)))))) (q (q (q (q (q (w 0x2bac4478ad710de 0x2e4596890b04ba 0x182446e40b9921e 0x106c48383df11c6) (w 0x223c05c8535165e 0x22b422c801915d6 0x2e612e856d027e 0x12dc260861f1229)) (q (w 0x18bc4858c991712 0x241c2e6885d08d2 0x2cbc20d842b0866 0x97448780190a6a) (w 0x74e45684590046 0x22b448783e91b59 0x9740e9802d163a 0x241c40e8738805b))) (q (q (w 0x40c55d8cb901b2 0x2e2c25b802d0b9a 0x9c39e890b0f82 0x48444781770352) (w 0x2e40e98107023a 0x8c00c8007130a 0xb612e856d027e 0x1b7a05cc6d70e9d)) (q (w 0x201c25286270cd6 0x1e043c28a851572 0x242c2a08363101e 0x245405c89191332) (w 0xc1ed867d1206 0x182403e808111c6 0x244c46e85e30be2 0x118c2348907086a)))) (q (q (q (w 0x14944fe84191972 0x141c20d84470d4e 0x2404447853510de 0x5b4071876b01d2) (w 0xb445880cb1092 0x15b422c813f00a6 0x6448288af115a 0x8c2e3825d121e)) (q (w 0xe14353804c8007 0x6448083ab18be 0x18241e6402d9236 0x6420d883b009b) (w 0x223c63e8c79120e 0x23dc09f802d02e2 0x16542c9840910de 0x1c7c260857304ba))) (q (q (w 0x180448583f90f9a 0x64483890f0006 0x86458e8dea80a7 0xec447140b982ea) (w 0xf643cd83e31206 0x11640028c2b0246 0x178c05c86b308f6 0x16d40e085cd01ce)) (q (w 0x8c457890d0302 0x1f343c584c10a46 0x242c1fc87c1150a 0x10dc00c89070c02) (w 0x150c48c854508a6 0xc029840d1bce 0x244a05cc90f04ba 0x1acc22c8b69032a))))) (q (q (q (q (w 0x21bc2cd816b1236 0x2ae401185c70172 0x180448583f90f82 0xc2068019120e) (w 0x2e60298543121e 0x2da44d885cb1225 0x40e48a85c71236 0x18b444782791a09)) (q (w 0x70443789131eee 0x8c2e381030b36 0x1f0455c87cd0e8e 0x241c300890b07f2) (w 0x151442585430032 0x14c2068de7020e 0x2404487825d0006 0x223a05cc9150172))) (q (q (w 0x23dc09f8c7d036a 0x379c08380b908b2 0x24542608053081a 0x242c2b9825d0032) (w 0x241c48780030c02 0x2994638890280a7 0x15cc0b083dd10de 0x243c00186011216)) (q (w 0x165c016886e8173 0x6a40838de70b32 0x97409f80b9111e 0x16ec3e6871f0e8e) (w 0x6448786011216 0xb648080030ae6 0x166c621809b1235 0x2ddc0af886f104e)))) (q (q (q (w 0x145a04dc5730032 0xf74532890305a6 0x32644f2809b111e 0x1acc593810708b2) (w 0x24040168809102a 0x1d1c3c58b2104ba 0x180448585bb0f9a 0xc2b98019121e)) (q (w 0xa2016c053120e 0x6b401f88271886 0x41c42581a902be 0x202440a8c9913ca) (w 0x243422c8565091a 0x1e2c5908905115e 0x16ec3e687330e8e 0x6448786011216))) (q (q (w 0x223c48380030ae6 0xa6029802d07c2 0x23dc09f804d0355 0xb41f0888f0052) (w 0x242c2dd87cd0e8e 0x15cc00c890f0c02 0x47c4d040298006 0x11c440a8219020e)) (q (w 0x1f343a380230aca 0x243c300890b0b76 0xa400185730032 0x223a016c98500da) (w 0x2c540d5821902da 0x261401686b3027e 0x2c84011825700da 0x242c2dd87cd0e8e))))))) (q (q (q (q (q (q (w 0x15cc00c890f0c02 0xd52001c0290006 0x172448a86eb1fb6 0xa64fb88748047) (w 0xa7c12d832d076d 0x2eec5048e111cb6 0x2ac43e6878b0982 0x278c016c3f90f8e)) (q (w 0xa5402885c8809b 0x246c0398413121e 0x1ec2028cee10d9e 0x11a43288dbd194e) (w 0x4fc5b940538b52 0x35f466a888f0c12 0x240a04dc90f0032 0xe741e783f90a42))) (q (q (w 0x123c40e8705122a 0x2e62d480190916 0x130448a86571851 0x14c2e480b90136) (w 0x5c7708051120e 0x1cc206824d1216 0x1461aa891b11c6 0x1e42df8a871975)) (q (w 0x178c14a89070986 0x238c00c85c91dc2 0x12dc2e0891480a7 0x1e2452085bf0b62) (w 0xf3c48182dd07de 0x2bec3828cfb073a 0x16a400c8651194e 0x246c471841300a6)))) (q (q (q (w 0x195c40e8ee080a7 0x93448584c1122a 0x3b8204dc4b700e6 0x1724081c6cf052a) (w 0x1cc209846502bf 0x5c452d8ede82e3 0xd5425b809b120e 0x2e6c2e4409b9236)) (q (w 0x104c5018103085a 0x2e43d841039dc2 0x16a44718651194e 0x399c1ce87928173) (w 0x116c64286910d1e 0x107c05c89130dc6 0x241c7378c7503d2 0x1c7c5268ab90206))) (q (q (w 0x1f343e08ee10e8e 0x209c033809b0b7e 0x24241aa854700a6 0x243c00c890100a2) (w 0x16a4471824d1216 0x14603980171236 0x64457890d0099 0x57c483404d86fe)) (q (w 0x104c5bf8915009a 0x242c471890f081a 0x1c143288181049a 0x5c2d48051078a) (w 0x19e2026c0731236 0x1f343e080790ed2 0x12dc27185bf104e 0x193448382d3103a))))) (q (q (q (q (w 0x39e40118bf30c62 0x9344858019122a 0xd5402688e300e6 0xaa2011cee10d9e) (w 0x8d415c805184e6 0xb4c67285ff0bf6 0x1f343b484c111c6 0x17ea029c01907f2)) (q (w 0x240c5108e5b0bfe 0x18240f483dd017e 0x1304250801900da 0x348c0fc82a68137) (w 0x372c30a8e5b1206 0x2e633480190bfe 0x17ec11a8051057d 0x238c20680530136))) (q (q (w 0x641fc87cd0ed2 0x7a40784051892e 0x10cc254806d0c12 0x2e4028841b0a62) (w 0x238c039801709e2 0x19a41aa85471dc2 0x1f0454284c10942 0x8c126890b07f2)) (q (w 0x28842fd40518032 0x322029cd210182 0x106c2fd82c71442 0x14e029806d1076) (w 0x223c30482df04a1 0x14c0fc81e91206 0x22bc48680670172 0x1304250840d120a)))) (q (q (q (w 0x14e00c83f90f9a 0xf402d851503cd 0x2a472c84410c8a 0xb845a18079014e) (w 0x14402988271ec2 0x1da43948a851562 0xfe43e687c10f8e 0x5c0c080190982)) (q (w 0x1cc240824d1216 0x151c36b804d11c6 0xf6770802306aa 0x17fc3b48d411af1) (w 0x16c47b082e10f9a 0x3d54081806d104e 0x934485890f0032 0x3b8447180730826))) (q (q (w 0x1fac64640518046 0x2e6453b85ff1206 0x1f1c48985c91562 0x241c26083f9007a) (w 0x64770802300a2 0x1bac471824d1216 0x18c2011c355009a 0xf7c011403d85ee)) (q (w 0x245401e8826809b 0x14648384c10986 0x1a4c5698b010709 0x1f3438f85611332) (w 0x1f1c55887c1149a 0xe747bf405387f2 0x244c32887050c72 0x246c029845908b6)))))) (q (q (q (q (q (w 0x24342b9857907ea 0x1f3438f8901120a 0xa02029c01907f2 0x1a4c1c283890532) (w 0x1d740298fe70dee 0x1c7c526870b0e2a 0x2e2c3e687c10212 0xf448a84c107f2)) (q (w 0x241c23f808100fa 0x2414457806d1eaa 0x54c209890f0032 0x24042a3884b1dc2) (w 0x1cc15a888f009a 0x14e011824d1216 0x241c413808f1ea9 0x3b5c48a84c10992))) (q (q (w 0x12dc3e089591236 0x14c5088b730e7a 0x243c00c81531dc2 0x1cc209824d1216) (w 0x134480888f0046 0x12dc2ec805080a7 0xbd464f890280a3 0xa4318891b05a6)) (q (w 0x1cc00b85990032 0x327c68940298046 0xf6c011405b8032 0x17fc64586f08137) (w 0x1f1c5588b990c82 0x127a053c7c314de 0x10c234868d15e2 0x19c053890d1226)))) (q (q (q (w 0xba41758359104e 0x240c67b83a51936 0xad448d805b0136 0x5c2cc85471096) (w 0x241c3e18a6f0e3e 0x1e2c01489150bb2 0x8c02885bf0f9a 0x934485801900e6)) (q (w 0x240402989091dc2 0x42c0a54043809a 0x30c0368b73035a 0x1a4413871300ce) (w 0xfbc1b482d305d6 0x2414457890d186e 0x1f343c58cf70e8e 0x1f2a02dc0190b7e))) (q (q (w 0xe7438284db0cba 0x191c6ea82db00b6 0x212c447890f0b92 0x245400b85990a8e) (w 0x16fc3e6878b0052 0x242c00c807300a2 0x240c0268901049a 0x14c484804307b6)) (q (w 0x127a014c0231dc2 0x11a43288ddf031e 0x166402180291682 0x14c4848073002e) (w 0xf4c2ce8cfa8053 0x2bec50085290a5a 0x9cc7274043921e 0xe1c45882d300da))))) (q (q (q (q (w 0x5a464f83a516e6 0x147c6888903027e 0x1c7c3c5890f07b6 0x246c00c85bf0f9a) (w 0xa424a848b0086 0x9344858ee100a2 0x24044478023081a 0x1cc00b8599009a)) (q (w 0xf8c1aa80531212 0xcdc19040178046 0xa67db88b88047 0x252a021ccc31321) (w 0x243a026cd6f1636 0x323467440518da2 0x8ac2ee85db07be 0x14e487822f0462))) (q (q (w 0x8c43a980ed1d11 0x24a2028c37f00a2 0x3702028c05100a6 0x1444ce40538ae6) (w 0x1a63bf88c680b7 0x2a7a039c051163d 0x54c3db409b85a6 0x35bc48e40a793b2)) (q (w 0x7d40cc404d809a 0x22440e5884c8153 0x22640e588548173 0x3c602384e481db) (w 0x251448e8a3b1295 0x40e439893d1286 0x36ba0afc6dd1231 0x27fa0b8cb110f92)))) (q (q (q (w 0x5de02885310a76 0x24244808e471235 0x63e44780191216 0xee452d8ee10495) (w 0x7d40cb80a91cda 0x656028806308ce 0x27940ca804b02ed 0x48c29781310a8e)) (q (w 0x141a0cac051000a 0x1141e78c9318e6 0x59c0b483550002 0x59e29d854703ea) (w 0x2a8c054854700b1 0x1444f2806303ea 0x48c297813102ce 0x2031c195000a))) (q (q (w 0x1446e240a98a1e 0x59e0288c988263 0x65664a805114e5 0x10620dac2fb0cb5) (w 0x1444f241c180a2 0x75e0288b2083a7 0x5ea0ecc0510b25 0x144596417b80a2)) (q (w 0x77602889fe83b7 0x1aea0efc0510a91 0x14400741e580a2 0x79e0288c80801f) (w 0x16520f5c0510e55 0x14447841fd80a2 0x8ae02888f2840f 0x1d32117c0510a99)))))))) (q (q (q (q (q (w 0x1446ae423180a2 0x9360288c308497 0x28ca12dc05119a5 0x14428f427180a2) (w 0xa0e02883468503 0x2bb2144c0511401 0x144204429980a2 0x1260288048853f)) (q (w 0x2082151c0511029 0x1446f942a980a2 0xace0288f54855b 0x288a15bc05110d5) (w 0x1446cc42c180a2 0xb8602888f8858f 0x2092171c0511d0d 0x1442f542e780a2))) (q (q (w 0xbee02887e885eb 0x139a184c05111d9 0x14412b431d80a2 0x80e028820284af) (w 0x25b2190c0511405 0x144222433380a2 0xd160288ba28683 0x27a1a3c0511a65)) (q (w 0x14437d409f80a2 0xe4e0288a468723 0x24fa1ccc0510781 0x1445bf439b80a2) (w 0xec602889f28757 0x194a1dbc05114fd 0x14400443bd80a2 0xf060288c7a8013)))) (q (q (q (w 0x802119c0510465 0x1440c4420180a2 0x7be02881ee8313 0x67a1e4c0511ca9) (w 0x1441b7419f80a2 0xf36028896686df 0x157a1e8c0511105 0x144180440980a2)) (q (w 0xc5602883148603 0x14aa205c0510a31 0x1440be441980a2 0x2ae02880aa82fb) (w 0x392006c0510019 0x14430040e580a2 0x105e249841680a3 0x207c3d7849902cd))) (q (q (w 0x4ac21f812c8857 0x2f6c1f64435890a 0x224c66683ee886f 0x22840b888a8887f) (w 0x226c4518ded1132 0x151c42841719046 0x1b34086844192b6 0x11163f38747035a)) (q (w 0x1102223c3d9126d 0x314a220c6cd149e 0x113e7ed8c230b46 0x247a220c441088d) (w 0x2542223c3df0076 0x20c22044558a7e 0xf8413b889505a6 0xec366891f12b6))))) (q (q (q (w 0x11064a6844704b2 0x256c223cbf302cd 0x66a220c4410d9a 0x62223bc1fd02ca) (w 0x3512242c5cb192a 0x254a244c4050806 0x110622084978da6 0x74441683b712a1)) (q (w 0x24dc44a8e63039a 0x19c224dc3e1039b 0xfbc1f88275075e 0x2ae43c5897f0fe2) (w 0x100c5b486410fce 0x255c16f88bb080e 0x127636686d30882 0x126c24e842b12b9))) (q (q (w 0x12a6366895b126e 0x185429682910fd9 0xefc1c583990cc2 0x126c24e42918786) (w 0x256c254829112ba 0x24dc36986cd12a6 0x41c15143bf8da2 0x10cc12283e88787)) (q (w 0xa341428215055a 0x1c044a081c11966 0x1b344ad83190e1e 0x1b4424b89550b96) (w 0x142c8e9077e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(1,14697775158),(4,76472675576862014193336434),(6,869296444452053131),(7,98967590600851),(8,1053941280395296874),(10,12953460790),(11,942134),(12,442401),(13,8377647825138995449960361045000223),(14,515043509127709532471063355532),(15,1008926723255050264),(17,103916332540019),(19,15100780598),(20,58034195383254618657792033),(22,168798831366707084426010253082066686312476),(23,1040418382992457758),(24,87415134281760),(25,309519165923762285324668370958),(29,16173719607),(30,9187564043224904753297),(32,3624255518),(33,9298276029017134923869),(34,4462669911486872350414054800654482),(35,15435522103),(36,16980254908),(38,1135012671697158205),(40,15101305051),(41,12987503185538090393632),(43,8523350638987691802726),(44,136354274689230),(45,139103321661585),(47,1008911879848075288),(48,936862535705043083),(49,7121154867514808877195),(52,67706930159792552986853409),(53,16644300855),(55,309517350985362219609727647761),(56,13023964301730452537376),(57,1085484072321990795),(59,1139544860908740754),(61,122406174417886809864421391),(69,1040445877024596103),(77,53497365846896096621805582),(79,8892285521559649763471),(80,4464548965583463874585),(81,279794095989244148338743451662),(82,136355616604215),(83,27506087995559712257204246),(84,8154442781860782784658),(85,123708951240861),(87,16979484705),(90,264946674421302480245042307089),(92,6862900447730471485473),(94,12322780866295170981919),(102,29233222134314315883381309761762851770956257607690),(103,6855736721753726293639469788774425),(105,8523418199579507810418),(107,52174511276858908223245567086349860904),(108,136354475909272),(110,8117414157133615882380),(114,124259512303730),(115,8634062628076712550547),(118,8043492068447883051041),(120,15436562487),(121,864778000343957537),(122,8264830478787793731680),(128,7121285482350571135129),(129,41875550224953371713215537228148113440),(130,121508719665298),(137,16643448862),(138,932325396946477086),(140,15503794342),(147,7674750846158937112716),(148,9150593983438124146823),(151,1008893737839968352),(152,15100780689),(153,942113),(155,544756487922148345432622899340),(162,10551947467966604615705),(163,37783101309056310470508573),(165,117570471193471488694116358),(167,9335174021863827783794),(170,86447346399161059162128475),(171,309519165923766780676683456544),(172,1008911880117420065),(175,614052415218981403631745884192),(177,1008911880117485601),(179,2040012),(184,343044507442818028931646436756754576703518),(187,113809722368142),(188,5111711971772808855189187672096916),(189,123709286916303),(190,9335043413625605308530),(191,4462669911486872350414054800588938),(193,124259512238194),(195,8523418195731351330930),(196,129208120082546),(197,8264852999535111446558),(199,623989487689348250317785317398),(201,76472638710391065552306209),(202,1085496717980836020),(207,869298643206906003),(215,18943669410329915171187442776237326350),(216,716158662482206859),(217,571996609321626418329808846962),(218,1085481873164476589),(224,14228750536),(225,11806208973589243486237),(230,1121501870935269409),(233,1671321),(235,1810641),(236,139103053766856),(237,1843404),(238,116562125701262),(239,16711950540),(240,927847637989056527),(242,76171477279255118197964914),(243,132506252443808),(245,139104932814962),(246,9003060573691125588082),(247,9187564043223227007144),(251,1139534414742790297),(254,121510733349021),(255,869298093518168209),(256,1040453024588890226),(257,70730462473201303516487794),(259,139104597410001),(263,4036862325767564787853464871448049601174822926),(264,9298240005718076661856),(265,91819019944070),(266,94018043199622),(267,98416089710726),(268,124804368777350),(269,111234457600773039487164461),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(277,1139547610023592096),(279,16711778457),(280,74962256311735308865028210),(281,127008425853042),(284,2089335797133173826439968242941962),(286,864778000343892001),(287,15436316700),(288,10847144912192706764806),(292,95668787273862),(293,120410617364630),(294,139103053611165),(295,2398346975798534291481),(296,71946493676246668789299004826024402958),(297,1621361843598065703),(299,121509995208846),(300,1425454),(301,113809520967815),(302,14698569842),(303,9187528014428221104242),(309,542281209391555010140188172302),(312,127007485771918),(315,136905372786864),(319,1121525515335147634),(320,986403230916870298),(321,98968060395688),(322,864793944469823543),(323,8892398125847945208020),(324,1139531116342493384),(327,1058469621383405766),(328,9335174024610526486642),(329,1085481322133446801),(330,8523413692131724083302),(332,132505379938511),(334,86745039536134485736423450),(335,14832722120),(337,120406859235442),(338,279807093454649707523289243680),(339,869298094524858422),(340,9335174000970690699378),(341,1121528813870252205),(342,98967590625448),(344,99517816004722),(345,127007821783182),(347,76473708761179823500034248),(352,1085484072322023622),(353,71335294263840300300902575),(355,123709756661963),(360,10551893411576533925905),(363,7600927836665811681313),(365,92369178402950),(368,16980386013),(369,1085466478256726161),(371,132505379938449),(375,86441553675610017862246425),(378,1121523314701451409),(381,8154253602084701175944),(384,123709756219537),(388,42041298039091981039655947453574930446),(389,136905640812658),(391,11585118260682304167978),(392,623997044324473749823011897524),(393,11585073225236054728730),(394,136904030511261),(395,11289920815357093109778),(396,1121520564580032626),(397,134155586650226),(398,1013430876665798801),(399,102266662445202),(400,116562259992721),(401,102266595065971),(402,2973983),(404,15100739608),(405,8264825945497660825633),(407,114859759342597481028821024),(408,309514329630111447007919161370),(409,63172277740117775260721295),(410,309512515282083773737479692314),(412,134155586912370),(414,136904768463029),(416,1058470171944542347),(418,116562125267079),(419,98967590600871),(421,4888575735318684794046332956573725),(425,1040455772629483688),(426,2031731),(432,1117024661869035577),(433,136352327991353),(437,195614173428586314130256011281),(438,8855419053355559501905),(439,1040445324047597713),(445,1032479775902164654429017956383),(446,37782879903088132489469969),(448,896306371543924372040243961903),(455,9335156003616356540603),(456,1040455772965298350),(457,869296444452053127),(460,9335173996571838972018),(461,76473745587108476802629746),(469,9335137985368885264541),(472,132506722214088),(475,136904298438801),(478,1085496717511106767),(480,76473450479738995181469876),(481,120406858940439),(484,614091105900292572029103235270),(486,9335106467318923386994),(488,129207314800844),(500,1058472919313989746),(501,1884385),(506,117269494288334069109948482),(508,1585329197751590944),(510,139104932995265),(516,139104395993248),(517,954876934147530897),(519,139102919499930),(520,1646745),(522,1139544861915750605),(523,9298244509318241820877),(524,76473192207307015183794383),(526,4462655047742924050855373231497355),(527,66496823753066854281781387),(528,9150593972440189042721),(531,936862535436583047),(533,139104932561010),(538,25577393817149227866545685442497480800465225596934),(539,8296297847301297351307029624668192),(543,792354167776081625900378226718),(544,16173785143),(545,29319402852422124786892825),(546,13392637968926885797902),(547,136905372786895),(548,1139547608681250930),(549,1139543211507310793),(551,623997044324496290913711562926),(552,5111746643766496111482519551737903),(554,16710893635),(555,10201333784),(559,20771479611373918284407259527203119136),(560,7564079388915934544008),(570,8892389103253648261258),(571,66196068168295132548989075),(573,8634062628074497851506),(575,927820691699654671),(577,1630361895557537869),(578,1085496718316396658),(579,1139539913509404845),(580,1558295503346032671),(595,8634058098081557733406),(598,121510666289207),(602,986402131606364295),(606,86441110935733452277014553),(617,9150512881256066441231),(619,708174243850270131006313193504),(621,9335174029561348718773),(626,15436562490),(628,1085494517279621265),(631,62569475050789542951002254),(633,1008923428546789520),(634,72543814313632103021019278),(637,1522279351851835410),(638,1121528812326477993),(639,14295916658),(641,1139531116543623282),(642,117112149532786),(643,134154512908402),(645,14161174642),(646,120410684416114),(651,11807033183448947097632),(653,37783211921946417352228890),(659,9150593953747551846433),(679,76171514199766513923891408),(680,1562808451506716714),(681,16617053865335653605904364094353457167),(689,1085496716772851885),(691,8596691698436079353873),(696,128655813328926),(699,134702188298408),(702,122407429003680743806222365),(703,1013393482733314071),(709,76473450479738995382894798),(718,1121523314097250473),(719,896344759624742151614636867626),(723,1139527816330846322),(726,38884462676264130927638662805811617806),(727,264946977058585738679398121486),(740,15705333875),(741,129208120270962),(742,15705358563),(743,15436898419),(744,124258908258418),(745,10551830369978246414353),(748,1040451924406165709),(751,1058470170803470504),(752,12952453150),(766,9335133493863415980146),(771,34458075586179676921987090),(772,927828388281180175),(773,13282196222757367775272),(777,9335151492319476555933),(779,15436611648),(782,1080992019110232232),(784,1117024664621220021),(789,9150593986731289845789),(792,1121528813870227632),(793,8080538682834816122944),(794,1058470171138973835),(797,1121530463406276722),(798,71335294236808805858263178),(801,29319845736432572427624479),(803,127008761045127),(804,71335294367430789385797746),(812,9335137995815051034738),(815,71335294367415393269940338),(816,1139547609016713330),(817,596754805902741702082668199969),(818,708167596529302768272017711126),(819,9298240006262598221958),(826,9335174027361251868786),(827,1035941174060408946),(831,76171514199739022441808041),(832,67706930132753910040584225),(835,34155069282441135797829663),(842,134705409843314),(844,9335174030110903509197),(845,1099002567986659442),(846,842271545871089778),(847,139104933027954),(848,711652313672458273),(849,139104664330354),(850,11584821020907001929754),(852,123158255108126),(854,1040455772629491847),(855,1080969473349263407),(856,136905641074802),(857,120410080493682),(858,1139547610761887858),(859,1139540463198052466),(862,995409880751382726),(863,563003284097728541),(864,138555110105203),(866,19647073926784454924361742),(867,138555110105268),(874,1751966233396035638),(876,1062978720179241074),(877,139103389261938),(878,36574175444396339576037408),(881,1053944571010342955),(882,15200626059232449781792),(883,1058473471284658290),(887,279803768724115270662749421593),(891,12765628834750780792858),(894,160949132097932087276167487502),(896,136904366006386),(900,1117024664621293736),(901,14351864145614343323654),(903,1121525515335311474),(904,8855148785700870299673),(905,14315123789751604543522),(907,15089733908562725388294),(908,15089887040847405711394),(909,1085494517682487497),(910,3514655),(911,3547451),(912,1531950),(913,1062978720179503218),(914,9298280541963685331113),(919,3449113),(920,3514649),(921,3547417),(922,1022612221130992629449635618845),(923,264946674421302480245042307086),(926,3383583),(930,837768498281513018),(931,3547423),(932,986399381619105906),(933,309512515282083774287235506190),(936,15168348274),(938,3186983),(939,1302574),(940,3350823),(943,1445708812069117983),(944,19647258389713345988214801),(946,3481903),(947,129208120156274),(948,3547439),(949,990912325082046578),(952,3383607),(953,124259512262770),(954,5903674262249538740366),(955,37781330205429361757511722),(957,5111761502066994175337067939487770),(958,14020088509750865256508),(965,3547457),(967,2434171433598455509787103153422370),(968,1364634672860545038),(970,15052993570294320398402),(971,7674777888649368551563),(972,12322785372643577421855),(974,1139547610090455154),(975,9298276030114096889970),(976,134155586986098),(979,3481935),(983,1139547610761625714),(986,12802603372845937917984),(991,1035908187906162790),(999,1080944184179867760),(1000,702641815480746012),(1001,1116972981198831736),(1002,222109000056931),(1003,34155733428273785071722518),(1004,8634085138375918829601),(1006,14094033031),(1007,297137347494716231541116469282),(1008,2973999),(1013,9298280536463375671411),(1014,1139547610493157490),(1015,436892596644823057),(1017,114363102060679),(1018,1139543212648267957),(1019,950357939344203914),(1020,1121511768487010418),(1022,1017928976990093426),(1023,544756488992145071750031548561),(1024,6774948801943641015287354764525582),(1026,11585118278274758623261),(1027,3449209),(1033,27808651491859996669722653),(1035,571966081251154743316013768764),(1036,8855491120847081283680),(1038,1121528814205984976),(1039,1139547609687883890),(1049,8855365002463449587776),(1051,71335294367411545180586098),(1053,4169401053257620783118),(1056,1139547610694869106),(1059,11843296142911737389103),(1060,990912327095312498),(1069,1099007517198532722),(1078,139102516559986),(1080,8043618172539943247899),(1083,626468692387795519981942587530),(1085,1135030266232520905),(1086,74962293205176722878677106),(1091,136349642842136),(1093,18943669410329915171187442776304508942),(1102,8302021236950171861131),(1106,8634067138824910782578),(1109,1117024664487215302),(1110,120960977551474),(1112,80273610948662),(1114,837749804301860922),(1116,864771402066083904),(1119,927821796849270862),(1121,981864992377716826),(1122,864778549764112448),(1123,1008886590141939808),(1124,7822338331537795268742),(1126,34156139261156903793066016),(1127,995415378242396298),(1128,27808651527870649867649038),(1130,1139547610090717298),(1131,1058473471284396146),(1132,24181431311140196295327758),(1134,23879015370781403396653070),(1135,1008911880251736097),(1136,1135006073687965820),(1138,1121523863517569138),(1139,1032495794575179479080858001434),(1141,76473450488742895968469198),(1143,1139543211641249949),(1146,1139547609687761010),(1149,27506087995559712257204238),(1150,1292566082363932698),(1151,127007485812883),(1163,8707921672962785812686),(1173,9335137998015013953709),(1176,1139531664151781490),(1184,124257364500594),(1187,1085497266461343889),(1188,309519467786282299260091490318),(1196,1585335794821455904),(1202,129208120057970),(1211,1085494517749383337),(1212,66496823744058005826723980),(1215,130868618297737561342558240),(1218,120406120915058),(1219,940939013525403961419945697309),(1223,104579868404599722252656671),(1227,1878069771338743868),(1228,4169401053257889529888),(1231,1116998273186873401),(1234,16107069552),(1237,15705358442),(1239,1008905284121591904),(1240,2031846),(1248,8855419042361449373723),(1249,1008911880251703329),(1251,11142342363015744405542),(1252,12322934001327489499206),(1253,827018908498896205596313862214),(1255,279807093454505574191325200401),(1256,2629919),(1257,1117015865776390177),(1258,24181431293125797785845777),(1259,34155069282443883503108113),(1260,10551947470165694996502),(1261,1058459725644046478),(1263,1292568830941724704),(1264,8264979067335235330075),(1267,3383599),(1268,1585320400517603359),(1269,2892063),(1270,1589849285690908694),(1272,8855148803293056737310),(1283,309519165923712734181814820878),(1284,11806425149669892284448),(1285,8855419025868775497821),(1286,14206428078128464511811598),(1287,1585329197751148561),(1288,10551947470165694996494),(1289,86441775180659589822799886),(1294,6490925728341436600939762757861424),(1299,14508844018487257410519054),(1300,10551974489564368805902),(1302,139104596893867),(1304,1139543212648366288),(1308,19647258394216945615552526),(1310,12952387614),(1311,6973580914923319853086),(1312,3514721),(1313,2892097),(1314,1445708812874547232),(1316,1292586425543950368),(1317,3121473),(1318,3383643),(1319,2398324453952106733582),(1320,1085494517279613073),(1321,3416379),(1322,1040445322906624081),(1323,309519165923766794971609792538),(1324,1134987379708313724),(1325,127007553347786),(1329,19647110820272602746191886),(1333,16644685902),(1335,3416445),(1338,16644292638),(1340,16644571200),(1341,16644833376),(1346,3383631),(1348,3416411),(1349,114363102470286),(1352,1080959577744744497),(1353,1139543210634641553),(1354,1085494517078286505),(1356,9298167939323516395550),(1357,1053963273782313099),(1359,19647110820264355939139598),(1363,14508844000472858901004302),(1364,132505111175335),(1365,23879015370789649801011222),(1367,8855446075509857976462),(1368,3481969),(1369,1135030266030686301),(1372,3383659),(1373,1040445877024571527),(1376,34156139382775536758947882),(1377,267427390867211971266286649376),(1379,1080987069696835665),(1384,15100788766),(1386,2170465435547780508135207559380998),(1388,11142315338119445266446),(1389,15385147569556775731260),(1390,8265127720761850642528),(1392,1116976274834137143),(1393,113813212414094),(1394,19647221536763092773609498),(1395,9150639005139001606187),(1396,837705268711596057),(1404,3481963),(1405,139104060407989),(1407,3416427),(1410,1139544860908855483),(1411,851278747542053002),(1414,1010265462141132823406800551968),(1416,13577366650333239574576),(1417,127007486197902),(1418,114363102093451),(1419,139104060407869),(1426,1035943376841785487),(1427,120410617782426),(1428,309519165923789313519502458912),(1431,115462613680263),(1437,16980476117),(1438,3579082717203525926944),(1439,37222603098597377640277616519279640711),(1441,4169450602747650113553),(1443,1013430326775750810),(1444,14094508182),(1445,648548036309671951),(1446,13356005721448725102634),(1449,157786428899360),(1450,436899193714614294),(1451,27808651491856696322809878),(1453,1013430876196315281),(1456,8634067138824709456076),(1457,11806479192865420607517),(1460,13356005721448725102666),(1461,1121528813870252208),(1464,3579082724898160984081),(1465,3579028655864109285390),(1466,8634116677870720508108),(1469,127007687565462),(1470,12765709902292852490266),(1472,3579082731498653351962),(1473,1139539913509396685),(1476,3579028681705518579744),(1477,3579028655864109285398),(1478,1932106369059119136),(1479,1139535512979595432),(1483,55616491349509745386070151),(1485,1058460275534569670),(1487,1058460275534078091),(1490,8634058125577939419334),(1491,563003284097794077),(1493,115462614106247),(1494,9298244509318241714380),(1495,37783101309060161311834191),(1496,128657491878089),(1497,37782510941170765541015584),(1498,309519165923789306371334471709),(1500,193528878342176),(1501,111225344855148633803726895),(1502,1562802403186180128),(1506,94904624852840169098043423),(1507,8707921672962785788108),(1508,12323321301549594304543),(1509,12765561280205473407007),(1512,74962256293718157952106630),(1514,38884462676264130927647717288361721888),(1515,7121294485151041167390),(1516,1058466323049701515),(1519,53199119357155448965939336),(1520,8265006138415116664865),(1521,4612172457219889520669),(1522,309517351944682983435171766286),(1523,8264852999535111446559),(1525,9298244509318241714379),(1529,1121528813870244045),(1530,8707921672960638042284),(1532,981868287690530839),(1534,343044507118220237439298888728319677956126),(1536,34155069322960886986653713),(1537,37782916774041237999403034),(1538,104576031409769848825667615),(1540,5132046386646391757549858316468368),(1542,1950094376806318112),(1543,16644694215),(1545,1292568831210225696),(1546,1139544860908806301),(1549,1022604971449958754996294475818),(1550,13392845157603515949088),(1552,15237573604870793191453),(1554,544757697290793403921059741836),(1556,9187564045975429071022),(1559,15436218384),(1564,6862999541770848927915),(1566,86446239720617418101612558),(1571,10551785325185745502233),(1578,1040445326933483655),(1581,1053962173398212751),(1582,8855364983771751915550),(1587,113808983597131),(1598,29319845686869884500394006),(1606,1044962122310992040),(1607,1139544862318362829),(1608,96718677547955176427749399),(1609,103916332540050),(1611,9187564032779745624237),(1613,11806479192865622130720),(1614,9298244509318241714317),(1615,11806479192865622065184),(1620,7084346957107501006992),(1622,136349642924089),(1623,37781330205429360616488985),(1624,309514329630138468605683433504),(1625,129207784546474),(1626,1135039612953878729),(1628,130306826453197),(1631,711652314142883979),(1633,9298276025712023183453),(1634,127558852821199),(1636,9187347845151808798750),(1637,711653963477475462),(1639,6789108968389117878408),(1640,579421832554398342737652990090),(1645,309519165923712737481087778833),(1646,37783211917454912755327005),(1647,8265069173412978876431),(1648,9298140911124588765262),(1653,11806479192865420779552),(1654,117269494144196338226946082),(1656,122407096840658888262115334),(1660,122105197422654854925770786),(1661,98967590600758),(1668,127007687565335),(1670,932356186829086859),(1674,1044962122311000233),(1675,8855364983772758269967),(1676,70730204160228680669446282),(1677,3579082731498653696032),(1679,124806650757288),(1681,869298643206905910),(1682,70427603630808318149271692),(1684,13024518314303406080032),(1685,932325396946477110),(1687,5866708692315268587574),(1688,8892195436922919960721),(1691,10551947455322220896270),(1692,226505905635360),(1693,136904230830104),(1694,114363102011527),(1695,4543735157975533664551676160458777),(1699,19647258443765338347929626),(1700,98416425255046),(1706,981872140075745370),(1707,1040455772025503878),(1708,8043645190835213647905),(1709,7748434236364347834515),(1711,1008911879848984609),(1715,127008761307302),(1716,1058472916629209118),(1717,1040455772629483654),(1718,76473561110659443088392348),(1720,264946977058585753522872246294),(1722,96718234826095207838384153),(1724,127558852665510),(1725,127008760782983),(1729,13577312602188029632529),(1730,62871706577752443885592712),(1733,1585335794820972573),(1736,15436333086),(1737,8855274878243026100282),(1738,7600923336362504347663),(1742,810742502202261534),(1746,64475265903537215234865257122017591328),(1747,8855491084563197567006),(1753,12322906976431257542670),(1757,990912328102027403),(1760,12987016787981905813536),(1766,792356585627693820366824071199),(1767,1121528812594897041),(1768,13355929156955920621615),(1769,9298140884736309698590),(1771,614090803705735664516096958635),(1772,1012654900665982928595003260938),(1775,1139539913106628796),(1777,1080977166776803382),(1780,869293696008462390),(1782,8855148803289835233310),(1783,626472924513724994056789401772),(1784,810742502202212376),(1787,1008893188151312417),(1789,8265123242997524987979),(1791,8782530966338704681682979587874833),(1793,225322920576877649162462814222),(1794,1035926881885814886),(1795,981886976972283931),(1799,279803768724178316658479456278),(1800,11806425149670160719904),(1801,11806208974138932191257),(1803,23878056036510077672480790),(1804,2398328957001978265617),(1806,9298194926832661831741),(1808,10551749296938616569873),(1812,122408351372412926619615298),(1816,1058466322915647623),(1817,37783396411922745173442592),(1818,1121530463808970936),(1820,1085497267669303441),(1821,1139539912234213546),(1824,7708172341677700124820318760296474),(1825,117570471175457090184601610),(1827,309514329630138465305336471574),(1828,309512515282083774287235506198),(1835,106394327572154627270377504),(1838,1085491220019667089),(1840,1062978718636040331),(1841,105563720744993),(1843,11585037196439035723823),(1844,15436873824),(1849,37782510941167466200686609),(1854,1002758937318736161087940681743),(1856,1121528812259319953),(1857,10551893420373096783894),(1861,8855446014478036377647),(1866,279807093454708262015361998880),(1868,104576695564622343550132250),(1869,76170370064718250629636177),(1871,8855419025868774957083),(1874,5111523776171343925250159546908719),(1877,16644276252),(1878,76167713706561583562072155),(1885,66498483964537087903039633),(1887,23878388113937700028153887),(1890,1080962878159519856),(1892,9298212975316300472413),(1895,5050916749743348250800121921994896),(1898,8043645193034236928064),(1899,9335174030110903369933),(1900,32342344752912628957028366),(1901,12765628834200420605963),(1904,1884275),(1910,1116991675178483767),(1911,106115288629401),(1912,16644784218),(1915,74962256293718159831400582),(1916,8855491099955487432747),(1917,16913465468),(1919,15771877406),(1921,136351924568119),(1922,16644522042),(1924,8855301930079440609313),(1928,16644964464),(1929,15436283928),(1930,76471642491624498616574016),(1931,981883686357368922),(1932,711654513232846881),(1933,9150566947541339070491),(1934,9298239962829606887517),(1940,940910601039015841510602686524),(1941,869295894763380881),(1942,8043649714780571410522),(1945,1121528264248836264),(1947,9298140900131283918875),(1948,72846414748459278496555184),(1951,16644915306),(1954,9298212957725321977899),(1957,7121285486749087408273),(1959,1058470170803527819),(1961,9150593983438795243670),(1967,111527207249060129654824974),(1971,1581102),(1976,279806791223253364956077490202),(1977,9297870667660967288857),(1978,67706967192906584519057504),(1980,37783101309046414865981457),(1982,9150233644879191466009),(1989,18943669410329915909079727572120764447),(1990,1585329197751197713),(1996,13614206068893428342816),(2001,1139531116342124698),(2003,856725237389638869256136818714),(2007,76473450479738993235148974),(2010,1085496716705276043),(2018,13355924648406880313391),(2022,8634116679520659046607),(2024,702645114417717281),(2029,76171514199766513923932334),(2030,6862837375893064073265),(2035,12765561280206010277919),(2036,37782879758955350617096239),(2037,15436824666),(2043,15436726350),(2048,138555176222744),(2050,16913318012),(2053,15348200029416728420384),(2059,777458686794466667999950790679),(2062,106108173934607),(2063,16108011632),(2065,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc41681f10455 0x129444a807912a2 0x100405e84ab1392 0x7ac33a40798806) (w 0x1e9457f86270c7e 0x2534203840300f2 0x7c61ec828480f3 0x172c115cfc512a9)) (q (w 0x2bfc244894f01ca 0x100405e87a51512 0xa1648f84070806 0x1b4414283dd1129) (w 0xa1647481f101e2 0x247c7f4807912b9 0x255c47482df03e2 0x9cc65940798882))) (q (q (w 0x257438087770382 0x2554420870f0b96 0xa1449b82df00f2 0x3c436886cd12b6) (w 0x247c474844112ae 0xa5203cc4a103e2 0x1b440898539030e 0x7c40d180f10da6)) (q (w 0x8aa142c079129a 0x72c03685cb088a 0x25444288ae3052a 0x14fc2a381670a72) (w 0x1b44366895b085a 0x101c20180f10da6 0x25340f8891f11d2 0x1e6142889500f2)))) (q (q (q (w 0x7c62e587510721 0x8ae04b842f03b9 0x2532142c28f03b5 0x41c3d382711392) (w 0x23ec05387b900da 0x247c44a81cd0912 0x10041ef83db07c6 0x11044ab84050806)) (q (w 0x256c369895300f2 0x332c593428f8d9a 0x59c2a384b5052b 0x26644a643bf96f6) (w 0xf6c1f181cd077e 0x11044ab84030802 0x256c369895300f2 0xa3c4a7825d0d9a))) (q (q (w 0xf7c07240798da2 0x1e422a41cd8b96 0x38ca03cc6cd12b6 0x323c0b3428f8af2) (w 0x75c52d43bf8d3e 0x100e0368a9e8803 0x1016216853703b9 0x1c2203cc0791209)) (q (w 0x11e455d817b0d62 0x177c36c8cb30c9e 0x1ff419d83950506 0x1b9c13183390ba2) (w 0x172c6bd8007000a 0x3374755433b87d2 0x35a453c8efb1de2 0xc6c1f081fb0d4e))))) (q (q (q (q (w 0xa841fd8837060e 0x79c14386830fee 0x7041188cb309be 0x1d9c202800112ca) (w 0x1b9c131833b09ee 0x91c00285cb1af6 0xd1a0f3c53f07d2 0x259424382310fea)) (q (w 0x79c42084050002 0x1b9c13185cb1af6 0x32cc0c441e787d2 0x355c1f482cb048f) (w 0x91a0f3c1e70b96 0x19440c442478b96 0xa860bd8916850f 0x70219dc52d03cd))) (q (q (w 0x134a1a3c42508ca 0x37321cac1ad0d9a 0x1cf440387810dbe 0x35a42bf83950e82) (w 0x7dc0fd83630bfe 0xf5468a83e3004e 0xe341fb8b07037a 0x17443538577073a)) (q (w 0x1ad42438afb0b8a 0x192419d84150e0a 0x1541508347178e 0x172c14386b70e46) (w 0x7920fbc24703ce 0x7dc0f3852d0a7e 0x172c1148c8c83cf 0x1d9c0f341f7863e)))) (q (q (q (w 0x1f40a881aa83cf 0x1e40848dd883f7 0xa1e4f58958848f 0x1a0a150c001077d) (w 0x304c0d4433b85ce 0xe564ef81aa868f 0x72425e89d11c25 0xfee284824a8393)) (q (w 0x224a203c4dd1a79 0x1a84427882b038e 0x11064f88bfc882b 0x2ecc1f88ae91099) (w 0x11164ac87cd0f16 0x20fa22acb5b03b5 0x72c0e389930262 0x6220e3c8a91ee6))) (q (q (w 0x3bea243c5cb1706 0x29ec7788d1b0af2 0x19340da865e8913 0x11846548682836b) (w 0x11640da8489037a 0x8c43268723122e 0x6d60f385cb1966 0x3eba230c6e10c75)) (q (w 0x6d43258705071a 0x97405484610462 0x32cc010824509ee 0xacc37383e90a6a) (w 0x191c4b287670312 0x172c00384331af6 0x2fd412182ac8043 0x2a62f98a311bae)))))) (q (q (q (q (q (w 0xe0c4e5899f0dbd 0x1f1438f8a85100e 0x29ea0dac7cd0f82 0x2b1c1ce81b50b7e) (w 0x32cc13980c31bbe 0x10344958dd68187 0x6f416680c2836b 0x9bc134826d027a)) (q (w 0x2fd415683db0c22 0x2a446b85ff036a 0xac406f841b0d4e 0x174429a885b061a) (w 0x85406c850b1282 0x1244236848d0cea 0x1c8c22c848b08ca 0x79c2068cb30ca2))) (q (q (w 0x842e584870312 0x30e3a881e48153 0x7da0dac5cb0a16 0x3bda0f2c31f0c42) (w 0xa2c0f2879f0452 0x172c0c4840d1966 0x3d3c01081b50cce 0x172c3268667091e)) (q (w 0x1c8c01081b50312 0x840da821500aa 0x1562e581891966 0xa346ab852d0ff9) (w 0x32cc010800b0516 0x30e20f2c5cb0312 0xac41658249044e 0x250412f85d111ae)))) (q (q (q (w 0x1540f282150a16 0x172c0c48cb30042 0xf8445140558152 0x7961f0892e8153) (w 0x6a20fbc1e90ee9 0x89e03c81ad1cfa 0x1fd2118c54710c1 0x1a9c18d42438b16)) (q (w 0x90e12183c0848b 0x92636786d30005 0x172c37385330ba1 0xc845cf425f80aa) (w 0xac21983e884d3 0x3a7c12740218042 0xe741dd83c5128a 0x440f8f108057))) (q (q (w 0x9be68c8b1284db 0x218448a802b04d9 0x9bc09088a3023a 0x840028433004a) (w 0xf644e184d68057 0x22041ef813104b2 0x245416881451072 0x5164b588a310c2)) (q (w 0x14fc4c681cb12b1 0x51439e87c11e22 0x228c137802b137e 0x9408e812110c2) (w 0x10cc002897d020e 0xf8438840258042 0x3c4468d854710c2 0x282c68d402b8af2))))) (q (q (q (q (w 0x151c5828c151e12 0x26fc788897d0d3e 0x9429a84f70056 0x26d44be845b0866) (w 0xae25080010042 0x26340a2c53f1e21 0x293a015c02b04db 0xf6443089450d5e)) (q (w 0x9644518f110a8e 0xd140368097012a 0x13fc015896b04e2 0x10cc48a80250a6a) (w 0x256435a89be804b 0xbd43e0829f091e 0x293c5148a910e7a 0x1b44a289c31146))) (q (q (w 0x35ac57183d9030e 0x59c2a1898d085a 0x24542a388610a72 0x207c4ac89be8057) (w 0x1cf41ce87c11e22 0x245443084d70392 0x3c42139c8a303a2 0x41f082730a8e)) (q (w 0x26344be82590942 0x10b44554273928a 0x5cc0ba87ce853f 0x92612489ac82e7) (w 0x5b4451810d1229 0x16142a98308855b 0x1f042dd85731e3a 0x2e2c39e84bb0972)))) (q (q (q (w 0x23fc4b582ad0352 0x14d45a4841b0492 0x4fc4cd88d30196 0x22040e280eb01c6) (w 0x1e40b688a302ca 0x38e788823104da 0x3c442868b2702cd 0x38e07189150da2)) (q (w 0x68c075c5470225 0x152136c9150493 0x291464d42ad823e 0x2dec80f42cb8af2) (w 0xb4608f89a50a16 0x47c0dd81bd0061 0xc217ac91502b6 0xf744a2888103aa))) (q (q (w 0xc6e1368861122a 0xc41db8f091319 0x24541ee826d00d6 0x1c1f182d1013a) (w 0x79418d82f50016 0x24bc4e08cae800f 0x76c2d085c4813b 0xf3c127894483cb)) (q (w 0x15cc4df881f073a 0x22043e085bb12b2 0x4340d48b550e7a 0x3c44118c2310396) (w 0x228c071897d122a 0x9b60a2898d000e 0x1c5a168c07915a9 0x1e43ca42f580f2))))))) (q (q (q (q (q (q (w 0xd1603c870a8637 0x8e21c1c07919e1 0x1e4714423980f2 0xede03c845e871b) (w 0x390a03dc07900f5 0x1e40a543bb80f2 0x94603c82508297 0x33200dc0790035)) (q (w 0x1e42be40cd80f2 0xfa603c8b0c8783 0xfd222fc0791bfd 0x1e421a43f580f2) (w 0x9ce2ab827280f3 0xf64139802b12d5 0x407c2ab85b7004a 0x5cc151402587be))) (q (q (w 0x28a401f81a88057 0x1e2c3a38733019a 0x21842dd8ae10f9a 0x4742b98167122a) (w 0xa8c2b68b27020e 0x74412e88d31336 0x4ac0c285ba807f 0x1d0439e872f0f82)) (q (w 0xd7c086824f188e 0x1dcc76240cd83a2 0x173412c82ed05e2 0x12442348d17167e) (w 0x5f414488390612 0x10cc4df87ef0b2e 0x14d45d3896b0836 0x4740e98361165e)))) (q (q (q (w 0x33443084110a8e 0xfc09f816b1102 0xf644a281a303a2 0x97448a8985131a) (w 0x74c091403f8152 0x5cc0158b2707c2 0x514071825d007e 0xfe11582588057)) (q (w 0x5144c680251e21 0x1f3a012c02b12fa 0xf7c149402b8126 0x38e0d18be68153) (w 0x18a095c1a310e1 0x38c0c540638016 0x5162db832a81c7 0x209a0b9c1cf139d))) (q (q (w 0x240c480891b19b6 0x1aca0bec9151226 0x15bc20084711dc2 0x3c4001418588e2) (w 0x6140ba83410b9e 0x73e77080e48317 0x62c2e6818502ea 0x11c40c2804b1626)) (q (w 0x61612e856c82eb 0x71c43385471df5 0x193473084748317 0x1e4415e41c7899e) (w 0x3d7c33985e90bce 0x4c0a880788457 0x6a451485bb0b7e 0x1cc438e8a41025a))))) (q (q (q (q (w 0x240a009c10d0396 0x246c00c8909088a 0x22a40e8894a80f3 0x1941e981a0825b) (w 0x74668f85de82a3 0x2842139c4c104d5 0x6aa144c5791492 0x1f041fc4293827e)) (q (w 0xbb61dd83f4857b 0x2472178c2510f99 0x3d2184c93b02a6 0x44c00c40f5822e) (w 0xb6c064432b8396 0x14e419042db9a7a 0x19417c82db85b6 0x6f46fb83771992))) (q (q (w 0xac418585068683 0x9846bc80468563 0x367417f80c91a4a 0x13bc08a850b0562) (w 0x1b440b384d100ce 0xf6405c83411e56 0x640de8df71e32 0xf7419581cb0b6e)) (q (w 0xbc0f08a068193 0x239420688a90c3a 0x2f5c66481670552 0x1b4445182d31b3a) (w 0x2f5c1ff866318ba 0xf6405c80c90032 0x6f42db8f19147a 0xf7419581cb1992)))) (q (q (q (w 0x171c60d8810822b 0x1a9c07283150de2 0x205c13c86e901da 0x22846d386151146) (w 0x4cc77f80f10076 0xbfc1ff839d147e 0x641f38cc9022a 0xf6405c80c9112e)) (q (w 0x16dc6fb8f19147a 0x72c0de832b07ba 0x309418a80008173 0x19436880ed8a72) (w 0x3c6405c822d0796 0xcac06483dd1bee 0x2e62db8019037a 0x32617f837707fd))) (q (q (w 0x2b0416b85c706a5 0x217c3208279175e 0x218430e857904fe 0x17fc2a182d310ce) (w 0x21341ff82a90cc6 0xf641b983c711ca 0x4cc42a81bd0452 0x16dc05c801f1e32)) (q (w 0x7c442f411584b2 0x146c260827910a6 0x185437486a70b72 0x21341bb825901e2) (w 0x19fc43041cb8f86 0x54c2bc837b0396 0xe741e7884d10ce 0xbfc1bb80c907b2)))))) (q (q (q (q (q (w 0x6f41ed81151be2 0x210c6fb88550032 0x2e400f8f190266 0x80478941158b6e) (w 0x14e40768c250642 0x45411683cb00ca 0x37dc00f81bd0266 0x7e05c8f190b6e)) (q (w 0x2e400f88870031 0x3cac7ba401f87ba 0xb6c07640b987fe 0xfcc4d780650da2) (w 0x6f453d80b906e6 0x29ea08ac019003e 0x69415f41cb86ee 0x1c7c733838706a2))) (q (q (w 0x1a9c378881b0ed2 0x84473486150dd2 0xe7444d80190e4a 0x262c13c81bd07fe) (w 0x24941e78a7b1326 0x6f40e58f4b07fe 0xf6c12c83dd003e 0x185412f41a5822a)) (q (w 0x7840318d4883c3 0x39a43f5802100aa 0xf3c00f83dd14f6 0x69408a81bd07fe) (w 0x4c400f81150396 0x239413f8f32822b 0xaec1a98cde834b 0x1fec56087690b8e)))) (q (q (q (w 0x262c108866f04f2 0xaa42a185ff0c3a 0x26341b988e5034a 0x29ec49283c704b2) (w 0x4c44d783d90da2 0xb4c18282ff05f2 0xf7400f8019022a 0x6fc755411587b6)) (q (w 0x115c1ee80e315a2 0x38c29f8115003e 0x229a071c3dd022a 0x37dc29f86cd1efa) (w 0x7c22b83dd01c6 0x38e2a0801f8032 0x18e08e80630441 0x24cc2dc837b0f85))) (q (q (w 0x229c66189c51302 0xa0436886cd1322 0x15140e984b70916 0x4140c881370a8e) (w 0x333c031813d031a 0xdd4080839d079e 0x38c17f81ff006a 0xd60de8019003e)) (q (w 0xe4c033844d1191 0x2f7c05f80c7001a 0xffc02280ff026a 0x3dc0a8800e801b) (w 0x18c09c804480c7 0x18e1e783ff06e2 0x2fe1e383cb11c1 0x7c01a80630315))))) (q (q (q (q (w 0x12c0064063837a 0x1940ce817f01ba 0xffc1b88f17001b 0xf2c006404b9e5a) (w 0x15e405c8371135e 0x7c07180630096 0x362b98035037a 0x12e03281390341)) (q (w 0x392031c3ff1dde 0x31e68f80b98da2 0x15cc03140ff8032 0x31a031c01f037a) (w 0x18c063c3c70796 0x3601a8019001a 0x18e01a80c70031 0x6f40318eef07fd))) (q (q (w 0x7f402540c7803e 0xffc00f80c70822 0xbea025c1bd00c6 0x3c032817f0276) (w 0x75c6c2400f8016 0x4e402281d30276 0x7c1ff8371001e 0x3e0258035037a)) (q (w 0x204418982450ef9 0x3f9c3de8a4d0e3e 0x1163a281531a3e 0x151c36381330d35) (w 0x347c4d7804509ee 0x67c7968c93017e 0xf3c1e383cb17ae 0x34025800f073a)))) (q (q (q (w 0xd4071801f0032 0x4745cb400d87b2 0x1b0412b8000801f 0x65c2d480e90692) (w 0x151c0e9847701ba 0xdc05880b70176 0x201bc0fd199e 0xd22025c1d7162a)) (q (w 0x93402583230d82 0x6842a3854502d2 0xdc112805d032e 0x3e1b880fd001e) (w 0x1e7a01bc0b90031 0x12e1418d1f0a8e 0x4cc02583991dd9 0x6400f83d9001e))) (q (q (w 0x3417c8035037a 0x11427b85d0801f 0x3fc78b85790266 0x324c05f8d1f135e) (w 0xf3c1e38bd7033e 0xbe4007839d0772 0x38c00c8035001a 0x7c0758018801b)) (q (w 0x7c2a38a7a801f 0x151c755403581c6 0x3400f8035038a 0xec448400d801e) (w 0xd60bb8270801f 0x642a386cd0a4d 0x3600f80e3001a 0x3200fc54503f9)))))))) (q (q (q (q (q (q (q (w 0x92400c400d87ba 0x641f080f0808b 0x18e29f806a8097 0x1a9415c40b18032) (w 0x15843de87690e3e 0x25cc4c68dfb05be 0x252a05bc27903c6 0xe04089839d0856)) (q (w 0x1ee438f8af9070e 0x251449d8fa70f7a 0x9e400680b71272 0x17c5f087d90076) (w 0x96c00c82590162 0x3409f83e3036e 0x15427b80450346 0x10cc29a825d07c2))) (q (q (w 0x44a02fc1330242 0x22400c8d5f0a7e 0x340de805f0376 0x12c02281210346) (w 0x17e2a389d28097 0x2c60258541001a 0x3cc05bc1310829 0x2c405dc9c30173)) (q (w 0x270a025c04b001a 0x15aa02fc00d00be 0x1a2058c50902ca 0x237c02580b11b76) (w 0x237c4e1801f001a 0x64c0c540b1801a 0x3446f850902ca 0x31e0968992817f)))) (q (q (q (w 0x166c0b481330309 0x12c05f80c700d2 0x74a05fc00d11be 0x31e00689c308d6) (w 0x7c0cd833702f1 0x1a407b85091ab6 0x270c02581bd018e 0x7e375800d11be)) (q (w 0x7c0b4816500d1 0x3446f80b1017e 0x2dc2a0801f8096 0x8f2034c01f001a) (w 0x1a400680f30602 0x5b41fd401f803e 0x3f4445c4069823e 0x76c028831d113a))) (q (q (w 0x2d1c034804b0a6e 0x2c6006824b0236 0x75405bc5410651 0x5bc0b086330fa2) (w 0x1a4025800d0162 0x2c4099825c8163 0x12c10c80368163 0xa8a01bc01f00d2)) (q (w 0x49a05fc11b0266 0x1b440c281fd089a 0x357c042805d0032 0x6f40068037017e) (w 0x231a01bc01f0162 0x46c0dd80850052 0x3401b816302b2 0x2c40de80690096))))) (q (q (q (q (w 0xa456e4037803e 0x2c401b816f02c2 0x12c006801f00d2 0x341248162803f) (w 0x14e403540298032 0x51446240378032 0x2c6006811b1aaa 0x2fe00c836f01e1)) (q (w 0x2c419080610815 0xe2030c01f017e 0xe606080c504ce 0xe2060c15d0839) (w 0x2bc2d5887b0926 0x21402e80c10002 0x12c0de811b0162 0x316c36882ac815f))) (q (q (w 0xf5c34086608163 0x3d4c058849f055e 0xd0c07080df164a 0x6dc256819d0332) (w 0x35640a280391172 0x64025800d037a 0xdc03080af0362 0xa4033840d003e)) (q (w 0x31e0ad89788163 0xf5c368839900d5 0x3400c81bd0342 0x2c602280b081c7) (w 0x6f445a80c717c1 0x6ec0c6870481d3 0x1cdc7f4806d14b2 0x441f1825905be)))) (q (q (q (w 0x8843e7863701c6 0x85445f82250446 0x6f446188b90432 0x6400f804b001a) (w 0x205c4a540118362 0x37c3ec89390cc2 0x18f46ac814501b2 0x19dc1f18199073a)) (q (w 0x37406380070a16 0x3a4099801102b6 0x124c24582e7092a 0x6f403380b1096e) (w 0x2bc0d8804b001a 0xa400f803700c2 0x2d24368850a8023 0x702058c0190382))) (q (q (w 0x74c0a240e39692 0x3405888c31172 0x2bc0d8801f0096 0xa400f803700c2) (w 0xdc05840118022 0x4402581b1118e 0x3a2c7f440618052 0x19844c589930622)) (q (w 0x36402a834301be 0x19dc06380dd0332 0x19c36880010a16 0x2fc463815b00c2) (w 0x6400f804b0362 0x964006893d124a 0x6f4014801107c6 0x12b4277840a8097)))))) (q (q (q (q (q (w 0x46c09781b90182 0x6401b80110096 0x46014801f037a 0x4400680451abd) (w 0x3fa2008c01900c6 0x34731401f85be 0x1052014c1310022 0x3400880290a82)) (q (w 0x151c36684208053 0x44014800d1386 0x1ac428340118032 0xde04782588053) (w 0x2e2022c0a904b1 0x2dc006805f024a 0x3600883e100be 0x230c1cd8cb114b1))) (q (q (w 0x89411082df0982 0x1b443e780e50002 0x22c4006806b0076 0x96445f8219116a) (w 0x461ee88b907c6 0x8640088d6b008d 0xf8445888c7116a 0x194435a401187c6)) (q (w 0x314271901e8097 0x12c03c82d305be 0x3b842a3816700ce 0x246a02fc9031362) (w 0x173422d814f0662 0x402f86e31226 0x3b847fb89b11206 0xf840238e691fd6)))) (q (q (q (w 0x96c1f1825907ba 0x4840dd8161027e 0x245202fc08903d2 0xe1c1fc839d0cb2) (w 0x1ef4526871f0f82 0x116c2bc85611236 0x147437189131702 0x242c483802109ee)) (q (w 0xc400b85351212 0xf84006805f0866 0x4fc12d83e304b2 0x7a409081bb02c2) (w 0x24ba02fc0110112 0x15e449a802d077e 0x429a84f71702 0x3c1427286d10866))) (q (q (w 0x249c4598121001a 0x249449189211202 0x4fc0b0805f123a 0x224090825b0376) (w 0xf840f481810022 0x461f1825907ba 0xb623c88cf1d75 0x70403384990331)) (q (w 0xb9c19d868508a6 0xb8c19b819680bf 0x17e071805f00ce 0x2dac6e7830303dd) (w 0x3e407d8f5305ce 0x7b4342406181ee 0x66c0cc8023015a 0xccc02f85230a4a))))) (q (q (q (q (w 0xf840f4806101de 0x8e08f815b03ee 0x17e4908031120d 0x20ec49280311215) (w 0x3429a841b00be 0x244c126887680bf 0x32c439b81c11236 0x34bc483854305be)) (q (w 0x240c48089091216 0x3843688355005a 0x3402f850b0a02 0xf8c12c83dd07c2) (w 0x1b40ad81e900d2 0x4408f81f7011a 0x17e32b81c0805b 0x142c030c6d1002d))) (q (q (w 0x18c0118b2480c7 0x7dc046802d000e 0xe2003c011023e 0x75c20f4011824e) (w 0x140f4801103d2 0x6c408d805d010a 0x10c46684007800e 0x3cfa002c0050116)) (q (w 0xf6449640118a8e 0xb608b82188047 0x296c764848f0d69 0x16fc2b984b70bb2) (w 0x6b439e87c10b76 0x17240c388a1021a 0x14e4571839100da 0x244c006842d02ce)))) (q (q (q (w 0x26ac1ed801110be 0x96400687d68073 0x43401c896907b6 0x46008885f1226) (w 0x8e489803b0045 0x8c4da80110ae1 0x962011cf3f0023 0x1c44ac40398b3a)) (q (w 0x18e2e5824280bb 0x25ca008c0111315 0x82c15f406993c2 0x1d1c0d6406b841a) (w 0x244c5da891480e3 0x1e6483890110de 0x2944549853b0381 0x2dc4425882705ee))) (q (q (w 0x24642bd83a30142 0x29ec53c8eab1e0a 0x38cc48c4085814a 0x13453d8a791236) (w 0x2940d188df1566 0x22404289088113 0x2d4a042c0a50256 0x83c43f898b0af6)) (q (w 0x1cfc57f8a530b5a 0x237c61e87430eca 0x6d40d940898346 0x172c02a802100c6) (w 0x242412c85e30112 0x29404282590106 0x152042c3550942 0x106c5c44089820e))))))) (q (q (q (q (q (q (w 0xbcc4bb8a95096e 0x116c49888ef19f6 0x18c79f8a7b00b2 0xa3c53d408b8942) (w 0x29e448c8efb074a 0x2140458f05011b 0xf92042c0a506aa 0x24b2042c0850346)) (q (w 0x212045c9251d32 0x2a4a042cef1001a 0x15040ed820505ee 0xd2a050c0270812) (w 0x116c4138eab09d6 0x3bec79f806f004e 0x79c0d180a114f2 0x3e2c79f40a182a6))) (q (q (w 0x29478280a104b2 0x2141aa81e70bc6 0x2192042cef1001a 0x26445c581d3021a) (w 0x2160428a6a8143 0x12400482af1675 0x359a054c4cf0532 0x1af45d240ad8426)) (q (w 0x12cc1648f38815f 0x112c2428a950152 0x2141f2842d0466 0x2f2a054c3550346) (w 0x2a2408b80f51d5a 0x284427b873f16f6 0x1164036809711f6 0x296c25980d908ce)))) (q (q (q (w 0x264a058c42d16ea 0x2dec0838b8b1c92 0xa640e984ff06c6 0x121405884b7099e) (w 0xb4c1ca40b182a6 0x150479c806d06c6 0x121405884d9080a 0xd547828a7902a6)) (q (w 0xb2042c0850152 0x23ec27b8b7b0fba 0x36422c806d0722 0x296c3cb84b30826) (w 0xb621681a316ea 0x3bc40d1808507c9 0x10ec3ef4085801a 0xe841cf8ab11b06))) (q (q (w 0x27544eb8743072a 0x20f450882eb098a 0x2a646d815309a6 0x2abc264806d16e5) (w 0xa12058c991107a 0x1b401a40b7885a 0x2fe0428f108173 0x3c140a98b8b14f5)) (q (w 0x301452682bc8183 0x1f417a87b309f6 0x116c81188d90aea 0x224088810f136e) (w 0x130446d89190182 0x3c140a98a6b14f6 0x3060a98b8a80fb 0x106c526898f0a69))))) (q (q (q (q (w 0x116c1fc89990f82 0x30408380551226 0x3c14260807d0d9a 0xd547788a7b14d6) (w 0x70c442407d817e 0x3bec02d813106c6 0x246439e829d0f02 0xbbc2a08864818b)) (q (w 0x29ac48c80a9018a 0x16c77d40a982a6 0x35c41a38581195a 0x33a063c3a302a6) (w 0x1ecc6028bcb0a26 0x1e0413e82f5149a 0x70c57281090216 0x116c02d83631096))) (q (q (w 0x9c43788af02a6 0x246c3208be280b7 0x209c43780c700b6 0x300405486cd004e) (w 0x29ac782845b02a6 0x1f40f38f3f1de2 0x16e1aa85e3017e 0xd4137800b0245)) (q (w 0x16047800504e2 0x1b441384c916e5 0x3c440588aaf0d9a 0x2462005ca7b181e) (w 0x12dc26886dd0142 0x2c0028259005a 0x303c78881a314f6 0xfb2005cef102a6)))) (q (q (q (w 0x3bec2478781162e 0x1d2c52d8fcd0e7a 0x1b41b1817b1422 0x10142a0853703b6) (w 0x303c45585cb0016 0xd540428ef11e0a 0x25c015400b80b6 0x340058a788057)) (q (w 0xd9438c83e88017 0x1f6243800a80b7 0x1f42e5825d0185 0x176203ec3550016) (w 0x2b62042c1d3096e 0x8d4316806d0fc2 0x13542fd84590966 0x23e212860f0e36))) (q (q (w 0x303204bc0a51231 0xfe45c587cd069e 0x24cc44281410746 0x14d2050c4c11232) (w 0x1f4c20684330252 0x22943b58b611536 0xe9456d40a984ba 0x166c6e089c50f86)) (q (w 0x24cc05080a90ae6 0x26f44b789b71322 0x10841aa800b012e 0x219204bc07d0346) (w 0x5040668b8b010a 0x1f343c58dcc810b 0x15cc0fe85bb0a8a 0x97468480848143)))))) (q (q (q (q (q (w 0x261452a40859232 0x1dac09f87d31716 0x41c0ba859b1f46 0x6a2054c25d16f6) (w 0x61409f80bf853a 0x2a44e283a50142 0x246412e8b7b020e 0x264404b8085110a)) (q (w 0xd540d184211266 0x1b3400140858016 0x28608881ac812f 0x2a610589c711a5) (w 0xeaa061c0a50005 0xe8c381886f0d46 0x12dc3f940c7873a 0x4fc47f8b8b0432))) (q (q (w 0x25c04240cd820e 0x21653c800b06aa 0x33e00583550185 0x3140d485410afd) (w 0x116409f8c01107a 0xc02888ad030a 0x29ac78280971e22 0x33c0058355010a)) (q (w 0xb1c45640c594f2 0x2c1aa80cf80a2 0x2e00680c5010a 0x1c4a042c57b1025) (w 0x3160a9814b12ea 0x70206ec0271215 0xada06fc3211516 0x1b6c14c83c90846)))) (q (q (q (w 0x109c15b40e18b9a 0x174419c82170d46 0x26f4139899081c7 0x2e00589b081d3) (w 0x2d5a075c7c112b1 0x3be2bc8e4718ce 0x1fba079c64d02cd 0x264c4b8883f1e6e)) (q (w 0x3de29c82e681eb 0x2dac55482c5060d 0x2cf422840f98556 0x62207dcab3009a) (w 0x9fc2e580fd832a 0x4641d8800881ff 0x2dac76b80f904ca 0x2630687ed0556))) (q (q (w 0x13cc103844d00bd 0x265a004c69f0012 0x6843c18ab3009a 0x1ba41ac833f143a) (w 0x96202fc30b067a 0x7bc61284fd01f6 0xaac104805f0622 0x2dac1698c9d0a9e)) (q (w 0x2eb4209881d0c7e 0x151c306800901fe 0x2c00481a301ea 0x24841be892c80bf) (w 0xb4c64f88291246 0x7043e686310f16 0x2f5465a80f513d2 0x2402f84b709e6))))) (q (q (q (q (w 0x2c03080ff0346 0x68c6988b6a8013 0x2407b80090016 0x1ac12840098016) (w 0xa24480405f8ed2 0x3d648d847f1212 0xfc207bc3f50b75 0xd6c06240f985d2)) (q (w 0x3fe6c9892081f7 0x151c1ce824f10a5 0x8c42608001103e 0x378c1b680ff02a6) (w 0xe741278d3a8203 0x416034890b0856 0x189c1af80130fc9 0x53c31f884d0b8e))) (q (q (w 0x249c00086750a8e 0x248422d89011166 0x1e3a087c92d1246 0x83414b8327121a) (w 0xe1c1c28255069e 0x1e2c38f83ef07da 0xe744f48b8b0f9a 0x54c36b8001103e)) (q (w 0x1d7c709410f821e 0x151c40f8855073a 0x40408789090002 0x4062f18841020a) (w 0x128c1a787b516f9 0x26fc14e8a1313b2 0x326a082c1530982 0x2241a78f291496)))) (q (q (q (w 0xe940a9829d13b2 0x3fc0828ce112e2 0x3e2082cde306da 0x86c6d240f986ba) (w 0xe0c1a287db043e 0x282087c14d065e 0x22463e40818102 0x3e4040810f0116)) (q (w 0x29345588a6f03f6 0x1f1c3e1878b0e8e 0x15e42de87cd0f82 0x24d4490892f1202) (w 0x22e2f189271166 0x15e452b80551225 0x241c48a8107074a 0x54c0d1818f1236))) (q (q (w 0xb2c1a78e468143 0x304086900081f3 0x1b5c04580a101f2 0x1742045c101020a) (w 0xa2c4618d490a16 0x8438081c11966 0x2862e5870f00aa 0x1d1c64d808101f5)) (q (w 0x2fc4f487cd0f16 0x190446682e905ca 0x1a1c12c80a112f6 0xe944be88c10016) (w 0x151c5fc40819246 0x260c484800b0102 0x404082808b12be 0x206005800900c2))))))))) (q (q (q (q (q (q (q (q (w 0x1a44c983351215 0x404040892512e6 0x26005800900c2 0x59a040c0f30d05) (w 0xb9c040404b8096 0x2860048ee08117 0x252205fc2f70115 0x3fac023900508fe)) (q (w 0x139429c82a1017e 0x2c00481a307ca 0xdec80540bf8142 0x407c80283a50af2) (w 0x1394000804b1fee 0x2c05080bf1fd6 0x15e432140bf8012 0x26ac7fb900508b6))) (q (q (w 0x1734000814f09ca 0x2c05f80a11fd6 0x2860048e690012 0x3b3a05fc8fd0355) (w 0xf9465c88ad007a 0x9743068167082e 0x3942e5854303d6 0x43409f8b8a807b)) (q (w 0x59c42680c1964e 0xc12e80ff0a8e 0x2c9c09f824e81e7 0x151c0b3886101f3) (w 0x7ac12e89bf074a 0x59c060886681f7 0x3060f5825d0a8e 0x4fc3c58c911715)))) (q (q (q (w 0x59c1fc8b270f9a 0x97407d84c10182 0x59c07c88528183 0x3044b883a50a8e) (w 0xc0f5803d01e6 0x18405081a304ba 0x115441e403d8016 0x3bc422d8f1b1802)) (q (w 0x3cfc3668a6b1e22 0xd540f38001014a 0x3e67c58f668183 0x241c48080fb9226) (w 0xd540f380c11212 0x300441e40c18bc6 0x172c09f84590406 0x394028856d0ad2))) (q (q (w 0x25c5358f1104ba 0xc0608355014a 0x14629f80c106aa 0x399c18783a90189) (w 0x8ec11b88010712 0x294c3d3820b06a2 0x9e439f8743141a 0x30601d8e830106)) (q (w 0x3162df895906d9 0x14400880c11ecd 0x118429885f48183 0x30606080550b96) (w 0x25844b8828713b1 0x30602880c112be 0x53c40f88f51bdd 0x15e47b840ff8d3e))))) (q (q (q (q (w 0x215c433886102a6 0x406008854717f2 0x404082c54710a5 0xec0608089021a) (w 0x30600080ff00a2 0x1f343a386651ecd 0x3fc49a892312b2 0x40602889250002)) (q (w 0x40408685471099 0x17fc37340c18182 0x36cc20d866d1e7e 0x1c1404187990c7e) (w 0x3aac1ed83cf04b2 0x10c3158ab10f4e 0x3bc40d48c7d0e86 0x2362021ca7b0982))) (q (q (w 0x2244db845b203a 0x3c4478d84c10086 0x1b3453580591de2 0x3040288a7b014a) (w 0x242c4ac891a8087 0x210407d40c19212 0x1f0448385e30182 0x240448489d90e7a)) (q (w 0x3e62f180f88183 0x1540da83db0365 0x355a080c5cb0042 0xf6c6f182591792) (w 0x842e5810100c6 0x1e9c06080f90046 0x242448589d90e86 0x3ea060c901120e)))) (q (q (q (w 0x241c48485e300aa 0x10c06081071202 0x5c368804380a2 0x97407440438086) (w 0x20c04b8f050076 0x1b4402883db04b2 0x2182060ca6b0086 0x106c22788571076)) (q (w 0x59c29a8cb90a8e 0x224086825d03d6 0x9640418051020e 0x1b44060804307b6) (w 0x264c40c8dd081d3 0x1a9456c40f9924a 0x3e413980f31df2 0x32e4008813f089e))) (q (q (w 0x59c2e385cb164e 0x1d9412e80e503d6 0x1cfc3a18a5315fe 0x14404180e9035a) (w 0x30402183db04b2 0x43408240e98da2 0x6a4192859e81e7 0x4409f844f04f2)) (q (w 0x171c2e58b271972 0x97407281eb02ce 0x3cc49083db04b2 0x14406086d101d2) (w 0xc00b80518086 0x2b2021c04300a2 0x284442640518432 0x9c42a3806d17f2)))))) (q (q (q (q (q (w 0x15a056c107021a 0xa9a02bc5e30a72 0x3061bc8d2303ea 0x96462a8d0d00a1) (w 0x142c47d888b08b2 0x2424489806d09ee 0xc02a827116f6 0x10c2f18107085a)) (q (w 0xb2074c90100c2 0x16fc25b83db03e2 0x6bc7b3402d8b6e 0x101405b806d1226) (w 0x1cf43e0802d14f6 0x3a4001890913b2 0x240403080430bc6 0x37606e886e816f))) (q (q (w 0x1cf426387c101ed 0x276448a8b8b0daa 0x24247038bf31216 0x3a400181670a7e) (w 0x243448080b70dae 0x2de03080430bc6 0x148c2dd89ed0565 0x5d406681850ae6)) (q (w 0x29ec12e8b7b020e 0x394067c0cf019b 0x2762074c0610086 0x1d1c38f8259202e) (w 0xb405887cd000a 0x3bc421681a30b6e 0x172c79f86cd137a 0xf6c573402d853e)))) (q (q (q (w 0x296c57f84590c5a 0x76c0aa84cd0e7e 0xb453d80ab0a82 0xa7c2e385cb1e7e) (w 0x1b3477880a51e36 0x18407480b70346 0xa52016cf050086 0x151c02b8b7b0fba)) (q (w 0x68c2a1816704ba 0x29601680610086 0x234476d84c705d9 0x54c27b8a8916e6) (w 0x216442288610e7e 0x2b45fc8b7b0022 0x1840838089021a 0x151c29f80a5016e))) (q (q (w 0x59c571806d17e6 0x2ae021842d005a 0x131c5b4838d0fa9 0x2b64ba897d1306) (w 0x1f7430380cb00a1 0x269c4df84f7098e 0x2b44ac8575014e 0x3fc22c804f0022)) (q (w 0x12dc2b98a5b1736 0x2bfc3e085bf0b76 0x2ac0d6873f0e7a 0x14fc05280610bc6) (w 0x2b8c0368bf30902 0x10c216802d02ce 0x2f141a88ad8814f 0x4600883db04b2))))) (q (q (q (q (w 0x42055c3db03e1 0x1cfc3a18a530eca 0x14fc05389731422 0x10b40b38ae300da) (w 0xb405580b7014a 0x24d2008c04300c2 0x16ec4ac857301fe 0x2134514873d0f82)) (q (w 0x1b40088923124a 0x59c29f854715c6 0x2dc01680a5085a 0x142008c04300c2) (w 0x1742016c117023a 0x1c2021c52f1a92 0x16fc0a987cd17f2 0x34008407196e6))) (q (q (w 0x8e011898a8023 0x392052c0111dc1 0x29e05280110b9a 0x3b4190887b0039) (w 0x33ec0328751184a 0xa9c06083731bd2 0xe744d881f90192 0x1dec0b98c03104e)) (q (w 0x173448d85790c82 0x29401182790022 0x381c484890b04b2 0xc7a00ec915014e) (w 0x19646a879d0a16 0x173400e85fd1362 0x4407880a50022 0xc703401d87b6)))) (q (q (q (w 0x2b64ed80de814f 0x4012058c01101e1 0x182400082890096 0x26c448481a31bc6) (w 0x40145dc804a816f 0x26c439e82870f82 0x209c03680ac8183 0x2dc0608e210356)) (q (w 0xc48489b10a72 0x242c0528259014e 0x2c400e83db0022 0x2c4053401d801a) (w 0x39cc41340a5814a 0x15445be40ad84b2 0x251c258863f08b2 0x2de036860909ba))) (q (q (w 0x2b6406d845d0471 0x2a243b2838916fa 0x1d0c14d83a714a6 0x380c46880bf0e7e) (w 0x2b418280b71422 0xff4484891b0af2 0x243405289b1039e 0x96413c80b11222)) (q (w 0x68c2e6802307b6 0x3d2052c01d0022 0x20425b829905ce 0x26c400a83fd0a72) (w 0x740588ee10006 0x4473480a50022 0xfac00884e5001a 0x124c10040118022))))))) (q (q (q (q (q (q (w 0x22b200ac0ff03d6 0x762ec84630926 0x19c0438fcd02fd 0x21e2168ae309a2) (w 0x21c4f881711479 0x261c37a8869073a 0x1f0c38f8a4d14de 0x25646d387cd0f82)) (q (w 0x226c44c88a91532 0xf7401180111122 0x59c2238015003a 0x3c408986d10156) (w 0x5600885e10022 0x3bfa043c0110d51 0x44a052c01107ba 0x1f92055c01103d6))) (q (q (w 0x171c5a680ad971a 0x9e405588a901ca 0x2ae00888a31122 0x3c4089800101fd) (w 0x30741c040b18022 0x226405888a91ba6 0x225c44d88a30156 0xec00888910046)) (q (w 0xf7451e8891014a 0x178400a80110da2 0x37b451e40158022 0x2c600881128157) (w 0x2c400a83f70855 0x51c45140b78da2 0x208c0558b42817f 0x369c05f886903f2)))) (q (q (q (w 0x4444888a31152 0x8c05b801507ba 0x3a00ac087014a 0x3e1ee80150022) (w 0xf9200ac21917a1 0xb3412c4023856a 0x2961678258810f 0x962049c09304b1)) (q (w 0xad460440998132 0x2de15a8d568157 0x96205fc2b51ad5 0xad47ed40c18586) (w 0x32e31a82588193 0x27a06dc2b50f2d 0xad41c8409f856a 0x3a615a8c2881bf))) (q (q (w 0x6ca076c2b506a5 0x1ab412c40f3856a 0x3de15a81f081eb 0x96207cc1cd04b1) (w 0x1412c402b8056 0x3e006800e800b 0x3e00780110bc1 0x2c207dcbbd0ded)) (q (w 0x1962007c00f0a7e 0x3c2f040b18a6e 0x7ac000400f8022 0x3c01140118096) (w 0x4060e3816681ff 0x133c23280c10d05 0x29044ac40c18c9a 0x1c41541058ef2))))) (q (q (q (q (w 0x4463ab8890821f 0x3c078807d0225 0x15415680f280fb 0x19ba079c5cb0042) (w 0x110444d411585be 0xdc4154117801e 0x24ec72380ef0992 0x3be49e894b128a)) (q (w 0x3d4065804300a9 0x1b4407b80438b96 0xf449240cb81e2 0x24ea07ac00f123a) (w 0x252c4198e4701f2 0x1b4407c4119927a 0x3c08c800901e2 0x3d4044807d1082))) (q (q (w 0x1b44311802f0196 0x39449d400981e2 0x24f44a588331c8e 0x1a1c4b040f9801e) (w 0x2407c803d131a 0xbc04480cb01ea 0x1f44208623001e 0x2607886d10b96)) (q (w 0x1b4400480f30eae 0x3403e853f01e2 0x2413f80fc8013 0x3c403e86d10b96) (w 0x15c01b8e568013 0x19419b84da80af 0x1b44004807d8f3a 0xdc7ee8a4e8113)))) (q (q (q (w 0x14e40ee884d00da 0x247407a842d0a8e 0x1394782892f001e 0x10b457181668197) (w 0x3f60b0818481f3 0x3c1429f80cb0221 0x290402986b48197 0x384415287890c7e)) (q (w 0x15cc31f8e9480a7 0x14c1ce881f0f5e 0x3fc0c3892100a7 0x3c0c04485cd0a72) (w 0x3c48e80090da2 0x46649280cb125e 0x151c08dc4451245 0x3c407a8167003a))) (q (q (w 0x24d449282df0da2 0x32c08c86cd1266 0x3d6007891d125e 0x104c06fc18701bd) (w 0x3f4491411d82ce 0x3a5402685730af2 0x139408e8921054a 0x190449980f51122)) (q (w 0x249408c89350d9a 0x2474004892d0da2 0x136065892f001e 0x134366853f1265) (w 0x2c089404d801a 0xe478a40cb801e 0x10b420684490c26 0x213a01cc69f02ce)))))) (q (q (q (q (q (w 0x20cc2a380f58886 0xe7439a87c081fb 0x11244398ed500ae 0x3f40b38039081a) (w 0x24f40f5893b0612 0x1b4434f804d001e 0x32c00480890b9a 0x1e245208f8c8073)) (q (w 0x3c01e405787e2 0x35e428581ec81fb 0x2b8c04980a500a2 0x2840b3842d007e) (w 0x3c01c853903d6 0x2242e686d10d3e 0x10fa01cc0cb0012 0xe744118a0f1486))) (q (q (w 0x151c22480051086 0x1d5c44d8167085a 0xd7c1ce8ac2807f 0x129c421881f0c7e) (w 0x225c2a380010cea 0x224c45081eb007e 0x1d5c2e3800f0072 0x1b4400480890b9a)) (q (w 0x9b401540018196 0x14e40f582b31382 0x228c07e87571146 0x3c0008945131a) (w 0x2404485cd0eae 0x600680cb0da2 0x400781a30045 0x3c08e80228057)))) (q (q (q (w 0x32c04485cd0da2 0x225a011c0090002 0x224c44d88a300a6 0xe4018804c8073) (w 0x32c000802b0046 0x6006800f0da2 0x74427810d01dd 0x3d2011c1670a8e)) (q (w 0xc540c28547027e 0x15e407d402b801e 0x40c015893b0612 0x224c01189391066) (w 0x13436880f10eae 0x252c00489430196 0x34007893d0002 0x25644f582ee8047))) (q (q (w 0x151c00e884f1276 0xa2449d403f82ce 0x20cc6ca81030056 0x8c07881a3007e) (w 0x4065894b127a 0x3c368804d0012 0x3de408781028057 0x224c08e89391066)) (q (w 0x13436880f10056 0x244a189450196 0x3c49e80011296 0x20fa011c00d0046) (w 0xd7c086806d0146 0x219c00e8ae3000a 0xf42a38167085a 0xae004800f1152))))) (q (q (q (q (w 0x296c41884590c85 0x1c425b84c91d36 0x74571800500da 0xf42a38167085a) (w 0x43688009001e 0x1d5c06580f10046 0x1408b403f809a 0x240b3842d003a)) (q (w 0x32c07880010da2 0x2b45b440058eae 0x39445685c708b2 0x225c59485731532) (w 0xe9401f802f000a 0x32c00086d10056 0x1343ab80f10046 0xae00e809c800b))) (q (q (w 0xf42a3816710c2 0x1d5c00289bf1146 0x4368800f01e2 0x34fa002c0230196) (w 0x59c42b801d00d2 0x134368800f0a8e 0xbe00089930196 0x215c593813f1a7d)) (q (w 0x28412e854702ce 0x1d5c023889b005e 0x1b4400780051326 0x8c0658001009a) (w 0x2b8c0368a4e800b 0x59c21688671152 0x25c2017c547023a 0x25fc3e6802f07f2)))) (q (q (q (w 0x32c00086d11e8a 0x8c16f80f10012 0xbbc4bd403f800a 0x59c42f88a1003a) (w 0x25a2023c547023a 0x1cf4520804707f2 0x327c7f487810f12 0x13436882df007e)) (q (w 0x2400280230196 0xac451403f81e2 0x151c08e816710c2 0x26fc01180cb0da2) (w 0xc4451402b8002 0x3c401f802b01fa 0xae0028023009a 0x26344c5801f1325))) (q (q (w 0x13400480050056 0x600680230002 0x3c005875714e9 0x7e04c8404800b) (w 0x4011c53f0195 0x2244223803c8003 0x3c48e80cb0002 0x10aa015c757124a)) (q (w 0xc63ce8065066e 0x59a015c02b01e1 0xa8201fc0e90cae 0x1724223804783d6) (w 0x2401580f1007e 0x401d80cb0002 0x3c434c81de8057 0x3406580010056)))))))) (q (q (q (q (q (w 0x3c01d891c8057 0xf4088403f8002 0x3c01d8925088e 0xfc00080cb01e2) (w 0x34c08d404d801a 0xb4c448854702ce 0x24942238277007a 0xfc007803b126a)) (q (w 0x402680c90b92 0x2406580f10056 0x223c000c023001a 0x5a004c00f0016) (w 0x75c12b40238002 0x3b8401885cd0096 0xf44038402b800a 0x209c71d84c9045e))) (q (q (w 0xac0368037010e 0x1477080310b9a 0x223c48589151202 0x1f0c4ac402b8002) (w 0x3b84001890906f6 0x246c1d2888f1216 0x3c48189010056 0x1fb2015c7570002)) (q (w 0xbac02b83590ace 0x240c07c8037104e 0x8c4858915001e 0xee00080050056) (w 0x3c41384c902f9 0x3e201ec001122a 0x242c01d803d006e 0x1401580230086)))) (q (q (q (w 0x3400080410002 0x2a01bc3eb0057 0x3c015888f0a7e 0xdc015801f0002) (w 0x2c0608166803f 0x400f800f111e 0x29c037402b8eae 0x209c77080311236)) (q (w 0x240c00f800b008a 0x17344898901001e 0x4020802b0002 0x223c223800a8057) (w 0xac00f800f0002 0x1414014400b8eae 0x2e006800a803f 0x21b45bd811f00ed))) (q (q (w 0x8cc06f84ff0d46 0x8c04b8909011a 0x400789011232 0xa600489b10016) (w 0x14dc04a8187017d 0x26c400586c9080a 0x448c80290012 0x3fc0054029801a)) (q (w 0x16a451683d48057 0x12c0b38e3b0892 0xde014869f001e 0x271c2f485ed1581) (w 0x3542ae403b85be 0x1ec39e8a4d044e 0x240a01fc07f0706 0x13d2020c001001e))))) (q (q (q (w 0x10e239809104d2 0x96a022c50b0561 0x22c2026c0950242 0x12c01b8043008a) (w 0xa402680010a72 0x2ecc48d40378056 0xb7c0018909006e 0x4480890b122a)) (q (w 0xde77080410016 0x244c1db807d1235 0x2404486890b122a 0x2c000800f1206) (w 0xdc2e68ee10052 0x400b811c806f 0x2c01b802b0052 0xde08080288057))) (q (q (w 0x31c1f6863f108d 0x38d41d883590d6a 0x171c2e6808f0c1a 0xa400b869f0062) (w 0x1b8c480800f1206 0x5e00580011226 0x95416a810501ad 0xc484805d1766)) (q (w 0xe9448684471dc2 0xdc37180171236 0x3c48189011216 0xa4015800b0002) (w 0x2e00680290a7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,14697775158),(2,16644522030),(3,123155973906577),(4,16644522142),(5,1695930),(6,33),(7,1581242),(8,1139547610694664306),(9,8701401337294232373236341236031513),(10,9150666051473898553478),(12,442401),(13,1022662088029581465168818470943),(14,1040451924339040370),(15,1121513417150193778),(16,129208119517298),(17,1523827),(18,131953945624688),(19,15100780598),(22,1040445323644952714),(23,41875732759207023898722205702895829039),(25,309519165923762285324668370958),(26,127007485796494),(28,344407132413691494812243957335319178903582),(29,747749939867752461023859564586),(30,76171182126821595641815072),(31,8377637925548612413358645560205327),(32,1523776),(34,136901345566834),(35,1139547611097317490),(36,16980254908),(37,1139547610694778994),(40,1040445323175084166),(41,5132066158321991996705743103713312),(42,129208119640178),(44,136354274689230),(45,3925101312742167678799194081404364583195639833),(47,1072086299564922611997035716622),(48,115),(49,76473450479741743960539250),(53,166029410197518),(57,1085484072321990795),(60,4868357723081329061295083405885472),(64,1121528814138687664),(66,29319808766378283138105373),(69,9187564045424397779089),(70,623996741465653851740063580192),(75,14697832562),(77,53497365846896096621805582),(79,8892285521558575898671),(80,554663031657942712200563261471),(84,11142914320168420458531),(85,5132046386646391757549858316222511),(87,8634071641874446803142),(88,9335137995815923449970),(90,264946674421302480245042307089),(91,1040455772025176111),(92,127007485796367),(93,105563720712225),(94,12322780866295170981919),(97,1117025213437395058),(98,106394327545140724812750880),(100,76171514199766513923932207),(102,5030609578618569501703274756309023),(103,614088083327439572774439616543),(108,136354475909272),(109,7674777888648294653999),(110,6442893340),(112,626472622171603138407065837682),(113,2821381867769768285201828621824797949308256370),(115,8634062628076712550547),(117,1855551772463685664),(118,1040455772629434415),(121,8671010148422664470575),(123,1058472919917543471),(124,136904701501582),(130,1418702608608747552),(137,16643448862),(138,13577312604388730609711),(152,15100780689),(171,309519165923766780676683456544),(175,614052415218981403631745884192),(179,2040012),(186,14698537099),(193,124259512238194),(194,120960977158258),(224,14228750536),(228,23878683284364725808521241),(232,1058456975187476648),(233,1671321),(235,1810641),(236,139103053766856),(237,1843404),(242,139103322112160),(243,1058472921126355058),(245,139104932814962),(271,14905419600110310195234),(272,92918531571846),(274,99515601338502),(275,1002817873374779577945752330262),(277,34155954793723862473629710),(281,127008425853042),(287,15436316700),(288,10847144912192706764806),(291,15089589791725851959306),(294,139103053611165),(296,8782530966035846037480816169443342),(297,1621361843598065703),(302,14698569842),(309,542281209391555010140188172302),(315,136905372786864),(323,1292601819042373664),(328,9335174024610526486642),(329,1288114707726852110),(332,132505379938511),(337,120406859235442),(352,1085484072322023622),(355,123709756661963),(360,264949393471234821048244518918),(368,16980386013),(371,132505379938449),(376,7159938197743712403565036066562062),(395,11289920815357093109778),(396,1121520564580032626),(397,1837523629186318408),(404,15100739608),(426,2031731),(433,136352327991353),(437,195614173428586314130256011281),(446,37782879903088132489469969),(455,9335156003616356540603),(458,19647110820264355939172366),(469,9335137985368885264541),(478,1085496717511106767),(479,1139547611097432178),(480,14942313110800872046621),(481,120406858940439),(486,9335106467318923386994),(500,123323420671525002857275424),(501,1884385),(513,43221496380180544797007894),(514,127008694198414),(515,132505043869831),(519,139102919499930),(524,76473192207307015183794383),(533,139104932561010),(539,8296297847301297351307029624668192),(547,136905372786895),(548,1139547608681250930),(559,1072086299564918101250582765585),(573,8634062628074497851506),(577,1630361895557537869),(606,86441110935733452277014553),(628,1085494517279621265),(639,14295916658),(641,1139531116543623282),(643,134154512908402),(645,14161174642),(651,11807033183448947097632),(679,76171514199766513923891408),(689,1085496716772851885),(703,1013393482733314071),(723,1139527816330846322),(727,264946977058585738679398121486),(741,129208120270962),(742,15705358563),(745,10551830369978246414353),(772,927828388281180175),(773,13282196222757367775272),(779,15436611648),(812,9335137995815051034738),(816,1139547609016713330),(819,9298240006262598221958),(835,34155069282441135797829663),(842,134705409843314),(846,842271545871089778),(847,139104933027954),(863,563003284097728541),(866,19647073926784454924361742),(877,139103389261938),(878,36574175444396339576037408),(881,1053944571010342955),(882,15200626059232449781792),(887,279803768724115270662749421593),(894,160949132097932087276167487502),(896,136904366006386),(912,1531950),(926,3383583),(932,986399381619105906),(938,3186983),(939,1302574),(940,3350823),(944,19647258389713345988214801),(946,3481903),(952,3383607),(965,3547457),(976,134155586986098),(991,1035908187906162790),(1006,14094033031),(1020,1121511768487010418),(1023,544756488992145071750031548561),(1026,11585118278274758623261),(1039,1139547609687883890),(1049,8855365002463449587776),(1060,990912327095312498),(1078,139102516559986),(1086,74962293205176722878677106),(1110,120960977551474),(1130,1139547610090717298),(1132,24181431311140196295327758),(1134,23879015370781403396653070),(1139,1032495794575179479080858001434),(1141,76473450488742895968469198),(1184,124257364500594),(1196,1585335794821455904),(1218,120406120915058),(1237,15705358442),(1240,2031846),(1249,1008911880251703329),(1261,1058459725644046478),(1267,3383599),(1284,11806425149669892284448),(1299,14508844018487257410519054),(1300,10551974489564368805902),(1308,19647258394216945615552526),(1312,3514721),(1318,3383643),(1319,2398324453952106733582),(1325,127007553347786),(1329,19647110820272602746191886),(1333,16644685902),(1335,3416445),(1338,16644292638),(1340,16644571200),(1341,16644833376),(1346,3383631),(1356,9298167939323516395550),(1359,19647110820264355939139598),(1363,14508844000472858901004302),(1365,23879015370789649801011222),(1368,3481969),(1372,3383659),(1384,15100788766),(1407,3416427),(1416,13577366650333239574576),(1438,3579082717203525926944),(1445,648548036309671951),(1457,11806479192865420607517),(1460,13356005721448725102666),(1466,8634116677870720508108),(1469,127007687565462),(1479,1139535512979595432),(1485,1058460275534569670),(1490,8634058125577939419334),(1493,115462614106247),(1496,128657491878089),(1500,193528878342176),(1501,111225344855148633803726895),(1516,1058466323049701515),(1522,309517351944682983435171766286),(1525,9298244509318241714379),(1532,981868287690530839),(1543,16644694215),(1546,1139544860908806301),(1552,15237573604870793191453),(1559,15436218384),(1611,9187564032779745624237),(1615,11806479192865622065184),(1622,136349642924089),(1624,309514329630138468605683433504),(1625,129207784546474),(1631,711652314142883979),(1634,127558852821199),(1648,9298140911124588765262),(1653,11806479192865420779552),(1654,117269494144196338226946082),(1660,122105197422654854925770786),(1661,98967590600758),(1677,3579082731498653696032),(1679,124806650757288),(1684,13024518314303406080032),(1685,932325396946477110),(1691,10551947455322220896270),(1692,226505905635360),(1699,19647258443765338347929626),(1715,127008761307302),(1716,1058472916629209118),(1718,76473561110659443088392348),(1722,96718234826095207838384153),(1733,1585335794820972573),(1736,15436333086),(1747,8855491084563197567006),(1767,1121528812594897041),(1777,1080977166776803382),(1794,1035926881885814886),(1799,279803768724178316658479456278),(1803,23878056036510077672480790),(1804,2398328957001978265617),(1806,9298194926832661831741),(1816,1058466322915647623),(1817,37783396411922745173442592),(1820,1085497267669303441),(1824,7708172341677700124820318760296474),(1838,1085491220019667089),(1844,15436873824),(1856,1121528812259319953),(1857,10551893420373096783894),(1874,5111523776171343925250159546908719),(1877,16644276252),(1887,23878388113937700028153887),(1900,32342344752912628957028366),(1912,16644784218),(1917,16913465468),(1919,15771877406),(1928,16644964464),(1929,15436283928),(1948,72846414748459278496555184),(1951,16644915306),(1959,1058470170803527819),(1996,13614206068893428342816),(2010,1085496716705276043),(2037,15436824666),(2043,15436726350),(2050,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x240c44780030141 0x1840058001001e 0x1e2014c757002f 0x448d803d000e) (w 0x246a015c0170016 0x24244d88cb100a6 0x241c6f1800305be 0x400789031202)) (q (w 0xc601480230016 0x401bcde302bd 0xf601480410016 0x241c07980530055) (w 0x10401e800b0002 0x5c01180290062 0x5c0008914802f 0xfac00bc0011216))) (q (q (w 0x1b8c0a48d468053 0xc07983a31212 0x9c1aa82df10de 0x400789031202) (w 0x5c01480050012 0x5c29f8001122a 0x21bc371836a800b 0x24040138907104e)) (q (w 0x2c000800f1206 0x3400240178eae 0x2840308002800b 0x1040058001001e) (w 0x444780090a7e 0xa63ab8009801a 0xae00080230005 0x209c26182dd0169)))) (q (q (q (w 0x116c042886f000e 0x18c3ab89130dc6 0x242c0618909011a 0x3c4818901120e) (w 0x8c004800b0002 0x5a018c0051362 0xac0f380591cba 0x8c00480050016)) (q (w 0x5e00680311362 0x1402380071d49 0x240c00b80230012 0x2c4838901001e) (w 0x401589091216 0x12dc04040078052 0x1f0c64f85bd05a6 0x201418688e70f06))) (q (q (w 0x2c023891b020a 0xe8c0118017000a 0x15ec00c800f1206 0xac48481491216) (w 0x4003886f1202 0x2143718756800b 0x2424002891308b6 0x242c003886f0056)) (q (w 0x240400789030012 0x14fc000800b120e 0x161bf8001802e 0x2003c3d90001) (w 0x9400040098e42 0x3e14680008017 0x200bc69d0001 0xf14000401982d6))))) (q (q (q (q (w 0x1600283168047 0x2012c3e10001 0xe2c0004029872e 0xc63a480008057) (w 0x201ec3190001 0x1fe4000404197b2 0x13642480008087 0x202bcf4f0001)) (q (w 0xe3c000405981ce 0x18e5c7800080bb 0x2032c9410001 0xa440004069982a) (w 0x246c1da83ee8003 0x1be481802710de 0x1c610680a9116d 0x3b203bc2d1057d))) (q (q (w 0x1e66b38cc504c6 0x1ee1b383ad07d9 0xb5416c805b086d 0x1e043e0805b87d2) (w 0x90413d82be80fb 0x1fe0858759048e 0x33b43aa824100ed 0xd94675407785b2)) (q (w 0xfa43e6878b00ee 0x34408582d900fe 0x1f439e81ab1d06 0x1de03e89e70106) (w 0x116c05e8a8501d5 0x175c08a899a80ff 0x18400840818baa 0x172c21480b68023)))) (q (q (q (w 0x48a042c0610012 0x21e2e5805500ca 0x22600880611362 0x4404480211361) (w 0x84043401180c2 0x214c1af8906810f 0x21e03080868113 0x39a400dc01b07d1)) (q (w 0x1e0416f8ff7200a 0x364450487891482 0x279c55880710102 0x185c50487810f0e) (w 0x270c00480870022 0x8aa038c0610016 0x3afc73489111bc6 0x18400582df0106))) (q (q (w 0x223a040c0890012 0x204046c84306be 0x270c04380710c2e 0x212c02d891a80e3) (w 0x1f202dc90d1216 0x40147348f13132a 0x1f04035805b0da6 0x1d0c39e87650f02)) (q (w 0x16e0418a9f1d06 0xb4c16e808b104d 0x1f3400d406b8012 0x1ac1f8805f0f02) (w 0x14e408688af121a 0x26c48028e691e26 0x3fdc004808300b6 0x1f342dd401b9dfe)))))) (q (q (q (q (q (w 0x3fac02f80818af2 0xd7c486800300d6 0x20c8028e691e26 0x23465680610012) (w 0x6c65680890a72 0x21c30b89c300e2 0x2d8c43740118022 0x1e0200dc91b004e)) (q (w 0x42038c86f1842 0x16fa008c08707d6 0x18453c80471066 0x224c25e873d0f82) (w 0x2442789391206 0x24ea043c9c3127a 0x153c5f58959115a 0x16fc25b88330c1a))) (q (q (w 0x184043894b14f2 0x1cf43e08011127a 0x24e44818893097a 0x185c4e18009109e) (w 0x215c527890a810f 0x11c00582df00a6 0x14e004808300c2 0x14c343803714f5)) (q (w 0xde030800b0012 0x257a045c06103d5 0x35d43c4808b0026 0x214c4838a6b0112) (w 0xdc4b188bd12c2 0x4e03080090016 0x20f427481d911d5 0x12dc26182d30d06)))) (q (q (q (w 0x974432826b149e 0x29ac0418003012e 0xde0048061008e 0x3aac01185a70cb1) (w 0x20c01b8ef11db2 0x11c53d8f3f14d6 0x4403080090026 0x2422009c0871386)) (q (w 0x242c0018de30066 0xb7c34389131236 0x2404180610016 0x20c75f86fc8067) (w 0x17c0408908806f 0x243448d890b0006 0x18413b82d3006e 0x28a2040c0090106))) (q (q (w 0x219446d807d0e7a 0x20c36680371346 0x242469489588117 0x2434425800300ee) (w 0x3cfc77d808b115e 0xcc040836314f6 0xce2f1800900c2 0xa8c23d8059197d)) (q (w 0x6a409f80c500b3 0x1e043c4873d1482 0x184004800b1aea 0x25c44b080871386) (w 0x241c429810d0022 0x97467085ba80ef 0x347c3c480431482 0xb4c18182fd07e2))))) (q (q (q (q (w 0x20bc03b82770192 0x29ac044810d1c32 0xcc4b08853120e 0x21c4e180110012) (w 0x3fda009c01300c2 0x21c4e189b100a6 0x43402d40338026 0x1f470b404386be)) (q (w 0x3a0c555873d0bde 0x16e27b8d1a80a7 0x41c03f841b0a6a 0x3fac2bc845b00a6) (w 0x22bc48680031222 0x40147348f130086 0x3fdc03080091356 0x21c4e180110066))) (q (q (w 0x11c01c40138026 0x2eea019c0610012 0x246d3800b1f32 0x1afc434403980c2) (w 0x2262021c0590032 0x1e24520804312b2 0xe413b82d307e2 0x1b4c44f80331152)) (q (w 0x270c008806114ea 0x223c1af889b112e 0x4e0098843010e 0x4c019c53f14f1) (w 0x11c05889b08073 0x724343839d0016 0x33e2021c0610012 0xf0448c851700f6)))) (q (q (q (w 0x1cf421c853f0f02 0x34dc46c88dd0b5e 0x2424437845b0286 0x24344898003004e) (w 0x1840418043115e 0x14fc53540438012 0x4401c8043008f 0x3aaa01cc0130652)) (q (w 0x3bec41e83b50262 0x30bc0988e1c8087 0x2c169804304ee 0x1b4c01b81c91c32) (w 0x15fc1af86cd0d0e 0x21ba021c0610012 0xc013890917ca 0x20c02189131236))) (q (q (w 0xcc02380610012 0x4c00883290072 0x940098ad1001a 0x14b45cd81668023) (w 0x4e030804b03ae 0x4c330802b0855 0x3dc4d8401380c2 0x4400980610012)) (q (w 0xce015886c8027 0x1840b380010891 0x1344c280508003 0x15cc5d280db0966) (w 0x29042df85bb096e 0x29e45048a7b0f12 0x10b4004800b01b2 0xe6030801106c6))))))) (q (q (q (q (q (q (w 0x6b439e86e514f1 0x1a5429a8a75020e 0x296c036848f0dfe 0xf3420281db05c2) (w 0x10b400083630072 0x4c004801100f2 0x8fa000c0610016 0x10e2b9857b00d2)) (q (w 0xe7440f824d1ad9 0x39a47f58043167a 0x14fc2a1861705be 0x2c004869f0f42) (w 0x4c00085cd0db6 0x600089b100c2 0x18414c80330091 0xc06681128067))) (q (q (w 0x1e400980d916ea 0xcc03084470012 0x3ce2001c0110002 0xb1c23e80ab0166) (w 0x12cc001841903ca 0x10b40198a5b01b6 0x400880130012 0x7ac29680ae8007)) (q (w 0x1b6c14c83bf11aa 0x1f7400b404380c2 0x5d412e818301c6 0x19414c804301c2) (w 0x400185cd0db6 0x2ec009801100c2 0x43414381ac8003 0x240c49e893b1296)))) (q (q (q (w 0x2562001c893109e 0x211442a801385e2 0xbc527885710b2 0x59c00e853f0012) (w 0xbe07c806d00c2 0x242448580131235 0x2401788af121a 0x1840b3801d0a7e)) (q (w 0x226a017c0f900da 0x210c4478a990dde 0x1b400182df005e 0x59c07c800b003a) (w 0x18400880090a7e 0xe00884470002 0xc4333825d1755 0x5d4030800108de))) (q (q (w 0x75c456402f8022 0x10bc4c28463095e 0x1840c1801702ce 0xbc021c5cd02ea) (w 0x742017c0030022 0xc471882250442 0x5d423783bd0ac6 0x44017804300c2)) (q (w 0xc30b402f8006 0x10e4ed81668063 0x293c70c806d106a 0x3c4c00486d306be) (w 0x4e16f8012808f 0x2403680431695 0x4c1da80dc8087 0x22bc48680431472))))) (q (q (q (q (w 0xb7c8028feb008e 0x14fc48540498012 0x944025c7cd12b2 0x434457890d0086) (w 0x1245fc90051e26 0xb7c008802f0002 0xc01880610016 0x12024ceff0012)) (q (w 0x94c3058357043a 0x5343b687db087a 0x6a41138b11022a 0x1e1c39e87711562) (w 0xd7c6ba88cb0f02 0xb7c030810d0da6 0x55a002c6410012 0x87c5b483af0ab2))) (q (q (w 0x45413a85e50c0a 0x2ac40d482270076 0x1e1c39e89e71572 0x34e2026c6410f02) (w 0x87c2bc8013007e 0xda41b283b31216 0x1341f883ef00de 0x2434457800905be)) (q (w 0x132c2c18e408027 0xc6c03a81a7075e 0x120c53182d10f5a 0x17942f48605048e) (w 0x2c4408a827b0c06 0x2ae45378ab10076 0x1e0c3c389e7149a 0x190416f83f10f02)))) (q (q (q (w 0x45201fc1090216 0x2bfc3f886290bca 0xb4401d876313ce 0x42401f836906ca) (w 0x243448880130216 0x3fac3208005115e 0x12844d590051e26 0x1246c880090022)) (q (w 0x403080310016 0x1601780030dae 0x33ea009cdcf1c09 0x18401e87011b9e) (w 0x7c64b8d1e8077 0x5c1698065008a 0x1b4c7da80470f7e 0x30bc26e8e81080e))) (q (q (w 0x3c4c086835f1c32 0x4a00fc0610012 0x7c2e6803d0e02 0xd7c70c8c2f1d02) (w 0x3c4c00486d3021a 0x2564485401380c2 0x1ac02f804a803f 0x401429c80090086)) (q (w 0xbc009890d1fd6 0xc00280310002 0x3a0401d403d8022 0x1e04037801e8077) (w 0xfe16e85d30e7a 0x50c4378027003d 0xcb41b482d0803f 0x7c3b08395144e)))))) (q (q (q (q (q (w 0x1f3401f810b0212 0x30bc5a5845f05ba 0xf42e689130076 0x3fac00988af121a) (w 0x400490051e26 0xc0188005005e 0xe0018d910022 0x33c03c400594f2)) (q (w 0x1012009c00900c2 0x2c01c82df0806 0x3dc002800306c6 0x2e008800900c2) (w 0x1b471c82d3149d 0x2dd4259848f01b2 0x219441e84dd14b6 0x26c71c401f8d9a))) (q (q (w 0x12cc24780d900da 0x209c26e8a5b16ea 0xd8c70c800b003e 0x2407b8c0f000a) (w 0x44001801300c2 0x6c01380708017 0x13dc27f85550afe 0x2c0838b7b1762)) (q (w 0x3bec07b80131de2 0xc1b180010012 0x29d40088061000a 0x3400189b10006) (w 0x5a000c007004a 0x9740c180210082 0x2001c0610b96 0xc4d880058a8e)))) (q (q (q (w 0x2e22f88268007 0x46553834d153d 0x540e0800f1965 0x8403286db010a) (w 0x2aaa007c0610b96 0x15e4707401388b2 0x3c0838a6b1df6 0x3c44778805501ee)) (q (w 0x1840048d6914f6 0x144d880050006 0x106c00980568007 0x19408380b710fa) (w 0x2453580550042 0x1842e580050006 0x18400485cb00f2 0xe77f80051362))) (q (q (w 0xc007c5410001 0x1b140084003801a 0x4e0028a788023 0xb7c53580b90021) (w 0x40098f110d0e 0x2dea008c009000a 0x13c695802d0a16 0x40308a5b006a)) (q (w 0x378c2648827002b 0x246448a86dd096e 0x1400889031216 0x103c32c40118012) (w 0x5e03080290056 0x140c283805d0cb1 0x44030825d002e 0x18c18180aa802f))))) (q (q (q (q (w 0x14ec32c80331e72 0x4004807903a6 0xeaa00dc0610466 0x20f4011853b09d2) (w 0x3b6416982dd110a 0x1b345358083006e 0x6c53d8f3f1de2 0x1400180010012)) (q (w 0x4e00b80130022 0x21bc011853b0cb1 0x6c30489071db2 0x244c03080010012) (w 0x242c00b89090006 0xf0a009c0110026 0x2ee40c240178526 0x3aaa00dc73d0f82))) (q (q (w 0x1f0400d80191b16 0x3a0a00ccefb0e7a 0x29ac0418019002e 0x14009800914f6) (w 0x740e9401780c2 0x5e0008061002e 0x14ec17387ff03a5 0xb4c442883d027e)) (q (w 0xdc76c837d0b5e 0x1b3400080090106 0x16c5bd40198af2 0x1cc160802d08b2) (w 0x64535842d0a76 0x3cfc7788efb0af2 0x41198a7914f6 0x5c0088061000a)))) (q (q (q (w 0x74a00cc0030026 0x4fc0f9819d00ce 0x241c1be85af104e 0x15e400080090c12) (w 0x5400587cc8037 0xd429d809f12b2 0x403082330036 0x24484890d115e)) (q (w 0x38cc1ce83b510de 0x246448d89090af2 0x64481890b1226 0xc0088013002e) (w 0x29d400289b1000a 0x94007800d000a 0xe 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h91 h95 h97 h107 h108
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3852,(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,(R u34 (R u1 Z1663 1) 34),Z2652⟩,⟨⟨Z318,Z3957,Z318,Z318⟩,Z1046,Z1905,(R Z2908 u119 119)⟩,⟨⟨Z504,(R Z4034 u91 91),Z504,Z504⟩,Z1226,(R u107 Z2094 107),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,Z1455,Z2339,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z901 82),(R Z1770 u43 43),Z2699⟩,⟨⟨Z351,Z3976,Z351,Z351⟩,(R u82 Z1103 82),Z1958,(R Z2962 u123 123)⟩,⟨⟨(R u107 Z556 107),Z4053,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z1283 u91 91),(R u98 Z2151 98),Z3341⟩,⟨⟨Z723,Z4148,Z723,Z723⟩,Z1502,Z2369,Z3661⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3918,(R u1 Z207 1),(R u1 Z207 1)⟩,Z941,(R u34 Z1815 34),Z2755⟩,⟨⟨Z401,Z3997,Z401,Z401⟩,(R u95 Z1157 95),Z2019,Z3012⟩,⟨⟨Z621,Z4073,Z621,Z621⟩,(R u82 Z1329 82),(R u108 (R u107 Z2256 107) 108),Z3463⟩,⟨⟨Z779,Z4165,Z779,Z779⟩,Z1534,(R u108 Z2472 108),Z3758⟩⟩,⟨⟨⟨Z277,Z3936,Z277,Z277⟩,(R u82 Z999 82),Z1877,Z2801⟩,⟨⟨(R u65 Z441 65),Z4016,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1192,Z2052,(R u108 Z3111 108)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1401,(R (R Z2302 u47 47) u61 61),Z3536⟩,⟨Z795,(R u127 (R u95 Z1595 95) 127),(R u98 (R u82 Z2587 82) 98),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z828,(R u34 Z1720 34),Z2665⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,Z1064,(R u34 Z1924 34),Z2912⟩,⟨⟨Z513,(R Z4040 u91 91),Z513,Z513⟩,Z1230,(R u107 Z2103 107),(R Z3229 u128 128)⟩,⟨⟨Z701,Z4135,Z701,Z701⟩,(R (R Z1473 u31 31) u61 61),Z2345,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z907 82),(R u107 Z1780 107),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z378,Z3980,Z378,Z378⟩,(R u82 Z1114 82),(R (R Z1983 u47 47) u55 55),Z2966⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3399⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4152,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1509,Z2375,Z3686⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3922,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z964 u91 91),(R u98 Z1828 98),Z2779⟩,⟨⟨Z405,Z4004,Z405,Z405⟩,(R u95 Z1163 95),Z2031,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z628,Z4077,Z628,Z628⟩,Z1337,(R u108 Z2261 108),Z3488⟩,⟨Z783,Z1539,Z2512,Z3762⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,(R u82 Z1009 82),Z1886,Z2859⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1200,Z2056,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z653,Z4109,Z653,Z653⟩,Z1411,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨Z805,Z1620,(R u59 Z2603 59),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3873,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2680⟩,⟨⟨Z341,Z3965,Z341,Z341⟩,Z1072,(R u98 Z1938 98),(R u59 Z2927 59)⟩,⟨⟨Z529,(R Z4044 u91 91),Z529,Z529⟩,Z1247,Z2117,Z3321⟩,⟨⟨Z714,Z4139,Z714,Z714⟩,Z1478,Z2359,Z3633⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,(R u82 Z914 82),Z1791,Z2736⟩,⟨⟨Z385,(R Z3984 u91 91),Z385,Z385⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),Z2992⟩,⟨⟨(R u108 Z595 108),Z4062,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u18 Z1305 18),(R u108 (R u107 Z2205 107) 108),Z3437⟩,⟨⟨Z755,Z4156,Z755,Z755⟩,Z1514,Z2379,Z3703⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3926,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z972 18),(R u98 Z1838 98),Z2787⟩,⟨⟨(R u1 Z417 1),Z4008,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1178 u119 119),Z2041,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z633,Z4085,Z633,Z633⟩,(R u59 Z1356 59),(R u108 Z2267 108),Z3495⟩,⟨Z787,Z1545,(R Z2539 u97 97),Z3767⟩⟩,⟨⟨⟨Z305,Z3945,Z305,Z305⟩,Z1021,Z1893,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,Z1214,Z2061,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z660,Z4113,Z660,Z660⟩,Z1432,(R (R Z2328 u111 111) u125 125),Z3572⟩,⟨Z812,(R (R Z1631 u31 31) u64 64),Z2623,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2691⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2958⟩,⟨⟨Z543,(R Z4048 u91 91),Z543,Z543⟩,Z1268,(R u34 Z2134 34),Z3328⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,Z1490,Z2364,Z3644⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3914,(R Z191 u66 66),(R Z191 u66 66)⟩,Z924,(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z395,Z3988,Z395,Z395⟩,(R (R Z1151 u31 31) u55 55),Z2013,Z2998⟩,⟨⟨(R u108 Z607 108),Z4067,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u82 Z1322 82),(R u108 (R u107 Z2252 107) 108),Z3452⟩,⟨⟨(R u95 Z767 95),Z4161,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1529,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨Z247,Z3932,Z247,Z247⟩,(R u18 Z983 18),Z1852,Z2794⟩,⟨⟨(R u1 Z424 1),Z4012,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1187,Z2045,(R u59 Z3073 59)⟩,⟨⟨Z639,Z4097,Z639,Z639⟩,Z1394,Z2285,Z3506⟩,⟨Z791,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34),Z3794⟩⟩,⟨⟨⟨Z310,Z3952,Z310,Z310⟩,Z1038,(R Z1900 u97 97),Z2901⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,Z1222,Z2083,Z3221⟩,⟨⟨Z667,Z4127,Z667,Z667⟩,Z1439,Z2332,Z3595⟩,⟨Z817,(R u95 Z1637 95),(R Z2644 u123 123),Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3854,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z823,(R u34 (R u1 Z1666 1) 34),Z2653⟩,⟨⟨Z320,Z3958,Z320,Z320⟩,Z1053,(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4035 u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1227,Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z677,Z4132,Z677,Z677⟩,(R (R Z1469 u31 31) u61 61),Z2341,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z902 82),(R u107 Z1777 107),Z2700⟩,⟨⟨Z352,Z3977,Z352,Z352⟩,(R u82 Z1107 82),Z1962,(R Z2963 u125 125)⟩,⟨⟨(R Z559 u91 91),Z4055,(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1287 u91 91),(R u108 (R u98 Z2154 98) 108),Z3373⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,Z1503,Z2370,Z3680⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3919,(R u1 Z211 1),(R u1 Z211 1)⟩,Z950,(R Z1824 u44 44),Z2762⟩,⟨⟨Z402,Z3998,Z402,Z402⟩,Z1158,Z2020,Z3015⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R u82 Z1331 82),(R u108 (R u107 Z2257 107) 108),Z3464⟩,⟨⟨Z780,Z4166,Z780,Z780⟩,Z1535,(R u108 Z2479 108),Z3759⟩⟩,⟨⟨⟨Z282,Z3937,Z282,Z282⟩,(R u82 Z1000 82),Z1880,Z2802⟩,⟨⟨(R u65 Z443 65),(R Z4017 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,Z2053,Z3112⟩,⟨⟨Z650,Z4106,Z650,Z650⟩,Z1404,Z2307,Z3538⟩,⟨Z796,(R u127 (R u95 Z1599 95) 127),Z2594,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2671⟩,⟨⟨Z333,Z3962,Z333,Z333⟩,Z1065,(R u98 Z1932 98),(R u59 Z2915 59)⟩,⟨⟨Z517,(R Z4041 u91 91),Z517,Z517⟩,Z1231,(R u107 Z2106 107),Z3317⟩,⟨⟨Z702,Z4136,Z702,Z702⟩,(R u95 Z1474 95),Z2356,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z909 82),(R u107 Z1781 107),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z380,Z3981,Z380,Z380⟩,(R u82 Z1115 82),(R (R Z1984 u47 47) u55 55),Z2972⟩,⟨⟨(R Z588 u44 44),Z4059,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3424⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4153,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1510,Z2376,Z3688⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3923 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z967 u91 91),(R u98 Z1829 98),Z2781⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,(R u95 Z1166 95),Z2033,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z630,Z4078,Z630,Z630⟩,(R u59 Z1345 59),(R u108 Z2262 108),Z3489⟩,⟨Z784,Z1540,Z2525,Z3763⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3942,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1010 82),Z1887,Z2871⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2057,Z3177⟩,⟨⟨Z654,Z4110,Z654,Z654⟩,Z1412,(R Z2324 u111 111),Z3553⟩,⟨Z807,(R (R Z1628 u31 31) u64 64),(R u59 Z2608 59),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2681⟩,⟨⟨Z342,Z3966,Z342,Z342⟩,Z1074,(R u98 Z1942 98),(R u59 Z2928 59)⟩,⟨⟨(R Z536 u43 43),(R Z4045 u91 91),(R Z536 u43 43),(R Z536 u43 43)⟩,Z1248,(R u34 Z2122 34),Z3323⟩,⟨⟨Z716,Z4140,Z716,Z716⟩,Z1479,Z2361,Z3639⟩⟩,⟨⟨⟨Z172,Z3909,Z172,Z172⟩,(R u82 (R Z916 u66 66) 82),(R u107 Z1792 107),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z387,Z3985,Z387,Z387⟩,Z1126,(R (R Z2009 u111 111) u119 119),Z2994⟩,⟨⟨(R u108 Z601 108),Z4063,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u18 Z1306 18),(R u107 Z2211 107),Z3439⟩,⟨⟨(R u95 Z758 95),Z4157,(R u95 Z758 95),(R u95 Z758 95)⟩,Z1515,Z2380,Z3706⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3928,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z974 18),(R u108 (R u98 Z1839 98) 108),Z2788⟩,⟨⟨(R u1 Z420 1),Z4009,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,Z2042,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z634,Z4091,Z634,Z634⟩,(R u59 Z1357 59),(R u108 Z2269 108),Z3496⟩,⟨Z788,Z1546,(R u34 (R u18 Z2551 18) 34),Z3769⟩⟩,⟨⟨⟨Z307,Z3946,Z307,Z307⟩,Z1023,Z1894,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z471,Z4027,Z471,Z471⟩,Z1215,Z2062,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z663,Z4124,Z663,Z663⟩,Z1433,Z2329,Z3582⟩,⟨Z814,(R u95 Z1633 95),Z2630,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z890 18),Z1746,Z2694⟩,⟨⟨Z347,Z3972,Z347,Z347⟩,(R u18 Z1087 18),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u107 Z545 107),(R Z4049 u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1271,(R u34 Z2135 34),Z3335⟩,⟨⟨Z720,Z4145,Z720,Z720⟩,(R Z1498 u125 125),Z2365,Z3649⟩⟩,⟨⟨⟨Z194,Z3915,Z194,Z194⟩,Z934,(R u34 Z1802 34),(R Z2751 u125 125)⟩,⟨⟨Z398,Z3989,Z398,Z398⟩,(R (R Z1153 u31 31) u55 55),Z2016,Z3003⟩,⟨⟨(R u108 Z611 108),Z4069,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u82 Z1323 82),(R u108 (R u107 Z2253 107) 108),Z3458⟩,⟨⟨(R Z772 u111 111),Z4162,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1530,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3933,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z985 18),Z1866,Z2795⟩,⟨⟨(R u1 Z426 1),Z4013,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1188,Z2046,(R u59 Z3075 59)⟩,⟨⟨Z645,Z4099,Z645,Z645⟩,Z1395,(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨Z792,(R u127 (R u95 Z1588 95) 127),(R u98 (R u82 Z2577 82) 98),Z3799⟩⟩,⟨⟨⟨Z314,Z3953,Z314,Z314⟩,Z1039,(R Z1901 u97 97),Z2904⟩,⟨⟨Z492,Z4031,Z492,Z492⟩,Z1223,(R Z2088 u43 43),Z3222⟩,⟨⟨Z668,Z4128,Z668,Z668⟩,(R Z1441 u91 91),Z2333,Z3596⟩,⟨Z818,(R u95 Z1640 95),(R (R Z2645 u119 119) u123 123),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,Z824,(R u34 (R u1 Z1668 1) 34),Z2654⟩,⟨⟨Z328,Z3959,Z328,Z328⟩,Z1058,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4036 u91 91),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1228,Z2100,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z690,Z4133,Z690,Z690⟩,(R (R Z1470 u31 31) u61 61),Z2342,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z903 82),Z1778,Z2710⟩,⟨⟨Z372,Z3978,Z372,Z372⟩,(R u82 Z1109 82),(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,Z1288,(R u108 (R u98 Z2157 98) 108),Z3395⟩,⟨⟨Z726,Z4150,Z726,Z726⟩,Z1504,Z2371,Z3682⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3920,(R u65 Z225 65),(R u65 Z225 65)⟩,Z953,(R u98 Z1826 98),Z2768⟩,⟨⟨Z403,Z3999,Z403,Z403⟩,(R u95 Z1160 95),Z2021,Z3016⟩,⟨⟨Z624,Z4075,Z624,Z624⟩,(R u82 Z1332 82),(R u108 (R u107 Z2258 107) 108),Z3465⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,Z1536,(R (R Z2485 u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,(R u82 Z1007 82),Z1881,Z2804⟩,⟨⟨(R u65 Z446 65),Z4018,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z2054,(R u108 Z3113 108)⟩,⟨⟨Z651,Z4107,Z651,Z651⟩,Z1406,Z2311,Z3540⟩,⟨Z797,(R u95 (R Z1600 u91 91) 95),(R u59 Z2596 59),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2678⟩,⟨⟨Z335,Z3963,Z335,Z335⟩,Z1069,(R u98 Z1936 98),(R u59 Z2916 59)⟩,⟨⟨Z518,(R Z4042 u91 91),Z518,Z518⟩,Z1235,Z2109,Z3318⟩,⟨⟨Z703,Z4137,Z703,Z703⟩,(R u95 Z1475 95),Z2357,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z910 82),(R u107 Z1789 107),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z382,Z3982,Z382,Z382⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),Z2978⟩,⟨⟨(R Z590 u44 44),Z4060,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u18 Z1299 18),(R u108 (R u107 Z2198 107) 108),Z3432⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4154,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1512,Z2377,Z3696⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3924,(R u65 Z232 65),(R u65 Z232 65)⟩,Z970,(R u108 (R u98 Z1836 98) 108),Z2782⟩,⟨⟨(R u1 Z411 1),Z4006,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1169 95),Z2039,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z631,Z4079,Z631,Z631⟩,(R u59 Z1350 59),(R u108 Z2265 108),Z3491⟩,⟨Z785,Z1541,(R Z2537 u97 97),Z3764⟩⟩,⟨⟨⟨Z300,Z3943,Z300,Z300⟩,(R u82 Z1011 82),Z1888,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4024,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1211,Z2058,Z3194⟩,⟨⟨Z657,Z4111,Z657,Z657⟩,Z1413,(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨Z808,(R (R Z1629 u31 31) u64 64),(R u59 Z2609 59),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2682⟩,⟨⟨Z344,Z3967,Z344,Z344⟩,Z1075,(R u98 Z1943 98),Z2946⟩,⟨⟨Z539,(R Z4046 u91 91),Z539,Z539⟩,Z1259,(R u34 Z2125 34),Z3325⟩,⟨⟨Z717,Z4141,Z717,Z717⟩,(R u95 Z1484 95),Z2362,Z3641⟩⟩,⟨⟨⟨Z184,Z3912,Z184,Z184⟩,Z917,(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z389,Z3986,Z389,Z389⟩,Z1129,(R (R Z2010 u111 111) u119 119),Z2995⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,(R u82 Z1316 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3445⟩,⟨⟨(R u95 Z762 95),Z4158,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1516,Z2381,Z3733⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3930,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z981 18),(R u108 (R u98 Z1840 98) 108),Z2789⟩,⟨⟨(R u1 Z421 1),Z4010,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1184,Z2043,(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z637,Z4093,Z637,Z637⟩,(R u59 Z1361 59),(R u108 Z2275 108),Z3498⟩,⟨Z789,Z1547,(R u34 (R u18 Z2557 18) 34),Z3773⟩⟩,⟨⟨⟨Z308,Z3949,Z308,Z308⟩,Z1027,Z1898,Z2897⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,Z1217,Z2063,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z664,Z4125,Z664,Z664⟩,Z1437,Z2330,Z3589⟩,⟨Z815,(R u95 Z1634 95),(R (R Z2641 u119 119) u123 123),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z891 18),Z1752,Z2696⟩,⟨⟨Z349,Z3974,Z349,Z349⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u107 Z547 107),Z4050,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1280,(R u108 (R u98 Z2145 98) 108),Z3337⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,Z1500,Z2367,Z3651⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3916,(R u1 Z201 1),(R u1 Z201 1)⟩,Z935,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z399,Z3993,Z399,Z399⟩,(R (R Z1154 u31 31) u55 55),Z2017,Z3004⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,(R u82 Z1325 82),(R u108 (R u107 Z2254 107) 108),Z3460⟩,⟨⟨Z777,Z4163,Z777,Z777⟩,Z1532,(R (R Z2459 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨Z275,Z3934,Z275,Z275⟩,(R u82 Z997 82),Z1872,Z2799⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2047,(R u59 Z3080 59)⟩,⟨⟨Z646,Z4101,Z646,Z646⟩,Z1399,(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z793,(R u127 (R u95 Z1589 95) 127),(R u98 (R u82 Z2583 82) 98),Z3800⟩⟩,⟨⟨⟨Z315,Z3955,Z315,Z315⟩,Z1043,(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,Z1224,(R u107 Z2091 107),Z3223⟩,⟨⟨Z669,Z4129,Z669,Z669⟩,(R Z1442 u91 91),Z2336,Z3602⟩,⟨Z819,Z1643,(R (R Z2646 u119 119) u123 123),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,Z826,(R u34 (R u1 Z1669 1) 34),Z2664⟩,⟨⟨Z330,Z3960,Z330,Z330⟩,Z1059,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z512,(R Z4038 u91 91),Z512,Z512⟩,Z1229,(R u107 Z2102 107),(R Z3228 u125 125)⟩,⟨⟨Z694,Z4134,Z694,Z694⟩,(R (R Z1471 u31 31) u61 61),Z2343,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3901 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z906 82),Z1779,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z377,Z3979,Z377,Z377⟩,(R u82 Z1113 82),(R (R Z1982 u47 47) u55 55),Z2965⟩,⟨⟨Z568,Z4057,Z568,Z568⟩,(R u18 Z1290 18),(R u108 (R u98 Z2158 98) 108),Z3397⟩,⟨⟨Z735,Z4151,Z735,Z735⟩,Z1507,Z2374,Z3684⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3921,(R u65 Z226 65),(R u65 Z226 65)⟩,Z962,(R u108 (R u98 Z1827 98) 108),Z2778⟩,⟨⟨Z404,Z4000,Z404,Z404⟩,Z1161,Z2028,Z3017⟩,⟨⟨Z626,Z4076,Z626,Z626⟩,(R u82 Z1334 82),(R u108 (R u107 Z2259 107) 108),Z3467⟩,⟨Z782,Z1538,Z2488,Z3761⟩⟩,⟨⟨⟨Z288,Z3939,Z288,Z288⟩,(R u82 Z1008 82),Z1882,Z2805⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,Z2055,(R u108 Z3117 108)⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,Z1407,Z2320,Z3542⟩,⟨Z804,Z1606,(R u59 Z2602 59),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2679⟩,⟨⟨Z336,(R Z3964 u91 91),Z336,Z336⟩,Z1070,(R u98 Z1937 98),(R u59 Z2926 59)⟩,⟨⟨Z524,(R Z4043 u91 91),Z524,Z524⟩,Z1236,(R Z2115 u97 97),Z3319⟩,⟨⟨Z705,Z4138,Z705,Z705⟩,(R u95 Z1476 95),Z2358,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z912 82),(R u107 Z1790 107),Z2732⟩,⟨⟨Z383,(R Z3983 u91 91),Z383,Z383⟩,(R u82 Z1120 82),(R Z2006 u111 111),Z2989⟩,⟨⟨Z593,Z4061,Z593,Z593⟩,(R u18 Z1303 18),(R u108 (R u107 Z2200 107) 108),Z3434⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4155,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1513,Z2378,Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3925,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z971 18),(R u98 Z1837 98),Z2783⟩,⟨⟨(R u1 Z415 1),Z4007,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u95 Z1172 95),Z2040,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,(R u59 Z1351 59),(R u108 Z2266 108),Z3493⟩,⟨Z786,Z1542,(R Z2538 u97 97),Z3765⟩⟩,⟨⟨⟨Z302,(R Z3944 u91 91),Z302,Z302⟩,(R u82 Z1012 82),Z1892,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,Z1212,Z2059,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z659,Z4112,Z659,Z659⟩,Z1418,(R (R Z2326 u111 111) u125 125),Z3561⟩,⟨Z810,(R (R Z1630 u31 31) u64 64),(R u59 Z2614 59),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3877,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2690⟩,⟨⟨Z345,Z3969,Z345,Z345⟩,(R u18 Z1077 18),(R u98 Z1944 98),Z2948⟩,⟨⟨(R u107 Z542 107),(R Z4047 u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1260,(R u34 Z2126 34),Z3327⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,(R u95 Z1485 95),Z2363,Z3642⟩⟩,⟨⟨⟨Z185,Z3913,Z185,Z185⟩,Z922,Z1799,(R Z2749 u119 119)⟩,⟨⟨Z391,Z3987,Z391,Z391⟩,Z1132,Z2011,Z2997⟩,⟨⟨(R u108 Z606 108),Z4065,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u82 Z1319 82),(R u108 (R u107 Z2250 107) 108),Z3451⟩,⟨⟨(R u95 Z764 95),Z4160,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1525,Z2435,Z3735⟩⟩,⟨⟨⟨Z244,Z3931,Z244,Z244⟩,(R u18 Z982 18),(R u98 Z1841 98),Z2793⟩,⟨⟨(R u1 Z423 1),Z4011,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1185,Z2044,Z3071⟩,⟨⟨Z638,Z4095,Z638,Z638⟩,(R Z1362 u31 31),Z2276,Z3500⟩,⟨Z790,Z1548,(R u34 (R u18 Z2560 18) 34),Z3774⟩⟩,⟨⟨⟨Z309,Z3951,Z309,Z309⟩,Z1032,(R Z1899 u97 97),Z2898⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,Z1218,Z2064,Z3220⟩,⟨⟨Z665,Z4126,Z665,Z665⟩,Z1438,Z2331,Z3591⟩,⟨Z816,(R u95 Z1635 95),(R (R Z2642 u119 119) u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R Z900 u2 2) 18),Z1765,Z2697⟩,⟨⟨Z350,Z3975,Z350,Z350⟩,(R u18 Z1094 18),Z1955,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u107 Z551 107),Z4051,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1282 u91 91),(R u98 Z2148 98),Z3339⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,Z1501,Z2368,Z3652⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3917,(R u1 Z205 1),(R u1 Z205 1)⟩,Z936,(R u34 Z1812 34),Z2753⟩,⟨⟨Z400,Z3994,Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),Z2018,Z3010⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,(R u82 Z1328 82),(R u108 (R u107 Z2255 107) 108),Z3462⟩,⟨⟨Z778,Z4164,Z778,Z778⟩,Z1533,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨Z276,Z3935,Z276,Z276⟩,(R u82 Z998 82),Z1874,Z2800⟩,⟨⟨(R u65 Z440 65),Z4015,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1191,Z2051,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,Z1400,(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨Z794,(R u127 (R u95 Z1594 95) 127),(R u98 (R u82 Z2586 82) 98),Z3801⟩⟩,⟨⟨⟨Z317,Z3956,Z317,Z317⟩,Z1044,(R Z1904 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z498,Z4033,Z498,Z498⟩,Z1225,(R u107 Z2093 107),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z670,Z4130,Z670,Z670⟩,Z1447,Z2338,Z3613⟩,⟨Z820,(R Z1658 u128 128),Z2647,Z3850⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
