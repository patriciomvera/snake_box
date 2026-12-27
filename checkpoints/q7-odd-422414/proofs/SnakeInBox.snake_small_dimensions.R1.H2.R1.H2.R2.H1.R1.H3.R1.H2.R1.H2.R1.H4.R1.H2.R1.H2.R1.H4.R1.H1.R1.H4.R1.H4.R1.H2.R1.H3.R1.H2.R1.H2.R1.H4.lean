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
private def s2387273 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14630469696) (lf 155655) (lf 155655)) (lf 94569476931722) (lf 14832803989) (lf 3522833)) (node (node (lf 43433863553039) (lf 133056611369066) (lf 43433863553039) (lf 43433863553039)) (lf 12013854871) (lf 139103322218653) (lf 3293515)) (node (lf 10330428900450345598984) (lf 127007486189767) (lf 128108608430249) (lf 83572547584016)) (node (lf 123705863905425) (lf 1504245711217672206) (lf 134706483585203) (lf 827422))) (node (node (node (lf 9597689991) (lf 16107044931) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 15101239449) (lf 3522847)) (node (lf 6493974569610265067656) (lf 33539064487963) (lf 123709890896033) (lf 3375457)) (node (lf 50029859659787) (lf 13490512009) (lf 1941613) (lf 133050571571216)) (node (lf 1384611) (lf 53331750395921) (lf 139104664576181) (lf 13825761358))) (node (node (node (lf 900812294652559497) (lf 15369715802) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030833297) (lf 120960977617098) (lf 3457327)) (node (lf 10403111059) (lf 68723839311925) (lf 1941733) (lf 3391851)) (node (lf 8117288054694580748428) (lf 129207314784459) (lf 139104396091597) (lf 126454038577176)) (node (lf 127004935774343) (lf 132506252353737) (lf 8121032761) (lf 16644333688))) (node (node (node (lf 13624369291) (lf 15436914790) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 68725987057741) (lf 3440961)) (node (lf 1237015) (lf 811075) (lf 127558852591782) (lf 3162487)) (node (lf 53328528793625) (lf 7315496973) (lf 132506990739664) (lf 15369207836)) (node (lf 11879653513) (lf 16309248211) (lf 1139544861982818492) (lf 16912449582)))) (node (node (node (node (lf 1204359) (lf 15435874368) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 1630359) (lf 3375385)) (node (node (lf 43432789794823) (lf 136355548954736) (lf 43432789794823) (lf 43432789794823)) (lf 35737953542169) (lf 8265136760400524181660) (lf 3457359)) (node (lf 12416393365) (lf 127007486173319) (lf 9150666052578913616040) (lf 9664053264)) (node (lf 319523) (lf 114363102478478) (lf 134156727763122) (lf 16107044894))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 1360112928808026126) (lf 16711950489) (lf 3260709)) (node (lf 7674638256168252850312) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 85232590957988797898440714) (lf 1908937) (lf 68726792478765) (lf 10200793112)) (node (lf 1482921) (lf 123709085573325) (lf 139104664330421) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 133055537627226) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 120410617757850) (lf 3309875)) (node (lf 14161436819) (lf 139100905971869) (lf 7047274567) (lf 3244397)) (node (lf 8117414157133615890572) (lf 120410416439435) (lf 8855504637150434525356) (lf 136349643374616)) (node (lf 3288670247) (lf 8265082710607389065360) (lf 16712016057) (lf 524334))) (node (node (node (lf 86321394720907) (lf 16241279077) (lf 86321394720907) (lf 86321394720907)) (lf 12685058227) (lf 123709890977997) (lf 3547567)) (node (lf 10268893331) (lf 1745097) (lf 62129454243913) (lf 3342711)) (node (lf 35736342732825) (lf 13758980237) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 15637749897) (lf 1089990970819895442) (lf 3227907) (lf 14630469690)))) (node (node (node (node (lf 1335443) (lf 16643981376) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 1745049) (lf 3277083)) (node (node (lf 79174434898054) (lf 138555109113976) (lf 79174434898054) (lf 79174434898054)) (lf 66524816023577) (lf 9298167940976408625308) (lf 3277139)) (node (lf 1269787) (lf 5436416071) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 1368227) (lf 53331750412365) (lf 68727329415221) (lf 376867))) (node (node (node (lf 7305658333200028598407) (lf 126457662455886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 51133398278171) (lf 3211559)) (node (lf 3422740499) (lf 35738222026797) (lf 1089999767986790562) (lf 3195235)) (node (lf 119857237680274) (lf 50033081278475) (lf 110016824868412175078228012) (lf 10201022488)) (node (lf 1876149) (lf 132505178595529) (lf 9298276040562678857908) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 15369764960) (lf 9597722763) (lf 9597722763)) (lf 12148170899) (lf 68725987057755) (lf 3391803)) (node (lf 10182981059645553156114) (lf 35738222010417) (lf 6912794663) (lf 3375473)) (node (lf 1288047087694561294) (lf 1053955576194228362) (lf 62129722695761) (lf 10940022812)) (node (lf 3825606697) (lf 50033483997203) (lf 1711436585663037500) (lf 15033172014))) (node (node (node (lf 95118293082253) (lf 16912449637) (lf 95118293082253) (lf 95118293082253)) (lf 16443187381) (lf 121510733455517) (lf 3293509)) (node (lf 1253527) (lf 1876181) (lf 62129453998121) (lf 3219847)) (node (lf 53330676293661) (lf 15906611405) (lf 7852679219) (lf 1335326)) (node (lf 58827831877675) (lf 6241820693) (lf 3350935) (lf 15435874362)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 2040009) (lf 3408159)) (node (lf 82209907429036952849072136) (lf 12416524441) (lf 193520556802080) (lf 3473755)) (node (lf 50031738724379) (lf 12101532530700077023240) (lf 129758144512202) (lf 15369109520)) (node (lf 434211) (lf 62128917192783) (lf 139104933028083) (lf 524323))) (node (node (node (lf 84122371432583) (lf 136353267253326) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688721) (lf 1558296054712582170) (lf 3244331)) (node (lf 5570453523) (lf 68723570860085) (lf 893029) (lf 3178857)) (node (lf 85837127663781805736280076) (lf 99740291233316286277107722) (lf 132507057873069) (lf 119856968712216)) (node (lf 56628003266567) (lf 132505178595473) (lf 205616728391782) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 133055940280416) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 51133398229021) (lf 3277117)) (node (lf 99516339658901) (lf 1441187618644951072) (lf 127008828350631) (lf 3506545)) (node (lf 35736342749213) (lf 6241755211) (lf 1657386792259289136) (lf 10469531676)) (node (lf 11879653543) (lf 16309199059) (lf 139104597410012) (lf 15704342574))) (node (node (node (lf 1171471) (lf 133056342933606) (lf 1171471) (lf 1171471)) (lf 1515699) (lf 139103322218709) (lf 3375433)) (node (lf 31337759301641) (lf 43435608825863) (lf 132506789404873) (lf 3473789)) (node (lf 53330676293649) (lf 1695823) (lf 7718199347) (lf 548894)) (node (lf 90067113590792198824411146) (lf 1810645) (lf 3383707) (lf 16643981370))))) (node (node (node (node (node (lf 155659) (lf 15033172032) (lf 155659) (lf 155659)) (lf 1417261) (lf 16443416725) (lf 3277077)) (node (node (lf 25840603750411) (lf 136355146301546) (lf 25840603750411) (lf 25840603750411)) (lf 1368215) (lf 139103053717661) (lf 3342667)) (node (lf 10330428900450345582600) (lf 15503794375) (lf 136905372803273) (lf 85771570872336)) (node (lf 88521156264080) (lf 113813078204559) (lf 133605898215603) (lf 1875998))) (node (node (node (lf 13355786375) (lf 16241279043) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 16711852185) (lf 3178789)) (node (lf 7674566190327676371080) (lf 33539064422427) (lf 15101206689) (lf 3408225)) (node (lf 50031738740763) (lf 1712329) (lf 68727060930667) (lf 136349106503696)) (node (lf 1417379) (lf 62128917192777) (lf 134706483601589) (lf 14630469667))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 990912328639266970) (lf 3506479)) (node (lf 12013723795) (lf 68723839311917) (lf 2007269) (lf 3457387)) (node (lf 8117414157133615939732) (lf 120410282221707) (lf 139104396091565) (lf 128653061865496)) (node (lf 15503515783) (lf 123709085524113) (lf 1693419988130267192) (lf 16912449571))) (node (node (node (lf 13624500363) (lf 15705350250) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 53332555702301) (lf 3473729)) (node (lf 17044108140563) (lf 696393) (lf 127008761233574) (lf 3211639)) (node (lf 35736342749201) (lf 14027432139) (lf 132506990739632) (lf 126454307012636)) (node (lf 15637815465) (lf 14698569875) (lf 3162371) (lf 524346)))) (node (node (node (node (lf 1335431) (lf 15704342592) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 14094483606) (lf 3424537)) (node (node (lf 43433863667727) (lf 138554572243056) (lf 43433863667727) (lf 43433863667727)) (lf 66524816023605) (lf 9298167940976811344028) (lf 3490127)) (node (lf 12416458905) (lf 15503777927) (lf 1925227) (lf 9664151568)) (node (lf 352291) (lf 114363102445710) (lf 133605831098546) (lf 16241279006))) (node (node (node (lf 11208417415) (lf 123159127523406) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 16711753881) (lf 3309861)) (node (lf 7674638256168252833928) (lf 1414162721943142426) (lf 133606435250403) (lf 3514795)) (node (lf 120407060603027) (lf 15638012041) (lf 68727060930637) (lf 10200834072)) (node (lf 1876137) (lf 132505178595533) (lf 9298276040563618513076) (lf 1335397))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 1810525) (lf 3326259)) (node (lf 7748434236364146507923) (lf 139100905906333) (lf 7047274535) (lf 3260781)) (node (lf 18144022454287) (lf 129206509461643) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 3825541159) (lf 8855446076609772716176) (lf 136905574121656) (lf 548910))) (node (node (node (lf 95117487743115) (lf 16242221170) (lf 95117487743115) (lf 95117487743115)) (lf 16443154611) (lf 139103322218715) (lf 3178821)) (node (lf 10268893331) (lf 1876169) (lf 62129454243881) (lf 3424633)) (node (lf 53328528777241) (lf 14832771277) (lf 1990771) (lf 136349911810076)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3260675) (lf 15033172026)))) (node (node (node (node (lf 89070240874630) (lf 16912449600) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 1843401) (lf 3375389)) (node (lf 113259295359110) (lf 11511308765289616048152) (lf 1843297) (lf 3342675)) (node (lf 17044376608779) (lf 7047028807) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 1400995) (lf 62127843434573) (lf 68727597867093) (lf 1335342))) (node (node (node (lf 13745036271623) (lf 128656685744206) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688745) (lf 50033349713947) (lf 3309863)) (node (lf 5570224147) (lf 35738222026781) (lf 1876069) (lf 3260771)) (node (lf 119857237680266) (lf 58829174300683) (lf 110016824881924623227781164) (lf 10201071640)) (node (lf 1026919682631073954) (lf 114912858284177) (lf 991347) (lf 15704342563))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (lf 16308936883) (lf 53332555816989) (lf 3473723)) (node (lf 86321931657363) (lf 1441187618913452080) (lf 128108608643271) (lf 3408241)) (node (lf 1318945) (lf 1053962173263995018) (lf 1657386792527921232) (lf 10469359644)) (node (lf 7046832169) (lf 63228026183699) (lf 1711436585662906428) (lf 827438))) (node (node (node (lf 112710479126669) (lf 16913309820) (lf 112710479126669) (lf 112710479126669)) (lf 16443220149) (lf 139103053766861) (lf 3342661)) (node (lf 1237139) (lf 125358554317000) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 35736342700049) (lf 14832738445) (lf 64329148424243) (lf 376862)) (node (lf 32438747488267) (lf 1745107) (lf 3482023) (lf 15704342586)))) (node (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 1646745) (lf 3440927)) (node (lf 97317584773263) (lf 16711622825) (lf 1585320401323032608) (lf 3490139)) (node (lf 32437673615379) (lf 14027399367) (lf 129758144512170) (lf 126453501706256)) (node (lf 368681) (lf 53331750412305) (lf 136905641320661) (lf 1335360))) (node (node (node (lf 92919001391241) (lf 138552290541646) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 1558295504352788506) (lf 3309867)) (node (lf 10403094675) (lf 68723570860077) (lf 958565) (lf 3309929)) (node (lf 103914654638235) (lf 120410416455883) (lf 139104127639757) (lf 123155503644696)) (node (lf 10847144904496058220550) (lf 132506252353741) (lf 2039929) (lf 16241279011))) (node (node (node (lf 11476787339) (lf 136354475212896) (lf 11476787339) (lf 11476787339)) (lf 3825639475) (lf 68725718605853) (lf 3350935)) (node (lf 117108525703317) (lf 581699) (lf 127558852821190) (lf 3539313)) (node (lf 53328528793629) (lf 6241787981) (lf 132507057856721) (lf 113260167282716)) (node (lf 11342766217) (lf 14295916691) (lf 139104597409980) (lf 16107044910))) (node (node (node (lf 43431850270727) (lf 136354877866086) (lf 43431850270727) (lf 43431850270727)) (lf 1515687) (lf 123709890928797) (lf 3424585)) (node (lf 31337759285257) (lf 56630151012359) (lf 132506789404841) (lf 3506557)) (node (lf 88521223381137) (lf 1504246261309063238) (lf 63228563054643) (lf 13825064990)) (node (lf 90068884478223274941366282) (lf 2007253) (lf 3178761) (lf 16912449594))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 1728711) (lf 3211543)) (node (node (lf 43432789794827) (lf 138554169589866) (lf 43432789794827) (lf 43432789794827)) (lf 101167016493206) (lf 139103053652125) (lf 3359055)) (node (lf 10268893321) (lf 15503843527) (lf 136905372803241) (lf 9663922192)) (node (lf 123156108116120) (lf 114363102478534) (lf 134156727894226) (lf 15435874334))) (node (node (node (lf 10134610055) (lf 16643981379) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 16711950537) (lf 3195173)) (node (lf 7674638247921714299016) (lf 1414163272303001642) (lf 123709823778976) (lf 3440993)) (node (lf 50031738707987) (lf 15638077641) (lf 62129722712141) (lf 138548129792016)) (node (lf 1482915) (lf 53331750363153) (lf 139104933028053) (lf 14631067738))) (node (node (node (lf 1812045835) (lf 128657491050586) (lf 1812045835) (lf 1812045835)) (lf 97318323159184) (lf 120960977617050) (lf 3522863)) (node (lf 12013756563) (lf 68723839311901) (lf 1892455) (lf 3506539)) (node (lf 8117414157133615939724) (lf 129206375243915) (lf 132507057627309) (lf 131951596797976)) (node (lf 1035920284480454790) (lf 132505178546321) (lf 16712114409) (lf 16912769148))) (node (node (node (lf 7453250302387237781643) (lf 16107044965) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074901) (lf 68725987057693) (lf 3506497)) (node (lf 17044108140551) (lf 11953940565911115726914) (lf 1908841) (lf 3252619)) (node (lf 53328528793617) (lf 14832738507) (lf 132506990543024) (lf 128653330300956)) (node (lf 12416524425) (lf 16309182611) (lf 3187075) (lf 548922)))) (node (node (node (node (lf 1204363) (lf 16107044928) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 1843413) (lf 3522841)) (node (node (lf 113809185431691) (lf 136355683172466) (lf 113809185431691) (lf 113809185431691)) (lf 35737953443865) (lf 9298167940976811278492) (lf 3539279)) (node (lf 12416393353) (lf 1035941177416278150) (lf 59930564976683) (lf 9664200720)) (node (lf 417827) (lf 113813011087502) (lf 2007157) (lf 16643981342))) (node (node (node (lf 13355901063) (lf 13825253454) (lf 13355901063) (lf 13355901063)) (lf 35737416622125) (lf 1117015867118911640) (lf 3326245)) (node (lf 1204243) (lf 1548349) (lf 1053968771944571042) (lf 3539297)) (node (lf 120407060603019) (lf 1663051) (lf 68727060930605) (lf 10939990040)) (node (lf 1482925) (lf 114912858316945) (lf 9150688575524852891828) (lf 1876131))) (node (node (node (lf 2885902347) (lf 138553095848026) (lf 2885902347) (lf 2885902347)) (lf 63225878437907) (lf 53332555817045) (lf 3211577)) (node (lf 29139004497941) (lf 103915929829532) (lf 6913024071) (lf 3342701)) (node (lf 1288047087694594070) (lf 129207314768011) (lf 9298240007367613317292) (lf 10469228572)) (node (lf 2751782921) (lf 1728595) (lf 2072701) (lf 13825065006))) (node (node (node (lf 112709673787531) (lf 16643981413) (lf 112709673787531) (lf 112709673787531)) (lf 12685090997) (lf 123709890977949) (lf 3195205)) (node (lf 10268893319) (lf 1745101) (lf 66528037642313) (lf 3449251)) (node (lf 35736342732817) (lf 15906513101) (lf 7852679267) (lf 138548935098396)) (node (lf 1400875) (lf 6241820755) (lf 3293443) (lf 827450)))) (node (node (node (node (lf 1543577607) (lf 13825065027) (lf 1543577607) (lf 1543577607)) (lf 15906218155) (lf 2040033) (lf 3391773)) (node (lf 1187857) (lf 12416622745) (lf 53332555735073) (lf 3359067)) (node (lf 32437673631771) (lf 4899528713) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 1466531) (lf 53331750412361) (lf 68727597867061) (lf 475171))) (node (node (node (lf 40133852209159) (lf 131955220676686) (lf 40133852209159) (lf 40133852209159)) (lf 35737416622097) (lf 1558296054712647754) (lf 3162411)) (node (lf 3422773267) (lf 68723839311931) (lf 827491) (lf 3309923)) (node (lf 119857170497674) (lf 99739700883462732043010058) (lf 139104396091627) (lf 10201096216)) (node (lf 1368103) (lf 132506252353743) (lf 991335) (lf 15704809578))) (node (node (node (lf 11476770955) (lf 128657893703776) (lf 11476770955) (lf 11476770955)) (lf 16308920467) (lf 68725718605909) (lf 3506491)) (node (lf 99516071190675) (lf 1441187618913452064) (lf 128108608643239) (lf 3457393)) (node (lf 18144022470681) (lf 1053962173398212746) (lf 1657386792527921200) (lf 10469457948)) (node (lf 3825541129) (lf 12470512450370236071954) (lf 1711436585126035516) (lf 1876014))) (node (node (node (lf 112711552868493) (lf 128658296356966) (lf 112711552868493) (lf 112711552868493)) (lf 16443154581) (lf 121510733389981) (lf 3211591)) (node (lf 1237127) (lf 1630279) (lf 108807751456828358694338600) (lf 3391869)) (node (lf 53328528744465) (lf 15906480269) (lf 7718330451) (lf 475166)) (node (lf 58827831894059) (lf 14832804051) (lf 3514795) (lf 16107044922)))) (node (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 2039961) (lf 3473695)) (node (lf 97316510998665) (lf 16711622809) (lf 193520556703776) (lf 3539291)) (node (lf 50029859659795) (lf 1646791) (lf 129758144315562) (lf 128652524994576)) (node (lf 434217) (lf 62127843434513) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 110511187435657) (lf 123159932829786) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 121510733373595) (lf 3359023)) (node (lf 12013707411) (lf 68723570860061) (lf 1876195) (lf 3342697)) (node (lf 103914654638221) (lf 129206509478091) (lf 139104127639725) (lf 10201374744)) (node (lf 11342766215) (lf 123709085556881) (lf 8121131113) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 138553498501216) (lf 13624270987) (lf 13624270987)) (lf 4094074931) (lf 68725987057749) (lf 3375425)) (node (lf 954862087250813074) (lf 614467) (lf 127558852821158) (lf 3309941)) (node (lf 18144022437905) (lf 7315529805) (lf 132507057660081) (lf 119857237147676)) (node (lf 15637749927) (lf 133605361361107) (lf 139104597278908) (lf 16241279022))) (node (node (node (lf 25840603766799) (lf 138553901154406) (lf 25840603766799) (lf 25840603766799)) (lf 1466535) (lf 139103322218701) (lf 3162443)) (node (lf 10330320810210796666888) (lf 12027736542807803314182) (lf 136904835915977) (lf 3539325)) (node (lf 123705863938201) (lf 1504246261309063182) (lf 134706483716307) (lf 14630469662)) (node (lf 90068884532266470469812234) (lf 1745045) (lf 3178765) (lf 548928))))) (node (node (node (node (node (lf 1138823) (lf 1876032) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 1728663) (lf 3277079)) (node (node (lf 25840603750407) (lf 133057014022256) (lf 25840603750407) (lf 25840603750407)) (lf 1515577) (lf 9298167940976811344076) (lf 3408207)) (node (lf 10268876937) (lf 13893165191) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 123156108083344) (lf 936862535504150670) (lf 134156727894194) (lf 15704342558))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 15101141145) (lf 3227941)) (node (lf 7674638256168252850316) (lf 1414163272303001626) (lf 1859683) (lf 3473761)) (node (lf 50031738707979) (lf 14027399305) (lf 62129722712109) (lf 85772107743256)) (node (lf 1417385) (lf 62128917192721) (lf 139104933028021) (lf 15033172003))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 131953275011240) (lf 120960977551514) (lf 3162419)) (node (lf 14161240211) (lf 95509714816837451367415836) (lf 7047274595) (lf 3539307)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 139104127393965) (lf 133051108442136)) (node (lf 1384489) (lf 132506252353681) (lf 16712114361) (lf 475182))) (node (node (node (lf 9887797121271134789642) (lf 16108003440) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852236853) (lf 123709890978005) (lf 3522881)) (node (lf 1252013892092182534) (lf 1679561) (lf 66528037642343) (lf 3309943)) (node (lf 53330676293663) (lf 15906480331) (lf 132506722107568) (lf 131951865233436)) (node (lf 15637881001) (lf 133605361344659) (lf 3195139) (lf 13825065018)))) (node (node (node (node (lf 1335435) (lf 16241279040) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 2040021) (lf 3244315)) (node (node (lf 113809185431687) (lf 138554706460786) (lf 113809185431687) (lf 113809185431687)) (lf 66524816023593) (lf 9298154428528259072156) (lf 3162451)) (node (lf 6789122479188201341064) (lf 1646665) (lf 1630362445917470794) (lf 9664225296)) (node (lf 811043) (lf 1712209) (lf 68727597867123) (lf 16912449566))) (node (node (node (lf 13356032135) (lf 15369617486) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 1794139) (lf 3162407)) (node (lf 1812127763) (lf 35738222026805) (lf 1089997568963535010) (lf 3162467)) (node (lf 85772310036618) (lf 58829979639883) (lf 110016382146554406048989228) (lf 10200924184)) (node (lf 1876141) (lf 123709085573321) (lf 9298262528114529304756) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 15033213024) (lf 5033385995) (lf 5033385995)) (lf 11289920812058490978322) (lf 53332555817037) (lf 3359035)) (node (lf 46731190542357) (lf 138551150149804) (lf 6913024039) (lf 3285391)) (node (lf 1288047087694594062) (lf 981897982156300426) (lf 1974385) (lf 10469269532)) (node (lf 7046766631) (lf 63228026200147) (lf 1711436585663037532) (lf 14630469678))) (node (node (node (lf 112710479093899) (lf 16644874360) (lf 112710479093899) (lf 112710479093899)) (lf 12416622741) (lf 139103053766869) (lf 3227973)) (node (lf 10268893319) (lf 1876173) (lf 66528037642281) (lf 3187075)) (node (lf 53328528777233) (lf 14027432077) (lf 7852679251) (lf 286750)) (node (lf 32438747504683) (lf 7852433491) (lf 3326211) (lf 1876026)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 1843353) (lf 3359007)) (node (lf 82209907429036952849072140) (lf 16711622837) (lf 193520556802128) (lf 3391835)) (node (lf 50029859676187) (lf 7047094345) (lf 130307900334283) (lf 9664503824)) (node (lf 1859747) (lf 62127843434569) (lf 112434528969722038816768052) (lf 1335354))) (node (node (node (lf 9740205152083120300038) (lf 133054732320846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62126769446959) (lf 1558296054712647706) (lf 3195179)) (node (lf 5570256915) (lf 33539064504349) (lf 860261) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 99740291179273090748661770) (lf 132507057873101) (lf 113259898847256)) (node (lf 56628003282983) (lf 123709085573265) (lf 942183) (lf 16107044899))) (node (node (node (lf 13624254603) (lf 131956428636256) (lf 13624254603) (lf 13624254603)) (lf 1089970077883973778) (lf 51133398294557) (lf 3522875)) (node (lf 99516339626131) (lf 1441187618913386528) (lf 128108608413863) (lf 3482023)) (node (lf 18144022470673) (lf 1679437) (lf 1657386792527724592) (lf 10469507100)) (node (lf 7046897705) (lf 14698586323) (lf 139104127525053) (lf 15435874350))) (node (node (node (lf 918828891648401546) (lf 131956831289446) (lf 918828891648401546) (lf 918828891648401546)) (lf 9002857885867424759956) (lf 139103053766813) (lf 3342663)) (node (lf 1253401) (lf 56630151028807) (lf 136905372803303) (lf 3416479)) (node (lf 53330676293657) (lf 8707854109071898132620) (lf 7718330419) (lf 524318)) (node (lf 58827831861259) (lf 16443416787) (lf 3547567) (lf 16241279034)))) (node (node (node (node (lf 4764917767) (lf 15704342595) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 16711950549) (lf 3490079)) (node (lf 114910844559497) (lf 1116994424494424216) (lf 15101305041) (lf 3318163)) (node (lf 32437673615371) (lf 15638012103) (lf 129207784521898) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 62128917192781) (lf 139104664576213) (lf 13825064995))) (node (node (node (lf 900812294652502150) (lf 14630559834) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446929) (lf 120410684874907) (lf 3408175)) (node (lf 14161191059) (lf 35738221977629) (lf 1908965) (lf 3359083)) (node (lf 6936696433977169445004) (lf 113813212455051) (lf 130307900154029) (lf 15369175064)) (node (lf 15503532199) (lf 132505178579089) (lf 8121131065) (lf 16643981347))) (node (node (node (lf 11476885643) (lf 15435874405) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 53332555767837) (lf 3408193)) (node (lf 954862087519273109) (lf 680003) (lf 1044962122311188646) (lf 3342709)) (node (lf 35736342749209) (lf 7315628109) (lf 132506789224625) (lf 123155772080156)) (node (lf 12416589993) (lf 133604958691475) (lf 139104060407996) (lf 16643981358))) (node (node (node (lf 43432789811215) (lf 131957099724906) (lf 43432789811215) (lf 43432789811215)) (lf 1466519) (lf 123709890863261) (lf 3244363)) (node (lf 10330428900450345598996) (lf 13893181639) (lf 136904835915945) (lf 3383707)) (node (lf 123705863938193) (lf 1504246261309030414) (lf 134706483716275) (lf 15033171998)) (node (lf 129204227498123) (lf 16443482325) (lf 3457297) (lf 13825065024))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f22449c4b90a61 0x1c3244ac239047e 0x225e44a8709046e 0xbca44cc39906f5) (w 0xc6c1c4489b8646 0x1f4112489d871a 0x228637f8616913f 0x1bfc32e48a38cba)) (q (w 0x229e45182d6914b 0x59c454c1230299 0x22ae425878d0ff2 0xe22456c05b0121) (w 0x17dc33348af875a 0x1992458c2d90ccf 0x22ce30f82d90bea 0x1984375c6ed0dd5))) (q (q (w 0x22de09187ea916b 0xbca45cc4ab09b5 0x1bfc31e48bb8836 0x22fe0b3849c917b) (w 0x230642181230fe1 0x193a461c8a10d41 0x2316350864f8dfe 0x231e43b83a70e35)) (q (w 0x23263c483a70e09 0x67c338869f0c55 0x5e424e48cb85ca 0x18f6452863c919b) (w 0x1422467c3470881 0xf8422048d183ba 0x226e1b1889a91a7 0x1bfc36848d58716)))) (q (q (q (w 0xeb41d982f291af 0x236e062858a91b3 0x1b22310c5f70c41 0x14c431388dd8dca) (w 0x14c446e866e91bf 0x15f428c453185ca 0x238645e86d091bb 0x1872471c23705b1)) (q (w 0x1d9a472c6410dae 0xacc3ae48e78566 0x5d424e48e985aa 0x48c0a748eb874e) (w 0xe32477c16711db 0x6fc43b48d591aa 0x23ce0fa822491e3 0x1c5247ac7730eea))) (q (q (w 0x127247bc16702c6 0xedc1c548f98d42 0x2124255884291f7 0x191a47ec5b30b6a) (w 0x67c12786230dde 0x23fe15a82d28c8f 0xbca138c2710b61 0xc6c18689018756)) (q (w 0x2416472814e9207 0x241e10982150bb5 0x1582484c64f0cb9 0x14d428e490b8a6a) (w 0x243e1f9889a921b 0x24462238445094a 0x542489c5990b11 0x1a8a48ac2d71146))))) (q (q (q (q (w 0x1bca48bc6f50dee 0x1aac35449198bf2 0x126c48ec6651237 0x1a22490c2d7123f) (w 0x1aac34546898dae 0x185a491c6430d17 0x230c24d46179232 0x1bd437b865e9233)) (q (w 0x4ac0968012924b 0x24a637f8694924f 0x17d432a492b8d42 0x24be37b8650925b) (w 0x24b434d49318c32 0x1e5c49387e8925b 0x1e963d28012924f 0x4a499c9290de5))) (q (q (w 0x1e6c00949358f8a 0x1ea63d480128f37 0xe123cbc7970025 0x11e41794937860a) (w 0xcec223493988fa 0x104445d493b88e6 0x24f648e82d69177 0x89c320c5f30c81)) (q (w 0xb342ed493f8cc6 0x6bc0d884c10986 0x4cc00681309283 0x4ce1d482f28263) (w 0x1eb617987ad0025 0x17624a1c249054d 0x226c4a2c4c10986 0x251e23584a50882)))) (q (q (q (w 0x19124a4c36d0bb1 0x11cc17946458bee 0x253637b86f49297 0x18922fac5f50c3d) (w 0x187e0cf864d0de2 0x176a4a7c66b05c9 0x6ca4a8c4c10986 0x18b23e2c8730f8a)) (q (w 0x161a2f8c19f0be2 0x1a82316c4bd0986 0x15824a9c227117a 0x16cc40749558a82) (w 0x237c0cf49579022 0x25662cc858691bf 0xb5a4adc4ab0a35 0x1bfc342495d927e))) (q (q (w 0x1a5a4b0c6a112bf 0x13dc44549638dee 0xc141c5496590fa 0x25a6344861c92cf) (w 0x15042b2496b86fe 0xe1402e809092db 0xd24220496f8716 0xad4159876c92e3)) (q (w 0x1fc4159876292e7 0x1da415987f692eb 0x1d4c16287e092ef 0x25ee459815092f3) (w 0x187e436861f0525 0x4a4bec7930025 0x130c2c247a18f42 0x23940a8497f897a)))))) (q (q (q (q (q (w 0x6440e24981844e 0x7640ee8566838b 0x158c19285069307 0x4543b149858aca) (w 0x172a4c3c7f10f0a 0x159a4c4c4bf0986 0xf2a4c5c3230652 0xe2c1c6832306c6)) (q (w 0x263e2f986d4931b 0x2646030851d0961 0x1d7c42e845b1079 0x84c10e851c9327) (w 0x13041b6854c932b 0x266637f86be932f 0xaa24cdc3090715 0xb624cec2bd03ea))) (q (q (w 0x24fc16c499f846a 0x268e47085549343 0x14442aa88d70d7d 0x269e2908562934b) (w 0x1afe16a88a50d7d 0xbca452c92505a9 0xe3c1c549a987ae 0x26b6260854a9357)) (q (w 0x188c4d7c6ef0bc5 0x15924d8c19f000a 0x7d411449b38456 0x26de32e82d6936b) (w 0x26e6112863d05ad 0x178e2f285e30009 0xe2a2f2c94d0da5 0x242416b402d805a)))) (q (q (q (w 0x26ee37b863e8da7 0x242416a46518ca2 0x242648482a8937b 0x26fe3fc81f50fbd) (w 0x195a4e0c3b105e5 0x14842ea45f78bee 0x65c25e84ae8caf 0x270e32786f2895f)) (q (w 0x271602f80610a3d 0x147a4e3c3470719 0x146a4e4c05b00ba 0x235c34249cb8a6a) (w 0x1b542f9866291af 0x1b562ab82d90be7 0x252a4e6c5350bb1 0x273e220894b88de))) (q (q (w 0x1b0a4e8c9a30449 0x275632989d38dae 0x275e2ef82730bb1 0x144c4eac9d50551) (w 0x276e37b86c093b3 0x15824eec5210bbd 0x238411249df89f2 0x1b064dd86c091c3)) (q (w 0x1a3a4ddc3ff0bbd 0x19f2347c66b0dde 0xcd4335867d8dde 0xd1c22449e185ca) (w 0x27962d285dc93c7 0x279e3ed82350e3d 0x225c4f349e9846e 0x27ae29185d493cf))))) (q (q (q (q (w 0xbfc4f6c40d05e5 0xf8422449ef8816 0x27ce291855693e3 0xe324d1c9a3044d) (w 0x11a422349f5860a 0x27e602c838893ef 0x11024fdc46905e5 0xaf43ab49fd88d2)) (q (w 0xac017840a93ff 0x28061fc82f28057 0xe12501c36b0646 0xc741864a0585fe) (w 0x28261b28444940f 0x15842b281e30a0d 0x28361fd82f29417 0x283e206841305e5))) (q (q (w 0x102a508c2170599 0xfe42224a13860e 0x10941794a1585e6 0x286618e82f2942f) (w 0x1f8a14fc1a7053d 0xfd41794a1b83ea 0x287e02d8012943b 0xe1a233c46713f5)) (q (w 0xebc09949fb8676 0xebe47085568267 0x1752396c72d0025 0x19aa2fcc5f90de6) (w 0x19ae1728005135e 0xbca0d0c1a10025 0x13942e543c18782 0x28861fd85d8935f)))) (q (q (q (w 0x1262256c4bd0959 0xbb42464a23927a 0xe9c24e448b8916 0x28961f08444891b) (w 0x111a513c6ab0db1 0x1612514c4730682 0xf742228a2b87fe 0x28be1a38384945b)) (q (w 0x1262518c31d0815 0x28d60a68a339186 0x27c422081110896 0x28242244a3787c2) (w 0x28e6062812e9413 0x186251dc2bd0551 0x12ac2c24a3d8dee 0x11040308350947f))) (q (q (w 0xb1416a4a41888a 0x152e1b8854a9487 0x17e621a85f90d29 0xe641be8961092d) (w 0x291e291850e948b 0xc860118321007d 0x1a5a524c4f70acd 0x10841794697947a)) (q (w 0x107c50b4a3d884e 0xf061dd83c0883f 0x285e19781170871 0x159c2b082190a95) (w 0x1b0c36b86988a97 0x158c2a282f28d87 0x230c24e4a4b9316 0xe6c527c14f149b))))))) (q (q (q (q (q (q (w 0x4540a64a5180fe 0xbcc1eb834e94a7 0x29c010803e94ab 0xc1420540218156) (w 0x2966228843894af 0x296e1c5802712dd 0x12624fcc06113f1 0x297e21b8a5d9256)) (q (w 0xcf4530c53b0a31 0x289e51386a894c7 0x13be277823d0aa9 0xdea532c3e10f9d) (w 0x532533c49d12c2 0x13ec26e4a69949a 0xe5424e4a6b837e 0x29be1cc87da94db))) (q (q (w 0x1cba538c1d90389 0x1a8c24c4a7382c2 0x19ce33982e494eb 0x1f5c53bc5b50fbd) (w 0x29ee2da87d694f3 0x29e253ec0f10e5d 0x24942ea4a7f881e 0x2a0e15a87c69503)) (q (w 0x199c5214a858f92 0xe12544c6ad150f 0xa41c24a8b871e 0x941c64a8d8712) (w 0xa9a547ca13060e 0x289c24b4a91857a 0x235c2a94a938aa6 0x161246bc3991132)))) (q (q (q (w 0x2a5e2558a9587f6 0x287c28f4a7f94fe 0x125a50fca8f0712 0x1e4c50f87cd0732) (w 0x1bd437b86a304aa 0x16142c5858d0b9e 0x230c0a74a1f8fc2 0x48c1d381650936)) (q (w 0x4c04687730e12 0x1e4c1c48a8d00f2 0x48c53448c38f8e 0x384397877302c2) (w 0x2a663e3840b083a 0xe6414d89af1525 0x230c3eb8a770f9a 0x15fc12a82530366))) (q (q (w 0x11443ed87d50f26 0x2a760b387c89537 0x2a8624c8a9f8ee6 0x173c37a86f70d46) (w 0x287c54d85890b1a 0x14fc1b683670a42 0x1f8422885370fb6 0x1f5453f82f30a76)) (q (w 0x287e1cc85568deb 0x29da54dc05b0401 0x1f44551c7d7082a 0x17c10046f58dea) (w 0x1bd422087ce954b 0x29fc179837106ce 0x6fc26e46f58faa 0x6cc2d88aa789fe))))) (q (q (q (q (w 0x12ac2c2858b04d6 0xbcc29d853f0dea 0x1bd63ea879314fe 0x126a461c3e51185) (w 0x48c0b384371256 0xe643e387730f92 0x11444618a7f8f9a 0xf3429d836d0fc2)) (q (w 0xbca461c7db0dea 0x1f544618aa987b2 0x2aa2461c7d10dea 0x1f544618aab8a6e) (w 0x5943b948c38dea 0x230c1b38aa8955b 0x1bd453286f50faa 0x297a461ca79082a))) (q (q (w 0x1dcc3e4812302ce 0x24dc53f4aaf8f8e 0x29fe179836706da 0x161a558c4150fa1) (w 0xbca559c59d04a6 0x2ade29d8ab587e6 0x14fc28f8aa5088d 0xf74179836706e2)) (q (w 0xb92552c7cf0956 0xf3453f466f8cde 0x2adc3f084511186 0x1f6c1ec86f50faa) (w 0x1e4c5528ab10dea 0x29fe46186f50faa 0x17962a985e50b9d 0x234626d88d109c5)))) (q (q (q (w 0x1bd2552c4e50aa5 0x12ac53f88d1080a 0xe2a461c7d51186 0x2aac4614a7f804e) (w 0x1dca37ac6f50faa 0x2aae15588c38246 0x1aa435587c70caa 0xcf43e68399092e)) (q (w 0x114428d851903da 0x162c2cc82490fc2 0x2ade3ed86f50b0a 0x71c32380b9086d) (w 0x6cc15d82b90542 0x16242c6859d0ba6 0x1bec34a8aab0492 0x1a8435586ff0caa))) (q (q (w 0x1e4422884970d52 0x15ac3ea87d30f26 0x1a562cc85d88543 0xdac34a82a10fc1) (w 0x16c3e38389071e 0xcf428e81ed03fe 0x8040d381c48543 0x3cc2c485c7050a)) (q (w 0xa8455cc01304aa 0xcf4547851d0f26 0x29ce53987728543 0x2a62150c6f50541) (w 0x171c1424a99861a 0xcb428e4abb8b12 0x2aac44c8abd83da 0x1aac37f86550d0a)))))) (q (q (q (q (q (w 0x114424b86a90d42 0x265416646858732 0x1a542ed848506ca 0x15fc12986850fc2) (w 0xbd43e38abb0492 0x2a6401580f50816 0xa843e683990dea 0x1f6c3ea82f3156e)) (q (w 0x27e455c851c8543 0x1f1a342c793151e 0x195428e81ed1476 0xe6424b86a90d56) (w 0x1d4c3f086850f9a 0x112c23a836b1296 0x28241a081110882 0xbcc37a82a10f9e))) (q (q (w 0xa8655887db0faa 0x1f1c342c1230555 0x1bfe0bc87088d53 0x1c224fec34113f9) (w 0xe3c1ce84a502fe 0x2a6603f87729477 0x2aae2ce82530b11 0x10b255bc1230871)) (q (w 0xb9255cc40b01e2 0xd0422046718ce2 0xa861508a789577 0x16c255fc4a70b09) (w 0x2b062c2858b04d6 0xe242b282111535 0x2a6e19e83ab0a3a 0x1c2411583bf0ac9)))) (q (q (q (w 0xad40918a511446 0x1dcc3e487c702c2 0x5dc3e44ac388a2 0x1074561872e958b) (w 0xbcc1508a9b0f9a 0x2ac43c987d50dea 0x2ac61d58a0a9537 0x6ca54dca9b14f1)) (q (w 0x9a44ca85610a0a 0x16242ed836506d6 0x1f8453b85990d2a 0x1f5c37a87931536) (w 0x29de15087d505e6 0x2a6e1be89610935 0x48c3e34ac380fe 0x8041088564958f))) (q (q (w 0x2824220805f06d6 0xa8437a851d0f26 0x1f3c3ea82f30682 0x1a3c17242a194ee) (w 0x29de355869a8d1f 0xa8653c840f0541 0x1dcc12481ed0d51 0x126446282a68d53)) (q (w 0x29e60b38123118b 0xd3a544ca890931 0x2b2628d851900c6 0x29f63e4829114f9) (w 0x167c565c4790bb1 0x11442ec87e0959b 0x24e42ec4acf8896 0x2b4e109820095a3))))) (q (q (q (q (w 0xd942ef84151581 0x2b4c3ea8a9505e6 0x256c255851900c6 0x2a563c986f50542) (w 0x1aac34d88c314b1 0x1a6e35487c70caa 0x1f82354ca970541 0x270c2e9469b8d36)) (q (w 0x1f3c2ef869a8d57 0x1aa4179834106ca 0xcb43ea8a950fa2 0x162c28c806315a6) (w 0x1bd4150895b0956 0x13dc2b042a18f26 0x1aa603f814e8d37 0x1e4e03f896b029d))) (q (q (w 0x95a256c1970959 0x130c2d64257832a 0x16be26185ae8b5b 0x802258c1970961) (w 0x130c2d542018326 0x9c626182708b57 0x15222d8c4c30b61 0x12fc28445498982)) (q (w 0x1536260854c8a13 0x2b4a283c4bf0a0d 0x62c0fd496b832a 0x13ce25b84f283f7) (w 0xce217ec2db05f9 0xb7419b433985ba 0xcd616e8334866f 0x13d20fec18b03f9)))) (q (q (q (w 0x12ec2cb44f5896e 0x93e0c6824e8b2f 0x14ba299c4b90a65 0xb7c1ea452f8972) (w 0x7e60c581f887ab 0x12a20ddc1890375 0x63432344a9831e 0x187e3df861e8c8f)) (q (w 0x124c8c1971321 0x17bc00245ed8bda 0x179e2f380048bdf 0x122f4c5e90009) (w 0x188c0cf40058bd6 0x188e312819e8bd7 0x67a312c627033d 0x18ac0cf46278c52))) (q (q (w 0xb9633682e4833f 0xc62314c67b0631 0x1b8c2dc43198cf2 0x19b637385b88c57) (w 0x16e233cc6e90b71 0x1bdc30a45b98dc2 0x182e376860a8c2b 0x17fa314c6ed0c51)) (q (w 0x19a430045ff8dae 0x1836334860c8c03 0x18ba334c6ef0d5d 0x1bbc31a462f8dde) (w 0x16e637785b88c6b 0x18da33dc6f10d61 0x1bc42f346378de2 0x188e37886228bcf)))))))) (q (q (q (q (q (q (q (w 0x17a2172c6f105c9 0x1b9431245e98dca 0x19be372866e8c4b 0x1b2a357c6cf0d65) (w 0x1b3c00246b18d9e 0x189e3678626800b 0x17b2340c69f0d01 0x1a7c33845ed8d3e)) (q (w 0x192e32d864a8ce3 0x4a2f7c65b0bdd 0x69400941918322 0x65e0cb8012834b) (w 0x4a0c9c1930025 0x68c0094195832a 0x196e3ce80128347 0x4a34fc7ab0025))) (q (q (w 0x1ec400946b38ee2 0x1b3e3de80128d97 0x4a36bc7b90025 0x1f0400946e18ea2) (w 0x1b963da80128dc7 0x6ca009c7070025 0x3c0d9400b8016 0x4600881b2801f)) (q (w 0x6ce25a82e10951 0x2642254c4bd0961 0x59452844b180be 0xa843ea8aa88dcf) (w 0x1bb60e184e28dd3 0x1bb40c946ef8612 0x256c03183e5080a 0x1bd425585190542)))) (q (q (q (w 0xc2c0ca46f19546 0x258c34346f78192 0x69c28385668e0f 0x2a42283c9ad0432) (w 0x2c0ca47518232 0xacc16a4771801e 0x1eae08c87528f3b 0x2b423d8c3710ac9)) (q (w 0x150450547b58a82 0x1ef615185128f73 0x19223e0c697029d 0x28aa4c8c24f0bda) (w 0xfdc2c54a2b87ea 0x25a40a74a518b0e 0x1dca54ac3811523 0x1741a94a97829e))) (q (q (w 0x2b4e1c583851553 0x26b24f6c7d513d9 0x2b562b085670432 0x152256bc8a90ee5) (w 0x2b6e2ee8ad9843a 0x225c2ab4acb9596 0x2b7e16185f095bb 0x4642ea89330871)) (q (w 0x1752570c2bd08b6 0x17cc16b46178c2e 0x116c50b4ae3856a 0x2afe1e68abe95cb) (w 0x2342573c98f0aad 0xe7436a4ae9894e 0x1cbc38488970522 0x54c3e4817d02fe))))) (q (q (q (q (w 0x29f41e68a568dab 0x199c4948a43086e 0x45c2ea86fd0de6 0x17343a9897908b6) (w 0x1382575c7df0f92 0x155418284e514b6 0xa4416c8663131e 0x5f40bf872f112e)) (q (w 0x1f7c3e4877315d6 0x2a0416b4aeb82a6 0x2bbe253858a95db 0x2bc60d985ef0d6d) (w 0x11fc1de817f0949 0xcbc57087c695e7 0x257c3688adc95eb 0x2b7637887d90a46))) (q (q (w 0x1c2456e8a9906f9 0x1d4c23f8a3b15e6 0x148c4f6832f15ea 0x28ee37887d90fb6) (w 0x2baa54cc3a9126d 0x2a641b284a5082a 0x2a8c51d87cd0752 0x1f643ed852313da)) (q (w 0x24dc3e64a3b8de2 0x1a4a54cc32d065e 0x2bae1ea8add8bde 0x5c07181f708aa) (w 0x53c15484390876 0x22843278929029a 0x48c15a82d50cba 0x1e443e5815f0f8e)))) (q (q (q (w 0xa441dd8a990ad6 0x1f7c39787c90ee6 0x1bc43ec8415082e 0x11564f68a3b1546) (w 0x3c008800b12f9 0x2bd61e685889477 0x2a441be4af78492 0x2b1c57cc07f1523)) (q (w 0x1cbc3e481730ee6 0x1c243e6832f082e 0x1f641c783bd0752 0x19aa57dc9ed0de2) (w 0x5c07183ed09da 0x10e421d85c3010a 0x24a4375814f029a 0xb5432e86611142))) (q (q (w 0x177c2c682ad158e 0x1f2c3e987d515a2 0x1f8423e83570f22 0xfb614889ed08aa) (w 0x2bbe12483cd15dd 0x2664153843b0a1e 0xb5432e864f1252 0x53a57ec7c70566)) (q (w 0x19741c588a100f2 0x2b1c3e682d5060a 0x2a642ef83ed055a 0x1f2414884a502a6) (w 0x1f7c37887d91546 0x11f457d84170e5e 0xfb622a87e113da 0x1b543a9811715f9)))))) (q (q (q (q (q (w 0x14841b389370f9a 0x12940a98a9907da 0x1f6455187c90522 0x2bec20b872f0fbe) (w 0x11543f089ed08fa 0xfb63b986f10fb6 0x139416a88b50b85 0x177c2b0858d055a)) (q (w 0xa441f6854115a2 0x105c0a9872f0f92 0x1f543ef8afb094a 0x27b422a87e108fa) (w 0x270c15443ed882a 0x22d627b854a88ab 0x159c290822b15d9 0x234a4e1c4f70ac2))) (q (q (w 0x143a576c36308d2 0x2bb43e74afb93b6 0x912576c9ed07da 0x15942ef84fb042e) (w 0x1d4a57ec5410ac2 0x291c36a86c7150e 0x1b563e481530a46 0x2a1e07980f512f9)) (q (w 0x1f6c2b084d30816 0x1f8456084a70daa 0x1b563ef87d90faa 0x143c17a855106f5) (w 0x162c07084a70816 0x4443b98a39029a 0x15442b087da8aa3 0x266437585c309ca)))) (q (q (q (w 0x197433088a112be 0x1634156813b05aa 0x1f3436a8ad10bbe 0xcb41a1833b06ce) (w 0x1cbc50484410522 0x54c3e4841707c2 0x1bc43ec87d5094a 0x1f3c23482ed1546)) (q (w 0x2bb43ef89ed07da 0xc2c20543ed882a 0x1b5617a837a8aa3 0x1f7a378c5210b9d) (w 0x2a8e3ee89ed8b66 0x17e2568cafb0d0d 0x10da2fcc523065e 0x1d462e987510ae6))) (q (q (w 0x1dca576c8a305a9 0x8542a64afb829a 0x154a580c51f15ff 0x25f2581c5d90a42) (w 0x10fe21f89f9151a 0x1762582c5230aa5 0x111a56dc5a515b6 0x2c261968b078222)) (q (w 0x1d42585c32d0881 0x10da3a8c45b0232 0x177a586c11708b6 0x9cc2d64b0f84e6) (w 0x51405d80dc9623 0xbd42054b138292 0x2c5e014840a962b 0x2c462ec8b110bbd))))) (q (q (q (q (w 0x2b3c2ee86f515b1 0x1f54179859f0896 0xf5400d8adc95b3 0x10e41be81f7016e) (w 0x14541bd87c7086a 0x16143ec84a7065e 0x24a44cc83d90542 0x2b6424b86a112be)) (q (w 0x1f5417983eb0b3e 0xe643ee87910f96 0x24ac21d4add8fb6 0x1f243b98123117e) (w 0xb8c1ea4b198f8e 0x17bc33b869305fa 0x10e400d8047016e 0x146258dc899086a))) (q (q (w 0x1bfc16b4b1d86ca 0x158c2b0822b077e 0x143c10485328dff 0x1c2448d88cc963f) (w 0x158437f83bf0cca 0x23363ea8a3a8dff 0x13ec2b0838f0dfd 0xab416587c9119a)) (q (w 0x150456785df0b42 0x1bfe22987530896 0x1f2451dc1711445 0xab42b287530456) (w 0x17642ed836b090a 0x1a3c1ea4b218a82 0x2c8e19784348d1f 0x2264592c01b05f9)))) (q (q (q (w 0x19aa593c39906fa 0x246c24b466b8112 0x6c2f786769653 0x2c9c1e980471657) (w 0x10d421c889906fa 0x12141794b2d8732 0x2cc62ef8b2f8906 0x10d2599cac70ee5)) (q (w 0x12ac1e68519065a 0x2dc2f74b358542 0x2cde026801b0cee 0x2c9c44c84350872) (w 0x13b41978513148a 0x148437a8a930fb2 0x2ce61cc87910f96 0x10d417a83cd0815))) (q (q (w 0x2cd43ec832f1132 0xbb421680f11672 0x257c2da8add0fae 0x1f7435089991252) (w 0x1f441cc84970b66 0x2b763f087df0fb6 0x1ad459381b315a1 0x2b4617286710cea)) (q (w 0xbd44cc8ae90a1d 0x13b42a988d70da2 0xcbc2da87d715a2 0x1f5429086f50fb2) (w 0xe643ef87cb0fa6 0x299a276c7dd0fb6 0x2a743ec82f5065e 0x16043b982a10816))))))) (q (q (q (q (q (q (w 0x3c40df8299050a 0x16841658a7b119a 0x10b42768acf0bbe 0x27b43ee8ad905da) (w 0x113c22684530ea6 0x1f6c1cc8add0896 0x1f843e687df0fa2 0x235e1fc8a2089db)) (q (w 0x1b1448d8ac50931 0x22ec253872f0a1e 0xcbc2cf83f30b0a 0x1bd42a087d905e6) (w 0x2aba510c7d50a42 0x2c541bd4ad9879a 0x2b7624b86a112be 0x1c2412182411199))) (q (q (w 0x2b741c7839b0aca 0x2b6415087d9065e 0xbcc59080f10b42 0x10b43ea8a2111ae) (w 0x27b43ee8a2111ae 0x13b43f087cd0fa2 0x235c5884a218f9e 0xa4435f850e95bb)) (q (w 0x161439784a702ee 0xab43e487d51176 0x1afe2cf83f30bba 0x15043ec82f3065e) (w 0x1f7c3ea85210dea 0x1f843ee87cf0f9a 0xbcc37f8a7a95d3 0x27b43ee8ae911ae)))) (q (q (q (w 0x1f542768a210896 0x1f843e787df0fa2 0x28860bb82d489db 0x14ba574c5230b9d) (w 0x13e426d452f8d92 0xc0c26d4b158606 0x2cee1738ac8964f 0x158a59ec4ab1629)) (q (w 0x1bd259fc565064a 0xc2c3764b41967a 0xd141f2897d0ddb 0x2cf428c8ac90542) (w 0x2c941bd4b438956 0x226459b8b2586fa 0x144c52284350872 0x139445c87d9065e))) (q (q (w 0x2ce4549830f0606 0xe643c887cb0a42 0x2cec59a4b378fae 0x291259cc42f0956) (w 0x2ce43ec832f1636 0x257c4948999166e 0x125c2da86a10fae 0xde43c887cb0732)) (q (w 0x2c6e4f687dd0fbe 0xbcc2e785410fc1 0x14843ea83eb07de 0x2ce62558ac0966f) (w 0x2bc259dcb411685 0x143c023801b016e 0xdec1be8439086a 0x1a844af89291332))))) (q (q (q (q (w 0x2b02578c32f092e 0x15044cc850f094e 0xfac59b82f30de6 0x10d405b83cd0d1e) (w 0x1f2c3e987d50872 0x173a59bc5210fba 0x1ad427686710b26 0x274c379850f0366)) (q (w 0x1f4c59b86991252 0x1f6424987df0f96 0x10bc3ee87d71676 0x246c55045938a42) (w 0x2c54253850f0d8a 0x2bc41ca83910b26 0xcbc3c887cb0a42 0x16d43eb8b3b0fb2))) (q (q (w 0x1f7458d87db0fbe 0x164e1bc842f13da 0x19d41ea82e31649 0x2dc00285e70d22) (w 0x10e421a80470036 0x257c494837b06fa 0x2ae2578c4970d42 0x29f4129828509ae)) (q (w 0x9042e188cd050e 0x15842b284e509f6 0x1a9437584d78fbe 0x1a3c1f583ef1542) (w 0x10e421a80b7079a 0xcbc24987cb0fa6 0x10bc3ee8b3b0fb2 0x1a8449489df06f2)))) (q (q (q (w 0xe6c3848a9f0932 0x2bc41c783950722 0x2cec3ec832f0b26 0x2c6c3ed85b50fae) (w 0x1f7c1bc87910f96 0x2de4f687dd085e 0x16122c9c4ab0a31 0x2c6e1fd8a7d87b2)) (q (w 0x143c2538b1505e6 0x14845a087d9065e 0x11443f086ff0faa 0x2d0e0df84e0966f) (w 0x167c53e4b458606 0x2d2620d872e968f 0x1f2416c87c90522 0x2d2e27c85670456))) (q (q (w 0x12545a586bf05e5 0x1bfc22587d5071e 0x1f6419784510fc2 0x14841bc842f1676) (w 0x1f5c59b86c70cce 0x27b43ee80b70b6a 0x2d2427644958fbe 0x246c24a849d158a)) (q (w 0x11442498b370d8a 0x1f7c2da87d7016e 0xde421789ed0fba 0xbcc27d8b44892b) (w 0xb2c164859f119a 0x1bfc24a85df159e 0x114c3a9844b0faa 0x1f7405b84510fc2)))))) (q (q (q (q (q (w 0x1f7c2da87d713da 0x22e43688aa4892b 0x2b4459287d912be 0x19d41cc87d70fba) (w 0xb963e587d305ca 0x19d612985a10b0d 0x22e429e8501119a 0xb9419787d90956)) (q (w 0x1f5c3ee830f0606 0x124c1bc84ed0a42 0x113422789ed085e 0x16d405b84510fc2) (w 0xb9624a87db0fbe 0x23340df850109c1 0x1f5c18182cb0592 0x124c27644958bbe))) (q (q (w 0xb9424a8451085e 0x114c3f087530b6a 0xde405b844b08a2 0x4ac4be40b78fbe) (w 0xf8459e82a085cb 0x14dc1a08518892b 0xf8c096897c89db 0x102a280c441088e)) (q (w 0xda405146bf81de 0x154607a8550954b 0xda4085810d0145 0x226c520842d050a) (w 0x12ac18e84d90e12 0x162c20586e707f6 0x3cc3b980930b12 0x1842a8897d018a)))) (q (q (q (w 0xf8422084450222 0x16d42d987d70fba 0x124c3ef83790faa 0x42e05b87cf0896) (w 0x1af2568c3e312f9 0x4b42484b378be2 0x245c24c4b3b93e2 0x59c5a4c5d3168b)) (q (w 0x1f243e38773056a 0xb5448e84989697 0x1dcc15a8167169b 0x2d2c2df87c70f92) (w 0x135a5a7c7df0216 0x135e17382ed0a82 0x13e4518828309c1 0x163426b42838606))) (q (q (w 0x1104590836315fa 0x1bac141894b1482 0x1dcc0b384990d4a 0x124c3ea84950f92) (w 0xca445c449587c2 0x2c8615084d78606 0xbb419686d51571 0xde4520844105ce)) (q (w 0x58452987c68dab 0x22ec070872f0ee6 0x11dc18187530816 0x2c8436a894b08e6) (w 0x1ab4350862112be 0x12543ed8399092e 0x1f741f08b4f0fc2 0x1f542da85b30fae))))) (q (q (q (q (w 0x1f3c24987df06f2 0x2cea05bc10b016e 0xa841a682e705d2 0x84c100410b87c2) (w 0x1b5609689f0892b 0x137201dc03b03d5 0x28ea0f5c4e3063e 0x9cc2d8431f8566)) (q (w 0x2c861c785609477 0x237629a88dd1399 0x12ac2c983651591 0x2d3e070840a9677) (w 0x242a5a8c9190299 0x25f25a9c3230652 0x32a5aac0ef01d6 0xf042524b5781a6))) (q (q (w 0x2d6e17a84da96b3 0x2b525aec40d16b1 0xfb25afc2e709f2 0x1f445518b618826) (w 0x258c58640b7816e 0x15045884b0d8c32 0x2b2427c84ae96c7 0x1b7a5b2c5351216)) (q (w 0x2144d84b678be2 0x8f40718b6981ca 0x5340a7820b057e 0x199c31082d505b2) (w 0x269e11589a6857f 0x2dae23a847105e5 0x146428f837115fd 0x2db620c82f295ff)))) (q (q (q (w 0x174c143858d0b95 0x1a8c333894d05aa 0x270c1c7849b0d5a 0x189431c81fa96df) (w 0x2dce2db87d696e3 0x17525b7c4f716dd 0xaf424d8b75922e 0x15042ec4b7788ca)) (q (w 0x2dee121870896f3 0xe645bec8b50fb5 0x1d4a5bfc7d5071e 0x7e41878b7716d6) (w 0x1af431c833309ea 0x17c43128a470a22 0x74c10585910ada 0x154c2ab85cf0baa))) (q (q (w 0x1e443e987d50a46 0x1a9c4c786a11332 0x112c24d86a3129a 0x164614382d88667) (w 0x136c26e802f15a1 0x145c487856095a3 0x1114223834d15a2 0xbca568c4f70faa)) (q (w 0x101420784410682 0x172a5bbc4db063a 0xfec16c8b81850e 0x1584115889b0f92) (w 0x2e0e3ea85170ac6 0x2e1629b83bf0ac1 0x2a7424e891d1705 0x11041f98b6c953b))))))))) (q (q (q (q (q (q (q (q (w 0x145c5908a9c96db 0x1b9c3848b8516da 0x13dc5688b770222 0x145e3e880b70faa) (w 0x2a760b0841d0e5d 0xbca568c5370a31 0x103c1794b218a06 0x2c45b44b6d8832)) (q (w 0xa9c11e823b04b6 0xb5c16a814d029e 0x199c31085f70222 0xd0439786ad088e) (w 0xad45b6841d117e 0x1f243e3839902ce 0x16dc3eb85170fb6 0x1e443e587d30faa))) (q (q (w 0x1dcc3e887dd016e 0x136a28bc7e10f9e 0x13f45934b6989fa 0x16463338590964f) (w 0x2dde215842305e5 0x1582335c0850cd5 0x2db45018b838a6e 0x1f542db87d709ee)) (q (w 0xaa25c3c7dd016e 0x1f1c4bc8b89822a 0x14740f687530f92 0x2db41a0837108ea) (w 0x1f5424b86ad0bee 0x1f6c1cc844b016e 0x1dcc28b87d1170e 0x26542ef45178f9e)))) (q (q (q (w 0x12c41004b878a7a 0x14ec5c3851d0a32 0x1f545b683411452 0x2e2e28b87cf016e) (w 0x2e2c4a58419016d 0x145e3e787d50a2e 0x11125c5c2b505a9 0x25f41f18b8d8256)) (q (w 0x270a5c7c5010686 0x1d4c4bc889b08ca 0x1f845c784410f92 0x25e620787d516da) (w 0x25e24e1c2b505ad 0x1014185872f02c2 0x2dc27b84db083a 0x2c2c53349798952))) (q (q (w 0x136c585c2f5080a 0x1a9c4c7855309ca 0x2da5c8c399093a 0x148c5c88a9d953a) (w 0x1f6425489790fb6 0x1f3c3ee8b730fc2 0x25e628b87730fa2 0x96c044824d1361)) (q (w 0x17dc16a814f054e 0xa125c8c6670c42 0x226c2b04b938492 0x2db420784410a82) (w 0x2e5627b84db080a 0x2a761cc8a9d0939 0x2c0e27285c51605 0x2e5e2d382970b95))))) (q (q (q (q (w 0xb5c11e81f71721 0x1f243e381150552 0x80c2a385df055a 0x2e3c3a98b97119a) (w 0x2c0c26f81c3037e 0x107439781611616 0x199c2fb898f16da 0xe6454e86ad0d4e)) (q (w 0x1f4c3ea8b950fb6 0x2a7605b87910f96 0x2dca581c5ed0c65 0x1f3c3ee8979153a) (w 0x1f6425487730fa2 0xccc5be49798a2e 0x2dfc20e872f02c2 0x1f6405b85bb098a))) (q (q (w 0x2dcc3ea8a030fc2 0x11cc5b643338fba 0x1f5428b89790666 0x1dcc3e887cf016e) (w 0x145e1a08a608667 0x25e63e488971385 0xcce05b84150665 0x14f4530c2cb0bbd)) (q (w 0x121415f8752953b 0x1f4c3ea82f3158e 0xab42ef87910f96 0x156215fc66705aa) (w 0x134c28c4ae395c6 0x2dfe4cc8a4696fb 0x154c2f286d10ada 0x13dc3ed83990a46)))) (q (q (q (w 0x2dc27285b70fae 0x11443ec832f0fba 0xb2c466456d8666 0x48c0fc45e58592) (w 0x98406841f98ee6 0x45c0a5810101fa 0x102c068c0e10ee6 0xc542e980050c06)) (q (w 0x15bc1e783d305ea 0x2cb400d8047079a 0x291452c843506f6 0x1ab430687910f96) (w 0x2534350892912be 0x11441cc84970d46 0x4060708afa81fb 0x4020a5cb7d0815))) (q (q (w 0xf34219814b158a 0x2ccc21b414b865a 0x24a407e814b15f7 0x1ab435085210c42) (w 0x1f6c1cc84971526 0x1314272856d09ee 0x1074397833308a2 0x34207ec0b70fba)) (q (w 0x174c301894f062a 0xf4c00285e30816 0x11c1e6856f079e 0x296421a82f50036) (w 0x24a44a6837b06fa 0x1a84351860d12be 0x1f2c3e984970d5a 0x288a068c4510f22)))))) (q (q (q (q (q (w 0x5dc2b3822b1506 0x1f6c20e872f0f92 0x1f720a5c38f0732 0x13c431440d181a2) (w 0x19bc312803505f2 0xae40fd86390bd2 0x173c2e982ab0a5a 0xf3c1e985790866)) (q (w 0x1e443e587d30ade 0x288a01ac331065e 0x230c21b41fb856a 0x1f545b68357006a) (w 0x2dc3ee841d0e5e 0x24a435685f70d4a 0x125c351894d0d42 0x1f2201ac33308a2))) (q (q (w 0xefc38481751386 0x14dc2b185610456 0x199c3e380350fb6 0xcbc3ec84970d5a) (w 0x3f4228814b01a2 0x2db41ab841d0e5e 0xd619980b70faa 0x91c5118021112d)) (q (w 0xab44ca81850f92 0xd942428373158a 0x2b3c2ec85db1406 0x1cbc3e887d50a76) (w 0x18ec0fc40d18fb6 0xf4c2ba85ed0a2a 0x10e421a801b008e 0x257c494899906f6)))) (q (q (q (w 0x2a4c24b85270d42 0xe643c887cb148a 0x1d4c2f285dc8037 0x6c07ec44b08a6) (w 0x13fc3ed80d10fb2 0xccc27285c509ee 0x2db43e880350fc2 0x1f7420e84190faa)) (q (w 0xf3421d401b816e 0x384494840b0297 0x299c53486a105ea 0x2e143ed8399093a) (w 0x1dcc56386e70e12 0x1f545b68333158a 0x7e605b841d0e5e 0x136c17a8ac514cd))) (q (q (w 0x1f6a1e9c41d0e5e 0xf4c1c7839912aa 0x1f8400d81f90952 0x2dc5b687d1006a) (w 0x2a743a9401b8faa 0x3420fcc44b08a6 0x3462e284f709fe 0xa3414482b10bd5)) (q (w 0x17dc15f85e30552 0x29a435680e301ca 0x2e143ed8399093a 0x2b1c373870901a2) (w 0x1f1c56287c90ee6 0x10643c887cb0fa6 0xcc420e872f081e 0x2db429d851d03da))))) (q (q (q (q (w 0x1f6419687d5016e 0x1f84199801b065e 0x1f745b987d1006a 0xd61e08b828037) (w 0x6e05b84150035 0x2dc20c8ad90541 0xa8453284510036 0x34605b801b0832)) (q (w 0x162a15fc8a50ba5 0x3443f0433187ce 0x1eac52f40d18fa2 0xf340bb84850f8e) (w 0x1cbc3e48695159e 0x106420e853b0542 0x1f442cc87d516da 0x1bd44a586948667))) (q (q (w 0x1f3c1e9c4190faa 0x2dc00d80d10666 0x2bc427b8a6e81a3 0xcce3c887cb0fae) (w 0xe64219c5231525 0x12b456c858489e3 0x6c2b58333098a 0x1f6422885c5065e)) (q (w 0x16442e54527816e 0x233424c859d0d5a 0x8ac120824302ee 0x1f6c38485670f92) (w 0x2bc41c783990736 0x6c2b587910f96 0x2dfc350456d816e 0xe642788497098e)))) (q (q (q (w 0x1f240bb81fa898f 0x15be3ea8a4b0456 0x174c26682a30a29 0x26644a6837b0872) (w 0x1a84351895f1252 0x1646228832f092e 0xe3c1cd8b7b0acd 0x16342b788cd0b22)) (q (w 0x2b6455585850f8e 0x131c3ed840f0036 0x2dc20e872f0ada 0x15a2263c32f08a2) (w 0x16462a2856f8482 0x15b426284ad098d 0xcbc05b841d0e5e 0x131e29384510fb2))) (q (q (w 0x2d7a293c2b516dd 0x131c3f046038646 0x3f2263c0d10fa2 0x3f63eb833309fe) (w 0x15043ed83991631 0x16141e68ad9159e 0x1f6419784c5095a 0xb5448e849c8667)) (q (w 0xab41cc87c902ee 0x112c37f85dd0fb6 0x3f42e5856d050e 0x107439783330fae) (w 0xcbc2b587d516da 0x6c05b85990fb2 0x3f606887d1098e 0x143a199ca270935))))))) (q (q (q (q (q (q (w 0x13dc25644c7934e 0x171427885850fb6 0x13d2278c7d909ca 0x1622171c59705c6) (w 0x11022b6c5cb04f2 0x2332314c37106ce 0x15a438482430b22 0x2d2a2c8c38f0736)) (q (w 0x2dc278856d0b1a 0x1a52278c01b07c2 0x13c43f0863988e6 0x1f541f08b6d0c52) (w 0x3443e8801b016e 0x29a2278c0fd0f9e 0x102c3ed80e10732 0x161425684d309ee))) (q (q (w 0x107439781610b8a 0x2c2c5a78a688c77 0x1642352c4450222 0xe643ed856d0b3a) (w 0x1dcc0b0863b0d4a 0x1114314872f0222 0x1f541f08b6d083a 0x3443e880b70036)) (q (w 0x13c422580fd0f9e 0xf843148b6c81a3 0x13c61b582f281fb 0x3f65b680fd0c71) (w 0x176a2b6c3630ac1 0x150434a45918a86 0x12ac593463985e6 0x34421283ec8c77)))) (q (q (q (w 0x156200dc0b70036 0x1c24353898f112a 0x1f6c1c783ad092e 0xc1427b833d070a) (w 0x1f542db87d716da 0x6c3e684e50fba 0x34620e8a72816f 0x291a1f6c2bd0ea1)) (q (w 0x2a643ed84350aea 0x1f5c494899909ee 0x2b1424c85b70d42 0x1f3c3ec87e10fba) (w 0xeac21987da884b 0x10743978425071e 0x6c3e687d516da 0x2dc3ec84e50fc2))) (q (q (w 0x1f6c1c78432884b 0x16dc3eb84f7126e 0x1f343ea8b6d0676 0x1f6421284e50036) (w 0x1f743f087d1016e 0xcf449b8b72816f 0x1f1a212c7d516da 0x1ab40ba866712f2)) (q (w 0xeb424b87db0e12 0x1cbc212838f0756 0x1f343ea8b6d083a 0xbca0bac7dd0036) (w 0xc1426d44258a6e 0x6c3e68b730867 0x1f840ba84a90fba 0x233a05bc7d1016e))))) (q (q (q (q (w 0xd9c2ec417587e6 0x16dc3eb893706ca 0x1a9450189488d4b 0x1f7405b801b0f9a) (w 0x1d462e287d516da 0x24dc4668a03170d 0x12a4270833d037e 0x1f5c2198305172e)) (q (w 0x1f545b687dd0b6e 0x6c3e687510f57 0x1e454b40b7816e 0x225610a82008ea3) (w 0x2296047808d12f9 0xcde4a7867d066d 0xfde1ff83f7119d 0x9da33ecadb05e5))) (q (q (w 0x5443b940d781ae 0x233608887509187 0x111a4a4ca270aad 0x384461495596d6) (w 0x2c424bcc0791187 0x2a8a4d3c2f30a76 0x16c1c440b7816e 0x29be1a5851f1497)) (q (w 0x2b420bac3f902e9 0x23342234a73867a 0x31c21f4a83868e 0x10fe1a388cf088e) (w 0x25f41eb80f314ad 0xcec1a4802705e6 0x1f5449b838b0652 0x163c2e94a93860a)))) (q (q (q (w 0x2a661748488952f 0x2a8e11d823d0be1 0x2cc563c25b0c8d 0x22a453c82d5047a) (w 0x1dcc15a8a230476 0x1f4c55787c70f92 0x1ab431086670ad6 0xf8420c82a094f3)) (q (w 0x2b3c53c87ce959f 0x34405b87e10fa2 0x126253cc7db0fa2 0x1f4453c8acf81a2) (w 0xa841ef82f294f3 0x1f54184830112fa 0x291c55f843495a3 0x1af436f82e2957f))) (q (q (w 0x155c0e9820b0be2 0x1f3a0e9c2670aa6 0xcb45b68abf0676 0x13140e9838f126e) (w 0x15ac3c887d30faa 0x1a844cc89290fbe 0x16342ea86a7131e 0x148c351894d0b9e)) (q (w 0x2bec3e741d38fc2 0x12b42c283cd07c2 0x25342e7858d03a6 0x1f3435086a31252) (w 0x1f843ec85230036 0x19c436e859683a7 0x29e40e98aa084cf 0x1f7c3ed80b70fa2)))))) (q (q (q (q (q (w 0xbcc19e859283a7 0x1f5431d8b470dea 0x28c415042e38956 0x2abc09183cd0202) (w 0x1f3c3b987c7153e 0x2b3c356862107a6 0x103c4bc88d487a7 0x18ee18287d514ae)) (q (w 0x2994350892915f5 0x1ab4310863b079a 0x1f3a068c7d101a2 0x16141e683e1155e) (w 0x6c3e680d1095a 0x1f7c0e983d30b32 0x1f7c56787d1016e 0xd9450040d18fa2))) (q (q (w 0x1dcc5628a3683a7 0x3c4543872f0692 0xf4e070801b0f9a 0x18ee3e783e114ae) (w 0xba408582e50921 0x233c547844905ce 0x42e1f083470542 0x22e4172c32911a1)) (q (w 0x1af618287d50956 0x1dcc56288a90f8d 0x295c07080f10e5e 0x188456c86dd8fa2) (w 0x6c3e687d10d5a 0x1f4431d87d11542 0x18ee00d87cd016e 0x29ea3c8c33b1175)))) (q (q (q (w 0x165a068c0d10c76 0xd2c1c4463b96ce 0xf642cd8584946f 0x22be19e88ae94cb) (w 0x24dc53cc3670ac1 0x288a543c3ab09ee 0x17543e485211366 0x1264351894d150a)) (q (w 0x2db439783ab158a 0x6c3e687d5083a 0x2a163f080d10fa2 0x2702547c33d0709) (w 0xec450249c18756 0x2a1654287de940b 0x8ac1568a230f91 0x150456285650bb6))) (q (q (w 0x10745b6872f0756 0x235c1794aa18faa 0x2a82557c53516a6 0x2a1400d87cd0b32) (w 0x34405b87d10fbe 0x25f401384e2950b 0x24dc554838a9543 0x59424c4aa9860a)) (q (w 0x258c3b987090d46 0xf341f28435114a 0xcec5aa87cf14ae 0x24dc46a832d067e) (w 0x29ec17687d5060a 0x1f4417382ed085a 0x16ec00d87cd016e 0x2cd43e74abf950a))))) (q (q (q (q (w 0x42e0858b41167a 0x2aa41f088c314ad 0xc141c580790216 0x1a84310892914f6) (w 0x1cbc56284990d5a 0x1f443ea8abf1176 0x6c3e680d1016e 0x38456b410b950a)) (q (w 0xf4c3e748c394ae 0x12b452b87c71186 0xfec3108ac50b0a 0x1ba4356872f07b2) (w 0xec424b88bb05e6 0x1f54085838f0756 0x1f3406880b70fa2 0xbfc569410b8036))) (q (q (w 0x141a461c2e70f8f 0x2a841c5450786ce 0x29bc1798ad107be 0xa843ea84ab14e6) (w 0x29e653c8ad48543 0x1d42283c5071415 0xf843e787519666 0x1ab431089790816)) (q (w 0x6c3e6838b0932 0x12b45a382f294f7 0x282c37a8aa18a82 0x1f343ea8a7b060a) (w 0x295a53dc5bb0036 0x2d1c2c484ad04fe 0xbcc374859f07b2 0x1f343ea8a7b0756)))) (q (q (q (w 0xa8450546e98036 0x102a150c7d50a6a 0xe2c45283e501d6 0xc145508a0a94f7) (w 0xee415087d514f6 0x2b14556872f0e12 0x6c3e685bb0dd2 0x2abc1f08ad28543)) (q (w 0x1ab431089791462 0x1f5417f838b0932 0x1f3415083b105ce 0x14d459f42a18036) (w 0x42c54f82a08dd3 0x2dc3e880d1150a 0x3461b28a1c816f 0x154c085ca270939))) (q (q (w 0x1394549838f0543 0x25e6182843309c6 0x1f5c50ec4f70865 0x2a162d985b70fbe) (w 0x2a8620583830885 0x2a0a19ac3350a1d 0xc1c356838d0c42 0xd1c1c78501093a)) (q (w 0x11943a9844b087e 0x1f4405b84510f9e 0x1f5a280c01b0f9a 0x12a42db852312f2) (w 0x6c3e685010fb2 0x1f4405b84510f9e 0x14063f087db0fba 0x233c1d583b11351)))))))) (q (q (q (q (q (q (q (w 0x1f3c22587d5087e 0x1f343e880b708a2 0x2a143e647d98036 0x14043ec84a90036) (w 0x29a2280c7e10fba 0x9407087d99356 0x1dcc4be83071426 0x25c422281110256)) (q (w 0x11943a9844b07c2 0x1f3c280801b0f9a 0x1f4405b87e108a2 0x1f860e184e08a03) (w 0x13824bcc3e71719 0x1a924d4c1c30612 0x13fc2f285e106da 0x1f5c3d58b6d0b8a))) (q (q (w 0x1f542d985b70fbe 0xfcc1f445e58fba 0x1eae0ec84e08d4b 0x26ae06380c114ad) (w 0x146428d834b0401 0x1f320fcc53503f2 0x1404225801b0bca 0x2dc3e784530ea6)) (q (w 0xb9426d45e58fa2 0x1d4e1768b6285cb 0xe3c1c68a4d1505 0x112c3e8843f068e) (w 0x6c3e68305016e 0x295c0888100887f 0x23341c64a83888a 0xf5c179833b1276)))) (q (q (q (w 0x293418287d51506 0x138c549838f064a 0xc1421f84a90866 0x179405b844b0fa2) (w 0x10fe00d87cd0a02 0x26c22f2c30116d1 0xdb417941f783ee 0x1f7421f8b72919b)) (q (w 0x7e417186bc887f 0x2dc00d87cd0956 0x140421f87d10f9e 0x1a5420c86f483f3) (w 0x1f5c22585b50fbe 0x2dc280843f03f2 0x4060808a5683f3 0xe2c34780ad1149))) (q (q (w 0x12341c783a30e12 0x40445086a1093a 0x1f2c3e983cd0862 0x1134227843f0ad6) (w 0x1f3418287d1016e 0x1d441c541018036 0x2c62171c3050f9e 0x10c61c787cf065a)) (q (w 0xb8c21887510719 0x10b2171c3050f9e 0xb9c17683670d2a 0x1c24554893714f6) (w 0x1a8424e848d071e 0xc1408082e31142 0x112c3e8801b0f9a 0x10fc0fc87cf016e))))) (q (q (q (q (w 0x172a080c7db0a02 0x1b72171c4ff0536 0x12741ec86ad0c42 0x2db41c783b1085a) (w 0x40437f8aa91176 0x1f4400d87cd0faa 0x1f3c280843f016e 0xd9c1c2410183f2)) (q (w 0x1064179840506da 0x2d1c2cc86950b0a 0x112c3ea85b50fbe 0x1f3408087d7095a) (w 0x2dc280843f0036 0x1f643b9410183f2 0x26ac070897d004a 0x7e6088830514ae))) (q (q (w 0x10b417f83d30815 0x22ec0fc84ad168e 0x25c422288cf0676 0x1f541f080fd0882) (w 0x10fc05b844b0fa2 0x6c3e681010a02 0x2de51385588037 0x6a080c3a7091a)) (q (w 0x1f7200dc7d1153e 0x10544f641f996c2 0x24b415443d38036 0x6c1e981f88863) (w 0x7e649c89a68037 0xb9c18e8b5315a5 0x10fe2a08b6c87a7 0x1b12280ca030bb1)))) (q (q (q (w 0x104c49c468f8d16 0xbcc1b885608d7b 0x1bd62e285608dbb 0x126237fc5410bb2) (w 0xfec2d7470996ea 0xe9c4a4848c8b5f 0xca40f185088ea3 0x1f3e08c84368f9b)) (q (w 0x7ea3e8c4ab11a1 0x119454441fb88a2 0xb142328a228fa7 0x1f5e15982d68fab) (w 0x1f66228891f1385 0x17523edc4ab0a3d 0xfcc46a48a5857a 0x270a48fca13060e))) (q (q (w 0x13cc2e149499502 0x25f61488b4c89e7 0x17ba4d3c63d0449 0xb524f6c11b023e) (w 0x174a53dc28b0582 0x2a0616082d504c6 0x2a0e11682310bd5 0x2a1615a89091385)) (q (w 0x2a2608e81210bd9 0x2a4e23f847b05e5 0xb5254fc453063d 0x2792556c2af0512) (w 0xefc4b649e58906 0x8b4118819e92db 0x5e411a87d8957f 0x2b3e0708a56958b)))))) (q (q (q (q (q (w 0x1772568c4ab1635 0x134c2b04ad784d2 0x2b6605c864689a7 0x2b6e22380c70881) (w 0xd4a578c537141d 0x24ac21a435386c6 0xdf2585c49915f7 0x2ec0a44b1992c2)) (q (w 0xcac01040bb828a 0x177a596c0ab03d2 0x2c02599c2170432 0x1592580c5930956) (w 0x86c03b4b35842e 0x267203bc1410286 0x45c0a74b3d8232 0x2d2e18082f29683))) (q (q (w 0x10608681e50081 0xe2a086c16f0e99 0x11120b7c307011e 0x16422141e59296) (w 0xd241c2838d1406 0x27564ea8514969f 0x24061c28a051201 0x23864f981f511c1)) (q (w 0xb5a5aac3630791 0x30c0ca4b619212 0x111c1fa84f096c7 0xf9446d44f18892) (w 0xd4e1a9838a91b7 0x102a487c90f0715 0x2da61f18b67940e 0x162a5b7c3e10b15)))) (q (q (q (w 0x2dce1f0858504d6 0x28525bac2071361 0x5dc39c4a159412 0xacc0b682d696f7) (w 0x2d5e1f28b5696fb 0x1c525bfc3f31425 0x8dc11a88570772 0x2e365188a149707)) (q (w 0x225628f88950a31 0x1382360c6c10a25 0xc142714b8f8652 0xe2418d84f09723) (w 0xc0c1794b95871a 0x6e40db89b09733 0xcce19989f29363 0x17742ed83710911))) (q (q (w 0x2e764c4886e9737 0xf2a31ac6350bd5 0xe341c482ff06d6 0x2e7e32282228797) (w 0x12f425f843310c1 0x27d44878a569743 0x101446a490f860a 0x18f41114ba387e6)) (q (w 0x2e9619685148c7b 0x281e2058029140d 0x2e9e20583031429 0x1f1e17383230f8d) (w 0x13725d4c2351385 0xc045c74bab89ee 0x10964c58424975b 0x147a5d7c5030ac1))))) (q (q (q (q (w 0x27425d8c51b06ce 0x22c38249d1846e 0x1f43884bb38102 0x15625dacbb30ef6) (w 0xe641504bb7873a 0xe6458c849c8543 0x1ddc0b2870c9633 0xd044fb4bb99006)) (q (w 0x2eee1f0858493ef 0x1f9c3bd81150eb5 0x1e2408a8766977b 0x119424c4bbf8fea) (w 0x2f0e29c851a9783 0xdf2532ca6505e5 0x22c3bb4bc58732 0x2c3674bc78ffe))) (q (q (w 0x1e5a5e4c86b001e 0x443f7800f0016 0x2c00786b29797 0x2f363c180110f06) (w 0x2c00780110f35 0xdb44d64bcf900e 0x138a4d6c5630ace 0x12ac26e4bd18956)) (q (w 0x16ac4dd85ac97a7 0xe6c1d388348b57 0x1144229876c9377 0xc420c804097ab) (w 0x1fac22987548063 0x2f5e4af837c8083 0x6ca5ecc5350ac5 0xdea35bc5f10d6e)))) (q (q (q (w 0xcbc1be437b865e 0x2f761f28b6697b7 0x21321edc3db05e5 0x2f565ea875d08ca) (w 0x15225efc5990bb5 0x163457a454986e2 0x264e5ea899295eb 0x15262ed85490bb9)) (q (w 0xf0e1de83c305e5 0xdac49c894b0911 0x111a5eac3ff165e 0x2f8e1a68be1825a) (w 0x1aca5f2c2ed0791 0x126a5f3c08d011e 0x139c2aa4be98732 0x9041218bcc97d7))) (q (q (w 0xba41e08b5e97db 0x14d458789cc96bf 0x176c5ea85de961f 0x2fbe27b856297ab) (w 0x4ba59ac5431669 0x10fc2ec4bf180c2 0x1e0c21f4bf38f06 0x176e29a85da97eb)) (q (w 0x1ed63c187b5083d 0x2a7a5f9c5c517e5 0xbcc2a087771366 0x280c1fc877d0e9a) (w 0x1dfc5f9894b165e 0x1e0c28185c50f6a 0x2fd42b047b58eea 0x2fce3da87831406))))))) (q (q (q (q (q (w 0x2fd63c186ff16d9 0x1dfc0bc893d0939 0x2f5446b82ad0782 0x1ddc191838f0f06) (w 0x8ac5f6855d0e0a 0x10fc2b1493d97ea 0x2fcc3da8783127a 0x24f62d385d88f6b)) (q (w 0x1e0c5f987b5087e 0x2fce197877c8f6b 0xbca5fac32f0871 0x8ac4584bf7878a) (w 0x2fe616485dc9163 0x17625fdc36716d9 0xca42844bfd88e6 0x93a5ffc5c903ce))) (q (q (w 0x18cc32481bb033a 0xaa400c80b50bda 0x193c1118225054a 0x7d4169865d117a) (w 0x89402382a89803 0x1974601c8bd0c9e 0x30060fa82d31802 0x1442601c1f51805)) (q (w 0x11443be451183ea 0x8545358bcc980b 0x12ac2c9851f1602 0x8740a3874c980f) (w 0x14842a68ae1043e 0xc2c3594c098f1e 0x303603182551817 0x303e18583e50d65)))) (q (q (q (w 0x12ac0318c0d0b16 0x3140618ba6981b 0x29441a683dd1816 0x30345d8830305e6) (w 0x1dd25d3c4ab0f06 0x146c5e68bc31812 0x1e0c5d882f31456 0x29ac2a64c098956)) (q (w 0x168c2018c09034e 0x1841ec8b470b0a 0xbcc5d3877d069e 0x303428d8bb10606) (w 0xc142558783065a 0x16142d18c068807 0x12ac17683d9168e 0x14ec2028ac0974f))) (q (q (w 0x164c3c18ba705e6 0x292201c4ab0806 0x8a41118bb50456 0xe742b38788974f) (w 0x2943828bb306fe 0x100e18184029767 0x137401782550d65 0x12ac2c584030b8a)) (q (w 0x303c2c24c07981e 0x256a603c4ab180e 0x2a9c5e6853d120e 0x12ac2cc858704a6) (w 0x147c3c18bfa920f 0x100c60381ff0a36 0x94c5538bcd0956 0x2e9a604c4ab0806))))) (q (q (q (q (w 0x7640ed8bb31246 0x1545e689970ee6 0x6d43bd81ed042a 0x1e0c5d88b9883b7) (w 0x265e2558c0914a2 0x272418282f503b5 0x13fc26e80630b26 0x301c4cb81ff179a)) (q (w 0x30242c3859d120e 0x76421284ab0806 0x164c5e684ff09ba 0x16744cb806303fe) (w 0x301c604858714a2 0x76e25587830806 0x100e29b84f905e5 0x100c28482e71601))) (q (q (w 0x161c528859d0b42 0x7fc2c98bcd04a6 0x138c0ee878300c6 0x241e0ed88b90956) (w 0x1aca4cbc1ad0401 0x138c12a8b998386 0x2ece1f2858a974f 0x76c2558907174e)) (q (w 0x12ac27189071732 0x19d45e6490783b6 0x22e427181dd0a7a 0x12ac483851b03b6) (w 0x2ed411c89a29733 0x27241a580a50e0a 0x6d445c84e5174e 0x148428f81db09c6)))) (q (q (q (w 0x1dcc25589070a36 0xc9419585b10b0e 0x138c0ee850905d2 0x6b43c481db1172) (w 0x2ec42a6821f0432 0x12ac483851b1732 0x1dcc27e8a648ee7 0x2ec40ed88b90f06)) (q (w 0x29f23b9c4ab120e 0x2f0c2018bcd0b46 0x138c0ee87830ee6 0x241c28d81db1172) (w 0x18409a41db8956 0x1dce1a3838889c7 0x241e59782cb0bc1 0x95a4d1c3250a11))) (q (w 0x9ac2c080c98192 0x29f6197888494cb 0x2e661e68a770f9d 0x1e2a5d3c2e71479) (w 0x16cc3c28bc383b6 0xc078b6a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,46),(16,515043509127709532471063355532),(21,14094229639),(22,936862532081139847),(24,616553988218233288327626342535),(26,72846451646456524242059469),(29,70124486732194071539032209),(32,1008892084679827514),(59,544755278406032920444406988938),(91,1589832797848731696),(93,8117414157133615882380),(100,133055068405939),(104,1026942225236975816),(107,73751411801025943633633427),(126,1139547611231715547),(128,4169432588349140631569),(133,202866405539872),(134,702614870398582801),(152,14631010459),(153,1026944424327389391),(165,1558361475654434842),(183,114363102011527),(186,129207314849999),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194621209362531),(221,1324114368224616454),(226,126455112851590),(233,125359158288584),(237,133606435250206),(242,9335079442422691332250),(245,127008761258150),(251,145657469730894100294040714567449183404038),(252,626472622208501129055070486728),(253,37782510941170765541015584),(254,10994736881380184383498),(256,11544125578),(295,1378164161628233746),(299,133052988022930),(307,2434178864865468816033824912195636),(312,1135043461982617785),(321,132506655015113),(335,1116994424494465176),(336,4169450606599229530144),(351,37783211921949166198521888),(369,136905574113449),(370,9150666051479402201286),(382,1468229558448218118),(396,15200585535083281694728),(399,3579082717203458818077),(400,109412682498185),(408,1094498968963268755),(409,309519165923789313519569469472),(410,7343049349592778218679346689310730),(411,2150183031385254387290908018622474),(412,12175328519691929477130),(425,70730204160228680669446282),(445,12322906976431257542726),(471,34156139261147557071765518),(480,1085492869623087313),(481,1026944424327389329),(485,72543814313632103021019278),(489,9335137988667957174473),(490,1522279351851835410),(493,1026936727209050259),(502,940939013525403965817992208413),(507,1103511116020621519),(513,72846525446946367144231124),(527,136904500322508),(530,8892398125847609508016),(536,1562782060006162458),(537,127558852821199),(543,1139547611097571556),(554,1715904447336759322),(563,1026944424931451080),(581,1135030266232520860),(582,1585329197751205905),(586,12684976266),(596,16242262243),(598,15705358563),(599,16242229475),(600,8929287106547042967691),(611,109416679050661412314103857),(617,8892393620048891740359),(619,133606435250377),(625,119860391796882),(630,1085496717980950733),(631,13577348635934797078569),(632,8412701700842472407194),(633,7627077364375599745628965194629160),(634,13282196222757367775272),(640,1139544861982884049),(643,5111781311226121239412233716981960),(644,1117024664621220008),(648,13355929156955920621615),(651,1139539913509396685),(659,5050916748228279694518374927654944),(663,14610325769466728251436),(664,2515288693821595292415957181939756),(665,13429788193594314162220),(676,9335151511563211866284),(677,76171219020335037466517712),(678,1135039063399170220),(680,15503868039),(694,1085497268139303115),(695,8892393620597372199057),(712,1139544862318100653),(713,1094504467595583690),(715,13724918087124272185396),(725,9150688575525389566132),(726,1117027414004367540),(727,138554908754100),(728,1135043461982617780),(732,213863065600102),(749,1139544862318485692),(753,14351864145614343323654),(754,1121523315976560841),(755,14499438098204019736582),(756,14647012050793696149510),(757,14315123789751604543522),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,3023169),(762,3514655),(763,3547451),(764,309519165923766794971811274812),(767,3481873),(768,3547409),(769,1135039612953878729),(773,3449113),(774,3547417),(778,3416349),(779,1292601819780579388),(783,74957828291418468139728920),(784,3547423),(785,14499591230488700059682),(786,14647165183078376472610),(787,14794739135668052885538),(788,130306826453197),(789,215512333041766),(790,16309330098),(791,3186983),(794,11031603344631304355874),(795,3219755),(796,626472924476876542457211945160),(797,2434178864865468816020628893401122),(798,1445681871819456550),(800,3481903),(802,3547439),(803,34458075442046894512341010),(805,3350835),(807,3383611),(808,2580783),(811,1711498158918041660),(813,80273610948675),(819,3547457),(820,3187043),(821,16617053865335653605904364094353457167),(822,222109402808422),(823,14647165200672710262850),(824,14942313105852063088706),(825,15052993570294320398402),(826,139104530219189),(828,224308426063974),(829,3219811),(830,626472924366164552817562976456),(832,3318091),(834,11584965138294637936671),(836,3481935),(837,3514703),(839,2974031),(842,1139547611231781084),(843,2842911),(845,1121528814205984976),(847,80273610948709),(850,133055538421906),(852,10551893412126692425745),(853,1418702609883824188),(855,3285347),(856,3285357),(857,80273610948638),(859,282281160255261575416230772770),(862,139103523578077),(863,115462009725063),(864,1364650067902414890),(865,2974043),(869,1035908187906162790),(871,1089951383434608754),(873,1418669620776534048),(874,1094495119531548811),(875,1080944184179867760),(878,72846340947973834312122568),(880,702641815480746012),(881,1116972981198831736),(882,1053922586415644778),(883,436892596644823057),(884,1139543212648112304),(885,3449209),(886,15503999111),(887,127008761307271),(888,1711498158918238300),(890,1121531013564825808),(891,1040447525755445386),(895,9335174030110165172429),(899,2842959),(900,4612172460519632371744),(918,684627416971264024),(936,4169450602747650113553),(937,9335169527061703000269),(952,8412526043962317013138),(953,1058466322915647630),(968,1026941125456912537),(969,24181431293125797785845777),(971,80273610948666),(973,80273610948672),(974,11806208973589243494429),(976,927821796849270862),(978,981864992377716826),(980,1008886590141939808),(981,1044962120431968425),(982,7822338331537795268742),(984,1085489020191482032),(986,139104932995102),(988,626472622171585122908373622984),(990,109411771653769707727052827),(992,1562766664964194318),(994,1135006073687965820),(995,128657491878089),(998,136355549880497),(999,12765561280206010277917),(1000,614091710584585833374241325254),(1001,4612122903329129103389),(1002,4612122903328592232477),(1003,11806208973588706623517),(1004,309514329630138468605683433504),(1005,1094503917571096746),(1008,127558852591751),(1097,13429788191944845393964),(1098,129207784521866),(1099,9664602161),(1100,12322934001327489499206),(1101,125358554357963),(1102,113813011112078),(1103,11142049619144025038865),(1104,3383583),(1105,2629919),(1106,14020088505352482938909),(1107,1292568831210160160),(1108,10551947470165694996502),(1109,86447346669357241903620118),(1110,94017909022854),(1111,1058459725644046478),(1112,1950155949793017888),(1113,1292568830941724704),(1114,623997044324487282064988283088),(1115,1008859099196284955),(1116,1094503917638443206),(1117,15302492313),(1118,3383599),(1119,1585320400517603359),(1120,1035947767907999771),(1121,1053962173532463305),(1122,29319845596812736635076634),(1123,8855473062466563088465),(1124,1080943081916342302),(1125,2028448957264014187371642338213922),(1126,1067478470241165512),(1127,1058466873409683663),(1128,74962256293719262832951494),(1129,133605428519114),(1130,1026937277166174350),(1131,16980476117),(1132,1026937277300465809),(1133,133605830647955),(1134,76473524293741835720483018),(1135,2515288693821595256373964144181282),(1136,309519165923712734181814820878),(1137,11806425149669892284448),(1138,2482463),(1139,8855139778499468304443),(1140,792347517355601883927392223264),(1141,1585329197751148561),(1142,10551947470165694996494),(1143,86441775180659589822799886),(1144,1080956830509564006),(1145,11142315338119512449038),(1146,1360145914559447054),(1147,1008885485730537503),(1148,226505905537056),(1149,1013423728900579470),(1150,1058470721632542810),(1151,11806479192865622130736),(1152,8892357580805170086086),(1153,72846267160992591470190726),(1154,1364608281359892494),(1155,76473561164708135369547933),(1156,1445688469694529562),(1157,1139543212648366288),(1158,1139543212648120490),(1159,1040456872140914830),(1160,8412728728488691105946),(1161,1139547611231568050),(1162,19647258394216945615552526),(1163,3121505),(1164,1292586425543950368),(1165,3514721),(1166,2892097),(1167,1026934524561440903),(1168,29319845686888028388589600),(1169,2744623),(1170,3121473),(1171,707150362641645626),(1172,3383643),(1173,2892123),(1174,2842939),(1175,3416379),(1176,2580767),(1177,3121499),(1178,1134987379708313724),(1179,127007553347786),(1180,1139536065151606984),(1181,1139531116141191322),(1182,1139547610761887925),(1183,1445681871819423758),(1184,16980418716),(1185,1414228693312036890),(1186,16980418780),(1187,9335065931623943520416),(1188,309517654212968340240143351840),(1189,1139536064883155144),(1190,3416445),(1191,14315123807345938333762),(1192,16980418748),(1193,1589797059895279630),(1194,8412701696994047139994),(1195,16644980800),(1196,1139547611231699122),(1197,1094504467595583658),(1198,19647258394225192422604814),(1199,3383631),(1200,2892111),(1201,3416411),(1202,9298280537558256320614),(1203,127007553347726),(1204,2744607),(1205,103915862712458),(1206,1139543210634641553),(1207,936862535235272838),(1208,990912328639307915),(1209,1134992872366907451),(1210,1035913683047817277),(1211,1089956879381569597),(1212,1094495670428213395),(1213,19647110820264355939139598),(1214,36573585126059736060657689),(1215,16309330130),(1216,14508844000472858901004302),(1217,132505111175335),(1218,74962293209726508034556072),(1219,126454307012635),(1220,16711983288),(1221,16174882992),(1222,8855446075509857976462),(1223,3481969),(1224,282270278151781429998077952006),(1225,1135030266030686301),(1226,129206173802669),(1227,12148105354),(1228,3383659),(1229,1040445877024571527),(1230,94905289007684416478355482),(1231,11806208971939372072977),(1232,19647110820272602746191886),(1233,1117024664621293736),(1234,34156139382775536758947882),(1235,1445681871819456526),(1236,127558852665479),(1237,127007485812883),(1238,9298244509318241452204),(1239,136905573728361),(1240,17115838850114959986196219847254360074),(1241,132506990542897),(1242,11142315338119445266446),(1243,1855518784631472160),(1244,19647258394225192691040270),(1245,1080977166776803345),(1246,1418669620776599584),(1247,136347495784491),(1248,1085492868750647503),(1249,11806479192865622065184),(1250,129207784136843),(1251,1058466322848465038),(1252,129207784038539),(1253,1139543212648317098),(1254,1139544862318485724),(1255,9335079442422691348680),(1256,34156139369243293977493518),(1257,3481963),(1258,32342381569829139229523994),(1259,139104060407989),(1260,32644945066126123295129626),(1261,3416427),(1262,139102986403949),(1263,1085497268072218825),(1264,2028463814962558657141726528421898),(1265,1058466323049865370),(1266,1139547609218121885),(1267,131951059542065),(1268,1080943079768596527),(1269,14020088508102268911676),(1270,123615100291544634567647238),(1271,8412728722990328021142),(1272,133605361270938),(1273,13577366650333239574576),(1274,127007486197902),(1275,1058469622188712090),(1276,114363102093451),(1277,8080610766820489085070),(1278,1058469622188753101),(1279,702630265642000443),(1280,125359158296776),(1281,15302631633),(1282,132505044336841),(1283,1035943376841785487),(1284,120410617782426),(1285,74962293209726508034818248),(1286,134705476894920),(1287,15302664396),(1288,103915929870492),(1289,115462613680263),(1290,1026941125658214554),(1291,104576031414278396255133725),(1292,125358554316999),(1293,58828167438379),(1294,1121528813870399695),(1295,13577312604388260962352),(1296,11806353092076122865689),(1297,3579082717203525926944),(1298,133605428519066),(1299,3023201),(1300,1139539913039519898),(1301,133605831188693),(1302,1094498968963555482),(1303,1058466322915647686),(1304,14094508182),(1305,157786428899360),(1306,3579082699059637731350),(1307,1058460275534053515),(1308,98416760938634),(1309,1135043461982617789),(1310,125359426732185),(1311,1099011915513651410),(1312,8634067138824709456076),(1313,11806479192865420607517),(1314,4169401060405050687502),(1315,13356005721448725102666),(1316,1121528813870252208),(1317,936862535503929483),(1318,157786428801056),(1319,3579028655864109285390),(1320,133605831123122),(1321,10551803340134145040406),(1322,68916557171886655438127242),(1323,127007687565462),(1324,12765709902292852490266),(1325,936862535235461264),(1326,190771777732640),(1327,3579082731498653351962),(1328,1139540462862180509),(1329,1139539913509298381),(1330,16443400371),(1331,3579028681705518579744),(1332,3579028655864109285398),(1333,132506655146153),(1334,1585320400450560032),(1335,1058470171206344843),(1336,126455716831366),(1337,1085496717980852429),(1338,228704928890912),(1339,3514715),(1340,9298244509318241714379),(1341,11806479223652350337056),(1342,9298212923638247186507),(1343,936862535235461255),(1344,114859759342597481028821024),(1345,117269494144196338226946082),(1346,37781330205425513064038426),(1347,1121528813870244045),(1348,122407096840658888262115334),(1349,113813011087441),(1350,114363102478471),(1351,1058460275534569670),(1352,24181431311140196295327758),(1353,1026944424931295389),(1354,23879015370781403396653070),(1355,14020088512500852293692),(1356,8265136760399987286172),(1357,29319845686895725909377038),(1358,1139539913106366621),(1359,3579078213603831447581),(1360,66499000698578620929720463),(1361,123616834470152191827386402),(1362,62871706699349633019265160),(1363,136904701657257),(1364,8634116677870720508108),(1365,136905506832565),(1366,11806208973589042167833),(1367,1139543212648333516),(1368,614091105974079553821164019912),(1369,136905506963637),(1370,125358487208136),(1371,12765561280205473407007),(1372,9150593983438795636934),(1373,1058466873409683661),(1374,129758143275051),(1375,122105197422654854925770786),(1376,76171477315282266889027794),(1377,240188175867049786649616834577),(1378,309514329630138468605683425297),(1379,34458075464564892649193490),(1380,8707921672962785788108),(1381,626471413208890032881827225804),(1382,1139544312227045589),(1383,127007687565335),(1384,133606435250389),(1385,8634058125577939419334),(1386,9298244509318241714380),(1387,1139544860908757171),(1388,34458075581659033186435112),(1389,120960977551507),(1390,1139547061408858332),(1391,1012672734756945604285477224482),(1392,4612172457219889520669),(1393,309519165813032273038830600224),(1394,104576695564619044209549341),(1395,1914091971287842864),(1396,14020088509751939129436),(1397,282275719461735382393766887430),(1398,1292568831210225696),(1399,133597307232307),(1400,1085497818096632033),(1401,123708816728209),(1402,133602609111123),(1403,134156726722611),(1404,24181431311140196295327761),(1405,1589821252104241226),(1406,76473450461721297466007696),(1407,9298240006267967611082),(1408,76171292834334579537576138),(1409,10883876259756947619846),(1410,13577366650333239771216),(1411,120960977551387),(1412,120960976511003),(1413,3579082731498653696032),(1414,10588994098295986184221),(1415,1139543212648267957),(1416,9335169527061367455956),(1417,544757697290793403921059741836),(1418,132506655146185),(1419,115458788417671),(1420,4169401053257889218574),(1421,16309305557),(1422,1062978719844114637),(1423,7383693401798483610300883088785451),(1424,9187564044325960188108),(1425,12765628834750780817487),(1426,100957333674368742474727496),(1427,136904701657289),(1428,235851754471504),(1429,98832305488410670100766730),(1430,70427603630808318149271692),(1431,1139536064882999453),(1432,9335115476166841434269),(1433,139102986313901),(1434,1139543210836074669),(1435,13318999609771288756258),(1436,623996742166823858302160109778),(1437,73450951463264434129682638),(1438,94905289007702009469853725),(1439,132506990485680),(1440,10551947455322220896270),(1441,127558852591785),(1442,209463475404832),(1443,139104530219221),(1444,4612208489316651335712),(1445,8523422699330979070151),(1446,3579082717203525992480),(1447,8412701701392563749003),(1448,29319845686869884500394006),(1449,139104396075209),(1450,8265082710607321956496),(1451,73448811289628777125167251),(1452,8892357587952868163744),(1453,127558852821063),(1454,1085492869623152800),(1455,76171219020334487710736585),(1456,19647258443765338347929626),(1457,98416425255046),(1458,5132048865549338324706838818947273),(1459,1035943376841785478),(1460,8486488675484553076870),(1461,1026942225773822109),(1462,16711975116),(1463,133605831172274),(1464,2150183021712667094620374800023562),(1465,133605831172277),(1466,16616688737389691836617105506075492358),(1467,136904500150425),(1468,1139544862318362829),(1469,8043465016613079097377),(1470,11806208973588706598929),(1471,117111881121927),(1472,136905574121529),(1473,67707557569739948162424879),(1474,1085496718383489169),(1475,1139539913106604205),(1476,11584825526705652490269),(1477,11806479192865622130720),(1478,1026941125657837718),(1479,127007083511974),(1480,127008761307302),(1481,101166211055667),(1482,8412701699742960402574),(1483,139104932921525),(1484,15828256725347812728861),(1485,76473561110659443088392348),(1486,15369437304),(1487,1950085030084952102),(1488,15369625702),(1489,125358487232654),(1490,1630414672719790122),(1491,125359426707609),(1492,96718677547955175890878481),(1493,1121528813870399654),(1494,127007486189734),(1495,1121528814205796553),(1496,129207784546474),(1497,133605830836371),(1498,113259361722383),(1499,13577312602188029493265),(1500,123154966511649),(1501,134156727894235),(1502,113260167282715),(1503,131951865233435),(1504,1585335794820972573),(1505,129208119345182),(1506,12322934001327489499150),(1507,113253993013263),(1508,8929034874177625145458),(1509,1026919682631073850),(1510,98967590600734),(1511,98967590600768),(1512,1094503917571063974),(1513,1094503917638443174),(1514,9335115476167445512380),(1515,1860030631871332366),(1516,1139543212648366256),(1517,12322906976431257542670),(1518,8966153560996902494342),(1519,1139547611231781052),(1520,990912328102027403),(1521,1058466873409249419),(1522,8265100726655300206736),(1523,932325396946477086),(1524,12987016787981905813536),(1525,13577348635934797389872),(1526,1085466478122246174),(1527,1121528814205984944),(1528,111610900471954),(1529,981843547941068830),(1530,12765628834750780792858),(1531,8892357580805304320145),(1532,1139544860908757149),(1533,136905104326859),(1534,1139544861982810317),(1535,16108036281),(1536,155186539809360769894013406616960666820642),(1537,124825538748690652589318155),(1538,981853444753825822),(1539,15771574302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b42e583fb0849 0x1c140bc877e884b 0x14ec2ef48f791ee 0x302623f84a4935b) (w 0x1472605c6a10931 0xdb428e4c0d83da 0x283a608c363181f 0xe6424e446988d2)) (q (w 0x2c660458b189827 0x28322d4c5a905e5 0x280c5ea85dd06da 0x5c44904a0d8646) (w 0xb342ef49218566 0x2ee260ac37500e6 0x443b848f791ee 0x12c625e84b08ee3))) (q (q (w 0x100a1e9c32307a5 0x25fc56044038982 0x99e25d82669583 0x1f5219bc2dd066d) (w 0x6bc48347d582e2 0x26c60c489b0920f 0x2d9203ac0751829 0x5dc4be4b6585ce)) (q (w 0x1d61b9807492fb 0x161a1b9c7ef1795 0x2c5a5dcca510b62 0x240974b17804a) (w 0x246c24c4bcb800e 0x20ec1cd8724982b 0x30661978ae0982f 0x158a60dc4c11591)))) (q (q (q (w 0x142260ec4bf0982 0x80260fc4dd03d6 0x308628d851900c6 0x13d203dc07b0131) (w 0x9cc2e54b37966e 0x1c541ce882a9847 0x146c5d8854c984b 0x3c00886e2984f)) (q (w 0x10ea614c86f0016 0xcbc28a4c2b865e 0x15841ba8ad4985b 0x30c6195803e985f) (w 0x1642361c6c30a29 0x283a2c8c5430b56 0x440cb4c3388fe 0x30d625e800b001e))) (q (q (w 0x196261bc0110321 0xcec50746598c4e 0x30ee07285ee9873 0x2806205831d1401) (w 0x174a61ec2390e09 0x1e1a57ac43715ea 0x30fe3c581db83b6 0x30d22d7c5af0b95)) (q (w 0x27c2620c2970536 0x1cb2621c05f00c6 0x2c39f800f0022 0x2c3724c458e7e) (w 0x311e4318011001e 0x1e4c4c784c9176d 0xe7447681230c3a 0x2c0c94c4980fe))))) (q (q (q (q (w 0x2c3d04c4b8022 0x31364178011001e 0x23b4627c1150eb9 0x1b044794c51829e) (w 0x4543b246c183ea 0x24bc15282a703ea 0x172a629cc510c32 0x7d44ec4c558b32)) (q (w 0x20ac197883c93b3 0x313e0918c4e98af 0x1b843d484530f49 0x4400587a898b3) (w 0x48c3a64c5b801e 0x23944764c5d8232 0x3c0094c5f844a 0x316e4288c5a8027))) (q (q (w 0x3c008800b0d95 0x445e44c6190c2 0x894491837c9793 0x319603e8c5e98c7) (w 0x1c843c581f502ca 0xee42b34c679102 0x31ae1f08b8c98d3 0x11144f8832903a5)) (q (w 0x8dc16b4c6d87c2 0x31c61ba854c98df 0x121a639c08b1055 0x31d60a1813f00e6) (w 0x31de11a807d12f5 0x1b7a63cc5e505e5 0x97c12785970c96 0x27a444b880c8b2f)))) (q (q (q (w 0x1b7e29185108c97 0x29c05181e1048d 0xa7e0d6829e912f 0x30024f4c4310871) (w 0x16cc2da82af0516 0x48c03e814e98f7 0x31fe0fa8c6498fb 0x19c2640c6671441)) (q (w 0xa445104c8388ba 0x2b7e1608ade9443 0x19ca642c04903f9 0x89a643c46108ba) (w 0x320a642c223190a 0x165435b4c8388c2 0x640dd458f8b1e 0x127235bc223044a))) (q (q (w 0xe644f04c898746 0x3224228846108ba 0x263c48d89eb13e6 0x197c3318665129a) (w 0x18bc35b49e185ae 0x23c4cd4c8b8bd6 0x32362df85d09337 0x126a1afc35f0a61)) (q (w 0xd1c56d453188a2 0xbf633b82fc991f 0x16fc5a646778bde 0x2c2428a4b4d9692) (w 0x324632789990552 0x324e04683490711 0x172a64ac11f0bc5 0x18942974c9789ee)))))) (q (q (q (q (q (w 0x326619e851c8a5f 0xd0428e4c9b8a6e 0x2bcc51e4c9d8a6e 0x328611f8bb6993f) (w 0x14362ea850d0871 0x2bd64a6896315e9 0x28f2298c3a70a61 0x11944624ca38752)) (q (w 0x2f62462c2bd022a 0x1a5c50b4ca589f6 0x2cfe59f894a994f 0x155a654ca0d0949) (w 0x10841e14cab874e 0x7c40fb43c3894a 0x7de2cc85dc83e3 0x26e2656c38f0d35))) (q (q (w 0xdc41794caf8116 0x32524c5c5651316 0x15041794c958236 0x32ce11582269963) (w 0x32d604380830bd9 0xbcc65bc59f0bb9 0x32ee29a85649973 0x8924c5c3f91315)) (q (w 0x48c57a4cbd91ca 0x17c5ca4cbf88a2 0x2afa660c51f1392 0x250c65f4cc39906) (w 0xcbc55b4cbf8246 0x84410c851c998b 0x300c4f08512998f 0x19744cc81f50a46)))) (q (q (q (w 0x278615a823705ae 0x15942b385451641 0x2c861df8bf68a8b 0x7d41524bf78a8a) (w 0xa9405a8ac69807 0x3844544cc98552 0x333603880a69997 0x31540fb8329165d)) (q (w 0x333e0da82848653 0x277a668c4ab0ce9 0x112c2ee4cd3878a 0x13e41e2856699ab) (w 0x33662e0855499af 0x3252598ccd31661 0x22c4764cd3803a 0x2bae0598aea99b7))) (q (q (w 0xf0a198c2550661 0x194415441818302 0x31f21e1c1f511e6 0x158a328c4511466) (w 0xbd42704425884a 0x337e27d8c6899bb 0x17a62f4860f0251 0x183e0a888e50451)) (q (w 0x26e2670caf50c31 0x19641634ce3846a 0x196602a8146858f 0x2452672c4510ba5) (w 0x85c5f74ce780fa 0x8d46734ce9843a 0x1c441cc871e99cf 0x45c51a49bb9376))))) (q (q (q (q (w 0x33ae0438a88946b 0xee428282430acd 0x33760da8cdc99db 0x312a677c08b02a1) (w 0x14ec64c4c4b801e 0x90412187709933 0x222429a888299e3 0x33d65448abe99e7)) (q (w 0x2f2251ac4531469 0x2044dc4bc990d6 0x2b9c30e4cf7846a 0x287e11b8a1e95cf) (w 0x33e650f8a2717d1 0x2fa267dc237178d 0x296205bc399016e 0x11443894a59865e))) (q (q (w 0xdac1e44cfd8e4a 0x3016602878e99ff 0x34063b382c51115 0x340e3b38117108d) (w 0x2fa4682c91d11c5 0x329e6538b409a0f 0x3426231845f0ce5 0x1d6a685c6211681)) (q (w 0x892686c8290232 0x8841544d0f8546 0x199432a82d70443 0x178c0ea85ea9a23) (w 0x33361208ccc83ab 0x512689c34b00c9 0xe3c0554d1580e2 0x2c00880129a2f)))) (q (q (q (w 0x1c00481348027 0x34561658d149a33 0x11c406dc0db0281 0x43e06c810e9a37) (w 0x1e8268ec23518fd 0x220a68fc12d0256 0x16cc41b4d21937e 0x181630280e69a47)) (q (w 0x2a52692c25b0c3d 0x337a693c2db05ba 0x96455f4cdf8486 0x98e13185d09a53) (w 0x34ae25681c3032d 0x34b641985231069 0x1e34697c5b50f09 0x34ce29b869a9a63))) (q (q (w 0x3c00580110dad 0x34de0b8875a9a6b 0x20fc3d188171195 0x219441088ca9a73) (w 0x11343394d3b8f6e 0x221422888449a7b 0xb3c10d81409a7f 0x35060ad87568437)) (q (w 0x1a6a342c1f50d09 0x27046994d438a82 0x285a211c42316ee 0x1b0c55b4d3388a6) (w 0x8446254d4583ea 0x1a726a4c1e31a8f 0x34cc0ad8d0b9a16 0x56c0b287029a67))))))) (q (q (q (q (q (q (w 0x30f661e87889a97 0x1dac3c681151339 0xdda6a6c7f91122 0x21fa04ec09f013a) (w 0x2b9204fc7f503ea 0x4343824d0b9a16 0x22c3ba410d9a96 0x16dc43a4d4b8fce)) (q (w 0x294e0ad8a529a9f 0xeba6a8c4c11841 0x1d7a1d7c1ed0a42 0x5943284d5382ae) (w 0x1d140bb880c8ca3 0x59c0b087329aab 0x59c0bb87289aaf 0x3c00587a49ab3))) (q (q (w 0x219c69a4d5b8022 0x356e4208d5a9a6b 0x1daa009c7190025 0x119441d471988ca) (w 0x11943b34d5d8eb6 0x1c644484d5f9116 0x20a404087128e33 0x358411c82269ac3)) (q (w 0x17526b0c8470e26 0x3726b1c83b1a5a 0x4fe09f81450802 0x3082200c3471129) (w 0xfdc13848958a6a 0x359e1fb85b09acb 0x21326b4c4d90815 0x15926b5c7fb0246)))) (q (q (q (w 0x2aa449b8d6d86ce 0x1fc42da87f89adf 0x35ce176842c9ae3 0x35d607980f5032d) (w 0x21e26bbc38f126d 0x220a6bcc5b30b6a 0x16dc4464d4d9a9a 0xc8619080a49af7)) (q (w 0x1c846bec5b30e45 0x20dc1cd87209aff 0x2244462876a9b03 0x2e841724d838ff2) (w 0x7d44424d85860a 0x2f8c4254d878ff6 0x224422584510e32 0x36162628d849b13))) (q (q (w 0x35ee6bc8d7b10f5 0x22226c5c4bf09b5 0x348c41c4d8d8b66 0x363e2db88769a47) (w 0x364641885b7106d 0x2f5e350839b17ad 0x1fe46908b890ed5 0x3c0058c369713)) (q (w 0x352c0918828986f 0x364e0a8814d0116 0x3656205831d0859 0x1fa26cbc30511a9) (w 0xbd455c40418082 0x1564264837e9b33 0x1d5408b87e89b37 0x367609586e2822f))))) (q (q (q (q (w 0x89c6cfc4d106fd 0x1b6c368864512be 0x1b561a686d49b43 0x360a017c02f0389) (w 0x4026d1c76b02b6 0x78c26e41018472 0x64c28f4da5837e 0x241648282249b4f)) (q (w 0x32ae3918cab1111 0x1d9a6d4c5b510c1 0x211a6d5c703074e 0x16d44254dad93d6) (w 0x16d44414daf9086 0x29c193803e9b63 0x7a461843278142 0x31c610f8c709863))) (q (q (w 0x2d7a636c4bf18d9 0xbbc01a4b5f85d6 0x261660e8984806b 0x2cda23cc4791595) (w 0x6b42c84acb896e 0x63e0c7858e8b23 0xd7a297c4b90a5d 0x58c673435f8972)) (q (w 0x2cde0b18c768b1f 0x23120ccc19918f5 0x6bc2a248c582b6 0x2fde0d78bf68a8b) (w 0x2e9a212cc1d0849 0x167c23c4ba785d6 0x63e25d818e88f3 0x2fda4c5cc1d1315)))) (q (q (q (w 0x56c51a4bf78482 0x1f4e0b887d2946b 0x2f9263bc39b06f9 0x1a9458b4be585d2) (w 0x85610a8c4a98f7 0x1114220825517e1 0x4643b64c4b8b16 0x1e3c0aa876c99cf)) (q (w 0x1e240aa87669b67 0x10862108b589b6b 0x1292470c39d11c1 0x1c643844db788d6) (w 0x1dfa384c85b1122 0x43608687151aa6 0x232a6a9cdb50e89 0x216a465c4eb09d2))) (q (q (w 0x2bdc3e74d839b06 0x1f3e3278929054e 0x36d63c984d1044d 0xa9a470c23911c1) (w 0x36ee15e8db9822a 0x283a6dec08b0785 0x332a1dec4a5077a 0x1f45a04ccb8c42)) (q (w 0x36fe3f487550e16 0x312c6e0ca2b1581 0x40dd4c4b87c2 0x63431186470c62) (w 0x12d425c85108003 0x82c12e81c90002 0x23cc34282a90452 0x276c320800183ea)))))) (q (q (q (q (q (w 0x48c30c861d125e 0x72647a8786831b 0x216a25ac2490d09 0x1df225cc8530b6a) (w 0x1dd247acc5d189e 0x63466d4dbf9b7e 0x64c6134dc38116 0x16241fd8d94984f)) (q (w 0x37161f2825501e6 0x1dda6e3c5b50d95 0x2926e4cd571ab2 0x8a209ec0a9027a) (w 0x1cc267dc22319f6 0x7126e5c7e302ee 0x35946b382850352 0xf8409684449acb))) (q (q (w 0x1f5422588430ec6 0xad411b897d03f6 0x21f440488770e82 0x16226b3cd710b6a) (w 0x2804248827f07fe 0x37246b38dc687ff 0x35ec249801b1b8a 0x11445a28ce49acf)) (q (w 0x37362da88089b8f 0x112c1f088cf16cd 0x7ec43a8b4d1086 0x217c43e89e1056a) (w 0x35c42da80f1103a 0x34ba6e7cdcd046e 0x37346e78d2f82ce 0x359e6b38d7b0036)))) (q (q (q (w 0x21da6e7c12d12a9 0x359e6b38dd18b6a 0xdea6e9c5b510f9 0x3cc3cd4dd58732) (w 0x23e445081509baf 0x26da47cc3990116 0x24ec17949b7855a 0x18f416b493b85fe)) (q (w 0x22a445188e28c7b 0x34c43a088430522 0x238a6eccd710b6a 0xe8c69e4ddb8cce) (w 0x38c24e84990bde 0x199448d88bf073e 0x210c14880e511c6 0x207442f87410f0a))) (q (q (w 0x6c6ec85b50f5e 0x42c2ac4d3d8086 0x28de0468a368217 0x225c01e8b2f1a29) (w 0x5ec0348d158146 0x21841c788c7011a 0x1ab42e08dda9bb3 0x376e11b849d0216)) (q (w 0x376c1cc8dd91061 0x6c11b8a9f0ec6 0x34f42da87f11086 0x288a6eccd671b9a) (w 0x3776225847712ea 0xcb41a48b191061 0x1e1411b8ddd088e 0x359c6ec8dcd0b6a))))) (q (q (q (q (w 0x36c1794dd98036 0x34541d983ad165e 0x373206dc069011a 0x37666ec8d159a5e) (w 0x3cc6e2825516ad 0x1d8a5abc4931af2 0x8dc4218b57153e 0xf9c6bd4b578fe2)) (q (w 0x2d5c11b8ddd088a 0x37646b385b50d96 0x3734697801b1b9a 0x34be6a0877696af) (w 0x2cbc17982190139 0xbfc05380a3112e 0x231c418817b070e 0x376c208838f0732))) (q (q (w 0x210c54f87631a7a 0x1640298061046e 0x37342da87f110c2 0x2766b3801b16ae) (w 0x377422083e11af1 0x16d40308237013a 0x359c00d8b571b9a 0x14ec19e8376813b)) (q (w 0x12b41798b2f00ea 0x231c518859f0b42 0x2d9c2c4858b071e 0x2a7c6bc8ddb0ec6) (w 0x16d43f88861046e 0x1e446e248978036 0x377456d8d7916ce 0x30406388971086)))) (q (q (q (w 0x16d443086cb018a 0x2d5c6e682370926 0x27604e801b1ace 0x373404e81671a61) (w 0x10dc1f78336813b 0x5ec06d43378872 0x27604e8dd081b7 0x39c1f580f71b29)) (q (w 0x14349860707aa 0x23b400b80b30bde 0x1ab41e686211152 0x48c249849914be) (w 0x1d044ba897c8f23 0x1114078844b08ee 0x225e43083e118d6 0x25f616c85c10ab1))) (q (q (w 0x1d325abc3d90b11 0x34be697817102ce 0x34f63ff81670ef5 0x1e126a0c4770889) (w 0x1ffa6b3c80902ce 0x376640588011856 0x37763cd81670d65 0xe3c1d38a370e45)) (q (w 0x36245f4849b1072 0x278433288831236 0x21b441288911386 0x34841544d89846e) (w 0x20e43278a371bbf 0xe9c1cc865d0e46 0x46449082d7071e 0x1f7c11b82b308a6)))))))) (q (q (q (q (q (q (q (w 0x2e7c34e4de18ff2 0xcb46a28439099e 0x2cbc17f83b3070e 0x36c06e81470896) (w 0x317c391807900d2 0x34845a3867518fe 0x21ec43784ad1106 0x204444487df046e)) (q (w 0x1fe40918d7b001a 0x14742908caa81b7 0x319430e81ed131e 0x366a1d9c72318fa) (w 0x22c30e898f0d12 0x32e25cfc39919b6 0x23444e88af165e 0x21bc06d834b0766))) (q (q (w 0x20e46f0876b1af6 0x8dc3fc8d89173e 0x222443d87df1022 0x34840348d1281b7) (w 0xaa403c872303da 0x228432788ed18fa 0x36c15682d70cba 0x1e340918b9f1072)) (q (w 0x8dc4258de10ed6 0x204444487df0ff2 0x318a06dc09d10f6 0x34843c683990116) (w 0xcb41a4834d1072 0x8dc6bd80db13e2 0x27440888890fbe 0x1dac0698dc481b7)))) (q (q (q (w 0x31ac065884b153e 0x35ec079825507ca 0x8dc3fc80db0dc6 0x222443784930fbe) (w 0xb5206dc09d1022 0x1884455426384c6 0x1e4424c80e10d5a 0x212c3fc88250f7e)) (q (w 0x232a1d9c0430f1a 0xb5c2ac82b1055e 0x1a9c33388cb931e 0x18725cfc49d0d5a) (w 0x232e450865d1196 0xeca655c23d1a49 0x27443d88110b6e 0x1c1e383837a9973))) (q (q (w 0x1efc4fc838f173d 0x2e7e3fc886d104a 0x20e41cc88cb19b5 0x20943df8237173e) (w 0x1e3442587f910da 0x32e4226844f0fbe 0x204406d887b1096 0x1b4a465c09d1112)) (q (w 0xacc3ef8b89046e 0x1e3444487f90ed6 0x38451846d39022 0xf8445089cf14a6) (w 0x362416b8d7b0cba 0xacc444886f046e 0x4b43c687df0ed6 0x204403087f91196))))) (q (q (q (q (w 0x35ea465c0db013a 0x22ea529c4ad0b16 0x8046bd8dc51932 0x22445978a53153a) (w 0x124c3ef823703f6 0xc745b380c510de 0x30406381310816 0x1b8c3fc884b1112)) (q (w 0x36c04e88111196 0x1f4c2968caa94a7 0x22446d187091446 0x36544e7844b01ee) (w 0x5d41a3831d119e 0xacc369840b16ce 0x294c095878d0ed6 0x1b8c06080c70ff2))) (q (q (w 0x222443784931196 0x36e06d809d1022 0x36c07bc1670f19 0x292a06dc09d1022) (w 0x1ee417946d380c6 0x1ee615a8b4c8e13 0x230c38447d388a2 0x34c46e188311382)) (q (w 0x21f45a3887510c2 0x35c42da88090fa6 0x15ac06d801b1187 0x1ab2465c4ad1af6) (w 0x1e4624c87911996 0x2d4c55c89030e11 0x167c54e88950afa 0x112c22989cd0ec6)))) (q (q (q (w 0x34c43c888610926 0x207440487d310fa 0x10c6b885b50f5e 0x36c4658d7b0ad6) (w 0x294e12a8bb29497 0x6940ca89cb1771 0x2ac20d2c1970326 0x25fc45d841b0a6e)) (q (w 0xf940798dc516ce 0x124c4658d7b034a 0x282a465ca4b01b6 0xe1417382ef06ce) (w 0xcb45454a4b95a6 0x2ac62da88429517 0x79c14248cb9196 0x14d45ec898503ba))) (q (q (w 0x26161428a7103cf 0x29c64e582131129 0x330a59fc5d7167d 0xe6c3854b8994f6) (w 0x2ece4c181c4973f 0x35ea135c26b15ad 0x21f2512c8cb144a 0x35c42da88090f72)) (q (w 0x2896512844b15af 0x2022655c22b1385 0x35ec51285b5112e 0x22c435648979196) (w 0x28965d982849163 0x12b42b588c301b5 0x230e6bd8ab10036 0x1ab4310814d1a61)))))) (q (q (q (q (q (w 0x11cc50080e10932 0x4b42208c4b0896 0x2dbc4bf819500c2 0x230c46d811107c2) (w 0x230e44b8d7b095a 0x1102625ccdb0f1d 0x14d429b83e107fe 0x4b44e2851d097a)) (q (w 0x124c0d2806100be 0x35ec46180db112e 0x10f466341a59196 0x79c0ef8c351666) (w 0x2d9a0f3c5a1130a 0x236c2c481e71aca 0x69406280c1018e 0x35ec461889701b6))) (q (q (w 0x2fd43bd41a59196 0xee451b41e78f0e 0x69668a81a487ff 0x11dc1a684ad1581) (w 0x121a21ec4450892 0x59c40348979456 0xee464948c38f06 0x22441a5890c9197)) (q (w 0x24140fd888303da 0x59c03e823518fe 0x2242486c78d0246 0xbfc22882f3168e) (w 0xe2c1d984ad067e 0xee404683ff0712 0x59c437890d0e46 0x1fe4425856b0f1a)))) (q (q (q (w 0x8d41cd8db48767 0x2b621ffc08b02ce 0x10ec105823104ba 0xcbc47982a90d0a) (w 0x48c43688831a42 0x82e3ef808b0ff2 0x97649782b5197d 0x1474486c32d1529)) (q (w 0x89411381ed09a2 0x25b455749858116 0x224467989850456 0x1c8c105850b04ba) (w 0x24bc4b1864107fe 0x20e466d86190c3a 0x212c3fc81230766 0x21ec43780db0a9e))) (q (q (w 0x1b8c408878d02ce 0x35ec2b581a50fbe 0x134408a8a948417 0x22c21e860f0ed6) (w 0x12b46908839145a 0xcb41a6834901c2 0x21bc1f089f118d6 0x82c3fc887b0fbe)) (q (w 0x20443c681671af6 0x16c2105c1a50dc6 0x16244e0870901aa 0x32c51883fd1b8a) (w 0x36c24983e501e6 0x82c6bd825510de 0x3cc5b340d5834a 0x82c6bd80d507ca))))) (q (q (q (q (w 0x82e0798c6a81ab 0x28ba1d9c2491805 0x8021ffc34709e2 0x10f62b2851d198e) (w 0x245bf83e91425 0x1f7e0048c7a8b63 0x261625e81af1aa1 0x160c2708bff0509)) (q (w 0x167c5ab4a2d9722 0x2d5e02e838a95b3 0xea409983d913dd 0x104c1ed89ee98f7) (w 0x27be1a1844087b7 0x141e28384bf14f1 0x324e25f84c10ac1 0x111a5b4c0f316d1))) (q (q (w 0x24fa65cc34913f2 0xb9249fc8e3046e 0x27bc52042e59b16 0x1d6c6dd87e693df) (w 0xcf45074cc38ef6 0x24dc5788a0a9997 0x4ca578c4131996 0x11e61da83a908f2)) (q (w 0x1054209886f05e5 0x24dc1b28aa899e7 0x2b040688afe9a27 0x2044704d259456) (w 0x283c1f089fc91c3 0x3546206894503f2 0x359617683dd1481 0x68e0cb81a3184d)))) (q (q (q (w 0xb4a613c86705e5 0x14d45644d898be6 0x1cc40b487549b17 0x1c1e3838bf49b37) (w 0x221441d8bf51099 0x339e673884c9b47 0x21124dec9bd0551 0x7443134dad9b5a)) (q (w 0x2a0410284bb0d22 0x174c1f783d51386 0x336c419462785aa 0x19740fa88a1108a) (w 0x30626dac2d7150a 0x202c3ff88130a46 0x306640687571002 0x1c0e0b181590e05))) (q (q (w 0x20c26ddc123086d 0x36ea418c8390b6a 0x317a6e2c8a90d2e 0x34f44154de183ea) (w 0x21540b3880a9a7b 0x37960b388009bc7 0x191a383c1230e0d 0x8ec6f3c25b0162)) (q (w 0xb5445482a703a2 0x199c31085f71386 0x48c15a8d630dfa 0x20b441a88290ffe) (w 0x24cc4f54de98ef6 0x315c3bf82b5156e 0x200c42b883d10aa 0x37966f2877c9267))))))) (q (q (q (q (q (q (w 0x14326f5cde30f0d 0x197432f8929129a 0xa4468689bd1716 0xad441c87371526) (w 0x1ffc20a84170826 0x20cc41d882f1052 0x6a286c44b1056 0x8ac4e18757167a)) (q (w 0x1db43eb8812937b 0x1a7433385f7137a 0x1f5e1158c5d17ea 0x26f615a8db50035) (w 0x1df44268801189e 0x26f44054b3d8456 0x31743eb8787110a 0x262c549822b167a))) (q (q (w 0x112c24f84131926 0x1cdc0b4875a8faf 0x1ffc20b84131526 0x27a24dec82b105e) (w 0x1d7259ec32f18ba 0x2cf46dac77d02b2 0x5543bb4ded92e6 0x37b20aac7570e66)) (q (w 0x5643b24ded83ea 0x6c0aa8ded0f0e 0x105c2098c931526 0x6a6f6c44b093e) (w 0x37c64f48def83ea 0x315c3bf82b50246 0x217441e88551006 0x37b64de844b1bda)))) (q (q (q (w 0x27a26f9c15f0e4d 0x37d61978119057a 0xad44b18bf51001 0x37de47983c30c7e) (w 0xcca5bdcb7b1001 0xcce0fd880d0732 0x21941f785290c75 0x33942ea81d10f6e)) (q (w 0xad45408b8b13d6 0x27ac29187bc8a53 0x10d41998529101a 0x1ab43338bf5065e) (w 0x253435089991252 0x36b2199c4990d46 0x1bea294c801056a 0x14a41cc863b9652))) (q (q (w 0x34f40fd47bd908e 0x124c41d88290ffe 0x202c66287769b5b 0x199c49489c31002) (w 0x37e624c86ad0d42 0x37a641d8d3d1bd1 0xccc55b87d30eed 0x12643508929065e)) (q (w 0xaa405986268667 0x48c4548dbb056a 0xccc3c387b31016 0x18842fb8929129a) (w 0x1ab435086a30cce 0x18ec4f543338932 0xad40b387890732 0x2adc49584968c4f))))) (q (q (q (q (w 0x189c40687770732 0x1ef41998deb065e 0x33143c443338926 0x28ac2474627908e) (w 0x18ee59d84ab06e2 0x1f3a3d9c1f51be9 0x2e2c15f865d0b1a 0x7d459e42bf857a)) (q (w 0x336c1248ce08fa7 0x1d94045815918a6 0xad462e87d30f0e 0x12f460d47d38036) (w 0x250e4a18af49257 0x2bd617382e9090d 0x300c28a8aef0869 0x24a4327832f03ea))) (q (q (w 0x7ec42a4aef9332 0xad44e1865d15de 0x2045eb849a967b 0x1a5c5fa40818736) (w 0x306e66d801a97af 0x48c5fa869d0c42 0x48c1978df098a7 0x20f2662c44b1bc6)) (q (w 0xdc444b4ce19bca 0x250a44bcb3b0956 0x250e32e865f0c9e 0x6c32e88a119b5) (w 0x90c1208d5a9bc7 0x1ec61b587b09bf7 0x10c609184311b75 0x282a6e0c4a71b81)))) (q (q (q (w 0x358a6fec36b06e2 0x6a6ffc7ff056a 0x37344084e018116 0x37a62b58de89b9b) (w 0x6c10c80a51ac1 0xc94322834f00ba 0x153445c86fd0656 0x31c418181b50baa)) (q (w 0x2bfc0f5852106e2 0x16d44218b3b1a4a 0x210422582b511fa 0x24bc65f41eb9096) (w 0x161a195c619064b 0x1a7425385f7096a 0x48c1978bf51a8a 0x12d611b801a869f))) (q (q (w 0x3034664454d9386 0x21f42da889091fb 0x14364de850c981b 0x124c2868ded0fad) (w 0x1f5c3e98c188faf 0x124c31d850d0896 0x25343eb85288a1b 0xa440b48a430cbe)) (q (w 0x212c39c88010eba 0x1054225863b0a1a 0x101426d450d882e 0x12f425f897f0a53) (w 0x282a286c50d1866 0xafa3e9c413082a 0x1d9c14881690232 0xafe40688890e8a)))))) (q (q (q (q (q (w 0x15343ebc1591be5 0xad462e89431a62 0x105c3e982bf1b9a 0xbbc1b88daf082a) (w 0x127c1fc844b091e 0x21ba15fc50d082a 0xafc619848f9b52 0x36b215fc4150a1a)) (q (w 0x20ac6f4898b0456 0xfe4243836b0896 0x339224fc2bf112e 0x300457785bf0de6) (w 0x1de43c6876f0f0e 0xad459e8cc51bda 0x262c11584c50ad6 0x225c1fc848706d6))) (q (q (w 0x48c6fb450d8896 0x14345e3880b0eee 0x127c44b844b0036 0x121c1b5898b0456) (w 0x24ca286c3f9057e 0x127c28683338666 0xafc44b856b0896 0x9740b38a74893f)) (q (w 0x1436408885b0f1a 0x262c1158de51445 0x1ef42a6c8010896 0x20a4400883d056a) (w 0x121c1b5844b093e 0x127e15f889707f2 0x1cdc6ff81771689 0x22d4199882b0ffe)))) (q (q (q (w 0x112c44b849f083a 0x121c1b582ef0ad6 0x214a24fc2bf07f2 0x17e46e847bd8b6a) (w 0x24ce2da88748fa7 0x1f4c2da82b51011 0xad42fc47d39266 0x1f4c44488111106)) (q (w 0xf344188daf1416 0x29d23e9c4ad1582 0x9763bd8d3d04ba 0x14343de8d1515ad) (w 0x282c0f5450d8896 0x112c3e9850d1002 0xdc41b582ef15ea 0x127c15f83f9090e))) (q (q (w 0x161c2fb83b283d7 0x24b460143b38036 0x161c1e68249086a 0x1bcc2e9858d0b0a) (w 0x215415a832f15de 0x9743ff450d9006 0x6a12ec82b1052 0x2c8c3c3450d8a1a)) (q (w 0x37e4115898a8fa7 0x112c12e850d1b92 0x1ab42c683b28a1b 0x379415a84991692) (w 0x1434400883d108a 0x112c256825d0666 0xfe4243836b0ad6 0x7ac20e849f057e))))) (q (q (q (q (w 0x74410688fc8667 0x17dc4a68b8b0baa 0x1ab435184bb0cce 0xad424c8a231692) (w 0x262c25a88568767 0x57c4a189c30456 0x1dfc39d82b50246 0xdac225883d1006)) (q (w 0x127e20e83f9090e 0x112c1b283710765 0x200460d87768767 0x126435686210766) (w 0xccc12e849f1b92 0x15ac22581eb083a 0x7ae1fc82bf090e 0x9764148399108d))) (q (q (w 0x21fa15fc1ed18c9 0xcbc52343338c4e 0x20f466d877e8767 0x368c31d8dd2893f) (w 0x5a416a865d1252 0x1db422589730522 0x22443a5881319ce 0x21cc20a84171866)) (q (w 0x297455b450d83d6 0xcbc3c7862782ce 0x2174409883b110a 0x225c6e948fd909a) (w 0x7ac225889111fa 0x312c00d48fd8a1a 0x12643568621109a 0x10743a5883b02ee)))) (q (q (q (w 0x217440988fd0896 0x1daa0f5c1eb0a1a 0x14364ba82b30b6a 0x31745fa8cdb0f0d) (w 0x24ce6d8887491fb 0x7d408c82b313d1 0x250e42a875f18ae 0x200c3af81590efd)) (q (w 0x370c00d49bd9a5e 0x1f4e6dd87d293d3 0x34c46e681670971 0x29d66e8888894bb) (w 0x12ac1b88b470911 0xb9c54c4ad79676 0x2c8e683801a9533 0x20f4415834f0efd))) (q (q (w 0x31741534b3d90aa 0x2f145958b24968b 0xcbc1bd8127024a 0x1dbc3c381e70b6a) (w 0xe643e982df0f1a 0x49e4a18802824b 0x1e424a1cd370ffd 0x10e43cf8c510096)) (q (w 0x188449488fd03ce 0x297c35686a105be 0x49c4de8c5d0932 0x1af400d856b0896) (w 0x37f2093c1eb1282 0x15320f3ca9915ae 0x200441e875d0566 0x1af424481e7024e))))))))) (q (q (q (q (q (q (q (q (w 0x7ac1fc89411406 0xa0c2be8b3c8a9b 0x16d4429801b162a 0x112c428885b165e) (w 0x23f60f5854d0902 0x1e44476804b0c4d 0x20543cf87ff0ef6 0x126435686210ad6)) (q (w 0x1e461e682828097 0x12c66d87d31a62 0x1ab435086211252 0x2cbc45d8dc90932) (w 0x12e00d84850896 0x20bc431834f0f05 0x23f400d804b0986 0x12e2a681eb0896))) (q (q (w 0x14421a7c92b155d 0x6c25385211332 0x126458a89df0d42 0x2cbc45d8b7b1b5e) (w 0x210441e88451406 0x1204242834f0096 0x12e0f5844b0a9a 0x2a7a1a7c9410d79)) (q (w 0x202c3b2887f046e 0x1f4e473880c8a9b 0xb4c2ac85c10ed5 0x263c00d82371242) (w 0x125c35686a70cce 0x29d4418850d0732 0x49c56b84b91b9a 0x7ac1a7804b0896)))) (q (q (q (w 0x211c25a831e824f 0x49c400883d0eba 0x12c0f5844b069e 0x1dfc0af8dc2824f) (w 0x15ac42a85b50036 0x12e642d873b1056 0x22ec25c84d70f79 0x214442d8803165e)) (q (w 0x7ac09384850902 0x1264682801a8973 0x20d439b81770522 0xcca473c7ff1072) (w 0x257c4948cdb024a 0x126435686a10c42 0x2912092c44b1ab2 0x202c406832f178e))) (q (q (w 0xc3c473801b024a 0x4961fc844b085a 0x25fc247840505c9 0x12c09288bb097a) (w 0x7ac09384850902 0x36ec69841258972 0x280435083cd1252 0x36c1cc80f5092e)) (q (w 0xbac26b8a751062 0xc3e1fc844b085a 0x22ec2608b3b091d 0x12c25c8125061e) (w 0x7ac09384850902 0xc3e1488b22824b 0x211c45d8b7b0e72 0x20a44258801107a))))) (q (q (q (q (w 0x120424281251082 0x7ac225804b024e 0x315c08c8df08097 0x49620a88550ebe) (w 0x9a416682171315 0x2e6c34d84ad12b2 0xdc41b581eb0b32 0x12c20a83f90912)) (q (w 0x2bbc68682a8824f 0x7d435686a10bee 0x250c1cc8d548667 0x153225cc499092e) (w 0x2bdc21b43338666 0x1ab42fb8c5d168a 0x6a2a6c6a11252 0x107409384b90666))) (q (q (w 0xfe45cd82ad024a 0x7ac02584150b32 0x1ec424441258896 0x1d740b58a230456) (w 0x2e6c156883d0896 0x10540f5859907f2 0x2004025841d0e72 0x49c25a8846824f)) (q (w 0x112c093c8011446 0x16641fc8b9b055a 0x1ce43ae816b03d6 0x1054092883d083a) (w 0x320434e41258096 0xcbc1568435100e 0x1cfc4a883cd050e 0x20bc4bf898910c6)))) (q (q (q (w 0x49459788511082 0x107420a81eb0896 0x1952092c04b0832 0x9a415485891732) (w 0x14744ca8c5b03da 0xab42cc890b0a0a 0x13a418c43338232 0x3ec339839705ee)) (q (w 0x215c16b82d51546 0x4dc06680cf0666 0x5a43e7865d0c26 0x1d7c42988030232) (w 0x20643d3882b0e76 0x10742cc8415109e 0x10c43da40cd855a 0x7b41348589079a))) (q (q (w 0x146428e8995186a 0xab42cc890b0a0a 0x33c2a684b8819f 0xab420e8599019a) (w 0x5ac1568126819b 0x20f420e87390eba 0xdac1b88365019a 0xfe45cd848906ae)) (q (w 0x7ac0928ad70b32 0x33602584150896 0x334242892b165d 0x7ac0258419024a) (w 0x24a450b87748097 0xa442258a430cba 0x1fe43f187311b36 0x1f9c3f987fb0eaa)))))) (q (q (q (q (q (w 0x336245804b082e 0x1f5c39481690e99 0x12c6b840cf82aa 0x1fa2066c0cd0c76) (w 0x36fa066c0cd0096 0x1fec3aa8775161a 0x249463740fb8fd2 0x122c20a80cc8233)) (q (w 0x128464982f2819b 0x49623d847f16be 0x1c2c3f5832f0101 0x2063f387f30036) (w 0x10b424382ef1169 0x2b0a093caf507f2 0x112c04041378736 0x2afc0728a8882ab))) (q (q (w 0x188416c8d93029e 0xb0424c86ad0cce 0x1cc43fc8b4d0522 0x1f8c3ba8d4b0fd6) (w 0x5a63ca87ed0fca 0x1fa20b5ca811505 0xdac093817b02aa 0x54c02583f9090e)) (q (w 0x22d2092c0cd024a 0x2d7c54941279926 0x112c3f7808102ab 0x53a0f5c0cd0096) (w 0x90c1b942f797ae 0xfec63a43198482 0xa5412980d904ee 0xbcc1fa8a0084ef)))) (q (q (q (w 0x44413b83190f62 0x2d3415680f105ee 0x1fe43ba8d4b02d2 0x6c0f581250896) (w 0x1f8c3fd87e70fe6 0x1fbc0aa87eb15ea 0x22d2092c04b019a 0x12c3f781251406)) (q (w 0x552092c04b0fd2 0x59c3ba41558fde 0x4940b4c7e30fd6 0x49602580cd02aa) (w 0x1ec20aac04b1ae2 0x59c0408ab30632 0x105424387eb0eea 0x28ac025844b0fc6))) (q (q (w 0x2060aa8125095a 0x1fa2092c187027d 0x63a040c04b0102 0x1bcc1d985cf09de) (w 0x1a64494898f13a6 0xcbc2fc84350586 0x2ca4362413f8a46 0x37041d941558732)) (q (w 0xf3461987eb02aa 0x1f8c3fa87f9027e 0x1fbc3f387f30ff6 0x33404084c50896) (w 0xe6443f413f8096 0x5561c0837f065e 0x148c67c841d1b95 0x1f8c3fa87eb0036))))) (q (q (q (q (w 0x63e3f387f30ff6 0x2da08cc11913d5 0x10540c741eb846e 0x204025844b027e) (w 0x4da09fc04b0fd2 0x4fc6b8413782ca 0x112c0c7413f8096 0x4fc040804b082a)) (q (w 0x4fe44b8d708103 0x12c3f78c330199 0x12c040813f019b 0x5960b186a8827f) (w 0x2aac00384071449 0x31041b9820104a6 0x146428e8cc70a0a 0xdc41b287b10ac2))) (q (q (w 0x12c1fc848706d6 0x2040668897027e 0x132c31a8c84831f 0x1914296828d0512) (w 0x1ab467c8d07016e 0x107424b87311b96 0x142c225801b046e 0x1f8c3f887ed0f2a)) (q (w 0x2de3f387f50732 0x9de11b8d4b0449 0x1fec3f5818f016d 0x20444b813f0096) (w 0x352c6994081819a 0x2cba05bc7e70eea 0x20402587ef09ae 0x1d340b68704819b)))) (q (q (q (w 0x5b627381ea827f 0x1e1a07bc0f710b5 0x14142b0418f97e6 0x1fac05b801a83d7) (w 0x1fa40408755069e 0x2c2a05bc04b0fe6 0x106c6e58d710f22 0x372c18743338fd6)) (q (w 0xccc3fa841b0e62 0xcbc3f587e30ff2 0x2dc2408b2f0fe6 0x112c3f787e90fce) (w 0x202187c0810096 0x5b43fa4333869e 0x1fc41fc848903ce 0xccc3f58ad702e2))) (q (q (w 0xc3c040844b0036 0x1f8c3fc87e70fde 0x35c20b6c04b0eaa 0x12c187816d019a) (w 0x5b62428b6c819b 0x1fbc04080cd016e 0x7b44dc40b78096 0x1ec428e822b1a96)) (q (w 0x8dc51141e786ca 0xab42eb81e70fea 0x5c41fc8b9b0912 0x112c3aa834f0fd6) (w 0x6c02587e30b32 0x2de04080cd016e 0x12c05b87ef02d9 0x4fa025c081019a))))))) (q (q (q (q (q (q (w 0x360c3c640818e06 0x18847008b40816f 0x251431c40cd8d3a 0x5b625e83c0827f) (w 0x15920b8c32f0d81 0x1d520f3c539198e 0x1fa43f387f3194e 0xeec2ad8ac8861f)) (q (w 0xd3e03f81508667 0xe5e49b83ad16d9 0x30ca1ddc0690281 0x7d463143f590d6) (w 0x14c1934431865e 0x33741bf447b8456 0x228c5c5447f844e 0x31bc00d448791da))) (q (q (w 0x22044fb8a0e8913 0x53c47988490222 0x197445088bd18fa 0x21ac3a38291133e) (w 0x1f43fb8163111a 0x35fc3ee82350f16 0x53a245c415101e 0x4545be84979146)) (q (w 0x122c0be87690973 0x1fdc3ee807d046a 0x10544078d7f02c6 0x30cc3b4448b8f16) (w 0x212408881151222 0x19744508c7d029e 0x105c3a38291133e 0x21ac3fb87dd00fa)))) (q (q (q (w 0x203c6bf8163111a 0x122e245878b082a 0x20da274c92306fd 0x13be03c808b11f6) (w 0x20da2a6c08d0715 0x13be04584ef060a 0x1da40bf83f50779 0x1974450814f022a)) (q (w 0x1f7427787f705b2 0x1d1c148878b02be 0x21ac6bd848b082e 0xef620a888d101e) (w 0xb521fac98b16b9 0x1da44bb8115092e 0x221c1e383f502fe 0xa441de822b046e))) (q (q (w 0x13bc20b874702be 0x1e2c24587f70fba 0x10546bd888d101e 0x8840a743bd90d6) (w 0xb5432e88a10c9e 0x203c3b48977022a 0x8863c587dd0fee 0x1e40458967106d)) (q (w 0xab466a888e87eb 0xb545c584990b1a 0x1bac32e86a10b86 0xef442c861b1142) (w 0xf5c1b382f28917 0x3844248b8d12aa 0x53c0a888ed0222 0x21ac110848b09df))))) (q (q (q (q (w 0x1e2c3fb880f02a6 0x220465d888e8917 0x276c4a685110ba2 0x6cc08a814f0c32) (w 0x2a0c0bd86690ed2 0xb4414585bf0e8e 0x335c1fa848b0522 0x21a46bd888d098a)) (q (w 0x1e2c3fb81530f76 0x159c27285650a42 0x203c3ee8237110e 0x220429b8b6c8917) (w 0x3222adc86b03ea 0x26c41428b8d04b2 0x2bc08f80e11092 0x54447681b50222))) (q (q (w 0x19042fa8229029e 0x156c66486530caa 0x21a4435828705a2 0x8c43c587f71046) (w 0x1f7411b8887045a 0x21ac27740c9901e 0x223c4f28cb089df 0x197416a8b8b055a)) (q (w 0x32411084ef1142 0x221c3c587f710d6 0x32640787dd046e 0x22c41b8bfb0711) (w 0x140c43c80c900f2 0x15942b3848b09ee 0x1f743c58237110e 0x8860a9886b101e)))) (q (q (q (w 0xdfa245c237101d 0x113c24d44ef8116 0x3cc367455b8722 0x170e22989208b7f) (w 0x53a2dfc0f50b7d 0x37244bd45d7822a 0x216407080f10f16 0x542309c80f077a)) (q (w 0x18e603e8635997a 0x216431dc1670f15 0x2932381c80f077a 0x72c11147918732) (w 0x12a45b68d848f63 0x16fc43589f50696 0x1e2c045883700f2 0x2db46bd47cf8fba))) (q (q (w 0x21ac1dc83ad0f9e 0x1e2c3ee808b106e 0x1f5e15887f68f9f 0x20dc03c84090715) (w 0x1f3c3c587dd0116 0x3fc1328abe8f9f 0x4b42038d40912f 0x117444788490ed2)) (q (w 0x12642df844d08be 0x1f3c0a888a10d42 0xef442c878b01c2 0x81c31a48b58e06) (w 0xa3455f819f122a 0x225c16a48e78512 0x1eec43488e70c26 0x3c43a387dd101e)))))) (q (q (q (q (q (w 0x228432e861b0c16 0x1c0c07087cf02a2 0x10242a6460b8f16 0x182c3388395106e) (w 0x12641c7835b116a 0x21644118869093a 0x228435085bf077a 0x1c0c07087cf02a2)) (q (w 0x24ec424435b8f16 0x25bc4fc83eb089a 0xe946418673111e 0x127424c838f1b02) (w 0x208c43585bf01ea 0x67c2f883bd10b2 0x2cdc4c081cb04c2 0x8d431c82070f76))) (q (q (w 0x1a84434880f0b1e 0x1c8403e81511142 0x1c0c07087dd06b6 0xe8424e43a58f16) (w 0x54445086a1074a 0x1e2c1ad872100fa 0xef442c80e10e06 0x540ea435b8fba)) (q (w 0x740e58b74802b 0x89c11280af009a 0x18843228151029e 0x243c6bc41d584c2) (w 0x178c32680e30526 0x21a443585eb0c46 0xe861ad87bb1046 0x12ba1d2c7d7101d)))) (q (q (q (w 0x223c44089cb0846 0x203c43589c303ea 0x22343fb81ed0fba 0x72c14787470446) (w 0xb6432287dd051a 0x1fda0e5c80f0cce 0x17ac5348423992a 0x20dc1d281cb0742)) (q (w 0x1e4043808b0106 0xb6416b826103aa 0x203c3dd882310d2 0x127435686670fba) (w 0x30c22c7c3bd10b2 0x1594054836716ee 0x5bc1c4822118d2 0xd6c435890f1af6))) (q (q (w 0x8d439083b90456 0x2a822dfc80f0fba 0x295a305c3e31316 0x182c424461387c6) (w 0x53c47786cf0222 0x16fc03c808f011a 0xef442c83b90fee 0x8d4390822b06b6)) (q (w 0xda305c80f0fba 0xb541328103062a 0x2a0c30380e70512 0x13c2f180050bf6) (w 0xdf40a780af003e 0x20dc0458cef09de 0x163c11a82310c16 0x199c310860d12be))))) (q (q (q (q (w 0x21a424e86ad0d42 0xef442c87bb1046 0x1fda01bc7dd101e 0xe02073c80f055e) (w 0x321c268849912c2 0x13c11482c70376 0x32542f6804d0226 0x33bc05786450116)) (q (w 0x40e31785f10c42 0x7411482a30fed 0x39c55f8a830206 0x1eec411886905aa) (w 0x216401b83950116 0x203c1168231077a 0x1f743108cef0c8a 0x321c5a640e7906e))) (q (q (w 0x159466b8cb08207 0x21ac6bc8103111e 0xef442c882310d2 0x3942114103901e) (w 0x19341f581030526 0x2a0c2f886230ce2 0x1eec4118869157e 0x1f7411682310456)) (q (w 0x1d1a081c80f05a2 0xa2c144888d083a 0x188467780e70206 0x1f746c0838f101e) (w 0xdc41b8391072a 0x1592073c3bd10b2 0x8ac52488790192 0x20dc04580c98a06)))) (q (q (q (w 0x40e11585670fba 0xfac5e486711a51 0x150c2a082f309f6 0x44e2b28cd70ace) (w 0x35ec4468b89111e 0x39c35684990206 0x1eec411886910d6 0x36041c787dd101e)) (q (w 0xdc41b8391072a 0x39e11583bd10b2 0x208c434886b0225 0x8ac3ee880f0f76) (w 0xa2c2ca84f28207 0x321c64185f10d76 0x22342628103111e 0x1eec41188691af6))) (q (q (w 0x8c42a783bd10b2 0x40e40787dd045a 0x88410f821d0289 0x159c11585051792) (w 0x17c43b482591366 0x208c4348c871782 0x1f7411682310f76 0x216424c844b101e)) (q (w 0x1592089c22b077a 0x40c089888f087e 0x1994375891b0932 0x21ac08880e70cc2) (w 0xe441ca8d81071e 0xef442c8037106e 0x21ac21f40e78456 0x17c456f82628227)))))))) (q (q (q (q (q (q (w 0x1484089888f190e 0x21643dd882310d2 0x8c42b2880f077a 0x126440787dd045a) (w 0x40c11583bd10b2 0x1bac32e86a10932 0x186430d88a1129a 0x36041c780e7029e)) (q (w 0xe441ca87dd0116 0xef442c8037106e 0x1b04584890481cf 0x1134163884903ea) (w 0x21642f886731a12 0x9842e6844b077a 0x1f7440782d905ae 0x40e43488230f76))) (q (q (w 0xa3c3a38b771119 0x44e407886b051a 0xcb419784471091 0x81c48285130222) (w 0x75436381130206 0x208c43482d905ae 0x1f74045880f0f76 0x113409441138896)) (q (w 0x17bc30886731a12 0x2bc00e804d000a 0x53c113822511e6 0x197445088bd19de) (w 0x14d42a088810226 0x21643dd882310d2 0x14843ee808b077a 0x7402685ee800b)))) (q (q (q (w 0x53c1138225015e 0x22c45088bd19de 0x4a64e187f68227 0x223c64381130cba) (w 0x1eec4118869000a 0xe441ca87dd101e 0xef442c8037106e 0x4a4407400581ce)) (q (w 0xb5c15685df111e 0x12ba103c44b101e 0x220458889cb0d36 0x113444785e911e6) (w 0x740f6804d07d6 0x19cc6848c87015e 0x33bc0a78227044a 0x197445088bd0226))) (q (q (w 0x21a42258005040e 0x22c1c787bb1046 0x20dc1c883950fba 0x39c1de8859006e) (w 0x199c0ea82d8800b 0x1424c8a230d5a 0x21a441b808b01ce 0xef442c87bb1046)) (q (w 0x532002c7dd101e 0x72c1d085eb0846 0xe9403c80870106 0x288c16c826103aa) (w 0x1ab433386210c16 0x1eec41188690932 0x1f7440783bd10b2 0x12a463c40e7800a))))) (q (q (q (q (w 0x270c44785350a82 0x1a6c64b83fb0fee 0x203c16c828710d6 0x11442ef888e8397) (w 0x22ec1b3833b1092 0x223449b82910e8e 0xef442c886b0396 0x112c0028037071e)) (q (w 0xab416c878b01ce 0x177a0e5c80f05ae 0x81e6bd886b087e 0x72c1038129111d) (w 0x112c40782d7055a 0x88a094c78b01ce 0x22040fa8c91099e 0x22f43ee8cb90802))) (q (q (w 0xad43fb8879095e 0x216422888490fee 0x72e225880f077a 0xe241968aeb0875) (w 0x48c03c80870106 0x228422688ef1152 0x275c5e4421f9252 0x10fc59a85610a0a)) (q (w 0x35ec0e5888f040e 0xbca0e5c44b10d6 0x2e445d684a91936 0x8940da81ed07e6) (w 0x21ac1fa8a57044e 0x22f40e5835b0fba 0xdc1c781290cba 0x4a63c580e7000a)))) (q (q (q (w 0x11444478cbb1add 0xef442c86131092 0x159a0e5c6cf06b6 0x23c0e58d7b0192) (w 0x16fc3908079011a 0x39c094822b046a 0x203c01b838f000a 0xea002c78b0fba)) (q (w 0xde0df84fb0532 0xee34d82191491 0x3260fa89c31125 0x75c10785b90bd5) (w 0xb6416b855704c2 0x1ab43538667131e 0x1eec434810b093a 0x122c40783bd10b2))) (q (q (w 0x39e3ee8005110e 0x1552094c1d71595 0xb6409481cb93ba 0x203c3dd88bd0cba) (w 0x1f7400288870916 0x71c56541d7898a 0x169c2908bc90aaa 0x122c3dd85dd0bbe)) (q (w 0x81e44684c50fba 0x322c11181cf0395 0x81c54e888103ea 0x1f7424587bb10d2) (w 0x75c0e5c7f7098a 0x216426280e70746 0xab40028887077a 0x223c15782b112ee)))))) (q (q (q (q (q (w 0x112c40787f7056a 0x81e3d88c8a83af 0x2f2417981bf1759 0x177c2d385a50a76) (w 0x7d44408a9d0bba 0x199c32282d9040e 0x21ac22581d70db6 0x1f7424587bb10d2)) (q (w 0x13140738399106e 0x1444383bd10b2 0xabc1588977055a 0x203c3fb82b5111e) (w 0xa3431241d7911a 0x32421586c90e8e 0x81c0e58555165e 0x19144c782d90252))) (q (q (w 0x126435686a70cce 0xac4157888f03ae 0xab43fb8977056a 0x203c3dd886910d6) (w 0xe8c44687dd0916 0x216426280e7073e 0x72e0028887077a 0x147422683471091)) (q (w 0x220441185cd06be 0xd1c28e41d78a42 0x75c44781fb1092 0x203c1de88590a42) (w 0x7b400288870916 0x75e3ee81f51102 0x1da45cb8a9d1791 0x21240fd8a9f111e)))) (q (q (q (w 0x71c11380790ee6 0x15542728acb039e 0x1eec0fa888103ae 0x22343ee848b101e) (w 0xe6441b83a3071e 0x221c1de885901ce 0x26420e7c44b000a 0x26e402380b50032)) (q (w 0x73c15482a50c7a 0x216451187bb1046 0x193c45e848b077a 0x31bc331898f0cba) (w 0x1f740028887101e 0x2d400c8b02839f 0x18f44dc86b7008e 0x1ae200cc2a9054a))) (q (q (w 0x75c2aa84f50b72 0x208c0e7819d0032 0xe6441b83a30f76 0xef442c8a2301ce) (w 0x197432788bd0916 0x203c6378663131e 0x11e3ee8005110e 0x11c0cd81ef0031)) (q (w 0x22f424587bb1046 0x203c637865d0c9e 0x1fdc3ee8005110e 0x268200cc4c50396) (w 0x1d1c5d68291036a 0x2a3c45d83f305e6 0x295c18284a900f2 0xe6441b8d85121e))))) (q (q (q (q (w 0x642dd8ddb071e 0x203c1de885910d6 0x14443848b06b6 0x317c42440198fba) (w 0xe14440833b03ea 0x14443848b151e 0x11e3c587f70fba 0x127405ac4cb12a5)) (q (w 0x1e4023838f0216 0xef442c84051746 0x1f7400288870916 0x35ec4358b6d10f2) (w 0x319c42440478032 0xeb41b684410a32 0xef442c8a031136 0x1f7400288870916))) (q (q (w 0x103c4358b6d095e 0x11c3fb80191af6 0x40403e80b481cf 0x75416b40b591d6) (w 0x40a0cdc66705b2 0x26b42ef88810a42 0x270c15682b1111e 0x221c245880f05ae)) (q (w 0x1fdc1ab87dd000a 0x2202081c44b0f16 0x87c4798849119e 0x1ab424c844b117a) (w 0x14443848b0336 0x208c3dd880f0fba 0x6761de885910d2 0x197416c828d0205)))) (q (q (q (w 0x127424c83a3033a 0x208c434819b0d5a 0x203c1de88590f76 0x1f7400288870916) (w 0x35ec4358b6d0e8e 0x11c3c587f70032 0x26dc2ef404781ce 0x2784313888f043e)) (q (w 0xd9419d88811092 0xe24457832d06ce 0x2d4390804700f2 0x21a43fb878b01ce) (w 0xef442c87bb1046 0x14443848b101e 0x2db43a388790fba 0x107400c8d7b10d6))) (w 0xcc0191af6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(2,133057081131040),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(10,16616688727486171559200523809223426057),(12,133054799429664),(13,46),(16,515043509127709532471063355532),(21,14094229639),(22,936862532081139847),(23,126457193234599),(24,616553988218233288327626342535),(26,8892389116998885998797),(27,8892371071810292359313),(29,1121528813870252205),(32,1008926173768163386),(37,133605495619790),(58,1139523417747366029),(59,544755278406032920444406988938),(61,673463562802440916150167601159),(64,85771571175457),(78,9150666050923337293921),(79,1080992560945946667),(91,76171477229674284435521568),(93,8117414157133615882380),(100,495504297567688632768814535452146192965664),(102,12802450258153376571421),(103,10470228001),(104,1026942225236975816),(106,1117019161760940129),(107,73751411801025943633633427),(109,1117024664419352673),(123,1117015860943790113),(125,623987672013033370266770989088),(126,1139547611231715547),(128,4169432588349073522705),(133,4169432588351288246304),(134,123155772473377),(135,55617266144289887205113992),(137,8377647825138995449960361045000223),(139,981870484566302747),(140,309519165923766780676683456544),(146,4543725271080200331882919317602444),(147,76171514199766513923891408),(148,297137347494716231541116469282),(152,14631010459),(153,1026944424327389391),(155,3579082724901046706193),(158,62871116281940435107168392),(159,76473745663681218024734920),(165,1558361475654434842),(170,827016490425324027076103684110),(178,10551893430268634284049),(180,15032860705),(181,528181378281776867204016186337521666637856),(182,1085492319867273425),(183,114363102011527),(184,267427390608980068933149515790),(186,129207314849999),(192,1026944424863801489),(198,5821333838919515698717910129434638),(199,1053962164874338334),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,299613830707999702000601530415),(205,71946493676246668789299004826024402958),(207,14905419600110310195234),(208,92918531571846),(209,9298240006262598221958),(210,1117019160418656353),(217,194621209362531),(221,1324114368224616454),(226,126455112851590),(228,1360215733547810830),(233,125359158288584),(237,133606165790750),(242,9335079442422691332250),(243,1085496716772851885),(245,1121528814205796521),(248,17780452848009533727295386665674227718),(251,1139547611231649980),(252,626472622208501129055070486728),(253,37782510941170765541015584),(254,10994736881380184383498),(256,11544125578),(259,50180425894265383641185104880162127906),(261,1094500068474699923),(266,1067478468093370536),(269,623988277693590458920372224148),(295,1378164161628233746),(299,133052988022930),(302,8855419053355559501905),(307,297140974714950986839901093940),(309,139102986346675),(312,1135043461982617785),(315,91281499948405366939050026),(321,132506655015113),(335,136351858401432),(336,4169450606599229530144),(351,423402998674928286149736914961),(369,136905574113449),(370,1117024664487215302),(379,264946977058585738679398121486),(382,1837524727892598790),(391,4746623651377054813670966399590414),(396,1085466478122246202),(399,3579082717203458818077),(400,515043206896254624415253381260),(402,1032515439619671655611281924127),(403,435805674616520401644369838214),(404,76473745663674069051441309),(405,710651029405472784137509625887),(408,133605831172243),(409,596758131924656327539518218446),(410,7343049349592778218679346689310730),(411,470970237928200221631537325737655631298570),(412,12175328519691929477130),(423,10551893412126692392977),(425,70730204160228680669446282),(431,307042076882487431396084695084),(441,98967590600762),(445,12322906976431257542726),(459,9187519005579498045585),(471,71635164107590728847581198),(473,109412398870107956041179215),(477,66496823744058005491163275),(478,16242188402),(480,1085492869623087313),(481,32340979549718945017839630),(485,72543814313632103021019278),(489,1139543211507310793),(490,1522279351851835410),(493,8412728721340858810515),(502,940939013525403965817992208413),(507,1103511116020621519),(511,71032804604059206840533146),(512,1058470171944542346),(513,8892398125847945208020),(527,136904500322508),(528,8892357587952867737753),(530,76171514199765411257778348),(536,264946674421302480245042307086),(537,127558852821199),(542,8892393622246639878282),(554,1715904447336759322),(563,1026944424931451080),(564,125359426871515),(572,76473524262212790373720271),(573,3407841001077535926276414782881841),(575,6775072593529606585026371066912782),(579,309512515282083774287235506190),(580,1441214007528095776),(581,1089933789570146351),(582,1585329197751205905),(583,16644882661),(586,12684976266),(587,1445673074652561422),(591,708169410360348741612343779360),(596,16242262243),(598,15705358563),(599,16242229475),(600,1090000867430719627),(602,7583834161),(604,160950038533970314825782403086),(611,109416679050661412314103857),(617,8892393620048891740359),(619,133606435250377),(625,119860391796882),(628,1364634672860545038),(630,1085496717980950733),(631,12322785372643577421855),(632,8412701700842472407194),(640,1139544861982884049),(643,623996742093032377856596467912),(644,1117024664621220008),(646,9150620974240502358075),(648,13355929156955920621615),(651,1139539913509396685),(659,5050916748228279694518374927654944),(660,127558852821203),(663,277331515939561726010775109666),(664,106390084321065885076029457),(665,13429788193594314162220),(674,9187564032779745624237),(676,9335151511563211866284),(677,76171219020335037466517712),(678,936862535235281035),(680,15503868039),(685,12986944727088460570656),(694,1085497268139303115),(695,8892393620597372199057),(712,9335169527061702738093),(713,1094504467595583690),(715,4427745561524495081490),(724,9335156008563756302517),(725,9150688575525389566132),(726,1117027414004367540),(727,9298280542513306992820),(728,1089990970483851399),(737,29319808793399880902377501),(747,10551803340134145040398),(749,1139544862318485692),(753,14351864145614343323654),(754,1121523315976560841),(755,14499438098204019736582),(757,14315123789751604543522),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,3023169),(762,3514655),(763,3547451),(764,309519165923766794971811274812),(767,3481873),(768,3547409),(769,1135039612953878729),(770,1765424249612419078),(775,14206428078128464511811598),(777,1040451924338589843),(778,3416349),(779,1292601819780579388),(783,74957828291418468139728920),(784,3547423),(786,14647165183078376472610),(788,130306826453197),(789,215512333041766),(790,16309330098),(794,14508844018487257410486286),(795,3219755),(797,1089933788496535585),(798,19647258394225192691089440),(800,3481903),(802,3547439),(803,34458075442046894512341010),(805,131951059410991),(807,3383611),(808,37782510941167466200686609),(811,1711498158918041660),(812,66497856824778177679360139),(813,80273610948675),(819,3547457),(820,3187043),(821,16617053865335653605904364094353457167),(822,222109402808422),(823,14647165200672710262850),(824,14942313105852063088706),(825,15052993570294320398402),(826,139104530219189),(827,252561531298705554139634548742),(828,224308426063974),(829,3219811),(830,626472924366164552817562976456),(832,3318091),(834,94904624852840169098043423),(836,3481935),(837,3514703),(839,2974031),(842,1139547611231781084),(843,2842911),(845,1121528814205984976),(847,80273610948709),(850,133055538421906),(852,10551893412126692425745),(853,1418702609883824188),(855,3285347),(856,3285357),(857,80273610948638),(862,139103523578077),(863,115462009725063),(865,1562807901146923050),(869,1035908187906162790),(873,114363102224523),(874,1094503916765421707),(875,1080944184179867760),(878,72846340947973834312122568),(879,109412398870107956040917039),(880,702641815480746012),(881,1116972981198831736),(882,1053922586415644778),(883,436892596644823057),(884,1139543212648112304),(886,15503999111),(887,127008761307271),(888,1711498158918238300),(890,1121531013564825808),(891,1040447525755445386),(895,9335174030110165172429),(899,264946977058590268120166260767),(900,626472622171585122908642083016),(908,9298275991627162722397),(918,684627416971264024),(936,4169450602747650113553),(937,9335169527061703000269),(952,1026919683100868776),(953,1058466322915647630),(968,1292595221972508704),(969,24181431293125797785845777),(971,80273610948666),(973,80273610948672),(974,11806208973589243494429),(976,927821796849270862),(978,981864992377716826),(980,1008886590141939808),(981,1044962120431968425),(982,7822338331537795268742),(985,309517351981630540618521763869),(986,139104932995102),(988,37783396411922745173434400),(990,126458870571104),(992,1562766664964194318),(994,1135006073687965820),(995,128657491878089),(998,136355549880497),(1000,614091710584585833374241325254),(1001,1080949679992578107),(1002,563003284097728541),(1004,309514329630138468605683433504),(1005,1094503917571096746),(1007,133055537864839),(1008,127558852591751),(1048,136354878570574),(1097,13429788191944845393964),(1098,1139543212648317100),(1100,12322934001327489499206),(1101,125358554357963),(1102,113813011112078),(1103,11142049619144025038865),(1104,3383583),(1105,2629919),(1106,14020088505352482938909),(1107,1292568831210160160),(1108,10551947470165694996502),(1109,86447346669357241903620118),(1110,94017909022854),(1111,1058459725644046478),(1112,1589867979603378208),(1113,1292568830941724704),(1115,1008859099196284955),(1116,1094503917638443206),(1117,15302492313),(1118,3383599),(1119,1585320400517603359),(1120,1035947767907999771),(1121,15368724513),(1122,4612122900030191558685),(1123,8855473062466563088465),(1124,1080943081916342302),(1125,1085487920612253835),(1126,1067478470241165512),(1127,1058466873409683663),(1128,74962256293719262832951494),(1129,133605428519114),(1130,1026937277166174350),(1131,16980476117),(1132,1026937277300465809),(1133,133605830647955),(1134,76473524293741835720483018),(1135,2515288693821595256373964144181282),(1136,37783101309046414865981457),(1137,11806425149669892284448),(1138,2482463),(1140,792347517355601883927392223264),(1142,10551947470165694996494),(1143,86441775180659589822799886),(1144,1080956830509564006),(1145,11142315338119512449038),(1146,119857236893723),(1147,15033565217),(1148,34155733428273785071722518),(1151,11806479192865622130736),(1152,8892357580805170086086),(1153,72846267160992591470190726),(1154,14508844018487257410519054),(1155,9335151509361906786461),(1156,1445688469694529562),(1157,1139543212648366288),(1158,61355900246275644908060686),(1159,1040456872140914830),(1161,1139547611231568050),(1162,19647258394216945615552526),(1163,3121505),(1164,1292586425543950368),(1165,3514721),(1166,2892097),(1167,1026934524561440903),(1168,29319845686888028321480733),(1169,2744623),(1170,3121473),(1171,707150362641645626),(1172,3383643),(1174,2842939),(1175,3416379),(1176,2580767),(1177,136355147202666),(1178,1134987379708313724),(1179,127007553347786),(1180,1139536065151606984),(1181,76472970792327787375550618),(1182,1139547610761887925),(1183,34154552733070276633559054),(1186,16980418780),(1187,9335065931623943520416),(1188,309517654212968340240143351840),(1189,1139536064883155144),(1190,3416445),(1191,14315123807345938333762),(1192,16980418748),(1194,8412701696994047139994),(1195,16644980800),(1196,1139547611231699122),(1197,1094504467595583658),(1198,19647258394225192422604814),(1199,3383631),(1200,2892111),(1201,3416411),(1202,9298280537558256320614),(1204,2744607),(1205,103915862712458),(1206,1139543210634641553),(1207,936862535235272838),(1208,990912328639307915),(1209,1134992872366907451),(1210,1035913683047817277),(1212,1094495670428213395),(1213,19647110820264355939139598),(1214,911220587444230069240163860512),(1216,14508844000472858901004302),(1217,132505111175335),(1218,1925349),(1219,126454307012635),(1220,16711983288),(1221,132505983910064),(1222,8855446075509857976462),(1223,3481969),(1225,1135030266030686301),(1227,12148105354),(1228,3383659),(1229,1040445877024596103),(1230,94905289007684416478355482),(1231,11806208971939372072977),(1233,1117024664621293736),(1234,34156139382775536758947882),(1235,1445681871819456526),(1236,127558852665479),(1237,127007485812883),(1239,136905573728361),(1240,2089335797133173826439968242941962),(1242,11142315338119445266446),(1244,19647258394225192691040270),(1245,1080977169931051089),(1246,15033663521),(1247,136347495784491),(1248,1085492868750647503),(1249,11806479192865622065184),(1250,129207784136843),(1251,1058466322848465038),(1252,129207784038539),(1253,1139543212648317098),(1254,1139544862318485724),(1255,9335079442422691348680),(1256,34156139369243293977493518),(1257,3481963),(1258,32342381569829139229523994),(1259,139104060407989),(1260,32644945066126123295170586),(1261,3416427),(1263,1085497268072218825),(1264,20771479611373918284407259527203119136),(1265,1058466323049865370),(1267,131951059542065),(1268,282282671486287056044931940383),(1269,14020088508102268911676),(1270,123615100291544634567647238),(1271,8634067138824709456011),(1272,133605361270938),(1273,13577366650333239574576),(1274,127007486197902),(1276,114363102093451),(1277,8080610766820489085070),(1278,1058469622188753101),(1279,702630265642000443),(1280,1026942225169875094),(1281,15302631633),(1282,132505044336841),(1283,1035943376841785487),(1284,120410617782426),(1285,74962293209726508034818248),(1286,139103523446972),(1287,15302664396),(1288,103915929870492),(1289,115462613680263),(1290,1026941125658214554),(1291,104576031414278396255133725),(1292,125358554316999),(1293,58828167438379),(1294,1121528813870399695),(1295,111225344855148633803726895),(1296,11806461196059701379097),(1297,3579082717203525926944),(1299,3023201),(1300,1139539913039519898),(1302,601711403165217826739387154582),(1303,1058466322915647686),(1304,14094508182),(1305,157786428899360),(1306,436899193714614294),(1307,1058460275534078091),(1308,98416760938634),(1309,1135043461982617789),(1310,125359426732185),(1311,1099011915513651410),(1312,8634067138824709456076),(1313,11806479192865420607517),(1315,13356005721448725102666),(1316,1121528813870252208),(1317,614091105900292572028834799814),(1319,3579028655864109285390),(1320,133605831123122),(1321,16309305491),(1322,68916557171886655438127242),(1323,127007687565462),(1324,104576695564622343550132250),(1325,936862535235461264),(1326,136354878717985),(1327,3579082731498653351962),(1328,1139540462862180509),(1329,1139539913509298381),(1330,16443400371),(1331,3579028681705518579744),(1332,3579028655864109285398),(1333,132506655146153),(1334,1585320400450560032),(1335,1058470171206344843),(1336,1139543212648317117),(1337,1085496717980852429),(1338,136355549855856),(1339,3514715),(1340,9298244509318241714379),(1341,11806479223652350337056),(1342,9298212923638247186507),(1343,936862535235461255),(1344,114859759342597481028821024),(1345,117269494144196338226946082),(1346,37781330205425513064038426),(1347,1121528813870244045),(1348,122407096840658888262115334),(1349,113812741693515),(1350,114363102478471),(1351,1058460275534569670),(1352,24181431311140196295327758),(1353,1026944424931295389),(1354,23879015370781403396653070),(1355,14020088512500852293692),(1357,29319845686895725909377038),(1359,3579078213603831447581),(1362,62871706699349633019265160),(1363,136904701657257),(1364,8634116677870720508108),(1365,136905506832565),(1366,11806208973589042167833),(1367,1139543212648333516),(1368,126458467917914),(1369,136905506963637),(1370,125358487208136),(1371,12765561280205473407007),(1372,9150593983438795636934),(1373,1058466873409683661),(1374,129758143275051),(1375,122105197422654854925770786),(1376,9298276039463033012434),(1378,309514329630138468605683425297),(1379,34458075464564892649193490),(1380,8707921672962785788108),(1381,297137347494716228791800496162),(1382,1139544312227045589),(1383,127007687565335),(1384,133606435250389),(1385,8634058125577939419334),(1386,9298244509318241714380),(1388,139104530112690),(1389,120960977551507),(1390,1139547061408858332),(1392,4612172457219889520669),(1393,309519165813032273038830600224),(1394,104576695564619044209549341),(1395,1292595222710714416),(1396,14020088509751939129436),(1398,1292568831210225696),(1400,74962293205221808694493391),(1401,123708816728209),(1404,24181431311140196295327761),(1405,1589821252104241226),(1406,76473450461721297466007696),(1407,9298240006267967611082),(1408,76171292834334579537576138),(1410,13577366650333239771216),(1411,120960977551387),(1413,3579082731498653696032),(1415,1139543212648267957),(1416,9335169527061367455956),(1417,544757697290793403921059741836),(1418,132506655146185),(1419,14094033031),(1420,34155733428288629485338655),(1421,16309305557),(1422,1062978719844114637),(1423,7383693401798483610300883088785451),(1424,1085492868750647441),(1427,136904701657289),(1430,70427603630808318149271692),(1431,1139536064882999453),(1432,626470506366937860168507170961),(1433,139102986313901),(1434,1139543210836074669),(1435,2398328957001978265617),(1436,623996742166823858302160109778),(1437,73450951463264434129682638),(1439,76473450448211049077776560),(1441,127558852591785),(1443,139104530219221),(1444,4612208489316651335712),(1445,8523422699330979070151),(1446,37783396411922745173442592),(1447,8412701701392563749003),(1448,29319845686869884500394006),(1449,139104396075209),(1450,8265082710607321956496),(1451,936862535571259531),(1452,8892357587952868163744),(1453,127558852821063),(1454,1085492869623152800),(1456,19647258443765338347929626),(1457,98416425255046),(1458,626470808782878213465190285513),(1459,1035943376841785478),(1460,1035948324644085894),(1461,1026942225773822109),(1462,16711975116),(1463,133605831172274),(1464,2150183021712667094620374800023562),(1465,133605831172277),(1468,1139544862318362829),(1471,117111881121927),(1472,136905574121529),(1473,67707557569739948162424879),(1474,1085496718383489169),(1475,1139539913106604205),(1477,11806479192865622130720),(1478,1026941125657837718),(1479,127007083511974),(1480,127008761307302),(1481,101166211055667),(1482,8412701699742960402574),(1483,139104932921525),(1486,15369437304),(1487,648571678091763770),(1488,15369625702),(1489,125358487232654),(1490,1630414672719790122),(1491,15101141145),(1492,96718677547955175890878481),(1493,1121528813870399654),(1495,1121528814205796553),(1496,129207784546474),(1497,1085493967993495686),(1498,113259361722383),(1499,13577312602188029493265),(1500,9298276039463032750258),(1501,134156727894235),(1502,113260167282715),(1503,131951865233435),(1504,1585335794820972573),(1505,129208119345182),(1506,12322934001327489499150),(1507,113253993013263),(1509,10470252679),(1510,98967590600734),(1511,98967590600768),(1512,1094503917571063974),(1513,1094503917638443174),(1514,9335115476167445512380),(1516,1139543212648366256),(1517,12322906976431257542670),(1518,8966153560996902494342),(1519,1139547611231781052),(1520,990912328102027403),(1521,1058466873409249419),(1522,1008923428546789520),(1523,932325396946477086),(1524,12987016787981905813536),(1525,13577348635934797389872),(1526,1085466478122246174),(1527,1121528814205984944),(1528,111610900471954),(1530,12765628834750780792858),(1531,1121528812594897041),(1532,1139544860908757149),(1534,1139544861982810317),(1535,16108036281),(1536,155186539809360769894013406616960666820642),(1537,11585037196439035723823),(1538,1135026959375114270),(1539,15771574302),(1540,1013424279126278301),(1541,226505905635360),(1542,138555109982332),(1543,1058460825156141226),(1544,129206643695786),(1545,1585329197751590944),(1546,235851754471456),(1547,9298086833846011830353),(1549,10551947481162623221791),(1550,16175112368),(1551,9150666051479267508390),(1552,129758144512172),(1553,1121523863249158325),(1554,8265069165717538734161),(1555,1080980472493310064),(1556,1116991675178483832),(1557,12765628834200420999194),(1558,13355924648408021327914),(1559,9298244509318241714317),(1561,125359426871453),(1562,124806650757288),(1563,1026919682631073959),(1564,1026944424797135051),(1565,1012654900665982928595003260938),(1566,1080943078694838302),(1567,127001244287006),(1568,136904432885932),(1569,133605361016971),(1570,810742502202212376),(1571,1053941280395296874),(1572,2292167328366708793777896890294289),(1574,927840490828922958),(1575,981870484633411611),(1576,86446239585456102966550542),(1577,32342160285471893740584991),(1578,1139547611231748280),(1579,8265123242997524987979),(1580,67707889381477186628796509),(1583,225322920576877649162462814222),(1584,1035926881885814886),(1586,225322920576877649162462814225),(1589,1094500068474699926),(1590,133606300934298),(1591,11806425149670160719904),(1593,8265069139324829949967),(1595,12322861933837510909966),(1597,8966144564246968131734),(1598,86441553675605619815735313),(1599,264946673646399610962649014289),(1601,122408351372412926619615298),(1603,123315045737123898500644930),(1604,1585329197751541792),(1606,14020088512500382269497),(1607,1058466873409659027),(1608,1022604971449958754996294475818),(1609,16175112400),(1610,117570471193471488694116358),(1611,1121530463808970936),(1612,1139539912234213546),(1613,1085496716705767594),(1614,1085496717511073962),(1615,1026944420635943057),(1616,13577312602188029632529),(1617,1026944424126046361),(1618,9335137998015349260457),(1620,9335079445721897205920),(1621,11806713413031996907552),(1622,1121528814205984849),(1623,195614173465484308626752667679),(1625,1360184397399375886),(1626,122406174417886809864421391),(1627,1139544311153205436),(1629,1139543212648169648),(1632,71032804635591001771688075),(1633,11585483105583132950578),(1636,6368958896100940945220405467365416),(1637,1058471271858823371),(1638,72845455256526777952116878),(1639,101167016362023),(1640,1139544312159985845),(1641,963137300016940955029874106391),(1644,13577348635934797013040),(1645,86441553765684210439553055),(1647,1085494517682217105),(1648,123159932780577),(1649,19647258389718843613388814),(1650,14020088509750865256508),(1652,1121528813870096557),(1653,1002758937318736161087940681743),(1654,1121528812259319953),(1655,10551893420373096783894),(1656,8892357563211104788625),(1657,123709286875256),(1658,136128068075627420567365118791552516448262),(1659,23878683284360327426474001),(1660,279807093454708262015361998880),(1661,11142761224169368928294),(1662,9298140877039728304144),(1663,8265136755452319170704),(1664,9298239962829606625341),(1665,8855419025868774957083),(1668,123314123386407213708361757),(1669,309517351944682983435171766286),(1671,91276150149420264703877134),(1672,1059696320886729280101571313679),(1673,8634116679520659046607),(1675,6493974569610130817105),(1676,14631002247),(1677,66196547657538609962229900),(1678,264946673867810079443064709137),(1679,8080601732130087682126),(1680,136355146301483),(1681,136355683876942),(1683,2914887322415409610766),(1685,1053967118582825098),(1686,8855491110951476633678),(1688,16644882462),(1690,1080962878159519856),(1692,539769061058762446553242501160),(1693,594245071879327059109264850984),(1694,123159127375905),(1695,9298212975316300472413),(1696,1139531116342124698),(1697,9335174030110903369933),(1699,1026919682966642856),(1700,1049464069583937707),(1701,113253590360079),(1702,94909975115782900746747951),(1703,128658296430698),(1704,76473708734155477493702856),(1705,1080949682677350433),(1707,83569393541151),(1709,981883686357368922),(1710,9298086840441269624910),(1711,9298239962829606887517),(1713,940910601039015841510602686524),(1714,8966171583096624423118),(1715,126450683093025),(1716,1040456322586566806),(1717,1135026961186545691),(1718,1085481873164558512),(1719,72846414748459278496555184),(1720,16644882490),(1721,1117015866649149592),(1722,15234949258),(1723,127007486197841),(1725,16644980966),(1726,136349106462736),(1730,1117024664487215311),(1731,1135035757279698987),(1732,1661864000654606384),(1733,76473450479738995181469900),(1734,136355548913776),(1735,131956831314032),(1736,133056343687246),(1737,86446239810629487265308694),(1738,9150593983438795243670),(1739,1040456872476926094),(1740,9150593983438795636807),(1742,74961481197161656525832312),(1743,12322888955985366671374),(1744,111527207249060129654824974),(1746,127008761061545),(1747,8670987639219748421766),(1749,8855139796093801996316),(1751,136354878668890),(1753,1134992876326101017),(1754,981870486714064929),(1755,1139534415481405600),(1756,11584825526706189361181),(1757,12765561280206010277919),(1758,264943046905883795369207521306),(1761,2312459644815663563120083462258719),(1762,27808651527885493341773846),(1763,4612208489316584226848),(1764,10201341985),(1765,83569393745953),(1766,16644882496),(1767,8412701696994047139979),(1769,138553901154425),(1770,100949475383920686996774982),(1771,83022390018112),(1772,104580717454789893650120730),(1773,36574175444396339576037408),(1774,657601420891791393),(1775,94909827478717237681414170),(1776,264946673646399610962649014286),(1777,11843219566322291834911),(1778,119853277724705),(1779,34458075464564892649193495),(1781,128657893703713),(1783,7181131819),(1786,309517351981630540618521722909),(1789,8892312527214696603738),(1792,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c0cd86ad0939 0x1eec41188690f16 0xe643ee848b101e 0x221c42c8019106e) (w 0x203c31d83bd000a 0x32a2002c3bd10b2 0x41c05540198902 0x2a52023c0730282)) (q (w 0x25841bf40b58116 0x28ba073c399093a 0x227a081c323063a 0x114421a419d8472) (w 0x73e09187e28397 0x1dfa0eac6970875 0x75e38a885518fe 0x8660fa82490555))) (q (q (w 0xdda10fc47d0ea5 0x2fd2110c05500c6 0x12845b242638896 0x2a42132c46b1272) (w 0x11040f2832d0222 0xcb40888a948527 0x2982151c44103ca 0x75447642c78a86)) (q (w 0x252c2ee43158246 0xdfe49882a886b7 0x2b221d0c53517a9 0x126a1d2c51906c6) (w 0x2a4c21043bd8896 0x114424c43eb974e 0x4de197813687eb 0x2aa1fdc4fb0acd)))) (q (q (q (w 0x502210c073077e 0x104187442381a6 0x9b61368c22861f 0x8dc471808b134d) (w 0xe2c19d8b4a8857 0x24e221fc8d90712 0x1522245c181084e 0xfaa250c1ad0b4e)) (q (w 0xd941c243eb82fa 0x13d6474880089e7 0x25c24e85ff0d4d 0x14162098d50812f) (w 0x144e2208bf10889 0x1b5a2a4c1590f39 0x20022c7c0f301ea 0x2adc3aa45959b6a))) (q (q (w 0x13d22d3c74d0eba 0x1fd227ac7e90b2a 0x200a2dcc8470246 0x8dc11145bf9aae) (w 0xb84287881e8bd3 0x16dc00245fb85ba 0x17ce2f98a1e8c0f 0x84e2ef82130a35)) (q (w 0x27044a583f71399 0x125c16b43b18762 0xe9c573814e87ef 0xd1c660449780fa) (w 0x182e1b18aa48a37 0x22ea2f9c5f318dd 0x5f4252460d85ce 0x1ba41d046118902))))) (q (q (q (q (w 0x8ac652461b9976 0x172c2d28a188c47 0xe0604583808c4f 0x18be11f88a70d51) (w 0x16fa31cca031315 0x372439d877f02be 0xb5c4928ce48b7f 0x107e579841e8c77)) (q (w 0x19364068d0105ad 0xe02330cc050efd 0x18ea34bccef12d2 0x20ac3ff8829046e) (w 0x2142354c8351076 0x309442b46b79186 0x28447b46b99376 0x1ac19346bb82a6))) (q (q (w 0xcbc548406b800e 0x4da367c8550d83 0x75c41e413788a2 0x20ac3d9875e8dd3) (w 0x1fac41e885510ba 0x2d400d46eb9326 0x48c0c6814e816b 0xc5e18b8128831b)) (q (w 0x1c0e14b859d192d 0x154e18883130aa5 0xe2a390c0c50325 0x29fa3a3c38d06c6) (w 0x2132017c1c5005e 0xa9c21c85a7057a 0x314430c892f12c6 0xf4c49c45a7989e)))) (q (q (q (w 0xed46498db7094a 0x36ec2b98ce48ed3 0x258c4a682a70ae7 0x23b40918619125e) (w 0x2d5c48047b188a2 0x3cc20547b39382 0x1d4a3ddc30507ca 0x16941ad475388e6)) (q (w 0xf5c0f2435b85d2 0x130410a41e585d2 0xf846b484ac842b 0x15344b747cf96de) (w 0x1f7611b809e8faf 0x1c323fbcd411379 0x2043ab877702ae 0xd617680348103))) (q (q (w 0x16120abc40d19e5 0x245b4480f8b32 0xde12180369047 0x27ba1adc2f106b5) (w 0x116c6fa483792e2 0x18e660e863888b7 0x792035c1a700d5 0x324c2a541e585e2)) (q (w 0x152e6498a0a85e3 0x2bc2424c95117a9 0x62c5b84859876a 0x12e60ac84b890d3) (w 0x177a3ebc0070fad 0x5ec02348798a82 0x22065168a56808f 0xcda064c2090191)))))) (q (q (q (q (q (w 0x8e424b42098976 0xa4e4a58292866f 0x18320d2c5bb0349 0x1054282449785d6) (w 0xcce1da83328a0b 0x220204ec5bb0139 0x48c000460d860a 0x1f411a83f68003)) (q (w 0x17741b88bde87ef 0x221e46c816e9103 0x223644e88cd0711 0x223e27d898309c1) (w 0x225e2eb811506fd 0x15ee21d857b1859 0x1304435804b0bb1 0x258c131486b8986))) (q (q (w 0x23cc1c7863f094a 0x48c57c42638862 0x227e1bc883d18ae 0x119422389270ea9) (w 0x1c52453c42f0896 0x174278489f913e 0x2f1c18a48b580b2 0x230e40087e30eee)) (q (w 0x1dfa466cdcb0fd5 0x1f0421b48e78932 0xad419588ee8f83 0x15946a485608657) (w 0xe965d88537074a 0x4d409880530291 0x86e10d814291d3 0x22144268dc30ff5)))) (q (q (q (w 0x1fe2475c83b0f1e 0x1dda47dc7310522 0x1df43ba878f0fb2 0x20a409187e691fb) (w 0x48c61549118ef6 0x313c1bf8c50924b 0x1fd4195880c9257 0x53a4a0c88b108e)) (q (w 0x215a4a1cc51022e 0x16409a49419282 0x2214197831492a7 0x20ec3c7884d0ff6) (w 0x215444f87ea92c3 0x213244fc77f1056 0x8743b8496794fa 0x25a64ac81f70d2a))) (q (q (w 0x25de0a981451379 0x362a07bc0f71021 0x1b3c415497f874a 0x215a367c77f107a) (w 0x262e3bf882b0856 0x26465da864b1209 0x265630c89db1859 0x26860fb821d0d29)) (q (w 0x143e287868f06f9 0x3940a78cf50335 0xb043108d930116 0x11441fa8b4d0d5a) (w 0x1e543f287ed0e62 0x1c12347c7e90fce 0x23f43bb8789047e 0x269e0f6890491fb))))) (q (q (q (q (w 0x20ea4d6cc730efd 0x22c41a49b388a2 0x3ac06549b78f12 0x1d5416287fa9377) (w 0x16845fc497392e6 0x23a6474814293bb 0x1c4a4d9c9b31051 0x1cc0a249e5846a)) (q (w 0xad44a449ef82f6 0x2534378851c9293 0x69c22886a30402 0x7142c6881307ea) (w 0xa142c489130b7e 0x1ffc3dd825501e6 0x200440183e50012 0x146410a851e8de3))) (q (q (w 0x27de1a48dce842b 0x1472505c4130a95 0x280c36e4495892a 0xe643ff46dd87f2) (w 0x2240a84a19901a 0x287e1cc87f48113 0x16220f5c53703d5 0x9ae2d0826b156a)) (q (w 0x30d40088a510f59 0x9ac00787710016 0x12741ca8c8684d7 0xc43447718932) (w 0xa443c640038c8e 0x21e417947ad8e52 0x33641694869965e 0x1bf437c8667131e)))) (q (q (q (w 0x115622a85d485a7 0x338a37ccaf3141d 0x6c38288f703ea 0x21e63bb807917ce) (w 0xf943dd84ad0b15 0x105c3944a2584aa 0x8d443c89b902e6 0x2f9c00d870503ea)) (q (w 0x1eec6cb887980f2 0x10542068d3103b6 0x76e3ba87770f06 0x1ddc3ba897310f1) (w 0x290a43cc787144a 0x28ae3bb874d019e 0x28aa516c4f70db9 0x105c3bb87290522))) (q (q (w 0xb1454b86fd0cce 0x1e343c7874d0eee 0x1e2c0ed804a9457 0x1ddc16284151456) (w 0x24e43c784670896 0x76e3c18a930e9a 0x24e2162c5b30f19 0x45a240c4810ec2)) (q (w 0x150c4ef4117989e 0x1d6c15987fe8ec3 0x138417a84ee8f17 0x18be0b1862e93bf) (w 0x95c06280bd0281 0x1c7c0b1819a817b 0x1edc43288210c96 0x5643b34a2b901a))))))) (q (q (q (q (q (q (w 0x36242ab41598f12 0x293611b8556948b 0x12a01ac035141d 0x245ee4a6193e2) (w 0x84e29e821294fb 0x29fe5f7836d1491 0x2a5e0a98b5911ed 0x8e403e84b91005)) (q (w 0x2a6642b875f0efe 0xe9c3508bc11115 0x4542eb8a4f1142 0x1f543bb4a9d80fa) (w 0x25454e8c3d0f1e 0x54466985fc953b 0x18840228067044e 0x14ac04b8a4f0c8a))) (q (q (w 0x1d4403e86ad0a5a 0x1d643a7848d0472 0x1d9c6d5874d0eda 0x2540868a99153a) (w 0x200c25c87ea808b 0x236a033c75f0efe 0x24242a440958956 0x58c1fb40978566)) (q (w 0x120e2418cb6821b 0x11cc1b289370095 0x12a295c5410bbe 0xf84141452d9552) (w 0x30d42d085dd0a5a 0x2c543b084e11306 0xbcc557830309f2 0x14ae4a88a0d0a56)))) (q (q (q (w 0x23321d2c4ed0749 0xbca296c2d911fe 0xaa22fec1750206 0x10546e646ab8d56) (w 0x9c0148bd10e9f 0x16fc20e8dcc8ea3 0x114446e88128ec3 0x293c52f832d1432)) (q (w 0x1f8c09187611186 0x20043bb80790096 0x1d444018b17079a 0x6c013802917a2) (w 0xc545458a4e8ec3 0x23dc3f1876d8246 0x1d444018761011e 0x1e44008b17079a))) (q (q (w 0x2c5a3a8c0290eee 0x1d463a8876187c2 0x230e02c812b0f35 0x28f2466c42708cd) (w 0x201c4de80cf13fa 0x30c04a8c6a91bb 0x12ac4e48b6f0f36 0x1e6a061c751100e)) (q (w 0x27c44f1805d1046 0x23fe06183e10ea2 0x200c40982bd1691 0x23744fe894b0896) (w 0x16342fe8103119e 0x3043f18589140e 0x230c3cd8757018a 0x1d4440388ff00b2))))) (q (q (q (q (w 0x375a061c0c307c2 0x171c37848c38ea2 0xf9412a8589085a 0x1e6c6e6841d081e) (w 0xbfc061874f06f2 0x230c503840b0706 0xe0e3a8879b07ca 0x200440681cf066d)) (q (w 0xcde386801b0186 0x326c6e6880716d9 0x1d3c40188f7066e 0x22b402e851d0a42) (w 0xcde3bb87510122 0xcde19b808d0705 0xe0e29a8b1d1b15 0xebe28c83af0a3d))) (q (q (w 0x203438f81630f11 0x2b4426b82f2885b 0x1bc6091843a8a3f 0x1d3e11a807d0335) (w 0x1c6c40e87af10be 0x1c7c03e87888ea3 0x22062cc88809187 0x21f246ec1d70fd5)) (q (w 0x217c42987f113c2 0x13dc4d448ff903a 0xf742cd85889213 0x9413f874705e6) (w 0x26a425f84fd0612 0x26a425f890e84ff 0x2784392427f84fe 0x1c2c38e87170e1e)))) (q (q (q (w 0x1d8413f41018202 0x8040d680bc84ff 0x61c608836f050a 0x10541798bff083a) (w 0x2f2c5b588cf07ae 0xffc517808f004a 0x1c13f84a9138e 0x13f437783090386)) (q (w 0x2f64d484bf1212 0x1c6ba860d0b61 0x2f413fc6ef0386 0x228c45440bd9212) (w 0x9401643099716 0x3ec2d38878804b 0xa140a082491326 0x2acc2e48d1901ba))) (q (q (w 0x1a9425685610d2a 0xd9c1b485bf0036 0x61c196833b151e 0xf340688079004e) (w 0x2a345b6841d0832 0x284c5bf891f02de 0x2464980f5060e 0x22c2016c415017a)) (q (w 0x30742df849d050e 0x107440388511312 0xeac1c7841516da 0x1d443c2402d805a) (w 0xb4463849d0d5a 0x132c08540fb817a 0x1ab43228a2b044e 0x1e44c643dd893a)))))) (q (q (q (q (q (w 0xca43a643dd87ba 0x1e0c3ba88fd0566 0xb5c14383dd055a 0x1274356866705b2) (w 0xc1c01689e7082a 0x181c07a8a1307c2 0xdd434a43dd81f6 0x250c10d814100ee)) (q (w 0x112c13d803100f2 0x1994450891b0932 0xa5c16c80dd0cba 0x279c0048007050e) (w 0x61c5bf8307005a 0xf8468c8415083a 0x2502018c0f51426 0x2a3c1b386950202))) (q (q (w 0x172c5b680d109ca 0x2634532898900f2 0x1de1f08419050a 0x2a3403b81bd005d) (w 0xf741c788c90062 0x181c07a83071426 0x3ec0168415017a 0x2db446c89fa805f)) (q (w 0x2dfc2d8860710c2 0x23c05e80f5060e 0x9e43164031805e 0x23c01880f5123e) (w 0x3d448f4031805e 0xc44c44077811e 0x1da017c02f00ee 0x105400d802f10a2)))) (q (q (q (w 0x8dc46e883c8063 0xb420a802f10ae 0x303a03bc0310036 0x3194547833d03da) (w 0xf843f5883d00ee 0xc438a877f0c0e 0x3d41838a1316da 0x8dc05e885310a2)) (q (w 0xb420a802f10ae 0x1db43bb402d8036 0xc1c403891f00f2 0x1f8c4008a13079a) (w 0x1054401860707c2 0x3d450980bd1012 0x10742df402d805a 0xb620a802d005f))) (q (q (w 0x292a018c295021d 0x123440640779382 0x42a05ec8030e1a 0x3d450940d1846e) (w 0xd2c369851c81f7 0x26f420b80ce8203 0x1b43698064821f 0x19604689f9067e)) (q (w 0x129214ac5390a39 0x24745c543759946 0x14e620a86b887bb 0x169e60e8a7f16d9) (w 0x16c661b8c351755 0x74a303c74705e5 0xc141c28d1309ae 0x1c5e50184d78096))))) (q (q (q (q (w 0xcf40f3c1e70401 0x22ba3a3c3ab1936 0x27843cd475180f2 0x1b5c34f865b0dca) (w 0x2e84303469f926a 0xcc03d4607860a 0x1ee28d84008067 0x2a6a200c22b0c71)) (q (w 0x1124222832d0896 0x1a841de84408893 0x53c54888a1065a 0x521dec4490222) (w 0x2a0416180af0242 0xb5c0a8814f0132 0x1884300894d133e 0x126c35686a30cce))) (q (q (w 0x5603e823508a2 0x175a1aec35d11bd 0x78c3d544499262 0x146e1d48a8e83c7) (w 0xb3a31cc0f51bad 0x16d43a4476d99d2 0x1eae2da87408f07 0x1cfc507833d126e)) (q (w 0x201e39b84150e92 0x1e0e3a084150f05 0x35bc5ae809b12dd 0x15ac25487df1b0a) (w 0x365c1b28305082a 0x4cc3c189370676 0x1cfc5078737081a 0x1c0454b8d1c8fbf)))) (q (q (q (w 0x221c13f801b0e52 0x1eec39987310e5a 0x1ce439b87430e7e 0xcec1b287df000a) (w 0x283c3c18937067e 0x103439f87370266 0x1cfc39b8133100e 0x14dc505427f881a)) (q (w 0x256c1088c208fbf 0x12403c5370956 0x1d2440388798b66 0x283c29b8565082a) (w 0x1e0c39f840d0782 0xdc459d8878900f 0x1d221b8c73f08ce 0x2ce2458c41510f2))) (q (q (w 0x173445887d1080a 0x103420984150e7e 0x802403c8070f06 0x14644ad8213068a) (w 0x1d2c0fc853b0956 0x1e0c1b8840d100e 0x10543a4827f06f2 0x7e6209873f141e)) (q (w 0x129c15a81f513a9 0x2b04399872f0222 0x234c1f0832d142a 0x10342e685b3000a) (w 0x1cc43a184150e92 0x104c39f846703f2 0x60c0d383208427 0xb34508840b0126)))))))) (q (q (q (q (q (q (q (w 0x275c39680c10276 0x154450a89470bbe 0xd0c1b1836906ce 0x16cc00288d307c2) (w 0x10543a4840d141e 0x1cfc233827f06f2 0x4ee109874b0826 0x22c091815304c5)) (q (w 0x1cbc39482371b86 0x9fc20a87490b66 0x1cc426281f90e86 0x60e399813b0e72) (w 0x158459a84fb1889 0xf042a085df13ae 0x104c49c81830e8a 0x60e206873f141e))) (q (q (w 0x33dc39386f90e01 0x9fc39f81f508b6 0x6c15a81f90e86 0x1d2c09d87390e62) (w 0x2d740a987330306 0x135c43c42138e7e 0x103439f83c10426 0x84e09d84150e92)) (q (w 0x8fc1698c8d1489 0x23841ce87c9056a 0x2b8439386f90e02 0x1d2c10987450a46) (w 0x4ec39c832f0306 0x10543a4873f0e62 0x1eac13f81f90e86 0x155209dc4150e92)))) (q (q (q (w 0x198c2e8898f0b7a 0x120c1c2d705a6 0x113c4a741f997a2 0x22040024213889a) (w 0x9fe23a8b6c84c7 0x12169cb6f0009 0x4ec39d4321864a 0x1c8c03f8838864b)) (q (w 0x1dec527882a86e3 0x113e35e8b5c8827 0x175a22dc46b0889 0xed41c444d786fe) (w 0x162e2c580048d7b 0xade15b824b054d 0x12393cb3b0009 0x12c34a472d9226))) (q (q (w 0xe2c2af89a28e5f 0x29f4002455f89b6 0x2e9c0ed81808f07 0x1c140af870083b7) (w 0x5cc0b187288e03 0xad415347018e02 0x168c51f47ab8246 0xad43d845a39672)) (q (w 0x22064ad8004900f 0x12458c4ab1565 0x15ac12b43e187c2 0x94e129800484af) (w 0x122cec59d0009 0x161c00245a18b42 0x16162c280048b0f 0x122c4c5890009))))) (q (q (q (q (w 0x15ac2d644ab8956 0x12a62b584a88b5b 0x122bfc57f0009 0x15f400245838b06) (w 0xfa62b583e88afb 0x122ccc5990009 0xf64002459f8b3e 0xf7e1ef800487b3)) (q (w 0x121f3c3e70009 0x160400243e587ca 0x166e2cd80048b03 0x255a12ac2550009) (w 0x15ac25848dd8ad6 0x237e4f880048963 0x12257c56b095d 0x1a5400248e19582))) (q (q (w 0x23f655580048d2b 0x12484cacd0009 0x15ac58849139672 0x24c65a38004923b) (w 0x1245cc8b90009 0x164c002493994a2 0x3f607e80048b27 0x124a0c56b15b9)) (q (w 0x2c6c00247d18fa2 0x255e5688004928f 0x124adc9790009 0x2c04002497996e6) (w 0x16ae2b585aa9313 0x124acc9590009 0x2eec00249a39772 0x16462b585909353)))) (q (q (q (w 0x124e3cbdf0009 0x310c00249d598aa 0x27ee636800493e3 0x12505cc6b0009) (w 0xca400241f783ee 0x284e66880048653 0x1233ac6750009 0x1f6c0024a159566)) (q (w 0x28ae2b58d7a8fb7 0x348a517c56b1b21 0x28fc0024a3d8ad6 0x29165298004947f) (w 0x12198c3310009 0x15ac3a94a5195b2 0x183630680048ea7 0x12529cc7b0009))) (q (q (w 0x236c002420b8416 0x12e025800491b7 0x12532cd650009 0x15ac10f48d391a6) (w 0x203e4078004843f 0x99209fc13f0009 0x2f4c00242658ad6 0x1c0e381800494fb)) (q (w 0x1a922d7c56b0b5d 0x1f3c00246a58ad6 0x18b631680048f9f 0x123ddc7bb0009) (w 0x298400249a19342 0x27764ee800494c3 0x124b4c9690009 0x289400246d58daa)))))) (q (q (q (q (q (w 0x9ae1358004944b 0x12195c32b0009 0x14ac00247178e2e 0x120e24180048a57) (w 0x1204ac0950009 0x30c002451f8a3e 0x11e623c80048187 0x1219bc3370009)) (q (w 0x15ac43c47618ec2 0x1cbe39780048ad7 0x122d1c5a30009 0x23340c040059162) (w 0x1f4e3e987f48303 0x1ddc3f186851015 0xcbc2bd48799002 0x196602f86588af7))) (q (q (w 0x177c2ee85410b51 0x12b450a45a98362 0x25342ea45dd8e06 0x2ec09a81449163) (w 0x155c18b85548177 0x23362a38906862f 0x28a483c2e71ae5 0x3142c44a8b820e)) (q (w 0x85c1674a8d818e 0x2a660a984a4952f 0x2a6e11585211291 0x2cfa236c46d0095) (w 0x6bc4d089c7042e 0xf142b74a9d8a86 0x120624085e0878b 0xb1a1e2c5030789)))) (q (q (q (w 0x150c0d783c5165e 0x15041d58564878b 0x1adc24288ba8a87 0x1c4055456f8b7e) (w 0x15bc4de42418482 0x2a8620d85be8adf 0x254218ec31d171d 0x116c3fb4aa3855a)) (q (w 0x198c4c785548fef 0x29a2331cc6f046e 0x4445274aa5871e 0x25cc4ff88129557) (w 0xacc240887293ff 0x130c17582ad056a 0xf1c00942eb8982 0x6c411582350ad2))) (q (q (w 0x130425f81af0356 0x218a009c23710ce 0xbac09183c31592 0x10cc41787ef0116) (w 0x130425f82ef097a 0x2f3c00d80131082 0x6c40d781ab179a 0x4c20a848e8027)) (q (w 0x130c2d989a88027 0x105443784bd0026 0xbae23b82cc8027 0x7d435b8caf1799) (w 0xee44178c2110c6 0x158460e822b048a 0x4c26084bf097a 0x1f145e787ef056a))))) (q (q (q (q (w 0x6c0d881af0356 0x6d40bb863c85df 0x218414e84dd0e7e 0x16cc2db886f173a) (w 0x218c0fa8c1d0456 0x12fc25e801b112a 0x6bc0d881ab179e 0x2a8c177801310a2)) (q (w 0x9e44ea429d85de 0x21ac219848f04f3 0x17644a882cd08ee 0x12f40d8829d0c5a) (w 0x130425f81af0986 0x210214ec7ef05de 0x10cc4d4882f1baa 0xbd42f486430d16))) (q (q (w 0x12f426e84db036a 0x4c42884bf0986 0x6bc0d881ab179e 0x9e2177c29d10ce) (w 0xbbc247862d097e 0x12f4610886303ea 0x6bc00d87ef0982 0x2544175894484f3)) (q (w 0x2fa2175c1af0362 0x248c1bd42ef8896 0x6d417a83990bd2 0x2e8426e84db105e) (w 0x12f442085b710c2 0x6c40d58bcf097e 0x219c0098851035e 0xbac00d81f5053a)))) (q (q (q (w 0x130425e8c2110c6 0x9e613c87ef035e 0x218c00d86b713c1 0x1fbc13c87c5130a) (w 0x6ac5e7881b0966 0x4c42881af0362 0x122c009c29d10ce 0x6be6ee87a88357)) (q (w 0x126a0d8c8f7011a 0x4c3d9427995f6 0x23446c8386853b 0x1ec0fa8d4e85d7) (w 0x4c25785b70fe2 0x22a409181d48787 0x12062db87f083ab 0x18602b80610281))) (q (q (w 0x1f8a175c01305d5 0xeea245c70d008a 0x25cc3f143bb82f6 0x22ac408448f93fe) (w 0x1c5467e849a8967 0x264c08b8436897b 0x54c03089bc897f 0x27cc513853080c3)) (q (w 0xfa402544c1874e 0x15a600986f88987 0x130e17684750985 0xe9653980130749) (w 0x240a179c01305e5 0x4c44d462d8026 0x1ade00988ba8d17 0x252a37cc0131405))))))) (q (q (q (q (q (q (w 0x4c099473f8026 0x1ece0098a0e8267 0x23423f7c01314a9 0x4c1e0481b8026) (w 0x20be00988d48783 0x42420c0131225 0x4c00740118026 0x2e009800a801f)) (q (w 0x19f2428c01316d9 0x4c557467d8026 0x218e0098b5c90c3 0x2d6207ec01301f9) (w 0x4c5b548678026 0x1406009850090d7 0x2e323e8c0130fa1 0x4c597486f8026))) (q (q (w 0x226e0098b4e90e7 0x243a455c013123d 0x4c27848bb8026 0x23460098b9489e3) (w 0x2e8a46ac013139d 0x4c4e049038026 0x74e00981d2921f 0x2802489c0131419)) (q (w 0x4c505491f8026 0xca600983289247 0x327a4a2c0131661 0x4c4aa494b8026) (w 0x1c26009870892a3 0x294a480c0131201 0x4c1ed49558026 0x82e009820a87b7)))) (q (q (q (w 0x24ea1ffc01307fd 0x4c61c493b8026 0x2166009885892e7 0x33c24c2c0131995) (w 0x4c23349c18026 0x273e0098c3288cf 0x2c824f9c0131525 0x4c1cb49ff8026)) (q (w 0xa8e00982a2872f 0x621d0c0130741 0x4c14940198026 0x99600982648527) (w 0x351a1f5c01307d5 0x4c46c4a018026 0xec600983b091b3 0x30da443c013110d))) (q (q (w 0x4c3134a038026 0x22d600988b48c4f 0x25a2446c0131119 0x4c43449698026) (w 0x1b7600986dc90d3 0x107a01ac0130069 0x4c4fb441f8026 0x10fe009843e93ef)) (q (w 0x25fa135c01304d5 0x4c38b497f8026 0x282e0098a2c8e2f 0x16c228fc0130a3d) (w 0x4c03b45b18026 0xdd6009837480ef 0x1ea23cc01308f1 0x4c2fe407b8026))))) (q (q (q (q (w 0x113e009844e8bfb 0x9fa0c0c0130301 0x4c0ed427f8026 0x168e00985a283b7) (w 0x11a230dc0130c35 0xdac17840138026 0x11a625682d285e3 0x6ea506c33f10a1)) (q (w 0x7342f686330996 0x15640c4801d015e 0x89c0a8814f0132 0x19143108601131e) (w 0x8e424686ad0d4e 0x12360fa87e4839b 0xb7431f89db0a2a 0x23cc3f2463385c2))) (q (q (w 0x2a1c42846338c66 0x12ac539851e941f 0x5d60ba8900944f 0x1bc616f82dd0de1) (w 0x240625584ed0a3d 0x5d61a3830502e9 0x72e16f82dd0395 0x20624d7c599135d)) (q (w 0x58c0b3870f083e 0x107e3fe8779021e 0x349a516c51b0f65 0x2054095808b021e) (w 0x44419d865b0ef2 0x27f450488d3106e 0x1f2c1f087b30026 0x2d82529c3e10aa2)))) (q (q (q (w 0x1f943ac81f50566 0x1ff4088812d021e 0x1a544134a55903e 0x2a1e2da881c94e7) (w 0x1054549c5b51049 0x294e5298aa3903a 0x1de2237c46f0cf9 0x1a841cc87fd117e)) (q (w 0x294c40c889912be 0x226641082db05ba 0x1e4557ca33029d 0x1de40b386f90ee6) (w 0x233c4f1844b0222 0xf8452988190ffa 0x29523b9c899102a 0xd2446f87cb046e))) (q (q (w 0x1dcc51280fb0cb6 0x20841f08899102a 0x1be44fc47738ffa 0xf841a4897111be) (w 0x2a5404587ca9133 0x59c16e82db0222 0x294c40c87fd0ef2 0x38434b87ca92e3)) (q (w 0x1de40b389711246 0x20643fe82dd05b6 0x25c644c881514a6 0xd0440e88511525) (w 0x240646987731202 0xda438789c10149 0x25e4373802306c6 0x102c40a835105a6)))))) (q (q (q (q (q (w 0x154407a80fb095a 0x25c452988190ec2 0x44446987730ef2 0xda648083e1088a) (w 0x102c314836309a5 0x3cc198882306a2 0x24041b4865b144a 0x25c41f0877311a6)) (q (w 0x1d64200831e86a3 0x1ff4105812b0fca 0x112c3b98a531032 0x247c23a812e86d3) (w 0xf8432d80f51246 0xd441b4835112e2 0xb7c16e827886a3 0x2c007865a84f3))) (q (q (w 0x1d644ee82c70022 0x112c2288453104e 0x2064387817904f2 0x205c3fe83c113fe) (w 0x24c21b4c38f06a2 0x1d644ee82c7186a 0x112c2288453104e 0x1de2200c351102e)) (q (w 0x1ff4200827902ce 0x1f2a13cc351102e 0x1a1c4ed8515091a 0xb8416e82db06f6) (w 0x2d32200c351102e 0x280465d44d388a2 0x12ac5358a131396 0x24060e181f88ee7)))) (q (q (q (w 0x268c12a86f70cb6 0x88434d8841132e 0x14dc5d883690e4e 0x147c513895714d6) (w 0x1f92110c3510956 0x1b1453b87790de2 0x205c17082dd0a2a 0x1234110881f06a2)) (q (w 0x886110881f0f96 0x100427083051029 0xf021b4c4fb037e 0xda440f4401881a) (w 0x20641c7895704f2 0x5e453342798802 0x243c4ff88150e1e 0x1ff416e82db04f2))) (q (q (w 0x5e62008819071e 0x1de40fa86c30de1 0xb8416e87e504f3 0xda63e58351102e) (w 0x8840bc8773103e 0x16645bc885082f3 0x1a842b784988443 0x88422584351252)) (q (w 0xb7c16e85b5104a 0x5e440e8351102e 0x59c1fa44019032 0x72c49486a10ffa) (w 0x209c3bc8351102e 0x20920e5c8190802 0x5e45514401882a 0x107c18a41798396))))) (q (q (q (q (w 0x58c38741cb8ef2 0x29ca0b1c779062a 0x206438783cb158a 0x22341c7813311b2) (w 0xd4440b87fd0712 0xf2e40a87e502f2 0xb7c16e80790395 0x72e3f28351102e)) (q (w 0xf2c20fc33d10a1 0x72e20788150396 0xb740e58279103d 0xd4440b87e505c2) (w 0x27d454341cb8f96 0x20541b4881f0696 0x58a13cc1cb104a 0xb7413c8079011a))) (q (q (w 0xd4440b87fd05be 0x1cd20b1c8150fca 0x59c0af8819082e 0x1ff416f82dd062a) (w 0x1de43f28351102e 0x35d4172427980f2 0x16d440e83051176 0x72c412816304f2)) (q (w 0x1f2a0b1c179102a 0x1bc434c86890702 0x58c3f28351102e 0x58e3bc82dd05b6) (w 0x20720bcc2b31b71 0x22ea0e5c1630b6e 0xc5413cc0e100f2 0x59c16f82dd03aa)))) (q (q (q (w 0x72c40c87fd0ef2 0x40c45a865a85c3 0xb44fa8613126e 0x72c0b185b3104a) (w 0x40e1708817068e 0x4442258d7716a1 0x38420389e3119e 0x1ff43bc81670206)) (q (w 0x205c1a381cb1032 0x1112081c7e505c2 0xd34170c3410fde 0xd4620c895110d6) (w 0x44408a88170eb2 0x16cc54a8315104a 0x1f9408188150116 0x58c16f82dd05b6))) (q (q (w 0x20643fe877902ce 0xda637c89368207 0x7543f243cb888e 0xc1432d889b102e) (w 0xb74070840701e6 0x1ff43bc816705be 0x12a40e586ef1032 0x18ca0eac1630206)) (q (w 0x209216fc7fd046e 0xb7c4108a1d0b66 0x72c40f88bb00f2 0x40c0ea81630952) (w 0x6d46598bee83ab 0x20842fd8bab0a42 0xb7c412864513b6 0x22c2d9868d0d0e))))))))) (q (q (q (q (q (q (q (q (w 0x12a40ea88150702 0xb7416d8103103e 0x1f2c0e5877902c6 0x58c2d984008207) (w 0x103441741038206 0x261449b4163860a 0x2ec428f41cb876a 0x262216dc4ab03ab)) (q (w 0x24e4201850905ce 0x8541298a150cea 0x12ac16d80630b26 0x7760fc88b903ba) (w 0x161a16ec4ab05c9 0xb7e255827d0b8a 0x9f43b989971345 0x12ac16f82dd0666))) (q (q (w 0x7540ee88b903f2 0x14ec28f41d58956 0x7e620281d483bb 0x9f6180833d05e5) (w 0x7e42ef896b0b15 0x164c031827d0e4e 0x75425581dd1212 0x105442041dd85b6)) (q (w 0x7560ee81d5080a 0x29f412981bf0429 0x255c0ea41dd8956 0x214090814e83ab) (w 0x40c0718c3a810b 0x9f62db880883f3 0x1592110c04b0441 0x14ec42842db93fe)))) (q (q (q (w 0x13fc14d85ae85bb 0xb7e27f81bf14fa 0xb7c5e7853f10a1 0x154c27742dd85ba) (w 0x8bc1198acb0eee 0x1a9c4af898f0aae 0x16fc150849d0d42 0x203449b87ff1432)) (q (w 0x200c29b836706da 0x96420a8851083a 0x16ec290879905ba 0x19da117c7c9098a) (w 0x2bc00f8313009e 0x2c6447c80e7149e 0x7e08183990116 0x860108217048d))) (q (q (w 0x53a027caed0299 0xd0417940af9166 0x70c18e83d712a2 0xf5c17940e78aa2) (w 0x111c56d812e85bb 0x102c17f878285bf 0x21cc2ef430187ca 0x10061a388de8667)) (q (w 0x53221ac3b902dd 0x5743bb448d86fe 0x14fe38087330e1a 0x173a2a9c1230919) (w 0x155e22883f5122e 0x1c922b7c0f30c25 0x5840ae885d0ad2 0x1eca0aec78f1b66))))) (q (q (q (q (w 0x267a0b0c3e113fa 0xc2c480417382e6 0x17ee52281928b9f 0x2ec429d8593068a) (w 0xd162e784ab0a3e 0xf94319c9471081 0xebc2dc465b8956 0x1ae43258991176a)) (q (w 0x36940f48977014a 0x268c00782cf03ba 0x6c25589c903aa 0x23944a141dd9786) (w 0x1aa4045822903d3 0x9d44bb8659091e 0x161c0da858d1476 0x7740d48253183e))) (q (q (w 0x298400d85371786 0x164c1b68a6f00aa 0x64c02f806303fe 0x7b417685cf0cb6) (w 0x754255851f1762 0x2a9c50a800e80c7 0x147c5d881ff0956 0x17ec1a280630956)) (q (w 0x12ac28f8bb10b9e 0x248c39082d280c7 0x147c5d8806313e2 0x532031c4ab0b9e) (w 0x64e081815119d6 0x1d120eec3291115 0xe0c58741ff883a 0xe0e17a8a668653)))) (q (q (q (w 0xebe2d185a1147d 0x652194c32912fd 0x168e2db82d3148a 0x53a1a9c35313e9) (w 0x1e240ac8d010c2e 0xd8429745fb9116 0x1edc2fd81391502 0x18644a686151a02)) (q (w 0x1d9c4458a4303a2 0x53c450865d0c9a 0x19342fd820d0f12 0x1e240a788a10cba) (w 0x8364db801a8273 0xd8653a8d8d0129 0x2d242c685710b11 0x112c44588c5057a))) (q (q (w 0x21441a082df11aa 0x30400683611462 0x56c3fa80c7018a 0x1e24095876710ae) (w 0xaa40e881f0857b 0x17dc2a482d7155a 0x168a0f8c1030cce 0x340048877095a)) (q (w 0x2d619680b485bf 0x1ab424c8d5f11aa 0x39440687d303e2 0x44443287b7015a) (w 0x1d9c0ad87f5018e 0xa8a0f8c7890256 0x112c6af845f0cd6 0xe541c886a10932)))))) (q (q (q (q (q (w 0x7c40a68a691142 0xbd416f89ab106a 0x2b443f840b1462 0x30408888650f6e) (w 0x4ac3b3815b018e 0x8320adc1030f12 0x1fd43b385d71356 0xaf40ad41f18f12)) (q (w 0x27c28a415b8926 0x234c253801b065a 0x27f443f85b3148a 0x119c20a87b31112) (w 0x31c518815b10ae 0x4ac0f8861913b6 0x1e41c689b682b7 0x14542eb84d9065a))) (q (q (w 0xa1c4e985f5050a 0xaa404b86530caa 0x236c43f809f094e 0x3140608111012a) (w 0x1f4c3b387f50f12 0x6c095880d02b2 0x36340ad81fe818b 0x4ac40681590182)) (q (w 0x105415e40c1818a 0x16dc19884ad14ea 0xd1c46a40c590ee 0x304062415b8602) (w 0xf8c2c7886e8183 0x3322060c0c1001a 0x17dc16b82d503a2 0x8ac4dc40c58cce)))) (q (q (q (w 0x7fe5df813883e3 0x27ca106c2ad0549 0x2f6c43f42bd884e 0xaf41ba42df906a) (w 0x12941d487b2857b 0xe3c16f4301939e 0x11b43c184a503aa 0x59430e86890b1e)) (q (w 0x16e42b4871f00fe 0x211c0068301106a 0x59640687890182 0x2ba16fc3f70035) (w 0xc0600d89e700fa 0x1e2406082870b72 0x5fc38f880d02a6 0xa44180436182ca))) (q (q (w 0x16e438f87451112 0x772180c0c10f12 0xc0416f82ad056a 0x1e2406087f50b72) (w 0x1c7c406817d02a6 0x5961b0816502fe 0x77640682b50fe9 0x2ba0bec17d0579)) (q (w 0x1e2400d89e71186 0x178c29c8032857b 0x17ac44485ff03e6 0x187415888351322) (w 0x58c130828d0522 0x24415e8c7d07ee 0x2b4004801b13ce 0x203442388650f6e))))) (q (q (q (q (w 0x3043c485b90fea 0x40c006871f0e8a 0xce2b481651b1e 0x59401984291b19) (w 0x1d144a5842c8067 0x20343c4803302be 0x1ecc23e84a48067 0xaf620a8d8c82cb)) (q (w 0xc061978b1f1859 0x18840a6808503f1 0x1ac40d983010d8e 0xf5434886930d5e) (w 0x285c21d845708b2 0x1d9c3db80ad15ca 0x354c3a287891a06 0x21fc19784c50066))) (q (q (w 0x30442382bd03aa 0x1d9c42380cd106a 0xcc6a980c10f12 0x3cc3c14033906a) (w 0xaf420b8033019b 0x1eec20a8a748067 0x21fa019c2bd0066 0x1eec03188351b86)) (q (w 0x20340b380c1108e 0x131401988570f12 0x2406d87f50036 0x3a6074803310ae) (w 0x3a20eec1dd1115 0x165c15340e9883a 0x297c35683ef0bee 0x77422883f51b8e)))) (q (q (q (w 0x16ec3fa872d1116 0x9540608847015a 0x215c3c4880d02ce 0x134a056c3e50066) (w 0x3654528888b03ba 0xf9407980ad1112 0x59c12a80c1108e 0xcc42b8789101a)) (q (w 0x40c2f6403381d2 0x3a608185ee815b 0x19c20eec1030cdd 0x40c4a742bd8206) (w 0xdd6081867286c3 0x179a1c6c1030bc5 0x40c13343d58206 0xfbe0818a8884cf))) (q (q (w 0x26c2213c10313d9 0x40c60044298206 0x115e0818c828877 0x321a0ccc1030331) (w 0x40c4f044598206 0x11f60818cb488db 0xd7a252c1031929 0x40c684435f8206)) (q (w 0x66e081819a89b3 0x1dc2089c1030225 0x40c00a45158206 0x14be081874e802b) (w 0x732109c1030425 0x22840a741038206 0x14e632e8111039b 0x272282c0130a09))))))) (q (q (q (q (q (q (w 0x1a9452b409d8a9e 0x200c03e81028a93 0xb5a081c70d0eee 0xe9c38545979a1e) (w 0x1fec08c87f28b47 0x202a08cc7e30fea 0x178e3c3871d07ee 0xc1414e83f31135)) (q (w 0x1c1411a81c8853b 0x27da0e4c01b0eee 0x6a2f3c349140a 0x1e144c385ed821a) (w 0x1c6c43e82b50bce 0x22642db87f11012 0x1dfa14ec29d1196 0x179e401871507ee))) (q (q (w 0x17be5b089f50785 0x22641a487770eea 0x1c2a2fdc0590222 0x22641a483f70bde) (w 0x192c2fd80590222 0x21f411b8a848bdf 0x27d46c783c30fe2 0x16408883490b6e)) (q (w 0x17ee00d829d1132 0x17ec2db89f51011 0x43c02c88990692 0x11420a878c8bf7) (w 0x17fe38287750b66 0x35f43fc84b90ed5 0x226420a88dd0b66 0x26e41e583c28973)))) (q (q (q (w 0x12e424588990692 0x23400d864b0bfe 0x43c14e889900f2 0x234214ec48f0bf6) (w 0xa762fd829d0692 0xbfc1c2c3230709 0xa7614e834913ee 0x79439f893b0709)) (q (w 0xe1614e8349088e 0x1cfc17f83230715 0x17bc081880c8787 0x23640998849055a) (w 0x2274446838f121e 0x11041eb810f13f2 0xa741a480430786 0xe1402c812d0036))) (q (q (w 0x40c6478da68207 0xa7656d8103032e 0x182a1a4c3e10889 0x59c40943858072) (w 0xf2e3c783c390ba 0xf0c0ae84170e95 0x160c2a8415d8f1e 0x1ab445f43c3895a)) (q (w 0x1c9460b852f0917 0xc5225cc7c310e2 0xcb447e8583879a 0x327428e87c5109a) (w 0x25822f7c53703d6 0x2a522fdc3cd07c2 0x1f822ffc9671ad6 0x21f44b2860b8616))))) (q (q (q (q (w 0x2fdc10085ee8c2b 0x22c25c85fb077e 0x21743a581770f1e 0x1074428840f0036) (w 0x3d420587fb082a 0xb441d80071026 0x18a42b6844082ef 0x57404585fb0bfe)) (q (w 0x214441d82f10f1e 0x1612178c2f5005a 0x57404585fb0b8a 0xbc4016883b0f1e) (w 0x153c30a84c5095a 0x7ac3e242f182ee 0x217425c83bf17ee 0x5dc202841511fa))) (q (q (w 0x204c00d878f02ba 0x5de016840f10a2 0x5de0bb82f10035 0xeac29b81010e8d) (w 0x132427482268203 0xbc66d085590996 0xefe0e88205158d 0xa9a25cc0f51155)) (q (w 0x1d12026c2a5009a 0x59c0af88571296 0x20343c48159085a 0x59e50d880a82b3) (w 0x191414382d90446 0x132c35685cb0cce 0x10b6085849d09ca 0x522264c38d0bd5)))) (q (q (q (w 0x852274c0710596 0xe641de456d986a 0x114448c88ec8b0b 0x17be48385fc8bd7) (w 0x16a22fdc6a11825 0x84a2d4c2c910e6 0x292441a45fd8746 0x2c5230ac22b046e)) (q (w 0x90c1fd46178952 0xb6407c80988c97 0x3e655f801a8133 0x8dc0cd86ad1825) (w 0x14bc356464d8116 0xa5c14d8d5a8cb3 0x73e0e78800852f 0x42302c3d50c09))) (q (q (w 0x2542008c0d309d2 0xdbc05044e98686 0xe7421840a18152 0x196e25688e08153) (w 0x43c0a98c090f65 0x23dc1c286b68cd7 0x54c469866b0b7e 0x2a8443543858ec2)) (q (w 0xe160878385139e 0x26f424bc49710d5 0x19ae54c80130b7e 0x1074337c5b301ed) (w 0x19ac2df83850ce3 0x19ae6b38852870b 0x90412180310015 0x54c01c80ab01de)))))) (q (q (q (q (q (w 0x23dc4de86b700e6 0x16d43354241882e 0x85c1238b430ce7 0x2ac01480070176) (w 0x26f403981530146 0x130c12087cd11ee 0x3dc1c28009162e 0x28c04780ab083a)) (q (w 0x1adc03981530072 0xa620b88f7137a 0x33c055c5690a7d 0xa4120c5bf042f) (w 0xe1620b88f68053 0x15a406744c38a7e 0x130c01c86758b7e 0x85e20b82168cef))) (q (q (w 0x107407b830b0ce5 0x16fa339c2170b7e 0x3da348c2170d7e 0x85c2df841d0b6a) (w 0x315c1978de48d27 0x142426f84a70a1e 0x2840d38079004e 0x3642918a97059e)) (q (w 0x4d403181411bd6 0x19dc1c7815307d2 0xdbc20e8323137a 0x27fc0ac88d91a7a) (w 0x1c0ae88f70822 0xdb42ec86930cd6 0x1a4400480290df2 0x16fc07786b70ce6)))) (q (q (q (w 0x16cc4694027842e 0x3dc37c80270143 0x16fc208868b083a 0xa12013c2170052) (w 0x85c2df80ef0382 0x19ac185840b0b02 0x4d40a081090b6a 0x16b416588d30016)) (q (w 0x54c01382731476 0x3bc4de8009000e 0x1a2c20e80f70df2 0x16fc20886b706de) (w 0x2ea004c029042e 0x1a2c1b780090142 0x107420886b701ee 0x85c2df89bd0df2))) (q (q (w 0x260a980070052 0x2e1f1812b0885 0x240058be1035d 0x26f42df8497137a) (w 0x4ac3fb815c804f 0x1ada014c9bd07c6 0xa40d780a18686 0xa601385bf0012)) (q (w 0x86a050c0a10b7d 0x26ec24b814304d2 0x2840d780d307c6 0x26f42df800902a6) (w 0x4ac0d740a18b9a 0x9c01480a1025a 0x105c013c009137a 0x202014c0270156))))) (q (q (q (q (w 0x9c01480cf0302 0xa646c8388804f 0x28c05381e1007d 0x28651882f2807f) (w 0xdac1b7842307d1 0xb2400740a785da 0x7d4106400f8596 0xa1400d89130492)) (q (w 0x244a055c299037e 0x5a44de80ab001e 0x240d785bf01e2 0x2c142de85d0801f) (w 0xf2c15a81590a46 0x277400840cf81ee 0x1b4406780ab001e 0x257c2d985f7129a))) (q (q (w 0x54c1bd868d0d0e 0x33840b489bd071e 0x1be417a8d3d004e 0x3dc47b841113fe) (w 0xc6c004830d083a 0x3e10b85bf01e2 0x3c6f585b300c5 0x16fc078841d01ee)) (q (w 0xc6c004830d042e 0x29c06383e8801f 0x33e4ec801a814f 0x148c2fc86610246) (w 0x33840318deb065e 0x16d433583cb079a 0x3dc1e582b502b2 0x297206cc5bf083a)))) (q (q (q (w 0x206a077c5bf083a 0x36407785d90afa 0x26f40a9840b014e 0x27fc37c841d0836) (w 0x1adc1b6841111ee 0x5a401380f10b7e 0x85c2df800f1a7a 0x29e4408dea801f)) (q (w 0x17dc05582730021 0x11443468a8d0796 0x2546f5870706f6 0x2417a830d11ba) (w 0x33840b488f7071e 0x1ddc01388031a7a 0x107420d80eb001e 0xdbc37c81490282))) (q (q (w 0x16fc06981530d6e 0x31c2058217137a 0x1adc37c836f0282 0x16fc0a980eb01a6) (w 0x2372008c217137a 0x19aa055c5bf083a 0x2f1c2da8431014e 0x17c35d822b0036)) (q (w 0x23a44bb810712a6 0x33840b485bf02a6 0x23dc4de80691a7a 0xaa40fa87c8814f) (w 0x376434e80c78bee 0x2ae206cc7d11bd6 0xab406d80d9079a 0x5a41c780ab014e)))))))) (q (q (q (q (q (q (q (w 0x1ddc01381cf1006 0x440d7800f13fe 0x1be420d88f70012 0x1adc1b6841d01ee) (w 0x1a32055c2170b7e 0xab46f5837b018e 0x33840b480a70b26 0x3dc3bb81cf1a7a)) (q (w 0x2ac17a830d11ba 0x1a2c35b86f906da 0x16fc1c7841b083a 0x440d7800f004e) (w 0x16fc2088009042e 0xeb435b400f842e 0x4600785bf11ee 0xf64053c59b0b11))) (q (q (w 0x14fc0be80808157 0x3e0078011076e 0x130c33a841714b9 0x4420a802e8023) (w 0xda4338804a8023 0x9c4f982f306ca 0x33a017c0110822 0x20619783770a42)) (q (w 0x3404a8deb06aa 0x16cc69e8ce10222 0x26ac156816901ee 0x5040a48417083a) (w 0x106c179802f00e6 0x1044007802702a6 0x43c1c280d30022 0x5244a98a8a805f)))) (q (q (q (w 0x23dc4de815312ee 0xda42d9804a812b 0x44007809503a6 0x107407b80270836) (w 0x2401781af00d2 0x25620b88f7137a 0x37ac290822b02e1 0x12c3ed8377008e)) (q (w 0x254c69e801b0b66 0x1e40d8805d00b6 0x33840b48011001e 0x104420d82f3004e) (w 0x6bc034841d01ee 0x23dc4de8009005e 0x4440404047882e 0x18c1dd80611bd6))) (q (q (w 0x26f40348ce10096 0x41c2d98d3d11ee 0x11c30380a3020a 0x3dc0348095055a) (w 0x23dc0b481af05e6 0x104420d841d137a 0x240a9802f082e 0x44262800f004e)) (q (w 0x14ec34a40098482 0x462a082f2801f 0x102a013c9ad0d9d 0xf841de402f9206) (w 0x1761f78abe808f 0x1863108cef0035 0x156c07c83f10579 0x2ab416c80ff0932))))) (q (q (q (q (w 0x1a632e86090d42 0x1d7a040c3dd07e9 0x12ac194409588ee 0x31e22584988147) (w 0x1222067c3f305e5 0x22dc41e40d3855a 0x364542885c81b3 0x3be06086d681d7)) (q (w 0x3fe0c581890451 0x21ac24d803d1a2d 0x1ffa082c17b0896 0x89a083c80119b6) (w 0x306a084c2290fba 0x1fe43b584531466 0x26f42d9884b10b6 0x21542298a32821f))) (q (q (w 0x24bc18780010eca 0x1874320861913b6 0x852000c9bd1286 0xf34535832d075e) (w 0x28c4c984bf0872 0x45c26280010956 0x250c30c89630036 0x3e416b4001937a)) (q (w 0x5e412d8463057a 0x28cc536845f0566 0x1fa4400875d09ea 0x3fc000883f107a) (w 0x24bc320865d0d42 0x250c30c861d1142 0x26f41bc801b0116 0xbd454a40f9821e)))) (q (q (q (w 0x4d64038890821f 0x25142d581a90489 0x14d42c8861b0bb6 0xb5c3118c288283) (w 0x50415682c90596 0x34842bd86848287 0x6c3fc81231106 0x54c0a1813482a7)) (q (w 0x24bc4b189db0cba 0x22c66d86191142 0x216c07b87f90036 0x3e42d988dd1096) (w 0xb1c4eb8c34826b 0x66c4ed84c682b3 0xbd41c0868d0d0e 0x29ac27d84a71686))) (q (q (w 0xcbc4ee82c706e6 0x1fb43ca87f30096 0x22c07c81cf0246 0x4d41bc80a30036) (w 0xdcc17a888e82bb 0x27741638a95071e 0x1fcc025832f17b6 0x187434483790146)) (q (w 0x90c38e4171829e 0x13bc1c7839b07f6 0x311c27d8b4305ea 0x215402589dd058e) (w 0x187434481711b86 0x1314051815d029e 0x22c09a80f906f2 0x27bc35b415d8036)))))) (q (q (q (q (q (w 0x18c3f981370e16 0x1a3c02582ad01e2 0x35ac3fc8451169a 0x44406c81cf0246) (w 0x3c4347417186f2 0x1f8c3fc87fb00c6 0xcac448417d8fd6 0xa4403441819022)) (q (w 0x29b419588710e96 0xfd440940698d42 0x18c07080f100d2 0xc92034c6a10302) (w 0x18c24380f10522 0x1a4401885b10ba 0x1a6045837902fa 0x5f63f58a590fe5))) (q (q (w 0x202c4418d3f0f71 0x23ac0be8dc310aa 0x258c32080ff00d2 0x53c30c861d1142) (w 0x6c045815d02e2 0x4d407c8379098a 0xab40f840698012 0x1ce20aec5df0ac6)) (q (w 0x104433382ad1442 0x144417986c70906 0xc0c0ae85210a82 0x29ac0458b43094e) (w 0x356c00d81f509f6 0x28c4ee82c7108a 0x28820aec3790096 0x364c39c88a10cba)))) (q (q (q (w 0xaa20b8c0e101e2 0x364c4da801d094a 0x197445088bd0c9e 0x29b41b08d3914f6) (w 0x8c411680c50d5a 0x18c42281f51372 0x118400d808b02e2 0x213415a8b4d08ba)) (q (w 0x20fc3d1837902ba 0x3384400884b0fd2 0x3e409a8069107a 0x3e62d987f880d3) (w 0x54c29a82651281 0x1864497896313b6 0x16cc227801b19b6 0x4d607c806906f2))) (q (q (w 0x25342b483ed0ed5 0x18646be892f12c6 0xad400d8cdb021a 0x48c2d988dd1122) (w 0x2403480f9026a 0x25b44eb8a10821b 0x1ecc57e85410ad2 0x218c206852b0946)) (q (w 0x44c18882fc826b 0x1974072838117b6 0x5cc11a8b370d1a 0x1cc447d870b0a5e) (w 0x342c3aa83eb0ad2 0x4d43fd801b0116 0x1f8c3f9832f0096 0xde426287ed0f2a))))) (q (q (q (q (w 0x54e034810d03aa 0x121c14884170275 0x220c025813511d6 0x6c0458dc31016) (w 0x7541bc84c502a6 0x4360048069021a 0x16540af83eb0e71 0x15a438941539002)) (q (w 0x22c0fa892b19ee 0x4d442682b50036 0x20043f483790096 0x16cc0ea884502a6) (w 0x1a608680691096 0x28cc2eb82791151 0x337c6be410d88a6 0xb2416583f71852))) (q (q (w 0x4343b58141055a 0x2044091801b10b6 0x21820a0c0f90b66 0x1a451e8141043e) (w 0x54e0348a3c8283 0x1534039809b0175 0x2aa46b78d130abe 0x2d8205dc3b9060a)) (q (w 0x2ec6b782ad0456 0x1dac68e8d7d0772 0x216c4418d21021a 0x48c00d84a90b66) (w 0x54c53580f911ba 0x296a05dc1410952 0x2e441828d6f0136 0x1da4086c3b502c6)))) (q (q (q (w 0x50425481530176 0x50648d8d108177 0x6c0aec7b107ea 0x1fe44488123056a) (w 0x57e2d988dd10b6 0x54c0e580bb8176 0x434689886682e3 0x2ec086c3b5081a)) (q (w 0x2ee0a981710952 0x54e16389dd1869 0x1e2c2298c151a21 0x1ffc05d80010eb6) (w 0x20ac00d89110fce 0xab40a0400180d2 0xe3c4898413093a 0x192c62641419056))) (q (q (w 0x416389dd0282 0x1c4402581351222 0x20cc00d87ff1a3a 0x1a405d87e70146) (w 0x28e27d8b428003 0x5c616389dd06e5 0x297c51a83cd159d 0x5c408b80410eaa)) (q (w 0xc1409a87eb0146 0x10600080bb0e2e 0x1ea462c831f0dc1 0x35bc57e808f0456) (w 0xc1455487d70716 0x9ac10e88d682e3 0x5ce1d5890f1226 0x54c0bec1911721))))))) (q (q (q (q (w 0xe2c0b88afd011e 0x4d40b98aa90fae 0xf4c3dd8717144e 0x1e6a09ac3050146) (w 0x1f5c1c58afd011e 0x289c09a81731552 0x1eec1e980a30e2e 0x13cc5694153860a)) (q (w 0x405d815282e3 0x26cc5a640018082 0xa4404b40419076 0x20cc3ad813b03ea) (w 0x20ac0ea8569082e 0x6c1fb87110082 0x1ffc41d82b51072 0x2ec03487e71222))) (q (q (w 0x15343cb40418002 0x9120b9c3b9086a 0xf0c14281e3053e 0x1f5c4b78a5b1aea) (w 0xed408684171ade 0x14bc35683f50fd6 0x1eec00d81730e16 0x1f8c3ca87ed060a)) (q (w 0x40208a270ff6 0x160c55c41738176 0xb9c176832d00f2 0xc1455489370716) (w 0x29a45c181d68313 0x243c1ec8a5701c2 0x48c0c4838f0772 0xa7c1e182848317)))) (q (q (q (w 0x26c12280911aea 0x35bc3eb8d2b03c6 0x58c086841710c6 0x1eec1828a27076a) (w 0x1944401409b8e2e 0x62c1dc88130e1a 0x289c00d809b0312 0x5cc05d80010082)) (q (w 0x1062d9884a8003 0x20a43f481530002 0x279205dc0690002 0x1e43d289b9086a) (w 0x43600d838b0fae 0xee424e86590e25 0x26c41e810d071e 0x20fc3d183050f76))) (q (w 0x6c0fa801b1002 0xad40208a27108a 0x1a441480bb109a 0x2400088010fd2) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117025214242963487),(1,2312457168329683110406533138440232),(2,1121525515335147634),(4,33),(5,990912328102027411),(7,9335174026811630264434),(8,1139543212782420168),(9,15101305051),(10,170157800778035604002375252347094693044241),(12,1139534413400637597),(13,46),(15,2292172283452076112097323186913311),(16,4868293348386008226625727820341388),(18,114363102060679),(19,4746638510286148389512017812389914),(20,954876934013198478),(21,14094229639),(22,16711803015),(23,113812742258830),(24,6678442016945168629896),(25,1080944732324888602),(26,132506923630817),(27,1085494515131949201),(29,1121528813870252205),(31,515043508537341656271311437958),(32,136354072518746),(34,76171182081769100989030417),(35,542252195171884259039995224078),(37,121510666289266),(38,1414163272303001611),(39,19647258430245742634549270),(46,16617195807533303664053200469329403910),(48,1950102071508459542),(49,129208119640178),(50,936862535705043083),(51,8264843959343528419342),(53,53199119357152700186869899),(58,1139523417747366029),(59,614091105900292572029103235270),(61,129207784661199),(64,37782510941170765541081120),(66,10551947481160811274251),(68,10551893412126692392967),(74,9335061429124296605724),(75,19647221536763092773609498),(76,53174636844898881271768737781144231950),(77,74962293187205760447799410),(78,1035901589695373409),(79,1080992560945946667),(80,116562327077014),(81,132506654916777),(83,1121513419297931378),(84,2292177231887023076820097089806350),(85,136903493304434),(86,1823976541990764550),(87,19647110820264355939172366),(90,7489733916781694935066),(91,76171477229674284435521568),(94,12987588814957059768352),(96,131956093378672),(97,1058466318552809536),(98,8782565638935674197615564604915744),(99,193528878342176),(100,60486364449180741304786930597185806368),(102,126457662824562),(103,14161641672),(104,34155991763773754454695968),(105,1441255792191217696),(106,1117019161760940129),(107,73751411801025943633633427),(108,1008926169741123611),(109,1117024664419352673),(115,8671010166564472438919),(116,1841990940500246534),(117,41875225666746941717083905890684502047),(119,1080984316354281584),(123,136354475212833),(124,16643940410),(125,14094557319),(126,139104932814962),(127,166029410197518),(128,132506923425997),(129,14698537099),(130,58490514769329641162957576696148795424),(131,708167596528753335715554918431),(132,91282754871937933362118670),(133,4169432588351288246304),(135,60146974444675414242836494),(137,1022662088029581465168818470943),(139,119857236664347),(140,623994323982499126950670753824),(146,4543725271080200331882919317602444),(147,76171514199766513923891408),(148,297137347494716231541116469282),(152,14631010459),(153,123709286916303),(154,626470506182411861086416937019),(155,37782879903088132489469969),(156,41875550031800872488483635652976656398),(157,15100739608),(158,62871116281940435107168392),(159,76473745654662473360932978),(160,42041379143970381433741812689201791002),(161,435603471524802271035064904095002113089568),(165,1558361475654434842),(170,827016490425324027076103684110),(171,15101165688),(172,76473450484243144698560669),(173,5132031531063651993603050761773170),(174,170160293080527696185980710040078572052506),(175,76171477229651742500847647),(176,129207717552242),(177,127008694198414),(178,139103322112160),(179,128647155802155),(180,15032860705),(181,528181378281776867204016186337521666637856),(182,1085492319867273425),(183,114363102011527),(184,8634071641874446803142),(186,1085496718316495055),(187,9298280541957041127538),(188,11584848044704326213661),(190,8523413689378851078278),(192,5111781274651687378437933902323726),(193,309521583996838996413585424416),(196,337598992590238946020217712050904919965727),(198,2312459644815663473041492838440974),(199,1053962164874338334),(200,91819019944070),(201,1002817873374779577945752330262),(202,98416089710726),(203,124804368777350),(204,36573953939340721308172335),(205,8782530966035846037480816169443342),(206,11142342353119804121105),(207,14905419600110310195234),(208,92918531571846),(209,9298240006262598221958),(210,126452830773345),(213,139103321661585),(217,194621209362531),(221,1324114368224616454),(226,126455112851590),(228,1360215739990261774),(230,1860004240370647054),(231,119851062648859),(234,1058472921126355058),(235,4746638487916962420415619037257760),(237,123705326968862),(238,1787984033285242952),(242,139102919499930),(243,8892389103803202625674),(244,11179708779150809751566),(245,9187564045424129581225),(251,1139547609687883890),(252,15089589791725851959306),(253,37782510941170765541015584),(254,10994736881380184383498),(255,5111761478491317442441850055294990),(256,11544125578),(259,50180425894265383641185104880162127906),(260,57491484122092335728539755907505143818),(261,120406859210866),(265,14315123814493904920648),(266,1058470170803470504),(268,11585361481450729627674),(272,9335174030110030938226),(279,1121526615115620416),(295,1378164161628233746),(297,12148170866),(298,12013690994),(299,98968060182643),(302,8855419053355559501905),(305,1139547608681250930),(307,36272091640008665385730100),(309,76472675576862014193336434),(310,136904768463029),(312,1135043461982617785),(315,91281499948405366939050026),(316,127007484731407),(318,15435980864),(319,136904030511261),(321,132506655015113),(329,5131991910937064201547978931167246),(330,1085496716369961130),(331,1121516166399230042),(334,8670960626971927199878),(335,136351858401432),(336,4169450606599229530144),(337,42041298039091981039655947453574930446),(347,11585073224685896048666),(350,1824012830304206920),(351,423402998674928286149736914961),(354,16643940382),(355,1139543211641249949),(361,124259512238194),(365,1085497266796888209),(366,120410684883144),(367,2398346963154150572049),(368,581898317464809291229072408714),(369,136905574113449),(370,1117024664487215302),(373,7822351843439678726283),(375,12987503185538090393632),(376,34155954793723862473629710),(377,14228750536),(379,264946977058585738679398121486),(384,7383693401798483610300884095459404),(388,309512515282083774287235506198),(391,4746638510286148659715899820072974),(394,27506087995559712257204238),(395,61146921975065661993044060364001869858),(396,1085466478122246202),(398,15503794342),(400,1032479775902164654429017956383),(402,10201333784),(403,435805674616520401644369838214),(404,9335137998015014060238),(405,309519467786282299260091490318),(408,124259511984242),(409,1139540461520126109),(410,7343049349592778218679346689310730),(411,8671005656366835449920),(412,12175328519691929477130),(418,139103993389170),(420,120960977158258),(423,10551893412126692392977),(424,9187537015030137725082),(425,70730683825116392042119306),(429,1139547609620979900),(430,2515288693821595278891962281033762),(431,37480722275694266527842348),(436,127008425763018),(440,9150512881256066441231),(442,1837523629186318408),(447,1292566082363932698),(448,12322780866295170981919),(449,7342241034486023798816),(454,1751918947952836614),(459,1121523314701451409),(464,9335137998013873062076),(466,1085496717980836020),(472,9335137998014544224463),(473,109412398870107956041179215),(478,542281209391555010140188172302),(479,34458075464564892984762386),(480,132506252378321),(482,9335174030107010637969),(489,1139543211507310793),(490,1769933346462318598),(492,14295916658),(493,1013423729303273619),(495,117112149532786),(496,14698569842),(498,14161174642),(499,120410684416114),(501,132506251927705),(503,14942272545964605792262),(506,1585335794821455904),(507,19647258389713345988214801),(511,8670956116774760267930),(512,1058466322848104562),(513,8892398125847945208020),(527,136904969937099),(528,72845344589573134576918664),(530,76171514199765411257778348),(531,15089702383366206349318),(532,255045873156951779398740230154),(533,279798327561762288056119066655),(534,41377170856138891892142692139224391712),(537,127558852821199),(538,132505043869831),(541,18943669410322057190275958781101072418),(542,8892393622246639878282),(543,8523382166934332252302),(548,11621714496409299034126),(554,37782916774041237999403034),(555,14942425704640249831496),(556,15053106169082507141192),(557,1139534415481421978),(563,123709890977992),(564,1053968771340189810),(566,2535581007247792759326507889188896),(567,626472924366164547869290889416),(572,9335106467318923386994),(573,3407841001077535926276414782881841),(574,14942074387581001416719),(575,6775072593529606585026371066912782),(576,15435980858),(580,1441214007528095776),(581,1945608370707243039),(582,18136064199188913963876374),(583,16912711741),(586,1062978718233239690),(591,708169410360348741612343779360),(592,9335174029561348718773),(596,15705333875),(597,129208120270962),(598,15705358563),(599,15436898419),(600,1062974317032202355),(601,10552654622724272693270),(602,7583834161),(604,13892698247),(606,871585958248666644077842006032),(608,309519165923789312967666040849),(612,247603725516224686323537100806),(617,37783396411922195417628704),(619,148570637919755583192276615182),(620,15052993577442286829597),(625,119860391796882),(628,8080597252170094690443),(630,1085496717980950733),(631,12322785372643577421855),(632,986403230916870298),(640,139104597410001),(642,139103993340123),(643,623996742093032377856596467912),(646,9150620974240502358075),(648,13355929156955920621615),(649,990912328638890130),(650,123323420671525002857275424),(651,1139539913509396685),(653,1058469621383405766),(655,129208120082546),(659,5050916748228279694518374927654944),(660,127558852821203),(662,96722330395131223055204400),(663,1072086299564918101250582765585),(664,106390084321065885076029457),(665,13429788193594314162220),(668,1445740694684819470),(673,1139543210769096880),(674,9187564032779745624237),(676,8523377660582100615283),(677,9150670557827942711496),(680,15503868039),(681,27505276271257128777539606),(683,4612208495364301086752),(692,15100780689),(693,991347),(694,1058456975187476648),(695,127008291545235),(697,517286689366230118061172669833153459150879),(702,134705409843314),(703,134705409581170),(706,542281209981927381692559122446),(707,134155586650226),(708,134154512908402),(709,124258908258418),(711,131951529902192),(715,6491118808599484406086204083363854),(716,139104933027954),(717,136905641074802),(718,136905640812658),(719,139104664330354),(720,139104664068210),(721,648580475258544186),(723,136905372786864),(724,1139543210299138205),(727,9298280537012527595635),(728,9187564043223227007144),(732,1080983764852793371),(737,29319808793399880902377501),(743,129208119517298),(747,10551803340134145040398),(750,1121528814071357554),(753,70727473587163584075661338),(754,1121523315976560841),(755,67705158993091014865190938),(756,11142342363015744405542),(757,309514329630138465305336471566),(758,292766963208503313),(759,9150643529632370516120),(760,15089887040847405711394),(761,279807093454649707523289243680),(762,3514655),(763,3547451),(765,1855545175393820704),(766,117269973917192983598030929),(767,5111746641949638822153785721479182),(768,3547409),(769,1135039612953878729),(770,1254486696048898162694),(771,8523350638987691802726),(773,15571148935),(774,8855477600705102135410),(775,14206428078128464511811598),(776,1139534414742790297),(777,1040451924338589843),(778,616563962704975440806330900527),(779,1085496168560533619),(781,1139543212648005808),(783,74957828291418468139728920),(784,3547423),(786,14647165183078376472610),(787,9335174025161289031864),(788,130306826453197),(789,215512333041766),(790,8892366588004559020166),(791,34155069282443883503108113),(793,76171477279255119137489010),(794,14508844018487257410486286),(795,3219755),(796,10134569024),(797,309520072249192106574746091552),(798,19647258394225192691089440),(800,3481903),(802,3547439),(803,34458075442046894512341010),(805,1085494517749325969),(806,2292159902539861837939239400243231),(807,3383611),(808,37782510941167466200686609),(811,1711498158918041660),(813,76171477274750968814780530),(816,1135030266030170142),(817,34156139369243294849949728),(819,3547457),(820,3187043),(822,222109402808422),(823,136354475171873),(828,224308426063974),(829,3219811),(830,76473745650166570851860680),(832,3318091),(834,94904624852840169098043423),(836,3481935),(842,1139547610761887858),(843,23879015370789649801011222),(845,1121528814205984976),(847,41875550224929795667250472380984057888),(853,37783211921946417352228890),(857,80273610948638),(859,1671321),(860,1080987069696835665),(862,1085491219147604110),(864,264946674421302465400494309390),(869,1035908187906162790),(873,114363102224523),(874,1058466319492538482),(875,1080944184179867760),(878,132506722214088),(879,109412398870107956040917039),(881,1116972981198831736),(882,1053922586415644778),(883,436892596644823057),(884,4746638510283860993235333023129632),(885,623992510225402357356692242479),(886,15503999111),(887,127008761307271),(890,1121531013564825808),(892,1810641),(895,9335174030110165172429),(897,1121528813870030962),(900,76473708761179823500034248),(908,9298275991627162722397),(918,1139547609016713330),(919,9335174027361251868786),(927,139103053766856),(936,1058459725644046351),(937,9335169526510470668403),(950,9298280541963484111028),(961,1035941174060408946),(965,927827290380279867),(968,1292595221972508704),(969,24181431293125797785845777),(971,80273610948666),(973,80273610948672),(974,11806208973589243494429),(976,927821796849270862),(978,981864992377716826),(980,1008886590141939808),(981,94905288935630121780789279),(982,1116976274834137118),(984,2535585955985303143781221217329166),(985,1843404),(986,139104932995102),(988,37783396411922745173434400),(989,127007485747314),(990,126458870571104),(992,27808651527870649867649038),(994,1135006073687965820),(995,128657491878089),(999,8634062612682207576178),(1001,131951865233469),(1002,563003284097728541),(1003,114363102445707),(1004,309514329630138468605683433504),(1007,74962293205222908206121165),(1031,1139547610090717298),(1041,126458535723155),(1048,136354878570574),(1051,1053963273782313099),(1064,2040012),(1068,1117025214511456463),(1072,139104396075212),(1073,132506252443808),(1076,9335137985368885264541),(1077,121510733349021),(1081,139103053611165),(1084,11585609240453465915439),(1088,1062978720179241074),(1091,116562125267079),(1094,1067469673812541582),(1097,13429788191944845393964),(1098,1139543212648317100),(1099,18136064199188913963900942),(1103,579423646275164624718456815648),(1104,3383583),(1105,2629919),(1106,14020088505352482938909),(1107,66196141712057802028720186),(1108,10551947470165694996502),(1110,94017909022854),(1111,1058459725644046478),(1112,1878069771338743868),(1117,127007485771918),(1118,3383599),(1119,1585320400517603359),(1120,1035947767907999771),(1121,1080943082922696719),(1123,8855473062466563088465),(1124,1080943081916342302),(1126,9335151492319476555933),(1127,1058466873409683663),(1129,120960977551474),(1130,1139531116342493384),(1132,116562259992721),(1134,16643940416),(1135,120410080493682),(1136,9298276030116244635762),(1137,11806425149669892284448),(1138,2482463),(1139,1585390220311003166),(1142,10551947470165694996494),(1143,86441775180659589822799886),(1144,1080956830509564006),(1145,11142315338119512449038),(1146,119857236893723),(1149,1116976274834145337),(1150,136903292002418),(1151,5111736740242307566282292647551008),(1154,14508844018487257410519054),(1155,136354475909272),(1157,1139543212648366288),(1158,61355900246275644908060686),(1159,132505379938511),(1160,119860592492571),(1162,19647258394216945615552526),(1165,3514721),(1166,9335169523761758765171),(1168,29319845686888028321480733),(1169,120406859235442),(1170,104576031409769848825667615),(1171,707150362641645626),(1172,3383643),(1174,2842939),(1175,3416379),(1176,139103389261938),(1177,136355147202666),(1178,1134987379708313724),(1179,127007553347786),(1182,1139547610761887925),(1183,34154552733070276633559054),(1185,10552519480644684996622),(1187,15168348274),(1188,37782916774043986778521632),(1190,3416445),(1192,986399382491603098),(1194,1013424829016227954),(1196,1139547610090455154),(1197,990912325082046578),(1198,19647258394225192422604814),(1199,3383631),(1201,3416411),(1202,9298280537558256320614),(1204,76473745587108476802629746),(1207,936862535235272838),(1209,123709756661963),(1210,1035913683047817277),(1213,19647110820264355939139598),(1214,911220587444230069240163860512),(1216,14508844000472858901004302),(1217,132505111175335),(1219,126454307012635),(1221,4868332964277222529890815106695200),(1222,8855446075509857976462),(1223,3481969),(1224,594273483849566670856806195226),(1225,1135030266030686301),(1226,10588913037351588585514),(1228,3383659),(1229,1040445877024596103),(1230,94905289007684416478355482),(1231,11806208971939372072977),(1232,1139547609687761010),(1234,34156139382775536758947882),(1235,51683349887643250088689678),(1236,134155586986098),(1238,1008919572671488015),(1239,1139547607271358569),(1241,9298140911124588765262),(1242,11142315338119445266446),(1243,1080977167783157775),(1244,19647258394225192691040270),(1247,136347495784491),(1248,1085466478256726161),(1249,11806479192865622065184),(1250,129207784136843),(1251,1139547610761625714),(1253,1139543212648317098),(1254,1139544862318485724),(1255,15101304989),(1256,34156139369243293977493518),(1257,3481963),(1258,1139547610493157490),(1259,139104060407989),(1261,3416427),(1262,1139531664151781490),(1263,827014072463315075702471385119),(1265,1058466323049865370),(1268,282282671486287056044931940383),(1269,14020088508102268911676),(1272,120407999996018),(1274,127007486197902),(1276,114363102093451),(1277,128107802738802),(1279,132505379938449),(1281,98967590600871),(1283,1035943376841785487),(1284,120410617782426),(1285,1121528813870358728),(1286,136903090856075),(1287,136905372786895),(1288,103915929870492),(1290,136904365744242),(1292,1080977166776803392),(1295,1080917242319331386),(1297,3579082717203525926944),(1298,128656753188978),(1300,1139539913039519898),(1301,16644882547),(1302,129207717454022),(1303,126457662562382),(1304,14094508182),(1305,157786428899360),(1307,1058460275534078091),(1308,98416760938634),(1310,136353267212366),(1312,8634067138824709456076),(1314,15167807602),(1315,13356005721448725102666),(1316,1121528813870252208),(1317,614091105900292572028834799814),(1318,13577312604387119996975),(1319,3579028655864109285390),(1320,139102516559986),(1323,127007687565462),(1325,936862535235461264),(1327,3579082731498653351962),(1329,1139539913509298381),(1330,8634067138824910782578),(1332,3579028655864109285398),(1334,1585320400450560032),(1336,1139543212648317117),(1338,136355549855856),(1340,9298244509318241714379),(1342,1058473471284396146),(1343,1121528813870227632),(1344,114859759342597481028821024),(1345,117269494144196338226946082),(1346,37781330205425513064038426),(1350,134150821666930),(1351,1058460275534569670),(1352,24181431311140196295327758),(1354,23879015370781403396653070),(1357,71635385522569407101362208),(1358,9335174030110097776754),(1359,3579078213603831447581),(1362,7711175889568714145814),(1363,136904701657257),(1365,5718927555996428787726),(1366,11806208973589042167833),(1367,3579082699059637731342),(1368,126458467917914),(1372,9150593983438795636934),(1373,1058466873409683661),(1374,129758143275051),(1375,122105197422654854925770786),(1386,9298244509318241714380),(1389,120960977551507),(1393,309519165813032273038830600224),(1396,14020088509751939129436),(1407,9298240006267967611082),(1411,120960977551387),(1413,3579082731498653696032),(1417,544757697290793403921059741836),(1418,132506655146185),(1427,136904701657289),(1430,70427603630808318149271692),(1433,139102986313901),(1441,127558852591785),(1444,4612208489316651335712),(1446,37783396411922745173442592),(1449,139104396075209),(1450,8265082710607321956496),(1453,127558852821063),(1456,19647258443765338347929626),(1457,98416425255046),(1459,1035943376841785478),(1472,136905574121529),(1474,1085496718383489169),(1475,1139539913106604205),(1477,11806479192865622130720),(1480,127008761307302),(1481,101166211055667),(1483,139104932921525),(1487,648571678091763770),(1490,1630414672719790122),(1492,96718677547955175890878481),(1493,1121528813870399654),(1495,1121528814205796553),(1497,1085493967993495686),(1498,113259361722383),(1499,13577312602188029493265),(1502,113260167282715),(1503,131951865233435),(1504,1585335794820972573),(1505,129208119345182),(1506,12322934001327489499150),(1507,113253993013263),(1509,10470252679),(1510,98967590600734),(1516,1139543212648366256),(1521,1058466873409249419),(1522,1008923428546789520),(1523,932325396946477086),(1524,12987016787981905813536),(1525,13577348635934797389872),(1526,1085466478122246174),(1531,1121528812594897041),(1532,1139544860908757149),(1534,1139544861982810317),(1537,11585037196439035723823),(1538,1135026959375114270),(1539,15771574302),(1541,226505905635360),(1542,138555109982332),(1544,129206643695786),(1545,1585329197751590944),(1546,235851754471456),(1547,9298086833846011830353),(1549,10551947481162623221791),(1555,1080980472493310064),(1556,1116991675178483832),(1558,13355924648408021327914),(1559,9298244509318241714317),(1567,127001244287006),(1568,136904432885932),(1572,2292167328366708793777896890294289),(1574,927840490828922958),(1577,32342160285471893740584991),(1583,225322920576877649162462814222),(1584,1035926881885814886),(1586,225322920576877649162462814225),(1591,11806425149670160719904),(1595,12322861933837510909966),(1598,86441553675605619815735313),(1604,1585329197751541792),(1608,1022604971449958754996294475818),(1611,1121530463808970936),(1612,1139539912234213546),(1614,1085496717511073962),(1616,13577312602188029632529),(1621,11806713413031996907552),(1622,1121528814205984849),(1633,11585483105583132950578),(1638,72845455256526777952116878),(1639,101167016362023),(1645,86441553765684210439553055),(1652,1121528813870096557),(1654,1121528812259319953),(1655,10551893420373096783894),(1659,23878683284360327426474001),(1660,279807093454708262015361998880),(1661,11142761224169368928294),(1663,8265136755452319170704),(1672,1059696320886729280101571313679),(1673,8634116679520659046607),(1677,66196547657538609962229900),(1678,264946673867810079443064709137),(1679,8080601732130087682126),(1680,136355146301483),(1686,8855491110951476633678),(1688,16644882462),(1690,1080962878159519856),(1693,594245071879327059109264850984),(1695,9298212975316300472413),(1696,1139531116342124698),(1697,9335174030110903369933),(1701,113253590360079),(1702,94909975115782900746747951),(1703,128658296430698),(1709,981883686357368922),(1710,9298086840441269624910),(1711,9298239962829606887517),(1713,940910601039015841510602686524),(1717,1135026961186545691),(1718,1085481873164558512),(1720,16644882490),(1722,15234949258),(1726,136349106462736),(1730,1117024664487215311),(1731,1135035757279698987),(1734,136355548913776),(1735,131956831314032),(1737,86446239810629487265308694),(1740,9150593983438795636807),(1742,74961481197161656525832312),(1743,12322888955985366671374),(1751,136354878668890),(1757,12765561280206010277919),(1758,264943046905883795369207521306),(1761,2312459644815663563120083462258719),(1762,27808651527885493341773846),(1766,16644882496),(1769,138553901154425),(1773,36574175444396339576037408),(1775,94909827478717237681414170),(1776,264946673646399610962649014286),(1777,11843219566322291834911),(1779,34458075464564892649193495),(1783,7181131819),(1789,8892312527214696603738),(1792,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe64034cddb0035 0x1fe43f587f50177 0x1e446c6410d8fce 0x54e51e801b19b6) (w 0x54c0b9c5b310b5 0x211c05d883c82a7 0x4340a988291096 0x5fc00c410d8002)) (q (w 0x328418981288033 0x2bc15882af131e 0xe743c9862f0c3a 0xdc439188ed047e) (w 0x1222094c7bf0246 0x1dac15981539bc6 0x131444481290ad2 0x407c8a3d0b66))) (q (q (w 0x293a020c041021a 0x26341d3810d80f2 0xd7a094c85b0e46 0x1b6c24c8317089a) (w 0x293c0cd83a30d5a 0xd2c6ba418b846e 0x12220d4c8bb13ea 0x7bc32e818b055e)) (q (w 0x23b462f80af1142 0x6c11b81a900f2 0x57c25485cd0a16 0x212c42d8d850246) (w 0x16cc6c6886d0f7e 0x3e40208001098a 0x62e0d48d8482bf 0x36140ab851b0951)))) (q (q (q (w 0x40af85b3060a 0xc1451640418082 0x6a60708cce82bf 0x10646e80090081) (w 0xd140d7c9e910fd 0x1d1414880811116 0x211c3fa8041098a 0x6c6000888910ae)) (q (w 0x6c40788063035d 0x211c3fa8835098a 0x27a20d7c0410002 0x75443f81b1898a) (w 0x20d43fa8847035e 0x1faa0d7c0410002 0x6fe3f387f90176 0x220a0e0c7911151))) (q (q (w 0x70407081b100c6 0xc920e0c83910b6 0x2154148806301e2 0x2ec00d8dc311c6) (w 0x131445488a10cba 0x21520e5c1bf0382 0x38403180bb13d2 0x6fc0e084c50396)) (q (w 0x67c22682bc8177 0xe8c14784990397 0x6c6ed88e3073e 0x1a8424482b1055e) (w 0x74e3cf882d0cba 0x2c412780ad0c91 0x8dc04186850332 0x38403188330036))))) (q (q (q (q (w 0x193c47688a9002e 0x1e7c41581d31142 0x2ee0df81c10176 0x212c41e825d00d1) (w 0x6bc02080010176 0x2ee2b4811680d3 0x8dc4bd841711f5 0x1a40d7801b1a96)) (q (w 0x102c05d814a8333 0xe041ce82f50e16 0x66c346869d06fa 0x38400d8d4b046e) (w 0x1e543f9832f0332 0x1a40ea81af0fda 0x18443b240bb8082 0xacc6c3838f0e86))) (q (q (w 0x270c62f897d0522 0x22c4718c6f1106 0x197400d8dc3046e 0x131430e88a1131e) (w 0x10403481d5035e 0x2ee05d8c1b0176 0x1c440a5cd1d0035 0xad43c5883b0032)) (q (w 0x37bc1544199855a 0x664244865d0c9e 0x2ec3f389111066 0x10403481d5035e) (w 0x2edc00c87128177 0xad408b85c1109a 0x241421586db055a 0x22c0fa819b1372)))) (q (q (q (w 0x212c422801b046e 0x1e8c41f88290fd2 0x1a40ea81af0176 0x38401740698082) (w 0xe3c0c68a6900f2 0x12ac43f81890036 0x16e442b830505ca 0x1e5a017c4c50fea)) (q (w 0xe2c3eb870b011e 0x6c6ed838f074e 0x1fe43f583050f76 0x7b429088808177) (w 0xac41578207062e 0x190432e848911c6 0x131430e88a1131e 0x12ac6c24199846e))) (q (q (w 0x6be03480410002 0x348411b820711c5 0x122415882af0036 0x187445086410cba) (w 0x6fe3df886d098a 0x6fc259827911dd 0x1a401780bb10b6 0x6fe0d780010082)) (q (w 0x138c02b81470ebd 0x27d41a982ad0566 0x7d41fe807916c2 0x75c42a88d9031a) (w 0xe3c11b8ddb0df2 0xc143dd81890036 0x2ec09181af037e 0x10400084c5005e)))))) (q (q (q (q (q (w 0x63400d402f80d2 0x21fc0b1805780f2 0x2ee0ea84c50fea 0x25ec0da80e10c19) (w 0x6c47d893f046e 0x6260b1841700f2 0x1dac00c814b0e45 0xab415a82b31122)) (q (w 0x19743278dde8033 0x220c00c814b8912 0xa4405740198246 0x1e400d813b046e) (w 0x48c00c8163082e 0xbc0ea80bb0312 0x6603480410002 0xe2c389808f0f49))) (q (q (w 0x376c1c783a70fae 0x1b1c5d2402f8036 0x1e4099819b126e 0xbc41e8163081a) (w 0x211400d823703ea 0x1eec17284a70956 0x1fa44258847060a 0x400c87a3107e)) (q (w 0x200a00cc0690082 0x22840ea86a11826 0x1f246e18cdb1016 0x1ffc3f18801098a) (w 0x400c880d0082 0x200c0708aa4805f 0x1e40b188bb0716 0x3614255880b031a)))) (q (q (q (w 0x1043e484c5060a 0x643f181cf1002 0x6004802f0002 0x6608a82b305bd) (w 0x126c356852f0035 0x444373402f8896 0xbc5f186e301ce 0xef41f180190ed6)) (q (w 0x1fe442d83710736 0x28f46be886d0f7e 0x147200cc0010b66 0x2f8c1a6844b0cae) (w 0x1452017c09300b6 0x27fa020c2890be2 0x5ec0388ccd1a36 0xdc12c8c2900d3))) (q (q (w 0xbc02087490c3e 0x8b444882b51716 0x1a842cb81430462 0x22844a686410cba) (w 0x1efc43686190c3a 0x2472038c1110036 0x2ee23b853503ca 0xa240dd8abf12b9)) (q (w 0x246c28a4133851a 0x18c40998b8b0cca 0x3940fc83d5015a 0x246c0824133856a) (w 0x1440178be30df6 0xd0435b402f8126 0x30a4018803d12a2 0x2574115802f00d2))))) (q (q (q (q (w 0x181401b817b003a 0x224415a81330e92 0x1c40a880e10176 0x47c08d876b01ce) (w 0x28f42628111022a 0x16cc00d87bf10da 0xce417c8a94803b 0x7cc34080ad057a)) (q (w 0x2afc126845f08c6 0x5e451982a905ae 0x186449782b3056e 0xbe0a788a10cba) (w 0x92c01ec0410c3d 0x2e2c1538231045a 0x50c44882b51386 0x1974350802f0ed6))) (q (q (w 0x53c30c88a1125e 0x28f4285842f003a 0x16cc00d87bf10da 0x1fe442d801b0116) (w 0x6400085b3147a 0x7619688a68033 0xbe5f182e112a1 0x39c028c3e30dc5)) (q (w 0x53a034cbe3088a 0x228403481111c02 0xacc3b584770bf6 0x246c60940699112) (w 0x1a424480718cca 0x6400085b31112 0x277a034ca3d01f2 0x2574272868d036a)))) (q (q (q (w 0x8dc15a8ae30336 0x1efc44488910732 0x6c2d9808b10da 0x28f403480f90032) (w 0x145c28f401982e6 0x18ca034c0010956 0x403484ab07c2 0x27ea00cc01900d3)) (q (w 0xa045b18a7d138a 0x12ac03185cf05a6 0x14d41d8843c8127 0x2056c103068e) (w 0x2aaa05dc01902ea 0x106c1ff8079071e 0x17bc182818b126e 0x64000885b068e))) (q (q (w 0xe3c08640bb8176 0x2ee2d980ba820b 0x1ea086c3690539 0x400c80bb0956) (w 0x79a00cc06911ba 0xf042768c9d0962 0x10343d984470806 0x55a01ac013006a)) (q (w 0x22c0e640bb8682 0xad4244801b0cba 0x141422388910222 0x2ec01a88890026) (w 0x400c88390ff2 0x640af80690b66 0x66004806911ba 0x4542b88d210d55))))))) (q (q (q (q (q (q (w 0x16cc448876b016e 0x28cc70085d6806b 0x16cc51e885b0ed6 0x26d2034c44b01f2) (w 0x2de41c88830116 0x6a05dc0190c2d 0x220c448813b88da 0x16cc6c6886d10b6)) (q (w 0x11dc43580bb01f2 0x19bc00c800100d2 0x2ee1eb800080d3 0x290405d8b1505e5) (w 0x6425480010ea6 0xd438c885a8177 0x3e405d848f0b66 0xb7201ac0690032))) (q (q (w 0x2ee096844509d2 0x1442a88d9d0889 0x1045c540518176 0x50e32e86a101f3) (w 0x12a42d986ed00a1 0x400c8069006a 0xd600c84a9162a 0x1463a982dd1481)) (q (w 0x1fe408a82b30295 0x17ec45e822480d3 0x2224690808b046e 0x52e00d883910b6) (w 0x2401a80190b66 0x15bc371403591ba 0x408184a90dde 0x15bc0c8415f8032)))) (q (q (q (w 0x5ce37781031722 0xd40afc56b02bd 0x29946cc82a2806b 0xa0c00d873f0116) (w 0x115c24c417587c2 0x8b406286ad0cda 0x22c1de89b9072a 0x224415a801b1a42)) (q (w 0x21b426283e102ea 0xd441c885b0ff2 0x52c00c80f70002 0x295a07bc01901ee) (w 0x40c1f081731aea 0xd400080f70297 0x123c2328b4c81ef 0x40ba87550ff6))) (q (q (w 0x1fac3f380f7006a 0x18435641898032 0xd24070844b0932 0xf842a889271246) (w 0xd40c487e7085e 0x6a030c7eb0002 0x1f9c1f083bd1a96 0x22c11b819a8313)) (q (w 0xe640c4418b8036 0x1f9c3f580610fea 0x2902030c001006a 0x126422588d31ada) (w 0x22841c7822b0d42 0x22c67783bd122a 0x640ba848f0036 0x6be000803507c2))))) (q (q (q (q (w 0x2ef43c58def0919 0x18400c81af1066 0x1a8406388d2835f 0x53c54a88a1065a) (w 0x248c088801b0116 0x6bc070840b05ea 0x6ee01a800107c2 0x6cc1ab85330a21)) (q (w 0x19a435b86c91782 0x1cdc31289d31236 0x194c32a822d1506 0x2d8414782910516) (w 0x6c0fa80970552 0x1e7c419875b0f16 0x248c08881bb105a 0x6426281af01c2))) (q (q (w 0x42a7806101ee 0x65c4704097806a 0x6be532895b106e 0x28c40708a3319dd) (w 0x5d40d7844b10d6 0x20ea0ddc3e10aa2 0xd246a0844b0f72 0x25c00d81bb1a3e)) (q (w 0x154403080f70032 0x25e01a800107c2 0x6c4d684491339 0x183a07bc75f022a) (w 0x28c427080e1036a 0x26b40fa84f90606 0x3dc0d7801b10d6 0x2154415817510ba)))) (q (q (q (w 0x641f08551012e 0x25e03080350002 0x144c2eb844b1465 0xef41cc80c10ece) (w 0x8dc5b040f78116 0x1e2c41a81f5037f 0x70607b8833177a 0x20dc0ca819705a5)) (q (w 0x7361f0847712b6 0x6c1f085510382 0x20ea0e9c0190002 0x25346778d63056a) (w 0x126435686a30c42 0x112c4358a3101c2 0xf842a881c1035e 0x400c81d30036))) (q (q (w 0x74e04b8061006a 0x241407081111245 0x26b40fa82370c6a 0x74c42a88570036) (w 0x640008061012e 0xd40a58009006a 0x225c3ab40618002 0xd40ba81bb091e)) (q (w 0x1f8c0fa88030002 0x2f1c3ff80191016 0x11a04bc0610f92 0x401a80971432) (w 0x1f245e387ff1006 0xd40a5800900c2 0x11246a640358002 0x33dc6be817f0ed6)))))) (q (q (q (q (q (w 0xad400d8d210116 0x119c02888631122 0x1fe451e84a9162a 0x148448e40478b66) (w 0x44418b889103ca 0x1b6c15882b5055e 0x273c0cd89b9120a 0x1dac04582370856)) (q (w 0x2224034801b1a42 0x21b43df87f9008e 0x426285b3147a 0x11e46e8019006a) (w 0x3cc3e7829f0509 0x105c2898a39059a 0x18a40e689d70bbe 0xd245208551106e))) (q (q (w 0x64028c46b07c2 0x1860008047006a 0x2a343e782710509 0x23842898d7504aa) (w 0x29941a48837035e 0x1a61f085510026 0x11c01a801900c2 0x14403440198002)) (q (w 0x11e05b87f8806b 0x57c00cc0090031 0x600080190296 0x69200cc97311a5) (w 0x14604e808f0972 0x24a44a685730f55 0xad432e865f0c9e 0x1564107835c80c3)))) (q (q (q (w 0xa2c14782d117d6 0x1cf4395874109ce 0x28aa034c2910e8a 0x111c0e7408f8002) (w 0x46b840978222 0x2de0918dae813b 0xd220afc001013a 0x444448876b08ee)) (q (w 0x35044c34175822a 0x4442da83e110fa 0x116c6a0875e8377 0x256235809483a7) (w 0x57c04e81bb02e9 0x6920afc08f0002 0x6ee491817581ea 0x27342ef857d14e1))) (q (q (w 0x27fc39141d58a6a 0x167c156854b07ee 0x14d44e685df16a6 0x133c61641d78036) (w 0x75c4998d21008e 0x186430e89db0c82 0x21ec41c804b19b6 0x2182023c01b1096)) (q (w 0xbfc38441d78202 0x12b4498890f00ee 0x11e023807783ae 0x78611b808b05e1) (w 0xe6400d88391112 0x78e41c888910f6 0x19742b4850d18dd 0x336c62488a10e46))))) (q (q (q (q (w 0x20e4444887b046e 0x7960f1885b0036 0xc1c44488870251 0x124c06d80fb07b2) (w 0x7b464c87b281b7 0x37a094c01b18ca 0x294406585890b42 0x1b8c12a83e501e6)) (q (w 0x15a40b78a370262 0x4a439181ab076e 0x36c42d801b046e 0x11c444884b03ca) (w 0xacc0bf876a8197 0x34745b081650e46 0x32c4418d2108f2 0x36c42d801b046e))) (q (q (w 0x11c444884b03ca 0x57c04780011122 0x1c3164047813a 0x5b41b18ab9092a) (w 0x2d4c2cf854b05e6 0xca40ea89cd0bbe 0x210a003c04b0a6a 0x16d441889331b86)) (q (w 0x1e00d80070197 0x214c3a081ab0e35 0x403b800681b7 0x18444294007811e) (w 0x1434034838f0732 0x8dc63788e312fa 0x20c400d8a750b6a 0x1874450898f0cba)))) (q (q (q (w 0x380441840698a16 0x6a034c069029e 0x1c00080690196 0x23c0af809d008e) (w 0x376c02888c680ef 0x1462da8a750036 0x1b2c45780e107b5 0x5bc51b8079009e)) (q (w 0x15a41db80af0a1a 0x4a406d871b0522 0x6c11b85b510a6 0x5fc28640cb94ea) (w 0x7d40b2871b16c2 0x32c49984791a3a 0x144429801b046e 0x42da8a751086))) (q (q (w 0x2740238007011e 0x11c6e9807702be 0x2d4c2a540078002 0xe3c14940478a6a) (w 0xb4a023cb53008e 0x11c25689330432 0x22c0a78619125e 0x11e00d883107c2)) (q (w 0xf8407d819505a5 0x12b4028c3310206 0x11e02380ad00ef 0x58403481e310b5) (w 0x8dc045890480d3 0x102a056c01b1a42 0x234c07a832d021e 0x5e43b18477039a)))))))) (q (q (q (q (q (q (q (w 0xf840a78619125e 0x380425682d30492 0x20c403480ad0b6a 0x56a023c04714ea) (w 0x14425681971aea 0xf84023810301f6 0x23c000809d181a 0x234a003c00702be)) (q (w 0x102c43582f5121a 0x6ec0ba8bcb1462 0x55a023c3e1034a 0x1a643184a30fbe) (w 0x1a442d8e010301 0xde4025884b0b9a 0x8ec11e800280d3 0x1eac4e18c6f04b6))) (q (q (w 0x1864450892f0cba 0xad418488a9091a 0x197424440038246 0x54c44440ad9142) (w 0x1c15a800100d2 0x1a604787f91096 0x2e2c4e180b1077d 0x24bc32e87ab0552)) (q (w 0x48c15a86191142 0xc8435183f48197 0x37e425885b01b7 0x43e3fc82b510b2) (w 0xd2c19e83db0345 0x37c4aa81298712 0x32c0a780790972 0x43c444800301c2)))) (q (q (q (w 0x23c28580691072 0xad4425812310da 0x1a600385cd0ff2 0x37e6b881231561) (w 0x43e15a84d30f79 0x1f7c3d941319562 0x12c09888630946 0x31ba0abcd7106f2)) (q (w 0x22c53a814f1146 0x35c415a81570036 0x23c003806901be 0x4043d941578002) (w 0x56e6b881311062 0x53c03c84b90251 0xc07080cb12aa 0x29d42da883110be))) (q (q (w 0x4c455885cd0a16 0x37c0ab8d7102b6 0x23c03480070002 0x37e28386bc80d3) (w 0x27e406f80d510b5 0xee421a86e30f8e 0x336c03c8839144a 0x32c3918a75029e)) (q (w 0x2a1424683f7046e 0x21b442589bf0036 0x35649982b50b9a 0x4a62da89e91085) (w 0x292c17f805701bd 0x60a02bc843076a 0x15c53a8523096a 0x210c08781291062))))) (q (q (q (q (w 0x173449980d50b6a 0x404e80b7056a 0x15e0478069000e 0x1b8c238834d0cb5) (w 0x273c42940698ed6 0x1a40dd85b5130e 0x248c46f834901ea 0x45408883e10416)) (q (w 0x15c04785cd0002 0xf2034c007013a 0x270c12d81d1040a 0x24bc32e86a1054e) (w 0x13c24686191142 0x1efc43682b5029a 0xbd405a88d2807b 0x28c42058bcb10d6))) (q (q (w 0xf4070892316ce 0x2d2201ec3e106f2 0x233c546844b0b1a 0x3ec25686e30802) (w 0xf441c810300a2 0x12b201ec3e1056a 0xa9c12482d302c2 0x6441c404f925e)) (q (w 0x18640a780131c02 0xad401e885b009e 0x20c470080468027 0x661f081a501f6) (w 0x2e2c14884170649 0x64429804f0cbe 0x1a400982b50b6a 0x1c0478001013a)))) (q (q (q (w 0x1a841fa400780ae 0xc8432f40139142 0x32741fc84908033 0x344f886d50a26) (w 0x1c6e6403d87c2 0x2142000c0090002 0x11e34d80078a6e 0x7b400d8bb51371)) (q (w 0x8ac1d08c11055a 0x242c5ec83230792 0x1c946b586e6809f 0xd3a028c85d1076) (w 0x1c2c398807f0132 0x199c31086011386 0x36415a85ec80af 0x1a625e88bf0fd6))) (q (q (w 0x199c02b89c30fcd 0x107402880690d5a 0xc8c1e48a7f0456 0x13dc0278047071e) (w 0x16944ff404f8002 0x15e29a890b0a02 0x11c034c40f13fd 0x89a027c04f0002)) (q (w 0x61c5da8b1303d2 0x280c674841d0036 0xdbc11581d9127a 0x29fc6a1854106d6) (w 0x2eac0da885105da 0x260c122408f8002 0x16ba04cc03b1492 0x76413d8245035a)))))) (q (q (q (q (q (w 0x23c04c83c914fe 0x12a45d584f7164e 0x16c2047c001009e 0x13dc01d864b172e) (w 0x288c375409d80d2 0x17fa05ac993091e 0x36f205bc83b0116 0x1fa44148845056a)) (q (w 0x26b415a895c81ab 0x2dc06a85570fd6 0x9d405a81470222 0x6c13d8c970b1a) (w 0x16c4115852104da 0x292434d8c2f0c96 0xbd45d581b50076 0x2c9c50584f709b6))) (q (q (w 0x13c254808f013a 0x404780690002 0x12ac1d2851e809f 0x1b741354005800a) (w 0x350c04c81df063a 0x13dc4ea803b1492 0x14041918010811f 0x462cc808f17ca)) (q (w 0x197c4c9848f1161 0xa1c137852d0292 0x23e2ce826d0b96 0x1db458980b50035) (w 0x30bc0938187011e 0x1a6c2908a490456 0x440028ad505da 0x15fc142408f89ee)))) (q (q (q (w 0x14420e808e8133 0x1fca047c0010022 0x1c2c3f487e7026e 0x29fc333822b1386) (w 0x14445f82f30d5a 0xe3c5f2889f0c06 0x13c0028011011e 0x1c0c2d840118002)) (q (w 0x4027803b0c96 0x400880690022 0x191407f819a8023 0xab419987d28077) (w 0x34ec22687c0809f 0xb5c15381d10af2 0x1974556804f05aa 0x14f430c88a1125e))) (q (q (w 0xe441ca8cdb0406 0x1fd469a8745136e 0x14612e85b9106a 0xc5449785790d09) (w 0x26dc66d832f0c32 0x1a641a87f510fe 0x23e31286c90191 0x14ec35080c70bb1)) (q (w 0x309c0a780691142 0x9741cc808b0b72 0x23345fc8c4c816b 0x214454f875b10e6) (w 0x97405a87e70c2a 0x171427f84fd071e 0x2d6000801b081e 0xa34144808f062d))))) (q (q (q (q (w 0x2bc4c7865d03de 0x8dc30e88a1120a 0x215c19288ed0726 0x213c415883d01b2) (w 0x23e4d687eb0f4e 0x13142dd801b016a 0x2d6000841d0022 0x14612e805100d1)) (q (w 0x38c1c682130931 0x21c450891b1152 0x2bc32e86650106 0x1f9c3cf89110e6e) (w 0xe8c11b88e3105a 0x2e4c15340c78732 0x13c497840901ab 0xa6c29d861909c2))) (q (q (w 0x1440348cdb11e2 0x16e441a87f5184e 0x9740008b97098a 0x288c0f781ca809f) (w 0x113452f405196c2 0xac42f88375079e 0x31c146828900a2 0x1f9c3cf89110e6e)) (q (w 0xe7c1d18237105a 0x23c12e804f0732 0x4426285bb0036 0x107420c840f016a) (w 0x26dc527404f8002 0x1b3406440518b72 0x1e7c39b81f9040e 0xec6a5808b0106)))) (q (q (q (w 0x293425b8261041e 0x8dc06888e318de 0x364c428835700a2 0x199c3228621131e) (w 0x107445f86ad0d4e 0x317c29d8abc80a3 0x21440138a91046e 0x20f406c8857135a)) (q (w 0x6c02887eb1056 0x4008804f098a 0xad470087b0804f 0x13e1cc888b0fea) (w 0x26cc15a80610911 0x1a641a87e71076 0x54a027c25d009e 0x20f442e8857056a))) (q (q (w 0x1ab2047c7eb1056 0x1fd4228849b0316 0x1fb43ca87e90ff6 0x32670085ea816b) (w 0x336a06fc8471116 0x22207dc01b0f22 0x22608f842703f2 0x13bc571831308b1)) (q (w 0x126c00d82370226 0x1974332895f1236 0x20fc42682b50912 0x2d406f80fb0f46) (w 0x2d40348828816b 0x44013808f009e 0x13e50f87e6804f 0x21446e1800f10fd))))))) (q (q (q (q (q (q (w 0x20d4262804b0036 0x31c2728b8080d3 0x6c20e82ad0cc6 0x12c39781f70a42) (w 0x97402780690b32 0x370c0cc885480d3 0x20ac41e885719b6 0x13143f587a7109e)) (q (w 0x2d40348050816b 0x14626285bb0036 0x222c00d89b70655 0xad400c848880d3) (w 0x13c03483991076 0x9dc00d40b584ba 0x2141d982c303fa 0x191431089990912))) (q (q (w 0x1ab435081b30cce 0x18ac24d867b0c6e 0x1fec3f387f508a2 0x21626280010b76) (w 0x31e09180e114d1 0x18c0d880c91109 0x12d43ec4063818e 0x31c031883a818f)) (q (w 0x22fa031c08500d2 0xad424486651236 0x18c3f4884d108e 0x9c028808f016a) (w 0xc02008c0010022 0x258c4ed89250aea 0x9c30c8c1a804f 0x314c22681dd0d92)))) (q (q (q (w 0x153c2db8d4f10be 0x2a42013c391072a 0x48c6a7832f1c02 0xca42408a2f004e) (w 0x21f2013c4af0b9a 0x380451740518b6e 0x120402882b50f62 0x8ac0cd4027804e)) (q (w 0xfd429b86ad0aca 0x1fb400d8d4b10a2 0x5aa031c38f0f2a 0x253432e8981071a) (w 0x186445084d105f6 0x4f2034cd930d2e 0x2d9c503840b0046 0x37403983cd028e))) (q (q (w 0x1e0c20e88511616 0x48408e806901c2 0x352c18782f70222 0x1fcc18c832f0036) (w 0xe6c38580630bba 0x1fc43ca87ed071e 0x12c3fd84510fce 0x172031c221081e)) (q (w 0x13bc0cd814f05f6 0x1f9c3ca87ed1a96 0x2534540801b0c42 0x1a84351866712be) (w 0x1fc4031849b0d5a 0x17611087fb08a2 0x23f412984070509 0x7ac5c287c50b92))))) (q (q (q (q (w 0x2fdc0bb8bb310a2 0x336c266899480c7 0x221400d8d87016e 0x305a034c87d1076) (w 0x18e207838f00c6 0x1a400d808b149e 0x1a6110883b0246 0x17403482b501b5)) (q (w 0x9e0008011004e 0x4402ec5b71085 0x1c2b24069804e 0x257412981a8800f) (w 0x1c1158dfb122a 0xe6c3898bf7052e 0x21600d808b071e 0xec4ae868d1b3d))) (q (q (w 0x27fc389408f8116 0x23c1158235000e 0x20fc421840f010a 0x88442682b51052) (w 0x1ce2042c01b0fd2 0x20fc3d18041083a 0x6e42138514811f 0x228445e814f136a)) (q (w 0x1ab40478b8b0cba 0x26e4118822d018a 0x210c00d808b03ea 0xad4414883f0f46) (w 0x21143f48221109a 0x40088069010a 0x17ec6c74027804e 0x120400d8cdb1142)))) (q (q (q (w 0x1740138011145e 0x8dc178405d8022 0x6c3fa87e71a96 0x2142027c7f1009e) (w 0x17ec445800f801e 0x336c04588a10656 0xad400c89c280d3 0x20d411b800f1076)) (q (w 0x13c025801b00d2 0x17401380110002 0x13446e188748033 0x1904344810902aa) (w 0x6c66d808b0c3a 0x379c3d54069809e 0x18842fb8b8b1152 0x1bf411e823b0cce))) (q (q (w 0xad469689eb1292 0x20d4416883b1366 0x26bc33140859066 0x1484156829b0036) (w 0x21439781f712d2 0x28540258069106a 0x4400c804f095a 0x6602e80270002)) (q (w 0x20a442381e10035 0x9c00c884304ba 0x16dc42940198022 0x8ac4ff8006804f) (w 0x217415a89c30bce 0x228432e840f0442 0x4013801b093e 0x36441580110fd6)))))) (q (q (q (q (q (w 0x127c00d405d8032 0x3c42e80030196 0x17442b85b70096 0x214c3f580010a16) (w 0x20f4415884f0022 0x32c2a940038032 0xad400d849f03ea 0x213c3f5822110ba)) (q (w 0x442a883d1056 0x26b411b8de080bb 0x9c02e88570036 0x1fac41e800310aa) (w 0x15b2001c0110032 0xbd42258b870146 0x31dc277849b065a 0xe3c0cd868d0d5a))) (q (q (w 0x242c5cb822b0e16 0x1e543f68bd900ae 0x282a008c01b09ee 0xd0442840198832) (w 0x1a600c844700bb 0x11943aa860b124d 0x53c45086a10932 0x13dc21780690222)) (q (w 0x400887fb0002 0x463f3801b1a96 0xbd439f84050545 0xe3c53c4085964e) (w 0x13dc20283bd0882 0x12a426d80850032 0x6c6a5808f89ee 0x4600880010fce)))) (q (q (q (w 0x169c0c48319173d 0x16c205ac7030fce 0x1c0c2cc8a9d05c6 0x400880b4816f) (w 0x1fb4326801a8023 0x443fa87e70f2a 0x21426d40118006 0x11a05ac4a9010b)) (q (w 0x53c310848b071e 0x1a4088801b0116 0x6c045808e818b 0x23e0008003018a) (w 0x350c1b18b070281 0x1064428801b0e7e 0x1a43058d1e818b 0x8ac2d340c789ee))) (q (q (w 0x7d4065c63d0193 0x20cc5d581b50036 0x149c6ae80c70952 0x23c062883b056a) (w 0x23e00880010006 0x2ff2062cb33048d 0x31e42885c50a76 0x14ec1a0807506ed)) (q (w 0x1ae420c88510e7e 0x309a06dcb97071e 0x165c20c8a29046e 0x1914310814f0222) (w 0xef424583d70cce 0x6c045801101b6 0xc06380010006 0x61459640db8002))))) (q (q (q (q (w 0x31436b80bb00da 0xe64060873f0dda 0x2a9c20e838f0d72 0x13f439f867d0952) (w 0xc9c4c8406d8002 0x2efc0c2805900a6 0x1b5c1a180bb088e 0x1bb406280d1013e)) (q (w 0x1cfc33e8aa70036 0xef400183e30002 0x107427284fd00da 0x12a4001801b0116) (w 0x14e000808f01b6 0x82036cbbf155d 0x151c2ef82cb030a 0xe6469a867d00ea))) (q (q (w 0xef2010c38f0d72 0x106439f80210a52 0x12a45538053172e 0x6c20e808b01b6) (w 0x8604780010006 0x14e225886b03fd 0x1d65df8d5f0271 0x186449785c901a9)) (q (w 0xbc2c78111029e 0x142c02980750176 0x13144b282b509fa 0x111a029c4d51c02) (w 0x68c1a689c515fe 0x14e06080530dda 0x1564438803b0db5 0x316045823715c6)))) (q (q (q (w 0x139402983990036 0x9fc5f140538002 0x1b5c00d808b00ea 0x142c1cc80758182) (w 0x142c03a40c18c16 0x122a03ac0010c16 0x8dc06284b70076 0x30403a801b0116)) (q (w 0x23c008800100a6 0x1b2029c0030042 0x2aba036c44b10d6 0x3ba03acbbf1abe) (w 0x38c09940c18dda 0x1d405d80c081ab 0x427e84a900da 0x84029801b0116))) (q (q (w 0x312036c003011e 0x139400d806d0732 0x50a036c0210022 0x8c41168cef1142) (w 0xad402189b901aa 0x27c44580c10e8a 0x12a426287b710ca 0x2d6c27740758116)) (q (w 0x31425b803b0d1a 0x22c03a8399046e 0x1b4254801b083a 0xc000802100a6) (w 0x2d0a010c08f0022 0x3134620853b0c4e 0xd342238b870962 0x17456d4053972e))))))))) (q (q (q (q (q (q (q (q (w 0x14c553821480bb 0x2e5c02e87a1069a 0x1cfa029c0c70c16 0x330a029c0530832) (w 0x21ac036c5d30ae2 0xbc5de40758896 0xe8c068402f8222 0x3a42e9801b08b2)) (q (w 0x12400b8571049a 0x53c154814d054e 0x139427e8075005e 0x193c450879f105a) (w 0x122432f894d0cba 0x5e029883b056a 0x14c41d841900e9 0x2f8c6ae806c805f))) (q (q (w 0x182c017805d0346 0x197c327894d002e 0x20ec15a84890cba 0x313200bc83500a6) (w 0xbe25085df0a8e 0x193c64885771805 0xbc15684890cba 0x2a9c41a873f0cfa)) (q (w 0x2c9c41981f50952 0x20ea017c4a90036 0x5c419802f0276 0x23c0108835105a) (w 0x5e00880030002 0x22c3148cad0779 0x861f0801b10a2 0xf8413f81c10035)))) (q (q (q (w 0x1612017c0010126 0xbc41b80ef1c02 0x24c1f085510042 0xd0428f402f8002) (w 0x12ac5538a15042a 0x4400b802e8093 0x154468f402f8006 0x112c6ae83e10692)) (q (w 0x14e05b883b0a4e 0x112c23b878b1445 0x2e5c272866280db 0x1a5462682ad0a42) (w 0x8dc03689a103ee 0x1b62cc82e30036 0x97c0d9804d0669 0x77413386b50cfe))) (q (q (w 0x3224230845d08ae 0x253448d8d630ba2 0x197c332864f1332 0xad469684890cba) (w 0x14c41a806d1076 0x1240178833105a 0x16ec2628011002e 0x46001842f0002)) (q (w 0x272c44a82110c35 0x261c557401794e2 0x112c23b85b7005f 0x25d41ad88688093) (w 0x6f4142404d855a 0x3184365829b01ea 0x16a41e280bb04ae 0x1d8c4c384d680a7))))) (q (q (q (q (w 0x13467b871b00a6 0x353c0fa85b70116 0x106400d84af002e 0x22c24088230092) (w 0x1d8a024c0010036 0x53a017c02f08ca 0xd9c16d404d86fe 0x444179886b088e)) (q (w 0x26e438d822b009a 0x7d415a802f19ee 0x13b42db8d4f10fa 0x12bc20c840f05e6) (w 0x1204000801b0116 0x12600180110092 0x2fa408f83590671 0x53c4798bc50d06))) (q (q (w 0x22f44af81130d5a 0x8dc2fd803b1142 0x217c3d7801b0116 0x13c21785b71b1e) (w 0x28bc00180110092 0x282442840498022 0xd9c37a404f87c2 0x126422588d31482)) (q (w 0x4440a788a10d42 0x1c25689a9009e 0xe3c1cd870b0632 0x23f42c283bd0fea) (w 0x18a029c08b07c2 0x18e1c780071956 0xa9c15582b51b0d 0x18c256858b0492)))) (q (q (q (w 0xe02031c3e101fa 0x11d417a88d3065a 0x163c036c8510816 0x197403180f7025a) (w 0x1874450892f0d12 0x13c088814f0c32 0x22c1f08585077a 0x2a6c2b3405380a6)) (q (w 0x112c4358503175e 0x4029801a80c7 0x14e00180490022 0x7d411580071065) (w 0x24bc32e82a905ae 0x1d63f386191142 0x2941a089c108d1 0x8c23a807311a6))) (q (q (w 0x2d9c20580a11796 0x5340a780e100f2 0xfdc38889ff00ea 0x20ec15a804f0222) (w 0x103c3f380fd0036 0x358a011c3e111fa 0x1e8430c86d5129a 0x38407a844b02a2)) (q (w 0x4445de89230692 0x1d4056814e80eb 0x1f9c41d82b5106a 0x11b436a883280eb) (w 0x248c07a801b0f42 0x1f9c4168111177a 0x22e07e883b019a 0x162401585c70131)))))) (q (q (q (q (q (w 0x3841248b6705a6 0x17d4327814d054e 0x6c6378d110cba 0x20ec15a80750116) (w 0x334011883501fa 0x14c3f3800107c2 0x4600180110092 0x56402e8be30341)) (q (w 0x8ac38a806708ee 0x2f6402b85350c16 0x26b405a84f7002e 0x427b882b0036) (w 0x15746208424802f 0x27142588047052a 0x1743d4805f069a 0x6427b80690c16))) (q (q (w 0x7d406489b88047 0x6c4d6802310aa 0xc00b885d056a 0x5e00887eb0002) (w 0x2541f18be30f51 0x44408a81d30ebe 0x1b341ab88928047 0xa342f8831710a2)) (q (w 0x241405781ef0512 0x1e9c2dd860b0046 0xec36d85cd098a 0x142c00d884f046e) (w 0x3942644023818e 0xa34158811f0236 0x26e448286350512 0x8c42a81f51316)))) (q (q (q (w 0x10744d682370e76 0x215c42787a70036 0x1d7c1a888548047 0x53c2eb88f30222) (w 0x22f400d89ad046e 0xad4244865d1142 0x5c42b802310ba 0x443f580030002)) (q (w 0x215200bc011004e 0x270c0fa822b000e 0x27fc497865d0552 0x53c2f386191142) (w 0x26b4207804f0222 0x6c07e885d056a 0x1fac0008003002e 0x14e463740078022))) (q (q (w 0xad400d89ad009e 0x215c3f580fd10ba 0x40088017000e 0x145c42840038006) (w 0x460cb817c800f 0x5e262840f0c0d 0x8e08186130021 0x1c2c3fd85310fe9)) (q (w 0x139426e402b8fd2 0x1c2c11c84c0808f 0x106400b40498fd2 0x148c23288a480a7) (w 0x17e4e7886280af 0x19e00780fd0095 0x218203aca6310a1 0x246c1fa408b94c6))))) (q (q (q (q (w 0x1e4029408f8caa 0x1f8c00187748127 0x286100851c812b 0x149a052c1690129) (w 0xba423740ad88a2 0xb9c19d88d4815f 0xbbc34a40b590a2 0x17cc33285211236)) (q (w 0x148467c40b798de 0xab40fb89c70896 0x1dfc3c4877b016e 0x3f411040b78eee) (w 0x65c0c88baa8183 0x18603089c2818b 0x29a057c2ed015d 0x469840a787be))) (q (q (w 0x4603878c8193 0x266c3eb801081ab 0x1e246ed838f1192 0x943064011860a) (w 0x2f9c1d48a5b12de 0x443bf81630f66 0x1e342d98305144a 0x1e3c60287b88023)) (q (w 0x1e342d9814b026a 0x1dd43bb80d50022 0x9600d80010192 0x1dfc2d9814b0135) (w 0x6c06a8011004a 0x43bb878d0192 0x12bc03a80118012 0x21f42288060804b)))) (q (q (q (w 0x363c2db82371086 0x18600d84af00f6 0x9a03ac5b70f09 0x9f4012807500c2) (w 0x1b4c24a40258902 0xcf41b5853b04c6 0x4400788511932 0x249c3ea8754801f)) (q (w 0x44016842f0802 0x214400840278fc6 0xec356802a80c3 0x8dc3f68079011a) (w 0xae00d87e30fea 0xe3c1d680150e15 0xd2c015838900c2 0x6c3f187ed0f2a))) (q (q (w 0x28200ac7fb0fd2 0x155c0e28521034e 0x16342e38099067a 0x954079858910a2) (w 0x543cb8a4507ca 0x3c3fd80270fd2 0x1fd43ba87eb046e 0x6c008802d0fc6)) (q (w 0x940074015804a 0x7b40df80c2801f 0x18a41b5851d0712 0x444095848f0922) (w 0x9541f380a713c6 0xd1c14e80ef0346 0x44016801b0206 0x1c344578850804f))))))) (q (q (q (q (q (q (w 0x200419b801318fa 0x6c3bb88031026 0xafc28e40998022 0xbb4457888d0e4a) (w 0x132c2aa409b867a 0x14743208521044e 0x23b40f686db0c3a 0x26c03c8c5f0076)) (q (w 0x1e3c43e8871109a 0x67204dc237067a 0x2234389851d03da 0x28619e82ed115e) (w 0x132c28e85210cc5 0x1e44dc895d03da 0xcf419088430142 0x197445e865f056a))) (q (q (w 0x1df2050c2371386 0x26c11b80a103f6 0x1d442f340a18036 0x1dfc41e80d911da) (w 0x270c32e88a10142 0x26411b809b056a 0x5400780270036 0x230a04dc061004a)) (q (w 0x211c1958079115e 0x26c3c488571116 0x3c013809900c2 0x3e00d8025002a) (w 0xcf464c83971159 0x44016885100a6 0xd1c0864015801e 0x960078011005a)))) (q (q (q (w 0x1e4547838f0bd5 0x20044288053060a 0x1f8c3bb88031026 0x9400a800f0022) (w 0xac1cb8090804f 0x1fac4288053067a 0x3c008802d0eea 0x123a015c025002a)) (q (w 0x38448a82ad028a 0x61c00680590a92 0xe5c1b4836f0122 0x1e4428833d151e) (w 0x8dc20e8053060a 0x3c008802d0036 0x2660138025002a 0x211c15a80930f61))) (q (q (w 0x4404c88571116 0x9c0128015001e 0x8dc0fd40998056 0x1e243bf877d0f1e) (w 0x94013802b0132 0x85200ac01b002a 0x12ac5538a15083e 0x1054008800f002a)) (q (w 0x1054008400f8022 0x3e004800e802b 0x16dc05a83e30d95 0x960088103005a) (w 0x23fa013c46d10f9 0x9f40128d4f0b6e 0xb4077800f0036 0x1272012c1030022))))) (q (q (q (q (w 0x15e41c68a5f0bfa 0x246c454868501c6 0x197433288a10c9e 0x24bc12686848057) (w 0x81c0cf863f08fa 0xac401588e3051a 0x2d840438083055e 0x210c4608c5f0e82)) (q (w 0x10743d7885f10a6 0x353c2db823703ea 0x6c00780111b1e 0x1d4012827d0902) (w 0x940078076804b 0xbac48d80bc8057 0x21e42028a0d0caa 0x203c4ac89470492))) (q (q (w 0x28943cd84ad0036 0x44016800f004a 0x11f4119819e8107 0x26621489b50446) (w 0x2c46dd892d10f1 0x26e40087e30166 0x186405c892f10f1 0x1f8c04d814d1b8a)) (q (w 0x190a04dc801039e 0xae404d8099182a 0x148c22884550576 0x1e6c02180831026) (w 0x200c0e78801144a 0x2034404880b02ce 0xb43f18799100a 0x94015801b0022)))) (q (q (q (w 0xbac2d14083801e 0x251c2028a0d085a 0x12b400d8599101e 0x1fc451287970fea) (w 0x269204dc011005a 0x8dc2f484cb099e 0x155460a86d88143 0x64c0598436814f)) (q (w 0xfbc23e88a11252 0x302c45e8109010e 0x29c26584eb033e 0x114408c82c30582) (w 0x8dc04d87fb0a46 0x1fd43f887eb0fd2 0x6c3ca87ed0fe6 0x1c741d3842c810f))) (q (q (w 0x26e008801b10aa 0xe1c389807918bd 0x6c216838f074e 0x6c04d81f50022) (w 0x21d468e871a8137 0xbac374809b1086 0x9540ca8405141a 0x16644078959128e)) (q (w 0x21c2568011005a 0x8dc00780250056 0x82204dc01b0106 0x18ec1d1839f1252) (w 0x1f6402181230cba 0x34fc42289c3056a 0x29e42a88850dca 0x104435b833f0051)))))) (q (q (q (q (q (w 0x11341e88dba8053 0xe8c30c837512c6 0x1d2c071810b029a 0x132c0db85f10052) (w 0x2842f480990a4a 0x1e443887c30086 0x1c9411b81f5120a 0x71c0e240299a3a)) (q (w 0x2c414382850c8e 0x22a4471824901c2 0x24bc2fa865d0556 0xa431f8643117a) (w 0x21345b082af0562 0x440168d6b10e2 0xa600d81f5046e 0xad425d863b107d))) (q (q (w 0xb434f802908da 0x289400d82370022 0xa442f80268053 0x289405381f501d6) (w 0x6c1bc82370136 0x20c0438011005a 0x9e00780250056 0x251c2028a0d05d5)) (q (w 0x23c1544029901e 0xa44458099856a 0x3474019871f0dae 0x27c43f88470b72) (w 0x20c043802710ae 0x44016801b0056 0x9e012800f095a 0x65401488c90859)))) (q (q (q (w 0x1e3c2cc895904aa 0x1e143c3846d046e 0x1e043bb87890efe 0x12b401280270eea) (w 0x6c0078011005a 0x53c47289b4804b 0x2e4403c81cf036a 0x6c254805302e6)) (q (w 0x9e40587e30022 0x2ba43ab844b12b5 0x1b7c4cc86f300ae 0x1cb42c488130b1a) (w 0x95419883e7094e 0xa601681030f36 0xa440080930319 0x20344058803004e))) (q (q (w 0x6c00780110fc6 0x51a013c025098a 0xab4048844b00e6 0x214400680bf0932) (w 0x16e44a180d90912 0x384011854914ae 0x19740a781510222 0x190c45e85f51236)) (q (w 0x5c0da80790212 0xb425485e51722 0x94013801b0022 0x74574400d801e) (w 0x5e36386fd148e 0x14bc03c843f0e15 0x16342cd80170076 0x129c39685890ff6))))) (q (q (q (q (w 0x1e5c12a833107ce 0x8dc008802d0206 0x5e3f687950036 0x10c15681f91229) (w 0x1cc43cb807904c6 0x1eec02988510cf2 0x131401685bb083a 0x9401380110f2a)) (q (w 0x2343cb401d801a 0x1fec02487bb00a6 0x1fcc3f58017003a 0x940078011005a) (w 0x6c0138237001a 0x9541f3872c802f 0x65c0ca8586803b 0x16640168103003a))) (q (q (w 0x14c08287d6803b 0x1b940918023860a 0x3c0168855108a 0x44006801d004a) (w 0x98c15689b88053 0xae029885100f2 0x9c11b802903ea 0x3401280170036)) (q (w 0x3401287bb0022 0xee34f87a88053 0x4401681030f76 0x20fc23640438036) (w 0x3ac01181231ad6 0xde4053803b03ea 0x6c11b8011005a 0x3400b80290086)))) (q (q (q (w 0x1eec0078025004e 0x8a00bc00d004a 0x8e00881030b72 0x1b5c07785b90065) (w 0x3400b88570046 0x360128011005a 0xe3c2908d130bc1 0x18f408589d1055a)) (q (w 0x6d427285c500f2 0x2e44219805302e6 0x1e3c01582370952 0x1e1c236823703ea) (w 0x1e043bb87890efe 0x44012800d0eea 0x2400a801b001e 0x340458050801b))) (q (q (w 0x574421400f895e 0xad42db88c110a6 0x1ec240800f04fa 0x1bfa007c4af0036) (w 0x3442883ab08e6 0x94406b40158022 0x1b2c63082ad12ea 0x2fdc5b085c90b8a)) (q (w 0x8ac2b08ced00ca 0x150c1d585410e36 0x7d4428840f1a3a 0x353c46088091086) (w 0xb424080150b6e 0x3c008800d0036 0xbc031800a802b 0xeac19d838900f2)))))))) (q (q (w 0x214c40486cb10a2 0x40c2db87f110fa 0x540068011005a 0x210c0fa80988017) (w 0x1fc443e88c110a6 0x2c13e85b71a9e 0x283c00d800f002a 0x32005c00d0022)) (w 0x243c0b8400f83ae 0x203c4a38405027e 0x741e9800f095a 0x7c00d0022))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031647),(1,1008919570590990367),(2,1121528814138876018),(3,1139547610694828251),(4,33),(5,1008920123702247455),(6,1966287),(7,139103657648242),(8,2031823),(9,1292601819042373664),(12,136905372786909),(13,46),(15,2292172283452076112097323186913311),(16,5050916748231747758968175707029535),(22,16711803015),(24,6678442016945168629896),(26,74962034932788728581177458),(27,1085494515131949201),(30,76171219024834238442725490),(31,515043508537341656271311437958),(32,3925101312742167678799194081404364583195639833),(34,76171182081769100989030417),(35,127008760971369),(37,121510666289266),(38,18136064199188913963876366),(39,136903895761010),(46,1121525514597261459),(47,132506251952285),(48,1695948),(50,936862535705043083),(51,1139547610694664306),(52,9187564045425673199770),(53,53199119357152700186869899),(54,55500319686292758565149077836132638751),(56,1445717609303105568),(58,15435980830),(59,1053968771340427378),(64,37782510941170765541081120),(66,42041886261163275779932306602937540622),(68,8296213653474466247241273599811609),(71,1418702608608747552),(74,123159127212064),(75,990902972991135771),(78,1139547611097522321),(81,132506654916777),(82,15034073146),(84,2292177231887023076820097089806350),(85,136903493304434),(86,5050916748228279694517825171841056),(87,9335174029561348972757),(91,5132066196407250982662525256204318),(93,990912327967809675),(96,1139547611097317490),(98,9187564043220945027206),(99,1139547610694885595),(100,2031846),(101,5050916748226065918571603013451808),(102,126457662824562),(103,14161641672),(104,34155991763773754454695968),(105,1441255792191217696),(115,8671010166564472438919),(124,32156604310669429878189600942421055399524454105113),(128,132506923425997),(131,708167596528753335715554918431),(139,119857236664347),(146,4543725271080200331882919317602444),(179,128647155802155),(198,2312459644815663473041492838440974),(199,1053962164874338334),(209,9298240006262598221958),(215,41875712484228992996991608041315025010),(228,1360215739990261774),(230,9335106464016898244722),(231,119851062648859),(237,123705326968862),(279,1121526615115620416),(336,4169450606599229530144),(354,16643940382),(355,1139543211641249949),(361,124259512238194),(365,1085497266796888209),(377,14228750536),(398,15503794342),(420,120960977158258),(449,7342241034486023798816),(478,542281209391555010140188172302),(496,14698569842),(501,132506251927705),(506,1585335794821455904),(528,72845344589573134576918664),(541,18943669410322057190275958781101072418),(566,2535581007247792759326507889188896),(573,3407841001077535926276414782881841),(575,6775072593529606585026371066912782),(596,15705333875),(598,15705358563),(600,1062974317032202355),(620,15052993577442286829597),(632,986403230916870298),(650,123323420671525002857275424),(659,5050916748228279694518374927654944),(660,127558852821203),(663,1072086299564918101250582765585),(674,9187564032779745624237),(680,15503868039),(692,15100780689),(706,542281209981927381692559122446),(737,29319808793399880902377501),(750,1121528814071357554),(753,70727473587163584075661338),(757,309514329630138465305336471566),(760,15089887040847405711394),(761,279807093454649707523289243680),(762,3514655),(765,1855545175393820704),(773,15571148935),(796,10134569024),(805,1085494517749325969),(807,3383611),(808,37782510941167466200686609),(816,1135030266030170142),(819,3547457),(836,3481935),(845,1121528814205984976),(857,80273610948638),(859,1671321),(864,264946674421302465400494309390),(882,1053922586415644778),(886,15503999111),(897,1121528813870030962),(927,139103053766856),(971,80273610948666),(973,80273610948672),(974,11806208973589243494429),(978,981864992377716826),(982,1116976274834137118),(986,139104932995102),(1004,309514329630138468605683433504),(1064,2040012),(1076,9335137985368885264541),(1118,3383599),(1139,1585390220311003166),(1146,119857236893723),(1154,14508844018487257410519054),(1155,136354475909272),(1157,1139543212648366288),(1159,132505379938511),(1165,3514721),(1168,29319845686888028321480733),(1169,120406859235442),(1175,3416379),(1178,1134987379708313724),(1190,3416445),(1192,986399382491603098),(1199,3383631),(1224,594273483849566670856806195226),(1230,94905289007684416478355482),(1231,11806208971939372072977),(1235,51683349887643250088689678),(1244,19647258394225192691040270),(1249,11806479192865622065184),(1262,1139531664151781490),(1279,132505379938449),(1287,136905372786895),(1288,103915929870492),(1292,1080977166776803392),(1297,3579082717203525926944),(1298,128656753188978),(1300,1139539913039519898),(1316,1121528813870252208),(1319,3579028655864109285390),(1330,8634067138824910782578),(1334,1585320400450560032),(1346,37781330205425513064038426),(1363,136904701657257),(1373,1058466873409683661),(1393,309519165813032273038830600224),(1427,136904701657289),(1446,37783396411922745173442592),(1450,8265082710607321956496),(1456,19647258443765338347929626),(1483,139104932921525),(1492,96718677547955175890878481),(1493,1121528813870399654),(1498,113259361722383),(1505,129208119345182),(1507,113253993013263),(1509,10470252679),(1510,98967590600734),(1516,1139543212648366256),(1521,1058466873409249419),(1524,12987016787981905813536),(1526,1085466478122246174),(1537,11585037196439035723823),(1538,1135026959375114270),(1539,15771574302),(1544,129206643695786),(1545,1585329197751590944),(1567,127001244287006),(1659,23878683284360327426474001),(1661,11142761224169368928294),(1663,8265136755452319170704),(1678,264946673867810079443064709137),(1709,981883686357368922),(1718,1085481873164558512),(1773,36574175444396339576037408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x56006810100c1 0x1c2c29786ad07e9 0x1e5c42883ab00ca 0x1fac3fd87e9144a) (w 0xb43ca87ed0fc6 0x2c00d800f00ee 0x5e0068011002a 0x221468e80650e49)) (q (w 0x76409884d126a 0x1e6c03286510e19 0xeac00e88031002 0x1dc00b8a2510a2) (w 0x34005800f002a 0x8e00d8011005a 0x1c4c115807d1371 0x356c0fa80650a8a))) (q (q (w 0xeac17688450f4a 0x1b9403285e2804b 0x8ac6b68388804f 0x7d40268a8500f2) (w 0x9e15a83ab004e 0x69c20e82cf0249 0x1e94012806f00ca 0x9c0888123022e)) (q (w 0xeac00e8023056a 0x177400b8a2510a2 0xb4007801500ee 0x2c006801b0022) (w 0x2e008800d141e 0x1e44dc401780ea 0xcfc3828389046a 0x214448786b300ca)))) (q (q (q (w 0x300c12480ab144a 0x1dc15a877d011e 0x7d400b800f0f1e 0x6c01680150f0e) (w 0x1ddc3ba8011001a 0x44507800b0efe 0x240088415001a 0x12c451488508017)) (q (w 0x1c063860b0f36 0x16dc404822f07c6 0x400587ff077a 0x1c0e78a4e800f) (w 0xfc38640079006 0x25442788045030a 0x12c402d805505ce 0x8bc28c851d10a2))) (q (q (w 0x360d1834d083a 0x44408a80e70ead 0x20241f1800d149e 0x17ac40083bd0b6e) (w 0x2f1c00080071026 0x1ddc3ff88031432 0x1e005801b014a 0x174006cbe30d65)) (q (w 0x1ac166400f88ee 0x1742ef86b31422 0x24842f9844b0a42 0x3c3a681850566) (w 0x2e5c23f8079176a 0x16dc3c280c70c16 0x8dc3bf877b0732 0x3e0058003014a))))) (q (q (q (q (w 0x1ab42ef866701a5 0x2144609853b090a 0x442e1874c8023 0x22f44af800f0efa) (w 0x1e3411b85fb083a 0x1dfc3bd83991bb6 0x1c00180a50f12 0x1d32007c00b0036)) (q (w 0x112c232805d001a 0x139448d860b17d2 0x2b8c3c286650efa 0x1e3c2db89c30fb2) (w 0x8dc6ed878d001e 0x1dec3c4877f0732 0x6c05280070006 0x2c03340078016))) (q (q (w 0x3e1f08584801b 0x3440985eb1002 0x200c50c8bc70002 0x1f8c40687770ffe) (w 0x36003800b0036 0x2dc3c780711385 0x1dfc5e182370192 0xc3ba877b0f12)) (q (w 0x2c00d8007001a 0x264402c847a800f 0x61404b8447120a 0x59c3cd80bb0686) (w 0x2f1c406858507c6 0x1cfc00587ff1006 0x400380af05e6 0x107455386ed0eee)))) (q (q (q (w 0x6c2db8809164e 0x1c25487770002 0x73c3608800801b 0xa82008c00b0ffe) (w 0x344098523003e 0x6c5e385b70022 0x1ffc401880b1432 0x1c3cc880d0eee)) (q (w 0x11c068400d8016 0x33ec0da83990952 0x16dc3c285fb117a 0x1dfc3c3801b03ea) (w 0x34001877b0f12 0x360058007012a 0x28645e3800f0021 0x20343ff88031016))) (q (q (w 0x3400580070006 0x2dc3c6400f8036 0xe642368ddb0f1e 0x1dec3c4877f0f0e) (w 0x3c3ba87810eee 0x2c003800d0036 0x202c03f8010800f 0x2c3bb87ff0e1a)) (q (w 0x1c20a80c8801b 0x1f8c0838776801f 0xacc21d40118016 0x76c2b487ad0e9a) (w 0x2a438240158ede 0x30fc3be8015176a 0x16cc6038035046e 0x1e243ba87770ef6)))))) (q (q (q (q (q (w 0x1314003800b0f1a 0x105400d8001001e 0x6344054007800e 0x1f8c3bb8bc71002) (w 0x24003400f8016 0x5600082c4800f 0x112c33083e1035d 0x1e343c782b5169a)) (q (w 0x43bf87770eea 0xb1c5e640178016 0x5c0e6804b13ba 0xfac00580151786) (w 0x1c00080c9006e 0x2fb421086b6802b 0x5407680390062 0xe0a00ac001000e))) (q (q (w 0x2f3432580a3071e 0x12c0c789dd058e 0x16cc6038017039a 0x17c3bf878d002f) (w 0x1c064800b0ef6 0xc74067401d8002 0x7e2a881c3120e 0x54064805f003a)) (q (w 0x5c3bd4015800e 0x3243c680070016 0x400a817f0efe 0x5ec0bf80c9003e) (w 0xb9c4344015802a 0xab415a86b70f1e 0x30fc20881f519ee 0x1dd43c680070b66)))) (q (q (q (w 0x6c005877b0192 0x400a87050eee 0x197445e81c8802f 0x5c3d6899f180e) (w 0x54382801b176a 0x2c00087770f1a 0x44449188f4802b 0x12642f884d8802f)) (q (w 0x197453682d50516 0x193c11682311236 0x5c1548b610caa 0x33dc38281db0efe) (w 0x16cc61f80f103ea 0x1dec3c0876f0f1a 0x1ddc3a682b30016 0x239a00bc0010eea))) (q (q (w 0x23d41a480350896 0x30fc0fa82a90222 0x16cc603864f1236 0x1eb43ce865d0cca) (w 0xacc00d80c9002e 0x1dd43c680150e9a 0x2400580010eee 0xe00580028003)) (q (w 0xf84096863900d9 0x267401e880a802b 0x1a2400a8757025e 0x53c30c861d125e) (w 0x1ffc3f1804f0222 0x30440980cd178e 0xc00388090b6e 0x56000800b0036))))) (q (q (q (q (w 0x5400880131001 0x1c2db80c11026 0x6c00188091006 0x2008c0010016) (w 0x1ca2008c011082a 0x11d45e54013883a 0x3d442889231576 0x1c060803d0d66)) (q (w 0xf8400580cd0002 0x8b411880f8802b 0x193c542891b0cba 0x13c15281110caa) (w 0x1e1c16981f50492 0x1e043b78015095a 0xad400d80130ef6 0x1dfc2db80c10f1e))) (q (q (w 0x4003800b0f0a 0x5600887770eea 0x5e15a822d1445 0x1c14115852105b5) (w 0x25345d489c30baa 0x10435686a30cce 0x1dbc040828d002e 0x1df460282b50f02)) (q (w 0x304207878f002a 0x1ddc3ba877f0b6e 0x4c3c2800b0ef6 0x1c00080110036) (w 0x269a008c001082a 0x2d5467f8c11012e 0x2f64115841910a2 0x2c04e84f71216)))) (q (q (q (w 0x2140064013800e 0x1c341cd80130952 0x1ffc00384f7013a 0x6c0058bc71006) (w 0x14a2006c0010022 0x1a41de80c50962 0xe3c2f5880100ba 0x13dc117860b0d36)) (q (w 0x64409800b0ffe 0x22428a4013800e 0x190c2fa891b029e 0x59c5d581b50452) (w 0x107439980130952 0x200c5e3800d1026 0x1c3cc88050ffe 0x4008801b014a))) (q (q (w 0x3a006c0030016 0x842628007000a 0x6c00187ff1006 0x4003800b001a) (w 0xe00084150022 0x312002c7b5000d 0x13dc305805d17c6 0x2eac0da80ca801b)) (q (w 0xad43c384a903ea 0x343a6400f8f1e 0x1dfc29384650cc2 0x3c00c84150f1e) (w 0x44003801b000a 0xc3bb87750002 0x2994056877c800b 0xf1c4ff877f07f2))))))) (q (w 0x33dc3828bed1492 0x7d43da878f056a 0x30fc5e187030036 0x1dd43bb877b000a) (w 0x1c00580110006 0x90002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4069 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1070 u87 87) u93 93),(R u98 Z2161 98),Z3399⟩,⟨⟨Z310,Z4159,Z310,Z310⟩,(R u91 Z1381 91),Z2371,Z3668⟩,⟨(R Z590 u44 44),Z1778,Z2683,Z3895⟩,⟨Z821,(R (R Z1984 u47 47) u55 55),Z2948,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4095,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,(R u108 Z2262 108),Z3467⟩,⟨Z400,Z1453,Z2476,Z3758⟩,⟨Z633,(R u98 Z1829 98),Z2753,Z3915⟩,⟨(R u82 Z901 82),Z2026,Z2998,Z3994⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4126,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1224,(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨(R u65 Z443 65),Z1513,(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨Z719,Z1886,Z2793,Z3934⟩,⟨Z953,Z2054,(R u59 Z3080 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4142,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2343,Z3616⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3850⟩,⟨Z784,(R u34 Z1924 34),(R (R Z2906 u119 119) u128 128),Z3954⟩,⟨(R u82 Z1008 82),(R u107 Z2102 107),(R Z3229 u128 128),(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4073 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R u108 (R u107 Z2205 107) 108),Z3432⟩,⟨⟨Z318,Z4163,Z318,Z318⟩,Z1406,Z2377,Z3684⟩,⟨(R u108 Z607 108),Z1791,Z2699,(R Z3900 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u31 31) u55 55),(R u108 Z2268 108),Z3493⟩,⟨Z404,(R (R Z1471 u31 31) u61 61),Z2512,Z3762⟩,⟨Z643,(R u108 (R u98 Z1839 98) 108),Z2762,(R Z3919 u79 79)⟩,⟨(R u82 Z907 82),Z2039,Z3010,Z4000⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4130,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,(R (R Z2328 u111 111) u125 125),Z3560⟩,⟨(R u65 Z452 65),Z1545,(R u59 Z2602 59),Z3813⟩,⟨Z723,Z1893,Z2802,Z3938⟩,⟨(R u18 Z971 18),Z2059,(R u108 Z3117 108),(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨Z275,Z4147,Z275,Z275⟩,(R u82 Z1319 82),Z2357,Z3620⟩,⟨(R u91 Z541 91),(R u98 Z1736 98),Z2653,Z3857⟩,⟨Z789,(R u98 Z1938 98),(R Z2911 u128 128),Z3958⟩,⟨(R u82 Z1012 82),(R Z2115 u97 97),Z3321,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4077 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R u108 (R u107 Z2253 107) 108),Z3446⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4167,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1413,Z2381,Z3703⟩,⟨Z618,(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),Z2013,Z2972,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z139,Z4108,Z139,Z139⟩,Z1187,Z2283,Z3500⟩,⟨(R u1 Z420 1),Z1502,(R Z2539 u97 97),Z3767⟩,⟨(R (R Z667 u79 79) u93 93),Z1867,Z2778,(R Z3924 u93 93)⟩,⟨(R u82 Z914 82),Z2043,Z3017,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4134,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u91 Z1264 91),Z2332,Z3591⟩,⟨(R Z484 u2 2),Z1617,(R u59 Z2614 59),Z3826⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1901 u97 97),Z2871,Z3942⟩,⟨(R u18 Z981 18),Z2071,(R (R Z3199 u61 61) u64 64),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R u82 Z1329 82),Z2362,Z3639⟩,⟨(R u107 (R u91 Z548 91) 107),(R u98 Z1742 98),Z2666,Z3868⟩,⟨Z793,(R u98 Z1948 98),(R u59 Z2916 59),(R Z3962 u79 79)⟩,⟨Z1032,(R u34 Z2135 34),Z3328,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R u108 (R u107 Z2257 107) 108),Z3462⟩,⟨Z378,(R u91 Z1428 91),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3738⟩,⟨Z628,(R Z1824 u44 44),(R (R Z2747 u119 119) u125 125),Z3911⟩,⟨(R u18 Z887 18),Z2019,Z2992,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z172,Z4112,Z172,Z172⟩,Z1192,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨(R u1 Z426 1),Z1507,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨Z695,Z1877,Z2783,Z3930⟩,⟨Z936,Z2047,(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4138,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1288,Z2338,Z3602⟩,⟨Z497,(R (R Z1631 u31 31) u64 64),Z2636,Z3831⟩,⟨Z780,(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),Z3947⟩,⟨(R u82 Z997 82),(R u107 Z2093 107),(R (R Z3224 u125 125) u128 128),(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z300,Z4155,Z300,Z300⟩,(R u95 (R u91 Z1368 91) 95),Z2367,Z3652⟩,⟨Z573,Z1753,Z2679,Z3877⟩,⟨Z797,Z1958,(R u59 Z2928 59),(R Z3967 u79 79)⟩,⟨Z1044,(R u108 (R u98 Z2154 98) 108),Z3341,(R Z4063 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4070 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1076,(R u98 Z2163 98),Z3417⟩,⟨⟨Z314,Z4160,Z314,Z314⟩,(R u95 (R u91 Z1384 91) 95),Z2374,Z3670⟩,⟨(R Z591 u44 44),(R u107 Z1780 107),Z2690,Z3896⟩,⟨(R (R Z824 u79 79) u96 96),Z1997,Z2958,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4097,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),(R u108 Z2265 108),Z3488⟩,⟨Z401,Z1455,(R u108 Z2479 108),Z3759⟩,⟨Z634,(R u108 (R u98 Z1836 98) 108),Z2755,Z3916⟩,⟨(R u82 Z902 82),Z2028,Z3001,Z3997⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,Z1227,(R Z2324 u111 111),Z3542⟩,⟨(R u65 Z446 65),Z1515,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨Z720,Z1887,Z2794,Z3935⟩,⟨(R u91 Z963 91),Z2055,(R (R Z3097 u44 44) u64 64),Z4015⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4144,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2344,Z3617⟩,⟨Z513,(R u34 Z1720 34),(R (R Z2646 u119 119) u123 123),Z3852⟩,⟨Z785,(R u98 Z1932 98),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨(R u82 Z1009 82),(R u107 Z2103 107),Z3317,(R (R Z4050 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3434⟩,⟨⟨Z320,Z4164,Z320,Z320⟩,Z1407,Z2378,Z3686⟩,⟨(R u108 Z610 108),(R u107 Z1792 107),Z2700,(R Z3902 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2009 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u108 Z2269 108),Z3495⟩,⟨Z405,(R (R Z1473 u31 31) u61 61),Z2525,Z3763⟩,⟨Z651,(R u98 Z1841 98),Z2767,Z3920⟩,⟨(R u82 Z909 82),Z2040,Z3013,Z4003⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,Z2329,Z3561⟩,⟨Z455,Z1546,(R u59 Z2603 59),Z3814⟩,⟨Z726,Z1894,Z2804,Z3939⟩,⟨(R u18 Z972 18),Z2063,(R (R Z3119 u123 123) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z276,Z4148,Z276,Z276⟩,(R u82 Z1323 82),Z2358,Z3632⟩,⟨(R u107 Z542 107),(R u98 Z1737 98),Z2654,Z3860⟩,⟨Z790,(R u98 Z1942 98),Z2912,Z3959⟩,⟨Z1021,Z2117,Z3323,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4078 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),(R u108 (R u107 Z2254 107) 108),Z3451⟩,⟨(R (R Z352 u79 79) u87 87),(R Z1418 u27 27),Z2435,Z3706⟩,⟨Z620,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R u82 (R u65 Z862 65) 82),Z2014,Z2977,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z146,Z4109,Z146,Z146⟩,Z1189,Z2294,Z3505⟩,⟨(R u1 Z421 1),Z1503,Z2541,Z3771⟩,⟨(R (R Z668 u79 79) u93 93),Z1868,Z2779,(R Z3925 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2044,(R u63 (R u59 Z3019 59) 63),Z4007⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4135,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u91 Z1265 91),Z2333,Z3594⟩,⟨Z486,(R (R Z1628 u31 31) u64 64),Z2623,Z3827⟩,⟨Z777,(R Z1903 u97 97),(R (R Z2880 u55 55) u64 64),(R Z3943 u87 87)⟩,⟨(R u18 Z983 18),Z2083,(R (R Z3200 u61 61) u64 64),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,(R u82 Z1332 82),Z2363,Z3641⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z3873⟩,⟨Z794,(R u98 Z1949 98),Z2922,(R (R Z3963 u79 79) u87 87)⟩,⟨Z1037,(R u108 (R u98 Z2145 98) 108),Z3335,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R u108 (R u107 Z2258 107) 108),Z3463⟩,⟨Z387,(R u91 Z1429 91),(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z630,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u18 Z890 18),Z2020,Z2994,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z184,Z4113,Z184,Z184⟩,Z1197,(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨(R u65 Z437 65),Z1509,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z700,Z1880,Z2787,Z3931⟩,⟨(R Z941 u27 27),Z2051,Z3071,Z4011⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4139,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1290 18),Z2339,Z3613⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3832⟩,⟨Z781,(R u34 Z1916 34),Z2897,Z3949⟩,⟨(R u82 Z999 82),(R u107 Z2094 107),(R (R Z3225 u125 125) u128 128),(R Z4030 u87 87)⟩⟩,⟨⟨⟨Z307,Z4156,Z307,Z307⟩,(R u95 (R u91 Z1372 91) 95),Z2368,Z3654⟩,⟨Z579,Z1765,Z2680,Z3878⟩,⟨Z814,(R (R Z1979 u47 47) u55 55),Z2932,(R Z3969 u79 79)⟩,⟨Z1046,(R u108 (R u98 Z2157 98) 108),Z3351,(R Z4064 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4071 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R u108 (R u107 Z2198 107) 108),Z3424⟩,⟨⟨Z315,Z4161,Z315,Z315⟩,(R (R u91 Z1391 91) u123 123),Z2375,Z3680⟩,⟨(R u108 Z600 108),(R u107 Z1789 107),Z2691,(R Z3897 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R (R Z2005 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4099,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),(R u108 Z2266 108),Z3489⟩,⟨Z402,(R (R Z1469 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3760⟩,⟨Z637,(R u98 Z1837 98),Z2756,Z3917⟩,⟨(R u82 Z903 82),Z2029,Z3003,Z3998⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4128,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨(R u65 Z449 65),Z1516,Z2594,Z3808⟩,⟨Z721,Z1888,Z2795,Z3936⟩,⟨(R Z966 u87 87),Z2056,(R u108 Z3111 108),Z4016⟩⟩,⟨⟨⟨Z244,Z4145,Z244,Z244⟩,(R u18 Z1305 18),Z2345,Z3618⟩,⟨Z517,(R u34 (R Z1729 u2 2) 34),Z2647,Z3854⟩,⟨Z786,(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128),Z3956⟩,⟨(R u82 Z1010 82),(R u107 Z2106 107),Z3318,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4075 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R u108 (R u107 Z2250 107) 108),Z3439⟩,⟨⟨Z330,Z4165,Z330,Z330⟩,Z1411,Z2379,Z3688⟩,⟨(R u108 Z611 108),(R Z1795 u97 97),Z2710,(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),Z2965,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1184,(R u108 Z2275 108),Z3496⟩,⟨Z406,Z1500,(R Z2537 u97 97),Z3764⟩,⟨Z653,Z1852,Z2768,Z3921⟩,⟨(R u82 Z910 82),Z2041,Z3015,Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4132,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1254,Z2330,Z3582⟩,⟨Z471,(R (R Z1547 u93 93) u96 96),(R u59 Z2608 59),Z3817⟩,⟨(R (R Z747 u31 31) u47 47),Z1898,Z2805,(R Z3940 u79 79)⟩,⟨(R u18 Z973 18),Z2064,Z3177,(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z277,Z4149,Z277,Z277⟩,(R u82 Z1325 82),Z2359,Z3633⟩,⟨(R u91 Z546 91),(R u98 Z1739 98),Z2664,Z3861⟩,⟨Z791,(R u98 Z1943 98),(R u59 Z2914 59),Z3960⟩,⟨Z1023,(R u34 Z2122 34),Z3325,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4079,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1109 82),(R u108 (R u107 Z2255 107) 108),Z3452⟩,⟨Z353,(R u91 Z1423 91),Z2450,Z3733⟩,⟨Z621,(R u34 Z1803 34),(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨(R u82 (R u65 Z864 65) 82),Z2016,Z2978,(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z150,Z4110,Z150,Z150⟩,Z1190,(R (R Z2297 u47 47) u61 61),Z3517⟩,⟨(R u1 Z423 1),Z1504,(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R (R Z670 u79 79) u93 93),Z1874,Z2781,Z3926⟩,⟨Z917,Z2045,(R u63 (R u59 Z3023 59) 63),Z4008⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1277 91),Z2335,Z3595⟩,⟨Z488,(R (R Z1629 u31 31) u64 64),Z2624,Z3829⟩,⟨Z778,(R Z1904 u97 97),(R (R Z2881 u55 55) u64 64),(R Z3945 u93 93)⟩,⟨(R u18 Z984 18),(R Z2088 u43 43),(R (R Z3201 u61 61) u64 64),(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z289,Z4153,Z289,Z289⟩,(R u82 Z1334 82),Z2364,Z3644⟩,⟨(R u107 (R u91 Z558 91) 107),Z1746,Z2671,Z3874⟩,⟨Z795,(R u98 Z1950 98),(R u59 Z2926 59),(R (R Z3965 u79 79) u93 93)⟩,⟨Z1038,(R u98 Z2148 98),Z3337,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u108 (R u107 Z2259 107) 108),Z3464⟩,⟨Z391,(R u91 Z1430 91),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3741⟩,⟨Z631,(R u108 (R u98 Z1827 98) 108),(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u18 Z891 18),Z2021,Z2995,Z3991⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,Z1200,Z2311,Z3536⟩,⟨(R u65 Z440 65),Z1510,(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨Z711,Z1881,Z2788,Z3932⟩,⟨(R u91 Z951 91),Z2052,(R u59 Z3073 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4140,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1293 18),Z2341,Z3614⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨Z782,(R u34 Z1917 34),Z2901,Z3951⟩,⟨(R u82 Z1000 82),Z2096,(R (R Z3226 u125 125) u128 128),(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z308,Z4157,Z308,Z308⟩,(R u95 (R u91 Z1378 91) 95),Z2369,Z3661⟩,⟨(R Z587 u44 44),(R Z1770 u43 43),Z2681,Z3879⟩,⟨Z816,(R (R Z1982 u47 47) u55 55),Z2946,(R Z3971 u79 79)⟩,⟨Z1048,(R u108 (R u98 Z2158 98) 108),Z3372,(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4072 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u108 (R u107 Z2200 107) 108),Z3427⟩,⟨⟨Z317,Z4162,Z317,Z317⟩,Z1394,Z2376,Z3682⟩,⟨(R u108 Z606 108),(R u107 Z1790 107),Z2697,Z3899⟩,⟨(R (R Z828 u79 79) u96 96),(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),(R u108 Z2267 108),Z3491⟩,⟨Z403,(R (R Z1470 u31 31) u61 61),Z2488,Z3761⟩,⟨Z638,(R u98 Z1838 98),Z2757,Z3918⟩,⟨(R u82 Z906 82),Z2031,Z3004,Z3999⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1230 u87 87) u96 96),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨(R u65 Z450 65),Z1525,(R u59 Z2596 59),Z3809⟩,⟨Z722,Z1892,Z2799,Z3937⟩,⟨Z970,Z2057,(R u108 Z3113 108),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4146,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1306 18),Z2356,Z3619⟩,⟨(R (R Z536 u27 27) u43 43),(R u98 Z1735 98),Z2652,Z3856⟩,⟨Z787,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z3957⟩,⟨(R u82 Z1011 82),Z2109,Z3319,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4076 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R u108 (R u107 Z2252 107) 108),Z3445⟩,⟨⟨Z333,Z4166,Z333,Z333⟩,Z1412,Z2380,Z3697⟩,⟨Z612,Z1799,(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z2966,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4107,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,Z2276,Z3498⟩,⟨(R u1 Z417 1),Z1501,(R Z2538 u97 97),Z3765⟩,⟨(R (R Z665 u79 79) u93 93),Z1866,Z2776,(R Z3922 u87 87)⟩,⟨(R u82 Z912 82),Z2042,Z3016,Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4133,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1259 u27 27),Z2331,Z3589⟩,⟨Z472,(R (R Z1548 u93 93) u96 96),(R u59 Z2609 59),Z3823⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1900 u97 97),Z2859,Z3941⟩,⟨(R u18 Z974 18),Z2070,(R (R Z3198 u61 61) u64 64),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z282,Z4150,Z282,Z282⟩,(R u82 Z1328 82),Z2361,Z3635⟩,⟨(R u107 Z547 107),(R u98 Z1740 98),Z2665,Z3866⟩,⟨Z792,(R u98 Z1944 98),(R u59 Z2915 59),(R Z3961 u79 79)⟩,⟨Z1025,(R u34 Z2125 34),Z3327,(R Z4058 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),(R u108 (R u107 Z2256 107) 108),Z3460⟩,⟨Z377,(R u91 Z1424 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3735⟩,⟨Z622,(R u34 Z1811 34),Z2732,Z3910⟩,⟨(R u82 (R u65 Z866 65) 82),Z2017,Z2989,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4111,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1191,(R (R Z2299 u47 47) u61 61),Z3519⟩,⟨(R u1 Z424 1),Z1506,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z694,Z1875,Z2782,Z3928⟩,⟨Z924,Z2046,(R u63 (R u59 Z3029 59) 63),Z4009⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4137,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1286 u93 93),Z2336,Z3596⟩,⟨Z491,(R (R Z1630 u31 31) u64 64),Z2630,Z3830⟩,⟨Z779,Z1905,(R (R Z2883 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨(R u18 Z985 18),(R u107 Z2091 107),Z3223,(R Z4028 u87 87)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4154,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1337,Z2365,Z3651⟩,⟨Z565,Z1752,Z2678,Z3875⟩,⟨Z796,Z1955,(R u59 Z2927 59),(R (R Z3966 u79 79) u96 96)⟩,⟨Z1043,(R u98 Z2151 98),Z3339,(R Z4062 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R u108 Z2261 108),Z3465⟩,⟨Z398,(R Z1446 u96 96),(R u108 Z2472 108),Z3756⟩,⟨Z632,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),Z2025,Z2997,Z3993⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4125,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1202,Z2320,Z3538⟩,⟨(R u65 Z441 65),Z1512,(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨Z718,Z1882,Z2789,Z3933⟩,⟨(R u91 Z952 91),Z2053,(R u59 Z3075 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4141,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),Z2342,Z3615⟩,⟨(R Z511 u66 66),(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3849⟩,⟨Z783,(R u34 Z1922 34),Z2904,Z3952⟩,⟨(R u82 Z1007 82),Z2100,(R (R Z3227 u125 125) u128 128),(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z309,Z4158,Z309,Z309⟩,(R u95 (R u91 Z1379 91) 95),Z2370,Z3665⟩,⟨(R Z588 u44 44),(R u107 Z1777 107),Z2682,Z3881⟩,⟨Z818,(R (R Z1983 u47 47) u55 55),Z2947,(R Z3972 u79 79)⟩,⟨Z1059,(R u98 Z2160 98),Z3395,(R Z4067 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
