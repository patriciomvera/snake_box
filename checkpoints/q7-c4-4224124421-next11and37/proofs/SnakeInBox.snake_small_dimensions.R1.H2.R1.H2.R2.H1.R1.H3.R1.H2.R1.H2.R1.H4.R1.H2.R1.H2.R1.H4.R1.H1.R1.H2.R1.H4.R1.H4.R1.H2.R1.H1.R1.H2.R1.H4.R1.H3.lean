import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11812593830) (lf 14832804051) (lf 3539291)) (node (lf 7674638256168252833928) (lf 3825655859) (lf 15638225063) (lf 105563317338136)) (node (lf 85837127663781805736280076) (lf 95509714830349899516968988) (lf 64329148424243) (lf 15369355310)) (node (lf 11745435815) (lf 5436416009) (lf 3326211) (lf 704590))) (node (node (lf 11208417415) (lf 132503030849705) (lf 66526963769431) (lf 3309933)) (node (lf 86321931657363) (lf 66524816023607) (lf 9150666052578913616040) (lf 100066027552796)) (node (lf 10738679958) (lf 139100905906333) (lf 134706483601589) (lf 131953610063926)) (node (lf 12416589993) (lf 128656552321218) (lf 3227941) (lf 16643981398))) (node (node (lf 2885902347) (lf 63225878470707) (lf 53332555817045) (lf 3219847)) (node (lf 819738705199775878) (lf 106115288703129) (lf 62129722712109) (lf 11678277678)) (node (lf 12953329809) (lf 106115490054320) (lf 8121131113) (lf 138550948364346)) (node (lf 129204227498123) (lf 15906513101) (lf 3309875) (lf 15705350250))) (node (node (lf 5301985297) (lf 1482805) (lf 1585320401323098144) (lf 13087408144)) (node (lf 32437539397651) (lf 1414162721943142426) (lf 8855504637150434525356) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 1679555) (lf 1711436585663037532) (lf 704579)) (node (lf 7315365933) (lf 132505178579089) (lf 3178821) (lf 138554706460786)))) (node (node (node (lf 1597575) (lf 35737416622121) (lf 14564368533) (lf 3473761)) (node (lf 5570453523) (lf 101717107957911) (lf 15168225446) (lf 10201251864)) (node (lf 121506572230805) (lf 139101174472891) (lf 134706483585203) (lf 136351119769646)) (node (lf 100617059360903) (lf 15638012103) (lf 3547567) (lf 15704342606))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 66526963769429) (lf 3408241)) (node (lf 117110136348821) (lf 66524816023593) (lf 1630362445917274154) (lf 13087506460)) (node (lf 35736342732817) (lf 9298010295745849426076) (lf 9298276040563618513076) (lf 105565599039546)) (node (lf 15637749897) (lf 5436448843) (lf 3162407) (lf 15704342618))) (node (node (lf 11476885643) (lf 133602945179827) (lf 68725718605853) (lf 3473789)) (node (lf 84628054252200188107210772) (lf 136902151184553) (lf 139104396091627) (lf 12885426211)) (node (lf 106113677861009) (lf 1597507) (lf 8121032761) (lf 12885606464)) (node (lf 129205167022219) (lf 15906480269) (lf 3391803) (lf 16242221170))) (node (node (lf 1187857) (lf 4094107701) (lf 1859683) (lf 9664462864)) (node (lf 50031738707979) (lf 103366643826858) (lf 1657386792527921232) (lf 16644333688)) (node (lf 1482921) (lf 1876169) (lf 139104664527069) (lf 786499)) (node (lf 15906218155) (lf 1728595) (lf 3162443) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 62126769446957) (lf 5973401683) (lf 3309923)) (node (lf 14161191059) (lf 101167352135846) (lf 13282196222757233557544) (lf 15369175064)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 133605831098546) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 14027399305) (lf 3522833) (lf 16912449614))) (node (node (lf 92919001391241) (lf 132504104607913) (lf 119311240331416) (lf 3539313)) (node (lf 1237015) (lf 101717107974297) (lf 130307900137643) (lf 10469769244)) (node (lf 53328528744465) (lf 35737953509409) (lf 991347) (lf 12482953274)) (node (lf 58827831894059) (lf 7315529805) (lf 3162411) (lf 16912449626))) (node (node (lf 9887797121271134789642) (lf 133603213631667) (lf 139103053717661) (lf 83572547584016)) (node (lf 119307817394325) (lf 9150449853405433594024) (lf 139104127639725) (lf 1335374)) (node (lf 417827) (lf 811075) (lf 136905641238713) (lf 15369502784)) (node (lf 8633913990596238000266) (lf 53331750412365) (lf 3277117) (lf 131957099724906))) (node (node (lf 97316510998665) (lf 16443154611) (lf 827491) (lf 136349106503696)) (node (lf 12550643867) (lf 1548349) (lf 132507057856721) (lf 102266258800686)) (node (lf 1876149) (lf 1026937276964864194) (lf 139104597409980) (lf 15705071722)) (node (lf 15906349229) (lf 133604958691475) (lf 3408207) (lf 15906349229)))) (node (node (node (lf 319495) (lf 97318524526737) (lf 5839052823) (lf 3391851)) (node (lf 12013756563) (lf 1515577) (lf 16712016073) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 136905641320661) (lf 12214550582)) (node (lf 11879653543) (lf 1663051) (lf 3490077) (lf 1876054))) (node (node (lf 900812294652502150) (lf 8855301943827497320616) (lf 1558296054712647706) (lf 3309943)) (node (lf 12282175639) (lf 136902151184567) (lf 129207784521898) (lf 133051376877596)) (node (lf 10805813393) (lf 1441187618644951072) (lf 942135) (lf 128655343566906)) (node (lf 96218878664843) (lf 14832738507) (lf 3457327) (lf 16107044960))) (node (node (lf 95118293082253) (lf 8929061901273753084066) (lf 53332555800609) (lf 100065222246416)) (node (lf 7969822190145161576596) (lf 33539064422427) (lf 132507057627309) (lf 786467)) (node (lf 1466531) (lf 1859779) (lf 136905574121656) (lf 136352327729216)) (node (lf 7315234859) (lf 62127843434513) (lf 3473729) (lf 133057014022256))) (node (node (lf 792721505079361672) (lf 16443220149) (lf 1876195) (lf 10939990040)) (node (lf 12550627467) (lf 68723839311931) (lf 132506990543024) (lf 11677581358)) (node (lf 30239724199943) (lf 12027664485213765386246) (lf 3162371) (lf 16643981379)) (node (lf 1360113478899417126) (lf 5973385237) (lf 3391835) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 11745444006) (lf 16443416787) (lf 3318163)) (node (lf 3422724115) (lf 3825655847) (lf 15571108038) (lf 10201096216)) (node (lf 88521223397525) (lf 106115557187765) (lf 7718330419) (lf 128654538260526)) (node (lf 100616656707719) (lf 7047159881) (lf 3350935) (lf 737358))) (node (node (lf 13355901063) (lf 106114751783057) (lf 53332287348761) (lf 3342701)) (node (lf 99516339626131) (lf 35737953542169) (lf 1925227) (lf 102265050841116)) (node (lf 1318945) (lf 7084401006900703232156) (lf 139104933028053) (lf 133053121708086)) (node (lf 11879653513) (lf 112163810721930) (lf 3260709) (lf 16912449622))) (node (node (lf 10403029131) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3375485)) (node (lf 1253401) (lf 136902151184565) (lf 110016382146554406048989228) (lf 12214255651)) (node (lf 88521223381137) (lf 106115490054304) (lf 8121131097) (lf 12885450816)) (node (lf 102816082649227) (lf 14027432077) (lf 3326259) (lf 16107044965))) (node (node (lf 5301985291) (lf 3825639475) (lf 1585320401323032608) (lf 9664315408)) (node (lf 32437539397643) (lf 103916399648939) (lf 9298226494919463764140) (lf 16241279011)) (node (lf 1417379) (lf 1745091) (lf 1711436585663037500) (lf 1597526)) (node (lf 11879686315) (lf 132505178546321) (lf 3293509) (lf 138555109113976)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 16443482325) (lf 3490145)) (node (lf 10134659219) (lf 101717107859607) (lf 1908841) (lf 10201284632)) (node (lf 121506572230797) (lf 103916399665309) (lf 134156727894226) (lf 138550143057966)) (node (lf 12282355879) (lf 13490512009) (lf 3293453) (lf 16107044942))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 66526963769369) (lf 3457393)) (node (lf 954848893111279762) (lf 66524816023577) (lf 1630361895557480490) (lf 10469621788)) (node (lf 53328528777233) (lf 9298023808193998979228) (lf 9150688575524852891828) (lf 12482797626)) (node (lf 8560118009301034123400) (lf 6241755211) (lf 3211559) (lf 16107044954))) (node (node (lf 13624369291) (lf 102816485367955) (lf 68725987057749) (lf 3506557)) (node (lf 84628054252200188107210760) (lf 136902151184537) (lf 132507057873101) (lf 12886237248)) (node (lf 864779649611399312) (lf 581699) (lf 8120901689) (lf 12885639232)) (node (lf 6862972516324592599178) (lf 5436465227) (lf 3473723) (lf 16643981413))) (node (node (lf 3288604689) (lf 12416622771) (lf 13060808269526108487714) (lf 15369109520)) (node (lf 10404224881745549475850) (lf 103366643826842) (lf 1657386792527921200) (lf 16912449571)) (node (lf 1876137) (lf 1745101) (lf 139104664527037) (lf 1597536)) (node (lf 12685025453) (lf 50033618231379) (lf 3195211) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 62126769446953) (lf 5973401671) (lf 3342691)) (node (lf 10403111059) (lf 101167352135830) (lf 16712081641) (lf 128653061865496)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 2007157) (lf 13087719478)) (node (lf 1384489) (lf 15638143177) (lf 3375385) (lf 737366))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 51133398278171) (lf 3309941)) (node (lf 10268893331) (lf 136901614297269) (lf 129758144512202) (lf 15369207836)) (node (lf 53330676293657) (lf 1441187618913452080) (lf 991319) (lf 12482986042)) (node (lf 90068884478223274941366282) (lf 5436448781) (lf 3244331) (lf 827488))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 139103053652125) (lf 85771570872336)) (node (lf 119309428072601) (lf 9150418326558640242840) (lf 130307900154029) (lf 704547)) (node (lf 811043) (lf 1630403) (lf 136905641107641) (lf 128655746220096)) (node (lf 1417261) (lf 53331750412361) (lf 3350935) (lf 133056611369066))) (node (node (lf 114910844559501) (lf 12685090997) (lf 860261) (lf 138548129792016)) (node (lf 102814874558611) (lf 35738222026805) (lf 132506789224625) (lf 105564793733166)) (node (lf 1026919682631073954) (lf 1630279) (lf 139104597278908) (lf 16107044931)) (node (lf 15906218125) (lf 116562394103954) (lf 3539279) (lf 15906218125)))) (node (node (node (lf 581639) (lf 132503030849709) (lf 12617969311018801217558) (lf 3457387)) (node (lf 14161240211) (lf 35737953558581) (lf 16712016041) (lf 138548666662936)) (node (lf 1319067) (lf 139101174472877) (lf 136905641320629) (lf 12214599734)) (node (lf 12416524455) (lf 58829979639883) (lf 3522845) (lf 15704342614))) (node (node (lf 1138699) (lf 8855234388183685070992) (lf 1558296054712582170) (lf 3342711)) (node (lf 100615582834823) (lf 101717107875993) (lf 1941613) (lf 136349911810076)) (node (lf 12953329821) (lf 106115557171377) (lf 712759) (lf 131953878499386)) (node (lf 129204361732267) (lf 15906480331) (lf 3506479) (lf 16241279072))) (node (node (lf 112710479126669) (lf 8929043885775664726162) (lf 53332555735073) (lf 102264245534736)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 139104127393965) (lf 1335392)) (node (lf 1859747) (lf 630857) (lf 136905573990584) (lf 138551351017536)) (node (lf 4094042157) (lf 62128917192781) (lf 3506497) (lf 136355548954736))) (node (node (lf 936836693155217544) (lf 16443154581) (lf 1908965) (lf 95667712540696)) (node (lf 837755303000948874) (lf 33539064504349) (lf 132506722107568) (lf 11677646894)) (node (lf 10846928731713944436742) (lf 109964519030918) (lf 3187075) (lf 16644595832)) (node (lf 97318524510375) (lf 6241820693) (lf 3440987) (lf 97318524510375))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 14832836821) (lf 3375457)) (node (lf 3422773267) (lf 3691405351) (lf 15571108006) (lf 13087473688)) (node (lf 121506840682651) (lf 106115557187757) (lf 7718199347) (lf 131953073193006)) (node (lf 12282306727) (lf 14027399367) (lf 3482023) (lf 786510))) (node (node (lf 13356032135) (lf 132504104607919) (lf 48934106505241) (lf 3285391)) (node (lf 99516339658901) (lf 66524816023605) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 35736342732825) (lf 9298023808194401697948) (lf 139104933028021) (lf 136351656640566)) (node (lf 15637815465) (lf 128656485138570) (lf 3309861) (lf 786522))) (node (node (lf 11476770955) (lf 102816619602099) (lf 68725987057755) (lf 3391869)) (node (lf 48932092846101) (lf 136901614280857) (lf 110016824868412175078228012) (lf 12215148598)) (node (lf 106113677893785) (lf 106115489988768) (lf 8121131065) (lf 13087801408)) (node (lf 129205167055019) (lf 15906611405) (lf 3211577) (lf 16108003440))) (node (node (lf 5301985287) (lf 3557187605) (lf 1585320401054597152) (lf 9664380944)) (node (lf 50031738724379) (lf 103916399648923) (lf 9298240007367613317292) (lf 16241680498)) (node (lf 1482915) (lf 1679561) (lf 1711436585662906428) (lf 737347)) (node (lf 12684992683) (lf 131955422757064) (lf 3342661) (lf 12684992683)))) (node (node (node (lf 1335435) (lf 62126769446959) (lf 14832803989) (lf 3514795)) (node (lf 10403094675) (lf 100617327796375) (lf 66528037642313) (lf 10201333784)) (node (lf 121508719763613) (lf 139100906021045) (lf 134156727894194) (lf 102266795671606)) (node (lf 11745419399) (lf 14564335817) (lf 3244303) (lf 16241279054))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 136903762026649) (lf 3482023)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 130307900334283) (lf 10469687324)) (node (lf 53330676293661) (lf 1581121) (lf 9298262528114529304756) (lf 13087752250)) (node (lf 1400875) (lf 7315497035) (lf 3309863) (lf 16241279066))) (node (node (lf 13624500363) (lf 133603213615283) (lf 68725987057741) (lf 3539325)) (node (lf 119307280507029) (lf 136901614182553) (lf 132507057873069) (lf 1335363)) (node (lf 319523) (lf 614467) (lf 66527500640313) (lf 12885688384)) (node (lf 8633913991695816810658) (lf 1504246261309063238) (lf 3506491) (lf 16644874360))) (node (node (lf 5436088337) (lf 12685058227) (lf 16309379299) (lf 131951059927056)) (node (lf 10537361555) (lf 103366643761306) (lf 1657386792527724592) (lf 16912769148)) (node (lf 1482925) (lf 1876173) (lf 139104664395965) (lf 1876163)) (node (lf 11879686285) (lf 63228026216531) (lf 3244363) (lf 11879686285)))) (node (node (node (lf 873787397950750854) (lf 62126769446929) (lf 5839151175) (lf 3342697)) (node (lf 12013723795) (lf 101167352037526) (lf 16175145161) (lf 131951596797976)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 112434528969722038816768052) (lf 12214452278)) (node (lf 3825606697) (lf 14564270217) (lf 3244315) (lf 786518))) (node (node (lf 110512261177481) (lf 132504104607889) (lf 50033349713947) (lf 3342709)) (node (lf 100615582834835) (lf 106115288719529) (lf 129758144512170) (lf 128653330300956)) (node (lf 53330676293649) (lf 1441187618913452064) (lf 991287) (lf 12483035194)) (node (lf 90068884532266470469812234) (lf 7315628109) (lf 3359023) (lf 1876064))) (node (node (lf 95117487743115) (lf 133603213598867) (lf 138553297895628) (lf 10939924496)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 139104396091597) (lf 1335382)) (node (lf 1368227) (lf 1663171) (lf 136904835801273) (lf 131954281152576)) (node (lf 4094009387) (lf 62128917192783) (lf 3375425) (lf 136355146301546))) (node (node (lf 114910844559497) (lf 16443187381) (lf 893029) (lf 85772107743256)) (node (lf 102814874558603) (lf 35738222026797) (lf 132506990739664) (lf 11677491246)) (node (lf 1368103) (lf 47834058006599) (lf 139104060407996) (lf 16107724912)) (node (lf 8707709976289488486540) (lf 7852433491) (lf 3424599) (lf 8707709976289488486540)))) (node (node (node (lf 11208302727) (lf 106114751783081) (lf 1777753) (lf 3506539)) (node (lf 14161436819) (lf 35737953558569) (lf 136905372803273) (lf 10940022812)) (node (lf 1319063) (lf 139101174472861) (lf 139104664576213) (lf 15369420854)) (node (lf 11342766217) (lf 99739700883462732043010058) (lf 3178789) (lf 16107044950))) (node (node (lf 221195) (lf 8855301943827363070096) (lf 1558295504352788506) (lf 3449251)) (node (lf 12282159251) (lf 136901614297257) (lf 68727060930667) (lf 138548935098396)) (node (lf 10805780625) (lf 106115557171361) (lf 1684412238985347126) (lf 133053390143546)) (node (lf 102815948431499) (lf 13758980237) (lf 3522863) (lf 16643981408))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 53332287299617) (lf 105562780467216)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 9298240007368016167116) (lf 1876131)) (node (lf 434217) (lf 11953940565911115726914) (lf 136904768684216) (lf 639043)) (node (lf 3288702989) (lf 62128917192777) (lf 3522881) (lf 138554572243056))) (node (node (lf 936845490254913676) (lf 9002857885867424759956) (lf 1941733) (lf 100065759117336)) (node (lf 1286173) (lf 68723570860061) (lf 1990771) (lf 11677679662)) (node (lf 100617059377319) (lf 1646665) (lf 3227907) (lf 16912449603)) (node (lf 96768768688294) (lf 7852433429) (lf 3473755) (lf 96768768688294))))) (node (node (node (node (lf 1335431) (lf 35737416622125) (lf 16443449557) (lf 3408225)) (node (lf 5570256915) (lf 101717107957927) (lf 15570878630) (lf 10201186328)) (node (lf 103914386186389) (lf 106115557187741) (lf 134706483716275) (lf 133052584837166)) (node (lf 11342766215) (lf 14564270279) (lf 3514795) (lf 1876046))) (node (node (lf 891803995751907463) (lf 132503030849681) (lf 66526426882073) (lf 3375473)) (node (lf 117108525703317) (lf 35737953443865) (lf 1630362445917470762) (lf 10469531676)) (node (lf 53328528777241) (lf 9298023808194401632412) (lf 136905641074869) (lf 138550679928886)) (node (lf 15637881001) (lf 1679437) (lf 3326245) (lf 1876058))) (node (node (lf 13624254603) (lf 100617462112403) (lf 53332555816989) (lf 3416479)) (node (lf 48932092911641) (lf 106115288604825) (lf 110016824881924623227781164) (lf 12483584058)) (node (lf 106113677893777) (lf 106115221553312) (lf 8121032793) (lf 12885540928)) (node (lf 129204361715851) (lf 14832738445) (lf 3359035) (lf 16241279077))) (node (node (lf 1216014781417340934) (lf 7852171315) (lf 12986944727638820388896) (lf 9664413712)) (node (lf 50031738707987) (lf 102816351084699) (lf 1974385) (lf 16643981347)) (node (lf 1417385) (lf 1745097) (lf 1711436585126035516) (lf 1597530)) (node (lf 11611234445) (lf 114912656949392) (lf 3293511) (lf 11611234445)))) (node (node (node (lf 1597579) (lf 62125695688721) (lf 16443416725) (lf 3539297)) (node (lf 12013707411) (lf 828762948696850582) (lf 66528037642281) (lf 10201374744)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 134156727763122) (lf 105565330604086)) (node (lf 12282290311) (lf 15638077641) (lf 3293455) (lf 16643981390))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 136903761928345) (lf 3506545)) (node (lf 954862087519248530) (lf 106115288719541) (lf 130307900334251) (lf 10469720092)) (node (lf 35736342700049) (lf 35738221944865) (lf 9298276040562678857908) (lf 12482887738)) (node (lf 32438747504683) (lf 6241787981) (lf 3326247) (lf 16643981402))) (node (node (lf 909820593553113227) (lf 102816619585683) (lf 68725987057693) (lf 3383707)) (node (lf 119307817394327) (lf 7084382990303170461848) (lf 139104127639757) (lf 1597603)) (node (lf 352291) (lf 680003) (lf 136905641238745) (lf 12885729344)) (node (lf 8633859947400709554314) (lf 1712209) (lf 3522875) (lf 16913309820))) (node (node (lf 82209907429036952849055752) (lf 12148170901) (lf 8929278099347788546210) (lf 133050571571216)) (node (lf 10537361547) (lf 102816283967642) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 1876141) (lf 1876181) (lf 139104597410012) (lf 15704342595)) (node (lf 15906250925) (lf 50033618214931) (lf 3359055) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 106114751783085) (lf 5839151127) (lf 3359083)) (node (lf 14161207443) (lf 100617260679318) (lf 16175145129) (lf 133051108442136)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 139104933028083) (lf 12214517814)) (node (lf 7046897705) (lf 15638012041) (lf 3375389) (lf 827478))) (node (node (lf 900812294115631238) (lf 7084346957107568115856) (lf 1558296054712647754) (lf 3252619)) (node (lf 10268893319) (lf 106115288719513) (lf 129758144315562) (lf 131951865233436)) (node (lf 10805813401) (lf 1441187618913386528) (lf 942167) (lf 15369453626)) (node (lf 102816082665643) (lf 14027432139) (lf 3408175) (lf 15704342624))) (node (node (lf 95118293049483) (lf 6863008549520194945170) (lf 121510263619740) (lf 95667175669776)) (node (lf 7969714099905612644488) (lf 1531963) (lf 139104396091565) (lf 1335386)) (node (lf 1400995) (lf 1728707) (lf 136905574121688) (lf 133053792796736)) (node (lf 3020251149) (lf 53331750412305) (lf 3408193) (lf 138554169589866))) (node (node (lf 114910844690577) (lf 12685058197) (lf 958565) (lf 10200834072)) (node (lf 12550627475) (lf 35738222026781) (lf 132506990739632) (lf 13087653934)) (node (lf 30239724216359) (lf 47834057990151) (lf 1139544861982818492) (lf 16241942642)) (node (lf 1433647) (lf 7852466261) (lf 3359067) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 97318524493969) (lf 48934106603545) (lf 3539307)) (node (lf 29139004497941) (lf 35737953558553) (lf 136905372803241) (lf 95667980976156)) (node (lf 1269911) (lf 139100905971869) (lf 139104664576181) (lf 128655075131446)) (node (lf 15637749927) (lf 129206375243915) (lf 3195173) (lf 16241279062))) (node (node (lf 352267) (lf 1466419) (lf 1810525) (lf 3187075)) (node (lf 12282159239) (lf 136901614297241) (lf 62129722712141) (lf 11677319203)) (node (lf 12953329817) (lf 106115557105825) (lf 2039929) (lf 136351925076026)) (node (lf 129205167038635) (lf 14832771277) (lf 3162419) (lf 16912449632))) (node (node (lf 5301739527) (lf 8929061901273685835922) (lf 1585320401323098192) (lf 9664225296)) (node (lf 1269787) (lf 1414163272302936090) (lf 9298240007368016167084) (lf 15704809578)) (node (lf 434221) (lf 1646787) (lf 2072701) (lf 1597518)) (node (lf 7315267629) (lf 62128917192721) (lf 3547567) (lf 136355683172466))) (node (node (lf 936845490254913672) (lf 1499191) (lf 2007269) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 7852679267) (lf 11677728814)) (node (lf 96218610196615) (lf 5973352521) (lf 3293443) (lf 16913031292)) (node (lf 11812593834) (lf 14564368595) (lf 3490139) (lf 11812593834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bca262c4750989 0x19723f2c20f042a 0x1f963f28657041a 0x1e3c3f3c3d50799) (w 0xdc23f4c7db0f7a 0x193c2ea47eb871a 0x1ee421586948fdb 0x16242ee47ef8fb6)) (q (w 0xbaa3f8c3390bbb 0x11b424147f381be 0x16d632785b48feb 0x18142e3c64f0b8d) (w 0x178c30185a48fef 0xa4a3fcc35d02c2 0x193c31347fb8532 0x1ffe10683388ffb))) (q (q (w 0x1bea400c2f70d6d 0x1c92401c7090a66 0x1c5a402c5330a76 0x201e40287a10a6a) (w 0x13ba404c1850e41 0x189c19c84650a9a 0x522a6c5d50c0a 0x16fa405c15904aa)) (q (w 0x584121859d0c7e 0x203617c83328b7f 0xe2407c2750a5d 0x86c0ff4811803a) (w 0x205613582569027 0x205e0f281e90ae1 0x121240cc4c909e9 0x145c287481b8316)))) (q (q (q (w 0x207e1608172903b 0x208632286470c0d 0x208e3b186d50029 0x176c412c60d0c15) (w 0xcdc414c463104f 0x20b611883469057 0x20be32286470bad 0x1814418c64f0bed)) (q (w 0x17fc2c385cc9067 0x1d9c36b80148b0f 0x1d9e41886428daf 0x5241ac60708c5) (w 0x52365c7450d96 0x5236dc6db0ed6 0xca2363c72d0d8e 0x20de1a1834703d6))) (q (q (w 0x7f240fc2c7103d 0x209c19b48398316 0x16e62c285b89077 0x1b761b886dd0029) (w 0x15ba41ec23f05b9 0x17d241fc47d08fe 0x14cc3f145f58c7a 0x14ec387463d8f46)) (q (w 0x52421c7491083 0x16f2362c7130d8a 0x85c1a245bd8b12 0x1e82423c31b108b) (w 0xa863a487170542 0xa5a424c53b0e4d 0x191c322484b8316 0x21360cf81728c8b))))) (q (q (q (q (w 0x213e3ca85330f79 0xc243e786ed103d 0x85c0b94851860a 0x1e6436a817290a7) (w 0x21562f0835c8dab 0x215e0ab815905d1 0x216623e847f0ae1 0x5ca40fc857103e)) (q (w 0x207c376c7cf0dda 0x1cfa40fc2c1058e 0x169a42bc7310a66 0x156a2c1c1610b06) (w 0x13bc3aa45a78a2e 0x214e10e885290b7 0xc141a081e305d1 0x11fc28d884c90bb))) (q (q (w 0x21360aa855b0aba 0x11e442fc47f0a19 0xbac02482e890c3 0x21960e284b690c7) (w 0x219e3ac85310ead 0x21a63a485370ead 0x1432435c82108cd 0x11b425a486d8a2e)) (q (w 0x21c60c5820090df 0x1814439c64f0bdd 0x17e632385f890eb 0x155a43bc46d0a21) (w 0x124c3ce48798a2e 0x21f626a84f890f7 0x21fe0aa81590521 0x62c429826d0521)))) (q (q (q (w 0x14cc3cc485390fe 0x62c243487f8f9a 0x220e0c582029103 0x221617c82f70d79) (w 0x221e35c82f70e79 0x22261a983590911 0x222e36086f70029 0x1b463af86d10029)) (q (w 0x142a3afc26f015d 0x802446c47908fe 0xba2447c17d043a 0x1562448c303048a) (w 0xa4a449c47b08fe 0x13ea05ac0b5049e 0x18aa44ac38d0726 0x11243d248978b0a))) (q (q (w 0x185a44cc6b10f7e 0x6c416f46178c9e 0x5b4169464f85fa 0x82c19c489b82ce) (w 0x227e0228078913b 0x13ec27b83c109c5 0xcd2450c16b034e 0x185c32148a3905e)) (q (w 0x138e23e84e2914b 0x229e135827305d5 0x15e2454c1b703fd 0x102405748ab8c7e) (w 0xe561ca8036915b 0x15e62bd85790001 0x158a2bdc6450c51 0x78c0e846298a26)))))) (q (q (q (q (q (w 0x172432385b6915f 0x22c600e82008b93 0x22ce39f81b10e11 0x190a2c4c5890b9d) (w 0x12c25c45cf8b8e 0x132425a48b58092 0x17be3fe85ee916f 0x7fa2c2c5850bb1)) (q (w 0x161431547fd838a 0x18ae264856e8b0b 0x172c45cc62d0c35 0x7940f581fe9177) (w 0x22fe0cc81fe917b 0xb72460c0490405 0x6c425448c38482 0x12a445d82de918b))) (q (q (w 0x186632386189177 0x13d2323c21f0401 0x12ec27a48c7892a 0x232e20585749193) (w 0xe742f0863f0bd1 0xc242b945e986ba 0x233e2918572919b 0xe2e1c583890355)) (q (w 0x2346382820b0cd9 0x2342469c1f7041a 0x12f42b348d18fca 0x235e25e84ec91ab) (w 0x1bca46cc2fd0d49 0x5b411e48db80c2 0x237e030874691bb 0xa5a470c1eb0645)))) (q (q (q (w 0x59c16a48e3847e 0x239e200837091cb 0x155c2ae82750a59 0x23ae0d2855c91d3) (w 0x71c10148ed8342 0x1a1433c801491df 0xd1c13983448cf3 0x445585e091e3)) (q (w 0x9e429745e186ba 0x684169456d8ada 0xa5a169c3450686 0x122c2ac48ab84a2) (w 0x23d612882ee91e7 0xd0a47bc30505d9 0x15ba47cc34703d6 0x162416e48fb880e))) (q (q (w 0x1e4c07286ac91fb 0x5ac01a837091ff 0x24061c3837a806b 0x1192481c83b08c1) (w 0x1834317490587be 0x6fc0cd8172920f 0xbbc149829704e6 0x142a484c25105d6)) (q (w 0x69c2ad490b8816 0x944288490d8aae 0x24461238292921f 0x244e1c78385090d) (w 0x15bc13981f102e5 0xcd248ac55b121a 0x8c427b491785fe 0x246e25e84a49233))))) (q (q (q (q (w 0xd0a48ec49309f5 0xfac2f0491f828a 0x18b42fe43eb87de 0xe6c25584370c36) (w 0x540dc817287df 0xdc22f0c18d0302 0x186e44a84f709b2 0x80a316c4450875)) (q (w 0x20cc23048bf917e 0x241c30549218872 0x241e128850c8c17 0xbb427d856b09c9) (w 0x64412b81670332 0x1344297492384e2 0xa1c0b9855d124b 0x14441388923030a))) (q (q (w 0xe141f984850a16 0xdec48083670712 0x1282491c46d096a 0x14640b98927899a) (w 0x156c49349298a42 0xffc124828702e6 0xdc4494850b0a1a 0x1bdc1f94927833e)) (q (w 0x9c449281729257 0x1264495850b0a22 0x67c0c8892706ce 0x1c0436084830912) (w 0x12c491846d0dee 0x1b0425c84b5073e 0x2c23686f70e02 0x72429082569247)))) (q (q (q (w 0x11b4491850b0a22 0x482492c00b0d82 0x21d41e64927827a 0x13a2495c46510eb) (w 0x125c242492d87aa 0x1394498c185125f 0x704290851d02e6 0x1b0423689230a16)) (q (w 0xd1a491c36b0e02 0x5040904933845e 0x2c60588120926b 0x249249bc31d0685) (w 0x7a40e549239246 0x11b428884b91016 0x249636086f71246 0x5412985350ddd))) (q (q (w 0x144428c87090d82 0x249437b84ad0a16 0xaec14a44ad9246 0x17941ae41838306) (w 0x1c2618e891e8bcb 0x5cc2728187125d 0x248e0128484830f 0x61c0b389290906)) (q (w 0x11b428585210a3a 0x1c0436084ad06d6 0x12b62838290830f 0xcd4290c82f0acd) (w 0x249637882f90266 0x202a494c8210ac1 0x2c0e5492f8392 0x177448b493984ae))))))) (q (q (q (q (q (q (w 0xbf416e493b8c1e 0x13a4305845e927b 0x25061188340927f 0x250e245841d0ab9) (w 0x48c102807d0cad 0xaf42ae406b80d6 0x25161ea84ec8caf 0x940c2892f1271)) (q (w 0x14bc24d8483090a 0x144425c827102e6 0x133c269846d0a16 0x1b040c383710776) (w 0x118a0c3c6f70e02 0xafc33d492f9066 0x251e0d082949273 0xa4a4a4c2b50521))) (q (q (w 0x8c14b494b812e 0x66c2ae494d8912 0x5ca4a7c49b090a 0x100c28d837109a6) (w 0x2546236894f0ab6 0x134c00581cb0971 0x134e1b883f30776 0x134c04b809b1211)) (q (w 0x19ea269c46d07e6 0xafc12886f3124a 0x254428682990572 0x1bbc26983ff0806) (w 0x1b0422286fb0a76 0x61c25d86f70e02 0x61424244d388da 0x1432492c49b1213)))) (q (q (q (w 0x15ca4a8c51b0492 0xdc41ff8401122a 0x1bba48ac4cf0a2e 0x1bfa49cc4231272) (w 0x1bf448a870b09a6 0x61c37b87010d82 0x13a42bd8560830f 0x1214012837a89a7)) (q (w 0x61c40149158906 0x254e2498556830f 0x12da4aac5170add 0x143a4abc1ad0732) (w 0xd724acc51b0492 0x9c4297435d8bc6 0x13e22f1c50b0a22 0x18342ff495b87c2))) (q (q (w 0x17de3f685f68bff 0xe8a3f6c93b08c1 0x24ee25a84b3009a 0x10fc222856f0e15) (w 0x3c418382ea92bb 0xb8c0f281ca92bf 0x258e1e7846492c3 0xdac02686f70745)) (q (w 0x61c23684b310de 0xb6c2e7856492cb 0xd0437886f305f2 0x15440b981e3037e) (w 0x6b438086c10936 0x2454138823f0a26 0x15d438585e3088a 0x144402689610a16))))) (q (q (q (q (w 0xee437f86c110de 0x1bdc4b283710dfa 0x61c23684b30e02 0x1b0624984f48b9f) (w 0xa424b2c29f0671 0x156a4b3c2930042 0x67440849698572 0x1d7e047875e9023)) (q (w 0x64212ec15904b9 0xd5c1f9419182aa 0x14ae23f852a87e7 0x11ba296c47f0a59) (w 0xd4c1bd446f82b6 0x96e0ac825a86f7 0x7320e5c1570395 0x55c0e841cd82ae))) (q (q (w 0x73e0ab81ce83a3 0x97a1d1c3550745 0x11fc294425f82b2 0x9660ac82588a53) (w 0x203a12bc15904ad 0x11fc297480f88fe 0x138623e84e08a5f 0xe921d0c3550741)) (q (w 0x11ec25043a586aa 0x139623e84e48943 0x137a26ec47d09b9 0x56440a44df88fa) (w 0x234619688d0902b 0x2402457c157115d 0x102c2b6490186a6 0x25860ac89608adb)))) (q (q (q (w 0xde20d9c14f0365 0xd341ce43798696 0x53e0a781b4873b 0x14520dac4730921) (w 0x544121449188ee 0x131e23a84c68487 0x5ea23ac4750985 0x54c235414d829a)) (q (w 0x5ee05d818282a7 0x16fa0c1c851103d 0xcec429415182a2 0x130e0ab85e088d7) (w 0x21f5c34f07d5 0x160400045158afe 0x62be80008aff 0x5822bec59d02c1))) (q (q (w 0x16840b045818b3e 0x167e2d181608b3b 0x14f20b0c5a502c1 0x18ec29e45a18c72) (w 0x166630685988a7b 0x166a2c8c5df0b21 0x18fc2d4459b8bbe 0x169631f85b08b47)) (q (w 0x16022d4c6410bd5 0x18dc00045818c82 0x167631b859c8003 0x162a2cfc6250b3d) (w 0x180c2c7458b8c06 0x16c630185e68b1f 0xd7228ac6030a29 0x174c2d7435d8c06)))))) (q (q (q (q (q (w 0x16fe2e985c28b5f 0x522bfc5d30afd 0x59400a415582aa 0x56e0ad801482cb) (w 0x520abc1570029 0x58c00a415982b2 0x170e366801482c7 0x522e9c6e50029)) (q (w 0x1a7400a45df8dc2 0x179e37480148bc3 0x522f5c6df0029 0x1c0b940158caa) (w 0x360068172800f 0x5ca008c01102e5 0xd440a941738d9e 0x11e4237415388e2))) (q (q (w 0x11c623f856c88df 0x170a0adc35902b5 0x1db40b9456d8692 0x170e3bb85d282e7) (w 0x17822e9c7750bbd 0x1dec2f345df8d52 0x179e3b885ea8bc3 0xfca00ac6610029)) (q (w 0x39449e45eb813a 0x3400381588c07 0x189617b83348c1b 0x73a31bc37f0ff1) (w 0x7940e746398092 0x26c31dc2ef05d6 0x5d414a463f8016 0x195607881128c83)))) (q (q (q (w 0x144234ec4011215 0x138a201c50d0806 0x1b3627a84fb03de 0x1b3e2b981f109c1) (w 0x10ea36fc0f105d5 0x112407285670ece 0x14644a946e185fa 0x148629083368dcb)) (q (w 0xa52374c09707e5 0x15fc3094767831e 0x37c08a476d82a6 0x1fe60ca81508ee3) (w 0x3400880071115 0x21461f4850e903f 0x1407d4853847e 0x242e05e829281f7))) (q (q (w 0x1204148493d84a6 0xae449e496b8ab2 0x1fee11f87fa92db 0x13ec25d82050a41) (w 0x1592290c49309ea 0x177419a496f8c8a 0x25ce2ff862e92e3 0x17be27485ef0799)) (q (w 0x18824bac0a70225 0x8ea23ac47506ba 0x25de1a3834303d6 0x25e611583050689) (w 0x15ba4bdc4bd09d1 0x13da367c5230d9e 0x1614277497d899a 0x9e42ba497f8672))))) (q (q (q (q (w 0x260e1dc84b29303 0x240a380c701103d 0xc5c379881f825a 0x125c10281eb0e02) (w 0xbc427a84f90d3e 0x15bc2b883bf08a6 0x6c1bc498589aa 0x114c1b843798fce)) (q (w 0x26262ba898788a2 0xfa42598399086d 0x21ba2e7c5cf08da 0x101447d498b835a) (w 0x2636116870091f7 0x15824c7c1330669 0x9c41754561897a 0xe241c284f49323))) (q (q (w 0x13e41c784f69327 0x265e23685e2932b 0xf400d80870ed9 0xf3421d8437094a) (w 0x181443988310c2e 0x12ca00dc39b08be 0x147c286476d88da 0x266e0c282949333)) (q (w 0xeae1d783ab0799 0x18521d7c235068d 0x208423046158b06 0x11824cfc565133b) (w 0x183a4d0c335104e 0xd9427249a392e2 0x1db425c818703d2 0x144c28649a588da)))) (q (q (q (w 0x12241c48484934f 0x207e17b881e8713 0x11b43b683b91275 0xe341c988189353) (w 0x26ae07a82ec9033 0x27431f49ad8392 0x12cc0df84e48c7f 0x6fc17649af8972)) (q (w 0x125436649b1860a 0x94414849b386ca 0x269e23489a6936b 0x36c06e808b015d) (w 0x2be14c83348117 0x15624dbc5370e0d 0xcd42b282990a26 0x183c30385dd0c8a))) (q (q (w 0x124c29083cf08c6 0x26e615c83408a43 0xbf423188210acd 0x940c84821889e) (w 0x9724ddc4850906 0x26f614b829504d6 0x156a4dfc0bf031e 0xa6419c49c1883a)) (q (w 0x6844c683e69387 0x15624c6c4f709ea 0x12741b849c58532 0x120c1c38914938f) (w 0x270e2ee89c29393 0x272e217842d06e1 0x23a24e6c2cb068d 0x273e24989530816)))))))) (q (q (q (q (q (q (q (w 0x1fae20283bf0fd5 0x1bca4e8c2cb0ab9 0x68419c87010456 0x274e14c8995040a) (w 0xcda4eac2f90669 0xacc2ac49d785f2 0xc342b949d98a4a 0x26412d49db8a4a)) (q (w 0x120a4eec2e905da 0x93c14b49df8916 0x278e159855a93c3 0x2796185824505d5) (w 0x1bea4f3c2790a59 0xc842ba49b7936e 0x126c32b49e989a2 0x27b601880da93d7))) (q (q (w 0x1c024f7c5870871 0xa524f8c31f0642 0xbe448149f38902 0x15562aa89f293eb) (w 0x4824f9c0231201 0x181c22f49f781be 0x173c38285f907aa 0x11144fcc1870926)) (q (w 0x27ee37e8393083a 0x27f637b846d1391 0x27ee40189b713f6 0x181c277806b08c5) (w 0x17e41de83b7112e 0x173c1ea893b0bfa 0x126438289a5030e 0x111437b846d0926)))) (q (q (q (w 0x278a035c48b0e16 0x1ac40145cf8a36 0x228c2b2406b936e 0x9440df82e89147) (w 0xbc417c86f11277 0x1c0433d81331146 0xae415e82bf0de6 0x253c4dd49a58532)) (q (w 0x146c4d2846d13c7 0x1ac2ab855d0a26 0x27ec4db8803088a 0x1ae37f86fd0e16) (w 0xe4c0c3895d13f1 0x269628b89fd083a 0x12640c389a912a9 0x1bfc4d285570dee))) (q (q (w 0x26dc03586fd0a2e 0x12f449f406b9006 0x124c382418787aa 0x1c0c401848b030e) (w 0x6a49fc445083a 0x6e22283d5097a 0x10da4d2c2f90a41 0x1bc4418825110a2)) (q (w 0x148423082f90c0a 0xafc379867b0266 0x200c4db85590572 0xe344d949f9888a) (w 0x141c14980b90862 0xe6c4fc85190aa6 0x1c144e4853b0dde 0x13f4381841d0036))))) (q (q (q (q (w 0x26dc49f86f50d7e 0x1ac38586fb1006 0x1a7a00dc6f70dfe 0x10fc223857313e2) (w 0x1afe20a84368d3f 0x181443988310fce 0x1a7c37bc3d508be 0x1a7e249849b0e0a)) (q (w 0x135c2ee89d31319 0x1184382860f130a 0xaf44ec87010dee 0x19ec15c86f30266) (w 0x107434f8559057e 0x26dc28b87030736 0x1bec29d86ef1006 0x24fe37f806b0036))) (q (q (w 0x25744c2c1f10ae5 0xaf4380893f087e 0x1bbc34f855913b2 0x6c28b86fb0a76) (w 0x1bfc40189b7083a 0x6e03587030736 0x17ba49fc60b08c5 0xf5425e86f70826)) (q (w 0xe6c24584930e0a 0x9443f945ef888a 0xbe441886f10876 0x1184451860505e2) (w 0x19ec37984230266 0x144c14c82bf0572 0x200c4db85570aba 0x14ec37785ef088a)))) (q (q (q (w 0xe6c401870b0df6 0xbc44b845ef8e06 0x14ec49c869e8de3 0x145c2ab855b0df6) (w 0x26dc1cd801b0bde 0x1ac38186ff1006 0x1ae05d87668037 0x1bf205dc25105d5)) (q (w 0xf544bd401b8036 0x146c126850e8bdf 0x1bde1e788c88d3f 0x15c237ec05900f1) (w 0x17ac28646ff89ae 0xc141a047038a16 0x1c2e1c284828e0b 0x272a3b3c4cb06e1))) (q (q (w 0x7a40e547f389aa 0x133411684f89007 0x157415f89e29193 0x1b3e36783709273) (w 0x115a4aec60b09d9 0x98c0a8497186ce 0x25ee15c834284c7 0x18ce1ae86330921)) (q (w 0x10c24c6c5ff0875 0x23ec1b849b387fe 0x183a40cc4c91032 0x68427d47f18fe2) (w 0x274e1368256936f 0x24624f8c13b0689 0x124c49c4919892e 0x11924fdc46d13f3)))))) (q (q (q (q (q (w 0x27fe27489fd8c16 0x280624d82cd0ab9 0x280e24d82bd0ab1 0x13ba502c36b09c1) (w 0xf7c4828a078c16 0x282e40582ea9413 0xa422c3c58705bd 0x6c37c4a0d847e)) (q (w 0x1be628f85728037 0x15c2507c2c90ab9 0x101c2964a1183de 0x241250ac5591427) (w 0x267a4aec3df12ba 0x17250bc44f0256 0x39421c4a19877a 0x287624584ee9437))) (q (q (w 0x27d250fc18d0401 0x1fc423249f5888a 0x3b436247f18556 0x1fb622787ec9443) (w 0x288e17f844f1205 0x275a377c0610ddd 0x12e2512c4451052 0x3bc5104a2788da)) (q (w 0x28a60e482ee9443 0x2682515c58511ad 0x207a155c42b0556 0xa8c19a481f888e) (w 0xf8443e4a2d85e6 0x81c104816090fb 0x28c613682ee945f 0x1c74008800d0d89)))) (q (q (q (w 0x28d615485829467 0x28ca51bc4471241 0x11a44ef4a33800e 0x101c1ff850a93bf) (w 0x28ee24082009473 0x289251ec22703fd 0x28e251fc1350416 0x13cc1004a4188da)) (q (w 0xffc1f944f38902 0x291613685729487 0x22be10088af0405 0x1212523c2270401) (w 0x10fc2304a498302 0x29361ff86e89497 0x1184527c833086d 0x294e12682e894a3))) (q (q (w 0x12e425a83bb0745 0x28ce38e8a3294ab 0x8bc52bc2c7068d 0x296e160834294b3) (w 0x9541754a5d862a 0x298618a834294bf 0x298e18c83151465 0x23608a808d0231)) (q (w 0xdc2532c44f0d41 0x11b452089c90726 0x93428d850c94cf 0x29ae0a0834694d3) (w 0x7f2536c0610e29 0x3943274a6f8302 0xb041638a328c9f 0xf7c43588d494e3))))) (q (q (q (q (w 0x29ce0f481fe90d7 0x95a53ac09502b1 0x29de288850b04e2 0x29e61018049115d) (w 0x28ae10a8a2b13ad 0x80a53dc18b0529 0x64253ec15702aa 0x6462418489033e)) (q (w 0x12aa53fc1330d15 0x172416d4a8188d2 0x12e440184b28b93 0x2a0e1c984869007) (w 0x119a540c6171501 0x115a233c8d70c16 0x224c3e64a85878a 0x2a262de81f8950f))) (q (q (w 0x19a24b2c20d12c9 0x2a360a08a8b80c2 0x2434139833d059d 0x22541b8433d8ab6) (w 0x2fc05e8822951f 0xc00580c09523 0xb6c0ba8a0c9527 0x16f42c48a0d83f2)) (q (w 0xa4405f8a74952b 0x124c2424a97852a 0x2a6e26d85749533 0x13d23b3c8950ecd) (w 0x145c3814a9d893a 0x15c2550ca39153f 0x11ec30684d10622 0x24342ab881504d6)))) (q (q (q (w 0xd5c04e8aa10ab6 0x2a8628b850d0a16 0xeee25a83bb0971 0x27fa551c3d909dd) (w 0x14ec3ca49ff87aa 0x2a9e2278460954b 0x1c0a554c9ff0e35 0x6842ac4aab9472)) (q (w 0x2abe26684b4955b 0x2ac638c853b0f25 0x1c6a559c8490f45 0x12c1d14aa5954a) (w 0x12d40f884b905da 0x9ac30681bf0776 0x2742ad8815121a 0x155c23d83570a1a))) (q (q (w 0x1d1a025c50b1556 0x13a427583d5041a 0x19bc11187569557 0x3400385c2956b) (w 0x85c0034ab78f92 0x85c55b4ab9843a 0x85c3064abb843a 0x1c3634abd843a)) (q (w 0x7f255fc737001a 0x34003815702aa 0x3dc0904ac182e6 0x4455f4ac38166) (w 0x11fc1b78702957f 0x2b1e07c82ec958b 0x445604ac9837a 0x3400886ca9583))))))) (q (q (q (q (q (q (w 0x203a565c751000e 0x138a407c50d0806 0x13dc27d8acd8782 0x2b4610d8200959f) (w 0x2b4e07b80f90d95 0xbaa56ac8bd05d9 0xdea56bc2ef03ca 0x11b42444ad98712)) (q (w 0x2b76236848495b7 0x7f256fc27305d1 0xfca570c1a10336 0x15cc2878ae38802) (w 0x232e465852a95cb 0x2b9e10181bb115d 0x80256ac1b715a9 0x2b7a574c1a10336))) (q (q (w 0x232c2944adf84d6 0xf5c1ef878a8a53 0x111422386bc9197 0x3e407b86da95d7) (w 0x24fc2774aed8e6a 0x2bc6030872e95df 0xf32579c4c909ed 0x18432c4af58736)) (q (w 0x1abc22787b095ef 0x1843c14af995d6 0x1843384afb8cce 0x2bfe28b857095fb) (w 0xbc06d88ad01a9 0xc0c1a1402f816e 0x2c061e284e0915b 0x2c0e2b98571038a)))) (q (q (q (w 0x80a582c17f0401 0x144c4284b07831a 0x226657c88989613 0x143a57cc2c9068d) (w 0x15ca585ca5f0136 0x2572580c5711602 0xf92586c42b0262 0x13c61e0838f09e2)) (q (w 0x115a587c0210401 0x2c462058987077e 0x7f2557c1bb155d 0x118a589c1e903de) (w 0xcc06b4b1587aa 0x13244c0862a962f 0x15c458885749303 0x2c6624984f69623))) (q (q (w 0x15c24f7c0e513dd 0x26da58dc525061a 0xb242ac4b1d893e 0x2c861cd843a963f) (w 0x15ca591c3e306e1 0x5741214b25863e 0x14542d685c1029a 0xb6c16f8019010a)) (q (w 0x17542da85c703f2 0xb7a0aec1b10666 0x17542e0c5c7007a 0x5760d8833302ba) (w 0x129a2e0c1b10b81 0x126c2424b278362 0x2cae40782929653 0x2cb628682490095))))) (q (q (q (q (w 0xc9a597c43f0ae9 0x1c12192c32502da 0xc842bb43278572 0xae41484b31930e) (w 0x2cd610b81fe9667 0x1a3259bc2b90ab9 0x1ef2213c421084e 0x109e21386990846)) (q (w 0x2ce63ca842b0d11 0x87459dc2b5068d 0x142404e825c967b 0x29cc27b450984e2) (w 0x2ce43d04b3f8436 0xe6c3eb4427884e 0x1a1c21187809673 0x2d0e13882909683))) (q (q (w 0x2d163db84230d25 0x2d1e34b84230f75 0x2d2610b831b0681 0xa54148809504b9) (w 0x2d360e381fe9697 0x1d9a5a7c3c900b9 0x15745678559080e 0x6940cf82008ecf)) (q (w 0x2d4e24f8ace96a3 0x2d5620e855d084d 0x2d5e23c81811581 0xdbc23d84310aad) (w 0x29d25acc36908fe 0x29d617582ed0386 0x2d6e16583070685 0x2d76118822b1465)))) (q (q (q (w 0x28ca5afc52706e1 0x3725b0c229045e 0xf542324b63814a 0xbdc096882a96cb) (w 0x272c1628b629057 0x2cc05b86c496c7 0x2da61b5843096cf 0xd642374b6b86ca)) (q (w 0x11e0238a1888df 0x297250cc2b714e1 0x52452c4a5d828a 0x2d6e0a28b5a94e3) (w 0x18325b3c0b916cd 0x22342f1460d8022 0x223600289be8bc7 0x288a319c4770c65))) (q (q (w 0x5bc59849bf825a 0xbe0b4802e9447 0x2d8a598c16716a5 0x5bc30d4b5382e2) (w 0x12d402683a28c37 0x5cc3064b638966 0x2c2e12a8b0a8c1b 0xaaa017c005005d)) (q (w 0x1cdc55f42ab8266 0x100c297850c957f 0x11b4491837a8a5f 0xc07d49238fea) (w 0x226e44d834081f7 0x19ca5b6c82508c1 0x1aaa5b7c79107ae 0xd025b8c65307ae)))))) (q (q (q (q (q (w 0x2dd65608b73855e 0x2442370c39b0dc1 0xedc1d14911817a 0x2de65b483e696ef) (w 0x2d8a5bdc26d0525 0x1e8a5bec36d08fa 0x208635687951042 0x2dfe15a82af0e01)) (q (w 0x2e0623d847d09ed 0x23525c1c8bd0651 0x94c14b4b858c8a 0x5cc0aa4b87817a) (w 0x23ec2184b89801a 0x2e3609386a49717 0x128624283890941 0x425c7c8bd0689))) (q (q (w 0x111c33349119222 0x2e4e34e87029723 0x12d4259804d0395 0x1340f181ca972b) (w 0x24da5cbc86f0eda 0x18540da49378276 0x18560cc8b4a836b 0x5525ccc13b14c1)) (q (w 0x29f25cdca970312 0x15625cec0bd017e 0xf643c24b9f84f2 0x9c414943d98cd2) (w 0x23bc2374ba18ab2 0x2e960c582909747 0xeec2724ba78492 0x4453e44e5896a)))) (q (q (q (w 0x5cc55c8ba9801a 0x178255cc217043a 0x2eae003800d0022 0x2b642444bad8f9a) (w 0x1eec29b879495b3 0x2ec61cd84aa975f 0xe25d9c1b71025 0xc0c5604397872e)) (q (w 0x8ac1934bb5860a 0x2ede04982ea864f 0x224431cc63905d5 0x13da5dcc30302da) (w 0x9444074bbb895e 0x2ef626b8574901f 0x1bfa5dfc1851369 0x56a5e0c4d70a52))) (q (q (w 0x11e4003800d0022 0x2f16122860c9787 0x1c125e3c01102a9 0xe6421d4bc9842e) (w 0x2f3610e83409797 0x219438f4bcf8592 0x26ba432c4bb097a 0x26be1ac835506c2)) (q (w 0x15ee46a857b11ad 0xbbc176830f1789 0x2f4e12882e897a3 0xa4a5eac3cf00f9) (w 0x8612889b50042 0x2f5e231860b11ad 0x14aa5ecc5290ae1 0x14ae5808bd9140a))))) (q (q (q (q (w 0x281629184050ab5 0xe3e1c7838d0ab9 0x2f6e12882450a59 0x13aa049c0930525) (w 0x7bc5ec4bdd8976 0x7bc25a452b8a56 0x6942504bdf89ca 0x2f8e0be820097c3)) (q (w 0xa4c14a81851789 0x2f9e0c28ad897cb 0x2c2621c8b090ac9 0x157250aca15166d) (w 0x2f0a5f4c5591426 0x2f0a570cadf15c2 0x2c7e2ac8b1f0586 0x2fae15982bd1785))) (q (q (w 0x19e25f6c30d05d5 0x19e25f7c0bd017e 0x1c348800d0022 0x1c2f34bf18d22) (w 0x179e3e08011001a 0x2fce15d817d0529 0x2fd6008800702ad 0xad45fbcbc30a5d)) (q (w 0x1c3684bf98572 0x2fee3c38011001a 0x13dc27d84d507cd 0x15642b584f697fb) (w 0x2ae06880aa97ff 0x2d72068c4930ab1 0x124c4dd4b5d8522 0x55429c8b5c9803)))) (q (q (q (w 0x1c55b822b02e6 0x14943068011001a 0x2504068847f0a2e 0x2ada4a0c3410456) (w 0x2f0c306886d0a72 0xc6c29f8a870022 0x28ca5aec941062e 0x1c0aa8b5d0522)) (q (w 0x2a1c006860d0022 0xc5c18d81730a7e 0x15ac48c4b5d9282 0x2d744a0849f0ab2) (w 0x250628b85589233 0x196a45dc1b11175 0xe6c3d24af195e2 0x18432d4b5d8f0a))) (q (q (w 0xae429c8a329807 0x3400880070b86 0x2f0c23e860d10da 0x246416482c309ae) (w 0x301e18482e8980b 0x2f0c15c81f71801 0x302648c82c30592 0x1c041128b811581)) (q (w 0x246416482c31812 0x19bc030878c8e03 0x154411584f69813 0x1c0418d89190ae2) (w 0x6c438f4551980a 0x1c36d47018e1a 0x194248cc00d0022 0x1212602c12b024e))))))))) (q (q (q (q (q (q (q (q (w 0x14e43924c0b8336 0x14d43914c0d8fbe 0x1ef2606cc0d0a62 0x523dec7bb0a62) (w 0x1ed448c4c0f801a 0x246618b83428f6b 0xd12608c011156d 0x2a2c3c24c138282)) (q (w 0x305e0d681f8982b 0x7fa60cc20d066d 0x1040d94c1b97be 0x6a020c2db05ba) (w 0x6b410281fb03f2 0x126c50741b382ea 0x43c02d8454941f 0x16fc31a4c1d8226))) (q (q (w 0x90e13382430922 0x124629c853b0f3d 0x155a2dfc5131381 0x1d5231ac47f08f6) (w 0x7f23f2c8d30fca 0x178a469c2e9050e 0x178e1ac835706c6 0xd124e0c2510a1d)) (q (w 0x5b44724c1f8452 0x161e2c3843a91cb 0x572610c5330f25 0x14c429a82f3054a) (w 0x7cc0f7807c854b 0x59c0ba84a09847 0x1340d681cb03f2 0x7dc236876d10de)))) (q (q (q (w 0x1b403e8664809b 0x452036c123079e 0x109c3f84c25887e 0x1fc634487950f42) (w 0x53a613c0b70241 0x11143c9403f807e 0xfe01f81f8829f 0xbe44eb845b11a9)) (q (w 0x189c46b86430baa 0x86410f86d488b7 0x30ae0a785649853 0x6d22e4c5c903f1) (w 0x62c5f04c2d832e 0x640a64be19036 0x92c175414d83f2 0x13a41c184648497))) (q (q (w 0x76426244e987ba 0xbd41798a3483b3 0x28d610683370ffe 0x113422583d50bd1) (w 0x235446b84e9088a 0x176c3228897104a 0x12f419b85d70bb2 0x11361c483708897)) (q (w 0x168e2be85a30299 0x16bc31081d90299 0x10a41da85e506ba 0x1194231848f091a) (w 0x225c41284ef09da 0x12420ecc5d90bb6 0x11b43cf43b588da 0x1192246c7a10a62))))) (q (q (q (q (w 0x225c41284ef0a8e 0x262a247c5d90bb6 0x111423145478976 0x192c2a58b6c8b5f) (w 0x26822f4c5651146 0x150e2f485450a86 0x15163cd83b50a19 0x11b42f4c1811651)) (q (w 0x2b3a451c6d50c43 0x21ec4c5cb1903d2 0x86c36a49a18f3a 0x16cc0204b298442) (w 0x16ce24887168083 0x14842eb8b850f39 0x30be290879c970b 0x30ba618c2151545))) (q (q (w 0x176c4128807162a 0x3b40904c2f866a 0x100c1f940b38166 0x28f43ce4c338a22) (w 0x12ac48d8c35835a 0x8144d081fe986f 0x1774321880d11aa 0x201c61b861f0c2e)) (q (w 0x11a4236879b0736 0x199435680b31866 0x4cc09a812d0d12 0xbe42af8c2f0246) (w 0x1e4c3ca84450f02 0x167446a80409343 0x84414085890c8a 0x2c54512860f0c0e)))) (q (q (q (w 0x1e5c290879d07aa 0xa7422282f90da6 0x30d416d40418536 0x187c30b858908b6) (w 0x1e6c1cd8c370502 0x2cc619846908da 0x4b419886650d5a 0x1a240208123026a)) (q (w 0x1e544d082a1053e 0x7dc38b87930f02 0x1244398874905f2 0x16fc2b242a18e2e) (w 0x19142fc8b088663 0x167618c86d488b7 0xd1c18c82c70da9 0x16fe0a28a5d068a))) (q (q (w 0x201a4d0c1810401 0xff43194b09939a 0x3fc2b283b106fe 0x113c230856708c6) (w 0x19941ef857a87fb 0x81411282230f3a 0x23c457c859c986b 0xb0c4034c37868a)) (q (w 0x87410b86d49873 0x16722dfc5bf14ba 0xd1c574859d862a 0x30d42a24c3b868a) (w 0xbf438b8795089e 0x9e43988a5d0d5a 0x1b5409f82c10686 0x1516150821d042e)))))) (q (q (q (q (q (w 0x156428783931365 0x201c28d82c30ab6 0x87410b86d51367 0x156a2a2c5450542) (w 0x16ba61ac51b0586 0xb0c5cc45af87be 0x1c5c2a28490987b 0x23c409f89b28a8b)) (q (w 0x116c1eb88349367 0x113c3c988ff0f02 0x199441ac6ad05fa 0x30fe0a0813b0f2a) (w 0x26cc2af8c3b1705 0x15143988c3f068a 0x26ce38b84910542 0x157c5c181231875))) (q (q (w 0x48c2a288f1068a 0x120a150c2a11366 0x1b941b845458a0e 0xf841f189b39396) (w 0x1046174b83923a 0x1e0422282f90e2e 0x1d240fb88070f26 0x1e6a020c7310f2a)) (q (w 0x21ec53b8187076a 0x156420e8a430916 0x9c43c088070ab6 0x1e4c12b8815088a) (w 0x4cc35686890166 0x1d241508717025a 0x12443ca80410246 0x9ac36a40418e2e)))) (q (q (q (w 0xd141a1821d042e 0x25404c8120830f 0x61c18a8c2f84ae 0x30ee02082a10276) (w 0x9b419482171611 0xa842af813f030e 0x27c1fe4b098082 0x1664412864301fe)) (q (w 0x180c04fc5cd0b8e 0x113c29a879311fe 0x8fc38b87610f2a 0x1cc435682fd0542) (w 0x30ec584868909fa 0x2c26437879a87fb 0xff638b83fd0921 0x48c0c3826d185d))) (q (q (w 0x106150804107fa 0x61e18f83210da9 0xce2150c49715e5 0x26544c343fd9052) (w 0x1e82414c4d70aea 0x6844a085358a6a 0x30be3d18187034a 0x13b423184bb165d)) (q (w 0x17642ed8897104a 0x15cc28b8806965f 0x179261dc0410f46 0x205c0ff44298852) (w 0x35400e8394987f 0x3106139827701b2 0x1d8c3cc8b83100d 0x311624989409887))))) (q (q (q (q (w 0x14d2623c51710a1 0x14d661785730a2e 0x1b52617cb570401 0x286a37cc1870df2) (w 0x149436a4c49888e 0x127c4e5855c9897 0x95a626c2cd09aa 0x126c4a04c4f863e)) (q (w 0x61c629c2cd18a3 0x16cc40385170ae6 0x2d3a2d9c0410f46 0x44c08b85770286) (w 0x264047816d04e2 0x96612f82590016 0x45c0a181f3169d 0x2c04c808f0226))) (q (q (w 0x15d4283850914ee 0x183a12cc2590ae6 0x87c37c425f91fa 0x14d43d145098432) (w 0xc7c1908c2e8a6b 0x201c28b886d0ae6 0x14d42bbc0410f46 0x1cc411f82410f3e)) (q (w 0x14d2120c0410e2e 0x1c5c24887170082 0x15cc53781868a6b 0x201c16d8517035a) (w 0x124402087a30e62 0xcd42ea85c70a6a 0x9042d98689053e 0x1e52120c7490e2e)))) (q (q (q (w 0x14242484535826a 0x962284c5350cca 0x48c0598577189e 0x1c5c3a482410a12) (w 0x1e5212cc0410f46 0x90412c86890266 0x90638b84910e92 0xbc438b8c3b0921)) (q (w 0x102408c42418482 0x1426223882a84b3 0x3422bbc5170ae5 0x25540f8832304e6) (w 0x1c5c40384910a2e 0xc8e12080410f46 0x162419a828105b9 0x16ce58a860f0bba))) (q (q (w 0xc8c37cc5770921 0x4b42d9879d100e 0x1e4c47f8795088e 0x90435682f70f02) (w 0x1043d187170e62 0xf5c1fe42418e92 0x14944e283238a6a 0x88411386d50cca)) (q (w 0x23f6102849d0436 0x138424883b50e05 0x61c36a85250ae2 0x169a4e2c219043e) (w 0xa7c2488689085e 0x271433283230532 0x11444c3845311fa 0x81421f87630f32))))))) (q (q (q (q (q (q (w 0x1e7411386648647 0x4b441585b307ae 0xc8c35688ff05ee 0x155a191c43f040a) (w 0x127444a89950ad2 0x2bfc25d892c8ad3 0x84c17882f3036a 0x225c19c833503b6)) (q (w 0x183c30484910bba 0x14fc3698797162a 0x16416686d483b7 0x1fc03c8b53071e) (w 0x4cc33286890066 0x84e3b181230a6a 0x124414c84991281 0x15a43ce821303b6))) (q (q (w 0x1e644c3845306fa 0x311a0edc43f0ec6 0xb74624879f047e 0x84e2e388311186) (w 0xfe41d981dd0c6d 0x118c230829d0536 0xcd419b80ff0202 0x84c2ea85970c0a)) (q (w 0x1ab447f82f7025a 0x1e54403832303b6 0x90421f87810f26 0x1b4c3cb87610e92) (w 0x1043d187170e62 0x7761ea878083b7 0x1242109c13f14ad 0xc6c36a82c918a2)))) (q (q (q (w 0x201c38b8241862e 0x1be40ed80410f46 0x1043d188070e2e 0xece18d86d48647) (w 0x24fa1fcc8f309dd 0xb0c1a183f90246 0x199436a83df0a4a 0x1e741028223042e)) (q (w 0x30fa1fccbcf0aa2 0xb0c36a84910a2e 0x9045e783f90682 0x201c191843f0f2a) (w 0x1c5c02087a303b6 0x7e414282da8083 0x1574203861a83b7 0x21ec58c80d10ece))) (q (q (w 0x9063b187990f3a 0x21bc02584bb0c51 0xc8e106879c850b 0x272c26583e10d81) (w 0x1e643ce887b0aba 0x151c2b143f98ec6 0x16d42e3864503b6 0x151e17c85d50bae)) (q (w 0x117c0d783830369 0x225c41281f909de 0x1934324864b0b7a 0xf540a782f90aca) (w 0x1a2433283f90f02 0xa6414e829b0506 0x275c4068133026a 0x14fc36987970a8e))))) (q (q (q (q (w 0x154c4f141af8922 0x814106824110f6 0xed40258513035e 0x1c5c37d87a30922) (w 0x16d42e381da835f 0xa0414185c883b7 0xbe40ed85d5101a 0xf8c4d982ce8537)) (q (w 0x2b3c27d83c102da 0x21ec3328b191662 0x83410582410f3a 0x1e6c0d8829b040a) (w 0x1e544038491035e 0x1c5c39887630f32 0x1d243d180410df6 0x9062368284835f))) (q (q (w 0xa1659389a70ac5 0x167436a82c30685 0x1e7461b82310456 0x1e4c47f844511aa) (w 0xa7609d88fe8537 0x100c1f980970241 0x37c38b83b50a22 0x190c10281da8707)) (q (w 0x1e6c47f829b186e 0x48214dc717053a 0x12c1388257012a 0x37c38b83b50706) (w 0x10fc0988bd68707 0x1e7408a866507be 0x1b5411581ed0452 0xb0c16582c90d12)))) (q (q (q (w 0xd141a186ad040a 0x6c414d82f105fa 0x37c14e83830f36 0x6bc02086fb0e62) (w 0x7b640387a30f2a 0x20d204fc44f013d 0xbf404f82dd047e 0x4fc33286ad0d12)) (q (w 0x1d8409181410276 0x11142b2409f89fa 0x12c2898c2a8537 0x26ea14ec717076a) (w 0x2c64118822b163e 0x144c25d879d10f6 0x53c2b2856711aa 0x171c321829d0f36))) (q (q (w 0x20c4316429d85be 0x12e432183990f26 0x6c43cd83b50482 0x1c5c37d829d035a) (w 0x20942d787928483 0x1e6c09888d70c5e 0x1e74437866507be 0x8ac0f181ef0452)) (q (w 0xb2c16486890daa 0xd141a182050586 0x7b404f824105e2 0x6bc3d180410e62) (w 0x1244403853f0f2a 0x2c643ce409f8e2e 0x7e425d8205041a 0x11b43cd81b1094e)))))) (q (q (q (q (q (w 0x175419941af88d2 0x13541b841db83b6 0x254c58c889507fe 0x76c102820d0f3a) (w 0x143c1da879b0362 0x1e6411f828110da 0x2a820f6c5170ec6 0x254a120c717076a)) (q (w 0x8343ce887b1392 0x16e445c81f9035e 0x1e6c0d882db0b96 0x1c5c3b181ed0482) (w 0x1fcc34441af8a2e 0x1e744c789531632 0x171c102820d0baa 0x1e6c0d882db03b6))) (q (q (w 0x6bc0f682410506 0x1cc43b187990a2e 0x27c02086fb0e2e 0x6be38b84910f2a) (w 0x201a0edc46d1541 0x18720d7c749035e 0x1a24593813316da 0x11b420e89cb0f36)) (q (w 0x1264381855708d2 0x10fc228898708a6 0x145c57f85770976 0x7b63ca87630f32) (w 0xbdc35682f10922 0x1cc43a481af100e 0x27c02086fb0e2e 0xa0618b83b2835f)))) (q (q (q (w 0xc6c140849b163d 0x1184036845e853b 0x18742ab8825083a 0x2c9c0f781f30932) (w 0x100425d84e106e2 0x15cc57f843f078a 0x21b42878469053a 0x145c2a887630f32)) (q (w 0x12ec57f406d8f36 0x145c234829d164e 0xdac34e86ce853b 0x22e414e870306ce) (w 0x1e6411f82db0b96 0x6c428b85510ec6 0x1cc404f81db0f36 0x76c03680410df6))) (q (q (w 0x1bec04f8795035e 0x124440387310082 0x2be414043838e2e 0x83c3328c130282) (w 0x15443ce81f9040a 0x5b404e82568767 0x129e270886d0a16 0x129a2a3c51d0ae5)) (q (w 0x15dc3cd83c5053a 0x1cc40ed851715fe 0xe0c17880410df6 0x201c0d7809f0aa2) (w 0x124411f806c853b 0x1e6c0d883b280db 0xa7430f85bd0482 0x201c04f87170922))))) (q (q (q (q (w 0x1cc402086fb035e 0x38c07085148767 0x5842cf85d10602 0xbec4f886ac81c7) (w 0xecc0bc817701c6 0x74c0f7806d05c2 0x187c0d884e10b12 0x15dc14e879b078a)) (q (w 0x1544248824115fe 0x1b4c3cb8761100e 0x10437d87170e62 0xcb43ca809f0abe) (w 0x1061c182f1035e 0x1132036c4c909f1 0x199204fc46d0a3a 0x5de3c080e380c2))) (q (q (w 0x199436a82190401 0x29ec29a829704d6 0x2e45f985430316 0x1e4c22282ab0d12) (w 0x1e8439882f90f2a 0xe6c2c341798082 0x17341cc898c835f 0x37c07782dd1006)) (q (w 0x1234595823f0242 0x90602080b90e62 0x6c41cd89f70b0d 0x1ab4120879b053b) (w 0x2e42a18123025a 0x1e4c22282ab0d12 0x1040bc86fb0f02 0x1cc43d182f90f2a)))) (q (q (q (w 0x14c43cf41798f42 0x5e63d081790483 0x208a17dc46d15b1 0xc0609080ef031e) (w 0xe0e3cf85310f41 0x12ec332822709f1 0x159c3ce83cf07ae 0x175c3228b1508c6)) (q (w 0x1b521d9c5db104a 0x12a2226c2b3057a 0x6c425e85c10896 0x83419b85d50c2e) (w 0x13644e3444b85f2 0x2c8a253c4f909f6 0x14d625384e187c2 0x99c23a81b105b5))) (q (q (w 0xec41fb863302be 0x171c32285670aca 0x27d42ea85d706fe 0x111417c8337144a) (w 0x1e4c22289a482bf 0x5e439887a30f2a 0x8cc11686d484cf 0xec6030866506ff)) (q (w 0xb7c16d808504c5 0x8b4204853484c7 0xac36a80db01aa 0x924077882302f6) (w 0x2e449e82930242 0x1ab43448665057e 0x48c0968133026a 0x1e543b1879904ce)))))))) (q (q (q (q (q (q (q (w 0x1e02133c04102f2 0x6e436a43b38766 0x8045cd817d03fe 0xa641028ba7127a) (w 0x1d8c1d9833513ae 0x1e4c222873105f2 0xfde3d187950082 0x11d610681dd1449)) (q (w 0x1cc43c983f70df6 0x99c3ce87a30f2a 0xfde0778b9a84cf 0x2e449e83010529) (w 0x4cc3568689057e 0x1e541338123025a 0x21c2133c04102f2 0xecc19b4301840a))) (q (q (w 0x1e4c222873105f2 0x10418087a30f2a 0x122c40d43018df6 0x150e2668b188767) (w 0x11144d284750f39 0x1e8c18087950f26 0xc063a4873102f2 0x2e405983f70241)) (q (w 0x10415f83f887ef 0x11d64e4855c87f3 0x1d8c1fc846f10f6 0xb721fcc041057e) (w 0x117a2b4c5c713ee 0x15a430286430662 0xfe417c833187aa 0x53c3c08293047e)))) (q (q (q (w 0x1a2433282bf0172 0xc040918133026a 0x1cc43d1817904ce 0x53e3ca87490082) (w 0x5e613a82730ae1 0x143c14984010dd1 0x21c2133c2490a3e 0xc061208ba71652)) (q (w 0xac43f883d70f01 0x8141138b290cca 0x2c421fcc0410f2a 0x21c40204597932a) (w 0x1021fcc3f90b3f 0x1d241fc87a10602 0x21ec4ec43018f3a 0x21c4020879d1652))) (q (q (w 0xc060a780410602 0x81419c81dd091d 0x167c14c87a10f2a 0xfe637d83010e92) (w 0x1bec438848d17c1 0x28222cfc4e70082 0x123c19c85490a96 0x2e9c614866507be)) (q (w 0x21c41028be108de 0x167c02087a109ce 0xc043ca874907f2 0x22f457f43f98df6) (w 0x6ec441448f89a2 0x261a2cfc041089a 0x169c4a085770726 0x2e9c24788a28b67))))) (q (q (q (q (w 0x17264c38456891f 0x15c42b984cf140a 0x2764292826d0932 0x62c5d2848f1696) (w 0x1043b187990b3e 0x225c1d984ee891f 0x2bfc2ec83df08de 0x7bc0f583390cca)) (q (w 0x80402082051852 0xa64159844d0316 0x282433243b38082 0x2504614841d0916) (w 0x167e1028ba70b4e 0xe24244802306f5 0x29ec438859f08de 0xfe424783b30316))) (q (q (w 0x1e5402086fb0602 0x2f02180c14f0e92 0x2e5c1d9c6d503d6 0xfe626481790342) (w 0x1b540f2848d116d 0x1b44ca82a11622 0x1e64264817907f2 0x292a1fcc1f70ec6)) (q (w 0x9cc1588573084e 0x69c484448f84ea 0x5d460b886e8b3f 0x167c36a84a109a2) (w 0x123c120804108da 0x17542ed85b5104a 0xfe43ce820d0ffe 0x1e843ca80410532)))) (q (q (q (w 0x123e124899887f3 0x255c21d45d188da 0x17542e3883105be 0x23fc35682f7066e) (w 0x1d8c3cc89870f26 0xf8c463461b887e 0x1042e882408c53 0x794588462d829e)) (q (w 0x1b415089950daa 0x1d8c3cc8b9710de 0xfe430a462f8992 0xecc0fb862f0082) (w 0x2d2a1d9c1f70c5e 0x2c440f288b70902 0x2bcc15089950daa 0x18b431783b300da))) (q (q (w 0x1043b187990992 0xc041fc87a103ee 0x13ba036c749029e 0x7740ec42a187aa) (w 0x1e5c3b085d50b6a 0x766251804104fe 0x15d42b984cf013d 0xbc417b86ad130e)) (q (w 0x6141c481d9066e 0x1cc43b187990daa 0x1744236820d0abe 0xf74214409f8082) (w 0x15342308a3507b6 0x16d421f88250baa 0x7940fc85750b76 0x12844378175035a)))))) (q (q (q (q (q (w 0x11b404f816709a2 0x1cc436987970ec2 0x9043ce820d0f42 0x53c3a4879500da) (w 0xe72036c7a10602 0x16ac1d483cb0b52 0x534232881f0956 0x16d430b85c1104a)) (q (w 0x17542ed82a90a96 0x61c19b815d0d5a 0x9fc369876105e2 0x27e39881b10082) (w 0x209419c854b08c1 0x2c9c30f861d0bba 0x15c42b984bb087e 0x147c2478469013e))) (q (q (w 0x13f4020873102d2 0x119437b8b26813f 0x176c2a58617104a 0x76619b815d0baa) (w 0x2c9c25583ad098d 0x5342db86190713 0x160c2c086230b56 0x121423481d905ea)) (q (w 0x1b540c98497030a 0x1e5c3b082a5013e 0x157c3ca827f0da6 0x10439881b10f42) (w 0x98a04fc4fd09ce 0x5742ea82a90b8e 0x5da0c9c1b1066e 0xbdc3568829045a)))) (q (q (q (w 0x27c0e9819305e2 0x1e643cb876109fa 0x10413f87630da6 0x1e8412087310f42) (w 0xb7c0708150813f 0x22e41c440e185b6 0x1ab431180e10b96 0x123c18f858308d2)) (q (w 0x9fc369879704c2 0x1cc40d8855f0082 0x177405740e189fa 0x2c9c016861f0356) (w 0x12ec489837b08d2 0x13dc27d8485090e 0x13ea057c497030a 0x239a0a8c49507c6))) (q (q (w 0x143c2b8857309aa 0x1b54124851f01c2 0x1cc43b18799015e 0x3860a884e70082) (w 0x15cc26a851d06e1 0xbdc35689870aea 0x7663b1879905e2 0x1e4c47f843f035d)) (q (w 0x1e041b8851d0ade 0x13e458883e10642 0x1e640ec80e109ae 0x54439881b10ec6) (w 0x82410386650482 0x1e8404f82050416 0x1524275409f8f36 0x225c0c9815d0982))))) (q (q (q (q (w 0x83419b85d90a62 0x152c525857481c3 0x175459383390976 0x16ec2da8619104a) (w 0x16ac0a9814d0b6e 0x6c42c185810c26 0x774597419389fa 0xaa40ecc339035f)) (q (w 0xbd4178820d0326 0x1e843ce80e105e6 0x1b4c398804104fe 0x27c12087610f2e) (w 0x1d243d0806d0f36 0x1b6180814f0f2a 0x276457983b10f01 0x14f204fc0410926))) (q (q (w 0x12142bf846f09fa 0xb6c0ba8019010a 0x171c2e081f905be 0x6c419b85d50b6a) (w 0x135c05786d481c3 0x8141058b190cca 0x1cc4369876101c2 0x124c4ec853f04fe)) (q (w 0x2452057c79b0082 0x120c36a84d71326 0x1ab40f6846f124a 0x27c05782f105ee) (w 0x1cc43b1849313b2 0x12ec4aa409f8082 0x122c48184eb087e 0x2be2d38941083a)))) (q (q (q (w 0x113426881e510dd 0x176444b8041015e 0x1192057c2f1066e 0x8e44f5841d03ba) (w 0xcdc2ed882503ee 0x27c3ce820d05e2 0x1d243ca814f0602 0x19920c9c04100da)) (q (w 0xe2c48284310062 0x121c0d5841d11f6 0x1e5424d818513d6 0x126430d856e8413) (w 0x82436a89d90a4a 0xcdc2ed88250326 0x27c3ce820d05e2 0x1cc43a4814f0602))) (q (q (w 0x64e020806d089a 0x12ec2b588f309d5 0x225c020844d0326 0x83417883370bb2) (w 0x53c036809f0f3a 0x1cc20c9c7490602 0x31243c9420991fe 0x1ab410482dd0a0a)) (q (w 0x2bc3cf81930642 0xcdc2ea85c71062 0x8343ca873105e2 0x1d24036809f0f3a) (w 0x1e52057c14f0602 0xe1c2434193835e 0x12640c289eb0413 0x15d4292861b0daa))))))) (q (q (q (q (q (q (w 0x90639880410ae2 0x272c0c282090861 0x15642ae86d50a46 0x11343b1879913b2) (w 0xdc44c388ce8413 0x90426782090932 0x64c19b82f70d5a 0x10439887630f32)) (q (w 0x8340d783368327 0x83414c81d8835f 0xb645e584b683b3 0x16f441881f9035a) (w 0x121c307860502ea 0x157420e838708c2 0x12640d7879303b2 0x13442ba843f0c36))) (q (q (w 0x1e5439880af0326 0x1b404f879d041a 0x2be1808749029e 0xf5435680e50739) (w 0x13bc0c384ab097e 0x122c24d850309d6 0x42f680e10b42 0xb6c00c80850a2a)) (q (w 0x170444b81f905be 0x17642da85c70c2e 0x1d8417883370baa 0x10429f827f0da6) (w 0x1cc43cd81b1041a 0x16d42e38a0c8327 0x6c410683370baa 0x10422687310f36)))) (q (q (q (w 0x7662928b00835f 0x7b423789250daa 0x64c0d782f70d5a 0x1e54020809f0f3a) (w 0x163403341af8e62 0x2141ea83df0002 0xb7c16d84ef0032 0x171c2e0889703f2)) (q (w 0x17542ec848b0b6a 0x6c4106833701c2 0xce414c8474810b 0x5d40fc85b50baa) (w 0x1e741068763090a 0x12644c440e1813e 0x3863b1879901c2 0xce427584e91859))) (q (q (w 0x16d441285d50c4e 0x270c5a542098b76 0x121424584eb0c62 0x12ec10481f902ea) (w 0x1ab40f6846f01c2 0x74c04282f705e6 0x6c40c981af02da 0x1e7410680af0f36)) (q (w 0xc04036853f013e 0x1cc436987970ec2 0x1d243ca804104fe 0x41c090406d829e) (w 0xaec018808581aa 0x80204fc0b9030e 0x208c15881891852 0x2cc09080ef07ee))))) (q (q (q (q (w 0x2e52057c0b90ec6 0x167c4f640e1891a 0x1e7c2478a670daa 0x3842678531091a) (w 0x1e8402087630f32 0x15c44d4852881c3 0x3840b684d113d2 0x2bc04f80b90ec6)) (q (w 0x238c17040e18082 0x7e40ba812101be 0x18a44c441078362 0x16f42c48106830f) (w 0x1e741be8378820f 0x15d40c385b1130e 0x14c40a984bb0c22 0x17cc30f84ab0952))) (q (q (w 0xdc20c4c7630f32 0x37c26a898712ea 0x1e7416f818702a2 0x41c102820d065e) (w 0x6c41cd81890b12 0x1e643d080e10f36 0x27c05c87310ec6 0x1e4c3c080af0df6)) (q (w 0x4cc34481350cca 0x104091812d0d5a 0x10bc2ae40e18f2a 0x15ca0c4c2bf0932) (w 0x6244c389e91896 0x1043b18799030a 0x83408386308327 0x122c43d84bb1556)))) (q (q (q (w 0x6244c389150aea 0xa540c9879b08de 0x1bec07082bf0b66 0x199405c809f015e) (w 0x4cc09a86ad0d12 0x1e640368123025a 0x1e5402087310ec6 0xa42036c14f0e92)) (q (w 0x231204fc26d04e6 0x310414740af8736 0x13da070c26d02d2 0x307c36a41938ece) (w 0x1b415782b50b3a 0x8bc2ce41af8082 0x1b40d78343068e 0x7b61058902835f))) (q (q (w 0x82629985370fbd 0x2014120c29304a2 0x11143d74261823a 0x6dc5e2428f8fc6) (w 0x70c4d542a597a2 0xb6629986708553 0x1c0068155052d 0xbce5e281730022)) (q (w 0x1e3a180c5331759 0x1184231842107ae 0xde62998758865f 0xcbc30785dd113a) (w 0x22641808ad50036 0xa6409181370236 0x98440282b10576 0x864454426185b2)))))) (q (q (q (q (q (w 0xbbc0f2832a8713 0x7a4176438b85d6 0x9821d4c1f1073b 0x170a130c84f027a) (w 0x45a1d6c53700d6 0xeea1d8c2ed008a 0x8640ff43b388da 0x14ec29b87228797)) (q (w 0xf76289896e87b7 0x1574289841d142d 0x113c35743f78ab2 0x124c39043f995d6) (w 0xfdc2458c310853 0x245a1fbc65905fe 0x177444b83f70532 0xf5c231860f0c12))) (q (q (w 0x1a8409e87150cb2 0x98409183f90a76 0x7ac58c43f7826e 0xfdc424447583e2) (w 0x123629b86b887ef 0xe2c14980cf0b9d 0x1f62247c2bf04a2 0x33c2ad44958a42)) (q (w 0xe2c175829304f2 0xbfc24640cf857e 0x2b545f98bc48953 0x85441d85ae897f) (w 0x14dc3d684950cde 0x123c254812307f2 0x70c44143f98236 0xfe609e83f88953)))) (q (q (q (w 0x46c24785370fc1 0x98409b83f707f2 0x21a21fcc84107ef 0x12fc46d44c184a2) (w 0x46c08e8747019e 0x1d44130865d026e 0x33e09e83f907ee 0x33c1fbc53b0e35)) (q (w 0x12fe29b87ba87f3 0x98409b811b091e 0x12fa067c0cf07f2 0x1ff4598426184a2) (w 0x198c1ea866c87f3 0x14dc3ec448f9196 0x131e29b866e897f 0x13a638281e311ed))) (q (q (w 0x140e6198bbf1785 0x121a067c13f019d 0x14ec32c45058936 0x1464204855a8a53) (w 0x45c04780ad04b6 0x12ca29ec16d03ce 0x73c023805d0792 0x141c05683b1022e)) (q (w 0x95412682ed0a32 0x45c1b2805c808f 0x156420380ad0862 0x15260e18b510aba) (w 0x1524023849b0ab1 0x224c12682550c1a 0x10c42ad404785da 0x1741b2836b0a5a))))) (w 0x96c005808f022e 0x4b7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1425454),(16,1094477526137757831),(23,6789163015433541066887),(26,7822338328240803946633),(31,747805852612901954708832616486),(32,12483739734),(35,2776773568235293173443548229101120527382282384),(37,9187577560622870315190),(38,6125901792013389058371239960510511),(53,101167351931015),(54,12886425686),(66,57128534099272615930806408),(69,534854176828936409132123234440),(70,8117414157133615882380),(73,828762948696760467),(79,103916131229862),(85,8006841779632104186002),(87,109411771653779054783848495),(88,10738679831),(89,87971467567251),(90,842274297670213779),(93,1094478076094898330),(103,1135009921240342615),(104,136905574195384),(112,467996952189899587335354499216),(113,79170609209391),(125,102265051635847),(131,1072111388281020389706378379311),(166,91284746309640615218200616),(167,138551351525462),(168,132504641470609),(169,23757471843),(170,873790146729820294),(171,873792345753075846),(172,873796743799586950),(173,124804368777350),(174,155186539079191546771280519075977541050402),(175,11419319741546961422224856298497859665496098856992),(176,14905419600110310195234),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(187,9664380975),(188,139104060121269),(189,100616656593031),(193,7121285487298574753916),(195,626470506366924330677927387281),(196,136902688039065),(200,1017922379652120710),(201,5111783787106126014170596113776812),(215,837757502158413910),(217,166038135464103),(218,297137347420929252496962289698),(229,837765199746654346),(230,1053944579064430763),(231,1053937981860438154),(232,1053944578930204810),(236,76473745650166568704188588),(237,1139547611231772854),(238,62128917233745),(246,240188176162134633738611720209),(260,16644980823),(265,106114684625049),(288,9150427334857607790679),(289,36272091640008663909163026),(293,846779546430816403),(299,837769598330101906),(300,66498926925102680015872140),(301,188591534572903029040662917652442015195206567018561680),(302,1089973376486105234),(303,1589803657770450970),(304,842273747645497431),(305,52174511276858908223245567086349860904),(307,9335146997514868547765),(320,1139516821281767510),(322,63145672633752686771464434882573721647),(327,1135043453593067613),(333,14020088509750865256508),(334,3245556950938213167385923750944815),(336,13577312602189237706800),(338,564557181948514960797456375962),(340,846779546028187787),(341,4464548965583463874585),(361,74960522106096258303393944),(364,136349106233360),(377,68915671624575129729958038),(381,133606434717830),(384,1116991675178483799),(401,1080911193931391023),(402,1135012671898730652),(403,9187564022332975931565),(407,106394622148047674540294161),(408,2776693251626718978488336732127430981271904306),(414,75264635255000071962632344),(430,14942313105852063088706),(444,136352327458880),(445,13423403142),(447,1085466478122246230),(449,16644980822),(452,102816082665617),(453,76169411027718040785748122),(455,136903225057464),(458,977373487780929670),(459,1049431082355728518),(462,1067456478330593434),(464,15705145547),(465,13691871370),(466,15705137290),(468,130304678666394),(469,1504253408134668358),(470,73146801312747044432068695),(471,1085473625417711761),(472,66497856896835771717288075),(473,133606435037354),(474,15772442679),(477,129207784546474),(485,96218878656657),(492,79172421288017),(493,16241836119),(494,1878135743177261116),(501,2028466291749516060052333485178886),(503,32342381650910976496230442),(505,14228807826),(507,12214599767),(508,76171514199740671709274281),(510,29319845686888028120154144),(513,133605831123122),(531,16644243545),(532,1121524412534620214),(549,20771479611373918284407259527203119136),(550,1121498024323154006),(557,1032515441575152628765896966170),(563,2535581007247682056356713288040480),(565,8412584596255769239727),(567,16242262243),(568,136355885326525),(570,136905372442797),(582,133051376656412),(583,131951059804241),(584,1982519),(586,41377130021449058588085247898989068320),(592,1117024664151195814),(595,616566985757421333402327842989),(596,102816619552907),(598,9039999095634050605222),(607,133057014005847),(608,864793945074720832),(609,68915929865478613935382674),(610,13429788191944845393964),(611,133050571350032),(617,37783212016548400826384464),(622,1135039063399416012),(623,1135039063399415980),(624,8892357580805304238225),(625,1135037413930401964),(626,9298240006267967209642),(628,869297544769151130),(632,15906709713),(633,1085495618536349871),(641,601695383163987874339808968850),(642,136902486597798),(644,29319808793399880902377501),(650,14942159955973048975366),(656,616566981956874076480680198176),(660,100065222516752),(661,626472622208523650349258932401),(663,9298276039463032750258),(666,616566985757421325704538464401),(670,338957795036687417229726529400214752805016),(673,1121528814138425517),(674,1103515514939424947),(675,1139544311153205436),(680,139104932995265),(682,9187528012229667905686),(688,14020088509751939129436),(692,15237731263291868012594),(694,80273610948675),(699,1139547611231649980),(700,14351864145614343323654),(701,37783101309053563100954672),(702,14315123789751604543522),(704,14499591230488700059682),(705,15089887040847405711394),(706,3023169),(707,27808651491857247890653210),(708,3547451),(709,3318029),(711,3318031),(712,3547409),(715,626470506366924338924667502768),(716,3514653),(717,3547421),(718,869298643206905942),(719,124257230577833),(721,50180385215554181418736295569766285346),(722,3186987),(723,1139547611231617208),(729,626472924476817976968210743453),(732,3481903),(734,3547439),(735,869290945887281238),(737,1089951383434608754),(739,3383611),(740,76472970801334986428973250),(743,1121529912375042229),(744,1139544312159592629),(745,1080944184179867760),(750,3547457),(751,702641815480746012),(752,1116972981198831736),(753,138555110088899),(754,15052993570294320398402),(755,1053941280395296874),(756,136904365695145),(757,14228807859),(759,111225787599529900205940815),(762,3449175),(763,2842945),(764,3416411),(767,3514715),(769,11585118278274758623261),(773,3023201),(774,1026919683100868776),(779,3383659),(780,3416427),(784,1121529913650045097),(786,11806208973589243494429),(789,1139544862318485724),(794,16711983320),(796,70729097265498520043225259),(797,8633918497494601515146),(798,16913465468),(799,1053958323832209555),(800,101167351906343),(802,3416445),(803,96218610188433),(807,94905289007702009469853725),(810,8117414171977224265876),(811,1121523865061089449),(828,684627416971264024),(846,133605831188693),(847,1121529911972421813),(863,12765561280206345945159),(864,136905372827856),(866,819735405792378934),(867,837749804301860922),(869,864771402066083904),(870,9298244509318241714380),(871,5132066196407620016681475903127746),(872,80273610948686),(874,98967590600790),(875,80273610948698),(877,80273610948704),(878,64080595611984007657504902),(879,103366643826845),(880,37782916841612276182507549),(882,1121529914053034197),(886,1135006073687965820),(887,819750794995089425),(888,1950162546862784544),(894,6494033124652764766344),(895,1139544862318100653),(896,8633913996085943459883),(897,134156727894228),(900,1139516820946133145),(901,127558517137609),(943,116560246309013),(950,133606502392010),(952,8117414157133615824923),(986,98967590600800),(990,16644980832),(1010,8855301942176215605295),(1011,12322934001327489499206),(1012,12323542065895017365574),(1013,1026942225639678146),(1014,37782510927659966457446429),(1015,1117024659184681049),(1018,133606435258566),(1019,2892091),(1020,2312442300053332916468614301057042),(1021,100615380738099),(1023,11806425149669892284448),(1024,8855139778499468304443),(1025,8670987639222433071242),(1026,16644489303),(1027,2031798),(1028,1080956830509563958),(1029,8965991420966902775942),(1031,76171477315281164759933111),(1032,109962371203209),(1033,132502896615594),(1034,837771247731761298),(1035,139104596893867),(1036,76473450479740094625972418),(1037,127558516924591),(1038,1139547611231568050),(1039,29319808829428677921341469),(1040,76168082506308679511793696),(1041,80273610948694),(1042,3514721),(1043,2892097),(1044,626470506071623299811903905949),(1045,29319845686888028321480733),(1046,1085473625417785504),(1047,3121473),(1048,3383643),(1049,2892123),(1051,76169447916704787734986908),(1052,100617126535338),(1054,1414228693312036890),(1055,16980418780),(1057,12886392896),(1058,869298093920985248),(1059,1139516820342284448),(1060,138550679928919),(1061,100617260753046),(1062,9187573042176412975271),(1063,2031712),(1064,134156727500883),(1065,134156726722611),(1066,14315123807345938333762),(1067,16644522042),(1068,16980418748),(1069,111230030706449573086756912),(1070,869297544769192109),(1071,133606032556210),(1072,16309330098),(1073,103366643826827),(1074,500184299868763656465291255862),(1075,136355683762240),(1076,16241918016),(1077,2535581007247682056356711945732113),(1078,1139547611231699122),(1079,133606502391978),(1080,12282364079),(1081,3383631),(1082,1589814654229102662),(1083,133606435078322),(1084,1139547611231748312),(1085,136904834941014),(1086,1139543210634641553),(1087,2031845),(1088,127556637876399),(1089,12282355882),(1090,1134992872366907451),(1091,8929061886975671803965),(1092,1597606),(1093,783706608773414958),(1094,133053390708871),(1095,106115154436265),(1096,869297544702107818),(1097,16711983288),(1098,132505715417264),(1099,3481969),(1100,16912711773),(1101,74960522106096258035064984),(1102,11806208971939372072977),(1103,6494024117452704669832),(1104,76171219020309195453202601),(1106,3121515),(1107,102816753819802),(1108,102816149790893),(1109,1094477526070509718),(1110,869297544769216672),(1111,1053944579131490442),(1112,96768768417927),(1113,9150422825756194070571),(1114,129207784136843),(1115,1139543212648317098),(1116,3481963),(1117,32644945066126123295170586),(1118,12685009069),(1119,11745444009),(1120,96218408771723),(1124,1085496716772614289),(1126,1139544860908855483),(1128,1080959577744744497),(1129,56826413437437686773571754),(1130,14020088508102268911676),(1131,13577366650333239574576),(1132,7084252354570109820987),(1134,8855301946026721869968),(1135,105557411618833),(1136,7084401006900703273116),(1138,1116998273120706712),(1140,76171514204269013838266580),(1141,1121515066820534441),(1142,136903694622889),(1143,129204361674891),(1144,106115020226720),(1146,1094477526070542490),(1147,869297544030929050),(1148,106115221528736),(1151,85767678812187),(1152,14564253830),(1153,29319845722916825407553568),(1155,1099011914909311159),(1157,101167352135827),(1158,136905573990569),(1159,1094498968359362743),(1160,8412544060559849750675),(1162,127558517063874),(1164,1139516820946329760),(1165,13356005721448725102666),(1166,136905372598448),(1167,869298094524833945),(1168,29319845736440270149648410),(1169,133606435258568),(1170,136904365760681),(1171,84672664223889),(1172,1589839395724034140),(1173,29319698112943136233275424),(1175,1562802403186180128),(1176,132506319249577),(1177,869295894494970001),(1178,106113208074385),(1179,139101174431901),(1180,9187523508080217538713),(1181,8966176069101918019757),(1182,133603012305043),(1184,1139547611231748280),(1185,136901546549337),(1186,13577312604388260962352),(1187,824256049930616982),(1188,869295345343209638),(1189,950360688727310483),(1190,1017914133046411399),(1191,136904366031017),(1192,1121529913046130869),(1193,136905574195416),(1194,1139547611231781084),(1196,1121529911972389045),(1197,1085497266327126161),(1198,34156139337730741036646417),(1199,106115422896285),(1200,851278747542053002),(1201,1585381974309797920),(1202,96718234826095207838384153),(1203,101167352135815),(1204,1121530462130938039),(1205,9187577551823354388658),(1206,1121529910831538323),(1208,121509726724252),(1209,3023195),(1211,72542670448848202592682128),(1212,1085473625619144864),(1213,1121502422705299616),(1214,1085496718383251629),(1215,34155991687204313848217632),(1216,1139543212648267957),(1217,1062978719844114637),(1218,1139544862049927341),(1219,9335079443521531822237),(1221,76171514199766513990631595),(1223,11806353092076122865689),(1224,1103485275349622938),(1226,132506990485680),(1227,76171477315286115313942738),(1229,101167352062102),(1230,1715924790516842528),(1231,37783211944482009621430304),(1232,11812593833),(1233,1589806406616678432),(1234,616566981956874076480680189984),(1236,1094504467595501762),(1238,1058449279075721355),(1239,1135039063264878779),(1240,1058452027854921882),(1242,1094477526137757862),(1243,1085495067505270953),(1244,1121502422705299632),(1245,1044959370579132584),(1246,8929061901822569136274),(1247,4612122915974116933661),(1248,1099011913835569335),(1252,127558517203138),(1253,9187505488733100589209),(1254,1121502421899804825),(1255,76171514204273961640632536),(1256,1121523865061171353),(1257,851282596369686674),(1258,11806479192865622130720),(1259,11806479192865622065184),(1260,1139547610493149365),(1261,1139547609687875765),(1262,8929070911221921120426),(1263,13288415331),(1264,842273746773524627),(1266,842273747780214938),(1267,1135041812513849533),(1268,1139539913106366621),(1269,136903694672041),(1271,11621863147636018077725),(1273,14564253847),(1275,10738647067),(1276,9187564040476863873177),(1277,75264598474127206277038233),(1278,1661881594719895584),(1279,34156139369260888915304480),(1280,136903694557337),(1281,136905573720233),(1283,1589832797848731696),(1284,34155991763778151360233489),(1285,73449401725068866288173190),(1287,136903694753961),(1288,1139544858761240749),(1289,1135041812513890484),(1290,623997044361371742119478616244),(1291,37783211944479808718872593),(1292,869296444452053046),(1293,12765561280206010277917),(1294,1657452763560935472),(1295,11812593799),(1296,819741454247182390),(1297,76473561164692741804105885),(1299,133606435012778),(1300,1058448728715903115),(1301,309519165923712737481087778833),(1302,11806208973589042167833),(1303,122105197422654854925770786),(1304,851283146058317978),(1305,819754099772031030),(1307,29319808829438021958082586),(1308,133605831155925),(1309,128108339789999),(1310,132502896590993),(1311,309514329630138468605683425297),(1312,133606435135701),(1313,14564352146),(1314,1139544860908757171),(1315,132502896558225),(1316,127558516859049),(1318,14564352151),(1319,1589821252104241226),(1320,29319845736440270149992480),(1321,1094478076094881962),(1322,129207784259722),(1324,869287647553724561),(1325,869298094323531929),(1326,106115020071065),(1327,1094478076094660755),(1328,869295895300276381),(1329,7121294492848293650486),(1330,6715317473098133643318),(1331,8966176091094164013250),(1332,1121529913046163637),(1333,106115221553297),(1334,100059182391313),(1335,96768768688297),(1336,106114214731921),(1337,130303940485293),(1338,58639839069350577686372486),(1339,8966135548799832473746),(1340,1053944579131490459),(1341,101167352111254),(1342,873794544776331398),(1343,684600475714592801),(1344,1860111447855022122),(1345,119310502117542),(1346,130306960687260),(1347,15369437304),(1348,1950085030084952102),(1349,79171280298031),(1350,869283245211639855),(1351,72846193324476700395323568),(1352,100615448510550),(1353,100065759912075),(1354,1072111691360620170398830813226),(1355,873799495061913738),(1356,136905372745894),(1357,1139531665762648237),(1358,1121528814205796553),(1359,1139547611231699156),(1361,13577312602188029493265),(1362,1491040),(1363,12987070831177165439005),(1364,450644330439247676003790012448),(1366,1121530463204548777),(1367,1085496717980590253),(1368,1491034),(1369,16912924796),(1370,8929021365024385925136),(1371,8929034874177625145458),(1372,1026926829993599151),(1373,73147133340642768407642226),(1374,564559297937638673671957897362),(1375,837768498281513018),(1376,8412526042313250930856),(1377,102815075868819),(1378,16309330146),(1379,103366643761291),(1380,103366643785867),(1381,864790096045736000),(1382,1135037413930442924),(1383,9298244509318241452204),(1384,132502896615590),(1385,864793943195304000),(1386,102816082665626),(1387,102816283992218),(1388,15167963270),(1389,133606434980006),(1390,133606435258534),(1391,102816753819818),(1392,8375664084311025746090),(1393,14832787602),(1394,9335151513209392218258),(1395,837765749569536138),(1396,12416573609),(1397,1134992874514653275),(1398,85221144526906),(1399,34155991763780352531103776),(1400,102264245534767),(1402,12322906976431257542726),(1403,819734302320672815),(1404,1121502421899878560),(1405,9664413743),(1406,1116971880478793775),(1407,1139547611231781052),(1408,9335151511563211866284),(1409,626471413208682846405227020459),(1410,96768768680071),(1411,11745443975),(1412,1094504463232483414),(1413,1099011912359174291),(1414,36574175493945280184918033),(1415,96768768532615),(1417,130303873360038),(1418,12987016787981905813536),(1419,65289410570967669760229521),(1420,136905372827824),(1421,1139547610761617589),(1422,1121528812326559913),(1423,9187577554575019221164),(1424,12765628834750780792858),(1426,1139544860908757149),(1427,13355929156955920621615),(1428,1085466478122491990),(1429,76171477315281164491440278),(1430,9187577560622870315189),(1431,794833976715789493584905240608),(1432,9298280541963685331113),(1433,1121502422369714342),(1434,106114617548970),(1435,1121523865061171383),(1436,9298212923638247186507),(1437,869295345208991904),(1438,869295345141883040),(1439,132506721837229),(1440,83569393999950),(1441,1103483076057931942),(1442,1053925882802675799),(1443,1089954680358510679),(1444,1139516820946280621),(1445,8929061902373466046630),(1446,129204428857483),(1448,15637799081),(1449,616555801939071663091001532552),(1450,127555698098265),(1451,8375632554165831827623),(1452,16711983256),(1453,1121502422637977753),(1454,7181434955),(1455,75264672202539662455619765),(1456,7121262966551994310710),(1457,129758144512204),(1458,12987016787981637378080),(1459,84122774093878),(1460,119310770569368),(1461,14564303000),(1463,1134986279256858705),(1464,702640713217220636),(1465,869298094457921712),(1466,564558995521729838427049132200),(1467,14027415690),(1468,977396031527518352),(1469,851281496925184150),(1470,15772459234),(1471,7121276478999942758446),(1472,16175112368),(1473,616567590700018536529611923601),(1474,53340323960378410832303309963257151520),(1475,133602945056915),(1476,68915413320611904489668742),(1477,1139540462661075096),(1478,7084252339176946802713),(1479,869291496851218592),(1480,648571678896660496),(1481,134156727894237),(1482,8707921672960638042284),(1483,8966180598540001484974),(1484,106115221594269),(1485,7158165463547801387146),(1486,873798944769106058),(1487,1121523863249158325),(1488,9187523484988258820246),(1489,1089995916138823819),(1490,101167352135855),(1491,1094475876803190959),(1492,68915929865478614002499718),(1493,9150611980242568675448),(1494,1116991675178483832),(1495,1982560),(1496,13355924648408021327914),(1497,132503701938349),(1498,68915893012529460567990440),(1499,846779546229465235),(1500,70729281732942006387622062),(1501,8892389116999019921579),(1502,1139543211641372845),(1503,1094477526137757865),(1504,76473708765689468830515373),(1505,124806650757288),(1506,8412557571359201657000),(1507,564559297457987292910505246854),(1508,869297544769167533),(1510,869298094524981417),(1513,1094478076094898346),(1514,792721505079361617),(1516,9335169527061367193780),(1517,9298262511619103187123),(1518,1657454962584387632),(1519,9298240006267967250602),(1521,100617126535337),(1522,8412557571909225906326),(1523,124257096245382),(1524,9298280542513306992820),(1525,1121521114201645228),(1526,1139513522210095258),(1527,824242304827080728),(1528,810742502202212376),(1530,68915929865476964667949194),(1531,76171477315255875388407976),(1532,623995229164649726271867469996),(1533,98967590600782),(1534,9335137996364001443984),(1535,76473745654669068887064752),(1536,9187564040474582171816),(1537,837748700830187567),(1538,684626314707345437),(1539,1139516821147631786),(1540,133050571571247),(1541,127558516940969),(1542,16644980918),(1543,564555065922452710034360025104),(1544,8929251051358054056050),(1545,106115489988753),(1546,9664462895),(1548,11806425149670160719904),(1549,9298240006267967234218),(1550,623985859804967667872587481233),(1551,869298093786661009),(1552,991322),(1553,1067467472507240593),(1554,6936696433977169379421),(1555,87971266240647),(1559,1022416083272196268),(1560,13577312602188029632529),(1561,133605830836370),(1562,1121529912375124149),(1564,106115288711349),(1566,136902151151773),(1569,73451135691984149840797782),(1570,1139547611231822008),(1572,12765583798204147130397),(1574,626472924403071551762119073945),(1576,1139547611231355049),(1577,1139547611231232153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156402e839316d1 0x9c41d881170ab6 0x14f4023825b04de 0xd7c4e4404785da) (w 0x14644a7854f0862 0x14ec390405d8a0e 0x127c3f28a0904b7 0xcf42ac841d0916)) (q (w 0xf6a137c01b0246 0x183445f826f00ba 0xc3c17185291126 0x33c08d80470616) (w 0x11141eb8782808f 0x210a02ec46108ca 0x17430785dd113a 0x14ec33e405d8036))) (q (q (w 0x17419ec42304df 0x804424805d8a52 0x9ac167819b0342 0xe4c21843b18532) (w 0xe4e2ad8559080a 0x1832294c53b14d9 0x1942296c1b716a2 0x14a432e8659053e)) (q (w 0x14b4424801b00ba 0x11541b284310aba 0xbb41c9840b04e2 0xec44498047021a) (w 0x11e067811b0246 0x284c218835f1015 0x2c142ae8559080e 0x224c306821f16a2)))) (q (q (q (w 0x4e4023405d8712 0x18845604047900a 0x235400d871f0712 0x8143908645041a) (w 0x11844df85210c0e 0x1a84126842305fe 0xf6c38e867d0e4e 0x52c091853b1086)) (q (w 0x201402380cf1132 0x436116891c808f 0x17612284a900b9 0x2f6a1d8c2bd0c19) (w 0x124c068855d080e 0x14a646f865c8953 0x1e3409c80610cdd 0x14b612885370036))) (q (q (w 0x80415281a114f5 0x14b40c5811b023a 0xa960678b59008e 0x91402e8ad50761) (w 0x83424a405d96b2 0x1f8435c89bf05fe 0x14dc434801b168e 0x52c08d889900ba)) (q (w 0x9440678123054a 0x87c5f1405d808e 0xa9629b8ab68297 0x11c128805d0411) (w 0x17629887cc808f 0xec60b9800d17e9 0x125629282c50ab5 0x14b62bb8a8515fd))))) (q (q (q (q (w 0x145c436890d1785 0xdc426a85748a7b 0x20743ab4549930e 0x13aa2a5c3e907da) (w 0x8cc306454d8b0a 0x13243ea457f845a 0xac417945858fb6 0x6422c6c2930576)) (q (w 0xba22d0c00906a6 0x8cc27b45a98c72 0x1f2460845ab893e 0x2f0c1d884b48b5f) (w 0xe76188839c8b63 0x11f41268c530c19 0x16de03086668b6b 0x17061ce85b507b5))) (q (q (w 0x17b61888aff07b5 0x28cc500841d03d9 0x10fc421853b0cb2 0x2c6c57f895505e2) (w 0x17ce544860e83db 0x17042f681ed07b5 0x13b43aa41ed8036 0x18242ee8897066e)) (q (w 0x123c3f284650c1e 0xb3420e8559093e 0x12ec2b583b1121a 0x15ae178801b08fa) (w 0x123c3f2833710b5 0x122c24f85dd112e 0x11842ac860f0c12 0x2f0c21f841d01a6)))) (q (q (q (w 0x145c43689550a7a 0x15ac1ed801b0246 0x2fb417782f10622 0x33c09181ed05d6) (w 0x4f460a813d0236 0x165c25340d38036 0xbb437f81e30a46 0x2ef20f6c311073a)) (q (w 0x31342d544a78622 0x34e06988048a7b 0x8341ea8b2f0ffd 0x165e29b878c8ad7) (w 0x11922e0c20d1289 0x225c41284ef1286 0xf5419b85d90bb6 0x55414845ed841a))) (q (q (w 0x1856003800d0c27 0x123c3f285f308c9 0x157420e842f17fa 0xafc00d8199033e) (w 0x17cc231461b82ea 0xd840f6848f0fca 0x15d4291843f08ae 0x186c5e2839d102e)) (q (w 0x224c00d82ed035a 0x14a20f6c175057e 0x119430785dd066e 0x10bc5fe848f0fca) (w 0x6640cf855d083a 0x7b417883110c1a 0x91415f88930036 0xa4c14a801b182a)))))) (q (q (q (q (q (w 0x4dc08d811d027a 0x34c0678123057e 0x9441ce8bd883db 0xd8642c82eb0c1a) (w 0xdb41b78457107d 0xbcc188836086df 0xdbc12082bb0562 0x33c09b811b023a)) (q (w 0x1e3a067c1ed01a6 0x182c58a40d38a66 0x281c58a41ed8b82 0x1114333424187aa) (w 0x103c3af43618ce6 0x1adc17f87dc873b 0x2c5441387fe8be7 0x186e18589908c17))) (q (q (w 0x6c24787e507f9 0x6c067817687fb 0x13e41f08456819f 0x1bfc26b84a70816) (w 0x4f4067461d845a 0x18a65e2858c819f 0x1482316c53b0e19 0x1d04351873b05fe)) (q (w 0x18ce29d86a08c5f 0x18de35585090f05 0x142231cc0610d55 0x196435083d70416) (w 0x4dc29d87150e32 0x6c0368af10036 0x33c03683f7019e 0x1ba60a889228c97)))) (q (q (q (w 0x192e421813d0c95 0x1bde0678af10035 0x113c17f85ed0c5d 0x1bda317c6a30e82) (w 0x311433746f7827a 0xd6438146f98a6e 0x169c28b85b3085a 0x122c50445b39126)) (q (w 0x169c4a0841d0e0b 0x118c2b28b6e8ebf 0x156c32288250a26 0xcdc20e85d70bb6) (w 0x4dc44c88851206 0x22644d247678246 0x23441058673026e 0xafc09e81230ece))) (q (q (w 0x1d9e1908bbc8ce7 0xbdc329875f0919 0x142435b475f8bda 0x123c31b875f0f56) (w 0xbdc31c86528c6f 0x1e0c07286aa8c73 0x194c07286668d6f 0x171c16e86b700c2)) (q (w 0x18e631c83370baa 0x18e4468820b0df1 0x4dc08e8293047e 0x1bdc15f86730246) (w 0x33c00d806d0c96 0x4f460a464b827a 0x2d2a325c01b0c96 0x108440f4673830a))))) (q (q (q (q (w 0x1bde29986ba8d6f 0x1e0c331820b103d 0x108409b813d0d56 0x300a331c78f0e5e) (w 0x199a37cc663027a 0x199e33886530d6e 0x14263d785090d75 0x4dc33383d70a66)) (q (w 0x1b432586f90cc6 0x198e09e80cf0036 0x198c105813d05b1 0x192c067806d0036) (w 0x13da067c64b109e 0x4f4294464b8332 0x16c2067c0cf0036 0x27a44c089550ce6))) (q (q (w 0xa6414a45298992 0x199e249855c8cc7 0x84619886302b5 0xb6433246b784a2) (w 0x169c52189c08df3 0xd4c241475f8a2e 0x9342d4435386b2 0x156c1e389ca8f2f)) (q (w 0xc2c30d8113021e 0x1e21e3c0a5058a 0x6f40f181570056 0xc3c02c82ed14be) (w 0x1e641e386d50c37 0x10b429643c78ec6 0x248c50947e58b4e 0x124c068855d085e)))) (q (q (q (w 0x1fce29d87148fe3 0x944010815b1865 0x20360de82ec8ffb 0x4521c1c2090705) (w 0x694243481f80b2 0xa1c25048358332 0xea40df84b4850f 0x210618086d49077)) (q (w 0x203237bc6f70d59 0x446074849861e 0x2f0c600485b800e 0xcc5af855a9147) (w 0x25f2461cb531396 0xd8c46148c5845a 0xb140878c1d00b6 0x272c58b405b814a))) (q (q (w 0x2840468453130e 0x230e02c832102de 0x157240fc321103d 0x12764e58371093a) (w 0x3522d0c3590b41 0x6241b848c7814a 0x224c4e5855b0a46 0x114c54d48cb857e)) (q (w 0x67c5a544538642 0x19ca467c55d0b4e 0x183430a48db98a2 0x29418f81128c2b) (w 0x184e0ac86128227 0x224c29a842d0ccd 0x14c03c48e3857e 0x22ce45987d491cf))))))) (q (q (q (q (q (q (w 0x23ce31482bb17c9 0x2bfa30ec8290c39 0x64a414c4d10642 0x238e15f849311c6) (w 0x302a47dc46d17cd 0x27244fc48fd834e 0x42ca80ea920b 0x43c0668a008003)) (q (w 0x6043800081d7 0x280402980cd021d 0xbb430d83c7039e 0x21e3b180f10242) (w 0x4b417f8b85066d 0x1e6c24880870d5a 0x2dc4114087888a 0xf1e07889ad0242))) (q (q (w 0xed42eb83dd0095 0x4b417f83370922 0x199404383c70d5a 0x111429d878100c2) (w 0x14ec3d140879586 0x3ac3064087810e 0x16c5b381bd00a6 0x3c417582ed0242)) (q (w 0xcdc2fb843680b7 0x4b44df82ff0822 0x1c741cd805b0d42 0x16e39384450e2a) (w 0x3c44d68b670241 0x209458a872081d7 0xcdc1ed85db13f6 0x4b44df82ff083a)))) (q (q (q (w 0x16c38f80eb0d42 0x1c9c03084450cb2 0x16e04387170e2a 0x16c043c62d00d9) (w 0x201c55880cf0036 0x272c278855680b7 0x2b942da84db1846 0x2b0c42c851715fe)) (q (w 0x4b409a865281d7 0xd8c07583fd037b 0x3c43f2852d0532 0x2b942da86ff0752) (w 0x2bfc28b80cf1586 0x170a075c577087e 0x1242004c0090026 0x2e4a1d4c80701d6))) (q (q (w 0xf1e2b88573095e 0xea438b80eb07b5 0x16e02d8087100e 0xeb407c880d17c9) (w 0x2e415f8893016a 0x1ac56481628753 0x1adc1d4876317ca 0xafc44980b50172)) (q (w 0x3dc0c78162816b 0x22ac17588630b52 0x4821d4c2510bc6 0x63c0ad43ad8172) (w 0x218c07b8c3307bb 0xff612888ab05d6 0x12be05c80b50706 0x1656351812d0c5d))))) (q (q (q (q (w 0x1b1c2dac0ef0241 0xafc03580b9127a 0x186c29b873c8c37 0x33c00d82bf0b2a) (w 0x16c257872f00da 0x165602d84af10ae 0x14dc39e85b30fc9 0x165430dc857057e)) (q (w 0x16e02d84af00da 0x12be25e83d509a5 0x156a269c6270b81 0x256a2cac2c50a36) (w 0x14ec3ce462d8996 0x3002317c20d0e42 0x19923f2cb8306b2 0x203629d84911886))) (q (q (w 0x1c5c32c87e507b5 0x18bc5c08b31101a 0x1c823f2c20b040a 0x14f460049098922) (w 0x24241ed87630cca 0x1f9442c80eb08de 0x3ae00d820b041a 0x3ac386880d0e75)) (q (w 0x16c105820d040a 0x1ba2075c8070036 0x20341ed86590926 0x14f6317820b040a) (w 0x18bc29e880d0e2d 0x183229ec20b040a 0x2d8c20184cd049a 0xdc4491846d092e)))) (q (q (q (w 0x1ba63168b8102a2 0x6c02d853d100d 0xff425f40eb81d6 0x2e4106873b0f3a) (w 0xafc25482928a7b 0x2e41fe83830172 0x215c5c088e28953 0x814254872d0cb6)) (q (w 0x16c075853d0416 0x103c06c44a98036 0xafc4e5849d0ab6 0x55407c8120893b) (w 0xaec0bd824f052a 0x199430e86290b1a 0x5ee5c080b90ec6 0xff40bd80b50411))) (q (q (w 0x2d605c820b040a 0x14f405a861b00d9 0x6c02d80eb0952 0x12f43c5405b819e) (w 0x2f0c52a40b58f12 0x5ee18586d481d7 0x3ae1d8800d01d5 0x1c7a053c0a701b9)) (q (w 0x1c5443783d50af6 0x3761ed853b0e42 0xf54248857b1611 0x3743c0879d0e2e) (w 0x82617881f103ca 0x10bc2bd89230e3d 0x28cc24d8a0107aa 0xf6c29d87210e2a)))))) (q (q (q (q (q (w 0x10bc49143fd900e 0x15ec3cd849b1402 0x1c5c36a83d50922 0x201c1fe87810f3a) (w 0x1a8429d86ac87fb 0x9e42ad841d137e 0x8241fe830b058a 0x82640382f1088a)) (q (w 0x138c1e083c90101 0x16ac01882330fe2 0x19641858a33059a 0xdfa040c4750d42) (w 0x203435686650616 0x4b409a80810a76 0x2acc40382f10a42 0x20431782088103))) (q (q (w 0x6c5588ab3088a 0x206043805b019e 0x82624f82cd17fd 0x3400380110bbd) (w 0x124462986d486ff 0x314c1ed44a98a76 0xc4425487171466 0x2040438807061a)) (q (w 0x249c468408180b6 0xa4c1728120810f 0x123624686ac8953 0x12a605c82bf0951) (w 0x63c07b80f902a9 0x9442f188ab0716 0x23cc0b6830f0706 0xe2e05c84a910fe)))) (q (q (q (w 0xc4405c836f11e5 0x16c067838b0626 0x3bc493438b8102 0x4d4351865b0953) (w 0x11d439d85ed025a 0x1b1c5bd81850c1a 0x24f403582950526 0x1cbc29b82bf0e7a)) (q (w 0x1cdc05c806d10ae 0x16c17880810716 0x442e9405b8036 0x228a040c00d000e) (w 0x2e821c5c2c5059a 0x1ea2290c7f10926 0x2e5229ec7d7088a 0x205225ac4b503ca))) (q (q (w 0x1636285850d013a 0x15d44ca840b0b91 0x16845c1440b8ae2 0x2e0429d83db0cb2) (w 0x9b423a860c8b43 0x168405c82bf0526 0x142a104c2091702 0x169c49e85551486)) (q (w 0x2e415f85171282 0x16ae39087d90aab 0x3c00485b30a59 0x2c6426a88cb06c6) (w 0x16ac10485a1057e 0x1aea004c5370a76 0x11442c3820981ca 0x27dc45d4363887e))))) (q (q (q (q (w 0x14741b1856f0976 0xd8e3c7839b0362 0xbdc2b984510d75 0x26a4315452d85e2) (w 0x1ebc1b187d50b0a 0x21f41b8851d0a5a 0x1f6c33880b902a2 0x201c43f83830ef6)) (q (w 0x83410285330012 0x240424143638416 0x11bc446849313f2 0x157448085448a5b) (w 0x1516249806b01a2 0x2e415f82930a5a 0x3c1aa88028b0b 0x132c58c45b386b2))) (q (q (w 0x2e42c285b3093a 0x7d22c2cb810b42 0x1f419283e50782 0x124021800d01de) (w 0x174c04388090492 0x62403582950526 0x1f6405c82bf127a 0x161446887c50e42)) (q (w 0x83410285370a76 0xb5c03683630416 0x21e067801b00b6 0x2e43c7829d0f5d) (w 0x92426680ea853b 0x11b45958b631262 0x111414e87d50c5a 0x1f6c33880b905f2)))) (q (q (q (w 0x18f443f83830f5e 0x8142998087100e 0x1b41b1820b041a 0x33c00d805b05ae) (w 0xe2c23a86fe810f 0xf6c21485171282 0x14b2192c4e70a76 0x19ba1b1c2bf188a)) (q (w 0x245cb86c107c2 0x127426484e70a6e 0xafc44983630b66 0x261c29440098172) (w 0x2403481350c72 0xd8c2d9849d06ca 0xafc4498293047e 0x2616b83250172))) (q (q (w 0x13bc3818a810c4d 0x25042d3848b085a 0x12ec26943258a2e 0xbc42558aff0c2e) (w 0xa642c6815d08d2 0x1c7c0d8839b064a 0x1c5428b81db07aa 0xf6c38c86c30e22)) (q (w 0xc9629b853b05ae 0x41c245863109dd 0xd8e23787d30906 0x16c409688c30919) (w 0xbc45bd85ed04ba 0x232c26782931126 0xe2e15f8295030a 0x10fc4c3882b0919)))))))) (q (q (q (q (q (q (q (w 0x232c267838b0aea 0xafc0c4889305ae 0xdec1b1877707aa 0x19bc446818907aa) (w 0xd8e05c82d70f1a 0x169c52184810a15 0xe2e28b893d1282 0x35405280a104b9)) (q (w 0x1a409a80370c6e 0x22341b18189030a 0xafc14a82930716 0x242d583250172) (w 0x2629b853b05ae 0xb1412ec51b01a1 0x168411682331466 0x14ec4d281350cb2))) (q (q (w 0x28744dd432587b6 0xff43248167112e 0x12c289851b0aca 0xf542bd871f08da) (w 0xbe422283250e42 0x2acc1ed87190e2a 0x148429643258a76 0xb5c2a282bf0172)) (q (w 0xd8e05c82bf0526 0x1f6417c84450661 0xcc63c687e10f5a 0x156421684810e05) (w 0xeec1b8438b8ab6 0x6b43bf87d707fb 0x41c2b481f905f2 0x127631886270b7a)))) (q (q (q (w 0x12a42e982a10da1 0x36401b839d093a 0x120c245854f01b6 0x24f41c585070a32) (w 0x1ac0c2837b0662 0x5d411f83630312 0xafc44982950526 0x14dc00483250172)) (q (w 0x8b45ea85088013 0xcba01bc0550952 0xdc57e40db887e 0x61412485e10c2a) (w 0xa54149806b127a 0xde05c878f0ef6 0x102c1e783210a11 0x1dec116887d09f2))) (q (q (w 0x36c2ba42a189ae 0x14242ed8321104a 0x19c409a83d7113a 0xac45d584d70542) (w 0x1e3c01b82990576 0x24f42da85e0806f 0x1e206dc0b900d6 0x17842b8802b03de)) (q (w 0xa5c25082530a0e 0x28408742a18172 0xa840c785e101da 0x4d433880590952) (w 0xac45d583210ad6 0x142406d82990576 0x21fc01b87db07aa 0x2e4299878f0706))))) (q (q (q (q (w 0x1b40438009100e 0x33c00d805b05ae 0xe8c1db88c8806f 0x11b452a88030396) (w 0x19c4254829d0faa 0x57c09681350d76 0x1f2c3bc82d709ce 0x1ebc22282f90172)) (q (w 0xee43b885868143 0x79c4b083990746 0x2cac40181ad0396 0x1f54254846d14aa) (w 0x28fc284857b0ce2 0x111405087db07aa 0x2e401b863d05f2 0x201c1c187af0f1e))) (q (q (w 0x14dc067801b0012 0x16c16b806d0a66 0x3a428a4009810e 0x16e2498904806f) (w 0x14dc38d85550f75 0x243ca884f0a76 0x12a46188668810f 0x245444c87b90916)) (q (w 0x189c321856500b6 0xe2c2b485130a0e 0x1ac14a823f02b2 0xafc0c48293127a) (w 0x14dc38d87bb0172 0x1efc17c884f0a76 0x1e543b580cf010e 0x15c2043c0090f0a)))) (q (q (q (w 0x6b425d82e90a0e 0x11a423784ab094a 0x33e0048aa48143 0x2e415f82610525) (w 0x33c42787950e6a 0xda004c009010e 0xf4c1f5403781ce 0x18c043c06507a2)) (q (w 0x210a067c3cd086e 0x8b432e40db8012 0x57e1e783d709f2 0x24e20e5c51b0ab1) (w 0x2f4c39442619392 0xa862838558853b 0xe2a15dc00910d1 0x2e414a82bb0a2e))) (q (q (w 0x17ba192c0db057e 0xfb4245843712e6 0x16c3aa874904c2 0xe6c3a2875708de) (w 0x1d3422287530e8e 0x122c257432f8012 0x141c02d82610eaa 0xa4c14a838b0a26)) (q (w 0x1d1c15f87450172 0xcbc3a5874d088a 0x36c3a583250eb6 0xff202dc0090ea6) (w 0x3ac1c581c10a32 0x24f44a88ad90d96 0x62415d846d11f6 0x1d1406d82bf00d6)))))) (q (q (q (q (q (w 0x16e02d80090ea2 0x1d64035c5330e91 0x26004805b01b7 0xf543aa84d702bd) (w 0x57e0f183b080b7 0x4fc1a14189834a 0xbbc18283b084c3 0x8bc55f42bb85d6)) (q (w 0x297448f834703d6 0x2f042954325828a 0xd0c16582c10306 0x60e184855f068a) (w 0xb061ed85390e2d 0xb0616084910e45 0xcbe30680111865 0xcc618d83171785))) (q (q (w 0xd0c216849b0e06 0xb2c2d385171282 0xd9c0454363827e 0x664243837b1202) (w 0xcc401781a3034a 0x4fc1a18347062e 0x241b188068117 0x13bc33643318582)) (q (w 0x6940cc848486c7 0x2eb21c5c2c7068e 0x16a21cec31b062e 0x1e5c118822b0c1a) (w 0x9b428643eb8456 0x8ac118832f0a36 0xff412e8bc287fb 0x27341a182310456)))) (q (q (q (w 0x14321fec2cb1126 0x1eba205c26d04f2 0x1f543f186bb0c9e 0xff4403449d8e7e) (w 0x2409f80090582 0x2cc12b8c3287fb 0x8c04244a994ba 0x664217848706f6)) (q (w 0x2f0c500849b0346 0xd0c4e681eb0952 0x241608a5d0596 0x14ec53280dc810b) (w 0x81404280411566 0x7ac26f81cd05e2 0x241658343139a 0x29a042c33107fa))) (q (q (w 0x201a053c3f31486 0x6c43e84085810a 0x4fc04240dd8e76 0xf9c36640858012) (w 0xda41b6847b039b 0xcbe5e1832e8663 0xdb65c088f10426 0xf9e0b8830307d5)) (q (w 0xfae1978bc31589 0x25e41b6823107ce 0xf9e3068bf686db 0xfaa1fec30314b5) (w 0xff41a28213060a 0x12a6480848687d7 0xbc0d2819913a2 0x2d6c1a18305065e))))) (q (q (q (q (w 0xfac1fe82cb1126 0xb04004880707d7 0x141c4e44085810a 0x133e31888d6895f) (w 0x216004813f0109 0x2a92269c31714b5 0x2e41494085810a 0xa52284c2db047e)) (q (w 0x7e40ba850d8172 0x6c428485cb0b72 0xbc426985e7157e 0xd1c10283430636) (w 0x66428644d3856e 0x142615b834709a6 0x14560b980110c29 0xe0c28f82670ae5))) (q (q (w 0x148643f851484cf 0x5b411d426784ce 0x4fc284452982d2 0x142600480850036) (w 0x102a1d7c149075d 0x2b3c28a809f0902 0x1204297452b9702 0x4fc1a3452d8522)) (q (w 0x240428545856e 0xcfc05c80e08a9f 0x14241d783310a2a 0xadc2a782310456) (w 0xadc1308009010a 0x133a070c009010a 0x6c43e28a9507aa 0x14545fd85e70dda)))) (q (q (q (w 0xbc452c8a5d064a 0xd1c102834303d6 0x2dea130c2b70292 0x7ac13083290172) (w 0x6c0a48343068e 0x14240048085056e 0x66414a426181c2 0x2e41a38977064b)) (q (w 0x98419fc2b7027e 0x386004808501c2 0x60c118833105e5 0xdb41fe834712f2) (w 0xadc1d7813f0172 0x60e0708009010a 0xd0c14982e51269 0xadc09f80b9067e))) (q (q (w 0x214070818304c3 0xebc54540e18012 0x60e004801b056e 0xa142b184ff0f75) (w 0x12f430f864d164e 0xbc413687bf152a 0x8a41a187b509a6 0x6c415b814914b2)) (q (w 0x1edc39a8545040a 0x60c3dc80091516 0x38400d80850f0a 0x3843c2818304c2) (w 0x3aa042c009010a 0x7ac384831706de 0x12d2070c3470686 0x5260758bc308fa))))))) (q (q (q (q (q (q (w 0x384384808b0715 0x102a045c009010a 0x38602083db08da 0x29c12b887707b5) (w 0xca40a481a30166 0x7ac042804101c2 0x22c00483470686 0x139423e83b08117)) (q (w 0x22a053cbc3096a 0x2e52045c009027e 0x3865e180eb08fa 0x22c0c1c2cb100d) (w 0x2f0c5be408b8012 0x4fc1fe80eb81d6 0x68c18283428347 0x2404281a3827e))) (q (q (w 0x60e00481830116 0x156421683eb13cd 0xc2410981a513a2 0x201c09f82c70686) (w 0x22e004808b0306 0x5220c1c44f1629 0xd0c14981eb04da 0xadc09f80b9068e)) (q (w 0x68c004808b010a 0x2404582b7010a 0x84c118833e810b 0x24045808514e2) (w 0x21618c80a68013 0x22e0b6851f1601 0x1452053c305183d 0x1d520d1c31b062e)))) (q (q (q (w 0x15da109c6950266 0x2b2a130c5170726 0x1c36b4285863e 0x1a62172c011001a) (w 0xcfe34482f38a66 0xa020d1c99b0345 0x68c15a839d0a66 0x2063e280808347)) (q (w 0xe0a140c5330fb5 0x10ac3c7436d84a2 0x51c60f438b8d0e 0xb963d382e4875f) (w 0xf5c338842b0ca1 0xf6e23084630716 0x210418e83af0df1 0xfae49b82b900c2))) (q (q (w 0xa92227c2291825 0xa9636a832f0022 0xb6415c8261098d 0xc6c22780610cca) (w 0x241f5836f054a 0x9842cb42a583ee 0x1e0418d80d30572 0x7dc00482a517f6)) (q (w 0x14a42a88266854b 0xc5c5b983430282 0x7dc152816d055e 0xa961d88c0684cf) (w 0xd0c1a0811d0649 0x23fc16e42d9856a 0x8221f5c731064b 0x183c2c482dd0a66))))) (q (q (q (q (w 0xfac57885b70413 0xd1c0cc8291047e 0x24dc0b581a3023a 0xb6418482f1056a) (w 0x68e307858904ce 0x68c263c1411265 0x1e020d1c267056a 0x2e445b840d381a6)) (q (w 0x68c1ed846507ae 0xad4263893701a6 0x236c0fb800904ce 0xad416c830902d2) (w 0x233c21341a384ce 0xb6418481a3083a 0x241338169056a 0x4c433241a383ee))) (q (q (w 0x19ac42d44cf8d12 0x19d4098865289a7 0x49c1bf44e5980a 0xc6c227437f97e2) (w 0x24dc26384e489ff 0x240d18267056a 0x99e46f81a383ee 0x12ec26880af0ea5)) (q (w 0x142630b886915fe 0x2b22a2c4650c0a 0x43c1758451011e 0x151439480f1103e) (w 0x2b2c16a805b00b2 0x1a04211874b0e8e 0x4e43a481f70012 0x153e1598378811f)))) (q (q (q (w 0x99c32e8749011e 0xc84142408f8346 0x23e0d1808f04cf 0xa72142c4c105d5) (w 0x16c28b8545102e 0x21a43a38acb05aa 0x1d2400486810846 0xa760d181f70e96)) (q (w 0x143c1e283f108ad 0x5e4135857315ca 0x23c434829d04ea 0x8fc2a5429d8346) (w 0x39462482dd07e3 0x2b2c16a83110e52 0x20c414e82f104e6 0x118430786050b12))) (q (q (w 0x1d2c04786a5088e 0x7dc00486810846 0x2b2047c1a30e92 0x15cc08c808d0a46) (w 0x1ca40788284811b 0x10fc22f86050a12 0xb5402d8059011a 0x108c3a587471596)) (q (w 0x49c35281230e92 0x1a0404781310cba 0x153c0d181f70012 0x1a9413381a30e92) (w 0x68c340808f024e 0xde2046c1f70012 0x23e3a4886904c2 0x10e416e83f10eb1)))))) (q (q (q (q (q (w 0x3942c488310a66 0x1ca43078605088e 0xc8418884650d4a 0x21a202dc2f100b6) (w 0x111c072892110a2 0x9b413c86a50e52 0x16c565831f061a 0x99c352405b8e92)) (q (w 0x234047805b024e 0x1a04211874b0e8e 0x68c3a481f70012 0x1d2415e837880b7) (w 0x236a046c05b0346 0x24f429987590ebe 0x2340b4874910d2 0x1ada02dc1a300b6))) (q (q (w 0x7a43b6408d927a 0x10ac3f1408f944e 0x11145b741198d36 0x11920d1c46508c2) (w 0x111408c4261891e 0x108c3d1411987b6 0x8d404042678d36 0x4640d142858452)) (q (w 0x68e61087ae8233 0x60e33a81830d29 0x108c3ce88991629 0x16ba0c1c2670306) (w 0x2eb4407829d8a62 0x51c57c43799786 0x26d450a43db845e 0xad40b48199034a)))) (q (q (q (w 0xe2c1ea87ee87e3 0x14521c5c46108c6 0x224c1a18b990632 0x1452215c13b0572) (w 0xc6414281490662 0xd0c5cc8347060e 0x21020a4c4e70276 0x1672142c3450456)) (q (w 0x4ec14283190602 0xc061b6895e850b 0x10ac0a482af0509 0xad4416414983ee) (w 0x119a0a4c13b0292 0x2fec1ea85e7088a 0x21410286ed05ca 0xd1c18383190102))) (q (q (w 0x21609d83431732 0x19c43ed886b0fa9 0x1994551879c850b 0x159414285330a82) (w 0x1f6c23387d4850b 0x1e74233879a85cb 0x7bc02682e50a66 0x16f41a2848f040a)) (q (w 0xcbc3078319075e 0x111443f83830716 0x109c09d81a30c7a 0xabc18081f70012) (w 0x242158427010a 0x2cda026c14903ee 0x6c429e40858952 0x34c16d88fb050a))))) (q (q (q (q (w 0x191404288570c7a 0x18243038589112e 0x2fc11f82610c1e 0xa541488b4b16aa) (w 0xc1c1028199034a 0xb64263834705e2 0x5240268169056a 0x1360fb80090276)) (q (w 0x5262b2851301a1 0x1ccc35787b105fa 0x226423086070c8a 0x145413880d084c3) (w 0x26e408e822b0526 0xa1615c88930686 0x52617882b90291 0xe643eb8a270fc1))) (q (q (w 0x10ec59083ed035a 0x1e440728a1b05be 0x5243a087a30d7a 0x1914130828505e2) (w 0x181430385891062 0x13444c84610c1e 0x124c5aa41498572 0xae40fb80090292)) (q (w 0xc0c08e83428293 0xc9c5e285150526 0x52615c88930292 0x9241f380e10661) (w 0x4740a0822b0526 0x732070c3430682 0xfcc11a836706d6 0x11b428784810a56)))) (q (q (q (w 0x9b404f840b04f2 0xc920e6c93d02da 0x1274578823f0a66 0x13dc43781410a5a) (w 0x7ac0f881e5068e 0x38417881cd0652 0x118430785890706 0x7dc0048149084e)) (q (w 0x32070c04d1132 0x2174619830308f2 0x24f4128808d0ffa 0x5241c180e1011b) (w 0x73643f83e681c3 0x14cc25d83cf1041 0x120424e84f709f6 0x215c595829708da))) (q (q (w 0x68c30186f684c3 0x215c31e8261047e 0x183c2c48345023a 0x24213838308c2) (w 0x8ac026889903ee 0x1ab4327879a8457 0x14cc42b863d0346 0xa164378261893a)) (q (w 0x162411581f103ca 0xabc0e684610c1e 0x13444c838301c2 0x5240fb8009084e) (w 0x94408d82ea8457 0x734115830512f2 0x5241c180e1055e 0x1f5c30186b481c3))))))))) (q (q (q (q (q (q (q (q (w 0x28520a4caf10362 0x5245ef8b970902 0x8fc0f781f915f6 0x14a411d81750366) (w 0x50410282950526 0x7dc1a189b9023a 0x290c4ac41cd8572 0x52416d422b8b9e)) (q (w 0x2bec437814995e2 0x4740a08293047e 0x7ac0f881e5068e 0x224c4b6822b0a2a) (w 0x1e42172c2f10572 0x3742758241016a 0x8140d981f917be 0x4742458481068e))) (q (q (w 0x9e45bd81750ab2 0xae40268899013e 0x2bec11f8148816b 0x12d408e81410526) (w 0x7ac0f88481068e 0x2d428a8b4b142a 0x225c0e682f105ca 0x183c30485bd0b12)) (q (w 0x13444c81f708c2 0x2d615c889301c2 0x814030848f06c5 0xbc41a189b90282) (w 0x181c44b86450aca 0x122c0c185130c12 0x2d545a0826712d2 0x7dc00480b5083a)))) (q (q (q (w 0xae4070804d1132 0x46c2748be4816b 0xc1428a4149823a 0x13a411d41838606) (w 0xd0c4dc811b0282 0xae444980b50306 0x180a05ac0e103ee 0x1841498653047e)) (q (w 0x6ce1a1811d0282 0x183c2c4820907d5 0x23fc299849c839b 0x8fc619845b08da) (w 0x24f40d982f1039a 0x215c30785890c0e 0x6ce0d180d30c7a 0x98423682870a5d))) (q (q (w 0x16241c181b3055e 0x226405a838b0c1e 0x7dc00480e1009a 0xaec08f83a881c3) (w 0x2fe423c83051276 0x234128880f055e 0x7dc05a838301c2 0xfc40a48af8811b)) (q (w 0x140a05ac2b502d6 0x2d41c1893d04a2 0x59c15a82d90652 0x136026808d02d2) (w 0x23634485370d2d 0x2444115848d024e 0xd0c1a381eb0652 0x2415c88930856))))) (q (q (q (q (w 0x386026812303ee 0x7e20a4cb990a41 0x172c1ea85b901ba 0x34c0d9826108be) (w 0x8d444c8205084e 0x27c0ba800909ca 0x7ac194840b08da 0x1340918343068e)) (q (w 0x49c35541b383ee 0x6cc1c141cd8d0e 0xd0c1a381eb0292 0x526070804d0246) (w 0x6ce29883e71821 0x4c434584450d35 0x4c4338420986c2 0x8ee26785330d32))) (q (q (w 0x7dc0048841089e 0x6ce0d98bac850f 0x183c2c482850705 0x226427c83cf08be) (w 0x6cc18c81f103ca 0x7dc00484271702 0xa043ce41b3850e 0x209422f83d50503)) (q (w 0x226443782610b9a 0x7c40f281cd0706 0xcec0d988410632 0x109c0a482af050e) (w 0x1340fb800901c2 0x224c0c1834281c3 0x3c417641498572 0xde422781e309ca)))) (q (q (q (w 0x48c1a18345055e 0x2fc409386b28307 0xc1c181830506fe 0x2407081490306) (w 0x386026812303ee 0xa5405f80850475 0x131c1a38199034a 0x13409180e1056a)) (q (w 0x2d2a026c1f70012 0x24441154085813e 0x21a429987590566 0x53c070cacb0ea2) (w 0x1d4a0a4c05b009a 0x60e1cc839b011e 0x60c21b8415019d 0x21a430288731062))) (q (q (w 0x11143a786c908c2 0xf540868754819f 0x1afc1e6410d879e 0x117c30288731062) (w 0x14cc3ac8183021a 0x33c098865d10d2 0x1d1c22284230292 0x1a043ad874b029e)) (q (w 0x7dc004805b009a 0x52607889e4821b 0x2b2070c0e10e91 0x53e0878115081a) (w 0xbac0f3824f008e 0x5b4078830f05da 0x1d2c0678746808f 0x38434084230eb6)))))) (q (q (q (q (q (w 0x1340fb80090e92 0x11c352812700b6 0x1a04086874901c2 0x7dc004805b009a) (w 0x24942568a02808f 0x14cc3ac82bd030a 0x134023874910d2 0x149c218404780b6)) (q (w 0x16e543860c809b 0x21b2067c14711f1 0x5a433940e18c1a 0x60e0a381ae821b) (w 0x51c1a183151711 0x125c56740cf819e 0x6be14e8bac828f 0x6ce3c683d70cdd))) (q (q (w 0x2f1a115c2451771 0x8ee0068173000e 0x2fc2130ca111601 0x83c50442858492) (w 0x6140d28484850f 0x1a54211879c85cb 0xc565a2879a8603 0xc9633f84230e61)) (q (w 0xc9e309818f152d 0x137c26e83c11845 0x1f41c880388663 0xcb4023403980f2) (w 0x170c29b8a9086c3 0x6a60d4839686c7 0x21221b6c0b917dd 0x60c03640f581ea)))) (q (q (q (w 0x2ce09b80b28307 0x2eda1bcc2b31741 0x11cc0da4095812a 0xdfe15e88da836b) (w 0x28521c5c16f0a69 0x128c05043918572 0x64e5c081928143 0xe2a1bfc16906fd)) (q (w 0x4b43f6438b845a 0xea625f879c872f 0xebe05f80bd02ad 0xec21f3c305089d) (w 0x183415243eb83d2 0xfc60728a36854b 0x102e2ae85230861 0x103618b852916e5))) (q (q (w 0x2462215c22f1675 0xd84427444f855e 0x119e1ab850a88af 0xe42239c2af1159) (w 0x2b621c8c169034a 0x1c006801102aa 0x62c250449d82e6 0x12b6438801a8953)) (q (w 0x21120d7c2b5035d 0x214c50d44bf8632 0x13062e3883105ba 0x298226ec2b50219) (w 0xadc1a344df855e 0x13ae112887089cf 0x2c82281c21d068d 0x3942238b151066))))) (q (q (q (q (w 0xa440fd82e88a13 0x149e0db83b08a43 0x2af2290cbc50a41 0xa44438824f048a) (w 0x79c01c45298316 0x4c432e41e783fe 0x1ca4099867e8a57 0x11144ce829a8a5b)) (q (w 0x14f61ea8af48a6b 0x150607b80f10bbd 0x1a022a2c9fd09dd 0xe5406a452b8a56) (w 0x22dc29740d981b2 0x56c0ab816502b2 0xe560be81fc82b3 0x2744a5454b8442))) (q (q (w 0x15561388a44813b 0x15a604c809b0a21 0x15ae09a81330ca1 0x2b4c07c812d0a81) (w 0x15d61ff83708a83 0x6f4352812b0cb9 0xcd43fd82dc837b 0x149a16ec5db0b9a)) (q (w 0x149e10082030342 0x12922c2c59f0219 0x1bbc32c458d8c2e 0xbfc46a45978e2a) (w 0x168624989c88b3b 0x16ae32c8a2b0e19 0xd641ab801314ed 0x16c62648b628027)))) (q (q (q (w 0xe822d9c2f90b0d 0x12f437043a18772 0x1d2c3a987470eb6 0x161a2dac7550d4a) (w 0x16de1cd80e505fa 0x117a2dcca7f0e95 0xd9c22a45c99066 0x146c4a945d386ca)) (q (w 0x1a3409786688bbf 0x8c457c412f8ad6 0x15ae24f86568463 0x12942f7837313bd) (w 0x21cc30b889715ea 0x12f41ea86430c92 0x2be22f1c39b11aa 0x2be22f3c2c911d6))) (q (q (w 0x12f405745ed843a 0x140e16385028bdf 0x161a309c39b1235 0x2d740d880e505ee) (w 0x12b230ac7b70d62 0xd944b8461b840a 0xcce106833286cb 0x14ae097852b0e99)) (q (w 0x1d321f7c1b107dd 0x20043aa46158c2a 0x84e1ea82128c3b 0x3062260c0e50981) (w 0x6dc3064627905e 0x59c0a34629849a 0x18ae1548a0a828f 0x2c8401e805f0001))))))) (q (q (q (q (q (q (w 0x118c3028831086e 0xbaa000c39b07ae 0x18ea01ec2ed0c52 0x1640e7405f9016) (w 0x3cc0ab462980a6 0x18b65e980bb0092 0x1412317c0071751 0x55c17445058302)) (q (w 0xaa4315880b01e6 0x2fac0c282908553 0x189c46a462b84a2 0x3d607a800c8c4f) (w 0x182a318c1c302ad 0x28231bc133053e 0x382050c6050c2e 0x1245e940e19786))) (q (q (w 0x302438340498176 0x1840ff801a8c73 0x119e1ac84668c93 0x255428b84d506e2) (w 0x92402d44d5907e 0xb241618ac08c9b 0x19460e28a268c9f 0x13bc27681e10369)) (q (w 0x196e378860e8ca7 0x186a336c4450f59 0x156a30dc3371832 0x11ba339c2b31686) (w 0x287c0fe8ad90376 0x62c31c46a58432 0x1d5a31cc4910e46 0x12443918361041a)))) (q (q (q (w 0xafc33346ab8f76 0x2d2a359c383168e 0x110c23146b58ce6 0x14a435a43d187a2) (w 0x1c142ac46b58316 0x2d2c4bd82710246 0xa441028ab508d6 0x1f240c588710a52)) (q (w 0x1eec1b0801b0eee 0x124439187570572 0x1f2435a4529883a 0x1eec1b0801b0eee) (w 0x124439187570572 0x1f62294c3830a52 0xd8400d852909d6 0x124439187570f76))) (q (q (w 0x124453d872289d7 0x23bc2378ad88a53 0x2f405f85c30316 0x14a624887230a52) (w 0xaf41598ae70b5d 0x62c24887230a52 0x1ade0dc88828d6b 0x1af624888830e45)) (q (w 0xaf415986b70b5d 0x1ade24887230a52 0x1adc35e81b70d69 0x14a415e82b30b5e) (w 0x14a61c184910e46 0x43417281c908dd 0x2d0c06846b5857a 0x1ad42d782390566))))) (q (q (q (q (w 0x1c8c3bb83af0706 0x14a4275832d0922 0x47401c423983c6 0x7040e48beb021a) (w 0x1c1c6048ad908de 0x11405f82390a52 0x2e41c18777075e 0xfaa086c4910e46)) (q (w 0x3443338151009a 0x1aac33787d91632 0x13ac3e482050416 0x1361c185290e0e) (w 0x124c36089d907d5 0xf5433687d90fc2 0x20942328461079e 0x1e3402681f90b76))) (q (q (w 0x1e7c1c18b47030a 0x1c1c3dd87c90172 0xa2c0ba81ad0a52 0x1362488723021a) (w 0x1c8c09980b90d2d 0x43627587bb0922 0x9a415381e10b45 0x136086804c82a3)) (q (w 0x16f419c8151066d 0xf543c641518bba 0x8e63dd846502eb 0x534033858f0b59) (w 0x7e44ae85c10032 0xce415385bd02a2 0x2b1c44340198bba 0x1ba033c2f109d6)))) (q (q (q (w 0x6d41ad802900a2 0xe4a014c28707be 0x454087805184f6 0x19bc09c8053029e) (w 0x19c07e80ef0052 0x640ea81610b16 0xa6413482a705e2 0x164444b8339066e)) (q (w 0x8e430786090bba 0x1eec37187c70d56 0x434294870709d6 0xec34b8383009a) (w 0x14cc05e80bf0b86 0x1c8c05c879f168e 0xacc02840198922 0xa60a78115021e))) (q (q (w 0x9dc189837f0b5d 0x10fc33681110fc2 0xa417884751206 0x1eec077813900a6) (w 0x2d1c248872309d6 0x1eb201dc3830f3e 0x1ae40338903088e 0x13408684eb0f76)) (q (w 0x2d1c05e80bf0b86 0x124439180b90f3e 0x1460d987ba809b 0x121c0f78185046d) (w 0x22541c68387153a 0x34433384070862 0x183c2ee83390532 0x13401d805108ca)))))) (q (q (q (q (q (w 0x14a4275832d0f76 0x2f405f85c3021a 0x124c05c879f168e 0x1c8c1c180190fb2) (w 0x13340c9403b8922 0x121c237828b0992 0x19bc1f1837b122a 0x8141058b1909f6)) (q (w 0x643ec84930076 0x1c8c3bb80bf0706 0x14a438384eb0922 0x11bc49285ae8033) (w 0x124c26484d713b2 0x148c4a9403b8d82 0x1c8c359879e809b 0x2272028c41d0922))) (q (q (w 0x1194337860f0bba 0x1341e784e10532 0x1f241c1803b0cce 0x1eec24887230eee) (w 0x144294870709d6 0x1b040f7891c8077 0x1cf409c8654809b 0x177444e89d50cde)) (q (w 0x1341e784650c1e 0x16bc1cb84750d72 0xde44748299081e 0x199c2b58953139e) (w 0x13ac3dd87c90926 0x1c8c00c85290e0e 0xec3f080510922 0x18e4331403b8706)))) (q (q (q (w 0x119430785dd0672 0x1c8c00c87bb0366 0x19bc10580510922 0x14627585290e0e) (w 0x11bc4628beb17c9 0x1ddc3e485a100a2 0xec00c84910e46 0x150a033c3830926)) (q (w 0x121c0c285af045a 0x1ddc2d0890108de 0xe0c24984910e46 0xde4033888d00a2) (w 0x1c8c01d83830926 0x131201dc0190922 0x15c2028c1b113ae 0xfc25e87e10816))) (q (q (w 0x14a438386ab05ae 0x14439e86410976 0x188c2e282ad0186 0x16041be835b0b4a) (w 0x168c329857d0b06 0x9a40cb82f103c2 0xce419b84ed0532 0x18242ee85bd112e)) (q (w 0x1514232848b0c1e 0x124439186e30f8e 0x1aac00c84eb0f76 0x14a4383803b0fb2) (w 0x65c0da40198fbe 0x1eec0ba8018807f 0xe0a00cc03b0fb2 0x2d1a00cc0190a7e))))) (q (q (q (q (w 0x64294879f0012 0x4cc00486968033 0x1eec27585290032 0xee085807a8033) (w 0x442028c0f91451 0x10da033c05301de 0x22fc006406f888a 0x243207ec1c315aa)) (q (w 0x1222085c41d0a26 0x11c3a6410d8316 0x5360c7894c808f 0x242ae838f0861) (w 0x127c27b82210342 0x127c55684fa82a3 0x65e139857282eb 0x1b520d9c5250ab6))) (q (q (w 0xe8a0dac06d13b6 0x2b7c4ee41d58772 0x8de249835283c3 0x245211cc3130aed) (w 0xedc5b1426986a6 0x8344bf42878966 0xab638589148517 0x8021adc1bb0795)) (q (w 0x24c3fe43799572 0x9b4287409384a2 0xad45e6437b84f2 0xe5c2908340872f) (w 0x5c418183b79792 0xa544f9855c8797 0x103e03086fa8817 0x88c03684e70081)))) (q (q (q (w 0xd84093801b0d12 0x48c0c186ad0082 0x11cc36a41838f2a 0x48c0c180a70856) (w 0x10ac61c83428857 0x10ae09181830606 0x1ab434481270f29 0xd141a38307058e)) (q (w 0x29c21586d5045e 0x1e52053c1230306 0x60e0538749025a 0x208c53a830b01f9) (w 0x3c409080b3016e 0x1e5409986890012 0x1b43a481830d5a 0x48c3cc8763014e))) (q (q (w 0x1ab42df8008814f 0x4d409584cf0e92 0x29e05386650f2a 0xb420c1c44508c1) (w 0x199a215c55304ea 0xc3c0bd4473883a 0x131624b84fa82f7 0x133e3cd853b0e3d)) (q (w 0x7e2273c273173d 0x17742de83390506 0x60c085829a83f3 0xbc4189817b1566) (w 0x42e40380a70082 0x2c5459784451565 0x1a243c0896507aa 0x7dc38b80a70012)))))))) (q (q (q (q (q (q (w 0xa0e3ce817b8f2a 0x15fc3748629029d 0x1e0403086650272 0x1e643b182830012) (w 0xbac1268a5f03ee 0xbb40d681f90c1e 0x29c38b80410922 0x2c74167414f8f26)) (q (w 0x21ec5aa83cf0507 0x5ec23084630f3a 0x1e540048ab1088e 0x7e4307814f0d5a) (w 0xbb417581ad049a 0x1c5c2488807014e 0x53e0fb832d0082 0x2d541e784e70505))) (q (q (w 0x1184231879d10f6 0x42c3568447162a 0x1e540048ab10f02 0x19140fb832d100e) (w 0xcdc2ed88250bae 0xa0a085c0a705e2 0xfa45aa83cf0d3e 0x209421c846108c6)) (q (w 0x21ec2ea85db1062 0xa7c31b83390f3a 0x111c00486890f02 0x3c43568ab10f2a) (w 0x7dc085814f01be 0x124440380a70082 0x11ca085c32d0e2e 0x181419c84610532)))) (q (q (q (w 0x53e30088310bba 0x10ec3cd83990ca1 0x29a436a417b9642 0x7e623686211076) (w 0x118c234858d0c09 0x2c641e782ad0976 0xfa434f8b29123a 0x29c3b1839b086e)) (q (w 0x1e6a141c4930f02 0x5ec14180df03f2 0x53e3c080a7029e 0x111c3d182390d59) (w 0xbaa0fcc43f088a 0x37c2ae8559095e 0xcdc0bd829905e2 0x122c2ee88310672))) (q (q (w 0x2c54120860f0c0a 0x1e040fc814f0f3a 0x201c05387631562 0x1244020810b0036) (w 0x10744b1410b8e2e 0x145c0da887902ea 0x1e520a7c0a7094e 0x6dc59a410b8216)) (q (w 0x7e616181ca82f7 0x5ec36a818106f1 0x24a40c142398f32 0xb242634241888a) (w 0x19941f386d50507 0x8e400d878100c2 0x38a14fc041100e 0x7e414f40e387ce))))) (q (q (q (q (w 0x1d2438b8491100e 0xc1436a41f98216 0x26c52144398606 0x8e401e869f186a) (w 0x2aa239c4390f32 0x18fc1ff82eb0206 0x93461a827d0686 0x2ae161869f0a36)) (q (w 0x2ac36a80e30035 0x1e04251843908e6 0x124440381f90936 0x42c3a480410e2e) (w 0x6fc1d983708157 0x1d8c4dd86d50932 0x1d2453482390f32 0x12c28c80410216))) (q (q (w 0x1244055879b08da 0x10c2025c8070e2e 0x272450740e38012 0x1e6c236804b0936) (w 0x1d8c08587490156 0x12e38b8491100e 0x1d8c23689c9129d 0x201c24d87170922)) (q (w 0x1d2459883228157 0x126c1028a0f10f2 0x83414f87488207 0x81407188950f3a) (w 0x6c055810302d2 0x201c38b84910096 0x15dc32d814e8217 0xa64106879d028e)))) (q (q (q (w 0x1e5458f85590e92 0x42c51c8519080a 0x1c5c24880a70206 0x59c02582050082) (w 0x2ac00d88070936 0x2ac61785e88157 0x814403816902ce 0x218c0b240ab8096)) (q (w 0x146c12684e71616 0x42e1c486d48207 0x8543328a1f0206 0x1d2402582050ec6) (w 0x1c5c24880ab08e6 0x2a3a081c041100e 0x1b5434f85df07fe 0x2c6448e83c11766))) (q (q (w 0x29a20a3c7990ec6 0x51c3ce81031476 0x201c38b84910156 0x42c02582050082) (w 0x51c3ce82150cca 0x124440384730e92 0x12c10280410e2e 0xf9c33241038156)) (q (w 0x104106820f0e92 0x42e081801b0096 0x15644e5829f059d 0x1364174850712a6) (w 0x300458c847507d6 0x1b54085879d10f6 0x124440387990ec6 0x12c10280410e2e)))))) (q (q (q (q (w 0x16a2085c1030156 0x9340b6887b09ce 0x10e41618340828f 0xed40a3820d0e92) (w 0x40c00d810b14d2 0x124402582050156 0x10638b8041100e 0x782025c9cb0b4d)) (q (w 0x2ae0f181ef15fe 0x762081c4470875 0x284c333410b82da 0x26c1f9414781a2) (w 0x6840af414f8802 0x40a0ecc3450686 0x49c33e410381ca 0x11b452a41e18d42))) (q (q (w 0x83e29b879c83f3 0xf2a10acbb516e9 0xc144694239855e 0x9f65e48217036e) (w 0x1b7a0a1c143162d 0x724563429f8626 0xee082803a8587 0xd8a082c21b0c19)) (q (w 0x62189c251049e 0x2fc18943238a6e 0x13bc10688688627 0x11945aa83010916) (w 0x9442378a9886c7 0x206433343b3851a 0x72426484b7073e 0x224c189800f0766)))) (q (q (q (w 0x94412281470512 0xc043dc41478512 0x1ab417f86268603 0x21ec3cd87490f46) (w 0xece1468ad8873f 0x94423783130006 0x2d418482d8876b 0xe7e053839e816b)) (q (w 0x225c41281dd06c5 0x1e5460c85d90bb6 0xbc400d8323014e 0x7761d488690586) (w 0x7744d880b500b5 0x94429f83b511de 0x51c1468289048a 0x2d618980f90172))) (q (q (w 0x51e3ee820d0eb5 0x77624783d90f71 0xa2600180550071 0x2f92189c47b0909) (w 0x2d4122860d057a 0x6c1b087bc86c7 0x13a408d83428753 0x9441d443b5860a)) (q (w 0xed61da82b904fa 0x9141b082d90f69 0x17455d42d9876a 0x94416c801b076e) (w 0x1761a08245049e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,145656971797817566969107077688709546737681),(3,1026919682631073927),(4,1425561),(6,1026919682631073931),(8,1026919682631073939),(9,133603750527158),(10,657604719695413264),(12,1982578),(13,1425454),(16,1094477526137757831),(20,5050785512078297151168913534501004),(23,6789163015433541066887),(26,7822338328240803946633),(27,122407096840672632358789126),(28,53198934889711963091337350),(29,8154397715624180719752),(30,73450656103665879947215002),(31,36271648728984866989113378),(32,1491030),(35,105565397712943),(36,1094478076094898315),(37,626472924476817982466171535513),(38,136905372598445),(40,129205167079563),(45,6789212565475876470904),(46,74960522106099007351087283),(47,601709588411321238805166506118),(51,8117288054694178070667),(53,12885893184),(54,12886425686),(55,12765709902292852555850),(64,1080962878159519856),(66,8929075414271926919334),(67,16617317566374386972368890592535789578),(69,9335147007963584495797),(70,16241590296),(71,133606435012781),(73,8965959894120512315530),(74,103366643605651),(78,116010826260627),(79,103916131229862),(80,106697038655912803757285450),(83,704545),(85,626472922447491476327232839853),(87,109411771653779054783848495),(88,10738679831),(89,10537345171),(90,1121499123834839191),(93,1094478076094898330),(103,4624867290104531573915252033724550),(104,136905574195384),(105,2031694),(108,455612715245090992391564951686),(109,16644571200),(110,8855491099955487432747),(112,76473745663674068514472104),(113,119311240331438),(117,129204697268392),(122,8412557569709195894923),(125,102265051635847),(126,8412557569709665632395),(129,12765583798203610259485),(130,72846193157825370428661928),(131,1072111388281020389706378379311),(133,9335174029561348718773),(134,124258102993071),(137,76472675473257231524511897),(140,871585959133813122041635364896),(151,83572547919905),(161,65289410557456870878118033),(163,9298239982621621100591),(164,102816619602077),(165,100617059377297),(166,124257096319111),(167,14832787611),(168,9187564045974153863337),(169,23757471843),(170,873790146729820294),(171,873792345753075846),(172,614091710621479301175191879814),(173,124804368777350),(174,155186539079191546771280519075977541050402),(175,1026919682966642856),(176,14905419600110310195234),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(186,1121530463808782505),(187,9664380975),(188,139104060121269),(189,106115422871725),(193,12987070831177367224352),(195,626470506366924330677927387281),(196,1049464069583937707),(200,1017922379652120710),(201,623997044324478254521815269548),(203,1139544860908789941),(209,2031706),(212,128103306305670),(215,74962329909535129445236908),(217,1139547609688113333),(218,76473745560071485338746966),(222,864776900026572833),(229,1121529913448792245),(230,702645111263707169),(231,1053937981860438154),(232,1053944578930204810),(234,14832722058),(236,8412584595705812050080),(237,1139547611231772854),(238,16107307089),(240,6715317487941540298785),(243,435807790716392139002920181894),(246,279807093454708262015361998880),(252,133606434750602),(260,9297843639464321851425),(263,16107069552),(265,72542633411202530060918817),(266,564558995484836350279630028968),(277,8633945524040772264110),(280,1121528811319795872),(283,16712081603),(284,869297544702107823),(285,1026919682631073959),(288,37783211994024354503131168),(289,36272091640008663909163026),(293,846779546430816403),(299,837769598330101906),(300,66498926925102680015872140),(301,131953610063959),(302,1121529914052772021),(303,1589803657770450970),(304,9335151511563211866289),(305,52174511276858908223245567086349860904),(307,1134990677303369817),(308,15571108040),(311,100065759387672),(318,869297544702058669),(320,16644964464),(321,136902151053457),(322,73448995856158602634133528),(323,129758144512209),(324,53199119393185895722131595),(325,34155991687204313848209440),(327,1135043453593067613),(333,14020088509750865256508),(334,1089970077414260857),(335,139100771729565),(336,9187573050975391776947),(338,76472970675220451356410024),(340,73449401725068867697614982),(341,4464548965583463874585),(342,127558517137602),(349,68915893003518413156712602),(352,1982646),(353,129205234262155),(361,74960522106096258303393944),(366,1059731987518848873676346228762),(370,124257096310953),(377,136349643104280),(381,133606434717830),(384,131951596798041),(393,15369781414),(394,128653061865561),(401,1982551),(402,837753100084912186),(403,873799495061749898),(407,1094500065857601704),(408,9298240007368015610001),(409,11806425149670160793647),(414,819738701575430231),(415,16644243480),(425,1900739),(429,129204361732241),(430,14942313105852063088706),(432,106115153797167),(433,9187505472239016763564),(434,14832705692),(438,100615448510488),(439,16980418716),(444,1026926829993582758),(445,133604757184693),(447,1139547607406141609),(449,2031858),(452,102816082665617),(453,9187564032778806075537),(455,136903225057464),(456,76171514204247570341306537),(457,1121530462466408600),(458,824255500577489065),(459,869298094457872553),(462,9335169500120178032760),(463,5111783784990542561182658996125743),(464,15705284811),(465,13691871370),(466,15705137290),(468,1117025761448353966),(469,1504253408134668358),(470,100616052621465),(471,873798944500670602),(472,1026919682631098536),(473,1017914133113397382),(474,869297544702091437),(477,129207784546474),(483,9335151513212546416811),(488,12986944727088460570656),(493,1121502421430018193),(494,1022417731935420554),(499,106115422855313),(501,1067478468093370536),(503,264948790484262719457119920175),(504,29319808829438023770046493),(505,14228807826),(507,12214599767),(508,76171514199740671709274281),(510,869297544567718041),(513,133605831123122),(517,9187523493234663153830),(518,76473413397076021429518480),(519,95663283626001),(531,16644243545),(532,1121524412534620214),(533,9039881982802352586920),(549,20771479611373918284407259527203119136),(550,1121498024323154006),(551,1139516820879220896),(553,139101979648157),(555,136352395354159),(557,1032515441575152628765896966170),(563,16376553667),(565,8412584596255769239727),(567,16242262243),(568,136355885326525),(570,136905372442797),(582,16241623068),(586,1139547609419391129),(590,1026944971935416488),(592,1117024664151195814),(596,9150666048727602815144),(598,12282363950),(602,8707921672960839467182),(607,869290946961080477),(608,1022612225890252600466699935773),(609,68915929865478613935382674),(610,132505111232681),(615,15704965226),(617,810742502202146832),(618,76473745663681218024734920),(622,1089977225179488425),(623,869295345544462493),(624,8892357580805304238225),(625,1135037413930401964),(626,702645114417979425),(627,136904768463029),(629,16241279040),(632,15906709713),(633,1085495618536349871),(639,139101174341777),(641,869290946692645017),(642,136902486646953),(644,279806791223248854758038175773),(646,101167352037529),(650,8412544060560386654376),(659,8412557572458780418214),(661,105563317993505),(662,7084387477404552478753),(663,9298276039463032750258),(666,37783211944481459865616416),(670,100949475383920686996774982),(672,7084391982655930638369),(674,34155991763778153507848224),(675,1139544311153205436),(676,626470506071704371203474423965),(677,1085468127255675049),(678,1445717610041507888),(679,7084382990852992720960),(680,139104932995265),(682,139102986346675),(688,14020088509751939129436),(692,133605830647955),(693,1121528812863414441),(694,80273610948675),(698,8412692694742863511746),(699,1139547611231649980),(700,14351864145614343323654),(701,37783101309053563100954672),(705,15089887040847405711394),(706,1089995367121346729),(707,27808651491857247890653210),(708,3547451),(714,1121529912375025817),(715,100067236249654),(716,3514653),(717,3547421),(718,114852565058373786924490781),(719,124257230577833),(723,1139547611231617208),(724,8633923006042299809964),(725,30908242657111673064529238687224348704),(727,1089970077414260850),(728,1139543212648317132),(729,309512818472836928721450778650),(730,76171182126824894981734459),(731,309517351981630540618521722909),(732,864774697849143329),(739,3383611),(740,1562802403186245712),(743,1121529912375042229),(744,1139544312159592629),(745,16913244361),(750,3547457),(751,1121529914053034165),(752,1116972981198831736),(753,309519165923789313520307920956),(754,15052993570294320398402),(755,1121515067424448672),(756,136904365695145),(757,14228807859),(758,1121502421832769696),(759,896306371543924372040243961903),(761,9298239962829606625341),(762,3449175),(763,2842945),(764,3416411),(767,3514715),(769,11585118278274758623261),(773,279803768724178326555694850080),(774,1026919683100868776),(777,109412398870107956041179215),(778,579413972580716017998425972783),(779,3383659),(780,3416427),(781,11806740428032691372064),(782,8855301932278463569979),(784,1121529913650045097),(786,11806208973589243494429),(789,75264598411050421000175785),(790,73449401725068868234485894),(791,8412589094907057373352),(792,7158178969948368552070),(793,100066027823132),(794,16711983320),(797,8633918497494601515146),(798,16913465468),(802,3416445),(803,96218610188433),(804,96768432398353),(805,1085497268139008167),(806,73449032767664997121982584),(807,75264044855604722401665196),(811,1121523865061089449),(819,136905372663992),(825,1121515066753458342),(828,684627416971264024),(846,133605831188693),(847,1121529911972421813),(850,1089967328702283921),(864,136905372827856),(866,819735405792378934),(869,864771402066083904),(871,5132066196407620016681475903127746),(874,98967590600790),(877,80273610948704),(878,64080595611984007657504902),(879,103366643826845),(882,1121529914053034197),(891,16644276252),(894,6494033124652764766344),(895,1139544862318100653),(896,8633913996085943459883),(897,134156727894228),(947,1139543211641249949),(950,133606502392010),(986,98967590600800),(1011,12322934001327489499206),(1012,12323542065895017365574),(1013,1026942225639678146),(1017,12214526030),(1018,133606435258566),(1019,2892091),(1020,2312442300053332916468614301057042),(1023,11806425149669892284448),(1025,8670987639222433071242),(1026,16644489303),(1027,2031798),(1029,8965991420966902775942),(1032,109962371203209),(1033,132502896615594),(1035,139104596893867),(1037,127558516924591),(1038,1139547611231568050),(1039,76472675437228434505547921),(1042,3514721),(1043,2892097),(1044,9335174031210683146397),(1048,3383643),(1050,13289005225),(1051,76169447916704787734986908),(1052,100617126535338),(1054,1414228693312036890),(1055,16980418780),(1056,136351522848936),(1057,12886392896),(1059,1139516820342284448),(1061,100617260753046),(1062,9187573042176412975271),(1063,2031712),(1066,14315123807345938333762),(1067,16644522042),(1068,16980418748),(1070,869297544769192109),(1071,133606032556210),(1072,16309330098),(1073,103366643826827),(1074,500184299868763656465291255862),(1075,136355683762240),(1076,16241918016),(1078,1139547611231699122),(1079,133606502391978),(1080,12282364079),(1081,3383631),(1082,1589814654229102662),(1084,1139547611231748312),(1087,2031845),(1088,127556637876399),(1089,12282355882),(1090,1134992872366907451),(1092,1597606),(1093,783706608773414958),(1095,106115154436265),(1096,869297544702107818),(1098,132505715417264),(1099,3481969),(1100,16912711773),(1101,74960522106096258035064984),(1103,6494024117452704669832),(1104,76171219020309195453202601),(1106,3121515),(1107,102816753819802),(1108,102816149790893),(1109,1094477526070509718),(1111,1053944579131490442),(1112,96768768417927),(1113,9150639005139001606187),(1114,129207784136843),(1116,3481963),(1118,12685009069),(1119,11745444009),(1120,96218408771723),(1123,55617266144289887205113992),(1126,1139544860908855483),(1130,14020088508102268911676),(1132,7084252354570109820987),(1134,8855301946026721869968),(1136,7084401006900703273116),(1138,1116998273120706712),(1139,6493974576207536152712),(1142,136903694622889),(1143,129204361674891),(1144,106115020226720),(1146,1094477526070542490),(1147,869297544030929050),(1149,1094503914349600902),(1150,15168118953),(1152,14564253830),(1153,29319845722916825407553568),(1155,1099011914909311159),(1157,101167352135827),(1158,136905573990569),(1159,1094498968359362743),(1166,136905372598448),(1169,133606435258568),(1170,136904365760681),(1171,84672664223889),(1172,1589839395724034140),(1173,29319698112943136233275424),(1175,1562802403186180128),(1176,132506319249577),(1179,139101174431901),(1181,8966176069101918019757),(1182,133603012305043),(1184,1139547611231748280),(1187,824256049930616982),(1188,869295345343209638),(1191,136904366031017),(1192,1121529913046130869),(1193,136905574195416),(1194,1139547611231781084),(1196,1121529911972389045),(1199,106115422896285),(1203,101167352135815),(1205,9187577551823354388658),(1213,1121502422705299616),(1216,1139543212648267957),(1217,1062978719844114637),(1218,1139544862049927341),(1219,9335079443521531822237),(1221,76171514199766513990631595),(1223,11806353092076122865689),(1227,76171477315286115313942738),(1231,37783211944482009621430304),(1232,11812593833),(1233,1589806406616678432),(1234,616566981956874076480680189984),(1239,1135039063264878779),(1242,1094477526137757862),(1243,1085495067505270953),(1244,1121502422705299632),(1245,1044959370579132584),(1246,8929061901822569136274),(1247,4612122915974116933661),(1248,1099011913835569335),(1252,127558517203138),(1253,9187505488733100589209),(1254,1121502421899804825),(1257,851282596369686674),(1258,11806479192865622130720),(1259,11806479192865622065184),(1264,842273746773524627),(1269,136903694672041),(1271,11621863147636018077725),(1273,14564253847),(1279,34156139369260888915304480),(1281,136905573720233),(1291,37783211944479808718872593),(1292,869296444452053046),(1293,12765561280206010277917),(1295,11812593799),(1296,819741454247182390),(1297,76473561164692741804105885),(1302,11806208973589042167833),(1303,122105197422654854925770786),(1304,851283146058317978),(1305,819754099772031030),(1308,133605831155925),(1310,132502896590993),(1312,133606435135701),(1313,14564352146),(1315,132502896558225),(1316,127558516859049),(1318,14564352151),(1319,1589821252104241226),(1320,29319845736440270149992480),(1321,1094478076094881962),(1322,129207784259722),(1326,106115020071065),(1329,7121294492848293650486),(1331,8966176091094164013250),(1333,106115221553297),(1335,96768768688297),(1336,106114214731921),(1337,130303940485293),(1338,58639839069350577686372486),(1340,1053944579131490459),(1341,101167352111254),(1342,873794544776331398),(1345,119310502117542),(1347,15369437304),(1349,79171280298031),(1350,869283245211639855),(1352,100615448510550),(1353,100065759912075),(1355,873799495061913738),(1356,136905372745894),(1358,1121528814205796553),(1359,1139547611231699156),(1362,1491040),(1363,12987070831177165439005),(1364,450644330439247676003790012448),(1367,1085496717980590253),(1368,1491034),(1369,16912924796),(1372,1026926829993599151),(1374,564559297937638673671957897362),(1376,8412526042313250930856),(1377,102815075868819),(1381,864790096045736000),(1382,1135037413930442924),(1383,9298244509318241452204),(1384,132502896615590),(1387,102816283992218),(1388,15167963270),(1389,133606434980006),(1390,133606435258534),(1391,102816753819818),(1392,8375664084311025746090),(1393,14832787602),(1395,837765749569536138),(1396,12416573609),(1397,1134992874514653275),(1398,85221144526906),(1399,34155991763780352531103776),(1402,12322906976431257542726),(1403,819734302320672815),(1404,1121502421899878560),(1407,1139547611231781052),(1408,9335151511563211866284),(1409,626471413208682846405227020459),(1410,96768768680071),(1411,11745443975),(1414,36574175493945280184918033),(1415,96768768532615),(1417,130303873360038),(1420,136905372827824),(1424,12765628834750780792858),(1426,1139544860908757149),(1427,13355929156955920621615),(1428,1085466478122491990),(1429,76171477315281164491440278),(1430,9187577560622870315189),(1433,1121502422369714342),(1436,9298212923638247186507),(1438,869295345141883040),(1439,132506721837229),(1440,83569393999950),(1442,1053925882802675799),(1444,1139516820946280621),(1446,129204428857483),(1448,15637799081),(1451,8375632554165831827623),(1452,16711983256),(1454,7181434955),(1456,7121262966551994310710),(1457,129758144512204),(1458,12987016787981637378080),(1459,84122774093878),(1461,14564303000),(1467,14027415690),(1468,977396031527518352),(1469,851281496925184150),(1471,7121276478999942758446),(1475,133602945056915),(1477,1139540462661075096),(1478,7084252339176946802713),(1479,869291496851218592),(1481,134156727894237),(1485,7158165463547801387146),(1486,873798944769106058),(1489,1089995916138823819),(1490,101167352135855),(1491,1094475876803190959),(1494,1116991675178483832),(1495,1982560),(1496,13355924648408021327914),(1497,132503701938349),(1498,68915893012529460567990440),(1501,8892389116999019921579),(1503,1094477526137757865),(1505,124806650757288),(1506,8412557571359201657000),(1513,1094478076094898346),(1518,1657454962584387632),(1519,9298240006267967250602),(1521,100617126535337),(1522,8412557571909225906326),(1523,124257096245382),(1524,9298280542513306992820),(1525,1121521114201645228),(1526,1139513522210095258),(1528,810742502202212376),(1533,98967590600782),(1542,16644980918),(1545,106115489988753),(1548,11806425149670160719904),(1549,9298240006267967234218),(1550,623985859804967667872587481233),(1554,6936696433977169379421),(1555,87971266240647),(1559,1022416083272196268),(1561,133605830836370),(1566,136902151151773),(1572,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93e2d7853100b5 0x944127821d0729 0x17417183a9048a 0x9440d783b504a2) (w 0xd8a02ec3b5048a 0x17429f82b9150e 0x5f428a405d876a 0x8dc4d741af8472)) (q (w 0x8ac0e4809502ca 0x6bc28a88910606 0x61415c853f150e 0x2ccc42e829312ce) (w 0x222a0b2c2b900ba 0x218c04a86db06c2 0x6bc0b283090393 0x2a1c42e829312ce))) (q (q (w 0x17429f82b91666 0x259c0e4829282cb 0x61428a41c980ba 0x21740d781c90606) (w 0xa720d7c05d0522 0x11fc23c81c9920e 0x21743e6816b02e2 0x5ae0b2805d035e)) (q (w 0x11fc0b781c90f99 0xad4157816508f2 0xcec174416582d6 0xabc13e82150762) (w 0xd845bf41af856a 0x72615a82af0f6a 0xabc15d811b03b1 0x72418282e9056a)))) (q (q (q (w 0x5ac02e8165035e 0x5e41388ba480bb 0x62c1bc41658ae2 0x59642c816502d7) (w 0x6be560833b0a29 0xc7418b888f06de 0x6ba0b2c1650636 0x11f418d8317111e)) (q (w 0x134c5868bf0835f 0x89411182b70102 0x7265608515040a 0xabc14882490705) (w 0x12ec23e81c90316 0x6be0b281af072e 0x5940d7821714e5 0x5943e6816a82cb))) (q (q (w 0x47453d41af82da 0x113c0e4c2af023b 0x6bc0b28397175a 0x6bc447839c835f) (w 0x12fc5d6416582ca 0x6be09d84df167a 0xfb428984c10fbd 0x4641f88a170c0a)) (q (w 0x19c409f87a1084e 0x1aec17e87af088a 0x1f8c02e873f035e 0x90a08cc12302ca) (w 0x267c04483f50a02 0x22617e844507e2 0x20da08cc1410231 0xadc05c834316f6))))) (q (q (q (q (w 0x97a10ac05d084e 0x9fc10a8aa70112 0x1aec07287e305fa 0x29aa044c05d0e7e) (w 0x1a6433882b70446 0x46404481270256 0x5943d781af0d76 0x46644788408113)) (q (w 0xcb42988ba709d5 0x6c08c82af0112 0x5bc0b6816a8113 0x22600d80890233) (w 0x59618083d51681 0x1ed4157826d1749 0xd0a0b5c119111e 0x1ed4157816b023a))) (q (q (w 0xd0a08ec119111e 0xabc0e4834708d6 0x2a1c28a416b82e2 0x14520b7c53f0572) (w 0x14fc15c8a87111e 0x47408c81f70112 0x4ec194408982d6 0x46615c834100ba)) (q (w 0x25242ac850705c9 0x4760cc81a50722 0x14fc54385150232 0x47457c41198572) (w 0x14fc54385150232 0x17428a837f0572 0x46615c853f150e 0x1e14545822914d5)))) (q (q (q (w 0x464044801b0572 0x466044801b06c2 0x47604484570035 0x1c6a09dc2bd177d) (w 0x10b4167416b8306 0xe2c28c86e501a2 0xec20b8c16702da 0x2f0a0d7c19b114e)) (q (w 0x2fac0c284810396 0x72e159825c8393 0x62c56c800315cd 0x8ae11b8774842b) (w 0x1c8421489410325 0x1c920c9c22b10e2 0x81c00d819310e2 0x64e10281d30422))) (q (q (w 0x199c20388950861 0x193c1a0420781a2 0x8460ff8bb5036e 0x8a44bd864d0109) (w 0x14fc5358141045e 0x982042cb330572 0x8a44dc422b8a2e 0xd843c242298636)) (q (w 0xa52117c0890036 0xae459980b5816a 0x9401188aa8473 0x6bc5e1885e8047) (w 0x66c12888f503ca 0xd5c487402584e6 0x2f4c04a815702b6 0xa5c01280ba812b)))))) (q (q (q (q (q (w 0xa42012c2510526 0x127c27d40b5816a 0x90e23e83ea83cb 0x80a122cb270fa1) (w 0x6e4409424f8372 0x19e09c806684bb 0x16da04ac0490129 0x59c144425f8892)) (q (w 0x9c61a989c884db 0x18ba13ec3530559 0x7ac055428982e6 0x5c611b81708157) (w 0x79a07ec0f901f9 0x18543d241e782ce 0xa763158924846f 0x178a0f3c21903cd))) (q (q (w 0x5c456642ad888a 0x143a0b8cb19123a 0xc2417588cd029e 0xc441868bc2855f) (w 0x1ac215bc573056b 0x85c5c742bb81ca 0xc2442c82a485b3 0x10dc06f8c24854b)) (q (w 0x250426e42fd887a 0xc1608e82b90936 0x6a0b7c16f0239 0x8bc5a482291516) (w 0x1032114c11d0572 0xca6044844f0282 0xd84194822902dd 0x17418280890036)))) (q (q (q (w 0x47415c8a9682df 0x8a600d83610ed6 0x242c08e82470231 0xd84114818f0db6) (w 0x22408e82b90036 0x8e4042811c8453 0x2a2c1174085823a 0x6c1b080850473)) (q (w 0x27cc5d18488810b 0x85c55e864d0ce6 0xa540428871111e 0xae429f8a871666) (w 0x8a4005800f023a 0x6c1b08238801f 0x472042c00f0316 0x5044bd41198232))) (q (q (w 0xae42ac811904f2 0x25445d74119823a 0x3c0c5801b06c2 0x12040a08837023a) (w 0x61404280cf0232 0x2a1c114800b0006 0x3c08e82b90a7e 0x2a34117400f82de)) (q (w 0x3e02e800e810b 0x47415c8085068d 0x8d411c405d86c2 0x3e1b0805d001e) (w 0x3e00780890035 0x108c13384450d15 0x1cd202ec46508c6 0x155430640858a5a))))) (q (q (q (q (w 0x3ac24b8a488113 0x62427a40cf955e 0xeec265828709f2 0x4660a284be81d7) (w 0x47624b864b0909 0xa4c0a0c00905a9 0x15ba0a2c00f1096 0xef4259416f930a)) (q (w 0x6644a341898792 0x8be10080088453 0x1ec211ac24f115d 0x7c430642399672) (w 0x91e436857712aa 0x132075c0eb0b61 0x7c44aa424f879e 0x6c45d842878aee))) (q (q (w 0xc160c582348573 0x2c12194c2191699 0x694150433b843e 0x59c5f58be30522) (w 0x11143c842a182fa 0xd4e0b38c2e868f 0xd5e28d851f0fc5 0x221435182ff0e81)) (q (w 0xd8e28f8b2486c3 0x4121a3c3470f05 0x90c25c41058442 0x3c020436f8966) (w 0x84c22f406d80da 0x4a4334421388c2 0x4a60de86b10e9a 0x6f6236894f06dd)))) (q (q (q (w 0x2cb20f2c22103c9 0xdbe1b783918a36 0x26604d80991039 0x155423385750a1d) (w 0x100c36e43958a3e 0x1c5e1801102e6 0x5ce1ca800d0c1a 0x2f4a142c2850d2d)) (q (w 0xba21cac049039e 0xc34126808b078e 0xc3628783228117 0x243201ac03500fd) (w 0x14dc03643978a2e 0xea629d8712873b 0x1b21dac931100d 0xede1918383016a))) (q (q (w 0x1fe20cbc275032d 0xcdc0eb808304ca 0x177408080ff066a 0x4e433840838b36) (w 0x7620ebc6bb0203 0x76617582ed049a 0xe5c31a827301c1 0x2e72132c5770b4e)) (q (w 0x2104124884b1182 0xe0c56882010442 0x62c03685330ef6 0x11b42b44273900e) (w 0x494004869885d7 0xb7c2e385d50c4a 0xa6417b82eb1166 0xe0c076893d0dee))))))) (q (q (q (q (q (q (w 0x14cc3ac885701be 0xeee403800f00da 0x189409180090071 0x81410585d50ce2) (w 0xbdc16f815d0b8e 0xa6407780430dee 0xa4c0cd818f02aa 0xe0c27e827f052e)) (q (w 0x1dec3bc885701be 0x201c373800f0eb2 0x22cc3ea83bb0036 0x222021c06d0a66) (w 0xa3c35d83b50ece 0x2c840818469087e 0x68c427839b1762 0x1b4299887f01a6))) (q (q (w 0x17342ff85cb1172 0x10c42b823f05c2 0x37c3ea88b3023e 0x10e139806d0a66) (w 0x63c14b82490281 0xed40ac8327017e 0xeec021846d116a 0x1dec007838304e6)) (q (w 0x10e403806d0a66 0xc9c044c59f0941 0x122401188070086 0x22d417585e1031e) (w 0x1dec1c1880708da 0x10e22885468047 0x19d4346812d0d01 0x55609286b08283)))) (q (q (q (w 0x16c20acc28704c9 0x294a105c4c91306 0x12c1c942658606 0x9dc08a404b8a2e) (w 0x2b60058053015a 0xa5414b81a71789 0x1cc087427388f6 0xbe40ae407380ee)) (q (w 0xb7e106854480ef 0x30cc04d80970049 0x2372012c251121e 0x133425b409782d2) (w 0x63c04482948137 0x1ffc4138b648113 0x274c238850e85c3 0xed629d804085d7))) (q (q (w 0x3b42f043bb84fe 0x209c4ea43bd81de 0x3f40e18a30878f 0x2f0c54c43c994ea) (w 0x26dc2ae43cb8476 0x185c12243d9893e 0x8a4135815e848b 0x29421f5cb9b052e)) (q (w 0x7ec1f543ed8846 0x2dc07d812087d7 0xeec441872481f7 0xa4a1ddc8b3035a) (w 0x124c13e43f1857e 0x9ac425427d809a 0xffe05c8a7a87eb 0x2b82200c4931315))))) (q (q (q (q (w 0x7f45d282e903d6 0x153c1d841fd8316 0x6ec3a482010342 0x3c0c587511106) (w 0x3c4344403974a 0x2b2c0f7886e881b 0x92443881a502be 0x62c007875115ba)) (q (w 0x3c379840d0806 0x62c4f986728807 0x1bcc201846f021a 0x2c4de8867001e) (w 0x161410088af02be 0x100c237818b0ea2 0x2c3a086c00f0de6 0x2f141398a7505ca))) (q (q (w 0x4340db82e305ce 0x206c0c587510e8a 0x3c379840308de 0x9ce0078866821b) (w 0x1d44159815f0401 0x4345d2859f0316 0x3c379840308de 0x3c379888304e6)) (q (w 0x21c41248104821b 0x3c0354105974a 0x2b2c0e5823c80d7 0xa84172423d801e) (w 0x4340358759047a 0x62c100888303c6 0x36a035c00f0de6 0x2b2c1248ba50566)))) (q (q (q (w 0x3c3798219043e 0x1bcc438806b021a 0x62c05a406b801e 0x43625d80ae81b7) (w 0x8f627884f316c5 0x8f611e8bbb04d1 0x8f40e8830b14e9 0x19e45f880ed0242)) (q (w 0xf843428a1f0302 0xf8c408889f0dfa 0x50451e8227148e 0x746097832d0246) (w 0x13ec03f801d0351 0x48c1138a4703a2 0x2f413741a9825e 0x19e4076812103a3))) (q (q (w 0x1f400e8053047b 0x48c0a0820100fe 0x9ce0978689065a 0x43c088831f0ba5) (w 0x2a4a051c0ed0146 0x19e407781211106 0x1c400e88110146 0x7ec10c821f17e2)) (q (w 0xcb411e8140803b 0x14c0c686890246 0x48c0a0801d00f6 0x76139812f065a) (w 0x1a4408f83eb04dd 0x80c13986890d0a 0x1c60028003003a 0x1c4090836d04dd)))))) (q (q (q (q (q (w 0x1c634481230006 0x55a051c26f0d11 0xbca088c0ef01da 0x2f404f80450052) (w 0x44409080a306da 0x2fc400e820300e2 0x1a141398219043e 0x1a24091832d0282)) (q (w 0x2c0422a401d825e 0x454054827b077e 0x14c477809f00e6 0x52c01c8bf10316) (w 0x50433c80c100a6 0x79c00e81a9065a 0xa608f812f0246 0xa601481d10d11))) (q (q (w 0x48407780ed0cf1 0xcb40a081230052 0x641e0876c8053 0x19f41c2853907ca) (w 0x22bc03a83eb004e 0x1a1434882030402 0x6340018b77000a 0x48c0a0812101e2)) (q (w 0x740d4812f065a 0x2fc137401d8052 0x1a24014801d0073 0xa601c8688803b) (w 0x187a01cc53b0d11 0x6c410684ab020e 0x11a434986950736 0x121c2448adb0926)))) (q (q (q (w 0xa5c4de826b05aa 0xb401c867d052a 0x19ec34385b9004e 0x3c40428005003a) (w 0x4bc09180290242 0x16346832d0282 0x8ac34980770d35 0x8b40f181eb03f2)) (q (w 0xaf414286fd040a 0x19f414a82970532 0x14dc299853b0d32 0x1a2434186770646) (w 0x19ec002801f0246 0x3c40428003003a 0x4bc09180290242 0x9ba002c32d0282))) (q (q (w 0x163448005031e 0x6b40d881f90d25 0x7c5ef826c803f 0x111417c8587035a) (w 0xe64414827d0d36 0x25441b78085065e 0x1a4423688fb004a 0x16e4091812f0282)) (q (w 0x1a64191801d0cf6 0x1429d867d0a66 0x7e3468689065a 0x15c2013c4450b65) (w 0x17f417888b9021a 0x6c41cd8b210b0e 0xa1c1b1832e8053 0x145c1bf8029087e))))) (q (q (q (q (w 0x2140d880270d36 0x7433d81410d22 0x19f429986990646 0x1a4c1cd86890a76) (w 0x1a342dc8687003e 0x3d402f4027865a 0x9c078813b0292 0x14ec34c867d003e)) (q (w 0x1a1434883230a66 0x1400e86890282 0x2b5c197401f865a 0x9bc0a482510276) (w 0x1a2417986890d22 0x1a240a0832301be 0x2152013c01f065a 0xbca014c4410886))) (q (q (w 0x1a62016c39906de 0x181410985330926 0x2f9c01684371062 0x1a4c23687f50322) (w 0x19ec343868907de 0x54c014841506e6 0xddc01b85790c22 0x1a3c341867706ea)) (q (w 0x3a407386870d12 0x21d422f402989fa 0x19dc21a8433010e 0x1a2419685b90d1e) (w 0x2c420d402d8d0e 0xde21b85fb0bea 0x30cc090828d1525 0xbec23688030016)))) (q (q (q (w 0x1a1c1cc839b0d26 0x1a641bf867c8073 0xd8c299853b065e 0x10fc222869b103e) (w 0x1a44014802d006e 0x23401c80e90d12 0xcb42dc80df0cf6 0x104421b40298246)) (q (w 0xf32016c5f10bf2 0x117422c802d0826 0x21404680390052 0x50400f80df004e) (w 0x1a242dc8123025e 0x1a34002801d0d0e 0x2b40334005865a 0x19c20480ac803b))) (q (q (w 0x147c157401f81de 0x6bc0cd82e7054a 0x7fc100830910b2 0x9e184834102f6) (w 0xa94132851f1605 0x9c112821d042e 0x3c02083230612 0xa600782c0804f)) (q (w 0x205c0f185171135 0xb4a01bc309001e 0x3c1a183450156 0x2201cc16d0612) (w 0x46c47b4027804e 0xa401380370072 0x145c0ed8b00804f 0x15440138309001e)))))))) (q (q (q (q (q (q (q (w 0x10429d8700804f 0xde28880188053 0x6201cc3570031 0x207400c40458456) (w 0x1c545b08af680bf 0xf2a038c53b001e 0x1aa039c04d0bbe 0x1ae4218047808e)) (q (w 0x9c203ac1bb1835 0x20fc0ac82470936 0xb3a03bc5171726 0x136c454804b0012) (w 0xad415b857103de 0x9c23c83591786 0x874165805a804f 0x9bc053405b8a7e))) (q (q (w 0x29a043c00904a2 0x762046c2510c66 0x48c04680f1060e 0x21c093800916b2) (w 0x2360028680810f 0x28e046813300d5 0xcba043c009010e 0x1b2c32e833b0712)) (q (w 0x23407e81330262 0xb6457c823a8153 0x2d6405483791572 0x5ec02d40a98246) (w 0x309c405405b939a 0x4a43a280fd01e2 0x16c03481350ea2 0x48c12682550152)))) (q (q (q (w 0x4841738b0680d3 0x1aa2055c123016e 0xcac53a8745025a 0x1f12056c1290712) (w 0x1e9c3c387c1055a 0x70c51e82f10f9e 0xea440582a901fa 0x52058c251049a)) (q (w 0x2b4058866b01fa 0x1a405585410242 0x954054805b014e 0x56091824d010e) (w 0xba02dc1231585 0x149c090815f01e2 0x63405b82010406 0x3f402d8c3302b6))) (q (q (w 0xbe00a88610246 0x16540918ac31485 0x842017c02f0d3e 0x257c272822315f2) (w 0x218401780a30246 0x24051402f802a 0xc0c141832e80b7 0x257c27283e70b52)) (q (w 0xbc02d800910c2 0xa6c5594015802a 0x144c30386451562 0x774178855908be) (w 0x10741a181a50412 0x179c1648af907b6 0xbe00781230462 0xcbc18c80710689))))) (q (q (q (q (w 0x2d640538c3d005e 0x16e00d80090246 0xa4350825f0e19 0x14ec2678ab11566) (w 0x29c007805b039a 0x28c00480150036 0xbc19740298012 0x2d640918c3d097e)) (q (w 0xbc29d81e0805f 0xa405380a3001e 0x1c64575857a805f 0x19641788a6307be) (w 0x89411183430e42 0x140c2678ab3040a 0x48c00789cd0596 0x5c202dc0a70a76))) (q (q (w 0x1c541568721044e 0x1c3438c865905f2 0x14ec00a84cf1566 0x16c0358135014e) (w 0xffa02dc029005e 0xa402d8069857e 0x8641444029805e 0x16d4394402f843e)) (q (w 0x1c629b804080b7 0x940204087801e 0x11b41c140a380da 0x2ae43780188153) (w 0x62056c46d0721 0x146c00c40b18492 0x30628f8018817f 0x62076c50b0031)))) (q (q (q (w 0x11b400c40fd8a1e 0x43627e846e820f 0x62088c5070031 0x147400c411b8a2e) (w 0x4ee1288018825f 0x620a0c5190031 0x213400c415384a6 0x5c6455801882b7)) (q (w 0x620c6c9590031 0x1b9400c4191932e 0x6be49e80188353 0x620ddc69d0031) (w 0x173c00c41cd8e06 0x76651c801883a3 0x620f0ca410031 0x248c00c41fb8a5e))) (q (q (w 0x8601080188413 0x62108cbd30031 0x2bfc00c4225936a 0x8ae4e08018844f) (w 0x62118c9410031 0x24ec00c423d8d3e 0x9262bb8018848f 0x62126c5a70031)) (q (w 0x254400c42518ba2 0x956619801884a7 0x6212fc45b0031 0x2cac00c41db83b6) (w 0x9b6310801884cb 0x1232138c4fd0705 0x23ec00c427389fa 0x23e047801884f7)))))) (q (q (q (q (q (w 0x62142c32f0031 0x13f460642978ad2 0x12602480188537 0x62150c62d0031) (w 0x4c00c403d807a 0xa7614e80188027 0x62152c8f50031 0x119c00c42a9953e)) (q (w 0xade43c8018855f 0x1a92160c4d50031 0x24c00c42c989fa 0x7e60fc80188127) (w 0x6205dc0bb0031 0x72c00c42d386f6 0x7260e480188397 0x2fa2171cb930031))) (q (q (w 0x25400c42e589fa 0x64e0c98018812b 0x62179c4fd076d 0x26400c4287850e) (w 0x22e04580188133 0x62070c0e10031 0xd8c00c41bd837a 0xc1e1ca80188607)) (q (w 0x62184c3970031 0x10c00c417382e6 0x12e02580188087 0x6218cca670031) (w 0x56400c42eb85d6 0x96012801882b3 0x62191cb870031 0xbec00c4105820a)))) (q (q (q (w 0x1ce039801885f7 0x62195c5950031 0x9c00c407780ee 0x5600a8018804f) (w 0x62014c0290031 0x2b400c40a38146 0x18345e183128033 0xacc5738010815b)) (q (w 0x2c14a89e1057a 0x59c45040bd817a 0x60008714852b 0x2b62189c9ef0c05) (w 0x62c197c1c7021a 0x9521a0c0031106 0x158a12bc25716ae 0x2aa421443578c86))) (q (q (w 0x4cc00243638e2a 0xdb656587b5000b 0x1c521b7c3d51255 0xdde38f87210a7a) (w 0xb46519884705a1 0x1c3c1ed8a631825 0x60432343798266 0x1a84093871a86f7)) (q (w 0xe0e61e880686ff 0x1a8418e834516c2 0x4c4093870f0cb2 0x19f438d81230266) (w 0xd0c18b8b60868b 0xc5e27f8a1914d6 0xc5c32c812b0e35 0x1c6a1c2c3450246))))) (q (q (q (q (w 0xe14387412d825a 0xb440044385825a 0x24dc52e82cb058e 0xd1409181350e1e) (w 0xb1e1c286a10e36 0x1ec090805316cd 0x1254392403b8076 0x14c03c802f0a66)) (q (w 0x1ee38e812116ce 0x1ec084811f0285 0x104004803b0fd6 0x1c7438989870066) (w 0xe1435082c70cb2 0x28ca019c123068a 0xc4510881f0226 0x239c5b3403b8056))) (q (q (w 0x1ee0898121005e 0x1c7401786fd1465 0x4240cb88c68213 0x1ec510811f0676) (w 0xcc091803b0012 0xc5c387403b8e3a 0x48c01d86a1025a 0xec1bf867c8077)) (q (w 0x2d8413a857280f7 0x42618e89371826 0x42438781330e35 0x1ec01d867d0066) (w 0xcc16386588067 0x23c416c82888067 0xee0048a710446 0x49c095867d0cb2)))) (q (q (q (w 0x1a84091871d0e36 0x1ec096870e80f7 0xefc03e407b8d42 0x504519837103d6) (w 0x1c7407e82eb04f2 0x28ca084c9d30e26 0x48c52e84bf0a06 0x14dc084411380f6)) (q (w 0xf242e98ae3021e 0x1b14493806700a6 0x48c389871d1442 0x196405980330082) (w 0x44c387871b026a 0xce03d80a50012 0x10ac1358a430619 0xac05b80d501ae))) (q (q (w 0x10409180a50066 0x1c6c09a86590166 0x1ec00481130e1e 0x80426181fe8057) (w 0x1c4c38e802b005e 0x1c6c09a86590166 0x1ec00481130e1e 0x87c44f86c48057)) (q (w 0xac018833b117e 0x1c3c09a86590166 0x48c38d80090226 0xde4403402b80f6) (w 0x1c3c098865916c2 0xac33e871b0266 0xfa4076403380f6 0x4cc1c1870e80a7))))))) (q (q (q (q (q (q (w 0xac33e807b0e36 0xaec3d2402b8066 0x1aec07287ae8067 0x1ee29b80a680cf) (w 0x2a0a052c499056d 0x4cc0aa40b7870e 0x3545c6874c81ab 0x24401b40d5811a)) (q (w 0x3064106854c8123 0xda423d826881af 0x1ed44ff808081cb 0x126c20e84bb17f6) (w 0x156c2b7816f0916 0x432040c3930ab2 0x68447e8a6f038a 0xac4162829a8213))) (q (q (w 0x212c1738882821f 0x44e004811f00e2 0x62c41c81eb0159 0x42417782ed00e2) (w 0x2b6089810f0012 0x44e5e180e50761 0x42408780ad036e 0x2ddc04d40ad8012)) (q (w 0x11d408682c3037e 0x1a2204dc04d04fa 0xe7405681098a6e 0x241ff8070815b) (w 0x2b606180ad0212 0x30e444832f14f9 0x103a072c47901c9 0x14dc332878110e2)))) (q (q (q (w 0x14dc0bb410f80e2 0x62c29382f2824f 0x6c072804100da 0x43c0438097024e) (w 0xd0454b412b8a6e 0xeba096c18b1112 0x2b7c04f884b10c6 0x2ca40c5812d178a)) (q (w 0x14dc3b1804100da 0x6c09582210436 0x27e08780e5024e 0x13433382b30795) (w 0x43e20e83cf02ca 0x4e4078881f0369 0x111c22282730f46 0x2a42093c06d087e))) (q (q (w 0xbcc5f2828d00a2 0x146036807101ca 0x5245f6839f09cd 0x8ec08f81270b52) (w 0x2f940288185051a 0x394043844d05e6 0x1e4c0fb8071013e 0x2e2a028c06d0f2a)) (q (w 0xfc2ae82e506fa 0xa6415184bb0916 0x182c1ea81ed15de 0x26c093879d041a) (w 0x1440b6816703a6 0x1e54053806d0f02 0x9c429f86d30f26 0x2b404f8071008e))))) (q (q (q (q (w 0x8b41034051810e 0xacc5f5849c810f 0x14204dc0e5057a 0xc06140518a6e) (w 0x39405e809b1736 0x62c10182c91112 0xfd205ec09f00e2 0x4340e38a97173a)) (q (w 0x80c14480bd0952 0xdec44482c9148e 0x1c404f80e50316 0x6c0288108813f) (w 0x1d6a028c09f015a 0x118a04fc36111b2 0xd8439440ad949e 0x112c340409f813e))) (q (q (w 0xc9413386830d1e 0x2f61808423062a 0xdc2061c3b50055 0x3940c8410d81ca) (w 0x460728010824f 0x1a006c0e50019 0x394367400781ca 0x4b607287ea8257)) (q (w 0x261a098c0e51395 0x3940c3414381ca 0x55607285148293 0xf20b2c0e50509) (w 0x39407a403d81ca 0x5de07284e081eb 0x8ea0afc0e502bd 0x394070418781ca)))) (q (q (q (w 0x646072854881c3 0x3aa0b9c0e502e5 0x39402540eb81ca 0x6d607283188097) (w 0xba0dfc0e50795 0x394082402f81ca 0x1ce0728072820b 0x43a01dc0e50075)) (q (w 0x1f429540e581ca 0x8342ee83390246 0x7cc59387b90c3e 0x1d3400d81ef09ae) (w 0x1c6c007888117d6 0x43423483870a76 0x4b409887950552 0x8c42ab8299080a))) (q (q (w 0x12ec3db811b0ed6 0x1f61248227078a 0x80417b80d70035 0x3c15f874d01aa) (w 0xfdc35884bb0e6a 0x1e5402581bb0902 0x1ee40228143021a 0x1f424584930932)) (q (w 0x89c1e287350ed6 0x14ec3b040458492 0x1f61e780728097 0x1be1a7834d00dd) (w 0x24ba06bc5330ec1 0x1da4295806f088a 0x6fc039838b079e 0x199c2b5877d057e)))))) (q (q (q (q (q (w 0x124c0e581a9056e 0x12c388800f0692 0xd34056410f8eca 0x342b640ad869e) (w 0xc0c3b38011000e 0x1114223877d0d4e 0x4d40568007887e 0xd240bb87690cbe)) (q (w 0x12c388800f0e86 0x1d92008c3cf0eca 0x10843b04007800e 0x10dc418860508be) (w 0x1d941a7834d000e 0x1bd40d8872a800f 0x37c0d6854b054a 0x17e430c843d0956))) (q (q (w 0xd341a58af50be2 0x12c388834f06a2 0x2b63b7875d0eca 0x43c06bc0d70ef1) (w 0x6c60588264821f 0x29340d885eb03f5 0x132c00886c1024e 0x41c0da81e11262)) (q (w 0x43c02587110692 0x144c30b83568023 0x34437a82f9164e 0xa7415e81e50e56) (w 0x1b0402684bb037e 0x3c3a183510396 0x1dbc3be804b0e22 0x1722008c0d70022)))) (q (q (q (w 0xf3c3b4806f088a 0x10743b2877d0022 0x2b40034011821e 0x1da41e7810f03c2) (w 0x197c09a892a800f 0x1de400381770eba 0x1d0c1a4834d0696 0x10740258711001e)) (q (w 0x1e3b4810f079e 0xa1c1188beb03b1 0xe3400384930582 0x12c3888349025a) (w 0x8c2003c011021e 0x247402680e10342 0x1c06b84930396 0x1e02587110022))) (q (q (w 0x24aa008c1d90399 0x1da41ea80050846 0x3c3a1834d0696 0x1c3b9804b0e22) (w 0x2e41f8406f8d06 0x1c443b0813b00de 0x2b606b875d0096 0x1d8403781370759)) (q (w 0x10f462480df0d4e 0x1da43f385f10bf2 0x1cac1a7834d0696 0x1dcc3ae8765015a) (w 0x1e0258711000e 0x1e00385370ec1 0x54c14b8091022d 0x12c40ab8189096a))))) (q (q (q (q (w 0x29541aa83a303aa 0x92a025c0251006 0x5dc27c406f8616 0x3fc06284608123) (w 0xbdc16e8599104a 0x1aec007875900ce 0x2b65a8823080cf 0x61450181110521)) (q (w 0x2ac4062c2bd124a 0x3862dc87a481af 0x30a07fc53b0055 0x2dac01a40c3801e) (w 0x14ac071838d0246 0xd6071835f0186 0x126c2ac82bd01fd 0xd601a8407014e))) (q (q (w 0x1429d89eb0e35 0x30c01a80a700d6 0x50405b80e2806b 0x6840d2855d0ab2) (w 0x10c201ac0350332 0x1fc2ac838f0282 0x2d44100819d0336 0x30c091852b043e)) (q (w 0xd4c2f440c3806a 0xd4061816911da 0x15740d2822e806b 0xd4166816702b6) (w 0xf941fc80128187 0x1e411883c30262 0xc45a8814b00fe 0x48c004842f059a)))) (q (q (q (w 0x1982018c0350186 0x1e63b58745026a 0x2cc0bf863104ad 0x59c0b48201117e) (w 0xc4094807917c6 0xd409180090bda 0x1e605c82288063 0x1fe053802907ed)) (q (w 0x694118807904da 0xd416680090062 0x59c0ad82008063 0x9b40044035859a) (w 0x30e0be850c80f3 0x2402056c2cd0159 0x60428281ab1162 0x2416680350936))) (q (q (w 0x19643618000806b 0x1ac2678445137e 0xb5c1fb8ab30a76 0x14144808003115e) (w 0x1574003841d0082 0x66410e821f034a 0x1e40568035040a 0xb3401880d70186)) (q (w 0x102c24340018012 0xd624d82bd030a 0xa0c020853b0b2d 0x8744d04079801e) (w 0x126c118407980f2 0x11944d1806a815b 0xbc40ba83cf154a 0x10c420282490256))))))))) (q (q (q (q (q (q (q (q (w 0x107403c8031016e 0x46c157830916d6 0x2b40cd82bd0532 0x76415440798002) (w 0xabc0da8078815b 0x4184811b16d6 0x45b581b480f3 0x1c6a05bc553055e)) (q (w 0x121c1b9853b06ee 0x35c43980b7052a 0x66c0d380790082 0x5ac55940b78342) (w 0x1814061c0410a76 0xc403c841d016e 0xe3454e40b781ae 0x5042b084310e42))) (q (q (w 0x1564271871f0a26 0x181c322849b036a 0x1c4c39384450306 0x2dac20e81670e36) (w 0x35c02080b70a76 0xd403c80010062 0x2de083894e806b 0x38e03c80c51565)) (q (w 0x1c8425e80b7099d 0x144c21182410a76 0x1041378041121a 0x17425d8928816f) (w 0x2dc1ec83cf02a2 0x24340a08513088a 0x1e401a80c50082 0x35c07180310002)))) (q (q (q (w 0x6062804107ee 0x15e2018c1250c49 0xd6003806500c6 0x11a408382450c09) (w 0x10fc25d82a90426 0xa0412482270086 0xbe430e87dd0a6e 0x18e178832d0f3a)) (q (w 0x7a411380f10be5 0x941088107039e 0xa0439080490176 0xbc43ce85370a76) (w 0x7dc03180658e76 0x2ec2031c7b90602 0x82c4c040798c2e 0x11140ac8726816f))) (q (q (w 0x133c1cd802d087e 0x316020841d0a76 0x104c1bb807d15e9 0x10420e853b099e) (w 0x1c44038001018a 0x33c03a816480fb 0x40ed81070032 0x1c4403807d00eb)) (q (w 0x2a92038c04107ee 0x1040388009067a 0x1c43f9804080e3 0xe9c08640719562) (w 0x13c1d0811480fb 0x15c09b80ef117a 0x592027c0090372 0x15e150830b061e))))) (q (q (q (q (w 0x1f0c13187f70305 0x6c60c80dd017a 0x8140ca819310e2 0x9fc4ea89d70532) (w 0x2f617c82d7001e 0x17623080e500b9 0x269405e85db104a 0xa422280010a7e)) (q (w 0x98a05ec00f00d6 0x9fc2af80bd0776 0x11dc03685330b12 0x159c0ef81950aca) (w 0xcdc22286070c8a 0x1430785dd066a 0x1cea05ec00f008e 0x186c05e885701a2))) (q (q (w 0x159419a85130532 0x3c0238005088a 0x181c322860f0bba 0xf3c026873a817b) (w 0x63457a836f02ca 0xe6c21b83e9082a 0xc9442b80010e5e 0x1b405e82f90e72)) (q (w 0x3c0238005088a 0x2f6302883110e6 0x6dc00d87ff00c9 0x81416b8beb0802) (w 0xc1a032c2990672 0x1bdc47282a1143e 0xa6419c820500ca 0x12410880bb0126)))) (q (q (q (w 0x3c2af82f105fe 0xa02024c02506b2 0x2b5c24081c9159e 0xa6410280df044a) (w 0xcd419b825f0c36 0x2f409d80250092 0x157c30786070bba 0x3c0238005088a)) (q (w 0x109c00080e48093 0x14024846308c2 0x16222800f008e 0x2b5c17880df04bd) (w 0x1192024c13b048e 0x67c05a40658846 0x3aa049c2bd0cae 0x65413140b5816e))) (q (q (w 0x17742c48337066a 0x2ee0c58322816f 0x24107879d04b6 0x316003835c817b) (w 0x1792067c00710a9 0x1c2bc40d7800e 0x1e003815c81bb 0x1d2023c00f008d)) (q (w 0x304045407580a2 0x2acc2d587208117 0x10429d8843099e 0xacc04e8a428183) (w 0x212a04ec1d1031a 0x37e0fe81c3075e 0x4ec01080950525 0x72415587e2812b)))))) (q (q (q (q (q (w 0x15c56b869b1132 0x61408f80b905e2 0x8940108293012a 0x3c3ad813b0efe) (w 0x5c2010c7bf004a 0x3e407b811f07ba 0x18f45f58ad700af 0x8609d80250042)) (q (w 0xca402a833103e9 0x1560dc825d0432 0x2382029c51300a5 0x288c2b888390622) (w 0x62c589800f102e 0x81451784ac812b 0x235445285ee8173 0x9d413580fc81c7))) (q (q (w 0x3f608389ba81d7 0x80410181a102bd 0x76077801c821f 0x36190831f0019) (w 0x592077c00f099d 0x46a088c22d0466 0x109c34682670a6e 0x5bc5f841158d12)) (q (w 0x6a08bc90d0366 0x39404a83010516 0x243434289530932 0xacc14c85570916) (w 0x45c08482e317d6 0x4542ad868d04ce 0x1a04046841d084e 0x396344826f001e)))) (q (q (q (w 0x45615982430421 0x9c453814f0479 0xb8c15a8571022a 0xe6401687e6822f) (w 0x269400281bd0602 0x3c0e886810826 0x11143448427083a 0x424072868d0d16)) (q (w 0x19e2016c0710d0e 0x47c07c8171031e 0x4ec0b28ad701ee 0x424000841d03a2) (w 0x1a340168325084e 0x3c137402d80e2 0x1a24016808d01cb 0x93408d8116805b))) (q (q (w 0x2b5c02b802481ef 0x4ec04981d10daa 0xb4211806d0082 0x15e028841d084e) (w 0x2d1404a83ef0035 0x1dac20881070932 0xadc0e880570f2a 0xb8c234843f083a)) (q (w 0x14421382870236 0x1e1439a87a50127 0x420e81d10f6a 0x3e602b842700a2) (w 0xc4c3008083016d 0x1ac401988991436 0x1efc17c87a50f66 0x50403e80c48067))))) (q (q (q (q (w 0x15742ad81610932 0x1f614c82a70546 0xe645ae808f0629 0x6c09c81e68107) (w 0x37401a81dd002e 0x39c1e780cf00e6 0x10f41e683ab01d2 0x21cc4188083086e)) (q (w 0xcc03e89d50baa 0x1ecc36c84130822 0x1e9420f84250ed6 0x74c3c2827f0e6a) (w 0x420e81d10f6a 0x1443ca800f0e9a 0x3e43df8427005a 0x15c3ca83f700ae))) (q (q (w 0x47c0c78170802f 0x2b5c16b803395da 0x4ec20e81d10f6a 0x109c0288001002e) (w 0x3dc0ac401780ae 0x1e5400b83f6806b 0x154457401780ae 0x1560c588bd06b6)) (q (w 0x20c417e81f10969 0x9f43dc83330baa 0xe2a039c01b020e 0x1c10683010352) (w 0x15400d8073168a 0x24c3df808305f2 0x1e543b586d90822 0x1cd401680c70246)))) (q (q (q (w 0x14ac02c874d04fe 0x1e94000836d01aa 0x109c028841d03a2 0x15c00b800f0f0a) (w 0x15c00b879501fe 0xdb40788ad6805b 0x3c0e8813b01aa 0x1074000802d01fe)) (q (w 0x15c3ca8051084e 0xbc40504017802e 0x1ab422382ab08c2 0x1e6c3d1839b053e) (w 0x1e8400b80a9000a 0x1b409d800f0e92 0x9c405187930f02 0x13440e080aa805b))) (q (q (w 0x94417d827b030e 0xbd419b40578006 0x35c0628583145e 0x11841e883d30882) (w 0xa9c2ea860500ca 0xecc12a407d8546 0x2ec40eb84690242 0x22cc03e861700c2)) (q (w 0x1f5437387cb0036 0xc9c00186bb077a 0x20e3bd8299035e 0x44c1b783731069) (w 0x80c3ed80b1046a 0x62c0828871174a 0x1f441881028127 0xe6c049801b0106))))))) (q (q (q (q (q (q (w 0xa6437387cb0faa 0x184080812080fb 0xa3c146801b00ce 0xbec02b82550316) (w 0xc03e80a90046 0x68c14c81af064e 0x14cc3bd885701a6 0x17840a981448047)) (q (w 0x7e41d7808904f6 0x2a402b8251016a 0x2b8c18140578ef6 0x23945748bad01d6) (w 0x3c00b80bb0126 0x2e41fd80c480cf 0xce4064846107a2 0x17542c98605145a))) (q (q (w 0x19c425d814880fb 0x1f430b8061015e 0x1dec021819106fa 0x1e2021c6e70f96) (w 0x263c5f385d508d2 0xc9c00182f1001a 0x1f6c3bd81af0086 0xe04062400385c2)) (q (w 0x11841e88a2f07f6 0xce406480cb00ca 0x17542c98605145a 0x5e408e82d4801b) (w 0x2bc5d884bb08d2 0x1f6c001800d0c2e 0x19c00d88b305c2 0x1b9c3e5800f002e)))) (q (q (q (w 0xc2001c7d50736 0x1312006c1030bee 0x1d9c3388bad0222 0x10fc1e783d70606) (w 0xb841f6892b0fb6 0xc00d84170832 0xe6c00686bb00ce 0x68c29980570faa)) (q (w 0x1ac011885701a6 0x5c138802d001e 0x1f8c1e381828007 0x215c03580230006) (w 0x9c400b85330346 0x242001c02d001e 0xe409784bb0222 0x185c11587e9094a))) (q (q (w 0x19c41f4841510e6 0x11840308a510c0a 0x8414f86bb088e 0x1f54002801b0736) (w 0x68c06980a901be 0xd6409d80170a66 0xb4001802508d2 0x732001c84f04e2)) (q (w 0x36083820906ce 0x120c00d84690571 0x4cc42740239102 0xcfc4038003008e) (w 0x6a016c09d0007 0x26452140318ffe 0x25aa01cc03500be 0x55405f82530162))))) (q (q (q (q (w 0xc1400d40438136 0x199c1c78b7880af 0x17e001804d010e 0x17bc23482150035) (w 0x1401c87a280c3 0x10c09d810715ae 0x1b43c980a30f2a 0xe600180010082)) (q (w 0x65c1f4843f14a1 0x2dac0b9406781d6 0x8c412683930932 0x2fc0b6801700ce) (w 0x3441bb40678006 0x21cc1f4841501d6 0x30c222860514a2 0x1c541cd80671566))) (q (q (w 0x5c29d84cf0e36 0x19e0018019017e 0x14401680390002 0x1440168ab10006) (w 0x6c3ff806280f3 0xbc410286ff1072 0x183c2ee83350672 0x10fc1c984610532)) (q (w 0x5c08d8287102e 0xa8c01f407d8006 0xdbc170854506ea 0x1bac3ee814707aa) (w 0x144c0318534807f 0xfa420a80ed06de 0x6c01f844514a2 0x9410a827d0732)))) (q (q (q (w 0x14fc00b8107011e 0x18e0e980510006 0x18141b986170045 0x1341e780651256) (w 0x20e00180170926 0x1d04041803f00ad 0x1401087d70472 0x14fc00b807d00c6)) (q (w 0x1e40b281d30072 0x1ac00180510002 0x8dc41c801a8043 0x1cd4022832103d6) (w 0x10fc1c98117020e 0x46c1438077102e 0x159201fc0030002 0x2d8a022c43700a6))) (q (q (w 0x341b5848b17ba 0x532006c107039a 0x70416d804b047e 0x158c25d80ab035a) (w 0x11444c800d0a26 0x171c4188645112e 0x186c2ea85d70bb2 0x6c3dc82f9041a)) (q (w 0x85413e83990e6a 0x1efc083808f004a 0xf341b98022801b 0x27542ea88730c2e) (w 0x78c58c40238736 0x1cd409d811505d2 0x11d41e782990046 0xc249804d00be)))))) (q (q (q (q (q (w 0x185c03086128047 0x1cd417c861b0baa 0x4ec0198ad68097 0x8c3dc804b05ae) (w 0xfc3df800d0f6e 0x403c81650042 0x36035800300a2 0x1bfc41c80310f15)) (q (w 0xcd419c82f1040a 0x118414c860f0bba 0xa1c40b843f0726 0x1e1400180170236) (w 0x1cbc17c80448043 0x12441886450732 0x18143038107011e 0xd1c3c8805d000a))) (q (q (w 0xe400687850042 0x144000807902ca 0x202006c06b0006 0xb7a011c0030236) (w 0x1d400d80fd0916 0x2942018c003002e 0xddc1cd8033882a 0x2acc2228031099e)) (q (w 0xf5430288730046 0x1c5402f872116ca 0x1ac00682cf0e36 0x59401c80170a76) (w 0xc028800100f2 0x1eac170801a801b 0xbc410286ff1072 0x183c2ee83350672)))) (q (q (q (w 0x10fc1c984610532 0x5c08d8287102e 0x2c62011c7a50006 0x27541028733022a) (w 0x19430785dd0672 0x17c23a83cf0532 0xe40018001009a 0x4ec36f40398f4a)) (q (w 0xbfc17c86af0e66 0x183c2ee861b05e2 0x1ec401c87ab16ca 0x1e943c180170046) (w 0x594006874b1562 0x144001800100f2 0x11c03e8020801b 0x20c432280448043))) (q (q (w 0xe603d800c8047 0x11d40d4840504b1 0x432022c0590716 0x1262e981bb0772) (w 0x156c19381410039 0x175a00ec003035e 0xc9a011c5d50046 0x760d7801d003e)) (q (w 0x171c219883d006d 0x1cc2ea802307d2 0x12400e82990666 0xe64042801b05f2) (w 0x41c0478025042a 0xfc3df8059008e 0x1143dc80e1013a 0x35400080430ed6))))) (q (q (q (q (w 0x7e00181230a56 0x15417c80e30035 0x11c2958123010a 0x18ea011c7bf0f0a) (w 0x9406f80f101ea 0xa6400340378276 0x6c21f820d003a 0x21402a802305f2)) (q (w 0x1ee400f87b7006e 0x1dac01f87bf008a 0x27402181330db2 0x384091827f008e) (w 0x35429580030002 0x29c01c80ff001a 0x9843244007801a 0x13fc40b831b0cb2))) (q (q (w 0x1442a8811b03b6 0xdba006c00f0e2a 0x9f41cc87210066 0xc00b8107011e) (w 0x6e020853b0e2a 0x10541bb824f15e9 0x6c077839b14a2 0x30c222860510e6)) (q (w 0x1c54519800d1566 0x2ac429d80670e36 0x40078041002e 0x3fc003800300a2) (w 0x1e003800f0082 0xb4033400d8212 0x4345808d0d12 0x3e0038003001a)))) (q (q (q (w 0x1400dc0210d35 0x9f402f8107059e 0x234346800f02ca 0x3400080070d16) (w 0xbe433f40058006 0x8430d80250d36 0xf543408031020e 0x34000800f02ca)) (q (w 0x2d9430785dd0006 0x1434a808d0d0e 0x7600b80070d1a 0x294433e84450035) (w 0xe6c57a84150a76 0x1814439801d0d26 0x3c1ea8b6502ca 0x5c00286950d0e))) (q (q (w 0x1a2c046868d0d12 0xc0068001000e 0xe003868901ca 0x36a002c0f300dd) (w 0x2c41484007857e 0x144001818b0562 0xb1405f80d0801b 0x2cfa007c0510006)) (q (w 0x4c405240178926 0xc14384530286 0x4640b2401b80a2 0x76028800314ba) (w 0xc004800d1009 0x43c1ff401f80da 0x58a010c0030316 0x5940598a1f009e)))))))) (q (q (q (q (q (w 0x24028837b005e 0x8440240238006 0x1b40018009003e 0xfdc481805a803f) (w 0x307403f8899013e 0xfcc06682d30216 0x22bc53c800b124e 0x8041028097027a)) (q (w 0x10b42ac80110902 0xb1400c800f00e2 0x144006832b017e 0x7c03680030012) (w 0xc00b80088023 0x7c000801102ca 0x1424390401780a2 0xac38a870d0d42))) (q (q (w 0x25429d8ab1099e 0xabc083801b06ca 0x2408d8077050e 0x440b2806d0006) (w 0x5c028801f0002 0x1c5415687208033 0x14ec55884cf1566 0x1a403a806d013e)) (q (w 0x5c00f80030012 0x774060401b8032 0x64014801b0046 0x1d402880130022) (w 0x7c001800900d2 0x2403483f7002e 0x4600f806d0006 0xb4c13b8a4d01b1)))) (q (q (q (w 0xd0c10b81650656 0xb2c00e89cd01f6 0x4008813f0076 0xc0048051003e) (w 0x3408782248023 0x201c006c0510316 0x4e00180090022 0xd408d80270159)) (q (w 0xd8a00bc0510002 0x14ec55983a510ca 0x5400580bd0916 0x3c0458a430ab2) (w 0x8f419580bf058a 0x1c03a804100a2 0x2e00180090022 0x1a8439086450b39))) (q (q (w 0x1ac2678ab30c0e 0x226400a84610a76 0x2c0b280171766 0x144000807100ea) (w 0x2400980070082 0xcaa003c0030022 0xc11e80051486 0x3c401e400580a2)) (q (w 0x1c0028165061e 0x2402880130002 0xfda000c0110006 0x440018009001a) (w 0x592000c0010f2a 0x5ec09f850307fa 0x2402880110002 0x6))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h59 h79 h95 h111 h115 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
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
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3741⟩,⟨Z405,(R u59 Z1345 59),(R u115 Z2624 115),Z3925⟩,⟨Z695,Z1526,Z2922,Z4027⟩,⟨(R u115 Z950 115),(R u34 Z1812 34),Z3327,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2229,Z3816⟩,⟨Z486,Z1401,Z2699,Z3944⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z1546,Z3001,Z4046⟩,⟨(R u82 Z1007 82),(R (R Z1899 u103 103) u109 109),Z3491,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1248,Z2330,Z3868⟩,⟨(R Z562 u107 107),Z1432,Z2757,Z3982⟩,⟨(R u79 Z811 79),(R (R Z1654 u95 95) u128 128),(R u59 Z3073 59),Z4064⟩,⟨Z1059,(R u98 Z1943 98),Z3560,Z4144⟩⟩,⟨⟨(R u7 Z310 7),Z1288,(R (R Z2458 u47 47) u64 64),Z3905⟩,⟨Z624,(R (R Z1473 u31 31) u61 61),Z2802,Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),(R (R Z3198 u61 61) u64 64),(R Z4081 u107 107)⟩,⟨(R u18 Z1094 18),Z2053,Z3632,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1187,(R u98 Z2158 98),Z3761⟩,⟨(R u1 Z426 1),Z1370,(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z3929 u107 107)⟩,⟨Z704,Z1530,Z2948,Z4032⟩,⟨Z960,(R u98 Z1828 98),Z3339,(R Z4109 u103 103)⟩⟩,⟨⟨Z159,Z1222,Z2235,Z3827⟩,⟨Z504,Z1412,(R (R Z2724 u55 55) u61 61),Z3948⟩,⟨Z791,Z1551,Z3013,Z4050⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),Z3498,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2339,Z3877⟩,⟨Z588,Z1438,Z2781,Z3987⟩,⟨Z820,Z1659,(R u59 Z3080 59),(R Z4068 u107 107)⟩,⟨Z1069,(R u98 Z1950 98),Z3591,Z4148⟩⟩,⟨⟨Z353,(R u18 Z1299 18),Z2488,(R Z3909 u112 112)⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z4014⟩,⟨(R u82 Z907 82),(R u98 Z1737 98),Z3220,(R Z4085 u112 112)⟩,⟨(R u82 Z1109 82),Z2064,Z3661,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1197,(R u59 Z2173 59),Z3773⟩,⟨(R u65 Z441 65),(R (R Z1389 u95 95) u123 123),(R Z2671 u51 51),Z3933⟩,⟨Z719,Z1535,(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z964,(R u98 Z1838 98),Z3399,(R Z4113 u103 103)⟩⟩,⟨⟨Z184,Z1226,(R (R Z2271 u107 107) u112 112),Z3832⟩,⟨Z512,Z1423,Z2736,(R Z3952 u112 112)⟩,⟨Z795,Z1623,(R u63 (R u59 Z3019 59) 63),(R Z4054 u107 107)⟩,⟨Z1038,(R u34 Z1917 34),Z3517,(R Z4132 u109 109)⟩⟩,⟨⟨(R Z272 u2 2),Z1274,Z2374,Z3895⟩,⟨Z604,Z1442,Z2788,(R Z3994 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),Z3112,Z4072⟩,⟨Z1074,Z2013,Z3602,Z4158⟩⟩,⟨⟨Z391,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R u79 Z647 79),Z1500,Z2897,Z4018⟩,⟨(R u82 Z914 82),(R u98 (R Z1745 u66 66) 98),(R (R Z3225 u125 125) u128 128),Z4094⟩,⟨(R u82 Z1120 82),Z2100,Z3682,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1211,(R u59 Z2190 59),Z3803⟩,⟨(R u65 Z449 65),Z1394,(R u115 Z2681 115),Z3938⟩,⟨Z723,Z1540,Z2994,(R Z4040 u109 109)⟩,⟨(R u82 Z997 82),Z1852,Z3456,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),Z1230,(R (R Z2299 u47 47) u61 61),Z3856⟩,⟨(R u79 Z544 79),Z1427,(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R u79 Z805 79),(R (R Z1631 u31 31) u64 64),(R u63 (R u59 Z3031 59) 63),Z4060⟩,⟨Z1052,(R u98 Z1936 98),Z3540,(R Z4137 u112 112)⟩⟩,⟨⟨Z287,Z1283,Z2448,Z3901⟩,⟨Z614,Z1455,Z2795,(R Z3999 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),Z4077⟩,⟨(R u18 Z1083 18),Z2021,Z3617,Z4162⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨(R u79 Z658 79),Z1504,(R (R Z2909 u119 119) u128 128),(R Z4022 u103 103)⟩,⟨Z934,(R Z1770 u51 51),Z3317,Z4099⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3735,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2151 98),Z3756⟩,⟨(R u1 Z414 1),(R u59 Z1350 59),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3926⟩,⟨Z698,Z1527,(R u59 Z2927 59),Z4029⟩,⟨Z951,(R u34 Z1813 34),Z3328,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1216,Z2230,Z3817⟩,⟨Z491,Z1406,Z2700,Z3945⟩,⟨Z777,Z1547,Z3003,Z4047⟩,⟨(R u82 Z1008 82),(R (R Z1900 u103 103) u109 109),Z3493,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),Z1259,Z2331,Z3873⟩,⟨Z565,Z1433,Z2776,Z3983⟩,⟨Z814,(R (R Z1655 u95 95) u128 128),(R u59 Z3074 59),Z4065⟩,⟨Z1063,(R u98 Z1944 98),Z3561,Z4145⟩⟩,⟨⟨(R u7 Z316 7),(R u18 Z1290 18),(R (R Z2459 u47 47) u64 64),(R Z3906 u103 103)⟩,⟨Z626,Z1478,Z2804,Z4011⟩,⟨(R u82 Z902 82),(R u98 Z1732 98),(R (R Z3199 u61 61) u64 64),(R Z4082 u107 107)⟩,⟨(R u82 Z1103 82),Z2056,Z3639,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,(R u98 Z2160 98),Z3762⟩,⟨(R u65 Z434 65),Z1375,Z2647,(R Z3930 u109 109)⟩,⟨Z706,Z1532,(R (R Z2959 u123 123) u125 125),Z4033⟩,⟨(R u115 Z961 115),(R u98 Z1829 98),Z3378,(R Z4110 u103 103)⟩⟩,⟨⟨Z172,Z1223,Z2242,Z3829⟩,⟨(R Z507 u66 66),Z1413,(R (R Z2726 u55 55) u61 61),(R Z3949 u103 103)⟩,⟨Z792,Z1552,Z3015,Z4051⟩,⟨Z1021,(R u34 Z1910 34),Z3500,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1267,Z2341,Z3878⟩,⟨Z590,Z1439,Z2782,Z3988⟩,⟨(R Z829 u112 112),(R u34 (R u1 Z1663 1) 34),(R u59 Z3081 59),(R Z4069 u109 109)⟩,⟨Z1070,(R u7 Z1962 7),Z3594,Z4149⟩⟩,⟨⟨(R u7 Z361 7),(R u82 Z1316 82),(R Z2512 u51 51),Z3911⟩,⟨(R Z639 u15 15),(R (R Z1496 u95 95) u125 125),(R (R Z2881 u55 55) u64 64),Z4015⟩,⟨(R u82 Z909 82),(R u98 Z1739 98),Z3221,(R Z4086 u112 112)⟩,⟨(R u82 Z1113 82),Z2065,Z3663,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,(R u59 Z2178 59),Z3774⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),(R u115 Z2678 115),Z3935⟩,⟨Z720,Z1536,Z2965,Z4037⟩,⟨Z970,(R u98 Z1839 98),Z3432,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨Z185,Z1227,Z2283,Z3848⟩,⟨(R u79 Z539 79),Z1424,(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨Z796,(R (R Z1628 u31 31) u64 64),(R u63 (R u59 Z3024 59) 63),(R Z4055 u109 109)⟩,⟨Z1046,(R u34 Z1918 34),Z3521,(R Z4133 u112 112)⟩⟩,⟨⟨Z275,Z1277,Z2375,Z3896⟩,⟨Z610,Z1444,Z2789,(R Z3995 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1689 65) 98),Z3113,Z4074⟩,⟨Z1076,Z2016,Z3613,Z4159⟩⟩,⟨⟨Z395,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨Z650,Z1501,Z2904,Z4019⟩,⟨(R u82 (R Z916 u66 66) 82),Z1746,(R (R Z3226 u125 125) u128 128),Z4095⟩,⟨(R u82 Z1121 82),(R (R Z2112 u107 107) u109 109),Z3688,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1212,(R Z2192 u47 47),Z3806⟩,⟨(R u65 Z450 65),Z1395,(R u115 Z2682 115),Z3939⟩,⟨(R u111 (R u79 Z754 79) 111),Z1541,Z2995,(R Z4041 u112 112)⟩,⟨(R u82 Z998 82),Z1866,Z3458,(R Z4119 u107 107)⟩⟩,⟨⟨Z194,Z1231,(R (R Z2300 u47 47) u61 61),Z3857⟩,⟨Z546,Z1428,Z2753,Z3959⟩,⟨(R u79 Z806 79),Z1643,(R u63 (R u59 Z3037 59) 63),Z4061⟩,⟨Z1053,(R u98 Z1937 98),Z3542,(R Z4138 u112 112)⟩⟩,⟨⟨Z288,Z1285,Z2450,Z3902⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),Z2799,(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1719 34),(R (R Z3120 u123 123) u128 128),Z4078⟩,⟨(R u18 Z1087 18),Z2025,Z3618,Z4163⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1334 82),(R u98 (R u82 Z2583 82) 98),Z3922⟩,⟨(R Z669 u109 109),Z1506,(R (R Z2910 u119 119) u128 128),(R Z4023 u107 107)⟩,⟨(R Z941 u51 51),(R (R Z1794 u103 103) u107 107),Z3318,Z4100⟩,⟨Z1156,(R u34 Z2135 34),Z3737,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u98 Z2154 98),Z3758⟩,⟨(R u1 Z423 1),(R u59 Z1356 59),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3927⟩,⟨Z701,Z1528,(R u59 Z2928 59),Z4030⟩,⟨(R u115 Z952 115),(R u98 Z1826 98),Z3335,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1217,Z2232,Z3823⟩,⟨Z497,Z1407,(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨Z789,Z1549,Z3004,Z4048⟩,⟨(R u82 Z1009 82),(R (R Z1904 u103 103) u109 109),Z3495,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1262,Z2332,Z3874⟩,⟨Z581,Z1436,Z2778,Z3984⟩,⟨Z815,(R (R Z1656 u95 95) u128 128),(R u59 Z3075 59),Z4066⟩,⟨Z1064,(R u98 Z1948 98),Z3582,Z4146⟩⟩,⟨⟨(R u7 Z319 7),(R u18 Z1296 18),(R (R Z2460 u47 47) u64 64),(R Z3907 u107 107)⟩,⟨Z628,Z1479,Z2805,Z4012⟩,⟨(R u82 Z903 82),(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),(R Z4083 u109 109)⟩,⟨(R u82 Z1107 82),(R (R Z2058 u103 103) u112 112),Z3641,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1191,(R u98 Z2161 98),Z3763⟩,⟨(R u65 Z437 65),Z1381,Z2664,(R Z3931 u112 112)⟩,⟨Z713,Z1533,(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨(R u115 Z962 115),(R u98 Z1836 98),Z3385,(R Z4111 u103 103)⟩⟩,⟨⟨Z173,Z1224,Z2265,Z3830⟩,⟨(R Z509 u66 66),Z1418,Z2732,(R Z3950 u107 107)⟩,⟨Z793,Z1606,Z3016,Z4052⟩,⟨Z1023,(R u34 Z1911 34),Z3505,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1268,Z2343,Z3879⟩,⟨Z595,Z1440,Z2783,Z3991⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z3091,(R Z4070 u112 112)⟩,⟨Z1071,(R (R Z1979 u47 47) u55 55),Z3595,Z4150⟩⟩,⟨⟨(R u7 Z362 7),(R u82 Z1319 82),(R u115 Z2525 115),Z3914⟩,⟨(R u79 Z645 79),(R (R Z1497 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z4016⟩,⟨(R u82 Z910 82),(R u98 Z1740 98),Z3222,Z4090⟩,⟨(R u82 Z1114 82),Z2076,Z3665,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1202,(R u59 Z2184 59),Z3800⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),(R u115 Z2679 115),Z3936⟩,⟨Z721,Z1538,Z2989,(R Z4038 u103 103)⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),Z3445,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z186,Z1228,Z2294,Z3849⟩,⟨Z541,Z1425,(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z797,(R (R Z1629 u31 31) u64 64),(R u63 (R u59 Z3025 59) 63),(R Z4056 u112 112)⟩,⟨Z1048,(R u34 Z1922 34),Z3536,(R Z4134 u112 112)⟩⟩,⟨⟨Z276,Z1280,(R (R Z2376 u109 109) u112 112),Z3899⟩,⟨Z612,Z1446,Z2793,(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1692 65) 98),Z3117,Z4075⟩,⟨(R u18 Z1081 18),Z2019,Z3614,Z4160⟩⟩,⟨⟨Z398,(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z652,Z1502,(R (R Z2906 u119 119) u128 128),Z4020⟩,⟨Z917,Z1751,(R (R Z3227 u125 125) u128 128),Z4096⟩,⟨Z1126,(R u34 Z2125 34),Z3719,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1213,Z2223,Z3808⟩,⟨(R u65 Z452 65),Z1399,Z2690,Z3942⟩,⟨(R u111 (R u79 Z757 79) 111),Z1542,Z2997,Z4043⟩,⟨(R u82 Z999 82),Z1874,Z3488,(R Z4120 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1234,(R (R Z2302 u47 47) u61 61),Z3861⟩,⟨(R u79 Z550 79),Z1429,Z2755,Z3960⟩,⟨(R u79 Z808 79),Z1644,(R u59 (R Z3042 u51 51) 59),Z4062⟩,⟨Z1057,(R u98 Z1938 98),Z3543,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),Z1286,Z2453,Z3903⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),Z2800,Z4004⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),(R (R Z3122 u123 123) u128 128),(R Z4079 u103 103)⟩,⟨(R u18 Z1088 18),Z2028,Z3619,Z4164⟩⟩,⟨⟨(R Z403 u71 71),Z1337,(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨Z671,Z1510,Z2912,(R Z4024 u109 109)⟩,⟨Z948,Z1799,Z3321,Z4101⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3738,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1184,(R u98 Z2157 98),Z3759⟩,⟨(R u1 Z424 1),Z1369,(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z3928 u103 103)⟩,⟨Z703,Z1529,Z2947,Z4031⟩,⟨(R u115 Z953 115),(R u98 Z1827 98),Z3337,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z139 u71 71),Z1218,Z2233,Z3826⟩,⟨Z498,Z1411,(R (R Z2722 u55 55) u61 61),Z3947⟩,⟨Z790,Z1550,Z3007,Z4049⟩,⟨(R u82 Z1011 82),Z1905,Z3496,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1264,Z2333,Z3875⟩,⟨Z584,Z1437,Z2779,Z3986⟩,⟨Z817,(R (R Z1657 u95 95) u128 128),(R u59 Z3079 59),(R Z4067 u103 103)⟩,⟨Z1065,(R u98 Z1949 98),Z3589,Z4147⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R u18 Z1297 18),(R Z2461 u64 64),(R Z3908 u109 109)⟩,⟨Z637,Z1490,Z2859,Z4013⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),(R Z4084 u109 109)⟩,⟨(R u82 Z1108 82),(R (R Z2059 u103 103) u112 112),Z3649,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1192,(R u98 Z2163 98),Z3764⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),Z2665,Z3932⟩,⟨Z718,Z1534,(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨(R u115 Z963 115),(R u98 Z1837 98),Z3388,(R Z4112 u103 103)⟩⟩,⟨⟨Z175,Z1225,Z2269,Z3831⟩,⟨(R Z510 u66 66),Z1421,Z2733,(R Z3951 u109 109)⟩,⟨Z794,Z1620,Z3017,(R Z4053 u103 103)⟩,⟨Z1025,(R u34 Z1916 34),Z3506,(R Z4131 u109 109)⟩⟩,⟨⟨(R Z244 u71 71),Z1273,Z2345,Z3881⟩,⟨Z598,Z1441,Z2787,Z3992⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),Z3111,Z4071⟩,⟨Z1072,Z2011,Z3596,Z4152⟩⟩,⟨⟨Z379,(R u82 Z1322 82),Z2539,Z3915⟩,⟨(R u79 Z646 79),(R (R Z1499 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨(R u82 Z912 82),(R u98 Z1742 98),(R (R Z3224 u125 125) u128 128),Z4093⟩,⟨(R u82 Z1115 82),Z2077,Z3680,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1210,(R u59 Z2186 59),Z3801⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R u115 Z2680 115),Z3937⟩,⟨Z722,Z1539,Z2992,(R Z4039 u107 107)⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),Z3451,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1229,(R (R Z2297 u47 47) u61 61),Z3854⟩,⟨(R u79 Z543 79),Z1426,(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨(R u79 Z804 79),(R (R Z1630 u31 31) u64 64),(R u63 (R u59 Z3030 59) 63),Z4058⟩,⟨Z1051,(R u98 Z1932 98),Z3538,(R Z4136 u112 112)⟩⟩,⟨⟨Z281,Z1282,(R (R Z2377 u109 109) u112 112),Z3900⟩,⟨Z613,Z1447,Z2794,(R Z3998 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),Z4076⟩,⟨(R u18 Z1082 18),Z2020,Z3615,Z4161⟩⟩,⟨⟨Z399,(R u82 Z1331 82),(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨(R u79 Z656 79),Z1503,(R (R Z2907 u119 119) u128 128),Z4021⟩,⟨Z922,Z1764,(R Z3229 u128 128),Z4098⟩,⟨Z1129,(R u34 Z2131 34),Z3733,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1214,Z2227,Z3809⟩,⟨Z471,Z1400,Z2691,Z3943⟩,⟨(R u111 (R u79 Z763 79) 111),Z1545,Z2998,Z4045⟩,⟨(R u82 Z1000 82),Z1888,Z3489,(R Z4121 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1235,Z2329,Z3866⟩,⟨(R u79 Z555 79),Z1430,Z2756,Z3981⟩,⟨(R u79 Z809 79),Z1646,Z3071,Z4063⟩,⟨Z1058,(R u98 Z1942 98),Z3553,(R Z4140 u112 112)⟩⟩,⟨⟨(R u7 Z307 7),Z1287,(R (R Z2456 u47 47) u64 64),Z3904⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2801,Z4008⟩,⟨(R u18 Z894 18),(R u98 Z1730 98),Z3177,(R Z4080 u103 103)⟩,⟨(R u18 Z1089 18),Z2031,Z3620,Z4165⟩⟩,⟨⟨(R Z404 u71 71),Z1341,(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨Z694,Z1516,(R u59 Z2914 59),(R Z4025 u112 112)⟩,⟨Z949,(R u34 Z1810 34),Z3325,Z4102⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3739,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
