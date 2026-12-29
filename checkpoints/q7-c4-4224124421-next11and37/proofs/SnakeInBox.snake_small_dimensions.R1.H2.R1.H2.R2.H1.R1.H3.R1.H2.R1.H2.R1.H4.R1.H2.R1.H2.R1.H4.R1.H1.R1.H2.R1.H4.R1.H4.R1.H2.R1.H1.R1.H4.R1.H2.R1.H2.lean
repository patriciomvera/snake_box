import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15436374118) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 8707854109071898132620) (lf 942183)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 5973401683) (lf 3162407)) (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 103366643761306) (lf 139103053652125) (lf 3359083)) (node (lf 106113677910161) (lf 98531217821732469624815622) (lf 130307900334251) (lf 15369175064))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 62128917192777) (lf 1711436585662906428)) (node (node (lf 10182981059645284720658) (lf 128656685744206) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929061900174174208146) (lf 66526963769369) (lf 3359035)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 15101272273) (lf 3342709)) (node (lf 417827) (lf 5436416009) (lf 139104396091627) (lf 117658213859356))) (node (node (node (lf 13624254603) (lf 12483076154) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 8855446076609772716176) (lf 138554573062336)) (node (node (lf 1761433) (lf 14630559834) (lf 1761433) (lf 1761433)) (lf 16443220149) (lf 120410684874907) (lf 3342661)) (node (lf 8117414157133615939732) (lf 1441187618913452080) (lf 958565) (lf 85771570872336)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 1657386792527724592) (lf 13087522846))) (node (node (node (lf 3154370567) (lf 131954281152576) (lf 3154370567) (lf 3154370567)) (lf 35737416622121) (lf 1744981) (lf 3522841)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 12953526441) (lf 68725987057693) (lf 3490139)) (node (lf 53328528793625) (lf 1630403) (lf 62129454243913) (lf 9664659472)) (node (lf 3288670217) (lf 6241755211) (lf 134156727894226) (lf 12483584058)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 114363102478534) (lf 8121131113)) (node (node (lf 5570453523) (lf 16107724912) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 14430134471) (lf 3326251)) (node (node (lf 120407060603019) (lf 16241328242) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026797) (lf 9298167940976811278492) (lf 3539307)) (node (lf 123705863938201) (lf 127008023060679) (lf 129758144512170) (lf 133051108442136))) (node (node (node (lf 1122313) (lf 128654538260526) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 114912858316945) (lf 16980549821)) (node (node (lf 117108525703317) (lf 138552290541646) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 123709622509721) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 1859683) (lf 3424633)) (node (lf 1466531) (lf 15638012103) (lf 139104127639725) (lf 126454307012636))) (node (node (node (lf 909820593553113227) (lf 131953878499386) (lf 909820593553113227) (lf 909820593553113227)) (lf 1433647) (lf 120410953392339) (lf 3293443)) (node (node (lf 1302663) (lf 131956025983066) (lf 1302663) (lf 1302663)) (lf 1515687) (lf 120960977551514) (lf 3359055)) (node (lf 1302559) (lf 12953559225) (lf 2007269) (lf 102264245534736)) (node (lf 11745435815) (lf 129207314784459) (lf 16175177937) (lf 123155906297886))) (node (node (node (lf 1187857) (lf 13825065027) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 14564368595) (lf 3359007)) (node (node (lf 50031738724379) (lf 16108003440) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 123709890977949) (lf 3408225)) (node (lf 35736342732825) (lf 696393) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 11342766217) (lf 5436448781) (lf 2007157) (lf 13825064995)))) (node (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (lf 129204227498123) (lf 13893189830) (lf 8121032761)) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (lf 12550840499) (lf 53332287348809) (lf 3440943)) (node (lf 120407194820747) (lf 68723570860077) (lf 1585320401323098192) (lf 3285391)) (node (lf 106113677861009) (lf 127007486173319) (lf 68727060930667) (lf 10469269532))) (node (node (node (lf 110512261177481) (lf 138550143057966) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 132506252353743) (lf 139104664395965)) (node (node (lf 10671562899) (lf 15369683030) (lf 10671562899) (lf 10671562899)) (lf 7852171285) (lf 1008925627771322520) (lf 3440961)) (node (lf 121506572230805) (lf 139100905906333) (lf 133606435250403) (lf 3375485)) (node (lf 1384611) (lf 14027399305) (lf 8855504637150434525356) (lf 10469965852))) (node (node (node (lf 112710479093899) (lf 13087801408) (lf 112710479093899) (lf 112710479093899)) (lf 96768768688294) (lf 133605361377491) (lf 3514795)) (node (node (lf 963857191877623942) (lf 15369764960) (lf 963857191877623942) (lf 963857191877623942)) (lf 35737953542169) (lf 53332555817037) (lf 3162451)) (node (lf 10738720922) (lf 12953526433) (lf 128108608643271) (lf 113259361976336)) (node (lf 11745419399) (lf 120410416439435) (lf 132506789224625) (lf 128653464518686))) (node (node (node (lf 114910844690577) (lf 14630469699) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783085) (lf 14832836821) (lf 3490079)) (node (node (lf 50029859659787) (lf 16913309820) (lf 50029859659787) (lf 50029859659787)) (lf 1414163272302936090) (lf 121510733389981) (lf 3539297)) (node (lf 53330676293661) (lf 1745091) (lf 1080992019110461640) (lf 105563317338136)) (node (lf 15637815465) (lf 15906480331) (lf 112434528969722038816768052) (lf 14630469667)))) (node (node (node (node (lf 319495) (lf 13087653934) (lf 319495) (lf 319495)) (lf 129205167022219) (lf 62128917192783) (lf 13872496542763149099064)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 66526963769429) (lf 3162419)) (node (lf 6862900449933387776138) (lf 68723839311901) (lf 12986944727638820388896) (lf 3482023)) (node (lf 8265006124671624741008) (lf 8486466154191170060422) (lf 68727060930637) (lf 105563585773596))) (node (node (node (lf 221195) (lf 113262180548666) (lf 221195) (lf 221195)) (lf 11611234445) (lf 123709085556881) (lf 2072769)) (node (node (lf 1302681) (lf 133055269191766) (lf 1302681) (lf 1302681)) (lf 12685090997) (lf 1558296054712582170) (lf 3547567)) (node (lf 121508719763613) (lf 9298010295745849426076) (lf 1876069) (lf 3506557)) (node (lf 1482921) (lf 8560262142083443769480) (lf 62129722695729) (lf 95668115193886))) (node (node (node (lf 5301739527) (lf 123158187999296) (lf 5301739527) (lf 5301739527)) (lf 11745444006) (lf 8043744303020015894674) (lf 3277077)) (node (node (lf 10330573028833030774804) (lf 133055940280416) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 66524816023577) (lf 68725718605853) (lf 3539287)) (node (lf 35736342749213) (lf 581699) (lf 127558852591782) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 8634004080183119200394) (lf 7852679219) (lf 138549069316126))) (node (node (node (lf 936845490254913676) (lf 1876035) (lf 936845490254913676) (lf 936845490254913676)) (lf 97318524493969) (lf 14832803989) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 15436021862) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 102816351084699) (lf 139103322218701) (lf 3309923)) (node (lf 53330676293649) (lf 1745101) (lf 1630362445917470794) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 1135041811574325428) (lf 1876003))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 1695823) (lf 942167)) (node (node (lf 5570207763) (lf 15704342595) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 1540279456911474758) (lf 3309863)) (node (node (lf 102814874558611) (lf 133057014022256) (lf 102814874558611) (lf 102814874558611)) (lf 102816283967642) (lf 9298167940976811344076) (lf 3391851)) (node (lf 123705863954577) (lf 118211393167559) (lf 130307900137643) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 11677769774) (lf 1368199) (lf 1368199)) (lf 8633913991695749628042) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 10182981059645553156114) (lf 131955220676686) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 123709622509781) (lf 3391803)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 15101272225) (lf 3252619)) (node (lf 811043) (lf 7047159881) (lf 132507057873101) (lf 119857237147676))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 1728595) (lf 3195139)) (node (node (lf 1302675) (lf 15369715802) (lf 1302675) (lf 1302675)) (lf 9002857885867424759956) (lf 120960977617098) (lf 3211591)) (node (lf 8117414157133615939724) (lf 1441187618913452064) (lf 1876195) (lf 86871082516496)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 1657386792259289136) (lf 113260301500446))) (node (node (node (lf 5301854215) (lf 133053792796736) (lf 5301854215) (lf 5301854215)) (lf 62125695688745) (lf 7852433491) (lf 3244315)) (node (node (lf 32437673631771) (lf 15704342629) (lf 32437673631771) (lf 32437673631771)) (lf 12953526425) (lf 123709890978005) (lf 3539291)) (node (lf 35736342749201) (lf 1663171) (lf 62129454243881) (lf 138548129792016)) (node (lf 7046897705) (lf 5167996941) (lf 134156727894194) (lf 12886237248)))) (node (node (node (node (lf 1597575) (lf 16241680498) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 114363102478534) (lf 8121131097)) (node (node (lf 1220755) (lf 16241942642) (lf 1220755) (lf 1220755)) (lf 8855301943827363070096) (lf 118761685926086) (lf 3391789)) (node (node (lf 120409073885339) (lf 16912449656) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 9298154428528259072156) (lf 3244397)) (node (lf 106113677893777) (lf 127007083520135) (lf 129758144315562) (lf 10201530392))) (node (node (node (lf 84122371432583) (lf 131953073193006) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 123709085573321) (lf 16980484317)) (node (node (lf 117110136348821) (lf 119861129461846) (lf 117110136348821) (lf 117110136348821)) (lf 3825639445) (lf 119311441666201) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 1859747) (lf 13490512009) (lf 130307900154029) (lf 128653330300956))) (node (node (node (lf 9887797112474236461066) (lf 12483231802) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 3288719403) (lf 133605092925651) (lf 3326211)) (node (node (lf 14429708423) (lf 133055537627226) (lf 14429708423) (lf 14429708423)) (lf 1466535) (lf 120410617757850) (lf 3408207)) (node (lf 2214846491) (lf 12953559217) (lf 1892455) (lf 105562780467216)) (node (lf 127005338443943) (lf 120410282221707) (lf 16175177905) (lf 10604027934))) (node (node (node (lf 97316510998665) (lf 13826023502) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446957) (lf 14832804051) (lf 3408159)) (node (node (lf 32437673615379) (lf 16242221170) (lf 32437673615379) (lf 32437673615379)) (lf 33539064422427) (lf 139103053766869) (lf 3473761)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 132506789404873) (lf 10939990040)) (node (lf 15637749927) (lf 7315628109) (lf 68727597867123) (lf 13825761358)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 1712209) (lf 8120901689)) (node (node (lf 1466515) (lf 16913031292) (lf 1466515) (lf 1466515)) (lf 12148170899) (lf 66526963769431) (lf 3457327)) (node (lf 120409073901723) (lf 68723570860061) (lf 1585320401323098144) (lf 3375473)) (node (lf 123705863905425) (lf 127008023044231) (lf 62129722712141) (lf 10940022812))) (node (node (node (lf 900803498022609030) (lf 105565599039546) (lf 900803498022609030) (lf 900803498022609030)) (lf 90673421238059478307651596) (lf 123709085573265) (lf 1139544861982818492)) (node (node (lf 1253523) (lf 126458199326806) (lf 1253523) (lf 1253523)) (lf 12416622771) (lf 1794139) (lf 3473729)) (node (lf 103914386186381) (lf 9298023808194401697964) (lf 8634112179769926238370) (lf 3391869)) (node (lf 1417379) (lf 15638143177) (lf 9298240007367613317292) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 113262583201856) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 120410953375891) (lf 3547567)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 66524816023605) (lf 68725987057755) (lf 3277139)) (node (lf 1318945) (lf 12953460897) (lf 127008828350631) (lf 117657408552976)) (node (lf 15503581351) (lf 129206509461643) (lf 16174948529) (lf 131951999451166))) (node (node (node (lf 792721505079361672) (lf 14631329882) (lf 792721505079361672) (lf 792721505079361672)) (lf 97318524526737) (lf 16443449557) (lf 3522847)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 1414162721943142426) (lf 139103053766813) (lf 3162467)) (node (lf 35736342700049) (lf 1679561) (lf 1080992018976014504) (lf 10201096216)) (node (lf 12416524425) (lf 13758980237) (lf 139104664576213) (lf 14631067738)))) (node (node (node (node (lf 581639) (lf 113261375242286) (lf 581639) (lf 581639)) (lf 6862972516324592599178) (lf 53331750412305) (lf 2072701)) (node (node (lf 14161436819) (lf 13825253454) (lf 14161436819) (lf 14161436819)) (lf 16308986035) (lf 53332287332377) (lf 3309875)) (node (lf 8043492070650799079562) (lf 106115557187765) (lf 15101305049) (lf 3506545)) (node (lf 8265006124671490523280) (lf 1646665) (lf 68727060930605) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 123709085524113) (lf 1974497)) (node (node (lf 14429708441) (lf 14362280022) (lf 14429708441) (lf 14429708441)) (lf 12416622741) (lf 1558295504352788506) (lf 3178821)) (node (lf 121508719730829) (lf 9298023808193998979228) (lf 827491) (lf 3539325)) (node (lf 1876137) (lf 1663051) (lf 62129454063665) (lf 102265185058846))) (node (node (node (lf 3154370577) (lf 15369502784) (lf 3154370577) (lf 3154370577)) (lf 1450033) (lf 8929188018558074372242) (lf 3375385)) (node (node (lf 10330573028833030774792) (lf 15033368672) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 11511308765289616048152) (lf 68725987057749) (lf 3359067)) (node (lf 53328528793629) (lf 614467) (lf 127008761233574) (lf 128652524994576)) (node (lf 1384489) (lf 8634058123378647646346) (lf 7718330419) (lf 11677319203))) (node (node (node (lf 936845490254913672) (lf 1597541) (lf 936845490254913672) (lf 936845490254913672)) (lf 132503030849705) (lf 16443416725) (lf 3260709)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 123709890863261) (lf 3342691)) (node (lf 88521357631633) (lf 1026937276964864194) (lf 1630362445917470762) (lf 119856968712216)) (node (lf 1400875) (lf 15906611405) (lf 991347) (lf 1335397))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 1504246261309063238) (lf 843863)) (node (node (lf 3422773267) (lf 15705071722) (lf 3422773267) (lf 3422773267)) (lf 106114751733905) (lf 119311441748167) (lf 3326247)) (node (node (lf 120407060603027) (lf 16107110512) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 8265136760400524181660) (lf 3457387)) (node (lf 88521223381137) (lf 127007486189767) (lf 129207851638955) (lf 128653061865496))) (node (node (node (lf 1630343) (lf 15369355310) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 123709085573325) (lf 16980549869)) (node (node (lf 86321931657363) (lf 133054732320846) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 119311441764505) (lf 3473723)) (node (lf 1286173) (lf 103916399599773) (lf 15101206689) (lf 3342711)) (node (lf 1368227) (lf 14027399367) (lf 132507057873069) (lf 123155772080156))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 63228026216531) (lf 3227907)) (node (node (lf 14429708435) (lf 126458467762266) (lf 14429708435) (lf 14429708435)) (lf 12416606375) (lf 990912328639266970) (lf 3342663)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 1908965) (lf 10939924496)) (node (lf 1368103) (lf 129206509478091) (lf 16175177961) (lf 117658348077086))) (node (node (node (lf 5301985287) (lf 12885884992) (lf 5301985287) (lf 5301985287)) (lf 35737416622097) (lf 5704933397) (lf 3391773)) (node (node (lf 50029859676187) (lf 15705350250) (lf 50029859676187) (lf 50029859676187)) (lf 12416524441) (lf 123709890977997) (lf 3318163)) (node (lf 53328528793617) (lf 1728707) (lf 66528037642313) (lf 85772107743256)) (node (lf 11879653543) (lf 6241787981) (lf 134156727763122) (lf 1335363)))) (node (node (node (node (lf 1204363) (lf 983075) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 13960339658) (lf 8121131065)) (node (node (lf 10403094675) (lf 983107) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 1777753) (lf 3359023)) (node (lf 102815008776339) (lf 68723839311931) (lf 9298167940976408625308) (lf 3309933)) (node (lf 123705863938193) (lf 127008023109831) (lf 129207784521898) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 133052584837166) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 132505178595529) (lf 16980484285)) (node (node (lf 954862087250813074) (lf 123159664394326) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852204085) (lf 123709622493337) (lf 3375425)) (node (lf 103914654638235) (lf 106115557073053) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 434217) (lf 14564335817) (lf 9298240007368016167116) (lf 131951865233436))) (node (node (node (lf 86321394720907) (lf 138550948364346) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417126) (lf 133605361361107) (lf 3350935)) (node (node (lf 1761439) (lf 14630715482) (lf 1761439) (lf 1761439)) (lf 12349489318) (lf 1810525) (lf 3457359)) (node (lf 157232310509594) (lf 12953559201) (lf 7047274535) (lf 9664225296)) (node (lf 15503532199) (lf 129206375243915) (lf 16175145169) (lf 15369224222))) (node (node (node (lf 114908697043081) (lf 14362001475) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446953) (lf 16443416787) (lf 3440927)) (node (node (lf 50029859659795) (lf 983141) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272303001642) (lf 121510733455517) (lf 3490145)) (node (lf 35736342732817) (lf 1646787) (lf 132506789404841) (lf 95667712540696)) (node (lf 12416589993) (lf 14027432139) (lf 68727597867093) (lf 14362001443)))) (node (node (node (node (lf 1597587) (lf 105564793733166) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 53331750412365) (lf 66528306077785)) (node (node (lf 1728659) (lf 117661569302606) (lf 1728659) (lf 1728659)) (lf 16308936883) (lf 53332287348761) (lf 3506479)) (node (lf 120409073868947) (lf 68723839311925) (lf 1585320401323032608) (lf 3408241)) (node (lf 8264866511433774596240) (lf 7896134315035445444742) (lf 62129722712109) (lf 95667980976156))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 132505178595473) (lf 2072817)) (node (node (lf 14429659283) (lf 128657222615126) (lf 14429659283) (lf 14429659283)) (lf 12685058227) (lf 1558296054712647754) (lf 3506497)) (node (lf 121506572230797) (lf 9298023808194401697948) (lf 8929260084949279064226) (lf 3416479)) (node (lf 1482915) (lf 14564270217) (lf 1974385) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (lf 11812593834) (lf 133605092909203) (lf 3383707)) (node (node (lf 48932092846101) (lf 128657893703776) (lf 48932092846101) (lf 48932092846101)) (lf 66524279119897) (lf 53332555816989) (lf 3342675)) (node (lf 18144022470681) (lf 869298094524989600) (lf 127558852821190) (lf 119856431841296)) (node (lf 127005338427527) (lf 129207314768011) (lf 1990771) (lf 133051511095326))) (node (node (node (lf 936836693155217544) (lf 15033172035) (lf 936836693155217544) (lf 936836693155217544)) (lf 132503030849709) (lf 14564368533) (lf 3178789)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 139103322218709) (lf 3195235)) (node (lf 53328528744465) (lf 1745097) (lf 1925227) (lf 13087473688)) (node (lf 15637881001) (lf 14832771277) (lf 139104664576181) (lf 15033172003)))) (node (node (node (node (lf 1122439) (lf 117659421818926) (lf 1122439) (lf 1122439)) (lf 8633913991695816810658) (lf 62127843434513) (lf 1711436585663037532)) (node (node (lf 1220629) (lf 15369617486) (lf 1220629) (lf 1220629)) (lf 16308920467) (lf 66526963769417) (lf 3326259)) (node (lf 8043618172539944263826) (lf 106115557187757) (lf 15101305041) (lf 3539313)) (node (lf 319523) (lf 5973352521) (lf 110016382146554406048989228) (lf 13087506460))) (node (node (node (lf 10403029131) (lf 119859250413626) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 132506252353681) (lf 1974465)) (node (node (lf 1253511) (lf 138552827412566) (lf 1253511) (lf 1253511)) (lf 16443187381) (lf 121510733439131) (lf 3195205)) (node (lf 6936696433977169445004) (lf 1581121) (lf 860261) (lf 3383707)) (node (lf 1482925) (lf 50033081294923) (lf 1657386792527921232) (lf 105563719991326))) (node (node (node (lf 5301854225) (lf 126456722931776) (lf 5301854225) (lf 5301854225)) (lf 35737416622125) (lf 8929206032956583854226) (lf 3424537)) (node (node (lf 12416393353) (lf 138553498501216) (lf 12416393353) (lf 12416393353)) (lf 12953526453) (lf 53332555767837) (lf 3391835)) (node (lf 18144022437905) (lf 680003) (lf 1908841) (lf 131951059927056)) (node (lf 3825541159) (lf 8634058124478159274122) (lf 134706483716307) (lf 11678277678))) (node (node (node (lf 7674638256168252833928) (lf 1876163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 9003002018649834406036) (lf 3309861)) (node (node (lf 87421711769739) (lf 131957099724906) (lf 87421711769739) (lf 87421711769739)) (lf 103366643826858) (lf 139103322218653) (lf 3309929)) (node (lf 106113677910173) (lf 1630279) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 32438747504683) (lf 14832738445) (lf 991335) (lf 1876131))))) (node (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 114912858300615) (lf 1684412238985478230)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 132503030800529) (lf 14564384979) (lf 3244331)) (node (node (lf 102814874558603) (lf 138554572243056) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026805) (lf 9298167940976811344028) (lf 3506539)) (node (lf 106113677893785) (lf 113812943986823) (lf 129758144512202) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 132505178595533) (lf 16980549853)) (node (node (lf 99516339658901) (lf 13825409102) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 123709622509769) (lf 3506491)) (node (lf 51131384569877) (lf 139100906021037) (lf 1013430876934635680) (lf 3375481)) (node (lf 1400995) (lf 14564270279) (lf 139104127639757) (lf 15369207836))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3260675)) (node (node (lf 1761427) (lf 128657491050586) (lf 1761427) (lf 1761427)) (lf 1515699) (lf 120960977617050) (lf 3162443)) (node (lf 8117414157133615890572) (lf 1441187618644951072) (lf 1941733) (lf 95667175669776)) (node (lf 10847144904496058220550) (lf 113813212455051) (lf 132507057856721) (lf 119857371365406))) (node (node (node (lf 5301985311) (lf 138551351017536) (lf 5301985311) (lf 5301985311)) (lf 62126769446959) (lf 5973385237) (lf 3522845)) (node (node (lf 50029725442067) (lf 16107044965) (lf 50029725442067) (lf 50029725442067)) (lf 864792845361676440) (lf 139103322218715) (lf 3375457)) (node (lf 53330676293663) (lf 1859779) (lf 66528037642281) (lf 86871619387416)) (node (lf 12416524455) (lf 7315529805) (lf 133605831098546) (lf 1597603)))) (node (node (node (node (lf 1335435) (lf 1335416) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 13960339654) (lf 8121032793)) (node (node (lf 12013707411) (lf 1597560) (lf 12013707411) (lf 12013707411)) (lf 11289920812058490978322) (lf 53332287348821) (lf 3408175)) (node (lf 102815008776331) (lf 68723570860085) (lf 1843297) (lf 3342701)) (node (lf 123708011454621) (lf 118211393151111) (lf 1941613) (lf 86871887822876))) (node (node (node (lf 110511187435657) (lf 11677925422) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 114912858284177) (lf 16980353213)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074901) (lf 123709622395033) (lf 3408193)) (node (lf 121506840682651) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 9298240007368016167084) (lf 133051376877596))) (node (node (node (lf 95117487743115) (lf 12885450816) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 133604958691475) (lf 3482023)) (node (node (lf 1761415) (lf 138553095848026) (lf 1761415) (lf 1761415)) (lf 1515577) (lf 53332555817045) (lf 3490127)) (node (lf 10805829787) (lf 12953526449) (lf 6913024039) (lf 13087408144)) (node (lf 127004935774343) (lf 129207314800843) (lf 16175145137) (lf 126454441230366))) (node (node (node (lf 114910844559497) (lf 14362894422) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446929) (lf 14295916693) (lf 3473695)) (node (node (lf 32437673615371) (lf 1876088) (lf 32437673615371) (lf 32437673615371)) (lf 1414163272303001626) (lf 139103053766861) (lf 3514795)) (node (lf 53328528777233) (lf 1679555) (lf 128108608430249) (lf 102264782405656)) (node (lf 11879653513) (lf 14832738507) (lf 68727597867061) (lf 14362632278)))) (node (node (node (node (lf 873787397950750854) (lf 11677491246) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361715851) (lf 53331750412361) (lf 66527500640313)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 66526426882073) (lf 3522863)) (node (lf 120409073868939) (lf 68723839311917) (lf 1585320401054597152) (lf 3457393)) (node (lf 8265006124671624773784) (lf 8486430125394151096454) (lf 68726792478765) (lf 102265050841116))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 132506252353741) (lf 2072801)) (node (node (lf 10671562887) (lf 131955757547606) (lf 10671562887) (lf 10671562887)) (lf 16443154611) (lf 1558296054712647706) (lf 3522881)) (node (lf 121508719730843) (lf 9298023808194401632412) (lf 8929278099347788546210) (lf 3473789)) (node (lf 1417385) (lf 15638012041) (lf 62129722695761) (lf 10940039198))) (node (node (node (lf 918828892453707914) (lf 119859653066816) (lf 918828892453707914) (lf 918828892453707914)) (lf 11812593830) (lf 133605361344659) (lf 3293453)) (node (node (lf 10330573015638421438472) (lf 131956428636256) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 66524816023593) (lf 68725718605909) (lf 3359063)) (node (lf 18144022470673) (lf 1597507) (lf 127558852821158) (lf 123154966773776)) (node (lf 15503515783) (lf 8043708269824413548682) (lf 7852679267) (lf 10604183582))) (node (node (node (lf 936845489248239752) (lf 15033983072) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783081) (lf 16443482325) (lf 3195173)) (node (node (lf 50031738707979) (lf 133056342933606) (lf 50031738707979) (lf 50031738707979)) (lf 103916399583387) (lf 123709890928797) (lf 3228003)) (node (lf 53330676293657) (lf 1876169) (lf 59930565173323) (lf 113259898847256)) (node (lf 15637749897) (lf 15906513101) (lf 134706483601589) (lf 15033720928)))) (node (node (node (node (lf 11208302727) (lf 119858445107246) (lf 11208302727) (lf 11208302727)) (lf 8633859947400709554314) (lf 62128917192781) (lf 1711436585663037500)) (node (node (lf 15944596496403) (lf 126457662455886) (lf 15944596496403) (lf 15944596496403)) (lf 133603213598867) (lf 53332287234073) (lf 3211577)) (node (lf 8043618172539944263818) (lf 106115557187741) (lf 15101304993) (lf 3309941)) (node (lf 352291) (lf 7047094345) (lf 110016824868412175078228012) (lf 113260167282716))) (node (node (node (lf 11476770955) (lf 123157785346106) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 8855446076609906966728) (lf 1843393)) (node (node (lf 14429659271) (lf 123159932829786) (lf 14429659271) (lf 14429659271)) (lf 12685058197) (lf 121510733373595) (lf 3293509)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 893029) (lf 83572547584016)) (node (lf 1876141) (lf 58829979639883) (lf 1657386792527921200) (lf 10603749406))) (node (node (node (lf 5301985297) (lf 128655746220096) (lf 5301985297) (lf 5301985297)) (lf 62125695688749) (lf 8929206034056095482002) (lf 3490073)) (node (node (lf 7969822190145161560200) (lf 15435874405) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622745) (lf 68725987057741) (lf 3473755)) (node (lf 35736342749209) (lf 811075) (lf 66528037642343) (lf 133050571571216)) (node (lf 3825606697) (lf 5436448843) (lf 133605898215603) (lf 12482723875))) (node (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 1761367) (lf 3326245)) (node (node (lf 102815008792731) (lf 15704457322) (lf 102815008792731) (lf 102815008792731)) (lf 103366643826842) (lf 139103053717661) (lf 3342697)) (node (lf 123705863954589) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 10201374744)) (node (lf 58827831877675) (lf 15906480269) (lf 991319) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a486c4510915 0x9bc40a459f8a7e 0x99c3a5490f84d2 0x1012487c90f0e8e) (w 0x17f447a49118832 0xdea48ac9051227 0x103c1e28917875a 0xe9420649198822)) (q (w 0x181445d491b8822 0x115405f8016923b 0xf141bd83830916 0x243c2e1491f87a6) (w 0x1c5c2fe88f51243 0x248c49089049247 0x16c3ac49238e2e 0x17f43e78827124b))) (q (q (w 0x19a639e8668924f 0x24ae0a689298d5a 0x236a496c0f3068e 0x1e0a497c8d30abe) (w 0x24ce2af89318942 0xd1249ac73d0d59 0xc2c49bc14d1252 0x212c3d8816701e6)) (q (w 0x24bc49988cd0fae 0x12843c3492f921e 0x24ba499c90511ae 0xfc20681450852) (w 0x2b400b80430432 0xf142c580c7019a 0x3cc0a6492f9266 0x1f5c42581671273)))) (q (q (q (w 0x17f43c1493b919a 0x24fe49d84a1127b 0x250646985fd11b5 0x248c327866f127e) (w 0x31c10c80169247 0x10342098923127f 0x248e31a86370c72 0x248c4a1c4290819)) (q (w 0x162c0668635125e 0x248e31b8639078a 0xd1c35bc6530d6d 0x23e449888d2925f) (w 0xd1c32886b49263 0x31c00b49458ce2 0x130c0608923042e 0xf142c585870bba))) (q (q (w 0xe341c1838f06f6 0x18a431386250a92 0xbfa491c5f50be6 0x1cac394494781c2) (w 0x252606780168e53 0x11542ee858707a6 0x189424689230916 0x252e1d684b09247)) (q (w 0x161c20485dd0916 0x25362f986250c6e 0x103a4a7c5310aa9 0x24642454951875e) (w 0x254e255837a9233 0x17742c383c5123e 0x17cc31285491232 0x255639e868c923f))))) (q (q (q (q (w 0x25224abc1670a2d 0x247c4a683d308aa 0x24662f985491232 0x255c48fc6690dcd) (w 0x1a824a4c7d71276 0x108c3ac46a18e7a 0x108c3a1494d91ea 0x1b9433e49578fa6)) (q (w 0xdac4acc1af0d7e 0x25762fe890492b7 0x2522492c9250f9d 0x10342098429124e) (w 0x3340638017042e 0x162c1c7838d127e 0xf1431384c30c4a 0x249e2a4838306f6))) (q (q (w 0x250249fc5fd11a5 0xf142c385dd124e 0x24641c6838306f6 0x189431b85491246) (w 0x6ac2c449198be6 0x25442aa4923834e 0x17f44598927870a 0xdec49189191176)) (q (w 0x17cc3128587078a 0x17f445949498a92 0x1a3649a868c92bf 0x257a4b0c3cf0985) (w 0x246445d89490a62 0x161a48cc6251246 0x2464491c36306ce 0xebc2b949198c4a)))) (q (q (q (w 0x156c2aa8409039a 0x15242fe88f3071a 0x15ca4a4c8ff0c6a 0xe3c208495f83d6) (w 0x24644a488b492c7 0x259622884c29293 0x259e20783ed122d 0x17f447949698916)) (q (w 0x15244b4838d12d7 0x22d447f88850be6 0x5a4b6c9491232 0xe0c1c7837b078e) (w 0x25c61f6840e92df 0x25aa4b9c73d0e25 0xdec20783af0aaa 0x25b422a896f12e2))) (q (q (w 0x20142f985491292 0x246445a88ff110a 0xe344b484109293 0x22d44a485330bba) (w 0x152448c8805110a 0x10bc1bd49198be6 0xf1c1bd49498852 0x25ae2ff88fe92d3)) (q (w 0x194c339496d9232 0x25be10a82588ce7 0x103a4bac1fb0601 0x255438949778826) (w 0x25ee14d82fc92f3 0x1eb24bec267068d 0xdea4bfc8c909aa 0x14c42c383c5124e)))))) (q (q (q (q (q (w 0x249e31285f30a92 0x249e49385ff11f1 0x249a4c0c09102a1 0x17f442549278c0a) (w 0x17fc4824983908a 0x261e2ff88da930b 0x248c4b689271231 0x219248cc62512da)) (q (w 0x18e448c89238bfe 0x25b62fe885c924f 0x21541c189510aaa 0x161c1e2837b124e) (w 0x21442f986250a92 0x18e448c885f10ca 0x249c298896c924f 0x18e448c885f10ca))) (q (q (w 0x17f42ff88b29233 0x249c48e88f8924f 0x25462ff881c923b 0x259c2084989905e) (w 0x262e1e8841092cf 0x7342ac81f50599 0x24862af8920931b 0x263e0b381630ead)) (q (w 0xd1c28b86170b85 0x185e35686e70e26 0x5a4c8c1d50ab1 0x23124c9c1a9053e) (w 0x17ec2fe88cb0a62 0x1a6639686989197 0x26560d7828f0cea 0x17e24cbc30d0681)))) (q (q (q (w 0xc3c30f4999857a 0x159c2df499b8bde 0x7c01a499d84c6 0x268635086ac933f) (w 0x59c186834305da 0x26960e985569347 0x269e39987350dd1 0x26a643787ef002d)) (q (w 0x1ad44d5c6ef0dd9 0x1b324d7c515135b 0x1bbc36746cd8e32 0x26c648f85148d9f) (w 0x26ce39987350d5d 0x1b9c4dac73d0db5 0x26e632886a6936f 0x19ac351c7350d45))) (q (q (w 0x26e64dc86e09377 0x1fce43987f3002d 0xd12439c9b50e61 0x224c00b49bd935e) (w 0x1f8c00b49bf9022 0x21dc00b47e390a2 0x1f8400b47f78fee 0x1c4433d47e1906e)) (q (w 0x28605081af0cb2 0x102233dc42b06f5 0x139433d49c1871a 0x13e427a837a8cf7) (w 0x254e252895289eb 0x1cc2349c64f0d25 0x3408e49c392aa 0x10941bd411d823e))))) (q (q (q (q (w 0x4400a8118823f 0x1ff63fe8016938b 0x271e1b183650985 0x1b5a4e4c28d05dd) (w 0x17fc48546d78e7a 0x1a5a4e6c8bd1397 0x82412a46978ca6 0x2746277837a939f)) (q (w 0x1cca4e9c6d70dcd 0x194433849d58e6a 0x1a7c39786768ca3 0x261c4564671835e) (w 0x1a7e08781508cef 0x1fbe45887ef0385 0x204647888110385 0x275e41d85ff1095))) (q (q (w 0x1f144ecc5ff0fad 0x6bc326867e93b7 0xdac15589588c9b 0x256610982588cff) (w 0x178a4eec3d10991 0xbf24efc5430a92 0xd124f0c2ff0086 0x85412949e3935a)) (q (w 0x279e10a858a93cb 0x27a643285fb10c5 0x218e42a860310c5 0x14624f5c097002d) (w 0x14c42c449ed934e 0x27c60e9825693df 0x1b9c4f9c73d0d91 0x27de39a86dc93eb)))) (q (q (q (w 0x103a4fcc5310bcd 0xe0c20749fb871a 0x27fe1b0839893fb 0x280647785ff1161) (w 0x1562501c3d10985 0x74c12c4a0583a6 0x10341cc8047140f 0xc2c3d94399881e)) (q (w 0xc2c3d44a09861a 0xc644184a0b908a 0xd9c2ad4a0d8f2a 0x19c416d4a0f86c2) (w 0x206400b42db91da 0x4c405746718fba 0x5a046c08d08f2 0x1782057c86b0fd6))) (q (q (w 0x952098c5430a92 0x6940ec47eb8426 0x1f3c07187a883b3 0xa4417e4a11908a) (w 0x193c38b4a138636 0x2074249882e942b 0x237426c88be942f 0x90c2c54a198f4a)) (q (w 0xfdc2d94a1b846e 0xde42204a1d8a8e 0x1cf43804a1f86ea 0x288e1c8840e9443) (w 0x2896189820105e1 0x95a513c265068d 0xfc0394a2984b6 0x1c0649a87009457))))))) (q (q (q (q (q (q (w 0x1cc249ac9b30685 0x31400b4a2d9442 0xae417f4a2f8196 0x17ac3eb4a318566) (w 0xe944ff4a338fb2 0x28de4ea8714946b 0x103251cc025081d 0x88251ac411146a)) (q (w 0x1cd43474a3b846a 0x28fe235850c947b 0x20ba4d0c9a105e1 0xc0a520c84b0402) (w 0x10b41bd4a43808e 0x194e32986a8948b 0x14d60d585430a69 0x1042354c6a10e61))) (q (q (w 0x1142c64a4787a6 0x163c2c44a498086 0x1042525c61f03f6 0x16842c44a4d879e) (w 0x25ce4b986c8949f 0x952327c64f0d65 0x193c38b4a51842a 0x1c5e2e083470c9f)) (q (w 0x130c4e8c4eb13a1 0x295602d875694a7 0x4542634a578f92 0x296e38c870494b3) (w 0x8f412a4a5d8d4a 0x952530c23714bf 0x8042be4a6383ca 0x15f452e82f094cb)))) (q (q (q (w 0x299e39a870294bb 0x103a534c28500e5 0x28f43814a6b885a 0xd8c1b284ca8e07) (w 0x1aec39686d0947b 0x1aec39686c68da3 0x19ea1e0c36b0782 0xf3c265467b89c6)) (q (w 0x20ac132875c8d77 0x29b612482670d8f 0x188a363c90f0d8d 0xe142074a6f8b22) (w 0x29ce15e82e694e3 0x170253ac4510995 0xe342084a778b22 0x29ee27284c894f3))) (q (q (w 0x130a53ec4e506f5 0x13942614a7f89c6 0x2a0e18987989503 0x952542c47106f5) (w 0x147c0a84a878086 0x2a2e0de828a9513 0xdea546c05f10a5 0xdea1dac473076a)) (q (w 0xb9a547c4a3094e 0x11ac1bd4a91836e 0x2a562718a7c9527 0x103254bc52502a1) (w 0x85c12c4a99808a 0x47e215811e9537 0x5a54ec3610821 0x2a723b5c7750ed6))))) (q (q (q (q (w 0x1cc43114a9d86c6 0xb042fc46558caa 0x6c400b4a9f8c62 0x2a8608881508363) (w 0xc0a551c2cf0599 0x60c0a84aa58536 0x18c4160833a954f 0x14ce2a185328c63)) (q (w 0x2aa60dd803106f5 0x14224f1c9e30a25 0x145a283c50706f2 0x11420845098846) (w 0x2ab6377871a9557 0x131c557c4770bc1 0x18dc4184ab1889a 0x96c12a86c69567))) (q (q (w 0x2ad648f85128d8f 0x3842668ab7829a 0x2ae62288a750986 0x2aee26583ef098d) (w 0x14d255ec29b0bcd 0x1cd43354abf8aa6 0xebc1d285589583 0x26ee4dd82f09587)) (q (w 0x131c261804507b1 0x2b1e18c8342958b 0x1b6a564c11305fd 0x1b6e25a86558caa) (w 0xd2565c5910af1 0x1b72566c0210756 0x2b0649c86dd9582 0xdea567c0f30972)))) (q (q (q (w 0x12e2257c4af095a 0xf62568c3bf01ca 0x2aec2658301008e 0x1c6436f4ad38216) (w 0x15fc25a87058e0a 0x70a56ac3bf0e33 0x7540e580170412 0xadc16082fc95af)) (q (w 0x2b6e48f851695b3 0x260256ec0e30299 0x298c12c4adf82f6 0x18fc31b833a94c7) (w 0x2b8e1dd840c95c3 0x12dc572c9b70a25 0x2ba614d881295cf 0x250a556caad0dd9))) (q (q (w 0x9b42df4aeb8786 0x2bbe14d85e295db 0x2bb2578c0ff02a1 0x4040a84aed8ace) (w 0x15ca57ac17b15e7 0x2bde2fb81c30b4a 0x27d628b89f50809 0x1e5257cc05d0e8d)) (q (w 0x19cc0a64afb89aa 0x2b6e56d814c95fb 0x1e5257fc4190b79 0x5840b587b901fa) (w 0x2c0e10c8aa49603 0x734582c56d0aad 0x2c2620b8516960f 0x762585c4a10a25)))))) (q (q (q (q (q (w 0x5843b64b0d83ca 0x1b06360836a961f 0x70c2d981cf1609 0x2c160138556839f) (w 0x73c0db8af70aaa 0x14c42f085f70be6 0x17f44134b1186f2 0x1db258ac82f1627)) (q (w 0x26cc3114b178182 0x2c6e20985149633 0x2c7637886b7158d 0x1ee458fc15302a1) (w 0x2c8e012848a9643 0x144a592c1930a4d 0x103440d4b1d963a 0x16f45568510964f))) (q (q (w 0x2c9e20c8b269653 0x70a595c2f90435 0x8ec2d98b2d960e 0x7342ab4b2f8a62) (w 0x20ac2d28b2c9663 0x1ccc39a86cb1222 0x20943ee84d30c3a 0xb2c2ab4b2d8b1e)) (q (w 0x16ca57bc53115ee 0x208457b81b70c76 0x2cbc2c683bb165a 0x122c1be838d1036) (w 0x17a43ee882506f2 0x20c42f384730bee 0x2c5429885e10be6 0x27aa57bc81f1312)))) (q (q (q (w 0x2bdc55884c3008a 0x2c442f085e708ee 0x20943ee8b150a62 0xe5c24549eb9032) (w 0x10642e043979646 0x2c4601181d895ef 0x6e45884b2d859a 0x10c5954b11859a)) (q (w 0x179c15b85f89657 0x2cce2988b2f8bc2 0x27ac1bd85a7162a 0x14524f5c819104a) (w 0x59c3dc4b35936e 0x2ce60c9876c966f 0x1db259dc2e10599 0x59c0bb87b90176))) (q (q (w 0x3410d858c967b 0xdec22c83f10b56 0x163459584c8967f 0xdec1f883fb0b56) (w 0x1442595c531089a 0x1ccc39a86e9164e 0x20c426985e90c3a 0x2c9e304861c8e67)) (q (w 0x144437686ef0e72 0x270440d84191652 0x1ccc2f1809b08b2 0x14c4259882f1032) (w 0x1552376c83109a6 0x17e40dc85730912 0x16f451b861c8e67 0x70a5a0c60f0c16))))) (q (q (q (q (w 0x14c45984b43852a 0x2d1e244855a968b 0x178c5a18b4503d6 0x16ac3768a170e66) (w 0xdec1f885a707ee 0x163c40c88250fba 0x20ac58a853113d6 0x5c1e983948ddb)) (q (w 0x16342aa8557004e 0x1cce0db823b0ae6 0x15542ab80270729 0x2d261c8855a968b) (w 0x1bb45a5c44b1311 0x257c2ad46ed93d6 0x15742de495f8aaa 0x207c2288988969b))) (q (q (w 0x187a376c9eb0dda 0x12244f54b4f8c1a 0x2d4e16082fe96a3 0x26404d85e30bf2) (w 0xdec22c8b3f0b4e 0x12cc4f588190fba 0x2094298895f16a2 0x18dc2d94b3f962a)) (q (w 0x2cfc1bc844f0e66 0x2d444f588190fba 0x14c44af86ed1042 0x2c12376cb15104a) (w 0x10c0dc80170ae6 0x178c2c684c90bf2 0x2cac1f885a707f6 0x207c226845706f6)))) (q (q (q (w 0x20943ee895f0dda 0x2c5429889eb1032 0x1cce1e9840c8ddb 0x2d0a595ca23002e) (w 0x2cfe2988b450ada 0x20643ee85c91655 0x112c23685e3167e 0x16942d1837b089e)) (q (w 0x206441287dd0dda 0x1bb658a853113d6 0x14524f5c41315c5 0x2c3c3dc4b2b8dce) (w 0x5c51780b5161f 0x162a517c8190fba 0xbca59fc1fb0776 0xf2454042f381e6))) (q (q (w 0x2d0e07984b89503 0x122c5a8c0c10961 0x1afe35f836a96ab 0x17a45abc5290bc1) (w 0x2d6e31c881496b3 0x2d7616c81690685 0x2d7e25080b50ed9 0xdaa5b0c6351061)) (q (w 0x1bbc37046d18da2 0x2d8e08b84ca8dc3 0x14425b2cac70f29 0x2a423e4b6792ee) (w 0x2da6251839688fb 0x16242c3804707ad 0x205416c8b1696d7 0x6dc2b98b4496db)))))))) (q (q (q (q (q (q (q (w 0xbe400b821b1646 0x11c1eb84c7012e 0xe4414e801696df 0x11cc23b895f16de) (w 0x11c2f385e106f2 0xbd411b821a96df 0x1f7431d8b6e96e3 0x2cba5b7c819104a)) (q (w 0x161c4128b6f0c6e 0x1bb458a89ef0a62 0x2c8c049801696df 0x11c40c87dd1312) (w 0xe342454b7388e6 0x27ba5bbc98916eb 0x161c2f085e716e6 0x2dce58a86ed0a62))) (q (q (w 0x23c288814515f5 0xe4c00b8b5f012e 0x1b2439e86e71312 0x20bc4af837d1222) (w 0x106440c88250fba 0x179c5b8881b1056 0x18d4597408f8fba 0xf141f9881f011e)) (q (w 0x2dcc1bd83c907de 0x20644128b6f1042 0x14c42c380470776 0x23e3768b1513de) (w 0x267a29ac3670a69 0xd8455f46c983d2 0x14ce0d585328e7b 0x1162150c1a90541)))) (q (q (q (w 0x6ac29b445986ca 0xe561b083948a6f 0x86a22ec36508b9 0x69c10e421b834e) (w 0x8860d38220843b 0xf5a10fc1a7043d 0xd9422d43d786c6 0x117e1b2845e88b7)) (q (w 0x17e23eec5491331 0x69c11145f98a92 0xf6e1b183da8447 0xf622d8c5470b61) (w 0xd8c1ee43d986c6 0x15c62a2857087bb 0x16ca2b9c5450ae5 0x151c2d645b38a8e))) (q (q (w 0x16be2a385ae8b5b 0x28ea1dac5490769 0x11dc54f4999834e 0x28ee0d48b70933f) (w 0xe02102c19f0409 0x14f42b4438186b2 0x17c62a085f08ad3 0x1672147c1a1051d)) (q (w 0xd74223459d8a7e 0x80e0cf8202888f 0xdfa0e3c19d038d 0x68c296437f86b2) (w 0x14ae0d1852a8a5b 0x1b1a297c1a30a5d 0x6844ca46c7867a 0xb6e40682da8343))))) (q (q (q (q (w 0xe624cac1a715ad 0x240e743998022 0x19263248002839f 0xa325c64b0005) (w 0x191400146438c86 0xe32380028c8b 0x6ba323c675035d 0x19f40d746758cf2)) (q (w 0x8ce3458232835f 0x181a1b5c6bd06d5 0x1cd433246078e4a 0x8ce39a82328ccb) (w 0x197a32ec72b0cb9 0x1ae4330465f8dde 0x199e35c86668cc3 0x1a0233cc72d0de5))) (q (q (w 0x1cbc37a467d8e5a 0x190e39786428d03 0x1bda1b5c72f06d5 0x1c8c322468b8e46) (w 0x19d639186748c8b 0x195a001c7110005 0x1b9432446578dca 0x1ae637286be8c93)) (q (w 0x1a22342c6ab0d09 0x1aac34e46898d56 0x192e355864a8d3b 0x5a0d2c1a5002d) (w 0x6ac00b41b5836a 0x69e0d380168357 0x5a0d4c1a9002d 0x1f9400b41b38366)))) (q (q (q (w 0x1af63fd80168d57 0x5a35fc7b7002d 0x202c00b46e59002 0x1bce40480168ddf) (w 0x5a37ac793002d 0x201400b46f7901e 0x5e3a280168e23 0x70a004c0090385)) (q (w 0x4c0e1400f801e 0x70e3f381c28027 0x14aa296c35f0a59 0xd7c297452b86be) (w 0x14b629d852c8a5f 0x14ba295c53b0a55 0x21f43fe452f8a76 0x1c961b385328e47))) (q (q (w 0x267a29bc5430a6d 0xd9c0d5472b8a92 0x1aae1ab86aa8357 0x70a35ec87b0d79) (w 0x1f0435f41c390fa 0x1b9644086e48d7f 0x1bca377c88b0ddd 0x1e7437a46f39112)) (q (w 0x1bde44786f68deb 0x5a388c8850e21 0x112453f40178e9e 0xe6600283988e5b) (w 0x257a0e7c547039d 0xf5c0d3863b0722 0x11c1bd844d089e 0x6a41c98458889f)))))) (q (q (q (q (q (w 0x9c0d2472f8136 0x86c17f85570132 0x6e40de82c10ae6 0x257c39785e30bf2) (w 0xde41e486370c76 0x23c4128819089e 0x14c42c389ef008e 0x187a227cb150dda)) (q (w 0x1d1617787358d52 0x6a200fc01f03b1 0xd0a0ecc00f0012 0xb641a3474f8616) (w 0x1ede021821e8f27 0xc0c17f8237043d 0x15f23f2c00d0132 0x193c2e047e785d6))) (q (q (w 0x1ff62358aae8ff7 0x20062f1846d0bcd 0xefc3118a2d1595 0x1ff440f8a0d0a52) (w 0x164426684e309ee 0x6345b248059062 0x1db4293874702be 0x304209841d0f72)) (q (w 0x1adc3678405019a 0x20ac56587090e0e 0x20a431b88310c76 0x20bc31f8b6d102a) (w 0x3cc18687449013 0x2af406688130f72 0x20042f0828d0bd2 0x122c1be88090a52)))) (q (q (q (w 0x2b1440f83bf1312 0x206c40288310b22 0x18fc40a863b1056 0x2064412837b0c6e) (w 0x26223a2c44f1052 0x2d2c3a288058946 0x1d1640c882506f6 0xd12402c80516ed)) (q (w 0x2012404c90f141a 0xdec58a87451696 0x12e23a2c819104a 0x1364074862310e6) (w 0xdf44af48058626 0x203e07e81509017 0x21ee06480c30355 0x21f62b3856512b5))) (q (q (w 0x257a442c44316ad 0x10142bc837d0a52 0x170438989f31442 0x222e2098439121e) (w 0x2cbc51085290af1 0x1b6c31184430e62 0x209426684fb141a 0x2b424cfc61b06f2)) (q (w 0x1e5450684d90caa 0x107438b46558c36 0x1db43a3890f05b2 0x54c40a8189031a) (w 0x1adc48783448e2f 0x188c3dc873b0306 0x1e54506865509b2 0x267c29381530e2e))))) (q (q (q (q (w 0x20ac41785911116 0xefc31f863b102a 0x20a43a28b15104a 0x262232ac61b089e) (w 0x195440d842513f6 0x116232ac745162a 0x63457c4717812a 0x17e42f2488b8f2a)) (q (w 0x22c15f80ac933f 0x87a045c13f0286 0x1fec1a24a7f93c2 0x2a7e51b861e8ff7) (w 0x1db416c8169158d 0x1cec35b89890952 0x205426c83190c46 0x206a557c82f0c7e))) (q (q (w 0x2afe1dd83bf1382 0x187c29485e915dd 0x1abc51089d51596 0x2b5e2c883430d5a) (w 0xf7411d82390801 0xa6c17e89e1043e 0x20a42598ad7060a 0x2b5e495834287bb)) (q (w 0x204c57cc0f3061a 0xb64415815f07ba 0x100c4148abf105e 0x314028867087bb) (w 0x148c1bc808b0196 0x19c2028c4a90a36 0x14407e80fb0196 0x22e4fd881a80a3)))) (q (q (q (w 0x1db402887b907ba 0x2abc3ca89890952 0x18fc290851b102a 0x164432a8745162a) (w 0x14622788291056 0x3c00980090ce1 0x195622185e487bb 0x18ec0284aaf851a)) (q (w 0x2bee12d807880a3 0x15e2028c0511565 0x33c3384ab394ce 0x42c4094b15818e) (w 0x2b1c1a18795061a 0x1e5408087b89697 0xb645a5816902be 0x15e438486b7162e))) (q (q (w 0x130c59783bb0a52 0x16444c484511576 0x18ec40a88311056 0x2094417863f0c6e) (w 0x13941bc844f1052 0x1463a28051103e 0x20b2227c37d0809 0xd0a3a2c0510bf6)) (q (w 0x1d144174b4b8d6e 0x2d5e2fd882e8e8b 0x2acc3654b5f905a 0x16441df86da9567) (w 0x2dbe36e84b696cb 0x16345b8c23b0b65 0x1c325bbc58716e7 0x13225bcc59d0d72))))))) (q (q (q (q (q (q (w 0x1143384b7b8226 0x2c8c26184c70122 0x166c2cc895a96fb 0x2e064ea861e96ff) (w 0x131a5c1c5910b79 0x3842644b8581c2 0xf3c5bb4b878776 0xd1c32785c296ef)) (q (w 0x39426c84b69713 0x243c3c9876c9717 0x54c0c78189102a 0x135c35c418f831a) (w 0xe041b484468f27 0x21c32586c50daa 0x12d425c801b0072 0x20941ee46d59222))) (q (q (w 0x2e360b889e287bb 0x12d2368c6d1088d 0x6c1c04b8f877e 0x14425c8c9110703) (w 0x192c3624b939356 0x14041bd4b958036 0xeec25a4b9789fe 0x23c29884430b0e)) (q (w 0x17cc225847c9733 0x1b14043864a88fb 0x12e4362c03b0036 0x15f45c88911096a) (w 0x2ca44148565077e 0x1f6c40b858f0dda 0x14b45594b9b8832 0x1ae436186f91722)))) (q (q (q (w 0x7ec4f74ab386d6 0x2e760bb83429723 0x12d41be84430915 0x25422e4b9f9222) (w 0x15ac2aa4ba18916 0x134c5b04ba38712 0x14c41c4855496c3 0x2e9e1b98b6a974b)) (q (w 0x285a5d4c3bf1051 0x285e250876d0182 0x14c45d14bab905e 0x156a5d6c6ed1747) (w 0x1154338839303ae 0x161c5b5808f079a 0xf3640c85311746 0x1b141c0c3810809))) (q (q (w 0x15f425a84b91222 0x15744a78829077e 0x2e6c594839b0712 0x10643ed88170b1e) (w 0x2e9c5cc46c5904e 0x2e6625988190a62 0x2e6441483bf0da9 0x27cc4da8a210d8a)) (q (w 0x26242ff86e7104e 0x205c20c85110bfa 0x20b441784030fb6 0x2052362cbab16ae) (w 0x2cf631e86d5967a 0x18721e6cbad0799 0x2cf42894b998bda 0x111c1b483809737))))) (q (q (q (q (w 0xc32186d30d86 0x12d401c801b010e 0x27cc4da84050972 0x204a00dc5110dce) (w 0xc342bf830512ea 0x205441885290c42 0x275431e8635165e 0x2e6c37386e91442)) (q (w 0x110c368846108c6 0x12e425a80e1010e 0xefc40b8823104a 0x12cc41683cd1052) (w 0x144c37389b50806 0x6c20b8415167a 0x209c1e68829077e 0x20ac2fe89890bfe))) (q (q (w 0x1f6c40b8bab0d8a 0x20b4259882f0806 0x14c42c3401b96ae 0xf362508b1686d3) (w 0xefc4148ba50dd9 0x15941b586c30702 0x208c2c785bd0aba 0x111e413847f102e)) (q (w 0xeec1b9880b1221 0x100c298858716d6 0x1b1631c86d48c87 0x111c1c086431751) (w 0x20bc4128819104e 0x20ac20c847f0966 0x205c411836b0d86 0x26ac3628516888f)))) (q (q (q (w 0x17cc22585e08da7 0x1f6e5b0801a8dab 0x27cc4a787131699 0x20b455983811052) (w 0xdac3618419104e 0x178a405c8171046 0xf744bac2950bea 0x14c44a785a90ade)) (q (w 0xe2440583bf1052 0x163c413882d0736 0x16f4369871a9017 0x20a41df8ab30aca) (w 0x208c2c7880b0dda 0x13445ab882d102e 0x6c2698831099e 0x17fc4c485fd1756))) (q (q (w 0x1f6c4158419105e 0x27cc50a84468da7 0x1b1428b86e70dd6 0x111e41584190736) (w 0x20541828b6d0685 0x208e2ee8b549017 0x257c40586330be6 0x20a41df89f506fa)) (q (w 0x1b9c35b89f30c86 0x18e436285170de2 0x20ac20c86d3088e 0x17f44c488270fb6) (w 0x134c26788311756 0x20b400d84cd09a2 0x209440c84b316ae 0x132200dc50f105e)))))) (q (q (q (q (q (w 0x2d6a223c10907aa 0x2e8c047464382e2 0xf242c346d388a2 0xcac00747db8b46) (w 0x32c05f8b0e9567 0x11458a4a2f945e 0x20b422884c3098e 0x2624266882f0bf6)) (q (w 0x15e2587c01b103e 0x2df21f0c3eb07c2 0x193437f4b4d88a2 0x2d861c4848a8dff) (w 0x204a5bec9a70a25 0xc141868a0d15a6 0x144c37489d50c42 0x206431e8b3d102a))) (q (q (w 0x1b4e369861b08a2 0x2b4e1a189ad0a25 0x144c1868b4b0de1 0x204c31e8b3d102a) (w 0x17a430685e50536 0x11442fe88270da6 0x23a369c5fb105a 0x2cf64128b3306ea)) (q (w 0x20a42c88b270b79 0x1ba450a89d5167a 0x20ac20c85110dd6 0x2c3c201861b0da6) (w 0x20b422885fd104e 0x207c4c4882f0bf6 0xecc24546d38036 0x23e0478389129e)))) (q (q (q (w 0xde41dd844f16a9 0x100c56284c306e6 0x204c0238aa4889f 0x53456e8ab901c2) (w 0x1db43dc867102c2 0x122c4a980cd018e 0x13bc27983890f2a 0x27cc047844f13a2)) (q (w 0x144437886e70ce6 0x20c431a882b0832 0x20b422880cf0da6 0x26242fe85fb104e) (w 0x143c41788251032 0x6e587801b103e 0x6a047c10914e9 0x16ca00dc82f142e))) (q (q (w 0x1634376823b06e6 0x156a227c53106d2 0x155a369c1d70716 0x87a587c55b0752) (w 0x2c42593c303064e 0x2e32588c5f90fba 0xb042fc4b3d8616 0xda41f78b6a9737)) (q (w 0x26c40a64ba38a62 0x17d414b85e29363 0x2e9e0838300974b 0x131c2f280e11391) (w 0x9b416b89969753 0xf5c00684589757 0x1f9604d87e4975b 0x2d72404c8091029))))) (q (q (q (q (w 0x2022506c795141a 0x1d1c3ca881502da 0x20245068b389013 0x16444144809902a) (w 0x243c41385c1129e 0x10ec1d783a51242 0xd02490c0510826 0x17b45bf82d704da)) (q (w 0x283631186210bde 0x202259cc20f0b65 0x2ce42c3418f831e 0x16642de48098b1a) (w 0xdd41c48ba08b33 0xd1c0b98b169673 0x1d1c4878b6d0d6e 0x2054490843b0e3a))) (q (q (w 0x2e2c445492180a2 0x122c22180cd0f72 0x26d42fe88270712 0x2484293818f0d5a) (w 0x2d3431d881f1056 0x1442538831105e 0x6c410898916be 0x24341c48b12831f)) (q (w 0x222e02884a7105e 0x1145678b031025 0x2782227c44f0776 0x204c18289218536) (w 0xefc2c88acf0db6 0x19c40af844f1052 0x334067876d0f72 0x122c22184550182)))) (q (q (q (w 0x207c2fe88270712 0x20bc31d882b1116 0x14425388151062 0x6c410898916be) (w 0x208431f818f099a 0x6c41086370036 0x63e14d82cc8037 0x1c82227cb6f0299)) (q (w 0x13b41bd48278c9a 0xfec5b844f189e2 0x812445c5870b1a 0x170233ac6750d0e) (w 0x5ec0a8468792e6 0x14544d3862292e7 0x2c824d3c4e10626 0x161a58bc7950202))) (q (q (w 0xfd448b4b5d8b46 0x169c1bd491788e2 0x2dbe186834296db 0xd125b8c105098d) (w 0x15742aa4b7f861a 0x2ebe01a80769743 0xf723a2c3750e89 0x278a197c32f0662)) (q (w 0x24d431043dd861a 0xa6c10782fc926b 0x2ece22b85e69763 0x2e7a175c2eb0afd) (w 0x2d2a5cfc9f3136a 0xfd41bd4b4b860a 0x2ede14d82fe976b 0x2cb25dcc4191705))))))))) (q (q (q (q (q (q (q (q (w 0x19e43234bbb8536 0x1032297c52f177b 0x2c5c3dc4bbf879e 0x155258bc16102d6) (w 0x2c045174bc1871a 0x2582517c1611642 0x8ec10d4b0188d2 0x12d41dd84109643)) (q (w 0x11b44b04bc38886 0x2dc3384bc588ee 0x2f2655685c0978f 0x22a5e5c4f10991) (w 0x11c4580408b8036 0x2d761e28b5c9603 0x17345e6c3af12bd 0x2f461ba8504979f))) (q (q (w 0x2f4e135826d0c99 0x20525eac2a50341 0x221425a4b37966e 0x1c7c2f848859596) (w 0xfbc542471f8d72 0x2ca42098abe950b 0x253c5e6808a957f 0x206c1c688250a62)) (q (w 0x2afc442408b8036 0x275430e85e90c12 0x1b9c37489b51442 0x20a41c68b670b22) (w 0x20bc418882b0116 0x6c40d882116be 0x1ee45178ab88117 0x2c54066876d07a2)))) (q (q (q (w 0x20a600d881b0182 0x20840458885903e 0x20bc589898916be 0x24e457485e48117) (w 0x1db43dc85f3145e 0xeb406080cd16aa 0x2ae61c6882116ea 0x19cc4da89fb1786)) (q (w 0xe345af86f10dce 0x144a55fc01b1036 0x22144108abf0d8a 0x26245af808b1042) (w 0x24e2045c82f1626 0x209c2f846c58ce6 0x208450b808a904f 0xf144a1408b905e))) (q (q (w 0x285e1e284089287 0x1034522c4271489 0x2dd42ee8bc0957f 0x2c5649786f095d3) (w 0x6c40d89fb1625 0x3343dc4b29905e 0xa6c40988851272 0x11cc3398a2f0bca)) (q (w 0xdec378876d0896 0x109c216851112a6 0x209440c8b290826 0x206c0458b5f1042) (w 0x542213c48d0036 0x204e208842d808a 0x2912213c4271311 0x22165ba89fb0896))))) (q (q (q (q (w 0x206c58988251032 0xa7c1814a2f8036 0x109c51789509653 0x22e417808b16be) (w 0x109e29986d506f5 0x2a4a299c435081d 0xa342f1495187de 0x2a4e1c88410945f)) (q (w 0x19c41c7897715b5 0x38408081050f72 0x11442468a03098e 0x13843ca84cd169a) (w 0x207c5af801b1036 0x2084045883109a6 0x2d9e0eb8b48871f 0x15625e1c45716e1))) (q (q (w 0x26225e6c1d70722 0x10bc487438f871e 0x2f661c68a4697af 0x257a5edc09516e9) (w 0xdea5eec5550766 0xfc44e04bdf87ee 0x2634197863307ee 0xde44af8b550bbe)) (q (w 0xe3431a882506e6 0xdec5eb85c0865f 0x2ae4319844b0b1e 0x1adc3398a151016) (w 0x104c28b86f10dd6 0x209440c832f13f6 0x207c26a8795099a 0x20bc31c88210116)))) (q (q (q (w 0x6c40d8b5f1056 0x257a197c38f0c6a 0xebc574480b9046 0x17cc40589fb075a) (w 0x18d41c68825065e 0x6c40d838f16be 0x26244178821079a 0x2b6a197c82f1626)) (q (w 0x1234414438f8826 0x22c2668821169a 0xcbe4c4832f16be 0xf443388387081d) (w 0xf3655685c2875b 0x246a405c4230a12 0x2bac1bd842f075a 0x209440c844d08ae))) (q (q (w 0x19c405f8988875b 0x2c5c3b683ad1406 0x1ee40b287471786 0x2d7c197815315e6) (w 0x207c26684e10f2a 0x2084045883109a6 0x2f1a05fc01b1036 0x1db43dc8adf101e)) (q (w 0x18e440a817702ce 0x207c26a879502a6 0x208419780bf0116 0x1d1c0bc8b5a8117) (w 0xcbc05f808b075b 0x2bd459b408b9042 0x22c32187950c72 0xeb4410832f017e)))))) (q (q (q (q (q (w 0x22e05f832f1042 0x2fe1c283831239 0x103a197c99305fd 0x27f44c443ad823e) (w 0x47c5ab882d00a2 0x209400d881b0e8a 0xbc200dc08b1032 0xe0c245408b9372)) (q (w 0x19c614682cc8c87 0x1d1e2118bc90a11 0x12da1e6c3cd0a2d 0x14c44af481981d2) (w 0x17e40de85b29037 0x2540d248218c4a 0x172c12a48238046 0x134c1ee48258b16))) (q (q (w 0xb6458a851687bb 0x20ae21a89fa9053 0x2824dcc4cd0c41 0x35423382ab0106) (w 0x4a425b81df045a 0x26d41a183450256 0x1bc437386b70cce 0x119c33f40838616)) (q (w 0x4a40ef822d07d2 0x138458e40a18256 0x4ae10a830281ab 0x2dfa116c043034d) (w 0x69a1f4c4d3135e 0x14c42c646678046 0x26be18986228cff 0xc0a4fec1fb04a9)))) (q (q (q (w 0x193c53b4ab98432 0x2ba604281a095bf 0x2bae25082d915a5 0x3ae07580ef0c95) (w 0x3be16983150685 0xc541a182ad0c41 0x9741308646855b 0xc344d08b7e8c97)) (q (w 0x156c2c2825895eb 0x3c43244b1383aa 0x13dc1bd40ed81da 0x135459e40f189f6) (w 0xc1c1688342962b 0x97413081ae962f 0x2cde15a8302963b 0xb5c3264b4d8602))) (q (q (w 0x2b9e26a8ae696af 0x17825adc5291741 0x9525afc47308d2 0x14c45af4ba18502) (w 0x2f262348458978f 0x96253ec47114f9 0x10324ccc2571332 0xa0412b4bd787b6)) (q (w 0x72e0e5855697c3 0x3fc5f1c17f02a1 0x1c5e234871697cb 0x12d25f3c3ed07b5) (w 0xf5a5f4c513136e 0x2fae2c6858907e2 0x2b325f6c29f05fd 0x2fbe03a807903de))))) (q (q (q (q (w 0x2dce1b4853116e5 0xbf230ac6150c39 0x28925f8c301012e 0xe141bd4bf381d2) (w 0x2fde31a87d297eb 0xc4c51286a914dd 0x108c4f68a6e8d53 0x2896411848a93db)) (q (w 0x2e0a5fcc471098d 0x2fe41bd4b838826 0x2fee4d0834497f3 0x2ed25fec0930351) (w 0xe9426584c908d6 0x103a5dac411081a 0x2ffe2088be797ce 0x300612c80431331))) (q (q (w 0x179a601c5970c3d 0xadc2f34c0588a2 0x29ba603c4510bc2 0x2aec5fc4a37946e) (w 0x9bc56f8b7e97f3 0x302612d825495bf 0x2ed2605c1d11331 0xbfc41d4c0d87a2)) (q (w 0x962607c305061a 0x66a608c1a7034a 0x5dc3bd427f84fe 0x3056100824c9827) (w 0x305e185816d0689 0x99446b84350ead 0x2c842c34c1984ce 0xecc2ac4b218b1a)))) (q (q (q (w 0x30761c6855a9837 0xdea579caf30f41 0x2ab428c4c1f8712 0x1384354451994ee) (w 0x2a7e54f85be955b 0x1102610c4130e65 0x1a5c1264c2387ea 0x15145e088e0984b)) (q (w 0x9a453b4c278a86 0x1a36346824c9853 0x1562615c3bb0afd 0x90c2d94c2d871a) (w 0x30c61328b7e985f 0x30ce08084f30991 0x30d606480c31351 0xbfa61bc0250ab5))) (q (q (w 0x11ac2644b27964e 0x29da22dcb6308b6 0xd3417f4a37946e 0xbb40e286709873) (w 0x30ee34b8653049a 0x30f616680c917f9 0x29aa61fc0950bc9 0x10cc2064c41870e)) (q (w 0x39c04f81289887 0x16241f8858c813f 0x1d2402e87ba81cf 0x19c3a14c459072) (w 0x16c3a84c4780be 0x1dc623cc470f86 0x312e03387c89893 0x21643de81650e95))))))) (q (q (q (q (q (q (w 0x29ee1e48a7a989b 0x20e43e180e30f3d 0x31462708512989f 0x6a629c5a50b11) (w 0x30bc1804c55988e 0x1ef2617c0e70b12 0x31664298c5780ce 0xeec2c786871221)) (q (w 0x1a1e20c858d0b12 0x316e13b82710011 0x317613b827103b1 0x210c00780090fc1) (w 0x3186089830298bf 0x240d381a504a5 0x317a631c1c3001e 0x4c6314c5f8026))) (q (q (w 0x2400786be98c7 0x31963e680130f9a 0x24633c0130fc5 0x31a642d82070426) (w 0x216c004800f18cd 0x178c40087dc98cf 0x7b40f3825698d7 0x31be31d885898db)) (q (w 0x31c6086810f0fc5 0xe52639ca610601 0x14c42ad4c75961e 0x31e6298855698ef) (w 0x94a63dc2b905f9 0x11620f3c1ed03ce 0x81c6394c7d88d6 0x31ee1598c7a98e7)))) (q (q (q (w 0x31fe20d84231145 0x320626984d50f65 0x1d92641c1d104ad 0x1dea642c7b10942) (w 0x20e2643c8cd0942 0x1bec2964c8980be 0xefc2024c8b8c9a 0x132c55d83d8991b)) (q (w 0x1e8c27088ce87b3 0x17c44b4c819902 0x16443a34c8f8eaa 0x324e0ea82589923) (w 0x16325f5c21517d5 0x17a432a4c95842a 0xdcc1ba850a8cab 0x28666408a18992f))) (q (q (w 0x1d1a64cc5910fa1 0x95a64dc4a102ea 0x10ec1bd4c9d83aa 0x171c21f4c9f8872) (w 0xbf221fc3f7075e 0x82c6294a5f94be 0x162402385869943 0x329620c85149947)) (q (w 0x329e133855f0b7d 0x462654c80106f5 0xefc25c4119808a 0x24be12d892e9957) (w 0x15ca656c10b098d 0x6b41474caf8766 0x1924341869b038e 0xbb41788019010a))))) (q (q (q (q (w 0x1ab44aa86a1049a 0xbc20d6c2010682 0x1ab434dc6a10072 0x6b61008341035a) (w 0x15ea34dc2010d35 0x134c3e34cb18402 0xecc1d3894e9967 0x8ec5838c64996b)) (q (w 0x14c41b4858d16e6 0x90c0a2878e996f 0x163c2d98805048a 0xe344ed4cb98fb2) (w 0x1afc1c989da9977 0x116265ec047053a 0x1afa65fc395000e 0x32fa660c39308aa))) (q (q (w 0x1afa661c37b0792 0xdcc1c58b6b08ae 0x179c4008cc11986 0x1f042c18047197a) (w 0x2dae65d85310f9a 0x2eb422b83d50d7d 0x17843128b2e975b 0xdd41c4838b175a)) (q (w 0x39c2c48cbb0f9a 0x15ca5d6c53116d6 0x73c5a281b718a6 0x17cc04986bf0726) (w 0xf5422685e10bee 0xdec40085891976 0x1f345b580e7175a 0x1eea0e7c5310f82)))) (q (q (q (w 0x31946298cb90536 0xdec40087fd0b12 0x14c43e087cd01ce 0x6dc58385b28be7) (w 0x17842fb847b0be6 0x1141ca844b0daa 0x73c3e383d7000a 0x16240738bad06f6)) (q (w 0x1f343e083bb16d6 0x32da0e7ccbb0a62 0x112c36a85e10bee 0x2cba2f9c53106f2) (w 0x17cc1bd85a70912 0x1f343e08005072a 0x14c40e783691976 0x17cc5b68b2e96d7))) (q (q (w 0x14c43e687c11982 0x2dac4ed81cf06d2 0x73c1c489da839f 0x168c2b5837a839f) (w 0x15cc1b98b728be7 0x178c40085f50be6 0x8441b48c65052a 0x7ac3e687c1008e)) (q (w 0x73c4a785310ab6 0x1afc0ea821a96d7 0x17842f1809b052e 0x17d44118b2e852f) (w 0x1f040de82970bee 0x73c298855b0f9a 0x75c35f429796d6 0x17e25b6c09b0bef)))))) (q (q (q (q (q (w 0x2db45d6c5e31002 0x156c14b861b16d6 0x17da5b6c1cf0a62 0x1f222fbc55b053a) (w 0x1c4c2e184230c6e 0x1d0c134824d12aa 0x15cc1d783b700ee 0x2db43ec86350fa6)) (q (w 0x82c3dc85f70bce 0xa5c63282350472 0x7142ae81fb16d6 0x253c298855b03d6) (w 0x25d46324297839e 0x253c2ad81eb0b52 0x14c414b8589039e 0x17dc1e98c4896d7))) (q (q (w 0x14c414b858d039e 0x17e42f181d30f72 0x15cc1ba83af076e 0x73c4a7855b03d6) (w 0x16cc1228241037a 0xa5c2c48b6b01ce 0x73c4a785c50a62 0x73e29882970b12)) (q (w 0xcda14bc0450245 0x15ca19ac335037a 0x125c3be4337875e 0x125446d44978926) (w 0x1de22fbc4970f16 0x1d9a3dcc8ad0942 0x1ee445d4b6b8942 0xefc4804b6d8bee)))) (q (q (q (w 0x122c1d483969893 0xb3404982a0996f 0xcb41958c648543 0x32ee10b82549973) (w 0x1f3c65ec1cf0fa9 0x95a660c5fd0bf6 0x246a661c1f103d6 0x2ff2662c37307b6)) (q (w 0x331e17f83010426 0x332626684c71431 0x263c3a181790f91 0x332e0208056931f) (w 0x26f2666c7330435 0x29f24dec30b02e2 0xd9c29b4a7d894e 0x208e1b288228a6f))) (q (q (w 0x30d238bc4870e2d 0x263c6264c35819a 0x125e24b87b8931f 0x25423dcc3631509) (w 0x4c0ec495186ca 0x1cbe1b2872e83b3 0x17ca23ec4a508f9 0x271c56244a58a8e)) (q (w 0x2a160988b2e8be7 0x1c7a368c35d0da1 0x28f45fc471f8a82 0x162402383d6965f) (w 0x70c0ec4bf98b0e 0x11f627f847c83b3 0x20a575c17715d5 0x8ec2d8408381d2))))) (q (q (q (q (w 0x31363958bec8b63 0xe5262fc84318bd 0x2c164a78531160a 0x2ed2118c23112b5) (w 0x26ac2894ccf879e 0x22a420d876299a3 0xb8416e8c6299a7 0x335e1df880499ab)) (q (w 0x318e12b81c918c5 0x2fe266cc3350585 0x27545374cdb8a8e 0x33144ff4cdd8dd2) (w 0x11c51a4cc597fe 0x33860b5879899bf 0x338e2ab8b0f0ae5 0x242a11cc23900f1))) (q (q (w 0x86a672c8fb0abe 0x339e2c48587008e 0x304237fc6ff0ad1 0x2ff2674c0c30192) (w 0x2ff41664ceb804a 0x162407385b299db 0x3c0098c1099df 0x3c00986e499e3)) (q (w 0x316e13b827118b6 0x2400780130ded 0x156a67ac8ef19e7 0xf4c51a4c7598ea) (w 0xefc25d4cf7800a 0x33ee1df857e99f3 0x46a67ec4d310cd 0x21cc3104cff8122)))) (q (q (q (w 0x24417f4d019716 0x6f453f8a129a07 0xa6c6354a7f8636 0x1c16382857e9a0b) (w 0x341e5d681cd0e49 0x2a3a684c29b031e 0x940684d0b89f6 0x2eec0f2818e9a1b)) (q (w 0x33562a18cd483cb 0x2400780130355 0xa440ec4d0f8a86 0x344e00981a49a23) (w 0x233268ac1c3001e 0x46a68bc7b109b2 0x34665f88301008a 0xd9c1b1836f1011))) (q (q (w 0x202622885e086df 0x1cca68dc4511645 0xf4c2c64d1d943a 0xc041928d109a3f) (w 0x2441814d218606 0x3496011818e9a47 0x1562693cbd30d81 0x3462694c7250726)) (q (w 0x3043b344bf897e 0x34ae31d87c89a33 0x34b667782410b11 0x95a697c1f119c5) (w 0x74c1664d318392 0x34d60eb8ce29a67 0x31d269bc0470819 0x17f43eb4d39839a)))))))) (q (q (q (q (q (q (q (w 0x31940e68d3b8f9e 0x188269ec31d0636 0x1f3a32ac4b70caa 0x34f41664d3f8bfa) (w 0xc7418d8c6505c2 0x35062fd87d69a7b 0x34f414d8d438faa 0x1f540e787d09a7b)) (q (w 0x31ec0f38d0e9a8b 0x7d467582cc9a8f 0x7342ab855b141e 0x352619182fe99d7) (w 0x29d25a9cb5315dd 0x1daa6a5c043008e 0x1daa6a6c0c30192 0x243c0800f0026))) (q (q (w 0x243884d4f8f02 0x35464728013001e 0x354e0098009034d 0xb846aacd0f1759) (w 0x3c00480ae9aaf 0x1e8a6acc89d0026 0x80452e4d5b81c6 0x3226644874894bb)) (q (w 0x357644c83bf117d 0x2b3a6adc0f31ab5 0x243fb4d5f877e 0x1cfa6b0c00f0026) (w 0x1e3a0b7c16f02d6 0x1e5a6b1c0e901e6 0x23446b04d6581ca 0x4c00486e49ac3)))) (q (q (q (w 0x1f5a6b3c8e1001e 0xecc4864d6980b6 0xf4465b43a98752 0x17942a880930352) (w 0x11dc3fe8d1b121a 0x29d41d4837b0f72 0x11442638abb147a 0x154613283448753)) (q (w 0x130a2cfc59f0b7d 0x352c1ea858b0c56 0x85453147b988a2 0xb745d88d56996f) (w 0x312c44c4d6b8692 0x35be13383449adb 0x34b62c485cb1a59 0xbb4177803b0409))) (q (q (w 0x81614e8c3e8077 0x16ca61fcbfd187d 0x1a7439043ff87fe 0xa9e153828f0be2) (w 0x17c6536890f10c1 0xa2234ecb19132d 0x1644658472183da 0x1d40f78288921f)) (q (w 0x57c3e74a6d80f2 0xb141294b198f06 0xdc45424d7185fa 0x25ea6b9c36706ca) (w 0x34026bac31d041a 0x1792680c31909b2 0x6f45484d778536 0x35e604584b89523))))) (q (q (q (q (w 0x17f418382d30359 0x90403c4d7b8bf6 0x7146714d7d848a 0x7ec10d824d036e) (w 0xda44f780471aff 0x20a26c0c2490a62 0x1de445688bb16da 0x22dc65388549053)) (q (w 0x22d2653c63b0c7e 0x14a42c785770b0e 0x17bc29745778776 0x188c117852f8bd6) (w 0x136c35c422f8c42 0x361616c8b9c9b07 0x161c6c3c3cf1155 0x54407e89a89b13))) (q (q (w 0x1f143d080b71302 0x362e0a9816702e2 0x170c2df841f0461 0x362e6c587788463) (w 0x107c2cc4d8d82ee 0x163c6518c348b33 0x2bcc4554d8f8b7e 0x20ea579c4d309c2)) (q (w 0x2bc43d04d918536 0x54c0b381710f8a 0x208a6cac3471b27 0xa6c55e862913c2) (w 0x365e167818f15de 0x24726ccc04315b1 0x36345bf4d9b8a96 0x137c26d86c09b3b)))) (q (q (q (w 0x28be2f48a2e9b3f 0xbb411281fb19dd 0x85c5fe403b8076 0x89416680bd19de) (w 0xb4c32681d30ef2 0x265c5d582cf05b2 0x14a443787ed115e 0x1bec45a861b1166)) (q (w 0x18ec45b8d9b0a56 0x328c6bf4da19176 0x1ae26bfc63b0b12 0x17042f6856507ca) (w 0x163c30f86230b7e 0x25544ea8a151afe 0x368e35686af0d66 0xb326d2c3d50b19))) (q (q (w 0xec0e9828d18d6 0x22d44598529103a 0x366c29586fb0d12 0xec1248da28077) (w 0x22bc43686ad0d42 0x22d430d88b30a52 0x22dc6cd852b0df2 0x369e41d88bb0c76)) (q (w 0x36a630f8c3b0e75 0x193440e859b03fa 0x368416782d30c1a 0xc346d389971756) (w 0x1bec3f688af1076 0x18ec45b8d9b0a56 0x368645d85fb1172 0x2eb4411821915b1)))))) (q (q (q (q (q (w 0x2bbc14d8abd031e 0x22e46d08da79a0a 0x186c29488bb0bf6 0x12745844da1916a) (w 0x360e26f8d829613 0x328a6d5c2950fdd 0x173c12b4dad8b1e 0x19046d7c9a503a6)) (q (w 0x366c4598529103a 0x292c1764db18c36 0x1a8429485db0bae 0x175e35789d50d5a) (w 0x314c29781db0fdd 0xa5417681fb03fa 0x22bc2f485e3051a 0x14be45a85290fda))) (q (q (w 0x328c2ce82250435 0x18842c783eb0b12 0x19042da852f0c3e 0x9242eb88b91176) (w 0x1abc35089d51b62 0x22d430d85290d5a 0x366c295868b0e16 0x20ec1868d9d1076)) (q (w 0xfae6d088ad067a 0x22ec2fd8da71171 0x186c29483eb0a5f 0x18ec01d43eb916a) (w 0x1ab4350861b1b62 0xee45a85d71172 0x8bc4cd84df0b39 0x22dc31d88ad1176)))) (q (q (q (w 0x99c130825d0c96 0x1fb4457830d0076 0x1a2c3858679067a 0x27541f58d9b0a56) (w 0x27c4459403b8d5e 0x2e43e2422f9b36 0x36146c545d78ef2 0x22dc077863b115a)) (q (w 0x8bc40e82670c96 0x20ec186803b1176 0x19e41f5825b0a5e 0x1fb445788b50a56) (w 0xee30d8d9b0a52 0x322a1f5c6f90a59 0x2d22295c5eb0bde 0xb3c69945eb83aa))) (q (q (w 0x34ba345cd8d0686 0x1c2e4f889a503a6 0x366c45985291b5d 0x93400c81c69497) (w 0x72e2b681ca9693 0x10842de83a30a2d 0x34be294870a8adb 0x36a26c5cd9b1166)) (q (w 0x17ec0d682cf0c1a 0x207413382011176 0x21b441d830d1b16 0x22dc2c88d9b0fda) (w 0xb044f04d9d8076 0xa6c3f289a9175a 0x2bbc55e8d051a4a 0x22ec2fd88b91b43))))) (q (q (q (q (w 0x186c2948d9d1b16 0x300a6cec03b0aea 0xb5c61d864d0e76 0x35ec0d682cf0c1a) (w 0x300e100830d0bf6 0xd0c310815315e5 0x1a843e286ad0e62 0x2eb414682ed1346)) (q (w 0x192c15182d30bde 0x21b418682011806 0xec29487ed115e 0x19e437d863b115a) (w 0x292c40e8d9b0a5a 0x367445d85fb1172 0x368441d464b8c36 0x17ec45c8a4b0c96))) (q (q (w 0xec2ba8d9d1176 0x362a01dc5290c36 0x7ec68f464b8c6a 0xa3404d82ed1352) (w 0x338a04dc5e30bc2 0x268e0e2867983b6 0xc1c44a80250135 0x7f41be864d0d0e)) (q (w 0x7345a4855b03f6 0x178c14a87ef03b6 0x1a846c085a90c4a 0x14a43f688af12aa) (w 0x22e431b88ad1166 0x22dc325881d04ce 0x14b437d86850c6a 0xec45e88bb0bf6)))) (q (q (q (w 0x2d5a343c83b1b36 0xd144be8309060e 0x268c5a44a4b84ce 0x1a1c45a8201049a) (w 0x20ec52586ad12aa 0x22cc29487ed115e 0x22dc325881d04ce 0x14b437d86850c6a)) (q (w 0x22ec6c68d9b0bf6 0xec45e8637115a 0x2d240eb86788d0f 0x2640fd89a912aa) (w 0xbfc17e89e10d5a 0x2af414d83470c52 0x36343438d9715de 0x207437d82670d0a))) (q (q (w 0x17ec32588b90a5a 0x18d445688b71176 0x14a401d88bd0c6e 0x144201dcd9b1166) (w 0x192e6c186158c2a 0x15745fe8dad0b7d 0x156c2ab82cd004a 0x1a1e02289a88cf3)) (q (w 0x8bc0fd8b491039 0x6dc0ed81f119de 0x22cc294855719c6 0x1bec342863d0c72) (w 0x215445d85fb0a5a 0x2eb24d1cd9b0076 0x33bc579c1bd0596 0x74c40e824d03f6))))))) (q (q (q (q (q (q (w 0x22cc29489a3038a 0x22e431e86391b36 0xec42a88bb0bf6 0x338c0fa86789347) (w 0x17b430c46798aae 0x166421086b90932 0x16dc30e4b578b86 0x183c3048d830a22)) (q (w 0x26ac3898b570aca 0x1a544aa89d50e52 0x21b44d1868f0d22 0x22f431f88ad115e) (w 0x1be431e88b70c72 0x215445d85fb0a5a 0x2d222dbcd9b0076 0x8bc41d881d0402))) (q (q (w 0x76c0f881f51a12 0x14a42ab8ce30372 0x22e431e86391166 0x17ec29686fb0d0a) (w 0x366c01d88551176 0x11b42fc4685916a 0x20ec5778abd1426 0x207412681fb0402)) (q (w 0x14a434281c503a6 0x22e431c8d9b1166 0xec42a88bb0bf6 0x360c30e446d916a) (w 0x29dc2df84210c12 0x1a3c4aa89d50e26 0x21b445a859108da 0x22f431f88ad115e)))) (q (q (q (w 0x1be431e88b70c72 0x215445d85fb0a5a 0x3622236cd9b0076 0x15dc6c188951686) (w 0x108420c87c50b1e 0x1c4c2e18d8f0b7e 0x1a3c4aa861113ee 0x14bc4d185b71076)) (q (w 0x17ec29686f908da 0x366c29488af10da 0x18e445e863f115a 0x215445d863d116e) (w 0x34d44d4446d8076 0x92c1764577836e 0xa3414d883b061e 0x97c32682a3175a))) (q (q (w 0x8bc37d881d04c6 0x22bc2fd88b90a5a 0x22f46cd85290fda 0x22ec31e88b70c72) (w 0x11b412d803b10aa 0x12746c145b78d42 0xc3c2dc86210c32 0x2eb414d883b1336)) (q (w 0x97c295864d0546 0x1be437d881d04c6 0x17ec45c852d045e 0x14a43f688af10da) (w 0x22f431f88ad1b36 0x22ec31e88b70c72 0x11b412d803b10aa 0x98e2db87310e4e))))) (q (q (q (q (w 0xd542c48ca31475 0x163c2c88191116a 0xb545d6861f0ef2 0x19343a982a30552) (w 0x1bec40e825f04d2 0x183445c852d045e 0x98c16781df0bf6 0x11b412d85b70e62)) (q (w 0x18f445e88b71176 0x22bc01d88550c72 0xee6cd85290fda 0x137c26d84190781) (w 0x84c52f422f89a6 0x16d4385891c84c7 0x29dc2b6822e85ab 0x275450a89ab14de))) (q (q (w 0xd1435786b30d6a 0x17b443e422f8b22 0x187c4cd85bf03fe 0x275450a857b07c2) (w 0x1ab435786b31442 0x164418689970d3a 0x3cc6c38894861f 0x2bd461a87c500ce)) (q (w 0x15342ab88b28783 0x6ba1f0c1c50aba 0x2754174899b1b46 0x1acc50a899d0d5e) (w 0x30bc5f8868688db 0x894121846d1076 0x7ec2c6858919de 0x19e40e281d7049a)))) (q (q (q (w 0x1acc50a8ca71166 0x21bc3f688af10da 0x22ec30d881d0b6a 0x18443068a9e88db) (w 0x163c23683410adb 0x247445d881d1afe 0x186c297883b061a 0xbb403f828e88db)) (q (w 0x191c0fd89a90d32 0x163c2cd85891946 0xb4c30881d70b7e 0x1c4c1a08bab0cf2) (w 0x1a3c4aa86a30d5a 0x14bc41d830d08da 0x22ec320891d0bf6 0x16d443787ed115e))) (q (q (w 0x22d430d82d510aa 0xa3e0fd897a80ff 0x2bbc14d8ad91759 0x243c2bd883b03f6) (w 0x11b62c8861b0076 0x934182828f1075 0x18441f0861f061e 0x1c4c39885bf0c12)) (q (w 0x11b43848a210d2e 0x21b445d85fb1172 0x215401d87ed115e 0x1fc2c882d5103a) (w 0xb6449c85d680ff 0x1adc22683471156 0x19e4587871d06f6 0x178414a87ef039a)))))) (q (q (q (q (q (w 0x169c2d486250bc6 0x21bc458883b1b02 0x22b46c6891d0b6a 0x22ec2fd88b90c6e) (w 0x1fba147c9550cd2 0x18a44f08bb119d6 0x166e5d28aef0536 0xc24308870f0b3d)) (q (w 0xd141a38a4b083e 0xa3c35687130c2e 0x363445c859b1076 0x22bc45a891d0bf6) (w 0xb5440e88550fda 0x22f445d8637115a 0x19f45a4428f80fe 0x338c0ed859b8c8e))) (q (q (w 0x35ec1268595038a 0x25542da82011962 0x87a2cfc5fd1442 0x1f9417e89e10aee) (w 0x2bbc55e829b0c52 0x17ec45c859f1076 0x1fb4457886d123a 0x22ec40e85b50076)) (q (w 0x22f416a88550aea 0x15fa2bbc28f00fe 0x1a3c533859f95c6 0x191c100867d1692) (w 0x16fc6cb85951076 0x17f42fd86111172 0xb5c2098419112a 0x36344be861705a6)))) (q (q (q (w 0x22b401d87ed115e 0x1c4c35688bb0c6e 0x1fc45e828f0aee 0x1fe42a82d5103a) (w 0x1e82147c1d312dd 0xb4e18c8c0f0216 0xb5645c85fb1175 0xb542bbc5311239)) (q (w 0x16de03f88b50b4f 0x278469280b30355 0xd146ca8305059e 0x175e2a9840e8b73) (w 0x296230cc3d11235 0x183445d464788ae 0x1adc4ea89970c3e 0xc3453b871d0e2a))) (q (q (w 0x183c28b467d8b22 0x1ad450a89ab0b86 0x184c1e646858d66 0x363434283470c22) (w 0x22f431b88ad1176 0x15b4187467d8cfa 0x22ec187c30d0b22 0xec3f688af10da)) (q (w 0xe141cc89988adb 0x225420981d312ee 0x8042cf46878832 0x106444a8687103a) (w 0x15b445e8637115a 0xec41d867d0826 0x2d3c1a0456d8aea 0x1c7438a86b713aa))))) (q (q (q (w 0x187c4d983408b3f 0x167c2df86090c22 0x7ec45d897b060a 0x14dc01d85910af6) (w 0x1a142dc459f8aea 0x22b46c988bb1052 0x7ec61545b98536 0x74c12c840d0cfb)) (q (w 0x6ac0488b268d0b 0x2a64521840c8d0f 0x288c34286870d1f 0x16e42098419112a) (w 0x22f431b88ad0536 0x14dc392856d0b3e 0xec51085b70aea 0x33b22b6c07f10aa))) (q (w 0x6ba2cfc1d31536 0xc5418b88ab0f26 0x187430f82d307ca 0x18242b385650536) (w 0x29dc18785bf1076 0x1fb4457886d0b22 0x30f8076 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1425454),(15,1035923583082487945),(29,14362107990),(40,1094498417932353582),(63,8338892197197674889264),(65,58654213782778251633642296189116481565),(69,1562782060006162458),(70,121508115734677),(71,8966104026352293486731),(77,427435199235777583862147061806916050583611),(79,703177750965524787600633831443),(80,212523165492200682788326650029407069528578917757329434),(87,927821796849270862),(95,13893181639),(106,37782510927659966457446429),(115,129207784546474),(117,123615100291544634567647238),(118,122407096840658888262115334),(119,11806479223652350337056),(120,8412728729037172129949),(140,7490215850328657715346),(142,981886983952629915),(143,8412728724089973891266),(149,1058448728716075162),(152,16309330130),(183,684626314707345437),(199,133603213639846),(208,34458075442046894512341010),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,155186539809360769894013406616960666820642),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(227,1324114368224616454),(229,1085494518957334697),(231,1094503917570736158),(236,1026919683100868776),(242,8966153550553823977646),(243,101716571013289),(257,10994520702001000833034),(258,16376553619),(269,837765199746654346),(270,1053944579064430763),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422538),(278,873792346357121158),(279,1393950400318465135298120220238428231199621130),(280,33615797792288566055551687413644021402669643268130),(281,126034501461787381667807244),(284,7674638263316823408785),(305,842270998598623371),(319,596754805312387332284288794768),(327,129208119943343),(331,8043694749126906568850),(336,1089973376754548902),(339,4427745561524495081490),(342,114859759342597481028821024),(361,542282421638229936092956074045),(362,16242098262),(365,4427475311459307946008),(373,109411734719749163661615131),(377,11584965138294637936671),(391,517290347136787980402049518186486422839344),(407,73449401725068866288173190),(410,1135012671898730652),(411,131957033410728),(436,1094504467595583690),(437,14499591248083033849922),(439,1135039063264878779),(447,12027736546106405347334),(448,827042477460455760500823244872),(455,7711175920355106873370),(458,963883583378350214),(459,69521204589670402503540930),(460,7896143326083057836171),(468,8966167083895043580058),(470,8412728724089839599810),(474,1103501219409182857),(480,2620628876265392217533719875962004549560254496),(486,34155991763778153507848224),(491,981897982156300426),(492,8634062630277010899082),(493,1053962173263995018),(494,309514329630174497402702397472),(496,1017931170577039399),(500,309514329630138468605683433504),(501,222109000056931),(511,1135039063398908045),(531,5132051339313612288740894896095426),(534,111611168940171),(543,1067481219825541326),(547,1058466873409249419),(551,3394610782210772688922),(556,981902380739747986),(557,599229175598864247485581377675),(558,1089990970819895442),(559,1089990970954113170),(566,7342833983693201965984685008535599),(574,9335146994218279608473),(587,1008923974476701785),(594,72846525446946367144100034),(599,8412728726838417309849),(607,547230857286301562250231775387),(632,8412710713539151020189),(634,9335079445721964413122),(643,1135030266232520860),(644,12987016787981636993041),(652,2535581007247682056356713288040480),(661,2535600817310809674953263623241762),(662,194621209362531),(663,9298217483321222848598),(665,132505044304017),(666,16242229475),(667,16242262243),(680,11806208974138395328529),(692,13282196222757367775272),(694,15237974480765047193648),(696,131957033582792),(697,131957033337000),(699,133606435217622),(716,13577366650333038387277),(717,50180425894263872336332128754988285986),(718,13429734148749316948012),(719,8671010152822389203078),(723,129207851728982),(726,1135039063399416012),(727,1135039063399415980),(728,1080994218401956011),(729,1135039063399170220),(731,7896071216805664440368),(747,1040456322452676775),(757,1040455772629491847),(760,8855301942176215605295),(761,8634067138824709456076),(763,123155503587415),(764,138554908508340),(771,1837534626316075094),(778,7708187196958688130282974519984208),(779,1020099166546597742856454406176),(780,120410416423051),(792,9039899997201130422428),(801,972895731106570441),(802,14647012050793696149510),(803,1094495670428459155),(804,14942159955973048975366),(805,4516418190388738427976336524643383838119624770),(806,15089887040847405711394),(807,3023169),(808,3514655),(809,3547451),(810,7708172377343631389729685710012442),(811,3318029),(814,3449113),(815,3514649),(816,3547417),(818,3416349),(819,873792347162427530),(820,3383583),(824,12349390899),(825,3547423),(826,2150183021712667094620374800023562),(827,15034138720),(828,7464521016395587014586237434339376),(829,68917073748282960456048834),(830,1630414677014831202),(831,1094503917571096746),(832,3219811),(836,3350827),(837,6490943066150783559806292129751100),(838,1445681871819456550),(839,936862534497353867),(841,3481903),(843,3547439),(845,15237492523033526919179),(847,102815075917963),(848,3383611),(849,3416379),(852,309519165923766777377276010522),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,1058466323049865370),(862,80273610948709),(863,711649014735487006),(864,15052993570294320398402),(866,1950108670390173727),(867,1080957378721488945),(868,109962371203209),(870,3481935),(871,3514703),(872,282280555275775397087943393298),(873,127008761258119),(874,1139544311555875029),(875,3383639),(877,37782916774058281973399612),(878,2842911),(880,3514715),(882,1035908187906162790),(886,8966185102140568354862),(887,1089951383434608754),(889,1080944184179867760),(890,702641815480746012),(891,80273610948728),(895,2434149150677748454006948261855266),(896,2974017),(897,2973999),(898,1562807901146923050),(901,131956899332271),(904,1053922586415644778),(907,14631510227),(908,32342381650910976496189482),(911,297140974714950986839901093940),(912,8855301948225745174700),(913,125903880405126),(914,15705358563),(917,16443482301),(918,1013430327111753930),(919,69823509818040105039192202),(921,129206576603275),(922,1418702609883955260),(926,133056142303399),(930,123709353738286),(931,34156139337730741036646417),(935,11806208973589243494429),(949,684627416971264024),(987,1053937981860438171),(988,9335147005213799014539),(1005,1085496717980950733),(1006,138554908508345),(1008,837749804301860922),(1009,864771402066083904),(1011,109411771653769707727052827),(1013,102816149790859),(1015,963869287847886934),(1017,981864992377716826),(1019,1008886590141939808),(1021,34156139261156903793066016),(1022,133605831188693),(1024,133605831123122),(1026,4612172457219889520669),(1028,1099011914909573335),(1029,34155991763778151360233489),(1031,87971601817739),(1032,1135006073687965820),(1033,932353985255563403),(1036,12765561280206010277917),(1037,73451099037217024275710150),(1040,1103513866007642316),(1041,14161338506),(1042,1085496716369977514),(1043,2434178864865468816020628893401122),(1045,1085494518219399313),(1073,133055269830720),(1081,3121499),(1085,15235014794),(1090,601711705396749296539289641154),(1093,9298240006267967611082),(1125,1058470721632542810),(1158,1094495120471548102),(1159,109412398870107956040917039),(1160,12322934001327489499206),(1161,131956831363184),(1162,16108011632),(1163,1026942225639678146),(1164,1139545412208287850),(1165,13893189833),(1166,1884374),(1167,2892063),(1168,133603280773259),(1169,12885614656),(1170,1035914785378320431),(1171,15436791929),(1172,2629919),(1173,176473763995674),(1174,27505460738705563528200223),(1175,1950155949793017888),(1176,1035951069798907993),(1177,1080987066072694873),(1178,37783211921949166198521888),(1179,2398346971950310744090),(1180,1288079525166710815),(1181,86446239720618523519361089),(1182,126454038732824),(1183,126458870571104),(1184,15436873824),(1185,129206509478033),(1186,1292568830941724704),(1187,103366643826715),(1188,8412670175645416308881),(1189,1008925627771396248),(1190,8855473062466563088465),(1191,1094503917638443206),(1192,1026942225236975816),(1193,8412692696941886718105),(1194,3383599),(1195,8855148803293056737310),(1196,102816082608267),(1197,2028448957264014187371642338213922),(1198,16107044967),(1199,8855477612254001168582),(1200,1058466873409683663),(1201,118211393175687),(1202,1094495670428688586),(1203,8412692695292820635842),(1204,68916594069877852527411339),(1205,15704342615),(1206,126456723087424),(1207,129205167055014),(1208,113813212455110),(1209,87421711761553),(1210,139104530219189),(1211,13893156945),(1212,3023151),(1213,133603280773290),(1214,11806425149669892284448),(1215,8855419025868775497821),(1216,10738720915),(1217,15436562490),(1218,16107044951),(1219,15033172055),(1220,14362722350),(1221,120410416398475),(1222,127006882021545),(1223,1008911880251637793),(1224,1044962120431952007),(1225,8965991420966902775942),(1226,571997214079711165617330774162),(1227,11806479192865622130736),(1228,1053944579131490442),(1229,14020088512500382261301),(1230,13577348635934796931113),(1231,9298253504421391925426),(1232,1445688469694529562),(1234,127558852821167),(1235,37782916796570231252451357),(1236,963850593868234838),(1237,3514721),(1238,2892097),(1239,14020088505352482938909),(1240,3579082725447983947802),(1241,3121473),(1242,3383643),(1243,2892123),(1244,1711489362825216060),(1245,1292566082363932698),(1246,29319845686888028321480733),(1247,1134987379708313724),(1248,1040449725382910154),(1249,3121455),(1250,878304192523108507),(1251,14765744323),(1252,1414228693312036890),(1253,16912449623),(1254,16913186940),(1255,96768768712843),(1256,9335079443522806939842),(1257,2892119),(1258,3416445),(1259,14362820666),(1260,10603913246),(1261,14362591262),(1262,990912328437547147),(1263,16309330098),(1264,103366643826827),(1265,29319845722916825407553568),(1266,1058448728581857446),(1267,1062978718233223343),(1268,16241918016),(1269,13892198475),(1270,2535581007247682056356711945732113),(1271,1094504467595583658),(1272,15503589551),(1273,3383631),(1274,29319698112943136233275424),(1275,3416411),(1276,1094503917571162290),(1277,127008023118031),(1278,11812593707),(1279,1035945575462789254),(1280,1876182),(1281,990912328639307915),(1282,127558852591791),(1283,15503581354),(1284,1134992872366907451),(1285,8486340029205837258813),(1286,4237577169922119083631047376055497164277121058),(1287,15503745190),(1288,8486340030308973068315),(1290,3481969),(1291,1058460275534569670),(1292,1135030266030686301),(1293,129206173802669),(1294,1135039063399211180),(1295,1080987070167130256),(1296,3383659),(1297,127007553347719),(1298,7969961822627082592394),(1299,11806208971939372072977),(1300,11745411121),(1301,6494024117452704669832),(1302,3121515),(1303,133605830336563),(1304,102816753819802),(1305,1134993975368638494),(1306,1035945575932575878),(1307,37783101309053563100954672),(1308,13960339591),(1310,14698438810),(1311,9298167940976341516444),(1312,837765196256469035),(1314,8892357580805304344770),(1315,129206509420683),(1316,129207784136843),(1318,129207314800838),(1319,1139543212648317098),(1320,129205167063215),(1321,76472970792326687528386754),(1322,1008885487811026975),(1323,1008893187614048303),(1325,3481963),(1326,32644945066126123295170586),(1328,12685009069),(1329,11745444009),(1330,13355929156954310008879),(1331,3416427),(1332,7121204408759574691976),(1333,132505044328646),(1334,594274090083935937877033230476),(1335,14020088508102268911676),(1336,127007553347785),(1337,1103487474238554264),(1338,1094495120404332698),(1339,13577366650333239574576),(1340,127008023109834),(1341,1058469622188712090),(1342,68917073748282960992985282),(1343,8633945524040638021806),(1344,1058469622188753101),(1345,7084252354570109820987),(1346,1135040711928479954),(1347,96768768565387),(1348,123709890486426),(1349,8855301946026721869968),(1350,927847080649941009),(1351,8412728726839155589314),(1352,105565532823704),(1353,127007486197895),(1354,8412728729038447247554),(1355,123709085180058),(1356,114363102093451),(1357,129204361674891),(1358,1695939),(1360,120407261962379),(1361,11946737721),(1362,133603213525146),(1363,123705729695889),(1364,7822338328240803946633),(1365,113812742299787),(1366,309519165923789295375412863002),(1367,134156726722611),(1368,1094498968963555482),(1369,68915893012521213693763723),(1370,1292586425544015904),(1371,3579082729846030458906),(1372,1058448728715903115),(1373,120410617782426),(1374,133605831098555),(1375,8892357580805170086082),(1376,1562799102436311071),(1377,127007620407462),(1378,70730278001252019864174786),(1379,11806479192865420607517),(1380,986391685037965471),(1381,13356005721448725102666),(1382,109412682498185),(1383,3394610777814538125343),(1384,104576031414278396255133725),(1385,29319845722916825407619104),(1386,32342381650910976496230442),(1387,2398346976348357255194),(1388,134702725243050),(1389,3579064711049474465818),(1390,1288061931168718877),(1391,309519165923712737481087778833),(1392,1013413832088191132),(1393,13960339531),(1394,1562802403186245664),(1395,29319808829438021958082586),(1396,34458075442046894512341019),(1397,4464548965583463874585),(1398,13577348635934797078569),(1399,134156727894203),(1400,102815075917981),(1401,1135040711928160423),(1402,37781330205425513064038426),(1403,13577312604388260962352),(1404,37782289463144991978422303),(1405,936836693155217457),(1406,238046415151130),(1407,13577312604388730871887),(1408,1058466323519676623),(1409,1094503914617913483),(1410,73450914556265487358607560),(1411,132506655146153),(1412,12987052816778052313120),(1413,12987052816778924392473),(1414,1035925232752582790),(1415,127008761258150),(1416,9298262521516385517742),(1417,8671010157771131052167),(1418,29319808829428677921341469),(1419,11806208973589042167833),(1420,8486213926217247629345),(1421,1585381974309830688),(1422,122105197422654854925770786),(1423,10671570977),(1424,8670987639222433071242),(1425,118761685926023),(1426,8302025743848535433361),(1428,1094477525197996179),(1429,1855536378965262368),(1430,1035929081311772840),(1431,8412701705241055789210),(1432,127558852821161),(1433,76171292811814382176207058),(1434,1562802403186180128),(1435,851283146058317978),(1436,8929264583050610270409),(1437,106114818842790),(1438,29319845722916825340444701),(1439,129758143275051),(1440,37783396483989137116569680),(1441,12765561280205473407007),(1442,70126220951341723301773506),(1443,1040455773166657702),(1444,91284746525813397331984424),(1445,1950162546862784544),(1446,102816485294234),(1447,14020088512500382269497),(1448,1008925627972747464),(1449,8966135536155113177242),(1450,8265109735504090824902),(1452,133604756594787),(1453,127006881423459),(1454,1085496717980852429),(1455,133605831155925),(1456,1040450275608510665),(1457,986403780672577675),(1458,309519165923766794971811274812),(1459,127008761307271),(1460,569520428081687583222958457026),(1461,5829855740962542395422),(1462,123159664853081),(1463,11806479192865622130720),(1464,990912328638898323),(1465,76171292834334579537576138),(1466,1040450275608510671),(1467,76171182131347190535807180),(1468,2271899778577775247328590166507564),(1469,990912328102273183),(1470,1715924790516842528),(1471,11806479192865622065184),(1472,1878069771875745852),(1473,13577744959299411337320),(1474,120960977616923),(1475,120960976511003),(1476,34155991687204313848217632),(1477,12765709898993713274909),(1478,29319845722916825407553565),(1479,12765628834750780817487),(1480,1094504467595583531),(1481,1932097572630626384),(1482,12064490416065755627530),(1483,9335079443521531822237),(1484,14020088512500382531669),(1485,138554908508349),(1486,11806353092076122865689),(1487,8377170021389043374715695199281226),(1488,132502896590993),(1489,601710194387062244390360170690),(1491,846779545692643467),(1492,777500098112323837167787278395),(1493,96718677800186443045756969),(1494,1135040711928217778),(1495,515043509127709528072547041414),(1496,1094503914685292717),(1497,1094498968963268755),(1498,8412701699742960730266),(1499,133603280773274),(1500,111225787599529900205940815),(1501,8966153550553823953064),(1502,13097638680886774136866),(1503,129207314809039),(1504,1044962122311327951),(1505,1094495670428213395),(1506,1103511116020621519),(1507,1094503917571219669),(1508,981904030141407378),(1509,68916852301775236653883546),(1510,127558852665479),(1511,8597223195222067519686),(1512,8265136760399987286172),(1513,123616834470152191827386402),(1514,34458075464564892649193490),(1515,8634058125577939419274),(1516,1058472920455176331),(1517,1040450275608486035),(1518,8855477612254001307846),(1519,8744783628215627874498),(1520,132502896558225),(1521,123705729720474),(1522,123707608785053),(1523,8634058125027915120778),(1524,29319845736440270149992480),(1525,71032730812578761746538634),(1526,1094478076094660755),(1527,7674741838960152158348),(1529,94905289007702009469853725),(1530,69823878752919380542677186),(1531,139098825031710),(1532,8707921672962785788108),(1533,19647258443765338347929626),(1534,106664641511558),(1535,1053962173465280650),(1536,1053944579131490459),(1538,1094498968963571890),(1539,1094498968963571893),(1540,11745443889),(1541,1053944579131261063),(1542,8412701699742423531659),(1544,873794544776331398),(1545,8043465016613079097377),(1546,11142315338119512449062),(1547,11806208973588706598929),(1548,67707557569739948162424879),(1549,1040450824424702118),(1550,1040455773166624934),(1551,69823878766432928203858114),(1552,129206508937297),(1553,8855446083207178027152),(1554,1950085030084952102),(1555,125908511481958),(1556,111225787599529898594918417),(1558,1044962121573064870),(1560,96718677547955175890878481),(1561,1139531115805270173),(1562,10671439958),(1563,127008760971399),(1564,869297544366399642),(1565,130873008645351149733797930),(1566,873799493921005706),(1567,9003105589342206247046),(1568,132505044328583),(1569,123708951314577),(1570,927843788424085562),(1571,113260302041135),(1572,9298212923638247186507),(1573,1008893184392683567),(1574,9039999092335716810899),(1575,7600896314770914394139),(1576,12987070831177165439005),(1577,1085496717980573866),(1578,113261375897744),(1579,864777995175854127),(1580,927847086958313519),(1581,69521647212432485109850214),(1582,564559297937638673671957897362),(1583,837768498281513018),(1584,986391134678106271),(1585,1026919682899566764),(1586,810742502202261534),(1587,864790096045736000),(1588,58035339234529919429312576),(1589,1135040711928258738),(1590,12416573609),(1591,132504036835392),(1592,7084391984856363483200),(1593,102816082665626),(1594,8523413693231168536710),(1595,1094503917571063974),(1596,1094503917638443174),(1597,102816753819818),(1598,995415378779332754),(1599,1080977166776803345),(1600,1135026963334570077),(1601,11812593799),(1602,702645111263797276),(1603,981868288160776281),(1604,927843787483856943),(1605,282281160255261575416230772770),(1606,12322906976431257542726),(1607,981897978128842799),(1608,309519165923789311318398599185),(1609,127005338452103),(1610,1058470170803527855),(1611,1135028616763613340),(1612,8633787863964255625246),(1613,36574175493945280184918033),(1614,127005405601927),(1615,8412728724089973784721),(1616,1085496717980590253),(1617,129758144512139),(1618,12987016787981905813536),(1620,73450656274812013314064562),(1621,12765628834750780792858),(1622,990912328639144093),(1623,131957033476264),(1624,13355929156955920621615),(1625,8043492053604476100638),(1626,1094503917571219657),(1627,129205167055017),(1628,7121294485151041167390),(1629,129204428857483),(1630,1058472916629209118),(1631,65894353330339971014918343),(1632,129203220455454),(1633,15637799081),(1634,70730646931632093517660294),(1635,7158183480145334190214),(1636,9298167934925336166493),(1637,918845935957803149),(1638,71032066680241516312887467),(1639,8670996655768946098330),(1640,1932097572630626336),(1641,9298086833846011830353),(1642,8375691105908857102508),(1643,37782916841612276182507549),(1644,5111771392894694571468327620935828),(1645,8671001163217602461900),(1646,13023964328121953124412),(1647,8486466158037581258886),(1648,7084252339176946802713),(1649,1080990919329906854),(1650,1135033558256984169),(1651,8707921672960638042284),(1652,106664373248138),(1655,9298240006267967209642),(1656,68915929865478614002499718),(1657,1026919682631073912),(1658,98967590600824),(1659,1058472370632253579),(1660,12765628834200420999194),(1661,13355924648408021327914),(1662,9298023757610624966720),(1663,981871590655615114),(1664,37783211917454912755327005),(1665,103366643826835),(1666,1135040711928275129),(1667,76171292807282741646532775),(1668,76171292807286590339973289),(1669,68917073748281861346967709),(1670,963879732268695698),(1671,124806650757288),(1672,1026923531391565992),(1673,564559297457987292910505246854),(1674,8412526040113757872262),(1675,981870489063325789),(1676,118208103432216),(1677,1094495120471548039),(1678,76171182140359336787280011),(1680,8412557564211637756058),(1681,102816283967635),(1682,133603213639815),(1683,18777373889419200718953653516160606242),(1684,8634121186418619629703),(1685,132501755133982),(1686,1135036313881682090),(1687,131956898914403),(1688,11812593833),(1689,127005942497455),(1691,114363102224523),(1692,8523413693231168561286),(1693,15436333086),(1694,869298644481982494),(1695,126454441386014),(1696,10604142622),(1697,16241639454),(1698,1040418382992457758),(1699,8375664084311025746090),(1700,1139513522210095258),(1701,1094495120404078731),(1702,87421376086040),(1703,810742502202212376),(1704,1053941280395296874),(1705,68915929865476964667949194),(1706,9298253486827058331816),(1707,76171292622637905837703340),(1708,927840490828922958),(1709,981870484633411611),(1710,8265123242997524987979),(1711,32342160285471893740584991),(1712,1008905284121591904),(1713,711654509138894875),(1714,6862891406993494630427),(1715,1035926881885814886),(1716,86869472043025),(1717,76171292811793488703594674),(1718,1008919576832639023),(1719,11806425149670160719904),(1720,6936818046561747853482),(1721,16913424579),(1722,1094480824873885835),(1723,134156727763131),(1724,27808651491857247890653210),(1725,2454436501159933558788927737159714),(1726,1067467472507240593),(1728,6125889411706154261399130761199663),(1729,122408351372412926619615298),(1730,11806461196059701379097),(1734,963823652343128097),(1736,1094492369208393786),(1740,1103484725190942859),(1741,1753191),(1743,123315045737123898500644930),(1746,1058470171944239243),(1747,1135040712532574395),(1749,8966081488560934158422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc0d585dd1405 0x13343d088ab1786 0x288c2c784dd099e 0x22542df82310a26) (w 0xaa416b86110c26 0x104c2108419060a 0x363430b8345068e 0xc3c45e8637115a)) (q (w 0x15d429b87251176 0x1b9c38987310b6e 0x21b403f856d0d5a 0x1fe42a87ed115e) (w 0x1e82187c58f1721 0x134c27088ab1786 0x169c3854315899a 0x20742da88b5123a))) (q (q (w 0xf9642a807f04ce 0x1c2a26ec1d51351 0x1fc133881d0b6a 0x1c922b3c91d10aa) (w 0x207412d856713e2 0x15d442a807f04ce 0x40c3d0407f87ca 0xf96182831905fe)) (q (w 0xb322b3c4d30a29 0xd3c13b82711b56 0x17ec0e988b904ae 0x15b603f88bb123a) (w 0x6045e783b700f5 0xdf43e2855512be 0x16d4458891100ce 0x1e822dbc63f115a)))) (q (q (q (w 0xc1418f8a6f09c2 0xa740de8bac8b73 0x27bc65189a90436 0xfc414e8ca88d0b) (w 0x1ccc1c28b211352 0x10642ae8895129e 0x163c2e085bf0826 0x22c433c81d70d0a)) (q (w 0x33321f8c5b510de 0x338a33cccef143a 0x6dc5d686878596 0x31d233cc679037a) (w 0x16da348c55b004a 0x1d4c2c683bb1a5a 0x714126805f03f6 0x360433c88950d22))) (q (q (w 0x1c74389869713e6 0x18fc45685b507e2 0x22e448e856d103a 0x169c29788bb0bf6) (w 0x15521f8c07f0c72 0x1a145118391179e 0x1f233cc8b10cf2 0xeec12289f502a6)) (q (w 0xe941d58b730b66 0x253c582837d06e6 0x2d1203ec55d0c1e 0x2dcc1b983ab8ae6) (w 0x1c4c4f985b70776 0x1a142c7807d15fe 0x1a4420c81d7039a 0x9a43a98679112a))))) (q (q (q (q (w 0x169c29783f104b6 0x22b431c85b510de 0x24742b6881d0c7e 0x1fc45d85fb1172) (w 0x8044bd883a80fb 0x187c126830503f6 0x16442df860907c2 0x1cc438987090d2e)) (q (w 0x1f445a846d1442 0x207445d85fb1172 0x1fc31c88bd0ada 0x1ae46c18b9887c3) (w 0x1c4c2de85990842 0x159432543f18e62 0xfc639883f10b76 0xa8c4cd8d911759))) (q (q (w 0xf8412f83f1035e 0x26ac3898731133a 0x21b423687071442 0x18fc45687ed115e) (w 0x17ec45c856d103a 0x1f445a85911176 0xf8603f8639117a 0x2d2430e8d830d05)) (q (w 0x1c2451086970e62 0x11b62c8890f0402 0xd3c6ab823912f5 0x18e40c7834906a2) (w 0x29fc11cc5d70536 0x1d4c236883b0536 0x10642118609112a 0x29dc2df84130842)))) (q (q (q (w 0xec457886d133a 0x15b440e863f115a 0x17ec45c85fd123a 0x1f445a85911176) (w 0xf8403f8639117a 0x7ec2dc897a88db 0x2754487857b1076 0xec38987151442)) (q (w 0x22f42c8863f115a 0x266c0d745658c72 0x28844d5873107e2 0x97c2c8890f0e0e) (w 0x2254209823887e3 0x18fc4568bb90b7a 0x159431c88bd0b22 0xa6c53f881d116a))) (q (q (w 0x278404889a88473 0x15641a4802505fe 0x18722ccc29b031e 0x7ec18a857b145a) (w 0xc746ba897b1352 0x16640eb81cd0fde 0x29fc11c855d0c12 0x1d4c1f8883b0536)) (q (w 0x15944ce846d04d2 0x1f445a859107c2 0x207448e85fb1172 0x22b445e88bb0ada) (w 0x21b403f863f0c72 0x1f601d87ed115e 0x1f6c589838b06f5 0x134c18a88ab1352)))))) (q (q (q (q (q (w 0x20042f185e90c42 0x328c0fd82ed051a 0x21bc45889ef0b0e 0x2154186863b115a) (w 0x22dc31a88bd0c7a 0xc5426e407f80fa 0x17143118cbb0aae 0x22b403f858f0b96)) (q (w 0x18f442a830d0c76 0x1f445b8635117a 0x127436884b480ff 0x134c07a83e70932) (w 0x22ac57a83e907ba 0x16241dd83cf03f6 0x22b4457858f0b0e 0x1ab44da88bb0c76))) (q (q (w 0x215431a88bd16fe 0x8e603e88b70c7a 0x22ac2268c4106f5 0x17a426985e10136) (w 0x26a204dc61f0c46 0x2afa1c5c86f187e 0x275404d43e1889a 0x8e435686af0d42)) (q (w 0x22b443788b116fe 0x215418685d50c76 0x2d7431a88bd0c7a 0x22b46c6807d116e) (w 0x22dc31e88550c76 0x34dc1c5409b80fa 0x188428a85e90826 0x363431a88bd061a)))) (q (q (q (w 0x18f442a863b115a 0x22ac4ee89a88473 0x8e426684d3062a 0x18d445e863b115a) (w 0x7544cc423981c2 0x8e4178438b800a 0x18f442a830d03f6 0x1f445b8635117a)) (q (w 0x74c16786708473 0xf3c1f0896087cf 0x22c426684d31156 0x22f431d88ad10de) (w 0x320c4d443e18c6a 0xf8457587790166 0x96c45d88b51976 0x22b431a88bd061a))) (q (q (w 0x22dc31e88550c76 0x8e412a43e980fa 0x1a844ea807e8473 0x1fe29886ad0d5e) (w 0x21bc4c983e51351 0x18f442a8635117a 0x11b612d8a5087cb 0x2efa24cc3d11045)) (q (w 0x182c310449d886a 0x314c00744dd93c6 0x1b4c0fd8d391352 0xa3414a837b05da) (w 0x22c45d485e3089a 0x1a8448e809b10de 0x22e418a84cd0d5a 0x134c45587db0bf6))))) (q (q (q (q (w 0x2dfc35789d509ba 0x22ec6c6852f1076 0x18ec456863d10aa 0x22dc2d38635117a) (w 0x7f41e0456580fa 0x163c2ce83691946 0x1c342b285e90c3e 0x2c2426e84df1b06)) (q (w 0x22544ea89ab103a 0x26c35786b500fe 0x22f4457886d16fe 0x18ec4568d8d123a) (w 0x17ec45c863d10aa 0x169c297883b1176 0x1f445b8635116a 0x17141e78b448137))) (q (q (w 0x16242c688ab0736 0x2c740fd84d31b06 0x26ac40e82ed0a26 0x1ab435a807f0d42) (w 0x182c2f18343051a 0x21b42f4860d0bde 0x22f443787ed115e 0x18ec4568d8d123a)) (q (w 0x17ec45c863d10aa 0x169c297883b1176 0x1f445b8635116a 0x2cc3bc41fd8136) (w 0x1ccc4d483e115d6 0x9943a984351446 0x18ec45683e9103a 0x22e448e863d10aa)))) (q (q (q (w 0x14bc41d88bb0bf6 0x22dc31a88b50b4e 0x1a2a1e0c09b00fa 0x72c03f87ef052a) (w 0x215431d88ad1942 0x17ec45c891d0c7a 0x169c297883b1176 0x1fe03e88b70c6a)) (q (w 0x24d439c861319a1 0x2c245bc41cb8c42 0x1ad44ea89ab0c3e 0x17145a243e18d5e) (w 0x360c05e839b0d0a 0x36140778779163a 0x72c26f84db07c2 0x225403f881d04ba))) (q (q (w 0x14bc04d81fd0782 0x22bc43688b50b4e 0x18d445e886f0fda 0x18ec4568d8d123a) (w 0x17ec45c863d10aa 0x1fe03e88b71176 0x174c04dc3d10819 0x24741c582391352)) (q (w 0x22dc45d85fb1172 0x7f641d857500fa 0x8e648e81d31331 0xeec1be841b0809) (w 0xa0426485590ea6 0x8e412b81090b9e 0x24740e981fd112a 0x22e418a84cd0aea))))))) (q (q (q (q (q (q (w 0x134c45588bb0bf6 0x18ec45684e10f42 0x1f445b8635117a 0xbb416b8ae883fb) (w 0x8040d6859715ea 0x7f440e8cb11af6 0x1fb4457886d1076 0x1fc2fd85fd0076)) (q (w 0x1ab451089f30d42 0x275426e86b51356 0x22ec6c683450d5e 0x18d445e863d10aa) (w 0x1f445b863b115a 0xc0c33e84c883fb 0x1e840fe829b0216 0x133426984e11156))) (q (q (w 0x1abc51089d509ba 0x22f401d83450d5a 0x18ec4568d8d0c6a 0x17ec45c863d10aa) (w 0x1fc03e88b71176 0x18343058ad283fb 0x27c448e41cb8396 0x15fa11cc1fd04b6)) (q (w 0x1a8451082f1170e 0x104c04d88948717 0x2f428b8b091352 0x1de40d786131b06) (w 0x1b9c6c280ef0686 0x974100838b0d5a 0x20ec11c881d04c2 0xec3f688af10da)))) (q (q (q (w 0xc5426681fd00fe 0x134c45585fb1172 0x215445d8d8d0396 0x22f431d88ad0c7a) (w 0xee03e88b70c6a 0x11c10f899504ad 0xc0c26482370642 0xec14d810b05fe)) (q (w 0x138418a88ab0f42 0x96c0e584cd09a6 0x22c403f857503fa 0x247431a88bd10de) (w 0x215431d88ad1b1a 0x22ec2fd88b90c7a 0x2ad201dc07d116e 0x1f1405e814d092e))) (q (q (w 0x38407f83e509a6 0xb4c17f89e11156 0xc6441d87a10536 0x22e401d8305061a) (w 0x215445d85fb1b1a 0x18d431e88ad117a 0xee03e88b70c76 0x1f654882131a8d)) (q (w 0x1fe2f3880108b1 0x3be4ea89f70ca9 0x5320fec4230acd 0x38c17786a70ca2) (w 0x134c4d842398626 0x1194368426181e6 0xc5626a881885a7 0xf0648d8c230819))))) (q (q (q (q (w 0x1d4a1f0c0671129 0x7403943e580b6 0xfa60c88354803b 0x101626980f301dd) (w 0x31d2232c1fb140d 0x10c5da44dd8a62 0x2724202452f8b1a 0xefc5a1440581e6)) (q (w 0x8d4120858a8acb 0x1a6c117857c8acf 0x1ab451082010b22 0x8be1868267068a) (w 0xbb2153c089054d 0x2145ea456d8402 0x24e2042c2f105da 0x167635685998cd2))) (q (q (w 0x16fa2d3c1f51661 0xae416645b78c22 0xa745d942b5856a 0x16ee1df8a648b73) (w 0x15f22dec1c90541 0x180c48445c595c6 0x134c46645cb8bfe 0x17442945d79216)) (q (w 0x84c5d345ef8f7a 0xc0c11b833a8c97 0x19c3cf465585fe 0xe00186588ce3) (w 0x113a32cc2570035 0x241a227cab70902 0x134c31044818846 0x16ae2d5858a8cf3)))) (q (q (q (w 0x1e3a33ec27304a9 0x83c2d5468580ce 0x1d4420c875c841f 0x1743af468b98fe) (w 0x1a660728ab68d23 0x1d8234dc067114d 0x106c44b469d80b6 0x1c36289851709a6)) (q (w 0x1f62387ca8d0e95 0x34c238ac8a900ce 0x3c6a9472784f2 0x16c3af47298386) (w 0x1ef402d874a8ebf 0x4c007811a8f27 0xc9c1918d608237 0x1a6626a86988f8b))) (q (q (w 0x1f4a3f2c13111d5 0x19c3eb47ed80ce 0x20a61338af6903b 0x1d5243ec1a50599) (w 0x1f62457c76309a6 0x13340a248b19966 0x1eb407288c89167 0x23ae4d6897c9177)) (q (w 0x16c3aa4995994a 0x26a6079844e9347 0x1eea4fac05b115d 0x1d22509c83900ce) (w 0x7341504a3b80b6 0xd1412582f08543 0x63a521c6b50d4e 0x28542df4a4b839a)))))) (q (q (q (q (q (w 0x297e20989b094b3 0x3522532c0530285 0x2ba546c00f1a22 0x76254fc117022a) (w 0xbc03a42b7856e 0x2afe02a813e956f 0x4fa198c33114c9 0x4140574a658152)) (q (w 0x6a443e4ad38212 0x2b8e26989a890fb 0x1ca574c8cd1216 0x290447f4af7809a) (w 0x2c4e2fd88a495ff 0x2c7608381030fed 0x21c322866301f1 0x5c40bc8740810f))) (q (q (w 0xb562e582d481f3 0x23ea322c0b30d7d 0x1644451466389a6 0xc846ac4b279142) (w 0x32944824b318f3e 0x2400986f2968b 0x221c4ad4b49801e 0x7a5abc80711ce)) (q (w 0x134c463401f83d2 0xd8c5904b799202 0x19225c3c3670022 0x92c2bf464981ee) (w 0x192607a86488497 0x1e625c8c3731035 0x8041794b9982b6 0x8043828b4285e7)))) (q (q (q (w 0x2e9608387e28e0b 0x1f4211ac2350e51 0x80447f4ba780ce 0x1fb44514bb39096) (w 0x2f3e0ec807e8fdb 0x242c3d88bf31199 0x10025eac84b11fe 0x2b72035c06f00d6)) (q (w 0x17fc453406f82b6 0xd8c1ea81b08803 0x1b844fa8b4297e3 0x59c0b087709807) (w 0x59c0bb8766981f 0x30ae02d873e9847 0x2f3e0098d0f179d 0x4c00780090fe5))) (q (q (w 0x1cfc1418d4e8027 0x1ec2617c16502c2 0x22aa620c8cd0d32 0x31042ff87a10d32) (w 0x5840ad876498ff 0x1d9c0b5878e9943 0x24c6864ca79942 0x2d264748b489953)) (q (w 0x32ce3bb84a1114d 0x212a009c8c30025 0x128439f4ccd8942 0x1454659841b0ec2) (w 0x5d43a04ceb8a26 0xda20b7c16f0eca 0x275a676c67f0476 0x2ba623f85ff15d2))))) (q (q (q (q (w 0x34363c684a11215 0x1ec2666cccd0edd 0x17fc4e68d1f89c2 0x13844544d3588fe) (w 0x134c6694d498f3e 0x3432669c5170a26 0x242a6a9cceb09a6 0x354c6694d1f9a3e)) (q (w 0x1fbe2ff87ee99a7 0x354e16a8a4b1239 0x145465984191265 0x1d9a6b0c50f0a26) (w 0x1cfa6bdc16502ea 0x35fe6bd874302c2 0x23fa200c4011129 0x22563b0890513da))) (q (q (w 0x360645e860511f5 0x22ae46685ff1155 0x360e3d885ff0f41 0x17fc3d08bf31169) (w 0x22ac4e689d717aa 0x36161628ce297e7 0x361e3bb816b0f3d 0x10644c2c985116d)) (q (w 0x2fcc35389ab0a22 0x143c50c891d13de 0x22a459386229b13 0x50c23c80ac9b17) (w 0x2ad449c4d8d827a 0x2c0c3924ab589a6 0x10042ff881c9b1f 0x75c068481d88fe)))) (q (q (q (w 0xd526c8cb2d059a 0x1d846c9c18b0506 0x33d419689050846 0xb545e18d91052a) (w 0x17fc069847f0492 0x3656266863d1a6a 0x14fc4718cb11081 0x1b0c340836b0a5a)) (q (w 0x6fc1bd839b06fe 0x36441ac829519ea 0x110c22b844d0906 0x132426383cf0786) (w 0x100c23f8249138e 0xb5430285ff0c06 0x11fc0a680e100c2 0x288423f89db01a6))) (q (q (w 0x1bc437386730dae 0x136c2668d950a2e 0x1bda1b5c81d09be 0x288c0a1837f9532) (w 0x104c211876100a6 0x50404e80d889b7 0x2b6c37880e10cc2 0xd4448284db0a2e)) (q (w 0x33cc5e1832d0c7a 0xb544ed8d351402 0x133423f85ff123a 0xdac26dc2dd059e) (w 0x5844ec436b903a 0x2b2c47f436b86d6 0x1bec1dd83cf0a5a 0x203448280eb176a)))))))) (q (q (q (q (q (q (q (w 0x28f44eb8a01111a 0x17fc302863d01c2 0x534030847f0c06 0x1b9c51086f10ce6) (w 0x276440e836b0a26 0x71460a87d086d7 0xa5459682cd039e 0x5844ed453f8492)) (q (w 0x2ba44e5847f06d6 0x2ad444b436b82c2 0x9a464846819072 0x2b6c2788b848d87) (w 0x104c56187b10bbe 0x9451182390ab6 0xb3404980d1051a 0xb544eb888f039a))) (q (q (w 0x584069881d123a 0xb840dd85ff08fe 0xdae24a861b06d6 0x22bc5bc86c31191) (w 0x2ba2420c61b09a6 0xdae0b0861b06d6 0x272a4ecc067113d 0x30fa1b5c36b0c72)) (q (w 0x3408a8647189a 0x272e14d8d251b22 0xbfc37880e115f9 0x272c26d83490a26) (w 0x223c24a816101a6 0x11fc16a829b0bfe 0xc7c4a3844e89b7 0x136c4668c7f09a6)))) (q (q (q (w 0x92416a89cd0536 0x17fc24a847f02c2 0x136e31c881d06d6 0xdac26d82e11aa5) (w 0x14c46d3436b88fe 0x207618e8bb089b7 0x14c41668ca90ab5 0x177c4454947839a)) (q (w 0x30124e5c4c90996 0x28062988ce30596 0x13340a6891f1ac1 0x272c48fc4c301c2) (w 0x272c1ea8bfc9397 0x35cc5008b2d019e 0xdac31e803b08a2 0x272e12480d302c2))) (q (q (w 0x143248fc91f0995 0x143c623818b08e2 0xed4623894b00ea 0xf2c02084730be6) (w 0x154c0d2891f121a 0x31c16685e70bca 0x11440678d730a1e 0x5340338c4e876b)) (q (w 0xe2437884f10ce6 0x133416585591ac2 0xf2c02285f30752 0x33c0d48131123e) (w 0x35cc1da829d08a2 0xdd42398396876b 0x1c944048a851297 0x114455acd73076a))))) (q (q (q (q (w 0xdac31e89cb0076 0x1f724e5c0d302c2 0xb1c2f2494b9296 0x11446b9894b15d3) (w 0xde423b85f29297 0x252c5008ae90fba 0x18f44e5803b08a2 0xdac1f0494b86d6)) (q (w 0x31c5f8891e87c3 0x2ad44e5c451019e 0xb8431e83e108a2 0xf860b080d31296) (w 0x2cb45fe8a5f1531 0x2f143ee494b81c2 0x13346b9894b15d2 0x25844b18a751402))) (q (q (w 0x1f76228863d079e 0x31c4c581ab17b9 0x252e067838d16ea 0x346c5018bfd1809) (w 0x1c945428b5f0ffa 0x1f746b9894b156b 0x1f7622881310c7a 0x162a574cbc50bf1)) (q (w 0x352c54c8afd943a 0x222c57482050356 0xf3c4b08a7512c6 0x35cc4a58ab508a2) (w 0x4c43ee81b9036e 0xf8431e803b08a2 0xf861b581610492 0x204462f84d3159d)))) (q (q (q (w 0x98464349638026 0x1c3255acccd1a1a 0x334c45788cf190e 0x2c2c5ea470d99d6) (w 0x19ac33486a30dce 0x355a574c50f1432 0x20825bcc2dd03b2 0x112c2f184891722)) (q (w 0x1a025c2c5470a62 0x1a0603388a91966 0x2e46069816107c2 0x2d1a5f8c32d1b25) (w 0x127c3684b478bbe 0x12dc28980890936 0x1a8c4fb86e705e6 0x984335866907be))) (q (q (w 0x134c0b08939159e 0x210424043df81e6 0x120628b8513115e 0x1d543a482f30eb5) (w 0x1204378865300b6 0xbcc250869c85e7 0x1bc64242f382c2 0x17f4620406f999a)) (q (w 0x534508806f80de 0x984480448195d2 0x1452368c847118e 0x27d633486e713ea) (w 0x268e4fa89391345 0x1d2442082690a31 0x268c4268ccd1092 0x104c19b894f0da2)))))) (q (q (q (q (q (w 0x924596838d081e 0x268e19b840e9083 0x25324fac38d0ab2 0x257628b850912ba) (w 0x321c49981fd0ec1 0x34c2878d0d0942 0x16ac22087329267 0x122409881d90422)) (q (w 0xbcc1e98a470706 0x210414682950352 0x33c0b080d30a1e 0xf845c8803b018e) (w 0x21066b9863d06d6 0x112c2f2847316e9 0x103c1f6842f06f6 0x152c613838d14f2))) (q (q (w 0x15646578b7495d3 0xe3457482cb168e 0x91c1a6807295d3 0x258c2d680350506) (w 0xfb40238041085e 0x104420783bb07a6 0x17f45ea42478c7a 0x1bc450882110ca6)) (q (w 0x101c28a89b10092 0x286408e80770826 0x7641418bf1009e 0x91c2448acd0262) (w 0x2ba459682950352 0x31c31e8d731082 0x34c2878249019e 0xf845c8803b02c2)))) (q (q (q (w 0x34c24043ed86d6 0x246c220448182c2 0xf4c10885ab0e66 0x6cc28789f50e4a) (w 0x2b3403945ab9ae6 0x6cc2d58247009e 0x33c0638c6b1aae 0x58406982c70592)) (q (w 0xd3c1a8863d05ba 0xdac1f6803b1ae6 0x1fca123cb9107c2 0x1c443f089bf07be) (w 0x3cc3a443df8d7a 0xfb60a6805b0eaa 0x104450f8489133d 0x143c2d5c3d30e66))) (q (q (w 0x33c0d8863d0372 0x93235ec0c71ae6 0x1a5c50a85c30a9a 0x1bc437588bb1422) (w 0x7ec50c85151362 0x2b41fc858b028e 0x104c50f8441143a 0xf4c28787330782)) (q (w 0x7e412d83530696 0xe0c1c680330ae2 0x34c35e82cb148e 0x6e45c883e102c2) (w 0x6c431e82e1036e 0x31c6b98247019e 0x1ba019c36b0076 0x26c43788a110ce6))))) (q (q (q (q (w 0x1be2878a190a2a 0x28c3ef88350005 0xbb403080810556 0x198432980db01ae) (w 0x2ad428b8adb0de2 0xa40f48b3b051a 0x62c1aa8073060a 0x7ec01f806f024a)) (q (w 0x28741bd858b08c2 0x1ccc4a1891b0826 0xf4c019828514f2 0x33c06381b1006e) (w 0x2e441f0816101a6 0x91c17081bb036e 0x35cc1b5803b0c7a 0x6e46838b3a8007))) (q (q (w 0x285412585c28053 0x1b9c37588bb1442 0x145c56d86d10316 0x7dc246841300e6) (w 0x14a41dd80410aba 0x29e42ac848b081e 0x5841c68b47183a 0xce14682f3050a)) (q (w 0x122c07084070091 0x2ad42258b5f15b6 0x1cc20984291552 0x12040c5804d00f2) (w 0xbcc14280330e4a 0x33c06383df0596 0xf842ea816101a6 0x35cc1b5803b1722)))) (q (q (q (w 0x92431e81b7043a 0x91c0018029051a 0xce16e8d568007 0x26c403985ab0d15) (w 0x38408b803d1432 0x6e40f4834d063e 0x2cb40f289e11606 0x369c06384db0356)) (q (w 0xcc0c78d250076 0xa6c287863d103a 0x31c06781aa80c3 0x2eb46878d7500df) (w 0x18453f803b0103 0xb8468440a38536 0xa6c0308a7f0146 0xdac0b082490006))) (q (q (w 0x98420989c08007 0x6944df87f306c6 0x1aa2030cbd90fc2 0x29e206bc4e101c6) (w 0x17f447b41e587a2 0xcb455941e98bf6 0xe344d18bc083ef 0x25342fe876083f3)) (q (w 0x19a4373851712ba 0x91e08484c4843b 0x1ec2125c5fb0ec1 0xaae425890b0472) (w 0x3522179c5fb1205 0xcb628985170832 0xd4e42682011201 0xe344fa8a4d00c1))))))) (q (q (q (q (q (q (w 0x347c22388cc80c3 0xf7e48584cd09a6 0x1bdc0338bd9114d 0x19c0308b1287c3) (w 0x229a030c16107c2 0x2c4a0fcc06703f2 0x12644e043e180ce 0x257c19b8b751672)) (q (w 0xe346138bc117ba 0xf841fccce30a96 0x186030853703f2 0x7a4484860111f1) (w 0x31c067806103f3 0xdac01d863d0006 0xf861f0869a80c3 0xc0fc44618006))) (q (q (w 0xa860dc82a08903 0xc03082e103f2 0x12661488a7e80c3 0x1552262cb13114d) (w 0xbcc482454d8a8a 0x15c65ec806e85e7 0x118401d83f90a6e 0x120431e800306d6)) (q (w 0x12062fe88e088c3 0x144a2d5c60111e9 0x270235ec4e119ba 0x14dc1e9821915fa) (w 0x31c0d883e1183a 0x6dc0e68a0f019e 0x118431e803b03f2 0xe030800306d6)))) (q (q (q (w 0x3c0e180091a25 0x1ea434c88c480c3 0xf861b1896686d7 0x1a9a230c38d14f2) (w 0x18e4001469999a2 0x14b412f8bbc8007 0x243c53b899b133a 0x17ec66087d10b22)) (q (w 0x28544ea87d70bfa 0x1b9c37586e91442 0x18f43e984190a2e 0x1eec3ec87cb0f6a) (w 0x29da368c0030f86 0xd5412d853f12f2 0x187a29fccb918ca 0x28543988bb90c12))) (q (q (w 0xc142b686a50d42 0xa140148355051a 0x73c3e885910a7e 0x18f43e984190fb2) (w 0x17f43e78bf10fae 0x14fe00187bb0fae 0xfc2388cd8518d5 0x28843898a77133a)) (q (w 0xb8438885291962 0x73c3e885910a7e 0x10643e587b50f7e 0x1f4c3eb85fd0f9e) (w 0xc3ec87bb0c7a 0x1fce2fd87d48a7f 0x35ec3a187d70a7e 0x34c3688153194e))))) (q (q (q (q (w 0x1f5a29fc0030f86 0x14fe001853f0942 0x29bc30e83110a55 0x28544ea890f133a) (w 0x1b9c37586e91442 0x252a368c5910a26 0x22c44ed884188a2 0x1f340e787d10da2)) (q (w 0x1f5c3ec87cb0f6a 0x1f5469f854b0fa6 0x23de3eb84a11a82 0xfc42f686090461) (w 0x29bc30e899b0842 0x1c4c3988511133a 0x32c43838a211356 0x73457442318b22))) (q (q (w 0x22c41188529183a 0x1efc3e689db1082 0x1f643e587b50f82 0x73c3e887d30fae) (w 0x1d0c3eb84a10fe6 0x14fc31e88f71af6 0x34fc06980030f76 0x8c631c80030fae)) (q (w 0xbfc17e80910459 0x1f0414d8d251a7a 0x8b600182311a86 0x34146ba806f13b5) (w 0xb7463285fb0faa 0x8b43eb823105c2 0x1c9468240038006 0x18e4001422d9762)))) (q (q (q (w 0x353c1958ca68007 0x345c280d08463 0x339c14a821b0bce 0x338c0eb8d4f19de) (w 0xa3411c453f8a62 0x6f45f88bad0eca 0x14c402d873f0a7e 0x18f43c6876f0492)) (q (w 0x36443ee83b48bdb 0x1dec6a78bc3052a 0x1d9426684d317e2 0x16c06b86d10e7e) (w 0x152c12485ed0f0a 0x1e343b787690efe 0xc31e87870f16 0x30744e586808bdb))) (q (q (w 0x1f2e0e68531128e 0x17fc3bc88410769 0x1e1436884d30ef6 0x1dfc2a585ed0f96) (w 0x1e1c3c587810ed2 0xc3b7878d0c7a 0x2ba420c87768bdb 0x17fc389877914ee)) (q (w 0x8040e2824d12aa 0xa543c2825b059a 0x8c46a7853f06aa 0x1e343c58d730492) (w 0xc31e87870ede 0x8c66538bf102a6 0x86c01f843f00f1 0x33bc60e855719ce)))))) (q (q (q (q (q (w 0x86e0e68531128e 0x243c30f8b4716b1 0x17fc52d87310ef2 0x16442b686a50d42) (w 0xa34182821b0f0a 0x73414282cd06aa 0x329c39f8bf10462 0x1e1c2f6815302ca)) (q (w 0x9243b7878d0f16 0x10fe31e80030a1e 0x7de0c381f706a9 0x1ccc1b980c10755) (w 0x14c46b98a1d0b66 0x311c14183e88757 0xeac1218ced07a6 0x14c467181a51946))) (q (q (w 0x2f40598d730c7a 0x17b62ff803a87d3 0x1f7634e87798182 0x113c45547f3887e) (w 0x4f426680e10212 0xcac01d804d028e 0x64406081b5014e 0x13241e88394889f)) (q (w 0x134c46181091012 0x1fe42aa86d1099a 0xddc2a485390a8a 0x338c5d681a503b2) (w 0x2d2462f88111aa2 0x152c2278cf51a1e 0x1ec21cac63d1ae6 0x113e48288ff01ae)))) (q (q (q (w 0xec2ff89d7139a 0x2cc1ca863d0182 0x1fcc21f83e9017a 0x14e6060803a872b) (w 0xfa431e8779089d 0x10fc3f9839517e2 0x211c35e87968da3 0xfa431e86d11092)) (q (w 0xa0c1aa830517e2 0x10fc3f98191072a 0x2ba44d5832c8d7b 0x17fc178803b0d4e) (w 0x1ecc485820101c6 0x1af44268901120e 0x2fc41418355060a 0xfa43f98191072a))) (q (q (w 0xcb621f8d730c7a 0xeac121824106a9 0x14c467181a51946 0x2f40598d730c7a) (w 0x9344e1861c8487 0x51c0e285e9099a 0x13412d82cd0586 0x164414a80a70656)) (q (w 0x23fc67a86f703ee 0x9244778aff120a 0x2cc3bc81f797e2 0xcae05e82430c7a) (w 0xcae19580c11399 0x17fc01d8ae90ce1 0x56c3ee832b0f62 0x10fc31e832d02a6))))) (q (q (q (q (w 0x347469c432b9ae6 0xcb60db85311946 0x2bda1cac5ff0d39 0xce41aa4187830e) (w 0xa140c381910673 0x6dc0dc8395005a 0x21f419580c10076 0x35cc21f80b3017a)) (q (w 0xcae1f08410830f 0x1e2a1cac0c105a9 0x1bda1d5c7890bf6 0xe541d54105820a) (w 0x61e001818707c3 0x300a21fc5fb0f5d 0x1c6c676877b0776 0x1f2c2e0853f1402))) (q (q (w 0x1cfc0b2842304d2 0x18f43c3876f0492 0x31c3b58ca30b1e 0x143c5b680cf0006) (w 0x86a338c531030e 0x2fc40c5853f050a 0xc28782490ce2 0xf4c3b5421b8c7a)) (q (w 0xeaa29fcbdb1382 0x1c7a10dc0030436 0x125c23382b10bb2 0x275429f81290c42) (w 0x104c20f84210cca 0x5344d887770cd6 0xa3416681d700ce 0x138407183130472)))) (q (q (q (w 0x1e1c10d8ca10eca 0x143c3b9876f0f1a 0x18f40c3848d0006 0xac6060832c8437) (w 0x2f46b9824310fa 0xac41f442438166 0x2cc05e8d7310fa 0x86a158c21b0c7a)) (q (w 0xf9210dc2b1072a 0x1a742498c2b0182 0x8c41da86808563 0x143c5b6877515d2) (w 0x18f410d81870562 0x182c39a42318006 0xd5414683050ada 0x62c11882850052))) (q (q (w 0x1e2c06b8591190a 0x1dbc3c687870f0a 0x61c31e821b0562 0x7dc48542318006) (w 0x124c29c41f78322 0x7de05e80b303ee 0x1340fb802d14d1 0x2cc05e8d7310fa)) (q (w 0x113c425402d8322 0x35c41d41f79216 0x22d445b87a1117a 0xb406081f70926) (w 0x61c00182b10462 0x1e22016c21b0c7a 0xb41f040d78bf6 0x30448e402d8006))))))))) (q (q (q (q (q (q (q (q (w 0x7de1e78b20830f 0xc10dc93d0f15 0xb40c34231805a 0xa1419c402d8462) (w 0x1e9a118c1b9036e 0x76462f88110472 0x3044ed4285851a 0xcb600187670563)) (q (w 0xfc42cd402d805a 0x1c4c398899d1336 0x243c3848a210d2e 0x14c43c282010b22) (w 0x1dfc2a587110a52 0x8943c587730ed2 0x1e3417082dd1a9e 0xb8c31e87870ede))) (q (q (w 0x1e2c49e8003005a 0x35c001802d05c6 0xc01682e30f16 0x1743b0402d8c72) (w 0x24e43d14225914e 0xc3c542dd95ba 0x12646ba800e8673 0x73426d88ef0dee)) (q (w 0xce21dac18f1a4a 0x2cc1da82d50182 0xce4171802d0492 0x2eec0608d52876b) (w 0xce41da81f905c6 0x28a19cc02d0492 0x17ec2ff87891496 0xc19c802d0492)))) (q (q (q (w 0xed60018339127a 0xb412485ff0145 0x35c1da82e10672 0x72051c0030672) (w 0x30bc6a7876b00a6 0x126401481070206 0x54c14d84db05fe 0x328418f81650e7e)) (q (w 0x924051893d01ae 0xe19c802d0006 0x6945d68d751a1d 0x63c6b9802914fe) (w 0x155a00ec29b09b6 0xe52051c1cd03e2 0xb8c05980bd003a 0xb6001802d0492))) (q (q (w 0x21f206bc0c1124d 0x35c00143958432 0xcb431c8339005a 0x2fcc5b686988007) (w 0x22d2016c50f1432 0x21f206bc8f30c0a 0xcb6206836307a2 0x1eb219cc5911935)) (q (w 0x23221dac7410846 0x181445b43e194de 0x18143d043e591ea 0x27b43a943e98f52) (w 0xc4c06b83e50c0a 0xfc64a683b509c2 0xfa4227c591134d 0x35e1f880d707ca))))) (q (q (q (q (w 0x1d2442386c31091 0x143c5b68d8101ae 0x17f447d40d782de 0xce21f4c90b07cb) (w 0x211c424884b04d2 0xfc6426876f0e92 0x241447f8a151851 0x27342ff86eb0ec2)) (q (w 0x203c43e44678a2e 0xc061817d0192 0xc3c61d44979ae6 0x9a418989a70de2) (w 0x1ec448285130846 0x275c2ff8d350ec2 0x33401d8b6d139a 0x5bc001863d0a1e))) (q (q (w 0x33448e430f892e 0xc3e18780030a7f 0xcb22ecc0cd16d9 0x119c209868b1446) (w 0x18f40b7803b005a 0x125c00180c3019a 0xc28785d9061e 0xcb406680d6865b)) (q (w 0x18f40018497061e 0xc3e06682d481af 0x35e06b832d8006 0x35cc06180c910f9) (w 0x2fca24bc181101e 0x104c28886f10ca6 0x361c0a881211532 0x28645b6802d1b12)))) (q (q (q (w 0x44403f402d8a1e 0x75c0d281510596 0x30c29880cd19c6 0x21f40eb8c3c8243) (w 0x16b41fb8d7c8bb3 0x334021802d0b5e 0x4842ec8aa102a2 0x60424b82310186)) (q (w 0x35cc31e80d70006 0xea016c0030a7e 0xb418740d78c06 0xb600180b90006) (w 0x4860d582c718d5 0x8c600180c3005a 0x1c420bec17d101d 0x32411843f78a62))) (q (q (w 0x28d20bec00302fa 0x17f447f4231808a 0x34d41898894892f 0x119c1da89cd0bfe) (w 0x2db401d83f707e2 0x5f40b782e10a1e 0x33431e802d05c6 0x5be001853f0006)) (q (w 0xc06480c30241 0xec401a417d805a 0xa0c1d8c07300f2 0x544163803d0066) (w 0xb417082e302fa 0xc0b781810192 0x17c453402d865a 0x9141ff416f8ec2)))))) (q (q (q (q (q (w 0x91612485f082fb 0xea2141c0b91a99 0x9cc4e7432d8a8a 0xed60088c348753) (w 0x203a1f8c8e118b5 0x24c68143ff82f6 0x16b61488b5288cf 0x1bfa2d7c007187d)) (q (w 0x68c29545f18a7a 0x14ae14d8d6a8347 0x8e2305ca3d1795 0x12fc180423982b6) (w 0x19c60dc8d08897f 0x16ba340c5310bc1 0x15040d145af802a 0x14ae31c852a8347))) (q (q (w 0x30e206ac17101a9 0xb416a829b029e 0xdbc1ca414f8006 0x32406181a686df) (w 0x15062fe86e4872b 0x2eec0878b030051 0xa6c6b9801d10fa 0x92416a80c31a4a)) (q (w 0x69a00ec02d0006 0x5444bd810d0192 0xcc6b9831d1aea 0x53c00e82d50536) (w 0xc066802d0006 0x7611d87288007 0x202a016c0e915cd 0x5d43b7414f8abe)))) (q (q (q (w 0x17fc3a9423b8e92 0x157e200816f00be 0x1a663a985ff0ec1 0xa35ec7ef19e9) (w 0x62c52a46c38c72 0x18fc36186768da3 0x1c4602d86988dff 0x131c261829d0231)) (q (w 0xffc3fb471f8bce 0x1d4e07487b28e6b 0x18fc46d85fb11b1 0x14ec64547698d86) (w 0x1644487899d1336 0x14ee46d87f511aa 0x338a3b9c1c913c9 0x2b743e7477983a6))) (q (q (w 0x1f5a3bfc8450f52 0x1e2642587b115ba 0xa6c39284991759 0x23d413487588f43) (w 0xd841b88b5484d3 0x9460e4825086e3 0x15862b1856112b5 0x1c6c60389ab1265)) (q (w 0x9dc53b874719ea 0x242c2c8825b04e2 0x1c6e48287610846 0x26d41778aaf1031) (w 0x6e42de47cb8d42 0x30740f583f88b7b 0xeec4b243f99782 0x1aa452e84cd1432))))) (q (q (q (q (w 0x235418980e30b22 0x235c3d2883f0f92 0x2d841bd47dd91ba 0x229c033882e8fdf) (w 0x1fd634d87d68fe7 0x20c641886c311b9 0x1c7c41dc7fd1509 0x53c422489588a2)) (q (w 0x32aa0a7c84b1092 0x3a426a8ca5136e 0x22f64e78d66916b 0x23666b18d5b0f8d) (w 0x6a47bc5fb11b5 0x2440d347698ed2 0x2622481c2ff13c2 0x1b0c4a049098dfe))) (q (q (w 0x16cc1b986ed1267 0xdbc58180450b16 0x369c69280c700de 0x18e43d0881d0a56) (w 0x24243b4863f0c7a 0xa424c808086df 0xa6c484836f09b6 0x6a014c6390ed2)) (q (w 0x26ba040c63f1266 0x19ac65189d50b1e 0x33c06382dd10fa 0x14c444a8a1906df) (w 0x21dc31e87dd0f4a 0x54c31c8831107e 0x20406687c906a2 0x1b0c31f86ff0ed2)))) (q (q (q (w 0x1f2436880290036 0x6c36186ff019a 0x5541b743518c7e 0x90c44a877d1432) (w 0x21dc3ee87a50a62 0x3343e48831107e 0x18f4040876906a2 0x1b0c31f86390dfe)) (q (w 0x22621b7c0290036 0x24e445f80671082 0x195c025449991a2 0x97c11986f907c6) (w 0x15f429d852d0622 0x299c4ea8a15121e 0x8042c8866b0cde 0xc1452e404b91aa))) (q (q (w 0x6e41dd80451b1a 0x19c44c8ae914f2 0x12640a5804d10ee 0xdc52a80690096) (w 0x33c06080c710fa 0x175443b883f0036 0x23542c881250a96 0x2fbc40d404b91ae)) (q (w 0x2fc42d98a1d06e6 0x21f4651817d14aa 0x18f431c80cf018e 0x18fc298887711a2) (w 0xdbc02582430d86 0xd4406687c91062 0x1bfc31e80810ed2 0x6c361863f0c72))))))) (q (q (q (q (q (q (w 0x33c1d8404b8052 0xfdc3ee8a5500a6 0xd3c17182e116f2 0xd4406687c90096) (w 0x1bfc46887690102 0x18e4014801b0d86 0x331a014c63f0c7a 0x81c394404b8122)) (q (w 0x2784048887c80a7 0xc746aa408185fe 0x34940e480810636 0x18e46b9829b031e) (w 0xd2411680328103 0x7e431c829b0102 0xdb41b283708067 0xce01980288103))) (q (q (w 0x27c414c829118b9 0x35c20a5c1d3059a 0xd3c1a48cd5040e 0x283c38585430296) (w 0xa431e803303a6 0xfc42fe8cf48067 0x333411d814e8297 0xce43c1414f8e92)) (q (w 0x23ec47988f50eb2 0x8b613e825b0bfa 0x1d843c58d7b0e35 0x334060822d11fe) (w 0x9f431c8725123a 0x8b60fc863d0052 0x9dc13882950295 0x104c399868a8297)))) (q (q (q (w 0x3434672880a8467 0x1cca11dc9070ec6 0x247a121c3d315fa 0x233212fc45107aa) (w 0x34ec130825f1196 0x35fc121814f0476 0x6941278cef0466 0x33c06080c7059a)) (q (w 0x8b448e80cd0296 0x9c413e81f91ae6 0xa431e863904b6 0x11c12a414b8066) (w 0x53e209868b081a 0x95c0e485fd1179 0x320c14e81a9052a 0x52c31c81f91ae6))) (q (q (w 0x273c67a422d8052 0x6a412b81c9045a 0xa4641829d052a 0x18e40fc8d730296) (w 0x30141ea8724845b 0x98407088c514ea 0x34ec47d893115b6 0x29d2119c9830bfa)) (q (w 0x3014084872507aa 0x212c3eb8261119a 0x21f40a782331216 0x30406380cd032a) (w 0x18fc31e822d123a 0x54c0148c830066 0x7e46b9814b06aa 0xa1463241958c72))))) (q (q (q (q (w 0xa7414a81a90752 0x1dfc2fe8788845b 0x332428986f10ce6 0x2db406880950122) (w 0x62c0c081910c7e 0x320c1aa8153032a 0x18e401480330296 0x260c16e8d3a8467)) (q (w 0x10446b086f10ce6 0x1c9464085e70912 0x95410b8d4b008e 0x8b411980c710fa) (w 0x6040c882570392 0x7e46b981950316 0x52c1aa8c8302a6 0xcc014863d0c72))) (q (q (w 0x6066a582548297 0x23140c5c6530809 0x34ec37886e911f6 0x6464c185170bfa) (w 0x64425080c11279 0x33418280330c72 0x21f40c0863d029e 0x2040fc80c71906)) (q (w 0x52c1a5891d0c7e 0x62c374414f8052 0x1d843eb81fd0de2 0x233448589051096) (w 0x31c43e8181029e 0xcc31e863903f2 0xa41a58c83060a 0x2474066863f0102)))) (q (q (q (w 0x3046bf40338296 0xce48e80cd0066 0x95401f80c10761 0x95c0e480c710fa) (w 0xd3431f891d0102 0xa40a5834b1906 0xce31f89410066 0xa5429b8a9b10f9)) (q (w 0x27c4049854318ba 0x74c507870b059a 0x52e019863d0052 0xa540a580cf05a9) (w 0x27c4049854318ba 0x74c507870b059a 0xce019863d0052 0xb146358cbb0e49))) (q (q (w 0x33ba049c12104ae 0x18e40494121834e 0x7e4019834f0052 0xa4641891d018e) (w 0xa44f88033069e 0x1ef2014c033069e 0x1d2a019cc0f1846 0x5dc3b7409382ea)) (q (w 0x16b45d6414b9066 0xa6c5818725029f 0x10341208a1c8317 0x85c1e982550b16) (w 0x6ac682887c8323 0x2df433c41959ae6 0x42430541fd89a6 0x8ce20c8c8c845b)))))) (q (q (q (q (q (w 0x8ee28780290c81 0x93e18083271519 0x304212fc2cb04b1 0x79c0c74261953a) (w 0xc9c08b811b0392 0x84c4bd83030646 0x10bc205411b8536 0x132c264848913a2)) (q (w 0x834546427187a2 0x40c5d2424f849e 0x31c43de815b0f32 0xb86014896c850b) (w 0x9c2171c5fd1249 0x27445942718022 0x144c194804d013b 0x19744d5836b01b2))) (q (q (w 0x227c35886b504e2 0x1f3c16c806712fa 0xb8c2fe88e10f06 0x6c29f800d01a2) (w 0x247218ec2e10476 0xd262a08339818e 0xdac3e7431d863a 0x43c08381170bfa)) (q (w 0xd3604885408697 0x24c218ec31d0696 0xc76287831d0bfa 0x5dc0198af10ec9) (w 0xa418e815302e2 0x1e3a170c18705c2 0x191218ec10f020e 0x3fc37a434b8172)))) (q (q (q (w 0x1a341a2434f821a 0xb86170891286a3 0xb6449c892912f9 0x17f469d8783118a) (w 0x9c44ec43559306 0xb8c2fe88e10f9e 0x14fc068896d06aa 0xb8400d823b0052)) (q (w 0x25f20c3c187001a 0xb6447542718d6e 0xd561aa801a85c7 0x29b40178b970661) (w 0x1844138433180ea 0x99c28b83cd0de2 0x170c327897c84e3 0xdbe133860f0c26))) (q (q (w 0x13342798a0b13c5 0x2e5c532837a86e3 0x44198842f0852 0x54469f4331809a) (w 0xea60a9896d02ce 0x61a049c0930ee1 0x24c20c3c0290752 0xd221f1c4930a72)) (q (w 0xd2c3b54187830e 0x2e40b5877087e3 0x1ef21fbc0fd0f32 0x90403544939732) (w 0x1d45368b9706f6 0x614205838300f2 0x104c20c894d113e 0x249c0f4827108fa))))) (q (q (q (q (w 0x2c543d480fd06aa 0x1140088267118a 0x17f442288e1007a 0x6c014818712da) (w 0x7a2035c2e10476 0xdc4261892708a2 0x17f4022826700d6 0xa4170818712da)) (q (w 0x17f41f1823b0036 0xd340c3406b8a1e 0x2e43b2406b80d6 0x5c469f80fd05c3) (w 0x25b4035817702ce 0xfc21a6c1870052 0x59c1aac1770122 0x61c4b6806b069a))) (q (q (w 0x614198406b8052 0x1ae0358912830f 0x7e2198c0c10e7d 0xd3610983030536) (w 0x36428983050139 0x1ab4373804d0686 0x19a410e82d90cba 0xdac0a687830cda)) (q (w 0x249c46280f30182 0x282c575409d8bfa 0x30426684f30f06 0x12da10ec451098e) (w 0x24c21b5c0f31582 0x34ec10e809d0182 0x249c0f489830bfa 0xd34287802912da)))) (q (q (q (w 0x7a610b8da4813b 0x1ac11d853f0139 0x20e0418514813b 0x104c20c8a99113d) (w 0xd1c30885c2843b 0x1adc50a8c090477 0xdc628b86f10dd6 0x183c3098c091711)) (q (w 0x25b42fe821d06e2 0x274021806b0052 0x276060876a80d7 0xd2210ec1850279) (w 0xa64181406b80d6 0x34c1734349842a 0x27443e81b1036a 0x1e3a1b8c081013b))) (q (q (w 0xf8e249817102ce 0xfc642981670f85 0x1f3a23ec4f3098d 0x17f4249c85d02ce) (w 0xea601483a88933 0x5dc3b2452b80d6 0x2e41fb80fd02e2 0x1b9229cc49907ef)) (q (w 0x14ac29c85fd0186 0x1afa295c02900d6 0xf8c142810302ce 0xa42958498850b) (w 0xc2c575406b80d6 0x1ae03589128a57 0x2c6a29cc18b03f1 0x233434d840b09aa)))))))) (q (q (q (q (q (q (w 0x1ad44d58a750f62 0xc141948489068a 0xbfc3eb8abd008e 0xa6c06687250606) (w 0x14e448e81f91606 0x14e6482882f04ce 0x14e429dc3390ded 0x145461088a68a73)) (q (w 0x23fc4d583df194a 0x242c5bf822f0d6a 0xf7e13388ed111a 0x1ccc2a0caff05e1) (w 0x106435688a70d42 0x3a44de83450826 0x20bc133830b09aa 0x3094371460b9096))) (q (q (w 0xeec38284b90a9e 0x2e5c1c1842f0816 0x61c0568145099a 0x25d402d8761009a) (w 0x1c9447f8aff0daa 0x99c47c888f11de 0x344328905105e 0x212c07981f9123a)) (q (w 0x18cc2c086d4830f 0x12448d8b9706f6 0x246434e804d1286 0x23bc0c3857507a6) (w 0x3343eb81f9111e 0xf7c48e860b0f62 0x20bc01488651096 0x19a449d4187920a)))) (q (q (q (w 0x61c18283450d5a 0x3343eb8067114e 0x2334417891d04ce 0x241401488650a72) (w 0x3343fa418780d6 0x7e40c38a7507a2 0x14ec035882f123a 0x14ec1a6818780d6)) (q (w 0x23bc606434d80d6 0x27ac4d843df911e 0x212c3eb80f3159e 0xc1c2b0440b919a) (w 0x28541a285c30612 0x1bc437586b7085f 0xf1c21345398a2e 0x103c20687330706))) (q (q (w 0x158c184864c884f 0x1b042e18345162e 0x19a424f8a150d5a 0x30449d878b0cde) (w 0x23b4446880d0a72 0x212c47c802910ca 0x223c2138413019a 0x25d467a442791de)) (q (w 0x32ec0e482090e4a 0x109c12d825704aa 0x134c26884cf1216 0x61c48280cd0816) (w 0x23340fc891d069a 0x10644d8418780d6 0x1ab4217866e8413 0x2c5c69344278cd2))))) (q (q (q (q (w 0x3043c5442f893e 0x1ab4213842f0a73 0x23b4446880d0cd2 0x24ec453841911f2) (w 0xa4432842f95b6 0x82426784d10832 0x1f5c0c388a701e6 0xd34425891d019a)) (q (w 0x61e03588cd120a 0x17e407184f30f61 0x301c4048ab11362 0x133445387250832) (w 0x29d426383d107aa 0x3343eb818708a2 0x212c482891d03f2 0x1ac29d806b069a))) (q (q (w 0x20bc35b8d6e830f 0x2eb425b811b0dc6 0x2bbc55e8ad90886 0x25ec182829b11de) (w 0x162c3168640869b 0x158610488a68a77 0x25ec1a6853b0e49 0x1ec446684d503f2)) (q (w 0x143c0878107022e 0x1ac482802910ca 0x61c021804501c2 0x95412d89bc869b) (w 0x22d4453840d0826 0x219407e87b10c16 0x212c02180450052 0x1f5c20585608a77)))) (q (q (q (w 0x233447f853b0ac3 0x24140c380e1069a 0x1f2c356453b80d6 0x190412d8625068a) (w 0xc2c30582550b16 0x241428780fd0f62 0x114070802910ca 0x14ec2b0884b0086)) (q (w 0x61c1a680e103f2 0x14ee03588cd120a 0x109e20984271275 0x10643eb842f1095) (w 0x109c54c442f914e 0x212c476888d101a 0x1f5c133869b084f 0x96c213842e8ac3))) (q (q (w 0x3f42b0882f04aa 0x133c26a84d10f62 0x38447c88cd0a76 0x61c1a6891d0086) (w 0x1ac482802910ca 0x2254313871e884f 0x1c940fc84511012 0x14d43dc8640885f)) (q (w 0x444084842f0b1a 0x10c1a6891d084e 0x61c014850f008a 0xd3404886f6869b) (w 0x1bda0c3c06b030e 0x1d843eb80c307fe 0x5c40bc81670f62 0xa40358865030e)))))) (w 0xd7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,138551417905199),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,657604719695413264),(13,1425454),(14,1067478468093370536),(15,126455515504777),(20,193),(22,29319808829438023770046493),(25,864778000075071521),(29,1753174),(37,7158183480145334132870),(40,1094498417932353582),(41,8412557569709665771688),(48,1026919682631073959),(53,131956831469665),(55,15235473546),(62,68613624655129357021544587),(63,8966135553199758000274),(64,15034147011),(65,136129065524031293014963678090198262218781),(66,6368958896100940945220405467365416),(67,1683603422718953213516427619811334),(69,1562782060006162458),(70,121508115734677),(71,8966104026352293486731),(73,7084234350619175419937),(77,120410483581067),(78,7932973755585732362374),(79,703177750965524787600633831443),(80,212523165492200682788326650029407069528578917757329434),(81,127008761061545),(87,927821796849270862),(95,13893181639),(106,4612122915974116999197),(107,1753203),(115,129207784546474),(117,123615100291544634567647238),(118,122407096840658888262115334),(119,1032515441575152628765896966170),(120,8412728729037172129949),(124,702640713217089569),(130,8080381054647694049400),(140,7490215850328657715346),(141,626471110534501574781065986187),(142,981886983952629915),(143,8412728724089973891266),(144,5111761502371808633840335143911558),(149,1058448728716075162),(152,16309330130),(165,7084387477404552478753),(167,9298253512116429799578),(183,113259362320431),(190,138554573168781),(192,8966104026350548803723),(197,9298253514315452858507),(199,133603213639846),(200,9298240006266692165771),(202,9298253490673201266822),(208,34458075442046894512341010),(209,37783396502000237560561704),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,155186539809360769894013406616960666820642),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(225,107214464712872),(227,1324114368224616454),(229,37783396411922745173442592),(231,1094503917570736158),(236,1026919683100868776),(242,1040451924875927691),(243,101716571013289),(244,1058470171944280203),(251,71032730817082911062605962),(252,1982694),(254,37783211944481459865616416),(257,10994520702001000833034),(258,16376553619),(260,34155733486838172413583386),(263,1058458625931436205),(269,15436283928),(270,56825306493165181198278796),(271,1053937981860438154),(272,1053944578930204810),(273,1053944579064422538),(274,113259362320415),(278,8412701696994047139979),(279,20771479611373918284407259527203119136),(280,8486466158036507517062),(281,100949475383920686996774982),(282,1026919682966642856),(284,4612122900030191558685),(285,911220587444230069240163860512),(289,76171182131336742020923531),(290,1080969473349263407),(291,8117553796212875042955),(293,9664618512),(295,9335079424827686338699),(296,96768768688297),(303,12013920426),(304,932341339932147846),(305,842270998598623371),(308,8855473062466562695215),(312,299615645240530850851462701088),(319,596754805312387332284288794768),(321,10671439896),(322,475425498197522270584937652257),(327,129208119943343),(331,8043694749126906568850),(336,1089998115900424361),(339,4427745561524495343667),(341,76169189527144573882859551),(342,114859759342597481028821024),(344,10604453918),(346,12685058214),(347,1103507265045233832),(361,282280555275770889639756472338),(362,1982678),(365,4427475311459307946008),(366,10552519480646496944159),(368,87421643620376),(369,106692168201999357554458649),(373,109411734719749163661615131),(377,16242311280),(391,1982623),(394,12765583798204147130397),(398,842258351797813276),(405,1026940026280861894),(406,1094502817254269082),(407,73449401725068866288173190),(408,118207163858960),(410,1135012671898730652),(411,131957033410728),(412,1884307),(420,1058448728514576531),(421,84121901645854),(423,6899798441129537486876),(424,19647258394225192691089440),(425,9298212957725321977899),(426,46850967414966905100050462),(436,1094504467595583690),(437,3394610782212584636447),(439,36574175408367542557073440),(440,8265109724504679071878),(447,7674777865007989309560),(448,827042477460455760500823244872),(453,1022604971449958754996294475818),(455,7711175920355106873370),(458,106664104812682),(459,69521204589670402503540930),(460,7896143326083057836171),(468,1035912584811520033),(469,16241590296),(470,8412728724089839599810),(472,53198934889711963091337350),(474,13087531094),(480,8855446083207043825808),(486,34155991763778153507848224),(491,981897982156300426),(492,8634062630277010899082),(493,1053962173263995018),(494,309514329630174497402702397472),(495,986402128183517304),(496,940906973449409311594649436220),(497,864778000343506977),(498,138553901154425),(499,127005337526323),(500,16913318012),(501,222109000056931),(502,86446239720610822038487071),(504,7600923336364719194145),(507,7084265881866699808801),(508,8929305122594753274063),(511,87421711687819),(512,14362984526),(514,8458542304514273450104985848602655),(517,539804425902491287054094925856),(534,111611168940171),(543,133051376934940),(547,1058466873409249419),(551,309519165923789306921090285597),(556,981902380739747986),(557,599229175598864247485581377675),(558,1089990970819895442),(559,1089990970954113170),(560,8523422702080295076047),(562,15503581227),(563,12617998483),(566,129205167054897),(574,1139531116342124698),(576,15436914809),(585,8486367051903113371681),(587,15704342631),(588,8486367051904388440097),(590,1085496717511090321),(594,72846525446946367144100034),(599,8412728726838417309849),(607,66800641758581733673123996),(610,16242032718),(621,1135040712532615355),(622,73450914551752541345202310),(632,8412710713539151020189),(634,9335079445721964413122),(643,1135030266232520860),(644,12987016787981636993041),(652,2535581007247682056356713288040480),(661,36573585126059735993524249),(662,194621209362531),(663,581900735574761486513669161099),(665,132505044304017),(666,16242229475),(667,16242262243),(668,14429388824),(671,1884319),(672,777497073694638756173210673178),(678,127008962789574),(680,11806208974138395328529),(687,117661569777711),(690,104576031414278396255363103),(691,129206173704365),(692,13282196222757367775272),(694,11585037196439035723823),(696,1058472921260548303),(697,131957033337000),(699,133606435217622),(716,1860036677842763807),(717,50180425894263872336332128754988285986),(718,1445705512124678175),(719,8671010152822389203078),(723,127008761127081),(725,131956831314032),(726,1094498966815809690),(727,134156727246986),(728,1080994218401956011),(729,1135039063399170220),(731,13577348635934797013040),(732,133605831172243),(733,109411771653779054783848495),(734,1089973376754507945),(738,13356379571894910541866),(741,1982551),(747,1135026960918650973),(748,8523269561547263983754),(757,1040455772629491847),(758,1753209),(759,927847086958313489),(760,297137347494716228791800496162),(761,8634067138824709456076),(763,123155503587415),(764,138554908508340),(771,1837534626316075094),(778,7708187196958688130282974519984208),(779,1020099166546597742856454406176),(780,120410416423051),(792,9039899997201130422428),(801,972895731106570441),(803,1094495670428459155),(804,122407096840672632358789126),(805,846779546028187787),(806,15089887040847405711394),(807,3023169),(808,3514655),(809,3547451),(810,76169411027718040785748122),(812,11812519982),(815,3514649),(816,3547417),(817,9298194897145512566875),(818,3416349),(819,873792347162427530),(820,3383583),(824,9298253516514476359849),(825,3547423),(826,2150183021712667094620374800023562),(827,15034138720),(828,14020088509750865256508),(829,68917073748282960456048834),(830,96218878656657),(831,1094503917571096746),(832,1099011915513651410),(834,711654508333490204),(835,1080990919329996968),(836,3350827),(839,936862534497353867),(840,1089950282311917599),(841,3481903),(843,3547439),(844,14362476560),(845,113257751109663),(847,102815075917963),(848,3383611),(849,3416379),(852,309519165923766777377276010522),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,1058466323049865370),(862,117659825176744),(863,711649014735487006),(864,15052993570294320398402),(866,1950108670390173727),(867,1080957378721488945),(868,109962371203209),(870,3481935),(871,3514703),(873,127008761258119),(874,1139544311555875029),(875,3383639),(877,37782916774058281973399612),(878,2842911),(880,3514715),(882,1035908187906162790),(887,1089951383434608754),(889,1080944184179867760),(890,702641815480746012),(891,80273610948728),(896,2974017),(897,2973999),(901,131956899332271),(902,871585958027251676400140951584),(903,927847086018789423),(904,117657408233503),(906,1135020366399242287),(907,14631510227),(908,32342381650910976496189482),(912,8855301948225745174700),(913,125903880405126),(914,15705358563),(915,11745435793),(916,1026919682631098536),(917,16443482301),(918,1013430327111753930),(919,69823509818040105039192202),(921,129206576603275),(922,67705712670180088998838368),(926,133056142303399),(930,123709353738286),(931,34156139337730741036646417),(935,11806208973589243494429),(937,9297861642867312123931),(943,1089950282311655455),(949,684627416971264024),(953,1058448728581857449),(956,1080990919329964200),(969,864777999537930287),(987,1053937981860438171),(994,9335061411529963667552),(1005,1085496717980950733),(1008,837749804301860922),(1009,864771402066083904),(1010,15369650290),(1011,109411771653769707727052827),(1013,102816149790859),(1014,1080977170870698031),(1015,571997214891525551191091675330),(1017,113261375586335),(1019,1008886590141939808),(1021,34156139261156903793066016),(1022,133605831188693),(1024,133605831123122),(1026,4612172457219889520669),(1028,1099011914909573335),(1031,87971601817739),(1032,1135006073687965820),(1033,932353985255563403),(1036,12765561280206010277917),(1037,73451099037217024275710150),(1040,1103513866007642316),(1041,14161338506),(1042,1085496716369977514),(1043,2434178864865468816020628893401122),(1044,111225344855148633803726895),(1045,1085494518219399313),(1053,1135040711928553682),(1073,133055269830720),(1081,3121499),(1085,15235014794),(1086,873799492578656390),(1090,601711705396749296539289641154),(1093,9298240006267967611082),(1098,623995230382287975116617007260),(1109,14631485530),(1111,9298140877039728304144),(1112,9298140884736309698590),(1114,279806791223248854758038175773),(1117,8855419025868774957083),(1125,1058470721632542810),(1132,981871590654828571),(1141,13023910258534722691104),(1147,15033327712),(1153,7158183480145535656070),(1158,1094495120471548102),(1160,12322934001327489499206),(1162,16108011632),(1163,1026942225639678146),(1164,1139545412208287850),(1165,13893189833),(1166,1884374),(1168,133603280773259),(1169,12885614656),(1170,1035914785378320431),(1171,15436791929),(1173,176473763995674),(1174,27505460738705563528200223),(1175,1950155949793017888),(1176,1035951069798907993),(1178,37783211921949166198521888),(1179,2398346971950310744090),(1180,1288079525166710815),(1181,86446239720618523519361089),(1183,126458870571104),(1184,15436873824),(1186,1292568830941724704),(1188,8412670175645416308881),(1191,1094503917638443206),(1192,1026942225236975816),(1193,8412692696941886718105),(1194,3383599),(1195,8855148803293056737310),(1196,102816082608267),(1199,8855477612254001168582),(1200,1058466873409683663),(1202,1094495670428688586),(1204,68916594069877852527411339),(1205,15704342615),(1206,126456723087424),(1207,129205167055014),(1208,113813212455110),(1209,87421711761553),(1210,139104530219189),(1211,13893156945),(1213,133603280773290),(1214,11806425149669892284448),(1215,8855419025868775497821),(1216,10738720915),(1217,15436562490),(1218,16107880560),(1219,15033172055),(1221,120410416398475),(1222,127006882021545),(1223,1008911880251637793),(1224,1044962120431952007),(1225,8965991420966902775942),(1226,279803768724178326555694850080),(1227,11806479192865622130736),(1228,1053944579131490442),(1232,1445688469694529562),(1234,127558852821167),(1236,29319845736439718850330655),(1237,3514721),(1238,2892097),(1240,3579082725447983947802),(1241,3121473),(1242,3383643),(1243,2892123),(1244,1711489362825216060),(1245,1292566082363932698),(1247,1134987379708313724),(1250,878304192523108507),(1251,14765744323),(1252,1414228693312036890),(1254,16913186940),(1255,96768768712843),(1256,9335079443522806939842),(1257,2892119),(1258,3416445),(1259,14362820666),(1261,14362591262),(1262,990912328437547147),(1263,16309330098),(1264,103366643826827),(1267,1062978718233223343),(1268,16241918016),(1271,1094504467595583658),(1272,15503589551),(1273,3383631),(1275,3416411),(1276,1094503917571162290),(1277,127008023118031),(1278,11812593707),(1279,1035945575462789254),(1281,990912328639307915),(1282,127558852591791),(1283,15503581354),(1284,1134992872366907451),(1285,8486340029205837258813),(1286,4237577169922119083631047376055497164277121058),(1287,15503745190),(1288,8486340030308973068315),(1289,927843788423381039),(1290,3481969),(1291,1058460275534569670),(1292,1135030266030686301),(1293,129206173802669),(1295,1080987070167130256),(1296,3383659),(1297,127007553347719),(1298,7969961822627082592394),(1299,11806208971939372072977),(1300,11745411121),(1301,6494024117452704669832),(1302,3121515),(1303,133605830336563),(1304,102816753819802),(1305,1134993975368638494),(1306,1035945575932575878),(1307,37783101309053563100954672),(1308,13960339591),(1309,837748699420811295),(1310,14698438810),(1311,9298167940976341516444),(1312,837765196256469035),(1313,129357461045743320324898842),(1314,8892357580805304344770),(1315,129206509420683),(1316,129207784136843),(1318,129207314800838),(1319,1139543212648317098),(1320,129205167063215),(1321,76472970792326687528386754),(1323,1008893187614048303),(1324,1914091971288039472),(1325,3481963),(1326,32644945066126123295170586),(1327,7711175922554130128922),(1328,12685009069),(1329,11745444009),(1331,3416427),(1333,132505044328646),(1334,594274090083935937877033230476),(1335,14020088508102268911676),(1336,127007553347785),(1337,1103487474238554264),(1338,1094495120404332698),(1339,13577366650333239574576),(1340,127008023109834),(1341,1058469622188712090),(1342,68917073748282960992985282),(1344,1058469622188753101),(1345,7084252354570109820987),(1346,1135040711928479954),(1347,96768768565387),(1348,123709890486426),(1349,8855301946026721869968),(1351,8412728726839155589314),(1352,105565532823704),(1353,127007486197895),(1354,8412728729038447247554),(1355,123709085180058),(1356,114363102093451),(1357,129204361674891),(1358,1695939),(1359,8080601748622762098766),(1360,120407261962379),(1361,11946737721),(1362,133603213525146),(1363,123705729695889),(1365,113812742299787),(1366,309519165923789295375412863002),(1368,1094498968963555482),(1371,7674750846159474008204),(1372,1058448728715903115),(1373,120410617782426),(1374,133605831098555),(1375,66498483964537087903039633),(1377,127007620407462),(1378,70730278001252019864174786),(1379,11806479192865420607517),(1380,986391685037965471),(1381,13356005721448725102666),(1382,109412682498185),(1383,3394610777814538125343),(1384,104576031414278396255133725),(1385,8080601732130087682126),(1386,32342381650910976496230442),(1387,2398346976348357255194),(1388,134702725243050),(1389,3579064711049474465818),(1390,1288061931168718877),(1391,309519165923712737481087778833),(1392,1013413832088191132),(1393,37782510941182860168790047),(1394,1562802403186245664),(1397,4464548965583463874585),(1398,13577348635934797078569),(1399,134156727894203),(1400,102815075917981),(1401,1135040711928160423),(1402,37781330205425513064038426),(1404,37782289463144991978422303),(1405,936836693155217457),(1407,1053944579064004651),(1408,1058466323519676623),(1409,1094503914617913483),(1410,73450914556265487358607560),(1411,132506655146153),(1412,12987052816778052313120),(1413,12987052816778924392473),(1414,1035925232752582790),(1415,127008761258150),(1416,9298262521516385517742),(1418,29319808829428677921341469),(1419,11806208973589042167833),(1420,8486213926217247629345),(1422,8264983604474263158880),(1423,10671570977),(1424,8670987639222433071242),(1425,118761685926023),(1426,8302025743848535433361),(1427,8855491110951476633678),(1428,1094477525197996179),(1429,1855536378965262368),(1431,8412701705241055789210),(1432,62266653421680964301078556),(1433,76171292811814382176207058),(1434,1562802403186180128),(1435,851283146058317978),(1436,8929264583050610270409),(1438,29319845722916825340444701),(1439,129758143275051),(1440,37783396483989137116569680),(1441,12765561280205473407007),(1442,106394327103728035731988512),(1445,1950162546862784544),(1446,102816485294234),(1447,14020088512500382269497),(1448,1008925627972747464),(1451,594245071879327059109264850984),(1453,127006881423459),(1454,1085496717980852429),(1457,986403780672577675),(1458,309519165923766794971811274812),(1459,127008761307271),(1460,569520428081687583222958457026),(1461,5829855740962542395422),(1462,123159664853081),(1463,11806479192865622130720),(1464,990912328638898323),(1465,76171292834334579537576138),(1466,1040450275608510671),(1467,76171182131347190535807180),(1469,990912328102273183),(1471,11806479192865622065184),(1472,1878069771875745852),(1473,13577744959299411337320),(1475,129205704016046),(1476,34155991687204313848217632),(1477,12765709898993713274909),(1478,29319845722916825407553565),(1479,12765628834750780817487),(1481,1932097572630626384),(1482,12064490416065755627530),(1483,9335079443521531822237),(1485,138554908508349),(1486,11806353092076122865689),(1487,8377170021389043374715695199281226),(1488,132502896590993),(1489,601710194387062244390360170690),(1491,1053929181337477167),(1492,777500098112323837167787278395),(1493,96718677800186443045756969),(1494,1135040711928217778),(1495,515043509127709528072547041414),(1497,1053944575439527979),(1498,8412701699742960730266),(1499,133603280773274),(1500,111225787599529900205940815),(1501,8966153550553823953064),(1503,129207314809039),(1504,1044962122311327951),(1505,1094495670428213395),(1506,1103511116020621519),(1507,1094503917571219669),(1508,981904030141407378),(1510,127558852665479),(1511,73450656238788712510881960),(1512,8265136760399987286172),(1513,123616834470152191827386402),(1515,8634058125577939419274),(1516,1058472920455176331),(1517,1040450275608486035),(1518,8855477612254001307846),(1519,8744783628215627874498),(1520,132502896558225),(1521,123705729720474),(1522,123707608785053),(1523,8634058125027915120778),(1524,29319845736440270149992480),(1525,71032730812578761746538634),(1526,1094478076094660755),(1527,7674741838960152158348),(1530,69823878752919380542677186),(1531,139098825031710),(1532,8707921672962785788108),(1533,19647258443765338347929626),(1534,106664641511558),(1535,1053962173465280650),(1536,1053944579131490459),(1538,1094498968963571890),(1539,1094498968963571893),(1540,11745443889),(1541,1053944579131261063),(1542,8412701699742423531659),(1543,864774697848676383),(1544,873794544776331398),(1545,8043465016613079097377),(1547,11806208973588706598929),(1548,67707557569739948162424879),(1549,1040450824424702118),(1550,1040455773166624934),(1551,69823878766432928203858114),(1553,711652310518341665),(1555,125908511481958),(1558,1044962121573064870),(1560,96718677547955175890878481),(1561,1139531115805270173),(1562,10671439958),(1563,127008760971399),(1569,123708951314577),(1570,927843788424085562),(1571,113260302041135),(1572,9298212923638247186507),(1573,1008893184392683567),(1575,7600896314770914394139),(1576,12987070831177165439005),(1577,1085496717980573866),(1578,113261375897744),(1579,864777995175854127),(1580,927847086958313519),(1584,986391134678106271),(1585,1026919682899566764),(1587,864790096045736000),(1588,58035339234529919429312576),(1589,1135040711928258738),(1590,12416573609),(1591,132504036835392),(1592,7084391984856363483200),(1593,102816082665626),(1594,8523413693231168536710),(1595,1094503917571063974),(1596,1094503917638443174),(1597,102816753819818),(1598,995415378779332754),(1600,1135026963334570077),(1601,11812593799),(1603,981868288160776281),(1604,927843787483856943),(1606,12322906976431257542726),(1607,981897978128842799),(1609,127005338452103),(1610,1058470170803527855),(1611,1135028616763613340),(1612,8633787863964255625246),(1614,127005405601927),(1615,8412728724089973784721),(1617,129758144512139),(1618,12987016787981905813536),(1621,12765628834750780792858),(1622,990912328639144093),(1626,1094503917571219657),(1627,129205167055017),(1629,129204428857483),(1630,1058472916629209118),(1631,65894353330339971014918343),(1632,129203220455454),(1633,15637799081),(1634,70730646931632093517660294),(1635,7158183480145334190214),(1636,9298167934925336166493),(1637,918845935957803149),(1638,837753100084912186),(1639,8670996655768946098330),(1643,37782916841612276182507549),(1644,5111771392894694571468327620935828),(1645,8671001163217602461900),(1647,8486466158037581258886),(1648,7084252339176946802713),(1649,1080990919329906854),(1651,8707921672960638042284),(1652,106664373248138),(1654,1094503917571096749),(1655,9298240006267967209642),(1656,68915929865478614002499718),(1658,98967590600824),(1659,1058472370632253579),(1660,12765628834200420999194),(1661,13355924648408021327914),(1662,9298023757610624966720),(1663,981871590655615114),(1664,37783211917454912755327005),(1666,1135040711928275129),(1669,68917073748281861346967709),(1671,124806650757288),(1672,1026923531391565992),(1674,8412526040113757872262),(1675,981870489063325789),(1676,118208103432216),(1677,1094495120471548039),(1679,1134992876058189917),(1680,8412557564211637756058),(1681,102816283967635),(1682,133603213639815),(1684,8634121186418619629703),(1685,132501755133982),(1686,1135036313881682090),(1687,131956898914403),(1688,11812593833),(1689,127005942497455),(1691,114363102224523),(1693,15436333086),(1696,10604142622),(1698,1040418382992457758),(1699,8375664084311025746090),(1701,1094495120404078731),(1708,927840490828922958),(1709,981870484633411611),(1710,8265123242997524987979),(1711,32342160285471893740584991),(1712,106394327491067840591265824),(1713,711654509138894875),(1714,6862891406993494630427),(1716,86869472043025),(1718,1008919576832639023),(1719,11806425149670160719904),(1721,16913424579),(1723,134156727763131),(1724,27808651491857247890653210),(1729,14362574876),(1733,940910601039015841510602686524),(1735,8966153572544257671307),(1740,1103484725190942859),(1741,1753191),(1743,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac0fc86350315 0xd362fe88c4830f 0x6a2213c0c706e1 0x854181858d06c6) (w 0x18d40a743498692 0xa6c18182150e4a 0xa4213891c829f 0x72a0c3c1870a1e)) (q (w 0x10be2698427861a 0x23ec29dc63500d5 0x260c2fe885d085e 0x61e0c385618052) (w 0x32ea2b1c27b1a61 0x2eb22c0c2171a5a 0x69c0da81a9149e 0x9ec128460b8356))) (q (q (w 0x61e0c3834c84a3 0xbc2308ca45081d 0x62c0ca46258616 0x131c228891c8317) (w 0x35da322c18703f2 0x62c17f84570e56 0x109c47d46578536 0x19764c185fd10ba)) (q (w 0xa432284cd0cae 0x1ac31a818703f2 0x19165228408830f 0x195e23f81111869) (w 0x10c56c86351759 0x200404c845906e2 0xa414d8abd15de 0x7e40c3806b0a1e)))) (q (q (q (w 0x15841a6466d8e4a 0x198c46245618cda 0x179a32ec5fd0cba 0x225204bc0970132) (w 0x2af40d481090c6a 0x2042288c050cae 0x25c035850f123a 0x61c0fc87250ac2)) (q (w 0x6e463d8bba8ac3 0x41c4f08a1b0676 0x18d40ca80450086 0x19b606386638536) (w 0x10c2c585a10cb9 0x143c040860b008a 0x7e42b0891d0cda 0x244014806b030e))) (q (q (w 0x10c4124081830e 0x244305466d808a 0x1a2e31a8d730cda 0x158403581870102) (w 0x17245df408183f2 0x14341ba8471072e 0x168c48e84510986 0x10c084858b0b42)) (q (w 0x198c5c3860b008a 0x1ac0c3850f0052 0x24404081f90ac2 0x7e42b0868b030e) (w 0x1cfa040c06b030e 0x1f0a0c3c17902ee 0x1f8a2b0c7d11956 0x2441fb814906aa))))) (q (q (q (q (w 0xf8c083828486ab 0xfde21a8732850b 0x140a1d4c3a90101 0xd5424c45a18ffa) (w 0x20604080290752 0x62a1aac4350135 0x1b5448543a98c6a 0xf1c1c184d306f6)) (q (w 0x1034207840b0e4a 0x35a43b0843507ee 0x1f5c0b3888f11de 0xc3420243f7919a) (w 0xfdc34d44998d46 0x1f5c035891d0752 0x1bdc01488650a7e 0xea60fc8081105e))) (q (q (w 0xea441783df0d35 0x20437b853f0fae 0x1f5c0b3840a8753 0x1745d0876087bf) (w 0x3cc1df8d7903f6 0x1ba4060870c87ef 0x23fc10b84991742 0x24741ef88a707ee)) (q (w 0x1f5c0b388cd09a6 0x212c31a890b061a 0x1ac040802910ca 0x1c946038cf487bf) (w 0x29d40c083d504ea 0x7e40a783df123a 0x1ac37b83a90ac6 0x60619c853f0102)))) (q (q (q (w 0xce610089a1182d 0x34921d4c6370fb1 0xa6c4c643df9a0a 0x102e0af877687ef) (w 0x95c12c81ed00a5 0x168e109830280a7 0x116e006811708b5 0x1022331c3cb0985)) (q (w 0x122a204c36106c6 0x2772345c36506c2 0x2e4173468d8222 0x1a6e0da81b110fa) (w 0x257a2a6c54d17b9 0x1c8c34d836d06c2 0x6ac60e469d8356 0x1ac61c68bdb144a))) (q (q (w 0x1b0e242853712bd 0x14da331c6630be5 0x169c15046d197b2 0x116e1e8845a8543) (w 0x1ff454289511115 0x1be60b6873e8ddb 0x17ce1bc844d0be5 0x1bfe0b481730e81)) (q (w 0x48237cc6f90ec9 0x6c467141218366 0x6ac0904705834a 0x1c3611f80568243) (w 0x307a38dc31914dd 0x213238fc90d0d16 0x1e5c42388490e36 0x43408786f28e47)))))) (q (q (q (q (q (w 0x1dfe18c87648ed3 0x122a3c4c3db0821 0x193c1a043a5874a 0x4060808be28c9f) (w 0x1be23d0ca070035 0x5a43cb46f98dfe 0x1aa43d846ff8ede 0x1aa647f890b120a)) (q (w 0x231a3a9c753119d 0x164466b43e187c2 0x217c42988670f73 0x1f2e430879910ae) (w 0x1f443c787b90fa5 0x1d023dcc7c70f86 0x12da3a0c16302b2 0x17f444f47dd81e6))) (q (q (w 0xc3450647f5914e 0x238c42f88ff11fa 0xefc4ea86ad1006 0x2b3c335866906ba) (w 0x2baa401c93906d6 0x1ef43eb8767061a 0xfc444c480b8f92 0x23540b3885e87e3)) (q (w 0x20960b38856903b 0xc346c586c50e75 0x20be3e1889710a6 0xc345a1887314dd) (w 0x22fc46a8d5d0f92 0x1f1a418c85911ae 0x20743e84825904a 0x21de509801a9083)))) (q (q (q (w 0x1e8a44acd5f0f71 0x35e2459c77b02d2 0x1ef245ec3bf1ac6 0x5563cc877102aa) (w 0x35e2471c15f0ec9 0xc4e1df80e90626 0x1462484cc1310ad 0x14661ee88610832)) (q (w 0x239c2318597104d 0x19e431181df100e 0xc341568b6f14de 0x29bc2c887e6855b) (w 0x12d428c82ad10c2 0x1bc435b8cab077e 0x27543738a21136a 0xf82156c5130dd2))) (q (q (w 0x1ce2231c857061a 0x118c20c85199726 0xfc441745979192 0x10bc3de46799152) (w 0x26d41df82ad1686 0x1f42156c5130dce 0x1bc433982ad1272 0x146453742ad8a26)) (q (w 0xc340b387d30832 0x2d0c4db85108a33 0x146443087bd0832 0x165c1568841077e) (w 0x15943e942ad8a1e 0x57c428450f9192 0xfec3fe850a8a23 0xc4a28ccba30a62))))) (q (q (q (q (w 0x80445e43138402 0x336a2b2c30d174e 0x272407747398a86 0xdcc1ba85028fcf) (w 0x20be06581a6904f 0x61c3be81730ead 0x21060bb87f6830f 0x23fc57f83bf1af1)) (q (w 0x22640e588a6917b 0x243e14089f091cf 0x209445f49138036 0x14c41fd85a0923f) (w 0x27242f245a19746 0x1abc35087e69253 0x10bc3eb47e78d5a 0x357c46a442f8f92))) (q (q (w 0x72c6af88fe9267 0xc3421788e71266 0x1334060880a885f 0x80448988d29017) (w 0xefc6bc88db0bfa 0x202c40e80f302ce 0xc34217898f07e2 0x244c3a5442f899a)) (q (w 0x17f442e805d00ce 0x10bc42987bd10ca 0x3cc04587dc885f 0x202e1868d3b0117) (w 0x202c40ec96d10c9 0xfec1f7858b03f6 0xe5c221846b0a06 0x209c266842f0b42)))) (q (q (q (w 0x2332217c63b019a 0x22fc42b8825084e 0x33431d84cd085e 0x202e294883a885f) (w 0x1972217c63d085d 0x6c140890b13e2 0x1743b182e900ce 0x22a43ec886702ce)) (q (w 0x10bc066863b11ba 0xc346c5442f8c7a 0x3343e1483b90a6 0x1fbe09887ee91cf) (w 0x13ec1868b650886 0x1f4c3de87d109ee 0x133447380cd0f72 0xa8c2fc47b9885e))) (q (q (w 0x110c2f281a108ee 0x1f740ff828d0112 0x26d45d582f105de 0x1cec39886b70ca6) (w 0x214c453883b061a 0x133444d88a31142 0x1d6a044c0f30baa 0x5243a0805d112a)) (q (w 0x58c0af833083ff 0x150c1bd839b1006 0x188414685e90bc6 0x26d4329873105de) (w 0x1fbc22187dd0dc6 0x13340ff84f709f6 0x7fe18680f3085e 0xfc50280c117dd))))))) (q (q (q (q (q (q (w 0x95c13c8a070ae6 0x74c28e851f0356 0x325c2b2801b0e16 0x19c3d042a3899a) (w 0x1fbc221808b03f6 0x7fc15184f709f6 0x52421784cd061a 0x1de2045c0c7019e)) (q (w 0x14a40d1801b03b6 0x15e42dd861d0622 0x110c52d873116ca 0x32ac3f786df136a) (w 0x13dc27d83bf0b22 0x1f2c430886510be 0x1ee407980890116 0x22621784cd0a96))) (q (q (w 0x22e1778a2f0c41 0x1cc4045830d1039 0x1f7437189b50ca6 0x110c0668d3b01e6) (w 0x22439287fd150a 0xb645b74089899a 0x1f1c060877b02be 0x233439d86b7019a)) (q (w 0x1334044885708c6 0x33433c4089885e 0x164420c8b408117 0x7fe3e887d30fae) (w 0x59c0e586e91689 0x20c415681ff0932 0x1754186808b019a 0x2d04156408b899a)))) (q (q (q (w 0x217c20c8591019a 0x214c42c886110ca 0x22e2ea84cd0116 0x1cdc50a860f1771) (w 0x118c46688c70b2e 0x22c45f88971192 0xa421784cd0112 0x110c1dd86da8113)) (q (w 0x34043068b6e8117 0x1b8c66086b702b2 0x21742218819019a 0x325c28c83970f52) (w 0x7fe04485fd099a 0x22e5b9858f0115 0x23d41868ba31666 0xa8e26688e910c2))) (q (q (w 0x13345d1808b0fdd 0x30458c89388117 0x237c506873b0ce6 0x1f9c42e87ff10fe) (w 0x3341cd8cc101e6 0x133404588e101e2 0x7fc27b84fb0546 0x22e21780890bfa)) (q (w 0x14c42d98af3161d 0x216c42e80f11746 0x7fc27d808b061a 0x22e21780890bfa) (w 0x57c35386511271 0x304146878b05de 0x14e20ffc0f30bca 0xa8e339893902be))))) (q (q (q (q (w 0x7fc22187dd0dc6 0x7fe266830d0bd2 0x26d41788b3f0971 0x188439d87310ca6) (w 0xc34266858f03fe 0xa8c39d41ff81e6 0x3343eb81ff0c46 0x13340458865061a)) (q (w 0x334249408b8112 0xba42fe88d30cba 0x59c3748ca483ff 0x219406687d70932) (w 0x7fc46d88a7120a 0x10bc266808b0b42 0x150c5d6408b8112 0x5846b041ff8382))) (q (q (w 0xa8e44c87c30eee 0x323a045c0290115 0xebc00d824100ee 0x74c2d9894f076e) (w 0x2c3c1fd817d0712 0x17f44628ba30dda 0x22c46688c31196 0x2d6a044c42f0112)) (q (w 0x32342bc8bb906fa 0x1cdc4f98a21142a 0x29bc2c884190e62 0x21cc655408b877e) (w 0x1a8c202417d94de 0xc4664c87d2855b 0x35e40fd83530f41 0x1d4c5048901077e)))) (q (q (q (w 0x233c17484cd0a32 0xdaa198c0891152 0x3343c687d902be 0x13ec3f784430182) (w 0x233c266833109ee 0x2cd45a143318112 0x2ec3c643af82ce 0x2e7c3738ca502ee)) (q (w 0x24041df83af0fb2 0xcc446e85a10832 0x219c46788a9099a 0xfa42178089120e) (w 0x1e32198c63f0112 0xffc3b180bb02ea 0x5d606280cb137e 0x1f640b080c10f19))) (q (q (w 0x2e7c3738ca502ea 0x23742d08901077e 0x233c26683310a0e 0x224454842f120e) (w 0x238a044c08907d2 0x146c044417582b2 0xebe49987c88663 0xcc4413847116a1)) (q (w 0xd3446640898112 0xede05d84b08663 0x16ea1f4cb8f0fa1 0x106446444058b22) (w 0x143c47e442f912e 0x124e1df8aca88c7 0x12660b38ae51685 0x143e44b836b0f85)))))) (q (q (q (q (q (w 0x1d4224bc49711e5 0x14e642987c302c6 0x2222b2c6370111 0x10c50345978c6a) (w 0x3a41858d788b77 0x9c61b782708c43 0x217c3cc88b510c1 0x197605d877a86df)) (q (w 0x2bac33cc0c10eed 0x214c453879f0616 0x14ac3c246ed9132 0x26d465587ab11fe) (w 0xdbc0608d610dce 0x1f221b7cd63075e 0xf8c42c87a502b2 0xf8c1b786ec87c7))) (q (q (w 0x23246ad820886df 0xdbc44b88bf0f8e 0x1594266859707c6 0xebc44c4209819a) (w 0x1334287436f899a 0xfa63ee83e8875f 0x26d437380c11ac1 0x110c1b783af07d2)) (q (w 0x22428084ff0fde 0x357c24b436f899a 0x13341b787f51a76 0x57c060877c86df) (w 0xca1d7c8590f92 0x25021d7c3af0182 0x13fe69d881d02ce 0x3342b283af06dd)))) (q (q (q (w 0x6a104c5970412 0x96c133836f93e2 0x2854462823b0a1f 0x1bc437585fd0d6e) (w 0x23244128419194a 0x225c4668857117e 0x159406685970412 0x18ac5d14209899a)) (q (w 0x1fbc221836a8a57 0x14c41fd86d5039e 0x73e04484cd1746 0x4a404f83bd05a5) (w 0x26d433284b70972 0xb641a186ad0d5e 0x237c3d48a0b0f06 0xb4a25bc2e90bfa))) (q (q (w 0xef43328129013e 0xdac16e8acf0cd6 0x23b43c587b10616 0xe6c2ea847f096e) (w 0xdac22183970182 0x73c69d881d0fea 0x82426680cd1ac6 0x824295893e813f)) (q (w 0x27c04484fd11b6 0xfec36a8504813f 0x22fa094cba30a62 0x27e044809f0c6e) (w 0x2220e7c37317a1 0x120447742d38a56 0xb4c067853a86d7 0x27e04f82090112))))) (q (q (q (q (w 0x22429586371281 0x59c69d42d38412 0xb4c29580cd103a 0x27e0448209013e) (w 0x24e0c3809310b1 0xe02104c20115a9 0x323407b80f5172a 0x1f442b085fd077e)) (q (w 0xfa41ae87d70f6a 0x18e404f40f58832 0x73c5a8409f8112 0x3de04f851b08e2) (w 0x281400d80cd1895 0x236c44c85fd11a6 0x23445cb83b3074e 0x22407b84fd013e))) (q (q (w 0x144c475801a85a7 0x1fd40bb82d9140a 0x214c45388a30eee 0x32424c8d3a8703) (w 0x125c40e806b077e 0x3d423143bd940a 0x1b9c4f989b500ce 0x11fc0668c230a26)) (q (w 0x33462c40f5899a 0xe041de801b01ea 0x12c41cd83b3074e 0x3d6238848d099a) (w 0x4c41b584850a99 0x27c07a89530a86 0x3dc28084fd0b2e 0x1aa07ac2d30112)))) (q (q (q (w 0x12c465a8131819e 0x2e8c1b5438188e2 0x3d41c089530a8e 0x13f42cb809f05a6) (w 0x3d604480f70a02 0x2314169ca050035 0x1dec16c85fd132a 0x254c1d983a71212)) (q (w 0x215c45f88c9172e 0x3d44618897119a 0x165c07b84fd0a02 0x18e404f8089099a) (w 0x189c6b940898112 0x27e1b383650bc2 0xa6c58840898112 0x322400d40f595de))) (q (q (w 0xe0631d850681ef 0x2a141cdc5290925 0x1cc422183bd9442 0x212418c872316ca) (w 0x211c42687971066 0x3bc35743e99072 0x1f4c45d82d9158e 0x118e48287ad0f0e)) (q (w 0x362c31180670621 0x99c1a286af13aa 0x3940be446388c6 0x218442f87990f7a) (w 0x118e38a846310a6 0x5d43b381690f1d 0xad4570415582aa 0x5d64f081d304c6)))))))) (q (q (q (q (q (q (q (w 0xc140ba846300a1 0x33c14d819513c2 0xfa464b80cd018e 0x141c26680890702) (w 0x2eb46cc819482eb 0xa6c1ef818b15de 0x5d4392839708aa 0x2241c083e9192e)) (q (w 0x5d6283851b099a 0x5d60ba80cd02a9 0x5d2131c51f0a0d 0x28b438d41758182) (w 0x1e5c41988490926 0x35dc41c8847109a 0x11ac23b87fd0a52 0x224266838102ea))) (q (q (w 0xfa62358b6882eb 0x5d428c80891305 0x162c10c882e88c7 0x142c1fd83ef018a) (w 0x83c5368c468903 0x1441fe83f50c76 0xfbc23189e704c6 0x14641f4850b07f6)) (q (w 0x12040ba8c970a0e 0x5d428c83e908c6 0x27c20bacc970a0e 0x35bc028834504b6) (w 0x1cec35b8507192e 0x233c3d1831907c2 0x14646484cd10ae 0x5640b4865d0f8d)))) (q (q (q (w 0x83c028834c841f 0x215c3d188cd0702 0x14641a6405182ea 0x18fc0ba88cd00a2) (w 0x26cc6b740518a0e 0x666060819882eb 0x662107c64b065d 0x666066863b121e)) (q (w 0x4e40448bb71425 0x33400d8051025e 0x164043412f8332 0x26d425a8cab0072) (w 0xefc20d85150dce 0xffc4c0882e8073 0x52401c87491742 0xe641a87df024a))) (q (q (w 0x16602e890f0e91 0x20fc26680390f76 0x1eea01cc8470c76 0x21e0a581670176) (w 0x20e4419883f0072 0x224028863b025e 0x341403e81948073 0x33c0c780c70182)) (q (w 0xe601c807d83a6 0xe4044807d1079 0x3dc5788c548073 0xe409780510112) (w 0x6c0668a1281ef 0xe60448039024b 0x2edc0218103034d 0x7cc039419992f6))))) (q (q (q (q (w 0xc0c3948671050e 0x4dc190813b064a 0xa6c0ff80cf0332 0xe407b812f00a2) (w 0x66418281ca8073 0x3de41e88cd019e 0x21e4198087107d 0x53c1ef810706e1)) (q (w 0x18ec22a80511306 0x1c943fe8089150a 0x3d44c1412f8072 0x1c943fe8089025e) (w 0x2467840398072 0xe631e8038825f 0x124c30e8aed0345 0x26d450a8a5b0e62))) (q (q (w 0x2d9425a83170dbe 0x1fba09dc591077e 0x53e27b84fb1a16 0x1c4c39886151771) (w 0x16443838a211356 0x202c24941a38832 0x110c0a7883f0346 0x20cc424884b0276)) (q (w 0x210c41c8847109a 0x311a09dc54b099a 0x19c439081f31456 0x4e400d8303001e) (w 0x6640838321064a 0x177c06780cd00de 0x53e03e8543029e 0x33c577872b0331)))) (q (q (q (w 0x330c2b9414f829e 0xa1e08181aa84c7 0xe409d814f0c81 0x1daa09dc08900a2) (w 0x2c9c2bd414f87fe 0x156a18bc8a91142 0xbf2197c39303aa 0x83c4c98103034e)) (q (w 0x41c143420f8c96 0x41c08180ae850f 0x5d60ba8a6e869b 0x15bc3aa80310771) (w 0x28dc0098413083a 0x6641828321064a 0x1f440f8267019e 0x133468580f10712))) (q (q (w 0x231c42b88cf1186 0x33441240139192 0x133400988bf01ee 0x225c42b883d119e) (w 0xe402880890276 0x1f8401b82028027 0xcbc37d84550d12 0x14b411487fd150a)) (q (w 0x68c565857d0a52 0x20fc1df85910116 0x211c42688491096 0x152c2ea84cd1072) (w 0x98c2ac40318492 0xc7c107839303aa 0x6a018c63f0062 0x66201bc83f0006)))))) (q (q (q (q (q (w 0x209c0188037063e 0x4c04480390c7e 0x27f2018c0cf00a2 0x14a42b9857b04ee) (w 0x83c0ea832f1a52 0xc40f4037863e 0x209c45f81a3006e 0x232446685910c7e)) (q (w 0x225c467883d118e 0x14404484cd0062 0x83a001c0130072 0xc392898307be) (w 0x2bba009c08900a2 0x3d2018c7250e56 0x1ff44c180310026 0xe04480030e4a))) (q (q (w 0xc0c009c213034d 0xa6c0678199026e 0x18ec2d089828063 0x260a01bc0890006) (w 0x31c09085810a62 0x22401b8003019e 0xdc0448124806f 0x2c8c2ef8bea806f)) (q (w 0x854107864b05fa 0x4dc59480308073 0x13ec39c8a8f0072 0xc6001821500a2) (w 0xe61fd83ef13cd 0x1f62358471072d 0x209c2d080390a06 0xc601b80030062)))) (q (q (q (w 0x22e3ac81630f9d 0x31c06782870315 0x14427b84db01ea 0x14601880370006) (w 0xfbc2c5821900dd 0x1f428180f507f6 0xe00185a1104e 0x1f623584771aed)) (q (w 0xdc01880510005 0xc610b806e8007 0xa01bc6370005 0xedc5cf40518a56) (w 0x3d61df8ca50dce 0x3de3c7816d0e85 0x49646d81670fad 0x32944c1890f1091))) (q (q (w 0x2b4400d89b50dce 0x211c3dd8c451426 0x20cc3cb81711072 0x1b9c2388b9e826f) (w 0x18d44248ca501ea 0x20fc0e78171026e 0xc26687970c6e 0x20f441c83bf1066)) (q (w 0x52a07ac089108e 0x2e7c37385150182 0xb4c42241378832 0x1dbc16c85fd132a) (w 0x4dc25583b3074e 0x20fc31a80871092 0xefc07a84fd172e 0x20e44258833108e))))) (q (q (q (q (w 0x2242668843107a 0xb8c15140878006 0x214c45388a30eee 0x27840378aee81eb) (w 0x21c14d862f0c4e 0x1444c140878006 0x312a028c089010e 0x6c07a80cf00d6)) (q (w 0x3341f180c1019a 0xdc09485050072 0xc31a807d099a 0x66201bc051010e) (w 0xdc1948039819e 0xa01bc00300a2 0xe04f80370c72 0x2ce201bc74101ed))) (q (q (w 0x69a028c0f11a16 0x1f5a03ec0cf018e 0x95400d40878556 0x27e0ae874a8113) (w 0x1f0207ac0670035 0x271451e40f780ce 0x3de07b886a8253 0x4de21b85c717f1)) (q (w 0x4ee0a689391ac9 0x1bc20a5c05b0035 0x13409f416d9696 0x14627480508317) (w 0x68e24d849f0d81 0xdba0e7c9ad0a2d 0xd146b781d584b6 0x19c4fd88a48407)))) (q (q (q (w 0x33c06386ee841f 0x98e10b8a068453 0x348213bc2810d21 0x7b42de42a38216) (w 0xb8e50381f88557 0x29e43bc82771149 0x11c3ea82ab0a6e 0x334109821704ae)) (q (w 0xb540e982e30452 0x34068427783f2 0xc3c3ea431f800a 0x7760ee824c861f) (w 0xfe2197c5cb1171 0x8a453c83d30a6e 0x20b41878067114a 0xcbc21a81f904ee))) (q (q (w 0x9dc4168067114a 0x83c0fc4229861e 0xc3c13b882d0452 0x20b4187875f065e) (w 0x1adc513420f84ee 0x78c2f842298de2 0x7760ee859a84ef 0x2ae2187c05700e9)) (q (w 0x10640e7432f821e 0x162439e840e839f 0x12d21b8c21504b2 0x3bc374438189a6) (w 0xede02e87bc8767 0x1f8a14cc2991a45 0x145c42c43b9819e 0xfa6040886487c3))))))) (q (q (q (q (q (q (w 0x84c5318c73001d 0xff60e9855a87f7 0x12ea21bc0710881 0x34dc5eb44418dba) (w 0x8840028cde88c7 0x2a6469b804888e3 0x1a2c437404987a2 0x4400a80168903)) (q (w 0x93e087824e8933 0x4ee16e813b1079 0x3ba16ec26f0b81 0x82c33e40ef89b2) (w 0x127e528801a8937 0x2afa255c25b04ce 0x134c28944b189f6 0x6e40de8288896f))) (q (q (w 0x136e1208a508973 0x103420783c317e9 0x106428b44fb9292 0x140e10a8a4e8a03) (w 0xbfe17f87b705f9 0x11ac25e809908b1 0x123c24886c08133 0x130c08c84c6891f)) (q (w 0x40c08386f28233 0x1bcc3b485a28987 0x79a282c0c30192 0x23a402941e78426) (w 0x1f44c245078592 0x2224283895918f6 0xb3616685078592 0xc6c4308159126d)))) (q (q (q (w 0x298412a812f04b6 0x1f4c18288e91112 0x74426187ad01c2 0x141418182cd0392) (w 0x97c17e42cd84be 0x1c9455e425f859a 0x8540c781d31046 0x141c17982cd8426)) (q (w 0x33c379425f84be 0x180c45b42f3818e 0xbc1e8830e8637 0xb0a187c3ef192e) (w 0xdc419a80dd17fa 0x6d405a89ff0d02 0x376207802107b6 0xb7c165830319b1))) (q (q (w 0x8405981b48587 0xfcc097833580ea 0x33fa1b8c4af078e 0x4ba261c4331532) (w 0x2c605b80b1036a 0xcd205bc4af0a4d 0x2a6420784af00aa 0x2adc07843358866)) (q (w 0x4bc19a8527026a 0x310a09ac4330986 0xcd6219840f06e2 0xdec23b84790585) (w 0x96403a802f01e2 0x18dc1ed84630082 0x10cc29383ef026a 0x9f419a812f1886))))) (q (q (q (q (w 0x1d209ac27904e6 0x254423b847901ba 0xfbc187850b1996 0x37405f80f081bb) (w 0x4bc2d981350e66 0x18dc19a852707de 0xa04219840f1886 0x2fe13e827904e6)) (q (w 0x149c274830f1529 0x18dc21983c3095e 0x2fc21680b081bb 0x310c13c827301ba) (w 0x18ec31f82888163 0x37c0468a88817f 0x1d41f984af0a4e 0x2fc0dc81ed03de))) (q (q (w 0x6ca046c0b10866 0x1d4015842d1302 0x236219808d047e 0x840d9820505a9) (w 0x10cc2078a6d00ea 0x12b425c85f90952 0x6cc0d882888043 0x18fc1f98020817f)) (q (w 0x2c431b84af0c76 0x8fc07880568043 0xac2078075070e 0x1a0416a40578866) (w 0xdec23b80b513fe 0x149c1f783db12a2 0x37c11f872081bb 0x325c01780a500ea)))) (q (q (q (w 0x48431f80b101ba 0xfbc1ed863b00ae 0x18dc21980210a4e 0x1aa2010c433081e) (w 0x22ac4eb85ff1ac6 0x8f425f80c10076 0x18fc266874514da 0x18ec29380f106f6)) (q (w 0xf4c03a84af005e 0x840238041078e 0x2c431b8433011a 0x2a543868ab68043) (w 0xf44257852709d2 0x310c21980210786 0x21940ac87b08043 0x2324079884880af))) (q (q (w 0x2966078858811b 0x932058c0cd0ced 0x180410740dd84ce 0x4d622184ba81bf) (w 0x8161e982170b19 0x140211fc3cf0a5d 0x99c32c427d999a 0x28fc265428984b6)) (q (w 0x9d40ec42c38992 0xa441288253061f 0xcd6208886a8523 0x1df43e4815f0149) (w 0xfcc66540a58066 0xe1e12c801a86e3 0x28621e3c8b10f91 0x30721f7c117020e)))))) (q (q (q (q (q (w 0x37c469442d8da2 0x1402783b088c7 0xec610a8588809f 0x237444c83130f49) (w 0x286441f88bf11aa 0x11e6204886a8627 0x19cc4be814d0fa5 0xe7c13b44ad8d6e)) (q (w 0x33a41318cf6873f 0x8c2131ca9d019a 0x1042257c043140e 0x130e1bd84bf92e2) (w 0x32b2282c0cf0801 0x1334269889708a2 0x1e7c0cc830515d6 0x214c25082d901aa))) (q (q (w 0x100428286790052 0x18ec44c88a9114e 0x602283c6351ae6 0x2cc0ca42318462) (w 0x1452118c2310a17 0xa1420988cd0766 0x2a6408783ef022e 0x1e2a142c90b01c2)) (q (w 0xad400782e50bfe 0x20042a9803b031e 0x11c522841114f2 0xa6c0ff8d37046e) (w 0xece49086351ae6 0x1141428a790bd9 0x248418283b30606 0x6521d9c6350536)))) (q (q (q (w 0x142c3c543ef8122 0x654063803b0bfe 0x8c21d9c6350766 0xecc040878b0182) (w 0x1fac0a542318c6a 0x1a3c21a85d30eae 0x2cc05c87f70f92 0x8c6118877d0536)) (q (w 0xece0ca80c70ced 0x221422584731aed 0x29142fe88d30cee 0x7fc46d83b30d1e) (w 0xece31a8d730536 0x291423984691aed 0x31c0ca868f110a 0x11a66b9829b03fe))) (q (q (w 0x1cac0fe86471199 0xc142d781fd8bd2 0x242c0ca83ef176e 0x6c35b855087df) (w 0x145c3b087eb0de2 0xc1420984350ba6 0x17fc1f789210d1e 0x11a401d829b02ee)) (q (w 0xec5b689230c6a 0x8c4069863508d2 0xc140fe43ef8766 0x31c5b641fd88ce) (w 0x242c0ca85af03fa 0xa146c7880083fb 0x24843478305148a 0xfa4040817703fa))))) (q (q (q (q (w 0x8c406983b307de 0x18d46b9829b03fe 0x15642e68a2283fb 0xca0ffc1d70722) (w 0x25ea019c0c9017a 0x104c2c2851702da 0x33c5b6840f0822 0x9469282cf017a)) (q (w 0x7fc3928033103a 0x25040fe863507be 0x18ec28381fd03fe 0x2b0c2b940338052) (w 0x2eda0b6c98d0ab2 0x178c68284c10c52 0xa6c1ed8725157a 0x19020fecd25000a))) (q (q (w 0x25ec1818cff0652 0x7f4526807f0b0a 0x103c25f841102da 0xa6c01180cf0192) (w 0x1e0128007000a 0x15dc0fe81d702d9 0x103c25f8411019e 0x18dc68280250536)) (q (w 0xbfa003cd25000e 0x17d43148a9100a6 0x5b614d85e31a0a 0xcc01480070a09) (w 0xa6411b8466800f 0x11cc245840083fb 0x2eb42fc85530bba 0x7f405789210c52)))) (q (q (q (w 0x8c614d8007037a 0x3564160890315b1 0xa6c43580070462 0x1c0c18b4231839a) (w 0x5d2142c8a301ba 0x225c3e184d902b2 0xc0c0baca9f021e 0xc8c454828503f6)) (q (w 0x22844518d591662 0x5d43cf4285860a 0xc9c19283031152 0x24841828285041a) (w 0x14a429888231142 0x228c14d8aef1aee 0x7340e2802910a6 0xcc11881d30036))) (q (q (w 0x302400d4175800e 0x19a43568d6f068a 0x1e7c3e18159029a 0x2bc070834d021e) (w 0x214c14d82990606 0x54429c420d8052 0x1f0a118c1531456 0xe5405982858816)) (q (w 0x99c1a88231015e 0xb3400d801f161a 0xc1410681fb05ee 0x214c451886b000e) (w 0x5d416481c50052 0x119c057401f8066 0xa6c00f817593c2 0x31c200401f800e))))))))) (q (q (q (q (q (q (q (q (w 0x3b444b42ff815e 0x1f0c18f814d1a96 0x1002076c7e910d2 0x71c34180ed019a) (w 0x1ab400c854b0cd2 0x35bc13383510e4a 0x864118801b02da 0x7b40f982ff03ce)) (q (w 0x8dc6ac81db05ca 0xae410681fb05ee 0x7c0c78175060a 0xa444e88a310a6) (w 0x6600380330536 0x1adc373820307c1 0x110c24186d90dae 0x17dc32086291aee))) (q (q (w 0x2f94570401f860a 0x29e401d831f003e 0xb9c0dd816d0e4a 0x7e0c78921056a) (w 0x343c2b9855713fd 0x2612076c2e50182 0x5b43928a79003e 0x248415a82e70376)) (q (w 0x2c7c18f4175831e 0x5b43928a7902ea 0xdf407682e70376 0x86402384111236) (w 0x1a3c20982f7046e 0x248415a818f0536 0x15e2ff805682db 0x554060803b13b6)))) (q (q (q (w 0x216426a89b082eb 0x19ac07788670c6e 0x1ef442b8799029a 0xc9c076801e838f) (w 0x1f1c2c580ef0fb2 0x17040a6858f063a 0x99c35686af0cd2 0x11448d82b512fa)) (q (w 0x71c256871d06fa 0x24841828107022e 0x96400d810f01c2 0x63c167829b0606) (w 0xd0c49587d2803f 0x10440ba81c7003e 0x41c0878117008a 0xb3c0b6830301c2))) (q (q (w 0x104c4908305031e 0x145200fc29b0d1e 0x6c60c8d6f12fe 0x96c3638a870866) (w 0x1ab40218413068a 0x1d044ed40ed8dce 0xf8c0aa84330182 0x1f2426a851482db)) (q (w 0x3bc4d587d90c6e 0x6a077c6af0d6a 0xd146b7825b150e 0x1f4c18e87c701de) (w 0x5b40768669029a 0x104c49083050536 0x45c087810701c2 0xf8c219874a81db))))) (q (q (q (q (w 0x1ef43cc81c702ae 0x41c087811701da 0x104c490830501c2 0x2af2076c29b0d1e) (w 0x104451a87250912 0x16b42a48d1481df 0x3bc0e685530bc6 0x2c0c11b80470822)) (q (w 0xa6c00f80ed154a 0x18a4682401f9242 0x2af2076c29b0bc6 0x3be0d381ab06ca) (w 0x63a0b6c97b08ce 0x3b655e80ed1046 0x87c0e3c5851469 0x1bc0c782cd039a))) (q (q (w 0xb040fe8d0f0532 0x5b407681ab0b5e 0x14c40e341db803e 0x76c1648053043e) (w 0x16bc14c81fd0582 0x3b42a1806f0356 0x1c00c801f02da 0x103a003c0330052)) (q (w 0x112456240199292 0x5b200fcc9f0866 0x151c00e40339242 0x115c22880d0803b) (w 0x1ef40ab874a80a7 0xd2a01bc0370f32 0x43c1a740ed817a 0x5b60c684b082af)))) (q (q (q (w 0x198a0e3c68b1449 0x64c01041db9406 0x64e26d83b08043 0xe5a027c1b7009d) (w 0x70c09741e78d16 0x70e0cf8674825f 0x8fa0fec10f07f5 0x14257420d8022)) (q (w 0x4de2188136843f 0x343a118c9ab0a01 0x168a11fc3270646 0x2f7c20642b9822e) (w 0x2c2c3eb42ff9236 0x5040aa43178f92 0xf40a3431d82a6 0x212a091c123023a))) (q (q (w 0x33e20a3c76f05b2 0x48c18e432381e6 0x3124467431d82a6 0x4960928864864f) (w 0x63a1a5c6c50e11 0x7260e4877303da 0x2e2a1a6c4d31151 0xc64426434f8886)) (q (w 0x5021cbca090f2e 0xd3444b41238246 0x9ee13d830e8283 0x762c3801d0b19) (w 0x34da116c3d10459 0x99c00d430f8862 0x23e1ea808e869b 0x2ff404881ab0bcd)))))) (q (q (q (q (q (w 0x114459183d5098e 0x105c6cf43b192ca 0x70a1d9c5130a2e 0x1f5a000c1a10002) (w 0x3340d0c76705b2 0x33468c41c38182 0x2861ce80a087b7 0xd021cec3830c21)) (q (w 0x1cdc35b8a150b6e 0x33043eb43e18e76 0x2dd423583ac87d3 0x25445ba43ad871a) (w 0x29e4207842b122e 0x1f043e68d3b071a 0x129c38f8d3a87df 0xc54a84e509c6))) (q (q (w 0x276c3e087cd07de 0x23121f7cd410faa 0x358c3cb43fb81be 0x1e7427a440b81ca) (w 0x20f220bc4fd0f4e 0x214a205cd5b0816 0x1d52234c79f0616 0x1702239c85702c6)) (q (w 0x107416e44ad8c9e 0x12be014879885bb 0xa1442944b185b2 0x14540508512850b) (w 0x1ab437383450686 0xc2c33586690cca 0x130631b88da8143 0x1d8226dca750005)))) (q (q (q (w 0x1d9227ac7b102f6 0x14c404b44b18962 0x141602f869889fb 0x1bdc283c1d7186d) (w 0xb5427e85311492 0x19241f5450b923a 0x33ec032854f0bb6 0x2884126856d05e2)) (q (w 0x19610089550d42 0x1d943be81710ee1 0xfae0b487a4849b 0x91228cc2df18cd) (w 0xdea28fc4330862 0x50a295cbc7196a 0x134056852d857e 0x248c42a452f801a))) (q (q (w 0x29229dc0290a73 0x12ea2a7c0290192 0xb7c11a455181e6 0x100c00382d48aa7) (w 0x11ce23987c685ab 0x15863c5815f0fad 0xf322b2c0051815 0x2f42a743cd84ce)) (q (w 0x15b649782568a9f 0xa6c55e809500fd 0x25404886ba8adf 0x1f340ac87a68aef) (w 0x3040aa457b90b6 0x17ec107457d8052 0xa405981548b03 0x14ec0ac86f48b0b))))) (q (q (q (q (w 0xac010807a8b0f 0x1032015c4330016 0x4401080790082 0x10cc2c2802b0b0e) (w 0xdc0aa83e302a6 0xae2be80290af6 0x32022bdc57d1b05 0x33222c2c4cd0992)) (q (w 0x2222c3cc8108a2 0x80a2cbc25b04ce 0x360c3d480cd0afa 0x166e3d886af0bfa) (w 0x16866c180cd0d09 0x168e0238a070036 0x1ec42fe8a070f51 0x17f42d187a88b5f))) (q (q (w 0x1c0424945a38f62 0x14c42bd87ab0406 0x33438587a30a52 0x360c3d787a914ea) (w 0x16d43d885fb0bfa 0x358a2bdc5a30f66 0x19fc0fd82f1019a 0x1e4435080650f56)) (q (w 0x19653a87a30f36 0xd042dbc0c10961 0x1ebc3d480650d5a 0x1ec42fd85fd1b06) (w 0x15ec00d82670b46 0x6b41f08b4e80cb 0x1ea433f87ab0b22 0x6c2fd85fd0f5e)))) (q (q (q (w 0x19402185970b5e 0x1ecc3d8879b0f22 0x84c2d740658b46 0x1943cb85a10036) (w 0x15ee0dc8a8a80cb 0x143d88a070101 0x168603286370f4a 0x33ec3d18a751b05)) (q (w 0x299c38585290a6e 0x85c3d5859b0102 0x1ec40fd8043008e 0x18dc3d285b5000a) (w 0xc022cdc5a100ca 0x27bc33f862d008a 0xf8c0bb82e08603 0xcf43d8827105c3))) (q (q (w 0x10642cd801b0f4a 0x19603286370f4a 0x166e1cb8921087d 0x168e18285a18f62) (w 0xb863d2833d05c1 0x168c31b87a504e2 0x16822d1c0650f62 0x168c20c87a50c6e)) (q (w 0x8c22d0c065060a 0xd1c5c486b50c1e 0x1ec46c185b70832 0x2040e9825704b6) (w 0x1ec431b87a505c2 0x166c2d08795000a 0x12bc3d88065060a 0x8c62fe87a880cb))))))) (q (q (q (q (q (q (w 0x29e46c144af8f62 0x12be032879f095e 0x165c09d84b11289 0x1e64060878f0afa) (w 0x1ebc01480cd154a 0x11c1e885fb1b06 0x1943cf84af008a 0x24841cb40658f62)) (q (w 0x1144b244af860a 0x72c2668c810b0e 0x360c3d782e1095e 0x18ec3d287b10bf6) (w 0x18f43cc86350f66 0x360a032c0650f5a 0xa742f342e188aa 0xe4c6c142e185c2))) (q (q (w 0xb8437a81d70ab6 0x8c63d8823100ca 0x7d62ab81f519c5 0x8c4032806f1b05) (w 0x30c06486f480cb 0x73e0e7897c8463 0x1963d88065087d 0x212a0c9c19319dd)) (q (w 0x3ec37b42e1917a 0x84c59b40fb81fa 0x79a07eccc703fa 0x266400d41fd874a) (w 0xe3461384c2874b 0x2fa221fcb750896 0x1b8425a44af892a 0x12d614a807e8963)))) (q (q (q (w 0x2902261c32912f5 0xbc41a281fb1812 0x19ac33486a30d5a 0xba4014886511fe) (w 0x236a2c3c7d7029a 0x242c31b863500d6 0x165e0148865061a 0x1144558847d1509)) (q (w 0x38c07987b1119a 0x33c2cb459b81c2 0x1f5c392859b0b0e 0x64e10a81928b0f) (w 0x9fa0fbc20d03ed 0x2ffa106c25717c2 0x20213fc411008e 0x285a2cbc1d103a6))) (q (q (w 0x29ec361459b884a 0x1686253810b195a 0x31622d1c23d1a8d 0x168c17e45af8052) (w 0x168e0e982531a66 0x1ca415e868110c5 0x1f8c04a825703da 0x281c105821700fa)) (q (w 0xa40e9885b10a2 0x31dc431420b9a66 0xa41058025019e 0xa4431420b83a6) (w 0x319c12089ee8b6b 0xa544f881f1046a 0x74c014885b18f2 0xa4c1dc42418416))))) (q (q (q (q (w 0xaac5038217046a 0x82c147802910b6 0x9042da89f10482 0xeda105c029102a) (w 0x10344298c75019a 0x85e14085d10e96 0x2664002804719c6 0x26940e982a104ae)) (q (w 0xa440a820b0a6e 0x331c0518c828483 0x81c17a82f91a22 0x14dc42d88510482) (w 0x28e01488150416 0x31a40da82b50095 0x12e01488510426 0x8840d980b31521))) (q (q (w 0x11c10b42218052 0x21440fa822104ae 0x942d3804b134a 0x14dc1fe80a31a66) (w 0xa440a81d30416 0x12e0148815140e 0x34cc4f8829504f5 0x85e2ff88548147)) (q (w 0x1462110c04714f2 0x17ba120c02903da 0x219403e8221019a 0x21443a58a070a76) (w 0x33ea110c029102a 0x215c429831d0696 0x11c6a58a7909b6 0x20cc50381fb0086)))) (q (q (q (w 0x31c03780330f7a 0x82c42f80cf019a 0x14a415d8241056a 0xa5469981d303ea) (w 0x9cc13c8c670096 0x88401488150502 0x27c40148865042e 0x1792025c029102a)) (q (w 0x118410d41f594e6 0x82e3c087770946 0xeac40d84851665 0x128c25387810c36) (w 0x1e32110c63b0436 0x88611082418c6e 0x12b213dc4511751 0x107413783e1169e))) (q (q (w 0xcfc101428f8b22 0x187c39d83e10d6e 0x182452c42938c1a 0x265c155c61f0d66) (w 0x16441498afb07c2 0xaee3b7830d0f0a 0x1d94147873f00aa 0x1e2c3b7830d100a)) (q (w 0xa3e3c283bf0b22 0x1794687848507ed 0x2e6c192832115de 0x83c067829b0332) (w 0xbd63c587750bf6 0x1cc422183bd041d 0xc6438d8b650bf6 0xbd43b242f989b2)))))) (q (q (q (q (q (w 0x1dd4547828f05f2 0x82c3c584a30f02 0x18fc3b885230a42 0x18dc3c6863b0f0e) (w 0x1682147c2210f0a 0xe9217accad08a2 0x1dac070802314ba 0x2f0c1dd83cb165e)) (q (w 0x1e143c0896508a2 0x1dbc18685810ede 0x1dd454784a705ea 0x1dc428d878b0f02) (w 0x18ec3c385910c7e 0x8843c286370f1a 0xaea17ac28f0ef6 0x187c2f4873f1aee))) (q (q (w 0x2884389873105ba 0xfcc54285290af2 0x83c4b284510776 0xbd403283190bf6) (w 0x1e1c2c8828f0ef6 0x146c29187710f1a 0x18fc31b85210c76 0x128c3c08775151e)) (q (w 0x82c11087850f16 0xdd41ce420b8436 0xc271871e8443 0x37c3c1428f875a) (w 0x3cc22589288577 0x9ec293877b193e 0x29bc30f84cd0bd2 0xeac31d87870b22)))) (q (q (q (w 0xc343c0877502a6 0x58c39f86370f1a 0x1dbc066820b0ece 0x28bc177427b8ee2) (w 0x1dec2c780f30c3e 0x1e14298808f1946 0x18dc3c6830d04f6 0x1e0c067876b0ede)) (q (w 0x1d9c3c580c70bfa 0xeac06681550ee2 0x99c1498340811f 0x1c2c651876d0b1e) (w 0x1e0c3b887870a62 0x149a13dc78b0bfa 0x187c26686091706 0x9ec3c2859114de))) (q (q (w 0x1a943508a150d5a 0xc3431d8787011e 0x1dac3b786370f1a 0x1dc43c580c7019e) (w 0x23e1d5820b02a6 0x1e142c8850f07c1 0x23c39d86b704f6 0x1e0c06380cf0ed6)) (q (w 0xeac31d87870bfa 0x18dc3c6830d0f16 0x1e12047c7710ede 0x16fc3bc85910a62) (w 0x95c50a825b03e2 0xc3410181d30d66 0x7c62ae87870ee2 0xeac047863b0482))))) (q (q (q (q (w 0x25943bd42418ede 0x1ddc56584930776 0x30b42948a210f0a 0x74c4d286ad18f2) (w 0x18dc3c6830d0406 0x23c3b787710482 0x90631d87870756 0x30b41c48a950005)) (q (w 0x1e040f881d3140a 0xeac047863b0eea 0xa3a0f8c2410ede 0x9040f8878d09f2) (w 0x82c1d587750f02 0x14c49c877a83e3 0x19a4033877716ea 0x18dc3c68b7f0d5a))) (q (q (w 0x33c0f8876d04ce 0x1dbc06687670ee2 0x18ec3c383ab011e 0x6a029c21b0416) (w 0x35bc1a2878508da 0x19a44ea86ad14de 0x13a40aa814d0cd6 0x1d9c3b8863b0f0e)) (q (w 0x23e2668053019a 0x7c60018403000d 0xeac3c68053011e 0x14c27481f0811f) (w 0xa6c15c876a83e3 0x19c00d8d1b018e 0x243454a83830eee 0x1e043b280e50ef6)))) (q (q (q (w 0x14c06687670eea 0x23c1d581f10416 0xc640f88764811f 0x3963c68771011e) (w 0x1d9407280510575 0x1e043c6808f0632 0x23e31b87710eea 0x31c3b581d10511)) (q (w 0x6c3f582670036 0x1c2a072c25b04ce 0x1e0c510801b0736 0x29dc2fe871300ce) (w 0x1ddc00f877b01ca 0x1dd43c084330872 0x14c06687670ee2 0x1e1c2ba878b011e))) (q (q (w 0x7c631b878d0c76 0x86e3f580cf0ed5 0x1d9418c80e50ff5 0x7c42938153031a) (w 0x1e1c02987710b22 0x23c31b878d0c76 0x86407740e58416 0x1e0c4f780c7019e)) (q (w 0x17ec2fe858f041e 0x1d9418c84ab0ff6 0x14c3b88153031a 0x18dc3c6863b0f0e) (w 0x7c607287850f16 0xa6c22589f903f9 0x327c3c585fb041e 0x1e140f885270866)))))))) (q (q (q (q (q (q (w 0x82c3ba878101ca 0x1dea072c08f00a6 0xa6c1d889f9069e 0x1ab41078783136a) (w 0x12ac1a285fb0bfa 0x1e3418c87870eea 0xd141f082aa83e3 0x99c10d801a8483)) (q (w 0x1644063824104b6 0x1d9418c81f10f0a 0x104c2938153031a 0x3343b3877101ca) (w 0x1e3431d878700a6 0x1e2c105808f0c6e 0x14c4651876a811f 0x1e0c3c280c7019e))) (q (q (w 0x17f42c78591041e 0xeaa072c2410bf6 0x39418287750072 0x1e1c3c5826f02c6) (w 0x9bc0b180e50efe 0x1e343c5808f0e7e 0x3343b380530c6e 0xe631d87870ee2)) (q (w 0x31dc10740538c7e 0x324061814e811f 0x1df419e824d1846 0x1545f740e5830e) (w 0x83a0a7c429097e 0xa43b84187980a 0xab410741f181ca 0xd9c1b18c948417)))) (q (q (q (w 0x1d840b288da8437 0x152415b41658fae 0x9ee2f3820e849b 0x2441c68aab0ded) (w 0xa3e64986f7043e 0x100c06fc00701bd 0xb8a147c28f11f2 0x24414742ab954a)) (q (w 0x18a45cd428f8556 0x25c2f1880117da 0x18fc432429f853e 0x1d843eb816302ca) (w 0x15f402b803a82cb 0x396072877080af 0xaae3a1815f0e7d 0xaac0b981630ecd))) (q (q (w 0xab656f88fe8557 0xade079830d05dd 0x64215dc30d05e1 0x1451a844914a6) (w 0x22041e8891b11c2 0x56e0ad844e8323 0x91e1e884f1048d 0x56c0f880bb0f9d)) (q (w 0x91c3d4844f02d6 0x211447d819111e6 0x25242248b6314a6 0x28d4206891b0826) (w 0x23844408c4311a6 0xd5447a83d1000a 0x1f3c146823882b7 0x2f1408885350bca))))) (q (q (q (q (w 0x2ab44798ccf16ee 0x2d8c422837911ea 0x23842248a5311f6 0x5ae44083d106ea) (w 0xf440b5872d11a5 0xf440028a3506aa 0x10320adc15b0036 0x23843d4815b1292)) (q (w 0x56e44f83d11102 0x1f5a0b5c9ef041d 0x1144107419196d6 0x8e614a820e83e3) (w 0x83a123c5e3041d 0x179410742958bc2 0xbd6298820e85c7 0x117217cc5d50a6d))) (q (q (w 0x2464107431d8baa 0xd06225820e867f 0x117a1a5c44d041d 0x115c107434f8baa) (w 0xe6e22a820e8707 0x83a14dc29b041d 0x17544f4429d853a 0xeae53a820e873b)) (q (w 0x83a1d6c5d50a69 0x2a1410743b79562 0xef6581820e8773 0x83a1e5cb33041d) (w 0x1ff410743e1929e 0x10a6400820e87e7 0x83a1b4c369041d 0x206c1074449921a)))) (q (q (q (w 0x11365e3820e8897 0x83a227cbc3041d 0x31ac107445196e6 0x115e682820e88ab) (w 0x83a22ecbad041d 0x2024107445f960a 0x11b6692820e88c3 0x83a242caef041d)) (q (w 0x63c10744ab92f6 0x1366338820e831f 0x83a26dcd73041d 0x352c10744f99aee) (w 0x14662d6820e8a1f 0x83a196c32d041d 0x1fc107452192ea 0x148e33f820e80ff))) (q (q (w 0x7e2298cced041d 0x17541fc41f98baa 0x13162ea84c487f3 0x83a29ac681041d) (w 0x182c10745378b72 0xf7e1ef820e8af3 0x83a0cac195041d 0x1754150411b8236)) (q (w 0x116e2ea845a8543 0x83a04bc097041d 0x17cc10740038006 0x16064b2820e8afb) (w 0x83a2d0c921041d 0x1c7c10741998332 0x16b6552820e8b4f 0x83a2dacbcf041d)))))) (q (q (q (q (q (w 0x31e410742cd859a 0x16e65db820e8b6f 0x83a231c5d508c5 0x3bc1074007800e) (w 0xce019820e81df 0x83a216c5d50859 0xfdc10745bd93be 0xec61d8820e87ef)) (q (w 0x83a1fdc5d507f5 0xc0410741c98392 0x130e261820e8603 0x83a25ac4b5041d) (w 0x14ac10744fd89fa 0x161e2c3820e8a57 0x83a21fc43f041d 0x1754028456f8ade))) (q (q (w 0x28e051820e80a3 0x83a26ec4dd041d 0xa7c10741f583ea 0x8fc3148246841f) (w 0x9e4139800e853f 0x2ae055814484e7 0x1ec426a80830059 0x23b440688db10ca)) (q (w 0x180442240839096 0x236c18a87b084f3 0x17041cf85be862b 0x16fe0658734873f) (w 0x2da11ec23d0665 0xbc078805500da 0x1b62748002805f 0x233205bc4170c65)))) (q (q (q (w 0x306a074c7b101d2 0x32c3f143a7874e 0xfaa065c0c507fe 0x338442c43eb82ee) (w 0x23321f5c0e507d6 0x5e43f144178bf6 0x31d22e3c0170fee 0x175c46d45cb8356)) (q (w 0x175620d85168b9b 0x175e1cb8a8310cd 0x12142edc5fb11dd 0x23c22eec5430a92) (w 0xc14186830b016e 0x2de2a3854906ee 0x17ec2c882930359 0x339c40888ef11ca))) (q (q (w 0x152c4d2801b0c6e 0x1fe42a385450a86 0x319c42180b710f2 0x17740df81c10376) (w 0x1de41a6863b11d2 0x150c31d88e906d6 0x6fc0e081bb18ce 0x6b62fe88ee816f)) (q (w 0x134c1df84b10d4d 0x110c461889d05da 0x1f942308c27051a 0x8042fd86bd0b7a) (w 0x152400d8ce711ca 0xc3405b88d10a8e 0x204463385dd1086 0x23bc0e081bf0376))))) (q (q (q (q (w 0x23844d28543035a 0x18d42a28543035a 0x227411988c2835b 0x1af43678bc108c2) (w 0x7141be80dd0d2a 0x15242a185570aaa 0x319c05b88d10a8a 0x23a40df81c10376)) (q (w 0x2394100836b035a 0x210c2a3854319ce 0xdaa05bc1bf0036 0x15142a180b7134a) (w 0x2de01485dd0bb6 0x6b64e284e9138d 0x100c003845b069d 0x47c4fd8d3a8377))) (q (q (w 0x6fe05b836513b6 0x6fc0e0cd410681 0x7044ed41bf93b6 0x8844b486448383) (w 0x2dc00c4233816e 0xa4e13887d68033 0x255c0358a070036 0x1f243de80470032)) (q (w 0x30401481bf014a 0x1afc0e082330fa6 0x276c2448095019e 0x276c244841106ca) (w 0x6fe07984408033 0x7063aa874907da 0x5c3ac83d101be 0x110c02d83bb0806)))) (q (q (q (w 0xaac04f805281bf 0x2b0c21f409f931e 0x702119c54b085a 0x8cc165805b0606) (w 0x1ac41e88047008a 0xeec221836501be 0x10442078029013e 0x6424380cf0182)) (q (w 0x6fc49c40df812a 0x27c2218983037f 0x18ec47b409f8052 0xbec530828b0302) (w 0x298c198809f000e 0x281c12a82590596 0x30441e88047008a 0x6c04a80cf06ca))) (w 0xeec01480c101be 0x27e20180190822 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312457168329683110406533138440232),(1,995415378846400626),(3,12550291534),(4,1026919682631073927),(7,1026919682631073931),(9,7158178969948368552070),(11,657604719695413264),(12,116012369559582),(13,1425454),(14,1058470170803470504),(15,38884543823237938542435237913033195665),(16,68917073685218819629588625),(20,193),(21,932331994753540127),(22,29319808829438023770046493),(23,4624946521289065194346043797512329),(24,1058470721431658667),(25,103366643466354),(27,864778000343892001),(28,1013428126544494616),(29,1753174),(36,986402681496109195),(37,15502671918),(39,6494033124652429222027),(40,571997215223593967763821142131),(41,123709487775768),(43,864778000342982687),(44,72846303865309204849311775),(48,1026919682631073959),(50,1277980),(53,131956831469665),(54,8302030246898272804978),(55,15235473546),(62,118210520506506),(63,8338910223695174844530),(64,126452830773345),(65,4543735176413866297702988122816544),(66,6368958896100940945220405467365416),(67,76169189536171569044668448),(68,11812552750),(69,8486213921819201118241),(70,8855419042361449373723),(71,1058472919313989746),(73,1008911879848984609),(75,124255217016946),(76,121510397894811),(77,120410483581067),(78,7932973755585732362374),(79,7933050325029224693904),(80,390660774542806199975480254115423709274138),(81,8892371100398601494642),(82,1008911880251703329),(85,66498779238556251163148428),(87,927821796849270862),(88,15033688160),(91,229),(95,594269858843580798572375916678),(101,7932964730245274017856),(106,4612122915974116999197),(107,1753203),(110,11142342363015744405542),(114,1008911879848075288),(115,129207784546474),(116,981870488727281691),(117,123615100291544634567647238),(118,10268786718),(119,6899852479377263607922),(120,8412728729037172129949),(122,11677589535),(123,113262785183791),(124,702640713217089569),(125,716158662817661048),(126,564559297716255215792646348934),(128,123709756268701),(130,8080381054647694049400),(140,66499000698567076326113426),(141,626466575549990953335965966450),(142,981886983952629915),(143,8412728724089973891266),(144,76171182131329593450250374),(145,4462669911486872350414054800654482),(146,1008911880251441185),(148,986395533261389980),(149,1058448728716075162),(151,1026919682832433320),(152,131956832133217),(154,1558361475654434842),(155,72846451650959024357851345),(157,10552519497145680920607),(160,9298140911124588765262),(163,837753097937174585),(165,11677196305),(167,7637875372410832879761),(170,864778000343957537),(171,842260551895662620),(173,569518612515936076767165005850),(178,86871083253793),(181,1062978720179241074),(182,8301958157414907936913),(183,113259362320431),(186,105563720744993),(190,309519165923766794971609792538),(192,126454173057121),(195,1017933926738837618),(197,66496823744058005491163275),(199,102816686588018),(200,711652310518538270),(201,9298240006267967332527),(202,9298001266553543245938),(204,7158183480144126066802),(208,711652308370792478),(209,123314123386405014953541657),(210,873790146729820294),(211,873792345753075846),(212,873796743799586950),(213,124804368777350),(214,8302021228702559617179),(215,14905419600110310195234),(216,873791246241448070),(217,873793445264703622),(218,873797843311214726),(221,7896156836881067294859),(223,3357676757270472687647),(224,4422025850815033419329715006857232),(225,118201862529054),(227,972895730300936330),(228,1058448728514699378),(229,37783396411922745173442592),(231,279803768576604373966018437152),(234,15502549038),(236,1026919683100868776),(237,1053963273782313099),(238,50180425894265383641185104880162127906),(242,1040451924875927691),(243,8486475169637500305608),(244,1058470171944280203),(248,120410953375858),(250,63475689912756135013843058),(251,71032804635591001771557038),(252,1884275),(254,8486475169637500330190),(255,132506654990471),(257,11806956600814805155872),(258,1058470171138973835),(260,264948790484262719457119920175),(261,1032479775902164654429017956383),(262,72846045561347634715918488),(263,124257364500594),(267,117660630065216),(269,129205704024239),(270,56825306493165181198278796),(271,963884131456082059),(272,8892357582454437519554),(273,1053944579064422538),(274,113259362320415),(276,13023694080804202479633),(278,8412701699742826209419),(279,20771479611373918284407259527203119136),(280,87421644521500),(281,571993588077146194808531107979),(282,1026919682966642856),(284,12148170866),(285,911220587444230069240163860512),(286,9298023808194401697969),(287,1139535512979595432),(288,309521583996838996413585424416),(289,76171182131336742020923531),(290,1080969473349263407),(291,134155586650226),(293,9664618512),(294,134702188298408),(295,9335079424827686379659),(296,132502896591017),(303,131953946124400),(304,932341339932147846),(305,129206509232287),(308,8855473062466562695215),(312,36574175444396339576037408),(313,8412526042863006523531),(315,297137347494716231541116469282),(316,126456320385082),(317,124258908258418),(318,871566008315838952282819870752),(319,1053962173465280683),(321,10671439896),(322,7600923336368410181665),(323,1022419930287661190),(324,91267048939569),(327,932347938948333688),(328,72846193189350567685996710),(329,391223208147612954149433638942),(330,134155586912370),(331,8043694749126906568850),(332,12550750355),(333,12550824050),(334,12013690994),(335,9334903784442890092658),(336,1040455771220156531),(337,8412701688745696755869),(339,4427745561524495343667),(341,711652313672458273),(342,4746393368536256137195623459061777),(344,10604453918),(346,12685058214),(347,94905288935630121780789279),(348,986391134678147211),(349,11585118263981107396634),(353,76170591763467142023053466),(358,842274297133490290),(361,127558852591662),(362,14362992827),(365,4427475311459307946008),(366,13577312604387052888081),(368,4746544413541805826861177466486810),(369,134154512908402),(373,109411734719749163661615131),(377,131955824869488),(378,129208120270962),(380,15705333875),(383,8744783628215493673154),(384,76473229100774268458852466),(391,1085491219147350155),(392,8855491084563197567006),(393,5111746643766496111482519551737903),(394,104580348240637964166250555),(395,106393736979051710060412953),(397,131955757572208),(398,981901281160478835),(399,117658348617867),(401,104576031409769848825667615),(403,9298212975317508284491),(405,1026940026280861894),(406,1049459124130234482),(407,1058448728715944075),(410,111063963557966),(411,131957033410728),(412,2170378777931900061016850704842769),(415,1139545409791606890),(416,118211795902578),(420,71032730672950128652927110),(421,120410819158130),(423,981902380672106611),(424,19647258394225192691089440),(425,9298212957725321977899),(426,1085487920612253835),(436,1062978720179503218),(439,15503589422),(440,111611974221965),(447,7674777865007989309560),(448,12765709902292852555850),(449,120410684416114),(451,11409866798),(453,1022604971449958754996294475818),(455,7711175920355106873370),(458,106664104812682),(459,1135009371148263485),(460,7896143326083057836171),(461,118211661160562),(462,12885844032),(463,61146921975065661993044060364001869858),(466,1053944578527281198),(467,127008157278374),(468,123705662341150),(469,986406529451376754),(470,15436898419),(471,1008924526917173281),(472,71032509456158976296632434),(473,8276094665860160089353458796740640),(474,13087531094),(475,1017933926604423282),(476,1135031365140103282),(478,1058448727105167474),(480,8855446083207043825808),(483,9298167939323516395550),(485,76170997645893153972699250),(486,279805884528870633537433624608),(491,981897982156300426),(492,8634062630277010899082),(493,14428651544),(494,309514329630174497402702397472),(495,1135031363461767282),(496,1058473471284658290),(497,1008911880251736097),(498,138553901154425),(499,127005337526323),(500,15771877406),(501,1008911880117485601),(502,86446239720610822038487071),(503,123709890478110),(504,8265069192108837552161),(505,124259646742642),(507,1040440378124476530),(508,8855477611153751400563),(509,126458467868762),(510,127008761233583),(511,87421711687819),(512,14362984526),(514,896306371543924372040243961903),(516,13960339651),(517,8043618172539943247899),(523,14630674522),(531,37783396411922745173434400),(532,124259109585010),(535,8855419053355559501905),(539,72543814259587258091184289),(547,1058466873409249419),(548,986407080079966322),(549,72544220187049265643176050),(550,1058472920589443186),(551,990912325082046578),(552,76171182131349938308202610),(554,1135031363327901810),(555,1135031363462176882),(556,981902380739747986),(558,1135031362992357490),(559,71032952232058840738758770),(561,126458870521952),(562,15503581227),(563,12617998483),(564,7600923335263932358715),(566,102816686334066),(568,70730646913613845308473515),(569,8043645194136902647841),(572,13960241230),(574,1139531116342124698),(576,14497112150),(578,134155586723954),(583,123314123386405015691821122),(585,109412398870107956041179215),(587,15705358442),(588,107212048482320),(589,129204361732241),(590,1085496717511090321),(591,129205167063086),(594,72846525446946367144100034),(597,103366643761266),(598,34156139261156903793131568),(599,240188176272914189469111025689),(602,8338910223695376171122),(603,12987070831177367224352),(604,1080969475833340078),(607,13893214406),(608,16979525728),(609,1139513521471725682),(610,13825368142),(620,9298212958279105323122),(621,16913031282),(622,71032915262005098922950770),(632,8412710713539151020189),(634,725166959234351120),(636,134154512982130),(637,69823878784447326914625681),(638,1058472916428152946),(639,1035951072483721249),(640,12987016787981637378080),(641,9335137998015013806255),(642,117657408495663),(643,15503999111),(644,12987016787981636993041),(645,129206978830456),(647,986406527370879090),(648,878307482668359705),(652,1017916332270895218),(655,8301976199303757439023),(656,139103388999794),(657,1058472919582457970),(661,71032915325061543570718834),(662,66497598520821549844570252),(663,4462655047742850250367179798225035),(664,1058472919582482546),(665,132505044304017),(666,1099007517198532722),(667,124259511984242),(668,14362869824),(669,1753152),(671,1884319),(672,777497073694638756173210673178),(678,1080990919330308294),(679,15033491489),(680,12765556771658043711519),(681,8412548560860875128985),(687,117661569777711),(688,711652312061845537),(689,16174669993),(690,128655344132231),(691,129206173704365),(692,13282196222757367775272),(694,15975668589031089176608),(695,1017933376915988594),(696,1058472921260548303),(697,131957033337000),(699,129207314800787),(700,72846451475274652586131570),(701,1080969475833340048),(702,8634067138824910782578),(704,990912328974811250),(706,9298068826046585380957),(707,579425459552997396244916035616),(715,96218475602017),(716,1860036677842763807),(717,1058469621383405766),(718,1445705512124678175),(719,8671010152822389203078),(720,103366643507314),(721,8523418181985509957802),(723,571997215002210520882378014834),(725,131956831314032),(726,102815746965618),(727,113260301385775),(728,1080994218401956011),(729,1135039063399170220),(730,68916815462319288170643570),(731,1058473471284396146),(732,103366643630194),(733,127005338329227),(735,67707778714529591104512096),(738,13356379571894910541866),(739,67706930105748257946779681),(741,69823362217041175029825670),(742,1135030266030391389),(746,12986944725439192760337),(747,9298023806543120015419),(748,8523269561547263983754),(757,1040455772629491847),(758,1753209),(763,123155503587415),(771,1837534626316075094),(779,1020099166546597742856454406176),(780,120410416423051),(784,27808651491859996669722653),(786,11584848044703789326362),(792,9039899997201130422428),(801,972895731106570441),(802,72846193301955953345216706),(806,15089887040847405711394),(808,3514655),(809,3547451),(810,76169411027718040785748122),(811,120410952949915),(812,11812519982),(815,3514649),(816,3547417),(819,873792347162427530),(820,3383583),(822,1085496714557874315),(825,3547423),(827,15034138720),(829,68917073748282960456048834),(835,1080990919329996968),(837,14497276099),(838,990912328437588107),(841,3481903),(843,3547439),(844,14362476560),(845,7158201479148734595206),(846,72544072437418353723785350),(847,102815075917963),(848,3383611),(849,3416379),(853,80273610948675),(856,69823436044572409723961478),(859,3547457),(860,14942313105852063088706),(861,1058466323049865370),(862,117659825176744),(863,711649014735487006),(868,109962371203209),(870,3481935),(873,127008761258119),(875,3383639),(877,37782916774058281973399612),(880,3514715),(882,1035908187906162790),(889,1080944184179867760),(891,80273610948728),(892,702645114417717281),(895,6862891440529069260833),(896,2974017),(898,72544072590559982507868294),(901,131956899332271),(903,927847086018789423),(904,117657408233503),(907,14631510227),(908,32342381650910976496189482),(914,15705358563),(915,11745435793),(916,1026919682631098536),(919,69823509818040105039192202),(921,129206576603275),(931,34156139337730741036646417),(935,11806208973589243494429),(949,684627416971264024),(956,1080990919329964200),(964,8634058125027982229642),(969,864777999537930287),(976,15503540270),(994,9335061411529963667552),(1005,1085496717980950733),(1009,864771402066083904),(1014,1080977170870698031),(1017,113261375586335),(1019,1008886590141939808),(1021,34156139261156903793066016),(1031,87971601817739),(1032,1135006073687965820),(1033,932353985255563403),(1038,15436611648),(1040,1103513866007642316),(1041,14161338506),(1044,111225344855148633803726895),(1045,1085494518219399313),(1056,67705232969259177191153689),(1083,927843789497942074),(1085,15235014794),(1086,873799492578656390),(1093,9298240006267967611082),(1109,14631485530),(1111,9298140877039728304144),(1112,9298140884736309698590),(1113,8043483061248158343201),(1132,981871590654828571),(1159,132506654728337),(1160,12322934001327489499206),(1161,132506654482478),(1162,16108011632),(1163,1026942225639678146),(1166,1884374),(1167,8265123235304366096417),(1169,12885614656),(1170,1035914785378320431),(1171,15436791929),(1174,27505460738705563528200223),(1176,1035951069798907993),(1178,37783211921949166198521888),(1179,2398346971950310744090),(1180,1288079525166710815),(1181,86446239720618523519361089),(1183,126458870571104),(1184,15436873824),(1188,8412670175645416308881),(1199,8855477612254001168582),(1200,1058466873409683663),(1205,15704342615),(1207,129205167055014),(1209,87421711761553),(1211,13893156945),(1214,11806425149669892284448),(1217,15436562490),(1218,16107880560),(1219,15033172055),(1221,120410416398475),(1223,1008911880251637793),(1224,1044962120431952007),(1227,11806479192865622130736),(1228,1053944579131490442),(1234,127558852821167),(1236,29319845736439718850330655),(1237,3514721),(1240,3579082725447983947802),(1242,3383643),(1244,1711489362825216060),(1245,1292566082363932698),(1247,1134987379708313724),(1251,14765744323),(1254,16913186940),(1255,96768768712843),(1256,9335079443522806939842),(1257,2892119),(1258,3416445),(1259,14362820666),(1261,14362591262),(1273,3383631),(1275,3416411),(1277,127008023118031),(1279,1035945575462789254),(1281,990912328639307915),(1282,127558852591791),(1283,15503581354),(1285,8486340029205837258813),(1287,15503745190),(1288,8486340030308973068315),(1289,927843788423381039),(1290,3481969),(1292,1135030266030686301),(1295,1080987070167130256),(1296,3383659),(1297,127007553347719),(1299,11806208971939372072977),(1300,11745411121),(1304,102816753819802),(1305,1134993975368638494),(1308,13960339591),(1309,837748699420811295),(1310,14698438810),(1313,129357461045743320324898842),(1314,8892357580805304344770),(1315,129206509420683),(1316,129207784136843),(1318,129207314800838),(1319,1139543212648317098),(1320,129205167063215),(1321,76472970792326687528386754),(1323,1008893187614048303),(1326,32644945066126123295170586),(1327,7711175922554130128922),(1331,3416427),(1333,132505044328646),(1336,127007553347785),(1339,13577366650333239574576),(1340,127008023109834),(1342,68917073748282960992985282),(1344,1058469622188753101),(1351,8412728726839155589314),(1353,127007486197895),(1354,8412728729038447247554),(1355,123709085180058),(1356,114363102093451),(1357,129204361674891),(1358,1695939),(1360,120407261962379),(1361,11946737721),(1363,123705729695889),(1371,7674750846159474008204),(1373,120410617782426),(1377,127007620407462),(1380,986391685037965471),(1381,13356005721448725102666),(1382,109412682498185),(1385,8080601732130087682126),(1386,32342381650910976496230442),(1387,2398346976348357255194),(1389,3579064711049474465818),(1390,1288061931168718877),(1393,37782510941182860168790047),(1397,4464548965583463874585),(1400,102815075917981),(1402,37781330205425513064038426),(1404,37782289463144991978422303),(1407,1053944579064004651),(1408,1058466323519676623),(1411,132506655146153),(1412,12987052816778052313120),(1415,127008761258150),(1418,29319808829428677921341469),(1419,11806208973589042167833),(1422,8264983604474263158880),(1423,10671570977),(1424,8670987639222433071242),(1426,8302025743848535433361),(1429,1855536378965262368),(1438,29319845722916825340444701),(1446,102816485294234),(1451,594245071879327059109264850984),(1454,1085496717980852429),(1459,127008761307271),(1462,123159664853081),(1463,11806479192865622130720),(1464,990912328638898323),(1466,1040450275608510671),(1469,990912328102273183),(1471,11806479192865622065184),(1472,1878069771875745852),(1478,29319845722916825407553565),(1485,138554908508349),(1486,11806353092076122865689),(1488,132502896590993),(1495,515043509127709528072547041414),(1497,1053944575439527979),(1498,8412701699742960730266),(1503,129207314809039),(1508,981904030141407378),(1510,127558852665479),(1513,123616834470152191827386402),(1520,132502896558225),(1521,123705729720474),(1522,123707608785053),(1523,8634058125027915120778),(1525,71032730812578761746538634),(1527,7674741838960152158348),(1531,139098825031710),(1532,8707921672962785788108),(1533,19647258443765338347929626),(1534,106664641511558),(1536,1053944579131490459),(1542,8412701699742423531659),(1544,873794544776331398),(1550,1040455773166624934),(1560,96718677547955175890878481),(1561,1139531115805270173),(1571,113260302041135),(1575,7600896314770914394139),(1576,12987070831177165439005),(1577,1085496717980573866),(1579,864777995175854127),(1580,927847086958313519),(1584,986391134678106271),(1585,1026919682899566764),(1590,12416573609),(1591,132504036835392),(1592,7084391984856363483200),(1593,102816082665626),(1598,995415378779332754),(1601,11812593799),(1603,981868288160776281),(1610,1058470170803527855),(1614,127005405601927),(1615,8412728724089973784721),(1617,129758144512139),(1627,129205167055017),(1629,129204428857483),(1630,1058472916629209118),(1631,65894353330339971014918343),(1632,129203220455454),(1634,70730646931632093517660294),(1649,1080990919329906854),(1651,8707921672960638042284),(1652,106664373248138),(1659,1058472370632253579),(1661,13355924648408021327914),(1662,9298023757610624966720),(1663,981871590655615114),(1669,68917073748281861346967709),(1671,124806650757288),(1672,1026923531391565992),(1675,981870489063325789),(1679,1134992876058189917),(1685,132501755133982),(1687,131956898914403),(1689,127005942497455),(1691,114363102224523),(1693,15436333086),(1696,10604142622),(1698,1040418382992457758),(1699,8375664084311025746090),(1711,32342160285471893740584991),(1718,1008919576832639023),(1719,11806425149670160719904),(1729,14362574876),(1741,1753191),(1743,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c4a486010681 0x33c1b286b10dca 0x27c05b8095090e 0x9e40df83fa81bf) (w 0xa405282c70606 0x10cc4a482330682 0x642218365081e 0xb241dd80c1090e)) (q (w 0x37c02283d1013e 0x37c02380b70822 0x60423140df8822 0xd0417c80cf07f2) (w 0x103c2198949086a 0x1141e9809f06ca 0x37c43e80b70822 0x27e04a8365019e))) (q (q (w 0x23c3c440df923a 0x6fe22c834f06f2 0xbe4561834b06f5 0xd945268a39097e) (w 0x6ac0df80b70ab6 0x27c04a80df0ab6 0x11409f40df9046 0x5d420881bf8082)) (q (w 0x116423781530052 0x1fa119c98b18fa 0x281c12c87250596 0xf4c04a809f069e) (w 0x189203fc0df008e 0x231c41e87a30402 0x1a8c4fb84bb10ae 0x9e609d840b0cd6)))) (q (q (q (w 0x6fc0c2805b0381 0xf4c03f801b04f2 0x8cc01484430776 0x11bc63e8019063e) (w 0x27c06f81bb08b2 0xc544eb407f812a 0x1fc208409f919a 0x2ed203fc0df1316)) (q (w 0x2dc25e83d106ca 0x6fe0ad892481bf 0x18140df84fb0e21 0x38410f81090036) (w 0x100c1a580df0992 0x2dc01d83d106ca 0x122400c803b0c06 0x6140c540df80fe))) (q (q (w 0x62c003813a8317 0x6fe201814d01c2 0x275a0e0c403000d 0x48c18282338a82) (w 0x10c08e8523030a 0x704070821f008a 0x62c04f40458bfe 0x1160e085ff008a)) (q (w 0x11404fc4331649 0x27fc01d846f0886 0x31f41a7845906ea 0x4940df40459792) (w 0x1143718673023b 0x2f2404f85ff0052 0xd3c22c803b08de 0x194408e404598fa))))) (q (q (q (q (w 0x27c2ff80450d4e 0x31f45e480290076 0x11622c834f08de 0x1a640b1805b0095) (w 0x4760148922813f 0xc2c6c181890245 0x19a43568203060a 0x4fc01f8a068247)) (q (w 0x4ec070801b0312 0x275a09dc14d07da 0x47409d89850246 0x18ec0dd803b013e) (w 0x27e22c846f18fa 0xe6408ec7110035 0x28a091c375143e 0x74c12b85630aa6))) (q (q (w 0x2dc091811d140e 0xdd44ff8045013e 0x6406f8459069e 0x122404a802501a2) (w 0x6c435e401980fe 0x641b281b50366 0x25403f8489004a 0x175c1cb88328033)) (q (w 0x1fe49d8864808b 0x27e31b863b0241 0x27a06fc68d069d 0x3a457a411d8e66) (w 0x17fc4eb89cd15fe 0x6c12289230247 0x2f8c1ba81530732 0x2a6422c8151154e)))) (q (q (q (w 0xec34d809b0376 0xd9431b863b023a 0x3340648029012a 0x1be4091411d8032) (w 0x87c00d851f1246 0x27fc0a8834f08a2 0x204c407868d080e 0x149401d869b0d3e)) (q (w 0x10cc21580290c6e 0x47c23584250862 0xea08fc0b706ca 0x4ee00c8123819a) (w 0x95c4e781d308e1 0x33408f811c8313 0x6404a80b90192 0x47e0c48254823b))) (q (q (w 0x2dc1b28c0d08b1 0xde421b83988313 0x54408f818906ea 0x304413181bb043e) (w 0x32408e809506ca 0x23320dfc019019a 0x4ec22185ff0106 0x25406681bb0826)) (q (w 0xa408e83ff07d6 0x25241a580190172 0x33406f80b706ca 0xd944a4846b012a) (w 0x622041c0b70032 0x20c50f84590222 0x64066811d012a 0x18142ab86e48107)))))) (q (q (q (q (q (w 0x12540bb83cd0aba 0x21ec29d87f70de6 0x47404a88230506 0x4ec00c80cd0192) (w 0x20c06fc1bf0036 0x274c24140838826 0x9e65b682558a2e 0xdf40a88153130e)) (q (w 0x474221840f1532 0x20c066813b0172 0xb427a428b8032 0x26144eb88ab0846) (w 0x5440a985ff0bee 0x474221809b1532 0x3340dd813b0172 0xa2c00c8083012a))) (q (q (w 0xb608e80190162 0x1dc03d817b06e1 0x5c207840d159a 0x1bcc05f80df0846) (w 0xb43fb81b30362 0x2541b281bf0106 0x32405c8029023a 0x5ec118402d8032)) (q (w 0x96c00b812700f6 0xd1c5ce8a2701b2 0x1adc33086e70a26 0x2b3424186d90dae) (w 0x6c405c844306fa 0x4ec24a82610036 0xd945fe8aa302ee 0x208c14180cd0a76)))) (q (q (q (w 0x103c04a80190192 0x145c11480168107 0x2a8c0418413086a 0x2ff400d849502ee) (w 0x98441182830a76 0x334064809506ca 0x20e016813b0032 0x5e42098b6d0a2d)) (q (w 0xdf45b68482817f 0x1b5c4d580bf081e 0x2fe22186ad0d6a 0x18d40a38b7f1399) (w 0x5e413280bf068e 0x10d434c40bf8376 0x28644b988ae81bf 0x120c36b86e70a26))) (q (q (w 0xdf431a81530bee 0x26c54c840f02a2 0x2e408e844301be 0x20c016813b019a) (w 0x28140c0409b8032 0xdf413c40df843e 0xe6420985d101be 0x87c08f818906ea)) (q (w 0x5e405f801b04c6 0x32405c811d0886 0x20c0dd802d0276 0x26c04a8019019a) (w 0x18d467e84ae812b 0x110c1dd83d110ae 0xdf412a40bf8052 0x1034208841301bf))))) (q (q (q (q (w 0x24c3b88495017e 0x20c04d8069012a 0x2e4014811d0886 0x2c4016813b0032) (w 0x190c00cc11d0032 0x1a618e8002805b 0x2742041c0b706f5 0x2dc5474095816e)) (q (w 0x2fe05b895e8137 0xf2a08ec0b70655 0x2dc007411f816e 0x2605b8008801f) (w 0x13c2093c0b7122d 0x2dc225413b816e 0x5ee05b8bb482f3 0x294a0c4c0b703b1))) (q (q (w 0x2dc64f41b1816e 0x6ee05b867a8367 0x34420dfc0b71489 0x2dc39441d9816e) (w 0x8c605b86448453 0x2a5212ac0b70b4d 0x2dc6854261816e 0x3c605b80f084cb)) (q (w 0x16d2097c0b7025d 0x2dc1514279816e 0x93e05b824e8507 0x8d2010c0b70041) (w 0x2dc4a44235816e 0x7e05b801e8517 0x182151c0b718c5 0x2dc1484061816e)))) (q (q (q (w 0xb2605b82fe8523 0x13ea116c0b70459 0x2dc29542fb816e 0x3f605b80fc85ff) (w 0x1420fbc0b703ed 0x2dc08d4051816e 0x28e05b80a28237 0x9ca110c0b70441)) (q (w 0x2dc0174273816e 0x2de05b8a7c805f 0x4f218ac2b308a9 0x645ba413d814e) (w 0x32742e98a22863b 0x8c658082308657 0x1542198c06710d1 0x8c21a6c35d06b6))) (q (q (w 0x8c61e7831d071a 0xd3e31d84d310e9 0xd961ae835b0701 0x2caa1b5c2f503ed) (w 0x244420c817113e6 0x139c27988750f36 0x5c61ad8359099a 0xdc627e83830d75)) (q (w 0x76a1bbc59b0135 0x1124037838904c2 0xd5c38582f503e2 0x244355437b8c76) (w 0x26c28d8abb03b6 0x18ec38582f506f6 0xdee0f880cf06ae 0x195c1e183310f7d))))))) (q (q (q (q (q (q (w 0x26c05b8abb0b02 0xcc640b81f106ae 0x1aac13083b103b5 0xcc422480c70712) (w 0xd5c0f880cf06f6 0xdee2ff888c8663 0xcc6198837d90da 0xe0643f85fd1119)) (q (w 0x17f443f43318662 0xf0e06386aa872f 0x2b2c448817103b6 0x299c014884f1106) (w 0x21d448880cf0d96 0x221c1ac835b0662 0x5c61be81f106be 0x1aac28783d50a45))) (q (q (w 0x33c0b882f50a6e 0xdf444685fd10fe 0xf2e2668a5e82e3 0x195c3df8167177e) (w 0x213c4b086bb01c2 0x7c419888750052 0xfb60b8886906fa 0x1efc1f183cb0091)) (q (w 0x38432b803d0212 0x1aac1e881db0756 0x21a41f680c7019e 0xa41be81f102e2) (w 0x1efa01ec33110ea 0x38432b8a990796 0x280c11683ab01f2 0xd5c110835507a2)))) (q (q (q (w 0xcc443a8029109e 0x205a024c1f1007a 0x1743a680671742 0x21a428787bf007a) (w 0xf0a01ec0cd0092 0xf61be803d019e 0x21d2024c5ff10d9 0x134c0e540f98c76)) (q (w 0x21d4182816702e3 0x33431d85a10f7e 0x31c06788910d56 0x21c4014884f0c6a) (w 0x2234024888d007a 0x47c06784588093 0x2fe410883790d56 0xa740c485a518a6))) (q (q (w 0xbd4583803d0472 0x163c1a786da8313 0x117405181bd19ce 0x2244186818908aa) (w 0xa4427835d06b6 0x12441a803d10e2 0x205a0c4c63505ea 0x1c6410481fb140e)) (q (w 0xd741af835b09a6 0x224407c803d10e2 0x20d40c488830c6a 0xdf2024c8690092) (w 0x47a024c049063a 0x12401e844d0e2e 0xd6c1a787188093 0x21c4448835d06be))))) (q (q (q (q (w 0x6260248883007a 0x351c22b41bd83f6 0x26d41b280f88413 0x82441a89970d5a) (w 0x94c167825b04ea 0xa442781d30146 0x3e6448803d10e2 0x19c108c0cd0f7d)) (q (w 0x20d42ff886d000e 0x3e440b81890402 0x124441888d037a 0x281a024c3810c6a) (w 0x17f440b887f0026 0x31c06687bf00ce 0xdec4368007019e 0x1c2a07cc88d06ae))) (q (q (w 0x291c13f418985ea 0x17f443f838d140e 0x22341be8869007a 0x3341a687be837b) (w 0x8042bf87070dc2 0x3e441a835f06b6 0x205c1be803d10e2 0xf4c53c83968443)) (q (w 0xdf443482211106 0x15320dec1bd111a 0x21fc18e838d00de 0xdf444681bd0bfa) (w 0xaea0dec04910d2 0x18dc503889103f6 0x194c0798029109e 0x221c48888750dc6)))) (q (q (q (w 0x1b3403388170092 0xf4438834d0dbe 0xd640de80f9106a 0xdf4108838106b6) (w 0x53407086ba807b 0x128c08e40498032 0x223207cc38d063a 0x69201ec03d0bf6)) (q (w 0x7a410d8349022a 0x4dc19b411d83a2 0x4de0f583d7081e 0x16a40bc8375023d) (w 0xa5413d824d18a6 0x23c1f081eb05ea 0x314c0bc41bd82d6 0xdd41a084b500c2))) (q (q (w 0x23c1f081eb05ea 0x20841234061837a 0x39c03084a50596 0xf8404782f502d6) (w 0x1142030c00d0022 0x10a4252857306e6 0xda400e82390a42 0xbd40088061008e)) (q (w 0x18604783e103d6 0xdcc2b781371641 0xbd42a68573038e 0x23c0e983e103d6) (w 0x47a030c63b00c2 0xf5c00684590c6e 0x148c04183850712 0x1841b082f501ce)))))) (q (q (q (q (q (w 0x6941e9845e826f 0x6dc6718573004e 0x9e1b082f50b66 0x18ec2d981b70d0d) (w 0x4dc21480e702d6 0x20a073c63705ea 0x4de1b08385078a 0x11741c9839b0369)) (q (w 0xdcc08f872f197e 0xd8417a813717f2 0xda4023863700c2 0xa7404f413781ce) (w 0xde42148bf90722 0xbd41b48047026e 0x27e073806106c2 0xde409bc63b08a1))) (q (q (w 0x39c04f85830c6e 0x47c2448cbe82f3 0x47e0bc863700c2 0x160c31b8373026d) (w 0x47a09bc0e7013e 0x160c0bc81370592 0x1841b080e7013e 0x100c06685ae80c3)) (q (w 0x27e43285ff0076 0x1cc03782d5188d 0x115c0f681f30036 0x2623680090412) (w 0x2408381030329 0x4b40998321064a 0x3fc08384ab0986 0x1ce12f88488013)))) (q (q (q (w 0x199a073c41915b5 0x18fc43340ff8432 0x1afc60880f48207 0x2d3409740af815e) (w 0x47e10a8cb718e6 0x1d9a096c7ed0035 0x26ec0a64133862e 0x1d2c0ae87bc826f)) (q (w 0x5b20aec2ab0ee2 0x14443ba41798a5e 0x40c46e41bd8f82 0x40e3ec816102be) (w 0x7c41d88a810135 0x3241ff89be838f 0x288467d41e98186 0x8c1c9808e83d7))) (q (q (w 0x7ce5f38a788047 0x212104c38d0a99 0x194c1a2834303be 0x18dc48340858d6e) (w 0x1ec01780788423 0x2b8a010c4330042 0xf435c402f82ce 0x3ae01e80ea80f7)) (q (w 0x8ba10dc03d1b3d 0xf40d14221807a 0x8b601e848e8347 0x282117c03d0765) (w 0x43c07e403d807a 0x3f607a80068143 0x4b2004c0090b59 0x28a400d423984be))))) (q (q (q (q (w 0x97c066812c849b 0x94e1fc812d8382 0xe341298a4705f1 0x8e6179812d0472) (w 0xaa129c1490815 0x1a463e402b8292 0x86610c830080d3 0x1a7212fc0290d35)) (q (w 0x1405042958052 0x70411c85aa8143 0x44400c84ca8383 0xa2c54c423987a2) (w 0x443e9805b0eba 0x23ca155c21f0036 0x9a450587590672 0x21743d4815b19ee))) (q (q (w 0x3840148403108a 0x56e10f801b0212 0x35bc35686a10465 0x8ce01d85ff0036) (w 0x8cc032830b1095 0xbec3c9803b0bfe 0x44302815b0a46 0x10c070803b07a2)) (q (w 0x42401481750556 0x100c00382390696 0x56e0f8821f0036 0x440ad81bf0819) (w 0x5ea0adc34b07a2 0x2a6210fc3d10022 0x8e4006811907ea 0x424201800702b6)))) (q (q (q (w 0x159c0274233843e 0x65c2e482430782 0x33dc5df858b0182 0x8cc04183f30e4a) (w 0xf440d880430052 0x42408c861904c2 0x1c10f815b001a 0x65e00882390806)) (q (w 0xb8c14685ff010d 0xec1fa808308ee 0x6c40cb8a79081a 0x56c08c81750c32) (w 0x1c11c821f0212 0xf4400680110806 0x79406b40878052 0x7e40434119810e))) (q (q (w 0x7c426340878232 0xc8426c88108233 0x2cc0cc80ff064a 0x24449818f08da) (w 0x8dc05e819881ff 0x3fc16f82e51022 0x57c0ba878d0012 0xa443381491126)) (q (w 0x242c17a83e481ff 0x27320adc84d08ae 0x1f44e64197819a 0xa6c44985a30426) (w 0x65c3ec80fd0e4a 0x56e0ad884d08ae 0x9ea019c46d0065 0x29443928327026a)))))))) (q (q (q (q (q (q (q (w 0x27dc356834504b6 0xae43358669119e 0xa6407089bf029a 0x34cc16683050b5a) (w 0x219c14d846d0066 0xba40ad80fd0052 0xba40ad40fd800e 0x242c2c28aea826b)) (q (w 0x1d8c0f48aa711ba 0x84c023801b00be 0xc14087878d0606 0x11b401989bf0172) (w 0x1f6400381350186 0xa4433829b01fa 0x11b434f89be80bf 0x3fc3ec81530186))) (q (q (w 0x5dc46e40fd80be 0x2e432a878d17ca 0xa4433829b1462 0x3f402f80ff0fb2) (w 0x43406489be81fb 0x3fc3ec80fd021e 0x1ec37e405f80be 0x17040f185930ad2)) (q (w 0x316402540fd8b86 0x4d6033804a81ff 0x24720adc0cf01ad 0x33c012815b011e) (w 0x29c10e415b83a2 0x17ec2dc40a784e6 0x2e74070808d060a 0x197c33486b5029a)))) (q (q (q (w 0x218425981610cb6 0x70418d41978052 0x12cc04680671146 0x1f4c07980730036) (w 0x1cc096898480e7 0x1ce25987d3011a 0x78426884cf16ad 0x1b9c1a385130456)) (q (w 0xe8433482af0d5a 0x1cc56d814d15ae 0x5840cb80db01b2 0xa443084a10fa6) (w 0xdb41b080be80e7 0x76687801c817f 0x6ac1fe8b210445 0x3660d3836306c2))) (q (q (w 0xcd206dc6030769 0xff400d836300ce 0x36c35f81ab06c2 0x3660d380d901de) (w 0x223a06dca9d10d5 0x36c0d340ef8bfa 0x36407786e481b7 0x6b451e4161834e)) (q (w 0x271c2798128832f 0x33c00a81608253 0xe8c13b407d80fa 0xd141a385010552) (w 0x20ca0d3c6ad0dce 0x6a0d6c85701e6 0xacc17141b19ada 0x3142df41c1857a))))) (q (q (q (q (w 0x7860a9869e818b 0x11720f1c2010035 0x1d5a0f2c1ab0352 0x1c941dc41e9915e) (w 0x154296816c843b 0x5b6056816c843f 0x95c12c81ed0469 0x88e01483ae83db)) (q (w 0x10f40cb8121003d 0x12a431b85270872 0x58c0af80170072 0xa40a987e30d7e) (w 0x76a00bc4e9019e 0x13409f852f08de 0x42422380c102ba 0xa40a984e9002e))) (q (q (w 0xa40ba40178446 0x55200bc017003f 0x2dc205ac029016a 0x5c22980b509d2) (w 0x195c0a840178446 0xd200bc01702a6 0xd603a807903de 0x158203acba10035)) (q (w 0xa41a0839d0bf6 0x33041884079819a 0x1f4c1868267095a 0x57c0d085610f76) (w 0x79c503801b18ae 0xa4142804300f2 0x13a03cc0cd0206 0x4fc15f8333047a)))) (q (q (q (w 0x1340a980790286 0x13dc066802902aa 0xa40aa80530c6e 0x10ec21e8413019a) (w 0x10e4008809b0366 0x33400f404f8182 0xa4063809c80a7 0x12a43454079819e)) (q (w 0x1e60148079037a 0x1e2027c0cd009e 0x3040ae409d819a 0x334014804f016b) (w 0x13e0668029075e 0xeba081c02909fd 0x2d2084c029019a 0x10cc06680b58052))) (q (q (w 0x3c2027c109009e 0x149c2408109805a 0x5744c780370952 0x50e014815308fe) (w 0xb41f780f100ad 0x13c01481530a4e 0xa406684ff019a 0x13fa0afc04f0812)) (q (w 0x334014815f0952 0x26c084852682bf 0x2940de8155029e 0xa40a9814302be) (w 0x2192084c04f019a 0x15401a41438ac2 0x149c01ac4a70136 0x5c06781f90006)))))) (q (q (q (q (q (w 0x5740aa8153009e 0x33408480a5037a 0x14bc09f40558052 0x40e0668102829f) (w 0xc08184a90a4d 0x54c084805503f2 0xfba02ac04f002e 0x149c001805100ae)) (q (w 0x33400b802902a6 0x11fc240831d009e 0x5540ae803500aa 0x13c06080a5037a) (w 0x33c0148153019a 0xd603c8222802f 0x442518265029d 0x11bc0d9404f809a))) (q (q (w 0x1a2028c527027e 0x3c427484f7005a 0x14745f7405180a2 0x13402780510916) (w 0x5c0a9800d020e 0x55401a801102ba 0x156111802901a6 0x10cc0fe81350509)) (q (w 0x13c02880550a4e 0x5540ae8107009a 0x88c00b815301a6 0x1ef401a800d0022) (w 0x2a40d940558052 0x15e008818b0a4e 0x15c28e8ab701e1 0x5c0a98107009a)))) (q (q (q (w 0x88c25480350022 0x154060803880af 0x22a02ac2230052 0x149c21981650bfa) (w 0x5d4008815301e2 0xd4014831d005a 0x572034c22300aa 0x146c04d815502f2)) (q (w 0x54c03484a90946 0xd400882230052 0x2a64219803680d3 0x5c0148069020e) (w 0x1b201bc0350446 0x17ec27c40698bf6 0x149c09f81b308f6 0x1342b0805100d2))) (q (q (w 0x41c05a8057009e 0x34008801702a6 0x88c01b8055006a 0x78401ac02902ea) (w 0x32a00bc09d002e 0x39404980c502ee 0xd400b80530176 0xb542b240178052)) (q (w 0xde65b801a806b 0x6a027c2750035 0x47c00d4051840e 0x15664a801a80a7) (w 0x21202bc2a10ef1 0x2f84112406984ba 0x3d4201807983a6 0xb1c22a40858bf6))))) (q (q (q (q (w 0x27605182f50117 0x2f843ad81e91abd 0x1640e9809d00ba 0x16607a80850c6a) (w 0xec0a485ff0249 0x2b5a02cc059002e 0x2c2410d806301d6 0xb3c1a186b51356)) (q (w 0x233446087f10146 0x3d4467883d061a 0x18d4467830d0396 0x247c42b88cd107a) (w 0x5240428059117e 0x18e03c80f480b3 0xada02cc63b00b1 0x19ac3518af907ce))) (q (q (w 0x20ac12540799272 0x1312042c0d700b6 0x26ac52140a980b2 0xc34246801b096e) (w 0x242c18e80f300f2 0x35c1ce88db1096 0x18ec31a80a90bf6 0x22a40a081ca8153)) (q (w 0x2d431d8898816b 0x214c454830d114e 0x2ee31a80591072 0xf4c25a85310039) (w 0xf8200ec2f5001a 0x10a404183850ad6 0xc7400e8579053a 0x2d9c5ae84db05fe)))) (q (q (q (w 0x281a00ec2f5160e 0x14cc51d40c584fe 0x741c680c50036 0x275c05486350176) (w 0x10d456d8a568197 0x3cc0a489fb0826 0x6c07c831d091a 0x2ec00e838d018a)) (q (w 0x2a606580a90c6a 0x2734017863b0ced 0x219c5718c6e805f 0x32c054803b005e) (w 0x20ac3aa402f8c6a 0x31202dc01b00b6 0x7445580a9871a 0x22aa05dc897082e))) (q (q (w 0x225c31a80bb00b6 0x35a017c02f00b2 0x5c33b4059802e 0xbc0b3863b00b7) (w 0xbc00b803b1246 0x16e0b3805a805f 0x281a05dc5fb0449 0xbe406b870b0062)) (q (w 0x1314018c0f500ae 0x18dc45440c5805e 0xfe42b882f88197 0x316062802f01ae) (w 0xfe2069c2891259 0xe341bb40eb8ae2 0x3e401d4103863a 0x1e1c16c8072820f))))))) (q (q (q (q (q (q (w 0x241446b88c90292 0xbc4c280c1005e 0x6c03c821080e7 0x2124464807300ce) (w 0x1bc2039c02f1146 0x51c13e81098ada 0x9c400d81d30182 0x212c41f89d70832)) (q (w 0x69c2e1411f9072 0x8b4303413f8832 0xc24183813f17a6 0x134450a86ad0406) (w 0x26c456d866f0cd2 0x1064079854b1272 0x23b440688a711b6 0x9c40ea8616827f))) (q (q (w 0x50649c86690832 0xbd446a846519f5 0x50407a870b0a52 0x4fc49c866b14ce) (w 0x96c4964141823e 0x3043bb825705b2 0x133c03d414f83a6 0x184c16b8513035e)) (q (w 0x9c44be841f0842 0xc24183814f0036 0x226c35686e70406 0x50444c85990fd2) (w 0x47c09f85ff0076 0xb64084850080f7 0x304466877b190e 0x10bc138801b03a6)))) (q (q (q (w 0x225c46688bf1156 0x62400d407b80f6 0x1ea08fc0670213 0x1ee03980c5005e) (w 0x128c04d821f02d9 0x63429380c70952 0x2b2a04dc0e104a6 0x5343358a671a5e)) (q (w 0x104c20e87490136 0x18442383bf106e 0x51a04dc637109a 0xa2453b413f8182) (w 0x26c09f856d0e3a 0x1cc0e98637109a 0x1844238003005e 0x52443b80c500f6))) (q (q (w 0xb64069400393ae 0x242c4e680c10072 0x1cc0e980790c6e 0xe07a800300f6) (w 0x80a01cc30d0195 0x20e401c80798b3a 0xe03d80730006 0x164412b825b0481)) (q (w 0x74c31b88cf061a 0x18446388cd107a 0x1cc001889701ea 0x242a001c0c500f6) (w 0xe3c4fd40398c6e 0x261446b831d091a 0x25dc1384073811a 0x2a4046c01b00f7))))) (q (q (q (q (w 0xc741c6854d05ea 0x26e425883f13ae 0xe7c0fd858f02d5 0x25f4184830703ba) (w 0x285434986ad0406 0x99c2a5866f0cd2 0x236c0c4801b00fe 0x1cc04d88ed101a)) (q (w 0x52401780c50006 0xec104831c8197 0xbc17a80cb0bfe 0x3f2065c003018a) (w 0x108c284892d0922 0x19bc50a854b04de 0x26a426786690dce 0xfc053831e81a7))) (q (q (w 0x281c12b89990086 0x2a401d80d30ec2 0x23fc476814903a6 0x80c18587b1060a) (w 0x25f2053c6690d5a 0x6c57f826703ba 0x80c1848307014e 0x19bc33486930d5a)) (q (w 0x1fc40688ed0a96 0xc039809b11b6 0x32c0a4802f018a 0x1040a287a480ff) (w 0x7cc182830b052e 0x80423a8bfb14f2 0x49c52b88d50516 0x104c1b3826704e2)))) (q (q (q (w 0x2a44fd854d0036 0xec18e838d018e 0x3cc065807f0bfe 0xbc0a480730136) (w 0x2612020c003018a 0x3e44eb407381f2 0x26e0a5876080ff 0xe603c830d0071)) (q (w 0xe403cc5ff020d 0xbc020807300fe 0x3e445f40398006 0x153417a80a9011a) (w 0x2324455831d071a 0x3140178039119a 0x4d442940038006 0x2162020c0030073))) (q (q (w 0x123407c840f071e 0x6b42f6831d071a 0xe020800310ca 0x106001801713ad) (w 0x1840c480f507e1 0xa9c30f40738292 0x1b8439882b70646 0x1c243838a210ca6)) (q (w 0x6c38585290926 0x16440be8a5d09ae 0x18dc1df890b061a 0x17fc33b898511fe) (w 0x59c00b803b0802 0xad409e407f81e6 0x9cc021804d063e 0x74c12b8999140e)))))) (q (q (q (q (q (w 0x104039807e8087 0xbe00180c5005e 0x184020c04301e9 0xbc44b891f08e6) (w 0x5240ba801702a6 0xa017c003018a 0x840a1404d80b6 0x54c2ff8699111e)) (q (w 0x1340b180170076 0x524001802f02ea 0xc00b803b1246 0x105426f85148007) (w 0x19340d1822e8043 0x8616d802105a2 0x2ec262890f01e9 0xc62628031005f))) (q (q (w 0x3d2026c0570035 0x1ce0188635013a 0x1ce0398031023d 0x2ff42db8a490659) (w 0xbd401181870596 0xc43584010047 0x2ff2018c03100e6 0x26a039cd330656)) (q (w 0x223c0438073093a 0x1ab4334804880e7 0x242c03982cf16de 0xc2fd884b0c6a) (w 0x3ac06b40498062 0x126024803100e7 0x7dc2f5837101b5 0x21c02482f50a46)))) (q (q (q (w 0xc0188403079e 0xe2024c39d0063 0x13f43f1407f8062 0x21c024817b1526) (w 0xc4428807f079e 0x16ec0d540318006 0x339a024c05702b6 0x2c3c6718027036e)) (q (w 0x4841e481d7011e 0xbd429b80231642 0x16c01840238312 0x16e02c8030804f) (w 0x18ec0cb86370045 0x9c03284e9088e 0xc0a4803102b2 0x5c2f6402780b6))) (q (q (w 0xc4013886500b7 0xc61fe801a804f 0x1fe0678105098d 0x2662031c063114d) (w 0x2b72046ca07008e 0xc2c10186ad0cd2 0x17ec3f9408f9096 0xbc01382f900ae)) (q (w 0x138401e8adc805f 0x31c06b403d81c6 0x21c17c8b670dee 0x69202bc0270006) (w 0x2d9c0438c1d018e 0xbc2fd80568137 0x2761fc80d680af 0x1fe0f881db00fd))))) (q (q (q (q (w 0x17434c81850085 0xbaa053c14916da 0x288426482030776 0x1bc437380e10d6e) (w 0x1fc053850101ce 0x190438584f30a52 0x24143f9808f0f62 0x15c00188a700c6)) (q (w 0x236c4258149024a 0x26a031c02711fe 0x1ec203fc08700de 0x212c40688ed007a) (w 0xa7405981f4807b 0x28c0d58c6d0706 0x29aa04dc0870aca 0x10d451140a7870a))) (q (q (w 0x1bdc3568c310d32 0x29c09d844f0716 0x18d4485830d007a 0x1fc04388ff1096) (w 0x6c57f8529111e 0xf601380030136 0x21c29b8b670ded 0x24423e8640814f)) (q (w 0x21c2b281ab0706 0x2f45b683cc8167 0x2f342ae8a230826 0x242c279844f0dee) (w 0x1ec4059801b0442 0x29c01e8905011e 0xc031808700fe 0x49444788ed00ae)))) (q (q (q (w 0x23fc46d884b0292 0x143c4cc403d804e 0x284c00d81d3140e 0x15c01389d70292) (w 0x38c56b40638006 0x2ce05182cf00ca 0x18c31a804501ea 0x2cc0f140bb80ae)) (q (w 0x22846278469026e 0x15c01381490176 0x30417340b380c6 0x7c40518c6d0382) (w 0x76c0d583b88177 0x22a2062c57d089e 0x46423e84cd084e 0x2ec00d806715a6))) (q (q (w 0x33c031803d0166 0x2ce02b800303e2 0x52405980bb0361 0xf42f680570006) (w 0x13ac1d382548167 0x6ac0ed84ef012a 0x17b40f880c7019e 0x52409481d30e16)) (q (w 0x8041338bfa812b 0x228462784691146 0x61a05dc14900ce 0x113c0ed81a90356) (w 0x33c05d81f109e6 0x6c2f681490252 0x19040138003012a 0x2cc031803d00ae))))))))) (q (q (q (q (q (q (q (q (w 0x59c02181b080c7 0x54c00b83e3131e 0x18e013814900c6 0x26c29b831503c9) (w 0x25604385650146 0x26e0ce80dd100d 0x17b2059c12909b5 0x52405980bb80fe)) (q (w 0xf4001805700c6 0x2cc05d8039007b 0x21940a4800300ae 0xf631d8039807a) (w 0x952031c6370071 0x2de27184e5016e 0x15f40ed806f0771 0x2de05981f1016e))) (q (q (w 0xb7434c818d0081 0x16443d886b3142a 0xc3447f808f0406 0x275c4c289cd0bfe) (w 0x18c05b803b0802 0xbc01c8027007a 0x2da017c1490006 0xbc07f40b78c6e)) (q (w 0x10434c402f8292 0x54c0b181490802 0x5240178175002e 0xbe0a480ff004e) (w 0x17fc4c2808f1b05 0x29c413040418076 0x52405980390376 0x23e0018057005e)))) (q (q (q (w 0x6ac1c5803515fd 0x80c22785290d5a 0x10447f80a7061a 0x17fc4e689d7130a) (w 0x2cc03f803b010e 0x15c01e808f0292 0x18c0018027005e 0x2cc03f803b1246)) (q (w 0xc02b802f0292 0x1bdc2198a22804f 0x1fc01d85ff0d32 0x21c274844f0166) (w 0x9c015853b02c6 0xbc02b80b300fe 0xe01c80030292 0x202013c4d50c41))) (q (q (w 0xc0fc402b819e 0x3c4132802c805f 0xd60018982805b 0x247431a81310981) (w 0x234a01cc0031216 0xc2fe86370056 0xf6001891d0072 0xf92020c02b124d)) (q (w 0xe60018039007a 0x21c06781a9030d 0x159400d403d8a6e 0x31c65d816080af) (w 0x6c14080cf1742 0x18e2018067044a 0xa94135826d0001 0x1ab415b8b7f1ade))))) (q (q (q (q (w 0x4dc33586690d46 0x3cc1868af91272 0x18c047c9050003 0x233401c88ed0aea) (w 0xdfa031c02f1096 0x1ba428a8413018e 0x236c2e6820b0302 0x33c31d88cd0c36)) (q (w 0x229c047884b061a 0x23b4017857500c6 0xc01c884b119a 0x24fa031c003123a) (w 0x2047c30d02e2 0x15d448a85fd11be 0x22fa000c5fd118a 0x260c31d808f0056))) (q (q (w 0xe400189830002 0xc48e802f00c6 0x18e0a485868003 0x24e43068b810cd5) (w 0x24542c8830d15f2 0x23c2fe88c50c76 0x125c03185fd118a 0x401c8003006a)) (q (w 0x6001891d005e 0x1bdc27683d50439 0xb403640638f62 0xac2fe8a1111a6) (w 0xeac08c80cf00c6 0x38405981f1018e 0x186c00180e3123a 0xd40a48001005e)))) (q (q (q (w 0x89c010402d8072 0xbbc5bf82a503be 0x19a435186ad0dce 0x53456b81370cd6) (w 0x8640688ed061a 0x229c043806f0079 0x860a480b30042 0x1c942f489b9038d)) (q (w 0xbbc146818705c6 0xf60f886a313aa 0xf601e866b0299 0x524059802111b6) (w 0xf44694021861a 0x52405985fd0056 0xb448e8021061a 0xe40178003006a))) (q (q (w 0x6001881d0002 0x400b80031239 0xe00b891c8003 0x8624d8727025d) (w 0x2fa015c88b0991 0xc74498402d86ce 0x83400d402f891a 0xbe0178b6c806b)) (q (w 0x6a01cc1ab0e09 0x74400d403d842a 0x1b64c8801a80c7 0x6a037c2130035) (w 0xe6400d408f83a6 0x2ee54d801a8167 0x6a05fcc110035 0x25bc00d40cb97d6)))))) (q (q (q (q (q (w 0x36e636801a81a7 0x6a06ecce90035 0x269400d40e39906 0x3ae385801a81cf) (w 0x6a078c2510035 0x158c00d40f38cda 0x3f61a4801a81eb 0x6a07fc12b0035)) (q (w 0x81400d41058a06 0x47e12484b8820f 0x6a090c2a30035 0xa4400d41259a66) (w 0x4a6131801a824f 0x6a095c59f0035 0x924170412f8392 0x286050801a8263))) (q (q (w 0x6a09ac1930035 0x46c00d41378b46 0x4ee147801a8237 0x6a051c0a30035) (w 0x4c00d413d8b2e 0x4fe4e7801a8027 0x6a0a0cc010035 0x7b400d411d823a)) (q (w 0x5260ad801a8287 0x6a0a5c24906d5 0x23400d40218042 0x126024801a811b) (w 0x6a054c0a90035 0x10c00d4095812a 0x10e00b803a8037 0x16241dd858f0db5)))) (q (q (q (w 0x444015414d8b1a 0x4519402b87aa 0xa400041118052 0x26e0cf809a829f) (w 0x55601480011a75 0x5520acc06b1281 0x15c0ac415b8252 0x2f4095415982b6)) (q (w 0xfa205ec2cf0342 0x56e09480290002 0x5640ad82f90099 0x23c04383a4809b) (w 0x57605489da82b7 0x564026810902b6 0x20fa0adc0290002 0x1a844d582ed0a2e))) (q (q (w 0xc141a286ad0d6a 0x2b40928145051a 0xf042bd8a1f0286 0x2db420980710336) (w 0xfc69b815104b6 0x196406680b903f6 0x1e841d28141011a 0x56c047804b0186)) (q (w 0xa40ac804d0212 0x2a7404380dc809b 0x2b609f812080e3 0x29401082df0255) (w 0x23c507854f131e 0x6c1f140218252 0x8400b8153131e 0x5040a8401b8052))))) (q (q (q (q (w 0x23c010801b0243 0xa4026815302b2 0x49629f8154809b 0x4ae014800113b5) (w 0x23c507804d0206 0x90209fc129024a 0x1f64188830d049a 0x1eec3e981458c6e)) (q (w 0x13401480010fae 0x4fc092804b011e 0x50454b8d3682b3 0x4fc0ac8387074a) (w 0x136092804d011e 0x48402680170255 0x1340a9808f027e 0x1043eb404d824a))) (q (q (w 0x469580290002 0x2b2020c04d0052 0x13407a800f009e 0x331406380be801f) (w 0x33425a40ad953a 0x1c4056800d001e 0x10409480570e4a 0x3b4068400d83f2)) (q (w 0x21c1e78a930aee 0x23c507804d0462 0x18ec1e3400f801a 0x2f43ec830d126a) (w 0x12c3dd8111001e 0xa4000808f141e 0x4a4006804d0c6a 0x19642e880b2801f)))) (q (q (q (w 0x3074020cb0f074a 0x13400782f901ce 0x32f2007c00d011e 0x2540ae40578252) (w 0x15c0478a0f0c6a 0x13400780290002 0x144c33b4071801a 0x2ac35a84cd1356)) (q (w 0xad45b68035068e 0x54405c825b037e 0x50c1d2830f007e 0x50432c808d081a) (w 0x2540548071070e 0x12c014800100ae 0xb3c31a808f141e 0x134006800f0146))) (q (q (w 0x8631d8020801f 0x8417c804101cd 0x134014800d011e 0x6a010c00f002e) (w 0x134007800d0c76 0x3402b808f0242 0x3c0a980290002 0x32412f400d8042)) (q (w 0xe3403d87d2801f 0x6c07c87c88037 0x109a00dc7d713b6 0x1fc31a87d91162) (w 0x6c3e087d713b6 0x409287bb0f7a 0x6c695800d0052 0x43de8125001a))))))) (q (q (q (q (q (q (w 0x5c4ed401b8052 0xa4000801b0043 0xcfc00c85348037 0x4942ba80290c82) (w 0x6a00cc12500e6 0x52c00e4035819a 0x760928635001a 0x7401ac03501ad)) (q (w 0x33406b40198032 0x30c0ff825e803b 0x106043863509b6 0x136043887b014d) (w 0x6c2a580b9005d 0x2c5c0ee402f824a 0x165435b869712fa 0x1a6428487470de2))) (q (q (w 0x3ec05c89730f16 0x324133880d11da 0x22ac0178b151b06 0x152c4828267009a) (w 0xa443289d70cee 0x17fc47f800d1766 0x6c01a80cd0076 0x1bc2026c019024a)) (q (w 0x12dc1ee805780d2 0x2734455830d005e 0x2ecc02686350082 0x275c2ff88ed10ca) (w 0xd4066803b0cee 0x49400680290032 0x52c03040198036 0x6403c8124805f)))) (q (q (q (w 0x40c06b802e806b 0x223c00c8125001a 0x28842e2402f806a 0x2dfc3fd86ad0826) (w 0x3344e6830d0b22 0x23fc48282670c6e 0x21940178bb30c76 0xa400c80351096)) (q (w 0xfaa006c01b001a 0x203c01c40198172 0x11e2017c0c90186 0x171c14a825f086a) (w 0x100c00c80c3101e 0x18201ac1530192 0x16c006404180b2 0x5a405c878a809b))) (q (q (w 0xbc02688650f62 0x54c00d8029005a 0xd431d8125001a 0xa4092801b001a) (w 0x1f2420c8292801b 0xf6a00dc7c30fa6 0x1f5c2ff803b0942 0x2854144823a805f)) (q (w 0x140437886eb0d6e 0x4f401487bd005e 0x1f4c3e484190fae 0xbe0a7800d0f86) (w 0xbc0a7801b0f79 0x33400dc00d0052 0x366a01ac0d7005f 0xa4025885d005e))))) (q (q (q (q (w 0x6c064806a809b 0x133459e89d680b3 0x16e61984c900ca 0x140447f81eb0dcd) (w 0x16c20085ff1156 0xa2405c81fb0bee 0x14a43d0808d0282 0xbc01d804d01d6)) (q (w 0x164084801b011e 0xa4320800d006a 0x166017891c809b 0x16e014802f0a71) (w 0xa4006809f10a5 0x1ae006840080d3 0x7ec100816b12d5 0xaa4184858f03ba))) (q (q (w 0x28546b7809b1052 0x1bac29e86b70d2e 0x14041e681470de2 0x106405c85f7039e) (w 0x152c01a801b00d6 0x99c017803b00b2 0x2612017c04d00b6 0x6c0178035819a)) (q (w 0xbc058801a805f 0x2dfc38084048037 0x203c007402f84ce 0x3a026c17f0186) (w 0x3e0c180c31542 0x16600680290e1d 0x3340a0804909b9 0x3455380c90186)))) (q (q (q (w 0x126092808f0036 0x18431b802b0045 0x8e092801b05ea 0x1ef4660808f0289) (w 0x6c3eb87d30f76 0xae09280290002 0x1074156405b803a 0x275c34c89cd0bfe)) (q (w 0x18dc066803b0802 0x12c024805b0212 0xac092801b001a 0xea2015c02b006a) (w 0x2dc6a287c7005e 0x1ef43e185fb1982 0x1f5c4ed87d30f76 0x4092801b001a))) (q (q (w 0xaa024c02b0052 0x3344eb405b80d2 0x12400e802280c3 0xbc31b89cc8047) (w 0x100445585ff11fe 0x3400780cd0076 0xac024805b00c2 0x157a00dc0230036)) (q (w 0xac006801b019a 0xb402480350092 0x4010801b824a 0x2e404940238052) (w 0xbe00d80290057 0x97a001c0030035 0x6201ac0c307fe 0x8c06480350052)))))) (q (q (q (q (q (w 0x2ec0a040498036 0x16e553808f01ba 0xc024800f0081 0x8a020c01b0046) (w 0x1a402d40618172 0x3a468b813080d3 0x1142ff8401139a 0x1a437f88b30c6e)) (q (w 0x3c02d804100c2 0xa406480350092 0x8c0218017001a 0x8a007c01b0006) (w 0x1be2017c00f005e 0x106025804d0172 0x17fc34c81730f15 0xbc020806100b2))) (q (q (w 0x5c0118003001e 0x223a001c01b0086 0xc021800f8bfe 0x7c406240038036) (w 0x276c0e584cd078e 0x1eec3eb87d9061a 0xa400087c90f7a 0x17ec6608635001a)) (q (w 0x4001863b0fae 0x44ed80cf0052 0x6442ea401b8052 0x244c00140239a56) (w 0xa400082b0805f 0xbc01187428083 0x55400687c30006 0x6843a786b51356)))) (q (q (q (w 0x1e3c3dd87bd0082 0x8e01480010036 0x46405b84cd0265 0x80417880e111b2) (w 0x330435089ab1a8a 0x1ab435a85fb13b6 0x55402081a10e9e 0x6c3c7830b0046)) (q (w 0x43de87bb0fae 0x4010800d0052 0x2043fb40018052 0x8600e80008037) (w 0x39406483ff1081 0x32401a40238126 0x2a8201ac001005f 0x32405c825f0336))) (q (q (w 0xc06180291226 0xf5416140418002 0x12d413c40439492 0x2c1c65180cd0b4a) (w 0x30c2ec800305ea 0x37a024c0010042 0x70420d82d30886 0x36c17387610b9e)) (q (w 0xa4051891306de 0x13600181250042 0x2db4026802f02dd 0x3420086770172) (w 0x4066803b0bfe 0x20c369825e809b 0x142c3ed83b70086 0x18d406180cd05ea))))) (q (q (q (q (w 0x314402b8b8c8087 0x10c5d980b916da 0x1340208d831a3e 0x17fc4768865061a) (w 0xec33b89cd13ae 0x8431a8029019a 0x1060008003024a 0x229c454830d0169)) (q (w 0x360a021c00d1072 0x22ac4eb8b6d162a 0x2c405c80cd04b6 0x4025808f0cb2) (w 0x21942ff812280af 0x137202cc0010052 0x33422a82c50192 0x18d400682f50092))) (q (q (w 0x8600080030042 0x12642581cb1099 0x233c1938353004d 0x3a409840278f66) (w 0x12401381cb119a 0x16401083130086 0x1340228a1900ae 0x3401486350082)) (q (w 0xc31d8003024a 0xa401a802a801b 0xa400c800d0002 0xc31d800d0002) (w 0x334007803a8007 0x60018001001b 0x219442c813d01a5 0x34a001c0010052)))) (q (q (q (w 0x3e00083ad023a 0x4bc14d829f0c81 0xc19e800f0956 0x1a001c001007a) (w 0x100c1e78055075a 0x14c000400f8002 0x8601e80008033 0x2013c1170001)) (q (w 0x42c000402b822a 0xf60898000806b 0x2020c10f0001 0xbf40004043821a) (w 0x1261948000808b 0x2026c3030001 0x14400040538536 0x156037800080a3))) (q (q (w 0x202bc2f70001 0x31c40004059877a 0x186065800080b7 0x2034c0d30001) (w 0x764000406b9462 0x1c6233800080df 0x203cc4850001 0x63c000407b8956)) (q (w 0x20e27c800080ff 0x2043c5190001 0x2c74000408d8f8a 0x2561ef80008127) (w 0x204dc1950001 0x55c000409f81fa 0x2a61438000814f 0x2055c5a10001)))))))) (q (q (q (q (q (q (w 0x195400040ad8332 0x2d657880008167 0x205bc5ad0001 0x3fc00040bb865e) (w 0x2fe1418000817b 0x2062cb7b0001 0x41400040cb849e 0x34e24f800081a3)) (q (w 0x206bc5b90001 0x1c0004037806e 0x36e11f8000800f 0x206ec1270001) (w 0xfdc00040df9592 0x39e097800081cb 0x2074c2190001 0x4d400040a18142))) (q (q (w 0x3d62b7800081db 0x207cc2d50001 0x4dc00040fb841e 0x3fe08d800081fb) (w 0x2081c13b0001 0x4c000410598c2 0x42608e80008027 0x2004c0090001)) (q (w 0x4b4000405f80be 0x601980008217 0x2472019c0cf01f1 0x1c940fc8053030e) (w 0x36c52740038006 0x3741d6810881f3 0x2f601080bd016e 0x3e419d81490369)))) (q (q (q (w 0x224027806f008a 0x2fc05e80270056 0x13e014802101e2 0x18d4029808708b9) (w 0xc027872503f2 0x21e00d86f680df 0x21c0fc86350129 0x1c9403780270056)) (q (w 0x182001c003009e 0x204081404f9492 0x140c0406f8066 0x840378061009e) (w 0x3b401b808c80c3 0x11144564037875a 0x237450c80c7029a 0x114182803701a2))) (q (q (w 0x27c5fe801b0126 0xeb40108033020e 0x6200dc003117e 0x18446d801b009e) (w 0x33fa00dc003075a 0x13c06d864101e6 0x39c03d80090806 0x8400d8007016e)) (q (w 0x2e6a00dc0290006 0x4c055800901fe 0x10a406780c7010e 0x7e402980f500f2) (w 0x14fc001801b0e4a 0x6e01183ea8007 0xa011cb9b048d 0x8c02240338c6e))))) (q (q (q (q (w 0x1140248cfe8047 0x18ec07640378042 0x41c5fe809f006e 0x100c0078007075a) (w 0x2ba001c0030292 0xc0a4802b004e 0x24dc40e400f8032 0xc14069825b1a76)) (q (w 0xeb4054807b02ea 0x524014800f009e 0x6407080030042 0x33c06380128007) (w 0x4e03181a4801f 0x2da007c00f1239 0x26a00cc00f03f2 0xcc0fc8095012e))) (q (q (w 0x6402a80030e4a 0x14c2148022804f 0xc392803303f2 0x3c1c34003804e) (w 0x6402080430026 0xd400f40038006 0x4e2e7806c801f 0x3ac047806905f1)) (q (w 0x1ac0a140198006 0x276a00fc08f00fe 0x17c032831915ae 0x11643198035001e) (w 0x2641b983750b62 0x15640e082bd0ae6 0x364012814301ca 0x7c070809100ae)))) (q (q (q (w 0x3f4167805500fa 0x6417a805300fe 0xc047804b01d6 0xad403881b4801f) (w 0x2c1c0188229004a 0x84028805505f2 0x1e84001800f011e 0x4c07140198006)) (q (w 0x7c04880d9004a 0x28c04580fd00aa 0x3c31a801900a6 0x4e00e800f8006) (w 0x100c06480a10b95 0x23c00980070186 0xe001800f019a 0x19c001400f98b2))) (q (q (w 0x666a084c50027 0xf6426580470099 0x860398018803f 0x6401082f90139) (w 0x214001402183f2 0x35040fc80190042 0x5a43b54019803a 0x10c02080a700b6)) (q (w 0x3ec2838038803b 0x6431a82f501d2 0x1f240c881ce8043 0x6400380670047) (w 0x19c0d040258006 0x640038003004a 0xc052881d0fda 0x640098006804b)))))) (q (q (q (q (w 0x8431b80248027 0x2e6c00040218c6a 0xbd403c808b0852 0x34ec012c01900a6) (w 0x2fda010c0210026 0x6400381c30046 0x29400180130f7a 0x2baa011c01313b6)) (q (w 0x2b42878305078e 0x31c3c7809b0012 0x1f5c0c880cf01aa 0x1d9c00c805f0386) (w 0x4c3de89db0f92 0x2b43c740098046 0x9041828319019e 0x18dc02f85910fae))) (q (q (w 0x3c13380130fa2 0xc00b863b0216 0x2600480210032 0x26004801313b5) (w 0x3e0a980b507d5 0x6402983950209 0x860668008802f 0x2612011c865042e)) (q (w 0x1fc16780b1039e 0x1c0658b6d039a 0x2eba013c0030032 0xdcc1fa81b9023e) (w 0x1c94013850d0676 0x4e40cd863100f2 0x7c06281510696 0x16411b8047007e)))) (q (q (q (w 0x37c58f80cd000a 0xc01e8017020a 0x6402980230012 0x33443d80f4800b) (w 0x6402980090176 0x73c33b4027800a 0x36a015cb6d130a 0xb3c03f8001039a)) (q (w 0x8407a87250056 0x1c0118003004e 0x3c32080050032 0x9429f40018012) (w 0x71412d8350800b 0xfd415a86c900ee 0x14340cd80b306e6 0xd2c06281510272))) (q (w 0x7ec023803f060a 0x5c08280df003e 0xc00c8053007a 0x8c0008635000a) (w 0xf8012 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8855446074959834120344),(1,1589294),(2,138554237272223),(3,933966),(4,927848188752412824),(6,1597599),(7,67707926500171707319517216),(9,1589279),(12,1589363),(13,67706930164299451685412897),(14,7084265881867572527137),(17,927848188752363584),(20,193),(22,16108019907),(23,106663299489937),(29,1753174),(30,14698143899),(32,10671579275),(33,10671579283),(41,1466482),(47,16912449650),(50,1277980),(58,132502560841774),(65,16376283250),(89,9298023803246062305434),(91,11409768562),(106,4612122915974116999197),(107,12617728114),(111,120409141166239),(119,1597543),(122,124259445424242),(123,113262785183791),(128,123709756268701),(130,120408470012063),(176,94018043199622),(290,1080969473349263407),(346,12685058214),(424,19647258394225192691089440),(588,107212048482320),(642,117657408495663),(748,8523269561547263983754),(827,15034138720),(914,15705358563),(1085,15235014794),(1109,14631485530),(1261,14362591262),(1292,1135030266030686301),(1358,1695939),(1363,123705729695889),(1386,32342381650910976496230442),(1462,123159664853081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577099 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x23fa00bc0d50ced 0x110c45585ff15aa 0x2cc0fd82c10106 0x1c02980b701ae) (w 0x176200fc0f50a52 0x7c16780410086 0x17c50c8065002e 0xec00c80f50e4a)) (q (w 0xbc2824017819a 0x3340078b6d002e 0x1c0118009000a 0x6400086350006) (w 0x4061801a8003 0x18dc000c0230012 0xd440e282b4800b 0xc1408082450676))) (q (q (w 0x37c55381fb046e 0x64029803d020a 0x2a9c282400f8006 0xe0018019000e) (w 0x3d4001804110f5 0x6400280cd001e 0xe00080230012 0x72000c63b0001)) (q (w 0xc0a981510192 0x1a000c0090002 0xa400c80010806 0x4c4ed80c10003) (w 0x2c000c0010172 0x1600880008007 0xc0b080150001 0xb40004005800a)))) (q (w 0x22040778000800f 0x1262003c001000e 0x1f0402e80f700ea 0x4002800710d6) (w 0xe000800d0006 0x18a9d0001 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h75 h91 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4006,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,Z1955,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u1 Z411 1),Z4092,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,(R u59 Z2173 59),Z3498⟩,⟨⟨Z648,Z4161,Z648,Z648⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3801⟩,⟨Z811,Z1770,Z2733,Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,Z2028,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4109,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1286,Z2242,Z3589⟩,⟨Z669,Z1532,(R u128 Z2478 128),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1812 34),Z2781,Z3950⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4057,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),Z2063,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4125,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u82 Z1332 82),Z2320,Z3641⟩,⟨Z720,(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R u82 Z914 82),Z1874,(R (R Z2883 u55 55) u64 64),Z3968⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4075,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1187,Z2117,Z3439⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,(R u91 Z1425 91),Z2345,Z3739⟩,⟨Z784,(R u98 (R u65 Z1689 65) 98),Z2653,(R Z3916 u124 124)⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R (R Z2005 u111 111) u119 119),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z426 1),Z4096,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,(R u75 Z2211 75),Z3525⟩,⟨⟨Z653,(R Z4165 u124 124),Z653,Z653⟩,Z1502,Z2379,Z3809⟩,⟨Z816,Z1780,(R (R Z2748 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u18 Z1081 18),Z2041,(R u128 Z3216 128)⟩,⟨⟨Z498,Z4113,Z498,Z498⟩,(R u18 Z1299 18),Z2256,Z3596⟩,⟨Z694,Z1536,Z2488,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2788,Z3955⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4061,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1129,Z2091,Z3325⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4129,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u91 (R u75 Z1375 75) 91),(R (R Z2326 u111 111) u125 125),Z3680⟩,⟨Z724,(R u128 Z1645 128),(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u91 Z948 91),Z1886,(R u128 Z2899 128),Z3972⟩⟩,⟨⟨⟨Z353,Z4079,Z353,Z353⟩,Z1192,(R u98 Z2145 98),Z3460⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1447,Z2359,Z3759⟩,⟨Z789,(R u34 Z1720 34),Z2671,Z3920⟩,⟨(R u82 Z999 82),(R u34 Z1918 34),Z2965,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4016,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1059,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u59 Z3080 59)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4101,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u91 Z1262 91),Z2228,Z3539⟩,⟨Z659,Z1509,(R (R Z2456 u47 47) u64 64),Z3823⟩,⟨Z820,Z1791,Z2755,Z3941⟩⟩,⟨⟨⟨Z186,Z4033,Z186,Z186⟩,(R u18 Z1094 18),Z2045,Z3222⟩,⟨⟨(R u75 Z539 75),Z4117,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u18 Z1308 18),(R Z2275 u124 124),Z3616⟩,⟨Z704,Z1546,Z2525,Z3873⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z2802,(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z282,Z4066,Z282,Z282⟩,(R (R Z1176 u71 71) u95 95),Z2102,Z3337⟩,⟨⟨(R u75 Z560 75),Z4134,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1406,Z2331,Z3697⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u128 Z1651 128),Z2623,Z3906⟩,⟨(R u91 Z960 91),Z1893,Z2904,Z3976⟩⟩,⟨⟨⟨Z399,Z4083,Z399,Z399⟩,Z1210,(R u98 Z2154 98),Z3465⟩,⟨⟨Z633,Z4152,Z633,Z633⟩,(R (R Z1471 u31 31) u61 61),Z2364,Z3764⟩,⟨Z793,(R u98 Z1732 98),(R Z2694 u124 124),Z3925⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z2989,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1069,Z2019,(R Z3097 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1273 91),Z2235,Z3553⟩,⟨Z665,Z1516,(R Z2461 u64 64),Z3830⟩,⟨Z828,Z1796,Z2767,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4053,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1108 82),Z2052,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4121,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u82 Z1325 82),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z713,Z1551,Z2541,Z3878⟩,⟨(R u82 Z907 82),Z1850,Z2872,Z3963⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4070,(R u7 Z307 7),(R u7 Z307 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2112,Z3417⟩,⟨⟨(R Z588 u11 11),Z4138,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1413,Z2339,Z3724⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨Z966,Z1901,(R u59 Z2916 59),Z3980⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4088,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1214,(R u98 Z2161 98),Z3491⟩,⟨⟨Z639,(R Z4156 u124 124),Z639,Z639⟩,Z1490,Z2369,Z3773⟩,⟨Z797,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3929⟩,⟨Z1021,(R u98 Z1944 98),(R Z3017 u124 124),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,Z1958,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z415 1),Z4093,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R (R Z2192 u11 11) u47 47),Z3505⟩,⟨⟨Z650,Z4162,Z650,Z650⟩,(R (R Z1499 u95 95) u125 125),Z2376,Z3803⟩,⟨Z812,Z1777,Z2736,Z3934⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4026,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1075,Z2031,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4110,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2250,Z3591⟩,⟨Z670,Z1533,(R u128 Z2480 128),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2782,Z3951⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z2064,Z3319⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4126,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1337,(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z721,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,(R (R Z2884 u55 55) u64 64),Z3969⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4076,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1189,(R u34 Z2125 34),Z3445⟩,⟨⟨Z621,Z4143,Z621,Z621⟩,(R u91 Z1426 91),Z2356,Z3741⟩,⟨Z785,(R u98 (R u65 Z1692 65) 98),Z2654,Z3917⟩,⟨(R u18 Z985 18),(R u34 Z1912 34),(R (R Z2960 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,(R (R Z2006 u71 71) u111 111),(R u59 Z3074 59)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4098,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1234,(R (R Z2217 u111 111) u123 123),Z3528⟩,⟨⟨Z654,(R Z4167 u124 124),Z654,Z654⟩,Z1503,Z2380,Z3813⟩,⟨Z817,Z1782,(R (R Z2750 u119 119) u125 125),(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z172,Z4030,Z172,Z172⟩,(R u18 Z1087 18),Z2042,(R u128 Z3217 128)⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,(R u18 Z1302 18),Z2258,Z3613⟩,⟨Z695,Z1538,Z2511,Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2789,Z3956⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4063 u124 124),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u7 Z1132 7),Z2093,Z3327⟩,⟨⟨(R u75 Z556 75),Z4130,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u91 (R u75 Z1381 75) 91),(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨(R u7 Z726 7),(R u128 Z1647 128),Z2594,Z3903⟩,⟨Z950,Z1887,(R u128 Z2900 128),Z3973⟩⟩,⟨⟨⟨Z391,Z4080,Z391,Z391⟩,Z1197,(R u98 Z2148 98),Z3462⟩,⟨⟨Z630,Z4148,Z630,Z630⟩,Z1455,Z2361,Z3761⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2679,Z3921⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z2966,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,Z2011,(R u59 Z3081 59)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4102,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u91 Z1264 91),Z2229,Z3540⟩,⟨Z660,Z1510,(R (R Z2458 u47 47) u64 64),Z3826⟩,⟨Z821,Z1792,Z2756,Z3942⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4050,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1100,Z2046,(R Z3228 u125 125)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4118,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u82 Z1316 82),Z2276,Z3617⟩,⟨Z705,Z1548,Z2537,Z3874⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2805,Z3960⟩⟩,⟨⟨⟨Z287,Z4067,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2103,Z3339⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,Z1407,Z2332,Z3703⟩,⟨Z777,(R u128 Z1652 128),Z2636,Z3907⟩,⟨(R u91 Z961 91),Z1894,(R u128 Z2905 128),Z3977⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4084,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1211,(R u98 Z2157 98),Z3467⟩,⟨⟨Z634,Z4153,Z634,Z634⟩,(R (R Z1473 u31 31) u61 61),Z2365,Z3765⟩,⟨Z794,(R u98 Z1735 98),(R Z2699 u124 124),Z3926⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),Z2997,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1070,Z2020,Z3177⟩,⟨⟨(R u65 Z452 65),Z4106,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u91 Z1274 91),Z2236,Z3560⟩,⟨Z666,Z1527,(R u128 Z2473 128),Z3831⟩,⟨Z829,Z1799,Z2768,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2055,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u75 Z545 75),(R Z4122 u124 124),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u82 Z1328 82),(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z717,Z1552,(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨(R u82 Z909 82),Z1852,Z2878,Z3965⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4072,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1182,Z2114,Z3432⟩,⟨⟨(R Z590 u11 11),(R Z4139 u124 124),(R Z590 u11 11),(R Z590 u11 11)⟩,(R Z1418 u27 27),Z2341,Z3733⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨Z970,Z1903,(R u59 Z2927 59),Z3981⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4089,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1215,(R u98 Z2163 98),Z3493⟩,⟨⟨Z645,Z4157,Z645,Z645⟩,(R Z1494 u95 95),Z2370,Z3774⟩,⟨Z805,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3930⟩,⟨Z1023,(R u98 Z1948 98),(R u63 (R u59 Z3019 59) 63),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4094,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1225,Z2198,Z3506⟩,⟨⟨Z651,(R Z4163 u124 124),Z651,Z651⟩,Z1500,Z2377,Z3806⟩,⟨Z814,Z1778,Z2745,Z3935⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4027,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1076,Z2039,(R u128 Z3214 128)⟩,⟨⟨Z486,Z4111,Z486,Z486⟩,(R u18 Z1290 18),Z2253,Z3594⟩,⟨Z671,Z1534,(R u128 Z2481 128),Z3857⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2783,Z3952⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),Z2076,Z3321⟩,⟨⟨(R u75 Z551 75),Z4127,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u91 Z1369 91),(R Z2324 u111 111),Z3651⟩,⟨Z722,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z917,Z1881,(R u128 Z2896 128),Z3970⟩⟩,⟨⟨⟨(R u7 Z319 7),(R Z4077 u124 124),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1190,(R u34 Z2126 34),Z3452⟩,⟨⟨Z622,Z4144,Z622,Z622⟩,(R u91 Z1428 91),Z2357,Z3756⟩,⟨Z786,(R u98 (R u65 Z1694 65) 98),Z2664,Z3918⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4013 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u59 Z3075 59)⟩,⟨⟨(R u65 Z437 65),(R Z4099 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2223,Z3536⟩,⟨Z656,Z1504,Z2381,Z3816⟩,⟨Z818,Z1789,(R (R Z2752 u119 119) u125 125),Z3939⟩⟩,⟨⟨⟨Z184,Z4031,Z184,Z184⟩,(R u18 Z1088 18),Z2043,(R u128 Z3218 128)⟩,⟨⟨(R Z509 u66 66),Z4115,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1303 18),Z2262,Z3614⟩,⟨Z700,Z1540,Z2512,Z3866⟩,⟨(R u18 Z891 18),(R u98 Z1836 98),Z2800,Z3957⟩⟩,⟨⟨⟨Z275,Z4064,Z275,Z275⟩,(R (R Z1151 u31 31) u55 55),Z2096,Z3328⟩,⟨⟨(R u91 (R u75 Z557 75) 91),(R Z4131 u124 124),(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2329,Z3684⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u128 Z1648 128),(R u59 Z2603 59),Z3904⟩,⟨(R u91 Z952 91),Z1888,(R u128 Z2902 128),Z3974⟩⟩,⟨⟨⟨Z392,Z4081,Z392,Z392⟩,Z1200,(R u98 Z2151 98),Z3463⟩,⟨⟨Z631,(R Z4149 u124 124),Z631,Z631⟩,(R (R Z1469 u31 31) u61 61),Z2362,Z3762⟩,⟨Z791,(R u98 Z1730 98),Z2680,Z3922⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2977,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,Z2013,Z3085⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4103,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u91 Z1265 91),Z2230,Z3542⟩,⟨Z663,Z1513,(R (R Z2459 u47 47) u64 64),Z3827⟩,⟨Z825,Z1794,Z2757,Z3943⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),Z2047,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u75 Z542 75),Z4119,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨Z706,Z1549,Z2538,Z3875⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z2859,Z3961⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2106,Z3341⟩,⟨⟨Z581,Z4136,Z581,Z581⟩,Z1410,Z2333,Z3706⟩,⟨Z778,(R Z1653 u95 95),(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨Z962,Z1898,Z2912,Z3978⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4085,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1212,(R u98 Z2158 98),Z3488⟩,⟨⟨Z637,Z4154,Z637,Z637⟩,Z1478,Z2367,Z3767⟩,⟨Z795,(R u98 Z1736 98),Z2700,Z3927⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),Z2998,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4023,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1071,Z2021,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u91 Z1277 91),Z2240,Z3561⟩,⟨Z667,Z1528,(R u128 Z2475 128),Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2776,Z3948⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4055,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),Z2057,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4123,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u82 Z1329 82),Z2309,Z3633⟩,⟨Z718,Z1606,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R u82 Z910 82),Z1854,(R (R Z2880 u55 55) u64 64),Z3966⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4073,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1184,Z2115,Z3434⟩,⟨⟨(R u75 Z599 75),Z4140,(R u75 Z599 75),(R u75 Z599 75)⟩,(R u91 Z1421 91),Z2342,Z3735⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),Z2647,Z3914⟩,⟨(R u18 Z972 18),Z1904,Z2946,Z3982⟩⟩,⟨⟨⟨Z405,Z4090,Z405,Z405⟩,Z1216,Z2166,Z3495⟩,⟨⟨Z646,Z4158,Z646,Z646⟩,(R (R Z1495 u95 95) u125 125),Z2371,Z3799⟩,⟨Z806,Z1746,(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨Z1025,(R u98 Z1949 98),(R u63 (R u59 Z3023 59) 63),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z1985,(R u59 (R Z3042 u27 27) 59)⟩,⟨⟨(R u1 Z424 1),Z4095,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1227,(R u75 Z2200 75),Z3521⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,Z1501,Z2378,Z3808⟩,⟨Z815,Z1779,(R (R Z2747 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2040,(R u128 Z3215 128)⟩,⟨⟨Z497,(R Z4112 u124 124),Z497,Z497⟩,(R u18 Z1297 18),Z2254,Z3595⟩,⟨Z690,Z1535,(R Z2483 u111 111),Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2787,Z3954⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z2088,Z3323⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4128,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u91 (R u75 Z1370 75) 91),(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨Z723,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R Z941 u27 27),Z1882,Z2897,Z3971⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4078,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1191,(R u34 Z2132 34),Z3458⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,(R Z1446 u124 124),Z2358,Z3758⟩,⟨Z787,(R u98 (R u65 Z1695 65) 98),Z2665,Z3919⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4014 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u59 Z3079 59)⟩,⟨⟨(R u65 Z440 65),(R Z4100 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1259 u27 27),Z2224,Z3538⟩,⟨Z658,Z1507,Z2435,Z3817⟩,⟨Z819,Z1790,Z2753,Z3940⟩⟩,⟨⟨⟨Z185,(R Z4032 u124 124),Z185,Z185⟩,(R u18 Z1089 18),Z2044,(R u128 Z3219 128)⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1305 18),Z2267,Z3615⟩,⟨Z701,Z1545,Z2513,Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z2801,Z3958⟩⟩,⟨⟨⟨Z276,Z4065,Z276,Z276⟩,Z1156,Z2100,Z3335⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4132,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1394,Z2330,Z3686⟩,⟨(R u75 Z751 75),(R u128 Z1650 128),(R u59 Z2609 59),Z3905⟩,⟨Z953,Z1892,(R u128 Z2903 128),Z3975⟩⟩,⟨⟨⟨Z398,Z4082,Z398,Z398⟩,Z1202,(R u98 Z2152 98),Z3464⟩,⟨⟨Z632,(R Z4150 u124 124),Z632,Z632⟩,(R (R Z1470 u31 31) u61 61),Z2363,Z3763⟩,⟨Z792,(R u98 Z1731 98),Z2683,Z3924⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),Z2978,Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4020,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1065,Z2016,Z3091⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,Z2233,Z3543⟩,⟨Z664,Z1515,(R (R Z2460 u47 47) u64 64),Z3829⟩,⟨Z826,Z1795,Z2762,Z3945⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,(R u82 Z1107 82),Z2051,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u75 Z543 75),Z4120,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z707,Z1550,Z2539,Z3877⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2871,Z3962⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4069,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2109,Z3378⟩,⟨⟨(R Z587 u11 11),Z4137,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1412,Z2335,Z3716⟩,⟨Z779,Z1659,(R (R Z2642 u119 119) u123 123),Z3909⟩,⟨(R u91 Z963 91),Z1900,(R u59 Z2914 59),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4086,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1213,(R u98 Z2160 98),Z3489⟩,⟨⟨Z638,Z4155,Z638,Z638⟩,Z1481,Z2368,Z3769⟩,⟨Z796,(R u98 Z1737 98),Z2706,Z3928⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),Z3001,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1072,Z2025,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,Z1280,Z2241,Z3582⟩,⟨Z668,Z1529,(R u128 Z2477 128),Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2778,Z3949⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),Z2058,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u75 Z547 75),Z4124,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u82 Z1331 82),Z2311,Z3639⟩,⟨Z719,Z1623,(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨(R u82 Z912 82),Z1866,(R (R Z2881 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4074,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1186,Z2116,Z3437⟩,⟨⟨Z617,Z4141,Z617,Z617⟩,(R u91 Z1423 91),Z2343,Z3738⟩,⟨Z783,(R u34 (R u1 Z1669 1) 34),Z2652,Z3915⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2958,Z3985⟩⟩,⟨⟨⟨Z406,Z4091,Z406,Z406⟩,Z1217,Z2170,Z3496⟩,⟨⟨Z647,(R Z4160 u124 124),Z647,Z647⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3800⟩,⟨Z807,Z1769,(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨Z1032,(R u98 Z1950 98),(R u63 (R u59 Z3024 59) 63),Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
