import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15033172035) (lf 548871) (lf 548871)) (lf 62125695688745) (lf 14430150809) (lf 3408159)) (node (lf 936836693155217544) (lf 1548349) (lf 9298154428528259072156) (lf 3359063)) (node (lf 32437673615379) (lf 15638077641) (lf 129758144512202) (lf 9664225296)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 139104664576213) (lf 1335360))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 1117010369560772760) (lf 3309867)) (node (lf 14161207443) (lf 138551150149804) (lf 128658297348258) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 120410282221707) (lf 139104127639725) (lf 10201071640)) (node (lf 1384489) (lf 8855378520966094717072) (lf 1684412238985478230) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 136354072559706) (lf 10403029131) (lf 10403029131)) (lf 16443187381) (lf 120410617757850) (lf 3522875)) (node (lf 1237015) (lf 1745097) (lf 127558852821190) (lf 3342701)) (node (lf 18144022437905) (lf 14027432139) (lf 132507057856721) (lf 113260167282716)) (node (lf 1400875) (lf 120410953375891) (lf 1711436585126035516) (lf 16107044910))) (node (node (node (lf 3154370577) (lf 133056342933606) (lf 3154370577) (lf 3154370577)) (lf 66524816023577) (lf 139103322218715) (lf 3211591)) (node (lf 10330320810210796666888) (lf 127007486173319) (lf 136904835915945) (lf 3449251)) (node (lf 123705863938193) (lf 114363102478534) (lf 134706483716275) (lf 13825064990)) (node (lf 7315234829) (lf 1810645) (lf 3326211) (lf 16912449594)))) (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 16711868617) (lf 3522847)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 193520556802128) (lf 3359067)) (node (lf 50031738740763) (lf 15638012041) (lf 1941613) (lf 123154966773776)) (node (lf 1417385) (lf 114912858284177) (lf 139104933028021) (lf 14362001443))) (node (node (node (lf 40133852209159) (lf 126458199326806) (lf 40133852209159) (lf 40133852209159)) (lf 1482805) (lf 50033349713947) (lf 3457327)) (node (lf 7748434236364146507923) (lf 1441187618644951072) (lf 860261) (lf 3178857)) (node (lf 8117414157133615939732) (lf 129206509461643) (lf 132507057627309) (lf 119856968712216)) (node (lf 3288670217) (lf 47834460741651) (lf 8121032761) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 128657893703776) (lf 13624369291) (lf 13624369291)) (lf 1515699) (lf 68725987057755) (lf 3375425)) (node (lf 47830836371475) (lf 47834058006599) (lf 127008761233574) (lf 3457393)) (node (lf 53328528793617) (lf 14832771277) (lf 132506990543024) (lf 126454307012636)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 139104127525053) (lf 524346))) (node (node (node (lf 5301854219) (lf 133056611369066) (lf 5301854219) (lf 5301854219)) (lf 12416524441) (lf 139103053766861) (lf 3424585)) (node (lf 10805780631) (lf 1035945575462789254) (lf 132506789159081) (lf 3391869)) (node (lf 123156108083344) (lf 1712209) (lf 134156727894194) (lf 827422)) (node (lf 15906218155) (lf 16443416725) (lf 3547567) (lf 14630469696)))) (node (node (node (node (lf 1335443) (lf 119860592590926) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 15101239449) (lf 3260709)) (node (lf 5570224147) (lf 35738221977629) (lf 1585320401323032608) (lf 3539291)) (node (lf 120407060603019) (lf 58829174300683) (lf 68726792478765) (lf 131951059927056)) (node (lf 1368103) (lf 132506252353741) (lf 1135041812513849524) (lf 15033720928))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 7852204085) (lf 1558295504352788506) (lf 3195187)) (node (lf 10182981059645553156114) (lf 811075) (lf 7047274595) (lf 3359083)) (node (lf 2214846491) (lf 1053962173263995018) (lf 1135037413930401964) (lf 133051108442136)) (node (lf 11342766217) (lf 63228026183699) (lf 16712114361) (lf 548910))) (node (node (node (lf 86321394720907) (lf 138553498501216) (lf 86321394720907) (lf 86321394720907)) (lf 12013854871) (lf 68725718605853) (lf 3506497)) (node (lf 10268893319) (lf 98531217821732469624815622) (lf 66528037642313) (lf 3277173)) (node (lf 35736342732817) (lf 14832738445) (lf 7852679267) (lf 136349911810076)) (node (lf 94569476931722) (lf 6241820755) (lf 139104060407996) (lf 14630469690))) (node (node (node (lf 5301985287) (lf 136355548954736) (lf 5301985287) (lf 5301985287)) (lf 136901614182553) (lf 123709890928797) (lf 3342667)) (node (lf 12416458905) (lf 4899528713) (lf 1925227) (lf 3539325)) (node (lf 811043) (lf 62128917192783) (lf 68727597867123) (lf 16241279006)) (node (lf 15906349229) (lf 1540278906820018198) (lf 3244303) (lf 15704342592)))) (node (node (node (node (lf 188423) (lf 128656685744206) (lf 188423) (lf 188423)) (lf 131953274978448) (lf 16711950489) (lf 3211559)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 1859683) (lf 3440993)) (node (lf 119857170497674) (lf 120410416455883) (lf 139104396091627) (lf 85772107743256)) (node (lf 15503532199) (lf 123709085524113) (lf 991319) (lf 15704342563))) (node (node (node (lf 221195) (lf 126458467762266) (lf 221195) (lf 221195)) (lf 12685058227) (lf 120960977617098) (lf 3359035)) (node (lf 99516339658901) (lf 630857) (lf 128108608643271) (lf 3506539)) (node (lf 18144022470681) (lf 6241755211) (lf 1657386792527921232) (lf 10469359644)) (node (lf 15637815465) (lf 118211795902611) (lf 68726792364093) (lf 15033172014))) (node (node (node (lf 95118293082253) (lf 16643981413) (lf 95118293082253) (lf 95118293082253)) (lf 35737953542169) (lf 53332555702301) (lf 3195205)) (node (lf 14429642887) (lf 127008023060679) (lf 136905372803303) (lf 3252619)) (node (lf 53330676293657) (lf 44535523139655) (lf 7718330451) (lf 376862)) (node (lf 7315234859) (lf 1745107) (lf 3195139) (lf 15704342586))) (node (node (node (lf 97316510998665) (lf 138555109113976) (lf 97316510998665) (lf 97316510998665)) (lf 1414163272303001642) (lf 139103053717661) (lf 3293521)) (node (lf 32437673631771) (lf 1646791) (lf 1630362445917274154) (lf 9663922192)) (node (lf 1859747) (lf 62128917192777) (lf 112434528969722038816768052) (lf 1335342)) (node (lf 1360113478899417126) (lf 118211661586583) (lf 3522841) (lf 16912449600))))) (node (node (node (node (node (lf 155659) (lf 15435874371) (lf 155659) (lf 155659)) (lf 35737416622097) (lf 15101255881) (lf 3440927)) (node (lf 936845489248239752) (lf 35738222026805) (lf 9298167940976408625308) (lf 3424599)) (node (lf 50029859659795) (lf 14027399305) (lf 129758144512170) (lf 113259361976336)) (node (lf 1384611) (lf 114912858316945) (lf 139104664576181) (lf 1335363))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 16308936883) (lf 1117015867118911640) (lf 3326251)) (node (lf 12013756563) (lf 1441187618913452080) (lf 133056343859362) (lf 3162467)) (node (lf 103914654638235) (lf 129206375243915) (lf 130307900154029) (lf 10201096216)) (node (lf 3825541159) (lf 8855446076609772716176) (lf 2039929) (lf 16241680498))) (node (node (node (lf 11476770955) (lf 138553095848026) (lf 11476770955) (lf 11476770955)) (lf 16443220149) (lf 1810525) (lf 3277117)) (node (lf 17044108140563) (lf 1745101) (lf 127558852821158) (lf 3285391)) (node (lf 35736342749209) (lf 14832738507) (lf 132507057660081) (lf 117658213859356)) (node (lf 32438747504683) (lf 133605092909203) (lf 139104664527069) (lf 16241279022))) (node (node (node (lf 5301854225) (lf 136354877866086) (lf 5301854225) (lf 5301854225)) (lf 11511308765289616048152) (lf 123709890977949) (lf 3293511)) (node (lf 10330428900450345598996) (lf 127008023044231) (lf 128108608430249) (lf 3187075)) (node (lf 123705863905425) (lf 13960339658) (lf 134706483585203) (lf 14362001438)) (node (lf 11879686315) (lf 2007253) (lf 3350935) (lf 548928)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 14430052505) (lf 3178789)) (node (lf 1204243) (lf 68723570860085) (lf 193520556802080) (lf 3391835)) (node (lf 50031738707987) (lf 1663051) (lf 68727060930667) (lf 9664503824)) (node (lf 1482921) (lf 132506252353743) (lf 136905641074869) (lf 14362632278))) (node (node (node (lf 40134926082057) (lf 128657222615126) (lf 40134926082057) (lf 40134926082057)) (lf 3825639475) (lf 1558296054712647754) (lf 3506479)) (node (lf 15944596496403) (lf 581699) (lf 893029) (lf 3211625)) (node (lf 8117414157133615939724) (lf 129207314768011) (lf 139104127393965) (lf 123155503644696)) (node (lf 7046832169) (lf 63228026200147) (lf 1693419988130267192) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 131956428636256) (lf 13624500363) (lf 13624500363)) (lf 1515687) (lf 53332555816989) (lf 3408193)) (node (lf 10256777027746147745798) (lf 56630151028807) (lf 1908841) (lf 3482023)) (node (lf 53330676293663) (lf 15906513101) (lf 132506722107568) (lf 128653330300956)) (node (lf 90067113590792198824411146) (lf 1089990970819895442) (lf 139104597410012) (lf 548922))) (node (node (node (lf 5301985291) (lf 136355146301546) (lf 5301985291) (lf 5301985291)) (lf 16711622825) (lf 121510733389981) (lf 3162443)) (node (lf 10268893321) (lf 1646665) (lf 1080992019110232232) (lf 3416479)) (node (lf 319523) (lf 53331750412365) (lf 134156727763122) (lf 15435874334)) (node (lf 12685025453) (lf 1761367) (lf 3383707) (lf 15033172032)))) (node (node (node (node (lf 89070240874630) (lf 123159127523406) (lf 89070240874630) (lf 89070240874630)) (lf 97318323159184) (lf 16711852185) (lf 3309861)) (node (lf 3422773267) (lf 68723839311925) (lf 15101305041) (lf 3318163)) (node (lf 85772310036618) (lf 58829979607051) (lf 68727060930605) (lf 133050571571216)) (node (lf 56628003282983) (lf 123709085556881) (lf 1135043461982617780) (lf 1335397))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 4094074901) (lf 121510733439131) (lf 3309875)) (node (lf 86321931657363) (lf 598083) (lf 7047274535) (lf 3391851)) (node (lf 2080595991) (lf 1053962173398212746) (lf 1135039063399170220) (lf 136349643374616)) (node (lf 15637749927) (lf 102158438002440724053245970) (lf 16712016057) (lf 13825065006))) (node (node (node (lf 95117487743115) (lf 15435874405) (lf 95117487743115) (lf 95117487743115)) (lf 1368215) (lf 68725987057749) (lf 3522881)) (node (lf 118207768879239) (lf 118211393167559) (lf 66528037642281) (lf 3309941)) (node (lf 53330676293661) (lf 15906480269) (lf 7852679251) (lf 138548935098396)) (node (lf 128654337392778) (lf 7852433491) (lf 1139544861982818492) (lf 15033172026))) (node (node (node (lf 5301985311) (lf 138554572243056) (lf 5301985311) (lf 5301985311)) (lf 1116994424494424216) (lf 139103322218701) (lf 3359055)) (node (lf 12416393353) (lf 7047094345) (lf 59930564976683) (lf 3383707)) (node (lf 1368227) (lf 53331750412305) (lf 68727329415221) (lf 16643981342)) (node (lf 15906218125) (lf 14430134471) (lf 3277077) (lf 16107044928)))) (node (node (node (node (lf 319495) (lf 131955220676686) (lf 319495) (lf 319495)) (lf 1466419) (lf 16711753881) (lf 3309863)) (node (lf 10403094675) (lf 139100905971869) (lf 63229100089443) (lf 3473761)) (node (lf 51131384569883) (lf 129206509478091) (lf 132507057873101) (lf 10200793112)) (node (lf 127004935774343) (lf 132505178546321) (lf 942183) (lf 15704809578))) (node (node (node (lf 352267) (lf 128657491050586) (lf 352267) (lf 352267)) (lf 16443154611) (lf 990912328639266970) (lf 3391803)) (node (lf 117108525703317) (lf 696393) (lf 128108608643239) (lf 3539307)) (node (lf 18144022470673) (lf 7315497035) (lf 1657386792527921200) (lf 10469457948)) (node (lf 15637881001) (lf 133605361361107) (lf 1711436585663037532) (lf 827438))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 66524816023605) (lf 68725987057693) (lf 3227973)) (node (lf 963853893275631750) (lf 127007083520135) (lf 132506789404873) (lf 3309943)) (node (lf 53330676293649) (lf 5436465227) (lf 7718330419) (lf 475166)) (node (lf 4094042157) (lf 14832804051) (lf 3227907) (lf 16107044922))) (node (node (lf 114908697043081) (lf 1414163272303001626) (lf 139103053652125) (lf 3162451)) (node (lf 50029859676187) (lf 15638012103) (lf 1630361895557480490) (lf 9664053264)) (node (lf 434211) (lf 62128917192721) (lf 139104933028083) (lf 475171)) (node (lf 1450033) (lf 118211594469526) (lf 3375389) (lf 13825065027))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342595) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446959) (lf 16711950551) (lf 3473695)) (node (lf 936845490254913676) (lf 35738222026797) (lf 1843297) (lf 3473751)) (node (lf 32437673615371) (lf 1908937) (lf 129758144315562) (lf 117657408552976)) (node (lf 1417379) (lf 123709085573321) (lf 134706483601589) (lf 13825064995))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 16308920467) (lf 1794139) (lf 3359023)) (node (lf 14161240211) (lf 1441187618913452064) (lf 133056612294818) (lf 3309923)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 139104396091597) (lf 113259898847256)) (node (lf 7046766631) (lf 1728595) (lf 8121131113) (lf 16643981347))) (node (node (node (lf 13624254603) (lf 15033213024) (lf 13624254603) (lf 13624254603)) (lf 16443154581) (lf 53332555817045) (lf 3309885)) (node (lf 17044108140551) (lf 14228750536) (lf 1044962122311188646) (lf 3375473)) (node (lf 53328528793625) (lf 15906480331) (lf 132506990739664) (lf 119857237147676)) (node (lf 58827831877675) (lf 133605361344659) (lf 139104664527037) (lf 16643981358))) (node (node (node (lf 5301985297) (lf 138553901154406) (lf 5301985297) (lf 5301985297)) (lf 12416622745) (lf 139103053766869) (lf 3342663)) (node (lf 10330428900450345598984) (lf 963883583378350214) (lf 136905372803273) (lf 3219847)) (node (lf 88521156264080) (lf 13960339654) (lf 133605898215603) (lf 14630469662)) (node (lf 12684992683) (lf 1745045) (lf 3482023) (lf 13825065024)))) (node (node (node (node (lf 1204363) (lf 16912449603) (lf 1204363) (lf 1204363)) (lf 62126769446929) (lf 16711868569) (lf 3195173)) (node (lf 1812111379) (lf 68723570860077) (lf 1585320401323032608) (lf 3473755)) (node (lf 50031738707979) (lf 58829979639883) (lf 62129722712141) (lf 126453501706256)) (node (lf 1482925) (lf 123709085573265) (lf 139104664330421) (lf 14631067738))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 7852171315) (lf 1558296054712647706) (lf 3522863)) (node (lf 29139004497941) (lf 614467) (lf 958565) (lf 3309929)) (node (lf 8117414155484147122316) (lf 981897982156300426) (lf 1135039063399416012) (lf 126454038577176)) (node (lf 7046897705) (lf 50033483997203) (lf 16712114409) (lf 475182))) (node (node (node (lf 909820593553113227) (lf 133055940280416) (lf 909820593553113227) (lf 909820593553113227)) (lf 1466535) (lf 68725718605909) (lf 3440961)) (node (lf 10268893331) (lf 43435608825863) (lf 62129454243913) (lf 3506545)) (node (lf 35736342732825) (lf 14027432077) (lf 1085497268139327664) (lf 131951865233436)) (node (lf 90068884478223274941366282) (lf 1089990970954113170) (lf 139104597409980) (lf 13825065018))) (node (node (node (lf 3154370567) (lf 138554169589866) (lf 3154370567) (lf 3154370567)) (lf 16711622809) (lf 139103053766813) (lf 3195211)) (node (lf 10268876937) (lf 5436416071) (lf 1117020816129196200) (lf 3473789)) (node (lf 352291) (lf 53331750412361) (lf 133605831098546) (lf 15704342558)) (node (lf 15906250925) (lf 5839151175) (lf 3293453) (lf 827456)))) (node (node (node (node (lf 1105927) (lf 13825253454) (lf 1105927) (lf 1105927)) (lf 131953275011240) (lf 16711950537) (lf 3326245)) (node (lf 5570256915) (lf 68723839311917) (lf 15101206689) (lf 3375457)) (node (lf 119857237680274) (lf 99739700883462732043010058) (lf 110016824868412175078228012) (lf 136349106503696)) (node (lf 56628003266567) (lf 132505178579089) (lf 991347) (lf 15435874339))) (node (node (node (lf 900812294652502150) (lf 123159932829786) (lf 900812294652502150) (lf 900812294652502150)) (lf 7852236853) (lf 121510733373595) (lf 3326259)) (node (lf 99516071190675) (lf 630851) (lf 6913024071) (lf 3441003)) (node (lf 1288047087694594070) (lf 1679437) (lf 1974385) (lf 138548666662936)) (node (lf 12416589993) (lf 120410953392339) (lf 136905574121656) (lf 14362001454))) (node (node (node (lf 112709673787531) (lf 16107044965) (lf 112709673787531) (lf 112709673787531)) (lf 101167016493206) (lf 53332555767837) (lf 3547567)) (node (lf 14429659287) (lf 127007486189767) (lf 62129453998121) (lf 3342709)) (node (lf 35736342700049) (lf 8707854109071898132620) (lf 7852679219) (lf 286750)) (node (lf 1417261) (lf 7852499029) (lf 3162371) (lf 827450))) (node (node (node (lf 9961593097067841011718) (lf 136355683172466) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 33539064487963) (lf 123709890863261) (lf 3408207)) (node (lf 6789122479188201341064) (lf 12101532530700077023240) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 1400995) (lf 62127843434513) (lf 68727597867093) (lf 16912449566)) (node (lf 8707709976289488486540) (lf 14430134423) (lf 3277079) (lf 16241279040)))) (node (node (node (node (lf 581639) (lf 133054732320846) (lf 581639) (lf 581639)) (lf 63225878437907) (lf 1117015867253227720) (lf 3162411)) (node (lf 10403111059) (lf 139100905906333) (lf 106994141352965631956762658) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 113813212455051) (lf 132507057873069) (lf 10200924184)) (node (lf 15503515783) (lf 132506252353681) (lf 942167) (lf 16107044899))) (node (node (node (lf 614411) (lf 131956025983066) (lf 614411) (lf 614411)) (lf 12685090997) (lf 120960977617050) (lf 3473723)) (node (lf 954862087250813074) (lf 11953940565911115726914) (lf 128108608413863) (lf 3244397)) (node (lf 35736342749213) (lf 7315628109) (lf 1657386792527724592) (lf 10469507100)) (node (lf 15637749897) (lf 133604958691475) (lf 1711436585663037500) (lf 15435874350))) (node (node (node (lf 112711552868493) (lf 128658296356966) (lf 112711552868493) (lf 112711552868493)) (lf 35737953443865) (lf 123709890978005) (lf 3293509)) (node (lf 1253401) (lf 127008023109831) (lf 132506789404841) (lf 3342711)) (node (lf 88521223381137) (lf 1504246261309063238) (lf 7718199347) (lf 524318)) (node (lf 7315267629) (lf 16443416787) (lf 3260675) (lf 16241279034))) (node (node (lf 114910844559497) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3277139)) (node (lf 32437539397651) (lf 13490512009) (lf 130307900334283) (lf 9664151568)) (node (lf 368681) (lf 101553310987325458780586000) (lf 136905641320661) (lf 1335354)) (node (lf 35737416622125) (lf 15101255893) (lf 3391773) (lf 14362001475))))) (node (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 15101255833) (lf 3490079)) (node (lf 936845490254913672) (lf 35738222026781) (lf 53332555735073) (lf 3539287)) (node (lf 50029859659787) (lf 1646729) (lf 129207784521898) (lf 119856431841296)) (node (lf 1482915) (lf 132505178595529) (lf 139104933028053) (lf 13825761358))) (node (node (node (lf 891803995751907463) (lf 14362124374) (lf 891803995751907463) (lf 891803995751907463)) (lf 1089970077883973778) (lf 51133398278171) (lf 3408175)) (node (lf 14161436819) (lf 1441187618913386528) (lf 827491) (lf 3342691)) (node (lf 8117288054694580748428) (lf 120410416439435) (lf 139104396091565) (lf 117657945423896)) (node (lf 3825606697) (lf 50033618231379) (lf 8121131065) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 126458870415456) (lf 11476885643) (lf 11476885643)) (lf 9002857885867424759956) (lf 53332555817037) (lf 3350935)) (node (lf 47830836387863) (lf 1630279) (lf 127558852591782) (lf 3408241)) (node (lf 35736342749201) (lf 13758980237) (lf 132506990739632) (lf 123155772080156)) (node (lf 58827831894059) (lf 981902380739747986) (lf 139104664395965) (lf 16912449582))) (node (node (node (lf 3154370571) (lf 131957099724906) (lf 3154370571) (lf 3154370571)) (lf 16711622837) (lf 121510733455517) (lf 3375433)) (node (lf 10268893333) (lf 1035941177416278150) (lf 136905372803241) (lf 3375485)) (node (lf 123156108116120) (lf 13893189830) (lf 134156727894226) (lf 15033171998)) (node (lf 11611234445) (lf 16443482325) (lf 3514795) (lf 14362001472)))) (node (node (node (node (lf 1335435) (lf 117661569302606) (lf 1335435) (lf 1335435)) (lf 132503030833297) (lf 16711950549) (lf 3227941)) (node (lf 3422740499) (lf 68723570860061) (lf 193520556703776) (lf 3490139)) (node (lf 120407060603027) (lf 50033081278475) (lf 62129722712109) (lf 128652524994576)) (node (lf 98967590600866) (lf 132505178595473) (lf 1117027414004367540) (lf 15033172003))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 4094107701) (lf 1558296054712582170) (lf 3162419)) (node (lf 46731190542357) (lf 680003) (lf 1892455) (lf 3342697)) (node (lf 8117414157133615890572) (lf 1053955576194228362) (lf 1080994218401956012) (lf 131951596797976)) (node (lf 11879653543) (lf 50033618214931) (lf 136905641238713) (lf 524334))) (node (node (node (lf 9887797121270329483274) (lf 136354475212896) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1466519) (lf 68725718605901) (lf 3473729)) (node (lf 118207768879251) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3539313)) (node (lf 53328528777241) (lf 15906611405) (lf 1990771) (lf 133051376877596)) (node (lf 129204227498123) (lf 1744981) (lf 139104597278908) (lf 14362001466))) (node (node (node (lf 5301854215) (lf 133057014022256) (lf 5301854215) (lf 5301854215)) (lf 136901614280857) (lf 139103322218709) (lf 3244363)) (node (lf 12416393365) (lf 7047028807) (lf 1117024664621220008) (lf 3506557)) (node (lf 417827) (lf 62127843434569) (lf 2007157) (lf 16107044894)) (node (lf 12684992653) (lf 5839151127) (lf 3211535) (lf 15435874368)))) (node (node (node (node (lf 73735) (lf 126457662455886) (lf 73735) (lf 73735)) (lf 131953275011216) (lf 15101141145) (lf 3162407)) (node (lf 5570453523) (lf 68723839311901) (lf 123709823778976) (lf 3408225)) (node (lf 119857237680266) (lf 99740291179273090748661770) (lf 110016824881924623227781164) (lf 138548129792016)) (node (lf 10847144904496058220550) (lf 132506252353737) (lf 991335) (lf 15436374118))) (node (node (node (lf 1138699) (lf 14630559834) (lf 1138699) (lf 1138699)) (lf 7852171285) (lf 120410684874907) (lf 3211577)) (node (lf 99516339626131) (lf 696387) (lf 6913024039) (lf 3457387)) (node (lf 1318945) (lf 5436448843) (lf 62129722695761) (lf 10469228572)) (node (lf 11879653513) (lf 133605092925651) (lf 2072701) (lf 14630469678))) (node (node (node (lf 112710479093899) (lf 16241279077) (lf 112710479093899) (lf 112710479093899)) (lf 1515577) (lf 68725987057741) (lf 3178821)) (node (lf 14429642899) (lf 113812943986823) (lf 108807751456828358694338600) (lf 3162487)) (node (lf 53328528744465) (lf 1695823) (lf 64329148424243) (lf 1335326)) (node (lf 3288703019) (lf 7852433429) (lf 3187075) (lf 15435874362))) (node (node (node (lf 1187857) (lf 138554706460786) (lf 1187857) (lf 1187857)) (lf 33539064422427) (lf 139103322218653) (lf 3539279)) (node (lf 1269787) (lf 14027399367) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 1466531) (lf 62128917192781) (lf 68727597867061) (lf 376867)) (node (lf 3288719403) (lf 14430036119) (lf 3375385) (lf 16643981376)))) (node (node (node (node (lf 13355786375) (lf 136353267253326) (lf 13355786375) (lf 13355786375)) (lf 11289920812058490978322) (lf 1008923978503880856) (lf 3244331)) (node (lf 12013723795) (lf 103915929829532) (lf 133606435250403) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 129207314784459) (lf 139104127639757) (lf 10201022488)) (node (lf 1035920284480454790) (lf 8265082710607389065360) (lf 843863) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 12416622741) (lf 120960977551514) (lf 3506491)) (node (lf 954862087519273109) (lf 1679561) (lf 127008828350631) (lf 3309933)) (node (lf 53328528793629) (lf 7315496973) (lf 1657386792259289136) (lf 10469531676)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 1711436585662906428) (lf 15704342574))) (node (node (node (lf 112711552966797) (lf 131956831289446) (lf 112711552966797) (lf 112711552966797)) (lf 66524816023593) (lf 123709890977997) (lf 3342661)) (node (lf 31337759285257) (lf 118211393151111) (lf 136904835915977) (lf 3424633)) (node (lf 123705863938201) (lf 114363102478534) (lf 134706483716307) (lf 548894)) (node (lf 7315365933) (lf 14295916693) (lf 3293443) (lf 16643981370))) (node (node (lf 792721505079361672) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3342675)) (node (lf 50031738724379) (lf 1712329) (lf 130307900137643) (lf 9664200720)) (node (lf 434217) (lf 123709085573325) (lf 136905641320629) (lf 524323)) (node (lf 35737416622121) (lf 16711868629) (lf 3359007) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eba43dc4ab0a29 0x1bfa43ec207041a 0x21fe43e86fb040a 0xb12440c37106b9) (w 0xbdc1b1488385fe 0x167c418488586ce 0x2226030870c910f 0x19242ffc6f30bfd)) (q (w 0x223637986489117 0x4d2447c88b054d 0x1f7c0a588918212 0xd8a449c8410ee6) (w 0x17a432948958706 0x1b7a44bc2a90ca7 0x226632686df8dc2 0x130244dc1090fa5))) (q (q (w 0x102c162489d893e 0x22863798624913f 0x1f5a451c14b091d 0x1a52452c8390212) (w 0x1bcc31c48a78bfe 0x1c32454c6950c73 0x1be2455c85f06f6 0x184a456c76f06f6)) (q (w 0xaf40c0865d0d26 0x22c60ad848e915f 0x1892459c8890ed5 0xc9421c4625911a) (w 0x22de0d984ee916b 0x220a45cc2df06cd 0x22ee1b288838682 0x1b1245ec34106c9)))) (q (q (q (w 0xe2416248bf8de6 0x17a430448c18706 0x196c36c86bc8c13 0xd9228ac2bd0a2a) (w 0x81415448c386d2 0x231e143874c918b 0xd7a464c2c706c9 0x166441448cb9182)) (q (w 0x221c43148cd8b2e 0x16643da4887919a 0x22ec1b348cf8f8a 0x234619383669177) (w 0x234e0a581470e11 0x20e246ac38d06c9 0x16542cb883f093e 0x182c371862e91af))) (q (q (w 0xa8a317c181043e 0x9042c948d98512 0x804269853a8483 0xb9c1c082c489a7) (w 0x7a42e648db85ee 0x18e432448dd83ca 0xa24152827911bf 0x14642a248e18296)) (q (w 0x23961ec888291c7 0x239e21f843d092e 0x1a5a474c57b0ad5 0x4a475c6e90dd6) (w 0x1a7c34e48ed8f16 0x1234478c65111df 0x123247ac2a711e7 0x1bac32548f7914e))))) (q (q (q (q (w 0x44400948f98dd2 0x1bcc34448fb821e 0x18fa47fc69511fb 0x1bac31d49018bce) (w 0x1a3a481c6010c77 0x23ec3e849019202 0x1e3400948fb8efa 0x241647e86e68f1b)) (q (w 0x4a3d5c7ab0025 0x1e4400947818f02 0x1df63be80128f23 0xd7a483c3850589) (w 0x117c483490985ba 0x11cc1bf8496920f 0x242e20b8411058a 0x2436239846f0589))) (q (q (w 0x243e2348319087d 0xa9a44fc401113d 0x1794314491191e2 0x45c00681148c53) (w 0x45e1bf82c4822b 0x1a0a489c21b04f5 0x1bcc34046838dc2 0x20cc2cc88788d03)) (q (w 0x245e1a585ca922b 0xb12316c5e90c59 0x1a0434a491988d2 0x247637586e89237) (w 0x18322f3c5e70c0d 0x181e0c086370dca 0x247e4128599109d 0xaf23c5c78b031d)))) (q (q (q (w 0x16643ef49218cae 0x16643b949238f9e 0x178c30a49258ec6 0x14942a245e38302) (w 0x1f9c2ce87f48c2b 0x24a62bd8568924f 0x19ca495c49f0a05 0x24be34a892d8de6)) (q (w 0xd92498c6eb0d15 0xb4c1b2493385ba 0x20b426c8828926b 0x24e62928548926f) (w 0xd8a49dc4dd098d 0xc9c21c493d86fe 0xa241438752927f 0x1f5c14387489283))) (q (q (w 0x1d3c14387dc9287 0x1ce414b87c6928b 0x21643038262928f 0x25263bc80128c0f) (w 0x67a3c3c7870025 0x6cc2a5419f82e6 0xc04276494b835e 0x20ba4a6c5490a8e)) (q (w 0x1d224a7c59f0b36 0x25463eb876b01f2 0x254e17f83050a95 0xd9c17f83410745) (w 0x1794364495586ca 0x12428284a492af 0x2144228883492b3 0x7c4282495b8e8e)))))) (q (q (q (q (q (w 0xd2c299495d83ca 0x258637986b092bf 0x9f24b1c2e106c9 0x1ac24b2c28f038e) (w 0x259e27b853b117e 0x1ac24b4c2df06c9 0xa92358c2a5111a 0x2584373488d91f2)) (q (w 0x25b637185d492d7 0x25be0c080050c16 0xa9a4b8c1fb0a91 0x175400249738c92) (w 0xbdc17445d58bae 0x1b1e48e86c68baf 0xd8a4bac02306c9 0xa9a2ebc3670bae))) (q (q (w 0x237c152497791be 0x237e46f827c92f3 0x25ee3ef81c70f89 0xb124bec31906cd) (w 0x17a4320497f870e 0x190628485c08bd3 0x1b9a251c1790945 0xca41b349818c72)) (q (w 0x11c02485069307 0x261e1928366930b 0x19ca4c4c5190a05 0x179432748bf917e) (w 0x14f415485e58d92 0x262e28c85ca8d93 0x10e448cc4651231 0x1d9c0308708931b)))) (q (q (q (w 0x264636586b6931f 0x90c2e549938c7a 0x71c27c49958ba2 0x13e44c9827c932f) (w 0x1ace37586b29327 0x17424ccc38706c9 0x136c2a2499b8a12 0x267e2848544933b)) (q (w 0x19ee32b86e30cf5 0x195c335c6e30cd5 0x241a4d0c2bd062a 0xc94220490788ba) (w 0x26962c385ce9347 0x269e17e82fb037d 0x26a63e082030e21 0x21fc4d449ab840a))) (q (q (w 0x26b628585c09353 0xe144d7c2d506c9 0xb4c1fe82c49363 0xefc22049b387f6) (w 0x26de285853c936b 0xb124dcc2dd06cd 0x117c16249bb85a6 0x26fe22e8438937b)) (q (w 0x1cf24e0c45f0871 0x941fd49c3851e 0xf8416249c58042 0x27261a482ff138f) (w 0x15142a481b909d9 0x27361f182c49397 0x273e1fe84030589 0xfea4e8c1eb053d))))) (q (q (q (q (w 0xf8421e49d385be 0x105416249d5858a 0x276617c82c493af 0x1f22139c18904e5) (w 0xf6c16249db838e 0x26f622e89bc93bb 0x85e10c8189042d 0xd8a10cc31906c1)) (q (w 0xbe41b249df8092 0x45e1c2811693c3 0x17ae2f586e70b81 0xaf4002896d0cad) (w 0x60e0c180128caf 0x16d21cbc3970589 0xbfc24b496d8996 0x27961f185ca93c7))) (q (q (w 0x279e41180ff0e85 0x122a4f4c2f905c9 0xdec24749eb9222 0x27be34f86cc93db) (w 0x27c6234831f087d 0x10f44f9c3e70acd 0x11842e749f58776 0x27e617c83fa93ef)) (q (w 0xd140f884fd0a5d 0x27ee2e785cb0ace 0x27f609a88a70915 0x26d421c80f70886) (w 0xd0c21e49ff877e 0x28c0894a018882 0x281606381349407 0x1802503c28f04f9)))) (q (q (q (w 0xbdc2634a098dd6 0x127c2b34a0b8602 0x240e481827c941b 0xcba507c0f9140a) (w 0x284621e84390092 0x14c2509c2970549 0x17ac3444a15869e 0x142c27a45eb8856)) (q (w 0x286626c854a942f 0x195a345ca090d15 0xb121d3c3af074e 0x275a504c4170822) (w 0xe441cb49d7881e 0x15140f68a14872f 0x1b2c3464a158a96 0x14a416246b78d6e))) (q (q (w 0x123a365c9530a8e 0x3e409a4a1b914e 0x16bc12584c2943b 0xb141da832c8b5f) (w 0x288616e83fa943f 0x122a511c449085d 0x289e2168a2591fe 0xc5c2f086470ce1)) (q (w 0x147c2804a29800a 0x1a72516c31b1457 0xefc3db49ef93de 0x123c497835c945f) (w 0x28c650d8134925f 0x664519c4dd0985 0x28de1b6848e946b 0x67a51cc3710f81))))))) (q (q (q (q (q (q (w 0x1a5c2454a3b835e 0x197e32f82bc947b 0x63c299819b1465 0x28fe2cb87c49467) (w 0x165c3de4a418f7a 0x291606a871c9487 0x1702523c3ff1481 0xe2c1b14a4991f2)) (q (w 0x293614487ac9497 0x167c3de4a4f8f5e 0x294e2cf87b494a3 0x1d62523c7bd148e) (w 0x58c52ac6fb00c6 0x229e453813494af 0x1a8452cc6531425 0x29761b4835e94b7))) (q (q (w 0x122252fca510f69 0x14e2530c53913de 0x22fe1b88881117e 0x127c531c3e30acd) (w 0x1222523ca4714cb 0x1a5c1b187b306e2 0x15bc2dd86e90dd6 0x299e3e385670dd3)) (q (w 0x1d640a281091461 0xfec20680c10e3a 0x25b45304a698f5a 0x28fc3d9837104d6) (w 0x88c0c783630f7a 0x11243e087790ac2 0x29ac374856a94d7 0xd2c1a2850914ce)))) (q (q (q (w 0x112428d87c10a46 0x291c162851f0f8e 0x299e1b8853c8dd3 0x28fc535c40514a5) (w 0x1ba43dc8a6d8f7a 0x1ba421c87b68dd3 0x291c162834f068a 0x13840cc84c28dd3)) (q (w 0x8ec0c7859314df 0x1ba424f85670ada 0x291c162851f0a46 0x23fc24646e98ef2) (w 0x1ebc084814b085a 0x1ecc1b887ad0eb2 0xd2c3e3844906c6 0x1f0437483a50a3e))) (q (q (w 0x29c61ec82c4948f 0x291e3dc86e9148e 0x29ce16283b714a5 0x1ef43748a470a36) (w 0x291c1a28a72948f 0x294a523c7bd0dd2 0x1ba452387b7077e 0x28fc3de8a6b0f7a)) (q (w 0x52c5134a478f7a 0x1eb43ac87af0212 0x29d61d2844914e7 0x141c21f804703a1) (w 0xb141a2834f0a46 0x29c253bc49f0776 0x1edc53a87c70a3e 0x291c374877914ee))))) (q (q (q (q (w 0x1ba43bc8a7694f3 0x7442834a77948e 0xf1c1a28523001a 0x1ee420283d9058a) (w 0x1ba43bc8a7714f2 0x15a253bca47093e 0xaf253cc57f0446 0x1b1c2dd465b8cb6)) (q (w 0x9417246c78a72 0x29f62608a7b8986 0x22de26088b70991 0x1ba253fc4cb0a71) (w 0x127c45b88cf07e6 0xd8a523ca77148e 0x146c5384a778652 0x1d62374c6e9148e))) (q (q (w 0x2a0613f8a478212 0x1a7434f87ad0c7e 0xc6c3d983710912 0x112428185010382) (w 0x15b42bd821b0f8e 0x2a0e3e086e90ace 0x68431780970859 0x63c146828b04ea)) (q (w 0x15ac2b7857f0b7e 0x1bbc3448a810436 0x1a5434f86f30c7e 0x1ddc22484890d3a) (w 0x9d62a787bb0ef2 0x1f1a344c57b0b95 0xda41a4868904ea 0x7040e787ad06c6)))) (q (q (q (w 0x67a13ac31b0a0a 0x16c412a81d10312 0x4c11280d70ad6 0x22e4282877904ea) (w 0x1a5424642758636 0x2a1e0ad87ae950b 0x29a213ac6e904e9 0x16c412a4a6985ce)) (q (w 0xc2c2824a898ad6 0x2a044408a8b8382 0x1a7c379863f0ce6 0x1124244869d0d2a) (w 0x257414f467386e2 0x1a242e6847b0686 0x158411186730f8e 0xb1c3d68a890436))) (q (q (w 0x29a44e280d907f6 0x9d43d983710dd2 0x9d63e082c51506 0x14140e08a070f59) (w 0x122434e869f0c7e 0x1f1c1b187b306e2 0x11ac1a489190e72 0xc7c07b84390886)) (q (w 0x1ba413a87b71402 0xd8a13ac7c1058a 0x1a7608b86738636 0x9d613a84050f71) (w 0x1bea379c10904fd 0x1a741624a0782b6 0x270618f89c08d3b 0x9d63de827514a5)))))) (q (q (q (q (q (w 0x15aa534c1b309d5 0x107a541c57f0446 0x2a362da8a8984da 0x108a547c109085d) (w 0xaf2548c3fb01aa 0xc7c21c465d8cba 0x9d613a8a409527 0x159c2b6823b0b25)) (q (w 0x2a5e2f282a6952b 0x2a6618d838106c5 0x1bec0fd83950a91 0x514144806313d6) (w 0x11243ac87af0f5a 0x2a760ac87ae9537 0x1ecc2068a9b0e39 0x9d454c87bd14a6))) (q (q (w 0x1ee254dc6e9058a 0x29ae3de8a9b14d6 0x290254dca990589 0x139c0c74a4194d6) (w 0xd2411c895d0a8a 0x1a242b585cd0686 0x29043e38a3f0af6 0xb143de86e90ef2)) (q (w 0x4243d64a4184ea 0x7440f1854894d7 0x280421c80470692 0x2a7e18f85050ef2) (w 0x1eda33dc67b0579 0xb1413a8a41153e 0x52c3d742758dd2 0x70454087ac9483)))) (q (q (q (w 0x1a7c3474a818436 0x1ef41ff8a52953f 0x9d63de8a3f04ea 0x9ea51fc4650b95) (w 0x424454c48b1152 0x296c2454aa18296 0x1404025832c94b7 0x9845224aa38a06)) (q (w 0x11bc2e54a458f5e 0x1f1a553c581154b 0x2aa622184490b96 0x125a555c21b04f1) (w 0x24342e54aad87c2 0x295e52b8420955f 0x29f2558c1e503a1 0x2a54559c4050b5a))) (q (q (w 0xb141a1831b0ba2 0x12c558856714c6 0x9d4495849f0a02 0x288a531c7790dd2) (w 0x18fc34f868f148e 0x9d2347ca810f5a 0x1a3c3e3469f94ca 0x29964c085be8d1f)) (q (w 0xd0c3db85d10d1d 0x1ee434f82c5063e 0x12c558830b14c6 0x24ac24f856d0a02) (w 0x9d63bc86e904ea 0x1282347c4d90a89 0x5dc11344a182f2 0x12960bc84a4844f))))) (q (q (q (q (w 0x74a0e8c17503a1 0x5dc55841d382ea 0x7360b681cc8d3f 0xc5a168c2ab05a1) (w 0xab418a4317855a 0x135e25484d6862b 0x87a2bcc4ad0af1 0x12ac28b421f82de)) (q (w 0xece15783b28a2f 0x65a0e5c16d0395 0xaac167419782d6 0x5c60b8849c859f) (w 0x181a0b7c16f0c5d 0xab4514449d8f4a 0x18be0bc89588c0f 0x28ca1d3c2af074d))) (q (q (w 0x177c00247798016 0x17862f080048bbf 0x122ecc5d90009 0x177400245db8bb6) (w 0x17763058180800b 0x602305c60d0301 0x18440c0460d8c1e 0x60630981808c1f)) (q (w 0xbd215ec6590579 0x199c17a46118cd2 0x184e36d85a085eb 0x168232cc6dd0b41) (w 0x1bac2fe45a18dae 0x184637086108bfb 0x1a8a2fcc6550bf1 0x1b8c30b46558dc6)))) (q (q (q (w 0x1876371861c8c2f 0x18c22d0c6e30b41 0x1b9433646318dca 0x176637285d88ccf) (w 0xaf2305c6e50c15 0x1b642ed42bd8dca 0x183636c860c8bb7 0x1232dc6d90cb5)) (q (w 0x1b0c30740058d86 0x17b634985ec8c1f 0x19e2331c6930cc5 0x1a4c2ef46698d26) (w 0x1976349865c8bbf 0x18d2311c6470c45 0x191c2f046358c8e 0x5ce0b980128bc3))) (q (q (w 0x4a0c3c1870025 0x5d4009417982f2 0x5de0bb801282eb 0x4a0c2c1850025) (w 0x1e4c00946478f06 0x19e63ab80128cdb 0x4a349c7970025 0x1e7c00946a38f46)) (q (w 0x1b5e3d380128d87 0x63a009c79b0025 0x3c0c7400b8016 0x46008818e801f) (w 0x5c625382b102e1 0x18ba0c7c3b5137d 0x4e450744a7808e 0x1b660ce84c88c5f)))))))) (q (q (q (q (q (q (q (w 0xcb40ba86db85c2 0x12c16283bb077a 0x1b8617186d88dbb 0x1b8e0538177078e) (w 0x5d2372ca570f65 0x1b941e183f30db2 0x125c37185691566 0xc6c1a082c30096)) (q (w 0x24ac36e831f0686 0x1ba424f850104ea 0xb8c1e346d994da 0x152a36ec0a702ee) (w 0x14c40f6818909da 0x1b8e250856689db 0x1b96007800b02ed 0x1c743ac81091409))) (q (q (w 0xd8a375c13702be 0xd0c1b14757863a 0x1e4e14382a48f07 0x3fc39c479784c2) (w 0xf1c05385688f37 0x1e8e2928aae8f3f 0x1bec3d3c0630f65 0x272a4dfc75912b3)) (q (w 0x9dc27c4a0f8a4a 0xa9c2f2853c9453 0x87c2ef86329467 0x298e144827a94af) (w 0xa1c540c0f904f5 0x2ace18c83629563 0x10fc0b0831912b1 0x281450e80f70e72)))) (q (q (q (w 0x256609b845f018e 0x15b24f9c3db13e5 0x233a55ac56907ba 0x2ade16283fd13ae) (w 0x15142a581ed0a61 0x2aee44887589573 0x14ba55ec68b0861 0x2b062e78abf83e2)) (q (w 0x24142174aa5954a 0xa3c22880ff0b82 0x2a5e1448a969587 0x1b22562c499116d) (w 0x1bec43f826106ea 0x1ebc0af81610e3a 0x24cc4674375826e 0x2b1e52482a68d93))) (q (q (w 0x15b2564c0a1078d 0x17843534acb8932 0x58424b4acd82e2 0x2b4623a8393159f) (w 0xc34569cac30f59 0x1ce45688a5495ab 0x1f042858ab715aa 0x223a52ac6d90f7e)) (q (w 0x1ed43d686eb0512 0x21fc3d786c9080a 0x4dc569873915a2 0x24f41858343092e) (w 0x29b452a87b306fe 0x1efc3e0850b156e 0x24243d946c98db2 0x1eca375c30b061a))))) (q (q (q (q (w 0x223c448493d9266 0x1c7406387ad0512 0x125c09b87af0eb2 0x10642a58a1503f6) (w 0x1b643da88cf09b2 0x2adc1c88a6d0b6e 0x29562f0867e911f 0x7242268ad38766)) (q (w 0x10bc21880190186 0x18e447e813504fa 0xa2415286490bfe 0x1ec40a187ad0212) (w 0x1bac1f5854f0eee 0x1ebc3ac82610722 0x101420387c50e3a 0x29b436c87bf111e))) (q (q (w 0x2522364cab70d92 0x223e00780110016 0x86c56ac3a50ad5 0x474055816e95af) (w 0xc4c0e5804f04f6 0x1ce40b884f509ee 0x58432a861d0bda 0x82412c85dd0302)) (q (w 0xa940d3887f10fa 0x18ec3598649054e 0x4d430085ff0bfa 0x1ddc3dd80c714d6) (w 0x1d643d781370502 0x1f0424b84190e3a 0x173c28485250696 0x1ed4467857b0d12)))) (q (q (q (w 0xcd453684af0a9e 0x1f1c23986d90f7e 0x26fa027cab70d92 0x2ae55b839306fe) (w 0x30c1e884d10cad 0x10c42d580690032 0x23f436f8135085e 0xa94324864d0bfe)) (q (w 0x17442b7828114d6 0x1ddc3d887bb155e 0x1b243e38473066a 0x2b2a08ec261156e) (w 0x13d4189c21b074a 0x23f44b0827b0862 0xa1c15286490c72 0x47449e45ed8f5a))) (q (q (w 0x1ebc24b81370dd6 0x1f1436c87bf14da 0x11cc05584070e3a 0x13c36487c7156e) (w 0x1ce407d85ec823b 0xd1448487b306ea 0x4dc375811d0a12 0x29b43d78261092e)) (q (w 0x101c38e87c50f7e 0x1f1c55b84730156 0x1b643e0804f0d92 0x22642d5411d8eb2) (w 0x15bc14084cb054a 0x149455785d10a8a 0x1c743d78261023a 0x2ac24b8407026e)))))) (q (q (q (q (q (w 0x1b243e384730f8a 0x13c202804f156e 0x47626c8a14809f 0x152c28481fb158d) (w 0x13d22f6c4d90a8a 0x7ac10945fd8d66 0x15142a485d109ba 0x2acc3d3461d8a4a)) (q (w 0x10840b187590df6 0x2ac22f84970586 0x1b2655b804f0f6e 0xdd435d8a590e71) (w 0x1ebc09b850b142e 0x35c06c894886eb 0x151425c83fb0f4f 0x2a5424c83750f82))) (q (q (w 0xdd63e287bf0f8e 0x13d4163853706b9 0x15b4060849907f6 0x3dc3ac8a03026a) (w 0x14dc2a287c08a6f 0x258436f85ab0996 0x192432685ff125a 0x15bc1408123054a)) (q (w 0x1ecc1ba8aaf0ba2 0xc2c1908319068a 0x1c74500843904c2 0x1ebc3648407077e) (w 0x1b643df8497026e 0x1edc22f82c314da 0x2ac3e28ab7009e 0xdd652682a48157)))) (q (q (q (w 0x3dc0aa8a050eb1 0x14dc20c871c8a6f 0x142c29e86cf0c12 0x1bec21f87c11352) (w 0xda41c983410722 0x14de3e3845f0f7e 0x16f40e283d5115d 0xb24144827d0b82)) (q (w 0x9741af87b30f5a 0xfc41ba82c704b2 0x18ec48e86830c92 0x281430086030bfe) (w 0x1ddc3d887bb018e 0x10e421f83a501ee 0x16f42b7856686eb 0x58450b89470932))) (q (q (w 0x180437d86b3123a 0x280407b8a0500c6 0x19363e3850b026e 0x16f432a83d51241) (w 0x5c416482890b82 0x24743418a1707e2 0x256430086030d66 0x142c19a87b10f76)) (q (w 0x19341d287ad018e 0xdd418583190f66 0x153c3e0850b0eb2 0x1f1c19a84af0f7e) (w 0x193622f8497026e 0x14241a283750eb1 0x1c7432684d90a8a 0x14dc24b81370832))))) (q (q (q (q (w 0x1f1c22f83350f5e 0xd641be43758f7e 0x14e40b882ed09ea 0x177426586690caa) (w 0x97410485b50302 0xa94153825704b2 0x1a0c4ab864907e2 0x18142ff80770d66)) (q (w 0x28140b286010c06 0x1ebc3ac8137018e 0xe9407b84190e3a 0x10fc24b82810246) (w 0xd2c2e787c10872 0x15ec2848525068a 0x10143da83750d12 0x13c3db845f0156))) (q (q (w 0x153c24287770f76 0x29b425786d90f7e 0xfea027cab7066a 0xb1c1ae40ab85c6) (w 0xbb62ca87c48247 0xdd602783598f86 0x17aa1bec5fd0ce9 0xa9229bc50b061a)) (q (w 0x4d43ac45eb9116 0x19360f485328bfb 0x1b2628086698a0e 0x1b662e585090a71) (w 0x14e221bc43706c5 0x2b042e548998a16 0x10fa4dfc58712b3 0x29661858a1581ee)))) (q (q (q (w 0x10e2536c59d0f69 0xc943644ac18616 0x3ec228842c8d93 0x4ac04d80bc958f) (w 0x1ba455f4acb825e 0x16042218aa90b9e 0x7452a4abf858a 0x10bc0e480950766)) (q (w 0x13ec1ae87ad0856 0x159c3df8499061a 0x233c2cc83b704ea 0x1a5449688fd12c2) (w 0xf3c2c08abf0912 0x1f143bb87b1058a 0x29563e083710f86 0x42445188ff0861))) (q (q (w 0x2b663d687af0eb2 0x19fc16882bb0765 0xe404a85e10cca 0x2204215842f003a) (w 0xe5450382a695b7 0x281e2a3854503f6 0x22c256ec3690a89 0xe5432886fb11de)) (q (w 0x15141b48545140e 0xa743d7888f09ba 0x2aa42e885830502 0x112c39c84430a4a) (w 0x281e0a989ea9163 0x152439c81fb0f5e 0x17341a4847b0502 0xeca56fc5250b96))))))) (q (q (q (q (q (q (w 0xc34215467b8cf6 0xb4600e82d095c3 0x23bc2444ae39102 0x2b9e15287ae95cb) (w 0x2ba600e85e10cc9 0x220457183b10072 0xb12575c42b085e 0x1744576c47908f6)) (q (w 0x2bc6535875895df 0xe94280830b0855 0x1d62579c275093e 0x2542f04af59482) (w 0x199601f801d0cca 0x2b8c440842b085e 0x1efc268830d09f2 0x1ec428486e914c2))) (q (q (w 0xfea57bc3710eee 0x220421582c7074a 0x2bdc57987bf061a 0x1ef4161842301aa) (w 0x165c467859914aa 0x1a544b088fd125a 0xdc424485950f86 0x1f1c3e287c10f72)) (q (w 0x2b8c0b8837c94ab 0xaf432e86610d4a 0x258456284f486fb 0x14e445f86c5058e) (w 0x165c3de837d09a2 0x142437487bf061a 0xdc43e287b10f76 0x13463e183eb0f82)))) (q (q (q (w 0x1efc163830d125d 0x1d6413a83fb1482 0x66413482550ac6 0xa74521888f01aa) (w 0x134455485d10b06 0x2afc1618423083a 0x112c39c82ed0f86 0x29542218447088a)) (q (w 0x1f143dc87c106e2 0x2792268c7c70f66 0x2a7424548bf87c2 0x13d435c88ef13cb) (w 0x159c44f84990e3a 0xc342c083d9119e 0x1ba429287bf058a 0xe945394a558a12))) (q (q (w 0xd7416383fa957f 0x2b162448695125a 0x844571c20f111d 0xda41b985490df6) (w 0x9d43df830d158a 0x2b7c06a8583157e 0x107452a88bf058a 0x1f0c52a88bf0846)) (q (w 0x1f1c3d987b905da 0x13d220ec7b709a2 0x12640ac82610d62 0x1ac644f85670e3a) (w 0x173c14087af119e 0xb14186858107b2 0x142437485250f7e 0x1f0c3db87b30f8a))))) (q (q (q (q (w 0x22c45214a558f8e 0x1f0c52a88bf058a 0x134420e844305da 0x1f1c3db87c50f72) (w 0x134628585ba883b 0x295616c84db0981 0x2a8a562c2d90981 0x127c52a4af9857e)) (q (w 0xbec17b854495f7 0x1524180854695fb 0x2c0657d86e895ff 0xc8c1e186e11291) (w 0x2bec2808aa304ea 0xaa43d746e1893e 0xb441ae4b0383f6 0x10bc440866505a3))) (q (q (w 0x1efc18684f90856 0xbac16c84cb113a 0x1ec42848af714c2 0x19963de83710eee) (w 0x109424f8af915e5 0x1efc1868ada95e7 0x23f44b0866515e6 0x166434a87bd125a)) (q (w 0xdc42448597119e 0x1f141ab87770f62 0x1f1a332c2ed0f86 0xf4c16285bb0a4a) (w 0x2a5256dc509079e 0x2c043704af3893e 0x7404a8acc8dc3 0x10bc21584f50072)))) (q (q (q (w 0x24b447e896106ba 0x2b3618684890d2a 0x258427a84991529 0x2b6c16286e70a4a) (w 0x2541d2867b079e 0x1ec43dd842f0856 0x16ea56dc5090f86 0x1a9420e865d0aea)) (q (w 0x264437384f502e2 0x1eec56d868d11fa 0x1efc24287c50f62 0x10943e187bd0dc2) (w 0x2bd424545758a12 0x13d435c88ef0d1b 0xdac2ba8a550932 0x1ec42848acd06da))) (q (q (w 0x1efc18685990eee 0x1f142cb87bd0dc2 0x1f0c33287c1119e 0x15d61ab842505da) (w 0x19841d982bb05a1 0x25400285d90cfa 0x10bc2158039003a 0x1a5449688fd06ba)) (q (w 0x12f45484adb8912 0x95c522822304aa 0x137410785ab111e 0x1f142a285490996) (w 0x1a3434c86df097b 0xe9433d83cf07a6 0x1eec217842b012a 0x1efc18684850f62)))))) (q (q (q (q (q (w 0xd5c21287c30dc2 0x122c34a88fd133a 0xdac1b986fb15ea 0x15d456d836906da) (w 0x1ef437087bf061a 0x1f042cb88cf0b32 0xd5c3bb87b10cca 0xbb43e184250f8a)) (q (w 0x15d624f850086d7 0xf8c2d5c3b70acd 0x13d424c8a55058a 0x142458087bf061a) (w 0x199622487c71162 0xb6433dc199098d 0x16ae2c085aa948b 0x98457bc40b0e39))) (q (q (w 0x7ec3d782a90f5e 0x1ac257cc4db0a96 0xedc2e787af0502 0x121c57c82c50b02) (w 0x1f1c458844306d2 0x1b843df830d0892 0x194c2848357084a 0x165c3de86650d76)) (q (w 0xbb43e1836b119e 0x2bdc20e44878f8a 0x23bc243848f153a 0x112424286650d72) (w 0x233c2cb87bd06d6 0x109417687c30f8a 0x1374522448786ae 0xa6c2c0888f058a)))) (q (q (q (w 0x121c2e88aa9053a 0x112c39c84431162 0x1f0c1b584490f8e 0x165c3de88cf05da) (w 0x1b1453f44878f8a 0xb443df892d113a 0xdc43de87c306fa 0x1ec43dd82bd0cc2)) (q (w 0x88c2c1856886fb 0x1484271888f0cc3 0xc343df849f113a 0x1f0c17582d906fa) (w 0xd5c20e85090f7a 0x111c1768425090a 0xdac22487c7088a 0x1f142cc88cf0b2e))) (q (q (w 0x131a1bec4870f82 0xa6c447819909c6 0x17443de82d9053a 0x1094242841c890f) (w 0x233c1be84870892 0x112c3e387390b2e 0xd5c1b584430892 0x54c3d7436b8f8a)) (q (w 0x444195843e86fb 0xb141dd8274883b 0xefc57d8274890f 0x146c18f850089c7) (w 0xf0408889488ccb 0x202358c439087e 0x36405546e1868e 0x3c407980808157))))) (q (q (q (q (w 0x28442118255068e 0xbe425f86fb1106 0xfec03183e3093e 0x35c3ac856b0ada) (w 0x12405589490146 0x1f0c1df8439087a 0xd5c2cb85950f7a 0x233c22184850f8a)) (q (w 0x1aba078c36b0f6e 0x170c2a240f38bc6 0x29fe475848a948b 0xa240a58af78b7e) (w 0x2be63d787ad0eb2 0x2bee15288f10915 0x1ebc3ac82890296 0x3c457c85a70f5a))) (q (q (w 0x149425e4b018f8a 0x131a25ec2bf0586 0xb6426d89f904a6 0x18742b784bc84a7) (w 0x284421c8adf0682 0x1a6436f82531232 0x1ebc3ac814b0916 0x12f61df848509c6)) (q (w 0x9d416c83051139 0xc2c0918a9089c7 0x284421c82bf0586 0x28743d6412386ae) (w 0x30438e8759028a 0xb6439c83fb113e 0x48c48c846908da 0x1a54304892d09c6)))) (q (q (q (w 0x1f041b884890d42 0xefc58087c7097a 0x165c2ca87bd0f86 0x12143e28357119e) (w 0x3c6078836b0f6e 0x26d2091c1e503a1 0xc40df436b8222 0x7a415f8532897b)) (q (w 0x127c2ba85070dd2 0x1b7e16d84c889c7 0x141a580c56f0ad1 0x2c16195843f008e) (w 0x1b7e4a4819d0dbd 0x130a583c49f044a 0x281a584c4c905f6 0x90c2c94a07850e))) (q (q (w 0x15d41a18aa29617 0x3041fd4b0d893e 0x23de47b8134961f 0x2c4617f830511c5) (w 0xf22589c0b30151 0x125a58ac43f014a 0x341e34b17872e 0xff458b4b19865a)) (q (w 0xd64201804e9637 0x3c607887b9119e 0xd6615f84db1571 0x1b52580c4991601) (w 0x1a44b74b1d8bc6 0x82c0618069818a 0xaa409a81db0522 0xa463298609054a))))))))) (q (q (q (q (q (q (q (q (w 0xb1258fc2570549 0x1932590c46b08ce 0x19362808507069e 0x16d2591c4090589) (w 0xa942df82570ade 0x1a8434b8653123a 0x2c962f68369091a 0x2c9e306861f0399)) (q (w 0x2c92594c59b0f79 0x23ac2e04b2589b2 0x116c147848d1657 0x2cbe29285ca965b) (w 0x1f02598c2110df5 0xda41b88b33823a 0x2cb45908738966b 0xc4426b81cb05d6))) (q (q (w 0x285c27b86af0c3e 0x15cc2a885e30c1a 0x16ec2e081ab03b6 0x1eec28585390a7a) (w 0x255c34a89610eee 0x123434b891d0d36 0x95c15445738886 0x25241e089e88d5f)) (q (w 0x2cb626084c3004a 0x2cb427e88e50a89 0x136421e843f0656 0x10e418f82c4965b) (w 0x27a417c83f307fe 0x2cde26084c3004a 0x15140da8ae3073d 0x95c2da4ae38a8e)))) (q (q (q (w 0x1ebc1f182a91673 0x151c2a281fb1106 0xe542a24b3b89fa 0x23c459d4b3d8a36) (w 0xf22520ca41091e 0x10e405283d91646 0x13f456e8a409647 0x18c37d8b3d1646)) (q (w 0xd5c26c8b2d166e 0x1402520c7b901e2 0x13941624add8a36 0x10241ff82c49647) (w 0x8ac0478068965b 0x4d413d820b0412 0x17a407b82a7054a 0x1a8421f86530c12))) (q (q (w 0x1034451831f0e3a 0xdc40a58289165a 0x29043e087af0f5a 0x16742cd87b50f7a) (w 0x3c43bb87b10f76 0x1edc3ac87b90f86 0x137c26040698f8e 0x2b1626f8ac49483)) (q (w 0x2cde26082f914f9 0xb12357c6530d5d 0x28c259dc41b0826 0x146c2a24b3f818e) (w 0x136459689c91683 0x16742cd87b50f7a 0x9f25a1c7c301e2 0x1eb44a38b4581f2))))) (q (q (q (q (w 0x14140e087390f5e 0x2cb418f834f08d6 0x167435087b50bd2 0x110c3e180f10912) (w 0x1ee45a187c106e2 0x1a63db875900d2 0x174258acb150871 0xb125a1c52112ba)) (q (w 0x129c0e84b478a3e 0x147c5a185050a02 0x1ed4596831f13e2 0x1edc07887c30b3a) (w 0x2c0c57f49f180d2 0x10245364b0384ae 0x1a44f8891901e2 0xa92034c7b70f86))) (q (q (w 0x43c21e49f18512 0xc844a483c11693 0x116c2f64b4b8d62 0x1ebc39c89471106) (w 0x2cb43e38b4b0872 0xa2415345ed87fe 0x1c740a285ec928f 0x130420683f305c6)) (q (w 0x3c41ab84d9166e 0x2b0449745ed894a 0x1304560c2c707e6 0x255c3da85390996) (w 0xdc4247869b0b3a 0x1c742068a6c969b 0x2d345a7c0f1028a 0x1f0c2f687c10a16)))) (q (q (q (w 0x2ca43e387bf094a 0x1d643dc87b70f86 0x8744b745ed80d2 0xa9413d822b00de) (w 0x1512037c6530bd2 0xffc21c85251106 0x130459b83f3165a 0x2d3c2474b4d89b2)) (q (w 0x16b436c4b4f86e2 0x99c2da46d98996 0x7240374b518b12 0x3e413e82a70416) (w 0x174414087af0f5a 0x2d4444781d50a56 0x6740cc8b4b0e72 0x51456086d9098a))) (q (q (w 0x1ed4596840d0e3a 0x194c2f489570b3a 0xdc45a786a10d36 0x1ec43dd8b4d0f82) (w 0x1be07883570eee 0x2ca20e4c5df0c35 0x1edc3e185ed00de 0x1efc25287590f72)) (q (w 0x15cc599406f80d2 0x1ed4206871d028a 0x168c2578b350b3a 0x27243e387bf01e2) (w 0x1ed2262c7c31652 0x1314234859d165a 0x1f0c078806900de 0x1a63ac87b90f6e)))))) (q (q (q (q (q (w 0x29b2037c31f1455 0x3c403484c5880a 0x90c2c840698f86 0x164614e85d08ae7) (w 0x9ac44745ed8a42 0x11ec14887389457 0x1ec43dd82c514d6 0xa9414085d10eee)) (q (w 0xb0c55b42918ca6 0x2a5c29f4ab78582 0x2cce25c8500952f 0x154459ac961142d) (w 0x142c29c86c70d8a 0x1ef426c87c106e2 0x1f0c07884cb0b36 0x1a422487bf061a))) (q (q (w 0xa6c14e888e8aa3 0x1d6408481ca8d8f 0x38411780b09697 0x1d6407d813101ca) (w 0x17cc1fd80b18182 0xb1c17885bf000a 0xe942a983ab0762 0xd74575801d0072)) (q (w 0x1ddc3d88a230856 0x1a842fc859d0f6a 0x247434a88fd125a 0x11241b884890d2e) (w 0x4c606085fc81c3 0x4c22fecb3307f5 0xe9421485fd153a 0x2bc421645fd8616)))) (q (q (q (w 0x182447e80e10bfa 0x298435086950a12 0x13643e083710912 0x112425784cb0aa2) (w 0x1ed4206871d00d2 0x38607887c30b3a 0x17cc49082f10161 0x142ea83fb0b7e)) (q (w 0xe942a983ab0762 0x10ac163801d0072 0x23f448e835d1446 0x1a5434b85f9125a) (w 0x1ec43dd84890d42 0x16743da84490eee 0x7ec52689ea8163 0x1c743d781590a96))) (q (q (w 0xda41b887c1081a 0x2c605887c285e3 0xa416684d50c21 0x187c2ed865b0c1a) (w 0x9fc289828b039a 0x157421485bb0b7e 0x1eec2a983ab0762 0xc3c18687770f62)) (q (w 0x73614489ea8053 0xcd40148a470859 0x1ed4206871d165a 0x1a6407887c30b3a) (w 0x1a5447e86a10bd2 0x11242448697123a 0x251c3d7402980d2 0x7ec1ca86fb02ae))))) (q (q (q (q (w 0x1f0428d85470a8a 0x1a8432987ad0052 0x2c418687bf0912 0x1c74070844905e2) (w 0x1ed45968335081a 0x1a407887c30b3a 0x27ac042887e8053 0x25740b387af042a)) (q (w 0x11ec1a88a9d0502 0x172c2e689c90686 0x1c743dc851f1552 0x18845a540b18f82) (w 0xec42ac85df09f6 0x10bc215801d0072 0x24b447e896106ba 0x2984244850f0d2a))) (q (q (w 0x761b887770f62 0x112c39c86c70b9d 0x1efc00e80e18886 0x136427087c10162) (w 0x1f1c03484cb0b5a 0x103459687b90052 0x3c43e1859d0f6a 0xfec1d28430803b)) (q (w 0x1a5416380c111fa 0xdc4247892f1462 0x18c37d8b3d0f82 0x1a454e875914d6) (w 0x1ed4206871d165a 0x55e07887c30b3a 0x13041638a9d125d 0x16743da840d0e3a)))) (q (q (q (w 0xdc430a87c0859b 0x55c25282cd06d2 0x1ee401487c7003a 0x1f0c2ce87b5165a) (w 0x17b439c401d81e2 0x2c20abc4430896 0x2c62d684d909c2 0x97412c82850bb9)) (q (w 0x17a414885d504fa 0x28c435080c3018a 0x2cf43e08371091e 0x29ac03186fb0162) (w 0x1eb454e87af0eb2 0x10243bb87b10f76 0xc3c206871d07fe 0x2cb428f85050382))) (q (q (w 0x3c43e1859d0f6a 0x7418687bf0616 0x1ee401487c700d2 0x2d0200ec7c31652) (w 0x131400e4029872e 0x9d200ec0f10f86 0x1ef2034c30514ea 0xc7c3da859f0aea)) (q (w 0xb1403487b7077e 0xc1413a86e907b2 0x2cdc1f9827480d3 0x2c644e849f05f2) (w 0x1ed42048abf04e9 0x1a405887bd0b3e 0x11241ab801d01e2 0x1ed42048275145e))))))) (q (q (q (q (q (q (w 0x1a405887bd0b3e 0x1a6078801d06ae 0x15b2148c88d0b7d 0x1a43e342cd878a) (w 0x2aa455f40698f72 0xbc618282750dd2 0x11ec3d6879b144d 0x1a2455483a502b2)) (q (w 0x147c13a871d0f5e 0x1ed45968409081a 0xbc405887bd0b3e 0x2c63dc857b06ae) (w 0xbc637489190d11 0xc14204889d14bd 0x2c43db82f105f2 0x1a6078801d00d2))) (q (q (w 0x1ef456d84d91471 0x2982058c7770f62 0xec61b8830f8a16 0x12bc2508abf0acd) (w 0x742a783eb0162 0x1efc22485ad061a 0x136452f442981e2 0x132c1d887c10852)) (q (w 0x10a622487bf01e2 0x15fc35086af0b69 0x8440ac888f0916 0x152c3d781fb041e) (w 0xdc41b987c10df6 0x1ddc3d88adb06d2 0x1546078801d0a9e 0x12242588b350d29)))) (q (q (q (w 0x732258c3710762 0x1b2c0fd87af02b2 0x12d413b84fa8aa7 0x24741ae842f0b7e) (w 0x1a5c49688fd12c2 0x112418684890d2a 0xdcc598854a896b 0x154c44784b506d2)) (q (w 0x2a0c2b387ad0ade 0x1f041ff801d157e 0x103438e85510962 0xc3422483eb01e2) (w 0x14a4107854c8963 0x12bc25084b0896b 0xfac206871d0aa2 0x11243df830d01e2))) (q (q (w 0x142c56644b18852 0x2c922a9c44906e2 0x293459245f38512 0x9b43d7871d02b2) (w 0x112407885b50bfb 0x185617f83588c23 0x184430fc56f15f1 0x1efc2a987c10892)) (q (w 0x10a43d887770a9e 0x1ed42cf87bd003a 0x1ee403487c70962 0x2c427080e08853) (w 0xdc456c40b18f7a 0x2afc55485250f82 0x12bc2508567074a 0x123a258c7bf061a))))) (q (q (q (q (w 0x1846152855391e2 0xa041b887af02b2 0x110c45885cf0f82 0x2c42da855104ae) (w 0x103438e84b10f7a 0xc342a783eb165a 0x74078857b0f7e 0x22041f6842a8163)) (q (w 0x122434a892d11fa 0x1f0407083ed86e2 0x167c3de84d909c2 0x194c5818ae28963) (w 0x1f043508adf0a4e 0x223c1ab83ed0916 0x1ebc0ac826b16a2 0x12c42da826d0e3a))) (q (q (w 0x742bd87bf061a 0x10a405887b501e2 0x173a1f6c7b900d2 0x110c554855183e2) (w 0x2d44135888f07da 0x2c43da84b10b6a 0x3c400e84290af6 0x1a43df830d0f72)) (q (w 0x1f0426c84a08163 0x132c2d683b10ace 0xaec26b43ed8f7e 0x1b4435584af0af2) (w 0x159c307860b0942 0x6ac2b7823503b6 0x247429e85bb0b82 0x122434d869712ae)))) (q (q (q (w 0x153c1b8850b0762 0x16d4124856a8577 0xd3c1a284388853 0x84425a888e8963) (w 0xdcc2a684b58df6 0x187c214454d86d2 0x741df80f107da 0x1886234868887db)) (q (w 0x2cb425883ed0f8e 0xfb600e80f1077e 0x132c26c83b10f81 0x107c17584d68d33) (w 0x16d4305826d0d56 0x6ac0ed856f046a 0x247429e85bb0b82 0xf6434d869712ae))) (q (q (w 0x142c1d882bb0912 0x3c20d5c5a306e2 0x16d211ac7c70bfa 0x6ac3e082350c3e) (w 0x1a6400e87770f76 0x1ed42cf87bd0f8e 0x1efc05887b707da 0x6ae07887b900d2)) (q (w 0x1a241b8850914c1 0xc1426c89190f82 0x20c4d442358996 0x272429381f3060e) (w 0xa042e785cd1232 0x194c15482a503f6 0x223c0ac848b0d42 0x9b4135871d0f5e)))))) (q (q (q (q (q (w 0x8d45a885b504ae 0x167c3de81ab0af6 0x1ee407883ed0f6a 0x7405887b700d2) (w 0x3041b88a308357 0x12e426c83fb0f82 0x5142d685670942 0x28c211ac40d0e3a)) (q (w 0x10f407b8ac1161e 0x10a42bf854c8577 0x8d415d83710f82 0x1c7407b8759028a) (w 0x2cb4206843d0962 0x228c3d74235877e 0x14e436688ef0eb2 0x142c3dc83710996))) (q (q (w 0x184215dc0690f7e 0x1ebc3d681590512 0x16d412b826d0e3a 0x158459b430781e2) (w 0x2524068819d04aa 0xafc088810f083e 0x16c42be8a11087a 0x1ef41ab8307860e)) (q (w 0x1ce411a87b50b3e 0x1edc0d5844308b6 0x3c400e80690162 0xec615d87b906e2) (w 0x13dc14483110395 0x194c4b082a5142e 0x1a94350869502e2 0x197c32e848f0c46)))) (q (q (q (w 0x223c175815903aa 0x9ac38e841f0f5e 0x1eec12b826704da 0x115c229854f0f62) (w 0x110c11a87b50b3e 0x7405887b70356 0x142c3dc837101e2 0x2cda0e5c0690f7e)) (q (w 0xf640e585b50abe 0x167c3de83570762 0x6ac22182350f6a 0x3c400e80b10f6e) (w 0x72e15d80690f72 0xc1a15dc8ef0d71 0x1ef40e587c109b2 0x1ce411a87b50b3e))) (q (q (w 0x1edc0d5844308b6 0x743dc80690162 0x152a183c35701e2 0xda41b98ab9096a) (w 0x1f0426c8a83060e 0x1ed42cf87bd0396 0x6ac22187c7046a 0x1ee403480b10f6e)) (q (w 0x2a32183c0f1003a 0x185418383d90abe 0x72c3e084d9166e 0x8d43da859f0f7a) (w 0x3c400e83570f8e 0x2c43db80690f72 0x2cb2034c1ab0886 0x123a0e5c3bf0962))))) (q (q (q (q (w 0x1ce4366837d11de 0x1f0436383710db2 0x16d211ac4d909c2 0x1ef411a8b511456) (w 0x7c40e587b50b3e 0x1a42bd86890b9e 0x1ee407881ab0886 0x1a600e80b10f6e)) (q (w 0x2262058c3490589 0x72c31041ab86e2 0xda44cf41cb965a 0xc1e02c807e846b) (w 0x1a22188c5270b99 0x24641b9c2c50a4a 0x1e7c2b3437d8776 0xfb624f8ac48763))) (q (q (w 0x740348415009d 0x21f429f401d81e2 0x122437d869b12ae 0xd7c3e083690706) (w 0x2cb416e84d90636 0x16742cd87b50f7a 0x743d984cb0f86 0x3c63398b2c80d3)) (q (w 0x10a620986730589 0x285a25ac32506c5 0x1bac3e0842b0ab2 0x1ef447e896109b2) (w 0x2a74245859b0d2a 0x1edc3df87c70f86 0xe0418787c08a9b 0x103438e854d06d2)))) (q (q (q (w 0x1f1c00e87b3165a 0x29b403487bf0996 0xda4187454d8f86 0x1ef426c89090f82) (w 0x1ecc59683190b36 0x153453684cb003a 0x1f1c3dc80690f7e 0x26e43de40698f86)) (q (w 0x1ecc596831b0b36 0xb12187ca6d003a 0x106c214454d8a36 0xc3e18787c28853) (w 0x2ca42acc2dd0981 0x129400e87b314da 0x1a603487c3061e 0x172a187c3d91169))) (q (q (w 0x1ef44848343068a 0x272448b45fd8b36 0x1a400e87b30bfa 0x18462d68b2d0f86) (w 0x242444789c91685 0x1294263831b0332 0x1ef42ac82dd16a2 0x187e59687c30b36)) (q (w 0x1a400e87b30c22 0x1846185835e80d3 0x1a63e1806914d9 0x2c52310c3f31175) (w 0x7a40e846238632 0x1b6618583668d33 0xc5a375c3a50856 0x1eca335c9210cd6)))))))) (q (q (q (q (q (q (q (w 0x22d23bbc01d130e 0xb123cdc3e707ba 0xb0c311479f937e 0x2de05b82468c47) (w 0x24f2123cb21087d 0xb743bb487d803a 0xc3a3bbc01d0f66 0xb541af430f87c2)) (q (w 0x1f0c03482ec911b 0xbb618d8adc80d3 0xc9445a8437087d 0x245e18088b69163) (w 0x178a49ec2c108fd 0x5ba4cfc2090416 0x82c04889bf8456 0x8244488aa1054a))) (q (q (w 0x1ebc3ac828913d6 0x153c3dd8a730f5a 0x1eee35086090ca6 0x28ae1df840904e9) (w 0x1ee451587bb0f6d 0x1c723ddc0690f8e 0x1ee43dd8a9d081a 0x2c1c2b647bb8f82)) (q (w 0x1edc21583a504ea 0x138c18583250652 0x1ed42cf87bd093e 0x1a400e87b30f76) (w 0x1eca3ddc69511fa 0x12241b4801d01e2 0x9d2078c7b90f76 0x29cc1b283a505aa)))) (q (q (q (w 0x1ef427183250f6e 0xef41624a2b8b3e 0x3c451587b4945f 0x1ee43dd848906d2) (w 0x3c600e87b300d2 0x1a5c48e8a4f0b81 0x1eee3df87c70a16 0x1b4e32e86d30af1)) (q (w 0x1ee407887bb0d19 0x15d2078c7c50f82 0x16ac37482c50636 0x1eda1f6c49f07da) (w 0x9345398b0905e2 0x28341d2849f0ad2 0x27e413a42f18af6 0x29cc08483a50262))) (q (q (w 0x1edc3ac87ad15ea 0xbc43de8a530396 0x1c72178c6a10c12 0x122454e83690852) (w 0x743d982f10916 0xb741ff88ba85e3 0xefc53987b68853 0x10a42508567074a)) (q (w 0xbc42bd801d0f66 0x1ee403487c501e2 0x29cc1f7889085e3 0x10e23ddc7590f5a) (w 0x16d426f891913f6 0x27ee2bd856b0492 0xb54263824b0b69 0xd2c21b4a2b89be))))) (q (q (q (q (w 0xb14344890f1473 0x27ec1dd8a2b1232 0x18242bd87bb0f6e 0x2bd400e87b30d42) (w 0xd0c4e347bb94a2 0x1ed43dd868c948f 0x1ee43e280f105e2 0x245c43e40f180d2)) (q (w 0xbc616e849f113a 0xc9c3ac8a9d13fd 0x1ecc06a87a70e3a 0x28843d3c0c1003a) (w 0x138a3ddc7b7077e 0x22443d644e3864a 0x35438e8759153a 0x1bac3dc8a210182))) (q (q (w 0x1a8434a860911fa 0x1a3400e87b305ba 0x1a43dc87bb0f72 0xd7a346c01d0f66) (w 0x121c16a889d0602 0x1be24f832500de 0x233a243c0a30879 0x1a3607885a30d1a)) (q (w 0x290a375c319113d 0x15e2078c0f10d1a 0xbec1af468d963a 0x21f62be85668f77) (w 0x151244ac31b1129 0x13644848917868a 0x25c44f549ff8702 0x293c2e087af0a12)))) (q (q (q (w 0x2a742458697123a 0x1034596871d0702 0x1eba526c01d0f66 0x1ef45278af5164a) (w 0x1ee452687b50b3e 0xd8a526c7c701e2 0xc6c1af4a4f868a 0x25fe1c0897e94bf)) (q (w 0x139455c4a6186c6 0x159a535c2c5070e 0x29343e24a738776 0x2c4445f82c4949b) (w 0x225c3504a758a32 0x2a744f287af112f 0x16d40fd871d04ae 0x279627289530836))) (q (q (w 0x16d4546c1b50a95 0x128444784d91543 0x15ac2b385270472 0xf841ec88bf0b9e) (w 0x15ec56f8a75058a 0x16d412b8ae69553 0x2a1c2a082810ca6 0x1bec34485cf0d42)) (q (w 0xda41c789c90912 0x1ecc2bd89e51552 0x1ee43e28a4d003a 0x9d237dc0f100d2) (w 0x290a13ac2c5076e 0x1bec00e87b31266 0x28840608aba93cb 0x290c3d387b69487)))))) (q (q (q (q (q (w 0x159c2508a210f5a 0xedc1f18609153a 0xb1413a86a10e3a 0xe041c38489113e) (w 0x1a43dc89e506d2 0x233c00e87b301e2 0x13b2034c6fb0b46 0x245c55c40f1868a)) (q (w 0x3c607889ca84eb 0x2772276c38f06c9 0xe0455946fb8686 0x159c1ec83b08f5b) (w 0x167c2bd87bd093e 0x123a48bc7b5119e 0xda429c89e593de 0x14e62ac84cb1266))) (q (q (w 0x1f143de84d90ab1 0x13d2521c5950b36 0x22e43584a4d862a 0x116c39c8443064a) (w 0x1ee403484490f6e 0x1ef2358c01d0f66 0x12942cd850b0a72 0x743d986b10f7e)) (q (w 0x1f1c3e087c30f72 0x29b229cc7c314da 0xe041c382c5076a 0x1edc22188b1116a) (w 0x1f0c3dc80690892 0x1ed2358c01d0f66 0x167400e87b31486 0x1f0c29c86b1094a)))) (q (q (q (w 0x230c51845398f8e 0x252416f89d30182 0x10f407b810f0eb2 0x1ce422183bf127e) (w 0x14e400e87b308b6 0x1a43e384490f6e 0x138c52846b18f72 0x1edc29c801d0f66)) (q (w 0x1ee403487c70892 0xb12271c6b10f6a 0xc9c18c83c50dbe 0x1b7e21f843d13ea) (w 0x44408786db1291 0x67426346df8dbe 0xb144a484df05ae 0xc9c18c83bb078a))) (q (q (w 0x123a458c43f087a 0x1ae447788b99186 0x285a521c01d0f66 0xb8452186d98db2) (w 0x22c4088810f1292 0x167c3de86df0932 0x116c39c8443119e 0x1a43e384490f6e)) (q (w 0x14e400e87b30f72 0x1efc3e086b10f6a 0xf145a444e389c6 0x67417084c68dbf) (w 0x22c408889490f7f 0x1ac446784e309b2 0x1edc22d87390dbe 0x110c3dc87c70892))))) (q (q (q (q (w 0x14e400e87b300d2 0xb14170899889c7 0xc9c18c83bb1292 0x294229cc43f087a) (w 0x138e35887b509c6 0x1b1c2e9834b0bf9 0x187c59685ad09c2 0x16542cd87c50f7a)) (q (w 0x1a5445c45fd8f86 0x1ac616e89828c3f 0x2882363c1af098d 0x7423e0c0a5013a) (w 0x140428187c78652 0x1ed20abc51902ae 0x110c00e87b30bfa 0x1edc225873909c6))) (q (q (w 0x22da2fec7b900d2 0x17f239cc4c1060a 0x4c22fec7c30b3a 0x22e621e8a2101ee) (w 0x22e41da897d0589 0xda41808a1b05ba 0x1ddc25285591266 0x17f403484430f72)) (q (w 0x1f0c536801d0f66 0x17f616a8a408ab3 0x2ca23bbc34b0589 0xbc22acc7c30ab2) (w 0x127c0ab891707da 0x1edc034801d0f66 0x55e27185590f72 0x1f1434484090dd1)))) (q (q (q (w 0x1ef422189170b2e 0x1a4271855902ae 0x4c60988a2082af 0x4c609885ff0c3d) (w 0x1ee403483a5084e 0xbc600e87b305ba 0xda43db830b15b1 0xbc416e893306ce)) (q (w 0x1edc3dc801d0f66 0x138413585b485e3 0x233c2bd80e107db 0x156403487b905e2) (w 0xd7a070c7b709c6 0xb141f9834b068a 0x15ec34485670812 0x165c3da87c50b56))) (q (q (w 0x1ef425084430b3e 0x156400e87b301c2 0x3860ab806909c6 0x4c607b82dd0261) (w 0x108c16987a707f5 0x227c09884a10b56 0x10e421e88b50632 0x110c3dc83bf0396)) (q (w 0x384271855900d2 0x1e7a098c01d0f66 0x22c451589fb1472 0x1bc467857b0d12) (w 0x243c21b843880df 0x26bc16241578632 0x110c037415782ae 0x1564271813100d2))))))) (q (q (w 0x1be00e87b301c2 0xbc6170819d1275 0x28c11c8949111e 0x109e49f843d0ad6) (w 0xb1429c8387086d 0x149421383bb078a 0x109e2e585cf0a4e 0x16044bf858102ad)) (q (w 0x1a4221806f084e 0x743d980e109c6 0xb5c1b240698ab2 0x1ef40988a5280df) (w 0x1a63dc8af500d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(14,647214),(20,8892389116998885998797),(39,133605763907630),(52,1835054),(55,114363102470279),(85,127008023134343),(88,121510263660744),(91,73751411801025943633633427),(120,623996742093032377856596467912),(121,13318999609771288756258),(138,14631010459),(139,123709286916303),(142,76171514199766513923891408),(145,12684976266),(183,34458075442046894512341010),(184,194621209362531),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(192,14905419600110310195234),(193,92918531571846),(194,95117554827398),(195,99515601338502),(199,1013430327111753930),(203,1324114368224616454),(207,126455112851590),(213,111225787599529900205940815),(228,10883876259756947619846),(229,1139547611231641815),(230,37782510945674365168386080),(232,11544125578),(233,15704875146),(267,16107577488),(268,986402681496641734),(271,1378164161628233746),(275,133052988022930),(282,132506721296465),(288,1135043461982617785),(291,986399382491603098),(297,1085494518219423945),(313,1116994424494465176),(314,9298244509318241714379),(328,37783211921949166198521888),(349,2974049),(350,14499591248083033849922),(358,1094498968963268755),(359,12027736546106405347334),(360,827042477460455760500823244872),(374,1085496717980852429),(376,1085494517682217095),(378,15200585535083281694728),(387,6494033124652764766344),(391,129207314849999),(392,1139544862318100653),(393,133597307232307),(394,12175256455500821782538),(395,12175328513094859710474),(428,9298244509318174605513),(437,8966104026352293486731),(441,76473745663681218024734920),(442,136354542977070),(446,76473745663681217957617864),(459,132506252378321),(467,2028466291749516060052333485178886),(472,9003105606939157643476),(473,12470512451469814947858),(502,136905574113449),(526,1058466873409249419),(532,136904701567183),(579,990912328639078547),(590,74957828291418468139728920),(592,15705358563),(593,16242229475),(594,16242262243),(595,1090000867430719627),(600,130306826453197),(602,129207314809039),(606,70124486732194071539032209),(610,136904298094638),(616,14020088509751939129436),(617,13577348635934796931113),(619,13282196222757367775272),(630,132505044304017),(650,2515288693821595292415957181939756),(651,13429788193594314162220),(667,309519165923766794971811274812),(678,1085497818096500936),(680,1139544862049927341),(681,176478126473248),(697,1135041812513849533),(698,1094504467595583690),(700,13724918087124272185396),(712,1139540462862180509),(720,1751966233396035670),(725,1139544311555875029),(727,1121531012893655225),(746,14351864145614343323654),(747,1035945575932575878),(748,14499438098204019736582),(749,14647012050793696149510),(750,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3023169),(755,3514655),(756,3547451),(757,1292568831210225696),(758,1139539913106366621),(761,5050916748228279694518374927654944),(764,3547417),(766,1121523315976560841),(767,3383583),(771,262466865186225991416331452422),(772,3547423),(773,14499591230488700059682),(774,14647165183078376472610),(775,14794739135668052885538),(776,114363102445643),(777,1819520227806593110),(778,1135039612953878729),(779,3186983),(782,76473450461721297466007696),(784,118211728793807),(785,8929215044004330725581),(786,2629935),(788,3481903),(790,3547439),(791,26296350451642499535708185),(792,3219763),(794,3350835),(796,3383611),(797,3416379),(800,1711498158918041660),(803,80273610948675),(806,9298240006267967611082),(809,3547457),(810,3187043),(811,2028448957264014187361744988487686),(812,1837534626316075094),(813,14647165200672710262850),(814,14942313105852063088706),(815,15052993570294320398402),(816,139104530219189),(817,3318087),(818,1085496717980950733),(819,3219787),(820,76171182140359338062610634),(821,2150183031385254387290908018622474),(822,80273610948709),(825,129206576603341),(828,80273610948638),(829,127558852591785),(832,3383639),(833,3449175),(836,1139547611231781084),(837,2842911),(838,2434178864865468816020628893401122),(839,1121528814205984976),(841,1035908187906162790),(844,15906201738),(846,1058469621718966472),(847,103915862712458),(849,1089951383434608754),(855,1950160347839463456),(856,1058472920455176331),(857,3416427),(859,2974043),(865,1080944184179867760),(867,1044962120431968425),(868,76171182131347190535807180),(869,1085495067773632685),(873,2434178864865468816033824912195636),(875,1116972981198831736),(876,109415424518951909345550434),(877,127008761307271),(878,69823509818040105039192202),(879,1094495670428213395),(880,7674768884197953249416),(881,1099011915446534354),(882,810746350761476242),(885,986406529787322521),(889,11584965138294637936671),(893,121510196502728),(924,1117024664487215302),(939,114363102503051),(955,130306356682952),(956,623993417178057513059625566343),(958,80273610948666),(960,80273610948672),(961,121509995208909),(963,927821796849270862),(965,963869287847886934),(966,981864992377716826),(968,1008886590141939808),(969,11806208973589243494429),(971,96718529974002585207808025),(973,1103511116020621519),(975,76473745650166570851860680),(977,9335151512112363839688),(981,1134987379708313724),(982,132505849684173),(989,1049453076279804105),(991,127558852665479),(992,1040449725315375251),(995,1058459725510049963),(1085,13429788191944845393964),(1086,1121529913046376658),(1087,9664602161),(1088,12322934001327489499206),(1089,14228791499),(1090,13893189833),(1091,16644882646),(1092,1035907085977903135),(1093,2629919),(1094,1040445877025063113),(1096,10551947470165694996502),(1097,86447346669357241903620118),(1098,129206509478033),(1099,1589806406348177440),(1100,13577366650333239771216),(1101,1008859099196284955),(1102,1094503917638443206),(1103,14430077081),(1104,3383599),(1105,1585320400517603359),(1106,1035947767907999771),(1107,1589788262728417302),(1108,29319845596812736635076634),(1109,8855473062466563088465),(1110,1080943081916342302),(1111,2028448957264014187371642338213922),(1113,126453501706287),(1114,1058466873409683663),(1115,9150666051479267770566),(1117,14228775110),(1118,113813212455110),(1119,16980476117),(1120,116562259992721),(1121,13893156945),(1122,11806425149669892284448),(1123,8855139778499468304443),(1124,13960339527),(1125,954876934013632657),(1126,15436791929),(1128,120410416398475),(1129,1008885485730537503),(1130,123708951281809),(1131,1058470721632542810),(1132,11806479192865622130736),(1133,8892366588004559020166),(1134,139104596893867),(1135,1445688469694529562),(1136,309514328670813196232205615135),(1137,1139543212648366288),(1138,14161682635),(1139,1013430877135569050),(1140,1139547611231568050),(1141,3121505),(1142,963850593868234838),(1143,3514721),(1144,2892097),(1145,1445708812874547232),(1146,29319845686888028388589600),(1147,29319845686869884500394006),(1148,3121473),(1149,707150362641645626),(1150,3383643),(1151,2892123),(1152,2842939),(1153,1292566082363932698),(1154,3121499),(1155,1013431426891784399),(1156,1040449725382910154),(1157,1139534414675706009),(1158,139103322218696),(1160,1589806406616612896),(1161,1414228693312036890),(1162,138555109851260),(1164,139103053766856),(1165,2892119),(1166,3416445),(1167,136354475982944),(1168,14315123807345938333762),(1169,16644751418),(1170,16644751390),(1171,16242098240),(1172,1139547611231699122),(1173,1094504467595583658),(1174,3383631),(1175,3579028681705518579744),(1176,3416411),(1177,127008023118031),(1178,118211460325577),(1179,9187528005075795230806),(1180,1139543210836205744),(1182,8265136760399987286172),(1183,990912328639307915),(1184,1134992872366907451),(1185,1035913683047817277),(1186,1089956879381569597),(1187,11806479192865622065184),(1189,132505111175335),(1190,9150670557827942449320),(1191,16242098279),(1192,126454307012635),(1193,16174882992),(1194,1080987069764386960),(1195,3481969),(1196,9335151511563212128460),(1197,9298167939323382202461),(1198,129206173802669),(1199,1135039063399211180),(1200,3383659),(1201,127007553347719),(1202,94905289007684416478355482),(1203,34156139382775536758947882),(1204,118211460325511),(1205,3121515),(1206,136905573728361),(1207,2028404384168011861222355525255174),(1208,132506990542897),(1209,1855518784631472160),(1210,114363102060679),(1211,1418669620776534048),(1212,1418669620776599584),(1213,136347495784491),(1215,132505379938511),(1216,3121467),(1218,129207784136843),(1219,129207314800838),(1220,1139543212648317098),(1221,1139544862318485724),(1222,1139531116342493384),(1223,123154966773807),(1224,3481963),(1225,32644945066126123295129626),(1226,139104060407989),(1227,13355929156954310008879),(1228,132505044328646),(1229,139102986403949),(1230,1085497268072218825),(1231,123616834470152191827386402),(1232,2028463814962558657141726528421898),(1233,1058466323049865370),(1234,1139547609688088764),(1235,7416487435123968778406),(1236,131951059542065),(1237,1080943079768596527),(1238,14020088508102268911676),(1239,127007553347785),(1240,127008694198473),(1241,8302003222551797006486),(1242,1094495120404332698),(1243,13577366650333239574576),(1244,127008023109834),(1245,968390482010407111),(1246,123709890977992),(1247,34458075464564892649193490),(1248,1058469622188753101),(1249,702630265642000443),(1250,118211594215559),(1251,14832730312),(1252,1810641),(1253,9150670557827942711496),(1254,16443343048),(1255,15101255884),(1256,103915929870492),(1257,968389382498336903),(1258,986403780806901914),(1259,16711950540),(1260,14228750535),(1261,58828167438379),(1262,121510196510920),(1263,114363102093451),(1264,13960339657),(1265,123709823721632),(1266,202866405539872),(1267,8043744272225300602907),(1268,117661570228358),(1269,3579082717203525926944),(1270,1585329197751205905),(1271,3023201),(1272,11806479192865622130720),(1273,133605831188693),(1274,1094498968963555482),(1275,1139544861244612796),(1276,118211594494102),(1278,3579082699059637731350),(1279,9187564043225576104141),(1280,120410617782426),(1281,98416760938634),(1282,10551929440923711389721),(1283,3579082717203458818077),(1284,15101165721),(1285,127007620407462),(1286,1099011915513651410),(1287,76473708761179823231574216),(1288,8634067138824709456076),(1289,11806479192865420607517),(1290,120960977551387),(1291,13356005721448725102666),(1292,1121528813870252208),(1294,10551803340134145040406),(1295,64987548258139110620332170),(1296,1040449725517127830),(1297,12765709902292852490266),(1298,190771777732640),(1299,3579082731498653351962),(1300,109411771653769707727052827),(1302,1139539913509298381),(1303,1094490721619607699),(1304,3579028655864109285398),(1305,34156139261156903793066016),(1306,132506655146153),(1307,1585320400450560032),(1309,126455716831366),(1310,228704928890912),(1311,1139544861982810325),(1314,9335156015712461103312),(1315,14832722120),(1316,1445724207111176252),(1317,132506252337354),(1318,7343049349592778218679346689310730),(1319,130306088231117),(1322,1085494518957662409),(1323,282270278151781429998077952006),(1324,120960976511003),(1325,37782510945674364966928413),(1326,113813011087441),(1327,1058460275534569670),(1328,132505379922122),(1329,11585118263981107462170),(1330,1418702609883824188),(1331,13577312604388260962352),(1332,1080992019110232231),(1333,76171514199766512648708300),(1335,136904701657257),(1336,14161641672),(1337,1099011914909573333),(1338,139104396075212),(1339,129206576603275),(1340,136905506963637),(1341,70126220951341723301773511),(1342,8560329705974331457736),(1343,209463475404832),(1344,11584825526706189361181),(1345,136905506832565),(1346,1855536378965262368),(1348,9187487472685860585657),(1349,129758143275051),(1350,1085495067505270953),(1351,12765561280205473407007),(1352,74961665925842512922607814),(1353,1058466873409683661),(1354,9298276039463033012434),(1355,309519165813032273038830600224),(1356,132506923425997),(1357,1085496717041328328),(1359,3514715),(1360,9187577559523157213353),(1361,8707921672962785788108),(1362,626471413208890032881827225804),(1363,1139544312227045589),(1365,1414228693312036906),(1366,123709354016928),(1367,1139544861982859464),(1368,11584848044704326213661),(1369,120410483581133),(1370,133605831123122),(1371,15101239342),(1372,9298244509318241714380),(1374,1292583126337929242),(1377,4612172457219889520669),(1378,1121523315976626377),(1379,12765709898993713274909),(1380,981902380739747991),(1381,544757697290793403921059741836),(1383,1013430876397346961),(1384,123708816728209),(1385,2312407645893552182416986062536710),(1386,134156727500883),(1387,134156726722611),(1392,12765628834750780817487),(1394,235851754471504),(1396,12064490416065755627530),(1398,139103053611165),(1399,1139540461520126109),(1401,76171477315286115515269330),(1403,4612208489316651335712),(1405,3579082717203525992480),(1406,132506990485703),(1407,132506990485680),(1408,133602609111139),(1410,1058470172011749515),(1412,127008761258150),(1413,1135043461982617789),(1414,73450951463264434129682638),(1416,139104396075209),(1417,63475173277808086433841299),(1418,8929215044004330766538),(1419,1085491220020101280),(1420,65894353330339971014951115),(1421,1085491220020125856),(1423,1441253589946695712),(1424,121510733349021),(1425,1121528814004502732),(1426,5050916748228279694518374927663136),(1427,2150183021712667094620374800023562),(1429,1589839395187032124),(1430,16711868620),(1431,1139544862318362829),(1435,1044962122311319758),(1436,136905574121529),(1437,16711778457),(1439,29319661219429147404877849),(1441,1139539913106604205),(1442,11584825526705652490269),(1443,1139541013624946888),(1448,139104932921525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c1b282f906e9 0x743d98069156e 0xbe402787c3098a 0x1a455b811706ca) (w 0xd9200ec01d0f66 0x240413e404f822e 0x38608b836280d3 0x172a098c34f0b99)) (q (w 0x16b42e541579392 0xb141a7854486eb 0x14941ba8544884f 0x10de1bf89d686eb) (w 0x10b2262cb2b0915 0x2840b944e381fe 0x11240e640218042 0x14e622d8a5a839b))) (q (q (w 0x156614b845b13d5 0x251a30fc287054d 0x141a374c44911e6 0xa3c2e047a7893e) (w 0x1ede52489468f67 0x16fa3dcc26115f5 0x1ef614982a50462 0x223e0fe81ff0bb9)) (q (w 0x22c614488df128d 0x22e608181070bbd 0x233e23a84710589 0xa92479c44b140d) (w 0x24e2487c28304b2 0xf642b34917872a 0x80c374493987c6 0x127c49c493b82b6)))) (q (q (q (w 0x25f61ec83c69293 0x15124c1c34b0a09 0x29421c49fb8972 0xa6c2e74a1b887e) (w 0x103c01489d69457 0x28e6221848a8053 0xcc2520c3d91591 0x23fc2154a438682)) (q (w 0x29461c684969493 0x26e095809b025d 0x294e0f581ed0ba1 0x19a62ba849f0cd1) (w 0x252459b83050589 0x7ac2a44a5b893e 0x2a1e07f896494db 0x26b254ec2d50589))) (q (q (w 0x259614789651302 0xd9a554c34906c5 0x237c1534ab785a6 0x2afe04f81769577) (w 0x110421f83db0161 0x290e52183648163 0xd9c472c8e506c9 0xb9a560c2df13a6)) (q (w 0xf04564c3fb05f2 0x2b661df856c959b 0xefc2b3823b0ad9 0x275650089d495b7) (w 0xa9a56ec1590e51 0x2c4a56fc28702a2 0xf644e94ae38786 0x2b7e46f8ade95cf))))) (q (q (q (q (w 0x1a6628386990a01 0x2752575c305098d 0xb742644af193f2 0xd8c17b80b095eb) (w 0x64c4b74af986ce 0x27bc2484195832a 0xd3c23f4491936e 0x2592581c5cf0b9a)) (q (w 0x1424282496588b6 0x2c3e1b48a76960f 0x7e21d1c3490745 0x23945104b1d8c5a) (w 0x1882472c2dd1372 0x18940fc462187b2 0x2ca618584fa8c4b 0x27522b9c5c70ae5))) (q (q (w 0x24d22e3c3fb05b2 0x80c4a349d585fe 0x14f40e08b069657 0x2cc61ed83c8960f) (w 0x130a16bc2d71331 0xb545754b3389b2 0x2cf64a9854c966b 0xd8a174c2f905d1)) (q (w 0x13942a24b41871a 0x140c1a285069693 0x19403986f89697 0x1d840308702969b) (w 0x2d4e0418b4f969a 0x1bfa5aac0730ecd 0x5263f5875d0292 0x1f343b080f90e81)))) (q (q (q (w 0x1dbc07c874c96af 0x116c2454b598fb6 0x2d7628e850296b7 0xec25afcb4f0039) (w 0x140421f85330586 0x2d8602580470c9a 0x2d8e3f280730eb9 0x2d96007800b0d45)) (q (w 0x44007800b0ef9 0x2c007867896cf 0x443c04b698022 0x14c25b5c00b001e) (w 0x2db62a3854b0696 0xb925b7c2e1004d 0x127c2644b719612 0x2dd624f84c296e7))) (q (q (w 0x1d4a2a8c5510b95 0x152a5bbc4490896 0x112c39d4b79872e 0x14642a34b7b8fa6) (w 0x2dfe353817096fb 0xc341ae4b818bc6 0x2e0e1e18ac886bb 0x210a1dcc3b90589)) (q (w 0x2dde5bb874508b6 0x2e1638380651021 0x1aa25c3c57b0b99 0xd3c2974b898c2e) (w 0x2e2e26584c28a5f 0x256a56ac56f15a9 0x142c3b6495b96ee 0x173429785ce96ef)))))) (q (q (q (q (q (w 0xe4c1cc82c48a5f 0xe660f48b688727 0xd24486891908fd 0x29a25c6c3e715da) (w 0x10fa534c5b5060a 0xb0c1cf4b8f8222 0x2e461b8848c873f 0x2e4e107821116d1)) (q (w 0xd625cac5610945 0x2da25cbc2c1072e 0x15142a58527035e 0x17345c685d09733) (w 0x2e6e26c8546971b 0x44a536c52714d9 0x225c2454b9d8092 0x95c38d875d02b2))) (q (q (w 0x110c2c485b51676 0x27242738a8c912f 0x2a3452285b4951b 0x275a522c4e71392) (w 0x167c3b147a38f46 0x172c2928b2d151b 0x2e7e26c876b0b5a 0x14943ae897111e5)) (q (w 0xf843b28737058a 0x2e7c48c8aed1392 0x13942d687a30ece 0x7ec44b47a38eb6) (w 0x14944eb87670a96 0x225e4e485451392 0x1e8c44b8a4516d1 0x2cb44a7876a912f)))) (q (q (q (w 0x12941ba8b990986 0xdd64718aa10af6 0x1d9c0ad8911091d 0x2e3445f8281072e) (w 0x1be43ae82ff06d2 0xdd40fd8b930a86 0x194c59c82a48a87 0x1d740ac848f0d42)) (q (w 0x1d9c2c385cf0502 0x2cec4eb82c50e36 0xda42a185470a4a 0x1e8c5b4837505fe) (w 0x8f42da4375912e 0x225c1ba85890b9e 0xc343b243758f46 0x1e8e186842e8a87))) (q (q (w 0x25f244bc39b0589 0x15a40538911965a 0x172a4b8c4fd068a 0xc142774a4588d2) (w 0x87a550c5b30376 0x186c319819702fe 0x9f400d80930bbe 0x228431c81f904f2)) (q (w 0x186e0e382a30c92 0x2e6631c803904f9 0x71c151861b0c92 0x2e660e38b988c37) (w 0x2a325cfc1c709ed 0x1dac534825507ea 0x16cc2b4856b093e 0x11243b24ba18b5a))))) (q (q (q (q (w 0xc1417c889c9747 0x15fc0cc8b68974b 0x2ea624f8567174f 0x29c2b18b610cf1) (w 0x2d845d3856896c3 0x148c24f8b4b1752 0xb1418d85750a3e 0x2d842b44ba79292)) (q (w 0x2e9c2614b618ace 0x15d428f8b610b5a 0x252416282ed0636 0xb5417082dd093e) (w 0x19e418d8a2e96c3 0x2d840f481cf0aea 0x19e2517c2d505c2 0x2d2c19482c5077a))) (q (q (w 0xb8424f8a2f0a0e 0x13842614a2f85aa 0x15d42918ba916d2 0x15f42bf82c50636) (w 0xb5424f8a2f0ace 0x7a451a8b688a47 0x127c2ba85070cd2 0x7c40968736945f)) (q (w 0x14242998ac303e6 0x148c4924b618eea 0xb8c492452385ba 0x2e9e02582250cf2) (w 0x2ea61728009078d 0x2eae17183c30cf1 0x2eb6162831f1751 0xb6c55183c50cf1)))) (q (q (q (w 0x2ad45d58bad057e 0x13fc0258ba70ada 0x19e25d3c523093e 0x2c6658c83c50656) (w 0x1145a6c0831699 0xcb42438678975f 0x2da40d78759175e 0x2a5411d85210b86)) (q (w 0x2c2458c85670ada 0xbdc16c82db05fa 0x140c29187610582 0xbf624f8ba71696) (w 0x28c04f85c705c9 0x2d74277409f8012 0xb8c3bc8a7d0312 0x16142c0809f0cf2))) (q (q (w 0x148c19583bb0ace 0xbf41628ab50a06 0x27e24f8ba71696 0x2da45ae8b610eb5) (w 0x2d2c16289f30a06 0x28d42994487893e 0x16141f484870312 0xb941db85ab0ace)) (q (w 0x1d9419680070092 0x2d2c17e82c5013e 0x127c1858ba70a06 0x1614517409f8a46) (w 0xb0c1db85ab0ace 0xfcc54a42fd893e 0xb9417e82c50a3e 0x27c2ba8523000e))))))) (q (q (q (q (q (q (w 0x2d1c54a43e9893e 0x15d424f8bab05fa 0x27e1f48925013e 0x27e04f82d91249) (w 0x2d2c2ba84e10731 0xbe41628bad14fa 0x15f4291849f1756 0x19e217ec09f0afe)) (q (w 0x16b42618025044a 0xbf424f856d013e 0x1a644a48bac85fb 0x19e416d849f0ace) (w 0x159c2b48bab014e 0xb6e291849f05fa 0x2da429088dd1255 0x15ec2b4822314de))) (q (q (w 0x25c42b342fd893e 0x73c28185070656 0xe6624f809f05b6 0x2d2c1cc857d13b1) (w 0x88c5378b69039e 0xe6624f809f05b6 0x1d640d781b11699 0x7a40218b6912be)) (q (w 0xb6458c41b18ec2 0x148c2838b4b058a 0x2ad42b682db000e 0x6c21f4c49f0732) (w 0x130c02585750a46 0xfa40e78b6909c2 0x15a42bf82fd05b6 0x2cf424f809f0732)))) (q (q (q (w 0x2da427084c3035e 0xfa402581cf0aea 0xe642b48ab50afe 0x27e24f809f05b6) (w 0x6c628d84db0589 0x6c427782bf0cd1 0x15a455a857f0b06 0x73c2ba8b690446)) (q (w 0x127c26481b30096 0x74216dc09f113a 0xe6616d82fd831a 0x158c2c984d91741) (w 0x27c44e839907ba 0xf760ce86788733 0xe642b443e9814e 0x13242db82db07d2))) (q (q (w 0xf721ccc09f093e 0x17421f4c4c9044a 0xf0c49244878886 0x15a41cc87750af6) (w 0x127c16d83e90ada 0x132416d83dd013e 0x2da216dc09f093e 0x13240d985210cc2)) (q (w 0xb6c281809f113a 0xca45a94399893e 0xb6c283809f07d2 0x164c2b48759093e) (w 0x13bc16083010612 0x27c44e84c90366 0x14cc0f981ed031a 0xb6c28183991696))))) (q (q (q (q (w 0x1245b043dd893e 0xf7c3b2875b07d2 0x27cc55a85670776 0xf7426f82c50afa) (w 0x2d2c281809f113a 0x127c16d85070616 0x88c55a43998732 0xe645ae81b116d2)) (q (w 0x27c44e84c90366 0x27e24f82db0a06 0x174a16dc0490231 0x13ba1cccaed053a) (w 0x2a7c27143dd8602 0xafc50443e9874a 0x161604f87708a47 0x170e2cb85950ed6))) (q (q (w 0x2db42da83e31679 0xafc19888848eb3 0x23762738b6c8ef3 0x185c15e8001032d) (w 0x69426b86a90d56 0x56c3b340018952 0xd8a469c8d30df2 0x147c2e8495f868e)) (q (w 0x260e1a0898292e3 0x27322c6c58d0589 0x27245c685cf0696 0x54c47a49cd85fe) (w 0x100c4de48f5850e 0x16c14f85d0945f 0xfd45204b1986a6 0x15ce1f38572967b)))) (q (q (q (w 0x28fa0a4c8d30291 0x443724a3f8b02 0x2d1e1c38b488dcb 0x1b4a5a4c2ff13c1) (w 0xab433546d3895a 0x15660a985588cd7 0x65246ec18911b9 0x17458c419582d6)) (q (w 0x1ee60ac87b880bb 0x15a202ec35100b9 0x44a1a8cab50b26 0x1f5a58cc0070012) (w 0x127c53d4b4d8b3e 0xc9457c4a7b913a 0x2d86477848a96bb 0x13ba5d0c30d1585))) (q (q (w 0x7425d3c4c31612 0x2eae28185010096 0x15d402581e303a1 0x3cc26b4bad9256) (w 0x2ebe12185b481e7 0x14ca5d8c3251109 0x1b5a5d9c5031696 0x2ed6005800f0022)) (q (w 0x175a5b8cb710991 0x2ae25dbc0070652 0x13ea5dcc54506a6 0x11d44e746b78d6e) (w 0x3c00881789777 0x440b94bbd8016 0x2f06185842e977f 0x1eee27583010f75)))))) (q (q (q (q (q (w 0x271a5e1c0c50bc1 0x131a4e3c3fb05f2 0x106406d4bc585c6 0x142429d4bc7880a) (w 0x10b456a85be9793 0x2f2e04f876c95ab 0x9ac5de4bcd8ee2 0x12c4da4bcf84ce)) (q (w 0x291c1b14bd1808e 0x44005817497a7 0x3c005878697ab 0x3e43a24bd78022) (w 0x2f6e2bd85b497b3 0x20d24c9c1c71325 0x2f625eec813061a 0x2c3c84bd98212))) (q (q (w 0x1cda5efc00f0022 0x1f3a5f0c0ff0212 0x2f8e38f875b018e 0x3c008800b0d25) (w 0x2d960088b6497cb 0x13e25f3c0610ed9 0x2f9c3874be98616 0x1dc25f5c1c717cf)) (q (w 0x1dca5f6c71300c2 0xe3c2a54bef80c2 0x2bc61df8af097e3 0x10f44da8305148d) (w 0x1cc4094bf3877e 0x2d565aa881297eb 0x14ca5fbc205054d 0x69426b4bf986a6)))) (q (q (q (w 0x16c23e4bfb8966 0xb125fec129024a 0x18d436a4bff8bfa 0x18d6116821f0af2) (w 0x21fe4d5887f0fe5 0x852600c50b173d 0x300e0428081036e 0x10ba139c18d04e5)) (q (w 0x96c30d4c0580d2 0x301e2ca85970506 0x7e40c48191174d 0x24ac02581c103a2) (w 0x20ca604c49f0aea 0x1d0c3298aed128e 0x110c24688f50d42 0x303603087629817))) (q (q (w 0x197a607c4530cb9 0x303a608c45708a6 0x15dc5c04c0f88ae 0x3ca2b8c5bd0ae2) (w 0x6c0cb4577835a 0xde42474b8183f2 0x305603987629827 0x115c22983711341)) (q (w 0x26b44db8c130892 0x194448e895711de 0x2686153864b0c9e 0x2e0260bcb090589) (w 0x2be230bc5dd0c2e 0xcf428a4c19864e 0x208c36f8742867b 0x1456221844908b6))))) (q (q (q (q (w 0xb1260dc3251435 0xe3c25a42d785ae 0x2bdc2d38afa983b 0x9f452c84fa95f7) (w 0xd8a52cc63912c2 0x4142ea4c1f864e 0x308e26c85b49843 0x3096382839d0a91)) (q (w 0xc9441181091445 0x7ec46c4a238616 0x1bc417b86530a96 0xb140d885bd113a) (w 0x146c2b48ab50ade 0xa24495849f0a12 0x30a618d8504984f 0x30ae28d831f0a09))) (q (q (w 0x1d0c616cad11411 0xd1455c4c2f8e0a 0x13642db83630d1e 0x30ce1b488a29863) (w 0xc9c4764c319862 0x30bc4124c3592c6 0x1c9c0a58147027a 0x302c45a4c2f8286)) (q (w 0x15b455a83c69817 0x1704279842e986f 0x30ee20783969873 0x2b5648e893115a9) (w 0xa3c07c845b1151 0xa6c14e878a9153 0x30fe26e8b7c987b 0x149c2e88aff15d9)))) (q (q (q (w 0x123428484869883 0x19444ab88ef0a7a 0x2bfc48c44878c9e 0x311622584e29887) (w 0x173a623c9cd092d 0x2c5a624c2390476 0xf940974c4b881e 0x125c2088392989b)) (q (w 0x313e2bd85ce8727 0xe8e44283a306c5 0x228c28483690d1d 0x20b4611856f0b7a) (w 0x30cc2a54c519052 0x1b2a619c82d126e 0x308c3ac86cb87c6 0x20a441689371736))) (q (q (w 0x314e039880e8eb3 0x20b449b840f16f1 0x254c1a782c498ab 0x1843824c578a92) (w 0x203c5118af898b3 0x42441180f700e6 0x2e7c58085bc9447 0x316e5948af89603)) (q (w 0x1774610c1011841 0x317e4d7842098bb 0x275a630c38d18b1 0x318e24b847588ea) (w 0x1ae2632c58712fd 0x2e7c0ac8c6796c2 0x127c59d882b0e4e 0x11ec23683b10932)))))))) (q (q (q (q (q (q (q (w 0x313c284844308f2 0x20a4412857b170e 0x2be4023869898d3 0x1cc40783250f4e) (w 0x1e7a635c49f0f6a 0x31b616082c313e6 0x31be03680670bbd 0x173a638c4b906c1)) (q (w 0x31d61628c738b02 0x14f429d82f309ad 0x152263bc1db03be 0x1c141ce8c798a32) (w 0x7ec1028203105a 0x127c2c08c1698f7 0x315e1f08c56982f 0xa1c62784770e85))) (q (q (w 0x42456a4c7d8502 0x31ac4434c7f8892 0xd44114816e9903 0x7f410d81010932) (w 0x238413e8a5903fe 0x320441581c70c36 0x2bec22184491046 0x1e2441387fd0b2e)) (q (w 0x18e43da854f1062 0xa240a582a50c92 0x320e41287cf1066 0x1d8a642c30d1809) (w 0x16544174c839906 0x320e4188c83190f 0x3226283804715f1 0x1c141c78c3506c5)))) (q (q (q (w 0x208c1028203105a 0x185a28ac5150892 0x16f44158511038e 0x192c450891d1902) (w 0x145415385a70c92 0x1e244138887095e 0x208c3da825b04be 0x1d8c0a58afb0892)) (q (w 0x20943e782891062 0x1ed462988331906 0x165441845158ec6 0x145628a8c35905e) (w 0x31fe084891318fd 0x320e324864b0c72 0x1e2a645c30d151d 0x2a0a646c26704d6))) (q (q (w 0x1394162878b0776 0x152c28e851b09ce 0x23f45474c8f8a92 0xd8c2e0830b0dce) (w 0x1c141c785490a12 0x320c4a38b2b03f6 0x20940a582890892 0x12d4187897e9923)) (q (w 0x3dc25b8c5a9927 0x71c41488b103f2 0x23bc649882b1862 0x192432888a112c2) (w 0x52c14481fb054e 0x1ed46488823104a 0x1f3c41985150ec6 0xeec1018c0a98b7))))) (q (q (q (q (w 0xe3c4bf83870e0a 0x20943e78c8f06d2 0x15244fa897e9817 0x30c428480f70942) (w 0x24744778b0104fa 0x194410d863912c2 0xa9447086490c96 0x208c412814b0512)) (q (w 0x238641581c71922 0x5bc0ca81ff03f1 0x9f411581050202 0xa24450863904f2) (w 0x15f45394101838e 0x2acc27282c5020b 0x2cac382838f17e2 0x1e2c0ea81010c92))) (q (q (w 0x1d6425784a114f2 0x20ac46e88e104ae 0x32444118c5b1816 0x1f3c41387fd0a6a) (w 0x52c2a785151066 0x4063da88250ec6 0x13960f181ed0a09 0x142c5cc89a109f1)) (q (w 0xa9c3248961038e 0x2c1a470c289040a 0x288c25a88b106d2 0x193c4ab864911fa) (w 0x52c1448205054e 0x238441589a1864a 0x8141538c831046 0x209c3fe8101105a)))) (q (q (q (w 0x52c3e788330512 0x4063da88250ec6 0x15242a585291645 0x225e1ca88968a53) (w 0x40462945298a52 0x9e2080c7630f6a 0x83c3c549f5838e 0x288e03287050422)) (q (w 0x9f413c8093137d 0x23bc2cd8c32937f 0x2242539c8250ca2 0x83c62c4b018182) (w 0x1ed428a8c8d160f 0x3142591c7e70ec6 0x24744778b230b36 0x7ec153864b0ca2))) (q (q (w 0x1f3c4198289104a 0x1f9c080882f0a2a 0x20a2591c82d0ec6 0x323428e8b9b0b36) (w 0x1476080882f0a2a 0x14743acc94f0eb1 0x40428a882d1646 0xddc303451d8fce)) (q (w 0x9ec0368067011e 0x22443748a8f1722 0x18e42ff84490212 0x1944477864911fa) (w 0x181e1448205054e 0x208a591c32518a5 0x20cc27886071342 0x314c3c487cf104a)))))) (q (q (q (q (q (w 0x1d8c3f387b50a3a 0xa945838a728a3b 0x20cc1448257191a 0x40441785150f9e) (w 0x23bc6284607905a 0x192c328894f123a 0x26861448825054e 0x181c4d081fb0eb1)) (q (w 0x1f3c08085151066 0x147441588e10f6a 0x1f3c41387fd0ec6 0x1f9c3da8833104a) (w 0x14560a587628203 0x40641287e70202 0x8944a9837d078d 0x15ec2b485671272))) (q (q (w 0x147606688ec86fb 0x2f6c627830515d9 0x83c60687048c0f 0x29ce24f86609343) (w 0x23f413e8a8b085d 0xa1c15386490c72 0x2bb441189e70e86 0x321a545c4431232)) (q (w 0x2e32583c10114e6 0x30fc57f878b03ca 0x14645d6892b18f2 0x20c44438b07190e) (w 0x1f1c2ba4aff8202 0xdc4284880f1256 0x193c4ab85530a76 0x173c28f8c168aa7)))) (q (q (q (w 0xa1c3a18aed0ba2 0x132c2a982a70502 0x1e2c0cc84c31612 0x29cc24f82050f9e) (w 0x18ac2218b608aa7 0x7040f281f90ba2 0x14845d3892b0322 0x81424f85530312)) (q (w 0x2bfc4438c87105a 0x1ed408087e7104a 0x199c18a45539062 0x13ec30c833706b6) (w 0x23bc5c0848f11e6 0x97c45089611732 0x186c3a186490ca2 0x1ff41408c3d054e))) (q (q (w 0xcde3e781c70f12 0x14242218c67173d 0x126419b85cd0b9e 0x1f3c0c585830cc2) (w 0x8d45cf43378a9e 0x19444b088ef091e 0x145a11ac2a70c92 0xcee5cf84fb0676)) (q (w 0x18645c086270d66 0xa142f1860b0d82 0x6642618499046a 0xcdc3c581a109ba) (w 0x1e2441387fd180e 0x71c41885b7104a 0x8d629a84af0f9e 0x192412f8639137d))))) (q (q (q (q (w 0xcde0e382a70c36 0xa1c3a189a11881 0x8d40ea83370502 0x1e2441387fd0a9e) (w 0x321c25787cf1062 0x3f40b742359062 0xcea07ec27904fa 0x1b0407e863d1322)) (q (w 0xa6c2f184990e86 0x1e2441382290cc2 0x153c3e781c70b6e 0x6fc3298b1e81fb) (w 0x12645cf802f0d76 0x131c2848a0b05ca 0x151c2a58bf10986 0x152a017c4dd0332))) (q (q (w 0x2772114c4db0736 0x15ac2e685cf0a4a 0x1e2c111858301fa 0x8a429a87cf005e) (w 0x14942c082c481fb 0x1d0c57685d10b9e 0x321219dc281050e 0x172c41189e70886)) (q (w 0x203c1628581147e 0x2e341c78395053a 0xcec07e85270a92 0x3f611487cf038e) (w 0x1f3c3a180f90ec5 0x1c1407e8c868677 0x7ec10181ff03fa 0x221c4158831046a)))) (q (q (q (w 0xd6e2d4853a846b 0x255c19b861b0a1e 0x814153864f0b2a 0x143e51c85d08737) (w 0x23bc5cf86678a12 0x2e04313862b0d66 0x182c353861902e2 0x18662a781c70bc6)) (q (w 0x2bb427d82d50c21 0x14245d385d10932 0x7e4269880f0322 0x25844ab836906e2) (w 0x192432784871142 0x18640d0825f0552 0xa141408205038e 0xe6c14387430506))) (q (q (w 0x1f3c418882d095e 0x321c3fe88270f12 0x154c4158887046a 0x40441287e71062) (w 0x110c4f542358f6a 0x14645c386890502 0x29d2269c829129e 0x80c63c8705072a)) (q (w 0x24a21cac4d303f6 0x19244a786391556 0xc4464644d3854e 0x1d0c4a7857b0c0e) (w 0x71c2698281050e 0xdf44a743118f9e 0x1284188c31103f6 0xdf641483951056))))))) (q (q (q (q (q (q (w 0x161c4bf8a23101d 0x14644718b7d02ae 0xe561be84d916a2 0x1784252854f0cb1) (w 0x64400d80930986 0x2e640fc827d04f2 0xa9c32488a10c72 0x1e2a2a9c1c7095e)) (q (w 0x2e6c3828527005e 0x1ff42a981fb0406 0x2d442d187cf0f12 0xe62017c82b09b2) (w 0x1a3c57e8a7d18ca 0x29bc260878b0a4e 0xa1c3a18c69094a 0x2d441ca802f0502))) (q (q (w 0x1f3c1be84af09b2 0x1424344437d904a 0x132c4f5853b0886 0x28e4344439597b6) (w 0x20bc1ca8c8d0a42 0x255c41688290b36 0xa9c32888ef0c9e 0x24aa308c8250502)) (q (w 0xe54646852103ca 0xa04153864f12ae 0xd5418d880e8c33 0xb141b4837100ba) (w 0x22fc2b982f9091e 0x13840cc85b5098e 0x23bc10b82150316 0x186414082a70ca2)))) (q (q (q (w 0xdf441682050c22 0x1f9c41281010f6a 0x1c1210ac235191a 0x269c4f6841f0062) (w 0x66426381bf117e 0x172a018c82509c2 0x2d442c484df1516 0x23bc10a80310f16)) (q (w 0x184414082a70ca2 0x1ed41be882d040a 0x32343e787e70202 0x25b429d4031846a) (w 0x323401885090b8a 0xa04153864f12ae 0x8d41be882d040a 0xc63f387b50202))) (q (q (w 0x31144118b230ec5 0x1d0c19d827b0aba 0x20bc018829d12ba 0x18e447e86110c32) (w 0x1f3c14082a70c92 0xdf44168205104a 0x4043da87e7046a 0x255c1ca882e8063)) (q (w 0x6fe153864f0b36 0xa1c3a18607129d 0x20943e78c8d037e 0x2e1c4a741bf9052) (w 0x81441481bf0a42 0x107a0dfc37d105a 0x161c59d8199166a 0x132c5a885b50f16))))) (q (q (q (q (w 0x143c284851f0a76 0x255c4778371101e 0x20943278651090e 0xbe42634215991a) (w 0x1e2c26f81990677 0x17342e885891516 0xcec20f43958f9e 0x1e2c2c38b3b0332)) (q (w 0xcee6468b510b6a 0x121e1628aed1349 0xe5428f833b09be 0x85415382870e86) (w 0x8144f542158f9e 0x9dc5e085048677 0x18b447e81f90382 0x131c35086950322))) (q (q (w 0x11b441182f90916 0x137c19d82870e86 0x14842e884431516 0x1f3c01881bf042a) (w 0xdf44168205104a 0x1ed43f38101046a 0x20a425084d28063 0x1d0c07f8314837f)) (q (w 0x30f427d850d06e2 0x13842ad853b0a7e 0x12bc2a986130996 0x177c2ed866f037e) (w 0x9f413c801b0126 0x25845cc895703f2 0x192432788a10c72 0x1e243fe8281054e)))) (q (q (q (w 0x20ac0e382050b46 0x11b41d842158f9e 0x253c2bd8c6d189e 0x12840df82870e86) (w 0x71c41682051052 0x199c29d41bf9056 0x1944265895711de 0x1ff415385530c9e)) (q (w 0x20ac10285a30f12 0x14ba19dc2150f9e 0x29bc3c583958b12 0xa1c3a18c69094a) (w 0x8540df84af0676 0x1f3c412837d105a 0x13ec08483148677 0x17c4337855b00ea))) (q (q (w 0xdec2ef85db0c26 0x6c049850d06e2 0x9f413c853b0a7e 0x25845cc895703f2) (w 0x193c26588a10c72 0x81415385530c92 0x23b218ac4af038e 0xd540ae831d0136)) (q (w 0x2bb402f870506d2 0x107c16289ed091e 0x16d42c382f9166e 0x23bc32482a904ae) (w 0x6740fc862b1142 0x209426184c10322 0x17e1be882d040a 0x17e02f84df15dd)))))) (q (q (q (q (q (w 0xaa429d8c130aed 0x228447786490d8a 0x2c2424344d38c56 0x14ac26981f90322) (w 0x31a4252805f0a12 0xc5414382830e86 0x6fc257833b03aa 0xc441581c7042a)) (q (w 0x168c1be882d040a 0x209c3fe87b5046a 0x1f9c41287cf0f12 0x1f9c41285150202) (w 0x309c12d821e8063 0x31bc0e0821b0c66 0x224413e827b011e 0x17fc2a782890212))) (q (q (w 0x31ac411405f8c72 0x1f3c3c487fd00be 0x152202fc7630fce 0xe7411489390a9a) (w 0x251c59581fb0e0a 0x1f9c3e7805f0c92 0x14ea02fc49f0062 0x14242de81018b4a)) (q (w 0x228448e89571812 0x251c324864b0c9e 0xa2402f882d040a 0x221c41887e70f9e) (w 0x7ec1018c2480bf 0x1ff42848511066e 0xa240188789104e 0x2e7a0dfc7e70f9e)))) (q (q (q (w 0x7f44c886e70ae2 0x22c431e863903fe 0x8560e3828904fa 0x10f40af83bb0841) (w 0x208c3a18b2111ce 0x3dc3b1810901f2 0x20b45cb81bf042a 0x153c02f882b0736)) (q (w 0xc43c488270ffa 0x20c43f387cf0512 0x20cc3da8887095e 0x2b3a02fc831190e) (w 0x58463141bf88c6 0x1c144078215871a 0x275a114c06100e6 0x1ed211ac38b0ce6))) (q (q (w 0xc411a880f182a 0x114456a431580be 0x8a413d87430436 0x114427143378212) (w 0x9ec3a1882f0aba 0xcde0848229066e 0xcee6298c610969 0x18e447e83371046)) (q (w 0x8144a386490c96 0xc43b18315105a 0x1f9c3e788330512 0x2b4a18ac7b500be) (w 0x114432043378122 0x8a41ce87430a92 0x80c373882d0e0a 0x22c431c81fb040a))))) (q (q (q (q (w 0x1d8c144810904fa 0x1f3c41187b5038e 0x17c41980310fce 0x31621bec3151056) (w 0x1d0c23188e702c2 0x18e413e80f701f2 0x14a43c5439b838e 0x23742508a791272)) (q (w 0x1c1462a882d095e 0x251c59581fb040a 0xa24018839b0c92 0x17c3f387cf1066) (w 0x154a243c3151056 0x20b449b8b9b03f6 0x156c2de8c010a12 0x247413c88290aaa))) (q (q (w 0x192c31c89610b36 0xa243c487fd0c92 0x20ac3e781c70b46 0x81412b875889a7) (w 0x134c4a382a503f6 0x1f3c4198289105e 0x17e18a805f0fce 0x1ed402f84870ec5)) (q (w 0x147c1d0405f86fa 0x125c4f18c2d0a32 0x11dc0af85d11216 0xa1c13087430e4e) (w 0xc5615382a90502 0x178433f85950765 0x10c454783d10122 0x203c1c683630616)))) (q (q (q (w 0x19c039806d0e0a 0x1ff4084889100c2 0x1d8c47e85ff0f12 0xc463d83150c92) (w 0x1ed43f3883100be 0x23c52b43158f9e 0x9fc033806d0506 0x1d8c084889104fa)) (q (w 0x1ff42ff86390b2a 0xdf63e781c70f12 0x1d0c39381611215 0x1c141438261101e) (w 0x18415382a900e6 0x1e2c27482c48743 0x149c25086611272 0x15242a5891701fa))) (q (q (w 0x7f44168705073a 0x7ec102820303fe 0xc42ca882f0742 0x20ac1be86490f9e) (w 0x17c41887b5062a 0xb3207ec7630fce 0x320441742cd844a 0x3f441188310b2a)) (q (w 0x1cc070880e862b 0x160428484f90616 0xe6c14089f70ba2 0x20ac0e38595105e) (w 0x1ed441887cf062a 0xc407e882308c2 0x1d8c324896100be 0x1c9c0af8c4681c3))))))))) (q (q (q (q (q (q (q (q (w 0xa0414382610e86 0x1d0a18ac2a70552 0x28240b087270f2e 0x1c1448b839d092e) (w 0x7ec1028203105a 0x208c23080e1062a 0x1f3c41887b501fa 0x38602f80310fce)) (q (w 0x203c382889513ad 0x1d8c3da807300c2 0x9f4143874281fb 0x71c3b181090452) (w 0x1f3c31c87e70f6a 0x38441180fd1056 0xcec3b140fd8062 0x31f41cd43158f6a))) (q (q (w 0x14245f48b148677 0x11844fb85d10b0e 0x20a45378c3c86fb 0x296407c849b0e86) (w 0x12941be828104fa 0x20ac0e3833b105e 0x11843b187b5062a 0x1f3c31c896101fa)) (q (w 0x38402f80310fce 0x11dc4b889d681fb 0xa9c14082870e86 0x1f9c3e787b518f6) (w 0x20a218ac05f0062 0x8144168311005e 0x1d8a017c82b054e 0xbc14387430452)))) (q (q (q (w 0x17c01887e7094a 0x192418a87cf0f6a 0x20b2114c0e101fa 0x81412b84a11846) (w 0x31f415382a5005e 0x1f9c3e782290af6 0x192418a805f0062 0xbe3da80e101fa)) (q (w 0xe4a018c30d132d 0x30bc3b1405f82c6 0x318a017c7e7005e 0x21d2070c471072e) (w 0x1dd207ec5990b3a 0x13745f8422980c2 0xc5603988208623 0x229a19dc0631025))) (q (q (w 0xdf6513848b07de 0x4b21c9c0631041 0x11242df439b8086 0x11c603988188743) (w 0x121e0f881eb1735 0x1d9a24dcb630039 0x184388433b8676 0x13a6030871689a7)) (q (w 0x1c5a287c0610ded 0x3ec4fe43938726 0x14be03688b88a2b 0x207a2a6c0731039) (w 0x18438a455380e6 0xc16182841e8ae3 0x152a2b9c5b507c2 0x15de1c784e70422))))) (q (q (q (q (w 0x1dd22e2c0731035 0x2f522e6c82100e6 0x18438945db801e 0x184603086fe8be3) (w 0x15ec1d846138eba 0x190628f8c288c33 0x1b9232cc5e50a75 0x1452333c20f0422)) (q (w 0x1cc3b745158896 0x1c9e1028a668d4f 0x1d6639389ef1721 0x1c1a3c4c20516c5) (w 0x1dd23cbc7170892 0xa5c43947b59746 0x3ec41e47c78e9a 0x23c446247cf8e9a))) (q (q (w 0x197a418cb91104f 0x1c1a22ac45908aa 0x4241be445980c2 0x229e039875a86fb) (w 0x18437e48dd8f9a 0x23b603987cc91cf 0x1d02453c8a70039 0x9f2485c81101fe)) (q (w 0x18fc15381f783ee 0x16c04049378ca2 0x265e194804c92e3 0xb4068819d16dd) (w 0x269e02c812a9343 0x4624eec23b0dc9 0x269a4f1c0070012 0x2ec09349a7853a)))) (q (q (q (w 0x279e05c80f48177 0x27be088810f0f0d 0x152a4fbc97b10d5 0x165440e454b89ba) (w 0x1276115849c93fb 0x30d2188c2110621 0x33433c40fd81fa 0x2064285881a9447)) (q (w 0x20a42ce88609473 0x165c3b54829929e 0x1a3a533c773147f 0x54c3a04a8b8a36) (w 0x2b3e222865e9557 0x151e2a381f116d9 0x2b4e43684491075 0x2bbe15081ef024d))) (q (q (w 0x1cf257ec57f0b69 0x71c3794aff827e 0x2c1e225873c8de7 0x2a2a58fc5250d1d) (w 0x2a2e2098b3b12fe 0x2c8e0e386b7151d 0x6e40f1c1e30bb5 0x2e66039876c96df)) (q (w 0x1c225d1c0730ec9 0x2e8c408433b8676 0x1a9e353881a9747 0xd525d3c6e5186d) (w 0x1f3203cc07d00f2 0x71c43348a7914e 0x166c42e4bad8fb6 0x2f5609f8a1c9783)))))) (q (q (q (q (q (w 0x1c5a5f4c599103d 0x134c3b742298452 0x1cbc0ac87f289a7 0x52c0a287209813) (w 0x52c0ac871a9817 0x445de8ba6981b 0x16640638732974f 0x1e9c0f48574982b)) (q (w 0x1c945ab8a04982f 0x309e22d8750984b 0x30a63a0845b1041 0x1e2a613cc2710f1) (w 0x1cc408478b8b32 0x203e5f4880e985f 0x2fa6411859f1071 0x20cc618c59f10c9))) (q (q (w 0x21042cc88229067 0x1d442cc87429047 0x20b42cc88708e87 0x208451c85c09867) (w 0x30f61928698986b 0x205a61fc6e51251 0x14645d54c4180e6 0x31161b489629757)) (q (w 0x164a628c79b0481 0x22445d14c538f36 0x12fc1fd4ba391ba 0x1f84084884298ab) (w 0x316e1c7893298b3 0x31863eb85970fbd 0x5e2631c2c30845 0x2182633c0d701b2)))) (q (q (q (w 0x21d2634c5950b2e 0x165438a4c6b8b36 0x1d4263dc71318db 0x31f63ef88791152) (w 0x21b2640c2dd0e71 0x2102641c7e1038e 0x110c2248c27083a 0x31ac4314c8590f2)) (q (w 0x1ac46334c6b98d2 0x321e2ca88708d63 0x217a4fec9fd103d 0x166c40e4c8d8b36) (w 0x2d143a84c8f902e 0x2efa5a2c7df13ee 0x108a5dfc00f0016 0x29a2648c3fb05f2))) (q (q (w 0xb7445d4a698af6 0x2dee5bd87d09927 0x27a601183f713d1 0x31f63a8813f18f9) (w 0x130a64ac073101d 0x141a261c1990372 0x16743b14c9782ea 0x21742cf882a9933)) (q (w 0x326e4d6883c9057 0x327642f859f1059 0x327e41c85971081 0xd2650c59710d5) (w 0xc0e03f80850606 0x2a925fcc1f317f1 0x12a4079446f88de 0xcf6255833c81e7))))) (q (q (q (q (w 0x22a20bdc17b180d 0x5f463b44ab827e 0x11be2c0846e9153 0x1452294c20f0a51) (w 0x54c29c4515827e 0xe7e160839e8a73 0x1c52552c1e90bb5 0x2ed2382c7050b32)) (q (w 0x142c424478b8f16 0x301e0308704976b 0x8945ce4c77924a 0x328e2b6843d0872) (w 0x1dc250ec0c71439 0x1082652c7630b3a 0x4e43a94421955a 0x4e43a64aad8eea))) (q (q (w 0x104458b4ca78ede 0x10864f084208823 0x3c008817316e1 0x118424b49e18016) (w 0x1dbc50e874c962f 0x309c2624b718e5e 0x1f6a262c84f10f2 0x1cba5b8c82d16e2)) (q (w 0x81c3864c27994e 0x1334457420790be 0x18c38848af899e 0x9ec56b84e2994f) (w 0x10e2271c63911fa 0xa3c5404ca9877e 0x32ae03987c49503 0x154c3b94cad903e)))) (q (q (q (w 0x2c063048b00995f 0xefc65189f31529 0x32c610d86f29947 0x1bf2612cc250ec1) (w 0x213a659c7cd00c6 0x1d9265ac8470b2e 0x2eca65bcbe117b2 0xf8c6484bb382ea)) (q (w 0xf0c11280d70ad6 0x32ee2cb86929973 0x32f66058c0d0eb9 0x1c7a3c4c78903f1) (w 0x67a65fc7c902b2 0x314462982550316 0xefc088843c98a3 0x156422188390e92))) (q (q (w 0xa2410287b9039a 0x21943f7885f0e5a 0x15aa629cc610b2e 0x271c241824f07ce) (w 0x32f46298cba87cf 0x31ac242801d1972 0x12c1b14c53910e 0x112453f83a09977)) (q (w 0x330e2cb87ee9983 0x110c1df88b51591 0x73442e8afb1072 0x214c43288e10512) (w 0x31842cb80d51006 0x33166618205119a 0x331451fc14b147d 0x314c635801d1986))))))) (q (q (q (q (q (q (w 0x3316088824698a7 0x314c663c59710bd 0x33262cb886498a7 0x14724b9c28112e5) (w 0x1894153451d81aa 0x224444588c48c4b 0x299c396883904c2 0x2312665cc610b2e)) (q (w 0xde45674ccd8ca6 0x30c247848b0bc2 0x194447788a306ee 0x20e413080c5118a) (w 0x200c429872d0ed6 0x7466585970f2a 0x279429f40c5806e 0xcc57689a693cb))) (q (q (w 0x1444d3c0811806 0x2b3e1b488ab02ba 0x279435085a91999 0x2b3c665c205091e) (w 0x7410288f30e92 0x3142cb87d71072 0x27aa567cc531986 0x3336221846d1286)) (q (w 0x333421f83271881 0x330c2cb876b040a 0x2b3e00e8c53159e 0xe0c57680bb0589) (w 0x2ee02889a70712 0x2b3c4d3ca3f1985 0x2cc0ae80f4959f 0x32e41128ae281eb)))) (q (q (q (w 0x12144668c6901ae 0x2b8c479874895c7 0x2b8e3eb82051072 0x333421e83c518d5) (w 0x165c3498ae3040a 0x746618acf18a6 0x1d7251fccc3147e 0x7b403c4acf95fe)) (q (w 0x2046018aed058a 0x5741b082d3010a 0xda41b888ab102e 0x3144668ccb0802) (w 0x81441c88f30e92 0x165c3eb80410092 0x314c00e8a3f1986 0x23341df8c6880f3))) (q (q (w 0x81403c8ccd0872 0x28fc66185970092 0xd5203ccc53003a 0x2bb402e851f0636) (w 0x16042c184a1058a 0x15b41b488ab13f2 0x332c3a48ac90ad6 0x81447988cd18d2)) (q (w 0x17600e85970fae 0x31a456486eb1971 0x20e46668a1b119a 0x28c04e80a500ba) (w 0x81424285970d26 0x746298a3f1986 0x52c533405d80f2 0x19aa02eccc300ba))))) (q (q (q (q (w 0x1e6217842d07a6 0x331a05dc15d0175 0x374648405d80ba 0x17d41d980cb079e) (w 0x2442f080050cfe 0xe9430488910032 0x12142458a270d42 0x250c3dc40c58212)) (q (w 0x354221846d0e5a 0x32e1df8af1087a 0x1fa22fac3b70ad5 0x52c39b466b960e) (w 0x1bae567867f82a6 0x1ee63f2814b0ec1 0x1daa455c46d0879 0x19e251fc7ef0296))) (q (q (w 0x207a567c7810296 0x32145c8848d161e 0x2384328886b11de 0x21644058879128e) (w 0x27dc13e4ae3840a 0x207c31c8a7715ff 0xa9c1b483710c92 0xa1c22580ff11ea)) (q (w 0x2c1e3ef87c5040a 0x10bc25b8b1d0d21 0xe241b0830b1646 0x4b42218aed05a6) (w 0x1c5402880bb017a 0x27dc2d5866100c2 0x81443184a110d6 0x343fb88710f8a)))) (q (q (q (w 0x1f7c0848c6b110e 0x22545768c748177 0x2ec1948571110a 0x207c583875118d6) (w 0x1fdc3ef8ae300e6 0x265a05dc8710f8a 0x1c540e089f700a2 0x192431c806104fa)) (q (w 0x207c05d8281054e 0x1d443b9810900e6 0x1f7c1028841160e 0x1743fb88710f8a) (w 0x26d41938cae8177 0x1f144438c6b0176 0x2cc65c40bb80ba 0x2a442088f30ea2))) (q (q (w 0x35c11283c315e2 0x2ec36b888718d6 0x12143e282050fbe 0x2ee02e87f710e2) (w 0x30435086091125 0x202c3d280c50916 0xdc3b988410fbe 0xa1414188ae817b)) (q (w 0x194c4ab82a70a7e 0xe2624786a10d36 0x2f224ec20b0939 0x1fdc443859b07d6) (w 0xe222b8c05d10c6 0x202c3d289df06d2 0x8142a987df10b2 0x111422387c50ee6)))))) (q (q (q (q (q (w 0x2ec43188410ae2 0xe2602e88710fee 0x1f145a2820512ed 0x21c43ef8751050e) (w 0x27e22b8c7f70ee6 0x17fc4c68bd50182 0xa9c6358649077e 0xa1c438820515c6)) (q (w 0x4443b987c50ea2 0x1243ef88870712 0xe2605d805d0fee 0x22be250856d18d5) (w 0x31ac65c8641113d 0x2bb445785ed03a2 0x1f1410281cd10f2 0xbe456480a3090a))) (q (q (w 0x274052811507f6 0x1f7c4208871110e 0x1743fb83890dae 0x144c24e48af8176) (w 0x31f426289eb0a72 0x263422180dd10f2 0xc9417c88b51922 0x15c41fd8ac9061e)) (q (w 0x1dcc3a88287110e 0x2943ef88af021e 0x12141c486d7013a 0x2ec02e87f710e2) (w 0xe260a587728177 0x17602e87f70176 0x2bea05dca0f0589 0x1316224849d8512)))) (q (q (q (w 0x144e4bf89350175 0x16ac5338073102e 0x165c3f784c510ca 0x74443853998c2) (w 0x15c62508c6b00ba 0x122c0628b010d41 0x2a4446d80ba818b 0x17b45d5855f1622)) (q (w 0x112c4c587490b02 0x299c06284850886 0x200c3f784c510ca 0x23342cb85990f2a) (w 0x31ac2a7803718c2 0xd42457c05d0ae2 0x5d40c381771312 0xe044e548db82f2))) (q (q (w 0x2b2444f840b0a36 0x221c1e180d71972 0x12142b88c6b11b6 0x20e22b8c8af00ba) (w 0x15c62b888af8b2e 0x25340d981bb04a9 0x28ec0ddc51916fa 0x7945d5493584aa)) (q (w 0x1724621494d9312 0x25de4bf83648b93 0x31ac21e83bf110d 0x127443249978ae2) (w 0x283e63085970fde 0x1fba4cbc9970886 0x265c46685970196 0x15b2065c57118d6))))) (q (q (q (q (w 0x1724cbc0a3014a 0x7444384a10a72 0x299a29ccc6b115e 0x122c3508609026a) (w 0x110c23489c70182 0x12408884391946 0x221c1df8ad902ee 0x128429c899701ee)) (q (w 0x10e229cc0cb18d6 0x146c44383bf07ce 0x11c08885050a32 0x32c24288db0092) (w 0x15c4635853900ba 0x294c21a84e487cf 0x24d40dd81b5177a 0x2b2444341bb8b06))) (q (q (w 0x265c2b581bb18a2 0xf9c051809d014a 0x31ac29c80cb00ba 0x1e8c3b040cb8ae2) (w 0xe3c53b41bb8eda 0x32e4d380ca87cf 0x307a21ac9f308f9 0x16ac43c44e5871e)) (q (w 0xc741698449058a 0xd8c1b280bd0942 0x2fbc38a838f07ce 0x21042a787730296) (w 0x18ec1448c7e817b 0x167c05e855287cf 0x1dcc431805d110e 0x32c3e286d70fee)))) (q (q (q (w 0x30642a940bd98d6 0x1b5c3b980bd0f8a 0x2d42c940bd8196 0x32e42b5897f0176) (w 0x35c05489f907ca 0x17424288870786 0x154c05e8c6b044a 0x2d606587730f8a)) (q (w 0x27d205dc0d715e1 0xc644eb40bd8436 0x154e0e38ade8a73 0x274a2b8c1430e49) (w 0x164e0048ae70796 0x1f1615f851f155d 0x15942638aa104a9 0x16042fa486395ea))) (q (q (w 0x45c1db89b28b03 0xf0c2b645f586fe 0xee44d948db844a 0xc8421c43b98806) (w 0x26ce06b8acc926b 0x28ee19389df087d 0x2842529c41517a5 0x81429d4935926a)) (q (w 0x1d0454087cc9523 0xcac21c4a818ec2 0x7042824aa19422 0x2b3618c89ce955f) (w 0x273a56fc31b139d 0x2b7c48489cb0a36 0x11bc08b4adf8806 0x2882571c38b06fe)))))))) (q (q (q (q (q (q (q (w 0x1bec3264b018182 0x2842326c9f3152a 0x2eca37dc2c30776 0x1c1984b07830a) (w 0x5e45834b0f86c6 0x2c4626c8b36960f 0xd9a58ac3251629 0xdfc50443318662)) (q (w 0x25e64bc827c86ff 0x183a58ecc9b1075 0x75c256867d034e 0xf4c1d989470f7a) (w 0x11c21d9c2a50b7e 0x2e82238c8b1038e 0x1fc43f287f90a16 0x19f63f9873d0fd2))) (q (q (w 0x1bde0a3813d0ded 0x205a5a2c1090859 0x2d125bec81f0b2e 0x204a345c8910d16) (w 0x52c3f847b98f72 0x52c3f44ba19092 0x8ac047816e9757 0x9ec0d382091767)) (q (w 0x17a44a382a51122 0x30d437886530c12 0x20443f281090512 0x2f4e3b088151036) (w 0xa2454789051359 0x20d44248bdd0ece 0x1d92482c7eb1096 0x2e843b64bab9756)))) (q (q (q (w 0x2fbe039801c97ab 0x192c47e891d1871 0x242c4bc89f10c92 0x207c39288cf04c2) (w 0x101420384030512 0x206441088110fca 0x724bcc4431026 0x7ec4a3873d150e)) (q (w 0x1d4c30f87f8950f 0x1a4432985e9150e 0x187e0fd8be10f46 0x2f64238c4710039) (w 0x7ec3b288430fd2 0x21b423887f08ea7 0x1d4c5f0861f0eda 0x100c62b88cf03f6))) (q (q (w 0x1d02238c4430926 0x100c4678725029a 0x187e40987e5080e 0x1d4e1868be11809) (w 0x1d4c3b2813d0e89 0x4e43ae4a879282 0x2a1a09cc73d0e42 0x4f43a54a87838e)) (q (w 0x7409c8a870eda 0x110c2038403119e 0x300e0e3801c950f 0xa240848c39980a) (w 0x21243f58bdd0ece 0x110c5438851106a 0x50c38c4a878c3e 0x3fc1478c048e33))))) (q (q (q (q (w 0x1fa2628c30d1887 0xdc42484add95ba 0x1a32629c1cd0fe6 0x1e7442a83d30a22) (w 0x26b41d085c1034e 0x144614487bd13e2 0x1fcc4d6850b1451 0xc342158c530a22)) (q (w 0x23f435086530f46 0x1a5c48e869512c2 0xa2458e45118916 0x2b943774a298fd2) (w 0x20f451483710ddf 0x1f943dc81cc95cb 0x2c7624288211022 0x1fa43f88c8b0eb9))) (q (q (w 0x1a5432988fd128e 0x2f4a629c48b0d42 0x1d725e9c8210f72 0xc342888a8f098a) (w 0x1316245869511fa 0xa2413e80910765 0x1fc40848891168a 0x2474262876d0f32)) (q (w 0x194c30485e911fa 0x122c35086950d2e 0xdc437789ac8767 0x1316144814b0ede) (w 0xdc454788ff0911 0xc3426287f30eba 0x121457283b317aa 0x20f4645876e8767)))) (q (q (q (w 0xd3c4f98480898b 0x3142288cb0d093e 0x15bc27146ef838e 0xa3c4f882910c92) (w 0x2e640e387528523 0x2b523a9c01d0512 0xb0423e47999226 0xc4c21548ff857e)) (q (w 0xc340e389f509f6 0xc4e4b088fd0c72 0x192418981cd1091 0x2042489c289128e) (w 0x2fbc3ae49f397de 0x4241868c3895ab 0x20d25d0c4431742 0xd3c21a4c519756))) (q (q (w 0x1e6221acb0d093e 0x1e66324864b0c72 0x1f9263acbef16f9 0x1a45a24c7d97de) (w 0xd3c4e540698212 0x2fbc3ba4c858692 0xa2461a4c8b9042 0x330c3fb4c9b8fca)) (q (w 0x2f4e2a78bd29947 0x740f680831709 0x14cc44e83090602 0x19341a78bf905b2) (w 0x235c2cb8839161a 0x18ec63f43019082 0x17a465885688613 0x1e8c59186910932)))))) (q (q (q (q (q (w 0x1dba299c109061a 0x81400e464d96ee 0x26fa46bc9470d23 0x165c43c49bf955e) (w 0x187c4bc4aaf90ca 0x187c54384708c3f 0x1d4c33e4471890a 0x144430f844308e2)) (q (w 0x11c4514461f890a 0x534509864b123a 0x1ca43f4874504c2 0x110c288861f1082) (w 0x11c65dd8407080a 0x144620184051395 0x9840a680ff0521 0x1fcc438872f0e9a))) (q (q (w 0x187e09e87188523 0x2f843cc8a6711ae 0x14441488ca30512 0xd3c64f8405080e) (w 0x124c1f084430902 0xa465dd8471080a 0x2f4c62b81fb1639 0x11f41a484431026)) (q (w 0x11c6148843507c2 0xc4c2d386e70741 0x1dcc3aa876d0c36 0x244c5d08a870ebe) (w 0x7ec257854f0512 0xf8423e834918ae 0x745b18443086a 0x2412240c29108e2)))) (q (q (q (w 0x11c424083b38766 0x10d42a7844307d6 0x52c51e44718522 0x1fdc427877307ce) (w 0x7ec5d589ea8903 0x124e3f4844318ae 0x1fa441a828915ca 0xd2422184711022)) (q (w 0xa4421a83e108fa 0x326c0ac8a7e88e3 0x144640987e50e4a 0x14422d3cbb51095) (w 0x11c4206811d0766 0x153c22183eb086a 0xa441f0847d0692 0x11c62cb8846886b))) (q (q (w 0x2172288c537198d 0xa243f7467d8b2e 0x144633e85110b2e 0x1fdc43582890a6d) (w 0x327c4e5851110e2 0x128454a83a516fa 0x1ee41f38a3c8a23 0x269c50743e78ec2)) (q (w 0x1206221848108e2 0x144424089cb0601 0xd3c1a488ff0886 0x10d414883e108fa) (w 0x15a42f480bc8603 0x24044fa40bd803a 0x15a41d2821b0856 0x1b9c2df856f0ace))))) (q (q (q (q (w 0x2124144830d0626 0xf9c3f244818fd6 0x721f3c8131022 0x2b843b644818902) (w 0x314c0fd8c568a23 0x110c1f38481197a 0x1a842b780bc8903 0x2eac144848b15ee)) (q (w 0x12043f488351076 0xfac25083e70766 0x11f41a4854f0886 0x103421a829107c2) (w 0x7744df40bd8602 0x24744f885c1034e 0x1a5c25686530bd2 0x122c4f58af70d42))) (q (q (w 0x1a4442541dd8512 0x1e644a381fb18ae 0x1cac14481090286 0x110c41a87eb0ece) (w 0x10341f0847d0692 0xd0c1a781dc8767 0xecc65e8ad50886 0xc0420680bd07ce)) (q (w 0xa4423e854f0886 0x142c01840bd87c2 0x20441b8883c8063 0xa46262886683bb) (w 0xc060a58a25151d 0x1d4205ec0bd1915 0xece4a182870b2e 0xf9e5f087a31731)))) (q (q (q (w 0x301221acca110b9 0x2f740e380ff050e 0x1d9a23ec8490e8e 0x1bac3f58747027a) (w 0x13165f787668903 0x32d2288cb450a21 0x19f65338ca30296 0x11fa375ccc710e1)) (q (w 0x2c3424f834f0b56 0x1d4e15f893c8e33 0x723ccc2050545 0x14cc3b347a39062) (w 0x14ce42488351026 0xb42418cbe104f5 0xd74086810b15d2 0x1db40dd8597061a))) (q (q (w 0x144415787730eaa 0x100c48642d186e2 0x11f623e87ea91af 0x31247fcaab0fc9) (w 0x6ec2178785007a 0x1a5415788fd07ce 0x12045f0848b144e 0x742a7844308fa)) (q (w 0x6ee1f580bd11ae 0xf9e3a987191909 0x20d43a282870925 0x11fc1f381bb0fd2) (w 0x2f41f089c911ae 0x94c2af853287cf 0x165c423801d14aa 0x11dc221884f15da))))))) (q (q (q (w 0xc02217c0bd07ce 0x1f943b080c5007a 0x153c1f587fb0f0a 0x299c1d28252807b) (w 0x23f401e80730a22 0x227c65e848b0d2a 0x7423d844315da 0xf61f380bd085e)) (q (w 0x12642848961173d 0x29544ce8695003a 0x227c56e8c9f0916 0x20d441d89c915da) (w 0x11dc23d8a75007a 0xf605e844307ce 0x1d2c433820511e5 0x231c3f940c58fe2))) (q (q (w 0x14fc2d4875087cf 0x7410288f50546 0x1a8434d865312ae 0x2df41d983710912) (w 0x1c6465a8ca30dd6 0x235c01e84430376 0x1a4450341bb817a 0x1fa441a8745107a)) (q (w 0x2f422188d70376 0x131440941bb807a 0x2f40dd8477085f 0x122c413801c88fb) (w 0x206c392815904c2 0xacc7e5103e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700828045351),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(14,46),(16,116009685147786),(20,1121528814138884321),(23,1753174),(24,896306371543924372040243961903),(30,614091710621416263979179294779),(39,123709286899910),(46,1117024664419352673),(47,123709823328401),(52,27808651527886044909617183),(55,114363102470279),(60,470970237928200221631537325737655631298570),(77,8117414157133615882380),(79,133606435250206),(85,127008023134343),(88,986403230916870298),(90,1117019161760940129),(91,73751411801025943633633427),(93,1094495120403939475),(94,76171292748756839694975035),(98,594281946773291573648602652719),(101,1117019160418656353),(112,9187564039927443488925),(120,623996742093032377856596467912),(121,297137347494716228791800496162),(122,55616380669045303061651592),(126,16644980950),(128,13577348638134156230704),(130,1121529913046425813),(138,14631010459),(139,123709286916303),(142,76171514199766513923891408),(145,12684976266),(152,1139544860976062652),(156,85772108038177),(164,15033565217),(171,139104597410001),(172,74962256181087482048905294),(183,34458075442046894512341010),(184,194621209362531),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(189,299613830707999702000601530415),(192,14905419600110310195234),(193,92918531571846),(194,95117554827398),(195,99515601338502),(199,1013430327111753930),(202,2089335797133173826439968242941962),(203,1324114368224616454),(207,126455112851590),(213,111225787599529900205940815),(216,8892398125847945208020),(221,614091709883532988582043287611),(223,1013430326641533073),(228,10883876259756947619846),(229,1139547611231641815),(230,37782510941170765541015584),(232,11544125578),(233,15704875146),(238,8855419053355559501905),(241,98967926169768),(251,11584825526706122383386),(259,8855473062466562695215),(266,1121520016166199441),(267,16107577488),(268,986402681496641734),(271,1378164161628233746),(275,133052988022930),(276,138548129792047),(282,1121528814138826959),(288,1135043461982617785),(291,986399382491603098),(297,1085494518219423945),(313,136351858401432),(314,9298244509318241714379),(328,856727051368718100774339076155),(349,2974049),(350,14499591248083033849922),(358,133605831172243),(359,12027736546106405347334),(360,258938449668734339507184989293441345287698102929023006),(363,1085484072322039943),(365,119860391796882),(372,126458200121478),(374,1085496717980852429),(376,1085494517682217095),(378,15200585535083281694728),(382,12148105354),(384,29319845736432572427624479),(385,53198934889711963091337350),(386,1049461872842670232),(387,6494033124652764766344),(388,1032515439619671655611281924127),(391,129207314849999),(392,1085494517682217105),(393,8377236837509392865375709563412527),(394,1135020364116910111),(395,12175328513094859710474),(408,8634058125027982229642),(411,2312407645893552182416986398081030),(413,123159127916640),(414,307042076882487431396084695084),(424,9298276039463032750258),(428,9298244509318174605513),(429,13577348635934797013040),(430,12322906976431257542726),(437,8966104026352293486731),(441,76473745663681218024734920),(442,1139547611097038878),(446,29319845736439718850330655),(447,123709085573273),(452,1116958684795641889),(457,1135020365459718175),(458,76473745650166568704188588),(459,132506252378321),(460,9335151509361906786461),(461,66497856824778177679360139),(463,1008923428546789520),(464,14020088509750865256508),(465,8855446083207043825808),(467,2028466291749516060052333485178886),(472,9003105606939157643476),(473,9150620974240502358075),(476,8302003220902327795859),(494,1117024664621293736),(499,1080949679992578107),(500,15828256725347812728861),(502,136905574113449),(520,1085491220019675289),(526,1058466873409249419),(528,74961702814824861489430680),(531,8892375600151817486536),(532,136904701567183),(535,15034073184),(538,136355147202666),(539,136904298864847),(554,123314123386407213708361757),(556,981863889644150815),(567,76473524289237686672859340),(568,126458870571104),(570,136904298963101),(574,614091709883532988582042796091),(576,15033663521),(579,1121528813870096557),(584,309519165923789313519569469472),(589,1687616),(590,37783396411922745173434400),(592,15705358563),(593,16242229475),(594,16242262243),(595,1090000867430719627),(597,4612122900030191558685),(600,130306826453197),(602,129207314809039),(606,70124486732194071539032209),(609,127008761061545),(616,14020088509751939129436),(617,131951059927087),(619,13282196222757367775272),(625,8377239354492949303023205873852442),(626,1085487920612253835),(628,1134986279256449055),(630,132505044304017),(647,702640709861367836),(649,76473708761179823701393615),(650,436899193714614294),(651,13429788193594314162220),(654,689133765377704022),(657,15101141145),(660,1121528812594897041),(663,122407096840666035289055259),(667,309519165923766794971811274812),(668,1121520016971915467),(673,981843547941068830),(675,9298244509318241558704),(677,1085494517749383337),(678,1089984367172116511),(680,139104597278893),(681,2170378777931900061016850704842769),(684,563003284097728541),(696,7600743148397011410975),(697,75264635291046463315312792),(698,1094504467595583690),(699,1121528812259319953),(700,13724918087124272185396),(704,1139544310817661106),(706,129208119345182),(710,1139545409590984885),(712,1139540462862180509),(713,8929206034605582499975),(720,1751966233396035670),(723,8855491120847081283680),(725,1139544311555875029),(727,1121531012893655225),(737,15771574302),(738,1080977167783157791),(739,8523382168583801094294),(740,9335137990317962666160),(742,138552290541615),(746,14351864145614343323654),(747,1035945575932575878),(748,14499438098204019736582),(749,98967590625448),(750,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3023169),(755,3514655),(756,3547451),(757,1292568831210225696),(758,1139539913106366621),(760,1089950282311655455),(761,5050916748228279694518374927654944),(762,8966131047950527881366),(764,3547417),(766,1121523315976560841),(767,3383583),(771,9335174031207529119901),(772,3547423),(773,14499591230488700059682),(774,14647165183078376472610),(775,14794739135668052885538),(776,79169132552223),(777,9664200751),(778,1135039612953878729),(779,50180425894263872336332128754988285986),(780,76473745663672971553325268),(781,155186539809360769894013406616960666820642),(782,76473450461721297466007696),(783,702645109115854879),(784,14430134479),(785,8929215044004330725581),(786,19647258394225192691089440),(788,3481903),(790,3547439),(791,26296350451642499535708185),(792,3219763),(794,4427745561524495081490),(796,3383611),(797,3416379),(800,1139539912234213546),(803,80273610948675),(806,1080992561818869790),(809,3547457),(810,3187043),(811,2028448957264014187361744988487686),(812,1445717610041507888),(813,14647165200672710262850),(814,14942313105852063088706),(815,15052993570294320398402),(816,139104530219189),(817,3318087),(818,1085496717980950733),(819,1085466478256726161),(820,76171292834334579537576138),(821,981870487184056384),(822,80273610948709),(825,129206576603341),(828,80273610948638),(829,127558852591785),(830,136354878717985),(831,85768417058849),(832,3383639),(833,3449175),(836,1139547611231781084),(837,27808651527885493341773846),(838,2434178864865468816020628893401122),(839,1121528814205984976),(840,7583834161),(841,1035908187906162790),(844,129207784521866),(846,1058469621718966472),(847,103915862712458),(849,1089951383434608754),(851,131955220676655),(855,1950160347839463456),(856,8671010170966411698327),(857,3416427),(859,1562807901146923050),(865,1080944184179867760),(867,1044962120431968425),(868,76171182131347190535807180),(869,1103514415427616941),(873,297140974714950986839901093940),(875,1116972981198831736),(876,109415424518951909345550434),(877,127008761307271),(878,69823509818040105039192202),(879,1094495670428213395),(880,7674768884197953249416),(881,1099011915446534354),(882,98968060395688),(884,309514329630138468605683433504),(885,136355549855856),(887,309517351981630540618521763869),(889,94904624852840169098043423),(891,702640711069343775),(893,8966171583096624423118),(898,136353804320784),(908,42041764574133294031844151901581590684),(915,111225344855148633803726895),(924,1117024664487215302),(929,136353804419100),(939,114363102503051),(940,279807093454708262015361998880),(955,130306356682952),(956,1053962173465305226),(958,80273610948666),(960,80273610948672),(961,121509995208909),(963,927821796849270862),(964,11142761224169368928294),(965,1117010367413059752),(966,981864992377716826),(968,1008886590141939808),(969,11806208973589243494429),(971,9298140877039728304144),(972,11806425149670160793647),(973,1103511116020621519),(975,76473745650166570851860680),(977,34155733486838174628380704),(979,1094503917571096746),(981,1134987379708313724),(982,132505849684173),(985,14020088505352482938909),(986,1135026959375114270),(987,309517654212968340240143351840),(988,123159127375905),(989,8855486620551492485288),(990,114859759342597481028821024),(991,127558852665479),(992,1040449725315375251),(994,1139544861915750605),(995,9298239962829606625341),(999,8855419025868774957083),(1031,136353804828750),(1041,136354073329754),(1044,16242229462),(1045,128658297241706),(1048,11585257889863274291250),(1049,138553901891708),(1073,4929219814729612028620997706170518),(1085,13429788191944845393964),(1086,1121529913046376658),(1087,131951059410991),(1088,12322934001327489499206),(1089,14228791499),(1090,13893189833),(1091,16644882646),(1092,1035907085977903135),(1093,2629919),(1094,1040445877025063113),(1095,117269494144196338226946082),(1096,10551947470165694996502),(1097,86447346669357241903620118),(1098,129206509478033),(1099,132505379938449),(1100,13577366650333239771216),(1101,1008859099196284955),(1102,1094503917638443206),(1103,14430077081),(1104,3383599),(1105,1585320400517603359),(1106,1035947767907999771),(1107,1687610),(1108,111234457600773039487164461),(1109,1139531116342124698),(1110,1080943081916342302),(1111,126458467917914),(1112,37781330205425513064038426),(1113,126453501706287),(1114,1058466873409683663),(1115,9150666051479267770566),(1116,122407096840658888262115334),(1117,14228775110),(1118,113813212455110),(1119,16980476117),(1120,116562259992721),(1121,13893156945),(1122,11806425149669892284448),(1124,13960339527),(1125,954876934013632657),(1126,15436791929),(1127,123709890822301),(1128,120410416398475),(1129,123154966519841),(1130,123708951281809),(1132,11806479192865622130736),(1133,133605831139475),(1134,13824901167),(1135,1445688469694529562),(1136,20771479611373918284407259527203119136),(1137,1139543212648366288),(1138,127008023109782),(1139,79168729899039),(1140,1139547611231568050),(1141,3121505),(1142,113253590360095),(1143,3514721),(1144,2892097),(1145,3579078213603831447581),(1146,29319845686888028321480733),(1147,29319845686869884500394006),(1148,3121473),(1149,707150362641645626),(1150,3383643),(1151,927827291655487521),(1152,2842939),(1153,1292566082363932698),(1155,1013431426891784399),(1156,1040449725382910154),(1157,8043708243427744768027),(1158,139103322218696),(1159,11806208973589042167833),(1160,1121516168144322706),(1162,138555109851260),(1163,1139543210634641553),(1164,139103053766856),(1165,2892119),(1166,3416445),(1167,136354475982944),(1168,14315123807345938333762),(1169,16644751418),(1170,16644751390),(1171,16242098240),(1172,1139547611231699122),(1173,1094504467595583658),(1174,3383631),(1175,3579028681705518579744),(1176,3416411),(1177,127008023118031),(1178,8634067138824709456011),(1179,129357461045743320324898842),(1180,16309305557),(1181,309514329630138468605683425297),(1183,990912328639307915),(1184,1134992872366907451),(1185,1035913683047817277),(1186,1089956879381569597),(1187,11806479192865622065184),(1188,133606435250389),(1189,132505111175335),(1190,1139543212648317117),(1191,16242098279),(1192,126454307012635),(1193,16174882992),(1194,1080987069764386960),(1195,3481969),(1196,9335151511563212128460),(1197,1135030266030686301),(1198,129206173802669),(1199,114363102503053),(1200,3383659),(1201,127007553347719),(1202,309519165923789295375412863002),(1203,34156139382775536758947882),(1204,118211460325511),(1205,3121515),(1206,136905573728361),(1207,2028404384168011861222355525255174),(1208,7674768860558251925640),(1209,1855586954687938592),(1210,114363102060679),(1211,132505379922118),(1213,136347495784491),(1214,119861130453138),(1215,132505379938511),(1216,3121467),(1217,129206643695786),(1218,129207784136843),(1219,129207314800838),(1220,1139543212648317098),(1221,1139544862318485724),(1222,1139531116342493384),(1223,123154966773807),(1224,3481963),(1225,32644945066126123295170586),(1226,139104060407989),(1227,133605830647955),(1228,132505044328646),(1229,139102986403949),(1230,1085497268072218825),(1231,123616834470152191827386402),(1232,1040445323644903559),(1233,1058466323049865370),(1234,1139547609688088764),(1236,131951059542065),(1237,1080943079768596527),(1238,14020088508102268911676),(1239,127007553347785),(1240,127008694198473),(1241,8486488680436113498246),(1242,1094495120404332698),(1243,13577366650333239574576),(1244,127008023109834),(1245,968390482010407111),(1246,123709890977992),(1248,1058469622188753101),(1249,702630265642000443),(1250,118211594215559),(1251,995413729243398294),(1252,1810641),(1254,16980254908),(1255,15101255884),(1256,103915929870492),(1257,968389382498336903),(1258,14430101705),(1259,16711950540),(1260,14228750535),(1261,58828167438379),(1262,134702188298408),(1263,114363102093451),(1264,69823804974949733592563880),(1265,14631002247),(1266,4169432588351288246304),(1267,55617266144289887205113992),(1268,13826056343),(1269,3579082717203525926944),(1270,1585329197751205905),(1271,8080601732130087682126),(1272,11806479192865622130720),(1273,119860592590879),(1274,11585037196439035723823),(1275,136355146301483),(1276,118211594494102),(1277,8892393620048891740359),(1278,136355683876942),(1279,9187564043225576104141),(1280,120410617782426),(1281,98416760938634),(1282,10551929440923711389721),(1283,3579082717203458818077),(1284,15101165721),(1285,127007620407462),(1286,1099011915513651410),(1288,8634067138824709456076),(1289,11806479192865420607517),(1290,120960977551387),(1291,13356005721448725102666),(1292,1121528813870252208),(1293,120960977551507),(1294,86441406101644783734988825),(1295,64987548258139110620332170),(1296,1040449725517127830),(1297,689133765377703966),(1299,3579082731498653351962),(1301,1139544860908757149),(1302,1139539913509298381),(1303,123709890978007),(1304,3579028655864109285398),(1305,34156139261156903793066016),(1306,132506655146153),(1307,1585320400450560032),(1308,8855491110951476633678),(1309,990912328505090187),(1311,126450683093025),(1312,119861130453143),(1313,8634058125027915120778),(1314,1139544861982810317),(1315,14832722120),(1316,1589821252104241226),(1317,132506252337354),(1318,7343049349592778218679346689310730),(1319,130306088231117),(1320,1013430876330262673),(1321,1121520017106141391),(1322,1085494518957662409),(1323,282270278151781429998077952006),(1324,1022604971449958754996294475818),(1325,8966176092743230144716),(1326,113813011087441),(1327,1058460275534569670),(1328,132505379922122),(1329,11585118263981107462170),(1330,1418702609883824188),(1331,16644882462),(1332,76473745663680668939780263),(1333,76171514199766512648708300),(1334,1139543210836074669),(1335,136904701657257),(1336,14161641672),(1337,1139544312159985845),(1338,139104396075212),(1339,129206576603275),(1340,136905506963637),(1341,73450914556265487358607560),(1342,8560329705974331457736),(1344,11585483105583132950578),(1345,136905506832565),(1346,1855536378965262368),(1348,9187487472685860585657),(1349,9187564045425673101465),(1350,14362140702),(1352,13577312604388730609711),(1353,1058466873409683661),(1354,9298276039463033012434),(1355,309519165813032273038830600224),(1356,132506923425997),(1357,1085496717041328328),(1358,1040448076048335047),(1359,3514715),(1360,8117553796213143863435),(1361,8707921672962785788108),(1362,130304208887976),(1363,1139544312227045589),(1364,121509928083658),(1366,1134992876326101017),(1367,138555109982332),(1368,11584848044704326213661),(1369,120410483581133),(1370,133605831123122),(1371,118211393175753),(1372,9298244509318241714380),(1373,19647258443765338347929626),(1374,1292583126337929242),(1375,98416425255046),(1376,118211392749703),(1377,4612172457219889520669),(1378,1121523315976626377),(1379,12765709898993713274909),(1380,8486470663288824971398),(1381,544757697290793403921059741836),(1382,1013430327111704779),(1383,657601420891791393),(1384,123708816728209),(1385,9298212975316300472413),(1387,134156726722611),(1388,1094498968963571890),(1389,1094498968963571893),(1390,981868288160776225),(1391,74962293205220158755963087),(1393,9335147004664445804751),(1395,968391031765778567),(1397,127007083511974),(1398,139103053611165),(1399,623988277693590458920372224148),(1400,1094495120403939478),(1401,76171477315286115515269330),(1402,1040455773166624934),(1403,4612208489316651335712),(1404,120410416431258),(1405,37783396411922745173442592),(1406,1121529913448792245),(1407,94909827478717237681414170),(1408,1040449725517127703),(1409,76473561110659443088392348),(1410,1058470172011749515),(1411,9298240006262598221958),(1412,127008761258150),(1413,1135043461982617789),(1414,73450951463264434129682638),(1415,8634058125577939419271),(1416,9187564043226314358990),(1417,63475173277808086433841299),(1418,73148683047312037466767567),(1419,1139534415481405600),(1420,10470252679),(1421,1085491220020125856),(1423,9335174030110903369933),(1424,121510733349021),(1426,5050916748228279694518374927663136),(1427,2150183021712667094620374800023562),(1428,1630414672719790122),(1429,96718677547955175890878481),(1430,16711868620),(1431,1139544862318362829),(1432,1089992620221554834),(1433,1121528813870399654),(1434,127007486189734),(1435,1044962122311319758),(1436,136905574121529),(1437,16711778457),(1438,14631461015),(1439,29319661219429147404877849),(1440,123708951314577),(1441,1139539913106604205),(1442,12765561280206010277919),(1443,1121528814205788361),(1444,1695945),(1445,129207784546474),(1446,15435751482),(1447,13825605679),(1448,139104932921525),(1449,7674773372952831393839),(1450,123159127523375),(1451,113260167282715),(1452,131951865233435),(1453,1585335794820972573),(1454,129207314800794),(1455,1687696),(1456,235851754471456),(1457,13824950319),(1458,1089970077414260850),(1459,98967590600762),(1460,98967590600734),(1461,98967590600768),(1462,9298244509318241452204),(1463,128105185681579),(1464,86447051503457458941984800),(1465,1094503917571063974),(1466,1094503917638443174),(1468,1085495068646342832),(1469,1008926173768163386),(1470,136354878570574),(1471,224308023312483),(1472,91284746525813397331984424),(1473,73450730012249808406995078),(1475,1139547611231781052),(1476,2957607),(1477,127008760971369),(1478,1139540462124204220),(1479,990912328102027403),(1480,12987016787981905813536),(1481,1085466478122246174),(1482,134705611301043),(1483,9298244509318174744777),(1484,128649974636591),(1485,1121528814205984944),(1486,111610900471954),(1487,13355929156955920621615),(1489,86446239810629487265308694),(1490,133606435250377),(1491,8966099522201434030248),(1492,65894353330339971014918343),(1494,1080992560945946667),(1495,1121523863249158325),(1496,129207314800841),(1497,34458075464564892649193495),(1499,1058472370632253579),(1500,9298244509318241714317),(1501,123709890945181),(1502,124806650757288),(1503,98967590600871),(1504,128658296430698),(1505,1012654900665982928595003260938),(1506,1044962121572728967),(1507,1121520012408012934),(1508,1657454962584387632),(1509,133606165790750),(1510,127001244287006),(1511,136904432885932),(1512,1094495120404078731),(1514,128657893703713),(1515,927840490828922958),(1516,981870484633411611),(1517,1139547611231748280),(1518,8265123242997524987979),(1519,1008905284121591904),(1520,85768014356507),(1521,117657945194519),(1522,1035926881885814886),(1523,128652524994607),(1524,126458468679770),(1525,1053921481601703979),(1526,133050571571247),(1527,647199),(1528,1085495067438088337),(1529,1094502817254269082),(1530,1008919572671488031),(1531,11806425149670160719904),(1533,1621361843598065703),(1534,41875225666782005104206695762565955729),(1535,9187519004480322003148),(1536,109412398870107956040917039),(1537,7181131819),(1539,1117010364996116511),(1540,1080947480969617441),(1541,83569393541151),(1542,83569393803297),(1543,122408351372412926619615298),(1544,123315045737123898500644930),(1545,1585329197751541792),(1546,1116976276310319127),(1547,1094503917571096749),(1548,120410416038027),(1549,1058466873409659027),(1550,1085496717511090321),(1551,120410483581067),(1552,117570471193471488694116358),(1553,1121530463808970936),(1554,86445796863649464919375904),(1555,1080949682677350433),(1556,9298086840441269624910),(1557,1085496717511073962),(1558,123705595469969),(1559,981897974504611871),(1560,138553901154391),(1561,136355549724784),(1562,940910601039015841510602686524),(1563,8966135553199758000274),(1564,32342160285469145028845594),(1565,136905372737745),(1566,1058470171944542346),(1567,76473745663672969002844328),(1568,1035941170838364191),(1569,37782326473734976247775261),(1570,127007485648977),(1571,1139534415548350624),(1572,139102986346675),(1573,1121528813467697312),(1574,8117526762517664342156),(1575,1139547611231649980),(1576,123159932780577),(1578,8523418197380820164758),(1579,132505983910064),(1580,1135026961186545691),(1581,1085494518219399313),(1582,16616688732437931716369072554770653190),(1583,74961924175755945094799512),(1584,16644882490),(1585,1117015866649149592),(1586,9335174032310597722319),(1587,124808999395466),(1588,16242229369),(1589,16644980966),(1590,136349106462736),(1591,14942159963120948469778),(1592,8597223194671103729866),(1593,1139544311153205436),(1594,136354878570527),(1595,136353804320815),(1596,1139543212648169648),(1597,136355683368976),(1598,13824950303),(1600,9150666051479267893455),(1601,1135035757279698987),(1603,136355548913776),(1604,8670987648569691422859),(1606,131956831314032),(1607,133056343687246),(1608,74961665925842512922214550),(1609,127008023150799),(1610,1117010369156866079),(1611,8670987639219748421766),(1612,14362239006),(1614,131956832125040),(1617,16644882496),(1618,16242098206),(1619,1080943082922958879),(1620,1094495670428688586),(1621,136347495555103),(1622,136353267253279),(1625,113259361812511),(1627,119857236893723),(1629,114363102224523),(1630,10201341985),(1631,83569393745953),(1632,4612208489316584226848),(1634,986399382491603083),(1636,138553901154425),(1637,36574175444396339576037408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f403982d10521 0x30342458695125a 0x745b1844307d6 0x110c21182eb02b2) (w 0x11dc01e889f07c2 0x11f405e81bb08f6 0x23f45a28a6682b3 0x12244e38695074a)) (q (w 0x2df402e837101b2 0x110c2118ba50dd6 0x11f40ac889f07c2 0x6ec23d8477007a) (w 0x9843d14159817a 0x20f444f8add0e52 0x204442087e9106a 0x6ec23b847b02b2))) (q (q (w 0xf605e8443007a 0x1d1c5ee80ff1871 0x315a0acc4051092 0x24a411c829f03d6) (w 0x15ec581868f0942 0x11fc1a78349017a 0x6ee01e840507c2 0x17a4189890b04f9)) (q (w 0xa460e386a10d2a 0x122447f83711811 0xa4406242d18916 0x20c456b842c818b) (w 0x23f435085e917c2 0x31400e42918d2a 0x56420681bb05a2 0x15ec1f08b030502)))) (q (q (q (w 0x110c05e803d080a 0x11fc1a48c56818b 0x1d140a789eb03f6 0x2c0c14088350886) (w 0x101405e857b07c2 0x1fa401e840d0e52 0x564348883c82b3 0x110c0acc7e913d6)) (q (w 0x15ec1f08b030502 0x1ca43a2814f017a 0x10140628835081a 0x102405e8aed007a) (w 0xfa431f40c5807a 0x70411c827d0ad6 0x139c282895d17be 0x3fc140857b11c6))) (q (q (w 0xb2c26682f48377 0x267c06f865f06de 0x6ec42582a7054a 0x17ec08f80ad015e) (w 0x3fc0a684e30c92 0x1cac3a388470fd6 0x2114400878f1026 0xa04206857b080a)) (q (w 0xe940348374815b 0x2ef40e082390ad6 0x139c280850512ba 0x1a6140857b11c6) (w 0x2b4034829105a1 0x1a6140840d0af6 0x1d140a7828102b1 0x1a441a840d0e52))))) (q (q (q (q (w 0xcd41a4834f0686 0x15ec1f08b0308fe 0x110c05e80c50e32 0x1024576803d080a) (w 0x1cda01ec0bd007a 0x4e430f871b029a 0x2b647c8bf680d3 0x2142057c96b1359)) (q (w 0x2b44d640bd8b4e 0x1cdc0a886f8815b 0x37e1c4884e818b 0x30fa07fc5430ed9) (w 0xf44534139977a 0x31637b80c4807b 0x1f0a0a6c0610f85 0x14e41b1414f80e6))) (q (q (w 0x114462141518716 0x6ee13a836282b3 0x1f5c3b5862f0e91 0xe442a08aa28523) (w 0xa46148872c8597 0x3ca168c0610039 0xbae29f853d03be 0x49a17ac2970b7d)) (q (w 0xd8c588431380a2 0xa41c884a504ea 0xdbe26c840513ae 0xdbc4eb8391163d) (w 0xdbc202882886df 0xe26324894686df 0xe4621b8a53092d 0x2fb21f4ca1d0fb9)))) (q (q (q (w 0x17fc1f4873102c6 0xe4409b87c30c92 0x1d3c3b88405105e 0x108e5fb801c87d3) (w 0x21bc3fa894507d2 0xdbe1c8813706de 0xdbc0b082d10e25 0x1dc42a687710722)) (q (w 0x53c40e436f803a 0xdbc0a68c7a8723 0x239440e414d8ee2 0x1cc46a881c87d3) (w 0x10dc16e881c886f 0x1dc40a687c300e6 0x5361b78c6b01fa 0xdbe03989331039))) (q (q (w 0x10de3e1877118d6 0x20741b183451659 0x21bc2a4843700e6 0x1fd43e18771040a) (w 0x11f610287f4886f 0xd8c4b183270d45 0x122606b86a288ff 0x1222249c44b11e9)) (q (w 0x52c3b8448981b2 0x1fd40a6884d098b 0x1f0c5f8854c899b 0xd3c09744e38ee2) (w 0x107c16280e906a6 0x1cc1b0881c86a7 0xbe41ac84c109fa 0x1d3c44b868f06a6)))))) (q (q (q (q (q (w 0x90c2c582450ab2 0x99c5a88c2310ee 0x7ec107821116ca 0x53442684d909c6) (w 0x3f441487c30fea 0x2541f843538ee2 0xbac0c082ef18de 0x279429e81ad03be)) (q (w 0xea41f842ef845e 0x198c32e8c6f059e 0xe9c1f842cf80da 0xd9423f82c7107e) (w 0x60412e8731019a 0xddc16786ad1152 0x1b403382ef06f2 0xaa41538135045e))) (q (q (w 0x194c304868112ae 0x215c35086950d36 0x16643fa87a11012 0x1dc4039881d08fa) (w 0x21343e180c1099a 0x25432b4361829a 0x232440e409587a2 0x40c23f883e8753)) (q (w 0x68c0fc41038116 0xa640c0827707a3 0x190c3558c111152 0x142ec85e118de) (w 0xa9c117811b0206 0x194c31689570552 0xea41f886870d0a 0x4d40368067012a)))) (q (q (q (w 0x1fd43d0880910ae 0x1cc40e847d0b32 0xde424587c30182 0x1dc41b0848f06ee) (w 0x160a6884d099a 0x71c41f85150531 0x3342dc887b08fe 0x68c398853b03f2)) (q (w 0x22a40c0825d035a 0xb3c32286ad0d7e 0x16643d0880910ae 0x122c0608073103a) (w 0xd84247837706f2 0x1a0c0a6884d0ee2 0x181431489570c06 0x192415382a9045e))) (q (q (w 0x1f0c23e80050bfe 0xa9a002c7f5099a 0x1a044ab82a905de 0x1a8434a869b0ca6) (w 0x141b4848f1462 0x16641a9886f08fa 0x215c417894f1052 0x53442687a11012)) (q (w 0x133406087c30fea 0x2cb464040058ee2 0x12244dc8329094a 0x1f0c3b88073103a) (w 0x2545968c6a812b 0x2074002838f0706 0x2563b887c300e6 0xd92081c2850fb9))))) (q (q (q (q (w 0x1f0c039881d07ee 0x17c404a80050ee2 0x31a2002c7c30ee2 0x30c417826311ca) (w 0x182c2ea86370192 0x1e8440488570bba 0x40c3fa4095800a 0x262454584a28207)) (q (w 0x251c0e3887710d2 0x1f740e087c30fea 0x97c39881f910ea 0x18b43e1825d0346) (w 0x46e3fa86530552 0x28c40d1cc210fb9 0x40c08d80950bba 0x1b40398067103a))) (q (q (w 0x215c15482a7045e 0x1f0c3fa87a11012 0x213424786a10ca6 0x13645f84277829a) (w 0x20a214cc8e501fa 0x7ec0028299086e 0x1f0c1018713071e 0xf0451042998fea)) (q (w 0x9dc14c854c859f 0x149459642778f86 0x17740d1813485df 0x1b4033811b012a) (w 0x27ac154822f0206 0x1a8432986090532 0x1e8440488570916 0x1f0c3fa814d109a)))) (q (q (q (w 0x12945ff40958722 0x251c43b85190a4a 0x1a3c61183e30fba 0x40e3fa82a904ae) (w 0xda4081893301f9 0x40e3b8839104ee 0x31ac41482ef0ba1 0x21dc4a387dc8237)) (q (w 0xa9c14081030236 0x1dc404a84430fea 0x296425b81f88207 0x28ec61e8869038e) (w 0x218425188a10f86 0x20fc3ee82890fba 0x1fd40a6884d0892 0xcdc21841a38886))) (q (q (w 0x1b403383630616 0x17fc22288910212 0x26545b2433791fa 0xbbc536854509ce) (w 0x31ac0d188770236 0x2d9208dc4431052 0x149c5a884a514de 0x68e34784d90a32)) (q (w 0x2d92177c36f0f85 0x15bc611826704d6 0x21dc3ee82890b7a 0x28640d1850903da) (w 0x46c17780fd0d1e 0x40c324864b123a 0xe4413b83690fea 0xe4414c8771012a))))))) (q (q (q (q (q (q (w 0x9a425e40958ee2 0x1dc2081c19909ba 0x7b450c411b829e 0x1abc611414f8d1e) (w 0x25fc24783e30d42 0x251c43d41a386d2 0x1b043ee81ed838e 0x185c17585e30572)) (q (w 0x14f411781ad03be 0x18b44ab82a9054e 0x123c350869b0ca6 0x21343d0885713ca) (w 0x21bc23e87f5029a 0x3ca13bc7c3012a 0x266c29d41ad835a 0x192415481ad0533))) (q (q (w 0x11f43fa87a11142 0x12bc3e1809510de 0x14ec0d080f28573 0x17442c4850916ca) (w 0x1f0c23e87a10b9e 0xa62175c875095e 0x71c30b81f9034a 0x215c17585ed10d2)) (q (w 0x12bc3e1847d0f42 0xde415c82998fba 0x53442684af04ee 0x2514140809510de) (w 0xa2443b8283050a 0xae622187f50fba 0x2cd2175c3d10c2d 0x147c5b282c50332)))) (q (q (q (w 0x173c2e885890b0e 0xbac0e388690bda 0x1b3c329862d0552 0x1e8442b84430572) (w 0xdc440e87c308fa 0x53442684af04ee 0x2514140809510de 0xa2443b8283050a)) (q (w 0xae643a87f50fba 0x1af4398825d0c19 0x14ec57681ed0836 0xaa40d682eb0532) (w 0x1a6c329862d12ae 0x21dc15c848b0d42 0x251414482850506 0x1e8442b82810fba))) (q (q (w 0x21d43e1847d0fea 0x12bc13b837706f2 0x254437814d109a 0x1114192883e835b) (w 0x20242db833d0a0a 0x141214cc50910d2 0x21dc0e6883f064a 0x53442685090532)) (q (w 0x254437847d0fea 0x1f0c0e388690382 0x2d442f68b648533 0x73447988770e9e) (w 0x3cc0d084b5107e 0x21a414c853b0996 0x11f43fa87a1038e 0xde41b488750f86))))) (q (q (q (q (w 0x213413b8371103a 0x110c04a886f029a 0x24c00d8a5681e7 0x9f413c86250072) (w 0x27ac3d0880901e6 0x18e423e814d109a 0x2fdc32789570c92 0x1f0c04a886f0fea)) (q (w 0x24c00d81c881e7 0x9e43128b810072 0x2c5441f403984fa 0xaf41f583cf088a) (w 0x135c35486ab0b42 0x71c14c88690a76 0x215c079817f0072 0xddc1bc87a11012))) (q (q (w 0x110c13b8371103a 0x11f40a6884d13d6 0x255c32486391142 0x21bc3fa8bf70c9e) (w 0xe2079c7c3012a 0x2024079817d0386 0x18e4450847d0f42 0x21bc3fa8bf70c92)) (q (w 0x6b43ee87c3012a 0xdc41f44039895e 0xe42d18ccb01fa 0x143fa814d109a) (w 0x163e1809510de 0x2cb43e1838317d9 0xe60028c6b1052 0x21dc19b89730ba1)))) (q (q (q (w 0x21a441f88e10602 0xc2c1a283430632 0x1843898363112a 0x215c3ee87710072) (w 0x53442687a11012 0x254437847d0fea 0x2cb4430859f0f86 0x160028c6b1052)) (q (w 0x30c071808d0269 0x1408d881c8073 0x53442687f5098a 0x23623b8c46800b) (w 0x25609780ed0101 0x2432079c29717ed 0x1124215411b935e 0x5f60a08720829b))) (q (q (w 0x1f220bfc38b029d 0x7bc04441ad8212 0x136401441c983d6 0x7365a38a9a8053) (w 0x277c026ccbb0099 0x264c00e41ef864e 0x2cb458782e884ef 0x12c1aa429986ca)) (q (w 0x136453e42b98086 0xbbe2938590857b 0x2a8a180c5191719 0x130219bc5010682) (w 0x281219eca7d05ee 0x4f43a043538286 0xdbe1f7813486c3 0xe4629188cf0821)))))) (q (q (q (q (q (w 0x49a1d4c4490915 0x8f45d743cf8166 0xd9418c8a9c847b 0x1e7a1e8c8c106c6) (w 0x119416182c1061e 0x17c20b890c87d3 0xfde1b8848e87df 0xe421cac18d0729)) (q (w 0x8cc4b7439182be 0x38c0d4801703b6 0x5e07282a90072 0xd8c1b282f9148d) (w 0x10e45ce843c8073 0x6a609e879281c7 0x1b0a00bc0170549 0x29420edc0d701b2))) (q (q (w 0x1d42119c417148e 0x2d02208c7f7027a 0x4243ed42338466 0x302c3f54437907a) (w 0x11fe10281f888fb 0x1c9a0e6c51b0399 0xc9464444898bca 0x13161a086e0897b)) (q (w 0x1472244c48917ed 0x161c4ec44cd81a2 0x23044d744d78b6a 0x139e4e48c5689c7) (w 0x1cac3b3814308f9 0x23e41d0447d997a 0x8144db4511854e 0x14ce2ce80048a3b)))) (q (q (q (w 0x36a29fcad113ad 0x2a422a1cb2d1676 0x15363f5884b017a 0x6f45a941ab8356) (w 0x1fcc3e382a6837b 0x162e3da87668b13 0x1f9440882050a21 0x164640d88211026)) (q (w 0x168609b807f0291 0x14e00380530605 0x214440986ef0e8d 0x256c3e988351092) (w 0x3ec1b78ac68607 0x19321b7c8fd0bfe 0x24742e0836f013e 0x114429986490c96))) (q (q (w 0x103c1cb85448b4f 0x170426c87670a12 0x1dac14b85a7164a 0xdbc48e87730eba) (w 0x16642cf86490c96 0x1b2c5b645a788a2 0x108c3b784d91846 0xa9c0fd8533013e)) (q (w 0x183c211879c813f 0x15bc2bc8c230da2 0x17040f083d7095a 0x48408f82f50f7a) (w 0x3ec1b785fb0dce 0x16dc2cc859d013e 0xa9c0d3825708a2 0x1a3204fca13052e))))) (q (q (q (q (w 0x1ef40fe85a987ae 0x1b9c00e811f05ea 0x1e9407d836f0bf6 0x167404f877310b2) (w 0xa9c0d384510b32 0x16a204fca13052e 0xbd43de85c103c2 0x17ec3738121023e)) (q (w 0x1dac42980fb06de 0xa9c0d3809f0f2a 0x167c2ce82971426 0x1f2204fc4510b32) (w 0x15d40e0830b02b2 0xac07241599256 0x95c1368721018e 0x1fc428587f31846))) (q (q (w 0x1b4c368860f02b2 0x8dc284856f0af2 0x16fc0f0833f07ae 0x1144090811f0b82) (w 0x1fb43f1877f0fee 0xa3c3e4402b81f6 0x17dc2fd86e70056 0x27c3ae87ef06de)) (q (w 0x167c2ce85330b4e 0xb6c096402b8b32 0xec41ef83bd07b6 0xdf204fc49f141a) (w 0x14fc37f40e58892 0x1ebc2cc87f700c2 0x1d743e480e50fd6 0x289a08fc02b0e7a)))) (q (q (q (w 0x30ec0a741218266 0x12ec57e8bbc8267 0x9520accbcf0332 0x88c54181e1967a) (w 0x7862b281e0846f 0x4bc09289c913bd 0x36c02b80e901ce 0x257c09640578efa)) (q (w 0x27420f88cf022e 0xb1402b80cd0132 0x131c01189e905f2 0x150a04cc56b0afa) (w 0x131c01189e900ae 0x15e2708099044a 0x39e12a85610b69 0x2e9c27081e100ae))) (q (q (w 0x5645e782370542 0x1bf429f87d280af 0x26414080611982 0x2cf42b5856f0b5a) (w 0x7412a875b084a 0x167c3eb853307d6 0x237204cc5990fbe 0x14ec36289610db2)) (q (w 0x7426584b9040a 0x1f6c285824f01ce 0x1f7c04c85611846 0x127c3ec84990b32) (w 0x2662cf87d70a66 0x258400b803b09ed 0x1a5432986090bf2 0x1dec224848b0d42)))))))) (q (q (q (q (q (q (q (w 0x39e38f87d50f96 0x1f4c00e853f11cd 0x2f8c12b850b01ce 0x127c3ec809904da) (w 0x16643ef84990a66 0x1f5c015873b0eb6 0x39e1f5811f0b3e 0x194c30485f9002d)) (q (w 0x123447b86a1020e 0x4cc1b487d30892 0x1f543e5877b029e 0x39c3ed40178e3e) (w 0x95c1368be3002e 0x15c3ad811f0132 0xac39d85990fbe 0x10942db859f0fae))) (q (q (w 0x92c00bc3eb0a66 0x16d42be88ba80af 0x14cc2cc87df11ba 0x12ec25f8057003a) (w 0x5e2cf87d7002e 0x15e133857f1845 0x1f4c37e82030345 0x2d9c0a78133071e)) (q (w 0x28d400e8b1100ae 0x1f6428485028133 0x1a6c4ab84910a7a 0x4841f840e78916) (w 0x39c1bb8379074e 0xbac03680670382 0x194c31686810552 0x27ac35086950526)))) (q (q (q (w 0x1f543bd84490916 0x7410284c1058e 0x16643ef80990fb6 0xfac299859f0fae) (w 0x1f4c10a88e681cf 0x16643ef875b01ce 0x7545b340e7803a 0x7446e80e714de)) (q (w 0x1f7c53c859f0fae 0x1f4a073c5330b32 0x18437e82150752 0x1f7c29d86cd11de) (w 0x3a63ed82050b32 0x794162857d013d 0x305c281831b03ce 0x27e284850b0fb2))) (q (q (w 0x1d6c04f80e90039 0x132c1f580990fb6 0x39c2708b6709be 0x1f7c53c859f0fae) (w 0x229c29984250b32 0x47c015873b002e 0xfc41648316802f 0x15e432f85bd09e6)) (q (w 0x2d14218844d089e 0x19c436a8003075e 0x69c0eb85e302de 0x19244f88947121e) (w 0x17fc498891d0d06 0x31c50286010c06 0xa2408485990b3a 0x27e20c872c8133))))) (q (q (q (q (w 0xfac443827d0132 0x42442988030f2a 0x1fbc14480e5108e 0x18c431b40998b3e) (w 0x69c1158263043e 0x28144f889470192 0x18e42f386491122 0x16642ce80990c7e)) (q (w 0x2662cf87ef0212 0x18fc2f38a05013d 0x211c084809904f6 0xa241f5888701ca) (w 0x167c3b5859f0fde 0x45c037869c8133 0x27e051817480df 0x167c5f4809910c9))) (q (q (w 0x39e45e83668133 0xb12074c2d10e29 0x155c1d0410781ce 0xf0c06b83fa823f) (w 0x15c43b0412185ba 0x56606c8ac0824b 0x2b641df8c550941 0x69e45584808347)) (q (w 0x1cf43ae813b0dfd 0x344511413b818a 0x7562bd85668383 0x26ca0ebc2c308dd) (w 0x84408141e18012 0x79e49f89348207 0x8ca11bc93f1541 0x624029416382c6)))) (q (q (q (w 0x98e2a7894e80a7 0x2b7a164cc2716e1 0x5b459342f58716 0xcfe16084e2862f) (w 0x7b21b7c8631441 0x12b403c41d983b2 0x32e2d180ca80f3 0xdba0f6c38b0595)) (q (w 0xd3c5c342cb85ba 0x23044b4434f8b9e 0x22143bb836286df 0xe9e06387288743) (w 0x1c221d7ca8d0ed5 0x192424782a70406 0xf5e31f863911de 0x1c3c424893b1075))) (q (q (w 0x27aa1edc9f510da 0x1bf43e882030892 0xf5c1ed87d30fc2 0x167c04c87d687af) (w 0x113e03987b887b7 0x1d9a228ccbf0fa5 0x2dbc2a2446f8916 0x2d2c28d83370a92)) (q (w 0x454020812e866f 0x2bbc09444918232 0x138e03985908983 0x1d6c3ba86e90eb9) (w 0x4243e644f38eca 0x1b9227bc7611022 0x24a4627868903e2 0x4dc09584808a07)))))) (q (q (q (q (q (w 0x37e06f87f68aaf 0x15c662781f10d11 0x1d743b7820d0df1 0x1124410420d89e6) (w 0x33e06780a889e7 0x250439d82970fc1 0x15e62c18a2a852f 0x2042248c4910251)) (q (w 0xd243c144f389e6 0x10fc59884408b23 0x16a614487b68b4f 0x14062808aa50a0d) (w 0x1412283c3271989 0x7ec27341238246 0xf844e484268b73 0xdae195836a884f))) (q (q (w 0x1486290895d170d 0x15aa2f2c3710fb5 0x17b62c18c4914e2 0x1b945de8ab50589) (w 0xdb460845ed8bda 0xc5a1b6c48b091e 0x1dca001c16f0006 0xa8a18bc71b04c2)) (q (w 0x1bb4329895706b6 0x260413e42a38de2 0x2b444e7435b8b82 0x484250856c8be3) (w 0x299a2fbc2250786 0x17e620283fd1926 0xb742fdc9c906c9 0xf2301c40514ce)))) (q (q (q (w 0x1d6a301c603145e 0x1cdc186850b1586 0x243446787650eea 0x182e5e58415137a) (w 0x4dc062823300d1 0x1d943ba87370056 0x26c44de890d119e 0x24943ae860b0ec2)) (q (w 0x1dbc3018763075e 0x8ce26c8426818b 0x101465240c5818a 0x16543b940c5818a) (w 0x24942fc803c8c07 0x26f406286030ee2 0x17e620c8068818b 0x314305c405075d))) (q (q (w 0x1cea062c0c514ce 0x2f643e880fb17c2 0x183e293899c81f7 0x185e3a082870fc9) (w 0x1d3230fc1c71031 0x14f209ec76f027a 0x4943f2453d840a 0x18c64da803c824b)) (q (w 0x2d3a31bc0091705 0xd2c50c46439176 0xb0c0e646459736 0x195e24f8996839b) (w 0x6a2331cbef101d 0x31ca0d4c28711be 0x242401e467188f2 0x14942e884690686))))) (q (q (q (q (w 0x1a06499803c88d3 0x173c34083bf04a5 0x131c4a58bbd0b06 0xb6426d8a550c1e) (w 0x94e4e68469058a 0x114219bc665066d 0xb12228c2a911b2 0x9f2187c30f1762)) (q (w 0x105c4de446994ca 0x2cec4eb8572882f 0x117c4eb44db8af6 0x1c440a3876e88bf) (w 0xe440be460f8fe6 0xe4437a417d8dfe 0x5f60be8143028e 0x1a164a48ba50589))) (q (q (w 0x123a343c2d10dfd 0x1fac23e84fb0576 0xda41c6830b038e 0x258c1b387c9003a) (w 0xb840ce84c90932 0x1fc43ae86871342 0x1fbc0ce82e116e6 0x1e043f389270b3e)) (q (w 0x2c6459088b48577 0x1a1e1608b5d0776 0x1dca218c1090861 0x2cea346c7330286) (w 0x8ec11c8c490262 0xd3e2bd834e8263 0x16442e5834b149d 0x4c41138b3b0af6)))) (q (q (q (w 0x268432141318012 0x16d41d884a10972 0xc64161826d003a 0xf6c01746438636) (w 0xb40e482a087b7 0xf6c09b88d30aae 0x278c32185610db6 0xaec1b18319068e)) (q (w 0x88c09880070012 0x726068826d04aa 0x1efc27081f50015 0xaec1eb83db0502) (w 0x74c0a4801d0012 0x2a5c5d643d7800e 0x2d342658c311162 0x15942b186db0b6a))) (q (q (w 0xf5c058843901ee 0x4c410d801d005e 0xda406882550446 0x26a410b826d0292) (w 0x85e00380090576 0x7442da81890f75 0x1a642828575172a 0x25fc1a6834b042e)) (q (w 0x1c0e483830682 0xafc13680d104aa 0xc6c34c41c98586 0xd1c2ab83da842f) (w 0x1b6c275838106c6 0xf5e4f182bf094a 0xf5c18d898306c5 0x8ec11c81d10b6a))))))) (q (q (q (q (q (q (w 0x89c311818b031a 0x4c400380090392 0x2cec13680d104aa 0x4c42c88b3a8263) (w 0x940738b3a8263 0x238443240258262 0x200c42988470fae 0x3274415859f0263)) (q (w 0x3084502418b805e 0x243c62e8a04831b 0x21543ce87db0ede 0x1efa0e4c72f100e) (w 0x634447422789b2 0x1ea43ba8735101a 0x6364f8828310b6 0x139c4a989a5083d))) (q (q (w 0x6345a6423b804a 0xa040e482270476 0xa940fd81ff03fa 0xaec00a88c50552) (w 0x7401780070012 0x31144f24015804a 0x63610287bf0996 0x7400380090576)) (q (w 0x172c4ab8bc88393 0x2f6c22186050996 0x2641be88910af6 0xc1211dc53317d2) (w 0x22ca182cbdb07d2 0x62c25a86871182 0x8140e4823b060a 0x1c00482bb0a6a)))) (q (q (q (w 0x74012859f0a66 0x8ee01780c7090a 0x1c19882e101cd 0x6741708b7305c2) (w 0x15aa182c02f0a66 0x39c16283bb0afa 0x1efc26f82e1049e 0x212c59f872e849f)) (q (w 0x2f451943d78ede 0xa041eb82050392 0x1f403d80f703ea 0x27244aa847d087a) (w 0xfa429689d70826 0xb141dd8a830016 0x9c15d802f06d2 0x24472896301ce))) (q (q (w 0x743df84e109be 0xb840ce8b7303a6 0x9e1278227000e 0xb8401389870949) (w 0xb2c2c940278db6 0x1b6c0ce800718ce 0x9e1138027060a 0x291c24b813707b5)) (q (w 0x45c1b18027082a 0x1b8a03dc57d0af6 0xf1c03d802700de 0x2242037c40f0012) (w 0x20a203dc9f11116 0x1014037807d804e 0x8544a1829080df 0x117c030870d00be))))) (q (q (q (q (w 0x20ac3eb801d038e 0x726017859f075e 0xaec0378027096a 0x74e0038009080a) (w 0x14cc0e486870d39 0xaec01381d3070a 0x1bc01780070012 0x2acc16b406f880a)) (q (w 0x1284082807c8393 0x9c1b183250392 0xb0c53a829880fb 0x1f41ed8b49083e) (w 0x1bc013802508fa 0xe04596407d82b2 0x211a0e4c07d020b 0x182400a41d38b3e))) (q (q (w 0x9423e86a10ca6 0x74c247806f0392 0xbc03e8369004e 0x1bc0e4802508fa) (w 0x15043448864802b 0x1c342b985b51656 0x2d34299859f0afa 0x74c24786a10ca6)) (q (w 0x11f44bf801504ae 0xaec0178025003a 0x1f41b4838f0392 0x1bc0138009000e) (w 0x1f601388b2802b 0xb7c00a806f12a9 0x1f603e859f005e 0x164c59688c10431)))) (q (q (q (w 0x1f406c82df15ce 0x2fa203ec0271052 0x21940c583a9096a 0x122c1b484430ae2) (w 0x19445f288ef091e 0x327401788c50b3e 0x99c013801500de 0x56412b807d04d6)) (q (w 0x1f5c11d876a80fb 0x3274017859f0e5a 0x1bc0138159004a 0x209200ac07d002a) (w 0x5442381590b3e 0x56013801d00de 0x1c00a81590575 0x103401240158012))) (q (q (w 0x56037801508fa 0x1fca012c26513cd 0x9e3f586ff13da 0x274a037c20513c9) (w 0x101c034407d81b2 0x58c09d418b8902 0x1320e4c0690902 0x1364ef831d00aa)) (q (w 0x27c202ac37f092d 0x2ef459941d391e2 0x272434041f5977e 0x89e1c087568433) (w 0x191c00988e10f01 0x8ee3d586c30cda 0x30da083c2dd020d 0x12f461e424f8446)))))) (q (q (q (q (q (w 0x6e60dc86c684cb 0x1cca148c4870541 0x324c39684050b2e 0x1c7214cc72507fa) (w 0xa6614c871b00e6 0x193c2de89570201 0x296a080c2a70546 0x12151c49f0cca)) (q (w 0x111c49042cb96e6 0xd3c00242d7888a 0xc1656c800485c3 0x10f2184c3090009) (w 0x15b4002434f88c2 0xe16586800486ff 0x1a221ebc8e90009 0x18dc002441f807a))) (q (q (w 0x139e2fc848089c3 0x249401785990821 0x120403484e7080e 0xd861b087e48823) (w 0x31629180c500bd 0x139e37c81430de9 0x139c0aa81470e35 0x139e0848a6282ab)) (q (w 0x15ac3b5821b0955 0x2174364879b0946 0x1f5c161885f12ca 0xb041da898d10ca) (w 0x63c42342c1864e 0x175c27283270582 0x63e00e8327000e 0x63c160c8c106c5)))) (q (q (q (w 0x63e40b83270e92 0x12272c49f14f1 0x88c00243bf877e 0x13ae2bf80048447) (w 0x12291c5830009 0x159c002452d8ad2 0x15062b580048a67 0x163a24fc49f0009)) (q (w 0x153c25245658a9e 0x15862b08004894b 0xf2a2afc55f0009 0x15ec00243cb8a9e) (w 0xede1db80048acf 0x121ddc3bb0009 0x153c1e443bd877a 0xf362a783cc8793))) (q (q (w 0x121e2c3c50009 0x158c00243c38786 0x15a62be80048ac7 0x249a112c2250009) (w 0x153c253456b8a9e 0x15b64da8004894f 0x12251c54f0945 0x1a240024573952a)) (q (w 0x15f654180048af7 0x122bfcaa70009 0x2bcc00241d783ae 0x163e2d580048b07) (w 0x122c8c89d0009 0x15d40024593956a 0x72e0e580048aeb 0x121d8c3b10009))))) (q (q (q (q (w 0x252400245ab9272 0x18de36f80048c47 0x12321cadb0009 0x24a400246698cd2) (w 0xd461a880048cdb 0x12340ca7b0009 0x2f6c0024687970e 0x1a765e880048d13)) (q (w 0x12351cbf30009 0x313c00246a995e2 0x181e30380048d57 0x12356ca730009) (w 0x29e400246618cc2 0x1afe61b80048d5f 0x3f2363c7a70009 0x153c41440fd8a9e))) (q (q (w 0x1b2e60b80048d93 0x323a368c54f18d5 0x153c4fe46d58a9e 0x1b7e50680048db3) (w 0x12370ca690009 0xb3400246e391b6 0x16062c08004859b 0x122fac5f50009)) (q (w 0x265c00240bb8176 0xf601e80048ddb 0x12377c6fb0009 0x2e9c00246f59952) (w 0x186630c80048def 0x120eac1d50009 0x2dd4002437386e6 0x15e02b80048df7)))) (q (q (q (w 0x120d1c1a30009 0x21f400241218242 0x153e2a785a68e1f 0x122b8c5710009) (w 0x4e400245218a42 0x169e31880048273 0x122bcc5790009 0xdac00245038a06)) (q (w 0x17de2fb800486d7 0x122f6c5ed0009 0x94c00242198432 0x18c6338800484a7) (w 0x1226dc4db0009 0x195c002424f849e 0x19c634280048caf 0x12342cae30009))) (q (q (w 0x107c00242a38546 0x162728004883f 0x1f6a02fc41700bd 0x1bcc3f843e787ce) (w 0x105e3f4875d0f92 0x16321cdc0470735 0x13962e885cf0a4a 0x163602b84a10d5d)) (q (w 0x4aa2e7c91d0b81 0xe6204dc09b0232 0xafc631412b8a56 0x1c4e05185408733) (w 0x1722150c1eb0541 0x149c2b8868703d6 0x14941c0854883d7 0x83c02c80888b93))))))))) (q (q (q (q (q (q (q (q (w 0x745a4844e8113 0x120423d8479058a 0xdd42058924889f 0xb1423e80330112) (w 0x52423c889708f6 0x22622781370902 0x69a17cc2f915d5 0x81432c41a7869e)) (q (w 0xda4518434f97ee 0x99c5e789e0889f 0x270c3fc426784d6 0x110c5c84479852e) (w 0x1c6656787908cb3 0x28406d80151249 0x290446881c08e3b 0x3dc55d471f8e3a))) (q (q (w 0xc9c37c820315f2 0x19fc5e6801d038e 0x141c39b82870ece 0x32641d7871f05aa) (w 0x7043ad875d1482 0x29041dd83d10e3a 0x24945e38c99075e 0x706050871d01a2)) (q (w 0x702101ca490919 0x71c5e041c187ea 0x128c2cd87d704ca 0x22440848abc891b) (w 0x1c762cd87d68cff 0x28406d8015110d 0x167c34940db87ea 0x28406d80d1099a)))) (q (q (q (w 0xb0c165833081b7 0xb12198c3c7079a 0x39c2528a0b0776 0xcc4264898712ea) (w 0x28406d84c902f2 0x49a06dc02107ea 0x25f2024c0450092 0x2841fa80db11a2)) (q (w 0xcc62198c1881b7 0x1fc21fac18f1165 0x143c11489b701e6 0x25fc2bd887f0b12) (w 0x28ec1d08c0706d2 0x167c1fa83d10d8e 0x18142ff89570c92 0x44400e8411026a))) (q (q (w 0xcc421f80f7008e 0xbc19383570776 0x704060802f0b3a 0xc4a079c0db07f2) (w 0x2bfc491422982ba 0xcc60a587f28627 0x25f21fac5990fed 0x36c1fc80a101e6)) (q (w 0x60c1e686f681e7 0x3cc0c3818507f2 0xf3605080db0046 0x61c0c281830f15) (w 0x4e41f483c88993 0x61c0c281830476 0xf2459982e88793 0x13243be8c3d003a))))) (q (q (q (q (w 0x5e415d87910296 0x3cc01083cd178e 0x70406d83f90046 0x6140c3878b0142) (w 0xfe401180f30306 0x1f22010c0a101b6 0x1fda011c479052e 0x12424040db9126)) (q (w 0x246c1f84049826e 0xcda079c2c7091e 0xe040dd418385da 0x61e2508304830b) (w 0x706193831d1221 0x2cb219bc3f305d1 0xbb433843c993fe 0x1cc3fd42ed893e))) (q (q (w 0xabc1568430879b 0x127c332867087d3 0xabc156814c87f3 0x10c62b3896c829b) (w 0x52c380853f1001 0x1f8c3af8411028e 0x132624f826488f3 0xefc1928bb11319)) (q (w 0x54c4968a84899b 0x200439f888106e2 0xaac221846108da 0xf343af4153855a) (w 0x273c51786f50632 0x1664405450f8f62 0x2c2416285690b13 0x270411b8647033a)))) (q (q (q (w 0xb3428787fd0dbe 0xc7c34c4237893e 0x191c0ce8b09058a 0x2c14332c49f059a) (w 0x8de24f82370776 0xcac28086af0b11 0x117458486650332 0x1ff424f8237137a)) (q (w 0x2bc50b42378a1e 0x2e5c4068297100e 0x110c4de846108c6 0x20143f182b1055a) (w 0x11762bd880c815f 0x44b385090a16 0x13ec35d862d08fe 0xab410287cb038e))) (q (q (w 0xadc15982b50562 0x202c40287b10fc6 0x9ac2af85b48003 0x1a3c0fa84b1146a) (w 0x4cc1cb84d900ae 0x275c2078001100e 0x8dc05785991016 0x628787fd095e)) (q (w 0x1ff2057c5971005 0x2bc405859f080a 0x202a000c0011006 0x8de4018597080a) (w 0x5d2159c59f0ff9 0xc9436382cd097a 0x11e421142b5893e 0xa2450b86bb0ca6)))))) (q (q (q (q (q (w 0x201c3f182b1055a 0xb0c232879e856f 0x18438083d1067e 0xadc406875f0f62) (w 0x543e582b5100a 0x200c2cc880b0ff6 0x15ea15ac7fd0b3e 0x13d4406850902a6)) (q (w 0x1acc3f182b1142e 0x440088810cea 0x1c3a0a9c2ab055a 0x2c2416282b78776) (w 0xc7c1958647033a 0xb3453786af0a02 0xad40a98805093e 0x16642cf880b1006))) (q (q (w 0x1d7a0a9c8070ffa 0x1a541b887e31146 0x44008881125a 0xad640382ab055a) (w 0xefc45a89c90969 0x119615a87fb02a6 0x15b402089c903dd 0x191c19381e70083)) (q (w 0x1fec23285f700fa 0x54e0a983bf056a 0xefc1938041127d 0x7be03987b08083) (w 0x10602087fb0ebe 0x200c59685971015 0x1bd40a983f9063e 0x1c043338082856b)))) (q (q (q (w 0x18c00f8341068e 0x1fec19783050c86 0x36403e84a107f6 0x54c3af80410156) (w 0xd1e15a83bf0dea 0xfec258834113f5 0x35c16681e1065e 0xad41a386470bee)) (q (w 0x1041df81530dea 0x1cfc2dc8a0683c3 0x1f8c05d810f0f96 0x110c0a980011002) (w 0x271c2358112856b 0xefc32380d90d52 0x78415a81e10082 0x7862cc87fc8083))) (q (q (w 0xbb415142b58082 0x2cec1e284b08547 0x28ec391868f0c8e 0x228c22180c706d2) (w 0x52c157848b07e2 0x1a0c00088010fc6 0x1fec00a88ef0d6a 0x71c27d86b900e6)) (q (w 0x200c15188050f96 0x54c02087fd0b3e 0xab415587b10562 0x615a880b0ebe) (w 0x10615782ad0405 0x44005800f0c8d 0x203439f857905de 0x10422184490896))))) (q (q (q (q (w 0x225c400870102b6 0x43ff87e3072e 0x2ef42c7415386d2 0x1cfc2bc82ef0dee) (w 0x110c224844b101a 0x1d7a101c0010ffe 0x1f8c10180410296 0x1f2a020c0010ffe)) (q (w 0x13ec3d88203838e 0xaac1ae86750d66 0x43ff82b1055a 0xad62248afa8547) (w 0x1ab44c481e318f1 0xb2a0f1c49f146a 0x1b74323832f833a 0x160c17e8351044a))) (q (q (w 0x54c1c282b90d1e 0x188c51a851b1696 0x424f867105da 0x1d7c1f487ca82a7) (w 0xab427d86b9153e 0x201400087ff0562 0x20143d8820302a6 0xb740f0415382a6)) (q (w 0x66415184c70ff6 0x16243fe41e189ba 0x80e1cb83fd081e 0x188c02081e11009) (w 0x106101880106d2 0x1fec380815b125d 0x202c020897f112e 0xda43f182ad0556)))) (q (q (q (w 0x16aa020c2031002 0xdcc2b88689179e 0x272417f804109b2 0x1adc1f4404182a6) (w 0x1f2c0adc75f038e 0x43ff82b1055a 0x2014101c7b103c3 0x1060a9804103c6)) (q (w 0x54e02082b31005 0xa8e2b38b2f1659 0x23f434a80890915 0x202c15184430856) (w 0x1ffc15782ad0b2e 0x54c02088030002 0x52c1d440899002 0x53447e86950fc6))) (q (q (w 0x20343af80010ffe 0x8da044c8010112 0x10604481530082 0x191c16282250b25) (w 0x29bc28083290636 0x201424f86af0bfa 0x167c40187b103c2 0x1ff42cc880b002a)) (q (w 0x24ec22e40898ff6 0x230440087010746 0xd8c1d08369022e 0x10400087ff0fc6) (w 0x2cb20a6c7fb0f96 0xffc3fd814d0636 0x56c402414d8112 0x1f2c15882ad029a))))))) (q (q (q (q (q (q (w 0x63d880010ffe 0x201419489b9015d 0x202c04487fb0406 0x319c39c40af8002) (w 0x165c40182dd11ca 0x224000880b015e 0x1d7c0f780410ff6 0x42cd88028003)) (q (w 0x2262ce87fc8083 0xab433f80c111ca 0x1d7c0a58001055e 0x2be02088010fc6) (w 0x42ce89b90ff9 0x2bc3ff83250082 0x287c21e40af8f96 0x2bc1e6414d863e))) (q (q (w 0x272448440af8ebe 0x56e2ce800082a7 0x23443ff867f0f95 0x1ff406b82dd0c8e) (w 0xabc15680c102b6 0x20043f1875f0296 0x2bc25280410db6 0x239402040af8002)) (q (w 0xf3400080af0112 0x22ea020c7b10ebe 0x202a044c2dd07fa 0x56c3fe84050b2a) (w 0x1c3a000c0410002 0x7b41ee8041877a 0x5cc1968365022e 0x2d2c33840af8366)))) (q (q (q (w 0xafc334415b893e 0x19842c981b109de 0x15d428082230d5e 0x6cc24f815b0096) (w 0x1a620d8c2cb0b22 0x127c27782bf015e 0xb2c19785910366 0x16b429640af8362)) (q (w 0xd420d9c49f049a 0x7b412681e305fa 0xb2c24f81b3015e 0x5ca057c1b10b22) (w 0xcb20d9c593044a 0x2bc3638b4b009e 0xb2c19781b10366 0x147c338404f893e))) (q (q (w 0x6c61f98ba8815f 0x2bc2bf8aa3057e 0xb120d9c49f009e 0xdfa0f0c2d50636) (w 0xe140d985d10d3e 0x15fc2ba804b03c2 0x56c027849f015e 0x10142d68680815f)) (q (w 0x127c0d885330b06 0xafc0d8c0af009e 0x13c24f81e11546 0x6ce24f85ab0aea) (w 0x1bec11181990a01 0x188c0d841e1893e 0x1afc00681d08363 0x2de41d881af13ba))))) (q (q (q (q (w 0x2c2417d82d90cd2 0x2bc027849f057e 0x56c0d981e909fe 0xe840d8404f8c46) (w 0x6cc27f8623009e 0x30c5e1404f82b6 0x166c3f740af8002 0x6c601e82a282b7)) (q (w 0x4d20d9c8970a91 0x286c08941e98bd6 0xb4c2704113887e 0x15b20f6c3c307f6) (w 0xe3c4b441ef864a 0x8de48181348407 0x1c8437f81410eb9 0x22b4106415582aa))) (q (q (w 0x9360848236841b 0x16ea151c5ab0c31 0xaae22483a911d6 0x1c5a156c0d7059d) (w 0x5140a088510be2 0x273a0a0c775155a 0xcba0a2c3bf1382 0x1b8c0ba42af85c6)) (q (w 0x147c2ba83230563 0xabc24f86711696 0xf0c2d585828567 0x130c0de42b9893e) (w 0x127c1a8800f03c2 0x8c27141bd803a 0x2c2c12285570736 0x6f4111852d0ade)))) (q (q (q (w 0x169c00e851b0b0a 0x15d41a58a770086 0x5d4023804b039e 0x2d2c16182af0572) (w 0x10e027849f0ce2 0x127c53786af001d 0x127c3388b4b039e 0xabc15882b30086)) (q (w 0x10e24f86711696 0x1a74354809f0609 0xabc3388b4b0086 0x14bc09a4043893e) (w 0x1034397404b8002 0x5d6163892e813f 0xbc18286e302ed 0x26e20dec59f0b36))) (q (q (w 0x1a9c00e41e19486 0x1bac64386568447 0x15bc2aa85408563 0x21cc255828f15ee) (w 0xc7c089898d0886 0x3415889f9165a 0x1f6c05280a3013a 0x43c3a6884b027e)) (q (w 0x167432b413f8ede 0x4fe09f882d193a 0x2442f84a10379 0x1f04111428f801a) (w 0xb22147c28f0563 0xa3a06ec0dd0562 0x13ea147c485027e 0x7418582b1975a)))))) (q (q (q (q (q (w 0x165437186f50932 0x273c43889c110ce 0xa3c42589bd080a 0x180435980a513f2) (w 0x1a9a06ec10f01ba 0x13ec25f830b06ce 0x18f412b899104aa 0x2eb424c827d0352)) (q (w 0x3dc32b86ed10ce 0x1f6c3b780a3013a 0x43c3f983e70e9a 0x37404f40a3803a) (w 0x2742ce8c87105a 0x101409f409d8146 0xb342508c9d0dd6 0x263204fc85f0b36))) (q (q (w 0x27a051c1ed064a 0x2eb400e409d813a 0x159c439828908d2 0x30cc24f84430ade) (w 0x2ec166843d0a82 0x1f6c04e83c5044a 0x76c2e3409f8fe6 0x3762ce882d0782)) (q (w 0x27e04e800d013e 0x27464e8c8d0175 0x2584158801c827f 0x110c18585bf0dce) (w 0x15bc24c86370882 0x4fc166849f10ce 0x15042b388730512 0x2ec61983c5044a)))) (q (q (q (w 0x3743ed87f3013a 0x274006809f16b2 0x2fbc40d409d827e 0x3761408278813f) (w 0xe209fc4071059 0x15602a80399392 0x45c1de83e30a81 0x7a20edc225092e)) (q (w 0x20b41448261018e 0x11d45dd887310e2 0x1fcc0a181db08ee 0x2743b784370fb6) (w 0x17c429f8c3283b7 0x1dbc0ed881b194e 0x15440d41db8e5e 0x1dbc616871100c6))) (q (q (w 0xb443b7406383b6 0x18e03181610e22 0x1f6a0edc2d10e21 0x76a0f6c7f30512) (w 0x1dbc2ce882d0be2 0x57c02a406380c6 0x273c239849680ab 0x20b42028c8682bf)) (q (w 0x106461941db8b3a 0x138209fc13f07d6 0x101464e428f81ae 0x5bc55842b18dd6) (w 0x71431d825d04b2 0x31c317860103d2 0x1f6c1f3882d0592 0xac402788670242))))) (q (q (q (q (w 0x1cbc61387f30446 0x1d3442a808b027e 0x2743b780630f9e 0x4842e2406383b6) (w 0x17400e8c330ede 0x4fe031884b0012 0x71633684bb0d11 0x1b820edc14b01c9)) (q (w 0x103441641c5838a 0x1f6c0e2887303b6 0x27441e826d04aa 0x894031884b0ede) (w 0x21ca158c0cd0fe6 0xac409f41ed83da 0x17a431a827a827f 0x330451386a107a6))) (q (q (w 0x21cc0f684490752 0x22c2d187db07ae 0x52c112809d107a 0x18c425876f0fe6) (w 0x7b415a42b18786 0x21c4648858110e6 0x20f41e180d70562 0x1fcc0a58225013a)) (q (w 0x4fc031884b0ede 0x2f3c0e2825483db 0x15c433680a1038b 0x110c4398c3307ae) (w 0x17fc34a848b0752 0x1cbc0f6882d06a6 0x8943f9814b027e 0x212c3b7809d107a)))) (q (q (q (w 0x42ef406380c6 0x4fe00085e08143 0x19720f6c0010cb5 0x432f42b18002) (w 0xae600085d48567 0x1b4a164c0010bb1 0x445c42cb8002 0x6560008194859f)) (q (w 0x303a16cc0010c35 0x40bd42fb8002 0xbf60008c1082f7 0x31ba185c00111c1) (w 0x422a43238002 0xcbe000836c865b 0x312a000c00105ad 0x26401740e181c2))) (q (q (w 0x1c4446089de8133 0xb5e00e876f00c2 0x250c386855310b9 0x1d240c78bb7040e) (w 0x3dc1ab87d70fde 0x2f20c7c01d0222 0x23bc189857b091e 0x28cc32486510c72)) (q (w 0xbc2cc801d17ee 0xa042e88296817b 0x45c43f8613017a 0xd8c1d083d106d2) (w 0xc9c2cf818f0d8e 0x10cc02380f7005e 0xeec088841105ae 0xc9c53083bf003a)))))))) (q (q (q (q (q (q (w 0xdec37e40478776 0x1f8405687d8817b 0xd8a08bc7c90fb6 0x44402380e31392) (w 0x11e193800d1832 0xba0c7c2dd11a1 0x11c0c782078b3a 0x1c1f585d6831f)) (q (w 0x5f409d4297864e 0x41460f417d8292 0x11c14b802f0da2 0x26e42464105831e) (w 0x1d743ad8abb1932 0x63e07b8047064e 0x12342ce89b9005d 0xc9c03086fd1576))) (q (q (w 0x21fc0c780f7008e 0x219410288b0831f 0x26e4646848d0fae 0xc9c2ce859b005e) (w 0x74082804701ee 0x15ac4dc87ee820b 0x11c19381050b36 0x1c2eb41058392)) (q (w 0x41460c4297864e 0xc9c55b8506820b 0x342a74297852e 0x4140888047064e) (w 0xc9c08282971372 0xa5e4ea8918820b 0x2e34140818f0c25 0x22141d0897f1182)))) (q (q (q (w 0x10e41da818b13be 0x740828327052e 0x11c1038c190222 0x11c60d8c96808f) (w 0x41650d804702f2 0x1fe20c7c3bf0879 0x1dd414bc8510296 0x504203873485af)) (q (w 0x720a0c775052e 0x1cc3d74297862a 0x9e401f827a864f 0x212c616872e807f) (w 0x4f4307814b0286 0x1fc209ec7f30ede 0xaa40fc814393b6 0x16d4329862d04ae))) (q (q (w 0x123c26584b30d42 0xcc43b742a993ca 0x1f240a5875a8663 0x16414e812e868f) (w 0xd4e5de850086a3 0x2cb21b6c69507ed 0x2bb427243738c8a 0xde4000437b8536)) (q (w 0x846108854a872f 0x1caa0d6c1ad0fd1 0xd44008439b8532 0xc8412343518166) (w 0xed61e187128747 0x1fe043834d00fd 0x211a043c4a10ae5 0xd1c3e943bb947e))))) (q (q (q (q (w 0x5240168970868f 0x4dc203889f0902 0xf4e2f88154879b 0xf3423e83dd80d2) (w 0xf8e2038148879b 0x17c403443e782aa 0xf9c01683e988fa 0xf7620383dc87d7)) (q (w 0x49c05c82a100fd 0x12041f581370232 0x172c0038149069a 0x241e689c90696) (w 0x1fe1ee847d113e 0x1fc05cc5950de9 0x220c20680df1392 0xf741e6847d0802))) (q (q (w 0x34c0cd825480ff 0xfec2b183dd08fa 0x3bc2cb83bb05c6 0x1bd40058119024e) (w 0x90c5858565053a 0x24003813700fe 0x37c4e480d30902 0x227c1a68883081a)) (q (w 0xf341ee847d0802 0x2405c809a8013 0x227c06f8883069a 0x12044e4840d0802) (w 0x1c1e683dd08fa 0x43c21d4007826e 0x2e3c38c40098782 0x2624080070012)))) (q (q (q (w 0x24005c46b113d 0x502004c48108fa 0x12041e0810f034e 0x2e6190889e80ff) (w 0x11f4003807f0e32 0x2e423e407f8012 0x4a411c84c08173 0x2cc1e080cf0016)) (q (w 0x1c09b80b90e32 0x2e2db848108fa 0x2c088810f0e31 0x1c240800900fe) (w 0x241e984070013 0x1a402f813a8017 0xd2004c0090016 0x2e0408085036e))) (q (q (w 0xf2a01ac9f90589 0xb0c1a4834d079e 0x2162ca80de80ff 0x3e14e829b001d) (w 0x273410d81c701b9 0x9a40cc8255003a 0x2e400789cc8173 0x11f406a83470902)) (q (w 0x16f2007c0070e32 0x4f428588990b4a 0x33e06f82d70512 0x2e4007857906a1) (w 0x17a448e86c5019e 0x19dc33a892d0b2a 0x12041b4813706ba 0x1ee40048c51068e)))))) (q (q (q (q (q (w 0x100444b89c9058e 0xb9c20680df0292 0x11f406a82f7000e 0x1654021400f87ba) (w 0x103406f800f17aa 0xb9c1ee847d01aa 0xf2a007c2f7000e 0x212a03fc07f014a)) (q (w 0x42413b40a58662 0xc3428585370b16 0xe94628804317aa 0x4f42cb83bb05ae) (w 0x103406f82d70512 0x103433e40b988fa 0x157c45b40cf88fa 0x1fc05c80cf0b96))) (q (q (w 0x102c240813707f6 0x52444b89c9081a 0x11f444f834b0802 0x1ee41a3800901aa) (w 0x3e1ee847d001e 0x3c3ae83270f71 0xe0c44f400f87ba 0x1fe007847d0292)) (q (w 0xedc05cc5690a81 0x55402a813a819f 0x3e007807f071a 0xf9c1f484070cf9) (w 0x34e34687f680ff 0x100c4e7805b0015 0x1014206847c8017 0x1034042407f80fe)))) (q (q (q (w 0xd0c0a9803d010b 0x100400488cf058a 0x142413b40dd80fe 0xccc077c30d06aa) (w 0x3dc006865717aa 0x37c2ca87b918a2 0x10343e08281068e 0x16c093812f080e)) (q (w 0x4dc20582c501ba 0x1fc200800f0012 0x3760c583e30166 0x52424081370129) (w 0xf42038084812b 0x3c04a8a4702a6 0x144004840b00fe 0x120400380dd0e32))) (q (q (w 0x3ba042c4070292 0x8a40248bd501ee 0x144628803d0086 0x16543dc81490902) (w 0x41c04080eb01da 0x37c02880850502 0x5241a38719058a 0x1004205840d0902)) (q (w 0x1c09b80dd080e 0x2603f800f0012 0x11f4034800b02a9 0x1c09b800f0012) (w 0x2628f857a800f 0xfea005c5250589 0x1664435400f8c42 0x1a60e983a88093))))) (q (q (q (q (w 0x313203fc0e5002d 0x164294848707c2 0x216140842280b3 0x214204ac89b1069) (w 0x1b0a04ac0951162 0x2b4c1be409d813a 0x112c1be40dd9076 0x247c3ef88410ea2)) (q (w 0x2c4a075c02f0b32 0xf1411280cd021e 0x245c4ca89d081db 0x273c30e85250be2) (w 0x2c6c1fe8253092a 0x26e0f2809a81df 0xba08ccbef0db1 0x316c63641278b32))) (q (q (w 0x46400e80fd00c2 0x4ee47789368253 0x50617785791779 0x185c2258b61126d) (w 0x13dc3e687e50e82 0x54e5f78813003a 0x273424782810275 0x2f5a09dc81306d2)) (q (w 0xbbc2bc813b0422 0xf407784f702a6 0x743f280610e06 0x203c5f781290f9a) (w 0x137433d415397de 0xbbc2bc8b668317 0x14541d28b008333 0x3ec5bd873b144e)))) (w 0x3bc3e9818b0332 0x54c094821905ba 0x1df 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14315123814493904920648),(1,2312457168329683110406533138440232),(2,1121525515335147634),(3,1761313),(4,9335174026811630264434),(5,1139543212782420168),(7,118211393142934),(8,98967590600851),(9,1053922586415644778),(10,16711803015),(11,562999987039322144),(14,46),(16,14161666199),(17,16912711741),(18,6678442016945168629896),(19,12987588814957059768352),(20,1121528814138876129),(21,562999987039109149),(23,1753174),(24,896306371543924372040243961903),(26,968390482211733654),(28,1810639),(30,995415378846400626),(31,1414163272303001611),(32,1121520566324584562),(33,1058472920454709362),(35,14698537099),(36,136355146186839),(37,1002817873374779577945752330262),(38,936862535705043083),(39,1058472921126355058),(41,6494033124652429222027),(42,123708950945945),(43,1121528813870030962),(44,75264524642080826546430097),(46,1117024664419352673),(47,123709756219537),(49,1080944732324888602),(52,37782510941170765541081120),(55,34155991763773754454695968),(60,57491484122092335728539755907505143818),(61,309512515282083774287235506198),(62,118211594543239),(63,4612122917624860639263),(66,1441255792191217696),(67,76171477274750968814780530),(68,127008694264015),(70,1139534413400637597),(74,41875225666746941717083905890684502047),(76,9298194960925038436384),(77,544759510126079971256888819850),(78,1080984316354281584),(79,131955220676639),(80,1823976541990764550),(81,42041602302473437316077174712706424946),(82,131956428636193),(85,127008023134343),(86,309519165923766780676683456544),(87,15089589791725851959306),(88,986403230916870298),(90,1117019161760940129),(91,73751411801025943633633427),(92,1121513419297931378),(93,986406526230093938),(94,648580475258544186),(98,123705326968862),(101,126452830773345),(103,1121514519010885746),(105,136349643374625),(109,10552654622724272693270),(110,5111746641948974820441273131073567),(111,136354475212833),(112,1121528813467205789),(113,990912328638890130),(114,37782510941182860168790047),(115,13893214406),(116,136349106503711),(117,74961665939354407691091999),(118,986374640325779570),(119,42041866001036592540232814624822788127),(120,623996742093032377856596467912),(121,60147638586036354021589014),(122,55616380669045303061651592),(125,119857236664347),(126,16644751475),(127,1053962164874338334),(128,309521583996838996413585424416),(129,1085494515131949201),(130,8670960626971927199878),(131,1040449725651345608),(137,990912328102019210),(138,14631010459),(139,623994323982499126950670753824),(140,136353267212319),(141,9335092956520846590159),(142,76171514199766513923891408),(143,940872213031940002235445379123),(144,1040449725315309682),(145,1062978718233239690),(146,113259898847265),(147,1753209),(148,1117025214242119711),(149,9335151492319476555933),(152,5111736740242307566282292647551008),(153,1121528813870391469),(156,9335173996571838972018),(157,42041379143970381433741812689201791002),(158,16107044897),(159,1841990940500246534),(160,76473450443706896271777906),(161,128647155802155),(162,1058469622188793970),(164,15033565217),(166,4766911016672049768654339180806282),(167,1121528813870252205),(168,1121528813467689167),(169,5132063720829662175316440701468703),(170,10201727009),(171,139104597410001),(172,14430101639),(173,15435980864),(175,1139534415212970144),(177,123708950913169),(183,34458075442046894512341010),(184,194621209362531),(185,91819019944070),(186,7342241034486023798816),(187,98416089710726),(188,124804368777350),(189,36573953939340721308172335),(190,132500815093791),(191,9187564043226247192749),(192,14905419600110310195234),(193,1085496717980836020),(194,9298244509318241706189),(195,8634112174821318475890),(197,132506654916777),(198,571990865042140604053334646816),(199,990912328974418034),(202,255045873156951779398740230154),(203,1324114368224616454),(207,126455112851590),(209,70730241089731879131857010),(212,19647221536763092773609498),(213,500937519657846371587328445181204653269039),(214,119851062648859),(216,76473745654661374050680946),(217,1085497266796888209),(220,127006882013353),(221,9298244509318241714383),(222,1017933921571094631),(223,1013430326641533073),(224,9187428922041809649803),(226,626472924366133000129159020658),(228,13892812833),(229,1139547609620996210),(230,1121528814138679501),(232,11544125578),(234,1139547610090717298),(235,9335133493865563725938),(236,60486364449180741304786930597185806368),(237,37782510941182860571664415),(238,8855419053355559501905),(240,70730683825120790693068938),(241,9335137998015349522546),(243,1053963273782313099),(244,19647258430245742634549270),(245,9335174030110097776754),(246,1787984033285242952),(247,8670956121173276180594),(250,9187564043223227007144),(251,11584825526706122383386),(257,1085485721588998279),(259,1753203),(262,76171182054740908705054750),(264,1085494517749325969),(266,1121520016166199441),(267,1058470171139219594),(268,1040453024588947570),(271,1378164161628233746),(273,16107815024),(274,12013690994),(275,132505044361355),(281,1121528813870358728),(282,1121528814138826959),(283,18136064199188913963876374),(285,41875550224929795667250472380984057888),(286,136904768463029),(288,1135043461982617785),(291,986399382491603098),(294,27505276271257128777539606),(295,8338910223695376171122),(305,14362239079),(306,129207784661199),(307,9187518997882849403052),(313,136351858401432),(314,9298244509318241714379),(327,1035946125620830322),(328,9298280541963484111028),(331,138552290541599),(332,123709487775768),(337,9335174021863693795442),(340,41377170856138891892142692139224391712),(341,4612208495364301086752),(342,1040451924875927699),(343,1058472920454586482),(344,1824012830304206920),(345,1837523629186318408),(346,37783396411922195417628704),(347,1121520566727778418),(348,1751918947952836614),(349,963884129509785664),(350,75264524642109967228846280),(352,116562125734033),(356,1769933346462318598),(357,36272091640008665385730100),(358,124259511984242),(359,14942272545964605792262),(360,253969),(363,138553498501153),(364,18943669410322057190275958781101072418),(365,119860391796882),(368,1139547608681250930),(372,126458200121478),(373,50180425894265383641185104880162127906),(374,1085496718316396658),(375,1139543211641249949),(376,1085494517682217095),(378,9150670557277851410639),(380,15503794342),(381,14942425704640249831496),(382,15053106169082507141192),(384,9335137998013873062076),(385,623992510225402357356692242479),(386,1017933926738837618),(387,6494033124652764766344),(388,1032479775902164654429017956383),(389,2535581007247792759326507889188896),(391,129207314800844),(392,1085494517682217105),(393,94909827478768918754459674),(394,1135020364116910111),(395,1116976274834137118),(401,1823983689890258962),(406,15052993577442286829597),(407,123323420671525002857275424),(411,126457998794886),(413,123159127916640),(414,8560329705974331482318),(415,127007486189713),(419,15032860705),(423,34156139369243294849949728),(425,1058456975187476648),(428,9298244509318174605513),(429,37782916774041237999403034),(432,927827290380050463),(437,8670956121169920614514),(438,1855545175393820704),(439,968390482009923719),(441,1121528813870309552),(442,1139547611097038878),(445,1139543210299138205),(446,29319845736439718850330655),(447,124258908258418),(450,71335294367430789385797746),(452,15200680102428179562528),(456,132506251927705),(457,1135020365459718175),(458,9335174029561348718773),(459,117269973917192983598030929),(460,136354475909272),(461,118207701319704),(463,1008923428546789520),(464,130306356666570),(465,8080597252170094690443),(467,8043465012764586795031),(468,1585335794821455904),(471,15436791838),(472,9003029041347177382002),(473,9150620974240502358075),(474,1098996516981465202),(475,118211795902578),(476,8302003220902327795859),(477,126458870415393),(478,117112149532786),(479,120410953375858),(481,118211661160562),(482,120410684416114),(484,1121528813870309583),(488,1040451924674601105),(491,1139547609016713330),(493,1135033564566044704),(502,136905574113449),(503,139103321661585),(506,16643711040),(507,1585329197751590944),(520,1277985),(523,11585609240453465915439),(526,1058466873409249419),(527,76473745632143375913828466),(528,74961702814824861489430680),(529,1441214007528095776),(531,132506722214088),(532,136904701567183),(535,15034073184),(536,1139547607271358569),(538,136355147202666),(539,1080983764852793371),(551,7711175889568714145814),(552,96722330395131223055204400),(556,981863889644150815),(559,136904298963163),(567,1585390220311003166),(568,126458870571104),(570,136904298963101),(574,15033630753),(575,11142342363015744405542),(576,15033663521),(579,1121528813870096557),(580,279807093454649707523289243680),(584,66498963705985443386523794),(585,29319808793399880902377501),(589,1687616),(590,37783396411922745173434400),(591,129208120270962),(592,15705358563),(593,15436898419),(594,15705333875),(595,1062974317032202355),(600,130306826453197),(608,76170444013849974603464852),(610,923349534779777160),(612,1058472920723611762),(614,9335110967620418527346),(616,14020088509751939129436),(617,131951059927087),(619,9335174025161289031864),(621,76473745564587181741637746),(627,94905288935630121780789279),(628,1134986279256449055),(629,136905640812658),(630,132505044304017),(633,9298140911124588765262),(635,119860592492571),(640,1058470170803470504),(641,76473745587108476802629746),(648,309520072249192106574746091552),(649,76473708761179823701393615),(651,13429788193594314162220),(654,111225787599529898595065903),(656,9335174026810422042738),(657,139104664068210),(660,1121528812594897041),(662,134155586650226),(668,1121520016971915467),(670,13577312604387119996975),(671,136904298438801),(672,134154512908402),(673,1121508467535921286),(675,9298244509318241558704),(677,1085494517749383337),(678,911200040096166724809433808943),(680,139104597278893),(684,563003284097728541),(688,134705409581170),(691,139104933027954),(692,136905641074802),(693,14362239040),(694,986406529451376754),(696,1139547609687761010),(697,9298276030116244635762),(699,1121528812259319953),(700,1139531664151781490),(701,1139547610761887858),(702,136903292002418),(704,1139528917520367730),(706,129208119345182),(709,1135030266030170142),(710,1121528814071357554),(711,1139534964968824946),(720,1008903082950590497),(724,37782916774043986778521632),(725,15168348274),(727,1121531012893655225),(737,15771574302),(738,1080977167783157791),(740,1139543210769096880),(742,138552290541615),(743,1878069771338743868),(749,98967590625448),(750,14315123789751604543522),(753,15089887040847405711394),(754,1080917242319331386),(755,3514655),(756,3547451),(758,76472675576862014193336434),(760,123709487816849),(761,5050916748228279694518374927654944),(762,8302003222002040750194),(763,1053960524197421170),(764,136904298430497),(765,14832754886),(766,1121523315976560841),(767,3383583),(769,16643940382),(771,9335174000970690699378),(772,3547423),(773,136904634540062),(774,14647165183078376472610),(776,79169132552223),(778,1135039612953878729),(779,927827290380279867),(780,76473745587107379573063794),(782,76473450461721297466007696),(783,8634004010904221769771),(786,19647258394225192691089440),(788,3481903),(790,3547439),(791,26296350451642499535708185),(792,1139527816330846322),(795,990912325082046578),(796,3383611),(797,3416379),(800,1139539912234213546),(802,1121528813870227632),(806,1080992561818869790),(809,3547457),(810,3187043),(812,12987503185538090393632),(817,136353804828703),(819,1085466478256726161),(821,981870487184056384),(822,1139547610090455154),(824,129208120082546),(825,129206576603341),(828,80273610948638),(829,127558852591785),(834,9335106467318923386994),(835,1139547610761625714),(836,1139547610493157490),(837,27808651527885493341773846),(839,1121528814205984976),(840,7583834161),(841,1035908187906162790),(846,986406527370879090),(849,1049459124130234482),(852,986406526230118514),(853,1139547609687883890),(855,136904365744242),(856,8671010170966411698327),(863,8338910223695174844530),(865,1080944184179867760),(868,15436791923),(869,1058472919582482546),(872,16644882547),(874,126457662562382),(875,1116972981198831736),(877,127008761307271),(881,124259243548786),(882,98968060395688),(884,309514329630138468605683433504),(885,136355549855856),(886,124255217016946),(887,8634067138824910782578),(889,94904624852840169098043423),(890,990912328974811250),(891,8043744285425212391538),(893,1058473471284396146),(898,136353804320784),(908,1008886590141939745),(910,15435980858),(929,136353804419100),(939,114363102503051),(940,279807093454708262015361998880),(956,1053962173465305226),(958,80273610948666),(960,80273610948672),(963,927821796849270862),(964,11142761224169368928294),(966,981864992377716826),(968,1008886590141939808),(969,11806208973589243494429),(971,9298140877039728304144),(972,11806425149670160793647),(975,76473745650166570851860680),(981,1134987379708313724),(982,132505849684173),(985,14020088505352482938909),(986,1135026959375114270),(988,123159127375905),(994,1139544861915750605),(1031,136353804828750),(1041,136354073329754),(1049,138553901891708),(1091,16644882646),(1092,1035907085977903135),(1094,1040445877025063113),(1095,117269494144196338226946082),(1096,10551947470165694996502),(1098,129206509478033),(1099,132505379938449),(1103,14430077081),(1104,3383599),(1105,1585320400517603359),(1106,1035947767907999771),(1107,1687610),(1109,1139531116342124698),(1110,1080943081916342302),(1111,126458467917914),(1112,37781330205425513064038426),(1114,1058466873409683663),(1119,16980476117),(1120,116562259992721),(1121,13893156945),(1122,11806425149669892284448),(1125,954876934013632657),(1126,15436791929),(1134,13824901167),(1137,1139543212648366288),(1138,127008023109782),(1139,79168729899039),(1142,113253590360095),(1143,3514721),(1146,29319845686888028321480733),(1149,707150362641645626),(1150,3383643),(1152,2842939),(1155,1013431426891784399),(1157,8043708243427744768027),(1158,139103322218696),(1162,138555109851260),(1164,139103053766856),(1166,3416445),(1167,136354475982944),(1169,16644751418),(1170,16644751390),(1176,3416411),(1177,127008023118031),(1179,129357461045743320324898842),(1185,1035913683047817277),(1187,11806479192865622065184),(1189,132505111175335),(1190,1139543212648317117),(1192,126454307012635),(1194,1080987069764386960),(1195,3481969),(1196,9335151511563212128460),(1197,1135030266030686301),(1200,3383659),(1201,127007553347719),(1203,34156139382775536758947882),(1204,118211460325511),(1211,132505379922118),(1213,136347495784491),(1214,119861130453138),(1215,132505379938511),(1218,129207784136843),(1221,1139544862318485724),(1222,1139531116342493384),(1223,123154966773807),(1224,3481963),(1225,32644945066126123295170586),(1226,139104060407989),(1228,132505044328646),(1233,1058466323049865370),(1237,1080943079768596527),(1238,14020088508102268911676),(1239,127007553347785),(1240,127008694198473),(1244,127008023109834),(1245,968390482010407111),(1246,123709890977992),(1250,118211594215559),(1252,1810641),(1254,16980254908),(1255,15101255884),(1256,103915929870492),(1258,14430101705),(1259,16711950540),(1263,114363102093451),(1266,4169432588351288246304),(1268,13826056343),(1269,3579082717203525926944),(1271,8080601732130087682126),(1272,11806479192865622130720),(1273,119860592590879),(1274,11585037196439035723823),(1275,136355146301483),(1280,120410617782426),(1281,98416760938634),(1284,15101165721),(1288,8634067138824709456076),(1290,120960977551387),(1292,1121528813870252208),(1293,120960977551507),(1296,1040449725517127830),(1299,3579082731498653351962),(1302,1139539913509298381),(1303,123709890978007),(1304,3579028655864109285398),(1305,34156139261156903793066016),(1307,1585320400450560032),(1308,8855491110951476633678),(1314,1139544861982810317),(1317,132506252337354),(1318,7343049349592778218679346689310730),(1319,130306088231117),(1320,1013430876330262673),(1324,1022604971449958754996294475818),(1326,113813011087441),(1327,1058460275534569670),(1331,16644882462),(1333,76171514199766512648708300),(1335,136904701657257),(1336,14161641672),(1338,139104396075212),(1339,129206576603275),(1342,8560329705974331457736),(1344,11585483105583132950578),(1348,9187487472685860585657),(1353,1058466873409683661),(1355,309519165813032273038830600224),(1356,132506923425997),(1358,1040448076048335047),(1362,130304208887976),(1364,121509928083658),(1367,138555109982332),(1372,9298244509318241714380),(1373,19647258443765338347929626),(1375,98416425255046),(1378,1121523315976626377),(1380,8486470663288824971398),(1381,544757697290793403921059741836),(1382,1013430327111704779),(1385,9298212975316300472413),(1398,139103053611165),(1402,1040455773166624934),(1403,4612208489316651335712),(1405,37783396411922745173442592),(1407,94909827478717237681414170),(1411,9298240006262598221958),(1416,9187564043226314358990),(1419,1139534415481405600),(1420,10470252679),(1421,1085491220020125856),(1423,9335174030110903369933),(1424,121510733349021),(1426,5050916748228279694518374927663136),(1428,1630414672719790122),(1429,96718677547955175890878481),(1430,16711868620),(1433,1121528813870399654),(1435,1044962122311319758),(1436,136905574121529),(1437,16711778457),(1439,29319661219429147404877849),(1441,1139539913106604205),(1442,12765561280206010277919),(1444,1695945),(1445,129207784546474),(1447,13825605679),(1448,139104932921525),(1450,123159127523375),(1451,113260167282715),(1453,1585335794820972573),(1455,1687696),(1456,235851754471456),(1457,13824950319),(1460,98967590600734),(1461,98967590600768),(1462,9298244509318241452204),(1468,1085495068646342832),(1470,136354878570574),(1471,224308023312483),(1476,2957607),(1477,127008760971369),(1480,12987016787981905813536),(1481,1085466478122246174),(1483,9298244509318174744777),(1484,128649974636591),(1485,1121528814205984944),(1487,13355929156955920621615),(1489,86446239810629487265308694),(1494,1080992560945946667),(1496,129207314800841),(1497,34458075464564892649193495),(1499,1058472370632253579),(1500,9298244509318241714317),(1501,123709890945181),(1503,98967590600871),(1504,128658296430698),(1506,1044962121572728967),(1510,127001244287006),(1511,136904432885932),(1514,128657893703713),(1515,927840490828922958),(1522,1035926881885814886),(1523,128652524994607),(1524,126458468679770),(1525,1053921481601703979),(1527,647199),(1530,1008919572671488031),(1531,11806425149670160719904),(1533,1621361843598065703),(1534,41875225666782005104206695762565955729),(1536,109412398870107956040917039),(1537,7181131819),(1539,1117010364996116511),(1545,1585329197751541792),(1546,1116976276310319127),(1549,1058466873409659027),(1550,1085496717511090321),(1553,1121530463808970936),(1554,86445796863649464919375904),(1556,9298086840441269624910),(1557,1085496717511073962),(1558,123705595469969),(1559,981897974504611871),(1561,136355549724784),(1562,940910601039015841510602686524),(1568,1035941170838364191),(1576,123159932780577),(1580,1135026961186545691),(1581,1085494518219399313),(1583,74961924175755945094799512),(1584,16644882490),(1586,9335174032310597722319),(1587,124808999395466),(1592,8597223194671103729866),(1594,136354878570527),(1595,136353804320815),(1598,13824950303),(1600,9150666051479267893455),(1601,1135035757279698987),(1606,131956831314032),(1610,1117010369156866079),(1612,14362239006),(1614,131956832125040),(1617,16644882496),(1621,136347495555103),(1622,136353267253279),(1625,113259361812511),(1627,119857236893723),(1629,114363102224523),(1636,138553901154425),(1637,36574175444396339576037408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248a0ccc94d0601 0x7c445f40ef81de 0xe044bf89cd0bda 0x62c5a482191266) (w 0xe1c0cc419b85ba 0x3aa0ccc1e3093e 0x46c1b282d515da 0x58e0b18c14834f)) (q (w 0x27dc143824d18ee 0xbc00e85990e86 0x3bc0cd819901d6 0x2aea075c12902a6) (w 0xb14318828117d6 0xc442a5861d03f6 0x3ac1bd82ef0dee 0x4240d3836505aa))) (q (q (w 0x664077819b003a 0x301a075c12902a6 0x66c00e80eb071e 0xbc1fa812902a6) (w 0x3ae0a981290336 0x3be41084f315f5 0xa640e382610351 0x17c420388190e82)) (q (w 0x1c0c0778813009e 0x207c407801d00c2 0x13dc3f288210512 0x3ac0948bef0f9a) (w 0x93c365835281df 0x54e24f800d0652 0xb7400e84ed11cd 0x263a0ccc92301de)))) (q (q (q (w 0xedc51080c11462 0x24cc1b4838f12fe 0x3bc00e80890212 0x247a0d3c1990252) (w 0xa240ed824d02c6 0x71c0308705122a 0xbc00e804907ea 0x3bc1768199034e)) (q (w 0x1c1a024c12901d6 0x208c00e806118b6 0x1260248bef1022 0x4943dc839106c1) (w 0x3be1c8842081d7 0x52c0778007123d 0x7241c78007026e 0x2fbc02480eb02fa))) (q (q (w 0x124003802f07ea 0x3ae665801c8093 0x2fbc40940ef86e2 0x2360b0808c824b) (w 0x2392094cbef0f99 0x320425281638d62 0x5f608c804901fa 0x34a0b1c1631901)) (q (w 0x22401740d3985a 0x69e024809e8333 0x1f343ef80ef0fa5 0x60422282b081df) (w 0xde412f848b036f 0x7466588c506ee 0x1a5421182850506 0x74e3c288150c92))))) (q (q (q (q (w 0x23c10f80a10c65 0x81403386f302f6 0x3040218819003a 0x17fc31c88910032) (w 0x2fbc3c2881303a6 0x3bc6568599005e 0x20d40ee80ea8143 0x5f402480a11082)) (q (w 0xb4438140a1834e 0xa2430b8821011a 0x300c13e40eb8502 0x3ac21186490c72) (w 0x2fbc3e684f71032 0x5f4050804f034e 0x28c4060800e8143 0x212c16e893306d2))) (q (q (w 0x332a075c4371866 0x5ee00e80ef9186 0x1f7c3e9892305ba 0x1c5444a8670834f) (w 0x5f4050801d00c2 0x1664640802e83a7 0x5f4024849f03a6 0xbac46241d38142)) (q (w 0x744fb820503c7 0x192421182850506 0x12bc30285ff0c52 0x1ba0f2c7a510b2) (w 0x17740f8c37909aa 0xae414282830002 0x32410280671576 0xbc00e89f706fa)))) (q (q (q (w 0x36c060801911ca 0x21643d2884f03ca 0x28407581a70212 0x1d1a064c1d30092) (w 0xa1c16d8045025a 0x2aec4dc81e10502 0x212446081c707ca 0x81466589c9131e)) (q (w 0x484499801d06d2 0x3242cc802f05ba 0x3ac0d3810903a6 0x116050817d0092) (w 0x248a064c0891865 0x23407440db8112 0xa2414388790ea2 0x18e457f408d8502))) (q (q (w 0x234075c4230c92 0x16640cc408d8212 0x13c06480db011a 0x2840be8049008a) (w 0x5ec0448834808b 0x210441e882305ba 0x1160508049008a 0x304227404998fa)) (q (w 0x22447283650fd6 0x1fdc0d6812705ba 0x1c12022c049008a 0xbc2cc891f01a6) (w 0x51c0a58411000e 0x1c01783f5008a 0x178c1974045808a 0x534123404984b2)))))) (q (q (q (q (q (w 0x2614351408d883a 0xc141288abf0df6 0x203c24f8043055e 0x10e08c8bef008a) (w 0x1142ca8c1d01d1 0x58c07e40a18086 0x10c26480a10086 0x241c4464043808a)) (q (w 0x52c21740a1937a 0x34e02489f08193 0x1f7c07c828701d5 0x1b5c15680fc81b7) (w 0x11402384a50db6 0xab40b940e98086 0x3ae36d804715ea 0x3a608c859501d1))) (q (q (w 0xefc0758c671441 0x264459440eb808e 0x31dc31e838f06c6 0x1d4407c82870626) (w 0x27dc00e886b0fbe 0x50417886d681fb 0x11c07e846d0c6e 0x26620a0c49901d6)) (q (w 0xe3c4b1414b85aa 0x1b5c3248b2b0e0a 0x52c590863714b2 0x50443c828901fa) (w 0x3ac023886b0fbe 0x11400e89f70932 0x1b6c36b414b8086 0x1b5a0a6c047059a)))) (q (q (q (w 0x21e42368637031a 0x36c3a8801d0616 0x11c0a6814b10e2 0x21640748045195a) (w 0x21ac42787df01be 0x300c11b40db8086 0x2fbc40c8b570c2e 0x2e7a06fc1290086)) (q (w 0x2d6c0b883350a2e 0x23bc32a889f0d7a 0x223c392860d1322 0x96c31e863f03fa) (w 0x9f455d825f04c2 0x185c00e81c70352 0x20543c288190e82 0x30435480f717de))) (q (q (w 0x36c02184af01be 0x3a402285350252 0x79c0bc857281bf 0x20820a5c6ef0c6e) (w 0x63c4558443093a 0x37c00e807313de 0xefc055812901b6 0x49c09280e9008a)) (q (w 0x81455d40df81b6 0x2d5c30b881b038e 0xc120b1c0731032 0x18dc0f3817702f2) (w 0x58c0bdc3bf08da 0x7409383bf0156 0x20820bec043008a 0x24740398c350512))))) (q (q (q (q (w 0x52c221848b0d2e 0xbc1df80ab02c6 0x10c0be801d0b32 0x4a406d80e9008a) (w 0x326064812501be 0x37e0b5847f0f39 0x324093c0eb024d 0x32606d804501d2)) (q (w 0x126a06dc0ed0e31 0x11407481270192 0x952064c0c90fee 0xa7c06b81a304e6) (w 0x174420380e31406 0x79c258817b132a 0xefc0c78a110156 0x7464a80ed88c2))) (q (q (w 0x11408c80c90086 0x68c1208254824f 0x38c6338225076a 0x63c0f3814b0ae6) (w 0xefc0558a2f0dde 0x10c093866302c7 0x46602281190192 0x532076c0ed02c5)) (q (w 0x3ac01785990282 0x11408c80e90086 0x6fc5958704824f 0x126452c80fd0c92) (w 0x21ac0a689f70512 0xbc2cc89151246 0x26f400e838b01d6 0x3a40218127172e)))) (q (q (q (w 0xfd408c80c9008a 0x3a408c80eb005e 0x15462f40fd808a 0xb1419f8164824f) (w 0x49c08983191412 0x11843428b1703ae 0x3ac02380c90086 0x3f402280e90232)) (q (w 0x241c4d789bc824f 0x50602281190192 0x126432489f714b1 0x21ac0a682890846) (w 0x166448a89231866 0x3f40a080eb005e 0x114021811901d2 0x3ac01783f5024e))) (q (q (w 0x10e02280e90232 0x1c1436b838d12c5 0x18dc075802f0b32 0xaec0a3804708c6) (w 0x10c0e484630c6e 0x46402380e901d6 0x1bd2021c0c9008a 0x29440aa4045959a)) (q (w 0x32a02ac13700aa 0x47c5a240c982b2 0x18e447e891d09ce 0x3a614486490c96) (w 0x318207ec0430da1 0x42445741198086 0x46408fc1091082 0x63c44341278086))))))) (q (q (q (q (q (q (w 0x3dc43c875108da 0x22ac4a8414181f2 0x23342cb83bf10ca 0x49c08c814101ee) (w 0x32a093c0fd0086 0x29d20a0c6a901b2 0x163c28941479532 0x32b40a3c1470942)) (q (w 0xdbc4aa414d910e 0x17403e83b705be 0x148c05f405d890a 0x35c2c080a90a82) (w 0x45436b82250786 0xe342f8896914ee 0x213c168871507de 0x2a60a68cad00ba))) (q (q (w 0x1c5414381610ea1 0x1a140308abb02be 0x7410280a913ee 0x21c4656805d109e) (w 0x10c43c8887029a 0x17608c812701fa 0x211c39683ef0e19 0x31d40a388868153)) (q (w 0x31d205fc0fd0086 0x32446641158086 0x225406083b8828f 0x25a453b81e90d26) (w 0x9842f8838d0766 0x233416880a90e1a 0xeca054c597108e 0x57c3868abb02c2)))) (q (q (q (w 0x10d43428061038e 0x211c00e82050152 0x23342cb86eb028e 0x17405f80fd0086) (w 0x332408a81270232 0xc1202ec04300ba 0x11c1df807d02ee 0x319c05140a9859a)) (q (w 0x1f405484a102f2 0x221c1df8c75008e 0x17407e8043155e 0x824105800280bb) (w 0x139c4a38bf70456 0x18042ff863b0c92 0xa2403d8891046e 0x1a5c1d440038212))) (q (q (w 0x2104427807b8612 0x1f7c14482f50147 0xc6c1dc8b06817f 0x17d408ac3630652) (w 0xc06081590146 0x32ac40f80bf10e2 0x210442c80fd09e2 0x1742db87df0512)) (q (w 0x16dc02187df0132 0xad423840a380ba 0x32440840bf8512 0x273a064c0bf106a) (w 0x31840648b7d1532 0x17d40ac8114824f 0x2df442980030182 0x16dc27886eb0b2e))))) (q (q (q (q (w 0x318409380c9115e 0x28c02e804317de 0xe021888701fa 0x213a051c0f11495) (w 0x27544ef80a3016a 0x17dc1c782030dae 0x1c543758073103e 0x744588061040a)) (q (w 0x2d621a85b712f6 0xe2c1b282d30145 0x142c34881008147 0x2fbc5be80a30dd6) (w 0x2d42cb8839017e 0x47c14485b7086a 0xc02e80430232 0xe021888701fa))) (q (q (w 0x1b5c233832b010d 0x2eec42340878ea2 0x21c0a0859712a2 0x1aa42b6818f01b2) (w 0x221c07b83bf0176 0x3f42db804301f2 0x21e02e81190006 0xed4221856f15ed)) (q (w 0x128436b81ef116a 0x207c02380a900fa 0x28e1df828917de 0x86c18281450941) (w 0x207a054c63b04f6 0x213c5178bef008a 0x1f463a40458146 0xe6a03ec3bf0196)))) (q (q (q (w 0x192c4f88261080e 0x165c03e88470152 0x21c44380450512 0x17407e80430232) (w 0x10044dd40038006 0xc24325400f801e 0x30ac1f08482808b 0x3434e836b01c6)) (q (w 0xc651405d877e 0x10c44340038086 0x225a001c003000e 0x146447181570b0e) (w 0x1f628d8b2c8087 0xffc44b40878d1e 0x167401780870147 0x84a043cb5f0006))) (q (q (w 0x2a60a78a191296 0x53c1088b5103e9 0xffc19e40b589b2 0x2d626c80b5112e) (w 0x256c01189eb0605 0x30bc1558b548177 0x92c611856f062a 0x2ccc3478509003a)) (q (w 0x21c2528b5f016a 0x2d7c58880a30006 0x21e0018087094a 0x1424f81830ce1) (w 0xbe421385ec8147 0x286458f80a9036a 0x2a626c8689029e 0xe7c0ab82ff0015)))))) (q (q (q (q (q (w 0x173a005c5670152 0x4bc325895b0046 0x16d412b823f08a2 0x72054c4eb047a) (w 0x2a41488acb0176 0x7ec5dc811d02d2 0xb0c34785091432 0x136400580a31572)) (q (w 0x13ac13785b48153 0x2fe2b082548177 0x6bc61189e9057a 0x2ec0fa82710372) (w 0x28641c980a9081a 0x28c26c814f06b2 0x32ca054c0030016 0x191432981fb128e))) (q (q (w 0xe4c45182c50d42 0xda41cf833b0c2a 0x21c051800b0152 0x15c0fa400b8006) (w 0xc043814f0422 0x154413340a98016 0x99a05dc4d90b6a 0x2c9418140c9841e)) (q (w 0xe9a065c95b0046 0x3dc5aa8a3100fe 0x742e680cb025a 0x2e6c5b6854703e6) (w 0x16d401780bb0192 0xffc1f0841307ca 0x2a41b488970ad2 0x136404380a30016)))) (q (q (q (w 0x4245400b8006 0x23bc44880c30572 0x1944033806d0bfe 0x1f343c287250c92) (w 0xdc41bc88c5102a 0x27ac0e181b68003 0x111451340879576 0xa142f182b30756)) (q (w 0x412e8259010e 0x1f343c284f70e4a 0xddc1bc8205102a 0x2d540ee85c506e2) (w 0xc206800b003a 0x1b040ec4087840e 0x1e1439280af05d6 0x77c46e807300ce))) (q (q (w 0x2fdc29e84a9045e 0x1714102806f118a 0x255c5d18b2d066a 0x1a6c329862d0c12) (w 0x28e20688a30d42 0x81c257801d16aa 0x21e001800b010e 0x2ce2054c5e50f99)) (q (w 0xa041a780010996 0x1aac284801d081a 0x62b3803d083e 0x15c43a085790271) (w 0x2be1be84430896 0x27c1b88001005e 0x159c1f681dd0152 0x2ee14d81388003))))) (q (q (q (q (w 0x159c1f68bef015d 0x23b4051802f185e 0x12bc00e8bf50002 0xa2402284228003) (w 0x2a404f83711042 0x1a4437440a383ba 0x27e453809f052e 0x108c32888ef1145)) (q (w 0x1f44421883d0512 0x409280a3013e 0x6001800b010e 0xa8a005cbef0da9) (w 0xdf4221898b0942 0x740d8802f11da 0x1ea043c2970ace 0x2c09480870512))) (q (q (w 0x1ee4f980030002 0x3ea03ec07d0a91 0x2a043c0f70982 0x24596409f8002) (w 0xa2402289468147 0x206c10280a31042 0x11601e801d00e6 0x205a054c0e51065)) (q (w 0x1140178bef0b3e 0x1ec00080030252 0x2ecc2734045813e 0x18242f489f11122) (w 0x1bc410582090ca6 0xa2451c89ad0b52 0x206c40a882109e6 0x10c41a740af9032)))) (q (q (q (w 0x1424140826b003a 0x2bc20f86ab0a06 0x1abc01e8bef1036 0x2a2057c1290942) (w 0x4a4057802f0546 0xc00080450942 0x4944f9809f00f6 0x11620482328003)) (q (w 0x10fc03dc31f1659 0x6745e2409f808a 0x7ac1f681f48153 0x4ea057c0570ace) (w 0x246458f8341142a 0x3262048b2d003a 0x136404f80a913dd 0x18940fd8372813f))) (q (q (w 0x64400e81c70197 0x27c25288191666 0x208414485f31852 0x45f782070192) (w 0x291204fc1290006 0x32659685ad0a3e 0x2f3c28f84d70cf5 0x10fc5a184a717ae)) (q (w 0x286a071cb510656 0x29bc280407b80f6 0x1ec3c3832b01c6 0x38e06480a916a2) (w 0x38e07184091231 0x3c62df85551501 0x2d5a07cc4431642 0x1ba046c0f7011a)))))))) (q (q (q (q (q (q (q (w 0x16fc00e82fd06f2 0x642aa821d027e 0x9f409a827b0076 0x132c26f80f9011a) (w 0x18e42ff8785102a 0x108c325891d0c92 0x6607188210512 0x38c410840901f1)) (q (w 0x107461480f08077 0x2a401d807b160e 0x192c31c891d0032 0x208414484230c92) (w 0x2f5a00cc81b01c6 0xee1ca85d10a56 0x18e452c855b13e9 0xec14084230c92))) (q (q (w 0x29bc40d89190f3e 0x2b1440c81c7094a 0x7201dc4a5003a 0x206401d88210616) (w 0x81c40d88150032 0x4001809f17de 0xc7c33840198252 0x127c53786af0a02)) (q (w 0x23608883a28077 0xefc0c780ab13dd 0x29640fd8388813f 0xaf416284990c8a) (w 0x1bbc04f86150512 0x17cc0e384431852 0x20640578821003a 0x185c4f5409f8076)))) (q (q (q (w 0xd3a071c44308da 0xa042848b510996 0x15c4355857b17ae 0xfb400e820501c6) (w 0xfc52640e38ace 0x1a94337822d02e2 0x114c17d81ed0596 0x30d42de8c1308ae)) (q (w 0x18e44b0891d11de 0x108c324864b0ca2 0x38c41082891472 0x206440a809f1036) (w 0x4a400c803b17de 0x109400185a3095e 0x2e00580198002 0x1aa450080d90a85))) (q (q (w 0x27e147803f877e 0x71c0fd807d1031 0x18ec324827d054e 0x1f63e686010bfe) (w 0x20c18f8667030d 0x7c235805b0dea 0x2b241fd80351632 0x225c03e81350182)) (q (w 0x27c07b80610e06 0x72c00e88210512 0xefc2be83ff0f9a 0xc2c1b58818803f) (w 0x1aa406c801d0f0e 0x1f3440a80f716ae 0xd60e58821051e 0x15044e285b1017d))))) (q (q (q (q (w 0x30410d8ac9060a 0x179c31c813504f6 0x745fb89370c92 0x72c4108289006a) (w 0xc1df801f1036 0x167c017401f8f9a 0x2c5f78817003e 0x609280010032)) (q (w 0x136402184a50169 0x661ff81068017 0xdfa00fc13f16fd 0xba01ac021157e) (w 0x2ec459040438852 0x1d416485ee80fb 0x20e22d87b280eb 0x20a04fc44312b1))) (q (q (w 0x14e408940838a16 0x2eec58d40b5808e 0x3c6003802e81c7 0x2633983490011) (w 0x29d202ac47500a9 0x23bc1d440f9945a 0x28408240fb8c7e 0x1f603e8c1a8143)) (q (w 0x3f63e480010eb5 0x3f2080c1d10a09 0x12fc1b24107868e 0x44e22485f28223) (w 0x3402082170589 0xafc18c898c8083 0x5b406f4115965a 0x23bc32c857a81bf)))) (q (q (q (w 0x2fdc24486510a12 0x110c28487588233 0x46414086ab0d0e 0x4761a283a08233) (w 0x47e2b8857916d5 0x1d9c3b781190ec1 0x72c0d841198eba 0x49e3d68a6a824b)) (q (w 0x49a094ca4f0a91 0x5cc5994127856e 0x9d4525413b82f2 0x51607489468283) (w 0x5e3f080170fa1 0x299a0a3c3bd0171 0x3bc3b7414d8006 0x2243b340ef85ba))) (q (q (w 0x3be3b9892501de 0x66c3ba87b50939 0x1dcc2ca892501d6 0x5343ad875d01de) (w 0x2492075c01d0006 0x53407587670112 0x1c49240898006 0x226001808901d7)) (q (w 0x1b22077c59d01e1 0x128c0448a2d165a 0x2194224814482af 0x32342cd82051072) (w 0x51600e84a304ca 0x211a0acc59b0ed5 0x55c0ac81450b36 0x48a0a2c71d02b6)))))) (q (q (q (q (q (w 0xd2428f82e11976 0x28c59686410636 0x48e2cf802f0147 0x1cea0abc7d70112) (w 0x10940f788fb0ab2 0x57e3e48089002a 0x239a0b1cb2d0111 0xca41b181630706)) (q (w 0x6240804165803a 0xc6c155819f0a12 0x2cb42b785b1017e 0xf0c11280d70a82) (w 0x1f440b2877d0dc6 0x1f842cf802f02be 0x1d6c3e9820502ae 0x543e487db0fae))) (q (q (w 0x35e0a2801d0112 0x2240a281230fdd 0x245e784da8203 0xc9426681050a42) (w 0x26044801504ca 0x28ca051c0a30111 0x142427e835f06d2 0x15ec15182e90502)) (q (w 0x211c1be84430d56 0xebc5f4859f040a 0x24051802f193a 0x7404480150202) (w 0x120a004c0d7028a 0x51c4d1810f1552 0x4145838225078a 0x22400a8047064a)))) (q (q (q (w 0x1bfc44a8b2c8147 0x743ae809900c2 0x58c04c41018112 0x51400480d70146) (w 0x1dd444a84e8821f 0xc2444a84588247 0x8144a3864b0512 0x51c44a820c828f)) (q (w 0x263a091c01d0246 0x740808123112a 0x51406b80090146 0x22542694009821e) (w 0x2600e810f0012 0x24044859d0085 0x2cb40bb86be8147 0x104280831b0652))) (q (q (w 0x132453785fd0d5e 0x5400480a3093e 0x101436440098112 0x35e04480090147) (w 0x40637f82150e79 0x242b387c513ad 0x41206bc0d70112 0x22400a832508be)) (q (w 0x18408041058012 0x43e20283da8203 0x41406b80890012 0x416202809881af) (w 0x48e0448405040d 0x22400a83250141 0x13c09180088143 0x2600480d70142))))) (q (q (q (q (w 0xba44608a5f0589 0x33407a84130066 0x1c00a8bb70e32 0x11f413681490902) (w 0x11c03e81788067 0x224240801504ca 0x286077800880fb 0x17f402081530e31)) (q (w 0x1f4050849f14de 0x1c04480150066 0x1542fc40418012 0x224004804100fb) (w 0x4541e086928013 0x11c00a86c90b36 0xc2c43240418112 0x2f042cd81308143))) (q (q (w 0x2400e815b0082 0x11c0448015013a 0x289c1cb848e81af 0x1bcc061855d0572) (w 0x17fc31c88ef1122 0x1bca07ac6490ca2 0x189c191863b043a 0x231412e82eb0302)) (q (w 0x19c141828501ea 0x22943968abb00da 0x1e5442988471072 0x166c10281c7081a) (w 0x2246468bc10d92 0x56c38e801d0012 0x1a4a06bc15901ae 0x5402382cd037a)))) (q (q (q (w 0x2425080f58112 0x23bc013411581ae 0xcdc0e0863f1196 0x19b42d5821b082e) (w 0x1e04250801d03aa 0x5400480d70bee 0x8040c040278112 0x4c60ca81f90646)) (q (w 0x23c5a28901082d 0x5163f487c90122 0x180404b863b082d 0x1f240a281350d16) (w 0x18aa04bc7e9035a 0xa2c04b813116c2 0x142c224835b051a 0x1e0401b80270ff2))) (q (q (w 0x1fa42cf802f0bee 0x1fc40a187eb035a 0x1dfc3f687f30fde 0x7404480150f92) (w 0x9e00480d7022a 0x70415488cb0179 0x159c0ea85ab066e 0x1df43ed84a1003a)) (q (w 0x1f5c2cf802f0bee 0x259a04bc089002a 0x81423f84b3096e 0x14ec5b086cc817b) (w 0x12c048842c828b 0xb3c19185ff11fa 0x1a54245404b80da 0x51426781810096))))))) (q (q (q (q (q (q (w 0x112408b82950526 0x81404b87e10a16 0x1f6c3eb87d30fa2 0x743bd87d50fb2) (w 0x7452e82a88097 0x232c4c788890112 0x8940bb83370382 0x159c0ea866d0b56)) (q (w 0x35c2508089002a 0x7401382050012 0xddc47e80788123 0x424324851106f2) (w 0x251c14486e9006e 0x21b40098ad31076 0xc7416040799092 0x3e06a8401001e))) (q (q (w 0x24c422283ad1689 0x4d41bc86010566 0x3c39a80c313ca 0x143425981930bc6) (w 0xdc05e847f0262 0x8140e3885b0f52 0x67a007c0610e2e 0x95c12a816f0342)) (q (w 0x231410d80c1011e 0x179c324827f1122 0x189c31588a10c76 0x2aec1418285001e) (w 0x5462c885b1086 0x740e382050112 0x12b42888836801f 0x8ec007830b0512)))) (q (q (q (w 0x741028089002a 0x214c050400f8bee 0x1e40e38095001e 0x81404883db0bee) (w 0x22400a801d06ae 0x35c08a80270096 0x704465400f8012 0x540ea85ab066e)) (q (w 0xa2407d827c806f 0x1b0c01b8873011f 0x10dc03080630e22 0x3c4258bad107a) (w 0x7408a80270096 0x242508089002a 0x22b4154400f81ae 0x19b41128177006e))) (q (q (w 0xc2c10287750ace 0x1dbc3b3876b0eda 0x3c3ad87690eba 0x22400a84a101ae) (w 0x15aa007c01d0012 0x18da013c0890852 0x20c268873d0886 0x15bc60089610dce)) (q (w 0x12641eb85410ff2 0x1e0411282cd078a 0x47a01bc015008e 0x19ac3fc856707da) (w 0xbc1be807f0886 0x9c01b87e90852 0x1f243f987f10fd6 0x3c00e80090112))))) (q (q (q (q (w 0x17f400c802e804f 0x3c04484a50b3a 0xf4437e40198012 0xf142a0856900c2) (w 0x54023877d044a 0x22201bc01d0112 0x2a2412a404b8852 0x1de416280e7097e)) (q (w 0xef41eb80210cda 0x20e11283d700ff 0x12c04480150efa 0x24600780090032) (w 0x15f409c80390ae1 0x12c048800d12fa 0x3c044856707da 0x5c02140398032))) (q (q (w 0x3c04480370072 0xf141eb40378032 0x5dc2964039844a 0x11c01c804382f2) (w 0x31c201cc567002a 0x1a2426d83431392 0xf5c09c82490ae2 0x10a44be81d50afa)) (q (w 0xe4007856707da 0x20a025c0890032 0xe4025800d0242 0x6400780090112) (w 0x20e11d87908097 0x110c22d86370e95 0x251c325891d0b7e 0x246424886d0512)))) (q (q (q (w 0x1c2c38b830b0e11 0x15a4048806107a2 0x8941e285410ade 0x22400a80470106) (w 0xc2a048c01d040a 0x25e0848c59106e 0xd9c1b480c701e5 0x57416d89df0e6a)) (q (w 0xf1c1ef8491025a 0x146028802f074a 0x23041b2804d1539 0x2e604480b90143) (w 0x18e4314864903c5 0x2e410d827f0c7a 0xdf438b844300a2 0xa040118283050a))) (q (q (w 0x216c421802f00c2 0x22c42148abb0f52 0x20c0e38095012e 0x22400a835700f2) (w 0x24400e8205095e 0x9c00c80370096 0x2122028c009001e 0x7c4159407981ba)) (q (w 0x4fc0c08447088a 0xc8c141828506fa 0x216c421806d00ce 0x25c4588abb0f52) (w 0xbc03c81c7012a 0x244028808b0242 0x2410280370096 0x64013800f003a)))))) (q (q (q (q (q (w 0xb0c04f837c806f 0x1c4421480a1005e 0x20f403180610d86 0x542b38039086e) (w 0x243ed801d0112 0x10a40ed802e8097 0x1f6c0448047107a 0x27421b806280a3)) (q (w 0x12c43980510d86 0x9c00c80371096 0x660078089002a 0x17ea013c4291931) (w 0x1b9434485710972 0x7541eb857d0492 0x1fa01bc56707da 0xdc4be800d044a))) (q (q (w 0x1dd401384290072 0x1dbc3b3876d0616 0x643ad87690eba 0x740048089001e) (w 0x2f9c10a874a801b 0x340048089003a 0x66091800c801f 0x75c25084050761)) (q (w 0x15c40e240278ace 0x1864010897d014e 0x9c20280370236 0x860eb80390d0a) (w 0x24250801901e9 0x64010810e804f 0x9c0448009001a 0x22431b80b4804f)))) (q (q (q (w 0xd42d782548073 0x5e4021817702e6 0x5402389bd0072 0x5a01ac0891362) (w 0x101401780090042 0x6401380350112 0xac0804017801a 0x8400e87f90fd2)) (q (w 0x224202802f0012 0x3400c8027006a 0x8c10a87168073 0x31646418abb00c2) (w 0x3a021c089003a 0xbc004883b0056 0x9c01a8089080a 0xb2a007c00d0032))) (q (q (w 0xce411582f307aa 0xb641a784f90b7a 0x142c05689f50a3a 0x255c06f800f038e) (w 0x228431c8961123a 0x251c324864b0c9e 0x842d180430512 0xd425780890012)) (q (w 0x5c0068019004e 0x3e00e8039040a 0xac4d582150e99 0x10dc41e88731162) (w 0x5c01c800f175a 0x9c202802f006a 0x2404480190042 0x2fea007c00d003a))))) (q (q (q (q (w 0x6c25981971712 0x28cc31281a505e6 0x1dd43268289069e 0x8140e380190042) (w 0x1d6c3ae876f0eda 0x2242d1800d001e 0x3bc006c01d0012 0x5e2cf83ba801f)) (q (w 0x4ac05d401981e2 0x181c59d841b07da 0x36a010c26d0ace 0x1bb2013c47d008e) (w 0x9545fe88c10222 0x89406680b30826 0x9b40a481370e32 0x34013847d0042))) (q (q (w 0x282015c089002a 0x11f40a4802b0826 0xb2a015c089001a 0x16f428e823105e6) (w 0xce43f5854d0f32 0xd6c4c98449089a 0x192431e89570a16 0x71c13e86390dce)) (q (w 0xac14080a5006b 0xb5c0138c510212 0x2f5400780190042 0x168c00e847d068e) (w 0x7240048089002a 0x2240e48055001a 0x1c1d74039801a 0x11fc00d80748087)))) (q (q (q (w 0x1bc4086810b0c5a 0x162c14089ad006a 0x10c010802b05ae 0x1dc007802718a2) (w 0xd5c23e84810292 0x3404480150b46 0x71c3ae876f0eaa 0x1d6c00e80090eda)) (q (w 0x224006807d0072 0x3e42cd88648013 0x251a006c4a30012 0x112407480fb03ee) (w 0x166c45288471072 0x1c74006815b0512 0x36251801d04ca 0xa044a18221016d))) (q (q (w 0x16cc2d6869317ca 0x15dc02685291576 0x149438681fb0a8a 0xffc03085c90702) (w 0x22943f781c7165a 0x1042cd8bc10d92 0x2400e80150e3a 0x2cb2007c00d0112)) (q (w 0x2404486c90f5a 0x20e40e3808e8037 0x1f5c43288a5108e 0x6c0ad859b1782) (w 0x3600e800d001e 0x174a007c1cd14e9 0x149c0a7848718ca 0x12945998a6f177e))))))))) (q (q (q (q (q (q (q (w 0x2d445a48427001e 0xe3c0dd401b89b2 0x7403086fd004f 0x341e482068057) (w 0x22006c0090112 0x25da007c089001e 0x12840ea85ab066e 0x240448015001e)) (q (w 0x3c0b183da801f 0x2401aca99061e 0x12840934039801a 0x1df41138b2c8083) (w 0x10400a83db0bee 0x22401c800d001e 0x13438b40438012 0x1842025c7ab00c2))) (q (q (w 0x2cb41c08781009a 0x10402180990bee 0x24006800f0072 0x14600e8089002a) (w 0xe043c6804d08b1 0x4c0268be680ab 0x22c40fd81288027 0x4e1c08013038e)) (q (w 0x144009810900a9 0x17dc59683810096 0xe402080430132 0x740448015001e) (w 0x1a3a009c00d0012 0x15a4535897f0962 0x2bc11283c50a82 0xe600a80470276)))) (q (q (q (w 0x1a245a483d91511 0xde1e484d9006e 0xdf403080270f2d 0xac00e88511086) (w 0x1fac07287e8804f 0x5a40438b3e8087 0xf941b4838f0e52 0x15c5358ab90826)) (q (w 0x10c41a85f30886 0xe401b802b004e 0xf24017800d05da 0x4c004808909b2) (w 0x12e26c8184808f 0x11c1c78113131d 0x9c021804b1572 0xbb401c80370056))) (q (q (w 0x4c26c83c9005e 0x224004801d001a 0xd4009c159001b 0x1d5c33c40278012) (w 0x33c2fb8b2d12fe 0x3ec4fa821b075e 0x1dd402082890eca 0x9c3b68013001e)) (q (w 0x224004801d002a 0x343b3875d0eb6 0x9e1e48c988027 0xdc3b281130ee9) (w 0x4c01385850072 0x343ad875d0ece 0x502006c0090112 0x4e26c80290036))))) (q (q (q (q (w 0x4c04480a30019 0x24006838b0112 0x2411a80888027 0x1df402688e68037) (w 0x541ed85f7165a 0x22400d81510716 0x74009800f001a 0x3c0a881050012)) (q (w 0x4c004800d0112 0x103c08e89d6801f 0xe2c044800f0d1e 0x182c007c009001a) (w 0x14c2009c089001a 0xa434783750096 0xe2c007801302fe 0x360048089001a))) (q (q (w 0x13429480110e31 0x98c59d84130b1a 0x1c00a83bb0066 0x5242bb838f08fa) (w 0x16c11e812e801f 0x109c59d81f5048a 0x13640a7841b1846 0x9b41c78577001e)) (q (w 0x2423e84810292 0x1f400681370112 0x126c004c089001a 0x3e20e8678801b) (w 0xa7a008c46d00f6 0x174433c89d100a6 0x1224221850900f6 0x1cdc0b3828711ea)))) (q (q (q (w 0x2a45a88b4f0022 0x166c3b58c990192 0x8143b3876106e2 0x460048001020e) (w 0x1a842e886530109 0x2cb41fb851f08f6 0x4c24987368027 0x326420680110eca)) (q (w 0xdc46658773040a 0x41c3b787670ec2 0x2400e800d0002 0x1ec00787368023) (w 0x2a45c8844308b6 0x19443b284cb11de 0x251c3748a970ed6 0x443ba859b1932))) (q (q (w 0xdc41028ccb0ee6 0x43b0876f0ece 0x2400e8107001a 0x194447783f6801f) (w 0x53408c8775128e 0x1dbc3b38585040a 0x34000875b0ec2 0x3e004801d001e)) (q (w 0xdc42528b8b00dd 0xdb445087890322 0x740e3859b0ed6 0x1d843b787670eda) (w 0x3c07e800d0002 0x45b1400d8012 0x1dca000c01d0012 0xc2c66587750232)))))) (q (q (q (q (q (w 0x1dbc3b3876d06e2 0x1d6c3b4875d0ec2 0x3c006801d0002 0x187c3e6400d8012) (w 0x185c55d400f8012 0x243e6890b001e 0x460048b62801f 0x3102009c009169d)) (q (w 0x101401780158b3e 0x53400e800d0012 0x6e006814d0c16 0xc5c39b828705b1) (w 0x2d3c3aa80c50be2 0x1d742ca8205179a 0x1dcc492876f0eb6 0x6c257800d0012))) (q (q (w 0x1014013c01d0006 0x71c5cc4029801a 0xba015c2051576 0x13a019c59d0052) (w 0x18bc39e40358076 0x1f243ae87210286 0xa043558022806f 0x2964049801e8073)) (q (w 0x1c40e389f51576 0x37c039876d00d6 0x228431c8c2511ba 0x8145fb86490bfe) (w 0x10544de8039006e 0x12bc004853f00be 0x7401a8029005e 0xcc006801b004e)))) (q (q (q (w 0x7e00e8009169e 0x8e011890d0071 0x8c46e8cb70055 0x2429f8415001e) (w 0xd400f8011040a 0x6c019800d004e 0x2400e8b4f003a 0x3ac006c0090446)) (q (w 0x64006400f8006 0x6629f85f88023 0x46006800f0022 0x6e0a4841902a9) (w 0x3200fc00d001e 0x73c04d402381de 0x29bc55285db070a 0xec24f80051696))) (q (q (w 0x6aa002c1370012 0x1e240c884c70996 0x1aec4b0862d0d8a 0x71c16b80090f72) (w 0x9e006834717aa 0x3144166808d0e31 0x9c60080310932 0x243dc800705ca)) (q (w 0x2f5416b83470902 0x17a413f4029801a 0x2c429d80f70d9e 0x168404084c503f6) (w 0x1c09b8a7d0996 0x120402d8009068e 0x34412a821b005a 0xae0ce847d04da))))) (q (q (q (q (w 0x2e7c2da84b9004d 0x9b41a38499017e 0x4f45ea850b08fa 0xec2013c00d05ae) (w 0x9c53e802b0b5a 0x142c014819d01a2 0x16c0028bd5038e 0xb5c20d8413058a)) (q (w 0xd1c00e80230042 0x1c004847d0902 0x34007813d0022 0x3c00f8019003e) (w 0xc3014005801a 0x162c1df814a800f 0xa244928afb0886 0x1d743ad87730eea))) (q (q (w 0x3600480030ece 0xf42bc82ef16d1 0x1614006892502f6 0x40c1c88009000e) (w 0x1e0028003029a 0x945c9830716d1 0x40c00380d1005a 0x1e0018005029a)) (q (w 0x8440c5836902e9 0x3fc2bc82ef16d2 0x36006817b007a 0x1d9c3b985950b86) (w 0x243b0892501c6 0x3e0018005029a 0x6741cc82f914e1 0x38c00780118156)))) (q (q (q (w 0x14003814d124a 0x3449240078006 0x243b085950b86 0x1d9c0a68773000a) (w 0x44001800702c2 0x5740b0814d124a 0x72003c003000e 0x32da003c0070026)) (q (w 0xcb2006c0f70d52 0xa9412d848b0bc6 0x7fc4778649146e 0x2aec31f863903fa) (w 0x3143b3800d04fa 0x3540e380650df2 0x1dcc2ca8925179a 0x243b087690eaa))) (q (q (w 0x1d6c3ae8737050e 0x110c237400d8006 0x3dc65b818f01da 0x23bc5e681c704fa) (w 0x165449285c30c72 0xc5c3c986490ca2 0xa1c00e814d001a 0x1d6c3b980070e6e)) (q (w 0x3ac00480030eba 0x420280038006 0x740048014800f 0x1c6a006c007005e) (w 0x11ac58c400f881a 0x36459686a91526 0x14092805d0cf2 0xefc004828f0006))))))) (q (q (q (q (w 0x7f40ff80d28023 0x18e445888ef0c92 0xfc13c80f70c7e 0x1db418281c70436) (w 0x1da43aa80110942 0xa3c00e800f0ec2 0x166c09287750512 0x14004876b0ece)) (q (w 0x343ae875b0006 0xa240fe89ea8023 0x7ec28481b28027 0x2cac4a385c10df2) (w 0x1a8434b8653123a 0x1a412e80130092 0x1ed414487690eaa 0xffc3ba80110eca))) (q (q (w 0x1d6c3b3859b024a 0x1dac00487610eba 0xc006801d001e 0xebc0018405000a) (w 0x2c5a7400d801a 0x1c103400b800a 0x15844f48254800f 0x7d461181af0372)) (q (w 0x101459b805704ce 0x1c207813316f2 0xc26c80090002 0x2a000c005001a) (w 0x107409d40078012 0x2e26c80a900f6 0x71c59981910195 0x1dd4144876d094a)))) (q (q (q (w 0x162c0058736801f 0x1dd43b385f308b6 0x32640078045080a 0x34002801d000e) (w 0x43ae875b0006 0x53c24389cc800f 0x44c3b2400b86ea 0x225c3b383e10dde)) (q (w 0x1be45c98a19073a 0x74005877500ca 0x1d84003858500ae 0x34000875b0eba) (w 0x600180050012 0x40c0fa400781de 0x11f400b805700b2 0x6c003841101c2))) (w 0xc000813701e2 0xa 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h59 h91 h95 h97 h108 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4085,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1189,(R u108 Z2253 108),Z3462⟩,⟨(R Z401 u71 71),Z1500,Z2380,Z3716⟩,⟨Z630,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3904⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,Z2997,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z1264 91),(R u108 Z2273 108),Z3524⟩,⟨(R u65 Z447 65),(R (R Z1548 u93 93) u96 96),(R (R Z2537 u97 97) u114 114),Z3764⟩,⟨Z695,Z1887,Z2788,(R Z3925 u96 96)⟩,⟨Z970,Z2060,(R u59 (R Z3042 u27 27) 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4131,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z512,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨Z782,(R u98 Z1932 98),Z2897,Z3949⟩,⟨Z1023,Z2103,(R (R Z3201 u61 61) u64 64),(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4155,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1413,Z2358,Z3644⟩,⟨(R Z587 u44 44),Z1791,Z2682,Z3861⟩,⟨Z818,(R (R Z2006 u71 71) u111 111),Z2947,(R Z3969 u79 79)⟩,⟨(R u18 Z1095 18),(R u108 (R u98 Z2154 98) 108),Z3327,(R Z4064 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,(R u108 Z2257 108),Z3467⟩,⟨Z405,Z1504,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3733⟩,⟨Z634,(R u98 Z1841 98),Z2753,Z3909⟩,⟨(R u82 Z906 82),Z2044,Z3004,Z3995⟩⟩,⟨⟨⟨Z150,Z4118,Z150,Z150⟩,Z1288,Z2294,Z3540⟩,⟨Z455,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨Z720,Z1894,Z2795,Z3930⟩,⟨(R u18 Z982 18),Z2068,(R u59 Z3080 59),Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4136,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 (R u91 Z1368 91) 95),Z2332,Z3614⟩,⟨Z525,Z1751,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z786,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z3955⟩,⟨Z1043,(R Z2114 u97 97),Z3223,(R (R Z4050 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4159,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1428 91),Z2363,Z3654⟩,⟨(R u108 Z598 108),(R Z1796 u97 97),Z2692,Z3874⟩,⟨(R (R Z828 u79 79) u96 96),Z2011,(R (R Z2960 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3339,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,(R u108 Z2262 108),Z3493⟩,⟨(R u1 Z421 1),Z1512,(R (R Z2461 u44 44) u64 64),Z3741⟩,⟨Z653,Z1868,Z2762,Z3914⟩,⟨Z917,Z2051,(R Z3016 u114 114),Z4000⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,(R u18 Z1303 18),(R (R Z2302 u47 47) u61 61),Z3555⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1669 1) 34),(R u59 Z2596 59),Z3801⟩,⟨(R u7 Z726 7),(R Z1903 u97 97),(R Z2804 u114 114),Z3937⟩,⟨(R u82 Z999 82),Z2083,(R u108 Z3113 108),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z275,Z4140,Z275,Z275⟩,(R u91 Z1381 91),Z2339,Z3618⟩,⟨(R u91 Z546 91),Z1770,Z2664,Z3847⟩,⟨Z791,(R u98 Z1949 98),(R u59 Z2914 59),Z3959⟩,⟨(R (R Z1070 u87 87) u93 93),(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128),(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4163,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1440,Z2368,Z3670⟩,⟨(R u108 Z610 108),(R u34 Z1803 34),Z2700,Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,Z2966,(R Z3978 u79 79)⟩,⟨(R u82 Z1120 82),(R (R Z2192 u44 44) u47 47),Z3385,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4109,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1233 u87 87) u96 96),(R u108 Z2268 108),Z3500⟩,⟨(R u65 Z434 65),Z1525,Z2488,Z3760⟩,⟨(R (R Z670 u79 79) u93 93),Z1880,Z2781,Z3918⟩,⟨(R u91 Z952 91),Z2055,(R u63 (R u59 Z3024 59) 63),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4127,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z497,(R u34 Z1719 34),Z2623,Z3808⟩,⟨Z778,(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64),(R Z3943 u87 87)⟩,⟨(R u82 Z1009 82),Z2094,Z3197,(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,Z1406,Z2344,Z3633⟩,⟨(R u91 Z558 91),Z1780,Z2678,Z3854⟩,⟨Z796,Z1959,(R u59 Z2926 59),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u18 Z1083 18),(R u108 (R u98 Z2145 98) 108),Z3319,(R Z4060 u93 93)⟩⟩,⟨⟨⟨Z391,Z4167,Z391,Z391⟩,(R (R Z1469 u31 31) u61 61),Z2374,Z3694⟩,⟨Z621,(R u108 (R u98 Z1827 98) 108),(R (R Z2724 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,Z2989,(R Z3982 u87 87)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2211,Z3439,(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4091,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1190,(R u108 Z2254 108),Z3463⟩,⟨(R Z402 u71 71),Z1501,Z2381,Z3719⟩,⟨Z631,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3906⟩,⟨(R u82 Z901 82),Z2041,Z2998,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1265 91),(R u108 Z2275 108),Z3525⟩,⟨(R u65 Z449 65),(R (R Z1628 u31 31) u64 64),(R (R Z2538 u97 97) u114 114),Z3765⟩,⟨Z700,Z1888,Z2789,Z3926⟩,⟨(R u18 Z972 18),Z2063,Z3071,Z4012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4132,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1332 82),Z2329,Z3602⟩,⟨Z513,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z783,(R u98 Z1936 98),Z2901,Z3950⟩,⟨Z1025,Z2106,Z3220,(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4156,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1418 u27 27),Z2359,Z3649⟩,⟨(R Z588 u44 44),Z1792,Z2683,Z3866⟩,⟨Z821,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2948,(R Z3970 u79 79)⟩,⟨(R u82 Z1103 82),(R u108 (R u98 Z2157 98) 108),Z3328,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,(R u108 Z2258 108),Z3488⟩,⟨Z406,Z1507,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3735⟩,⟨Z637,Z1852,Z2755,Z3910⟩,⟨(R u82 Z907 82),Z2045,Z3007,Z3996⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,(R u18 Z1290 18),(R (R Z2297 u47 47) u61 61),Z3542⟩,⟨Z460,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨Z721,Z1898,Z2799,Z3931⟩,⟨(R u18 Z983 18),Z2070,(R (R Z3097 u44 44) u64 64),Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4137,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 (R u91 Z1372 91) 95),Z2333,Z3615⟩,⟨(R Z536 u27 27),Z1752,Z2647,Z3830⟩,⟨Z787,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3956⟩,⟨Z1044,(R Z2115 u97 97),(R (R Z3224 u125 125) u128 128),(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4160,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1429 91),Z2364,Z3661⟩,⟨(R u108 Z600 108),Z1799,(R Z2696 u114 114),Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),Z2013,(R (R Z2961 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨(R u82 Z1113 82),Z2170,Z3341,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4105,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1229 u87 87) u96 96),(R u108 Z2265 108),Z3495⟩,⟨(R u1 Z423 1),Z1513,(R u108 Z2472 108),Z3756⟩,⟨(R (R Z665 u79 79) u93 93),Z1872,Z2768,Z3915⟩,⟨Z924,Z2052,(R Z3017 u114 114),Z4003⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,(R u18 Z1305 18),Z2309,Z3560⟩,⟨Z486,(R u34 Z1714 34),(R u59 Z2603 59),Z3803⟩,⟨(R u7 Z735 7),(R Z1904 u97 97),(R Z2805 u114 114),Z3938⟩,⟨(R u82 Z1000 82),Z2088,(R u108 Z3117 108),(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z276,Z4141,Z276,Z276⟩,(R u95 (R u91 Z1384 91) 95),Z2341,Z3619⟩,⟨Z547,Z1777,Z2665,Z3848⟩,⟨Z793,(R u98 Z1950 98),(R u59 Z2915 59),Z3960⟩,⟨(R (R Z1075 u87 87) u93 93),(R u34 Z2125 34),(R Z3229 u128 128),(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4164,(R u7 Z320 7),(R u7 Z320 7)⟩,(R Z1446 u96 96),Z2369,Z3680⟩,⟨(R u108 Z611 108),(R u34 Z1811 34),Z2710,Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,Z2972,(R Z3979 u79 79)⟩,⟨(R u82 Z1121 82),(R u108 Z2198 108),Z3417,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4110,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1235,(R u108 Z2269 108),Z3505⟩,⟨(R u65 Z437 65),Z1545,Z2499,Z3761⟩,⟨Z681,Z1881,Z2782,(R Z3919 u79 79)⟩,⟨Z953,Z2056,(R u63 (R u59 Z3029 59) 63),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4128,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3591⟩,⟨Z498,(R u34 Z1720 34),Z2624,Z3809⟩,⟨Z779,(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),(R Z3945 u93 93)⟩,⟨(R u82 Z1011 82),Z2096,(R (R Z3198 u61 61) u64 64),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1407,Z2345,Z3635⟩,⟨(R Z560 u79 79),Z1782,Z2679,Z3856⟩,⟨Z797,(R u7 Z1962 7),(R u59 Z2927 59),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u18 Z1087 18),(R u98 Z2148 98),Z3321,(R Z4061 u93 93)⟩⟩,⟨⟨Z392,(R (R Z1470 u31 31) u61 61),Z2375,Z3697⟩,⟨Z622,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),(R Z3900 u87 87)⟩,⟨(R u18 Z887 18),Z2031,Z2992,(R Z3985 u93 93)⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3451,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4093,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1191,(R u108 Z2255 108),Z3464⟩,⟨(R Z403 u71 71),Z1502,Z2435,Z3721⟩,⟨Z632,(R u108 (R u98 Z1839 98) 108),(R (R Z2750 u119 119) u125 125),Z3907⟩,⟨(R u82 Z902 82),Z2042,Z3001,Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1277 91),Z2276,Z3536⟩,⟨(R u65 Z450 65),(R (R Z1629 u31 31) u64 64),(R (R Z2539 u97 97) u114 114),Z3773⟩,⟨Z718,Z1892,Z2793,Z3928⟩,⟨(R u18 Z974 18),Z2064,(R u59 Z3073 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4133,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1334 82),Z2330,Z3603⟩,⟨Z517,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z3826⟩,⟨Z784,(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨Z1032,Z2109,Z3221,(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4157,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u91 Z1423 91),Z2361,Z3651⟩,⟨(R Z590 u44 44),(R Z1794 u97 97),Z2690,Z3868⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2958,(R Z3971 u79 79)⟩,⟨(R u82 Z1107 82),(R u108 (R u98 Z2158 98) 108),Z3335,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4101,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1202,(R u108 Z2259 108),Z3489⟩,⟨(R u1 Z411 1),Z1509,(R (R Z2459 u47 47) u64 64),Z3738⟩,⟨Z638,Z1866,Z2756,Z3912⟩,⟨(R u82 Z910 82),Z2046,Z3010,Z3998⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3543⟩,⟨Z471,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z722,(R Z1900 u97 97),(R Z2800 u114 114),Z3934⟩,⟨(R u18 Z985 18),Z2071,(R u108 Z3111 108),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4138,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u95 (R u91 Z1378 91) 95),Z2335,Z3616⟩,⟨(R u91 Z541 91),Z1753,Z2653,Z3831⟩,⟨Z789,(R u98 Z1944 98),(R Z2911 u128 128),Z3957⟩,⟨Z1046,(R Z2116 u97 97),(R (R Z3225 u125 125) u128 128),(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4161,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u91 Z1430 91),Z2365,Z3663⟩,⟨(R u108 Z606 108),(R u34 Z1800 34),(R Z2697 u114 114),Z3877⟩,⟨(R u18 (R u1 Z836 1) 18),Z2016,(R (R Z2964 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R u82 Z1115 82),(R u59 Z2184 59),Z3378,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4106,Z88,Z88⟩,(R (R Z1230 u87 87) u96 96),(R u108 Z2266 108),Z3496⟩,⟨(R u1 Z424 1),Z1515,(R u108 Z2479 108),Z3758⟩,⟨(R (R Z667 u79 79) u93 93),Z1874,Z2778,Z3916⟩,⟨Z936,Z2053,(R u63 (R u59 Z3019 59) 63),Z4005⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4124,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1306 18),Z2311,Z3561⟩,⟨Z488,(R u34 Z1715 34),(R u59 Z2608 59),Z3805⟩,⟨(R (R Z747 u31 31) u47 47),Z1905,Z2859,Z3939⟩,⟨(R u82 Z1007 82),Z2091,(R (R Z3119 u123 123) u128 128),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z277,Z4145,Z277,Z277⟩,(R (R u91 Z1391 91) u123 123),Z2342,Z3620⟩,⟨(R u91 Z548 91),Z1778,Z2666,Z3849⟩,⟨Z794,Z1955,(R u59 Z2916 59),(R Z3961 u79 79)⟩,⟨Z1076,(R u34 Z2134 34),Z3317,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4165,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1453,Z2370,Z3682⟩,⟨Z612,(R Z1824 u44 44),(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,Z2977,(R Z3980 u79 79)⟩,⟨Z1126,(R u108 Z2200 108),Z3427,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4111,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1254,(R u108 Z2270 108),Z3517⟩,⟨(R u65 Z443 65),Z1546,Z2512,Z3762⟩,⟨Z692,Z1882,Z2783,(R Z3922 u87 87)⟩,⟨(R u91 Z963 91),Z2057,(R u63 (R u59 Z3030 59) 63),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4129,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨(R Z509 u66 66),(R u34 (R Z1729 u2 2) 34),Z2630,Z3813⟩,⟨Z780,(R u34 Z1922 34),(R (R Z2883 u55 55) u64 64),(R Z3946 u96 96)⟩,⟨(R u82 Z1012 82),Z2100,(R (R Z3199 u61 61) u64 64),(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z289,Z4153,Z289,Z289⟩,Z1411,Z2356,Z3639⟩,⟨Z565,Z1789,Z2680,Z3857⟩,⟨Z814,(R (R Z1979 u47 47) u55 55),(R u59 Z2928 59),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3323,(R Z4062 u93 93)⟩⟩,⟨⟨Z398,(R (R Z1471 u31 31) u61 61),Z2376,Z3703⟩,⟨Z624,(R u98 Z1829 98),Z2732,(R Z3902 u93 93)⟩,⟨(R u18 Z890 18),Z2033,Z2994,(R Z3986 u93 93)⟩,⟨Z1184,(R u108 Z2250 108),Z3452,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,(R u108 Z2256 108),Z3465⟩,⟨(R Z404 u71 71),Z1503,Z2450,Z3724⟩,⟨Z633,(R u108 (R u98 Z1840 98) 108),(R (R Z2752 u119 119) u125 125),Z3908⟩,⟨(R u82 Z903 82),Z2043,Z3003,Z3994⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4116,(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1286 u93 93),Z2283,Z3538⟩,⟨(R u65 Z452 65),(R (R Z1630 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨Z719,Z1893,Z2794,Z3929⟩,⟨(R u18 Z981 18),Z2065,(R u59 Z3075 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4135,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1337,Z2331,Z3613⟩,⟨Z519,Z1746,(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨Z785,(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z3952⟩,⟨Z1038,(R Z2112 u97 97),Z3222,(R Z4033 u87 87)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4158,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u91 Z1424 91),Z2362,Z3652⟩,⟨(R u108 Z595 108),(R Z1795 u97 97),Z2691,Z3873⟩,⟨(R (R Z826 u79 79) u96 96),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),(R Z3972 u79 79)⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3337,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1224,(R u108 Z2261 108),Z3491⟩,⟨(R u1 Z420 1),Z1510,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3739⟩,⟨Z651,Z1867,Z2757,Z3913⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2047,(R Z3015 u114 114),Z3999⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨Z472,(R u34 (R u1 Z1668 1) 34),Z2594,Z3800⟩,⟨Z723,(R Z1901 u97 97),(R Z2802 u114 114),Z3936⟩,⟨(R u82 Z997 82),Z2077,Z3112,(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4139,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u95 (R u91 Z1379 91) 95),Z2337,Z3617⟩,⟨Z542,Z1769,Z2654,Z3832⟩,⟨Z790,(R u98 Z1948 98),Z2912,Z3958⟩,⟨Z1059,Z2117,(R (R Z3226 u125 125) u128 128),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4162,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1436,Z2367,Z3665⟩,⟨(R u108 Z607 108),(R u34 Z1802 34),(R Z2699 u114 114),Z3878⟩,⟨(R u18 (R u1 Z838 1) 18),Z2017,Z2965,(R Z3977 u79 79)⟩,⟨(R u82 Z1119 82),(R u59 Z2186 59),Z3384,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1232 u87 87) u96 96),(R u108 Z2267 108),Z3498⟩,⟨(R u1 Z426 1),Z1516,(R (R Z2485 u111 111) u128 128),Z3759⟩,⟨(R (R Z668 u79 79) u93 93),Z1875,Z2779,Z3917⟩,⟨(R Z941 u27 27),Z2054,(R u63 (R u59 Z3023 59) 63),Z4006⟩⟩,⟨⟨⟨Z194,Z4125,Z194,Z194⟩,(R u18 Z1308 18),Z2320,Z3582⟩,⟨Z491,(R u34 Z1716 34),(R u59 Z2609 59),Z3806⟩,⟨Z777,(R u34 Z1906 34),Z2871,(R Z3940 u79 79)⟩,⟨(R u82 Z1008 82),Z2093,Z3177,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z282,Z4147,Z282,Z282⟩,Z1394,Z2343,Z3632⟩,⟨(R u91 Z554 91),Z1779,Z2671,Z3850⟩,⟨Z795,Z1958,Z2922,(R Z3962 u79 79)⟩,⟨(R u18 Z1077 18),(R u34 Z2137 34),Z3318,(R Z4059 u93 93)⟩⟩,⟨⟨⟨Z353,Z4166,Z353,Z353⟩,Z1455,Z2371,Z3688⟩,⟨Z618,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,Z2978,(R Z3981 u87 87)⟩,⟨(R u7 Z1132 7),(R u108 Z2205 108),Z3432,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1259 u27 27),(R u108 Z2271 108),Z3521⟩,⟨(R u65 Z446 65),(R (R Z1547 u93 93) u96 96),Z2525,Z3763⟩,⟨Z694,Z1886,Z2787,(R Z3924 u93 93)⟩,⟨(R Z966 u87 87),Z2059,(R u63 (R u59 Z3035 59) 63),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨(R Z511 u66 66),(R u98 Z1735 98),Z2636,Z3816⟩,⟨Z781,(R u34 Z1924 34),(R (R Z2884 u55 55) u64 64),Z3947⟩,⟨Z1021,Z2102,(R (R Z3200 u61 61) u64 64),(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z293,Z4154,Z293,Z293⟩,Z1412,Z2357,Z3641⟩,⟨Z579,Z1790,Z2681,Z3860⟩,⟨Z816,(R (R Z2005 u111 111) u119 119),Z2946,(R Z3967 u79 79)⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3325,(R Z4063 u93 93)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1473 u31 31) u61 61),Z2377,Z3706⟩,⟨Z628,(R u108 (R u98 Z1836 98) 108),Z2736,(R Z3903 u96 96)⟩,⟨(R u18 Z891 18),Z2039,Z2995,(R Z3987 u96 96)⟩,⟨Z1187,(R u108 Z2252 108),Z3460,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
