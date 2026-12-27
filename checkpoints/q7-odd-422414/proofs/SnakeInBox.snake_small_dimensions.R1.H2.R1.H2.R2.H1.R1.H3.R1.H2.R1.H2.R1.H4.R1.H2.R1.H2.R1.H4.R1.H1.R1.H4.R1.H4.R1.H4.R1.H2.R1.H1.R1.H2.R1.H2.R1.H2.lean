import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131951596797976) (lf 548871) (lf 548871)) (lf 53328528793629) (lf 139101174472877) (lf 1630362445917274154)) (node (node (lf 112711552868493) (lf 16241680498) (lf 112711552868493) (lf 112711552868493)) (lf 30239724199943) (lf 129207314800843) (lf 16376463576)) (node (node (lf 14161436819) (lf 14362894422) (lf 14161436819) (lf 14161436819)) (lf 97318524510351) (lf 14832804051) (lf 3162407)) (node (node (lf 32437673615379) (lf 133056611369066) (lf 32437673615379) (lf 32437673615379)) (lf 7852171315) (lf 68725718605901) (lf 3391851))) (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 53330676293649) (lf 1597507) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 131953073193006) (lf 96216999387275) (lf 96216999387275)) (lf 15637749927) (lf 14832738445) (lf 1711436585662906428)) (node (node (lf 17044108140563) (lf 119860592590926) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446959) (lf 119311441649815) (lf 3391803)) (node (lf 102815008776339) (lf 3825655831) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 10604027934) (lf 900812294115631238) (lf 900812294115631238)) (lf 123708011454621) (lf 1876173) (lf 7852679219)) (node (node (lf 7600842263877932630150) (lf 133053121708086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167055019) (lf 7583948817) (lf 3350935)) (node (node (lf 100615985488019) (lf 133055269191766) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849681) (lf 119311441764505) (lf 3260741)) (node (lf 103914386186389) (lf 1414163272303001642) (lf 15101264032) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 13825064995) (lf 11476885643) (lf 11476885643)) (lf 1466531) (lf 14564270279) (lf 134706483601589)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 11611234445) (lf 133605361377491) (lf 3277083)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3473755)) (node (lf 1288047087694594062) (lf 68723570860085) (lf 6913024039) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 35736342749201) (lf 9298010295745849426076) (lf 1062978719843958954)) (node (node (lf 17043571204107) (lf 102266258800686) (lf 17043571204107) (lf 17043571204107)) (lf 100617059377319) (lf 8634058124478159274122) (lf 2072763)) (node (node (lf 46730922074131) (lf 15033983072) (lf 46730922074131) (lf 46730922074131)) (lf 96768768688294) (lf 16443449557) (lf 3440943)) (node (node (lf 50031738740763) (lf 138554706460786) (lf 50031738740763) (lf 50031738740763)) (lf 4094074901) (lf 68725987057741) (lf 3244397))) (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (lf 123705863954589) (lf 811075) (lf 9298226494919463764140)) (node (node (lf 96217938927759) (lf 105565330604086) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 1504245711217672206) (lf 16980549821)) (node (node (lf 47830836371475) (lf 13825261646) (lf 47830836371475) (lf 47830836371475)) (lf 35737416572945) (lf 118761685926038) (lf 3277117)) (node (lf 120409073901723) (lf 12282380454) (lf 139103053652125) (lf 3375485))) (node (node (node (lf 2885787659) (lf 131951999451166) (lf 2885787659) (lf 2885787659)) (lf 123708011454609) (lf 43435608825863) (lf 7718199347)) (node (node (lf 88520417992845) (lf 13087752250) (lf 88520417992845) (lf 88520417992845)) (lf 8633913990596238000266) (lf 6510157841) (lf 3547567)) (node (node (lf 118208171532423) (lf 15369715802) (lf 118208171532423) (lf 118208171532423)) (lf 106114751733905) (lf 14564384969) (lf 3162443)) (node (lf 103914654638221) (lf 103916399648939) (lf 1089996469384528034) (lf 117657408552976))) (node (node (node (lf 1155085) (lf 14630469667) (lf 1155085) (lf 1155085)) (lf 1384611) (lf 14564270217) (lf 9298262528114529304756)) (node (node (lf 3422740499) (lf 119859653066816) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 8929206034056162730178) (lf 3522845)) (node (node (lf 720660063086346376) (lf 15705350250) (lf 720660063086346376) (lf 720660063086346376)) (lf 102816485367955) (lf 121510733439179) (lf 3375457)) (node (lf 88521357615247) (lf 68723839311917) (lf 62129454243913) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 105563585773596) (lf 1335435) (lf 1335435)) (lf 35736342732825) (lf 1441187618913452064) (lf 62129722712109)) (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 819747502366670982) (lf 761933) (lf 1925339)) (node (node (lf 117108257235091) (lf 1597542) (lf 117108257235091) (lf 117108257235091)) (lf 96218677297294) (lf 16443416725) (lf 3211569)) (node (lf 87421711769747) (lf 16443154611) (lf 123709890978005) (lf 3375473))) (node (node (node (lf 13355901063) (lf 102265185058846) (lf 13355901063) (lf 13355901063)) (lf 106113677910161) (lf 1859779) (lf 16175169768)) (node (node (lf 113810124955787) (lf 117659958689846) (lf 113810124955787) (lf 113810124955787)) (lf 58827831894059) (lf 13893189774) (lf 1139544861982818492)) (node (node (lf 100615582834835) (lf 138552290541646) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 1777753) (lf 3440961)) (node (lf 8043618172539877081226) (lf 100617260679318) (lf 9298154428528259072156) (lf 3539325))) (node (node (node (lf 5033385995) (lf 12214255651) (lf 5033385995) (lf 5033385995)) (lf 8265006124671624741008) (lf 118211393167559) (lf 16309182643)) (node (node (lf 97316510998665) (lf 123157785346106) (lf 97316510998665) (lf 97316510998665)) (lf 3020251149) (lf 63228026200147) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 133055537627226) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7084346957107568115856) (lf 123709622493337) (lf 3162451)) (node (lf 6936696433977169445004) (lf 12550824091) (lf 958565) (lf 15369109520))) (node (node (node (lf 86321394720907) (lf 1335397) (lf 86321394720907) (lf 86321394720907)) (lf 1482921) (lf 58829979639883) (lf 843863)) (node (node (lf 10134659219) (lf 12885737536) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486540) (lf 5973385299) (lf 3473695)) (node (node (lf 972865490711134344) (lf 16242221170) (lf 972865490711134344) (lf 972865490711134344)) (lf 133602945163411) (lf 14698569883) (lf 3514795)) (node (lf 87971601793174) (lf 106115557187757) (lf 16175145129) (lf 113259898847256)))) (node (node (node (node (lf 873787397950750854) (lf 119857237147676) (lf 873787397950750854) (lf 873787397950750854)) (lf 53330676293661) (lf 12953551024) (lf 110016824881924623227781164)) (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 3825606697) (lf 14832738507) (lf 2072701)) (node (node (lf 954848893111279762) (lf 16241942642) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416622121) (lf 5839151127) (lf 3309875)) (node (lf 102814874558611) (lf 1098981675319574676) (lf 121510733455517) (lf 3506545))) (node (node (node (lf 92919001325703) (lf 113260301500446) (lf 92919001325703) (lf 92919001325703)) (lf 106113677893785) (lf 1745091) (lf 132506990739632)) (node (node (lf 113811198697607) (lf 15369420854) (lf 113811198697607) (lf 113811198697607)) (lf 96218878664843) (lf 6510207049) (lf 3227907)) (node (node (lf 118208171548823) (lf 15369683030) (lf 118208171548823) (lf 118208171548823)) (lf 97318524493969) (lf 53332287234073) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 11511025036863824265240) (lf 15101296856) (lf 86871082516496))) (node (node (node (lf 13624254603) (lf 12885426211) (lf 13624254603) (lf 13624254603)) (lf 417827) (lf 963880284776317062) (lf 13724904574675183108148)) (node (node (lf 792721505079378060) (lf 128655343566906) (lf 792721505079378060) (lf 792721505079378060)) (lf 7315365933) (lf 120410953392339) (lf 3375385)) (node (node (lf 84628054252200188107210772) (lf 15033221216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 32439284441139) (lf 15101272217) (lf 3424599)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 2007269) (lf 133050571571216))) (node (node (node (lf 112710479093899) (lf 15704809578) (lf 112710479093899) (lf 112710479093899)) (lf 1026919682631073954) (lf 120410416455883) (lf 16376463576)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 1360113478899417102) (lf 5973385237) (lf 3195173)) (node (node (lf 32437673631771) (lf 16107044966) (lf 32437673631771) (lf 32437673631771)) (lf 8929061901273685835922) (lf 53332555817037) (lf 3178857)) (node (lf 1318945) (lf 103916399599773) (lf 59930565173291) (lf 10201374744))))) (node (node (node (node (node (lf 155659) (lf 133051108442136) (lf 155659) (lf 155659)) (lf 18144022437905) (lf 139101174472861) (lf 1630361895557480490)) (node (node (lf 112711552966797) (lf 16912449571) (lf 112711552966797) (lf 112711552966797)) (lf 56628540203047) (lf 120410416439435) (lf 2072819)) (node (node (lf 7748434236364146507923) (lf 14630469699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524477583) (lf 16443416787) (lf 3326247)) (node (node (lf 50029859659795) (lf 138554169589866) (lf 50029859659795) (lf 50029859659795)) (lf 4094107701) (lf 68725718605853) (lf 3457387))) (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 88521357631641) (lf 581699) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 133052584837166) (lf 113809185431691) (lf 113809185431691)) (lf 11879653513) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 17044108140551) (lf 123159127523406) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688721) (lf 118211661586583) (lf 3473723)) (node (lf 120407194820755) (lf 3691405351) (lf 123709890863261) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 15369224222) (lf 900812294652502150) (lf 900812294652502150)) (lf 106113677861009) (lf 1026937276964864194) (lf 64329148424243)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 129204361715851) (lf 7584096333) (lf 3416479)) (node (node (lf 118208171532435) (lf 138552827412566) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766673) (lf 123709622509769) (lf 3293509)) (node (lf 121506572230805) (lf 1414163272303001626) (lf 123709823844512) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (lf 1859747) (lf 15638012103) (lf 16980549845)) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 120410953375891) (lf 3375389)) (node (node (lf 119307280507017) (lf 835685) (lf 119307280507017) (lf 119307280507017)) (lf 102816619602099) (lf 1558296054712647706) (lf 3490139)) (node (lf 1288047087694561294) (lf 68723570860077) (lf 6912794663) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 53328528793617) (lf 1581121) (lf 1941613)) (node (node (lf 17043571204103) (lf 105564793733166) (lf 17043571204103) (lf 17043571204103)) (lf 100616656707719) (lf 1679437) (lf 1990891)) (node (node (lf 46731190542357) (lf 1597541) (lf 46731190542357) (lf 46731190542357)) (lf 792729753094504590) (lf 14564368533) (lf 3457327)) (node (lf 50031738707987) (lf 7852236853) (lf 53332555702301) (lf 3309933))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (lf 88521357598865) (lf 1630403) (lf 1974385)) (node (node (lf 113810124972175) (lf 12214362166) (lf 113810124972175) (lf 113810124972175)) (lf 58827026571307) (lf 113813078204559) (lf 16980484317)) (node (node (lf 47830836371463) (lf 128656685744206) (lf 47830836371463) (lf 47830836371463)) (lf 62126769446953) (lf 972895731106496662) (lf 3350935)) (node (lf 8043618172539944263826) (lf 12282380438) (lf 9298167940976811344076) (lf 3391869))) (node (node (node (lf 1812062219) (lf 133051511095326) (lf 1812062219) (lf 1812062219)) (lf 7084274890716363292816) (lf 56630687948871) (lf 16443662547)) (node (node (lf 97316511015053) (lf 113262180548666) (lf 97316511015053) (lf 97316511015053)) (lf 1417261) (lf 7584096273) (lf 3211529)) (node (node (lf 118209782210711) (lf 14630568026) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607913) (lf 119311441666201) (lf 3342667)) (node (lf 103914386137229) (lf 12685107379) (lf 827491) (lf 119856431841296))) (node (node (node (lf 15944059559947) (lf 14631067738) (lf 15944059559947) (lf 15944059559947)) (lf 1417379) (lf 15638012041) (lf 942183)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 12684992653) (lf 8043744303020015894674) (lf 3359007)) (node (node (lf 7969714099905612644488) (lf 16107044965) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 133602810945683) (lf 14832853203) (lf 3408225)) (node (lf 88521357582479) (lf 68723839311901) (lf 62129454243881) (lf 105563317338136)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (lf 53328528777241) (lf 1441187618913386528) (lf 68726792478765)) (node (node (lf 25840603750411) (lf 117659421818926) (lf 25840603750411) (lf 25840603750411)) (lf 1384489) (lf 893005) (lf 1925307)) (node (node (lf 99516339626131) (lf 15705071722) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 1761367) (lf 3162419)) (node (lf 87421711769739) (lf 12685058197) (lf 123709890977997) (lf 3408241))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 123705863954577) (lf 11953940565911115726914) (lf 132506990739632)) (node (node (lf 113811198697611) (lf 119858981978166) (lf 113811198697611) (lf 113811198697611)) (lf 58827026554891) (lf 13893157006) (lf 3162371)) (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526737) (lf 53332287348761) (lf 3473729)) (node (lf 1286173) (lf 35737953558553) (lf 1843297) (lf 3383707))) (node (node (node (lf 9597722763) (lf 12215148598) (lf 9597722763) (lf 9597722763)) (lf 8265006124671490523280) (lf 113812943986823) (lf 1099011914909499570)) (node (node (lf 6493974569610265067656) (lf 12483076154) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234859) (lf 50033483997203) (lf 3326221)) (node (node (lf 7896026205551422750854) (lf 138553095848026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8855301943827497320616) (lf 14564368537) (lf 3277139)) (node (lf 8117288054694580748428) (lf 12550758555) (lf 1876195) (lf 9664512016))) (node (node (node (lf 95117487743115) (lf 835619) (lf 95117487743115) (lf 95117487743115)) (lf 1876137) (lf 58829979607051) (lf 843831)) (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 7852433491) (lf 3490079)) (node (node (lf 972865490711117960) (lf 16912449637) (lf 972865490711117960) (lf 972865490711117960)) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3539297)) (node (lf 87971601793166) (lf 106115557187741) (lf 15638012073) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 35736342700049) (lf 12953551008) (lf 139104396091627)) (node (node (lf 43433863667727) (lf 15369355310) (lf 43433863667727) (lf 43433863667727)) (lf 7046897705) (lf 15906480331) (lf 68726792364093)) (node (node (lf 954862087250813074) (lf 16912449603) (lf 954862087250813074) (lf 954862087250813074)) (lf 26941189333009) (lf 12617969311018801217558) (lf 3326259)) (node (lf 120407060603027) (lf 1499191) (lf 121510733389981) (lf 3539313))) (node (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (lf 123705863938201) (lf 1679561) (lf 1990771)) (node (node (lf 113811198828687) (lf 12214648886) (lf 113811198828687) (lf 113811198828687)) (lf 129204361732267) (lf 5302198289) (lf 3260675)) (node (node (lf 100615582834823) (lf 14362132566) (lf 100615582834823) (lf 100615582834823)) (lf 132503030849705) (lf 12691760790363645214744) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 1531963) (lf 123709823844512) (lf 10939924496))) (node (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (lf 811043) (lf 1646665) (lf 16980549875)) (node (node (lf 792721505079378056) (lf 131953878499386) (lf 792721505079378056) (lf 792721505079378056)) (lf 7315234829) (lf 133605092925651) (lf 3424537)) (node (node (lf 84628054252200188107194376) (lf 128657893703776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 32439284424723) (lf 14564270233) (lf 3277145)) (node (lf 8117414157133615890572) (lf 35738222026797) (lf 7047274595) (lf 138548129792016))) (node (node (node (lf 112711552835723) (lf 16107044899) (lf 112711552835723) (lf 112711552835723)) (lf 1368103) (lf 129206509478091) (lf 1999080)) (node (node (lf 14161207443) (lf 13825065027) (lf 14161207443) (lf 14161207443)) (lf 1360113478899384334) (lf 6241820693) (lf 3260709)) (node (node (lf 50029859676187) (lf 16241279078) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 68725987057755) (lf 3211625)) (node (lf 18144022470681) (lf 106115557138589) (lf 59930564976683) (lf 15369175064))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749209) (lf 139100905906333) (lf 15906726091)) (node (node (lf 918828891648401546) (lf 16912769148) (lf 918828891648401546) (lf 918828891648401546)) (lf 56628003266567) (lf 129206509461643) (lf 2072811)) (node (node (lf 1220629) (lf 14631329882) (lf 1220629) (lf 1220629)) (lf 96218744414351) (lf 14295916693) (lf 3359023)) (node (node (lf 32437673615371) (lf 133057014022256) (lf 32437673615371) (lf 32437673615371)) (lf 3825639445) (lf 68725987057749) (lf 3506539))) (node (node (node (lf 11208302727) (lf 133051376877596) (lf 11208302727) (lf 11208302727)) (lf 88521357631633) (lf 614467) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 138550143057966) (lf 87420906365063) (lf 87420906365063)) (lf 15637815465) (lf 1062970472097464460) (lf 14020088509751603462204)) (node (node (lf 30238650343447) (lf 13825253454) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 118761685926086) (lf 3506491)) (node (lf 102815008776331) (lf 3691405335) (lf 139103322218653) (lf 3187075))) (node (node (node (lf 1138699) (lf 10604036126) (lf 1138699) (lf 1138699)) (lf 123705863905425) (lf 1630279) (lf 7718330451)) (node (node (lf 26939175854093) (lf 105565599039546) (lf 26939175854093) (lf 26939175854093)) (lf 8633913991695816810658) (lf 6510190609) (lf 3482023)) (node (node (lf 118209782145171) (lf 123159932829786) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607917) (lf 15101272279) (lf 3342661)) (node (lf 121506572230797) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 13087408144))) (node (node (node (lf 13624500363) (lf 14362001443) (lf 13624500363) (lf 13624500363)) (lf 434221) (lf 13490512009) (lf 16980549813)) (node (node (lf 3422724115) (lf 113262583201856) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 133605092909203) (lf 3391773)) (node (node (lf 119307817394325) (lf 1876070) (lf 119307817394325) (lf 119307817394325)) (lf 100617462112403) (lf 1558296054712582170) (lf 3539291)) (node (lf 1288046537603203086) (lf 68723570860061) (lf 13208337187768711561254) (lf 95667712540696)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 53330676293663) (lf 35738222010417) (lf 68727060930667)) (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (lf 100617059360903) (lf 630859) (lf 1990875)) (node (node (lf 46732801155093) (lf 1876163) (lf 46732801155093) (lf 46732801155093)) (lf 96768768688270) (lf 16443482325) (lf 3506479)) (node (lf 50031738707979) (lf 12685058227) (lf 68725987057693) (lf 3342701))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (lf 106113677910169) (lf 1663171) (lf 1657386792527921200)) (node (node (lf 113811198713999) (lf 13087719478) (lf 113811198713999) (lf 113811198713999)) (lf 58827831877675) (lf 13893189830) (lf 139104664527037)) (node (node (lf 84023517546404981246148614) (lf 131955220676686) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 62126769446929) (lf 118761685827734) (lf 3375425)) (node (lf 8043618172539944263818) (lf 100617260679318) (lf 9298167940976811344028) (lf 3416479))) (node (node (node (lf 2885804043) (lf 138549069316126) (lf 2885804043) (lf 2885804043)) (lf 8264866511433774596240) (lf 56630151012359) (lf 16443662515)) (node (node (lf 97316511015049) (lf 117660227125306) (lf 97316511015049) (lf 97316511015049)) (lf 3288703019) (lf 1728595) (lf 3293449)) (node (node (lf 118209782145159) (lf 128657491050586) (lf 118209782145159) (lf 118209782145159)) (lf 132503030800529) (lf 14564384921) (lf 3359055)) (node (lf 121506572181645) (lf 102816351084699) (lf 860261) (lf 123154966773776))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 1482915) (lf 1663051) (lf 942167)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 8929206032956583854226) (lf 3408159)) (node (node (lf 972865490711134356) (lf 16108003440) (lf 972865490711134356) (lf 972865490711134356)) (lf 102816619585683) (lf 121510733439131) (lf 3473761)) (node (lf 720663361889681550) (lf 95509714816837451367415836) (lf 13282128667113555558440) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 113260167282716) (lf 1335443) (lf 1335443)) (lf 35736342732817) (lf 1441187618644951072) (lf 68726792233005)) (node (node (lf 43432789794827) (lf 119858445107246) (lf 43432789794827) (lf 43432789794827)) (lf 3825541159) (lf 630797) (lf 1794235)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 5973401683) (lf 3195187)) (node (lf 102815008792731) (lf 16443220149) (lf 139103322218715) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 10603749406) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123708011454623) (lf 1646787) (lf 16175169712)) (node (node (lf 96217938911367) (lf 123157516910646) (lf 96217938911367) (lf 96217938911367)) (lf 58827831861259) (lf 113813011087502) (lf 3187075)) (node (node (lf 87421443301511) (lf 123159664394326) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849709) (lf 48934106505241) (lf 3506497)) (node (lf 51131384569883) (lf 35737953542169) (lf 1585320401323098144) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 12482723875) (lf 10403029131) (lf 10403029131)) (lf 319523) (lf 118211393151111) (lf 2007157)) (node (node (lf 720655664502898824) (lf 15369453626) (lf 720655664502898824) (lf 720655664502898824)) (lf 4094042157) (lf 50033618214931) (lf 3244303)) (node (node (lf 1253401) (lf 15033213024) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 15101272265) (lf 3293523)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 1908965) (lf 128652524994576))) (node (node (node (lf 112709673787531) (lf 1335398) (lf 112709673787531) (lf 112709673787531)) (lf 1482925) (lf 99739700883462732043010058) (lf 712759)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 26941189349391) (lf 5704933397) (lf 3522847)) (node (node (lf 1269787) (lf 16913309820) (lf 1269787) (lf 1269787)) (lf 8929043885775664726162) (lf 1810525) (lf 3162467)) (node (lf 87971601760398) (lf 139101174472891) (lf 1080992018976014504) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 53328528744465) (lf 106115489988768) (lf 132507057873101)) (node (node (lf 81605370723237347941498886) (lf 11677777966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879653543) (lf 13758980237) (lf 1711436585663037532)) (node (node (lf 954862087519248530) (lf 16913031292) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688745) (lf 119311441748167) (lf 3211577)) (node (lf 102814874558603) (lf 3825655859) (lf 139103322218709) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 119857371365406) (lf 92919001391241) (lf 92919001391241)) (lf 106113677893777) (lf 1745097) (lf 7852679267)) (node (node (lf 6420178585566483398790) (lf 128655075131446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102815948431499) (lf 7584096335) (lf 3293443)) (node (node (lf 118207768879239) (lf 128657222615126) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783057) (lf 123709622509781) (lf 3195205)) (node (lf 121506840682651) (lf 33539064422427) (lf 123709823844512) (lf 95667175669776))) (node (node (node (lf 11476787339) (lf 1335363) (lf 11476787339) (lf 11476787339)) (lf 1368227) (lf 729161) (lf 16443662549)) (node (node (lf 792721505079361672) (lf 133053390143546) (lf 792721505079361672) (lf 792721505079361672)) (lf 11879686315) (lf 118211795902611) (lf 3522841)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 63225878470707) (lf 8265118743802991411352) (lf 3359067)) (node (lf 1302559) (lf 35738222026781) (lf 7047274535) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 113813212455051) (lf 1999064)) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (lf 1360112928808026126) (lf 7852433429) (lf 3309861)) (node (node (lf 50029725442067) (lf 16912449638) (lf 50029725442067) (lf 50029725442067)) (lf 3825639475) (lf 53332555816989) (lf 3342697)) (node (lf 18144022470673) (lf 139101174472885) (lf 1630362445917470794) (lf 10201382936))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 53328528793625) (lf 9298023808194401697964) (lf 15906726059)) (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (lf 88859811120682653817520134) (lf 8634058123378647646346) (lf 2072795)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 792729753094504590) (lf 14832836821) (lf 3408175)) (node (node (lf 50029859659787) (lf 138554572243056) (lf 50029859659787) (lf 50029859659787)) (lf 7852204085) (lf 53332555767837) (lf 3539307))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 106113677910173) (lf 680003) (lf 9298240007368016167084)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (lf 15637749897) (lf 1695823) (lf 16980549853)) (node (node (lf 47830836387863) (lf 15369617486) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 972895731106496662) (lf 3522875)) (node (lf 120407194820747) (lf 100617327796375) (lf 139103053717661) (lf 3219847))) (node (node (node (lf 1006739467) (lf 128653464518686) (lf 1006739467) (lf 1006739467)) (lf 123708011454617) (lf 47834058006599) (lf 7718330419)) (node (node (lf 3288473613) (lf 12482797626) (lf 3288473613) (lf 3288473613)) (lf 8633859947400709554314) (lf 7584096329) (lf 3514795)) (node (node (lf 100615985488007) (lf 14630559834) (lf 100615985488007) (lf 100615985488007)) (lf 132503030833297) (lf 123709622509721) (lf 3211591)) (node (lf 121506840682645) (lf 1414162721943142426) (lf 1053967672365564066) (lf 113259361976336))) (node (node (node (lf 7453250302387237781643) (lf 14362632278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10773348927599370633250) (lf 15638143177) (lf 16443416757)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 11879686285) (lf 133605361344659) (lf 3490077)) (node (node (lf 119307280490633) (lf 15704342629) (lf 119307280490633) (lf 119307280490633)) (lf 133602945179827) (lf 1558295504352788506) (lf 3318163)) (node (lf 88521357615255) (lf 68723839311925) (lf 1908841) (lf 100065759117336)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 18143888220177) (lf 1441187618913452080) (lf 62129722712141)) (node (node (lf 43432789811215) (lf 13087653934) (lf 43432789811215) (lf 43432789811215)) (lf 783718705347707014) (lf 7315497035) (lf 1990843)) (node (node (lf 86321931657363) (lf 835651) (lf 86321931657363) (lf 86321931657363)) (lf 96768768655502) (lf 14832803989) (lf 3522863)) (node (lf 85232590957988797898440714) (lf 12148170901) (lf 68725718556701) (lf 3285391))) (node (node (node (lf 11208417415) (lf 100066161770526) (lf 11208417415) (lf 11208417415)) (lf 123705863954585) (lf 1728707) (lf 132507057856689)) (node (node (lf 96217938911371) (lf 113261912113206) (lf 96217938911371) (lf 96217938911371)) (lf 32438747488267) (lf 113813011087502) (lf 139104664395965)) (node (node (lf 87421443301523) (lf 133054732320846) (lf 87421443301523) (lf 87421443301523)) (lf 91882494582086001678942224) (lf 118211594469526) (lf 3408193)) (node (lf 8043618171440365453450) (lf 12282282134) (lf 9298167940976811278492) (lf 3506557))) (node (node (node (lf 2885902347) (lf 11678277678) (lf 2885902347) (lf 2885902347)) (lf 8265006124671624773784) (lf 98530627489893313900199942) (lf 134706483585203)) (node (node (lf 97317584773263) (lf 119859250413626) (lf 97317584773263) (lf 97317584773263)) (lf 4094009387) (lf 50033618231379) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 131956025983066) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607889) (lf 15101272277) (lf 3457359)) (node (lf 121508719730837) (lf 12550824107) (lf 893029) (lf 9664503824))) (node (node (node (lf 9887797121270329483274) (lf 15033720928) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417385) (lf 58829979623499) (lf 942135)) (node (node (lf 5570453523) (lf 15369502784) (lf 5570453523) (lf 5570453523)) (lf 15906218125) (lf 8929206034056095482002) (lf 3440927)) (node (node (lf 972861642219094152) (lf 16241279077) (lf 972861642219094152) (lf 972861642219094152)) (lf 133603213631667) (lf 14832853195) (lf 3490145)) (node (lf 720663361889681550) (lf 106115557187765) (lf 16175145161) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 106115489988768) (lf 110016382146554406048989228)) (node (node (lf 25840603750407) (lf 123156980039726) (lf 25840603750407) (lf 25840603750407)) (lf 7046766631) (lf 7315496973) (lf 1135040162709586106)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 26941189365777) (lf 5973401623) (lf 3277107)) (node (lf 120407194837147) (lf 16443154581) (lf 123709890977949) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 88521223381137) (lf 1679555) (lf 16175136944)) (node (node (lf 113810124955783) (lf 12214640694) (lf 113810124955783) (lf 113810124955783)) (lf 102816082665643) (lf 6510207053) (lf 3195139)) (node (node (lf 100615985504407) (lf 14362124374) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 53332287332377) (lf 3522881)) (node (lf 85835946946058649289785356) (lf 35737953443865) (lf 123709890961569) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (lf 352291) (lf 927851487757353094) (lf 68727329415253)) (node (node (lf 792713258540826760) (lf 12483084346) (lf 792713258540826760) (lf 792713258540826760)) (lf 3288702989) (lf 102158438002440724053245970) (lf 3211543)) (node (node (lf 84628054144109948558278664) (lf 15369764960) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1466419) (lf 123709622395033) (lf 3342675)) (node (lf 8117414157133615939724) (lf 1548349) (lf 1941733) (lf 131951059927056))) (node (node (node (lf 95118293049483) (lf 15704342563) (lf 95118293049483) (lf 95118293049483)) (lf 1876141) (lf 99740291179273090748661770) (lf 16443580633)) (node (node (lf 10403111059) (lf 133053792796736) (lf 10403111059) (lf 10403111059)) (lf 1360113478899417126) (lf 7852466261) (lf 3178789)) (node (node (lf 17044376608779) (lf 15704342630) (lf 17044376608779) (lf 17044376608779)) (lf 8929061900174174208146) (lf 53332555817045) (lf 3359079)) (node (lf 87421510402190) (lf 103916399665309) (lf 1925227) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 10469818396) (lf 2617368583) (lf 2617368583)) (lf 53330676293657) (lf 12953452704) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 128654538260526) (lf 87420906365067) (lf 87420906365067)) (lf 11342766217) (lf 15906611405) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (lf 35737416622097) (lf 119311441748119) (lf 3359035)) (node (lf 120407060603019) (lf 3825655847) (lf 123709890928797) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 123155906297886) (lf 110511187435657) (lf 110511187435657)) (lf 123705863938193) (lf 1745101) (lf 7852679251)) (node (node (lf 7600770206283894702214) (lf 131953610063926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102816082649227) (lf 6510206993) (lf 3326211)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607919) (lf 14564384981) (lf 3227973)) (node (lf 86322065875085) (lf 11584825526706189451290) (lf 15101296800) (lf 100065222246416))) (node (node (node (lf 13624270987) (lf 1597603) (lf 13624270987) (lf 13624270987)) (lf 1400995) (lf 860233) (lf 16443662517)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 133604958691475) (lf 3244315)) (node (node (lf 119307280507029) (lf 133055940280416) (lf 119307280507029) (lf 119307280507029)) (lf 63225878437907) (lf 1794139) (lf 3391835)) (node (lf 1288047087694594070) (lf 68723839311931) (lf 6913024071) (lf 86871619387416))) (node (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 56628003282983) (lf 120410282221707) (lf 1900760)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 97318524510375) (lf 14564368595) (lf 3326245)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 3557187605) (lf 68725718605909) (lf 3359083)) (node (lf 35736342749213) (lf 106115557073053) (lf 1630362445917470762) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225a4c5c4e10a49 0x222a4c6c7cd0646 0x1f0a4c7c323065a 0x263e4c787bd0642) (w 0x1dda4c8c08d05f1 0x1ecc37547778f66 0x12c24c9c72d0dd7 0x1ecc396499580ba)) (q (w 0x26664c98412932f 0x2f24cdc18903bd 0x2b4258499d80ba 0x1cde3648736933f) (w 0x1bcc20a86c70e69 0x268e01484b29343 0x110a4d2c18911a1 0x1ecc38249a78a96))) (q (q (w 0x252c0c488d69353 0x26b637587689357 0x21c25849af83c6 0x1c7e3d9871e9363) (w 0x25e44d9c4cb0fa5 0x212426587b8936b 0x1d0c3b386fc936f 0x265c38249b984ce)) (q (w 0x26ee3d987908e0b 0x12c24dec05f0965 0x11ec25849bf80b6 0x1bd636486f49383) (w 0xc424e1c0a70965 0x26a43c842c18582 0x271e01584b2938b 0x208a4e4c3210829)))) (q (q (q (w 0x1bc24e5c94f0afa 0xeaa4e6c70b0f2e 0x132c3e149cf823e 0x274e09e852c93a3) (w 0x8344eac18903c1 0x276615882f893af 0x276e10682090f99 0x1c4a4eec23303e9)) (q (w 0x99c1b086f70f4a 0x277e0a581f68e27 0x103a4f0c47d0959 0x94021440f87be) (w 0x2796019828e93c7 0x1cb24f3c9cd03c1 0x10441e089e98e3e 0x18c24f5c20d07be))) (q (q (w 0x153433f49ed8c36 0x104c4c981e293df 0x27ce2ab85c093e3 0x27d63d587ad0ed5) (w 0x7d24fbc5590b81 0x4e40f849f98272 0x27f6416889313f7 0x7c409b81391161)) (q (w 0x280605d81f293ff 0x280e48088670031 0x1cd43b7c7710edd 0x1d3e3cb874e940b) (w 0x17542ec85590d01 0x281e1a5841e8d03 0x28263d587ad0e5d 0x1da4505c7b30eb9))))) (q (q (q (q (w 0x283e3638724941b 0x1bb4508c7ad0e41 0x283e50787629427 0x21ae482886b0031) (w 0x6250aca0b0f51 0x6250bc885123a 0x6242dc8e310b6 0x62437c86f1212)) (q (w 0x64c42bc8c910ae 0x16742214a198322 0x15044d34a1b8b42 0x28762ca85be934f) (w 0xbec385c6c50e15 0x3c0d54a1f8e66 0xd5c1e141ab835a 0x1d663d18758835b))) (q (q (w 0x214e45688530031 0x1c3a510c13702d1 0xae4186470f8d92 0x1eae3d687aa9447) (w 0x19f2512c6c70de5 0xa8413c4a278a9a 0x1c743d386f89453 0x2c40f94a2b84ce)) (q (w 0x28be05d830c945b 0x1bcc17d86c70e19 0x24e443382788d8f 0x219e39d84328de7) (w 0x22164ba888504f1 0x1b0613386c10dfd 0xe1621983851371 0x7c237fc0af03e5)))) (q (q (q (w 0x26e60d08975825e 0x28a2518c65b0cf9 0x19f433f85d90cbe 0x8b45104a2984ba) (w 0x28d650284129467 0x216a51bc4e30a51 0x9841d84a398162 0x2bc0fb4a3b84ba)) (q (w 0x28e651c88e4947b 0x28fe215842f0a5d 0x1062520c0bb03ed 0x287c2094a43867e) (w 0x291e0d181f0948b 0x1da43a6c7b30e99 0x292e3d6875e9493 0x19fc2f78a1b0b71))) (q (q (w 0x293e3a786f0949b 0x9e2528c6210c69 0x19f433f8395054a 0xd1420e4a5385ca) (w 0x97413083a894ab 0x107c2ac868114a6 0x472340c2470836 0x294e1c9850f039e)) (q (w 0x12cc256805f0179 0x2966215845894af 0x16f4078c0f114a5 0x19a52dc17302e2) (w 0x6ae24c85930356 0xe4c07981c10239 0x288452d81f10a16 0xe4e123841b026e)))))) (q (q (q (q (q (w 0x12ca510c47d0961 0x209a52dc0b308b2 0x207a52ec3df07ba 0x237252fc8d707ba) (w 0x78a530c82507ba 0x28ac1dc49a19342 0x213c44780189457 0x28fc51d801894c7)) (q (w 0x23f443180189477 0x29961c7811c90c7 0x2cc533c2bf0619 0xbec4e681e294d3) (w 0x16a420281d894d7 0x29be26e852894db 0x9741474a718a82 0xe44326837694e7))) (q (q (w 0xa2419b830e94eb 0x19c4335894094ef 0x21140bc881e94f3 0x176433d4a7b91ae) (w 0x119c31b4a7d8baa 0x2a06362879494ff 0x206c4b085831289 0x1ece3d9877e9507)) (q (w 0x2a161f282b10789 0x17fc31689bb0efd 0x26ee30586348eff 0x7c2543c4550965) (w 0x2a2e09c8a898446 0x1f2a546c4d90a4d 0x10b42564a8f8996 0x28242084a918856)))) (q (q (q (w 0x2a560c881f09527 0x6254bc4cb127d 0x24fa54cc1490286 0x2a6e305860d0c6a) (w 0x12ca54ec5d70c51 0x27a41e14a9f8062 0x1e943594aa18822 0x99c00286f71547)) (q (w 0x2a9e15582b3154b 0xbf2554c3130c69 0x3340b44aab8562 0x2abe2348040955b) (w 0x2ac617c87050825 0x1ace35a86b30009 0x1e4a35ac4830961 0x195434f4ab38f56))) (q (q (w 0x2ade01984b2956b 0xb2255cc1a310dd 0x1eb43834abb85ba 0x27a41e24abd8e42) (w 0x2afe204841893d3 0x9bc1388ac18696 0x1b2636487269587 0x1722393c60b0d45)) (q (w 0x1ea22e4c2630ba6 0x2dc0fa4ac58e3e 0x120624084b4958f 0x24b2564c4cb0f8d) (w 0x1b143994acb8996 0x132c42446c58f2a 0x2a5e54b87c88f2b 0x24b2566c4cb0f91))))) (q (q (q (q (w 0x12b2564c9231592 0x4cc2934acf88a2 0x1e0a293c017134e 0xb941864ad18f2e) (w 0xa741864ad385be 0x2b5e1ae83c295ab 0x1e0256cc2b10c01 0x1c841e247818f5a)) (q (w 0xf02361c6c307ae 0x1e943a847218d92 0x1e943a447518e76 0x10cc23a873b0e93) (w 0x228418f87d688eb 0x2b76179832115b7 0x1a8a56dc98f15b5 0x14f42214adf8c1a))) (q (q (w 0x2b86297852908a2 0x2b8e2a184510a59 0x2b9627f85010b71 0x2b9e5718ae10886) (w 0x110a574c4510885 0xf944084aeb8b26 0xbc019852e95db 0x2bc6283844295df)) (q (w 0x28e647280b71471 0x110a579c0610619 0x14ba57ac53d0a86 0x15542214af788aa) (w 0x2bee3058aa895f3 0x231257ec57103ed 0x14042214aff8562 0x2c0e2c88aea9603)))) (q (q (q (w 0x19fa582c5e70cfd 0x2c42594b07854a 0x2c2e05d84b49613 0x7c4586c0fd0755) (w 0x1f8c00c4b0f8282 0x15142e047e38fde 0xd2402180d49623 0x1cea589c09f01b2)) (q (w 0x1cee21980051546 0x2a92551c38d0835 0x621acc35906b6 0x27c0f9426984d2) (w 0x1f2c260894e86b7 0x9c414783a8962b 0x107c172841a851f 0x24cc0bf8816962f))) (q (q (w 0x27c11981f29633 0x171e2e985c69637 0x16ba51aca350b69 0xec22d6c5ad087e) (w 0x138429445af86de 0x274e4d389d2963b 0x14a258fc22f1371 0x1efa590c52f08c2)) (q (w 0xc32591c887011a 0x26b42da4b25867a 0x77a594c1df164f 0xd941d54b2b824e) (w 0x2cbe3d686ec965b 0xf0c598ca1303c1 0xf12599c3df0412 0x5e45958b359426))))))) (q (q (q (q (q (q (w 0x2ce62a28528966f 0x18a259dc3eb0821 0x11940214629893e 0x8e420d4b3d804e) (w 0x1d7e597875e967f 0x2cbe0c485651336 0x15462ab85510885 0x15922a7c54f15f1)) (q (w 0x18a257cc47102f6 0x2d0631b863105d2 0x1e0e3c187970ec1 0x1f723cbc17903bd) (w 0x10a5a1c7b503fa 0x2d1606e80d90046 0xc425a3c57b0ac9 0xac52b4ad595aa))) (q (q (w 0x18c4df4b498966 0x2d2e50685b4937f 0x8ac0fa4b4d8ac6 0x27c11581ec969f) (w 0x20b40c9880a96a3 0x221a5a9c2070426 0xa745394b558ce6 0x2d66201841a96af)) (q (w 0x1f925adc6711125 0x1d142194b5d840e 0x2d7e05881f68e8b 0x10445b0ca090d45) (w 0x12c25b1c3df043e 0x14342dc4b658146 0x17025b4c50916cf 0x26b40ef4b6b848a)))) (q (q (q (w 0x14940188528935b 0x224c338889c96db 0x12c401684ac96df 0x2dce1f283c296e3) (w 0x10625bac1f90b7d 0x115c2924b778696 0x2dc422c4b7996da 0x151433e4459895a)) (q (w 0x2df62a285b896f7 0xea41d5802f14e5 0x2e0607d83aa96ff 0x10ca39fc73f0865) (w 0x2e0e3c787410986 0x4cc5aecb5d1059 0x223c42780191532 0x2e1e0c483c6970b))) (q (q (w 0x2e26221847b08b1 0xeaa5c5c2a10be9 0x19543504b8d8276 0x2e460c48564971f) (w 0x17023a1c7430865 0x29400c4b93846a 0x64c54c81f50322 0x27f4416880b0f7a)) (q (w 0x7e410682190442 0x213e289888f109e 0x19f23a8c7510865 0x1dc43b14a998aa6) (w 0x1d764cb875c8ec7 0x1a824cbc1750ac5 0x23c0f04b95958a 0x172621885c8972f))))) (q (q (q (q (w 0x29924f1c29f13c5 0x98c2e34a6581ea 0xdde13083768b8f 0x19a2275c42f09d5) (w 0x9841ba46698bb2 0x13b621784ec86eb 0xb22162c25f0589 0x97c16342c984be)) (q (w 0x13a621784e8858f 0xa42277c42f09dd 0x9841bc429184ba 0x115e215845686f3) (w 0x121a1b9c26106e5 0x10b42444487885a 0x17d62ea85f48913 0x29d2313c5d70c4d))) (q (q (w 0x102c56d4a7584c2 0x2aee12f8aba95b7 0x11da4f2c25d13c9 0x17342f64477884a) (w 0x19662e886588bdb 0x18621b0c25906c1 0x173c30b46198b9e 0x135e21384d68c2f)) (q (w 0x113a143c255050d 0x96c2e244238846 0x113e0998a7084b7 0x1c4a2e2c08314d9) (w 0x9b4147471384b2 0x6ae2d181aa851f 0x2b8252dc01314b5 0x95c5534a6d947e)))) (q (q (q (w 0x293653e8a4c94e3 0x12553ca3f15cd 0x1afc00246bd8d7a 0x1ade35b80048d7f) (w 0x1235cc6b90009 0x1bdc13340058d76 0x1bde37c82668d77 0x99a37cc6fb04cd)) (q (w 0x1cf421942678dfa 0x10ce3a084328df7 0x1b6a372c7ad0dc9 0x1dc437346db8f46) (w 0x1b7639c86dc8dcf 0x1dd2374c7390dd1 0x1e9438046fd8f4a 0x1c563d387148e03))) (q (q (w 0x1bda35bc7a70d6d 0x1e9c37d46f78f4e 0x1ae63d086b88df7 0x1239cc7a10e7d) (w 0x1e3c37c40058f1e 0x10ce3c784328df3 0x1b42366c7670d99 0x1d9c3aa46d18ece)) (q (w 0x1af63b386bc8e7b 0x1b4a39fc7670e85 0x1cac38146d38e56 0x1c6e395871a8e07) (w 0x6235fc72b0d7d 0x9b400c425d84ba 0x98e131801884db 0x6212fc25f0031)))))) (q (q (q (q (q (w 0x9ac00c426184c2 0x1cae42e801884d7 0x623a0c8710031 0x21d400c47439056) (w 0x1d9e44080188eab 0x623b8c87d0031 0x21e400c47759012 0x663dd80188f1f)) (q (w 0x9e2005c00b04f1 0x5413c40118022 0x9e642f8278802b 0x96e2e5842904b5) (w 0x98a214c4310b8d 0x108439542638862 0x172e48587408863 0x1d0a13cc90d04f1))) (q (q (w 0x24443aa472b906e 0x1d0e48c87668e83 0x1dd23aac9150ee1 0x244c3c747679026) (w 0x663e280188ee3 0x296a0d5c4a10355 0x7ec59b4775800e 0x1e8650883c28f1f)) (q (w 0x19f23d1c17f16e5 0x226c2218b6f0a7a 0x226c2218b69111e 0x2b1434f453d911e) (w 0x1e9e0128a728f4b 0x1eb6008800b04c1 0x202a3ddc3dd0821 0x15d42d1856302fe)))) (q (q (q (w 0x20ae2a28b5a9013 0x18d242ec89d0cfa 0x1cf438c485f893e 0x19c427a836109ae) (w 0x39450588090ce6 0x1b240dc87a306fe 0x1a843d887a90dd2 0x168c405817f07ca)) (q (w 0x16e40fc88950aea 0x14f444e863b0b82 0x217432d88a50caa 0x2274415868f1112) (w 0x1cf61de860089eb 0xf142b285fb0d49 0x1a965088a4b0f56 0xeba404c75f03c1))) (q (q (w 0x2df45ad482b84f6 0x13d42c9885d913a 0x11e422c44f58a7a 0x1e863d086ec8a7b) (w 0x21c62548a4f03c1 0x1594043817503e5 0x12b402f848690eb 0xba454e48798966)) (q (w 0x159a43ec6310c6e 0xfa436048818ebe 0x243623684b09217 0x5fc3518a150ac9) (w 0x74a489c3e50b06 0x296e0c981f300a6 0x13aa570c58315f1 0x8fc2df4ae781f6))))) (q (q (q (q (w 0x2acc34f4b378b46 0x2da618984129567 0xf125b9c2990e25 0x1afc3ab4b319662) (w 0x2c5314b9989ae 0x6ba5cdc011002a 0x5041d54b9d8012 0xd5c1d54b9f86e2)) (q (w 0x2e8e1db87129743 0x14bc0a2814d14c5 0x2e9e14e83a8974b 0x1a825d4c3d70839) (w 0x28542b14bab8f56 0x2ebe5d586ec975b 0x1a8a5d8c75f0ac5 0x22724ddc3131376))) (q (q (w 0x2ed64518bb38cd6 0x2eb43504bb789ea 0x12a25d6c3e502fe 0x29642594bb98e9e) (w 0x121c5ddc05f000e 0x10425dfc459177b 0x20b25e0c1df1326 0x47c2964bc383be)) (q (w 0x2f1e1ab89ce978b 0x185e30b873f0f15 0x2eb23c5c0a503e9 0xb941aa4bad8b06) (w 0x1a7a5e4c41f0836 0xfc420e4bcb8f56 0x2e543d14bcd868a 0x2f3e2c186490c7e)))) (q (q (q (w 0x19f25e8c4cd0a51 0x160c2b14bd38caa 0x4045c04bd582f6 0x46a5ebc4ed1703) (w 0x2f660ed81d701e6 0x18625edc02d0a5d 0x2e6a5eec5fd05a6 0x1d4426b4b9b9136)) (q (w 0x2f7e09c85288ea3 0x169e2d385a90885 0x1e322d4c2a702e1 0x183434e478d8d82) (w 0x213e42787e497c3 0x14b429280fb09d9 0x2f96266856297c7 0x213a5f3c34f0839))) (q (q (w 0xd9c1d5484f843e 0x2fae09f852c97d3 0x425f6c23d0839 0xd3c20f4bef87f6) (w 0x2d725f9c23d17e3 0x2d765c28149027a 0x16d23bec6c10ef9 0x5ba4fac6a113ea)) (q (w 0x119c4f64b8594ca 0x2fd6087810293db 0x106c0b880f102e5 0x2fde1b783a881e3) (w 0x1e7a5d8cbb103bd 0x16642214bf98d82 0x8743de4bfb8b36 0x7cc5ae87e5013e)))))))) (q (q (q (q (q (q (q (w 0x224c41681f113fa 0x14c433e49fd83f2 0x2ffe2f7844297fb 0x30062a4853f0885) (w 0x156e2ad85530885 0x19f2601c5ef0cfd 0xf7c2084c058cd2 0x30261ef8412980f)) (q (w 0x19f2605c6650cf5 0xe543344c0d8cce 0x304601e8170981f 0x2eda609c2dd06a1) (w 0x15d42dc4c15887a 0x306624c8b7c982f 0x306e2fa82710cd1 0x2f0e08f814b1785))) (q (q (w 0x2ed260ec3df1469 0x197c33e4c1f8d16 0x18d41a387bc9843 0x2a4c3504c23897e) (w 0x308e3128c229527 0x309632983671736 0x3094328851f0755 0x19cc2e38887184b)) (q (w 0x226c4478c01113a 0x22842f88677176a 0x3072613cb6f097a 0x197c6124c29843e) (w 0x222c1a2834b1736 0x18dc44483131852 0x226c6008bb50d1e 0x22743398887111e)))) (q (q (q (w 0x14c42bd854d0fca 0x223c2e384bd1142 0x307c4528b6f184e 0x1a0c5da45c7912e) (w 0x110a2e3c5c7184b 0x223c5bc84db1846 0x30845cd84a71136 0x12f445085f10bde)) (q (w 0x171c5b7867f176a 0x1a345da45c7912e 0x171e2e38b9b912a 0x16c2611c46316f1) (w 0x309e5be85c1047e 0x30a644a898b16b5 0x13043de8c2716b5 0x155421d8c150abe))) (q (q (w 0x2ed42e384f5113a 0x227423185551852 0x2d6e5da85c709ea 0x2dfa613c3f10831) (w 0x2d6c33f4c2986de 0x2ed42e384f50aaa 0x2d6c60188a096b7 0x171c5da84f50aaa)) (q (w 0x1bf637e86ba8b8f 0x171e5da86830b8d 0x7ca5adc47b0959 0x202c615c0ab044a) (w 0x5d40c4817f105a 0x30be23684ac985b 0x7d2618c2a50be9 0x1ef45a980ab16ba))))) (q (q (q (q (w 0x81c10e882d13fa 0x118422c49fd83f2 0x144c4fe4b53895a 0xcbc37b871093fb) (w 0x11544d1852c865f 0x268e331867c8e23 0x11da5aec5030885 0x29ca3a4c8670e92)) (q (w 0x44c1cc4c338be2 0x10f42288be28227 0x30de08f81e2986b 0x1c4a088c1110205) (w 0xc4c3164c3986fa 0x30ee33d84190bce 0x1a3c44483df1116 0x1db454083d70c1a))) (q (q (w 0x1eac34e86550d46 0x1db644f860d0ed6 0x202c61ec23d0835 0x22241ef83e51116) (w 0x2292405c3d70d1e 0x1e7432c476d8eda 0xf4539479d8e7e 0x14b41d7817108aa)) (q (w 0x1f942a681f9027e 0x224444e8b5513fa 0x132c3de8b6f0b8e 0x225c60f876d0b6a) (w 0x2ed434188a1176a 0x307e24c8af08edb 0x28a261fc6f51335 0x107c20d83af05ca)))) (q (q (q (w 0x213c3f2888b027e 0x158a427c1f913fa 0x282c5e1888b97a2 0x1a8c3d887a90dea) (w 0x132c3de880b185a 0x19c44438893109e 0x22242e388910ce6 0x183434688950d1e)) (q (w 0x14c4450868b113e 0x1962405c89d114a 0x13dc3ce484f97f2 0x118c256438b8716) (w 0x121624284b09143 0x13945e1c1450a51 0x1a8c1c5869c97f3 0x2ed440588968717))) (q (q (w 0x1db65da86830eda 0x20b2405c9e11749 0x12c404380b113aa 0xdc41d54ba588fa) (w 0x202c22a852114c6 0x202e447889b1802 0x133428e8c2f0ac1 0x1a3444a8ba51016)) (q (w 0x2224447889b1802 0x227433988870d1e 0x1dcc3b486f51416 0x15343f289fd0b6a) (w 0x225c5b785c71122 0x197433e47e5976a 0x110c2f7887c9017 0x82c59389d493fb)))))) (q (q (q (q (q (w 0x28c05887bd105a 0x1a342588895010e 0x27f43888a6308fa 0x1a3c444868b1016) (w 0x223c339888717f2 0x1f9444e88971136 0x171c4488bb50eda 0x2e9627285288fcb)) (q (w 0xf1a3f2c7e516dd 0x1d441c580ef0bf6 0x158c2b284f108ba 0x1bb45088a4b0f56) (w 0x20b4105818913aa 0x21c05180b10f7a 0x122c34684b1112a 0x298c44489fd08fa))) (q (q (w 0x226c5fc868f1016 0x144c31d888d1132 0x2294345889f111e 0x171c44885310e22) (w 0x1f945b7889d16aa 0x1a0c3b68bb5112e 0xe341b9476d976a 0x1ef64df81f286e7)) (q (w 0x21f23f2c2270839 0x1a34345887908c6 0x1264580482d8876 0x14bc25585729113) (w 0x22942bd8b9a911b 0x13b23b6c8970eda 0x30943b6489589fe 0x114e22984b28edb)))) (q (q (q (w 0x226c2e08b370a9d 0x225e3b6823f111e 0x226622884e50a49 0x1db433685451125) (w 0x227e42e876c913b 0x1702452c14103e1 0x223c44d8a638a9e 0x2c063b6889f0b46)) (q (w 0x18ec3368c351125 0x11443888a5696ab 0x2c042db822916de 0x22443b6889f176e) (w 0xf1244bc8970b8e 0x15542dc489f941e 0x10ec44b8c150b62 0x1db45d988a309ea))) (q (q (w 0x13d65d988a30d1a 0x228a44bc3570751 0x27b443c489d913a 0x286a4f6c43b08c2) (w 0x228c44e85b916aa 0x223c44d85c71122 0x13d4341876d09ea 0x171c2ca885c8b8f)) (q (w 0x19f227ac76d09ea 0x155450d45c78cca 0x18c23b6c5c10b7e 0x19a242ec443093e) (w 0x224633d888f8a12 0x7d244dc13703e9 0x1274042489d8156 0x2c060bf8562810b))))) (q (q (q (q (w 0x2d5601780fb04b9 0x14b25b7c4bf115d 0x132c45a4b9b88aa 0x2ed626587be9767) (w 0x22ba5dbc57b1839 0x13e41c24c15897a 0x6e414c82d7092a 0x64442942d78376)) (q (w 0x13e626088be870b 0x22d260ec4bf1169 0x28d2612c8bf097a 0x1efa616c3eb0b1a) (w 0x13044574c41897e 0x31161ee84129887 0xc32623c3e50d45 0x305445f4c498552))) (q (q (w 0xe160c98384982b 0x22fa5b0cb611811 0x8946204c4b976a 0x6040c286be989b) (w 0x31461f38410989f 0xf9c20883870d41 0xc5418c86ba98a7 0xf7c4f48c0898ab)) (q (w 0x60c0c386bc98af 0x168c2cf844298b3 0x104262ec5b918b7 0x99a62fc3d9076a) (w 0x214a630c3150632 0x318e45c80150022 0x221e44380ad1769 0x318a632c57d1699)))) (q (q (q (w 0xcd41864c638016 0x31a627f84ea98cf 0x2b5656a82910621 0x1c4a635c5bf1169) (w 0x141c5754c6d81de 0xc3c55d831095d7 0x31be1b586529577 0x7ca638c6070c69)) (q (w 0x11b42544c738452 0x307660e87be98eb 0x1582573c4ff15cd 0x214a506c5b5141a) (w 0x318a63bc1a50342 0xd2420f4c639172 0x31ee1fd841a98f3 0x31f61ff83fb18c5))) (q (q (w 0x374153846b1689 0x31fe1508290968b 0x32060fa802d0a59 0x2eca641c231083d) (w 0x2ece11887bf046a 0x782642c17f1509 0x15343fb4c8782f6 0x85c4034c898766)) (q (w 0x2a145628ade9917 0x29c2574ac587ca 0x11544e14c8d88aa 0x1a430584a49387) (w 0x19fc60d867c80d3 0x1ee43ca883e9837 0x14945aa852c8f2b 0x323e19a863496ab))))))) (q (q (q (q (q (q (w 0x104a648cc010cf1 0x22542964c9393d2 0x325e07c8260992b 0x326618880611575) (w 0x291a64dc6130d3d 0x118422b4a478286 0x327e2978529193b 0x13043e64ca189c6)) (q (w 0x32961678aa49947 0x329e12f825d0621 0x2c2e215842d1615 0x2b52654c0bb150d) (w 0x256a655c4b100ca 0x5240fa4cad8d16 0xf7410a8412995f 0x322664488b49963))) (q (q (w 0x115457b84ff0a59 0x2ae60d38ab89967 0x7c265acabd0781 0x50c3f14cb78286) (w 0x69c0f94cb98fe6 0x9c41bb83aa9977 0x14ba65ec3af14e6 0x9fc5524cbf992a)) (q (w 0x16345624aa5850a 0x330e1c8867a9983 0x18b2662c3230f81 0x19f42f386551566) (w 0x1c1417b4ab38cfe 0x331e1a28c268e0b 0x332623384630a59 0x1b3e35c86cf00dd)))) (q (q (q (w 0x1a82357c6af181d 0xb464e4bd397a6 0xeba64ec52f0a52 0xbf2665ccbd0056) (w 0x132c3aa4ccd996a 0x14a2667c86f0032 0x3022668c4dd0a0e 0x5045014cd3863e)) (q (w 0x9ec44b4cd5828e 0x1c3c36482f70782 0xea40a38c96912f 0x118c2594cd7875e) (w 0x2bec209487d90fa 0x9bc14e8abe95f7 0x51c539827119b3 0x121a66dc3ab0752))) (q (q (w 0x118c52c4cdd8932 0x3386306869e99bf 0x7ca671c46114b1 0x41c0dc4ce58326) (w 0x17bc318410782fa 0x339e26087c082fb 0x33a647584bd11c9 0x33ae49f867112f1)) (q (w 0x33b6048809b0f71 0x33b441c808d0f8d 0x22bc339892899db 0x22d4339895899df) (w 0x33ce651892299e3 0x33d645f867312f1 0x22a267bc4bd11e9 0x33ee4788cf98ce6))))) (q (q (q (q (w 0x22ea67ecc1d115d 0x33a447a4cff8ce2 0x20cc10587c299d3 0x12f441f4d0191d6) (w 0x30944574d039072 0x20e40bc8814984b 0x5e44114d059196 0x16d2683c8db1092)) (q (w 0x340c4244d098b1a 0x20bc33988449a07 0x24fc25e891e9a17 0x343e33889349a1b) (w 0x34463ec833d11ed 0x25c4008800b0e85 0xcdc198800a9a27 0xcdc19887ac9a2b))) (q (q (w 0x346616f82c89a2f 0x2354008800b10ad 0x4d405a81f49a37 0x347e0d189749a3b) (w 0x2c12f825d0611 0x1f02690c2790022 0x5468d4d23897e 0xf5434783749a37)) (q (w 0x349625e88ca86eb 0x20e2690c0151a41 0x14042764d278982 0x44395456d8ada) (w 0x210c00a88430016 0x34ae26087b89a53 0x23aa696c0b510b5 0x18d2697c7c3097e)))) (q (q (q (w 0x2bc6964d3185c6 0x6840d2885a9a5b 0x34d6115878a9a67 0x5aa69bc50109d5) (w 0xaec55d4d398076 0x12fc4684d3b8622 0x2b2e25f8aca9a7b 0x34fe2bd857d104d)) (q (w 0x21ba6a0c4bf10c5 0x350e46881a50342 0x253a6a2c4cb0f81 0x35264908d47897a) (w 0x352e468857d101d 0x17026a6c191196d 0x139464f4d4f95ea 0x32de0d08cb69aa3))) (q (q (w 0x2d405480af0031 0x2bbc0198c949aa7 0x355e25e87d69aab 0x35660a480b503ed) (w 0x15842228bb90ec1 0x2ee60a58a3a888b 0x110a6adc28d0761 0x29451d4d5d89ba)) (q (w 0x32726afc14b013e 0x28ec05b802d192a 0x7da6b0c1a50352 0x12fc3ea40c18182) (w 0x20642c689529ac7 0x12fc4904d3f9a7e 0x359e26587d89acb 0x1a3c65f4d69930a)))))) (q (q (q (q (q (w 0x35ae3808778997f 0xc426b6c5c11169 0x13043f843d387a6 0x35c615181689adf) (w 0x248c6b9cca312b9 0x355e6ab87c69aeb 0x35de6ba8acb9596 0x35e621d843d0b61)) (q (w 0x16fa541cd3f1505 0x13043e84d3f9af2 0x18344234d7b924e 0xa4017830e9afb) (w 0x182434585c89aff 0x19f42338b8a8b93 0x2e2c33f46098cf6 0x18243348509087a))) (q (q (w 0x360e0fc85c09b03 0x361605180a70e55 0x10626c3c03f02d5 0x19ac42543f587ea) (w 0x362e2f886369b13 0x21126c6c33b0c6d 0x36464258d8f8cd6 0x20ea6c9c6831b11)) (q (w 0x364c4224d958ce2 0x365e238883c9b27 0x21126ccc4710ac9 0x325a6cdc83b0ce2) (w 0xea41d780b30172 0x2422b4d9d861e 0xf126cfc4ed17c6 0x26a438f82f90096)))) (q (q (q (w 0xac42ff404b8562 0x368e2bd883c9b43 0x6c26d2c70f0ec9 0x126443c4da780c6) (w 0x2d526d4c45914b2 0xbb431a4dab8066 0x36be19b841e9b5b 0xe44327810106ed)) (q (w 0x36ce23889829b63 0xeaa6dac3910751 0x36de33e85291b62 0x21226dcca3b1405) (w 0x5143954d279a4e 0x164c23f85729b77 0x308e61185249b7b 0x36fe19884010831))) (q (q (w 0x370631a82ed1a41 0x21226e1c05d0611 0x3e41bb4dc5897a 0x34a26e3c3af0752) (w 0x32aa6e4c3ff07f6 0x370c1874cab8166 0x372e2a885c09b87 0x37361a583451a51)) (q (w 0x373e6e383cb0751 0x277c0d281a11b71 0x337c2594dd18296 0x21f621d887c99bf) (w 0x374e21d84870961 0x14946eac4630cfd 0x1bec00082869baf 0x17b43bc877b0e02))))) (q (q (q (q (w 0x106a000c5cd052e 0x119402046fb87e6 0x1ee4110883e8ef3 0xd14631477b93b6) (w 0xd0c62549db8696 0x376633384429897 0x312e4ed8c4b18c5 0x22fc62583491769)) (q (w 0xd246314bb593b6 0x165c2df4c4b8686 0x37762d18dca9bb7 0xe626efc09b115d) (w 0x1a8408283570caa 0x28443d581b90786 0x2baa082c3e50dca 0x4d44294aeb8a86))) (q (q (w 0x8cc2df4de1825e 0x2b9e28f8ae69bc7 0x15b2357c50d0d5d 0x164042456d81fe) (w 0x18a62eb8628810b 0x33525c5c5d51715 0x1dec6804cd58296 0x340611c8c7a8ef7)) (q (w 0x307a6f2c24318f1 0x10bc4444c1f885a 0x36160558d849113 0x378237dc2390df5) (w 0x543d64de1826e 0x34d609a8d348f5b 0x356a6f3c2bb18cd 0x15246eb4d5b829a)))) (q (q (q (w 0x274e00689d29baf 0x1e723a8c4270ea1 0x10943a4479d8ba2 0x32ae0038caa8e93) (w 0x30b2304ca7d0c11 0x1c5894c2d8432 0x14f621d853c9627 0x1eb2552c2551549)) (q (w 0x152461a47ad84f2 0x32fe34a8cbe9bd3 0x2f3a589c2311625 0x2ec2594bcf87ca) (w 0x1ae436a809c9bd7 0x25841008826813b 0x346e46a8d1a8dab 0xeba5edc02917b5))) (q (q (w 0x19c446b4ded851a 0x34641834def919a 0x37c601781f49a33 0x31fa5cec0071739) (w 0x1dbc2da4df38066 0x10626fbc58d1beb 0x37ee6908df987fa 0x37f649884bf0fb5)) (q (w 0xc246e182e30591 0x38062a7867c9bff 0x2cb2701c4711225 0x12fc3e94e058282) (w 0x38261c683aa9c0f 0x382e1bb800914e5 0x18ca706c38d1b9e 0x14b2319c5d50bae))))))))) (q (q (q (q (q (q (q (q (w 0x37fc31a4e0f88ae 0x323e1768c8e9bff 0x2b7a708c029075d 0x6444524e138f56) (w 0x385e6e98a589c2b 0x1942584deb9bd6 0x20fc1248d2a9c33 0x386e30483ae9a57)) (q (w 0x1ee270ec2131021 0x12f44ac4d279a4e 0x20fc12487b89c3f 0x34ae25e8d2a9c43) (w 0x362711cc1f0b7d 0x7c2712c30d05c2 0x89c5ac4e27826e 0x1df63be85ec9c53))) (q (q (w 0x31ea715c29d1b8d 0xa3412e4e2d844e 0x51c6534e2f99ae 0xe5433d4e318282) (w 0x277605489dc9c67 0x38d605c80b30e55 0x38de33d83910755 0xd9c32f86090751)) (q (w 0x38ee00a8ca69c73 0xcdc13c8d150022 0x543a04e3d8662 0xcdc1988d150022) (w 0x2c360a08b0c9c7f 0x2ec7178e311482 0x335451f4e419616 0x159a721c00d1406)))) (q (q (q (w 0x11c43014e4588e2 0x198633086528c07 0x18d2723c6230c69 0x323c52146298c52) (w 0x39262358042991f 0x35a725c53f0cf9 0xfbc6904e4d815a 0x4fc1d54e4f87e2)) (q (w 0x394e2d18af49ca3 0x30a6614829d17ed 0x39563ec84c1125d 0x2c008801504c5) (w 0xd8c3d642638ba6 0x395e00a825c8ba7 0x309a72cc2790022 0x140c3344e5b8662))) (q (q (w 0x393e1448e4e9cbb 0x106272fc6f90e51 0x143460d4e61866e 0x228645085f49cc7) (w 0x2d4e5a9842b0959 0x1afa180c3010961 0xd041864e658246 0xfdc1b183d49ccf)) (q (w 0xd0c1a485d29cd3 0x39b601883ae9cd7 0xbc14585d30755 0x39c629081509cdf) (w 0x19f26ddcd5b1b75 0x3842739c6630a0e 0x15640a84e118056 0xd8c3344e758a8a))))) (q (q (q (q (w 0x6747344e7786de 0xf5407b83aa9cd3 0x4fc3ef4e7986da 0x39f619187b89cf7) (w 0x106273fc1450755 0x224433f4e818792 0xeba741c5f11123 0xdbc6c84e85829a)) (q (w 0x16f415180f09d0f 0x1702744c247083e 0x52465c4e8b8452 0x51c3f14cb98a26) (w 0x543f14e8d8282 0x1fec00587fb0022 0x4400587709d1f 0x97a748c969002a))) (q (q (w 0x218a749c0150016 0x249c00a80110016 0x18be317867a9d2b 0x16dc2568d4110dd) (w 0x6431786b10cfa 0x10ac0098017085a 0x19ac3a04d41801a 0x232a74cc7431d2f)) (q (w 0x21c3e084b10122 0x3a6e17b82fb0562 0xac41ae817f078d 0x19cc46b881f12f6) (w 0x3a6e74d87071422 0x230474ec66b1175 0x24a274dce9b1d3f 0x276404380910962)))) (q (q (q (w 0x5fc1e387230e16 0x25ec4b18a7106ba 0x235c40f890f0fa6 0x3a7c141828104fa) (w 0xd941d4427d9d36 0x3a7e335894a9d37 0x1d2213ec27d12a2 0xabc26884bf0992)) (q (w 0x292c1e38b010aca 0x13460bf87071422 0x21c04884b11255 0xd7414184d105f6) (w 0x22f44ad8981129a 0x1f544bb896711b2 0x46213ec27d1042 0x2c08cc39902ca))) (q (q (w 0x9f21aece9906f2 0xd7406f801506f6 0x30cc74d427d89ea 0x9321aec009002a) (w 0x134666b83af0276 0x2754750c1791031 0x1b1e3638ea383c2 0x2374752c66b11ad)) (q (w 0x7dc6c98ced0d8e 0x3844268827b005e 0x7e41a7831316e2 0x9f41ae81af1d32) (w 0x1a1c34286830626 0x122c2d38c1f0aea 0x29f433d85ef0886 0xd3c1a28d411ce6)))))) (q (q (q (q (q (w 0x19f42db84f516ee 0x1a2420c841b0d62 0x52c126427d9486 0xd7665e81610aba) (w 0x441ae83790231 0x169c13e8007001e 0x19ec33e85ef0b6e 0x1a0c3588e7314fa)) (q (w 0xd1420d8d410d12 0x290c5bb8419069e 0x276a08cc4190c5e 0x9e412e866f0752) (w 0x440058d13068a 0x196c33287ad002a 0xd145bb81190bb2 0x19bc68941198832))) (q (q (w 0x100453e80150d06 0x318a13ec11907fa 0x2c12e827d0752 0x29f400887ad002a) (w 0x4641fe840104f2 0x17542eb863084fb 0xde60bc882086bb 0x17c433d86ad0c71)) (q (w 0x46613e834b0232 0x251213ec65b0cf5 0x3a82268c92308e2 0x11c4597462f8312) (w 0x276e33987408d8f 0x22f25bbc67312f5 0x21ba631c8a70562 0x350600880150016)))) (q (q (q (w 0x39ce10b82130f69 0x36ae003800d1b55 0x3a860bf8189100d 0x2332753c17b101d) (w 0x3aa63f48831024e 0x3aae10182070f99 0x3ab617c89cd13a9 0x3502757c0110031)) (q (w 0x2c3a04d4192ae 0x3ac64b28011002a 0x344a759c3fd0835 0x2344234d13802a) (w 0x3ab275ac2b10faa 0x37d43864eb7811a 0x118c233898a9d73 0x3aee04d84a89317))) (q (q (w 0xbec17b804d1949 0x3af6118841c809b 0x24d275fc3210825 0x19cc33888b5029a) (w 0x177414b85ec9d83 0x3b0e04d8a6a8bdb 0x2682762c75f17a9 0x1e7a763c31f011a)) (q (w 0xe041b086590e36 0x3b2611789f68e37 0x17562ec85d50cf1 0x176656e898f11e9) (w 0x276445e828312ed 0x1a2c460428385f6 0x24042a84add917a 0x151c49c88170b46))))) (q (q (q (q (w 0x1ff410288449d97 0x3b3e6e18cd69d9b 0x1072768c0a91ccd 0x8bc4f94ed38686) (w 0x3b5644f856493e7 0x3b5e0c4808d03c1 0x275275bc2b11d6d 0x11c4512891f1362)) (q (w 0xf1476a872508da 0x3b6666a81f09363 0x242a76dc5850e7d 0x64c501490b87ce) (w 0x16143a24edd83e6 0x162476d4edf8b12 0x32d665a82f69db7 0x371a770c13b075d))) (q (q (w 0x7c1434ee38c76 0x11d2772c2f705f2 0x15ec2c48585097a 0x1cbc3d58adf098e) (w 0x1c40e844758826 0x3b9e0c889748b13 0x3b9635d87011dc9 0x2d92774c6731275)) (q (w 0x2a40f94b658906 0x3bb6161830c9dd7 0xc32777c0a114cd 0x2f2c3974ef18166) (w 0x3bce0c9835a9797 0x1aca458cee91161 0x18d42fa4ee9830a 0x3bd633d867d0aaa)))) (q (q (q (w 0x205a77bc5590cf9 0x2bec3514ef982f2 0x15d42ac85c295f7 0x3bf663f86369df7) (w 0x205c77fcb371b95 0x8240ff89350f92 0x240449c81f9041a 0x24ca780c2050fe6)) (q (w 0x31cc58c4f038d22 0x5d40fb4c7382ea 0x4bc0c881ec9e0b 0x1a8c2fd8564825f) (w 0x13c422e87509e0f 0x2c961548b249e13 0x3c2e49f84c10f91 0x3122786c3ff0de5))) (q (q (w 0x31260f083c5010e 0x3c32787c6f50d92 0x284c0f24f0d87f6 0x7422e873a83cb) (w 0x125402384fd01c2 0x7840ef85b50d42 0x1dbc3d481bb0372 0x1c9438f86e7144a)) (q (w 0xf940bc858d0786 0x125619e8bec808f 0x31225f6c38d1485 0x16f2624c6eb0e3e) (w 0x1d7c57c4f118aa2 0x3c4e23385f495f3 0x2ff42da4f158cfa 0x3c5e0158c7e97fb))))))) (q (q (q (q (q (q (w 0x3c66184802b0521 0xf0a78dc57d1601 0x17bc31b4f1d82f2 0x3c861ce83c29e3f) (w 0x8b420f4f238822 0x1c942be8df49e4b 0x3c9e37a8b969beb 0xf02794c4010de5)) (q (w 0x26a438f82f70746 0xe741cf8cb48747 0xf7c1d1872d081e 0x29fc24f8442873b) (w 0x2d1431c439f8c6a 0x153c2ac849f0942 0x1f2411985c10b7e 0xc4c190831f127e))) (q (q (w 0x3ba21d1c9011272 0x15ec35041818302 0x16fc2c98a62881f 0x2d162d18a6294ff) (w 0x3ba640b8cb58b7e 0x3ca2795c61b0c69 0x24c35e4f2987fa 0x141c1cf4f2d812e)) (q (w 0x3cbe1148cb4873f 0x9243b64f31902e 0x3cd64e682f89e67 0x7b45a880a51405) (w 0x65c11189fe83db 0x15ec2c68933102e 0x1eac78383c493ff 0x1cbc38f8a0b1e6f)))) (q (q (q (w 0x3c1c4d84f398e5a 0xc4c78787650f62 0x15ec0c48f391812 0x1a2c346893d1266) (w 0x834466894307be 0x1a2c49e49b1926a 0x6242bd8f391e77 0x3cfe2388b909e7b)) (q (w 0x1a2c787893d0eca 0x24ca7a0c8cd0312 0xd0431a4f438d1a 0x26c64d8883a9e8b) (w 0x11b43d48a0b1721 0x17bc30584590d46 0x302418986370c6a 0xf7c480857b1e7a))) (q (q (w 0x23347a18935041a 0x180279ec83b1286 0xac4306804b08ea 0xc84209872d0f66) (w 0x11d679d804b87be 0x24dc47f8f3d127e 0x20ec10688cd1286 0x3cf64d88893126a)) (q (w 0x1a8427980ef0e35 0x292c3d583c30ac6 0x6244ea86ed1422 0x247c04d8f430af6) (w 0x8344d888931e7a 0x250c1ef863b1076 0x2334458839b126a 0x18dc3128bfe9363))))) (q (q (q (q (w 0x14c46104bff8c6a 0xcd419d8bb70de6 0x194a79ec8cd0626 0x2fa47a1c3a715ce) (w 0xae43798a290cbe 0x3cf47678d8b061a 0x10a45cf8e2f015e 0x1a3449989010d16)) (q (w 0x250c49a88b11362 0x3cf615883c097d3 0x1e7413283810c2e 0x1a8c350849309ee) (w 0x1cbc22e871f0f56 0xf7c2098bb70e5a 0xd9c5bf44f78af6 0x18dc30f85f10de6))) (q (q (w 0xd5c390461f8c6a 0x1a8c5bf82b10f62 0x187c30585f1127a 0x13dc18986350c6e) (w 0x24cc2bd8be91126 0x24d449b88ff0d1a 0x18ec466894307be 0x30e227bc62b1162)) (q (w 0x187e1e283c101da 0x7b40c98d351405 0x1fcc3e48137173e 0x86410f8221102e) (w 0x26c449a84f703f2 0x2b7c79d44f79162 0x1bca5f4c72f0f56 0x354c144830d0572)))) (q (q (q (w 0x38e45cf8ecf1c5e 0x2fa46048313065a 0x24fc46683df1202 0x1a34499857b09ee) (w 0x250c49a88b11362 0x2fa423a889297d3 0x24d4466893711fe 0x11d627b893f1286)) (q (w 0x1c7c3d48b8f0c11 0x7b41ab81750786 0x27fc5cf83ab075e 0x8843f987c9026e) (w 0x13dc23a81f9043e 0xf7c49a839b1362 0x7b645888cd1286 0x11d64a0866b1275))) (q (q (w 0x1f406c41ed83da 0x7b60f688e689ef 0x26c630483911b01 0x1c7c4cd8bc70785) (w 0x624209872d0dd6 0x370c164830893ff 0x24ec3418a78971f 0x280a0f6c1ed17d3)) (q (w 0x119c6184f478262 0x3c52518ca3104fa 0x1862618cc0b0cca 0xe341d446198f1a) (w 0xc7c58d87c88f1b 0x21c0f88ab119aa 0x62441d8c730452 0x22c434689331632)))))) (q (q (q (q (q (w 0x239c46683df03da 0x1a2c23a4f1582ea 0x3d2e04d89d49e93 0x1f247a6c23f1969) (w 0x3d3e48089391dae 0x1cb4624831313fd 0x23340c488b107be 0x155424d84589ea3)) (q (w 0x195477a867d0a9e 0x2a6c6ce869f0512 0x31b254dc9011272 0xf0c1568c6d86fa) (w 0x3ac5cc4d9d878a 0x27544cd80950132 0x15fc6ce8725144a 0x247c2388f410ace))) (q (q (w 0x3c3c3d487651536 0x104418982991892 0x23fc0c48f511812 0x7b41cd8865126e) (w 0x239c466894307be 0x18ec4588f49127a 0x8a40578ed89537 0x23340ba8b1918e6)) (q (w 0x160c7984b199162 0xf7c48089391e72 0x7dc32f8f429733 0xae403086f31452) (w 0x38bc14480af061a 0xc4c2148b9f1d9e 0x20ec58c8b991812 0x7b448086971536)))) (q (q (q (w 0x22c447388cd1286 0x2a6e4998f49127a 0x205c31a85830e4d 0x28943d4893f1e9e) (w 0x1c9438f83130642 0xf7c0c483c518ae 0x315c78a86968e4f 0xac4393883b0746)) (q (w 0x23344998a9b1126 0x24f44a181ed11ce 0x1a3423a43a39e92 0x2b621d1cbe90746) (w 0xa246e3447588e2 0x176e2ed862c8e4f 0xf12449c2450b7d 0x2a6e15889d9157a))) (q (q (w 0x3b243f982111dd1 0x20ec0fc89011272 0xe8c0f688e71e02 0x15ec5938ed683db) (w 0x12416d86ce8747 0x1a8c0908123092e 0x1eac3cb81bb078a 0x1dac37a86e90d92)) (q (w 0x1260bc83e50ee6 0x106c20f83491e19 0xcfc5bf449783da 0x107c1a48f288d9f) (w 0x63a55ec1ed0836 0xbf235cc6b90dbe 0x12ba36fc1e3139a 0x234535406380c6))))) (q (q (q (q (w 0x2b6618784f4939b 0x1d1258cc31f1561 0x14644d64b27898a 0x2ec24d6cb4d0b6a) (w 0x145e4d685150a2e 0xfb24d6c67519fd 0x19b44bd4b999cbe 0x2344f84bb18ce2)) (q (w 0x312625e897e97d3 0x110a639c34d1b15 0x13c17e4cff8916 0xc7c5f44d9d84f6) (w 0x397e1a58d8a97d3 0x24a2764c46b0081 0x12fc3ec4ecf9c0e 0x5ec5944ed9925e))) (q (q (w 0x3bd604b8c589653 0xeba780c50d1ced 0x1abc33e4f0f9716 0x16d42bd8d648d5f) (w 0x141c233855c9acb 0xc3278ac67d0cf6 0x3cc615b8f298666 0x3ce64c384bd1261)) (q (w 0x99a6efcddf105d 0x26c0f14f41876e 0xc3a7a4c1271e87 0x3a4a7a7c3390512) (w 0x5ba749c2790022 0x5ec28b4f51823a 0x1b16362862c9ea7 0x3d561a3834d0f59)))) (q (q (q (w 0x1cea594c57d1651 0x5c74c4f578986 0x344a74cc00d0026 0x2445584d1392e2) (w 0x17c43184f59863e 0x3d7633587429eb7 0x447afc25d0751 0x19ac4ac4f618016)) (q (w 0x253a7b2c95f1ec7 0x1f2a7b3c9870af6 0x29927b4c7db0af6 0x368c4264a658a22) (w 0x208c1f589869b47 0x208c0bd894e9ed7 0x1efc33987d29edb 0x321a7b8c4bf1edf))) (q (q (w 0x161c3a24af995f2 0x1bd464345878b16 0x145e0c485168b17 0x145a7a9cf53101d) (w 0x25f27b9c7cb1ed2 0x19c44a54f758ce2 0x24840bf88149eef 0x3dee33889589ef3)) (q (w 0x28aa7bec55b0b8d 0x19c44784a2b86fa 0x3e0641582fa9eff 0x235a7c1c13f075d) (w 0xbd41e24f858ce6 0x29e45d8893a85eb 0x13de1a384f694f3 0x22c27c3c4c310cd)))))))) (q (q (q (q (q (q (q (w 0x174c5bf4f89935a 0x1c405180d49f17 0x10444e48f6a9f1b 0x3e3e25f80189ed7) (w 0x3aba7c8c4a71595 0x5ca757c00b002a 0x240d84a6594ca 0x376433e4f93800e)) (q (w 0x3e560c488a69bb3 0x145a7cbc07f03a5 0x45c0e94f998af6 0xc7c75b45998b32) (w 0x3d863d68f609f37 0x3d7a7cec6710e81 0xa7c1d74f5f84c2 0xebc6ce86bc9f3f))) (q (q (w 0x22cc339894a9b3b 0x3e8e36b812c9f43 0x3e9612b825505f9 0x1bac508872d1e45) (w 0x12e476f4f238dda 0x3dee7bd89349f4f 0x19f21c3c3870d3d 0x8843db4fa99cee)) (q (w 0x12f446d4fab8432 0x4c00b87409f5b 0x24ac306892c9f5f 0x2c00a87669f63) (w 0x3eb44654fb38022 0x3ede1b78a789f6b 0x5b25a8c19316a1 0x1d522a9c553022e)))) (q (q (q (w 0x3ee6008800b002a 0x25323d3c29f0f4d 0x74a7ddc9830af6 0x391a7dec40705d6) (w 0x1a0c53c4e4785ca 0x3f0625e892e9f7f 0x218a7e1c65b0c11 0x3e7c0b84fc5897a)) (q (w 0x3f1e32f867a9f3f 0x2e1a7e4c2011021 0x67442d4b878562 0x3f363378e9c9f97) (w 0x2dde7e68b771181 0x1f527e7c17903c1 0x1eda7e8c7c10562 0x21227e9c2010416))) (q (q (w 0x3442524e7d9cfa 0x232c4ec892a81a3 0x1b5636a884c9fab 0x3f5e46d82b112fd) (w 0x2c0088f8f1d29 0x547b04f8f802a 0x2e147284f6184f2 0xac43904b85827e)) (q (w 0x9d41aa47218ee6 0x90c5f84fd984e2 0x3f4c64587b89fb7 0x232c04d88309917) (w 0x33361588ccc9fbb 0x25da662ccc511b5 0xc8c3e34fdf8cd6 0x8043cb4fe1925a))))) (q (q (q (q (w 0x3f9626087da9fc7 0x2dfa7f3c1fd1035 0x5e43db4fe9871a 0x341e68383230f82) (w 0x3b4a77ccef91199 0x145c7a94feb87e2 0xe8e10583a29ea7 0x3fb6400821f11e9)) (q (w 0x3fbe10682070fd5 0x3fc6106821f0fbd 0x3fce3f386730ff9 0x21aa7facf7f11cd) (w 0x3fde00a80110016 0x3fe610382010fb9 0x3fe43ef8213100d 0x3ee64b68fb89ff7))) (q (q (w 0x24a47fec66b125d 0x400625e8fb89fff 0x3fda801c23d1595 0xd0c75e4ff79292) (w 0x1fcc10e87c8a00b 0x40263e88eaea00f 0x39cc3ee821d0f6d 0x3a3c1098fb29ce7)) (q (w 0x78c04687c0a017 0x3b5c59587b4a01b 0x2340f1500f8312 0x403c754900ca023) (w 0x15ec6fe500d8a26 0x3ddc499500f8b6a 0x24c443080489eef 0x1dcc37a8f4b102a)))) (q (q (q (w 0x3da42658f668093 0x2014299894290c3 0xd0c1a78fb89ecf 0x40560939010a027) (w 0x405e595808d0f69 0xd2480cc23d083d 0xa945fb8890a037 0xeba5fbc271053a)) (q (w 0xd40ab501d9362 0x82c10e87dea03f 0x1ee410387b4a043 0x3dd44a15023a042) (w 0x409e29987fca04b 0x24c2814c38d19b5 0x40ae31684bd1f62 0x2052814d0290811))) (q (q (w 0x208a816c7f10426 0x40be25e88010426 0x402c74782131039 0x40c63c68dc6a017) (w 0x40ce4988fb10d45 0x40d60f0875f1b31 0x7440eb850f0235 0x144c3468a788a1f)) (q (w 0x40e653e87aca06f 0x403281dc23d162d 0x16d45f987730dea 0x144c7bb857b1ea6) (w 0xffc1fd8ff69ea7 0x8f42658f68a01b 0x2a0c4a7900d0836 0x106a81ec5b30af6)))))) (q (q (q (q (q (w 0x3dcc40c823d201a 0x23446b85171fc6 0x16d43b986f503c6 0x49c0aa8f53207a) (w 0x25f410390370ce2 0x8f45f345178ce2 0x3d4e80d8abe97cf 0x19c44da4f738692)) (q (w 0x397c13782711ee6 0x14cc34c85170d32 0x3dce2018c3c8a2f 0x144c28b8fbf1ee9) (w 0x3dd63478a788a2f 0x205a28bc5130a2e 0xd14023841907fe 0x219447f8937119a))) (q (q (w 0x327a806c6f31286 0x40f61d7852f0066 0x93224bc23d092d 0x102420d84190692) (w 0x3cea81fc26f04e2 0x3d2c3768a4b1b32 0x233448f81890af6 0x17d279dc9331286)) (q (w 0x410633e867b0a92 0x221468d857b165d 0x35943e550439fee 0x1bac3b4900f1bfa) (w 0x241402488c89acb 0x16d40618bff0842 0x10641ff8a83049a 0xd14298853f083e)))) (q (q (q (w 0x193481c867d2082 0xbcc53e8b7f06ce 0x1a3479d81550b66 0x19ea024c2070a2e) (w 0x397c56544219b62 0x24162d9903f2036 0x3cee1a49019207d 0x1260aa89050091)) (q (w 0x3bc29b85390ea1 0x1da45c385630b6a 0x1bac2468a111496 0x81c4cd8b2f0dda) (w 0x2b32482c1890af6 0x403440b893f2076 0xd5c1b387ad008e 0x24f4482811f0756))) (q (q (w 0x24dc49c88cd0d16 0x24cc4a1886511fe 0x16d2566c63b040e 0x2e1c3ea486190c2) (w 0x78c04687cb0f82 0x21843b986f50d92 0x237c0c48952a01f 0xd146d68418a033)) (q (w 0x1eb43269041207f 0xbcc53e8b7f06ce 0x411e1798b7ea08b 0x2b32824c49b0c69) (w 0x2b3628b868d208a 0x24f2822c0a30965 0x250c49b88cd120a 0xbcc52b49059266))))) (q (q (q (q (w 0x218404389ae9267 0x14c42908d8b0966 0x9bc1d4829d1452 0x193433e4861823e) (w 0xd5c72f900f0a62 0x218608f868b10c2 0x2343e581890f81 0x24124d7c1e303be)) (q (w 0x145c103811f10c2 0x124345868d0c76 0x16cc0aa8acd1e76 0x218632686088093) (w 0x1241d583af1cbe 0x3c0a024c68f159a 0x205c11e87c90746 0x23fc49b88cd008e))) (q (q (w 0x78a432c94310ca 0xd3c52b8ced1aca 0x53429086912082 0x14c408f82f310ca) (w 0x12fc7e848658cfa 0x1bc43858fd505f2 0xd3c52b8ced03c6 0x29e40a685212082)) (q (w 0x106c33e831310ca 0xddc1c683910832 0xbcc823835701f2 0x47c0248517040e) (w 0x24161ff8bee90cb 0x224249bc19f0ae5 0x19ac7674a299c6e 0x10641a78b491db2)))) (q (q (q (w 0x240198377071a 0x26c4566c2f31866 0x29f41d583af1452 0x237c15889829453) (w 0x1244328a289693 0x332c55b8cbc90cb 0xcc65e4a29875e 0x14a42968b81075e)) (q (w 0xa841a5863697df 0x12443282711b8e 0x35941398d809acb 0x219402482711b8e) (w 0x35965c0852890cb 0x331c7c54ecf997a 0xbcc4328f0394fa 0x29f480e8b7e9f17))) (q (q (w 0x10f42338c049fa3 0x2dfc1b188910bea 0x1247c582f3180b 0x9c47414f8b90ca) (w 0x403e33589789fab 0x1247ea501d930a 0x3f7c4c050479f16 0x4136335897ca097)) (q (w 0x2fdc6c08dcf0831 0x3e2c823827304e2 0x3332024c04910ca 0x2c72b42738136) (w 0x122432c01104f2 0x2ca440a4e578232 0x272e4e584bd1242 0x26c7ee81891241))))))) (q (q (q (q (q (q (w 0x1062594c1e303be 0x3e2e1d48b7f053a 0x16d2823c6830091 0x3dcc37587691396) (w 0x13b24e5cacb1652 0x4060808db11c96 0x272c08f83ab207a 0xdda4e5cd0d0d0e)) (q (w 0xa845398b7f0012 0x19fc33e86651b8e 0x272c725c5311a1b 0x12428b820705e6) (w 0xdda28bd0471cae 0x272e5bf90410cca 0x3dce14e86a90831 0x272c1388dc70c12))) (q (q (w 0x37d479e49cb828a 0x23744a888251beb 0x207c6fa894aa083 0x412c820866b11ae) (w 0xa7420c83d70806 0x36c457b8a730d0e 0xeac1d783570c12 0x81c3428a791396)) (q (w 0x352c46749cb85e6 0xbcc72589ca9a97 0x395c02490470a2e 0x1f4a024c0490d12) (w 0x40746b484cb0cd6 0x201c6fb87248a2f 0x10641eb8dc91e7a 0x2dfc1ab83671b9a)))) (q (q (q (w 0x272e345884705e6 0x35a620d901b1b91 0x40843dc8df5847a 0x397c4e54df79ff6) (w 0x20c44228d89109a 0x1c842da49cb8092 0x201c1ab858d07ca 0x26dc79d8df516fe)) (q (w 0x21340aa85b305e6 0x1c8602489cb1062 0x1c84423868b1b11 0x29d2390c049108a) (w 0x17c45bf8db11786 0x26dc4e5c67d0cfe 0x1c8429885331076 0x12417981551bee))) (q (q (w 0x17d46d88dd69787 0x272c5e18f3b16fe 0x14cc33f867d1076 0xbcc6fb87210a62) (w 0x1c8602481550b66 0x1c8639080491b25 0x36424e5cfd51e05 0x12602487210d1e)) (q (w 0x3d82390c4cb0fb5 0x3fea5e1cd0107fe 0x1ed479d8e8f07f6 0x106c20f82e50b66) (w 0x34047574d9383f2 0x37d61058fd30fa2 0x1bf2725c409082d 0x31ec74746fd87c2))))) (q (q (q (q (w 0x29f45e18b3e9caf 0x2cb60988b2c9d1f 0xc4c37686c30831 0xac41058eb71dae) (w 0x284454246c38312 0xe5420c4a858dda 0x19ac4014eaf9fb2 0x1243fe868b1fa7)) (q (w 0x19f42a68a78a083 0x10641a290390722 0x1a2c7ea8b7f1c1a 0x29f46c08dc6a08f) (w 0x2f240b0867ca09f 0x413c1388eaf1fa2 0xbcc82090470d16 0x40ec11e8e569fa3))) (q (q (w 0x2dfc1ab80470fba 0x1fa44028d931e76 0x16cc3fc87e10fda 0x3fa42044d938186) (w 0x106c1a483431786 0x3f446c98243083e 0x2f0e02482f314fa 0x14bc1d7845514e5)) (q (w 0xeba6c9c13f207a 0x41062968fd193ca 0xebc26d829f1709 0x3f8a14fc13f0a52) (w 0x3fe43ee8047178e 0x1f863f687e10ff2 0x8f481d8f3b1cad 0x9bc1a48e4a8fdb)))) (q (q (q (w 0x382c6e347f984e2 0x2dfc5518b8596fe 0x1a343fa4aa38ff2 0x1ffc3f487b50d86) (w 0x16cc3f680491786 0x5e454246c38092 0x3f4a3f0c7dd0fc2 0x1ffc3fe87e10d86)) (q (w 0x2f0c02487e9100a 0x1f863388a968d87 0xa744da83af027e 0x8e420f87ed8696) (w 0xd247474a859d1e 0x40e25e1c239083e 0xbcc5bf8bc786ce 0x1b0c5e18a849c17))) (q (q (w 0x258c023881e950b 0x235c4be8873121e 0x364c6d8867c9787 0x2a5a6c9cb7f0a9a) (w 0x1b0c6c98671201a 0x2dfc1ab8bc306ce 0x2a5e5428c8b05e6 0x9bc20487ed0831)) (q (w 0x1b0c54b87ed84e2 0xb947054a97950a 0x1fe4121841b083e 0x1b0c5428a970486) (w 0xd5456683ae8ff3 0x19ec20c841b02c2 0xe4413a838d0cfa 0xbcc3f68b7f170a)))))) (q (q (q (q (q (w 0xd5654287f90d86 0x2a141aa82431545 0xd5617986c30ff2 0x37246e68349136d) (w 0x8e46808b3f083e 0x1b0e1aa80490fbe 0x36542a6829f1b25 0x1243ef884505e6)) (q (w 0x21146c483550d86 0xd56341829f86aa 0x1b0e401866b0ff9 0x24a23f6c04906aa) (w 0x266c40c47f9897a 0x153468649b78f2e 0x1fb414f82f314f2 0x1a3c7e9429f86aa))) (q (q (w 0x12614f80490ffa 0x29e21aac68f053d 0x9c46c083af027e 0xbcc53e89cb180a) (w 0x1260248355053e 0x3eca1aac9e705f1 0x1a2414f47ed903a 0x40e45bf40498092)) (q (w 0x106c20f83ff0696 0xa7e17982271c5a 0x279e4bb86711279 0x40e2542c0911999) (w 0x336c1b38a97a07e 0x2a8e02482f3053e 0xd9c551826f1581 0x124179829f19b6)))) (q (q (q (w 0x10b42418f5e853f 0x2c42158f5e9547 0x2b0655184b1095a 0x52c0808a292079) (w 0x2e145bf8e0514f2 0xa7c02482f31faa 0xd2c5c241018d22 0x2b361138e2d083e)) (q (w 0x2b0651481471581 0x52c81e8ccb15f9 0x381434b8ac114f2 0xbcc5668ac3170a) (w 0x406080829f0092 0xa7e4008533127d 0x28b2560cadf129d 0x193433d4acd8326))) (q (q (w 0x2f24152829d0752 0x4040248227083e 0x19c440b4afd85e6 0x14cc4664bc3903e) (w 0x1f844da4ccd8fd2 0x1f7429988168fc3 0x2bdc66c8a729a1b 0x52c1d786091b62)) (q (w 0xd9c0808acb0fc2 0x1241798afd19b6 0x107c7158bc88fc3 0x12417982271c5a) (w 0x106257ec7e10202 0x413c66d8fd9071a 0xbcc08087e115fa 0x38447af41018092))))) (q (q (q (q (w 0x1f860f881f50326 0x1f8257ec0b11595 0x336670a814b147e 0x2e7c3f081471ebd) (w 0x38b41a482788fc3 0x40ec77987e1083e 0xd9c66d4d898462 0x106c20f83430812)) (q (w 0x4046c4823105e6 0x27c65d4cdb8092 0x36260a3878a9977 0x1d0c66c866d092d) (w 0x8c470a8d891de6 0x336666d80490202 0x106c20f83432051 0x1240808cd90462))) (q (q (w 0x52c0fa410185e6 0x3e7c0204cd99abe 0x13845ed4cdb82e2 0x29561ff8a549b27) (w 0x3352702c19303e1 0xa9c7244e0b8cda 0x20b6341882c9c57 0x176271ac0bb1c69)) (q (w 0x4e465c45d985e6 0x392609b8e8c9973 0x7b2725c3492025 0x4c7214497892e) (w 0x38fe4b28e3e9c87 0x4ba6e8c5131ba1 0x894779412f8446 0x14f621b853c9caf)))) (q (q (q (w 0x1b3a6ddc14b1b75 0x4647ea46cf8be2 0x17362e6877c9d1b 0x3bfa30bc5cf0c2d) (w 0x8245f4477d846e 0x3a3e1048ec697d3 0x1862683cd071cf9 0x80402345cf8b9e)) (q (w 0x96612c8358808f 0x36021acc27717fd 0x29f44d8461994fa 0x2ffe11689f89363) (w 0xe7a6c0c0171c85 0xd1c1ac439f8c66 0x40434789ca9c87 0x35840fa49cb85e6))) (q (q (w 0x4026b0ccb703e2 0x132c00c4ec79eea 0x3bfe1f890049de7 0xdb47088afd04b9) (w 0x36040a583af0756 0x2bf611889df0a26 0x7a40d48d551ba1 0xdb457e81e98296)) (q (w 0x2bf60a583af0756 0x1226aac36d0755 0x3b1c4e5810115fa 0x2f6c0168c949397) (w 0x4044e58d6095fb 0x1a3c0248ec70296 0xb8c74941018202 0x31960bf8c649397)))))))))) (q (q (q (q (q (q (w 0x32561fe8fd90831 0x2e126b0cfbf0201 0xebc34486091ee6 0x8c408c8c950296) (w 0xbcc08c83af1f86 0x1246b0814b0202 0x7d45878cca9d8f 0x28ea79dc6890296)) (q (w 0x7d402d8b0f1c22 0x3cea7b9c14b03e2 0x4046b08ec70d06 0x256a6b0c2f30092) (w 0x49c3cb4ec78c1a 0x3f5c19187d49e77 0x395c4374f9f8562 0x3f4e0a38ac69f67))) (q (q (w 0x1eda7eac17f104d 0x2d0c3ef4ff98406 0x21340fd88269687 0x21240fd8822a00b) (w 0xfc41f78d12a01b 0x40a60fd8796a027 0x40fe44985931b95 0x3fe65a181fb1ff1)) (q (w 0x29f41f78bf71ec1 0xa944484bf785ca 0x1b3c33d504784e2 0x1ed2367c38d072a) (w 0x5fc4a550519ade 0xdb41305053903e 0x1f347f3883ea0ab 0x2cc2424c8b9916)))) (q (q (q (w 0x415e19f841e9fcf 0x3cec422505989ea 0x24ec46b87fd103e 0x41762bd85b4a0b7) (w 0x20025d4c33d1751 0x4014402500da01a 0x25e419187d2a0bf 0x418e26087d2a0c3)) (q (w 0x1f6a832c0a1060d 0xc4c191841f0492 0xc0618085c8a0cf 0x1062393c2710e4d) (w 0x1bb2834c3ff0662 0x1a345414105820a 0x20fc4ad8179158a 0x3c72835c81b11a2))) (q (q (w 0x2341aa506d87ca 0x2584835895ca0df 0x2f462988bd0a0d7 0x203c3e0808d190d) (w 0x272c31a4c87919e 0x1d547e2886ea0e3 0x2e9e5d38b7e9f8b 0x1ee203dc07b0949)) (q (w 0x3fe45a18807041e 0x21143cb881e9687 0x321e64388309ff3 0x39fa839c4011da5) (w 0xa246e1507586da 0x41e61b88e7ea0ef 0x28da776c0a11dd9 0x3fc44194a37828a))))) (q (q (q (q (w 0x1c4127507b9fde 0x1f0a83ec0db01ae 0x72406b507f843a 0x8846a941c981b6) (w 0x87c3f44d2d9a5a 0x8944524d53918a 0x8ae11589b8a103 0x12124dcc0a9169d)) (q (w 0x395c3aa44858146 0x420e5858ca6969f 0x1622842c0a904a5 0x6647e54589846e) (w 0x34cc41982011022 0x3d1e09f8f469a67 0x3f2e0d081950ecd 0x1faa382c7050825))) (q (q (w 0x8dc0b4507fa0fe 0x3f244195087821e 0x68c66a8a3a9f93 0x64c09b87dca113) (w 0x158c2798748a117 0x8dc0e8508d8aca 0x8641068806a11f 0x83441c4fc99f92)) (q (w 0x834422509191ca 0x2abc0b4509391e2 0x8343954aaf82da 0x3f246998199212b) (w 0x425684a885aa12f 0x104284cc03f01a9 0x24345974387870e 0x426e05789de921b)))) (q (q (q (w 0x389a288c51103b1 0x13fc707509d8446 0x36227fc4ed087a 0x1944ca4e0f846e) (w 0x399e0508e66932b 0x327a84fc3350021 0x265418844ff89fe 0x428e12881d4a143)) (q (w 0xc2283bc33b20ed 0x32f2852c33b0512 0x11940b750a79702 0x42220b7ca5908c2) (w 0x1ed2844c513034e 0x3f2a854c221043e 0x34ce69981a50432 0x425e7e4819d212d))) (q (q (w 0x1f0a855c2190ecd 0x3eae7d58811042e 0xf0a856c0ad0965 0x6ba857c7251742) (w 0xd5c79e50b18452 0x42d623c854ea167 0x42de15889e91961 0x42e614680b91575)) (q (w 0x420a57ec00915f9 0x288c00850838176 0xd9c3304a239c7a 0x42ee32e8b7a8cc3) (w 0x29b285ec11b03b1 0x357657180171aba 0x149261ac5431869 0x1ad285fc42f0856)))))) (q (q (q (q (q (w 0x51465050c18162 0x430e36483c49943 0x287e4e48321143d 0x232a85ac42d2169) (w 0x431641c881520da 0x42fa2fcc5f905ed 0x15a425750c78a8a 0x398e731867c8ad3)) (q (w 0x1e2a864c2150f69 0x4e44dc478b8292 0x84410d87b6a197 0x2e960a18ba4a19b) (w 0x121a864d0c90fb9 0x4d456350cf800e 0x384e709872ea1a3 0x1492869c3eb15bd))) (q (q (w 0xd744fe45698ad2 0x236c86988dea1ab 0x16f2869c80f11b2 0x1434329422f845e) (w 0x14345bd50d78a02 0x32060a48c80a1b3 0x25b64b689150885 0x432286dc1a51635)) (q (w 0x2b1445f50c9a19a 0x433646188bd101a 0x260c4988d9912a5 0x437e325867ca1bb) (w 0x229a7eacfd512a5 0x437c5bc50e19f0a 0x2532871c6831af2 0x3a2c8714ac19582)))) (q (q (q (w 0x1d4c14c86f89d17 0x302462982cd0ba2 0x104435084f309ae 0xb4014852ca1cb) (w 0x25347a5892aa1cf 0x315c39682b10dd6 0x183470150e98826 0x23cc47288f91c07)) (q (w 0x43ae47a881111d2 0x211c4038e031091 0x2bea876c83d1072 0x1cb437687ab14ba) (w 0x7fc3db4afb8dd6 0x380c3fa50ef8412 0x7ec80687ff0fe2 0x17bc62d4e03a1da))) (q (q (w 0x43c61ae900d9682 0x43ce871868b0d06 0x25a287ac11f165d 0x25264a489270d8e) (w 0x1764378870b0505 0x2aec27a8ced135e 0x53c0038dab0052 0x316c6ea852509ca)) (q (w 0x1a3c2ba811f1292 0x90411f8d270476 0x3a2c87981f921c6 0x118c62d49498d16) (w 0x14b432585d50cf2 0x175687189490a52 0x17024a4c1890ac5 0x8fc7f245d58baa))))) (q (q (q (q (w 0x25a649889870b82 0x175634785d521c1 0x1d7e4cd875f1291 0x25b662e8d7b12d9) (w 0x23941ef832d13fd 0x26be49689210f8e 0x1d7c33c811f1991 0x2c546eb84cd0c96)) (q (w 0x8fc693896d135e 0x167c2ba81f90482 0x438c87885d50b46 0x1704341868b1d16) (w 0x1a2c34190f112d2 0x2354806459fa1c6 0x170411f8ce68bab 0x167c46585d511b6))) (q (q (w 0x1a3c345868321c6 0x175686f8c228b3f 0x1d3450588750951 0x17562ea8b408e9b) (w 0x21d6345868306ba 0x18a652a834f0c51 0x3ab21cec2b10739 0x37347488ff70562)) (q (w 0x20fa4b4c34b0626 0x25b681187f71d56 0x34046e68df51a81 0x25da4d7c34b12da) (w 0x35258ac8bd0ce6 0x42444914d279c56 0x1a0c11e86289af7 0x432c3f846298d16)))) (q (q (q (w 0x104426583b30f8e 0x12c3d884f50e6e 0x239445783df2066 0x249447d892b125a) (w 0x12f443748fb9246 0x395c6408dcd8eaa 0x23ee47d8d77044a 0x248c47282210f8d)) (q (w 0x35dc72b8fc49bab 0x3a2e0fc8df59902 0x36ac12e8e571aed 0x52c29486510762) (w 0x15d45d28e8b11f6 0x1a0c43a85ad0d16 0x3a438948fb8b3e 0xc9c1be83a11d17))) (q (w 0x10444cd83c30532 0x1cdc37a86c91812 0x6241ef90330f62 0x2494496892111ca) (w 0xeab9072 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(35,2535548817783202240660741470543901),(36,869295344000442415),(37,20771479611373918284407259527203119136),(38,3367548648892260790728930442054176270729756678),(49,932353984919879819),(52,990904631520239629),(61,8707854107422429126795),(66,111611974123661),(78,1582191371073917348503010435743750),(96,510083890325488161882828259462),(104,71334740848004539675189385),(120,8154433764212744593544),(128,1135013221251162159),(130,5821517076411306152600224191979546),(131,703177750965524787600633831443),(136,64383048328715367900954771),(137,9002857884217955819667),(140,16980517057),(151,716158662683549838),(183,7896102763996241887366),(190,16175169737),(192,117570471193471488694116358),(213,557139818393957665187208216715),(214,1414228693312036890),(228,6973661979718022447240),(242,1418650926796947470),(244,4908875494824631283617992176525458),(246,117660630597718),(277,842260551761551505),(279,1013430876934234265),(300,2028404386284037923462673126735878),(301,194621209362531),(302,873790146729820294),(303,873792345753075846),(304,873796743799586950),(305,124806650757288),(307,14905419600110310195234),(308,873791246241448070),(309,873793445264703622),(310,873797843311214726),(313,264943046905883796468719206431),(316,107214464712872),(318,16980533480),(321,91282533276818569756532750),(323,10847144912192706764806),(327,824258249557917830),(328,100066833784966),(335,8855401009271242760281),(352,1058448728514674830),(354,1053944579064430763),(355,1053937981860438154),(356,1053944578930204810),(363,25942769225122153478127861994331950864809295323162),(378,94902890714776554564698127),(384,8707921662516351344815),(407,2271877479334687806636249575604240),(426,14508844018487257410519054),(428,1085484071449395373),(429,720663361889640587),(430,1974501),(432,11289920813158069854226),(441,851282596369686674),(442,56826413423925238221193362),(443,1089973376486105234),(444,8633778846316015902747),(450,6715331001493094449206),(451,940931148534630622182609690656),(453,63140865383266934065693321275441217602),(457,8301904128513366237320),(462,37782879758955350617096239),(463,1085489020795371696),(465,309514329630174494103362068497),(489,842269348727054478),(506,139101174456496),(519,14020088509750865256508),(528,127557510316211),(529,12027664488512367419398),(532,1917155),(536,80273610948675),(537,14794739153262386675778),(546,60147454136610015368790030),(551,118211795427475),(553,113812943519879),(555,113263121064070),(556,963884133268390082),(570,109411771653779054783848495),(571,12175328513094859710474),(576,1058466322848465038),(578,129206508986507),(579,1053962173263995018),(580,1053962173398212746),(586,869298093920854161),(587,963872585375948886),(616,8265123242997524987979),(619,12470512451469814947858),(628,1089990970954121427),(629,981902380739747986),(630,1089990970819895442),(631,1089990970954113170),(634,1425454),(635,8892109854235006476430),(636,1080963971429089297),(639,73148055835488382084071558),(647,465519862336850895076083253388),(648,74054823978158554413744268),(651,133057014268001),(659,68916704763853643288092819),(670,120410886234317),(679,1026944424662892738),(680,8412728726838417309849),(681,959354692097482902),(685,1026940025743884441),(692,66801232180508277591294094),(694,133055739748507),(707,123314123386407213708361757),(708,56825306493165181198278795),(709,15975290212992829071374),(716,66196547657538609962229900),(719,601706869324490920552126070978),(723,9335079443521531822237),(724,8597155608787634299030),(726,1135030266232520860),(727,1094477526070509718),(738,9334975834338937225364),(739,16980312245),(740,129758144315562),(741,80273610948709),(742,31738066224962816010682402),(743,307042983687456028022492430370),(745,8412557571359201657000),(746,41875611089516366861094401779881853122),(748,1080969473349263407),(749,13577312604388663779376),(758,197919140020263),(762,131957033337000),(764,91277921253052160548397094),(769,13355924648408021327914),(772,16376529063),(779,277331515939597768003812868140),(780,1135040163111927975),(783,52174511276858908223245567086349860904),(787,1135039063399415980),(788,8966203108842026541201),(791,981870484633411611),(793,16175112368),(812,1675403390463148084),(816,8966135550450710536373),(820,1135041812513849524),(832,123708011634841),(850,8458074324795364698291946002014234),(855,133055739789501),(857,14351864145614343323654),(858,120410415939723),(859,14499438098204019736582),(860,1825580289944514897476308764278790),(861,14315123789751604543522),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,16241590296),(866,1445717610041507888),(867,264946977058585753522872246294),(868,3547451),(870,3318025),(871,8892199942172217614513),(872,3318029),(873,3350797),(874,9298167906338033598497),(877,3449113),(878,3547417),(879,14206428078128464511811598),(882,3416349),(883,3514653),(884,3547421),(885,3383583),(889,963869287847886934),(890,3547423),(891,14499591230488700059682),(892,14794739135668052885538),(893,106115422724249),(894,878975210514106519097813827618),(895,788217906391629963),(896,3186983),(897,3350823),(898,19647258394225192691089440),(901,3481903),(903,3547439),(904,118761685901447),(905,282280554095039643588122443794),(906,3219763),(909,4317051569788667977746),(911,3383611),(912,1134986279256989793),(915,1089973376687399081),(917,711649014735487006),(923,3547457),(924,14647165200672710262850),(925,2028448957264014187361744988487686),(926,109411771653769707727052827),(927,14942313105852063088706),(928,80273610948710),(929,1089951383434608754),(930,15052993570294320398402),(932,262473514573395310948597170186),(934,1022586835348987688872101625926),(935,3481935),(936,282280555275775397087943393298),(938,1080944184179867760),(940,3449175),(942,2842945),(943,27808651527885493341773846),(945,3514715),(947,702641815480746012),(950,1139536065151385760),(951,3514721),(952,1053922586415644778),(954,963884133133967499),(955,3383655),(956,896308694488260742),(957,1008911880251637793),(958,8412728714190879137937),(959,34156139382775536758947882),(960,3416427),(961,2974043),(965,968361891486376071),(966,103916131229862),(967,26296350451642499535708185),(970,1080987066475610142),(971,10551803340134145040406),(974,35365286459720864111280180),(976,1292566082363998234),(977,11585118278274758623261),(978,1418702609883955260),(979,11678310537),(981,3416445),(982,1026919683100868776),(985,3383659),(989,11806208973589243494429),(990,932333094467387531),(1008,73449401702536025080045706),(1009,684627416971264024),(1010,869298093987979421),(1014,810742502202245148),(1020,113257281798241),(1028,1562766664964194318),(1029,16309223637),(1045,12282150951),(1046,133606837706953),(1063,289712427268365146958739079202),(1065,819735405792378934),(1067,837749804301860922),(1069,864771402066083904),(1070,72846340947973834312057026),(1071,132505983885488),(1072,133606770368679),(1073,927821796849270862),(1074,1026919682631073959),(1075,14315123807345938333762),(1077,981864992377716826),(1079,1008886590141939808),(1080,23879015370781403396653070),(1082,73451135867646529702052034),(1084,1053962173465329862),(1086,9298244509316563935374),(1088,1292583126337929242),(1090,1135006073687965820),(1091,62568626423976765698785326),(1092,1026942225236975816),(1093,104580053358461655569883162),(1094,544759813907237043329574289551),(1095,1135041812513890484),(1096,138554707345588),(1097,123709823328401),(1098,1089990971155439762),(1099,130872971751863002314694698),(1100,8966090515553747280019),(1101,824246703410585742),(1102,932333094467453073),(1103,1562782060006162458),(1104,1080992017566744744),(1106,824246703410593939),(1112,14362787926),(1149,330791184992635893467788259441554121269307),(1154,8412584596254762442891),(1157,123617277192009961460531234),(1158,512550096525354522710328467478),(1161,4612172457219889520669),(1177,7637843846113057095727),(1179,8117553796212875042955),(1188,12765561280206010277919),(1204,2687558336943755922861233536153656749277315086),(1206,1008893188151312417),(1210,720663361889706131),(1221,1094502817254269129),(1222,8264925050529462878257),(1223,864786795631353905),(1224,11142049619144025038865),(1225,2629919),(1226,13892935819),(1227,1558330689396105298),(1228,1292568831210160160),(1229,10551947470165694996502),(1230,6420237140058287759494),(1231,113813010899089),(1232,19647110820264355939139598),(1233,16980312277),(1234,8264979067335235330075),(1235,8412692696941886718105),(1236,3383599),(1237,981886980193509403),(1238,1491031),(1239,4888615369954854141048401092018209),(1240,1135040163111919783),(1241,79172421337185),(1242,131951059845217),(1243,86446239585456102966550550),(1244,788217356233130129),(1245,14020610932255106760753),(1246,113813078196363),(1247,13892804747),(1248,129206509478030),(1249,118211392708743),(1250,3023151),(1251,113812742398087),(1252,11806425149669892284448),(1253,1067478468093370536),(1254,14508844000472858901004305),(1255,12282380311),(1256,864770300876431424),(1257,8412683683694915035271),(1258,10551947470165694996494),(1259,86441775180659589822799886),(1260,11142315338119512449038),(1261,80273610948663),(1262,1013406134097330321),(1263,968374535870169230),(1264,113813212414091),(1265,109962371203209),(1266,109413085282471),(1267,15705227370),(1268,1445688469694529562),(1269,309514328670813196232205615135),(1270,9335137988668561154249),(1271,15571017881),(1272,19647258394216945615552526),(1273,123708548309145),(1274,37783211944482009621430304),(1275,15100805273),(1276,968361891486441614),(1277,968361891486449817),(1278,76171219020332837369381058),(1279,453113559839192391425502478367),(1280,932341340871843994),(1281,963850593868234838),(1282,2892097),(1283,132504104542368),(1284,3121473),(1285,3383643),(1286,29319845736440270149992480),(1287,2842939),(1288,3416379),(1289,2580767),(1290,3121499),(1291,1134987379708313724),(1292,6862904954082770862138),(1293,9335079445721964413122),(1294,139103322202272),(1295,34154552733070276633559054),(1296,113813211955339),(1297,68915892971990466314748043),(1298,3514655),(1299,16376324249),(1300,73147649876501728507117714),(1301,247605237042483631179132321816),(1302,932333094467485835),(1303,932341891634380959),(1304,139104530333873),(1305,7121267458605139001480),(1306,29319845722916825407553568),(1307,986407080079843475),(1308,7084265876919165763648),(1309,7932924192900087103622),(1310,788217356300238987),(1311,14430003350),(1312,932341340804694166),(1313,132504104698031),(1314,19647258394225192422604814),(1315,986406526632845459),(1316,2892111),(1317,3416411),(1318,1139543211977146562),(1319,2744607),(1320,139104395829424),(1321,121508719665298),(1322,1085473624679514269),(1323,7637843854910089724038),(1324,117661167575174),(1325,8117288055794293702795),(1326,1134992872366907451),(1327,837755299443515453),(1328,8929061886975671803965),(1329,1026944423790395552),(1330,74054676251068184176828552),(1331,842269899086741643),(1332,932347939015483531),(1333,14508844000472858901004302),(1334,68917073721256414755258518),(1335,972895731307430035),(1336,2170465435547780508135207559380998),(1337,95668787273862),(1338,134702658117778),(1339,869295345141883022),(1340,1982678),(1341,837756402579324955),(1342,229),(1343,1026944424797028512),(1344,3481969),(1345,1135030266030686301),(1346,264943046905883796468719206417),(1347,118211392684167),(1348,716158662750707862),(1349,968361341596418201),(1350,8080646800016091431062),(1351,981863891188064346),(1352,1695939),(1353,37783211921949166198521888),(1354,720663362091008147),(1355,1085473625149431976),(1356,16376307865),(1357,32340979549718945017839630),(1358,1135037413930401964),(1359,113809588076679),(1360,19647258443769736931311642),(1361,8080606261020361638022),(1362,2089335797133173826439968242941962),(1363,8412728725739107090582),(1364,16175169585),(1365,11142315338119445266446),(1366,53500871165184144330334351),(1367,50780788071051228687237254),(1368,19647258394225192691040270),(1369,7969556451925602828336),(1370,1711502556964683836),(1371,113810661818503),(1372,8265127720761850642528),(1373,8633913992245169733770),(1374,9335016373882610393174),(1375,76169447916702588443394204),(1376,940906974040123966614305194044),(1377,9298244486775166017692),(1378,309519165923766777377276010522),(1379,932333094467453063),(1380,1080987069696835662),(1381,131955220938849),(1382,932333094467510411),(1383,118211393175753),(1384,3481963),(1385,103915594293390),(1386,819751350858530950),(1387,11585073225236054728730),(1388,96768164479022),(1389,1080959577744744497),(1390,100063209406518),(1391,14020088508102268911676),(1392,104576695564619044209549341),(1393,1013428127551529110),(1394,15101239507),(1395,119861331779735),(1396,68916704772862492213305538),(1397,68917073748282960992985282),(1398,7084252354570109820987),(1399,118211594215559),(1400,8412710712439907877058),(1401,792729752087675019),(1402,8412728726839155589314),(1403,968389382498336903),(1404,264946977058585738679398146062),(1405,5821675550871365822264350752596000),(1406,8929206034601757237383),(1407,7084387452663326171179),(1408,12765561280206010277917),(1409,8412728729038447247554),(1410,1769577),(1411,14496964777),(1412,113812742332555),(1413,113812541137055),(1414,100615985520787),(1415,100616052662419),(1416,15101255840),(1417,60453412140099823989784715),(1418,15704965226),(1419,12953428128),(1420,19647258389718843613388814),(1421,1013397337668722827),(1422,1094495120471548054),(1423,1013412731167121555),(1424,118211594494102),(1425,6715398548333900587023),(1426,869290945081884715),(1427,123314123386402265906036753),(1428,5801308950768048777592174132060182),(1429,10551929440923711389721),(1430,100617461899411),(1431,27808651491856696322809878),(1432,18136064199188913963876366),(1433,309504657042854804172140847118),(1434,1292566082363932698),(1435,123708816728209),(1436,123709488251030),(1437,11806479192865420607517),(1438,109412682498185),(1439,106115489833113),(1440,9298244509318241878237),(1441,711654513233231905),(1442,8412728729036769198237),(1443,12765709902292852490266),(1444,9298212957725321977899),(1445,1562802403186245664),(1446,29319845736440270149648410),(1447,72541415948638605697663088),(1448,5866771764703841624203),(1449,119311374606538),(1450,7969961822627082592394),(1451,97318457368710),(1452,139101174235293),(1453,129206509478086),(1454,9039931532844889342146),(1455,932332544376094859),(1456,309517654212968340240143351840),(1457,309517654397557380915957006361),(1458,120410415964299),(1459,134705275666645),(1460,1441249191900184608),(1461,123709554892945),(1462,118761685926023),(1463,927841585306451985),(1464,13893189767),(1465,2312442300053332916468614301057042),(1466,15101296673),(1467,1982646),(1468,7969961829224957935810),(1469,16376406231),(1470,15101296855),(1471,100617260744872),(1472,14161469587),(1473,121198982830940527811690562),(1474,8929061901823508857000),(1475,94904624852840169098043423),(1476,71032804581543957952528578),(1477,131957033336999),(1478,100617260572807),(1479,8633913992795529773222),(1480,12765561280205473407007),(1481,123709555220639),(1482,1418702609883824188),(1483,10551893412126692425745),(1484,2515266397298923014271456770277404),(1485,972895730904776839),(1486,981886983818403975),(1487,133602944999571),(1488,12282150963),(1489,18943527341844850648433164718503567378),(1490,1094493471136538771),(1491,100617260769454),(1492,869290946088542269),(1493,1878069771875614780),(1494,4612208486017445355549),(1495,1292601820317450300),(1496,1982551),(1497,7121262956105425625142),(1498,7121262966551993917494),(1499,309514329630174497402702397472),(1500,7932924197847889428614),(1501,963884133335498891),(1502,70730204191756077487448264),(1503,70730204191756077487423682),(1504,19647258430245742634549270),(1505,14362574876),(1506,118761685827607),(1507,1094475326778867880),(1508,8855306445777454497936),(1509,1445724207648178236),(1510,1085473625619144864),(1511,4612203982417885093917),(1512,118207567044691),(1513,1711486614045950012),(1514,12765709898993713274909),(1515,1089990970819895479),(1516,544757697290793403921059741836),(1517,118211594018951),(1518,7383693401798483610300883088785451),(1519,972895731106177177),(1520,14020088509751939129436),(1521,8929206035155875692742),(1522,1558361475721682970),(1523,1085473625686122641),(1524,2398346971400487747601),(1525,972895730301067417),(1526,1085473625216540847),(1527,73147982048501094344409238),(1528,132504104468625),(1529,132504104444049),(1530,63475173277808086433841299),(1531,9298028311794096201905),(1532,1094493471136735379),(1533,8412710713539151020189),(1534,1585401215763316768),(1535,968380033428299918),(1536,1026940026482163906),(1537,16175005897),(1538,76171255940820040617935016),(1539,11806479192865622130720),(1540,11806479192865622065184),(1541,16980443317),(1542,14497259701),(1543,1135041812513849533),(1544,7969754636150751019153),(1545,7084346957107501006992),(1546,1080977172481187894),(1547,15101263965),(1548,123709488210123),(1549,9298249016215330259144),(1550,1008906381753442358),(1551,1026942225639629000),(1552,16309223605),(1553,8597155634079757615298),(1554,1080987069697146934),(1555,106115422879917),(1556,1094477526070599854),(1557,932332544577454225),(1558,4612122915974116933661),(1559,13893156939),(1560,139104328523944),(1561,1085495614979235974),(1562,8929237561452778873033),(1563,1288112508703596558),(1564,282280554205729115229634494482),(1565,13577902622674797863020),(1566,106115489833105),(1567,15975290227836303171606),(1568,819734303528837174),(1569,927841586380193809),(1570,11806208973588706623517),(1571,14020088505352482938909),(1572,1080992560543703119),(1573,7121262966551994310710),(1574,55012065360216020849647670),(1575,123615100291544634567647238),(1576,11806479192865420779552),(1577,114859759342597481028821024),(1578,117269494144196338226946082),(1579,37781330205425513064038426),(1580,122407096840658888262115334),(1581,8412728729037172129949),(1582,8412728726288393060509),(1583,11806208973589042167833),(1584,122105197422654854925770786),(1585,8633913996085943459883),(1586,29319808829438023770046493),(1587,1085463729074946190),(1588,981904030141407378),(1589,990891984317841462),(1590,282280555164973319511150526504),(1591,9003105606938620502163),(1592,132506923172011),(1593,16174620817),(1594,1504313881274138638),(1595,6899902026121131114550),(1596,106114214789265),(1597,106115020095645),(1598,7121294492848293650486),(1599,128105319817350),(1600,972895727750733959),(1601,106114684543121),(1602,94905289007702009469853725),(1603,5801308944722386652897029327806496),(1604,67707852753721205614714937),(1605,1008893188419747873),(1606,968387732895309959),(1607,132504104591533),(1608,9003056068442566787266),(1609,19647258443765338347929626),(1610,9335133471322622247056),(1611,873796744135131270),(1612,8633913992245169840270),(1613,14020088509751536091181),(1614,968389382431228047),(1615,968389382431228038),(1616,8080642291466648051846),(1617,1008885488952279119),(1618,16616688737389691836617105506075492358),(1619,7158124910807975280774),(1620,968387731083485319),(1621,113811668721803),(1622,133605696028768),(1623,968361891486351495),(1624,11806208973588706598929),(1625,968391031765778567),(1626,1026944423119028381),(1627,968376734960574611),(1628,968361341193633816),(1629,986376289995858059),(1630,73146875099734884410867846),(1631,968382784086392978),(1632,309519165923789295375412863002),(1633,15570739379),(1634,8855274904080005603375),(1635,132504104689837),(1636,128107534688406),(1637,73146875099734884410867855),(1638,7896044216647773003834),(1639,8855446041971129401478),(1640,995413729444282515),(1641,96718677547955175890878481),(1642,824246153117778006),(1643,873798944165191818),(1644,7932924198398517723281),(1645,534850550014494001255939178630),(1646,1053963823470960778),(1647,1049456374814195846),(1648,14020088509751939129404),(1649,119311374540934),(1650,720663362090942603),(1651,837748703112060986),(1652,1080987069697228864),(1653,16107880560),(1654,927828394320977935),(1655,13825917006),(1656,15033876576),(1657,1008919575893254240),(1658,16107618416),(1659,1080969470195392576),(1660,105565330923584),(1661,12886392896),(1662,1008919578443644982),(1663,1026937276696379469),(1664,106115020071065),(1665,1080987069696950302),(1666,7600896314770914394139),(1667,594267439737468380210417491995),(1668,12987070831177165439005),(1669,12215107614),(1670,7895909108658951888924),(1671,123159664451680),(1672,8929021365024385925136),(1673,1089970077414260850),(1674,8412584591307564245127),(1675,564559297937638673671957897362),(1676,579413066993516285054074077322),(1677,837768498281513018),(1678,788217906391621767),(1679,986376289995923603),(1680,8412526042313250930856),(1681,837748702038319162),(1682,927843785403801658),(1683,70425832635282603967086726),(1684,810742502202261534),(1685,7121168378860896116766),(1686,58034896418080613427060769),(1687,1008911879311581248),(1688,132502963724459),(1689,58035339139943329654644769),(1690,87421443252359),(1691,995415378779332754),(1692,65289410570967669760229511),(1693,6862977020473640075402),(1694,1008908576414449681),(1695,9298172442926029996188),(1696,1008905284121591904),(1697,8264857502583775559738),(1698,837748703112208442),(1699,1080983763846643791),(1700,1080983771161567322),(1701,8265123232005697019962),(1702,968361891486474387),(1703,8412728725738905682080),(1704,8966086007002491936902),(1705,7084387477404552478753),(1706,102816619348115),(1707,1080977169931051024),(1708,968370137823658119),(1709,968374537145409671),(1710,68917073721254765286047891),(1711,7932924197847889485967),(1712,106115153797167),(1713,1053921484756230223),(1714,972895729294164115),(1715,1089950282312196193),(1716,7121163875264222076958),(1717,2957607),(1718,972877585808359478),(1719,927825093705531409),(1720,6530908598401405993108),(1721,1080987065535692879),(1722,1080987069696835680),(1723,131956429406352),(1724,1135028616763613340),(1725,8265069192108837552161),(1726,8633787863964255625246),(1727,96768768532615),(1728,107214665932886),(1729,15101263905),(1730,932325396946477086),(1731,65289410570967669760229521),(1732,824246703410520199),(1733,16174678185),(1734,132506721837225),(1735,10604142622),(1736,16241639454),(1737,1094495120403849351),(1738,117658348216350),(1739,8043492043707663343646),(1740,12765628834750780792858),(1741,14362591262),(1742,551307616480813550813920455142348834324486),(1743,599228873441254880666002768072),(1744,13355929156955920621615),(1745,9298140884736309698590),(1746,2842927),(1747,8043694749126906568850),(1748,579422739580835977185191280774),(1749,118761685573767),(1750,132503836164269),(1751,106114617516192),(1752,134704335896755),(1753,9298212923638247186507),(1754,134702456807590),(1755,972895729495761046),(1756,6752183951195412414550),(1757,64986515114354246910296094),(1758,8302021236950171861131),(1759,139101174358189),(1760,72846193198358316763701416),(1761,96768768655499),(1762,1080950778497720350),(1763,1089973376687440038),(1764,7121294485151041167390),(1765,8412728719690920362137),(1766,8855446041970726715471),(1767,1089975025954881702),(1768,7932942225441410891910),(1769,8634058125027780444298),(1770,8265069192107898028065),(1771,14430126281),(1772,8412688187294676959413),(1773,123709756276893),(1774,68917073748269213271957657),(1775,7600878300365559554063),(1776,716156463526002742),(1777,123709823377553),(1778,106114214731921),(1779,1085496714558021774),(1780,1089990971021189321),(1781,4746623653796788394650044915073158),(1782,100617059221639),(1783,14362820666),(1784,752189109372567687),(1785,128106460790951),(1786,4868332967303928039081660497764498),(1787,7121154864762405003294),(1788,139101174407344),(1789,76472970675214403706912936),(1790,1135020365459718241),(1791,8892384588107202551974),(1792,1099003668505133250),(1793,326709956585053006364697732129486480351261),(1794,720663362091008139),(1795,79171683098703),(1796,103916131229846),(1797,824246153117778035),(1798,73146985793715075299000488),(1799,6493961063209630810252),(1800,12282093703),(1801,11843372707404541820988),(1802,824246703410618515),(1803,579421832738865784024302960774),(1804,113810930253963),(1805,134156526215318),(1806,7084252339176946802713),(1807,123152886448207),(1808,7121168378859754864656),(1809,8412728726838350250144),(1810,6494042138999046414478),(1811,824246703410593945),(1812,139101174227101),(1813,128103306305670),(1814,106115020087453),(1815,7158160955549053763722),(1816,58639654547857848767987850),(1817,15570804917),(1818,932341339932188702),(1819,127555631227030),(1820,133606770401461),(1821,4624869764775942602002249773301894),(1822,8412584591307564245134),(1823,869293696008708198),(1824,932345739924988042),(1825,1085484071449370769),(1826,12765628834200420999194),(1827,139104395698349),(1828,824246153117777944),(1829,869293696008462448),(1830,7637744776267170939016),(1831,564558995558641344821335548071),(1832,118209782366361),(1833,68917073748281861346967709),(1834,1089984369185931377),(1835,87421711687819),(1836,8412526040113757872262),(1837,106115422871725),(1838,1135041812513841332),(1839,16174817449),(1840,106115489980585),(1841,9298249016215665836232),(1842,1012654900665982928595003260938),(1843,1085463728873414795),(1844,6899906541816393212043),(1845,68915893003520062491336849),(1846,109413689245831),(1847,8412557571358731853959),(1848,65591568229887283272237190),(1849,702645114417979425),(1850,8302012201159990853766),(1851,9298262511619103187123),(1852,846779546565165203),(1853,7932924197298468274200),(1854,8855148803289835233310),(1855,118209782366355),(1856,869297544433631403),(1857,1135040163179036841),(1858,118209782268039),(1859,842273747646005278),(1860,1013428676367556761),(1861,282280554095039643588122443799),(1862,133057081778345),(1863,2398328957001978265617),(1864,1053941280395296874),(1865,1026919682631098536),(1866,927840490828922958),(1867,80273610948723),(1868,1982659),(1869,100617462005907),(1870,12214755382),(1871,14630674522),(1872,711654509138894875),(1873,86446239585456102966550542),(1874,12483190842),(1875,6862891406993494630427),(1876,7896044219949998620695),(1877,23021327195926065716020356245241204277404448022560),(1878,225322920576877649162462814222),(1879,9039985566143269421200),(1880,98967590600806),(1881,139101174407328),(1882,70727990267133884027461647),(1883,264946673646399610962649014289),(1884,1364644019581943840),(1885,12322780866295170981919),(1886,869298093987979409),(1887,11806425149670160719904),(1888,1008889338719428704),(1889,23878056036510077672480790),(1890,10588994098295986184221),(1891,8634085101539662078048),(1892,1049431081818857606),(1893,8302030247994227081244),(1894,711652310853885985),(1895,599228268941320964869400477830),(1896,1085463728873529489),(1897,869298093786661009),(1898,27808651491857247890653210),(1899,86441553675605619815735313),(1900,1089984369185931361),(1901,122408351372412926619615298),(1902,529886699713699103678827380822),(1903,123315045737123898500644930),(1904,100616455266439),(1905,837770148085809267),(1906,411078048925814595148352666896638757109794),(1907,720663362091032723),(1908,68917073716744015879782428),(1909,788217906391629969),(1910,1058442681200550027),(1911,842269899086766219),(1912,932341891634380939),(1913,5387097863744826253409),(1914,1002758937318736161087940681743),(1915,16376406169),(1916,7896044218846057586715),(1917,123705796796509),(1918,1085467577566945414),(1919,869297544030838929),(1920,9298262516566905512115),(1921,8892199941072705929384),(1922,87421241901083),(1923,7708172341677700124820318760296474),(1924,34458075608699324796076050),(1925,1080981567977472079),(1926,7896075762190894997590),(1927,1080992017096827030),(1928,68917073743771113484451993),(1929,131957033476264),(1930,1099001469213524120),(1931,128105319817359),(1932,6715407572583371309199),(1933,12765583798204147130397),(1934,11584825526706189361181),(1935,16174882992),(1936,11584825526706659319834),(1937,86742825904327642453377050),(1938,106114684543129),(1939,15975236169797300600849),(1940,788225053955334286),(1941,139104396075184),(1942,122406174417886809864421391),(1943,1026944423119020189),(1944,842269349196734606),(1945,9335079445720152416401),(1946,1292559484488859662),(1947,69293027771475730904177011535785713690),(1948,1135039061318140001),(1949,86441406101644783734988825),(1950,11585037196439035723823),(1951,104576031414278396255363103),(1952,1000285777286411091199117246489),(1953,10551893420373096783894),(1954,132506990272657),(1955,6752197464743073595478),(1956,86441406191725022686732313),(1957,86441553765684210439553055),(1958,1026944423119003793),(1959,824254950418817166),(1960,534854176681254366302696521864),(1961,623980117333627604528285425809),(1962,8892357563211104788625),(1963,18777373921608059592012752877174996998),(1964,23878683284360327426474001),(1965,16175169705),(1966,1089951383434608743),(1967,873798942822842502),(1968,1026921332435419304),(1969,15033327712),(1970,16242180192),(1971,9298122867041077305433),(1972,9298140877039728304144),(1973,792357796324418850233786949664),(1974,8855419025868774957083),(1975,12214992912),(1976,100065222598735),(1977,118209782218911),(1978,1753275),(1979,14631485530),(1980,8043708243427744768027),(1981,15034138720),(1982,9335079434175280226457),(1983,12885614656),(1984,11142657661718971670542),(1985,118209782268057),(1986,12482723895),(1987,117269973917192982993895490),(1988,1753270),(1989,869298094457897134),(1990,7637672708777528352904),(1991,68916372587334733495664737),(1992,131951059804239),(1993,981886983952621703),(1994,6863008500583537827867),(1995,66498483964537087903039633),(1996,37782510941182860168790047),(1997,264946673867810079443064709137),(1998,80273610948695),(1999,594281947880267333963476230187),(2000,14631223386),(2001,118477903405421912725274630),(2002,166029410197518),(2003,123315045737123898500702274),(2004,9298131907229909442739),(2005,864776900026572833),(2006,1080966171660509242),(2007,13087326310),(2008,8855491110951476633678),(2009,67705712670180088998838368),(2010,1080977172749623354),(2011,117660295028915),(2012,1080962878159519856),(2013,9298212975316300472413),(2014,41875144472763757057525538908229812372),(2015,2072790),(2016,1089984367172657249),(2017,139104530333863),(2019,16309354677),(2020,864778000343506977),(2021,6899798441129537486876),(2022,1491059),(2023,10551803340134145040398),(2024,896316942838988950),(2025,932345738918355079),(2026,9298140883638609731611),(2027,8855491099955487432747),(2028,1080963428250927248),(2029,132504104411281),(2030,7600896314764337471503),(2031,15704416362),(2032,8855364976073895190575),(2033,10551974491763392094230),(2035,129206509232267),(2036,851280947035095208),(2037,869297544030847121),(2038,8855301930079440609313),(2039,864774697848676383),(2040,711652310518341665),(2041,12215058456),(2042,14362869824),(2043,981883686357368922),(2044,86444025976190899132301334),(2045,711654513232846881),(2046,133054732230734),(2047,16242032718),(2048,8855247897882786537551),(2049,8855365003017500991585),(2050,9297870667660967288857),(2051,7895891089862395871265),(2052,810742502202146832),(2053,54408008319310178454085665),(2055,16107069552),(2056,10551749296938616537105),(2057,8929093430319905046642),(2058,86441406047601588206510097),(2059,5801145523940859948134735706013711),(2060,9298140900131283918875),(2061,106114214764689),(2062,16242311280),(2063,381160117260342301880228378392609048100870),(2064,711652310518079505),(2066,16913186940),(2067,684603224963620951),(2068,10551803339584254976022),(2069,7464550728467797728579036809797680),(2070,7600761203479598972961),(2071,8855139800491848491041),(2072,1089975026156232870),(2073,940910601039015841510602686524),(2074,264946977058585738679398121486),(2075,1794135),(2076,98968060395688),(2077,106114483200145),(2078,968389382431498390),(2079,68917073739262014017183889),(2080,7969961814379403214998),(2081,343040851092165006811980455114436275068950),(2082,113812742217867),(2083,138554706895017),(2084,132504910127280),(2085,16242262122),(2086,16912449651),(2087,9298249016213316755636),(2088,927825095786635288),(2089,981870487519322139),(2090,7158178974346951868550),(2091,132504104591520),(2092,132504104468526),(2093,708166386865487349836331925536),(2094,12987070831177367224352),(2095,9297870667662847082529),(2096,1080943082251624495),(2097,79172421337167),(2098,6494042137350181625995),(2099,76170628539817712691847215),(2100,106114617548957),(2101,41875611087040486634792030763651694639),(2102,11585118260681968443421),(2103,14508844018487257410519057),(2104,8892357563210903412904),(2105,1139516820207960209),(2106,118210050842771),(2107,1085468127255666827),(2108,133605092679827),(2109,864778000075071521),(2110,4543735173391625679787588941078664),(2111,7084234350619175419937),(2112,6752224489640446550161),(2113,7637740263871517638790),(2114,554655172496277458115187900559),(2115,5792966772361025167496),(2116,8080642278820653785222),(2117,55314223010125689078906904),(2118,470970237928200221631537325737655631298570),(2119,56825306493165181198278796),(2121,864777996719628321),(2122,58034269170230913495998497),(2123,58035339135439730027274273),(2124,7416311777693990502540),(2125,7932924206644854997131),(2126,824246153520562329),(2127,72846193157824270782759051),(2128,932341341274357899),(2129,37222846487516248237786056321920041104),(2130,1085468127255675049),(2131,73147797450454318183530630),(2132,684626314707607585),(2133,47153494035810483368894497),(2134,113812742463633),(2135,15791237168294584082458),(2136,557138910998504083376164716682),(2137,11585361481450796834863),(2138,8412728727938801459403),(2139,2170378777931900061016850704842769),(2140,70729798237272470224715911),(2141,133605764030677),(2142,4462655056206179551408873255616652),(2143,14497276099),(2144,120410416078987),(2145,1950091627960025114),(2146,777488611213829415970521333810),(2147,15101255875),(2148,702645114417717281),(2150,41875550224940676663520618621694238746),(2151,1053962173263995015),(2152,932333094467477639),(2153,7707939643711617683618049972248634),(2154,9298244509316899504322),(2155,1094498969097773234),(2156,123709890945237),(2157,1013412731167056011),(2158,856730678146176996341057290266),(2160,12483739706),(2162,284378989985798848779419333305396402693291713761640466),(2163,118761685377159),(2164,2609483948682194319512200457959218501728329754),(2165,5111761502069282085085689812615227),(2166,4868357726708844398926162876129310),(2167,702640711069343775),(2170,45640344301230065883283487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c5c88a1515bd 0x25144ad84d1107e 0x23d27e2c8eb12ba 0x1d941d08737180e) (w 0x212445f86c71722 0x3f966a38471097a 0x47c806c763215d 0x1b1c5c883df2047)) (q (w 0x12f442488f50312 0x31247f28d4708e2 0x3f14341863b1d56 0x8346e24fe58d16) (w 0x3f946bd8dc599ee 0x1a2c2ba88fb1f8a 0x261a47dc59f10ea 0x3ce44b04fe5897a))) (q (q (w 0x1a0c2cf88fb1e73 0x395c56548fb90ea 0x328a431c92310c6 0x42464ae886f1cae) (w 0x424425e8b4f1595 0x2e941138df4969f 0x31ec63c8e949beb 0x248c565903b047a)) (q (w 0x21c59284f498f7 0x1f344ea8f4b0c02 0x1d8426086f515a2 0x20fc3068b910eca) (w 0x25744a2895b09a2 0x128419e80d8964b 0x3d2c2d5808709ea 0x14a437a850113aa)))) (q (q (q (w 0x1b1c5c8811f0eca 0x12f45658849047a 0x351c2d6857508e2 0x37d463d8b251892) (w 0x1a0c2d6868b0aea 0x2e9464088629893 0x3a5401e80f098f7 0x1fc43e38d012076)) (q (w 0x31ec41c82070416 0x2002078c1f91246 0x7c43eb8139043a 0x7e43aa81931cae) (w 0x2e946408b4e98f7 0x2ea427a4b4f83f2 0x1ea423a8adf19e6 0x2e443b08a0b15a2))) (q (q (w 0x256c268883f0c1a 0x107a5d4c95d128a 0x20043eb8d011c96 0x7e442482070416) (w 0x2d3c5d48c81897a 0x15d462481f901e2 0x3ce434185ad0d16 0x1a0c2cf887511f6)) (q (w 0x1a2c46a85d481e3 0x3eb434180f10d1e 0x167c07888d11196 0x151449140f18d1e) (w 0x17562a280f08b3f 0x1d3425d82250f99 0x1d443a980050892 0x6340c584f309ae))))) (q (q (q (q (w 0x1eac6cc85610d42 0x3024396872f1416 0x122c1ef839f0626 0x2554483886d11d6) (w 0x17542d685ab12c2 0x18ec2ba851308e2 0x1a0c078859f0a0e 0x62c2a289448317)) (q (w 0x15144ad418b81e2 0x62e078818b0d16 0x2e5c27a83410f85 0x30244088833190a) (w 0x23e20c6cea10626 0x1b240c68827188a 0x36643b287370dea 0x1f2a0c6c3131d42))) (q (q (w 0x43a45cb84f50682 0x23a431783df15f6 0x1126189883d12a6 0x2e5c27a83410fa9) (w 0x23cc1ef8afb21d2 0x3a840c688471306 0xe7c62d83130892 0x6362ba854306ba)) (q (w 0x1d9418987371811 0x134441f8b91073e 0x25844a2895b11d6 0x167c2ba818b031a) (w 0x62e341868b01e2 0x1cdc6038f731911 0x8941ef8adf0f62 0x256c6ba88eb12ba)))) (q (q (q (w 0x15d42ea85ad12c2 0x62c341868b01e2 0x11267e28960831b 0x15d40c5818d0baa) (w 0x20520c5c68b0d06 0x150c62d87f10422 0x248c49388e50a8e 0x3dcc33988b4831b)) (q (w 0x62c0fc85d512b2 0x43ac4778c5a8b3f 0x11c47508ed48e9b 0x20f40ff88188ea7) (w 0x20ca3a9ca5d0ea6 0x21d640887eb03f6 0x20823a9c2b10ea5 0x21d43a9884703fe))) (q (q (w 0x316c5a1834109ea 0x151c2a1835d073e 0xac427a47538aea 0xe7c76a83411043) (w 0x20fc3bd83df0312 0x25144ad88eb09a2 0x6342ba875312c2 0x1d4e10287dc831b)) (q (w 0x23ee82f8e0321da 0x316c42182050ff5 0x151c2a1874d11f6 0x62c2cf818d0892) (w 0x3c434586830aea 0x5fc1f28ed48317 0x3502224c471031b 0x29541cf834b1c5a)))))) (q (q (q (q (q (w 0x1a0c2ea85ad044e 0x3af22cfc18b01e2 0x33cc27a83d7067a 0x2b443d4847515be) (w 0x183449187611416 0x50c0a4909088eb 0x11d46cc817503e2 0x248c4ad895d044e)) (q (w 0x15142d68961128a 0x1a2c34185750b3e 0x1d9223ac18b01e2 0x2e440c487cd1e4e) (w 0x256c268883f0c52 0x17542d689451246 0x62c34586830aea 0x2c94491459f88ea))) (q (q (w 0x15d42cf854512c2 0x62c078868b0d06 0xd3c5a1459f88ea 0x150c1ae839f18b6) (w 0x26bc1cf45d58a8e 0x17542d6862914aa 0x248a2eac1f90d06 0x17542a289611752)) (q (w 0x62c23a859f03f2 0x3c434586830aea 0x87c2a687f08317 0x24c449088e5176e) (w 0x11d618986830a62 0x19cc454814b2079 0x11c42b084cd11e2 0x282c60488e911e6)))) (q (q (q (w 0x16d43b987690e6e 0x23a22cfc5310aea 0x1c1c1ef8a4b1b32 0x1f523a6c9d91536) (w 0x23cc3b882211a6a 0x64469684f50e9a 0x7c404381750326 0x1d360fc813903ea)) (q (w 0x23ee7f9821f19f5 0x167c0fc874d1ee6 0x167e2d985ad0aea 0x173c1db854d1009) (w 0x105486e83bd0c02 0xf6439b8a0b0f66 0x28d43b9876907b6 0x220c4c185310b6a))) (q (q (w 0x4e454a8a168b9f 0x1f6c4028e571a6a 0x173c0fc8221043e 0x260c4a988f908e2) (w 0xe7c18984750b3e 0x16b434585750c56 0x141c2d985ab0916 0x11d6341818b01e2)) (q (w 0x34d40f8819110c5 0x87c72b87f11972 0x1dbc2da81f91baa 0x23941ef90330f5e) (w 0x33da2cfc5b31262 0x184c42747af976e 0xa6443d896b09e6 0x301c56f840f0d46))))) (q (q (q (q (w 0x1cf2279c3df18a6 0x13cc47a8adf0c1a 0x366423885610f5e 0x1ecc50587730e6e) (w 0x16d43b587ab0ed2 0x23a41ef8ac089e7 0x1cf629884f28c27 0x1f54054822501b1)) (q (w 0xc84196831309ea 0x1cf4479897f176e 0x16d43b587ab0c26 0x34d456d46138a62) (w 0x12f463d8d2d11ea 0x1d340fa81f10322 0x3fb239ec1f90272 0x3f94309873d097a))) (q (q (w 0x18ec2ba84750b3e 0x12842d685310d16 0x3c428385b30b56 0x2eda23ac6830316) (w 0x24c449088e51af6 0x3cfc419459f8b66 0x282c60488e911e6 0x16d43b987690e6e)) (q (w 0x184c2a6907a8c27 0x14c4189859f0d16 0x8342e746138d06 0x254c47c884d08e2) (w 0xc4c2cf86131306 0x1a2c2ba862b073e 0x16cc2d5848b0a62 0x1a0c0c580f10a0e)))) (q (q (q (w 0x35ec755459f88ea 0x3ac87245cf9262 0x266c4a483df078a 0x211c43b88f30312) (w 0x1b2450587ab09e6 0x1da43b587370dea 0x351c6e285b50ee6 0x11d42cf85cf1fca)) (q (w 0x1a0c31d85750a26 0x16cc07885310d16 0x38b47c744758316 0x2d041cf8a55054a) (w 0x16ac220868b0c52 0x16cc2d682270a0e 0xf5c20d44f38d06 0x16d43b587ab2066))) (q (q (w 0x38b480d8e948b3f 0x1fc410e87c72076 0x14c42ba859f0a9a 0x406c7dc45cf844e) (w 0x12f4565903b1c5a 0x16b434584f30b9e 0x3c4341818b0b66 0x3ae414144f388ea)) (q (w 0x106c0e3839906ce 0x33b44b483fb0cee 0xc4c1a2833f09ea 0x17543148b41073e) (w 0x16b4298868b0aea 0x62c2d985ab0882 0x11d407885070d06 0x400c2cf41c789e6))))))) (q (q (q (q (q (q (w 0x16cc2d685310aea 0xf41a480dc8733 0x1fc481d8d011d2a 0x7e410582070f8e) (w 0x12842d688390732 0xe6628385b30b56 0x11064a78f3f1091 0x16d43b48a0b097a)) (q (w 0x3622cfc5750a62 0x21c3ea833d047a 0x3d2c4ea8b9709ea 0x167c423894d0312) (w 0x15d42da87730dea 0x71c1cc8c810a62 0x16ac250847509e6 0x1a0c0c585b30b5a))) (q (q (w 0x62e07885070d16 0x395c0f88149192d 0x194c25f87c1044a 0x15940ba86770852) (w 0x28343b484cd1416 0x11c429885750b6a 0x2d0446c854511a2 0x1a3c46a868b0d06)) (q (w 0x34d40c88856838f 0x4e43e081f116a2 0x23140fc8d530442 0xe640e38fac8733) (w 0x3c42a285ad11a2 0x1a0c0c588cb119e 0xcd427a41c78d1e 0xd9c59490430733)))) (q (q (q (w 0x10a481e8653023e 0x3e1437a88a70cee 0x16d45068773099a 0xa942a288d1041a) (w 0x14c42ba8b41073e 0x233c23880f111aa 0x2314465868b11b2 0x71c0c588310d06)) (q (w 0x285457044758d1e 0x237c46c880f21a6 0x13ce25e88d08943 0x11d446d84a11ca6) (w 0x15d446281c71062 0x233c34188d501e2 0x1a3c0c588cb0d16 0x236c2a284f2838f))) (q (q (w 0x1f042a28d3c88eb 0x232c0e3839f069e 0x11d40c5868f01e2 0x1a3c078818b1196) (w 0x62e10288e281e3 0x10dc85f85450b55 0x3c634180f10872 0x3d620e3c2b10891)) (q (w 0x3d6221cc2b107be 0x86c3e644758562 0x25f2250d0a90fee 0x3d2a279c8c30ce6) (w 0x302427a872d0dd6 0x25222cfc3130682 0x1efa2e7c189113e 0x41622eacc7d17ce))))) (q (q (q (q (w 0x2fc43e946138202 0x281c30985d50ce6 0x184e2f8867e8bab 0x18a656f8a151b31) (w 0x212239ed0c30f61 0x90465a474d9afa 0x218e583841e8f5f 0x13d244fc4bd1241)) (q (w 0x340444248d59ab6 0x7fc3a949279bca 0x25a6763895c8ea7 0x33d24d7ce1519b1) (w 0x8f46514a15897a 0x406c81d8eb0952b 0x25fa560c7d31c5a 0x3d2c41f44418882))) (q (q (w 0x28546774adb928a 0x8345a58b90942b 0x5fc1ee8ed495c3 0x248478d881495f7) (w 0x206c0ff883e964b 0xc3a5a5cfc911d6 0x4cc0b54b4f8682 0x41fc4754ba9821e)) (q (w 0x3a841e14be78942 0x16d43b790ae988b 0x1f7c10888069893 0x17023a9c8750ea6) (w 0x3b1464348758a8e 0x233c46f880f1062 0x19fc2f88f0298f7 0x321e5048ebe9903)))) (q (q (q (w 0x346a644cc5318a9 0x1112651c347069a 0x1116294852d099a 0x2a2a67bc2510a1d) (w 0x395c3f14cfb832a 0x25a64b489609a7b 0x97a643cc8715bd 0x141c5bc4d47857e)) (q (w 0x8cc2e04d538a02 0x35f636d87309af7 0x371640382150f71 0x375645a820d105d) (w 0x7da6cbcd97108d 0x35ca6fac1f1210a 0x2b9c1d54acb9596 0x37168778dc495cf))) (q (q (w 0x3c45bc8d531b3d 0x356c0a2825e9aa7 0x126c5de425f8762 0x354a5dec63508b2) (w 0x2df46018e039606 0x24644b889410a8a 0x3aae18684f49c97 0x15145a9835d2169)) (q (w 0x2b9e57386529d73 0x39b20c6c5830319 0xac40c64e6d8066 0xd141ac4ec588e2) (w 0x11640038cdc9d8f 0x5fc76a4cdd9b52 0x3ce6051824a9e4f 0x3cfe40f83e511ad)))))) (q (q (q (q (q (w 0x232c46c8af9101d 0x38345bf4af9919e 0x2c0c2dc4e0d9e06 0x2dfc1c88b849ee7) (w 0x3ae47b94f858cfa 0x3e3e78f8a911ee7 0xc327d6ca0f1601 0x16e278bc3091e2e)) (q (w 0x266c75346af8d5e 0x217c2d84ea783be 0xe6c5bb45b18b72 0x2bf60148afc9f73) (w 0x107a7e2cc0d1445 0x2ffc0b88bc9019a 0x3f262a68139045a 0x3fb64a886871311))) (q (q (w 0x1a82801c57d0b1a 0xe84550503387d6 0x1a244c443a1874a 0x40f603881d29543) (w 0x1d12821c1d91049 0x293282cc5370a72 0x417e53c85451232 0x41fe4ea8993180d)) (q (w 0x52c294850117ad 0x1d94043858a8a03 0x13344448bd50962 0x184c6408f848b17) (w 0x12c40598f3917af 0x1bb4525856508da 0x51409f81df0e86 0x5ec2c58529023e)))) (q (q (q (w 0x20944a885011096 0x1c442ba8b0303f2 0x392c5be85c118ba 0x151482f89891806) (w 0x25c44bd8a790ce2 0x14067dc88c11232 0x140c13882a71ea1 0x14a477b89ef0bea)) (q (w 0x2f409f800f15c6 0x162e2a290e70496 0x33446f485a11835 0x2df451b81451aba) (w 0x25c40518cd18e86 0x439c2808fb91182 0x1abc20c4d5d8a8a 0x392e33f85f5054a))) (q (q (w 0x37a4334859516f9 0x19f47578e4b087a 0x33422c5c5450b16 0x25c46ae858b0166) (w 0x439c2808fb91182 0x286c731458b8a8a 0x37a2668c91912e2 0x2df466884510ad2)) (q (w 0x15a6280858b0a8a 0x2df462e85971bd1 0x15a42a2891912e2 0x1a22b4c5450b82) (w 0x15940dd86a308da 0x292c372817b0b06 0x29844ff40698f56 0x1a1c344895111ba))))) (q (q (q (q (w 0x29e22c5cfb91182 0x36d433e45698ad2 0x118c2b58be29abb 0x10f42b489191846) (w 0x140453c854519a2 0x2df453c85450cfe 0x2b8c72a456994f2 0x2df42e08cd10466)) (q (w 0x261453c85450296 0x15a47dc88c10a02 0x133e267871a8a03 0x37622b4cd3f1625) (w 0x140c33e456b9802 0x3f145eb4b138a52 0x514715874320fa 0x2c4c0a5813f029a))) (q (q (w 0x24644b88c010886 0x17bc2808fb91182 0x39425ebc6370be2 0x357433e89e30722) (w 0x38ac4f18e8499a3 0x35c6898cd10a9a 0x23045eb84a30c4a 0x17c42f786351f72)) (q (w 0x76412744a38c6e 0x9b420c838f00b6 0x3a6c3c683a90296 0x39fa5ebce11075e) (w 0x28412e8db586ca 0x38446898bd71866 0x14fc2a6839f1c86 0x14047dc88c11232)))) (q (q (q (w 0x32606486370be2 0xe440508e7f04b9 0x2f5e6ae867d1866 0x2b40518c9716fd) (w 0x19f472e8b790a52 0x5145374dd9a1ce 0x344c3118dd894df 0x128c06490e717ae)) (q (w 0x18d431b85ef0be2 0x3267dc88c11232 0x23046b0832111ed 0x2f5e280895f1f72) (w 0x257c6ecc0ad1f81 0x5146b24e4b8a02 0x35967dc88c10e86 0x35c668846b0cfd))) (q (q (w 0x359415c80571a26 0x3d3c186830f1b56 0x26147dc88c11c96 0x51471b446b8192) (w 0x20403a8d130e86 0xa344f185f501ae 0x15246ec8f4f061e 0x13d4235854d1802)) (q (w 0x25c4064898517ae 0x257c7dc88c11232 0x14543a840c98a02 0x2e0c3ad451589e2) (w 0x245c4b781550a76 0x2e0e280895f1762 0x19fa5cdc14d1735 0x35961d78cd19716)))))))) (q (q (q (q (q (q (q (w 0xd8c3448e5d0cf9 0x14a47dc88c10756 0x2e6c1798529214e 0x2304425809b125e) (w 0x6047c34dab9f72 0x25c43f891712de 0x23dc106811f03be 0x257c7dc88c11ac2)) (q (w 0x130c4af4dd98a02 0x1a544a84e4b8a02 0x219c35981831cab 0x77c6ec88dd1c96) (w 0x25bc3758dab023e 0x23dc106887f122e 0x25c280895f1ac2 0x23044a0884b0126))) (q (q (w 0x2c143164dab9f72 0xed41db826705b2 0x130c4e48ebf0e7e 0x245c4b7872d0f22) (w 0x23046b088f710fe 0x2c16280895f1f72 0x484091804f1ead 0x36ac0f181e105f2)) (q (w 0x200c58286eb1352 0x21fc48b896f1706 0x23dc1068bb10a62 0x212c7dc88c11ac2) (w 0x10ca582c50112be 0x17bc3ad850319fe 0x27bc29d867d0a52 0x5562988155027e)))) (q (q (q (w 0x19fc33e85ef16b9 0x1ee312807a8867 0x262433282cb1a25 0xedc485867d0d82) (w 0x25bc20a8413076a 0x184c820453b90fe 0xbcc58289850a62 0x3ee44608bb11282)) (q (w 0x110c3338d128eb7 0x12c483e847d068e 0x25c4043809b125e 0x41f25aec84b1232) (w 0x199c0518d13068e 0x122c21984431846 0x1bac396853b0e8a 0x24644b88b5d03c6))) (q (q (w 0x23dc106891712de 0x14044af884b1ac2 0x200c7dc88c10c26 0x10ce33f85ef0cfa) (w 0x1bac396853b164d 0x10cc3ec808d03c6 0x5143a1867f1c56 0x8343ad811f029a)) (q (w 0x257c4258d6111ee 0x55440185310c26 0x2ec44a08b05130a 0x245c7dc88c10a02) (w 0x5564b8891912de 0x242a219cdad1a25 0x36fc689453b876e 0x3444235841e8eb7))))) (q (q (q (q (w 0x358427a84cb0fb2 0x230447b850112be 0x3442235ca791f72 0x13d41ca84190996) (w 0x3ee446088f71ac2 0x223a582c50112be 0x17d433d8b050eb6 0x358427a8a790a92)) (q (w 0x23dc315850112be 0x9323adcfb91182 0x53464b83c920ca 0xea40b083f30296) (w 0x1c9c7308a79075e 0x1d6c1448337083e 0x358427a891908d6 0x257c7dc88c111ee))) (q (q (w 0x128c126446b8a02 0x2fb41d58e510296 0xc1416f8d1307f6 0x404c8188a79083e) (w 0x261419f84191d1a 0x257c6b084f508d6 0x3ee446088f70a02 0x934733825c8eb7)) (q (w 0xeac7288e7f0296 0xcfc20f83fb17da 0x40c43ad8433051a 0x3a3420c901314f2) (w 0x13d42358985067e 0x230448c88f71ac2 0x10ce280895f1f72 0x2e04294853f06b1)))) (q (q (q (w 0x1d6e34a84fe88d7 0x11ac12e837714d2 0xa24689828d0756 0x24647dc88c114f2) (w 0x23de0598ed888d7 0x514582c25d1cce 0x29e4280895f08d6 0x2304186828d1232)) (q (w 0x2c144af446b9f72 0xc3414689190a02 0x11ac6da8fb91182 0x11ae7dc88c114f2) (w 0x298480181791891 0x300442f81d9104a 0xe441c7867d0a62 0x24644b883a7071a))) (q (q (w 0x83446e8fb91182 0x2986280895f0866 0x217c2b98a510d2d 0x24644b88c010a3e) (w 0x217c8019042960b 0x262422183df13ea 0xe5433283970cce 0x19fc33e85ef0caa)) (q (w 0x246453c8971160a 0x257c219820d11ba 0x4147f149f58a02 0x764412900302f2) (w 0x199c4c4844310be 0x17bc1ca8665072e 0x27d4298867f0cfa 0x83453083ab023e)))))) (q (q (q (q (q (w 0x19446e89df1096 0xafc161805700c2 0x257c4b88db504ba 0x246453c84330a02) (w 0xc147dc88c1051a 0xa24235907108d6 0x4167dc88c112e2 0x3844161c1450e85)) (q (w 0x4141878dc3075e 0x4167dc88c114f2 0x257c1cbc0a111ed 0x2654186446b8a02) (w 0x5340a2874308d6 0x3f047dc88c114f2 0x4144c2850112be 0x23de1c8860888d7))) (q (q (w 0xeac1d7810506ee 0x3c7dc88c108d6 0x14044af839714ce 0x41d4082904e872f) (w 0xa341cb825d06ca 0xebc48c8a790756 0x27d67dc88c108d6 0x300419685c50b15)) (q (w 0x25c405685290fb2 0x10cc1068105130a 0x3d407e850112be 0x9741b28d131702) (w 0x29e41d5828d072e 0x11ac1d782891232 0x3f044fa8fb91182 0x4144c2850112be)))) (q (q (q (w 0x14047e0895e8b17 0x1f62530c98513eb 0x14044af84cb1c9a 0x14a4297854d167a) (w 0x162c18682e114c2 0x9745c083651a26 0xa240828985072e 0x11ac1d583af051a)) (q (w 0x3ee4460891914f2 0x2ec5798a40820b 0x422484d42e19c82 0x327c5c0874309fe) (w 0xa34082884b05c2 0x230453c846b075e 0x2cc85041059f72 0x37a46008cd085c3))) (q (q (w 0x25c42588aa308fa 0x2cc00780071232 0xe5e7dc88c114f2 0x2a8c23e8de90ad5) (w 0x3ee4460891912e2 0x11ae258800f000e 0xa2405983351a26 0x3ee44608a7905c2)) (q (w 0xb861708397020a 0x29e4161c14d0585 0xb867dc88c105c2 0x27d21cbc0e3203d) (w 0xd0476c458b85c2 0x414170858b130a 0x3b62170c50112be 0x344c6da874308d6))))) (q (q (q (q (w 0x14044af8341066a 0xebc181828d0512 0x23041708a79020a 0x23dc1d7446b9f72) (w 0x3ee446082e10756 0xccc6b3458b88d6 0x11ac4c2858b1a26 0x41417083af0512)) (q (w 0x3ee4460850112be 0xb8666485f4820b 0x2682235c1210d7d 0x52c09f884b20f6) (w 0x257c7dc88c1023e 0x162e219840b0a02 0x2344d0cf3503c5 0x212c4ef8a7894c3))) (q (q (w 0x9c46e383cd14c2 0x23043ec8c130752 0x228c219840b1f72 0xf3618982a9020a) (w 0x2304533c14b14f1 0x167c4a84af39f72 0x1a14348892f1312 0x148446e82c50966)) (q (w 0x29e45bf8d5d06c6 0x3ee44608d1306a6 0xb7408284330816 0x47c1e68af31096) (w 0x19425889f485bb 0x3ee44608a790586 0xf3416e834d130a 0x21c4d042dd823e)))) (q (q (q (w 0xc4c579884b05ba 0xaa408f81051146 0x260430e8c0085bb 0x182c4e585ff1aba) (w 0x3ee4460891912e2 0x17846c586350552 0x2f5c4c2897b14f2 0x1bc43c0870b05f2)) (q (w 0x228c0f186df0dda 0xb74154811f020a 0x29e44ca82c285bb 0x26c4978fb91182) (w 0xd3642581051146 0x2304533884b05ba 0xd3436f42dd9f72 0xb7413d8af31096))) (q (q (w 0xaa408f81051146 0x212c09b880285bb 0x3ee4460820d043e 0xd36219850112be) (w 0x299c42542dd85ba 0xbda1a9cfb91182 0x14dc0aa43cd852a 0x228c280895f0a72)) (q (w 0xe5c7964155820a 0x23721cbc0970d9a 0xf6c1f4859f9542 0xe0c1db839704ce) (w 0x1b7420a841303be 0x245c4b787370dea 0x414451843310fe 0x554061834d023e))))))) (q (q (q (q (q (q (w 0x230453c813f1006 0x1b7e1a981dd1f72 0xaac30885db0bfd 0x316476d8fec8557) (w 0x176e43f891712de 0x13ee27d80e30e75 0x18464e48d7d02b1 0x13ec30883b51e81)) (q (w 0x21fc48b896f0bb6 0xb0c022811f0866 0x1b7c3b985b5012e 0x4144518bd702aa) (w 0x230453c813f1006 0x257c1a981dd1f72 0x55a27dc34d0a02 0x3cb439f80350212))) (q (q (w 0xed41db82670d9a 0x1bac36d872d082a 0xaac27d81df0dde 0x130c36f87870f36) (w 0x25bc5eb8155098e 0x14044af887f122e 0x7741a6811f0866 0x25c09f88030186)) (q (w 0x29e416184851302 0x26c4978fb91182 0x13ee1a981051146 0x10c2908b5d0cf9) (w 0x2d9463984b31bd2 0x14044bd84fb130a 0xb0c0ee84330816 0x3ee4460813f029a)))) (q (q (q (w 0x228c04d892f010e 0x13ee53c8353020a 0xe260ac838918c1 0x16d42bb85851fd9) (w 0x13ec0f186eb0ed2 0x14044af8353023e 0xb3c4d045db869a 0xedc630826713e2)) (q (w 0xe242084611876a 0x21fc4b786110b16 0x200c08288a30866 0x3ee44608a79027e) (w 0x1bac39686ef0db6 0xd3408f84fb03c6 0x198c4c4438986a6 0x14842bd84430cfa))) (q (q (w 0x12c4822895108fa 0x12e449780a316ca 0x176c1c4873f08b6 0x24644b885b50922) (w 0x14044af891712de 0x3ee44608a790586 0x13ec0f186eb0ed2 0xe261a9834d023e)) (q (w 0x198c4c48edf0d41 0x17bc32a848b0886 0x19fc33e86c10e7e 0x25c41da8611081a) (w 0x21fc48b896f1232 0x13ec0f186ed0f56 0x14e4298834d023e 0xc64280895f0a6e))))) (q (q (q (q (w 0x2f5c4c28433062a 0x4fc401838902aa 0x7747dc88c114f2 0x103608288a306a6) (w 0x28c31b8e2b20f9 0x14044af84b7125e 0x53416184330816 0x5545eb89850626)) (q (w 0x29e409f88030712 0xd4c0ee8fb91182 0xbc22c5c1051146 0x2624689862300e6) (w 0x4164360890b06f6 0x103420883d70b16 0xc6418a89850c26 0x14c40aa831317ae))) (q (q (w 0x78c375872d0712 0xb0c09f880309f6 0x21fc48b896f14f2 0x14044af8fb91182) (w 0x47c08288a30866 0xd4c0ee82dd069a 0x15dc34389508587 0x3b6c3a2898905bb)) (q (w 0x200c0aa85b50992 0x3ee44608917027e 0x1b040ee850112be 0x29ac14a838304ce) (w 0x2984167887f1d1e 0x25bc2198be9063e 0x2340f186eb0ed2 0x41445182c30fb2)))) (q (q (q (w 0x29e41a9834d023e 0x257c16187d9098a 0xa5465241558a02 0xbe4073804f0042) (w 0x1c3c0f181e105f6 0xee214ac3830dea 0x1bdc359871d0242 0x21fc48b896f0d76)) (q (w 0x20ac17b42c39f72 0x228c7dc88c1059e 0x2602167c155020a 0x3f4425942f18d0a) (w 0x4147dc88c10526 0x28c251434d82aa 0x29e44e190750e86 0x228c18f87d90626))) (q (q (w 0x3ee44608433020a 0x38ac2ad8b1286a7 0x114406d849b0886 0x12cc06486370c6a) (w 0x25c453c89c30962 0x1f6418981551232 0x10cc08288a3063e 0x28dc1cf888c8713)) (q (w 0x5d44a88a7909c6 0x28c0f089d70e86 0x23741c48087014e 0x3ee4460891906a6) (w 0xc4c0aa850112be 0x414451831f0fb2 0xf9c2cf43538866 0x12a2206c43307b2)))))) (q (q (q (q (q (w 0x3b7c2f185b51492 0x14417e8b99050e 0x60435e804f02ee 0x3d0c073870f0136) (w 0x14638086c10dea 0x23741ea836d0eb5 0x250417e82a9077a 0x14400d812b0042)) (q (w 0xf5c2068c6118aa 0x21fc48b896f0822 0x26c0aa8fb91182 0xc64280895f0972) (w 0x1c3c0ba8433062a 0x41445186f51e86 0x48c6ce4051925e 0x318437b871d0772))) (q (q (w 0x230443f891712de 0xc5418c81551f72 0x10cc07381051146 0x15342f890408257) (w 0x200c53c817793de 0x3d0c028812b076a 0x3ee4460870f0dea 0x228c04d81550866)) (q (w 0x274a028c92f020a 0xed468988030102 0x4ae219897106f6 0x5547dc83af1181) (w 0x209403e8e6e877b 0x1b040c0858711ba 0xac06b812b18aa 0x279453980250036)))) (q (q (q (w 0x245c4b78971077a 0x257c7dc88c110fe 0x228c18a83190a02 0xc4c53c8433020a) (w 0x15ac689401b8be2 0x35c03e807f0257 0x25c453980250056 0xef453c81051232)) (q (w 0x6c20881b5104a 0xc4c21985ef0be2 0x1dcc2da83130c6e 0x24bc25c8ed900a2) (w 0x75a00dc50112be 0x344c06482ef05da 0x18dc1898a790be2 0x1b04412837b1552))) (q (q (w 0x245c4b78edf1a12 0x228c18a831910fe 0x16d42ba8433020a 0x96189850112be) (w 0x4aa028cc010c25 0x18d4064c6230c42 0x262431b85ef0be2 0x1cd43b78a79004a)) (q (w 0x24644b881750036 0x257c49784b91db2 0x32200dc3130a02 0x17c42f7891912e2) (w 0x1b044858386804b 0x944c480c99dbe 0x21fc48b896f0c16 0x18d4219850112be))))) (q (q (q (q (w 0x41445183150632 0x14044af85b50866 0x344a095c31314f2 0x2624311862100a2) (w 0x18e43058e370192 0x1da42da8a790256 0x1bb437587ab0e5a 0xc6418a801b03c2)) (q (w 0x25bc48c89710626 0x3ee4460887f122e 0x228c04d81550866 0x257c49784b9020a) (w 0xb743a2401b8a02 0xe0c280895f0d82 0x21fc21984150826 0x200a028c96f122e))) (q (q (w 0xa4c1db8d131efa 0x326219891912e2 0x1441ed868911b9 0x10cc20a84130192) (w 0x161c2bb818e80a3 0x1435f86e10e8a 0x39c010804f0193 0x78417d82f913b2)) (q (w 0x1cb437589a91e86 0x188c310898100a2 0x21fc48b896f0c36 0x228c04d850112be) (w 0x13c35f4051820a 0xbec17c80e70042 0x1bac4d48f4303c2 0x1a5446e412b8136)))) (q (q (q (w 0x2544095872d1812 0x1444c48edf0af6 0x10cc43f891712de 0x12dc25c81051146) (w 0x6c280895f125e 0x174c01584f680a3 0xebc1d5823714e6 0x237414983b71006)) (q (w 0x30b4604890b104a 0x230443f896f12e2 0x414280895f1f72 0x10cc20a841302aa) (w 0x3d541b28a74831f 0x1ac434486350756 0x26240c78ede85bb 0x25c420983d705ba))) (q (q (w 0x3ee4460891712de 0x554219850112be 0x2764178418f8aea 0x13c2bb89890d72) (w 0x161c76f80e70042 0x78417d82f90e8a 0x1bac4d4812b1e86 0x25bc028818f0e5a)) (q (w 0x26c76c887f122e 0x12dc25c81051146 0x6c280895f125e 0x1cdc14a84148043) (w 0x842da8a350ee6 0x25bc497809b0036 0x14044af887f122e 0x6e08288a30866))))))))) (q (q (q (q (q (q (q (q (w 0x3164010ce5511b9 0x1aec13381df0302 0x25c049834d0586 0xe0c14a82cf010e) (w 0x1bd41a98a35082a 0x16d43b987370e1e 0x257c43f891712de 0x41445184330a02)) (q (w 0x1c44767404f8036 0x18c435886770d12 0x1884600867e80a3 0x24644b88051004a) (w 0x5540828fb91182 0x3024010405194f2 0xf5c02889890af6 0x10cc280895f0826))) (q (q (w 0x212c02785750036 0x63e5d08f3c8043 0x23741ef86911302 0x23042bd89510d2a) (w 0x10cc280895f1f72 0x1c7c0aa81051146 0x17c47048d1285bb 0x5547dc88c10c62)) (q (w 0x1ab464842ef9c8e 0x14417780250c42 0x25c453c82dd1312 0x8439685751232) (w 0x86425804f0036 0x29c6c58a730779 0xc4c18f83890fb2 0x228c219801b0042)))) (q (q (q (w 0x410200dc84b020a 0x3ee4460861302aa 0x865d88941020a 0x6e00d80258a62) (w 0x14745c08cbf1451 0x37440588742809f 0x5547dc88c11aaa 0x30cc33d405194f2)) (q (w 0x3c1b2888f19ae 0x2bdc1d580511452 0x5540828919009e 0x29e400d8fb91182) (w 0x327a027c6990042 0x2092028c0091702 0x42bc0cb876f1a12 0x7dc577817509da))) (q (q (w 0xf7c65e8ccb075e 0x10cc280895f11ba 0x144010853f004a 0x55400d8a79009e) (w 0x967dc88c1020a 0x14044af8d5f1db1 0xb767dc88c10036 0x7dc0fa81e9075d)) (q (w 0x3ee4460815505ba 0x13c02880250036 0x29e47dc88c102aa 0x4143448cbc8037) (w 0x967dc88c102aa 0xebc577868709d9 0x3ee44608155004a 0x262453c80210a7e))))) (q (q (q (q (w 0x17c45c240258036 0x35541d583650c62 0x6c4c48621004a 0x24644b88a791802) (w 0x3ee44608155020a 0x8940f8401b8042 0xa6c2e64021832a 0x13e34d8aa0804b)) (q (w 0x359214dc3cd1dc9 0x14c416ec52d08a2 0x6c0aa8fb91182 0xb7453c42ef94f2) (w 0x6c7dc88c102aa 0x105414a841285e3 0x28940ef42958e6e 0x1aec161870d0302))) (q (q (w 0x25bc15883db05ee 0x2f5c219887f122e 0x414451801b130a 0xd361cb81de8303) (w 0xaac13382c3098e 0x1e0436d8a250f22 0x1c1c384870d1352 0x132c43f891712de)) (q (w 0x26145eb897b05de 0x25c280895f0036 0xed408288a30126 0x2e621a9c433076e) (w 0x77c2da81b51dbe 0x1b6436e86eb0ee6 0x1d1401a810902ae 0x99c16186cd098e)))) (q (q (q (w 0xd4c167804d0d82 0xedc1d7827b0302 0x25bc20a8413076a 0x3ee4460887f122e) (w 0x25c24581550866 0x132c4e089810126 0x26145eb82ef1006 0x257c08288a30036)) (q (w 0x25c41788c010a02 0x13653c80871232 0xedc13382c30699 0x21fc48b896f076a) (w 0x261417784cb0866 0x25c280895f0036 0x42608288a30126 0x1d1401a810d02b5))) (q (q (w 0x1adc35f82670d96 0xd604980971e5a 0x4840ac80e303bd 0x17942fc862c81c7) (w 0x1d1c2f5827f0846 0x42407186b7006a 0x1b6c54082ab098e 0x1bac4d487770f66)) (q (w 0x13439687310e66 0x25c04989c11302 0x21fc48b896f0996 0x26145eb850112be) (w 0x19c408288a30036 0x200c17784a712f6 0x25c41788c010916 0xd6043891914f2)))))) (q (q (q (q (q (w 0x254484484791919 0x1f6411288250afa 0x3ee446085b50996 0x6c4c2850112be) (w 0xdda026c2ef14f2 0x2c345c581e91c6e 0x277c0fa83af0756 0x230404380351096)) (q (w 0x152400d81551f72 0x3e0201aca7905e2 0x1340fa40e38e1e 0xbc460080ab13be) (w 0x1f6448c8a7912e2 0xd407187730996 0x414451815517ae 0x6c4c28fb91182))) (q (q (w 0x18b2026c50112be 0xbec209804f0bba 0xac4385872d11ba 0x7841aa86f10dd6) (w 0x6c4c28bd70866 0x13e4bd81051146 0xfb409181850585 0x9ec3948edf14d6)) (q (w 0x6d41d786f90d82 0x105420983b5076e 0x200c43f891712de 0x25ec3c382ab098e) (w 0x30044e08981009e 0x29e448c897105e2 0x1dcc2da804d1096 0x1e6c280895f05de)))) (q (q (q (w 0x6c4c28bd701c6 0x10cc08288a302aa 0x42601a8fb91182 0x48c09082b30191) (w 0x26a40f182f913b2 0x13c084872d0dd6 0x245c4b789c11302 0x3004245880310fe)) (q (w 0x246453c897105e2 0x1dcc26385b50f36 0x5545eb803501c6 0x3ee446081051146) (w 0x257c00d898505de 0x326026884b0a02 0xabc3a887490acd 0x6247568577009e))) (q (q (w 0x3f444688dd12a2 0x1d0c06f8b811aaa 0x32405180a70756 0x15d43ec804d1096) (w 0x1e6c2da84cb098e 0xd407187650ee6 0x25c41788c010916 0x3ee4460896f1232)) (q (w 0x2f5c0aa850112be 0x414451801b130a 0x129c4bd867114f2 0x153416e403585de) (w 0x5547dc88c1006a 0x3c3a01aca790036 0x14b4026c67f08c6 0xd47e0404f8a9a))))) (q (q (q (q (w 0x14044af801b130a 0x64469a87428037 0x20943ec8b51213a 0x864110884b1006) (w 0x55400d820d043e 0x2304280895f0866 0x71406a401b9f72 0x3260578c66806b)) (q (w 0x37206fcddd0b7d 0x962082c1d302ce 0x1c2c5c382fd0502 0x1bc418b831b1422) (w 0x23476b8eb70dda 0x11a402141098562 0x5561d98410821b 0x3afa0abc2451e21))) (q (q (w 0x8b40f8415987d6 0x59e191899082b7 0x1faa0c0c57b0ac1 0xf4c0fb41b58406) (w 0x440058e3a838b 0x20fa12ccde703d3 0xa063e6895b1d6e 0xb1416480b31c31)) (q (w 0xabe0be8b888557 0x18dc31085ef177d 0xb0e5488f2b0c6a 0x19a167c0871535) (w 0x120c4df89950166 0x338c8678b5285bb 0xbbe54888791802 0xb4e16c82d30789)))) (q (q (q (w 0x240216cc2051e91 0x367c27442f1a17e 0x4c00b801885f3 0x62444089d4869b) (w 0xd5660b903486a7 0x3ac4341866b1a25 0x19fc2f8862306ef 0x19fc2f8837686f7)) (q (w 0xe1e3418b7686ef 0xe2634186891b8d 0x43821cbc63516ae 0xe5c5bb42838506) (w 0x18d41bb8683066a 0x1c4453c437786f6 0xdde2e3868306ee 0xdee4db8ea7119d))) (q (q (w 0x3ff21cbc147075d 0xef61bb89290d06 0x77a1e6c2bb1e51 0x370c05f43d38a32) (w 0x7b21f6ca770512 0x8ac501440d883e 0x280a115cd351cae 0x20ec58f8d3521b6)) (q (w 0x240465a4423926a 0x20ea219c1f91272 0x87c10687f30456 0x1fca115c433126a) (w 0x7ec49a84338d02 0x128e40b88b10402 0x358427a833d0819 0x15a2206c1f91162))))))) (q (q (q (q (q (q (w 0x280c58d80551976 0x24d43408d89161e 0x2af4251883b081a 0x10360fc88b1092e) (w 0x103424bc3ef0835 0x31e437944a383f2 0x7e42068feb0946 0x7fc21187f2881b)) (q (w 0x239c0f682110432 0x168c7cb4423881a 0x108c11588168947 0x8ae20681ed11ce) (w 0x20ec0fc812f1db9 0x1f2410b88170416 0x4be1158935200e 0x22c2206c3f306e9))) (q (q (w 0x4bc501805b213a 0x205c105883b1dce 0x24d480387c9042e 0x2cfa097c1f90456) (w 0x22c451984238382 0x4d40ad81f50046 0x239c40b883b025e 0x88410b90070416)) (q (w 0x8ac3e481f9126a 0x7e476585be8047 0x3ba2097c1b30046 0x24041c987f3041e) (w 0x8c11587c91272 0xe4e0fc841f0546 0x205c3f9812f1d11 0xe4c41d81fd0406)))) (q (q (q (w 0x4be011822b0f92 0x3c3440b820f0865 0x8c11587c9025e 0x4be45881f90836) (w 0x8543f980df102d 0x8c09788e70436 0x24040fc822b0f92 0x352c57c40239272)) (q (w 0x23f425e8908825f 0x3c641864393922a 0x12a62ab8b6a8867 0x1592274c8931436) (w 0x8ec06f44fb8afa 0x140624c84ac81bf 0xbec17e8f9f1989 0x13ee0bf84fa8a3b))) (q (q (w 0x7c22abc38503e1 0x2d465745699bc2 0x12cc2308c1e8ad7 0x151470144618962) (w 0x292c79b458796fa 0xf944ea86ed1422 0x1a2c347897f11b6 0x167e0ff87ba8b17)) (q (w 0x18222e3c68f2039 0x11842e045cd872a 0x20645c8880e8bb7 0x62446d45e5900e) (w 0x3fbc47545f9929e 0x188e19082f68c23 0x198e20d8bf7083d 0x79234dca1320d9))))) (q (q (q (q (w 0x337a0f2d06d02f2 0x390400389bf13be 0x19ac00d46ad8176 0x19ec1388f128d63) (w 0x187415746b9a09e 0x1b2e11b8d86855f 0x2bc2366c13b1e8d 0x1b660b4816d08d2)) (q (w 0xd236dc19903a1 0x8248084035837a 0x1b7612180dc837b 0x1b7e1968999172d) (w 0x2b9a370ce2b01ad 0x3bdc0a846f38d1a 0x4047b246f98a8a 0xf2c20c410189ea))) (q (q (w 0x3012384c67f054a 0x1eb472d8cc70d12 0xd8c1b787090e53 0xdbc394470994fa) (w 0x402394ca7d06c6 0xd8c344888f0df2 0xdbc1b680290e12 0x39841e483088203)) (q (w 0xe9c3948101066e 0x22441528dc28203 0xf261d3836306de 0x17d421e84671f51) (w 0x119e1b1836f1122 0x119c18483352071 0xafc1d383630792 0xc2419a87ac8793)))) (q (q (q (w 0x3eba384c363214a 0xdb4130836f1eba 0x1a0486381508e53 0x1cce7468f028e63) (w 0x1ca6394814d1f6d 0x21144ac82070ff9 0x1cfe735841e8e77 0x1fdc41f82050c21)) (q (w 0x25b439f8611a0f6 0x2824207473f83f2 0x3a0418347438826 0x411c23347479a2e) (w 0x1d4615284668e93 0x542384c2bf0e11 0x2fa23adcc010ab6 0x25f440f87d307d6))) (q (q (w 0x1e46358877791e2 0x28c06b47bb868e 0x4fc61180730086 0x1eec3588a790eee) (w 0x1c08f867d1cba 0x1eb42f78e870026 0x1ccc27a88910be2 0x1c241b783630d12)) (q (w 0x1eee1d3872914fa 0x1d6c21f8e430f21 0x1c08f836d0f76 0x17c43d68e870026) (w 0x1a2439984f51122 0xdbc3948a7d0e12 0x39da3c8c363074e 0x33da288cf010a22)))))) (q (q (q (q (q (w 0x29e421f813f1c86 0x144433e86f90eb6 0xf446e7879100ee 0x22442f887330f5a) (w 0xd8c1b6836f0d12 0x29f43848013000e 0x299a03bc3a70e52 0x1de03b870986de)) (q (w 0x13b214fc29f12b9 0xf2439445038a06 0x1e43ad85c28793 0x1c0ce8c5b03ae) (w 0x156453247338026 0xa9c39987531dee 0x119c0fc8a7d0be6 0xdb41b786891122))) (q (q (w 0x1dc384872906c6 0x8aa2f9c1f90836 0x1cfc3bd813f1762 0xdbc0fc841b0be6) (w 0x4072115ca7d0e12 0x1dc7ff8f65097a 0x142c08d45f386de 0x7640eb867d02ca)) (q (w 0x5961b1836d0a22 0x29e2285c88f0df1 0x142c33e8f0116fa 0x1ca400387090be6) (w 0x1a241b7836d06c6 0x2254281867c8a17 0x144637c867c8a07 0x17ce7a18a4f1d75)))) (q (q (q (w 0x198a115c3cb0455 0x39d435746638d12 0x13d40248f648d5f 0x4043a380070d5e) (w 0x1ca40098a7d0e12 0xd8c1b7836d074e 0x1243a884188093 0xd8c03b836f1122)) (q (w 0x145c7b240498d12 0xdb62908a588203 0x23c44228be90fa5 0x28c1b783d70d62) (w 0x30d462d81648a2f 0x211449d81010eee 0x145c34a86b11762 0x47c02d80530146))) (q (q (w 0x13d453e87290026 0x142c1b787090092 0x40603b86890792 0x316403384831295) (w 0x3b9413380710552 0xf9c1f481750fa6 0x77c0de8097103e 0x1bd414a81590826)) (q (w 0x18b43cd87370e1e 0x21cc4b183210c1a 0x23c44be8845121e 0xa4c358901d2096) (w 0x1ca408f839b08ce 0xd8c44885e70456 0xdbc384804909ea 0x1a241e4850b0d26))))) (q (q (q (q (w 0xeba024c10100ee 0xdbc3d68e831362 0x3d8203bc04906c6 0x28c46e3410194fa) (w 0x284c6224159853a 0x206c41f89451e76 0x59646887f7126a 0x6f67e18d611ec9)) (q (w 0x1f344c6896d1399 0x2a144ad422b83ba 0x206a1b1c8d10f9a 0x256c4b08923038e) (w 0x71e54188d1128a 0x23f21b7cced14d5 0x8cc66c43c99522 0x5ec1e98bd488cf))) (q (q (w 0x21141e9ca0b0dd6 0x213a285c6710e5a 0x314c35182db09fa 0x1ea40dd81b92066) (w 0x258c0bd83d30dc6 0x104c14c8873108a 0x19c433683eb1676 0x19c428588f10b06)) (q (w 0xf4e19984f485b7 0x96316845f0049 0xd9c32f8ae71841 0x142e33b8ae689fb) (w 0x92428bc33d083d 0x38fc2fa8fc68d5f 0x1b8e20f8daf067e 0x9045e18f3f00d1)))) (q (q (q (w 0x15542a786e30b6e 0x19c44b289111762 0x160c5e140698a26 0x107c1eb82410d42) (w 0x19f471f86550832 0x19c45d880691842 0x1a82034c7ab0a26 0x41c8368bd5099e)) (q (w 0xeec5e18f3f0b06 0x19c433686750a26 0x1eac5258a110dca 0x133e0c48b2b0dda) (w 0x107c1eb81ad174d 0x1a426782410836 0x1ff459586ed1422 0x6247c483bb0d02))) (q (q (w 0x144c3388f9912b2 0x146c223847680d3 0x1d1434f85350bf6 0x159c2bf85810cb2) (w 0x1e7c00184d51292 0xb3436087130e96 0x301c6048c5f0532 0x292c3d587590e5a)) (q (w 0x2cac37686ef0dd6 0x6243368675024e 0xa64515400387be 0x1a7c6038c0905a6) (w 0x1bb437587ab0e5a 0x19c44b188730cea 0x273c4cd41ad87be 0x1ff477b8655035a)))))))) (q (q (q (q (w 0x144c7c483c50006 0x6244b1890f10e6 0x23c41ef8f9912b2 0x6b61ab867100d2) (w 0xee41b087150e39 0x3024094829906fa 0x1cb44cd8b2b180e 0x6b4392871f144a)) (q (w 0x23c40c4866d0cea 0x25220d6c67100d2 0x2cac28c87fd1df6 0x1c9451287631336) (w 0x25640c481ad0786 0x1a447883df1f32 0xc1e141ad8ce2 0x2cac3768a11078a))) (q (q (w 0x2f0c0d6823b0ffa 0x1a447882db07be 0x144c0c48f9912b2 0x258c422890f10e6) (w 0x3dc0fa40038ce2 0x18da034c0bb1402 0x114c5c441ad9be6 0x2c2c7f38e308477)) (q (w 0x153c33f42db8176 0x114e67184b2888f 0x2ec35684778cfe 0x12ca26ace41000e) (w 0x337a28cc1611ce2 0x146433f8c1b1bd2 0x338a28dc02f0606 0xa242e945358a42)))) (q (q (q (w 0x159e1d783ab1cb6 0x26c22dbc671123d 0xe4481c8dbf0c9a 0xebc1d58e1b0512) (w 0x7ac0f288388cb3 0xd5c1d38307010e 0x26dc41c41e5823e 0x247c37a814b0d1a)) (q (w 0x195434f86710f62 0x3ec40f283a90c12 0x24a41eb82df0d16 0x413c498881503f2) (w 0x36fc834841f0832 0x196408f82750662 0x90456441e59196 0x3a5432f86b08dc7))) (q (w 0x79414486091252 0xe44789867a8ddf 0xcdc68b86f99aba 0xea407c88fd14fa) (w 0x102411e86e28e13 0x10643c690310d06 0x7943778709083e 0x1e58cb2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,5829734127279257640992),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1982578),(16,842260552030011537),(17,14362001441),(18,7464206541237453734074509424951330),(26,8154168030943002083464),(35,2535548817783202240660741470543901),(36,102816619585687),(37,20771479611373918284407259527203119136),(38,1080982671180882070),(39,1080982120351080598),(40,968387181864468627),(49,932353984919879819),(52,932341340871843987),(59,9298185936681274073260),(61,8892321548159524642955),(66,111611974123661),(78,1582191371073917348503010435743750),(96,510083890325488161882828259462),(100,8892118868581959327883),(104,71334740848004539675189385),(111,1026944423119003801),(113,15975704609030874193934),(120,1094496220117393614),(128,100617394946216),(130,4462667431979057076604786407776396),(131,703177750965524787600633831443),(132,145657470237971673661908501195201980801034),(134,977373488317800582),(136,64383048328715367900954771),(137,9002857884217955819667),(140,16980517057),(149,8377647825138995449960361045000223),(151,38884462676264130927638662805811617806),(170,11806208974138932199449),(171,68917073743771113484394641),(172,76473413365550823970840745),(173,869282149592932502),(178,304929226564942218855117852717004932661280),(179,11142342353119804121105),(183,7896102763996241887366),(187,8892299018064880672918),(190,16175169737),(192,12765709902292852555850),(197,878307482668359705),(198,4612095886679368613917),(199,94907429023678139915001903),(213,557139818393957665187208216715),(214,1085476923818508455),(218,7084234306634415071249),(222,76473413536693107570303023),(226,6899870504772298784910),(227,5111746643766496111482519551737903),(228,6973661979718022447240),(242,72543150104733113763881038),(244,68915929865478614002499726),(246,117660630597718),(277,37221913397625977273618626792856477718),(279,1013430876934234265),(285,581900735132008103546711031943),(300,596758131740044746872449204366),(301,194621209362531),(302,873790146729820294),(303,532372856547274895651708911754),(304,873796743799586950),(305,124806650757288),(307,14905419600110310195234),(308,873791246241448070),(309,873793445264703622),(310,873797843311214726),(313,264943046905883796468719206431),(316,107214464712872),(318,16980533480),(320,38884462527692584542482336373040078880),(321,91282533294900588231122958),(323,10847144912192706764806),(327,824258249557917830),(328,100066833784966),(330,71946493676246668789299004826024402958),(333,411078048925822023393198867443441444667426),(335,8855446079355061403737),(341,1053956124741828779),(343,596758131740134836459330445506),(352,1058448728514674830),(353,9335137988668359827632),(354,1053944579064430763),(355,1053937981860438154),(356,1053944578930204810),(359,43223045924703183296651290),(361,1414190210337841178),(363,25942769225122153478127861994331950864809295323162),(364,86441406191734919298015257),(365,8670902060383414247575),(366,986402129592811659),(368,1080992018103337110),(375,8634103167072442376396),(376,14497112150),(378,94902890714776554564698127),(380,73148055839995284340457672),(384,8707921662516351344815),(407,2271877479334687806636249575604240),(422,107212048482320),(425,27506087995559712257204238),(426,4564076983260720467581598351704078),(428,1085484071449395373),(429,720663361889640587),(430,1974501),(432,11289920813158069854226),(433,38884462597017226742409589121752621094),(438,977391083658076294),(439,4178567610927758892747803649630230),(441,851282596369686674),(442,56826413423925238221193362),(443,139104395919567),(444,8633778846316015902747),(445,86446239720617418101612566),(450,6715331001493094449206),(451,2072758),(452,139100503310502),(453,63140865383266934065693321275441217602),(457,131956429406403),(459,100616455315591),(460,132503030833198),(462,37782879758955350617096239),(463,1085489020795371696),(464,19647258443769185967489047),(465,309514329630174494103362068497),(478,139104395919438),(484,1597518),(486,1058442131310518414),(489,97318390079534),(502,4178654278522258553625329458610310),(506,139101174456496),(518,477901379161649354257208656018),(519,14020088509750865256508),(528,127557510316211),(529,869281050148413589),(532,1917155),(536,80273610948675),(537,819751900950118568),(540,309517351501898090115840081937),(544,7018308004812538888719964559761467),(546,534855082268526168386226962446),(547,1044960472976687298),(548,309517351981630540618521722909),(551,118211795427475),(553,977398780776267910),(555,113263121064070),(556,963884133268390082),(560,1026942225639661710),(563,8302003207705168330897),(565,1012654900665982928595003195398),(570,264943047090355745753244368913),(571,1044952775186825350),(576,1058466322848465038),(578,129206508986507),(579,1053962173263995018),(580,1053962173398212746),(586,869298093920854161),(587,106115422920864),(592,1008889889078911009),(593,68009641239055374371422353),(596,123708548259985),(615,386275074546600869950696710169),(616,8265123242997524987979),(618,963884131993116831),(619,12470512451469814947858),(628,9335079445720152088721),(629,981902380739747986),(630,1089990970819895442),(631,1089990970954113170),(633,16912924796),(634,1425454),(635,8892109854235006476430),(636,1080963971429089297),(637,12765583798203610259485),(638,1094498968896200885),(639,73148055835488382084071558),(640,121509928083654),(641,133055538421906),(645,73450840742260448131735730),(647,465519862336850895076083253388),(648,9003024504757972779142),(650,34458075608697675058839570),(651,106114617442449),(652,537328544901583339864538071174),(653,23021349504838041174477622471411607761637178794130),(654,747788327911460538984306098190),(659,68916704763853643288092819),(666,119310367514758),(669,1012672734756945604285812719641),(670,120410886234317),(679,1026944424662892738),(680,8412728726838417309849),(681,959354692097482902),(683,55012028466727876987764790),(685,1026940025743884441),(691,8412584595156257595542),(692,5903674260600472551478),(693,968370137890807943),(694,133055739748507),(707,8412728725739039948994),(708,56825306493165181198278795),(709,330794340022604260796497263500589535543310),(716,66196547657538609962229900),(719,11806208973589243486237),(723,9335079443521531822237),(724,8597155608787634299030),(726,1135030266232520860),(727,1094477526070509718),(728,623994625882480176606483972252),(731,117661569441870),(738,9334975834338937225364),(739,16107659376),(740,129758144315562),(741,80273610948709),(742,131954080391335),(743,27808651527886044909617183),(745,8412557571359201657000),(746,76171218835647865559982096),(748,1080969473349263407),(749,8412728729037641613454),(754,856720400505552597449374777372),(758,197919140020263),(761,23879015370789649801011222),(762,131957033337000),(764,8855419042361449373723),(769,13355924648408021327914),(772,16376529063),(776,1008911880251703329),(777,16175005865),(779,277331515939597768003812868140),(780,1135040163111927975),(783,52174511276858908223245567086349860904),(785,11142342363015744405542),(787,1135039063399415980),(788,309519165923766794971609792538),(791,981870484633411611),(793,16175112368),(812,1080970025723355286),(816,8966135550450710536373),(817,106115422937248),(820,1135041812513849524),(832,123708011634841),(845,10588994080701652656157),(850,8458074324795364698291946002014234),(854,1049452524913156255),(855,123708011569297),(856,1982567),(857,14351864145614343323654),(858,120410415939723),(859,14499438098204019736582),(860,76171329736832674050818231),(861,14315123789751604543522),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,16241590296),(866,1445717610041507888),(867,264946977058585753522872246294),(868,3547451),(869,65289410557456870878118033),(870,824242854582894678),(871,8892199942172217614513),(872,3318029),(873,3350797),(874,9298167906338033598497),(876,564567458592812481988309205140),(877,56826413324833400558870668),(878,7121235930108675588232),(879,279798327561780294207553093649),(880,70426422931092962672738438),(882,3416349),(883,3514653),(884,3547421),(885,3383583),(889,9003105606939090280626),(890,3547423),(891,14499591230488700059682),(892,8855261413630209753254),(893,106115422724249),(894,878975210514106519097813827618),(895,788217906391629963),(896,3186983),(897,3350823),(898,19647258394225192691089440),(901,3481903),(903,3547439),(904,118761685901447),(905,282280554095039643588122443794),(909,4317051569788667977746),(911,3383611),(912,1134986279256989793),(915,1089973376687399081),(917,711649014735487006),(920,557131959933394794932121780358),(923,3547457),(924,14647165200672710262850),(925,1008893188150968353),(926,1715904447336759322),(928,80273610948710),(929,309520072249192106574746091552),(930,15052993570294320398402),(932,76171255940820040617975985),(934,8855491084563197567006),(935,3481935),(937,864778000343957537),(938,1080944184179867760),(942,2842945),(943,27808651527885493341773846),(945,3514715),(947,702641815480746012),(950,1139536065151385760),(951,3514721),(952,1053922586415644778),(954,963884133133967499),(956,896308694488260742),(957,1008911880251637793),(958,8412728714190879137937),(959,34156139382775536758947882),(960,3416427),(961,2974043),(965,968361891486376071),(966,103916131229862),(967,26296350451642499535708185),(970,1080987066475610142),(971,10551803340134145040406),(974,35365286459720864111280180),(976,1292566082363998234),(977,11585118278274758623261),(978,1418702609883955260),(979,11678310537),(981,3416445),(983,1026944423119298717),(985,3383659),(990,932333094467387531),(1008,73449401702536025080045706),(1009,684627416971264024),(1010,869298093987979421),(1014,810742502202245148),(1020,113257281798241),(1028,1562766664964194318),(1029,16309223637),(1040,95664692748331),(1046,133606837706953),(1065,819735405792378934),(1067,837749804301860922),(1069,864771402066083904),(1070,72846340947973834312057026),(1071,132505983885488),(1072,133606770368679),(1073,118760209195168),(1074,1026919682631073959),(1075,14315123807345938333762),(1077,981864992377716826),(1079,1008886590141939808),(1080,23879015370781403396653070),(1082,123709487841433),(1084,1053962173465329862),(1086,9298244509316563935374),(1088,1292583126337929242),(1090,1135006073687965820),(1091,62568626423976765698785326),(1092,1026942225236975816),(1093,104580053358461655569883162),(1094,544759813907237043329574289551),(1095,1135041812513890484),(1096,138554707345588),(1097,123709823328401),(1098,1089990971155439762),(1099,130872971751863002314694698),(1100,8966090515553747280019),(1101,824246703410585742),(1102,932333094467453073),(1103,981897976048525402),(1104,1080992017566744744),(1106,824246703410593939),(1112,14362787926),(1130,968374537145081902),(1147,131953543504039),(1149,864791194214604833),(1154,8412584596254762442891),(1157,123617277192009961460531234),(1158,512550096525354522710328467478),(1161,4612172457219889520669),(1171,76169447853639547732762748),(1177,7637843846113057095727),(1179,8117553796212875042955),(1188,12765561280206010277919),(1204,9298240005718076661856),(1206,1008893188151312417),(1210,720663361889706131),(1221,1094502817254269129),(1222,8264925050529462878257),(1223,864786795631353905),(1225,2629919),(1226,13892935819),(1227,1558330689396105298),(1228,1292568831210160160),(1229,10551947470165694996502),(1230,6420237140058287759494),(1231,113813010899089),(1233,16980312277),(1234,8264979067335235330075),(1235,8412692696941886718105),(1236,3383599),(1237,981886980193509403),(1238,1491031),(1239,7932924198398517813393),(1240,1135040163111919783),(1241,79172421337185),(1242,131951059845217),(1243,86446239585456102966550550),(1244,788217356233130129),(1245,14020610932255106760753),(1246,113813078196363),(1247,13892804747),(1249,118211392708743),(1250,3023151),(1251,113812742398087),(1252,11806425149669892284448),(1253,1067478468093370536),(1254,14508844000472858901004305),(1256,864770300876431424),(1258,10551947470165694996494),(1259,86441775180659589822799886),(1261,80273610948663),(1262,1013406134097330321),(1263,968374535870169230),(1264,113813212414091),(1265,109962371203209),(1266,109413085282471),(1267,15705227370),(1268,1445688469694529562),(1269,309514328670813196232205615135),(1270,9335137988668561154249),(1271,15571017881),(1272,19647258394216945615552526),(1273,123708548309145),(1275,15100805273),(1276,968361891486441614),(1277,968361891486449817),(1278,76171219020332837369381058),(1279,453113559839192391425502478367),(1280,932341340871843994),(1281,963850593868234838),(1282,2892097),(1283,132504104542368),(1285,3383643),(1286,29319845736440270149992480),(1287,2842939),(1288,3416379),(1290,131955221250145),(1291,1134987379708313724),(1292,6862904954082770862138),(1293,9335079445721964413122),(1294,139103322202272),(1295,34154552733070276633559054),(1296,113813211955339),(1297,68915892971990466314748043),(1298,3514655),(1299,16376324249),(1300,73147649876501728507117714),(1302,932333094467485835),(1303,932341891634380959),(1304,139104530333873),(1306,29319845722916825407553568),(1307,986407080079843475),(1308,7084265876919165763648),(1309,7932924192900087103622),(1310,788217356300238987),(1311,14430003350),(1312,932341340804694166),(1313,132504104698031),(1314,19647258394225192422604814),(1315,986406526632845459),(1317,3416411),(1318,1139543211977146562),(1320,139104395829424),(1321,121508719665298),(1322,1085473624679514269),(1323,7637843854910089724038),(1324,117661167575174),(1325,8117288055794293702795),(1326,1134992872366907451),(1327,837755299443515453),(1328,14508844018487257410486289),(1329,1026944423790395552),(1332,932347939015483531),(1333,14508844000472858901004302),(1334,68917073721256414755258518),(1335,972895731307700371),(1336,2170465435547780508135207559380998),(1337,95668787273862),(1338,134702658117778),(1339,869295345141883022),(1340,1982678),(1341,837756402579324955),(1342,229),(1343,1026944424797028512),(1345,1135030266030686301),(1347,118211392684167),(1348,716158662750707862),(1349,968361341596418201),(1350,8080646800016091431062),(1351,981863891188064346),(1352,1695939),(1353,37783211921949166198521888),(1354,67706967066797544923988047),(1355,1085473625149431976),(1356,16376307865),(1358,1135037413930401964),(1359,113809588076679),(1361,8080606261020361638022),(1362,2089335797133173826439968242941962),(1363,8412728725739107090582),(1365,11142315338119445266446),(1366,53500871165184144330334351),(1367,50780788071051228687237254),(1368,19647258394225192691040270),(1369,7969556451925602828336),(1370,1711502556964683836),(1371,113810661818503),(1372,8265127720761850642528),(1373,8633913992245169733770),(1375,76169447916702588443394204),(1376,869282149793841168),(1377,9298244486775166017692),(1378,309519165923766777377276010522),(1379,932333094467453063),(1381,1080987069696835663),(1382,932333094467510411),(1383,118211393175753),(1384,3481963),(1385,103915594293390),(1386,819751350858530950),(1387,11585073225236054728730),(1388,96768164479022),(1389,5801323809674264364125649811922976),(1390,100063209406518),(1391,14020088508102268911676),(1392,240188176272918688670088126495),(1393,1013428127551529110),(1394,15101239507),(1396,68916704772862492213305538),(1397,68917073748282960992985282),(1398,7084252354570109820987),(1399,118211594215559),(1402,8412728726839155589314),(1403,968389382498336903),(1405,27808651491859996669722653),(1406,1089990971020664967),(1407,7084387452663326171179),(1408,12765561280206010277917),(1409,8412728729038447247554),(1411,14496964777),(1412,113812742332555),(1413,113812541137055),(1415,100616052662419),(1416,15101255840),(1418,15704965226),(1419,12953428128),(1420,19647258389718843613388814),(1421,1013397337668722827),(1422,1094495120471548054),(1424,118211594494102),(1425,6715398548333900587023),(1426,856720401243413320762238025787),(1428,5801308950768048777592174132060182),(1430,100617461899411),(1431,27808651491856696322809878),(1432,18136064199188913963876366),(1433,309504657042854804172140847118),(1434,1292566082363932698),(1435,123708816728209),(1436,123709488251030),(1439,106115489833113),(1440,9298244509318241878237),(1441,711654513233231905),(1442,8412728729036769198237),(1443,12765709902292852490266),(1444,9298212957725321977899),(1445,1008911880251736097),(1446,29319845736440270149648410),(1447,1085463728604979342),(1449,119311374606538),(1450,7969961822627082592394),(1451,97318457368710),(1452,139101174235293),(1453,129206509478086),(1455,932332544376094859),(1456,309517654212968340240143351840),(1457,309517654397557380915957006361),(1458,120410415964299),(1459,134705275666645),(1460,1441249191900184608),(1462,118761685926023),(1463,927841585306451985),(1464,13893189767),(1465,2312442300053332916468614301057042),(1466,15101296673),(1467,1982646),(1468,7969961829224957935810),(1469,16376406231),(1470,15101296855),(1471,100617260744872),(1474,8929061901823508857000),(1475,94904624852840169098043423),(1476,71032804581543957952528578),(1477,131957033336999),(1478,100617260572807),(1479,8633913992795529773222),(1480,12765561280205473407007),(1481,123709555220639),(1482,1418702609883824188),(1483,10551893412126692425745),(1485,972895730905047175),(1486,981886983818403975),(1487,133602944999571),(1489,18943527341844850648433164718503567378),(1490,1094493471136538771),(1491,100617260769454),(1492,65289927079803932852248712),(1493,1878069771875614780),(1494,4612208486017445355549),(1495,1292601820317450300),(1496,1982551),(1497,7121262956105425625142),(1498,7121262966551993917494),(1499,309514329630174497402702397472),(1500,7932924197847889428614),(1501,963884133335498891),(1502,596757829139745048578596815024),(1504,19647258430245742634549270),(1505,14362574876),(1506,118761685827607),(1507,1094475326778867880),(1508,8855306445777454497936),(1509,1445724207648178236),(1510,1085473625619144864),(1511,4612203982417885093917),(1512,118207567044691),(1513,1711486614045950012),(1516,544757697290793403921059741836),(1517,118211594018951),(1518,7383693401798483610300883088785451),(1519,972895731106177177),(1520,14020088509751939129436),(1521,8929206035155875692742),(1522,1558361475721682970),(1523,1008911879848984609),(1525,972895730301067417),(1526,1085473625216540847),(1527,73147982048501094344409238),(1528,132504104468625),(1529,132504104444049),(1530,63475173277808086433841299),(1532,1094493471136735379),(1533,8412710713539151020189),(1534,1585401215763316768),(1535,968380033428299918),(1536,1026940026482163906),(1537,16175005897),(1539,11806479192865622130720),(1540,11806479192865622065184),(1541,16980443317),(1542,14497259701),(1543,1135041812513849533),(1544,7969754636150751019153),(1545,7084346957107501006992),(1546,1080977172481187894),(1547,15101263965),(1548,123709488210123),(1549,9298249016215330259144),(1550,1008906381753442358),(1551,1026942225639629000),(1552,16309223605),(1553,8597155634079757615298),(1554,1080987069697146934),(1555,106115422879917),(1556,1094477526070599854),(1557,932332544577454225),(1558,4612122915974116933661),(1559,13893156939),(1560,139104328523944),(1561,1085495614979235974),(1563,1288112508703596558),(1564,282280554205729115229634494482),(1565,13577902622674797863020),(1566,106115489833105),(1567,15975290227836303171606),(1568,819734303528837174),(1569,927841586380193809),(1571,14020088505352482938909),(1573,7121262966551994310710),(1574,55012065360216020849647670),(1575,123615100291544634567647238),(1576,11806479192865420779552),(1578,117269494144196338226946082),(1579,37781330205425513064038426),(1580,122407096840658888262115334),(1581,8412728729037172129949),(1582,8412728726288393060509),(1583,11806208973589042167833),(1585,8633913996085943459883),(1586,29319808829438023770046493),(1587,1085463729074946190),(1588,981904030141407378),(1589,990891984317841462),(1590,282280555164973319511150526504),(1591,9003105606938620502163),(1592,132506923172011),(1593,16174620817),(1594,1504313881274138638),(1595,6899902026121131114550),(1596,106114214789265),(1597,41875103893079899000691297442077204512),(1598,7121294492848293650486),(1599,128105319817350),(1600,8892303527162938843310),(1601,106114684543121),(1602,94905289007702009469853725),(1603,309519165923766780676683456544),(1604,528181378281776867204016186337521666637856),(1605,1008893188419747873),(1606,968387732895309959),(1607,132504104591533),(1609,19647258443765338347929626),(1610,9335133471322622247056),(1611,873796744135131270),(1612,8633913992245169840270),(1613,14020088509751536091181),(1614,968389382431228047),(1615,968389382431228038),(1616,8080642291466648051846),(1617,8892168412026620747834),(1619,7158124910807975280774),(1620,968387731083485319),(1621,113811668721803),(1622,133605696028768),(1624,11806208973588706598929),(1625,968391031765778567),(1626,1026944423119028381),(1627,968376734960574611),(1628,968361341193633816),(1629,986376289995858059),(1630,73146875099734884410867846),(1631,968382784086392978),(1632,309519165923789295375412863002),(1633,15570739379),(1634,8855274904080005603375),(1635,132504104689837),(1637,73146875099734884410867855),(1638,7896044216647773003834),(1639,8855446041971129401478),(1641,96718677547955175890878481),(1642,824246153117778006),(1643,873798944165191818),(1644,7932924198398517723281),(1645,534850550014494001255939178630),(1646,70730314890238766746239170),(1647,1049456374814195846),(1648,14020088509751939129404),(1649,119311374540934),(1650,720663362090942603),(1651,837748703112060986),(1652,1080987069697228864),(1653,16107880560),(1654,927828394320977935),(1655,13825917006),(1656,15033876576),(1657,1008919575893254240),(1658,16107618416),(1659,304924906046598412903152962284270470168716),(1660,105565330923584),(1661,968376734893449369),(1662,1008919578443644982),(1664,106115020071065),(1665,1080987069696950302),(1666,7600896314770914394139),(1667,594267439737468380210417491995),(1668,12987070831177165439005),(1669,12215107614),(1670,7895909108658951888924),(1671,123159664451680),(1674,8412584591307564245127),(1675,564559297937638673671957897362),(1676,579413066993516285054074077322),(1677,837768498281513018),(1678,788217906391621767),(1679,986376289995923603),(1680,8412526042313250930856),(1681,837748702038319162),(1682,927843785403801658),(1683,70425832635282603967086726),(1684,810742502202261534),(1685,7121168378860896116766),(1686,58034896418080613427060769),(1687,1008911879311581248),(1688,132502963724459),(1689,58035339139943329654644769),(1690,87421443252359),(1691,995415378779332754),(1692,65289410570967669760229511),(1693,6862977020473640075402),(1694,48060594291948071934803992),(1695,9298172442926029996188),(1696,1008905284121591904),(1697,8264857502583775559738),(1698,837748703112208442),(1699,7158178969948368552070),(1700,1080983771161567322),(1702,968361891486474387),(1703,8412728725738905682080),(1704,8966086007002491936902),(1705,66801195287020130105098434),(1707,1080977169931051024),(1708,968370137823658119),(1709,968374537145409671),(1710,118759538204838),(1711,7932924197847889485967),(1712,106115153797167),(1713,1053921484756230223),(1716,7121163875264222076958),(1717,2957607),(1718,972877585808359478),(1719,927825093705531409),(1720,6530908598401405993108),(1721,1080987065535692879),(1722,1080987069696835680),(1723,131956429406352),(1724,1135028616763613340),(1725,123709554942097),(1727,96768768532615),(1728,107214665932886),(1729,15101263905),(1730,932325396946477086),(1732,824246703410520199),(1733,16174678185),(1734,132506721837225),(1735,10604142622),(1736,16241639454),(1737,1094495120403849351),(1738,117658348216350),(1739,8634058098081557733406),(1740,12765628834750780792858),(1741,14362591262),(1744,13355929156955920621615),(1745,9298140884736309698590),(1746,2842927),(1747,8043694749126906568850),(1748,579422739580835977185191280774),(1750,132503836164269),(1752,134704335896755),(1753,9298212923638247186507),(1754,118209782390931),(1755,972895729495761046),(1756,6752183951195412414550),(1757,64986515114354246910296094),(1758,8302021236950171861131),(1759,139101174358189),(1760,72846193198358316763701416),(1761,96768768655499),(1762,711654512695713825),(1763,1089973376687440038),(1764,7121294485151041167390),(1765,8412728719690920362137),(1766,8855446041970726715471),(1768,7932942225441410891910),(1769,8634058125027780444298),(1770,8264961087019841667105),(1771,14430126281),(1773,123709756276893),(1774,68917073748269213271957657),(1775,7600878300365559554063),(1776,716156463526002742),(1777,123709823377553),(1778,106114214731921),(1780,1089990971021189321),(1781,4746623653796788394650044915073158),(1782,100617059221639),(1783,14362820666),(1784,752189109372567687),(1786,554655172496268449266531500182),(1787,7121154864762405003294),(1788,139101174407344),(1789,76472970675214403706912936),(1790,1135020365459718241),(1791,8892384588107202551974),(1792,1099003668505133250),(1793,564568668145920504555537760450),(1794,720663362091008139),(1795,79171683098703),(1797,824246153117778035),(1798,73148904286627237287280808),(1799,6493961063209630810252),(1800,12282093703),(1801,11843372707404541820988),(1802,824246703410618515),(1803,579421832738865784024302960774),(1806,7084252339176946802713),(1807,123152886448207),(1808,7121168378859754864656),(1809,8412728726838350250144),(1810,6494042138999046414478),(1811,824246703410593945),(1812,139101174227101),(1814,106115020087453),(1815,7158160955549053763722),(1816,58639654547857848767987850),(1817,15570804917),(1818,932341339932188702),(1820,133606770401461),(1822,8412584591307564245134),(1824,932345739924988042),(1825,1085484071449370769),(1826,12765628834200420999194),(1828,824246153117777944),(1830,7637744776267170939016),(1831,564558995558641344821335548071),(1832,118209782366361),(1833,68917073748281861346967709),(1835,87421711687819),(1836,8412526040113757872262),(1837,106115422871725),(1839,16174817449),(1840,106115489980585),(1841,9298249016215665836232),(1842,1012654900665982928595003260938),(1843,1085463728873414795),(1844,6899906541816393212043),(1846,13356163207),(1847,8412557571358731853959),(1849,702645114417979425),(1850,8302012201159990853766),(1852,846779546565165203),(1853,7932924197298468274200),(1854,8855148803289835233310),(1855,118209782366355),(1861,282280554095039643588122443799),(1862,133057081778345),(1864,1053941280395296874),(1865,1026919682631098536),(1866,927840490828922958),(1867,80273610948723),(1868,1982659),(1869,100617462005907),(1870,12214755382),(1871,14630674522),(1872,711654509138894875),(1873,86446239585456102966550542),(1874,12483190842),(1876,7896044219949998620695),(1877,96768432914478),(1878,225322920576877649162462814222),(1879,9039985566143269421200),(1880,98967590600806),(1881,139101174407328),(1882,70727990267133884027461647),(1883,264946673646399610962649014289),(1884,1085491219953033423),(1885,12322780866295170981919),(1886,869298093987979409),(1887,11806425149670160719904),(1888,1008889338719428704),(1889,23878056036510077672480790),(1890,37782879876059936313434141),(1891,1085484071449534637),(1892,1049431081818857606),(1894,711652310853885985),(1896,1085463728873529489),(1897,869298093786661009),(1898,27808651491857247890653210),(1899,86441553675605619815735313),(1904,100616455266439),(1905,837770148085809267),(1907,720663362091032723),(1909,788217906391629969),(1910,1058442681200550027),(1911,842269899086766219),(1912,932341891634380939),(1913,5387097863744826253409),(1914,1002758937318736161087940681743),(1915,16376406169),(1916,7896044218846057586715),(1918,1085467577566945414),(1919,869297544030838929),(1922,87421241901083),(1923,7708172341677700124820318760296474),(1924,34458075608699324796076050),(1925,1080981567977472079),(1929,131957033476264),(1930,1099001469213524120),(1931,1049438780548047018),(1933,12765583798204147130397),(1934,11584825526706189361181),(1935,16174882992),(1936,11584825526706659319834),(1937,86742825904327642453377050),(1938,106114684543129),(1939,27808651491857247890653213),(1942,122406174417886809864421391),(1943,1026944423119020189),(1944,842269349196734606),(1945,9335079445720152416401),(1949,86441406101644783734988825),(1950,11585037196439035723823),(1951,837755300987322429),(1953,10551893420373096783894),(1954,132506990272657),(1955,6752197464743073595478),(1957,86441553765684210439553055),(1958,1026944423119003793),(1959,824254950418817166),(1961,623980117333627604528285425809),(1962,8892357563211104788625),(1964,23878683284360327426474001),(1965,16175169705),(1967,873798942822842502),(1969,15033327712),(1970,16242180192),(1971,9298122867041077305433),(1972,9298140877039728304144),(1973,792357796324418850233786949664),(1974,8855419025868774957083),(1975,12214992912),(1976,100065222598735),(1977,72846193360509345906360514),(1978,1753275),(1979,14631485530),(1980,8043708243427744768027),(1981,15034138720),(1983,12885614656),(1985,118209782268057),(1988,1753270),(1989,869298094457897134),(1990,7637672708777528352904),(1991,8892357587952801013936),(1992,131951059804239),(1993,981886983952621703),(1994,6863008500583537827867),(1995,66498483964537087903039633),(1996,37782510941182860168790047),(1997,264946673867810079443064709137),(1998,80273610948695),(1999,594281947880267333963476230187),(2000,14631223386),(2001,118477903405421912725274630),(2002,166029410197518),(2003,123315045737123898500702274),(2005,864776900026572833),(2006,11621863147636018077725),(2008,8855491110951476633678),(2009,67705712670180088998838368),(2010,1080977172749623354),(2012,1982519),(2013,9298212975316300472413),(2014,41875144472763757057525538908229812372),(2015,2072790),(2017,139104530333863),(2019,16309354677),(2020,72543482146119842459279513),(2021,6899798441129537486876),(2022,1491059),(2023,10551803340134145040398),(2025,932345738918355079),(2026,9298140883638609731611),(2027,8855491099955487432747),(2028,1080963428250927248),(2029,132504104411281),(2030,7600896314764337471503),(2031,15704416362),(2032,8855364976073895190575),(2034,1135039055814991951),(2035,129206509232267),(2036,851280947035095208),(2040,711652310518341665),(2041,12215058456),(2042,14362869824),(2043,981883686357368922),(2044,86444025976190899132301334),(2045,711654513232846881),(2047,16242032718),(2048,8855247897882786537551),(2050,9297870667660967288857),(2052,810742502202146832),(2053,54408008319310178454085665),(2054,12802864628353636720666),(2055,16107069552),(2058,86441406047601588206510097),(2059,5801145523940859948134735706013711),(2060,9298140900131283918875),(2061,106114214764689),(2064,711652310518079505),(2065,12802864578875546091543),(2066,16913186940),(2067,684603224963620951),(2068,10551803339584254976022),(2069,7464550728467797728579036809797680),(2070,7600761203479598972961),(2071,8855139800491848491041),(2072,1089975026156232870),(2073,14020088509750529499165),(2074,264946977058585738679398121486),(2075,1794135),(2076,98968060395688),(2077,106114483200145),(2078,66496823744058005491163275),(2079,68917073739262014017183889),(2082,113812742217867),(2084,132504910127280),(2086,16912449651),(2087,9298249016213316755636),(2088,927825095786635288),(2089,981870487519322139),(2090,7158178974346951868550),(2091,132504104591520),(2092,123314123386405014953541657),(2093,708166386865487349836331925536),(2094,12987070831177367224352),(2096,1080943082251624495),(2097,79172421337167),(2099,76170628539817712691847215),(2100,106114617548957),(2101,41875611087040486634792030763651694639),(2103,14508844018487257410519057),(2105,1139516820207960209),(2106,118210050842771),(2107,1085468127255666827),(2108,133605092679827),(2111,309512515282083774287235506190),(2112,6752224489640446550161),(2113,7637740263871517638790),(2115,5792966772361025167496),(2116,8080642278820653785222),(2117,55314223010125689078906904),(2118,470970237928200221631537325737655631298570),(2119,56825306493165181198278796),(2121,864777996719628321),(2122,58034269170230913495998497),(2123,58035339135439730027274273),(2124,7416311777693990502540),(2125,7932924206644854997131),(2126,824246153520562329),(2127,72846193157824270782759051),(2129,37222846487516248237786056321920041104),(2131,73147797450454318183530630),(2133,47153494035810483368894497),(2134,113812742463633),(2135,15791237168294584082458),(2136,557138910998504083376164716682),(2137,11585361481450796834863),(2138,8412728727938801459403),(2139,2170378777931900061016850704842769),(2140,70729798237272470224715911),(2141,133605764030677),(2142,4462655056206179551408873255616652),(2143,14497276099),(2144,120410416078987),(2146,777488611213829415970521333810),(2147,15101255875),(2148,702645114417717281),(2150,41875550224940676663520618621694238746),(2152,932333094467477639),(2154,9298244509316899504322),(2155,1094498969097773234),(2156,123709890945237),(2160,12483739706),(2163,118761685377159),(2170,45640344301230065883283487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8e6908289171d 0x24f2377cdbb1075 0x972384c94319c2 0x1eac3848e7f0e62) (w 0x93437789b70dda 0xe9c0fc811f1e8e 0x3ddc001897c8e2b 0x1c5428980038ce2)) (q (w 0x160c2c5471583f2 0x253c7b68823130e 0x23322c5c68d1092 0x235c42b8671028a) (w 0x182432a858b0e2a 0x28bc04380ad0166 0x41a416f8ad30612 0x1a3421484fd0dc6))) (q (q (w 0x35fc53e868b0d06 0x10641eb841f03f2 0x1aa41ca904e8e2b 0x106438a90310c12) (w 0x13560a584d48d53 0x228223bccdf08ed 0x146433f851b1546 0x106c26a84771cfe)) (q (w 0xc0c82783950cce 0xcdc01783a70c12 0x35741c886b888ef 0x11de23b83a91b8e) (w 0x371c6ae8f131815 0xc0c3328e3c89ab 0x29f423b84d50c12 0x197c71e4477866e)))) (q (q (q (w 0x2f1c1d486090606 0x1aa419b833108ee 0x79653e865903ca 0x10ae215842d0969) (w 0x9242048fc31ec9 0x11de20f826f2036 0x8ac41f814b1a1d 0x47c27a895912ba)) (q (w 0x10247e18a788457 0x11dc11582410a8a 0x9bc150867f02c2 0x3e2c5ab8b7f083e) (w 0x9ec27a8d61051e 0x40c2115c3a7005e 0xd241a1841b178e 0xa3e1d48c830462))) (q (q (w 0x107c81882e5178d 0x11de1d48c790836 0xf5c8188f3d1959 0x2f1c7b244b591a2) (w 0x10641a4834309ab 0x1e5c3768a11096a 0x8f471088d11036 0xa3c23b81f90492)) (q (w 0xd5c08f8d610186 0x2ad461d45198752 0xf9444b879b0f62 0x89c40d896112d2) (w 0x256c1588a61107e 0x358446887cd12ba 0x196620c831303f2 0x2a7a34dc69b0f2d))))) (q (q (q (q (w 0x1aa653a85111c22 0x1a2c3418659046a 0x47c20c8fd91b8e 0x8ac28c83a901f2) (w 0x3e4354465989ea 0x3dea38ac2350d53 0xac4530883f0296 0x1f344ae898d12b6)) (q (w 0x40c4345871511a2 0x47c6b081f90cb2 0x13d411585190752 0x25844b487a48cb3) (w 0xea41ab8d61096a 0x12d6818868b07ae 0x1a7c675860d13cd 0x32d238ac71f0f52))) (q (q (w 0x1c544f38f3d1192 0x12d42a290250a8a 0x19ec13e86550812 0x1e3417282a50d16) (w 0x2f2443183d72062 0x146432c841b083e 0x29f411583a906ae 0x419c17b422b89ea)) (q (w 0x261c1e087230e16 0x1f2a25acb4911be 0x1edc56285830d1a 0xbf404687d70faa) (w 0x341c1e087230e16 0x146673e8cc51f3e 0x147617b8eb50a39 0x3cf41e18379108d)))) (q (q (q (w 0xde628e87071422 0x2acc53585451d51 0x1f04418860d011a 0x14641bc88db11b2) (w 0x7e41248241046a 0x196617290388a33 0x12d428c841f053a 0x12d61ab827b07ae)) (q (w 0x273228cc5451b6d 0x1c563e088311d52 0x1edc3ee9015102d 0x3cec4a14729900e) (w 0xde41f28805109a 0x14743868a250e52 0x92412082350e2a 0x106420d831303f2))) (q (q (w 0x12d44d8451d8d02 0x9ec27a851d071a 0x1a041d58357075e 0xde225ac22b0a32) (w 0xc8e49f87c90646 0x1c2c512901705f9 0x341c1df87230e4a 0xc8c1bc8e7d1f3e)) (q (w 0x9045ac43239686 0xa743418b8486f3 0x325419183d70832 0xeac1ab827b09ea) (w 0x8ac1d785190d02 0x40e2191c4b506f2 0x92463c90731d66 0x107c14e8bc886f3)))))) (q (q (q (q (q (w 0xc8c6628714877f 0xde41df81f9046a 0x9ec1d584f5096a 0x8ac28c8681075e) (w 0x1a1434589b08647 0x8ac1d583af0646 0xf041f289608647 0x1c1c3588a111f86)) (q (w 0x256413d82b105ee 0x1a14345904e86f3 0x18241c8837912b6 0xefc4c682271036) (w 0x8ac1d58357075e 0x3584191895d11a2 0x8c444e437989ea 0x19621bcc22b06f2))) (q (q (w 0x106c20f8c79071a 0xa741a19038896b 0x2e14345906a8a3b 0xeac27a90390802) (w 0x256413e86b08cb3 0x196413782a10812 0xde41d7851d0832 0x8ac1d584b5047a)) (q (w 0x23dc27a8d610646 0x147611583ab075e 0x3b5c4a2868d1ec9 0x23417d870d144a) (w 0xefc3e6898d03f2 0x25741bc883f0a3a 0xebc13d832311a2 0x8ae27a8d610456)))) (q (q (q (w 0x371c51890c51261 0x284438582fb04f6 0x33b47e786ed0de2 0x90411a88151072) (w 0x358449188cb03f2 0x79427a822b1fc2 0x9f43d784088647 0xefc81882e5054a)) (q (w 0x29f4191841b1792 0x3584115892311fa 0xc8e1ab81e509ea 0x341467687a11f9d) (w 0x8d41eb88151072 0x107c20c81f90482 0x3f6419143799196 0x3584491835706f2))) (q (q (w 0xc8e0f284f50456 0x7e411a836f1071 0xea408f827b077e 0x248c7f083230756) (w 0x79427a8d610456 0x107c25a8ba68647 0x8ac49183230492 0x7960f284f51ac2)) (q (w 0x1a6a115c2351ce9 0xea41d78357023e 0x7ac1b684b28647 0x1e3420d436f872e) (w 0x107c1a2903886f3 0x1aa47b2439786f2 0xe5c54b836706de 0x29d433e867b0bde))))) (q (q (q (q (w 0x35841d483af01f2 0xd9c514436f83ca 0xe5e5d383a706ca 0xe5e1cb8fe90831) (w 0x10645bf8dad2071 0xefc1a28864877f 0x1ca21cbc39714fa 0xe5c1b743bf9f9e)) (q (w 0x271a1b7c1e509ea 0x254a1cbca7313ca 0xf0c2b285e507ca 0x3a8c3768a111496) (w 0xefc75444b58c5e 0x397c1b743bf83c6 0x5e4837436f83ca 0x16fc4f68a1a8a3b))) (q (q (w 0x17961ae85c1143a 0x3a5232cc11903c9 0x106c20f86cf068a 0xd5c5bf46a9940e) (w 0x3f3c3768a11218a 0x2054561883919da 0x7e41248241046a 0x79432c89310d52)) (q (w 0x19661b788cb09ea 0xdbc32c8d611245 0x190c207436f89ea 0x1eac1e186439292) (w 0x6243768a111496 0xeaa32cc57b13aa 0xaa41ab830d03d6 0x423238ac3c50786)))) (q (q (q (w 0x103c035806d0a72 0x1dbc3d481bb1a12 0x1c9438f86e70ec6 0x1fc440a8f790e2a) (w 0x320c11682270f8e 0x24842bd81f9124a 0x21c638830c80d7 0x248403588390cb2)) (q (w 0x17dc3458691125e 0x7e408c89311246 0xcfc20c83d70d52 0x1a5c27e8dc080d7) (w 0x10a420c81190c66 0xdbc19f88cb00d6 0x1a347ff406b83ca 0xdbc19f8d8b00d6))) (q (q (w 0x15142db406b83ca 0x24a420c83950cfa 0x1ac0f2836f067e 0x10641208ac31b82) (w 0xcfc31981190d52 0x1ae03581e506de 0x932036cdbf1bf5 0x19f40b0836d215a)) (q (w 0xa341d585ef0d5a 0x2fb4719839507f6 0xcfc20f8a430f1a 0xcfc52186331b82) (w 0x1b8c3458e8c86db 0x18cc1b6827104de 0x186c371436d867e 0xcfc31982711586))))))) (q (q (q (q (q (q (w 0x18cc30e8e008b6f 0x142c34b461b8c6a 0x186c2148f8f0cfa 0x1b46908bed072a) (w 0xf2431a82ed0b6e 0x107c1b686370482 0xcfc319806b1486 0x1a24035c1e506de)) (q (w 0x3e2c614874880db 0xa8444841e58832 0xf2c1f78d410752 0x35840f2868f07e2) (w 0x1ac036836d89ea 0x79c28d8ffe86df 0xbfc34a8e7907aa 0xfbc20c8e390cce))) (q (q (w 0xa24304828d1cb2 0x396c2b380770752 0x1b453e866306de 0x375c60d406d80d6) (w 0x39e4115850302a2 0x199433382ff0d2a 0x39641f784191c72 0xea41448609051a)) (q (w 0x396c2b382350092 0x8ae53e86630d02 0x2d9a17fc06d00d6 0x9247578669111e) (w 0xbfc34486090cc6 0xeba036c06b00da 0x1b4024c3a90092 0x1b6035868f00d6)))) (q (q (q (w 0x2e9a17fc68f00d5 0x39641f784191486 0x1dc73782ff1d1a 0x29f408c8049198e) (w 0x2b1a035c06d00d6 0x1f0c3bd821d1c92 0x16ba036c1f9000e 0x30b217fc0330062)) (q (w 0x1ed43ed87b70a66 0x36321b7c7cd0f86 0x2dc0fb43cb8be2 0x146e60083768a07) (w 0x295a2b3c5d71395 0xc847eb45afa08a 0x186e14583968b6f 0x1f0a319c349082d))) (q (q (w 0x3714408883303fa 0x19a60d28fca8ccb 0x4202319c2430c65 0x422c72446a98322) (w 0x1c560048ca08d5b 0x3b9a064c2b90191 0x8fc25147298446 0x1cc685f8b548947)) (q (w 0x27da224c5830891 0x33543774245848a 0x11de33184768ddf 0x2de2399c35d1681) (w 0x2a4422c473fa17e 0x308a3a3cbbb08b3 0x7745944749a17e 0x7a613c81e88e97))))) (q (q (q (q (w 0x37aa2d7c0070b5d 0x42fc6a947518176 0x1bce1b386f28eb3 0x8ea3add0bf1c05) (w 0x1744846423b801a 0x1e467468e0c8eef 0x7d401885350b81 0x1e5e05584af0466)) (q (w 0x14229ac0310a69 0x197c3794051828a 0x1e7e1998e248de7 0xfb2027c13f009d) (w 0x4642ea4337866e 0xc7c4cc81e087db 0x65c54445d5811a 0x1eb61f18c9a8f43))) (q (q (w 0x34aa0acc27102b1 0x1eee2538cf3046a 0x1f666fc86831b8d 0x36fc08086830e4d) (w 0x4042e683789007 0x173620d841f05ca 0x1ac403c67120c5 0x15146758c791e16)) (q (w 0x173603585cd10c6 0x207c4be869b1089 0x250c34d883a9033 0x209640c8671102e) (w 0x29e43d5868b0e11 0x20ec1f290290dda 0x195440b87f31286 0xd5c1d488070c12)))) (q (q (q (w 0x8d40fc8681104a 0x151403582410492 0x21844d847098b9a 0x1c2408f83ab075e) (w 0x9bc1528abe8e13 0x1ff40938818900f 0x17d43468d789033 0x16e433f8e39100e)) (q (w 0x2ec438485cd0482 0x2e5c2ba8bae900f 0x29ec4228b7d1e7e 0x209649d897d0fa6) (w 0x1ac2415c4c100d5 0x2e2c41dcd791316 0x1f6c3e4832316fa 0x209433f882b0f6e))) (q (q (w 0x1c2433e8655100e 0x7e411a82490482 0x16cc3dd806b0b9a 0xc8e03585cd0492) (w 0x19fc5be883b0b0d 0x17341208a7d0a8a 0x339a384c06b094e 0x1734124806b0646)) (q (w 0x25e43848cea8647 0x402191c323122a 0x1736613841907de 0x796191822b03c9) (w 0x7941f7868f0c31 0x29e20f2c3230092 0xa8433f822b8a8a 0x10043ec81011f86)))))) (q (q (q (q (q (w 0x79420c8df907ea 0x4046df8b848543 0x56651881591862 0x7960f282a10d12) (w 0x79427a81bd0711 0x37e41fa88031bf2 0x343a0acc68902b2 0x279432783a70a5e)) (q (w 0x9d4137861916fe 0x56427a8d6112b2 0x26c20dec60903ca 0xa860ac8b7f178e) (w 0x107c3478a950811 0x9c414e86190832 0x257403581bd0542 0x7940ac84f51ac2))) (q (q (w 0xebc7608c96837b 0x24244ac81bd0752 0x6f60f284f51ac2 0x38f453a86b91ab9) (w 0x56453e868b1afe 0xebc07c8049037a 0x1be2150ce110752 0x6f40ac904f0e4e)) (q (w 0x1062191c0490752 0x38441508d151a32 0xc8c71c804914fa 0xebc07c8dcd037a) (w 0x3e60f2806b0752 0x1fdc49a84cf1289 0x51425e896111a2 0x3d7c2c58d030262)))) (q (q (q (w 0x1a341d5839303d6 0x1b8c30c90690c9a 0x107c2e6839503f2 0x29f404383030832) (w 0xa2403584a702b2 0x79407c8609051a 0x2b4c20c42a1837a 0xa2471c81010662)) (q (w 0xa8615081bd01f2 0xcf46678e7f14f1 0x18644d883950832 0x79430481590542) (w 0xa860de80f9051a 0xe5420c833d1595 0xa84349868b209e 0x129c0de80f90c12))) (q (q (w 0x3e60ac81e500d6 0x7946ba8f9100d5 0xdb20dec06b094e 0x1732150c1e502b2) (w 0x1241508289067a 0x43406b42a1837a 0x40403986e10cfe 0x1c3048289072a)) (q (w 0x90c20c80f90142 0x1ce0de833d083e 0x1e3418382b90811 0x106420f823d00e6) (w 0x3e40ac833d0142 0x206a039c2a1037a 0x47c11e8e210d36 0xebc23b828f06ae))))) (q (q (q (q (w 0x8f646880c30752 0x2d5c138826f1ea5 0x35844b0823d14e6 0x6f4150807309ea) (w 0x3e4003815903ca 0xa741ca8a2280e7 0x29f43048b570606 0x35846b94159800e)) (q (w 0x11dc1bc8d1709ea 0x106c20f81590752 0x29f4035807303f2 0x3e4007801303ca) (w 0x11dc0fc823c80e7 0x2e9c31c40f98092 0x1cc08c843b153a 0x3b0c189863682b3))) (q (q (w 0x5642ae814b107e 0x30cc0b0867b0a12 0x39bc03582f31902 0x7e4024827b0d26) (w 0x1dc1d5811f0cc6 0x29f40398119198e 0xcfc7278a4282b3 0x6f6024807314fa)) (q (w 0x6f427a8d6102b1 0x1cc345879082b3 0x362c5bf41bd8832 0x9cc46841e580e6) (w 0xd8c4ad8231107e 0xbcc03581e506ae 0x358420c83d7083e 0xbcc0de815904f6)))) (q (q (q (w 0xbcc26a8ba6837b 0x6f403983450696 0xd2c5e341bd9ac2 0x31d20f2c073068a) (w 0xbac4ac80670896 0x7ac204893505be 0x335c11381e70296 0x1d3c5128f43107e)) (q (w 0x7e479e87230e4a 0x79420c841f07ae 0x47c1d4835706ce 0x5644688909075e) (w 0x258407c87cd0122 0x35840de80730232 0x2466b08f6500d6 0x256c07cc68b1ec9))) (q (q (w 0x1ac2048cd610122 0x290c1ca867d0de6 0x1cc07c842912b2 0x4020dec09109ea) (w 0x362c0de82319b5a 0x24427a833f1486 0x323c27a41bd80e6 0x1d9a11ec0730122)) (q (w 0x205a121ca171a12 0x90c73f89431a12 0x1bbc0f186eb0ed2 0xcfc20f81f90232) (w 0x6f4039809109ea 0xeac08f8e11010e 0x2a743458bb08487 0x90c289855d087e)))))))) (q (q (q (q (q (q (q (w 0x58412680a10c6a 0xeac2f7867d0a62 0x10245f68e33072a 0xcfc20f8a430232) (w 0x1cc0ac809109ea 0xcdc08040a1847a 0x38440508bf307f6 0x13d4521806b094e)) (q (w 0x28611e80730122 0x364202bc05701ad 0x16d43b986f506f6 0xb2434586911506) (w 0x584086824d00ae 0xeac33e811f0a62 0x3a4c5f683fb072a 0xc3c1868a77051a))) (q (q (w 0x46453e823d0142 0xcfc20f81f91486 0x1cc0ac809109ea 0x2a7431a4057837a) (w 0x52c2ae843f18e2 0xe541d585ef0cfa 0x2b4c7498bed1c66 0x8b45218a7d061a)) (q (w 0x107c02b82271586 0x56404884f5067e 0x8c2050c0730232 0x7ac1d5810d97da) (w 0x15c1138ac30142 0x13d419f8a43083e 0x1cc08c81590122 0xcfc0868a4280af)))) (q (q (q (w 0x161c0a8409180e6 0x4c00780910756 0x107c11a8337017e 0x129c19f86af1e3e) (w 0x1a040398a7d00d6 0x2fc2048ce1100ae 0x1b3c08040a18492 0x106c503841f05ca)) (q (w 0xcfc5d340bf80e6 0x8ac6ae410d80e6 0xd2c1a28101074e 0x4340f2807300ae) (w 0x1dc28c8a7882b3 0xd1408681e502b2 0x1cc02b811914fa 0x1cc0488c66821b))) (q (q (w 0x566086841905be 0x58682d83bf1b29 0x6f64668ef90785 0x6f4338881911ad) (w 0x5843768a111b36 0x56427a84a719da 0x1a0408c806b0812 0x8d412081f90142)) (q (w 0xf5c0398057017e 0x43420c838d06ae 0x29f466380768143 0x2df203bc0730232) (w 0x2840b0c5450eb6 0x29f425386390bde 0x1dc20482ed00d6 0x106408c838d0482))))) (q (q (q (q (w 0x1cc02b80bf021a 0x43431b807280d7 0x3c63882c880ef 0x2441ca830d0a22) (w 0x17c461985cd0202 0x2fc11a807300ee 0xbc086841900ae 0xbe03583ab0752)) (q (w 0xbc137815916fd 0xc46b402f80d6 0x1b4c3a240578ce2 0xab415a810b00de) (w 0x1ae1e281b90376 0x752039c8090ac5 0x3cc427a40779f7a 0x2860c48e448123))) (q (q (w 0x6c205fc29d075d 0x11c41a9410180b6 0x21344a988df1306 0xcd41ac410d9262) (w 0x6c66d9895282b3 0x6f63a0867310a5 0x33d47b784cb19e1 0x1bb43c0860283cb)) (q (w 0x8ae22e851483d7 0x421a118cc3f0f0d 0x269c5d4423d8266 0x90e2bd89308483) (w 0x237a081c1330205 0x93652e880f07d6 0x427a121c2431241 0xe9c64b8dc320ee)))) (q (q (q (w 0x8946c44273829a 0xa766808c8a851f 0x216a150c3df16c1 0x129c70a8a3919ca) (w 0x1e5c71185c085d7 0x1b417542ed9a7e 0x85c408877b03f2 0x2172036c8eb0f86)) (q (w 0xbc45842eb8a0e 0x8543e641ed83da 0xc8e7d5881b11d6 0x16d219bc61d1eb5) (w 0x52c73d43639f4e 0xb5e22e82d686cf 0xdb622889bd159d 0x170444984a9183d))) (q (q (w 0x43c36d4379933e 0xe4e39e86a28713 0x92a1cacb371a9d 0x143433e43bf9ca2) (w 0x18c4355873287df 0x1006078869687eb 0x1ee43bd82b11631 0x21c71a8d8509ea)) (q (w 0x316c2dd44099066 0x1f7c1b3854715c6 0x2ac40fc8dc50436 0x1ee4158831f0812) (w 0x21c71a8d8509ea 0x102620588371086 0x86c62d836715c5 0x1ee441b88431b8a)))))) (q (q (q (q (q (w 0x1a84341884c8833 0x1438b83610702 0x1eac1e083c501da 0x1cb4397801f0e3e) (w 0xc7c2098ab10e0a 0x18ec41488350562 0x9cc3a64005908e 0xa8433090d714da)) (q (w 0x110c21488890626 0x11f4228830d109a 0x12c425989950d06 0x1ee420c800509ea) (w 0x10241cd88371086 0x15d4022884720f2 0x110c126849f0b92 0x16bc2288a1b18b6))) (q (q (w 0x1a3c418802f1066 0x38d44ce88371086 0x2e6c395805f1b0a 0x1264574400597f2) (w 0x20dc42184b10966 0x151486c800484e7 0x93420440059a16 0x1a3c83c88331062)) (q (w 0x9ca186c847005e 0x19fa002c00521b2 0x3c458185431316 0x366c41b8843000a) (w 0x9ce4fb8752800b 0x146c8438183f2 0x10263358910800b 0x286c2318be31f7d)))) (q (q (q (w 0x1a0c2ce82771d32 0x19e213bc5b90b2a 0x9de2dc82770d4e 0x233c0bd8ea1101d) (w 0x379413c417b8c5e 0x106633681ec84f3 0x7b2225c2b11255 0x3d3c27a44778ce2)) (q (w 0x133e10486de893f 0x135645482090f7d 0x4172283cf951165 0xb5c2da45118a62) (w 0x1cb43b484130822 0xf7437686eb0dca 0x3941bf8b728a33 0x6e4208841305a2))) (q (q (w 0x39637487370376 0x35420dcc68d01e1 0xbc7b742d18012 0xc8c77b87b486ff) (w 0x1f3c1cd80e50422 0x19047b787c30366 0x1ea43d186a10caa 0x36643b28a0b0d92)) (q (w 0xfac2c1844902fe 0x17f2072c37f0f86 0x1dea1bfc48d0926 0xaba246c1f90b7e) (w 0x27a42cf42af887e 0x8242ea449387ba 0x136c2a085288a87 0x1fdc10c87ea8a83))))) (q (q (q (q (w 0x84440d455d8fba 0xc4455b8ad48b17 0x2e541e2459d8176 0x17364df8b5e8b77) (w 0x2c0a1a9cc2f06a5 0x1a4486a44a98952 0x16462c985910b2a 0x321c2fec69112ed)) (q (w 0x17040fc859112f2 0x24442c9854f0aea 0x16544be83eb12ca 0x3b222c8c597103e) (w 0x135441742a7854e 0x1f0c06f81b489ab 0x37a0dac8ef11c6 0x8243da87c50fa2))) (q (q (w 0x19943bd81b5040a 0x29409a81ee836b 0x164e0178ff4826b 0xbc0fc8fd30c21) (w 0x140e0a385028c13 0xbc0ba81891066 0xc7c04682948c5f 0x25f41f5881e8c73)) (q (w 0x19360148a9e87d7 0x34ec005ca7d0015 0x2e414680071eea 0x93451a81648cc7) (w 0x132c14f46799506 0xdbc126867902ca 0x214257429f83da 0x101c7c9829f0a1e)))) (q (q (q (w 0x9f412883570902 0x3d3c71783a91cda 0x198c152833b0e4e 0x242c9800d005e) (w 0x1c7ba8abb1a76 0x2e4146830f0626 0x330c1d440858c12 0x357213ec28d010a)) (q (w 0xa7e14682711e26 0xa7c5a78f152145 0xe3c1c8878d005e 0x39b42408f930752) (w 0x38bc05c828d1576 0x1c004800d010a 0x1a6c3ef40859eea 0x3d9c6868533199a))) (q (q (w 0x214126867902ca 0xc4c0f6859304fa 0x347178609061e 0xd5c1d7811f0012) (w 0x2aec73684810752 0x2e4003828d1eea 0x3dd405c8abb0d0a 0xa347708007051a)) (q (w 0x59624c8b70810b 0x7b213ec28111a1 0x2141cb428180ae 0x25f2145cee10516) (w 0x258c4ac88d70096 0x279c338829f921e 0xa1b7c1ed19d6 0x1a340ee8bb10d06))))))) (q (q (q (q (q (q (w 0xe3e7ba81ed1762 0xe462868ef70495 0x2477b8a751719 0x12660fc8056872f) (w 0x340038dd319b9 0x143424c85be8a1b 0x8ee0f6823b0d06 0x1a0c66e848d00ad)) (q (w 0x7b401785551712 0x123611d80a7001a 0x7e412585a500ad 0x29c24685c10b72) (w 0x7b41cb802f0476 0x2dc4345848680af 0x15e0038057087e 0x8ee60389931335))) (q (q (w 0x15e53c8a7d00ad 0x140a1cbc5451735 0x1c02b8fd32162 0x7b202bc3970012) (w 0x3dd402b848da06e 0x186c1d74057872e 0xe5e02b80850c9a 0x2a0c63d84b50619)) (q (w 0x46c1d681d306ae 0x1a0c34784fd1f26 0x182427a88950852 0x11b423c8b5b093a) (w 0x2dc05c802b04a2 0x15242668889010e 0x270c5b88c010a9a 0x115457b8cb3150e)))) (q (q (q (w 0xd741cb8b9b029a 0x15c017800d0012 0x1082186c9b50057 0x12ca1aec3ab1716) (w 0xeba1cbc455016e 0x53457b854906ba 0x1a3c0f6835d9736 0xc3401586710d62)) (q (w 0xd76015835c861b 0xa3c73684811739 0x235c1c788450a06 0x29c1ae81ed0ce2) (w 0xe3c5438f74871f 0x53465f40a7814e 0xe3e0048f751cda 0xd7453c868306dd))) (q (q (w 0x15c18680a7071e 0x2a1c04240a78056 0xd72042c0570172 0x323423c88950d1e) (w 0x30040a68af70012 0x13d405389571736 0xc360068057010a 0x2514347839704f9)) (q (w 0x25741908009112a 0x13d40158057014e 0x53457b8b9b010a 0x1ac42708b5b061a) (w 0x53422a8af71802 0x25644ab800d1736 0x21427a8057014e 0x15c05389591a1e))))) (q (q (q (q (w 0x23e2015c08509ea 0x18bc5a6857b0d06 0x1a3c27088c511d2 0x23c402b88eb0d62) (w 0x13345cd8531005e 0xac2c9814d15ee 0xa2c2a68b9a8057 0xae02b802b0c12)) (q (w 0x370a02bc0072171 0xb2431b800718fe 0xcfc6c5843305be 0x279429640859486) (w 0xadc19a8308814f 0x7fc40e427d851a 0xb7e2a38d828517 0xa2e477828b1085))) (q (q (w 0x1d4c5a582450cc9 0x1d9a1aec02f061b 0x265403341ff83fe 0x28c4df847d00ea) (w 0x7fe0ff885a80cf 0xee21b7c21f0d59 0x1bdc35e871d0246 0xe3e074837d04ce)) (q (w 0x1b5c62f89ad0259 0x22dc35986b70d76 0xc9419488ab10a2 0x7b45438efc8773) (w 0x22bc39683b90252 0x23c045871f0616 0xe3c59983c3010e 0x13d41dd82a9056a)))) (q (q (q (w 0x214445b83df0baa 0xc9419483131156 0x3e8432a840e8617 0x37c3468a27116a) (w 0x1f9c0db880d16ee 0x4a409080e103da 0x22404580c50772 0x289439687a903c2)) (q (w 0xf14392871f0dce 0x22e41ef83bb0616 0x19b40964089915a 0xedc38c86d706c2) (w 0xdf41c786bd0d6e 0x7841e1808b01d2 0xad415686eb0e3e 0x2242098c570e5a))) (q (q (w 0x22ac42888b707be 0x22e5438ad48113 0x21c15489ad03da 0x2e5c0f083c5115e) (w 0xeec39686eb0e3e 0x3161ef85d509ea 0x10441968089117d 0x2261ef80c51812)) (q (w 0x22fc1548d8b0865 0xf146048313065a 0x1bb43758a110e5a 0x175427a808903be) (w 0xe840ef408987be 0x2261ef80891e46 0x7ba062c68d0035 0x301a070c193013e)))))) (q (q (q (q (q (w 0x4e40ad4129940a 0xc2e5be8d76825b 0x52465c821d0031 0xf7c79143258286) (w 0xd862a68bde8653 0x80410988451fe6 0xe6c33a88b10ce6 0xe3c5888958871f)) (q (w 0x19d4458867303f2 0x19bc062438f8736 0x13d41ce88f08743 0x19cc19a8345073b) (w 0x3ac442f83b98626 0x19f432e865f0886 0x1a2c58a87330be2 0x14941de845112fa))) (q (q (w 0x24441d080f1094e 0x19bc00d867312ca 0x103e1cd86751162 0x13d442283a31edd) (w 0x98405980b10146 0x25f41dc8eb106d6 0x2c5421486830ca6 0xe7c23085311f42)) (q (w 0x30040b2854512b2 0x244417586770be2 0x19bc00d83a101e2 0x22c42a4867312ca) (w 0x1a2c1cd840f0cea 0x1c42130c66f0036 0xa0a175c1651802 0x211427a89491b4a)))) (q (q (q (w 0xc4c04380b10166 0x1a2c444885f0962 0xbac3a0836d0886 0x98426684e509b6) (w 0x15d41d08fa101e2 0x19bc00d86751162 0x19cc48889650776 0x82c08442618736)) (q (w 0x2cc58a884509ea 0x25643458fa10162 0x2df434684b11ede 0x19d4458847d00ce) (w 0x243c1cd866f0036 0x114130867312c6 0xa0e40589fc8213 0x42460083bd0d16))) (q (q (w 0x19bc00d86751162 0xe6c339891112ca 0xef41414109894e 0x259434584a71802) (w 0xd4c42242839222 0x21c05b84cd2042 0x11545438af71ede 0x1534339864d1386)) (q (w 0xbae1cd86751162 0x1c421a9c4e518dd 0xe6c33a88b105d6 0x3ac42f8867a85d7) (w 0xc4c1ce435386a6 0x3ac431b83cb0696 0x25f41a9865f0cee 0x1a2c2148b150d06))))) (q (q (q (q (w 0x1a347d082eb0e82 0x6c1308b7d12b2 0xe6c33a88b10cde 0xd621b5c6730212) (w 0x1a0c4be89110772 0xa0c3458b15087e 0x6c33a88b10ce6 0x3ac2141c39b0cde)) (q (w 0xd4c1b5865f0c26 0x3e8417587410506 0x256434584290d1a 0x22c4339810916fa) (w 0xe6c337801b0cea 0x3084758410984c2 0x19cc337801b0c26 0x211439d86c68507))) (q (q (w 0x24a4168811f0286 0x207c72b8f708287 0x524505874109f6 0x1b1c2da88450ed2) (w 0x1a0c4be857b0a62 0x19d4458866f0036 0x42449484710736 0x207a175c11f0ce6)) (q (w 0x87439d88fb1582 0x19cc4ac838f06a7 0x21121b5c39b1fe6 0x282c5c88d991e0a) (w 0x16d41758769193a 0x3e842bd84710286 0x24a4345868d162a 0x153429889590212)))) (q (q (q (w 0x19bc00d868312fa 0x19cc1cd86751162 0x22c45be854d06d6 0x50e1cd82610cea) (w 0x11c4175c68b1629 0x14c40848929141a 0x13847d0857b099a 0x6c341897d0286)) (q (w 0x2df44ac82830cde 0xe6c13086751162 0xfb440f41438ce6 0xe3e10e88fb0426) (w 0x15347f9814303f2 0x22c45be89590506 0x19cc1cd82610cea 0x14fc76388fa8287))) (q (q (w 0x2df44ac89110a9a 0xe6c13086751162 0x3fca141c1430ce6 0x7e41cd8673071e) (w 0xe761a2841e871f 0x13dc07090e70e81 0x88410c87d3103e 0xe3c09c839d11e2)) (q (w 0x19d44588673174a 0x7e41cd866f0036 0x207c81d87d281c3 0x211484982010416) (w 0x2df44ac828301c2 0xe6c13086751162 0x381a070c1430ce6 0xa0e33989291fb6))))))))) (q (q (q (q (q (q (q (q (w 0x11c19483a51ff1 0x243c1dd881f14f6 0x19cc422887312c6 0xd1c03e8e0e808f) (w 0x2e5c0f087d3010e 0x11c42289290652 0x384084828311e2 0x6c0a1868312fa)) (q (w 0x22c45be89590cde 0x19cc1cd82610cea 0x6243468fa0808f 0xe6c3398845008e) (w 0x414a023c66f0036 0x301a194c1751516 0x1d9439b86c91e42 0x3e842bd83290ac6))) (q (q (w 0x4e45ef8b1d099a 0xa0c47883df008e 0x2df44ac81090a9a 0x1a0c4be86751162) (w 0x19bc00d839b04c2 0x2ff2023c0e10ce6 0x2a4c39a86550ede 0x25641ef83b30822)) (q (w 0x25f433a88b116fa 0x19bc00d82610d06 0x11c7f980e10ce6 0x3cfc03542838736) (w 0x14e425f8ac1103e 0x1b243b485b5096e 0x36643b28a0b0dd2 0xa0c478868b162a)))) (q (q (q (w 0x258c48783bb0af6 0x2df44ac81091252 0x1a0c4be86751162 0x19cc337801b04c2) (w 0xe6c0238ff301c2 0x414c1ff87e480d7 0xa0c478834500d6 0x25f41d08fa10af6)) (q (w 0x2564337801b0d06 0x98433a88b116fa 0x1ae0a186730736 0x211409286c705d5) (w 0xe847d0857b00d6 0x25f407080471fe6 0x22c45be89590d06 0xe6c337801b0cea))) (q (q (w 0x19cc084892904c2 0x14fc26d873e808f 0xf7c0aa406b887a 0xe840788b7c81c3) (w 0x19bc00d86751162 0x11c67a8e1f0736 0x4261cd86731252 0x15144ac821306a5)) (q (w 0x22c42a68ff30ce6 0x6a0a1c39b0cea 0x98633781558d06 0x2b02092c1251335) (w 0x23c44228f3f0996 0x1eac070812515be 0x1dcc3b587370dea 0x25647f9857b0b6a))))) (q (q (q (q (w 0x14c42a2854d0286 0x3e841dd86751162 0x6c3458b150742 0x19cc130897d0cde) (w 0x19f41cd804719ea 0x1d040588a2081c3 0x27140b34283974a 0x3dbc83082b10c5a)) (q (w 0x424655806709ea 0x19cc130897d0c1a 0x59e1cd804719ea 0x4940fc85c106d5) (w 0x21141d08fa10dea 0x149422884430506 0x2db448889650cba 0x22c408480e10c96))) (q (q (w 0x6c7f986730cea 0x96a092c39b0cde 0x368434f87ad0dfa 0x13d409287870f62) (w 0x1d0416481330612 0xeec141884502ce 0x14a432a887312c6 0x1a2c58a860d16da)) (q (w 0x110c67a826112fa 0x19cc48889650cba 0xa4c1378b8b0bce 0x149422885f5054a) (w 0x19bc00d80e10c96 0xe6c33a88b10212 0x15ec4ac4109808e 0x426084867e824b)))) (q (q (q (w 0x1dac3d58be105d5 0x50c4ac857b0b6a 0x195408485310a8a 0x3e84130897d01c2) (w 0x22c43398cf50742 0x19bc00d839b0cea 0x12c42d40e1808e 0x1d542e584310ee2)) (q (w 0x89c6724109942e 0x1f2c07287b68287 0xfec1ff801481cb 0x96e813895882cf) (w 0x2e72130c2331dd5 0x5240fa81f7044e 0xa961138d4c8507 0xe52175cd311e2d))) (q (q (w 0xa8c20f4309847e 0x11a4020c0410653 0xa0a1a2c16902da 0x65c54540b7816e) (w 0xd1e0e681728507 0x1bfa082c2370209 0x6b425943538326 0x1946e941ad861e)) (q (w 0x4162187ca590962 0x1d745a3436b88d6 0x91c6e5438f9812 0xe5601787e6848f) (w 0x2da21cec3090f69 0x182c3b286350e6e 0x160c489817f0aca 0xdb43f1439f87be)))))) (q (q (q (q (q (w 0x300c3ad436d9132 0xe962a287fb16fa 0x2c412586730729 0x92c19f80bc872b) (w 0x33c1ca87e3174a 0x110c2d88c190962 0x16e462d85c10ffa 0x15143888c031ee6)) (q (w 0xfbc3fd83a50fde 0x1ff435885450b72 0x3c4388836c817b 0x2f42dc8a1b0b2a) (w 0x1b0c2a287ef0ff6 0x92e22a8d6e817b 0x1ac47f982ff0a59 0x15140d087e30ffa))) (q (q (w 0x41d46dc42ff9972 0x3ee21b6c51321ce 0x7dc1b687e7174a 0xdb62a28cb905fe) (w 0xdb41cad0e70fc5 0x32e42a282ff03ee 0xdb60588d6e85ff 0x1ed41b68dd11fe5)) (q (w 0xbfc00381a51636 0x2c0217fc0bd1002 0x32c43968a0b182e 0x13343fa87dd065a) (w 0x14a40d381930f6a 0x3fcc0a589df08ce 0x3c17f87e90fd6 0xdb62a280bd1002)))) (q (q (q (w 0xdb404f80b120a1 0x1f9a1b6c0bd1002 0x151400d866f17de 0xbcc1b68cb905fe) (w 0xe565d2839485ff 0x13d41308a4120a1 0x20042a2839505fe 0x7dc1b68cb9017a)) (q (w 0x35ea17fc36d1972 0x92c3f143958a8a 0x2004296852901fe 0xdb42a28cb9017a) (w 0x2f61ca87b505fe 0x1fec3a982090739 0x2f43ef87eb0fde 0x2df42ba89488497))) (q (q (w 0x266c08f8529099a 0x1fa405e87df0fea 0x282c37585450496 0x2f4a05ec6c30d1a) (w 0x1a0c402424b87be 0x1ea42dc85750496 0x1b0c3f487eb0a8a 0x2f6361868f017a)) (q (w 0x2f417fc02f1fe5 0xe5633a87f286db 0xe762bb857910cd 0x395c3c58d4d0fc5) (w 0x362470a8d3c874b 0x1f9c1d283948767 0x15747f881f90766 0xe5625087f70816))))) (q (q (q (q (w 0xbfe1ca82ff0fd5 0x23e3df808f115d 0x14721d2c68f0035 0x36c429443b383fa) (w 0x7f459a8fce8773 0x1cfa1f6c08d02f2 0x10bc21a83ef8a8a 0x3c44c58b028817)) (q (w 0xb46168801a881f 0x199414581f9207d 0xe543f5428b8ea6 0x1ee410287b48843) (w 0x86c10487de8863 0xf7c1e144318862 0x2fec49b44558312 0x138400d44618906))) (q (q (w 0x11a6329801a88cf 0x13b2235c68b0035 0x196c00d44818c76 0x127626d801a8933) (w 0x13ba250c4df0035 0x139c00d44b58c76 0x137e272801a89b7 0x6a270c64f0035)) (q (w 0x18ec34b44e58ca2 0x13b632e801a89cf 0x2f8a1b8c3710035 0x2e7c00d44ef8c76) (w 0x14365fc801a89f7 0x37a2287cc210035 0x20b400d451d8c76 0x157631d8cbc8a67)))) (q (q (q (w 0x303a2b2c63b1835 0x18ec66545798c76 0x15b631d856c8b27 0x29e22cac63b0c31) (w 0x18ec7ff45b18c76 0x18263f0801a8bcf 0x6a30cc63b0e4d 0x18ec853461ba176)) (q (w 0x192e83c801a8c5f 0x13fa327c63b15f9 0x198400d44ff8c76 0x3c6078801a8ca3) (w 0x398a329cba50035 0x18ec17c465b8c76 0x19767e3801a85f3 0x225232fc63b1121))) (q (q (w 0x13f400d463b8c76 0x142e285801a89fb 0x6a0dcc1b90035 0x150400d4661963a) (w 0x1ae035801a8a83 0x6a331cd930035 0x12a4449401b881e 0x23145c388f2881f)) (q (w 0xee2254c8e91066 0x289c728813f0a9a 0x2ac0c883228773 0x19e60fc81f503e2) (w 0x240e28033197d 0x1e0c30041c58292 0x1a0e0788b7c8d03 0x712345cae50901))))))) (q (q (q (q (q (q (w 0x276c63b41c5816a 0x7140d081a51772 0x1a3e33783a48d1b 0xe9234bcbb910a5) (w 0x1a5c83a869b9f9a 0x2b52347c1c50d1e 0xafc0e2868d2136 0x420e2c68f015e)) (q (w 0x1e8a19cc3390666 0x64c51e468d9f5a 0x28fc51e825c8d1f 0x8c4300425d9ab2) (w 0x235c42284711d9a 0x8c6335894b11e2 0x191c31e87a50781 0xf04320869e8c7b))) (q (q (w 0x1e1c3d986c90f52 0x25f41ef863d0bfe 0x23c434a868711ae 0xf063358fcd005e) (w 0x426c118811f09fd 0xee4003800f00c2 0xaa42f382c9058a 0x18fc34e4231805e)) (q (w 0x161c4ac857b0ac2 0x1a2454e897d0876 0x1ecc3b187a90462 0x252c23886010f0a) (w 0x19ac2d889110782 0x179c17185d71f9a 0x3f7c30582a90c0e 0x112440842318c0e)))) (q (q (q (w 0x13f21e0c8f311ca 0x2d3c60e45ff8852 0x22bc1488f890b0e 0x4c00385d7008e) (w 0x17fc21d82c900ba 0xe9416283cb0ace 0xb8c0aa8627153a 0x43843038231018a)) (q (w 0xb141e585670bfe 0xb8c0aa8627074a 0x1763038231018a 0x10ec52c825f1f99) (w 0x10dc5b88305095a 0x12c416483cf074a 0x2a744ca82c70936 0x8c6171860700ba))) (q (q (w 0x181c11886890555 0x3f3202ec05d05c6 0x8c60aa86890772 0x55212fc2711861) (w 0xb16343894b0cd6 0x3f32163c21f0729 0x1e2c7d942e3805e 0x84c337880c872b)) (q (w 0xbc2d9815505fe 0x10de2a68528879f 0x56c02d81af01fe 0x1a1c3448bff0272) (w 0x8044178419079e 0xf3e3448155101a 0x353472b878b10a5 0x81c10e882f0f7e))))) (q (q (q (q (w 0x34045da456783f2 0x159c20c45878fce 0xf3c201841d0b0e 0xf3e0fc81550d12) (w 0x395c69a8de10aad 0x8646ea87bf101a 0xf3c4548221058e 0x214a1e7c5b303f2)) (q (w 0x1efc69a8d1f1976 0x1efa2abc82f0fce 0x19b4458456789d2 0x376a2ebc5450b0f) (w 0x31f475e46018452 0x87c41788a92036 0x1fc36e4607840e 0xf445688b90ab6))) (q (q (w 0x1b72313c41718fa 0xf431381730396 0x20bc100880d18fa 0x189e0fc84171906) (w 0x1e2c1528e5710a5 0x10747168c4a8c7b 0x22a43df880d0806 0x87c10e8213105e)) (q (w 0x1efa31fc1f9040e 0x84410788a91e66 0x18fc45a85a5101a 0x18fe45688b90fce) (w 0x320c20d83fd1895 0x22d42d0824687fb 0x22e41fe87bf042e 0xff631f81f9115a)))) (q (q (q (w 0x8542b3c5671169 0x85645688b90432 0x22e410081fd0acd 0xff44174567915a) (w 0x18fc10a88a90ace 0x20bc71488a8842b 0x169445a820b0442 0xd21fec215101a)) (q (w 0x378201ac135014a 0x159e0f780d500e2 0xe142b3809f0ad1 0x22b42d3803f006a) (w 0x2d6445440359172 0xff43df80351baa 0x18fc10a880d0b4a 0x378c45a403583f2))) (q (q (w 0x16fc1e788b4842b 0x31aa01ac03503f2 0x320a1e7c8a90442 0x56c0fa80f3155a) (w 0x7e469a8de110a6 0x85c3df82130fce 0x203445a8201105e 0x312c336850e82b7)) (q (w 0x36406a88b102c6 0x27c03a8bff03ea 0x1efc100882f02b6 0x22d410987e7042e) (w 0x1d60fc880d16ea 0xd2419e8fc91f11 0x224c45a8627069e 0x1f9c109821482b7)))))) (q (q (q (q (q (w 0x8ba0adc80d02b6 0x85c3f388b50aa2 0x22e40ad87bf041e 0x56e03a880d115a) (w 0x1f9c45a81570f7d 0x20bc0fd820103fa 0x22b445c807502b6 0x8042ab4075901a)) (q (w 0x22d42d68213042e 0x203403a803503f2 0x312c2fa865c806b 0x175c21d834f0692) (w 0x7e420f80351726 0x7e445688b914c6 0x27dc3f34075806a 0x1d43df820f02af))) (q (q (w 0x1d60fc880d006a 0x7ec3f382df1f11 0x1d4417880d006a 0x7e41088156806b) (w 0xd44548219116a 0xd1c2e14035901a 0x340462540758aa2 0x5a46f08dd51152)) (q (w 0x22a20abc03503f2 0x6fc62585671baa 0x1c403a8157022a 0x22e406a80db00fe) (w 0x36e01a81f9115a 0x214c45481351ba9 0x72c0df810f082e 0x4d601a807103f2)))) (q (q (q (w 0x214a0abc3fb1895 0x15420adc09f014a 0x55c84741bf8946 0x55e01a81f901ba) (w 0x32c20b8de502cd 0x6fc6ea88a902ae 0x22e46f0885301ee 0xa40b98035115a)) (q (w 0x32e06d81f902d2 0x54c0e98fcd0371 0x27c03880a300b6 0x5a401480cb001e) (w 0x32e06d803503f2 0x312c454877d1ba9 0x3de01a88ad1172 0x37403f80750269))) (q (q (w 0xd40fc88ad1172 0x45407b40758196 0x43c0ad8075006a 0x1d601a80db0196) (w 0x7e445688b91969 0xb9420340cb806a 0x56c1c2897481b7 0x22d431388a91baa)) (q (w 0x33401b803503f2 0x22b445c877d00ea 0x22b43be40cd806a 0x7ca07bc8b9006a) (w 0x31f44548dd5070a 0xf401b803503f2 0x4d607b80cd00ea 0x7bc0ae85891bc1))))) (q (q (q (q (w 0xdc01a81f9070a 0x1d609a80cd00ea 0x1d46ea841b1151 0x1d609a81f901ee) (w 0x296c1518de102d1 0x82c63540cd9e4a 0x106c63e80cd105e 0x1d43df803503f2)) (q (w 0x1d43df81f9079e 0x22d44f98c5a819b 0x22e445484d50442 0x1d43df8035115a) (w 0x168c12340f7819a 0xe145168852826b 0x1ca40fc8157a1a2 0x4d445a820b105e))) (q (q (w 0x1efc45c88ad019a 0x2dbc07b803500ea 0x33407b8135116a 0x1efc45c88ad006a) (w 0x170c6bb40cd80ea 0x3340e0841a81ef 0xd46f081f903e2 0x37840f881c3079e)) (q (w 0x33403a87bf03f2 0x37c45a4135806a 0x1efc1108d6c81bf 0x3340f8815f00ea) (w 0x56e01a819303f2 0x107c63e834b09f1 0x4d40ad88a90836 0x1d43df803503f2)))) (q (q (q (w 0x82c06f4135915e 0x22b401a8135105e 0x37e03a87bf1172 0x22b445c8ddd16e9) (w 0x20ba09ac03503f2 0x4d445a820b02ae 0x1efc066810f01be 0x1d601a81f900ea)) (q (w 0x8743df8c4b0c0d 0x32c45a821f1152 0x33601a80750fce 0x3341038e2d105d) (w 0x1f9c10f88a9006a 0xd606588b500ea 0x3d3203ac3411e3d 0x3cba065c8ad1172))) (q (q (w 0xa82066c8ad1172 0x2f2a06fc3130c16 0x230c3068c0907be 0x4d601a86550932) (w 0x55e0c480c51165 0x11444598bc51335 0x1bac2dc8c5b0b2e 0x30247c4872d0a8a)) (q (w 0xd445688b9065a 0x32c3df80cd105e 0x2df47c4415b917e 0x22a40ad88c30b4a) (w 0x229c45688b90f5e 0x32c3df88bf1886 0x16e42cb80f082b7 0x3f347c481bf8a8a)))))))) (q (q (q (q (q (q (w 0x7ee6018c5c8387 0x22445e8545055d 0x153c0aa81571186 0x70c3d788a903f6) (w 0x22e406587bf02b6 0x3344178035115a 0x170a065c8a71f9a 0x15147c440cd8a8e)) (q (w 0x32e34d80ca82af 0x238c40982110fdd 0x70e15c8ef082b7 0x21bc42b89d71c69) (w 0x7ee043885b10d6 0x3400990951211 0x856336802283fb 0x8a10cc0170481))) (q (q (w 0x82c00c422f8cea 0x1e2c42d424190de 0x162a123cd4d1cae 0x387447542af843e) (w 0x1fb2157c421055e 0x216a10bd009042e 0xbcc190898f1a6a 0x3afc19086c48573)) (q (w 0x2d4696886e85cb 0xd3c8174347815e 0x42ac42d434b883e 0x21bc110885a879f) (w 0xe40b442218032 0xff626087c48073 0x106e1268aed11f1 0x37b2251c7a90495)))) (q (q (q (w 0xfcc20e44d5829a 0x154684a886e89f3 0x12d22abc77b0146 0x2df22b3c3a50d2a) (w 0xac47ef4005800a 0x15a633588d70d22 0x22022c4c5c10ef5 0x3d7a2c5c99b0312)) (q (w 0x3ec21784b300be 0x1686256851f1736 0x1b322d1c5c10c21 0x4ee07d813b1f3a) (w 0x3ec09d802b02a1 0x155c257413b8b42 0xbc241835d1bb6 0x74a0a8c1f9000e))) (q (q (w 0x155c3bd807100c6 0xbc18681f9000e 0x13ac28281f90b86 0x18e0a88c691a6e) (w 0x159c0a8c1550501 0x168409d8063096a 0x7b433680c501f6 0x18e2d080fb0ace)) (q (w 0x148c07d85670919 0x8dc81e413b80c6 0x13ac21e8a5883a7 0x148c07d80310276) (w 0x934462403180c6 0xc47c440638836 0x8de120872a8277 0x4382126c0b30965))))) (q (q (q (q (w 0x1236429841b81c2 0xc407d864d0379 0xc429185ae8063 0x148c018824d0276) (w 0x159c0f640318276 0x3e74018814b01f6 0x4ee07d8031028e 0x4304275843d0e8d)) (q (w 0xc409d814b01f6 0x4ec07d81bc8277 0x148c58480310292 0x4ec7c440318062) (w 0x88c1a940318062 0x4ee05887bc81f7 0x11a20a1c0b10285 0x420dec46b0852))) (q (q (w 0x340459f83ff10c6 0xbc003814f0472 0x27844d3424d94fa 0x54c009824d0a42) (w 0x29f40178007029e 0x16c03c80d4849b 0x269c2a382391aee 0x35da1a9ca7d0026)) (q (w 0xd2436e44af8a8e 0xffc00884af096b 0x1e41a981d107f6 0x4c0af8163134e) (w 0x1c0a7823902a6 0x54e53e824d005e 0xca20afca7d18b9 0xbc003814f0472)))) (q (q (q (w 0xd4e53e890482c7 0x53c0b184af967e 0x8e40b9802f000e 0x54c0178007029e) (w 0x5ce11c8b1682c7 0xbc275cfcd0189 0x5cc58380108a0b 0x4540a98239082e)) (q (w 0xbc003814f02c6 0x8e407b417394fa 0x1c0a7824d02a6 0x5cc0178163039e) (w 0x5cc1a981cb096a 0x1c0a7816302ba 0x29f418440f7805e 0x5762f889ee82a7))) (q (q (w 0x3dc2578239140d 0x3de0178007029e 0x53e09e90bf04d5 0x286a0b1ca7d0885) (w 0x29f44d3417394fa 0x8e653e8aa6839f 0x2bd2126ca7d0a4d 0x29f42a7430994fa)) (q (w 0x5653e80148887 0x3002008ca7d0021 0x29f45fd44af94fa 0x148653e876c896b) (w 0x169a291ca7d0ab5 0x29f4690452794fa 0x156e53e85d28a9f 0x32d22b3ca7d1689)))))) (q (q (q (q (w 0x29f474945a194fa 0x169e53e90b48b4b 0x2c0a2d7ca7d1ea9 0x29f472945d394fa) (w 0x17c653e8c5a8baf 0x7a212cca7d04b1 0x29f417741e994fa 0x13a653e84e885df)) (q (w 0x1b8a303ca7d0db1 0x29f4432462794fa 0x58653e81608c7f 0x3dca28dca7d0a35) (w 0x29f4176464d94fa 0x111e53e844685db 0x176a1bcca7d06f1 0x29f40b345db94fa))) (q (q (w 0x197653e8a7e82cf 0x6a207ca7d081d 0x29f481f401b94fa 0x1a6e53e8a628ceb) (w 0xce2230ca7d08c1 0x29f410c433994fa 0x1a7e53e8aea8433 0x1042350c02f19e1)) (q (w 0x10940c046a79216 0x19cc4874181884e 0x106e1cd841a8d57 0x1ab647f8671121d) (w 0xb1c125c5110495 0x1ea41d283b9118e 0x6042bd8a0b0ed2 0xbc47081551236)))) (q (q (q (w 0x31448186ab1156 0x128a0c0c9070d5a 0x16e42ba85611416 0x238421384250a8a) (w 0x240c35588ab005e 0x246c0c086ad018a 0x6061d288c702aa 0x3c72163c66b121d)) (q (w 0xb1c0c0442587ba 0xb1e07885b88303 0x782213c66b11e1 0x399204ac095030e) (w 0x180a2b0c1810242 0x1d3c5688ebb0bbe 0x23aa355c4710ec2 0x6241e08b47037e))) (w 0x6ad9066 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,76170370379994962885828640),(2,123709487824926),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,70428231022799047699742834),(16,842260552030011537),(17,14362001441),(18,7464206541237453734074509424951330),(21,13893034119),(23,1581239),(24,14161666199),(26,12214255649),(28,6235720156976914792583),(32,7379566912182498173062),(35,16173719607),(36,12550856870),(37,20771479611373918284407259527203119136),(38,1080982671180882070),(39,131955825238169),(40,118211325911187),(43,8634008573885799587975),(46,1941675),(49,1135012671697158205),(51,113813211979915),(52,932341340871843987),(53,118211795861618),(54,67707483715257492971192353),(57,27808651527870649867649038),(58,132504641462417),(59,5111711971772808855189187672096916),(61,8892321548159524642955),(66,8892384591956164395183),(68,3691708065215589379378009461702673),(69,7933032296885276459150),(71,7600878292668978028559),(72,842268247806033966),(74,10551947481160811274251),(78,1582191371073917348503010435743750),(80,104576031409769848825667615),(83,7969961809431198228630),(91,65894390201300223350005895),(94,1013428126544494616),(95,100617193595030),(96,510083890325488161882828259462),(98,1794162),(100,1085463729074856075),(101,123707273224246),(102,1013430876867133593),(104,71334740848004539675189385),(109,9298023808194401697969),(111,71635385522569407101362208),(112,483383),(113,15975704609030874193934),(114,539789010548616072404778049552),(120,995415378846400626),(123,7121154867514808877195),(124,15772418144),(125,788217356501590155),(128,8043618172539877081231),(129,64987511238522682488291475),(130,544759208005242478348265988236),(131,703177750965524787600633831443),(132,343044507442738779007729504566237886537760),(134,41875428490876228158385511650449162254),(136,64383048328715367900954771),(137,9002857884217955819667),(140,16980517057),(146,1008875042853593179),(148,13023964301730452537376),(149,8377647825138995449960361045000223),(150,968380033428308121),(151,38884462676264130927638662805811617806),(154,4969640997527514437385627900493872),(157,113810192195723),(161,932351236409368715),(167,65289927138348528850583690),(168,8043744288722807308320),(169,1013428126678753425),(170,2072690),(171,15101272246),(172,1085484071449387181),(173,878307490923741217),(174,132505580937369),(175,1013428676837523613),(176,123709488218312),(177,116561924391106),(178,121509928083591),(179,869298643206906003),(183,7896102763996241887366),(185,1139534415615557826),(187,8892299018064880672918),(189,8043618172539943247899),(190,16175169737),(192,67),(197,878307482668359705),(198,4612095886679368613917),(199,94907429023678139915001903),(213,557139818393957665187208216715),(214,8892262988718240293006),(216,9298212975317508284491),(218,864777999537676319),(220,121510464962674),(222,134154512908402),(223,1013428127484059762),(225,932341891634405515),(226,118210050777247),(227,5111746643766496111482519551737903),(228,6973661979718022447240),(231,977399330331181209),(233,66496713050082214595928203),(242,131956429209744),(244,810744151738220686),(245,10588913037351588585514),(246,14362820694),(253,389320250563513438654172475861768776794246),(254,8265019652512937033761),(255,58034195383254618657267743),(266,14362239009),(267,54408008319310177917214753),(268,64987289796530653948436616),(272,67706930105748257946779681),(277,4206308057702352912402),(279,14361747489),(280,16980304025),(283,67705675727151245697269793),(284,1013428127551553686),(285,309512515282083774287235506198),(286,7932807100959110078600),(288,67705232996282978609143839),(289,9298140911124588765262),(290,15100747921),(291,64986847074673984699244608),(293,7708187196957802614502143694430240),(294,7933045819780329840787),(300,72846451475293346767110286),(301,1008889886260535383),(302,64986219916900675764797586),(303,16980508853),(304,1013406134097363089),(305,124806650757288),(307,14905419600110310195234),(308,873791246241448070),(309,873793445264703622),(310,873797843311214726),(313,8301899612269288063009),(315,139103322177709),(316,7195099482442398113937),(318,8892172917275381571719),(320,9298140915528608497696),(321,986406526565720217),(323,10847144912192706764806),(325,68010157901031067291451425),(327,824246153520488583),(328,100066833784966),(330,71946493676246668789299004826024402958),(333,411078048925822023393198867443441444667426),(334,67706967156870089911959585),(335,5111721873477040855380016698351648),(336,37782916774043986778521632),(338,968380033428332691),(339,128102769434758),(341,1053956124741828779),(343,1008911880117485601),(348,475417035532276995045563179055),(352,1058448728514674830),(353,9335137988668359827632),(354,2072666),(355,8302016736649750888562),(356,1053944578930204810),(359,43223045924703183296651290),(360,968387179649851506),(361,1414190210337841178),(363,3166841946426044110890936057734487742502641690),(364,86441406191734919298015257),(365,8670902060383414247575),(366,986402129592811659),(367,123709487783969),(368,1080992018103337110),(369,1581171),(370,34156139369243294849949728),(373,8892380082308551925933),(374,623989789920897730672067838097),(375,1053962174136443084),(376,14497112150),(378,94902890714776554564698127),(380,65894427117316265853124723),(383,123155503128600),(384,8707921662516351344815),(388,1013429227600052418),(389,1080984871278067856),(390,105563720744993),(391,579421832738865784026249150598),(401,1008911880117420065),(402,64985629549024475609833505),(404,106114214789257),(407,2271877479334687806636249575604240),(411,132506923409577),(412,810745251450986635),(418,58336574443642661029150854),(419,67706930236360894014677025),(421,477893217953010149139893837857),(422,107212048482320),(425,869298643206905995),(426,4564076983260720467581598351704078),(428,1085484071449395373),(429,720663361889640587),(430,100615918420001),(432,118211594150041),(433,8276094665860160089353458796740640),(435,968374535332282392),(437,136129065463146919049809389030130734678022),(438,123709487775768),(439,453134114898949621847144275996),(440,100617327632498),(441,851282596369686674),(442,56826413423925238221193362),(443,139104395919567),(444,8301967174510170022033),(445,86446239720617418101612566),(447,199018786078797),(448,1013415479879106593),(450,6715331001493094449206),(451,2072758),(452,56826413324833400894414988),(453,63140865383266934065693321275441217602),(455,2535541388329872973888874172645402),(456,557139818689132587016523055248),(457,37782916774041237999403034),(458,554662123266328911722218397792),(459,118211392823431),(460,132503030833198),(462,117269494288334069109948482),(463,596724881225056973188738842653),(464,1794103),(465,309514329630174494103362068497),(466,1532018),(473,17833426938439130755080209),(476,118209983733913),(478,139104395919438),(479,532372252084365080639667667088),(480,4746593936584871744530098501935146),(484,1597518),(485,16174669993),(486,1058442131310518414),(487,58034195383254618657792033),(489,97318390079534),(501,1134992874849968189),(502,18136064221712409658892305),(503,1013428127752896712),(506,132506856521949),(510,107212048310351),(512,76170960707363512923046074),(516,1597555),(517,123709488218307),(518,477901379161649354257208656018),(519,1013430325701976209),(524,14362820723),(525,1523767),(528,1008911879848075288),(529,869281050148413589),(530,11584848044704326213661),(531,12885844032),(532,1917155),(533,13893132430),(536,711652313672458273),(537,819751900950118568),(539,118211594100886),(540,309517351501898090115840081937),(544,7018308004812538888719964559761467),(545,123709622419650),(546,534855082268526168386226962446),(547,127558449987778),(548,37782879876059936313393181),(549,8634004010904221769771),(551,118211795427475),(553,977398780776267910),(554,94905288935630121780789279),(555,113263121064070),(556,117661637361864),(560,66196437188766992375718027),(563,120410953375858),(564,1099002567986659442),(565,1925234),(570,264943047090355745753244368913),(571,14362820711),(576,981901281160478835),(578,129206508986507),(579,1053962173263995018),(580,1053962173398212746),(582,837769596048064646),(585,19647221536763092773609498),(586,869298093920854161),(587,106115422920864),(588,16980549746),(590,118211795902578),(591,824251650273296430),(592,117112149532786),(593,15201089962981833842747),(596,6369256037378551627566080588136495),(599,119311441690818),(602,995415927595483293),(615,34155069282443883503108113),(616,8265123242997524987979),(618,118209782341767),(619,12470512451469814947858),(621,120410684416114),(623,118211661160562),(624,134704335839346),(626,14161436786),(627,1135035763589070963),(628,1139534413803233425),(629,1794230),(630,16443416690),(631,8043753311868605218931),(633,16912924796),(634,1425454),(635,8892109854235006476430),(636,869297544232173725),(637,100615985455218),(638,1017933374835564658),(639,65894390196772981538078835),(640,121509928083654),(641,932345738851205255),(642,1794241),(643,8043618185727237677083),(645,70428267902777494204727410),(646,972895729294139506),(647,14496997490),(648,12987485177736650776608),(650,34458075608697675058839570),(651,106114617442449),(652,390660774542806199975480254115423709274138),(653,9335137987018622599362),(654,981902930159935603),(656,139103321997472),(657,119310703411353),(659,1139532215182966941),(665,132505044328562),(666,14564253847),(669,1012672734756945604285812719641),(670,120410886234317),(672,968391028141899890),(673,2398346971400487780369),(679,810744701695393960),(680,67706930159792552986853409),(681,959354692097482902),(683,554659706595276793534137548833),(685,842273747646120104),(686,56221802904120042653270131),(688,15089589791725851959306),(690,9298239995821667450995),(691,1013431425213661341),(692,986390580693426219),(693,968370137890807943),(694,121510196109427),(700,1135041810500395123),(707,14362787955),(708,7969858218942516035617),(709,27506087995559712257204246),(712,8302030249090315984943),(713,56221802904120042653343859),(714,1135039059573661811),(716,66196547657538609962229900),(718,932345190169264287),(719,11806208973589243486237),(720,123708078555293),(721,7969858218942516101153),(722,98967590625448),(723,1013430327245922507),(724,8597155608787634299030),(726,1135030266232520860),(727,1085466478256726161),(728,1753203),(731,72544183090809514660061227),(733,37783211921946417352228890),(738,9334975834338937225364),(739,16107659376),(740,129758144315562),(741,80273610948709),(742,113810125013131),(743,27808651527886044909617183),(745,1013431426891710658),(746,19647258389713345988214801),(747,8302030247998388715677),(748,1080969473349263407),(749,1013431426086076558),(754,9335137992516180656288),(755,13825368142),(758,197919140020263),(760,1013431425616593053),(761,23879015370789649801011222),(762,131957033337000),(764,8855419042361449373723),(766,14697709670),(767,1053962171854528626),(768,123709756268701),(769,13355924648408021327914),(771,66800678679076634308558996),(772,58639654480303854760050802),(776,1008911880251703329),(777,16175005865),(779,277331515939597768003812868140),(780,837770147750289523),(781,123709488275570),(783,52174511276858908223245567086349860904),(785,11142342363015744405542),(787,70729023460508926341406892),(788,309519165923766794971609792538),(791,63777699997721508306796659),(793,869298093518168209),(796,8782530966338704681682979587874833),(797,981904029939548275),(798,532372554278845430256670744630),(799,98967590600871),(801,517286689366230118061172669833153459150879),(805,118209782112370),(806,8892344073854578655426),(807,981902925864427635),(808,8338887703498350567538),(809,972895727683526770),(812,2535585955985303143781221217329166),(813,9298239998570714955891),(814,123709756555424),(815,138554035830899),(816,986407080079573106),(817,986406525491798130),(818,864778000343892001),(820,842260551895662620),(826,8302021228151058931857),(828,67707483715244299234992161),(832,1562808451506716714),(833,1013429777355882610),(837,1013429777086955635),(838,37782326473739374294351901),(839,788217356501565579),(843,7932816104309470052406),(845,123708749922464),(847,8302030249098034733250),(848,15033966688),(850,8458074324795364698291946002014234),(851,8296297847301297351307029624668192),(852,824246153520504977),(853,859162729830167752294537707551),(854,31607582387146070756574655085429987620438795575338),(857,14351864145614343323654),(858,120410415939723),(859,14499438098204019736582),(861,14315123789751604543522),(863,15089733908562725388294),(864,15089887040847405711394),(867,264946977058585753522872246294),(868,3547451),(869,65289410557456870878118033),(872,3318029),(874,9298167906338033598497),(882,3416349),(883,3514653),(884,3547421),(885,3383583),(890,3547423),(893,106115422724249),(895,788217906391629963),(896,3186983),(897,3350823),(898,19647258394225192691089440),(901,3481903),(903,3547439),(905,282280554095039643588122443794),(906,986406529720049811),(909,4317051569788667977746),(911,3383611),(912,1134986279256989793),(917,711649014735487006),(920,972895730300936330),(921,1135039612953886941),(923,3547457),(924,14647165200672710262850),(927,972895731106562248),(928,80273610948710),(929,309520072249192106574746091552),(930,15052993570294320398402),(931,117661637345419),(932,1049457474863251662),(933,708167596529302768272017711126),(934,8855491084563197567006),(936,579421832738865770831304278150),(937,864778000343957537),(938,1080944184179867760),(940,8154442784060074475720),(943,27808651527885493341773846),(945,3514715),(947,702641815480746012),(951,3514721),(952,1053922586415644778),(954,963884133133967499),(955,57491484122092335728539755907505143818),(956,896308694488260742),(957,1008911880251637793),(959,34156139382775536758947882),(960,3416427),(965,968361891486376071),(967,26296350451642499535708185),(970,1080987066475610142),(971,1013423729169129617),(974,35365286459720864111280180),(975,788225053284245646),(976,986375740105891990),(979,11678310537),(981,3416445),(1009,684627416971264024),(1014,810742502202245148),(1020,113257281798241),(1040,95664692748331),(1065,819735405792378934),(1067,837749804301860922),(1069,864771402066083904),(1071,132505983885488),(1077,981864992377716826),(1079,1008886590141939808),(1080,23879015370781403396653070),(1082,123709487841433),(1084,1053962173465329862),(1086,9298244509316563935374),(1090,1135006073687965820),(1091,62568626423976765698785326),(1093,104580053358461655569883162),(1094,544759813907237043329574289551),(1101,824246703410585742),(1102,932333094467453073),(1103,981897976048525402),(1106,824246703410593939),(1130,968374537145081902),(1158,512550096525354522710328467478),(1161,4612172457219889520669),(1171,76169447853639547732762748),(1177,7637843846113057095727),(1179,8117553796212875042955),(1188,12765561280206010277919),(1204,9298240005718076661856),(1206,1008893188151312417),(1226,13892935819),(1227,1558330689396105298),(1229,10551947470165694996502),(1231,113813010899089),(1233,16980312277),(1234,8264979067335235330075),(1236,3383599),(1237,981886980193509403),(1239,7932924198398517813393),(1241,79172421337185),(1242,131951059845217),(1244,788217356233130129),(1245,14020610932255106760753),(1247,13892804747),(1252,11806425149669892284448),(1256,864770300876431424),(1258,10551947470165694996494),(1261,80273610948663),(1262,1013406134097330321),(1263,968374535870169230),(1265,109962371203209),(1267,15705227370),(1269,309514328670813196232205615135),(1270,9335137988668561154249),(1272,19647258394216945615552526),(1275,15100805273),(1276,968361891486441614),(1277,968361891486449817),(1279,453113559839192391425502478367),(1280,932341340871843994),(1281,963850593868234838),(1283,132504104542368),(1285,3383643),(1286,29319845736440270149992480),(1287,2842939),(1288,3416379),(1290,131955221250145),(1291,1134987379708313724),(1292,6862904954082770862138),(1295,34154552733070276633559054),(1296,113813211955339),(1298,3514655),(1299,16376324249),(1306,29319845722916825407553568),(1307,986407080079843475),(1309,7932924192900087103622),(1311,14430003350),(1312,932341340804694166),(1314,19647258394225192422604814),(1315,986406526632845459),(1317,3416411),(1318,1139543211977146562),(1320,139104395829424),(1321,121508719665298),(1322,1085473624679514269),(1324,117661167575174),(1327,837755299443515453),(1332,932347939015483531),(1333,14508844000472858901004302),(1335,972895731307700371),(1336,2170465435547780508135207559380998),(1337,95668787273862),(1341,837756402579324955),(1345,1135030266030686301),(1350,8080646800016091431062),(1351,981863891188064346),(1352,1695939),(1353,37783211921949166198521888),(1356,16376307865),(1362,2089335797133173826439968242941962),(1365,11142315338119445266446),(1367,50780788071051228687237254),(1368,19647258394225192691040270),(1372,8265127720761850642528),(1373,8633913992245169733770),(1377,9298244486775166017692),(1379,932333094467453063),(1382,932333094467510411),(1383,118211393175753),(1386,819751350858530950),(1387,11585073225236054728730),(1388,96768164479022),(1389,5801323809674264364125649811922976),(1390,100063209406518),(1391,14020088508102268911676),(1392,240188176272918688670088126495),(1393,1013428127551529110),(1399,118211594215559),(1405,27808651491859996669722653),(1407,7084387452663326171179),(1413,113812541137055),(1415,100616052662419),(1416,15101255840),(1418,15704965226),(1424,118211594494102),(1425,6715398548333900587023),(1426,856720401243413320762238025787),(1430,100617461899411),(1431,27808651491856696322809878),(1432,18136064199188913963876366),(1434,1292566082363932698),(1436,123709488251030),(1439,106115489833113),(1443,12765709902292852490266),(1444,9298212957725321977899),(1445,1008911880251736097),(1446,29319845736440270149648410),(1449,119311374606538),(1451,97318457368710),(1453,129206509478086),(1455,932332544376094859),(1457,309517654397557380915957006361),(1458,120410415964299),(1466,15101296673),(1469,16376406231),(1470,15101296855),(1471,100617260744872),(1475,94904624852840169098043423),(1480,12765561280205473407007),(1483,10551893412126692425745),(1486,981886983818403975),(1489,18943527341844850648433164718503567378),(1493,1878069771875614780),(1494,4612208486017445355549),(1497,7121262956105425625142),(1499,309514329630174497402702397472),(1500,7932924197847889428614),(1502,596757829139745048578596815024),(1504,19647258430245742634549270),(1505,14362574876),(1510,1085473625619144864),(1511,4612203982417885093917),(1512,118207567044691),(1516,544757697290793403921059741836),(1517,118211594018951),(1518,7383693401798483610300883088785451),(1520,14020088509751939129436),(1522,1558361475721682970),(1523,1008911879848984609),(1525,972895730301067417),(1530,63475173277808086433841299),(1537,16175005897),(1539,11806479192865622130720),(1540,11806479192865622065184),(1542,14497259701),(1544,7969754636150751019153),(1545,7084346957107501006992),(1546,1080977172481187894),(1548,123709488210123),(1554,1080987069697146934),(1557,932332544577454225),(1561,1085495614979235974),(1563,1288112508703596558),(1564,282280554205729115229634494482),(1566,106115489833105),(1568,819734303528837174),(1571,14020088505352482938909),(1574,55012065360216020849647670),(1575,123615100291544634567647238),(1576,11806479192865420779552),(1578,117269494144196338226946082),(1579,37781330205425513064038426),(1580,122407096840658888262115334),(1583,11806208973589042167833),(1585,8633913996085943459883),(1586,29319808829438023770046493),(1587,1085463729074946190),(1590,282280555164973319511150526504),(1593,16174620817),(1596,106114214789265),(1598,7121294492848293650486),(1602,94905289007702009469853725),(1603,309519165923766780676683456544),(1604,528181378281776867204016186337521666637856),(1605,1008893188419747873),(1609,19647258443765338347929626),(1612,8633913992245169840270),(1614,968389382431228047),(1615,968389382431228038),(1617,8892168412026620747834),(1619,7158124910807975280774),(1620,968387731083485319),(1627,968376734960574611),(1628,968361341193633816),(1629,986376289995858059),(1632,309519165923789295375412863002),(1641,96718677547955175890878481),(1643,873798944165191818),(1644,7932924198398517723281),(1645,534850550014494001255939178630),(1647,1049456374814195846),(1649,119311374540934),(1652,1080987069697228864),(1653,16107880560),(1655,13825917006),(1656,15033876576),(1658,16107618416),(1659,304924906046598412903152962284270470168716),(1660,105565330923584),(1661,968376734893449369),(1662,1008919578443644982),(1664,106115020071065),(1665,1080987069696950302),(1668,12987070831177165439005),(1677,837768498281513018),(1678,788217906391621767),(1681,837748702038319162),(1682,927843785403801658),(1683,70425832635282603967086726),(1684,810742502202261534),(1687,1008911879311581248),(1689,58035339139943329654644769),(1692,65289410570967669760229511),(1695,9298172442926029996188),(1696,1008905284121591904),(1697,8264857502583775559738),(1698,837748703112208442),(1699,7158178969948368552070),(1700,1080983771161567322),(1702,968361891486474387),(1707,1080977169931051024),(1708,968370137823658119),(1709,968374537145409671),(1711,7932924197847889485967),(1713,1053921484756230223),(1716,7121163875264222076958),(1717,2957607),(1720,6530908598401405993108),(1723,131956429406352),(1725,123709554942097),(1728,107214665932886),(1729,15101263905),(1732,824246703410520199),(1733,16174678185),(1735,10604142622),(1739,8634058098081557733406),(1740,12765628834750780792858),(1741,14362591262),(1745,9298140884736309698590),(1747,8043694749126906568850),(1748,579422739580835977185191280774),(1752,134704335896755),(1754,118209782390931),(1756,6752183951195412414550),(1758,8302021236950171861131),(1764,7121294485151041167390),(1775,7600878300365559554063),(1777,123709823377553),(1778,106114214731921),(1782,100617059221639),(1783,14362820666),(1784,752189109372567687),(1786,554655172496268449266531500182),(1787,7121154864762405003294),(1790,1135020365459718241),(1791,8892384588107202551974),(1794,720663362091008139),(1797,824246153117778035),(1801,11843372707404541820988),(1802,824246703410618515),(1803,579421832738865784024302960774),(1807,123152886448207),(1811,824246703410593945),(1814,106115020087453),(1815,7158160955549053763722),(1816,58639654547857848767987850),(1817,15570804917),(1818,932341339932188702),(1824,932345739924988042),(1825,1085484071449370769),(1828,824246153117777944),(1830,7637744776267170939016),(1835,87421711687819),(1840,106115489980585),(1843,1085463728873414795),(1844,6899906541816393212043),(1846,13356163207),(1849,702645114417979425),(1861,282280554095039643588122443799),(1864,1053941280395296874),(1866,927840490828922958),(1867,80273610948723),(1869,100617462005907),(1870,12214755382),(1871,14630674522),(1874,12483190842),(1877,96768432914478),(1878,225322920576877649162462814222),(1880,98967590600806),(1883,264946673646399610962649014289),(1884,1085491219953033423),(1887,11806425149670160719904),(1890,37782879876059936313434141),(1896,1085463728873529489),(1897,869298093786661009),(1898,27808651491857247890653210),(1905,837770148085809267),(1907,720663362091032723),(1909,788217906391629969),(1910,1058442681200550027),(1911,842269899086766219),(1913,5387097863744826253409),(1914,1002758937318736161087940681743),(1919,869297544030838929),(1923,7708172341677700124820318760296474),(1924,34458075608699324796076050),(1931,1049438780548047018),(1933,12765583798204147130397),(1938,106114684543129),(1939,27808651491857247890653213),(1942,122406174417886809864421391),(1950,11585037196439035723823),(1953,10551893420373096783894),(1954,132506990272657),(1957,86441553765684210439553055),(1959,824254950418817166),(1964,23878683284360327426474001),(1967,873798942822842502),(1969,15033327712),(1972,9298140877039728304144),(1973,792357796324418850233786949664),(1979,14631485530),(1983,12885614656),(1985,118209782268057),(1988,1753270),(1990,7637672708777528352904),(1993,981886983952621703),(1995,66498483964537087903039633),(1996,37782510941182860168790047),(1997,264946673867810079443064709137),(1998,80273610948695),(2000,14631223386),(2001,118477903405421912725274630),(2002,166029410197518),(2008,8855491110951476633678),(2010,1080977172749623354),(2013,9298212975316300472413),(2022,1491059),(2025,932345738918355079),(2026,9298140883638609731611),(2027,8855491099955487432747),(2030,7600896314764337471503),(2031,15704416362),(2034,1135039055814991951),(2035,129206509232267),(2042,14362869824),(2043,981883686357368922),(2044,86444025976190899132301334),(2045,711654513232846881),(2048,8855247897882786537551),(2050,9297870667660967288857),(2052,810742502202146832),(2053,54408008319310178454085665),(2054,12802864628353636720666),(2055,16107069552),(2060,9298140900131283918875),(2065,12802864578875546091543),(2066,16913186940),(2069,7464550728467797728579036809797680),(2070,7600761203479598972961),(2073,14020088509750529499165),(2074,264946977058585738679398121486),(2077,106114483200145),(2084,132504910127280),(2086,16912449651),(2089,981870487519322139),(2090,7158178974346951868550),(2091,132504104591520),(2092,123314123386405014953541657),(2094,12987070831177367224352),(2097,79172421337167),(2106,118210050842771),(2107,1085468127255666827),(2111,309512515282083774287235506190),(2113,7637740263871517638790),(2115,5792966772361025167496),(2116,8080642278820653785222),(2121,864777996719628321),(2123,58035339135439730027274273),(2124,7416311777693990502540),(2125,7932924206644854997131),(2126,824246153520562329),(2135,15791237168294584082458),(2137,11585361481450796834863),(2139,2170378777931900061016850704842769),(2142,4462655056206179551408873255616652),(2144,120410416078987),(2147,15101255875),(2148,702645114417717281),(2150,41875550224940676663520618621694238746),(2154,9298244509316899504322),(2160,12483739706),(2163,118761685377159),(2170,45640344301230065883283487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac4356815511f1 0x20cc3558ff50bee 0xac421388f1094e 0x395c42d46ad88e2) (w 0x109c0aa46af851e 0x6fc3578d2e8d63 0x129c33881ed00a2 0x1aa435741bf91e2)) (q (w 0x23e40df83c08d5f 0x17dc25383bb0d62 0x33e435682b1084e 0x19cc01a41bf91e2) (w 0x19ce05281f68783 0x137c297845105a1 0x44626e81108d5b 0x77a358c225135d))) (q (q (w 0x80c41946b9966a 0x10c621887eb0f86 0x62e41b818b0fdd 0x1ae20fec01703f9) (w 0x40ec49346bd8312 0x2435480c08d87 0x3060a08191001e 0x80c4b081530fb5)) (q (w 0x24744269005040e 0xa3c72b8a168407 0x3bd40ef46c58d52 0x24ea366c18103c6) (w 0x3a6c771425b84b6 0x1b4e33580c48d9f 0xa6430f46d792f2 0x1cdc36484130822)))) (q (q (q (w 0x1b661128eea8823 0x14463b785110a51 0x33d236dc1f91a99 0x1b76675900f0c96) (w 0x180e2388bdd0c05 0x1b7e0ef80950ac1 0x33d467585450a19 0x604538450da01e)) (q (w 0x1afe0c086be8dc3 0x1d12371c1810e71 0x60435946ef8302 0x1ade0c086b68d67) (w 0x1e721c5c1810715 0x60462c46f38302 0x1be60c08c4e8def 0x185a37ec1811549))) (q (q (w 0x60402546178302 0x1c260c08f2c8097 0x416214ac1810529 0x60409547118302) (w 0x2760c0809c8257 0xd8a16bc18105ad 0x60428c43638302 0x18e60c086388a33)) (q (w 0xdaa1cec1810739 0x2cc3aa41818302 0x1c5e1dd81ec86d7 0x5ea38cc02f18f9) (w 0x3c07b417b83ba 0x1c760178bb281ef 0x425a1aec1dd06b9 0xbc35747279a66))))) (q (q (q (q (w 0xe00187168d5f 0x2362042c02f0109 0x231446d88df190e 0x1f542ea88f28e2f) (w 0x118c1fa4729908e 0xc42b984ad14b2 0x26fc25880b30aba 0x120c00780070a26)) (q (w 0x1e416e43f5818a 0xc426c81630c5e 0x314009800708c2 0x13d216ec483159e) (w 0x211453d80b30a86 0xb7424190c10962 0x23c43e9897d07be 0xfd40f6866b11ae))) (q (q (w 0x1a545b280c5005e 0x16c35a42dd8d22 0x199433a875287eb 0xbc0f981f91696) (w 0x2c433244ad83f2 0xbc00984ad0146 0x3142b48ab0895b 0x20442b483b28ceb)) (q (w 0xbc33a88c50f86 0x13d42ec8d8f018a 0x21c05180b10166 0xfd425682dd018a) (w 0xb7635a802f00c6 0xece24180b30961 0x120c0098acf08c1 0xfd4018862e87eb)))) (q (q (q (w 0x3142d880c5000e 0x1a1c34a82dd0766 0xa46137829085bb 0x2d2c33283790ea5) (w 0x311c468437983f2 0xece4b489611036 0x13aa1fac66f0069 0x21d440242dd85ba)) (q (w 0x23e2101c1f90406 0x201436a820d0d86 0x258410587db040e 0x3c2101c84d0406) (w 0x82e0ee80030cd6 0x13940038bdb1575 0x11ac2798d5b051a 0x1334233810c88c3))) (q (q (w 0x6c480c8870821b 0x12b63628dfc8907 0x213404d846b0219 0x87c6328827095a) (w 0x13d44b0880512a6 0x15142a684cd08ce 0x14bc46f84610a62 0x23e40a683a50a5a)) (q (w 0x40940158931005e 0x1ac1ac410d9cda 0x41dc00883350386 0x4342ff864b1ebe) (w 0x19c44a1891d018a 0x2dfa086c97d09e6 0x19fc33e87491b62 0x64c03143358c26)))))) (q (q (q (q (q (w 0x2df40014461834a 0x82e426897d0416 0x167c08382cb1745 0x15d42878885084a) (w 0x317c639882700c6 0x1cb40a98b7d0a8a 0x1bac00186e51422 0xe6c4b981e10dda)) (q (w 0xe9480c895311be 0x24741228805040a 0xb2e01788f9109a 0x30642ba90f50471) (w 0x254c426800316fa 0xb3461c423988da 0x8e425842cd8532 0xe9446f82cb010e))) (q (q (w 0x21341228805040a 0x43211cc02f11f2 0x15d45ba42cb88d6 0x6c43558b910416) (w 0x25f44a988df1262 0xb2c27a8b491306 0x82e1d2884d08d6 0x8e40da8f9b0fb5)) (q (w 0xbc47c884d0416 0x260c4a983a511be 0x6d616584f508d6 0x209c0318fd5216d) (w 0x82e47c831f11be 0x82c114c2290b41 0x11c4498420b923a 0x209c03182ed1e4e)))) (q (q (q (w 0x378c11986c50aea 0x2d240da820b0fb6 0x11ac4c182cb09ea 0x254c1d288df005e) (w 0xa60148dec836b 0xb046f6814d0831 0xa6235828d0052 0x82e1f182d30d45)) (q (w 0x1aea11ccaff11e5 0x37c484142c18d66 0x213410688f88597 0xb4e3368a02841b) (w 0x10d433883ef1405 0x2aea1f7c741085e 0xe72148c2c90522 0x62446242c9898e))) (q (q (w 0x1adc7d1439d91d2 0x10be01783f4884b 0xcc619983310ef5 0x2b1a199c03702e1) (w 0x3fea192c019064a 0x37da256c96d1ad2 0x50c19244e5840e 0x50e0fc8e731a9a)) (q (w 0x7cc3348a19101d 0x50c055878b01c2 0xbc01a81f909ca 0x402a070c213043a) (w 0x31e44078eff092e 0x654206414383f2 0x353481d85a51a36 0x84c01781431c5a))))) (q (q (q (q (w 0x40020a1c1f918f2 0x40ec74a8e2d008e 0x38401780351c5a 0x11e0a181f918f2) (w 0x7e4070834b2059 0x281c8044047808e 0x3847168d5714aa 0x7e410e80471ce6)) (q (w 0x16cc0fc8207095a 0x11c2d982fe808f 0x3866a68394808f 0x32dc6a1835b10dd) (w 0x1a820a1c78b0776 0xe8401a4047808e 0x7ce07885be832b 0x11e0fc8b11008d))) (q (q (w 0x11a103c1f91621 0x9e2109c1f910ea 0x9a210ecd012076 0x41213cc13d01ee) (w 0x7040b88a530396 0xf411e827902d2 0x11c10e83490c66 0xffc442410583f2)) (q (w 0x208474841cb87f6 0x1b2456b846b0a2e 0x6244a485cf0eca 0x7e420f421d9a36) (w 0xc96017819485ff 0x16ea1a4cb3f008d 0x11ac32a8e910562 0x10bc10e84cd08d2)))) (q (q (q (w 0xc947fb81890af6 0x72c68d82631a82 0xfec6e4816706e6 0xd241eb83f30806) (w 0xbfc19e834309ea 0xbc01a81f9020a 0x8046a041058426 0x3b4c0e5c7ed1a52)) (q (w 0x84c02381f90c66 0x37940e54201820a 0x87620d80348397 0xfc40e54263805e) (w 0x84c082804704c6 0x19bc28741058402 0x11c01780350a9a 0xa74082c1050397))) (q (q (w 0x20da100c0470426 0x3400980170482 0x4f401c800a8483 0x4cc07b82368073) (w 0x84c0828c8b008e 0x3e4c17384f884c7 0xa8c20b429d8072 0x1de412642ff82d2)) (q (w 0xbfc00a80830432 0xa74131823701fe 0x7e40ea81db00aa 0x84c0828c8b008e) (w 0xca40b3424d8402 0x84c0828c8b049a 0xca41a9416783f2 0xffc01c8167046e))))))) (q (q (q (q (q (q (w 0x84c0828c8b049a 0x5a40fc80470402 0x9341ff803904c6 0x414645804703f2) (w 0x8da0b3c2010426 0x936645819f0336 0xffc01c82630689 0x414645804703f2)) (q (w 0x58a14ec2010426 0x5ac01d8027151a 0x4f401c8083039e 0xa740ea81db049a) (w 0x322c02381f902ce 0x80410981050482 0x152c09e8d388077 0x59c131860682cf))) (q (q (w 0x11c0fc84b50b36 0x84c08282411916 0x1194296403b8076 0x11c0fc80410a96) (w 0x98c0b48263020a 0x3e4a020c04703f2 0xec17381d10df6 0x7e4100803907fe)) (q (w 0x10410981051916 0xe41ff841d008e 0x7e464582010082 0xee1098105008e) (w 0x2e0058011046d 0x153433f82790b51 0x14b401382a68083 0x3dc0a7416982e2)))) (q (q (q (w 0x19fc020800b02d2 0x80412081f90a9a 0x322c023803b021e 0x3c92005c213020a) (w 0xee07980151ae2 0x1e2c096805b13b6 0x107a020c13913f2 0x6ba020c0410686)) (q (w 0x21d46bb8a55179a 0x16c02086630012 0x27e409c8ac7025a 0xe4211811c81e7) (w 0x1504096800901e6 0x70455740398272 0x9a44378217167e 0x4b44fc805b0076))) (q (q (w 0x4e451f804110ea 0xd4023800b0072 0x194a01dc1f9005e 0xe401d826b0a9a) (w 0x27e402d802f006a 0x4e451f812d03f2 0x19bc0e580470016 0x439a005c02f006a)) (q (w 0x18ec29740398a9a 0xe40fa403b8a5a 0x2f9a01cc14903f2 0x7e43c58ac703e6) (w 0x10601c81490016 0x14ac2de856d03e1 0xb45f385450292 0xe400581f9014a))))) (q (q (q (q (w 0x1f0c10788108073 0xe40fa4047a192 0x10401cc14903f2 0x35201cc039018a) (w 0x16240fc803721ce 0x168c01c800b03f2 0xde01c800b03f2 0xe400581f90b45)) (q (w 0x17c40e681668083 0x1dea052c00d0b86 0x10409e80a50666 0xe400581f9006e) (w 0xdc2e08b4a806f 0xde01c800b03f2 0xda020d09312b1 0x54c21840378a9a))) (q (q (w 0x1844079c753014b 0xe4006800b006e 0x138c0cd8572806f 0x75c2bc8a268073) (w 0x1544038819f0b32 0xdc0fc80c50072 0x2c3bd8b4b0c22 0x19ac02040f78d32)) (q (w 0x154416e81b9020b 0x47607b800b006e 0x43c25a81cf0d95 0x166c08e80170266) (w 0x1dec5a5861101ee 0x1a1c10140f78016 0x1a1c1068960823b 0x58a07bc00b01ee)))) (q (q (q (w 0x45406d412da132 0x4f603881d303ae 0x17c23f85990259 0x2d2c30881f900e2) (w 0x17e216800b0ef6 0x166c25a803f0431 0x7541c68076825b 0x43c2718103025a)) (q (w 0xdc0fc805f0aa2 0x2c3bd8b4b0c22 0x154202fc699085a 0x47402f819f0336) (w 0xdc0058b4b01ee 0x81406680bc80bf 0x2c0fc885b0e56 0x33203bc597006e))) (q (q (w 0x29402f859703f2 0x17c00580770026 0x1994009840e80ef 0x1caa052c00b0ea6) (w 0x2c03b80a503fe 0xa2a03bc05f006e 0x10c2052c0170016 0x165c0a985bd0a8e)) (q (w 0x17c03b8017014a 0x216a02fc00b03f2 0x1a7c6f18dbd2192 0x291c01b8d830612) (w 0x7c409c860102b6 0x65203bc00b03f2 0x1de01b80772112 0x119c0fc856d0b7d)))))) (q (q (q (q (q (w 0x32e40f8407780ee 0x291c01b87670422 0x32ec86440a583f2 0x2960fc80a513f6) (w 0xdb41078cbb0f85 0x294408885b13f6 0x7e452380370016 0x1e8203bc0770c02)) (q (w 0x216c10f84211972 0x291c01b800b10de 0x29602f807703f2 0xa0c0fc8cbb17cd) (w 0x17c03b800b014a 0x27c1e7886e814b 0xabc191813903de 0x291c01b800b014a))) (q (q (w 0x29602f807703f2 0x69c0cb83cf1571 0x17c5238077014a 0x17e01b800b03f2) (w 0x17c0d780ff06c1 0x23ca03bc00b055e 0x1dc0f840a5837e 0x2c157813903f2)) (q (w 0x1dc04f81f480ef 0x7e415783230272 0xa8c02140778016 0x58a066c0d501b2) (w 0x87207bca3f1642 0x882081c0770d62 0x381400580370db6 0x2c5f3813903f2)))) (q (q (q (w 0x1de10380770206 0x216a081ced109e9 0x6639580190412 0x6f208ec30709e9) (w 0x53e24e812d89da 0x2b8c22880310a49 0x59e05684f482b7 0x3ca0b4c4df0a51)) (q (w 0x1b0437740f38316 0x13dc2fa867e82d7 0x3e3401e803f0022 0x2d2c30881f90146) (w 0x4cc0b440a38ef6 0x3c428780a30aa2 0x2c44308854d006e 0x5b20b4c00b03f2))) (q (q (w 0x5b62a68133021e 0x19c86a8667144d 0x5b42a884850146 0xdc28e85270cb6) (w 0x15340fe877b1696 0x2c0fc8b110c22 0x4fc1fa40a382d2 0x10ec01f821909fe)) (q (w 0xdc0b480a30eb2 0x18442a6877b1696 0x28e00581f91622 0x14a40b180ff1f2d) (w 0x5a6099810f089e 0x2c0fc8b110209 0x3440b1410580ee 0x76c6d382e9022e))))) (q (q (q (q (w 0xfc06d813d0022 0x1c47c680d9007a 0x18440fc85510aae 0x3460fe877b1696) (w 0x36609986ad02d1 0x4f20b4c13f0781 0x119406e80d50202 0x1c40b4852d08ae)) (q (w 0x143c06c855101a2 0xdc051810502aa 0x7f43bd8b4b00be 0x2c44308854d0082) (w 0x17e005807703f2 0x13609f804d17d5 0x17a03bc34109e9 0xfdc0e840a3874a))) (q (q (w 0x120421b40d1822a 0x45c1ba8695027e 0x15440ce82bd03a2 0x9d403e83f90712) (w 0x184402f803703f2 0x28c005877b1696 0x2c2a6861080fb 0xfd409f8c1081ab)) (q (w 0x44051877b01aa 0x18445a5819d01a2 0x1f40fc805f0016 0x5401e823c8147) (w 0x28c2a8819901a2 0x184402f803703f2 0x1f4005877b1696 0x541b481108147)))) (q (q (q (w 0x43c365803d02c6 0x73c10c81990266 0x28c038807f0aa2 0x2d2c3bd81fd00fa) (w 0xdc00581f90c22 0x3cc16f803d80be 0x7c201ec03d0016 0xc8c09c81430e4e)) (q (w 0xdc00581f9055e 0xde103805f007a 0x2f9c070821f048d 0x81c01b8cfb0842) (w 0x7e4005805f007a 0x214c65b89da8017 0x5241128cb70d62 0x1232010ce570042))) (q (q (w 0x8943c58d4d0d62 0x2c52010c0211cae 0x17431a4037805e 0x3c5c17582aa807b) (w 0xadc27a405f8c6e 0x1f613e84f480e3 0x13d2051c12920b9 0xf2c27a40d198ce)) (q (w 0x3664d2894481ab 0x37606c8c5712c1 0xdc4098819b17e9 0x19c402040e189b6) (w 0x23a47a588e481e7 0xbf42db82fa8203 0x4462808878820b 0xd8a05cc0b906d5)))))))) (q (q (q (q (q (q (q (w 0xed436081158e22 0x6041b14117896e 0x4ce3678f5e8253 0x4e612a862310f5) (w 0x13d2070c0e10aa1 0x15f457d413d9bda 0x1eac32184548287 0x1cb4397871f1416)) (q (w 0x175c0ad416987be 0x13a43e9416d8be2 0x1d5a0b8c9590ffa 0x13d20cac4d70d7e) (w 0x3a4166405780ae 0x11541e28c071812 0x1bb43758a110e5a 0x41720ccc18907be))) (q (q (w 0x292c3b4856317a2 0x66e2bd86ed0dd6 0x24320cec51903c1 0x2c10a419f8af6) (w 0x24c404d8482834f 0x1c3c7d28294835f 0x1b8c3c486028373 0x1bb42bb86450f02)) (q (w 0x11c44cd8b2f0b16 0x1d426a84568383 0x26c29884f50a5a 0x11c40c4903515c2) (w 0x284322860280eb 0x1ff20e5ca4b0f02 0x72c37686df0772 0x15dc37186ef0f12)))) (q (q (q (w 0x1f4c0e0811f00ea 0x16c47ef896310e6 0x12fc0c4862b0cd6 0x3a942f384b70972) (w 0x9b203ac6990d0a 0x139c12c8eed1b6a 0x1f4c27a861909aa 0x244425f809b0626)) (q (w 0x21c33585e71812 0x15ec32c81ed02d2 0x3a9482683df1f32 0x143c68d407580ea) (w 0x390c2a741c18c26 0x1acc64441cb8796 0x11343d5872d14d6 0x17cc37686eb0bc6))) (q (q (w 0x9c0e441cd8e96 0x76464f8c9d0a5e 0x283408d807f099a 0x1114298854d095e) (w 0x60c0e6811f05a2 0x4bc81a8175030e 0x11c40e584f51fba 0x11ac2ff88d91946)) (q (w 0x234c46484bf0f82 0x15ec46588d710aa 0xa0403580f111be 0x7aa013c1dd02aa) (w 0x2d240d78f4b0bbe 0x24c44c1810d09ea 0x554235810d92fa 0x40243e281588237))))) (q (q (q (q (w 0xe9c285412f8796 0x18dc6ff82f1147e 0x7b409783410396 0x82c08b412f8bfe) (w 0x28443d58769076e 0xee443b89670ffe 0x41fc81a86ed0dd6 0x4bc27a809b1e96)) (q (w 0x11ac2bd8189097e 0x56474a418383da 0x14420acc8fd0796 0x1af439284cd023e) (w 0x13d415883c50b9e 0x6240c1892b02b2 0x11ac2ff857b07be 0x1ac235842903da))) (q (q (w 0x9c08d8f9903da 0x1d674f802780ea 0xb4208dc4bf025d 0x144c08d4159828a) (w 0x1fd409f81768307 0x5de4a38869022e 0xa1421286f90251 0x78455580e9030a)) (q (w 0x1cb437589a90e96 0x12dc0bb8c0713d6 0xc6418a84110ee6 0x13d404d82b11562) (w 0xe6c289806b0306 0x24844a388691296 0x233c0aa895307be 0x1d4235894d0852)))) (q (q (q (w 0x1d40aa8281004e 0x12f4807402783ba 0x9c094c5e700eb 0x1b1a0c1c46b02ef) (w 0x7744bf84412046 0xf7c2bd84bd0312 0x6167da81551fca 0x266c22a837d1d15)) (q (w 0x1cdc37a86c9180e 0xa843d8832b064e 0x90c1ef8fb115be 0x24ac49689251262) (w 0x3ed41cd818502aa 0x5de0bb80270306 0x60e1e68f4f03d1 0x9e01381771a91))) (q (q (w 0x12ec37740f981f2 0xab44ff86c1065e 0xed41db85810afe 0x21b411d86c70d72) (w 0x5de1ef894512aa 0x5dc0cc8b97025d 0xe6c17983b90fee 0x3644a2895511a2)) (q (w 0x4be289862b12b6 0x2b6c15881990d79 0x25841ef812f09ea 0xe6c0ee806b02aa) (w 0x2514491895511a2 0x256423b895b0852 0x11541958c6c825f 0x1bb41568a1113fe)))))) (q (q (q (q (q (w 0x266c11d86b90b16 0x6520bbc3df0736 0x1d8c04c80a101d6 0x66485789d5012a) (w 0x18a42bf8177023e 0xe6c0aa896107be 0x248c289895510da 0x257423b84d1128a)) (q (w 0x3e44ad8f63025e 0x9c468895901b2 0x11ac04acfcd004f 0x282c29884a28133) (w 0x11c42bd8b4715c2 0x62458a8cef021a 0x28547d0815521c2 0x33c40138099012a))) (q (q (w 0x29ec0ce4027804e 0x7744b18873103e 0x399c1a0803c812b 0x12fc33587d30e82) (w 0x136429f873e807b 0x2542c6881e8133 0x3662a48c028143 0x9c38a84d50079)) (q (w 0xebc3d380d6807b 0x147c19a40f98b26 0x126c0a6826d126e 0x18d46c580f91d62) (w 0x1f4c189807f1c86 0x2847ac8ab1096a 0x3f7c4be82b107be 0x58c34887150cd6)))) (q (q (q (w 0x13d404d80d90132 0x9c3438ea5007a 0x10242f380750b62 0x5f406f8636807b) (w 0x1d62ba84b50bde 0xf6013803d0189 0x1fe01380c51ec6 0x9e03f84eb004d)) (q (w 0x2eb42c186410d19 0x37e34181ec8133 0x2a6207cc7190929 0x2c117410d89da) (w 0xf5c61e412f806a 0x433426583930f7e 0xac4461857b0c1a 0x22cc45a84f5006e))) (q (q (w 0xbc45f85050a0e 0x53620d82e302aa 0x398440680f903c9 0x53446183d707ca) (w 0x22c67740f9805e 0x3e41c984bd0552 0x141c0cd89d5010e 0x534350857b1f12)) (q (w 0x230c30685051166 0x22e01788bf006e 0x1eac3b4838b20b9 0x1bb437584c70986) (w 0x1834045811f03be 0x1a8401b88c30af6 0x141c45988bf116e 0xbc45d866b0a0a))))) (q (q (q (q (w 0xbc45d866b02aa 0x22e017812f0836 0x11aa07cc0c50a0d 0x22e045814d85c6) (w 0x17e017833f00bd 0x22a056c0ad0359 0x13ac2834085810a 0x5aa0bbc41b005e)) (q (w 0x13c41f084c50992 0x1cc59883170636 0x1efc5918eb70746 0x214445b84f50562) (w 0x1a045a3416b8af6 0x18d4258860b08da 0x1bf20c2c0871bbe 0x2d1c55580ef08e6))) (q (q (w 0x2844525870b078e 0x1bb437882d507c2 0x275475680731662 0x15ec0b5834f030a) (w 0x13ac08c88b31186 0x106c45d88b702ee 0xdc04284f50562 0x53404581dd005e)) (q (w 0xbc097802f19e2 0x21401790e0810b 0x22e3418f88810b 0x32a02fc14d00bd) (w 0x5ae042802f0836 0x21401781570b81 0xdec08f888a82ef 0x1a943d486ed1416)))) (q (q (q (w 0x19542c183e517c2 0x5545bd880d09e6 0x438458a81571f42 0x3f3420d8cf51f12) (w 0x5ec0a68085005e 0xbc097850502d6 0x176c2558b52825f 0x2c442e085bf0222)) (q (w 0x23c0ab83548223 0x106c45e88b3115e 0x4641f284f2811f 0x20343df8c6307da) (w 0x17c27a841b114e 0x5ac097802f029a 0x23c04281770492 0x5ec0bb81f90492))) (q (q (w 0x214017850502d6 0xb2c64c405f829a 0x1a650080bb00d2 0x21637982650c2d) (w 0x23e50089bf00d1 0x28042ce806100d1 0x20340bf90cc825f 0x2dc329869682d7)) (q (w 0x5de017805f105e 0x20343b986c91909 0x1a5c29882a520ba 0x2dc45988a702ee) (w 0x4ec017805f105e 0xb8c7c481551186 0x53401b812f09ea 0xbc02f882f116a))))))) (q (q (q (q (q (q (w 0x309205bc41b0a0a 0x5de08c813b805e 0x318c31e84491019 0x415c7c484f519fa) (w 0x5dc46184eb1166 0x22bc0a680370276 0x2dc20d882f114e 0x10ca01bc05f005e)) (q (w 0x13d419f802f1586 0x25da05bc2a90562 0x4ee4a590531b32 0x4420bbc3fd11f9) (w 0x17bc39941118cba 0x61675c864d0b72 0x13d20c3c28909e9 0xa3427a41958576))) (q (q (w 0x2d605a84f48337 0xd420cec33b09e9 0xc4427a41ad85e6 0x72615f84f4835f) (w 0x13d2057c0af09e9 0xc1427a40a98152 0x73618184f48397 0x13d2059c0b309e9)) (q (w 0x29a427a40bb8176 0x7461798a72839f 0x13d20e9c77509e9 0xbcc2ae41d595aa) (w 0x76665484f483af 0x164a0edcca709e9 0x2c2c27a41dd85e6 0x7ae68e84f483cb)))) (q (q (q (w 0x13d20f7c99f09e9 0x290427a41f19c6a 0x7fe71784f483e7 0x13d2100ce3109e9) (w 0xbcc61942039c82 0x81e72684f4840b 0x13d2104c9dd09e9 0xc0427a420d8ea2)) (q (w 0x846179862e841f 0x13d2109cfe709e9 0x1e7c27a42158dfe 0x86684d84f4842f) (w 0x2d5a10ed07709e9 0xbcc3d3422585e6 0x8de6fa84f4845f 0x13d211dc2f31825))) (q (q (w 0x7a427a423d84b2 0x32606484f483d3 0x13d2120c62709e9 0xb6c27a42479372) (w 0x93677784f48493 0x29a12ac59d09e9 0x98427a40a785e6 0x9866ac84f484b3)) (q (w 0x13d2131cd4709e9 0x97427a40fb81f6 0x99619c84f484bb 0x13d20e1c1c309e9) (w 0x420c27a41fb83f6 0x7160e284f484d3 0x13d2135c68f09e9 0x326427a426d868e))))) (q (q (q (q (w 0x30617980c084eb 0x13d213cc6d909e9 0xbcc19a427d86f2 0xa1614884f48507) (w 0x13d2144c33109e9 0x15ac27a40298052 0x46e08d84f48517 0x13d2056c0ad09e9)) (q (w 0x60c27a40b98172 0xa3630c84f48307 0x13d2047c08f09e9 0x4bc27a406980d2) (w 0xa4626a84f4825f 0x8a14acf4509e9 0x17bc0b140238016 0xa8e7e6846a853b))) (q (q (w 0xa9620d802f117a 0x3422153c02f070d 0x1dbc0838f1b0456 0x11bc39286e70ec6) (w 0x3f3405b818d078a 0xf9411687e7116e 0x89c406817f0b1a 0xa94461871d117e)) (q (w 0x20bc45a8035006e 0x106c01788a700be 0x106c15385051166 0x22b42904037805e) (w 0xdc02f882f046a 0x18a2083c41b005e 0x314459817f0b06 0x229c1f2866b115e)))) (q (q (q (w 0x41c46180cb101a 0x22ec0a688bd117e 0x63601b802f0836 0x4bc459858302d5) (w 0x41c461818d0cba 0x32c40688ad114e 0x17c20d882f046a 0x41e0a68037005e)) (q (w 0x230c05b84491165 0x44408c865d115e 0x229c0a688bd020e 0x8d4065880d115a) (w 0xbc02f841b105e 0x2f3c04c4037806e 0x26601b8ce880bf 0x58a05bcee70645))) (q (q (w 0x41e28e84af1346 0x2df2088c23f0b41 0x4662a2851d0cb6 0x5360fc856716e9) (w 0x187423d820f0c69 0x1dbc3d4824a82d7 0x19fa0c6c7250e3e 0x83e291810d053a)) (q (w 0x2b2113c6170715 0x3b9c3a040ad80ee 0x5820f5c22303d6 0x5cc2dc422381b2) (w 0x68e0d181f282e7 0x62115c14d04f9 0x4c00b842d03de 0xb1200cc22b001a)))))) (q (q (q (q (q (w 0x2dc5f3422b8abe 0x2a605481f904da 0x9205bc2570271 0x7aa012c60d07d2) (w 0xe641ac40fb81f6 0x7ae29e90d48273 0x9a2116c4790961 0x9ac0f98191027a)) (q (w 0x6541898eaa8323 0x5a400a80871812 0xf7c2bd8db50cb2 0x25f4422894b0e82) (w 0xa0433588d711e2 0xac342828d006e 0x3d8c7e682130d22 0x3f341098202832b))) (q (q (w 0xa140ea4203832a 0x9441e9820683ab 0x10fc293808317b2 0x147408383b90086) (w 0x97c146802b006e 0x26ca041c4050d0e 0x15f404a8087042e 0x3ac4041824f103e)) (q (w 0x23c44888959108a 0x16c4335823111ae 0xdc12f82c5201e 0x12ba041cfcd051a) (w 0xb740ed8a37045a 0x25627389110056 0x256404a81671369 0x80c04185b10cd6)))) (q (q (q (w 0x20410340839f9a 0x644021825307a6 0x41c1dc851d03ea 0x79401580370296) (w 0xa3405d825f03d2 0x76a021c4190d0e 0x2ec16e82010346 0x10c273809583ca)) (q (w 0x80c7e6802b0106 0x11aa041c1550087 0x3bc4a441918086 0x1b24505809d08aa) (w 0x1ec43d482b5003a 0x66456f839313aa 0x141c0cf857b0112 0x22f4275860d1166))) (q (q (w 0x214402184a70322 0x20bc45a88bf116e 0x229c04188c307be 0x221c20d80371152) (w 0x7620d88bf116a 0x902041c2651a89 0x20c468409d8386 0x11743bb408391b6)) (q (w 0x1d0c1508adf091e 0x15ec0c4838f176e 0x1cbc50587ab151e 0x274460483df0e5a) (w 0x11425380370e42 0x17ec150419f8f2a 0x17e42bd838f18ae 0x23d44bf894f130e))))) (q (q (q (q (w 0x67e3ca8037033e 0x25144b083df13fd 0x1e54041819f11d6 0x76c04e831304ca) (w 0x10ac0aa80370c96 0x10a401580c509fa 0xa0400e80430322 0x20e0218155018a)) (q (w 0xa020c8cef310dd 0x64405c419f8c96 0x3140cf80b302ce 0x7401581550106) (w 0x10443d8401d8086 0x15ec15086a3064e 0xaa446183df0c1a 0x22cc12a815515ba))) (q (q (w 0x22dc45f88b5018a 0x106c01b88a9114e 0x9a2041c01d0086 0x2ec32589df137e) (w 0x42f20c8c02b0173 0x6f412984ed0b56 0x6bc0188137074e 0x11f40f980db04ca)) (q (w 0x85404e806500b2 0x12c4106800f137e 0x11ac21484fd0322 0x20c0158155012a) (w 0xdc021801d0176 0x760b48c08801f 0x15440b38b2d0305 0x10e015877b0c22)))) (q (q (q (w 0x10c054824903e9 0xd40fc80370426 0x23a021c41b001e 0xc3c259405983f2) (w 0x13f40f482891d56 0x59c24f81a7018a 0x10c02c84290ef6 0xd4015800b006e)) (q (w 0x1592007c41b001e 0x16c42a2851d14de 0x1a1434882131d2e 0x11ac00782a30052) (w 0x1efc23681ee8053 0x2242758fa11226 0x5e40aa88c30c1a 0x22f47e680cb101a))) (q (q (w 0xdc45488a7117e 0x10e20d800f0052 0x160c196860d0541 0x55445987bf1186) (w 0x20bc09780c50466 0x22f44068fcd0086 0x22a445388bf0196 0xa4007841b006e)) (q (w 0x19622182768087 0x19421d8c1914b1 0x97c0f484b30962 0x10ac0148057001e) (w 0x5142718b3880cb 0x169c2b785b88107 0xa403284e70962 0x5ca032c00f051a))))))))) (q (q (q (q (q (q (q (q (w 0x23e86385450a3a 0x4be34380a98b62 0x2cc74b4173801e 0x20e04185b08307) (w 0x1940b984e70306 0xa40218057001e 0x58c4ca81aa80cb 0x186c0ad81db0b72)) (q (w 0xa402b85450c96 0x10ac007804300ca 0x60e70b84b282e7 0x3140aa81730501) (w 0x192c7af417380ca 0x6460598057218e 0xa406281730502 0x3c021806502aa))) (q (q (w 0x11f466f844682e7 0x25405c84b1041a 0x1940b980bb03ca 0xa4007804300ae) (w 0x10c02c80188087 0x3e00780370052 0x55446180f90111 0x3c05687bf1f9a)) (q (w 0x22f445380371152 0x752014c2a30836 0x2ec7c481d9132a 0x106c014882f04aa) (w 0x11b41cf40298546 0x10e06584b1101a 0x3642578c0d02c5 0x12bc537816280b3)))) (q (q (q (w 0x14240b1406581b2 0x337c0be867b0cfe 0x8f402c84b10c0a 0x2260b5802b0856) (w 0x16e40af839102c5 0xf24221869b1806 0xa340448167032a 0x3c253803702d6)) (q (w 0x15c22940ad8052 0x11f46da8a3a8173 0x4e4258853503d2 0x2e428d853f0966) (w 0xbba05cc057001e 0x2b400783770d0e 0x29440e6813281f3 0x15c05c80b301f2))) (q (q (w 0xddc014828d015a 0x3a5a07cc409001e 0x3e427382dd00ae 0x16c2099c029015a) (w 0x36d400a416b80ca 0x5ac21f81eb0272 0x3e4273828d0266 0xf24014800f015a)) (q (w 0x2e41de40ad894e 0xa3404a808909ce 0x2b405d81e50056 0x226014800f094e) (w 0x87400883990139 0x192c0ed409d801e 0x1ae2056c42b0306 0x15ec52587ab1e0e))))) (q (q (q (q (w 0x1bb40cc83df0312 0x21bc42d8a1710d6 0x7c40fd85cb10ae 0x55420d80370ee2) (w 0x3e6250812c8173 0x3e409c80d50029 0x3142ff801706e2 0x64400140d588d6)) (q (w 0x2b406a88570172 0x11ac06285ff013a 0x3c04481550056 0x19440b140b98052) (w 0x7cc23e85330062 0x2b404e89bf0962 0x11ac02b8429012a 0x2e40f280bb001e))) (q (q (w 0x69c014c0290112 0x6406a85508063 0x3142ff809d00d2 0xd4018802b08d6) (w 0xdc007802903f2 0xa3c5ce400f8836 0x75a00cc1470ce6 0x52c4ef83ab01fa)) (q (w 0xc601b82388053 0x2f9c4378e571035 0x1a616b85b480af 0x192c0a585cd0d2d) (w 0x21bc0a086788113 0xaba04ac1f91fa6 0x1b405586af1136 0x4dc44e406d83f2)))) (q (q (q (w 0x2760fc8323055e 0x2b62bd818d0789 0x3141ef88b30a0e 0x22a474e81551186) (w 0x318c01a88a7006e 0x2e620d82a3001e 0x2ee20d8e9d08d5 0x24c09083b50581)) (q (w 0x124c18a8319012e 0x318c6498b310d72 0x1efc12287e70176 0x20341ee81790baa) (w 0x20bc05c88b50196 0x229c42888b7006a 0x3c20d80371152 0x2ee01b84268173))) (q (q (w 0x72065c2110a51 0xc844a5897d0af6 0x3c348900f0cd6 0x2ec3428d8f1ec6) (w 0x2a400ec46b1d4a 0x4642d840a98d22 0x7434880a901ab 0x2d6c0b1401d88d6)) (q (w 0x43c2a9803f02de 0x12142a88131210e 0x2d2c00581f90056 0xfe308877b03fa) (w 0x2a600e80b9006e 0x2a41c083c90299 0x762538037003a 0xa7a054c04b12f9)))))) (q (q (q (q (q (w 0x8ac07ccfdf0cd6 0x1b5c00e800f0176 0x1acc1648b4c821f 0x2e1c09081810c92) (w 0x1cb4375871f1336 0x28441af8b86825b 0xa6c13387070e12 0xf6c09689c9076e)) (q (w 0x324c04b809307b2 0x26ac75687fd0916 0x21cc4b189591296 0xc84158804f020e) (w 0x403c7ef85b10cd6 0x3c00e80b90836 0x363c08780bb1d4a 0x2ec07c900e809f))) (q (q (w 0x13a049c01d001e 0x314027c0930812 0x3e602781548127 0xbdc384831d04cd) (w 0x12a2083c6fd1556 0x3ac0748949141e 0x43e01b88e9118a 0x1bb40778a110951)) (q (w 0x231408781df0ebe 0x3be01b88e9073a 0x16d4263846f0a29 0x292c3b78563168e) (w 0x3bc08387070e1a 0x15ec1c983e307c2 0x11407c88f90c1a 0x19c40f6864b10b6)))) (q (q (q (w 0xc4475839d11d2 0x23b447a88f111e6 0xac01b88c510b2 0x740278093001e) (w 0x17843bf410f8172 0x4b619086230bba 0x1eac098c38b0b69 0x1e4c26384c30ede)) (q (w 0x158a099c62d0f32 0x1bac50586cd01d6 0x25e04b86f70e12 0x1da43d484c30261) (w 0x26a404b810481d7 0x17ac2f4826701d6 0xfa41f381330bba 0x237c306857b0e2e))) (q (q (w 0x2344467832102aa 0x234c46c88db11ae 0x25e007803710aa 0x131c2618a0b0eed) (w 0x1140c4872d0e86 0x3eec4a68c0907be 0x3ae4ad89830ee2 0x292c2bb84d31291)) (q (w 0x77c26386ed0dde 0x1b047c188050242 0x41c307827b04fe 0x220c022812d0c46) (w 0x742082c2b112e6 0x3a41d687130526 0xf1c4cd8357023e 0x1c1c3868a11144a))))) (q (q (q (q (w 0x324c1ec83db020a 0x106c80c897312a6 0x3c15883210056 0x17443a1894681d3) (w 0x424074804b07be 0x3c190802b006e 0x258c05440e98c96 0x3ac15880dd01d2)) (q (w 0xc8407c82810c96 0x25c015800f094e 0x740278093021e 0xf7c05640a98172) (w 0x17e40aa8987015b 0x2a44ae8fd7129e 0x3c049810f012e 0x2132049c04f003a))) (q (q (w 0x20fc423804b02aa 0x20c442088331092 0x7401b804f0126 0xe0c012404f801e) (w 0x24e084886e804b 0x3a5a04bc12f009d 0x2e401582dd0106 0x25c02780d5009e)) (q (w 0xe4a04bc0c50107 0x16e42ba816d00c6 0xe7430682810a8a 0x23d4479803111f2) (w 0x3c01b88c511c6 0x74027808302aa 0x2eac5a44031812e 0x1c5c75f8c930e5e)))) (q (q (q (w 0x5b432a806302f6 0x431c2dc867d0aea 0x3c19080370a8a 0x13c04181550502) (w 0x2a60188097003a 0x208c3d486552065 0x54c38f867d0aea 0x15143eb83c50b72)) (q (w 0x261c6758f9b07be 0x3f5c4bf85f9129e 0xc4054891511b6 0x20c0aa800f012e) (w 0x17b2018c01d009e 0x7c2ee82871ad6 0x2ac4382829708be 0x21343a683df05ca))) (q (q (w 0xc84158808302aa 0x20c44198849108e 0x7420d80370062 0x3cc011401d801e) (w 0x184416e80e0803f 0x7e01b801e8063 0x27dc0c5404f803a 0xd74027814d0107)) (q (w 0x740fc80b9006e 0x2a60a68380812f 0x7404b8837009e 0x1a14826401d806e) (w 0x63417a8c08809f 0x252c2bd865902d2 0xf7c33589ab12b2 0x1a44752804f0176))))))) (q (q (q (q (q (q (w 0xd94089404f801e 0x1d0475883d714be 0x19c7218c930cee 0x1f4c189863118e6) (w 0x14fc7cd8a510c42 0x23c44a582b10a36 0x19ac7ef85b11356 0xdc1bb8ea50d0e)) (q (w 0x3c54880b90056 0xe204bc04f003a 0x12c404380a100ea 0x23c43a0806508f2) (w 0x16c446b897d12b2 0xac01b82dd0cd6 0x25c00e8a910172 0x252c15880ac8073))) (q (q (w 0x235c4be89ab12b2 0xe405d866b1fbe 0xe6007804f012e 0x13b433e404f88d6) (w 0x33da03ad0d5095e 0x1ec06d85ad0772 0x417429881c106b2 0x12c431c80530ee6)) (q (w 0x19c23e89bf0f82 0x192c42b8075087e 0x234446f88cf0502 0xdc42a88d3118a) (w 0x55406285ff0056 0x13c01c800f1522 0x1f6a029c0b9003a 0x285c4c18f9b00ce)))) (q (q (q (w 0x1ca03dc8f912a6 0x1f0c04683a31e12 0x216c2bd806701de 0x23b4475839d11d2) (w 0x1d403d848b0a26 0x31402980030c96 0xe40aa804f1522 0x3c05c802b003a)) (q (w 0x2345584073806e 0x19c1ac87cb0626 0x25344358ff70562 0x19c394408d887e) (w 0x412425840978ee2 0x2cc462b80870626 0x2861ef80970562 0x9bc0ae840719ed))) (q (q (w 0x21ac046807900ce 0x2840ba818902f6 0x1d403d807307be 0x17fc02980030c96) (w 0xdc0aa804f018a 0x3c54880b90056 0x363c01cc039003a 0x2ac2029c46b009f)) (q (w 0x1ee4258831f010e 0x1d4395806708fa 0x21341ef8d9b0c96 0x211c158804f02aa) (w 0x2a4405c802b00a6 0x20cc418801d001e 0x193201cc039006e 0x2a44027ceb91806))))) (q (q (q (q (w 0x12cc067893280a7 0x179404782c319c6 0x207a039ca9106ee 0x151406c805f02be) (w 0x19ac2d8894b12fa 0x2a4401580731d4a 0x2e400e803900a6 0x150c3e04053801e)) (q (w 0x215c031817b00ce 0x192c03a815b02be 0xdc46282810a8a 0x11ac0c280b90056) (w 0x2a4402981550072 0x25a039c01d001e 0x5ec2588313059e 0x57c60c885f00c6))) (q (q (w 0x192c5be807502b6 0x61403980030a8a 0xac01b815508d6 0xe40078a910172) (w 0x366a029c053003a 0x1601c8053000a 0x19c72180150aa1 0xc4107810d0bfe)) (q (w 0xac020803f0cd6 0x31cc3088b4b1522 0x7405c80370ef6 0x2a4400280a9000a) (w 0x2ac4da4005806e 0x19ac2d889590052 0x3f340158005001e 0x230a018c46b003b)))) (q (q (q (w 0x22fc45e804b02aa 0x22a445388b7116a 0x74007841b006e 0x330440840398062) (w 0x1f0c5af86af02ea 0x132c325814b0d2e 0x23c447c867103da 0x231447a88f311d6)) (q (w 0x14007841b006e 0xc401c81550056 0x15ec38b403f803a 0x7b44ef88cf08c2) (w 0x215c33880b105ba 0xdc46b88d111be 0x5540158005001e 0x10600e80310072))) (q (q (w 0xecc4b580691045 0x2dc7b58ebf0826 0x1c7c385872d0f52 0xf0c373876f0e46) (w 0x11841ab90af1506 0x277c1d581750326 0x14058803f0296 0x554020809305ba)) (q (w 0xe40158031003a 0x321a025c037001e 0x3ddc33883df024a 0x7b467589e7204a) (w 0x10404982dd0096 0x554015800f006e 0xfc00e80310072 0x1400e803909f6)))))) (q (q (q (q (q (w 0x53c51090d4803b 0x6347e68f3d06ae 0x2c416e88b30af6 0x230c1ef88bd115a) (w 0xc540c6861e8063 0x28c5db857b0532 0x194c06285311166 0xe5c01888531f9a)) (q (w 0x3e2446183df116e 0x22d41518c63070e 0x106c01b88a9114e 0xc600e8005001e) (w 0xcdc31a823b0b91 0x2ac032847b0c3a 0x52c6c0802903ae 0xac00780370a26))) (q (q (w 0x11ac20c800508d6 0x6b201cc031003a 0x294412985c5017e 0x2ac58780f501fa) (w 0x75c1d5821101ee 0x52c1dc853f0052 0xef4015800f006e 0xfe0028155094e)) (q (w 0x1d1c020c22519ad 0x3c01f8a910586 0x129c1de89ed0056 0x7401880050d0e) (w 0x22342cd8252807f 0x84405588a500ca 0xa48448bb91b02 0xdc289814b0772)))) (q (q (q (w 0xb74002802b001e 0x7401884e70b62 0x222014c039007e 0x1d1c3a040398056) (w 0x7b4299802b0ce2 0x7401880290072 0x1427d841b000a 0x32a00ec0290062)) (q (w 0xac2d885450296 0x74002800f1f9a 0x3e22018c46b0053 0x22f4190813516f6) (w 0xdc45488a7117e 0xa400e800f0836 0x13845bd403f8062 0x12e0a58b390756))) (q (q (w 0x117c248858f0001 0xb941508705103e 0xf7c15882290642 0x235c48888f10c1a) (w 0x279c6758671204a 0xfc0aa804b03da 0x106c01b80290062 0xc600e8005001e)) (q (w 0x214c46180b10085 0xe5c32983bd1166 0x229c7c48157018a 0x129c20d80371152) (w 0xa4018801d000a 0x1d1c0208bbc803b 0x11ac06285330072 0xf24014801d0056))))) (q (q (q (q (w 0x3c253841b0062 0xdbc615400f800a 0x2b341108095113a 0x27403681b31c2a) (w 0x432200ec1f91fa6 0x7e411482ed13ee 0xc60d3800e8053 0xdc0078f7f0045)) (q (w 0xa606280288073 0x1f8c724855919b5 0x10b43cb834d0436 0xa421a8013002e) (w 0x3f4c01881550072 0x106c01a801d03f2 0x160078037000a 0xdc4548027105d))) (q (q (w 0x262007c0050836 0x1fc681401d800a 0x3e00e800f000a 0xa6002841b1829) (w 0xc600284bd0bcd 0x52c38a908904b9 0xfe09b82468073 0x52c1d7803909fd)) (q (w 0x232a01cc0050522 0x232a020c0050896 0x14a425e84cd164a 0x28d439685311416) (w 0xdc54180631d7e 0x35da021c321000a 0x10e021804b8d62 0xc67b18031201d)))) (q (q (q (w 0x36e426689970431 0x14e0a58513193e 0x227a033c0051a49 0x2a0c857876300a6) (w 0x864135846102ea 0x144c00280371b72 0x1c0ff40538296 0x3140aa806700a6)) (q (w 0xa42898d810c96 0x1fe2029c00f0062 0x19e00281ed0ce2 0x554021405380a6) (w 0xa40a5801d018a 0x140298031001e 0x146bb401d80ce 0x327c3b18be48053))) (q (q (w 0x277c0bf8b9d215e 0xa43588d5f1046 0x52c36e894f0af6 0x3c0aa898707be) (w 0x14018841b117e 0xdc00e88f511b6 0x746758031018a 0x7423b8958803b)) (q (w 0x244c025881a8053 0x11ac4ad896909a2 0x3144a2815512c2 0x3c00288d10052) (w 0xc420d801d116a 0x1c7c85983a8801f 0x3afc382872d04f6 0x19fa00ec2b10642)))))))) (q (q (q (q (q (q (w 0x1f4a014c54505c2 0x42c0db403182a6 0xdfc22d86ef00de 0xf0c36885f50c8e) (w 0x1e0413386c10cfe 0xed41db86e51422 0x1ae45e086ed055a 0x29ec52f881f1ff2)) (q (w 0x102c2a280c302a6 0x235c01b88f1108a 0x3c002896310e6 0x25dc0228043a0c6) (w 0x1a4433589290e82 0x13405e8029023e 0x15141468037146e 0x3c0028fcd0522))) (q (q (w 0xa6014800e8097 0xf7c40f84cf0061 0x10c4bb403180be 0x114018897d0d0a) (w 0x51409f8741017a 0x252c4d58029023e 0x211447888d71252 0xa44205804b0cd6)) (q (w 0x147e6828d006e 0xa680785b1001e 0x418a021c1470279 0x24a42d8814b0412) (w 0x3c20d866b1176 0xa68078029000a 0x143414045818a 0x12e0228029001e)))) (q (q (q (w 0x554001404d88ee 0x13446b804b00a7 0x392025c029008a 0x22c007404d8982) (w 0x17e0228029000a 0x34fc06989e30239 0x8cc01f805500c2 0x2ee2030c0af04b2)) (q (w 0x7fc025406784c2 0x19c406f406980be 0x1be00288d700db 0x33aa030c26500c1) (w 0x40943388929009a 0x18434181ed13ce 0x554037842909fa 0x11ac0258229000a))) (q (q (w 0x3c014804500be 0x19c4026892880c3 0x7b44f390250412 0x1a40ac81410a1a) (w 0x8a40aa806f00c2 0x11ac022804b000a 0xa6007802900be 0x34009801707dd)) (q (w 0x3c0028029008b 0x106c36988ba8053 0x106c45d866b0116 0x2df2025c005001e) (w 0x19ac2d888f10b22 0x314014800f006e 0x23140808832809b 0x1b202fc005006e))))) (q (q (q (q (w 0x3c01b88f10cd6 0xbe2030c04d000a 0x19fc277874908c6 0x1514018897d1346) (w 0x179c46b894b1356 0x14335900f0b62 0x1bc0074031801e 0x26c4f84069809a)) (q (w 0x5c41ee8929024e 0xc5e186710642 0x1a0c08881ed19d6 0x3c2d980050186) (w 0x18401880690052 0x3c41854003809a 0x1340308031000a 0xc403480530006))) (q (q (w 0x1a0a001c061009a 0xc4228d9b0cd6 0x114002800f009a 0xeba001c00f000a) (w 0x14401d84ff0066 0x25da018c0050296 0x235c52f801d08d6 0x16c4675867111e2)) (q (w 0x4445878cd903da 0xc01480370466 0x1a0a00ec00f0096 0x7b42a2814b0cc2) (w 0xa6002866b0ce2 0x418a018c0310b61 0xc0148929003a 0x25e4002800f0096)))) (q (q (q (w 0xc025800f0052 0xe0078005008a 0x3e01b815500c5 0x35ec2aa85d31bc5) (w 0x5541ef891c803b 0x1360d380028097 0x9ca00fc01f0005 0x7e401b801f0b42)) (q (w 0x16c7af401f8006 0x14e713889b161e 0x1aa4357821f00ad 0x14c21082af0366) (w 0x182202bc1f91b12 0x4dc44d81ff03ba 0x2f9c70a909d0326 0x7e401b80570646))) (q (q (w 0x19ea02bc41b006a 0x34fc066405b9a4e 0xd6c02a805b0932 0x745878f5f013e) (w 0x1346c480530b42 0x7c02b841b006a 0x15a00ec00303f2 0xc0fc801f0b42)) (q (w 0x432402387ea809b 0x15c00e89f7009a 0xc0fc8037003e 0xdc04181fc803b) (w 0x7e00e800303f2 0x28441e1866d0095 0x9ec1ab82fb0e0e 0xebc1d58175010e)))))) (w 0xfc713889b0572 0x238c00b8013026e 0x7f 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,16107651104),(2,1695930),(5,1761313),(7,102265051299901),(8,98967590600843),(10,98967590600851),(12,8043618186284040855687),(13,70428231022799047699742834),(14,16107716794),(15,16107651230),(16,118208171581585),(17,704545),(18,61147023387113378019977310188389924898),(19,8265069188804061167647),(20,1013412183021969511),(21,13893034119),(23,1581239),(24,981886985630376051),(26,12214255649),(27,1581242),(28,64986625817327890875703342),(29,8043748798918967836787),(30,554659404142573524039743307807),(31,32403827073035642800739206651450155067),(32,1053944572620955691),(33,100615985356846),(34,15101182147),(36,12550856870),(39,1085491219952951490),(40,118211325911187),(43,1008912981642436641),(44,1085485721388073141),(46,1941675),(47,86446239720618519760855072),(49,1135012671697158205),(50,8892299029611095187603),(51,64986515028774308782620718),(53,118211795861618),(56,102815948431406),(59,132503030603822),(62,8892172917275247042606),(66,289712427711199624407951179848),(69,1013429776751706226),(72,842268247806033966),(81,309514329630174497402702463008),(82,70729244407051112283594799),(83,7969961806132596097071),(89,113809051181102),(90,87420772081710),(96,7600882804521855770671),(98,1794162),(100,1085462628623540270),(104,1085462629361762350),(113,15975704609030874193934),(121,1008911880251170849),(125,716158662683181102),(129,1085460979356147758),(136,123708078530705),(138,8276094665860160089348510792810521),(139,3925101312742167678799194081404364583195639833),(140,76171182086306795947155571),(141,2687558338273491058117123703806765131371241518),(148,131955220701281),(149,1022662088029581465168818470943),(156,1085484071449370670),(157,856725237389413639797416255547),(161,29319808766378283138105373),(168,8043744288722807308320),(170,2072690),(172,968387181864444018),(174,132505580937369),(175,1013428676837523613),(176,123709488218312),(178,121509928083591),(179,113809185431598),(187,113262785069169),(193,70730204191756073326166150),(195,100616656707630),(198,779940007260735261845670551584),(199,94907429023678139915001903),(205,100616522227758),(206,132503030800430),(211,942113),(215,93469629595694),(216,9298212975317508284491),(218,76171218979794941218095218),(220,1072086299564922611997035716622),(223,58032387354604975325405231),(226,118210050646062),(227,5111746643766496111482519551737903),(228,102815813951534),(229,94019452526638),(230,97317987409966),(231,932347939015188526),(232,92370185011247),(233,963884133133672494),(235,56221802796031451767660591),(238,56221802796031452371640367),(244,810742502202130478),(246,14362820694),(254,1008913531800895521),(255,7158160946752088260654),(258,1085495614509203503),(261,114859537981668596111482906),(270,1085468126852767790),(273,132506252402894),(275,4237311747848049698407693203666397393345642540),(276,123708078547101),(279,11208302639),(283,554655171905959127009297874990),(288,70729023460508926341382190),(289,9298140911124588765262),(294,842269897073451054),(301,1008923974476546137),(305,7158178967747667476526),(309,716158662482157614),(314,8633913987296629211182),(316,716158662750642222),(320,9298140915528608497696),(321,72845750593608432368410671),(323,10847144912192706764806),(325,968361891486294062),(326,837770147347193902),(327,824246153520488583),(330,132506990026798),(336,37782916774043986778521632),(355,8302016736649750888562),(361,963850593868234867),(364,86441406191734919298015257),(390,105563720744993),(435,968374535332282392),(450,6715331001493094449206),(462,8043645209524696244251),(466,1532018),(476,118209983733913),(479,532372252084365080639667667088),(501,1134992874849968189),(512,76170960707363512923046074),(524,14362820723),(525,1523767),(531,12885844032),(532,1917155),(540,309517351501898090115840081937),(556,117661637361864),(565,1925234),(570,264943047090355745753244368913),(571,14362820711),(579,1053962173263995018),(580,1053962173398212746),(631,8043753311868605218931),(637,100615985455218),(639,65894390196772981538078835),(641,932345738851205255),(654,981902930159935603),(669,1012672734756945604285812719641),(685,842273747646120104),(688,15089589791725851959306),(707,14362787955),(714,1135039059573661811),(720,123708078555293),(722,98967590625448),(727,1085466478256726161),(728,1753203),(739,16107659376),(755,13825368142),(766,14697709670),(767,1053962171854528626),(783,52174511276858908223245567086349860904),(797,981904029939548275),(799,98967590600871),(805,118209782112370),(807,981902925864427635),(815,138554035830899),(837,1013429777086955635),(843,7932816104309470052406),(851,8296297847301297351307029624668192),(873,1794151),(880,264949393471234821048244518918),(884,3547421),(885,3383583),(889,4317051569790144544820),(890,3547423),(896,3186983),(897,3350823),(909,4317051569788667977746),(920,972895730300936330),(923,3547457),(928,80273610948710),(929,309520072249192106574746091552),(931,117661637345419),(957,1008911880251637793),(967,26296350451642499535708185),(981,3416445),(1071,132505983885488),(1086,9298244509316563935374),(1130,968374537145081902),(1236,3383599),(1241,79172421337185),(1245,14020610932255106760753),(1247,13892804747),(1263,968374535870169230),(1267,15705227370),(1288,3416379),(1295,34154552733070276633559054),(1296,113813211955339),(1306,29319845722916825407553568),(1314,19647258394225192422604814),(1318,1139543211977146562),(1335,972895731307700371),(1345,1135030266030686301),(1353,37783211921949166198521888),(1388,96768164479022),(1399,118211594215559),(1416,15101255840),(1436,123709488251030),(1444,9298212957725321977899),(1446,29319845736440270149648410),(1455,932332544376094859),(1457,309517654397557380915957006361),(1499,309514329630174497402702397472),(1500,7932924197847889428614),(1502,596757829139745048578596815024),(1505,14362574876),(1537,16175005897),(1540,11806479192865622065184),(1563,1288112508703596558),(1568,819734303528837174),(1574,55012065360216020849647670),(1576,11806479192865420779552),(1578,117269494144196338226946082),(1585,8633913996085943459883),(1602,94905289007702009469853725),(1615,968389382431228038),(1641,96718677547955175890878481),(1647,1049456374814195846),(1652,1080987069697228864),(1681,837748702038319162),(1711,7932924197847889485967),(1713,1053921484756230223),(1735,10604142622),(1739,8634058098081557733406),(1740,12765628834750780792858),(1741,14362591262),(1745,9298140884736309698590),(1748,579422739580835977185191280774),(1754,118209782390931),(1756,6752183951195412414550),(1783,14362820666),(1790,1135020365459718241),(1797,824246153117778035),(1801,11843372707404541820988),(1807,123152886448207),(1817,15570804917),(1835,87421711687819),(1844,6899906541816393212043),(1867,80273610948723),(1877,96768432914478),(1880,98967590600806),(1890,37782879876059936313434141),(1898,27808651491857247890653210),(1950,11585037196439035723823),(1953,10551893420373096783894),(1964,23878683284360327426474001),(1967,873798942822842502),(1969,15033327712),(1972,9298140877039728304144),(1979,14631485530),(1988,1753270),(1998,80273610948695),(2013,9298212975316300472413),(2022,1491059),(2031,15704416362),(2054,12802864628353636720666),(2055,16107069552),(2066,16913186940),(2069,7464550728467797728579036809797680),(2089,981870487519322139),(2090,7158178974346951868550),(2106,118210050842771),(2163,118761685377159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1fbc10f80451211 0x1400f8177007e 0x106c01a88c9122a 0xdc47181f90046) (w 0x11da001c01d0006 0xdc45488f10772 0x14013401d8836 0xb1a00ec01d003f)) (q (w 0x22ec3358f89018a 0xa02013c0050836 0xee42d8803f818a 0x15640018027149a) (w 0x29c1d7401d803a 0x46a013c54d02ba 0x11ac03580c50852 0x19c433581ed008f))) (q (q (w 0x239445488eb11e2 0xc002841b006e 0x300c0b0404b803e 0x1362a28003000a) (w 0x55401f404b8096 0x23c201fc04b0b62 0x12e00f80370da6 0x12dc25c8537044d)) (q (w 0x1eac3b485b50416 0x1bac0df857b1422 0x17c1ce88e90dda 0x19ac0aa88f90096) (w 0x23b446280030c56 0x743f588eb11ca 0x1401f801f11e2 0x12e026801f806e)))) (q (q (q (w 0x334c812404d8b62 0x13408881550fa6 0xb64375872d11ae 0x19c447889290ffa) (w 0x7401f8005003e 0x7e01b804b03da 0x3c3c782b10bf9 0x235c026801f1786)) (q (w 0x7b401f86710ffa 0x1340a8801d0096 0x19ac023400f8096 0x144c42280051072) (w 0x3c20d882f0006 0x55420085b8803b 0x1514002846b018a 0x211400e883f0cd6))) (q (q (w 0xd9c013401d801e 0x1b4c422401f8fbe 0x12dc042403f801e 0x2d8c54985390a6e) (w 0x1bca023c3df0146 0x1d0c29c85370c2a 0xf7c18a8a350542 0x1eac4dd8c088097)) (q (w 0x45c3b9876b0e6e 0x11c1db83b50096 0x2104414862b0bee 0x14dc38d404787be) (w 0xf7c0518a93009b 0xed4025861e80a7 0x3b540768053076e 0x211c6cb82b11e7a))))) (q (q (q (q (w 0x20f46d1818d008e 0x55442683df007e 0x2104418883f0cd6 0x1441c80371066) (w 0x20bc00e801f108a 0x76001800f0836 0x363c2dc801b0cfd 0x3c002801d0a8a)) (q (w 0x452007c00f1b36 0x1684079401b896e 0x3c0fc8023061a 0x84620400f806e) (w 0xe1413c8c40803b 0x7e20d8005115e 0x7c626828b0831 0x1420d88b5115e))) (q (q (w 0x8e09c8014803f 0xe464f8db509ba 0x10c14680050296 0x3c0018229003e) (w 0x52c0eb401f8b62 0x3f3420c80050182 0xc201fc01f001e 0x51c0ee81f7032e)) (q (w 0x7c7e680c1007e 0x16c200fc00f000a 0x8da01fcfcd0772 0x52c01c8c9f01fe) (w 0x16c40218005006e 0xfc007801f1f9a 0x36d45378022803f 0xa3400180390a8a)))) (q (q (q (w 0x7c2d8800f1f9a 0x2bbc2b889de803f 0x1440eb83af03ba 0x142d880310296) (w 0x7e0078fcd003e 0x7c0aa4023818a 0x3eec23a8f688063 0x1f3421c895a8073)) (q (w 0x50a01fc92312c2 0x209c4a981b11692 0x239405288e88087 0x11e0028037118a) (w 0x22bc007801d1f11 0x7620d88b5000a 0x1efa025c01f08d5 0x40c20981bb018e))) (q (q (w 0xaa463187370dd2 0x11c46cc81430eca 0x15f40bf804b117a 0x20341ee80231166) (w 0x3c00188b5003a 0xd445380371152 0x7620d8005115e 0x7400f80050115)) (q (w 0x1ac08d401d8046 0x10a4478867103da 0x11ac00288e5018a 0xdc001801f003a) (w 0xd40118046806b 0x7c235803711d6 0xa3c72b8f9c806b 0x2d40cd8274808f)))))) (q (q (q (q (q (w 0x11ac20d869700ce 0x12e00f801d001e 0x140a5826b02b2 0x146007801d003e) (w 0x90427d80c903fd 0x8469140538626 0x1446588d1001e 0x14c51a405b9bde)) (q (w 0x3ec2bd83df04b6 0x235c7bb902512b2 0x1440aa81ed0ce2 0x8c2ff803500ae) (w 0xc00f800f08d6 0x3b40264051803a 0x3cf41e28bb70e86 0x1f1c3f8818d063e))) (q (q (w 0x248449580410486 0x37f41ef80570836 0x11ac01180510062 0x16c002801f001e) (w 0x6340c74041806a 0x52c7ac87d50f96 0xac46b1404d87be 0x10401c804d809a)) (q (w 0x7c2358dfd07be 0xc402d803500ae 0x9c0108023000a 0x14400e800f0296) (w 0x11ac010803f0006 0x16c01a8057003e 0x3c00280510062 0x3d6402387d28043)))) (q (q (q (w 0x19c415883df1252 0x840f689e7204a 0xd402b801f08d6 0x144060803100b6) (w 0x8600e800f000a 0x46064821d0021 0x7400f864b0095 0x4ec0a0900c8073)) (q (w 0x24a446b905303fe 0x1401c81ed0ce2 0x8401880631506 0x8c2ff8011006e) (w 0x3c00e801f08d6 0x14c414140398006 0x277c2668175169a 0x348c00c8d5f193e))) (q (q (w 0x2a0c02b88cb119e 0x840118031038e 0x7c325800508d6 0xe400e800f0296) (w 0x634642403f8006 0x205449889211256 0x35c11783ae8083 0xeac4ef80550b5e)) (q (w 0x13400c8d5f1b72 0x192c01f80410086 0xd402b85130296 0xe40e38a830bfe) (w 0x840118031000a 0x7c00e800f08d6 0x3b1446b40198006 0x40945e186711252))))) (q (q (q (q (w 0x640f68f7713ce 0xc400f846b000a 0x6601c80230042 0x235a010c4fb03fd) (w 0x7400780190052 0x17fc0088020806b 0x7c001846b018a 0x207a008c01d001e)) (q (w 0x24a44a589771d8a 0x140da80350052 0x7c008801d08d6 0x6411480230062) (w 0x20da001c003001e 0x22b400281fd007a 0x242401b88e30836 0x3e740f6400f8006))) (q (q (w 0x3400980171772 0x3c001841b115a 0x140228002801b 0x163448003801a) (w 0xa006c6930005 0x6a4001400f87a2 0x4e0d280028023 0xa00bc1a10005)) (q (w 0x1a54001401987aa 0x7e1d28002803b 0xa010c0710005 0x73c00140238392) (w 0xc62ad80028053 0xa01ace690005 0x41d400140378122 0xf62e380028073)))) (q (q (q (w 0xa01fc0490005 0x1f40014041849a 0x11613180028087 0xa023c1c50005) (w 0x61c01f4003a0aa 0x1cc431d8aee8093 0x243278ad90066 0x1367e6801e8097)) (q (w 0x2354025819d0061 0x38ca003c043000e 0x8c4df801919be 0xdc0f481830062) (w 0x66015804902ce 0xc4c1f58e130825 0x3d7c0228029006a 0x144be802b1b6a))) (q (q (w 0xda014c02f11e2 0xa475889b302ce 0x3f7c4a5897d0af6 0x3402485b10cd6) (w 0x1dea014c03d000a 0x2e017800b0032 0x59c14a805d1d55 0x10fc09c401980ee)) (q (w 0x18fc51080588063 0x2cc02481af01a2 0xde43e8746806b 0x1d0201ec1cb007d) (w 0x3ac2021c045006a 0xc66da80650062 0x19ac018802b0085 0x2c02480290b62))))))) (q (q (q (q (q (w 0x3d8c00e804d001a 0x1292014c1290017 0x54312808110be 0x12243a08db500ca) (w 0x12fc3e980770082 0x16c433585e7000e 0x34024801d0052 0x7c7b1800b009a)) (q (w 0x2e2d8801e800f 0x1e0038015808e 0x10f433f846309dd 0x121a014c54502c2) (w 0x16e46d4845902ca 0x46400f40319806 0x74003800b000a 0x16946da81828017))) (q (q (w 0x840118045007a 0x8602680490056 0x2c440af8003077d 0xbc2a2851d006a) (w 0x13c01080190056 0x34026801f000e 0x2ef40e6803e8033 0xac0c180310aaa)) (q (w 0x860268007009e 0x84059887d03a5 0x3400580050032 0x7401485b08017) (w 0x2c003801f0033 0x1b8417e4007802a 0x179c3358e1e8017 0xbc2134015a01e)))) (q (q (q (w 0x29140128a1e8043 0x161434e40238642 0x8c26180010cae 0x1e6c3d8902b098e) (w 0x25f44ac860d0372 0x3f7c335887312c6 0x179c190839b0136 0x1c7e6802f19d2)) (q (w 0x68078005001a 0x8e37a8c3701c5 0x66c780190001 0xc5418c81170d4d) (w 0x14ec20940198036 0x6c00c8025882a 0x1ff4375872d0ed2 0x26c08f813f03c6))) (q (q (w 0x62014c96310e6 0xbf200cc72d0ed2 0x1c0c2b082870566 0xa1c005402f8246) (w 0x2e18c8c550e02 0x1cdc00583b518a1 0xc64017801b0ee6 0x7847a180e70246)) (q (w 0x26a404d80190dd6 0x1cb4012400b8032 0x8c3b9801b0256 0xa401387fd0016) (w 0x21cc4b1897d12b2 0x26c2d88fdf0cd6 0x842f3800d0736 0x2c11185b08017))))) (q (q (q (q (w 0x47e68007000a 0x9c42ca40019b1e 0x1c002803f03a2 0x2e0008fcd0056) (w 0x8140e882710cbd 0x1c0058005007e 0x69c7e680010056 0x2d7c01c8bb88003)) (q (w 0x16c401580078296 0x2e00080151f9a 0x4c00b8bb905a5 0x547e6802b0016) (w 0x52c27f400b8002 0xb401d85b0802b 0x5200cc14703ee 0x3f3400e80010072))) (q (q (w 0x2400c40158b62 0x47e6801d002a 0x6670580008013 0x640588005006d) (w 0x3400580010296 0xeaa002cfcd0012 0x40028b5f0006 0x3f3428180091f9a)) (q (w 0xec2001c0010012 0x4401d8033001e 0x5c1cd80130d2e 0x3f3400180010296) (w 0x1c00040038b62 0x1600a8fcd0b62 0x7dc003c54521cd 0x1400180010292)))) (q (q (w 0x1c2d840098b0e 0x240a381f7000f 0x160018001000a 0x1400b80131d2d) (w 0x1c0fa40098002 0x40048fcd028e 0x2ce42d840078006 0xc00381e70d16)) (q (w 0x40028011002e 0x19ac00f4001803e 0x11222 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h40 h59 h92 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3936,(R u1 Z11 1),(R u1 Z11 1)⟩,Z781,Z1541,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z289,Z4012,Z289,Z289⟩,Z934,Z1892,(R (R u124 (R Z3123 u92 92) 124) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4082,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1158,(R u98 Z2148 98),Z3498⟩,⟨⟨Z630,Z4159,Z630,Z630⟩,(R u18 Z1297 18),Z2337,Z3803⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,Z797,Z1659,Z2793⟩,⟨⟨Z329,Z4030,Z329,Z329⟩,(R u82 Z1000 82),(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,Z1191,Z2205,Z3591⟩,⟨Z656,(R u59 Z1351 59),Z2369,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3973,(R Z190 u66 66),(R Z190 u66 66)⟩,Z819,(R u98 Z1740 98),(R u59 Z2916 59)⟩,⟨⟨Z349,Z4047,Z349,Z349⟩,Z1064,(R u40 Z2021 40),Z3328⟩,⟨⟨Z550,Z4121,Z550,Z550⟩,Z1218,Z2253,Z3637⟩,⟨Z703,(R (R Z1469 u31 31) u61 61),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3993,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z3001⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1108 82),Z2102,Z3446⟩,⟨⟨Z598,Z4140,Z598,Z598⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3738⟩,⟨(R (R Z748 u31 31) u47 47),Z1507,(R u59 Z2609 59),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,Z785,Z1551,(R Z2749 u119 119)⟩,⟨⟨Z302,Z4018,Z302,Z302⟩,Z948,Z1904,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z463,Z4086,Z463,Z463⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3539⟩,⟨⟨Z634,Z4166,Z634,Z634⟩,(R u18 Z1305 18),Z2343,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3961,(R u65 Z125 65),(R u65 Z125 65)⟩,Z807,(R u34 (R u1 Z1669 1) 34),Z2804⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,Z1023,(R (R Z1984 u47 47) u55 55),(R u125 Z3210 125)⟩,⟨⟨Z525,(R Z4108 u115 115),Z525,Z525⟩,Z1199,(R (R Z2219 u111 111) u123 123),Z3602⟩,⟨Z660,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2375,Z3873⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3977,(R u1 Z200 1),(R u1 Z200 1)⟩,Z823,Z1753,(R u59 Z2928 59)⟩,⟨⟨Z381,Z4052,Z381,Z381⟩,Z1074,(R u40 Z2029 40),Z3339⟩,⟨⟨Z556,Z4126,Z556,Z556⟩,Z1225,(R u124 Z2257 124),Z3661⟩,⟨Z711,Z1478,(R Z2538 u115 115),Z3907⟩⟩,⟨⟨⟨Z247,Z3997,Z247,Z247⟩,(R u82 Z901 82),(R u98 Z1840 98),Z3016⟩,⟨⟨(R u1 Z420 1),Z4069,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1115 82),Z2111,Z3458⟩,⟨⟨(R Z612 u92 92),Z4144,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1267,Z2307,Z3758⟩,⟨Z752,Z1515,Z2653,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3946,(R u65 Z29 65),(R u65 Z29 65)⟩,Z789,(R (R Z1629 u31 31) u64 64),Z2757⟩,⟨⟨Z310,Z4022,Z310,Z310⟩,(R Z967 u115 115),(R u40 (R u34 Z1916 34) 40),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z489,(R Z4092 u115 115),Z489,Z489⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3546⟩,⟨Z645,(R u82 Z1323 82),Z2356,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3965,(R u65 Z129 65),(R u65 Z129 65)⟩,Z811,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z341,Z4039,Z341,Z341⟩,Z1038,(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3229 u128 128)⟩,⟨⟨Z541,Z4113,Z541,Z541⟩,Z1210,Z2223,Z3616⟩,⟨Z670,(R (R Z1393 u95 95) u123 123),Z2380,Z3879⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3983,(R u1 Z212 1),(R u1 Z212 1)⟩,Z828,Z1777,(R u125 Z2957 125)⟩,⟨⟨Z391,Z4056,Z391,Z391⟩,(R u18 Z1082 18),Z2070,Z3378⟩,⟨⟨Z560,Z4130,Z560,Z560⟩,Z1229,Z2262,Z3697⟩,⟨Z718,(R u125 Z1492 125),(R u34 (R u18 Z2561 18) 34),Z3911⟩⟩,⟨⟨⟨Z275,Z4003,Z275,Z275⟩,(R u82 Z907 82),Z1866,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u65 Z434 65),(R Z4073 u115 115),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1126,(R u34 Z2119 34),Z3464⟩,⟨⟨(R Z616 u92 92),Z4148,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1277,(R u125 Z2321 125),Z3763⟩,⟨(R (R Z773 u95 95) u111 111),Z1528,(R u124 Z2691 124),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3951,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z793,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2779⟩,⟨⟨Z318,Z4026,Z318,Z318⟩,(R u18 Z981 18),(R u98 Z1936 98),Z3177⟩,⟨⟨(R Z507 u66 66),Z4098,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1187,(R u59 Z2186 59),Z3560⟩,⟨Z650,(R Z1337 u92 92),Z2362,Z3831⟩⟩,⟨⟨⟨Z175,Z3969,Z175,Z175⟩,Z815,(R u98 Z1732 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z345,Z4043,Z345,Z345⟩,Z1052,(R u40 Z2016 40),Z3321⟩,⟨⟨Z545,Z4117,Z545,Z545⟩,Z1214,Z2241,Z3620⟩,⟨Z694,(R Z1418 u60 60),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3897⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3987,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 (R u1 Z838 1) 18),(R Z1796 u115 115),(R Z2989 u60 60)⟩,⟨⟨(R Z403 u104 104),Z4060,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1094 18),Z2091,Z3432⟩,⟨⟨Z588,(R Z4135 u115 115),Z588,Z588⟩,Z1236,(R u124 Z2268 124),Z3719⟩,⟨Z722,Z1501,(R u98 (R u82 Z2587 82) 98),Z3915⟩⟩,⟨⟨⟨Z282,Z4008,Z282,Z282⟩,(R u82 (R Z916 u66 66) 82),Z1880,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3489⟩,⟨⟨Z621,(R Z4154 u115 115),Z621,Z621⟩,Z1287,Z2331,Z3793⟩,⟨Z777,Z1534,Z2707,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3937,(R u1 Z12 1),(R u1 Z12 1)⟩,Z782,Z1542,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z293,Z4015,Z293,Z293⟩,Z935,Z1893,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,Z1161,(R u98 Z2151 98),Z3506⟩,⟨⟨Z631,Z4161,Z631,Z631⟩,(R u18 Z1299 18),Z2339,Z3806⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,Z804,(R u34 (R u1 Z1663 1) 34),Z2794⟩,⟨⟨Z330,Z4031,Z330,Z330⟩,(R u82 Z1008 82),(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,Z1192,Z2211,Z3594⟩,⟨Z657,(R u59 Z1356 59),Z2370,Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3974,(R Z191 u66 66),(R Z191 u66 66)⟩,Z820,(R u98 (R Z1745 u66 66) 98),Z2922⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,Z1065,(R u40 Z2025 40),Z3331⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,Z1222,Z2254,Z3639⟩,⟨Z704,(R (R Z1470 u31 31) u61 61),(R (R Z2487 u104 104) u128 128),Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R u124 Z3003 124)⟩,⟨⟨(R u1 Z411 1),Z4066,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1109 82),Z2103,Z3451⟩,⟨⟨Z600,(R Z4141 u115 115),Z600,Z600⟩,Z1262,(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨(R (R Z749 u31 31) u47 47),Z1509,(R u59 Z2614 59),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,Z786,Z1606,Z2753⟩,⟨⟨Z305,Z4019,Z305,Z305⟩,Z951,Z1905,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z472,Z4089,Z472,Z472⟩,(R Z1178 u119 119),(R u98 Z2158 98),Z3540⟩,⟨Z637,(R u18 Z1306 18),Z2344,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3962,(R u65 Z126 65),(R u65 Z126 65)⟩,Z808,(R u98 (R u65 Z1689 65) 98),Z2859⟩,⟨⟨Z335,Z4036,Z335,Z335⟩,Z1027,Z1997,(R u125 Z3211 125)⟩,⟨⟨Z530,Z4109,Z530,Z530⟩,Z1200,(R Z2220 u123 123),Z3613⟩,⟨Z667,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2376,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3978,(R u1 Z205 1),(R u1 Z205 1)⟩,Z824,Z1763,(R u125 Z2944 125)⟩,⟨⟨Z382,Z4053,Z382,Z382⟩,Z1076,(R u40 Z2031 40),Z3352⟩,⟨⟨Z557,(R Z4127 u115 115),Z557,Z557⟩,Z1226,Z2258,Z3670⟩,⟨Z714,(R u125 Z1480 125),(R u34 (R u18 Z2551 18) 34),Z3908⟩⟩,⟨⟨⟨Z249,Z3998,Z249,Z249⟩,(R u82 Z902 82),(R u98 Z1841 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1119 82),Z2112,Z3460⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1271,(R u125 Z2308 125),Z3759⟩,⟨Z755,Z1516,Z2654,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3948,(R u65 Z30 65),(R u65 Z30 65)⟩,Z790,(R (R Z1630 u31 31) u64 64),Z2762⟩,⟨⟨Z314,Z4023,Z314,Z314⟩,Z970,(R u40 (R u34 Z1917 34) 40),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,Z1182,Z2170,Z3553⟩,⟨Z646,(R u82 Z1331 82),Z2357,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,Z812,(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z342,Z4040,Z342,Z342⟩,Z1039,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3317⟩,⟨⟨Z542,Z4114,Z542,Z542⟩,Z1211,Z2230,Z3617⟩,⟨Z671,Z1400,Z2435,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3984,(R u65 Z221 65),(R u65 Z221 65)⟩,Z829,Z1779,(R Z2962 u123 123)⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,(R u18 Z1083 18),Z2071,Z3380⟩,⟨⟨Z564,Z4132,Z564,Z564⟩,Z1230,(R u124 Z2265 124),Z3703⟩,⟨Z719,(R u125 Z1493 125),(R u98 (R u82 Z2577 82) 98),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z276,(R Z4005 u115 115),Z276,Z276⟩,(R u82 Z909 82),Z1872,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,(R u34 Z2125 34),Z3465⟩,⟨⟨(R Z617 u92 92),Z4151,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1282,(R Z2324 u111 111),Z3764⟩,⟨(R (R Z774 u95 95) u111 111),Z1529,(R u124 Z2693 124),Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z794,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2781⟩,⟨⟨Z320,Z4027,Z320,Z320⟩,(R u18 Z985 18),(R u98 Z1937 98),Z3197⟩,⟨⟨(R Z509 u66 66),Z4101,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1188,(R Z2192 u47 47),Z3561⟩,⟨Z651,Z1341,Z2364,Z3832⟩⟩,⟨⟨⟨Z176,Z3970,Z176,Z176⟩,Z816,(R u98 Z1735 98),Z2912⟩,⟨⟨Z346,(R Z4044 u115 115),Z346,Z346⟩,Z1053,(R u40 Z2018 40),Z3323⟩,⟨⟨Z546,(R Z4118 u115 115),Z546,Z546⟩,Z1215,(R Z2247 u60 60),Z3632⟩,⟨Z695,Z1447,(R (R Z2483 u104 104) u111 111),Z3899⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R u1 Z840 1) 18),Z1799,(R u124 Z2992 124)⟩,⟨⟨(R Z404 u104 104),Z4061,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1095 18),Z2093,Z3434⟩,⟨⟨Z591,Z4136,Z591,Z591⟩,Z1247,(R u124 Z2269 124),Z3729⟩,⟨Z723,Z1502,(R u59 Z2596 59),Z3917⟩⟩,⟨⟨⟨Z283,Z4009,Z283,Z283⟩,Z917,Z1881,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3493⟩,⟨⟨Z622,(R Z4155 u115 115),Z622,Z622⟩,Z1288,Z2332,Z3794⟩,⟨Z778,Z1538,Z2710,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z783,Z1546,(R u125 Z2734 125)⟩,⟨⟨(R Z296 u66 66),Z4016,(R Z296 u66 66),(R Z296 u66 66)⟩,Z936,Z1894,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,Z1167,(R u98 Z2152 98),Z3536⟩,⟨⟨Z632,Z4162,Z632,Z632⟩,(R u18 Z1302 18),Z2341,Z3808⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,Z805,(R u34 (R u1 Z1666 1) 34),Z2795⟩,⟨⟨Z331,Z4033,Z331,Z331⟩,(R u82 Z1009 82),(R Z1955 u104 104),(R Z3202 u61 61)⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,Z1196,(R (R Z2217 u111 111) u123 123),Z3595⟩,⟨Z658,(R u59 Z1357 59),Z2371,Z3866⟩⟩,⟨⟨⟨Z194,(R Z3975 u115 115),Z194,Z194⟩,Z821,Z1746,(R u59 Z2926 59)⟩,⟨⟨Z356,Z4050,Z356,Z356⟩,Z1071,(R u40 Z2026 40),Z3335⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1223,(R u124 Z2255 124),Z3641⟩,⟨Z706,(R (R Z1471 u31 31) u61 61),Z2512,Z3905⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3995,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z894 18),(R u98 Z1829 98),(R u124 Z3004 124)⟩,⟨⟨(R u1 Z414 1),Z4067,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1113 82),Z2106,Z3452⟩,⟨⟨Z604,(R Z4142 u115 115),Z604,Z604⟩,Z1264,(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨(R (R Z750 u31 31) u47 47),Z1510,(R Z2617 u55 55),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,Z787,Z1617,Z2755⟩,⟨⟨Z308,Z4020,Z308,Z308⟩,Z960,(R u40 (R u34 Z1906 34) 40),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z475,Z4090,Z475,Z475⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3542⟩,⟨Z638,(R u82 Z1319 82),Z2345,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,Z809,(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z336,Z4037,Z336,Z336⟩,Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3221⟩,⟨⟨Z536,Z4110,Z536,Z536⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z668,(R (R Z1391 u92 92) u123 123),Z2378,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3980,(R u1 Z206 1),(R u1 Z206 1)⟩,Z825,Z1765,(R u125 Z2945 125)⟩,⟨⟨Z385,Z4054,Z385,Z385⟩,(R u18 Z1077 18),Z2064,Z3357⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1227,(R u124 Z2259 124),Z3680⟩,⟨Z715,Z1490,(R u34 (R u18 Z2557 18) 34),Z3909⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,(R u82 Z903 82),Z1852,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1120 82),Z2115,Z3462⟩,⟨⟨(R Z614 u92 92),Z4146,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1273,Z2309,Z3761⟩,⟨(R Z771 u95 95),Z1525,(R Z2671 u60 60),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z791,(R (R Z1631 u31 31) u64 64),Z2773⟩,⟨⟨Z315,Z4024,Z315,Z315⟩,(R u18 Z972 18),(R u40 (R u34 Z1918 34) 40),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,Z1184,(R u59 Z2173 59),Z3555⟩,⟨Z647,(R u82 Z1332 82),Z2358,Z3829⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3967,(R Z164 u2 2),(R Z164 u2 2)⟩,Z813,(R u98 Z1730 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z343,Z4041,Z343,Z343⟩,Z1043,(R (R Z2010 u111 111) u119 119),Z3318⟩,⟨⟨Z543,Z4115,Z543,Z543⟩,Z1212,Z2232,Z3618⟩,⟨Z681,Z1406,(R (R Z2458 u47 47) u64 64),Z3895⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3985,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z833 1) 18),Z1790,Z2965⟩,⟨⟨(R Z401 u104 104),Z4058,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1087 18),Z2077,Z3385⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,Z1231,(R u124 Z2266 124),Z3704⟩,⟨Z720,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3913⟩⟩,⟨⟨⟨Z277,(R Z4006 u115 115),Z277,Z277⟩,(R u82 Z910 82),Z1874,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1132,(R u34 Z2126 34),Z3467⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1285,Z2329,Z3765⟩,⟨(R (R Z775 u95 95) u111 111),Z1530,(R Z2696 u115 115),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,Z795,(R (R Z1656 u95 95) u128 128),Z2782⟩,⟨⟨Z323,(R Z4028 u115 115),Z323,Z323⟩,(R u82 Z997 82),(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4102,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1189,Z2198,Z3582⟩,⟨Z652,(R u59 Z1345 59),Z2367,Z3848⟩⟩,⟨⟨⟨Z184,Z3971,Z184,Z184⟩,Z817,(R u98 Z1736 98),(R u59 Z2914 59)⟩,⟨⟨Z347,Z4045,Z347,Z347⟩,Z1057,(R u40 Z2019 40),Z3325⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,Z1216,Z2250,Z3633⟩,⟨Z701,Z1455,(R (R Z2484 u111 111) u128 128),Z3900⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3991,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1810 34) 40),(R u124 Z2994 124)⟩,⟨⟨(R Z405 u104 104),Z4062,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1103 82),Z2094,Z3439⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,Z1248,Z2271,Z3733⟩,⟨Z724,Z1503,(R u59 Z2603 59),Z3918⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,Z922,Z1882,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3495⟩,⟨⟨Z625,(R Z4157 u115 115),Z625,Z625⟩,(R u18 Z1290 18),Z2333,Z3800⟩,⟨Z779,Z1539,(R (R Z2721 u55 55) u61 61),(R Z3934 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,Z784,Z1548,(R u125 Z2735 125)⟩,⟨⟨Z300,Z4017,Z300,Z300⟩,Z941,Z1903,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3538⟩,⟨⟨Z633,Z4164,Z633,Z633⟩,(R u18 Z1303 18),Z2342,Z3809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z806,(R u34 (R u1 Z1668 1) 34),Z2801⟩,⟨⟨Z333,Z4034,Z333,Z333⟩,(R u82 Z1012 82),Z1958,(R u125 Z3209 125)⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,Z1197,(R Z2218 u111 111),Z3596⟩,⟨Z659,Z1381,Z2374,Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3976,(R u1 Z195 1),(R u1 Z195 1)⟩,Z822,Z1751,(R u59 Z2927 59)⟩,⟨⟨(R u40 Z369 40),Z4051,(R u40 Z369 40),(R u40 Z369 40)⟩,Z1072,(R u40 Z2028 40),Z3337⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,Z1224,Z2256,Z3644⟩,⟨Z710,(R (R Z1473 u31 31) u61 61),(R Z2537 u115 115),Z3906⟩⟩,⟨⟨⟨Z244,Z3996,Z244,Z244⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R u124 Z3007 124)⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1114 82),Z2109,Z3456⟩,⟨⟨Z606,Z4143,Z606,Z606⟩,Z1265,(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨Z751,Z1513,Z2647,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z788,(R (R Z1628 u31 31) u64 64),Z2756⟩,⟨⟨Z309,Z4021,Z309,Z309⟩,(R Z966 u115 115),(R u34 Z1911 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z486,(R Z4091 u115 115),Z486,Z486⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3543⟩,⟨Z643,(R u82 Z1322 82),Z2348,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3964,(R u65 Z128 65),(R u65 Z128 65)⟩,Z810,(R u98 (R u65 Z1694 65) 98),Z2898⟩,⟨⟨Z340,Z4038,Z340,Z340⟩,Z1037,(R (R Z2006 u104 104) u111 111),Z3222⟩,⟨⟨Z539,Z4111,Z539,Z539⟩,Z1205,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z669,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2379,Z3878⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3982,(R u1 Z211 1),(R u1 Z211 1)⟩,Z826,Z1768,Z2948⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R u18 Z1081 18),Z2065,Z3375⟩,⟨⟨Z559,Z4129,Z559,Z559⟩,Z1228,(R u124 Z2261 124),Z3684⟩,⟨Z716,(R u125 Z1491 125),(R u34 (R u18 Z2560 18) 34),Z3910⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4000,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z906 82),Z1860,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z426 1),Z4072,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1121 82),Z2116,Z3463⟩,⟨⟨(R Z615 u92 92),Z4147,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1274,(R u125 Z2310 125),Z3762⟩,⟨(R Z772 u111 111),Z1527,(R u124 Z2690 124),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z792,(R (R Z1653 u92 92) u95 95),Z2776⟩,⟨⟨Z317,Z4025,Z317,Z317⟩,(R u18 Z974 18),(R u34 Z1924 34),(R u125 Z3175 125)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,Z1185,(R u59 Z2180 59),Z3559⟩,⟨Z648,(R u82 Z1334 82),Z2359,Z3830⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,Z814,(R u98 Z1731 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z344,Z4042,Z344,Z344⟩,Z1051,(R u40 Z2013 40),Z3319⟩,⟨⟨Z544,Z4116,Z544,Z544⟩,Z1213,Z2236,Z3619⟩,⟨Z692,Z1411,Z2474,Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 (R u1 Z836 1) 18),(R Z1795 u115 115),Z2971⟩,⟨⟨(R Z402 u104 104),(R Z4059 u115 115),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u18 Z1088 18),Z2088,Z3424⟩,⟨⟨Z587,Z4134,Z587,Z587⟩,Z1235,Z2267,Z3706⟩,⟨Z721,Z1500,(R u98 (R u82 Z2586 82) 98),Z3914⟩⟩,⟨⟨⟨Z281,Z4007,Z281,Z281⟩,(R u82 Z912 82),Z1875,(R u124 Z3111 124)⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3488⟩,⟨⟨Z620,(R Z4153 u115 115),Z620,Z620⟩,Z1286,Z2330,Z3784⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,Z2700,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3955 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,Z796,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2783⟩,⟨⟨Z328,Z4029,Z328,Z328⟩,(R u82 Z999 82),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1190,Z2200,Z3589⟩,⟨Z653,(R u59 Z1350 59),Z2368,Z3849⟩⟩,⟨⟨⟨Z185,Z3972,Z185,Z185⟩,Z818,(R u98 Z1739 98),(R u59 Z2915 59)⟩,⟨⟨Z348,Z4046,Z348,Z348⟩,Z1063,(R u40 Z2020 40),Z3327⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,Z1217,(R u124 Z2252 124),Z3635⟩,⟨Z702,(R Z1468 u31 31),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3901⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1811 34) 40),(R u124 Z2995 124)⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,(R u82 Z1107 82),Z2100,Z3445⟩,⟨⟨Z595,Z4138,Z595,Z595⟩,Z1254,Z2276,Z3735⟩,⟨(R (R Z747 u31 31) u47 47),Z1504,(R u59 Z2608 59),Z3919⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,Z924,Z1887,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1156,(R u98 Z2145 98),Z3496⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R u18 Z1296 18),Z2335,Z3801⟩,⟨Z780,Z1540,(R (R Z2722 u55 55) u61 61),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
