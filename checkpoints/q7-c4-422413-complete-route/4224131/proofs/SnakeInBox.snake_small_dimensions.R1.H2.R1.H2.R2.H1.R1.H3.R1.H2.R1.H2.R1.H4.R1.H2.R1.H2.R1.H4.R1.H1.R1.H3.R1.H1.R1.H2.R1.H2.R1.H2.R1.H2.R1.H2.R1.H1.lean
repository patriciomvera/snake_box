import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155659) (lf 103916399665309) (lf 68727597867061) (lf 136353267253326)) (node (lf 118209782161559) (lf 630859) (lf 3424567) (lf 118209782161559)) (node (lf 1876141) (lf 123709622509769) (lf 95667712540696) (lf 1876141)) (node (lf 8929043885775664726162) (lf 128108608643271) (lf 105564793733166) (lf 8929043885775664726162))) (node (node (lf 13355901063) (lf 175926223011896) (lf 136905574121688) (lf 15033401440)) (node (lf 32437673615379) (lf 925775) (lf 3162439) (lf 32437673615379)) (node (lf 8486285992611741450374) (lf 9150593986187708924056) (lf 95667980976156) (lf 8486285992611741450374)) (node (lf 101717107957911) (lf 136904835915945) (lf 117659958689846) (lf 101717107957911))) (node (node (lf 96217938911367) (lf 125358554317000) (lf 3195139) (lf 16107143280)) (node (lf 157232243359766) (lf 6241820755) (lf 3490145) (lf 157232243359766)) (node (lf 129205167055019) (lf 15101305037) (lf 10603749406) (lf 129205167055019)) (node (lf 136901614297269) (lf 1941613) (lf 15369453626) (lf 136901614297269))) (node (node (lf 14161240211) (lf 1035945575462789254) (lf 3490079) (lf 14161240211)) (node (lf 352291) (lf 119311441748119) (lf 3457393) (lf 352291)) (node (lf 166029410254886) (lf 133606435250403) (lf 12885426211) (lf 166029410254886)) (node (lf 12550824107) (lf 7852679219) (lf 133053792796736) (lf 12550824107)))) (node (node (node (lf 1204359) (lf 1581231) (lf 136905641074869) (lf 15369683030)) (node (lf 118209782145159) (lf 15906611405) (lf 3211577) (lf 118209782145159)) (node (lf 56628003282983) (lf 119311441666201) (lf 113259898847256) (lf 56628003282983)) (node (lf 12416622771) (lf 1044962122311188646) (lf 123156980039726) (lf 12416622771))) (node (node (lf 1138699) (lf 12953526433) (lf 136904768684216) (lf 1015909)) (node (lf 10537361547) (lf 12470512450370236071954) (lf 3359055) (lf 10537361547)) (node (lf 11879653543) (lf 14161633435) (lf 113260167282716) (lf 11879653543)) (node (lf 100617327796375) (lf 8855486620552901755048) (lf 126456051843126) (lf 100617327796375))) (node (node (lf 783713206178758790) (lf 118211393167559) (lf 3326211) (lf 783713206178758790)) (node (lf 19193389078) (lf 14832836821) (lf 3260771) (lf 19193389078)) (node (lf 4094009387) (lf 123709890928797) (lf 15369224222) (lf 4094009387)) (node (lf 136901614280857) (lf 132507057627309) (lf 133053390143546) (lf 136901614280857))) (node (node (lf 1237015) (lf 127557845983430) (lf 3260709) (lf 1237015)) (node (lf 1400995) (lf 118761685827734) (lf 3424633) (lf 1400995)) (node (lf 132504104607919) (lf 827491) (lf 14362001443) (lf 132504104607919)) (node (lf 846779546229620890) (lf 134706483716307) (lf 14362001475) (lf 846779546229620890)))) (node (node (node (lf 1335443) (lf 1532063) (lf 66528306077785) (lf 133055269191766)) (node (lf 1253401) (lf 13893189830) (lf 3440961) (lf 1253401)) (node (lf 127005338443943) (lf 136903762026649) (lf 126454038577176) (lf 127005338443943)) (node (lf 12685058197) (lf 66528037642343) (lf 131953073193006) (lf 12685058197))) (node (node (lf 10403045515) (lf 680003) (lf 942187) (lf 136354877866086)) (node (lf 12550660251) (lf 14295916691) (lf 3359063) (lf 12550660251)) (node (lf 15637815465) (lf 14094516378) (lf 131951865233436) (lf 15637815465)) (node (lf 35737953558569) (lf 7315742763) (lf 136351656640566) (lf 35737953558569))) (node (node (lf 1812127763) (lf 127007083520135) (lf 3514795) (lf 1812127763)) (node (lf 123705863954589) (lf 9003002018649834406036) (lf 3457383) (lf 123705863954589)) (node (lf 15906218155) (lf 193520556802136) (lf 133051511095326) (lf 15906218155)) (node (lf 1531963) (lf 202317723697256) (lf 113262583201856) (lf 1531963))) (node (node (lf 47830836371475) (lf 129206509478091) (lf 3244331) (lf 47830836371475)) (node (lf 10773348927599370633250) (lf 66526426882133) (lf 3187075) (lf 10773348927599370633250)) (node (lf 92487031319405306755432466) (lf 1908965) (lf 15704809578) (lf 92487031319405306755432466)) (node (lf 68723570860061) (lf 134156727894226) (lf 16241279043) (lf 68723570860061)))) (node (node (node (lf 10134610055) (lf 864793395251757214) (lf 1693419988130136120) (lf 128657893703776)) (node (lf 972878685320454294) (lf 113813011087502) (lf 3547567) (lf 972878685320454294)) (node (lf 127005338427527) (lf 136903761928345) (lf 136349643374616) (lf 127005338427527)) (node (lf 1396146674501828630) (lf 136905372803303) (lf 102266795671606) (lf 1396146674501828630))) (node (node (lf 13624369291) (lf 1745097) (lf 8389566525) (lf 136355146301546)) (node (lf 51131384569877) (lf 133605092909203) (lf 3539287) (lf 51131384569877)) (node (lf 90068884532266470469812234) (lf 68725987057741) (lf 95668115193886) (lf 90068884532266470469812234)) (node (lf 66524816023605) (lf 129758144512202) (lf 113262180548666) (lf 66524816023605))) (node (node (lf 10403111059) (lf 127008023044231) (lf 3424537) (lf 10403111059)) (node (lf 123708011454621) (lf 1540279456911474710) (lf 3309929) (lf 123708011454621)) (node (lf 1433647) (lf 15101264032) (lf 12214255651) (lf 1433647)) (node (lf 3959840811) (lf 16175169712) (lf 15369502784) (lf 3959840811))) (node (node (lf 118207768879251) (lf 13893197963) (lf 3506479) (lf 118207768879251)) (node (lf 1417385) (lf 66526963769369) (lf 3383707) (lf 1417385)) (node (lf 133603213631667) (lf 1612345848116297798) (lf 1015843) (lf 133603213631667)) (node (lf 68723839311917) (lf 133605831098546) (lf 126457662455886) (lf 68723839311917))))) (node (node (node (node (lf 548875) (lf 103916399599773) (lf 136905641320661) (lf 13825441870)) (node (lf 118208171532435) (lf 761933) (lf 3473719) (lf 118208171532435)) (node (lf 1876149) (lf 136904298930391) (lf 100065759117336) (lf 1876149)) (node (lf 1482805) (lf 127008828350631) (lf 11677491246) (lf 1482805))) (node (node (lf 13356032135) (lf 21475369020) (lf 136905574121656) (lf 15436914790)) (node (lf 32437673615371) (lf 7584096333) (lf 3162443) (lf 32437673615371)) (node (lf 1384489) (lf 14832787659) (lf 100066027552796) (lf 1384489)) (node (lf 12416639143) (lf 136905372803273) (lf 123157516910646) (lf 12416639143))) (node (node (lf 113810124955783) (lf 1630279) (lf 3227907) (lf 16241361010)) (node (lf 157232243359766) (lf 14564368595) (lf 3514795) (lf 157232243359766)) (node (lf 129204361715851) (lf 15101304989) (lf 113260301500446) (lf 129204361715851)) (node (lf 136901614297257) (lf 132507057873101) (lf 126456320278586) (lf 136901614297257))) (node (node (lf 14161436819) (lf 14564270279) (lf 3522847) (lf 14161436819)) (node (lf 417827) (lf 118211661586583) (lf 3482023) (lf 417827)) (node (lf 11879702699) (lf 1053968771944571042) (lf 12886237248) (lf 11879702699)) (node (lf 12550824091) (lf 64329148424243) (lf 136352327729216) (lf 12550824091)))) (node (node (node (lf 1335431) (lf 1581215) (lf 1103514964915290292) (lf 126458199326806)) (node (lf 6715326495144419672198) (lf 1062970472097464460) (lf 3350935) (lf 6715326495144419672198)) (node (lf 56628540153895) (lf 136903762043033) (lf 117657945423896) (lf 56628540153895)) (node (lf 12148170901) (lf 127558852591782) (lf 15369355310) (lf 12148170901))) (node (node (lf 2885902347) (lf 12953460897) (lf 1024115) (lf 1876092)) (node (lf 12550643867) (lf 14430150867) (lf 3457359) (lf 12550643867)) (node (lf 12416524455) (lf 14765670602) (lf 117658213859356) (lf 12416524455)) (node (lf 828762948696850582) (lf 9150634525732254580904) (lf 128655075131446) (lf 828762948696850582))) (node (node (lf 927837191354310794) (lf 127007486189767) (lf 3350935) (lf 927837191354310794)) (node (lf 10805829787) (lf 16443449557) (lf 3342691) (lf 10805829787)) (node (lf 11879686315) (lf 123709890863261) (lf 126454441230366) (lf 11879686315)) (node (lf 136902151184537) (lf 1067481769849749676) (lf 136351925076026) (lf 136902151184537))) (node (node (lf 30238650343447) (lf 1663051) (lf 3309861) (lf 30238650343447)) (node (lf 1466531) (lf 118211594469526) (lf 3449251) (lf 1466531)) (node (lf 864788446912544936) (lf 860261) (lf 14362632278) (lf 864788446912544936)) (node (lf 1548349) (lf 134706483716275) (lf 827459) (lf 1548349)))) (node (node (node (lf 89070240874630) (lf 1499311) (lf 66527500640313) (lf 136353804124246)) (node (lf 10330573028832560988180) (lf 113813011087502) (lf 3473729) (lf 10330573028832560988180)) (node (lf 127005875314855) (lf 136904298930377) (lf 128653061865496) (lf 127005875314855)) (node (lf 16443220149) (lf 13282160193960349040680) (lf 133052584837166) (lf 16443220149))) (node (node (lf 11476787339) (lf 811075) (lf 942139) (lf 15436054630)) (node (lf 12550627475) (lf 133604958691475) (lf 3424599) (lf 12550627475)) (node (lf 15637881001) (lf 1810525) (lf 133051376877596) (lf 15637881001)) (node (lf 35737953558553) (lf 130307900334283) (lf 12214829110) (lf 35737953558553))) (node (node (lf 3422740499) (lf 127008023109831) (lf 3547567) (lf 3422740499)) (node (lf 123705863954585) (lf 1761367) (lf 3506535) (lf 123705863954585)) (node (lf 12685025453) (lf 15101296856) (lf 136350046027806) (lf 12685025453)) (node (lf 4094124083) (lf 132507057856689) (lf 117660629778496) (lf 4094124083))) (node (node (lf 30238650327047) (lf 15772262603) (lf 3359023) (lf 30238650327047)) (node (lf 1384611) (lf 66526963769431) (lf 3219847) (lf 1384611)) (node (lf 133602945179827) (lf 1941733) (lf 16107462768) (lf 133602945179827)) (node (lf 35738221977629) (lf 134156727894194) (lf 1015875) (lf 35738221977629)))) (node (node (node (lf 11208351879) (lf 1581121) (lf 1693419987324829752) (lf 131956428636256)) (node (lf 1269787) (lf 6510207053) (lf 3178821) (lf 1269787)) (node (lf 127005875298439) (lf 9150593986187843240136) (lf 10201563160) (lf 127005875298439)) (node (lf 1396146674501730326) (lf 132506789404873) (lf 105565330604086) (lf 1396146674501730326))) (node (node (lf 13624500363) (lf 1876169) (lf 8389369917) (lf 15704490090)) (node (lf 88521223397525) (lf 16309182611) (lf 3318163) (lf 88521223397525)) (node (lf 129204361732267) (lf 53332555702301) (lf 100066161770526) (lf 129204361732267)) (node (lf 66524816023593) (lf 129758144512170) (lf 117660227125306) (lf 66524816023593))) (node (node (lf 12013723795) (lf 1035945575865450695) (lf 3359007) (lf 12013723795)) (node (lf 123708011454617) (lf 1540279456911376406) (lf 3342697) (lf 123708011454617)) (node (lf 166029410254886) (lf 123709823844512) (lf 12215148598) (lf 166029410254886)) (node (lf 3959840795) (lf 16175136944) (lf 126456722931776) (lf 3959840795))) (node (node (lf 87421443301511) (lf 129206509461643) (lf 3522863) (lf 87421443301511)) (node (lf 1482921) (lf 123709622509781) (lf 85772107743256) (lf 1482921)) (node (lf 133602945163411) (lf 1612345848116297766) (lf 1335420) (lf 133602945163411)) (node (lf 68723839311901) (lf 2007157) (lf 128656685744206) (lf 68723839311901))))) (node (node (node (node (lf 9518817198302440800262) (lf 1581243) (lf 136905641320629) (lf 123159664394326)) (node (lf 118209782145171) (lf 14832738507) (lf 3506487) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 123709622509721) (lf 102264782405656) (lf 1026919682631073954)) (node (lf 7852171315) (lf 127558852821190) (lf 113261375242286) (lf 7852171315))) (node (node (lf 891803995751956615) (lf 21475369016) (lf 136905573990584) (lf 15705350250)) (node (lf 10671595675) (lf 925793) (lf 3244363) (lf 10671595675)) (node (lf 3825541159) (lf 14832787611) (lf 102265050841116) (lf 3825541159)) (node (lf 12416639127) (lf 136905372803241) (lf 12214640694) (lf 12416639127))) (node (node (lf 113811198697607) (lf 56630687948871) (lf 3285391) (lf 16644014200)) (node (lf 157232243359766) (lf 14832804051) (lf 3539297) (lf 157232243359766)) (node (lf 129205167022219) (lf 14832803997) (lf 117658348077086) (lf 129205167022219)) (node (lf 136901614297241) (lf 132507057873069) (lf 128655343566906) (lf 136901614297241))) (node (node (lf 117108525703317) (lf 15638012103) (lf 3178789) (lf 117108525703317)) (node (lf 811043) (lf 118761685926086) (lf 3252619) (lf 811043)) (node (lf 97318524510351) (lf 1089997568963535010) (lf 548899) (lf 97318524510351)) (node (lf 12550758555) (lf 7718199347) (lf 12885917760) (lf 12550758555)))) (node (node (node (lf 1204363) (lf 1532087) (lf 1117027413064843444) (lf 128657222615126)) (node (lf 7896026202252887867526) (lf 1695823) (lf 3375425) (lf 7896026202252887867526)) (node (lf 56628540203047) (lf 136904298930389) (lf 123155503644696) (lf 56628540203047)) (node (lf 16443154611) (lf 127008761233574) (lf 126455514972206) (lf 16443154611))) (node (node (lf 5033385995) (lf 581699) (lf 1024107) (lf 128658296356966)) (node (lf 10671579283) (lf 133605092925651) (lf 3539279) (lf 10671579283)) (node (lf 15637749927) (lf 14765670554) (lf 126454307012636) (lf 15637749927)) (node (lf 1515577) (lf 9150666052578913616040) (lf 131953610063926) (lf 1515577))) (node (node (lf 7600842271574514024582) (lf 127008023060679) (lf 3449251) (lf 7600842271574514024582)) (node (lf 10805829775) (lf 16443482325) (lf 3359079) (lf 10805829775)) (node (lf 12684992683) (lf 1008927826794610844) (lf 128653464518686) (lf 12684992683)) (node (lf 136901614182553) (lf 1080994217999302828) (lf 12483264570) (lf 136901614182553))) (node (node (lf 47830836387863) (lf 12175328511995280900106) (lf 3326245) (lf 47830836387863)) (node (lf 1859747) (lf 1777753) (lf 3473785) (lf 1859747)) (node (lf 1466419) (lf 958565) (lf 15033720928) (lf 1466419)) (node (lf 35738222026781) (lf 134706483585203) (lf 15435874371) (lf 35738222026781)))) (node (node (node (lf 2617434119) (lf 1499295) (lf 1693419988130267224) (lf 14362312790)) (node (lf 101715631349911) (lf 13893189774) (lf 3506497) (lf 101715631349911)) (node (lf 127004935774343) (lf 123709622395033) (lf 131951596797976) (lf 127004935774343)) (node (lf 1499191) (lf 13282196222757368004648) (lf 136351119769646) (lf 1499191))) (node (node (lf 13624270987) (lf 1459221260487196738) (lf 876603) (lf 131957099724906)) (node (lf 12550627467) (lf 16309215443) (lf 3473751) (lf 12550627467)) (node (lf 1400875) (lf 68725987057749) (lf 10469998620) (lf 1400875)) (node (lf 66524816023607) (lf 130307900137643) (lf 105565599039546) (lf 66524816023607))) (node (node (lf 5570453523) (lf 118211393151111) (lf 3383707) (lf 5570453523)) (node (lf 123708011454623) (lf 48934106587159) (lf 3539303) (lf 123708011454623)) (node (lf 15906250925) (lf 123709823844512) (lf 10604216350) (lf 15906250925)) (node (lf 4094124075) (lf 16175169768) (lf 123158187999296) (lf 4094124075))) (node (node (lf 47830836371463) (lf 13758980235) (lf 3440943) (lf 47830836371463)) (node (lf 1417379) (lf 53332287348761) (lf 3391869) (lf 1417379)) (node (lf 133603213615283) (lf 2007269) (lf 16241279011) (lf 133603213615283)) (node (lf 68723839311925) (lf 134156727763122) (lf 123159127523406) (lf 68723839311925)))) (node (node (node (lf 13355835527) (lf 175926223011896) (lf 136905641238745) (lf 133055940280416)) (node (lf 17044376608779) (lf 7584096335) (lf 3293509) (lf 17044376608779)) (node (lf 6715398561535624495238) (lf 8265118743802991411352) (lf 86871887822876) (lf 6715398561535624495238)) (node (lf 1396146124410372118) (lf 132506789404841) (lf 12214362166) (lf 1396146124410372118))) (node (node (lf 113810124955787) (lf 1745101) (lf 14020088509751603462204) (lf 133057014022256)) (node (lf 121508719730837) (lf 1089988771796639890) (lf 3375457) (lf 121508719730837)) (node (lf 129205167038635) (lf 68725987057693) (lf 102265185058846) (lf 129205167038635)) (node (lf 66524816023577) (lf 129758144315562) (lf 123157785346106) (lf 66524816023577))) (node (node (lf 14161207443) (lf 963883583378350214) (lf 3440927) (lf 14161207443)) (node (lf 864779649745649816) (lf 1540278906820018198) (lf 3285391) (lf 864779649745649816)) (node (lf 20267261994) (lf 1859683) (lf 12482723875) (lf 20267261994)) (node (lf 3959775259) (lf 1990771) (lf 128655746220096) (lf 3959775259))) (node (node (lf 118208171548823) (lf 15772246155) (lf 3277107) (lf 118208171548823)) (node (lf 1876137) (lf 136903762043093) (lf 86871619387416) (lf 1876137)) (node (lf 133603213598867) (lf 1612345848116068390) (lf 100067235512366) (lf 133603213598867)) (node (lf 106115557187765) (lf 68727597867123) (lf 131955220676686) (lf 106115557187765))))) (node (node (node (node (lf 1138823) (lf 1581239) (lf 134706483601589) (lf 14362124374)) (node (lf 118208171532423) (lf 15906480331) (lf 3522871) (lf 118208171532423)) (node (lf 1368103) (lf 136903762043081) (lf 105563317338136) (lf 1368103)) (node (lf 4094107701) (lf 127558852821158) (lf 117659421818926) (lf 4094107701))) (node (node (lf 145138219417606) (lf 12953526449) (lf 1121530463204868280) (lf 16242221170)) (node (lf 10537361555) (lf 1728595) (lf 3342667) (lf 10537361555)) (node (lf 7046897705) (lf 14832722075) (lf 105563585773596) (lf 7046897705)) (node (lf 12282388631) (lf 132506789159081) (lf 15369420854) (lf 12282388631))) (node (node (lf 113811198828687) (lf 12027736546106338197510) (lf 3293443) (lf 113811198828687)) (node (lf 19193389082) (lf 16443416787) (lf 3162467) (lf 19193389082)) (node (lf 6862972516324592599178) (lf 14832738461) (lf 123155906297886) (lf 6862972516324592599178)) (node (lf 136902151184565) (lf 130307900154029) (lf 131953878499386) (lf 136902151184565))) (node (node (lf 954862087519248530) (lf 15638143177) (lf 3195173) (lf 954862087519248530)) (node (lf 1368227) (lf 118761685926038) (lf 3375481) (lf 1368227)) (node (lf 132503030849705) (lf 1089999767986790562) (lf 13825761358) (lf 132503030849705)) (node (lf 102816351084699) (lf 63228563054643) (lf 13825065027) (lf 102816351084699)))) (node (node (node (lf 1335435) (lf 1532079) (lf 2039929) (lf 131955757547606)) (node (lf 7896026205551422750854) (lf 183623744045126) (lf 3408193) (lf 7896026205551422750854)) (node (lf 96218610196615) (lf 123709622493337) (lf 15369175064) (lf 96218610196615)) (node (lf 16443187381) (lf 1908841) (lf 128654538260526) (lf 16443187381))) (node (node (lf 11476770955) (lf 614467) (lf 1024059) (lf 131956831289446)) (node (lf 10671579275) (lf 16309199059) (lf 3162451) (lf 10671579275)) (node (lf 12416589993) (lf 14765605018) (lf 128653330300956) (lf 12416589993)) (node (lf 35737953558581) (lf 1925227) (lf 133053121708086) (lf 35737953558581))) (node (node (lf 1204243) (lf 118210990497927) (lf 3482023) (lf 1204243)) (node (lf 10671546511) (lf 14832803989) (lf 3424615) (lf 10671546511)) (node (lf 11611234445) (lf 1843297) (lf 131951999451166) (lf 11611234445)) (node (lf 7084382990303170461848) (lf 1974385) (lf 12885450816) (lf 7084382990303170461848))) (node (node (lf 47832447000599) (lf 13893214411) (lf 3162411) (lf 47832447000599)) (node (lf 368681) (lf 53332287348821) (lf 3539321) (lf 368681)) (node (lf 63225878470707) (lf 1876195) (lf 15436374118) (lf 63225878470707)) (node (lf 68723839311931) (lf 133605898215603) (lf 15704342595) (lf 68723839311931)))) (node (node (node (lf 4764917767) (lf 1433759) (lf 1693419988130267192) (lf 126458870415456)) (node (lf 972878684850667668) (lf 13893157006) (lf 3522881) (lf 972878684850667668)) (node (lf 127005875364007) (lf 136904298930329) (lf 133051108442136) (lf 127005875364007)) (node (lf 1396146674501828646) (lf 13282196226605860028456) (lf 11677958190) (lf 1396146674501828646))) (node (node (lf 11476885643) (lf 1679561) (lf 8389566557) (lf 133056611369066)) (node (lf 6862900449933387776138) (lf 14430134419) (lf 3490135) (lf 6862900449933387776138)) (node (lf 25841543503883) (lf 53332555767837) (lf 10940039198) (lf 25841543503883)) (node (lf 66524279136281) (lf 129207851638955) (lf 12482797626) (lf 66524279136281))) (node (node (lf 12013707411) (lf 127007486173319) (lf 3211529) (lf 12013707411)) (node (lf 123705863938201) (lf 1540279456911474758) (lf 3211625) (lf 123705863938201)) (node (lf 15906349229) (lf 15101296800) (lf 11678277678) (lf 15906349229)) (node (lf 4094124059) (lf 132506990739632) (lf 12885729344) (lf 4094124059))) (node (node (lf 47832447049751) (lf 15772278987) (lf 3457327) (lf 47832447049751)) (node (lf 1482915) (lf 66526426882073) (lf 3416479) (lf 1482915)) (node (lf 133602810945683) (lf 1892455) (lf 16644333688) (lf 133602810945683)) (node (lf 35738221912093) (lf 1099011914909499570) (lf 13825253454) (lf 35738221912093)))) (node (node (node (lf 11208417415) (lf 175926223011896) (lf 136905641107641) (lf 136354475212896)) (node (lf 32437673631771) (lf 794703) (lf 3342661) (lf 32437673631771)) (node (lf 8486322024707362447522) (lf 9150562459341049888920) (lf 10940022812) (lf 8486322024707362447522)) (node (lf 12416639155) (lf 136904835915977) (lf 113261912113206) (lf 12416639155))) (node (node (lf 113811198697611) (lf 1876173) (lf 3162371) (lf 136355548954736)) (node (lf 1302559) (lf 5973385299) (lf 3440993) (lf 1302559)) (node (lf 129204227498123) (lf 15101305045) (lf 105563719991326) (lf 129204227498123)) (node (lf 94300641405253634983526424) (lf 129207784521898) (lf 12483076154) (lf 94300641405253634983526424))) (node (node (lf 12013756563) (lf 1035941177416278150) (lf 3473695) (lf 12013756563)) (node (lf 319523) (lf 119311441748167) (lf 3375473) (lf 319523)) (node (lf 20267261990) (lf 106994141370980030466244642) (lf 12483584058) (lf 20267261990)) (node (lf 12685107371) (lf 7852679251) (lf 131954281152576) (lf 12685107371))) (node (node (lf 118207768879239) (lf 1053955576194228362) (lf 3359031) (lf 118207768879239)) (node (lf 1482925) (lf 119311441764505) (lf 10939990040) (lf 1482925)) (node (lf 6863008549520194945170) (lf 1612345298024710182) (lf 102266258800686) (lf 6863008549520194945170)) (node (lf 106115557187757) (lf 68727597867093) (lf 133054732320846) (lf 106115557187757))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1332323c2b505c9 0x13e422d464989f2 0x314325c48d08b7 0x193e27584748c9b) (w 0x194e0ad8651899e 0xa2a32ac0330529 0x13e42464657829e 0x196e32582228cb3)) (q (w 0x13b232ec0330091 0x13b62688417089e 0x89424bc453092d 0x1252330c4d50cbf) (w 0x198e230822508a2 0x1244332c4eb09d1 0xa5a334c4170ccf 0xd841c2466b8032))) (q (q (w 0xc2618482408cdb 0x139c337c4f908e5 0x13ac25f467182ba 0x105233ac4e90ce7) (w 0x116c25e46778722 0x113427484188cf3 0xde432484e689d3 0x134233bc3910cee)) (q (w 0x1964239467b889e 0x19f613b832a88e7 0xeb233fc2530521 0xc414a4681825a) (w 0x1a1613c832f0d07 0x56a231c45308c5 0x19bc26f4687821a 0x11dc271845e8d13)))) (q (q (q (w 0x1a3612182d68d17 0x1a3e29c81410a79 0xba2348c10d02bd 0x5f4009469380fe) (w 0x6d40cb469581d6 0x1a660f7821e8d2f 0x31a34dc18f0819 0x1ac064469d8d16)) (q (w 0x1a860c4817e8d3f 0x88c351c64b0191 0x1a9e18a83588d4b 0x1aa610582090a71) (w 0x1254260c4c30981 0x12ae27184aa8d57 0x4a226c44d0901 0x4a356c0a70152))) (q (q (w 0x158c00946af8af6 0x15b62b680128ac7 0xc222afc55f0025 0x113c23b430985fe) (w 0x124e249815f08ef 0x1062358c4f908fd 0x1ac424646b38cce 0x121235bc19b0d6b)) (q (w 0x1216230819b08a2 0x117435cc4eb0965 0x12c235ec2db0d77 0x113422e46bf89f2) (w 0x156e2ad80128d83 0x57c229c45308f5 0x16840da861288f7 0xbcc2d846c38ba6))))) (q (q (q (q (w 0x12f2362c5a30b42 0x13dc27a46c78d7e 0x13de228846089eb 0x187a258c6590961) (w 0x19662d185d5036a 0x3c424484f308cd 0x30e35e80c28913 0x11840af845108f1)) (q (w 0x5c4222847c88a3 0x15ac082444588d2 0x126c11a44618c12 0x18ac2bd810488d3) (w 0x3c4225846c8ad7 0x11b613c832e8897 0x15ee1b7837507e5 0xb9a364c6ab0445))) (q (q (w 0xdc00946cb856e 0x1b3e1b083ba8d9b 0x12a2368c4930445 0x1b0406044a989f2) (w 0x18cc1cc86408183 0x1b56255845e8da7 0x1b5e30783990c15 0xa5a36cc67b0969)) (q (w 0x193c24046db807e 0xb3c05e80668903 0xd402440678322 0x32205ec2970522) (w 0x14e42c381918d7a 0x193e13c832a859f 0x10bc2a881790a79 0x14d236ec5550856)))) (q (q (q (w 0x165a36fc1ef03da 0x322370c52103f6 0x12240df46638cc6 0x12262ab8012837f) (w 0xfc22b3c5670025 0x322371c36f06ea 0x482372c15f0d16 0x4b41ed412181ce)) (q (w 0x27c29646e78252 0xf6a374c5c30a96 0x113c27046eb84ce 0x161c1798594889f) (w 0x1bb61cd826889c3 0x1bbe0a681570779 0x892378c257052d 0xa9c19846f38926))) (q (q (w 0x115424682248deb 0x1a2634483d088ab 0x47a37bc12f02d5 0xaac120411f8256) (w 0x1bee12a82988df3 0xa5a1e5c3730795 0x12040b046fd8042 0x1194278843e8903)) (q (w 0x105a21fc0f1000a 0x123411146ff871e 0x18e40da85dc8e03 0x1c160fd82228e07) (w 0x1c1e0ae84730445 0xf6a384c2790529 0x11dc0ad416982d2 0x1c36162834c8e17)))))) (q (q (q (q (q (w 0x146222ac45508fd 0x160223fc1b3036a 0xcb2387c57d036a 0x1140a347118162) (w 0x1ab601980ab0d5a 0xdfa389c1b70831 0xdbc1b24715821a 0xe41df436581da)) (q (w 0xa8430d4717806e 0xcc01a83be8e33 0x1c760da82248e37 0x14fa38fc2a50bf9) (w 0x1c7c2fa4721836a 0x2cc15b83308e47 0x1c9e12482908e4b 0x884394c6b50331))) (q (q (w 0x1cb606081988e57 0xcb2397c1b700d6 0x13c425747318166 0x128a24dc49b095f) (w 0x11c24444a389e2 0x9dc19840478086 0x1cd606683588e67 0xba239bc1b70bc5)) (q (w 0x1cee18087398492 0x90416182c506a5 0x1cfe15085de8e7b 0x133a3a0c2b50661) (w 0x1a240af44cf89d6 0x1d0e1a0832e8d13 0xcaa3a2c3410481 0x7c429347478682)))) (q (q (q (w 0x1d26164824083e3 0xeaa3a5c26305cd 0xeae1ea83d90262 0x1d3617d83010481) (w 0xd5a3a7c25505d5 0xb24196475181a2 0xc4c12047538482 0x1d5e142832c8eab)) (q (w 0x1084214818f0815 0x1d6e16f83528eb3 0x16d23aec33f0e89 0x9bc149475f8422) (w 0x109409983a88ec3 0x6414947638842 0x1d9623b815c8527 0x66227fc4ff0025))) (q (q (w 0x3cc0094767889a 0x1da6240819c81e7 0xd421b1c36f06c5 0xad417346c98d92) (w 0x1db615085908ed7 0xc24349476f8b0a 0x1dc616683f08d27 0xa423b9c2af065a)) (q (w 0xbd41a8477584ee 0x108409984248eef 0x1d2e3a582ea8267 0xf84222c44501e1) (w 0x1aec16c4185830a 0x19e41a84779818a 0x1d5e3ab83308ef7 0xfe23bec06d0189))))) (q (q (q (q (w 0xe0c1b2477f82f2 0x1e061b083f08707 0xcb4195803904fd 0x66436080c88f07) (w 0x1e1e0fd82208f0b 0xf6a359c6b30441 0xc3c12047898732 0x6f4112478b862a)) (q (w 0x1d5618687548f1b 0x137e27c84df07a1 0x1df403682f50d79 0x1af612982ea89f3) (w 0x164a341c0390d05 0x16223c7c42b056a 0x1b040cc4791853e 0x12cc33983508d83))) (q (q (w 0xb6435d80c88967 0x1e4e03b80c28ce7 0x8d23cac39d070d 0x4543ca449f893e) (w 0xe1a3cac105079a 0xd4c2c447978046 0x1e6e04085008f33 0x15fa3cec6a10849)) (q (w 0x16423cfc58103de 0x130c25b47a1854a 0x130e0a28694896f 0xe441bc84df0999) (w 0x5fc0068146899b 0x1e8e217857e89bf 0x97c02d827b0025 0x14e23d2c2e505ce)))) (q (q (q (w 0x125c3c347a78422 0xa742c247a9898a 0x121e24c84868f57 0x1266172802105cd) (w 0x1eb614a801d0521 0xa4e3a782550525 0x14e435482110f3d 0x1e7e103879e8f5f)) (q (w 0x165c3d8c1e30f45 0xcac16683f50f67 0x1ecc3b947b58662 0x1ece3da83b307f2) (w 0xd4a3dac1e7028d 0x97c17247b785da 0x1eb413047b98932 0x1eae3d587bb8522))) (q (q (w 0x1e823dec679018d 0x162c3d982410786 0xcc26181468f43 0x1d8e18187628f7f) (w 0xfac3b184cd0b29 0x155c3df83bf06ba 0x1d8e2c685910b16 0x19da3dfc30306a5)) (q (w 0xd743df85950f6e 0x1d8c1fa83f907f6 0xa543d687bb0486 0x1dbc2c685910522) (w 0xa241e387a10b12 0x162c12082870786 0x16123b1c3c10f66 0xdc3da476f8542))))))) (q (q (q (q (q (q (w 0x44c26184de8f43 0xe841c283870046 0xefc0c68105081a 0x1d8c1b083f107f2) (w 0x1ecc1208287078e 0x162226fc58b0aae 0x3123b1c591054a 0xad43d547b380ee)) (q (w 0x90414383c30b22 0x16242c584df055e 0x1dbc3ad82908f57 0x1eec3b7475b8b22) (w 0x137c14382890eb6 0x137a3adc5910f56 0x162c3ad87ab0e7a 0x1d6c1e1873c8eb7))) (q (q (w 0x1d6e26f858b0f56 0x1dbe25f86b905b1 0x10a23d5c19f0849 0x4ae1d083870256) (w 0x101412083c70209 0x67c1f947b5858e 0xe8408983868f83 0x10140b983f28f87)) (q (w 0xaec366832e8f8b 0xa241c383bf022a 0x1ed412083a1050e 0x137c2c58557058e) (w 0xcba08ac75b06c2 0xa241e383bf0f42 0xd841578241050e 0xd8408a83f30d9b)))) (q (q (q (w 0x155c2c584df0eb6 0xe1c011825c822b 0xe323dac3850f43 0x1a041c647c784ae) (w 0xeb43cb4681870a 0x103401b80fb0026 0xa241f983bf065e 0xaec12086cd050e)) (q (w 0x155c08a8681055e 0x1d6c1b084df0b16 0x1b361cc8420822b 0xf0c3adc2af0481) (w 0x45626f858b022a 0x1c3c0db80db0a01 0x19541de44df8afa 0x1f261a087be8f2f))) (q (q (w 0x1d1a3e5c2710f75 0x127411a474784e6 0x1f36139832a893b 0xfc41fc818d0819) (w 0x9043a387628f9f 0x6f411047d18b16 0x1f5638782208fa7 0x51c3ebc14b07b1)) (q (w 0x155c3ab81e5006e 0x8d23ecc273077a 0x1f643e842358936 0x126e08a858b0482) (w 0xf523e8c3110849 0xcc23ecc379071e 0x4c3ce87db816a 0x109402d81a50f4a))))) (q (q (q (q (w 0x69617e82e70932 0x17c16487ab0f39 0xef4198832b03c2 0x1e963d8832c8f3b) (w 0x1e9c2bf47ab8592 0x120c0cc842f00ee 0xde42be84d109c6 0x10941c781ad033e)) (q (w 0x9140b687ab0842 0x161c3ce82770b0a 0x165c2c68557034a 0xfc41ae83f5022a) (w 0xef20d2c49b0806 0xeac2c844d18fae 0x9dc2c284e3853a 0x69408a858b0656))) (q (q (w 0xb2c3cc849b059a 0x165a3ccc49b059a 0xfd424d82c90f4a 0x78c05b479d8f32) (w 0x15c13e80bb0196 0xb441958355065a 0x162c2714057867e 0x5fa02bc0570b12)) (q (w 0x2dc0a3821501fe 0xcc40f0803700be 0x19f413b8345077a 0x32c02b85848197) (w 0x126c08a85570f3a 0x15e3cc83f5034a 0x1e5a065c7a906a1 0x6f43cd41a584f6)))) (q (q (q (w 0x15f2168c5810e1e 0x79c3d1449b80ee 0x138e2cb83f90ee6 0x1b3a2abc25305c9) (w 0x15c08a836109c6 0x1c3e139824089c7 0xd841dc858b09c6 0xf5202bc11500ae)) (q (w 0x6cc11244e38732 0x1e661a083528f2f 0x1cf602b858b0e79 0x4721b1c0ed06c5) (w 0xdd4205411d81ce 0xd9e07683668817 0x51a0c0c0eb0301 0x3ac0bf414781d2))) (q (q (w 0x1a6e1ba869a82ff 0xea2206c3750819 0xdc41d643a986e2 0xf361b983cc875b) (w 0x11a350c0eb0d41 0x39c08f4047807a 0xe4e1b58392823f 0x4e2136c22f04d9)) (q (w 0xdac1ca413981c2 0xe5e1b58396872b 0xaa20b8c0e302e1 0x8b412342a98462) (w 0x396072835e848f 0x6121afc0e90d59 0x2c3ca418586da 0x111e22380048d5b)))))) (q (q (q (q (q (w 0x12224c4490009 0x110c00244418882 0x110e23280f0800b 0x3c2232c46701e1) (w 0x13ac22c40f188d6 0x119e27884c688b3 0x11ba235c4f10941 0x13cc220446f89e2)) (q (w 0x119627984648883 0x1322002c4e50009 0x12ec22344a189ba 0x127625d849c888f) (w 0x4a224c48b0891 0x3dc00940e781ce 0x3b6076801281ef 0x4a074c0e90025))) (q (q (w 0x3d400940eb81d6 0x122e29b801281eb 0x4a25dc56f0025 0x147c00944c78ae6) (w 0x13762bb80128993 0x412009c5710025 0x3c082400b8016 0x460088104801f)) (q (w 0x3961b4823301c9 0x612082c36f06cd 0xdcc35640e381c6 0xd9e36c8378830b) (w 0xdc0f28657028d 0x9cc1de8341065e 0x5fa1b4c73d022a 0x68435044e58236)))) (q (q (q (w 0x3c00580ea8343 0x13c60f6822089d7 0x1e12279c28907b1 0x8142bf451f80d6) (w 0x163c21685968a6f 0x9bc3dd436986d2 0x15c616287708adf 0x15ce1f982c707f1)) (q (w 0x31a2bbc0770f09 0x14e232bc28f0daa 0x5541e546ad818e 0x112a1e5c3d507b6) (w 0x1bc424446d983f2 0x1a36153868c8de3 0x199e11286670835 0x3c008800b0911))) (q (q (w 0x1aa4103849a8e7b 0x1dc6216858e8937 0x1de23cac22b07b5 0x125c110477980da) (w 0x162c19f82408f37 0xf323d1c3530f3b 0x1ea61df87a582a2 0x1a417447ab8772)) (q (w 0x1f5e24e84d88f63 0x1f7617b806d0ce5 0xb9c24c80590911 0x11741ef84e88fbf) (w 0x12221efc77d0ef2 0x1de619486830f5a 0xf8e0cc83e30831 0x15fa3f0c57d09be))))) (q (q (q (q (w 0xf7c29c80b10866 0x163a1efc09b037a 0x1f8416c47e38862 0x113435c8665040e) (w 0x14e4036877d08ba 0x12343c6477d81aa 0xf7c2c0478d88b6 0x140404d83570efa)) (q (w 0xb0c1878587065a 0x9043d182ed05f6 0x164c2ca879d0b16 0x27c063430f86d2) (w 0x90418687a287bf 0x1eaa187c30f0b16 0x26c3d9477d84ee 0x1e8e00e82ea8f3b))) (q (q (w 0xe4a39ec58b0e79 0xe6c1c24393824e 0x1f3a3d5c361049a 0xd841dc47e186c2) (w 0x1f84346866c8fcb 0x8dc11c839b0796 0x4541cd866c8d1b 0x1f9e143827e822b)) (q (w 0x162c12082af00ad 0x10541c984188fd3 0x1fae05384888727 0xf0c3f6c2730771) (w 0x1fc622584da8fdf 0xe6c3f282730fd1 0xd3208ac66d022a 0xd423f9c7410152)))) (q (q (q (w 0x1fca3fac2210d56 0x15c13e82370472 0x2a43a047f3856a 0x1fe613e832e8fef) (w 0xdc1df47fb816a 0xe1a3fec27d065e 0x3223ffc38d04ca 0x1dbc1a8480180ee)) (q (w 0xd741d987d88edf 0x163c02b82390f9e 0x1f662c58597085a 0xba2401c33d06a1) (w 0xf840cc480584b2 0xcbc03082bc900f 0xd0413987471013 0x3641ab480b847a))) (q (q (w 0x203e1028580901b 0x1ffc12886e70239 0x1f4a08ac361022a 0x4f41e646e18dc2) (w 0x125c370880e8fa7 0x140403782db0972 0xd641a182ed062a 0x8342be836906ae)) (q (w 0x89425882da8dc3 0x1edc18a850100de 0x20043d344b186a6 0x14843c3848d08b6) (w 0x15f41b484b10686 0x164c106859509be 0xb3a258c29f0b12 0x14e4280807705ee)))))))) (q (q (q (q (q (q (q (w 0x12c42c080d501b6 0x4542c682450dc2 0x161c2ca820d0afa 0x10bc2bf842d0b1e) (w 0x165c215859306d2 0xee206ac29f0b12 0x1db208ac3bf0fa6 0x93413440d581aa)) (q (w 0x10ac2c942cf8736 0xc041ac44b18b2e 0x1406180835289bf 0x162406a84b106d2) (w 0x2d43ef46e1853e 0x1f6421787410afe 0x1e1c2c6848d0c92 0x1484121824d05a2))) (q (q (w 0xad41a182e505ce 0xc042c085970b2a 0x1b8406a84b106d2 0xf2a06ac29f0b12) (w 0x1db2168c2370736 0x10bc29b40d581aa 0x90206ac59701aa 0x1e921a2c347068a)) (q (w 0x14861dc83bf0512 0x47229bc0871009 0x16361c383850046 0xe1c09584290346) (w 0x1b861e183b88347 0x9023d2c3a30481 0x51a3d3c30705fa 0xee41df83c7006e)))) (q (q (q (w 0x1f4e04488048f6f 0x1f661c282630f69 0xc4618c83110481 0x1b343efc2cd0eb1) (w 0xe8c3ac480f8732 0xf0c1ea47598472 0x2026404832a9023 0x1db2409c3530f21)) (q (w 0x204c1a0830f0eb2 0xc3e2c580d50f22 0x1d54181880b0fc5 0x3542c58791061e) (w 0x4bc1ed430f8b26 0xf541e2873d0edb 0x1f8e095858c8e7b 0x1312409c2bb07f1))) (q (q (w 0x1ac062465f8cbe 0xa24143832a902b 0x10140ba83f4902f 0x10a4202873c9033) (w 0xd840d1481b8842 0x101439e83ca8347 0x16441d184210852 0xda418982370542)) (q (w 0x35606a8791061e 0xc3e07284670885 0xa422c8c0070115 0x10ac2cb473d84e2) (w 0xa4413187ba8f23 0x207e161867c903b 0x19fa410c2771039 0x11c356482384de))))) (q (q (q (q (w 0x20960a881468d5b 0x19ae12a866b05d1 0xa42413c2c70481 0xb1c33e482984f2) (w 0xd14197482b859a 0xb5c00b8246905b 0x19541df401785b2 0x207a417c27b048f)) (q (w 0x92c148481f8592 0x20ce13b867e9063 0x1de2370c2710dc1 0x9dc33e832f00c2) (w 0x1ef63de83508ef3 0x15a33ac67506a1 0xacc12048358492 0x1e7e106879e906f))) (q (q (w 0xd3241cc2850e91 0x8dc11c87f30fd6 0x15c33e82930662 0xa523f5c2b504ee) (w 0x100c1f847f384f6 0x20d641a82e49077 0x20f615d80b30661 0x19fc41fc28707a9)) (q (w 0xb7c14848418732 0xc1c3b8827100ae 0x3542c2858b0f4e 0x90416180569087) (w 0xd8433686e10496 0xe64216858f0b16 0x1d8c25880d50b0a 0x20842c740578b2e)))) (q (q (q (w 0x210c02b8821885a 0x165c06a85850962 0x9041d183ca80af 0x165c3c788349087) (w 0x1614258878f8ee2 0x20d602b859701aa 0x1f2a0d1c3990345 0xe8c3f447cb846e)) (q (w 0x16140d187cb1036 0xabc1f847e981aa 0x165c3f487709037 0x1d8c2588057106a) (w 0x1fac3b840578b2a 0x165c06a85850962 0x17c35686f08b2b 0xfd4327832d0136))) (q (q (w 0x161416582c90586 0x1a3418d46ad81aa 0x1d8c258858b0d5a 0x15c20785950b0e) (w 0x12f435f84c508c6 0x2084176858906a2 0x16542cb80d50b0a 0x3543c785848637)) (q (w 0x126c064458b8b2e 0x20fc1e5449b8d52 0x1ebc10a87d48b2b 0x88a346c5810a72) (w 0xb6c03b857d0f3e 0x1dd43b846a98486 0x126c2c0868d0d52 0x125c06a85850b2e)))))) (q (q (q (q (q (w 0x12f435f84c508c6 0x103c270858706a2 0x12c42c4831b0b16 0xccc3bc405780ae) (w 0x15e06a858500ae 0x1dc2158c2b10659 0x155a02bc59700ae 0xc6e12982e900ba)) (q (w 0x126e03080590d79 0xe1a258c39f04d1 0x1ae416e44e18dce 0x2004198845d054e) (w 0x14e4341858700ee 0x11c24482430492 0x1eb414882950afa 0x15fc13b820d107a))) (q (q (w 0x1614216842f0b1e 0x164c1b4859701aa 0x2022023c0570f22 0x15e3aa83030682) (w 0x35615a824905c9 0xfca1b4c28907a9 0xd84340448986c2 0x7c02e80e68afb)) (q (w 0x168c14f859e8aff 0x161612a82e88b03 0x4e22c4c2a50b45 0x167a221c44308de) (w 0xa7c2d1446f8542 0x32e19e80ca8b17 0xcf60fd833d0d91 0x16b22c4c5890b59)))) (q (q (q (w 0x6f42d8458f853a 0x1a361b083be8d03 0x1fd2354c42f0b31 0x31a356c2f9037a) (w 0xd2412046e78cb6 0x1bc61a983498696 0x169c008800f0ab5 0xb0c1f847638016)) (q (w 0x1dc61b082c38596 0xcaa3a2c2c90e89 0x6423bcc32f00c2 0x169c3b1419180da) (w 0x199e1c886668ec7 0x1e3e3f283610f51 0x1f643c8c2670481 0x204a3cfc3610ee2))) (q (q (w 0xfca3d4c55b0d2a 0x156a3d7c175080a 0x14323eac0590d06 0x1fa60d986590616) (w 0x10823f5c26f0521 0x15fc17447df8fbe 0x11ec26a47f585ca 0x1adc112437f86fe)) (q (w 0x1ade02d80ea88f7 0xfe41f8818d02fd 0x11ee0d9847a9043 0xbac173826304bd) (w 0xfe241fc2b7106b 0x6341fc4845856a 0x10fa0c6c2b507e2 0x5fc1fc443f8292))))) (q (q (q (q (w 0x1d4a423c2b5031a 0x4b408e47538eae 0x168a08ec385071a 0x20941dc43858fd2) (w 0x1d2c3a947e9877e 0x20c27f482585ce 0x94c1c644ff8a16 0x212e12682409093)) (q (w 0x56a426c277077d 0x1ac40cb447388e6 0x55c1e6484f891a 0x6c00e838c82af) (w 0xb9c126875290a3 0x934174475385d6 0xb1616282bc90a7 0xe1a42ac10d0c2d))) (q (q (w 0x99413048578732 0x986131826090b3 0xf5242dc78b06b1 0x1e44211485d8746) (w 0x1e460bf86a10206 0x3e409783db0799 0x9041338423039e 0x8141dd83730622)) (q (w 0x18c3c881e10f5e 0x1e4616183f307e2 0x217e1dd8287077d 0x21862e3842f0c81) (w 0xa84431c42f0c05 0x219e15085b890cb 0x219a434c42f0bc9 0x219e430886590ca)))) (q (q (q (w 0x18c0f080e90f5a 0x47416f825c90d7 0x21b60038143105e 0xa1c1e183a910d6) (w 0x7840bf80fb046e 0x108c3f6806310be 0x1e4442f81e10d42 0x1e461f983f100c6)) (q (w 0x17543f6c29d0ba1 0x215642a85a290d7 0x1dc16c486f853a 0x1d0e139874290e3) (w 0x167c2d6829d0b45 0x21d614e862e90e7 0x1d6a43bc3c50775 0x13ac350813d10be))) (q (q (w 0xdc409984250312 0xfc403187910842 0xa742a3487987e6 0x21f62a7854310f7) (w 0x9443fc0690cc5 0x12e08f81ad0096 0x21f4025886b0bbd 0x83c102835301d6)) (q (w 0x1df4191827d0422 0xfcc1f880630d42 0xefc43c839f04ca 0x1a8409e887710be) (w 0x4cc212818909d6 0x18c3c8842106e2 0x150a025c3f307e2 0x1484197411f853a))))))) (q (q (q (q (q (q (w 0x157a099c03b006e 0x1e462e0800f0016 0x1e4243cc29f0b71 0x3c24547918022) (w 0x152400885490016 0x220e14f85d09103 0x97233ac6750831 0xd841c648858ffe)) (q (w 0x176c12285d2910f 0x222e1b083869113 0x16f2446c64906f5 0xa7c301488f90f2) (w 0x17fe14f85fe9123 0x1c7a449c29f0b79 0x107c1fa471f853e 0xae441a441f85ce))) (q (q (w 0xcc43ab827e912b 0x1c8c38f871884ff 0xb9c24c808a8e33 0x1c8e0a888808e3f) (w 0x225e13e80a9065d 0x138244cc42f0a79 0x15cc12044e1874e 0x154429e87ef02ea)) (q (w 0x10b4215842f0a9a 0x2da44dc5550a92 0xa7c2a1489d8072 0x59e0b383da913f) (w 0xcb23b6c76d0851 0x1f0402548a18156 0xbc14547c186c2 0xef41d480f9028e)))) (q (q (q (w 0xbe109820d0fca 0x9c42a1835310f5 0x19b2017c54f005e 0x1fa2451c26704c6) (w 0x44c088817f001a 0x10142618881114b 0x229e1b083f107f2 0x4ce03181330915)) (q (w 0x44c15d886d0915 0x4cc1f984051102 0xf1c1b0885f114e 0x1dc412082710fca) (w 0x4cc1f941138a92 0x44c1c3413387e2 0x9043708133083a 0x95c1b085490ee2))) (q (q (w 0x4ac44041138496 0x21b61b084050267 0x18c2458361105d 0xd84089886d07e6) (w 0x9c441b411384ae 0x54409f87e50916 0x92c12b85490226 0x904159848a8227)) (q (w 0x44c1df885f04f6 0x92c12b83610a92 0xace1d083868227 0x1f941e388a71102) (w 0x1014120885f04e2 0x152408983f10806 0x44e125825706c2 0x1f3c15d882f0915))))) (q (q (q (q (w 0x20de1b08549047a 0x22041ce88a5070d 0xefc3c781510986 0x19f2436c3610fca) (w 0x20dc1208571055e 0x152412b824b0226 0x1d4c12e411386c2 0x51c08887ff106f)) (q (w 0x44c1b085491102 0x99441b48a58076 0x229407c813b0b1a 0x5dc0bd805f00b6) (w 0xd842a4800900c6 0x1b740bf48a58226 0x90415783f1080e 0x2294245825104e6))) (q (q (w 0x1b7601d83610a92 0x152413987730481 0x1a540f3825106c2 0x122a0f3c03b0dba) (w 0x122a36ec2590572 0x15cc38782510576 0x152401d81e707f2 0x9f424541e786c2)) (q (w 0x9443e788a58576 0x22a61b085490472 0x2402f805b106d 0x3e443b83ac906f) (w 0x122c12c81850f6a 0xabc1f88407106e 0x15cc1dd811304fa 0x79c42f88a90482)))) (q (q (q (w 0x21b20f3c3610a92 0x15cc15683f1080e 0x1b743e78361047a 0x79c1b0854904b2) (w 0xfc42038184906f 0x153a0c2c23d055e 0x61412087ef0542 0x44c2a1854904ba)) (q (w 0x79c1df87e502a2 0xdc41b418586c2 0x79c1df81850e82 0xf6c2a7418586c2) (w 0x10bc2aa48378542 0xefc0a2886d8a7a 0x1f3a0f3c36103ce 0x9440f3848b0576))) (q (q (w 0xd842a481850472 0xefc0a88132830b 0x98c12888a50fca 0x4ce0c2840506c2) (w 0x217c3f283a10e45 0x4cc120870f0f6a 0x44c1b085490dba 0x4ce0c284050806)) (q (w 0xe841c38023114d 0xd843f281511102 0x130c0a341e7830a 0xe841c380230222) (w 0x1b760c283611102 0x1634011817b0915 0x1efc43d4723870e 0x5fa12ec54304ba)))))) (q (q (q (q (q (w 0x107412e8009005e 0x3e409e813b0e46 0xa1c271854f0dba 0x90442f81e7050a) (w 0x101420181130a92 0xbe1b083f9030a 0xbc12886951131 0x15541b0813307f2)) (q (w 0xfcc0b9804a805f 0x1c3a0f3c3610267 0x84c21287e90ee2 0xfcc031817f033e) (w 0x12a12ec36107e2 0x9440f3825d02f2 0xfc41f980630916 0x6141b08549005e))) (q (q (w 0x4fc13e83be805f 0x1f0c4408361005e 0x5e61b0818502e6 0x98c1cf820f0fc5) (w 0x5fc261885f0482 0xd842a48403080a 0x614017800d000e 0xd840bc804b02f2)) (q (w 0x4a441b4179830a 0x79e2a181511102 0xbc00388a5077d 0x9461b0817907f2) (w 0xec3f2811303cd 0x4fc44083a1070e 0xfcc202802f04a2 0xbe1b0818502f2)))) (q (q (q (w 0x44e1e1839b0481 0x44c1d682370f1d 0xfcc2b9840502f3 0x1f9408e888102e6) (w 0x1c01d8143027e 0xd841c6812d0a92 0x122a09fc02f0cda 0xfcc0a380630232)) (q (w 0x50e20287af07e2 0x5d42458119028d 0x5ce1f883f300c6 0x50c0b9840702f1) (w 0x15240a883b51102 0x19b41b0838d025a 0x51a0bcc13f005e 0x56a0c2c117041a))) (q (q (w 0x6d420b84ef08a6 0x14e40a382050a7e 0x4d4083866d071e 0x61429d855307f6) (w 0x4fc07f814302e6 0x50e1b0802f071a 0x50c0ac842f0d1d 0x139424541438aaa)) (q (w 0x1c3a0c2c06302e7 0xfcc2b9840d073e 0x1f9409f8549030a 0x50c440813d02f2) (w 0x19b41b0838d025a 0x5ec08e4179805e 0x5ce1c681730012 0x4f40b9817907f1))))) (q (q (q (q (w 0x4fc0a188810276 0x19b41b0838d025a 0x83c0bf413f805e 0x1a2208bc0ff022e) (w 0xe34083866d071e 0x4fc1dd83c1005e 0xfcc08b853906c2 0x4b41d68239081a)) (q (w 0x153c017866d071a 0xeec42f83cd01fe 0x206a08bc361027e 0x45c1cf82410806) (w 0x217c017866d0a92 0x220208bc361027e 0x45c1cd88771136 0xbc336838d025a))) (q (q (w 0x15ca08bc361027e 0x21dc089888102ee 0x19b41c6812d0a92 0xd8409f83bb005e) (w 0x100c2be4113822e 0xe7c120412d8472 0x18c1f8812d0f9e 0x217c017866d0a92)) (q (w 0x44c08b8361027e 0x103407f83cc822f 0xfcc2b98241073e 0xeec42f8113022e) (w 0xd84017866d027e 0x84c090402f8a92 0x172c17b85048227 0xb9413287b8822f)))) (q (q (q (w 0x4fe0178550825b 0x10a20a1c3a507b5 0x3220b9c2e504ca 0x16ca0bbc3330ef6) (w 0xd0c1ab41799006 0x79e1808744830b 0x1d62128c01109d5 0x86c1c2425d8476)) (q (w 0x5ce1838172850f 0x15ba1c2c6e30f9d 0xc3402b4407846e 0xc362e0879080af) (w 0x10762b9840d07e5 0x2da261c0190f45 0x1e82272c0070012 0xa52275c66d06c2))) (q (q (w 0x9141be453984ee 0xdc41b983d686fb 0x180c122863287af 0xe1c3ff83ac8a87) (w 0x15be15085f88a93 0x1a262fc829d0c2d 0xe4631983910c89 0xeec1dc803b028d)) (q (w 0x1b763f883948d1f 0x1b8e1dd885f0799 0xcc2387c8850719 0x1eb2082c10507de) (w 0x227c2a3472384ee 0x1d661a5874c8e8b 0x3b23bdc2a10c05 0xdbc005800f0022))))))))) (q (q (q (q (q (q (q (q (w 0x1e8600880e68f23 0xa52163c2c70815 0xad41f8416582ca 0x1e8e15a84988817) (w 0x1f6a3e1c0ab065d 0x98c3a447cf84fa 0x1eea3a4c2e705d6 0xbc2a647bb84ee)) (q (w 0xbe215842d0aa2 0x1e423f1c16f0331 0x1d020e0c1c10386 0xd620e1c0370076) (w 0x21c27f47f181a2 0x2c00944ff85a6 0x206e3128011001e 0x46008800b01d1))) (q (q (w 0x20de2fc810d0b3d 0xdea43dc4350abd 0x1632328c15f0ca2 0xdcc1ea48818732) (w 0x1f5c1cb488586e2 0x1dc035850a8faf 0x14f403685ba9133 0x1b42d0489b8a0a)) (q (w 0x1b92452c8990a06 0x14f403588a7821a 0x18c2454c5050b86 0x2092455c5b1021a) (w 0x99c32348ad856a 0x9e4096426784ca 0xfd41c0805b01d6 0xb342b887a30c8e)))) (q (q (q (w 0x1d0413382411072 0xad41968757115a 0x22be03b819a825b 0x117a458c1b30441) (w 0xdc421047658eca 0x1ca43cb48b386ea 0x16c17347298366 0x22de1528604916b)) (q (w 0x1272187c401061d 0x7d436c449d866a 0xce419a849e8db3 0xce619c849c866b) (w 0xdea24ec1190f8d 0xaec39847c7821a 0x22ee13b87789173 0xaca45ec3990845))) (q (q (w 0x35c1ab41118222 0x2da45fc52b0567 0x9c41de48c1806e 0x100420b48c38786) (w 0xf0c13983bc918b 0x23261a1880c918f 0x182a37fc3fb0dfd 0x1e2c1a944898912)) (q (w 0x7b60f686e68f17 0x31210ec64d0439 0x1d9a465c45b03b6 0x74e062845d03a6) (w 0xd6a3b3c8cb0331 0xe8c1ed435b81ae 0x9dc12387e8919b 0xe5e1cb837a848f))))) (q (q (q (q (w 0xf6437582890481 0x16ec21786148dd7 0xe5e0728396919f 0xd2c468c75506b1) (w 0x120434b434b86ae 0x234e45285448903 0xef2375c2c90dd5 0x1e9246ac14b02aa)) (q (w 0xf261ec83db0792 0x3ec07f816b07b1 0x204e0bd88128f4b 0x58246bc8010b35) (w 0x2366064868b8d16 0x236e246845b1001 0x1eca46ec1b10449 0x18da360c0770d82))) (q (q (w 0x14a231bc42d0856 0x91438a48df83f6 0xfb41f7804a91c3 0x16a41cc85ac91c7) (w 0x239e216861891cb 0x1c72474c42d0b65 0x1a0428148eb892e 0x1cdc283468188fe)) (q (w 0x1bc27e473788fe 0x21da476c2d3114a 0x3c00848ef827a 0x23c635d88008023) (w 0x1f9a479c3a507a9 0x17423f3c03b076a 0x7ec32048f58e7e 0x10ac30848f78a62)))) (q (q (q (w 0x23ee37b842891f3 0xcde19d8337093d 0x1912032c065012d 0x154071433b8e3a) (w 0x38e177849e80ab 0xdb61b6836b0829 0x1aca24fc3990851 0x31a47ec43b086e)) (q (w 0xa742e348ff8eca 0xdf6086837c8b8f 0x18d6320842d0c69 0x24060da82f30835) (w 0x1182481c29d0c05 0x6d430042018402 0x41c36849058b3e 0x24262028422920f))) (q (q (w 0x42485c42f0b69 0x10d440d490d8296 0x10c4306481b861a 0x10c431d46118c22) (w 0x16e421a85fa8863 0x172c21a8638921f 0x153421a853c9223 0x171621785c49227)) (q (w 0x245621a842d0b99 0x245e2cc84350b55 0x15362a6842d0aa9 0x1c2e22f810d0e15) (w 0x21e643c842f1121 0xc36186842f0ad5 0x10cc48cc42f0c85 0x173421585c89237)))))) (q (q (q (q (q (w 0xbe42e5491b9236 0x1a340a887e4923b 0x146c17c8644923f 0x247648e850485f3) (w 0x6422e2c9150b89 0x10c43214921848a 0xfbc29044318c6e 0x18ea31bc32f0662)) (q (w 0x18b248ac9150b8a 0xe12491c5c3086a 0x20ac34d49258586 0x20ae415840c8d37) (w 0x1e82493c145077d 0xc82005c00f0016 0x3e17382eb04c6 0xefa3d0c29d0bf1))) (q (q (w 0x10ac2b5492981d2 0x24b621586149257 0x4b203ec07d09fd 0x654476412d86e2) (w 0x1b761b586dc89ff 0x1baa1e4c1010791 0x54400843d787ae 0x23b614f85fc8dd7)) (q (w 0x24be2e182450b71 0x2272498c4330a09 0xfe4196832b02f6 0x24d608b85ba9267) (w 0x16ee2dd82f30b79 0x190249bc03f0fe5 0x10ac32249398856 0x1ec612187b09277)))) (q (q (q (w 0x1ee20b2c1650779 0x24f615a87470e9a 0xe1249fc2b50655 0x24ce15a89330ae2) (w 0x18724a0c29d0acd 0x172a4a1c5bd0866 0x16ec2e549458866 0x252602c80e8928f)) (q (w 0x1b8a4a5c2a510c1 0x3ec090494d81d2 0x48634d882b0356 0x1b424a7c20d1295) (w 0x11cc111495183d6 0xa9c199876e88e7 0x233a3b7c331065e 0x254e17682f305ce))) (q (q (w 0x1c224aac4330b71 0xec32a4957807e 0x3dc075841c8077 0x98c04b465581da) (w 0x222644485d092b3 0x18524adc20d1235 0x83448a48f991f2 0xb343d2840c92bb)) (q (w 0x5ec1fc83f50766 0xcb4198827d0caa 0x256c4a7895d040e 0x150c217892e8f4b) (w 0xb5c1218291125f 0xccc1a884bd0d7e 0x233c13e82f3065e 0xa9c15d82b50caa))))) (q (q (q (q (w 0x257c10987a492bf 0x1e964ae895b041a 0x257e02f806107f1 0x258615383330655) (w 0x1ae425e82d706a2 0x258e063845d08b6 0x26c01c80af1226 0x21ee43d80129227)) (q (w 0x1a0c48782451225 0x233c179887b1246 0x24ca43dc7a5041a 0x8543bf80eb0152) (w 0x257c43d82b5108a 0x1dfe3d2895b06c6 0xbcc497896310d9 0x1ee243dc8cf0fe6))) (q (q (w 0xd3411c82c90a72 0xf0c43d82b50656 0xdc05780a9077a 0x83432a80390062) (w 0x253c3d2809b069e 0x8d243dc95b0efe 0x8c416082a90506 0x12f41b682d706a2)) (q (w 0x117422d86650d72 0x484497886d018e 0x254c0908835119e 0x18405980ad07ea) (w 0x21ec027805f00b2 0x1dfc1ee87a50136 0x195a030c21312b6 0x84c3f4412184d6)))) (q (q (q (w 0x9d613a832a846b 0x23ea158c0ad0561 0x5040b542c1878a 0x216042883e86db) (w 0xc6c3fa80ed1091 0xadc398431b84a6 0x9d613a87828e63 0x234a3bfc2710e99)) (q (w 0x92c25844ff89fe 0x1e9614285208963 0x1e0a3fac46f0b59 0x253241fc23d055e) (w 0x844467484981ea 0x2126076884890f7 0x14e23fcc0af0ff1 0x1eb442448d3819a))) (q (q (w 0x212e425864691f7 0xdb2487c3990fb1 0xeec1ea81310296 0x2214421414b87b2) (w 0xe1c094814286db 0xd520a1c8810732 0x1cdc2cd435581a6 0x176c453859a9087)) (q (w 0x6417448818a7e 0x6cc3314913803a 0x1902499c06b1247 0x1ac3264641853a) (w 0x1014366464d9162 0x253e14483aa929b 0x254e14288d509e5 0x6824b1c0db06b1))))))) (q (q (q (q (q (q (w 0xe041f841a180b6 0xa7431043f18842 0x1a4e127869292cb 0x3124b3c6810449) (w 0x58c0b54969890a 0x237e46f860292d7 0xd6245ac8b50e3d 0x1d641ac496d860a)) (q (w 0x25be06b834a8eb3 0xe8c42e82c11199 0x1e5e3cb851a8583 0x25c6317810d0b59) (w 0x1c724b9c06b08f5 0x322249c10d0926 0x6d43314485890a 0x25de08686f292eb))) (q (q (w 0x25e6086806b0909 0x13fe45284ff0a75 0x1a821b3c36705ad 0x3fc0b546a1833e) (w 0x1da6086876882d7 0x322268c3c509a1 0x1aec16e497b88c6 0x25fe00e826892fb)) (q (w 0x15142d088a70c15 0x127c0c782c69303 0x63c0e742c78d9a 0x73e0fd86a4831f) (w 0x209a0f6c09f03d9 0x209e21484250746 0x10fa3b2c7650191 0x1440158015024a)))) (q (q (q (w 0x324063815f02ba 0xae0c3846308a6 0x10fe27181550f11 0x88a36ec1270db9) (w 0xae24b82250056 0x1b923c4c38f1201 0x260e086890180ee 0x22be22e844d115d)) (q (w 0xcba4c2c2630ee9 0x17413f49878162 0x1842f149898166 0x21c04185629317) (w 0x25f64be80c4931b 0x42478c8f105b9 0x1f2a008c1cd0392 0x73642e824109c6))) (q (q (w 0x210a4c7c217008d 0xe3c21048438d02 0x1ed61cc87b49323 0x1b5606486d5051d) (w 0x672482c9050ba1 0x83c02340c18182 0x265606385449327 0x265e353834906ad)) (q (w 0x2666034865b0189 0x248a100c2030401 0x142a101c50b09fe 0x6b40d98429062e) (w 0x71e0e389089337 0x7f60fe81ff08c1 0x63e210818f0851 0x198a0ffc42d0c29))))) (q (q (q (q (w 0x6bc379490989fe 0x1b4446e81f701e2 0x12342b486070ba6 0x111c102815f0cde) (w 0x17a42b488cf013a 0x11e427b899500a2 0x2604039810d02be 0x15142d083770b0e)) (q (w 0xa944b7860480e7 0x8142e986f30d86 0x260427f80730a56 0x4341bb8609119e) (w 0x233c10885870b42 0x3c610288ce80e7 0x80e2a282030b41 0x241a031c0630301))) (q (q (w 0xd8429587ff03f6 0x10b4306875d0686 0xa9430288f90c2a 0x174c039860b0c12) (w 0x1dca0c0c0f10b0e 0x217c4ca82410136 0x41c09a845b0ffe 0x1c143688707091a)) (q (w 0x22fc1b0860903f6 0x182c30a842d0c1a 0x174c43d820300e6 0x1ce0c080f10b0e) (w 0x1cc308880b0f15 0x174c43d82030c12 0x1ce45b818101e2 0x105a0c0c2050ba5)))) (q (q (q (w 0x19ec273837b061e 0x1ca101c4830d62 0x1e1a039c8cf041e 0x103c2e986c30cd2) (w 0x111e06b8996861f 0xcb2241c20f119d 0xfda1f6c3ed03c6 0x5b41ae87ef0eb6)) (q (w 0x10b40cb837b0c1a 0x43424686b10c92 0xe9c361860b0442 0x18242d083a5073a) (w 0x1cc307861511f2 0x11f21d3c5d3071e 0x14c0b880e50942 0x4340cb819b06f6))) (q (q (w 0x10b4306848900a7 0x5c632486b107ba 0xd843c087ef0eb5 0x53443b43f78736) (w 0xdec0c1835d08c2 0xfdc305810d00a6 0x1ac41c783dd0c12 0x1234216860d0c92)) (q (w 0x174c30a81d10f0e 0x18320a6c2010a56 0xc4421681df118e 0x1b0c0d984250a16) (w 0x174c1d3814d035a 0x185447c86090b42 0x7ac46780730c1e 0x105c2008052829b)))))) (q (q (q (q (q (w 0x77e332844d099e 0x18120a6c0f10299 0x142c17683171006 0x168436181b3084a) (w 0x264a1d3c5d30c2a 0x14aa0a6c8cf029a 0x184c0fe8201061e 0x233c30586d7073a)) (q (w 0xe3c30a80730c1e 0x12420fec14d07f6 0x174c361822103be 0x23e41ee81d10b42) (w 0x80630988cf0c2a 0x7f40f5838f01e2 0x11840a983c883fb 0x183c0fe83a50806))) (q (q (w 0x5340c988f900e6 0x18541078587085a 0x1994462414d919e 0x1c74246849102e2) (w 0x185447c81d10b42 0x54e2e9838f119e 0x168420b88eb09dd 0x21da0b8c5d3071e)) (q (w 0x77c306860b06c2 0x1c741ee8491085a 0x54c0f0817508c2 0x7442d0817107f6) (w 0x1cc307861511f2 0x161c2e9838f02a7 0x1b0c30988cf041e 0xe3c0a988ce82e3)))) (q (q (q (w 0x54e36185d30c26 0x14a0b8c0f102e1 0x7d421c820309da 0x161c086820103f2) (w 0x174c361842d041e 0x48c1ce860b040a 0x15a4303861302e2 0x23e41ee81d10b42)) (q (w 0x233c039860f0c2a 0x19840294171871e 0x12341ae888c80a7 0x1184110813d10ee) (w 0x14a09ec18303ea 0x4340e8813d08aa 0x9cc3e14053875e 0xc4429584f3027b))) (q (q (w 0x233c3048425074e 0x134c26080730c1e 0x434025835d06f6 0x6b40d9850b0436) (w 0x5c41d286d700a6 0x23e41ee8615071e 0x233c2d080730c1e 0x100c1e484608097)) (q (w 0x12c0c04053880a 0xe9446788f900a6 0x12e03981710c1e 0x12c029c42d0c19) (w 0x12e46789930c2a 0x4d41de832903d1 0xdec26a845302b6 0x1ebc40c835d06c6))))) (q (q (q (q (w 0xd74328417182ea 0x21dc0294175821a 0x5c4230890d02ea 0x1b5c1078587021a) (w 0x23e430485a10732 0x5341c788cf0c2a 0x183c02583d30262 0x8140a9405380e6)) (q (w 0x14c0258131119e 0x1832025c8cf1326 0xd842c6405383fe 0x120c02588f90c16) (w 0x3ec0b5413180a6 0x26520a6c0f10906 0x7a4108809b08a2 0x136c38e839682a7))) (q (q (w 0x1b64267848d0996 0x11cc09184750cde 0x54c09a890d0d0e 0x18242b48607021a) (w 0xd8409483868247 0x12c47c860b0262 0x2544091413180a6 0x53408685d30c2a)) (q (w 0x233c03988f907ba 0x4c40788053075e 0x14e24185870b42 0x10a430282ed06a1) (w 0x65c30981ad1336 0x11e422684c10d2e 0x1b440af843b08ea 0x4c4086805302da)))) (q (q (q (w 0x120c2c380f10ba6 0x14e02586150b42 0x12c03983db0c1d 0x32429d404b80a6) (w 0xa5c131883880a7 0x3941bc4073852a 0xcac44e832c81cb 0x48e3d8828e81e3)) (q (w 0x12c2036c06d12f9 0x7ac35241318626 0x172c0da85b4829b 0x5ae399891482a7) (w 0x5c63f186b50d31 0xb6c16e82bf0551 0x6061e181cc82eb 0x8440c1c9190b91))) (q (q (w 0xa9c121897c8327 0xcbc19582990136 0x23fc0eb8706832f 0x7540ee86e6839b) (w 0x3ca0fec1cd03bf 0x9dc342801d0ef2 0x60a0ffc7750a72 0x1ac3514201840a)) (q (w 0x8dc34942039162 0x6d422a86968533 0xc3e0d9851e8553 0x110a19bc33706a1) (w 0x198c0928149030e 0x4963b286e50d4a 0xcc21bdc07711e1 0x145a1cbc32f0e1a)))))))) (q (q (q (q (q (q (q (w 0xe9e28d839d8856 0x14b2071c44901c5 0xf262ed8633039e 0xf442ef88f70445) (w 0x117c22d844f091a 0x14d41ef855487a7 0x10bc31943df8b9a 0x31c29d43f78b86)) (q (w 0x1be03782da8803 0x59a230c05f01d1 0x213c1124167874a 0x11f6179835088e7) (w 0x1baa241c30506a5 0x10b4357448986e6 0x2404244a18026 0x9d63278274810b))) (q (q (w 0xeaa258c00d1311 0x22cc3ef43ab910a 0x136e11b894e8997 0xd2a05ec0070179) (w 0x103c03044ed8b4e 0xa6611d829880c3 0x1e8a11fc23f09b5 0x9641b144db860a)) (q (w 0x1a415a884505d6 0x10c43d980c50096 0xc2c3d144f792ba 0x11602281968a3f) (w 0x16ac0fd865b09ed 0x25742ee863b0a5e 0x2cc25080ab0136 0x23fa0cbc915016a)))) (q (q (q (w 0x165a1d8c3d30762 0x127c1ca83b1041e 0x6b4207809b06ee 0x7dc0f9846509ae) (w 0x245405585350446 0x8940d885790c52 0x10b42f2845b091a 0xec64538046872b)) (q (w 0xc9416e8543008a 0x18cc1fc82a70652 0x117435c843106c6 0x2d405984a109ee) (w 0x16cc03b809b122a 0xcdc310404592ba 0x1141ca82ed062e 0x7dc0f981b10896))) (q (q (w 0x147c0258223044a 0x2ac29a85f30bca 0x12f424686290af2 0x10b42d984f708b6) (w 0x2cc250895d032e 0x10c404d8915016a 0x116c24685e50f2e 0x65c21685b309ee)) (q (w 0x2d405984a112ba 0x123419d809b122a 0x17942d984f708b6 0x26c4ae8197085a) (w 0x245405a80b30942 0x65e1528634808b 0x15616c80550831 0x7ce48a82050089))))) (q (q (q (q (w 0x1d920fbc8e90b55 0x83c0238077026a 0xcde4ae81f7122a 0x7cc19b814d03d1) (w 0x17944ae81f700ee 0x1d920a6c915040a 0xcde4ae81f700ee 0x7ac10286a50bb9)) (q (w 0x245419b813503d2 0x25740fb807703e6 0x24544c9814d085a 0x7ce1028914829b) (w 0x18e439b86750c31 0xbb418487a70e9a 0xcb419982cd1096 0x7dc0f980450eae))) (q (q (w 0xfec42283630af6 0x53402582b507ea 0x188219bc43112ba 0x1d3432287370cea) (w 0x212c17683090f4e 0x1d5c1968333059a 0xd8c2bd81f7008a 0xad41fa83fb108a)) (q (w 0x10c44ae814d0096 0x24541028337085a 0x5364738620808b 0xcde31c842d0c89) (w 0x245402282110a99 0xcee1798674808b 0x14ea1cac8ab0dc9 0x1aac23e43d38e42)))) (q (q (q (w 0x14fc2a3822108cb 0x13de3d6855a89af 0x19d205dc0bb012d 0x10bc2de452b836e) (w 0x200c264452f8c42 0x91436a44c98d5e 0x192449783788a8b 0xfc620183f08ad3)) (q (w 0x15ee28281bd0b95 0x57a2c3c29d0da5 0x5f41fc415f8d3a 0xf4c2a945978572) (w 0x54e0a9859887a7 0x16b42ef81b50c7d 0x167c34f85088b43 0x14940fd85cc8b93))) (q (q (w 0x91416b46058dbe 0xcbc16283308c0f 0xee424483be858b 0xeae28083aa8913) (w 0xdc05b8217028d 0xed61da8779065e 0x217409783c50619 0x8dc3aa88cd0852)) (q (w 0x140648a83a30476 0xf52304c6a90b65 0xe8c097830d02aa 0xe8c4c283db0852) (w 0x14042978879122a 0xa9c25982d682ab 0x14bc46783f5125e 0xc4c18389850312)))))) (q (q (q (q (q (w 0x108421187c105da 0xe8c48a8155080a 0xd320aac3331236 0xd14164836986d2) (w 0x101421084b38eba 0x20e446a45018206 0xf5c097830d0202 0x246c48a85010846)) (q (w 0x4bc1ba84b2825f 0xd142018368825f 0x4bc45984210eba 0x254c186412f9236) (w 0x246c20184050482 0x4bc1d28371122a 0x231c113896a86d3 0x4bc1d284f312a6))) (q (q (w 0x16d2279c155122a 0x89c448842f044a 0x15a424683d9035a 0x17c1e2804b0e66) (w 0x67c350825105ce 0xfd41ae81a10312 0x13cc12082af1076 0xfdc1d2838f084a)) (q (w 0xdc43ae852f0732 0x246c48a8369025e 0x24bc1b3418982aa 0xa9c467819f87ee) (w 0xec0e180370eae 0x231c1ae8163028e 0x20e412088d50fde 0x62417682c907ae)))) (q (q (q (w 0x4bc1c783710732 0x4be0aa891b122a 0x14120aac2b50e91 0x219a0b1c51b085e) (w 0x24543ba8189825e 0x1bd416e422784ca 0x18a421785be84a3 0xd841bc83f686cf)) (q (w 0x1fda1b4c91506ba 0x218c2dc437184fa 0xf16320852e86f3 0x14bc1e2842f0b8d) (w 0x10a21e2c379025e 0x2a447d43d78eaa 0x109c1f48733014e 0xf1413b89850efa))) (q (q (w 0x8ec11383d7069a 0x4bc48d82370472 0x23041de40a9922a 0x3e40bf83cd042a) (w 0xfd41d4805f01f6 0xe5c15782cd084e 0xdbc1a283610482 0xb9a113c2770a42)) (q (w 0xec15a87411292 0xa243e583bd0f5a 0x9dc2908361044e 0x2b43de886c8077) (w 0x1d0404d86831092 0xec176881d0f5a 0x246c13b852106c2 0x2a448a812f0666))))) (q (q (q (q (w 0x1b1c16b403b8a5e 0x8ee14e8860844f 0x180a01dc03b0789 0x6843a4829d0f76) (w 0xabc166878107ea 0x218448a891b069a 0xec2978345025e 0x107a0d0c62b0eba)) (q (w 0x1d04424805900be 0x1eb41de82b50386 0xde21e2c7e50f76 0xa241e283d7853a) (w 0x14bc01d81a104e6 0x218448a891b0eba 0xee217862b025e 0x90c4978647119d))) (q (q (w 0x179432584f08343 0xd64469822907be 0x6b421783430a6a 0x62401d89850152) (w 0xa8c0714229922a 0xd4405080a300ea 0x116c26080c70192 0x12f2050c48d092a)) (q (w 0x13fc2bb87771196 0x81c0e5860902c6 0x2fc05082250bca 0x10bc2bc85f306ce) (w 0x1aba050c8cf035a 0x10c01e816b0576 0xd34050886d014a 0xa5406a82290a5e)))) (q (q (q (w 0x2a40c48277130a 0x10bc01d82370472 0x218448a83331236 0x1a40aa403b825e) (w 0x10e40080c9119e 0x286297812f1295 0x22b430481c51135 0x324021809b00d2)) (q (w 0x2a4436891b018e 0x2842e0875d0682 0x4c443240438076 0x72c30480471152) (w 0x1e1c2da82070412 0x2184021845b091a 0xd0c29285cd025e 0x2843ae80a9035a))) (q (q (w 0x14e2021c03b0b82 0x245402188650e6a 0xd043aa812f10c2 0xee01d85c10142) (w 0xc32021c29f0a5d 0x28608180fd0202 0xa2c0a788c70e31 0xec1e382730f96)) (q (w 0x246c48f83170616 0x2454050831104e6 0xa740b388608147 0xc3429781ff06f2) (w 0x23ca054c03b122a 0x1f2c1eb40e38786 0x9cc00381470d1a 0x14e41eb412f922a))))))) (q (q (q (q (q (q (w 0x218409780f30062 0xcbc3bc891b01c6 0x2a401d891504e6 0x14bc18580a3061a) (w 0x28e0508311062e 0xe3c1d483690fdd 0x12d433d8423122a 0x3ec1fb892f0c0e)) (q (w 0xcac153891b080a 0xde401d891504e6 0xfcc3e288e28153 0x101418c80a906c2) (w 0x28c0e4832b1236 0x9cc176830b119e 0xec48a80a10622 0x1eb434280f68153))) (q (q (w 0x9cc05187790152 0x28448a803b0622 0x1a341af83b48147 0x90420385390fca) (w 0x9dc4c2881f065e 0x38e20281328153 0x11c10b879310d9 0x19ec30488e1025f)) (q (w 0x181c21184b50382 0x67c1fb892f071e 0xa9c071835d06c2 0xc7419787470136) (w 0xbb411b823d04e6 0x3fc0548379080a 0x245405080a305a6 0x21e2098c91b0076)))) (q (q (q (w 0xec16980ff0152 0x28409887550a5e 0x101a098c91b122a 0x207c0548241123e) (w 0x4ba054c277130a 0x114c3a1809b0d22 0x1d1c15386070972 0x2a41bc82ed0eaa)) (q (w 0xec48a80a105a6 0x1b4436412f9236 0x24bc0978609042a 0xb4c054816307ee) (w 0x26c48d803b0146 0x24543a382a70e86 0x1222036c0a10eaa 0x1b41b087b70222))) (q (q (w 0x246c3aa874304e6 0x1b609880a1122a 0x21b4158821502fd 0x1dc41fa83f71242) (w 0x1b418e82af0596 0xde4098816305da 0x28405182d30152 0x1b648d803b122a)) (q (w 0xc4c051c8790a5d 0xec05082d30152 0x1b648d891500da 0x233c49f82730f4d) (w 0x245401d891b00da 0x3b41fc406d8142 0xb9c19686b700b2 0x24fc15a849904fa))))) (q (q (q (q (w 0x245413b80a28153 0x28e01d806d06a6 0x19ec1b487ef1295 0xabc16b8241096a) (w 0x28c050832b054e 0x2a4467852f05ea 0x246c01d891500da 0xf5a097c38f02c6)) (q (w 0xe8c13288610eea 0x4be48a852f025e 0x4c6292842f0a69 0x1324448897f0a71) (w 0x2bc25e81311006 0xb5c43686bf014a 0x1de404d82a709f2 0xbd4051832f0656))) (q (q (w 0x245403680a9119e 0x902052c91b0076 0xf5421083c30806 0x245448d829d10c2) (w 0x1a32099c06d0142 0x1a143bc87ad01d2 0x29409983790f76 0x1b4054852f025e)) (q (w 0x28c48d803b122a 0xec036835302c6 0xe3408c80e8814b 0x1a343c787170f6e) (w 0x4661b0866d0732 0x1de408c87750341 0x90c051812f865e 0xec48a806d014a)))) (q (q (q (w 0x90c09740a59236 0x246c01d891500da 0x1a0c47d412f8146 0xec3bc832f122a) (w 0x3dc18641338146 0x13443d681ff029f 0x1de419786830266 0x4ce48a803b0146)) (q (w 0xc34202818b07e5 0x440888021012e 0x46438b87e901d2 0x246c1b0891f0d1a) (w 0x29403680a1122a 0xec0518779065e 0x4441383cc812f 0x8dc1dc811182a2))) (q (q (w 0x1b405480a104b6 0x28c19580a5122a 0x25c099891b0076 0x21b403b897c8233) (w 0xea4202842682ab 0x59e036891b061a 0x9603d80410049 0x25f403480bb0131)) (q (w 0x43c012886d016e 0x4411b87ef02ce 0xee43f481510222 0x2a446780a10232) (w 0x29448d891500da 0xcbc04d8779025e 0xec051832b054e 0x1b42124025812e)))))) (q (q (q (q (q (w 0xec051832b07d2 0x43432940419236 0x182409d804711c2 0xd7402081c50022) (w 0x233c0508135004a 0x246c48a806d0152 0x4cc1bc803b014a 0x10a008c09707ee)) (q (w 0xb7403b886d06aa 0x1b405488cf096e 0xcac153812f122a 0xde448d803b0146) (w 0x2940e286090266 0x134c4c88368804b 0x4bc0368041004a 0xec051832b07d2))) (q (q (w 0x245400883bf1236 0x3d40a740118146 0x28c3bc801101e6 0xefc48a40118076) (w 0xec1978011006e 0x55430440258146 0x233c0128041038a 0x246c48a806d0152)) (q (w 0xa9c04d812f014a 0xcbc00880af0656 0x1222008c0a30076 0xcd41a8402581c6) (w 0xbcc3d188ce806f 0x12cc407403b85da 0x5b402240418732 0x1b606d86a68087)))) (q (q (q (w 0x19fc14b80350635 0x2444a40978cd6 0x28e1ee825c8133 0x257a052c23d0301) (w 0x261412040bb86c2 0xd243a840e3903e 0x1794217875e81eb 0x44643485b4821f)) (q (w 0x130a08cc01d0ee9 0x464441412f856a 0x118c10688d68267 0xa3c21784ad0b6a) (w 0x174c198826b0bca 0x834088413b825e 0x13920a7c37b0b36 0x166c195820d0686))) (q (q (w 0x26c32b879304d6 0x14fc0a782a70276 0x5462ea812f0ba6 0x11a41c7846701c9) (w 0xcac140875d04d2 0x117432b84cf04d6 0xafc09d80c90136 0xebc1ee82a705aa)) (q (w 0x14fc2e785d70bb2 0xbb42ea85db0ba6 0x4bc444813302a2 0x221c08781190ba2) (w 0x22240a7801b003a 0x174c087853f0232 0x6c00e8887025e 0xc405385628037))))) (q (q (q (w 0x134107890a803b 0x1ccc2e8801b051a 0xcc401a80a78bca 0x7600d801d021e) (w 0x166c4c5820d0021 0x6c44480e586f6 0x17541bb82d30a7e 0x1dd412180e48233)) (q (w 0x225c1a185d50232 0x7415382bb0ac6 0xddc087853f0036 0x1dd4121814e803b) (w 0xcc4153810f0a7e 0xa0413640e5806a 0x1124253809f0cae 0x27c4be807100ea))) (q (w 0x149c29f85610b9e 0x8341bd859a8233 0x174444481190b6a 0xd419882a701ca) (w 0x43c29f83af0052 0x7600e837705a6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073959),(7,74961665925842512922214550),(8,2039994),(9,1053922586415644778),(11,103375185313602399407587406),(13,8966176071297988091968),(14,4929207423539941624516457263718464),(18,9187573052624592257192),(21,130869909619371662761017375),(23,127004197232670),(27,123323420671525002857349186),(29,8965955363578688839769),(32,75264561580636860640370888),(33,1916979),(34,1917106),(35,1425454),(37,14362787926),(41,1288129559589732374),(42,511841506800300719987525046715560516452374),(43,9187568545176607203530),(48,1035928528602734689),(49,1089987120515678387),(50,7969952807728763314326),(51,121508719665298),(54,123708548587673),(55,12617969311017995788313),(57,1026942225639661710),(62,968361341193633816),(66,1035946125621125267),(75,1040450275608486086),(76,8966153565948462940307),(80,1876154),(81,1121528812863561843),(82,75264524660125465249964237),(83,4929207428981509832894133908357184),(84,1094503916833013975),(93,1094503917570711699),(94,932353986195079307),(96,2029367048982220718102),(97,3247018808625449877526),(101,4612122915974116999197),(106,1094493471136932041),(113,1058471271321952460),(115,91819019944070),(116,94018043199622),(117,98416089710726),(118,124804368777350),(120,8117513250619136376978),(121,92918531571846),(122,1026944423521673373),(123,99515601338502),(130,1053967120931905690),(135,12886204480),(136,12886425664),(137,1035928530884812934),(138,8855495625551522644155),(139,9150422813659485626426),(142,8523413684433464967302),(143,927828392241012766),(144,914274159763382298),(145,12323397936960294699031),(146,2150183025642118743731539122765834),(149,1121523315976634537),(150,133606300901530),(151,133605092352135),(152,12483526684),(156,10994736881380184383498),(158,1058466872469971101),(159,1058472916629209118),(161,9187564043226314096814),(163,837765199746654346),(165,8892393622247847755963),(166,15705309280),(169,9150449853955188408377),(171,131957301805245),(175,25841073643546),(177,12483493912),(178,8707921662516351344815),(180,132506721984687),(181,115462613975194),(184,37783174906860530037088278),(185,1121514518809747640),(186,103375628089502813068115986),(187,995348849868660758),(188,12987327536355925737501),(191,837769598330101906),(193,16241868914),(194,15100805277),(198,133605831139509),(199,75264192533143952200892568),(200,396364600662286361),(201,16241647730),(203,16108044385),(209,75264598474127207284015278),(210,129758144356491),(223,2434136757675242939008448914014232),(225,133605092581515),(227,1121529913448865973),(230,292766414526562335),(231,562985689629827094),(233,18438295717155610424459286),(239,35738087677983),(243,1026944424931434711),(246,35738087579677),(248,7084252354570109820987),(249,1917121),(251,15704965174),(254,35738087710751),(256,16241926258),(257,292766964819157017),(270,2398346976348290105366),(275,1589819052812550214),(282,8670987639222433144970),(285,131953878376527),(287,1117025214175879373),(291,1058470171139063982),(296,12618482758210296528918),(304,1035947225669755014),(307,133606300901577),(310,1486246156249423882),(314,128657626120331),(319,1053957775351300234),(323,67707852753721205614714937),(329,968389382498762887),(332,118210990121095),(340,544971292731129894),(345,123709823361177),(352,75264524660118867307659438),(353,133605831155925),(354,1089988771125084306),(355,9187568552323835429075),(359,1085494518286573769),(360,132506856513737),(380,1116976278793887833),(388,1026940026482163865),(391,292764215704543257),(392,1121521666105114777),(397,8523368657784717525126),(411,16644915320),(412,14942425704640249831490),(413,4464634536726975143992),(414,563003285641371677),(418,125359158263965),(421,1121521666641625245),(429,1013430876934217881),(433,15705358563),(434,16242229475),(435,1523813),(436,13208963256292542840902),(438,1121528814071611596),(440,1094503916496986251),(444,13825949774),(445,391858252256043039),(446,108202698242195238399959087),(447,463924642386927654),(449,133056142303399),(450,1117026313418997970),(456,1117019159747502185),(457,113652309244507547402813528),(458,74961887138102021258993686),(459,1008918480274292890),(462,133051108532248),(467,16241590296),(469,74962293209726507833589975),(470,1117024664621220008),(472,783682963702538262),(484,8486367050803601203222),(485,132506856521932),(486,131957301805228),(489,9150449851754554531870),(497,7626953570371634206016490371997718),(502,1103515514134028467),(504,75264598429080764441837767),(507,15436562534),(512,1288129559589732378),(515,126458200187085),(517,134156727894231),(518,136355885252788),(526,1117026313418735794),(536,1982698),(543,136905372786861),(544,14499438098204019736582),(545,2150183023526277184971203076702218),(546,2312442300355490579888528234397714),(547,125359426347161),(548,15089733908562725388294),(549,15089887040847405711394),(550,3449143),(551,3481969),(552,19260629030),(553,3547439),(554,20871389240),(556,3449113),(557,3383583),(560,806238351946498182),(561,3547423),(562,1445722007349723223),(564,1747451636638908482),(565,3187015),(566,120960171851915),(567,113261912399926),(569,292764765796057126),(571,3481903),(573,292764214899187734),(574,1585333595798208599),(575,1116976274834137143),(576,36572404367797585227104294),(577,123709823836313),(578,252231818252902422),(579,3547447),(580,1058470170803470504),(581,711649014735487006),(585,544992184123187247),(587,3547457),(588,118761685926023),(589,1040449725315375251),(590,1040455772629491847),(591,1121528813870317752),(592,128652659474566),(593,3187019),(596,3383631),(597,3481935),(599,3187027),(600,1053955575052951699),(605,1035908187906162790),(608,3514721),(611,1080944184179867760),(613,1121529363693281496),(614,4464621031976145272902),(615,3449191),(616,132506923385005),(619,4543735167950094162212434165039134),(621,1094498418938814599),(622,1116972981198831736),(623,123709488177312),(624,1085494518957547689),(625,136905372827879),(626,837756402579759239),(628,1896081971361808440),(629,73450914556265487358607560),(630,9187491958689811898422),(632,1441187618846343197),(634,3416445),(635,7637861873705840361526),(639,963870386419859479),(655,1121529912307687559),(656,1080993118353596618),(661,36574286124867380446683161),(663,15033909344),(667,1040450275608092807),(668,15772278926),(673,1035941172315086919),(674,3800421135787424473110),(676,9150666051479267508390),(678,15704768542),(683,1040450275608510671),(685,819735405792378934),(687,837749804301860922),(689,864771402066083904),(691,927821796849270862),(693,98967590600828),(694,1008886590141939808),(695,126457662546022),(696,133605831188693),(697,133605831123122),(699,391843957598208031),(701,9150422813657874776121),(702,614091710584585833374241325254),(703,116009685147786),(704,123159128227894),(706,972895730904776839),(707,9187527955597100851279),(708,131956429209654),(709,123157516771382),(710,8560329705972183711912),(711,1080963972637253686),(712,6715326495144419672203),(714,132506856521931),(715,1094498968694907027),(720,9150666030035837517881),(733,8265105217604838694970),(738,15704998013),(739,1080966171660509242),(740,10552465451750861160479),(767,133054732320865),(770,102265050898493),(771,12618036865563303231567),(772,12483739702),(794,16108044400),(795,8966198612939584725146),(803,133605160050886),(804,3383655),(806,2398346975798534291481),(810,1117026308049682566),(811,355825057190371354),(812,9150593972441799458873),(814,783720354011013254),(815,23689961528),(817,35737886253078),(818,3449209),(819,4464621029226359300152),(824,25300426794),(825,396364601467592726),(826,4464634536726975152184),(827,36574286196931022469922886),(828,2892063),(830,129207381934287),(831,127008023109834),(832,1116992773347090489),(833,13892804747),(835,1360143716006092842),(836,1035951073422876774),(837,157783073046566),(838,1094503917571096746),(839,8707921672960638042284),(842,1094477525801844870),(844,1441220604597854264),(845,1117027413534564537),(847,157233854013465),(849,21542199318),(850,35738154688534),(851,123708548317337),(854,4464548965583463874585),(855,80273610948732),(857,4464634531777360658488),(859,98416425255046),(860,3449175),(861,2810143),(862,1040449725517127830),(863,3383639),(864,3209985700644520189978),(866,9150593984536427307062),(868,436899747295928380),(869,118761685434515),(870,1121530463808970968),(871,1094504467595583658),(872,35738154819622),(873,1121524408642306150),(874,355825057190371350),(877,113812742463627),(878,36271648864092855810228258),(880,1085496717980852429),(881,1080993118353195178),(882,25841073643542),(883,35738154688538),(884,8486340030308973068315),(886,1085494518286459078),(887,129206173802669),(888,1026944424595751069),(889,35737886384166),(891,864792845160399020),(892,1026938926702100680),(893,968387732895285383),(894,113809588076679),(895,1693488165703065656),(896,27649384508),(897,9150639008432972570679),(898,175930249584669),(899,35738154819626),(900,13892698251),(901,1292589721595535402),(903,8523413693231168536710),(904,120960373448863),(905,13872496542762075086873),(906,13208332681418425950255),(907,129207784136843),(908,16107962574),(909,129207784038539),(911,65289927304997658451706002),(913,15772278919),(914,118211057508499),(915,118211393175753),(916,292764215704494102),(917,2398346976349900914710),(918,2066283061724846440470),(919,4464359791307088150553),(920,120960708993171),(921,129206710821018),(924,972895730905194646),(925,1013428127551529110),(926,129206509478086),(927,131954280882240),(928,133605092835482),(929,129207717437594),(930,123159128031262),(931,129207717478605),(932,8412710711340798935190),(933,118211594494102),(934,1026944424662982860),(935,968389382498336903),(937,8523422700980447428758),(938,1121521666642092236),(939,14094540954),(940,8412728729038178484381),(942,125359426871496),(944,113813212414094),(945,819754099772031030),(946,25841342078998),(947,124833028122279330242093078),(948,3800277004654618165270),(949,133605160050838),(950,1121528813937426601),(951,7453178213453494149142),(952,1094503917571219669),(953,133605831123098),(954,15772278982),(956,14765605011),(957,13825441905),(958,1080993118353481932),(959,71032804631086303169601739),(960,1099011915513651410),(961,1053963273178300620),(962,252231819058208790),(963,1441220604597829661),(964,113647623771502378138214455),(966,157788039290905),(968,124806650757288),(970,132506721984673),(972,15101264077),(973,238048629981240),(974,1288114711418036255),(975,601709892008019875145216278732),(976,1035941171577012321),(977,133605160050823),(978,1080993118353596621),(979,1121521666105204940),(980,73450582312183234219262006),(981,8966203116541158547657),(982,13893189767),(985,1288077325875011610),(986,75264524642109967228846280),(988,8486475169637500305608),(991,136904298954967),(993,120959836577949),(995,13208337187768711438383),(996,136904298913997),(998,129207381934285),(999,129206710657163),(1000,1121530461929537689),(1001,1040450275608289415),(1002,7637771786870221488182),(1003,297139463225707137219013656616),(1004,8560329705974532849870),(1005,115462278439051),(1006,544983389170819097),(1008,74962366992199753001500882),(1011,130305953980587),(1012,8670987639222433071242),(1013,13893214406),(1014,927847083938684992),(1015,132506923581645),(1016,123709554942109),(1017,129206508961931),(1018,131955221250102),(1020,129207381516427),(1021,129207381745803),(1022,129207784669323),(1023,127008761258150),(1024,157236001693727),(1026,1040450275608019079),(1027,11437508310082001494038),(1028,1089992070465749194),(1029,1090000317541171405),(1030,123709823656093),(1031,75264561580636860640370904),(1032,132506923630797),(1033,133605830877331),(1034,1288059732078313497),(1035,15906521293),(1037,1053944579467083944),(1040,8966135548799832473746),(1041,127008023109837),(1042,1026938926634582166),(1044,13893157003),(1045,1117027413534564532),(1046,1026931779137937562),(1047,129207784562827),(1048,127007486197961),(1049,129208120172751),(1050,8486470663288824971398),(1051,8486430115490425069607),(1053,1121529913046376658),(1054,133604220297363),(1055,1094503367077175502),(1056,9187564043225576104141),(1057,1116998272919207993),(1058,133605831139506),(1059,8966135551548611543186),(1060,1080993112984207494),(1061,73450766964290252902662348),(1062,129207784562858),(1064,127008760782983),(1065,1040450275608436886),(1066,8486511180284925698087),(1067,1121528813870399654),(1068,1049465171377447046),(1069,1026944423790117017),(1070,136905372827849),(1071,129207784546474),(1072,16107651184),(1077,1008919579114479680),(1078,12483543070),(1079,69521499588903459315114023),(1080,12617969311018801094687),(1081,1080987069697146934),(1082,1080990361252012111),(1084,13825949793),(1086,1080987069696950302),(1087,83017490432031),(1088,69520318997307479908802582),(1091,1094503917571063974),(1092,8486466157489234174016),(1093,1094503917638443174),(1095,123159128260666),(1097,123157785206842),(1099,129207381500043),(1100,963853886832238615),(1101,7896044219949998620695),(1103,113260301656094),(1104,120960373448861),(1105,1094503917571219657),(1106,963870386016215063),(1107,463901001343295510),(1109,9150620988537844391975),(1110,1094500068206264470),(1111,10588822942266880737311),(1114,65289927304997659861041304),(1116,133605428256915),(1117,129207381909651),(1118,1121530463808970936),(1121,1085496716705767594),(1123,132506923409578),(1124,15101075613),(1127,14362820694),(1128,1121521666641985696),(1129,129206509117599),(1132,211692274780987414),(1133,176477455179807),(1135,927827290380312637),(1136,108202661326189092844003375),(1138,9187527987483609186358),(1142,131955220676705),(1143,1085496717980688557),(1146,131955221332032),(1150,4612231005115496538168),(1152,391843407305424927),(1153,113258020085857),(1154,9150512907648506642489),(1155,91813583487023),(1156,64684246675877799494352927),(1159,75264524642109967430238414),(1160,136355146842232),(1161,118761685377159),(1162,1917114),(1163,128655344189494),(1165,1982650),(1166,9150422813660022513722),(1168,3800425643785433899033),(1169,292764214429425686),(1170,1117026313419038930),(1171,1058470170803527819),(1172,8670987639219748421766),(1173,98967590600819),(1174,14362239062),(1175,1035941176475836487),(1176,102264782872600),(1177,35737819144217),(1178,9150548933144977547322),(1179,129206509232267),(1180,16107069552),(1181,16643981427),(1182,601709891971126391395910795464),(1183,133605428486346),(1184,7600716159789227188321),(1185,133055940870240),(1186,136351925076083),(1187,9150593984536695742522),(1190,9187573055923462799541),(1194,113262180851790),(1195,13892968587),(1196,7416487435122425118868),(1197,1982647),(1198,1917111),(1199,133605830647955),(1200,13556752467),(1201,123709555220633),(1202,123153624735823),(1203,1441288232415461441),(1204,2066283055127776673814),(1206,123709487841433),(1208,8855473083357954695207),(1209,292764214899236889),(1210,544971292730974230),(1211,463906499505610799),(1212,3800281511003024515097),(1213,29058392086),(1217,463918594066341919),(1219,120959836577951),(1222,7932964730244871307328),(1223,1302574),(1225,1531950),(1228,680079281887633434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x742b182bb014d 0x44200ec10f0036 0x29e01885630166 0x44200ec01b003a) (w 0x158c15d83f902fa 0x742ed83610e36 0x6c053401d8036 0x1341078110814f)) (q (w 0x29c3a08733006a 0x43c00e85d3056a 0x20042a5401b8036 0x1dd412488d30096) (w 0xd642d482a10bf2 0x1ba200ec6230eaa 0x116c00e80c7041a 0x1c14216848d0c5a))) (q (q (w 0x762a5852d0c66 0x7431782c106d9 0x188c3aa821b02b2 0xd6216862c803b) (w 0x72053c6330a72 0xcfc1ac80a7019a 0x188c1a087550eba 0x217200ec56f0686)) (q (w 0x123c27a843d0782 0x10840d683fb0442 0x7431783a30852 0x18cc296875503f6) (w 0x188c1a183410eba 0x228c120401d8666 0x7ec29640a78ee2 0x6437e40cd8c66)))) (q (q (q (w 0x2184152852e81cb 0x16fc2db802a821f 0x1b240ae81d701c2 0x131423180c708a6) (w 0x7342a9411986a2 0x11e4260847d0b96 0x77c2a9413382ba 0x75429e413b8b96)) (q (w 0x4ec17986c90232 0x1c8c4ae41198266 0x84c32e85388267 0x11439980ad0266) (w 0x3a44ad817b0576 0x2134009413b8266 0x4e076855f086a 0x1a6c07d81130355))) (q (q (w 0x204c1fa83611056 0x5ec02280110576 0x4cc106813b0026 0x2452009c20d1236) (w 0x83419780310fe6 0x104421e411384f2 0x192427a82d706d2 0x1734246848f0d7e)) (q (w 0x18140f682230b96 0x1dd41a182430262 0xf0443681190a5e 0x22b41de82a7119e) (w 0xcc00d80470662 0x4401e803f0062 0x14e4417833304f2 0x834103811312ba))))) (q (q (q (q (w 0x206a018c95b0026 0x3f408083730772 0x9e4018810306de 0x1cca009c013041a) (w 0x8d2018c05d00b2 0x9dc106813301da 0x49201fc0130062 0x21b43b280e103be)) (q (w 0x1fcc023803d0036 0xd9c01483af126e 0x4c034820d040e 0x1a0c1624029807e) (w 0x20bc01483651066 0x4c13b8031007e 0x1140d380128053 0x90c1bd40138052))) (q (q (w 0xfe49284988053 0x38608e82e31041 0x2e005879110ad 0x13441ec8165028d) (w 0x44e46182710786 0x1ee208cc3a50ed9 0x49611c82fd055a 0x1e9c12083f105c9)) (q (w 0xa441d983888267 0x51e10781828277 0xd5a0a7c7330861 0x60a0a8c6a70eba) (w 0x92c09d4155841a 0x5960c985508277 0x5920aac1550b5d 0x55410085e11266)))) (q (q (q (w 0x3bc01341558a2e 0x110423884570272 0x54028809d000a 0x1a9438386e70da2) (w 0x15440f6864303f6 0x54422380d30a66 0x164c31385f10aea 0x55404882010bc2)) (q (w 0xb6a00ac431075e 0xe5a013c24505e6 0xe041c1813b105a 0xefc1de868306ca) (w 0x1dd432e8049118e 0x17fc29c82770e46 0x187431382a50c7a 0x5621880bf002a))) (q (q (w 0x27609384130fad 0x560a3801502c9 0x216a037c2f700dd 0xb7c3a340d381b6) (w 0x1424287874d0e7a 0x146c216851281df 0x3be15080ef024f 0x145411f83c30755)) (q (w 0x143c3a6830301de 0x4e61b087ee81df 0x83411589670a0d 0x105427784971262) (w 0x4e400a851b07fa 0xc0c28c82ed06ae 0xf0c1ec8811071e 0x1d74077850f0e9a)))))) (q (q (q (q (q (w 0x1f8209cc50f0602 0x143c1ce857d05be 0x3bc17d83010606 0x3be093851b0272) (w 0x58a04bc253012d 0x3bc1a941398422 0x3bc4cc876a8277 0xe9c09c84fd0a0e)) (q (w 0x9ac36a8508828f 0x1d04121824900d2 0x143c323876b0eba 0x3bc04d813909fa) (w 0x13ea077c147074e 0x146c07781fb0686 0x3be102813b0a0e 0x1fbc3cf413982c6))) (q (q (w 0x221c00a413b86c2 0x5564228014828f 0x3ba0b2c0a70151 0x18ca077c4ff00d6) (w 0x1ac09c4167914e 0x6061fc801482f7 0x60e153835d07ce 0x1d720c4c3030f71)) (q (w 0x5ec44c418b84ce 0x11434a843082f7 0x520c9c00d0012 0x210c3c340998132) (w 0x10fc4a6800a833f 0x180c21685fa8017 0x69e36780148343 0x520d5c2b50029)))) (q (q (q (w 0xfcc00a41c1880a 0x7261fa8014838b 0x520e5c3610029 0xfac00a41cd8d2a) (w 0x77e1f7801483ab 0x520ffc3e90029 0xabc00a4201855a 0x8861ee82bc8437)) (q (w 0x52114c2bb0029 0x100c00a42358572 0x5f60be8014847f 0xd9212dc7410029) (w 0x1dcc00a425d87ba 0x9a61c2801484cf 0x52138c7e10029 0x15c400a428b8f56))) (q (q (w 0xa8e2b98014851b 0x52152c3dd101d 0x191c00a41a38346 0xabe1ee8808855b) (w 0x202a158c83d0029 0xb0c00a42b587ba 0x35606a80148573 0x5202bc3dd00ad)) (q (w 0x63400a42bb908e 0xaf63d48014831b 0x5215fc3dd0995 0x107400a42c18f3e) (w 0xb5627580148587 0x5216bc7a30029 0x208400a42fb8816 0x70e0e1801485fb))))) (q (q (q (q (w 0x52096c12d0029 0x1a3400a4301915a 0xc4e45c8014861b 0x246a18cc7810029) (w 0x24f400a433587ba 0xd5631b80148693 0x521afc3dd1285 0x195400a43619026)) (q (w 0xd9e4af801486cb 0x521b4c83f0029 0x212c00a4381927e 0xb1e1ee82c68707) (w 0x521c2c88b0029 0xfb400a41c7838e 0xe361ee84308713 0xe9a1cbc51f0029))) (q (q (w 0x20ec00a439d87ba 0xb161ee82c4874f 0x52054c0a90029 0xdc400a403b8076) (w 0xea62cb801486e3 0x102012c0250029 0x2ec00a404187ba 0x29e05380148177)) (q (w 0x5200dc01b0029 0x38400a41338266 0xeae26d801481c3 0x18a1dac76b0029) (w 0xfc00a406387ba 0x53e1ee814e807f 0x52092c1250029 0x4ec00a412f825e)))) (q (q (q (w 0x5960b280148277 0x520c5c18b0029 0xbe4310400b8016 0x9fe0d5827e802b) (w 0xf4217cc0db02f5 0x10ac2d943b98dba 0xf1e2d38446878b 0x3d62d3831501e9)) (q (w 0x7220c2c0d10309 0x97408a431580be 0x45615f80a3073e 0x18243e1827703ed) (w 0x1d6440642bf8686 0x64429d43d181b2 0x1d1c05343d58096 0x1f7412282a70b52))) (q (q (w 0xbb42d3804b07aa 0xe021eac53b078a 0x169c1ea874d04e6 0x228448b43d5878a) (w 0xf5e1e283430356 0x1f7411b82a70f05 0xda41eb804b063e 0x167c2d8850307aa)) (q (w 0x61429d83c50686 0x1fc407a8185857e 0x3462d380d10696 0x166c07ac1ad0cc5) (w 0x7040e384ff117a 0x4a40058763062e 0x239421f838b07b6 0x169c12182450b52))))))) (q (q (q (q (q (q (w 0x2e02583cf0a76 0xc0c094c34306a5 0x4641d1818e8383 0xd6208cc4470de2) (w 0x63e1e384ed030a 0x63c06b81850251 0x9ac1a187c28253 0x117c2558609051e)) (q (w 0x63c06b84ff0192 0xf1409481c10016 0x2e2cf80d10a76 0xc0c3aa80a503ed) (w 0x169c094800b0232 0x11ba005c18f01b2 0x2e00585ad057e 0x15b2068c665082d))) (q (q (w 0x16c18040d780fe 0x16e15d815506ce 0xae40d5830304d1 0x5541c482fa8233) (w 0x7da094c5a700b6 0x1e9c16b855b0f9e 0x5540be81ab0eae 0x10020bec5a700b6)) (q (w 0xd4425e80b108b6 0x2d415e82d705da 0x6ac134817d0136 0xa3419985a700b6) (w 0xaf416b81190b46 0x6162d3805b016a 0x6ac146817d04d1 0x163a094c129030a)))) (q (q (q (w 0x5f61a7832109c6 0x16cc102819f0b35 0xc0c062845b091a 0x1a403f817d0b46) (w 0x167c1b1825905d6 0x8f440b826f04e6 0x26c1c08129046e 0x228429182d7065a)) (q (w 0x5f60d587110a76 0x32422d84bd02f1 0x228429182ed00d2 0x168c0d587110a76) (w 0xb5c2d3817d0e9a 0x5f632b859e82f3 0x5e4175874f0486 0xe0413587110a76))) (q (q (w 0x18240d5832d0136 0x904137817c82f3 0x72412182630596 0x17c29d82eb076a) (w 0x5e42ad80ad00b2 0xcb4135809b0072 0xe60d585a70702 0xe42d381e70b15)) (q (w 0x20c02941798b3e 0x9e418080ed00d2 0x13142318129064e 0x169c0f385a306a2) (w 0x5e401c833305da 0x2b429d4053825e 0x26c34180c701da 0x1cc097805304b6))))) (q (q (q (q (w 0xd4426284630252 0xbb42d381e70b46 0xe60bc80390666 0x155c1b187d50e65) (w 0xed416b81290356 0x1f3c30440538072 0xed416b80590ab6 0x1b52039c1ab0072)) (q (w 0xab42cf80690486 0x20c29d826b00a6 0x96c13e812901da 0xe416b83b500e6) (w 0x9ac36a403983ee 0x36c0f6859a80a7 0x2fc27f85a702a2 0x166400585230072))) (q (q (w 0xe4a039c29f0b46 0x6d410f412989b2 0x1ed448780a282f3 0x2b4057855e82fb) (w 0x18140f885e4815b 0x6162328178815f 0xdcc1b781e10775 0x28421681c50c4a)) (q (w 0xdd41b7856b1256 0x286081810101fa 0x4c02e80e5011d 0x7dc216816681fb) (w 0x2bc30285b48203 0x16ac453862c815f 0x16cc49185e48207 0x1adc022418f8a36)))) (q (q (q (w 0xb8c14b8019033f 0xb8c3ba401981fa 0x2f200cc01901fa 0x1b6c07e801905c6) (w 0x6607e82e30032 0x39404640fd842a 0x11ea046c0fd00ba 0x12ec02381c1821a)) (q (w 0xc6c03e82170ab6 0x3f402e8069131a 0x9e41708019010e 0x17600c820b011a) (w 0x9dc03d8279033d 0xa5202ec01900ba 0xb9402e8019019e 0x8f413982ae8033))) (q (q (w 0x1ee050824080bb 0x1d3203ec0a10611 0x28437c408d8142 0x3f60508270819f) (w 0x1e9a0cfc0a10549 0x2841a241c78142 0x78605083108393 0x209202bc0a100ad)) (q (w 0x2843a941ed8142 0x85e05082c083e3 0xc0211ec0a10e91 0x2841a442418142) (w 0x9a6050882c84c7 0xe0a137c0a10efd 0x2843ae42718142 0xa5e0508446852b)))))) (q (q (q (q (q (w 0x102052c0a10149 0x28405340418142 0x4ce0508132814f 0x38a0a8c0a102a1) (w 0x2840c540e38142 0x59605081648317 0x4ea152c0a111a1 0x284069413b8142)) (q (w 0xab605083d081a7 0x79a02dc0a100b5 0x236c0bc40a18142 0x98616f826083cf) (w 0x25a157c42d0be5 0xaee42082b9838e 0x17cc107842f0b6d 0x72c37080a6857b))) (q (q (w 0xb0621785f2857f 0xbec03d82cd02c9 0x5960e5828b0fde 0x722145c42b0be5) (w 0x6ac13b867d0e4e 0xb0616085b68597 0x44c05b80590479 0xb2c399867d0d06)) (q (w 0x43415440598356 0x8cc11687148553 0x604194830c8467 0xb2e0e581e303ca) (w 0xdec03482410bd1 0xb2c29c85e70daa 0x8be118822f045a 0x47402682530bd1)))) (q (q (q (w 0x8bc38d885106f6 0x15040ca8231045a 0xa2c15785ef0396 0x524221404d8422) (w 0x89411181af0362 0x135424b84530d0e 0x17ac02685ed0466 0x173c0e880030aca)) (q (w 0xe1028583055e 0xb02026c1cb048d 0x8a439940038006 0xaf4001411d8176) (w 0x6c613987e88007 0x167410381fd0b9d 0x16dc15e85830006 0x167410a8541041a))) (q (q (w 0xafc09d40038006 0xd4a0e8c1a30277 0x9bc33f422d852a 0x39c13d82d4845f) (w 0x3e42a483ad0046 0x1ea011c1cb079a 0x23bc3f7856b0812 0x1094214825d074a)) (q (w 0xcd41c6849f0146 0xa5400a40a38856 0x7c41728079049a 0xbb40598731056e) (w 0x11741f080d083e3 0x1d0c04d80c70e5e 0xe3449d8015036e 0x561ce842b0aaa))))) (q (q (q (q (w 0x5436987c912c9 0xbb404b860306ee 0x105a00ac38f0856 0x346332844d100e) (w 0x6dc068845d0191 0x5403d839f1276 0x1fc1c5839d071e 0x15fc2aa85b300d2)) (q (w 0x14dc3e988050556 0xbb4357849904b2 0x18c0f440158856 0x8341e680ff0dde) (w 0xe341de8289066a 0x1ec12686ed00c7 0x1fec1de82ab0512 0x51405a827d0f9e))) (q (q (w 0xbb41c68335002a 0x24e414a8964802b 0x7c4172819f049a 0x180c00a8731056e) (w 0xbb42158335012e 0xb8c0a7825e802b 0x1d0c4b240218042 0x10ac1c682ab00f6)) (q (w 0x1dd430182e501a3 0x24e4176842b0042 0x1792010c38d002a 0xe744b980ff840a) (w 0x53e043807f0aaa 0x10ac2d983350d5e 0x1554121805283e3 0xadc04182e50662)))) (q (q (q (w 0x8dc3be860303e2 0x43417680690042 0xe3412e820f008e 0x16cc00a8633066a) (w 0xbb417340218856 0x7c6150893880a7 0x1abc0f885850c05 0xbb40108053056e)) (q (w 0x4340af40218856 0x10ac00a863300a7 0x26c19a820f008e 0x10ac19a80b10aaa) (w 0x8621585b30042 0x28e49d81ad0145 0xb9a0afc2ed05d1 0x57c127807b0556))) (q (q (w 0xbb400a825d0fde 0x8442aa415f871a 0x3fc0d9848483e3 0x57a118c39d0aaa) (w 0x83c023810d029e 0x16cc31983350d5e 0x53e00a80210856 0x1a403c80830461)) (q (w 0x43411e842b066a 0xe343f7842b0c66 0xadc398801504ba 0x840a78993066a) (w 0x8621585b3066a 0xe34010827d124d 0x83400a825d066a 0x9cc03d4015866a)))))))) (q (q (q (q (q (q (q (w 0x53e10683348043 0x116c25481230191 0x87c0bc80a28247 0x1f41358123091a) (w 0x9dc30182030a36 0xe34139814f0b66 0x8442f285550856 0x28e2158335040a)) (q (w 0x48c246822301fd 0xcd414e8621011a 0x9dc301827304d6 0x7ac05189390856) (w 0xcd421581f1071a 0xf8433287128147 0x1a7c39780ff88ba 0x71c1ce893b0247))) (q (q (w 0xca4357849900fa 0x16cc00a809b0166 0xe3413e8273029e 0x10ac19a82110aaa) (w 0x126414c80ce82bf 0x1adc15b81ec83e3 0x146c03e81f10d5e 0x7a42f2816d061e)) (q (w 0x8442aa815f040a 0xe34139827d0146 0x10ac0a785b3066a 0x18c167825c8147) (w 0x1fec155807b077e 0x28c1c680b50f9e 0x8140c74063866a 0x21c2aa83350856)))) (q (q (q (w 0x93c14c82e900d2 0x1abc24c82ab00f6 0x1c94215814f00c6 0x1552031c3350146) (w 0x10ac04d80b10246 0x1e3434f40b1866a 0x8142f282110aaa 0x1f40e3839d1276)) (q (w 0x10ac0a785b300c6 0x120c28d4063866a 0x25943df893b0162 0xcbc35787230c06) (w 0x231c14489390ff6 0x10ac0a785b3002a 0x28c392838d077a 0xcd2031c063066a))) (q (q (w 0x3fc3c240a38422 0x1ac00a81b70d3e 0xaac03d8299073a 0x51439280e90662) (w 0x16cc031838d066a 0x10ac0518555029e 0x24ec18381148147 0xcbc155807b0146)) (q (w 0x7941c683350662 0x1d92051c063066a 0x504023813500d2 0x1554031838d066a) (w 0x1c2c31940b18856 0x16cc0588805018e 0x5040238135029e 0xcd40a2872501d2))))) (q (q (q (q (w 0x10ac2aa8063071a 0xcd419789870136 0x8dc06889388163 0xc9448986fb0c06) (w 0x10ac39280e90932 0x18c1c68335028a 0x972058c0a30162 0x126405887ef058e)) (q (w 0xcd40a2872501d2 0x2c60518063071a 0x9740f28041065d 0x8dc19a838d0fde) (w 0x24e4391890281a3 0x2c402b862101a2 0x514215872501d2 0x28c031838d066a))) (q (q (w 0x28e102833480af 0x120423a83e109d1 0x16cc00a81b502c2 0x5040238135029e) (w 0x24ec1c6833500c6 0x10ac05185e500ae 0xe3c338841a8163 0x43431982590716)) (q (w 0x4d400a80b1020e 0x1c940748141008e 0x18c1c68335028a 0x16cc05185e5036a) (w 0x15c49d842b029e 0xa840a58938802b 0xcd403187e7076e 0xe3400a82770c06)))) (q (q (q (w 0x5619a82050856 0x15e04380830d5d 0x3a031c27704b5 0x8f2007c2e70592) (w 0x8fc18e40a3819e 0x33e0e582c28163 0x6ac05487470119 0xe1437f81c4811b)) (q (w 0x5b408380450396 0x113433281990336 0x3ac05a891481a3 0x904175805f04b2) (w 0x214a07fc0450356 0xbaa08ac07b014e 0xb9a091c2590356 0x45605381150402))) (q (q (w 0x70c120846102a9 0x72c091811510be 0x1e418586ca822b 0x51612c81468283) (w 0x6620a5c26b051d 0x57e034814f88aa 0x5120b0c6d10bbd 0x153a00fc123003e)) (q (w 0x2d426341238422 0x2cc43041458166 0x8140f581608167 0xedc023897103d2) (w 0x604106820f0396 0xcc44308009039a 0x64c00680b30452 0x7bc352400990c2)))))) (q (q (q (q (q (w 0x2649c80088167 0x452014c0290ee9 0x1e417340838106 0x16001800482c3) (w 0x11a20c7c0030891 0xc19c419b8006 0xae001802a8387 0x27201bc003006d)) (q (w 0x51412040038006 0xcb40348176813b 0xb5c17681ab0482 0x24c05c8350838b) (w 0x117422d8459097a 0x6cc035864d102a 0x1fc3a788ec8127 0x2ac29880930a2a))) (q (q (w 0x8142ef81c50136 0x16b416b82ed0c36 0x24e09181ab041a 0x131c198827911d9) (w 0x6ac30d8093028a 0x1b542fe40938012 0xa5417280d50486 0xcc4196826b0142)) (q (w 0xd8a05cc1ab0126 0x23431f847f01a2 0x46405083030b5a 0xb5c1d5808908ba) (w 0x2e404d8145018a 0x1a404982050bbe 0x131c3e786348173 0x6ac05c854f010e)))) (q (q (q (w 0x2341b140098012 0xbac08c80a104b2 0x24c004809d076a 0xdac00140098356) (w 0x21e05f80ee8007 0x2f2049c2f51241 0x1cec14a409d8496 0xf4c26b85528173)) (q (w 0x1554382851c817b 0x27414a40d58a7e 0x984148409d92ae 0x406080810281df) (w 0x11c080807703ed 0x55c0f441018096 0x153443683bd06aa 0x108426685b08207))) (q (q (w 0x16b41ae81ff0782 0xdec41783bd0b52 0xd0401981030202 0xcfc11082a70096) (w 0x20a41328243001a 0x1c2401e809d01de 0x1c13c801312ae 0x2562080c46d052a)) (q (w 0x86437b81e900ce 0x13440ef822b01ba 0x4041e583db105e 0x3bc1ac882904ca) (w 0xcc4ab82790442 0xd0419f82950686 0x34047846d013a 0x1c2401e8013000e))))) (q (q (q (q (w 0x19c3ed816a80cf 0x11b414a872704f2 0x20bc1c6406784f2 0x19fc13c825b04ba) (w 0xdec0fb408f84f2 0x23c02582910486 0x4c13c8331054e 0x276384803d0a9a)) (q (w 0x434148824306fd 0x376023853b0a96 0x16c4362822708f9 0xa412188590842) (w 0x38c06e804b0522 0x20bc1ae81ff0512 0x27401983bd061a 0xcc4153832f0666))) (q (q (w 0x19c047800d058a 0x4c4ab8709007a 0x168a077c00704f2 0xd7406e80ef0052) (w 0xa9c04e882f061a 0x23c0258331058a 0x1c24019803d00ce 0x255c0098279001a)) (q (w 0x22ec494400d8d06 0x1de400680ed001a 0xf60d5832c8067 0x44a033c3a900b5) (w 0xf8a047c3c3034a 0x161c1c5409d836a 0x1fac3018543048a 0x146c18b81e10c42)))) (q (q (q (w 0x6740cc81070366 0xccc02e40dd8486 0x116c25e8351071a 0x78431080c905a6) (w 0x16ca02ec2ed062e 0xf9422680dd041a 0x644339845d066a 0x17428d82ed0192)) (q (w 0x1c8c13b803280bb 0x3be0e582fc81bb 0x1412080c7910911 0x40e2e5891d0a56) (w 0x35a089c46b0335 0x72c2c640d780f2 0x48e11a83148233 0x51607680eb0585))) (q (q (w 0x1ea07fc11501fd 0x1e404c41578e96 0x3b419a805a80f3 0x14252826c8133) (w 0x4cc11c8270800b 0x5b40c14133838e 0x5ae08688e1033a 0x1d9a0c1c4390675)) (q (w 0x64627784e7090e 0xb62037c6bb00dd 0x199422686b9013a 0x66610d83a6813b) (w 0x6962ea86590cc5 0x167a0e2c4bf08f9 0x2002039c07700e6 0xac25641e9915e))))))) (q (q (q (q (q (q (w 0x1dc08a88ce83d7 0x8bc04b41ed80d2 0x45e14b811683e3 0x7fe1768097128d) (w 0x223a059c0b30c89 0x70c09442018866 0x1314277847d086e 0xddc10980470056)) (q (w 0xf3c2e5855d0b7e 0x3440e241298b9a 0x16640a9807311fa 0x233c4a385cd0252) (w 0x16f42e5820102ca 0x11a094c5bd0b8e 0x4a40e1c21303fa 0x5e40eb87b2838b))) (q (q (w 0x3440fec49108ba 0x2cc3048203836a 0x59446781c500e6 0x2ce11d81290402) (w 0x7b406881fd119d 0x70c2d1865900b6 0x72c09480b30c3e 0x19403d40b38402)) (q (w 0x225c2b3811b0ffe 0xcf436485290666 0x1a40e58361014e 0x6b40de85090d4a) (w 0x180430182f303de 0xa0c089801680cb 0x130418c847d054e 0x12541fd83ff0d7e)))) (q (q (q (w 0xddc34c86b3091a 0x241200bc2f303de 0x180c467801700ca 0x17dc0e587ef02ca) (w 0x4b200bc6010b72 0x6a435b83850e2e 0x72c08a801f02aa 0x17d400b871880cb)) (q (w 0x4c00bc2010166 0x1dbc22e879c814f 0x20cc4678077013a 0x27613b81ff0b32) (w 0x5bc0da809b0d81 0x7bc05785b304d2 0x10ac0c285b28167 0xccc06e40b38166))) (q (q (w 0x20cc46780b30227 0x9dc41880a7013a 0x5c204ec945002e 0x20cc467862100ee) (w 0x2742de85a30cb2 0xa204ec0a7002e 0x4740744029854e 0x72c1868247093a)) (q (w 0x5c13b800d013a 0x10bc32240178222 0x29e05781e6813b 0xd0c3ff80af120d) (w 0x11c0e58353052a 0xcd4032813b0426 0xc8c07e40b3802e 0x3a60e5833f0a42))))) (q (q (q (q (w 0x152401180f90d1d 0x9cc08d81470ffe 0xd8403287e91092 0x3a43fe82130396) (w 0xcd40e580170166 0x86c05d80ee8047 0x1242032c1cb04ce 0x198a059c17901a2)) (q (w 0x6d405940ef82a6 0x2ce04e80af0c12 0x27405982030015 0x16c467807301de) (w 0x5c19a80230396 0x2ce418822c8047 0x9dc06e88310529 0x5e08880170046))) (q (q (w 0x8e07580ed02a9 0x3b2077c241119d 0x9c2072c49b01ca 0x28619f83410142) (w 0x18208dc0171229 0x4a6120811d8112 0x3ba09dc1c30b99 0x1cac077c06900ee)) (q (w 0x4ec3228609036a 0x26c2e681db03ae 0x64420d4147866a 0x5c60e9821c82df) (w 0x3ae0c0827501d5 0x72412181210701 0x474272874b05d6 0x6ac05f80610252)))) (q (q (q (w 0x11f44b08606823b 0x21d201dc0610076 0x44c23e4061804e 0x6d436088ce8227) (w 0x11448b805b02da 0x13c2090c3631222 0xd4409884c5092e 0x9cc1c08333068e)) (q (w 0xbb4182807d0c42 0x1ac467851b076a 0x6d40b8806900ee 0x4842e686450b66) (w 0xcd408d81470276 0x22413e855e8243 0x216120825b010a 0x12f4147826b0075))) (q (q (w 0x117c22d86b90956 0x1ae4128403b88ba 0x3242a2845d04d6 0x233c49785b90b86) (w 0x4c2e2809b010a 0xa0401680048113 0x11c0f58005851e 0x22402880750426)) (q (w 0x26c04288cf125e 0x10b42e2855d0b7e 0x172a016c0130b72 0x15ec10e4085823a) (w 0xd0c0348081015e 0x14bc0468747047a 0x16e42e281ab010a 0xcd4090802d0026)))))) (q (q (q (q (q (w 0xec06340818236 0x16e42e185cb0a5e 0xee00988cf125e 0x12bc136800102e9) (w 0x195c140819b0946 0xbc4062845d0d72 0x16e421685bf0186 0x1b9a000c013125e)) (q (w 0x444d8297015e 0xb404088cf0076 0xcd4090811b0b96 0x1d40024001817e) (w 0x4842178000800b 0x1fc03c80988003 0x40c21c86ac8027 0x172c2de801302c6))) (q (q (w 0x5e2009c3330b32 0x4c1a180af0d46 0xd8c034827d00c6 0x16c120825b007a) (w 0x172c19a81210236 0x4e04d80010b32 0x23f433a84390309 0x172c2de8947005b)) (q (w 0xacc0b1403b919e 0xd0c19682a70fba 0x4c467803b014e 0x16642e581210136) (w 0xd92009c00102a6 0x106402782ed05ae 0x42c3328371088a 0x2bc0fa81f90872)))) (q (q (q (w 0x8744b4872d08ba 0x15742df8121018a 0x54c2cc85c30b96 0xcd402d83630026) (w 0x1492027c11b0002 0x9cc0658381068e 0xbb4182807d0b7a 0x1a403583b50a0a)) (q (w 0x46c02d8363009e 0x54c2cc8121066a 0x45c02a404f8002 0x7e408586650d72) (w 0x8744b4845d015e 0xec03b87b30d82 0x54c009804f119e 0x4842e585c30b32))) (q (q (w 0x484217811b0002 0x1f439c807a8003 0x31404d876e8027 0x600081108077) (w 0x98a027c01b0a71 0x172a02ac1ab0e96 0xe7c03d4081813a 0x16c0e58914810b)) (q (w 0x146a044c335040e 0x20406881b700da 0x17c022406d852a 0xd5c06c80f10176) (w 0xbb443882a7065a 0x117435c806d06a6 0x233c03b80bf0192 0x1b606d815080bf))))) (q (q (q (q (w 0x20406881b70a0a 0x32402f845d085e 0xcd404488cf00ee 0x4ca02fc2070c12) (w 0x17a044c1ab0f92 0x167c2c5805f8022 0xa7c02f835e8133 0x3fc467409d92aa)) (q (w 0x29e04e806900ee 0x2be0ad81d90339 0x1c3c03d80070361 0x16c05781070ffe) (w 0x81c0f981cb00ca 0x113423b8893008e 0x824064845d08be 0xde4053809d00be))) (q (q (w 0x1c1038098800f 0xee33c803a800f 0x7ca02fc23f0fa1 0x82419a8007009a) (w 0x3940bb803c800f 0x1a404b82ed001a 0xea04bc1ab0d7a 0xee13b811305e6)) (q (w 0x2661cd84e10231 0x10407182c70cf9 0x9dc4198831014a 0x2761d984e28083) (w 0x30406281d90d15 0x2660e58098814b 0x72c03287ef00f5 0x2be03187a0814f)))) (q (q (q (w 0xde205dc0770075 0xfdc04080270076 0x26c07740c18022 0x1da4057862e8187) (w 0x17e435c8060815f 0x20043b4845d0c62 0x36401d808081b3 0x26c00880af119e)) (q (w 0x10cc0ee80c303b6 0x2bc3b48616815f 0x10cc0ed81dd0186 0x1f3403e851a815f) (w 0x19da061c1ab0392 0x2184040812307f6 0x20d400680b707ee 0xbb412180c309ca))) (q (q (w 0xed41ae82eb0e96 0x81c077805b0356 0x1ac0088007017e 0x10cc03b88cf00d2) (w 0x1f1a06cc1f3085e 0xd741fb88610722 0x10bc008843300b6 0x16e062845d099e)) (q (w 0x2944558061106d 0x186062845d0d72 0x18401d88ab0149 0x44023805b119e) (w 0x16c42a80a480b7 0x7cc10380af01b2 0x16240038209008e 0xa4399405b840e))))))))) (q (q (q (q (q (q (q (w 0x16605f80588053 0x233a030c09b0481 0x1dc30440af80e6 0x1a412080d9919e) (w 0x182206dc09b040e 0x1c10383f70ed2 0x76c0ee80db008e 0x30c27240db8866)) (q (w 0x6ac03588350e96 0x81c12083b50072 0x10bc0348007017e 0x10cc10380af0866) (w 0x2bc02c80d8815f 0x29202cc433040e 0x81c01c83f7021a 0x2960238433000e))) (q (q (w 0x1c05280c1119d 0x164062845d0d72 0x16c0f9820901b6 0x6400940598a5e) (w 0x4e03d824900fa 0x1841048053008d 0x1a403b88cf066a 0x81c2cc80070b86)) (q (w 0xec2029c0590033 0x170c029805b8412 0x1641038599000e 0xbe44b688ce80a7) (w 0x166029807702f6 0x170c2cc801900b5 0x13fa00cc007040e 0x16401c840701a6)))) (q (q (q (w 0x2fc0298007040e 0x1cc02a88ce80b3 0x1c103805900d2 0xc405c405980a6) (w 0x18c04682ad016e 0xc600680bf00a6 0xbdc30481b702dd 0xe44071896302c6)) (q (w 0x233c20388610102 0x4400382070062 0x642198059085e 0x59c023403180a6) (w 0x16421780070412 0x14a00cc0190866 0x27c09840479192 0x643fa4047808e))) (q (q (w 0x12200cc2070062 0x37414a826502d2 0x3439185390eea 0xc600c8053017e) (w 0x98c0c5879509bd 0x24d44904049811a 0x1c2e185b90a0a 0x31202dc8cf0022)) (q (w 0x233c02d804700de 0x20449781630c12 0x1640368049119e 0x640298007040e) (w 0x245401883350022 0x1c105886c800f 0x6615b8160800f 0x1632018c1590345))))) (q (q (q (q (w 0x5643f4404782b2 0x14e0ac81428093 0x74202cc15901c1 0x56408c405b82b2) (w 0x1360ac804c80c3 0x1ea036c1590131 0x4436406f8746 0x1c0884001800e)) (q (w 0x18c14980ac80e7 0xb2031c2770356 0x1734031804b0b76 0xb619a81b5032a) (w 0x23c39380a30701 0x15e006827700ae 0x15c025865f0225 0x65419a802d085e))) (q (q (w 0x1cc0da810f0002 0xb6040852f10f2 0xfdc4c7849300e5 0x15e00880810002) (w 0x9dc39185210065 0x1ecc04d80288067 0x17c03784288053 0xbbc001405f83c2)) (q (w 0x9dc07180b28007 0x162031c1f1056a 0x72c00f81150106 0x3ec0bf80ce80b3) (w 0x3f41cd8229008e 0x263c0e58065014e 0x11e0038017027e 0x124139821706a5)))) (q (q (q (w 0x13402380e90ff2 0x4fc4c78059005a 0x15c0e58007002e 0x4aa003c335032a) (w 0x1a00bc3a10fb2 0x67c19540078022 0xf041dc402d858e 0x126203836c808f)) (q (w 0x13607680e710ad 0x1e30480071229 0x22f2018c2bf0061 0x202bc49f0162) (w 0x85400340018022 0x1e10280018002 0x2008c1cd0001 0x2ac0004059816a))) (q (q (w 0x1be106800080cb 0x2039c9930001 0x78c00040818422 0x2360f280008107) (w 0x2047c2b10001 0x1f3c00040998fb6 0x28e1898000813f 0x2052c4b10001)) (q (w 0x21c00040a78752 0x2ae0c98000810f 0x2056c13d0001 0x2400040af8e4a) (w 0x10b40da85e48003 0x63401f81448013 0x9d201fc1ab00ce 0x6ac01f840d051a)))))) (q (q (q (q (q (w 0x16ca033c18d05f6 0x166c00585230e0a 0x2ce21685e48163 0x622004c0090e05) (w 0xed205ac1ab02e6 0x2de03484ff0606 0x2d415280951169 0x1f240d5824102aa)) (q (w 0x6d40f440958606 0x10ac3bd8938816b 0x15544c186328173 0x54496842b0b66) (w 0x5ac16e40bf80e6 0x30e21585e48183 0x10ac02e809d0059 0x54025817d00ee))) (q (q (w 0x30a016c0070186 0x25d449d405d800e 0xb400a804b00ee 0xb605c80bf00ba) (w 0xb4017c02f0aa9 0xef2016c38d017e 0x6bc09a8149008e 0x88c112815d036a)) (q (w 0x123400385790bca 0x117c22d844f08ee 0x24e41bb80731002 0x10ac30a838d04ee) (w 0x17605f802d002a 0x12c31080bb1275 0x10ac00a80630082 0x5605f802d00ba)))) (q (q (q (w 0x3401d872309b9 0xbc00a838c805b 0x9a00ac3c5017e 0x12013c0c90d76) (w 0x52002c051048a 0x14c039401580de 0x10612280c0805f 0x52028c277015d)) (q (w 0x29c04540158102 0x14e00f81cb022a 0x14fc2cd89790bb5 0x11c0d3405d8a0e) (w 0x4d40a48187089e 0x1d94352845f01be 0xddc00a80c90dca 0x6cc2cf404780e6))) (q (q (w 0x34422e40638a12 0x4fc2cd85e31002 0xe7c010408b802a 0x5e00b8061004a) (w 0x540e580730332 0x4fc331808a8043 0x844218025802a 0x54029804b09fe)) (q (w 0x172443786f28043 0x21f4112848d08b6 0x4039802100ba 0x21ac0004053802a) (w 0x21bc372405d802a 0xa74143406180e6 0x540308069076a 0x18603180150002))))) (q (q (q (q (w 0x22e27e81b30a75 0x84029805d00c2 0x141c035888080a7 0x13ea02ec53f0b36) (w 0x90417680650196 0x1ac286851b076a 0x5401c8069002a 0x25dc2a540618cc6)) (q (w 0x18603980610a76 0x5cc09a88c700f5 0x144408681ab11b2 0x6b400a80730366) (w 0x1ae34080150072 0x9040ab808d118d 0x1ac034808d8356 0x1a04092808b002a))) (q (q (w 0x17400a805300c2 0x152a029c0730042 0x198c27e853b0382 0x104288406180e6) (w 0x1ae422680730366 0x24c2d4406b899e 0x117403585a30a06 0x184031808b0192)) (q (w 0x174029804b09fe 0x2202029c02100e6 0x1cc29f859b010e 0x21c01c88a480bb) (w 0x14c02e80150cc6 0x15427f40618042 0x152c086847b00d2 0x5403084fd0a76)))) (q (q (q (w 0x84029805d00e6 0x1ac09c850a80ab 0x116c24680b10366 0x5405b80c908ba) (w 0x17402a80630d02 0x15404580530042 0x1bc029802100ba 0x14e05985dc8043)) (q (w 0x10c39440558042 0x17642186628087 0x90413f80a50b21 0x49c0b6830e80c3) (w 0x15401081f7008a 0x114041806080c7 0x10a030c021002a 0x13f429d806109fe))) (q (q (w 0x1bc010805500c6 0x28401e40218102 0x21fc35e403d802a 0xae202ac0150356) (w 0xca030c0211046 0x10c09340638396 0x22e00a806300d7 0x1094214823f0109)) (q (w 0x22c2c44085802a 0x10c29d408b80de 0x22c029404389fa 0x18c037806109fe) (w 0x148a045c0150042 0x1ac00585b3039e 0x22c029804300de 0x1bc03084ff00c6))))))) (q (q (q (q (q (q (w 0x15a021c0150042 0xc416882bb01ea 0x13202bc01500e6 0xa542ca80a30f5a) (w 0x1cc01882d10732 0x1532026c00d002a 0x13fc029804d00ae 0x1cc02180310576)) (q (w 0xc600a802100de 0x2122021c1ab0525 0x5413b808f0e46 0x1d82026c021001a) (w 0x440e38255025e 0x6ac05381550e3e 0x15e006801500de 0x13fc029806b03ed))) (q (q (w 0x1bc026836300ae 0x402026c0310042 0x23c39180f701e6 0x54006827709a2) (w 0x66402b804880c3 0x54026806106c6 0x1772018c0310042 0x179400a842d009e)) (q (w 0x210c02a40498042 0x124010806f0062 0x1bc01888431212 0x174024404d8092) (w 0x1532027c03100de 0x13600a804d027e 0x19f202ac04306c9 0xe40d58087001e)))) (q (q (q (w 0xc4027806900de 0x19a007c0150042 0xc4026800f06c6 0x210c484801500de) (w 0x3e024806f0062 0x6ac028874f0915 0x1a427f854d001a 0x14ec2a5810d08f6)) (q (w 0x124026800f09fa 0x54010806f00e6 0x104039400f8102 0xc641b86e48043) (w 0x212201ac0350c65 0x3413b80510086 0xec42a4039802a 0x23c016403b9156))) (q (q (w 0x3a016c01504ee 0x1e94138400f800e 0x3c18580a902ca 0x10600a81cb0332) (w 0x10402d8063002d 0x72c03780730332 0x27c0084017802a 0x72c0d58155003e)) (q (w 0x20c1514011802a 0x1b403d401f84ce 0x72c00f80730fde 0x18c38c401f802a) (w 0x10600a806f003e 0x27c021c94101ad 0xed40a080010072 0x3c1cb830b0356))))) (q (q (q (q (w 0x21543724049802a 0x1dc43e404d8a8e 0x1cc14e8030809f 0x1cc026811f0082) (w 0x124025804f0082 0x153c4b889008063 0xd1c056404f80e6 0x12c018804e80a3)) (q (w 0xc643980410092 0x3404787ad01d9 0xc4019c03304ee 0x27c0114031802a) (w 0x3c1cb81ab0282 0x11340604023802a 0x25ec22e84b909aa 0x17442ed88891002))) (q (q (w 0x1c02024c07700e6 0x1ae42678021019a 0x200422e845b089a 0x237c352402180ee) (w 0x12c03b80610042 0x3d402f40218046 0x1dc007801500a2 0x12401080230096)) (q (w 0x1d14011804b00c2 0x104037803100c2 0x1bc01880610b02 0xed416b80428043) (w 0x540d5809f001e 0x118c06380d48063 0x90c38a84d5092e 0xd941ae807f05d6)))) (q (q (q (w 0x1443ab809b007e 0x27c344803100fa 0x540d5800100f2 0x1040398021001e) (w 0x198c0da83948003 0x1cc03b804d0fda 0x12c027887d0096 0x21cc01080410002)) (q (w 0x1cc22880288003 0x12c03980770076 0xbcc33340298072 0x151c2a5854f0aa6) (w 0x13da018c53f07a6 0xe402580310052 0x413b800d011e 0x60108041002a))) (q (q (w 0xb5c03f82ff0119 0x6ac03c809f06ca 0x176a014c00f002a 0xc62e885e3004e) (w 0xe603b89750c61 0xdf4242800305b5 0xa6c01c810d048a 0x32422e86b9099e)) (q (w 0xe025807700e6 0xc400189050cc5 0xa40258077079e 0xe02080210002) (w 0xc32c88550909 0xa4025807300ee 0xe02080210002 0x155447e81830179)))))) (q (q (q (q (q (w 0xf4c2a3855305e6 0x12c00180318a7e 0x10401080010052 0x131421c879a8007) (w 0xe647e83510676 0x118c2548005018d 0x1c1a01dc4c5097a 0x10ec0c7844b026e)) (q (w 0x6e401d847d006e 0x1d42d980390376 0x167c2d4802700e2 0x166c2d185b10d8a) (w 0xc29d85590b4a 0xebc03980290096 0x600080210082 0x9dc047800d00a9))) (q (q (w 0x1dc0164003802a 0xc0258077034a 0x4001804b0062 0x3404784f70042) (w 0x1bc00a800104ee 0x7d40fc81be8003 0x1b9435286630212 0xe007809100e6)) (q (w 0x25d403b839500e5 0x14e4024402180ee 0x12c00a859b0036 0xf22013c0170046) (w 0xc5c039801d06b6 0x1cc03b88a7001e 0xca00ec001002e 0x142cf802d80c2)))) (q (q (q (w 0x7ec00184ad0dce 0x2c2d485230056 0x742ac85a50b66 0xebc00a8073004e) (w 0x12c0008017081e 0x240402540038046 0x7c03188f4802f 0x11c2d0401d802a)) (q (w 0xc03b8025036a 0x152407c86e28047 0x1b443838107026a 0x16cc005852303f6) (w 0x12c00f801d0046 0x5403981cb0022 0x2202008c0030002 0x1cfc014804b00ee))) (q (q (w 0x166c00880030ba2 0x5400d853900e6 0x6404f83648037 0x541d583050356) (w 0x12b40024019801e 0x7ec01586a50dce 0x2c2d4859f0a46 0x842ac85a50b66)) (q (w 0x64025802d00e6 0xebc00a80110036 0x1472001c0030002 0x3c36881fb052e) (w 0x42aa8073021a 0x5409f854b0a7e 0x603780030a76 0x1a403b82410095))))) (q (q (q (q (w 0x160cb814c8007 0x20c366875703c1 0x5400781d503be 0x16002802f008a) (w 0x3ac04c82850699 0x3c1cb81ab0942 0x5c05580150332 0x1cc1b18035021a)) (q (w 0x229c01a400b800a 0x194001801180e6 0x400280150016 0xc00081f68007) (w 0x53a001c0010a9a 0xcdc02281b502da 0x90c0a58104800b 0x674083838b070e))) (q (q (w 0x117422f844d0956 0x164096816d0192 0x1fc04b84a10342 0x3c07f806700d2) (w 0x2e0558045002a 0x12c2bb8009066d 0x1140a6816d0016 0x40fb80030002)) (q (w 0x1603b80048013 0x19c02581f700a6 0x240008363002a 0x57c07f40098006) (w 0xe2a005c53b002a 0x124408386650f12 0x122c12b822508e6 0x2c025889f001a)))) (q (q (q (w 0x152a005c16d0a76 0x2ac0b6800b0552 0x429d8073008a 0x151c2a983d30a7e) (w 0xe03780030012 0x53c0d687990109 0xc5c044804b00ee 0x2600a816d001e)) (q (w 0xf41d580590941 0x2e055800f002a 0x2400580050095 0x14c0fb80450006) (w 0x16404a40058002 0x1f241cb80130942 0xd8c0cc80ab001e 0x1dc0084009802a))) (q (q (w 0x1400180090096 0x12a001c00103ee 0xc19b8067016a 0x141b18035021a) (w 0x5403981f700a6 0x1bc000854d0002 0x70102 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h61 h95 h97 h109 h126 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1532,Z2978,Z4112⟩,⟨Z548,(R u40 (R u34 Z1906 34) 40),Z3575,Z548⟩,⟨(R u82 Z912 82),Z2254,Z3922,(R u82 Z912 82)⟩,⟨Z1285,Z2623,Z4019,Z1285⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3118 u123 123) u128 128),(R Z4140 u126 126)⟩,⟨Z630,(R u40 (R u8 Z2021 8) 40),Z3642,Z630⟩,⟨Z966,Z2275,Z3943,Z966⟩,⟨Z1370,Z2682,Z4039,Z1370⟩⟩,⟨⟨Z343,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3319,(R Z4164 u126 126)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 Z2122 34),Z3762,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1064,(R u109 Z2357 109),Z3967,Z1064⟩,⟨Z1424,Z2753,Z4058,Z1424⟩⟩,⟨⟨(R u65 Z450 65),(R Z1796 u97 97),Z3465,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2200,Z3829,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2525,Z3987,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u95 Z1484 95),(R u61 Z2919 61),Z4076,(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 (R u95 Z1588 95) 127),Z3007,Z4117⟩,⟨Z558,(R u98 Z1948 98),Z3582,Z558⟩,⟨Z924,Z2258,Z3928,Z924⟩,⟨(R u82 Z1316 82),(R Z2643 u119 119),Z4025,(R u82 Z1316 82)⟩⟩,⟨⟨Z194,(R u95 Z1638 95),(R (R Z3122 u123 123) u128 128),(R Z4151 u126 126)⟩,⟨(R u109 Z653 109),(R Z2089 u45 45),Z3680,(R u109 Z653 109)⟩,⟨(R u82 Z997 82),(R u109 Z2320 109),Z3949,(R u82 Z997 82)⟩,⟨Z1381,Z2696,Z4044,Z1381⟩⟩,⟨⟨(R Z347 u72 72),Z1777,Z3327,(R Z347 u72 72)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z2154 98),Z3771,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2368,Z3974,(R u18 Z1081 18)⟩,⟨Z1436,Z2795,Z4062,Z1436⟩⟩,⟨⟨Z512,(R (R Z1850 u68 68) u104 104),Z3493,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2221 u111 111) u123 123),Z3860,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1217,(R u34 (R u18 Z2551 18) 34),Z3995,Z1217⟩,⟨(R Z1498 u125 125),Z2946,Z4081,(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u95 Z1595 95) 127),Z3085,Z4121⟩,⟨Z565,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3616,Z565⟩,⟨Z950,Z2265,Z3934,Z950⟩,⟨(R u82 Z1331 82),Z2652,Z4030,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3135 61) 63),Z4156⟩,⟨(R u109 Z660 109),(R u109 Z2097 109),Z3716,(R u109 Z660 109)⟩,⟨(R u82 Z1009 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3957,(R u82 Z1009 82)⟩,⟨Z1399,(R u61 Z2709 61),Z4048,Z1399⟩⟩,⟨⟨(R u1 Z417 1),Z1782,Z3337,(R u1 Z417 1)⟩,⟨Z807,Z2166,Z3789,Z807⟩,⟨(R u82 Z1109 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3978,(R u82 Z1109 82)⟩,⟨Z1447,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4067,Z1447⟩⟩,⟨⟨Z525,Z1881,Z3521,Z525⟩,⟨(R u18 (R Z900 u2 2) 18),Z2226,Z3866,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1260,(R u98 (R u82 Z2583 82) 98),Z4008,Z1260⟩,⟨Z1510,(R (R Z2959 u123 123) u125 125),Z4097,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1600 95),(R (R Z3094 u59 59) u64 64),Z4136⟩,⟨(R Z616 u68 68),(R (R Z2010 u111 111) u119 119),Z3620,(R Z616 u68 68)⟩,⟨Z962,Z2269,Z3938,Z962⟩,⟨(R (R Z1364 u31 31) u59 59),Z2678,Z4034,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),(R u61 Z3184 61),Z4160⟩,⟨Z690,Z2106,Z3724,Z690⟩,⟨Z1048,Z2343,Z3963,Z1048⟩,⟨Z1407,(R (R Z2747 u119 119) u125 125),Z4053,Z1407⟩⟩,⟨⟨(R u65 Z443 65),Z1792,Z3434,(R u65 Z443 65)⟩,⟨Z819,(R (R Z2193 u47 47) u59 59),Z3799,Z819⟩,⟨Z1129,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3983,Z1129⟩,⟨(R u61 Z1465 61),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4072,(R u61 Z1465 61)⟩⟩,⟨⟨Z542,(R u109 Z1893 109),Z3542,Z542⟩,⟨(R u82 Z906 82),Z2242,Z3881,(R u82 Z906 82)⟩,⟨Z1274,(R (R Z2615 u55 55) u59 59),(R Z4015 u126 126),Z1274⟩,⟨Z1515,(R (R Z2964 u123 123) u125 125),Z4108,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1534,Z2994,(R Z4113 u126 126)⟩,⟨Z551,(R u40 (R u34 Z1916 34) 40),Z3577,Z551⟩,⟨(R u82 Z914 82),Z2255,Z3923,(R u82 Z914 82)⟩,⟨Z1288,Z2636,Z4020,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z3119 u123 123) u128 128),Z4142⟩,⟨Z632,(R u40 Z2025 40),Z3661,Z632⟩,⟨Z970,(R u109 Z2307 109),Z3944,Z970⟩,⟨(R u95 Z1372 95),Z2690,Z4041,(R u95 Z1372 95)⟩⟩,⟨⟨Z344,Z1746,Z3321,(R Z4166 u126 126)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z2145 98),Z3763,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z1065,(R u109 Z2359 109),Z3969,Z1065⟩,⟨Z1429,Z2782,Z4059,Z1429⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1827 98),Z3467,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2211,Z3830,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u95 Z1157 95),(R Z2537 u97 97),Z3988,(R u95 Z1157 95)⟩,⟨(R u95 Z1485 95),Z2922,Z4077,(R u95 Z1485 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R u95 Z1589 95) 127),(R Z3016 u126 126),Z4118⟩,⟨Z559,(R Z1955 u104 104),Z3613,Z559⟩,⟨Z926,Z2259,Z3929,Z926⟩,⟨(R u82 Z1322 82),(R (R Z2645 u119 119) u123 123),Z4027,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1640 95),(R u63 (R u61 Z3125 61) 63),(R Z4152 u126 126)⟩,⟨(R u109 Z654 109),(R u109 Z2091 109),Z3684,(R u109 Z654 109)⟩,⟨(R u82 Z998 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3950,(R u82 Z998 82)⟩,⟨(R Z1391 u123 123),Z2697,Z4045,(R Z1391 u123 123)⟩⟩,⟨⟨(R Z350 u72 72),Z1778,Z3328,(R Z350 u72 72)⟩,⟨(R u95 Z753 95),(R u98 Z2157 98),Z3774,(R u95 Z753 95)⟩,⟨(R u82 Z1103 82),Z2370,Z3975,(R u82 Z1103 82)⟩,⟨Z1439,(R Z2804 u126 126),Z4063,Z1439⟩⟩,⟨⟨Z518,Z1852,Z3495,Z518⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2222 u111 111) u123 123),Z3861,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1229 u72 72),(R u34 (R u18 Z2557 18) 34),Z3996,(R Z1229 u72 72)⟩,⟨Z1500,Z2947,Z4087,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u127 (R u95 Z1597 95) 127),Z3091,Z4122⟩,⟨(R Z588 u16 16),(R (R Z2006 u104 104) u111 111),Z3617,(R Z588 u16 16)⟩,⟨Z952,Z2266,Z3935,Z952⟩,⟨(R u82 Z1332 82),(R Z2670 u36 36),Z4031,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3137 61) 63),(R Z4157 u126 126)⟩,⟨(R u109 Z663 109),Z2100,Z3719,(R u109 Z663 109)⟩,⟨(R u82 Z1011 82),Z2329,Z3958,(R u82 Z1011 82)⟩,⟨Z1400,Z2732,(R Z4049 u126 126),Z1400⟩⟩,⟨⟨(R u1 Z420 1),Z1789,Z3339,(R u1 Z420 1)⟩,⟨Z810,Z2170,Z3791,Z810⟩,⟨(R u82 Z1113 82),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3979,(R u82 Z1113 82)⟩,⟨(R u61 Z1454 61),Z2898,Z4068,(R u61 Z1454 61)⟩⟩,⟨⟨Z529,(R u109 Z1886 109),Z3536,Z529⟩,⟨(R u82 Z901 82),Z2229,Z3868,(R u82 Z901 82)⟩,⟨Z1265,(R u98 (R u82 Z2586 82) 98),Z4010,Z1265⟩,⟨Z1512,(R (R Z2960 u123 123) u125 125),(R Z4101 u126 126),Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1606,(R (R Z3096 u59 59) u64 64),Z4137⟩,⟨Z618,(R u40 Z2013 40),Z3632,Z618⟩,⟨Z963,Z2270,(R Z3939 u126 126),Z963⟩,⟨(R (R Z1366 u31 31) u59 59),Z2679,Z4035,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1737 98),(R u61 Z3187 61),(R Z4161 u126 126)⟩,⟨Z698,(R u109 Z2109 109),Z3756,Z698⟩,⟨Z1053,Z2344,Z3964,Z1053⟩,⟨Z1412,(R (R Z2748 u119 119) u125 125),Z4054,Z1412⟩⟩,⟨⟨(R u65 Z446 65),(R Z1793 u97 97),Z3460,(R u65 Z446 65)⟩,⟨Z822,(R (R Z2195 u47 47) u59 59),Z3800,Z822⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2487 u104 104) u128 128),Z3984,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u61 Z1466 61),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4073,(R u61 Z1466 61)⟩⟩,⟨⟨Z543,Z1894,Z3543,Z543⟩,⟨(R u82 Z907 82),Z2250,Z3918,(R u82 Z907 82)⟩,⟨Z1277,(R (R Z2616 u55 55) u59 59),(R Z4016 u126 126),Z1277⟩,⟨Z1516,Z2965,Z4109,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u127 (R u95 Z1583 95) 127),Z2995,Z4115⟩,⟨Z554,(R u98 Z1936 98),Z3578,Z554⟩,⟨(R u82 (R Z916 u66 66) 82),Z2256,Z3924,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1297 18),(R (R Z2641 u119 119) u123 123),Z4022,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z139 u68 68),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z3120 u123 123) u128 128),Z4144⟩,⟨(R u109 Z648 109),(R u40 (R u8 Z2031 8) 40),Z3665,(R u109 Z648 109)⟩,⟨(R u18 Z972 18),(R u109 Z2309 109),Z3945,(R u18 Z972 18)⟩,⟨(R u95 Z1373 95),Z2691,Z4042,(R u95 Z1373 95)⟩⟩,⟨⟨Z345,Z1763,Z3324,(R Z4167 u126 126)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z2148 98),Z3764,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1069,(R u109 Z2362 109),Z3970,Z1069⟩,⟨Z1430,Z2783,Z4060,Z1430⟩⟩,⟨⟨Z498,(R u98 Z1828 98),Z3488,Z498⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2217 u111 111) u123 123),Z3854,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1158,(R Z2538 u97 97),Z3989,Z1158⟩,⟨(R u95 Z1487 95),(R u61 Z2931 61),(R Z4078 u126 126),(R u95 Z1487 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u95 Z1592 95) 127),(R Z3017 u126 126),Z4119⟩,⟨Z562,Z1958,Z3614,Z562⟩,⟨Z935,Z2261,Z3931,Z935⟩,⟨(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),Z4028,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3126 61) 63),Z4153⟩,⟨(R u109 Z657 109),Z2093,Z3688,(R u109 Z657 109)⟩,⟨(R u82 Z1000 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3955,(R u82 Z1000 82)⟩,⟨Z1394,Z2699,Z4046,Z1394⟩⟩,⟨⟨Z352,Z1780,Z3333,Z352⟩,⟨(R u95 Z758 95),(R u98 Z2160 98),Z3784,(R u95 Z758 95)⟩,⟨(R u82 Z1107 82),(R Z2381 u126 126),Z3976,(R u82 Z1107 82)⟩,⟨Z1440,(R Z2805 u126 126),(R Z4064 u126 126),Z1440⟩⟩,⟨⟨Z519,(R Z1877 u45 45),Z3496,Z519⟩,⟨(R u82 (R u65 Z866 65) 82),Z2223,Z3862,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,(R u34 (R u18 Z2561 18) 34),Z4000,Z1235⟩,⟨Z1503,Z2948,Z4091,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 (R u95 Z1598 95) 127),(R (R Z3092 u59 59) u64 64),(R Z4123 u126 126)⟩,⟨Z597,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3618,Z597⟩,⟨Z953,Z2267,Z3936,Z953⟩,⟨Z1341,(R Z2671 u36 36),Z4032,Z1341⟩⟩,⟨⟨(R u65 Z233 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u61 Z3139 61) 63),Z4158⟩,⟨(R u109 Z664 109),(R u109 Z2102 109),Z3721,(R u109 Z664 109)⟩,⟨Z1023,Z2341,(R Z3960 u126 126),Z1023⟩,⟨Z1401,Z2736,Z4050,Z1401⟩⟩,⟨⟨(R u1 Z426 1),Z1790,Z3341,(R u1 Z426 1)⟩,⟨Z813,Z2174,Z3792,Z813⟩,⟨(R u82 Z1115 82),(R (R Z2484 u111 111) u128 128),(R Z3980 u126 126),(R u82 Z1115 82)⟩,⟨(R u61 Z1456 61),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4070,(R u61 Z1456 61)⟩⟩,⟨⟨Z530,(R u109 Z1887 109),Z3539,Z530⟩,⟨(R u82 Z902 82),Z2230,Z3874,(R u82 Z902 82)⟩,⟨Z1268,(R u98 (R u82 Z2587 82) 98),Z4011,Z1268⟩,⟨Z1513,(R (R Z2961 u123 123) u125 125),Z4105,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3111,Z4138⟩,⟨Z620,(R u40 Z2019 40),Z3639,Z620⟩,⟨Z964,Z2271,Z3940,Z964⟩,⟨(R (R Z1367 u31 31) u59 59),Z2680,Z4036,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z341,(R u98 Z1739 98),(R Z3203 u64 64),Z4162⟩,⟨Z716,(R Z2114 u97 97),Z3758,Z716⟩,⟨Z1058,Z2345,Z3965,Z1058⟩,⟨Z1413,(R (R Z2750 u119 119) u125 125),Z4056,Z1413⟩⟩,⟨⟨(R u65 Z447 65),(R Z1794 u97 97),Z3463,(R u65 Z447 65)⟩,⟨(R Z824 u72 72),(R (R Z2196 u47 47) u59 59),Z3823,(R Z824 u72 72)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2488,Z3985,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u61 Z1467 61),Z2912,Z4074,(R u61 Z1467 61)⟩⟩,⟨⟨Z545,(R u109 Z1898 109),Z3559,Z545⟩,⟨(R u82 Z909 82),Z2252,Z3919,(R u82 Z909 82)⟩,⟨Z1280,(R (R Z2619 u55 55) u59 59),Z4017,Z1280⟩,⟨Z1527,Z2966,Z4110,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u95 Z1586 95) 127),Z3001,Z4116⟩,⟨Z556,(R u98 Z1937 98),Z3579,Z556⟩,⟨Z917,Z2257,Z3925,Z917⟩,⟨(R u18 Z1299 18),(R (R Z2642 u119 119) u123 123),Z4023,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R u95 Z1637 95),(R Z3121 u123 123),Z4148⟩,⟨(R u109 Z651 109),Z2064,Z3670,(R u109 Z651 109)⟩,⟨(R u18 Z985 18),(R u109 Z2311 109),Z3946,(R u18 Z985 18)⟩,⟨(R u95 Z1379 95),Z2692,Z4043,(R u95 Z1379 95)⟩⟩,⟨⟨Z346,(R Z1769 u36 36),Z3325,Z346⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z2151 98),Z3765,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1070,(R u109 Z2364 109),Z3972,Z1070⟩,⟨Z1433,Z2789,Z4061,Z1433⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1839 98),Z3489,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2219 u111 111) u123 123),Z3858,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1215,(R Z2539 u97 97),Z3994,Z1215⟩,⟨Z1490,Z2932,Z4079,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u95 Z1594 95) 127),Z3071,Z4120⟩,⟨Z564,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3615,Z564⟩,⟨Z949,Z2262,Z3933,Z949⟩,⟨(R u82 Z1329 82),Z2647,Z4029,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3128 61) 63),Z4154⟩,⟨(R u109 Z659 109),(R u109 Z2096 109),Z3697,(R u109 Z659 109)⟩,⟨(R u82 Z1007 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3956,(R u82 Z1007 82)⟩,⟨Z1395,Z2700,Z4047,Z1395⟩⟩,⟨⟨Z406,Z1781,Z3335,Z406⟩,⟨(R u95 Z767 95),(R u98 Z2161 98),Z3787,(R u95 Z767 95)⟩,⟨(R u82 Z1108 82),Z2435,Z3977,(R u82 Z1108 82)⟩,⟨Z1441,Z2859,Z4065,Z1441⟩⟩,⟨⟨Z522,(R u109 Z1880 109),Z3517,Z522⟩,⟨(R u18 Z890 18),Z2224,Z3864,(R u18 Z890 18)⟩,⟨Z1248,(R u98 (R u82 Z2577 82) 98),Z4006,Z1248⟩,⟨Z1504,Z2958,Z4093,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 (R u95 Z1599 95) 127),(R (R Z3093 u59 59) u64 64),Z4135⟩,⟨(R Z615 u68 68),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3619,(R Z615 u68 68)⟩,⟨Z961,Z2268,Z3937,Z961⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2673 u36 36),(R Z4033 u126 126),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),(R u61 Z3183 61),Z4159⟩,⟨Z665,(R u109 Z2103 109),Z3722,Z665⟩,⟨Z1026,Z2342,Z3962,Z1026⟩,⟨Z1404,Z2745,Z4051,Z1404⟩⟩,⟨⟨(R u65 Z440 65),Z1791,Z3352,(R u65 Z440 65)⟩,⟨Z816,(R (R Z2191 u47 47) u59 59),Z3794,Z816⟩,⟨(R u82 Z1120 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3982,(R u82 Z1120 82)⟩,⟨(R u61 Z1457 61),(R (R Z2907 u119 119) u128 128),Z4071,(R u61 Z1457 61)⟩⟩,⟨⟨Z531,(R u109 Z1892 109),Z3540,Z531⟩,⟨(R u82 Z903 82),Z2233,Z3875,(R u82 Z903 82)⟩,⟨Z1271,Z2594,Z4014,Z1271⟩,⟨Z1514,(R Z2963 u125 125),Z4106,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3113,Z4139⟩,⟨Z621,(R u40 (R u8 Z2020 8) 40),Z3641,Z621⟩,⟨Z965,Z2273,Z3942,Z965⟩,⟨(R u95 Z1368 95),Z2681,Z4038,(R u95 Z1368 95)⟩⟩,⟨⟨Z342,(R u98 Z1740 98),Z3317,Z4163⟩,⟨Z724,(R u34 Z2119 34),Z3760,Z724⟩,⟨Z1059,(R u109 Z2356 109),Z3966,Z1059⟩,⟨Z1418,(R (R Z2752 u119 119) u125 125),Z4057,Z1418⟩⟩,⟨⟨(R u65 Z449 65),(R Z1795 u97 97),Z3464,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2198,Z3826,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2513,Z3986,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u95 Z1475 95),(R u61 Z2918 61),Z4075,(R u95 Z1475 95)⟩⟩,⟨⟨Z547,(R Z1901 u97 97),Z3572,Z547⟩,⟨(R u82 Z910 82),Z2253,Z3921,(R u82 Z910 82)⟩,⟨Z1282,(R (R Z2620 u55 55) u59 59),Z4018,Z1282⟩,⟨Z1528,Z2977,Z4111,Z1528⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
