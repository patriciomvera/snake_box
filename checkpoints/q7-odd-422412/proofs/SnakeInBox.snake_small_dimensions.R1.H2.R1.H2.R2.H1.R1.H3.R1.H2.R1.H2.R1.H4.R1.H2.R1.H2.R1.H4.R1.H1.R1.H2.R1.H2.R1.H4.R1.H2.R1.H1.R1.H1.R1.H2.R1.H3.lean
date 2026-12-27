import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1908857 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 113813011087502) (lf 3383707)) (node (node (lf 113811198713999) (lf 14630748250) (lf 113811198713999) (lf 113811198713999)) (lf 8929043885775664726162) (lf 119311441649815) (lf 3195219)) (node (lf 118208171532423) (lf 103916399665309) (lf 1810593) (lf 3383707)) (node (lf 88521357631641) (lf 5436416071) (lf 68727060930637) (lf 102265185058846))) (node (node (node (lf 13355786375) (lf 133053390143546) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 50033618214931) (lf 3309863)) (node (node (lf 7674638247921714299016) (lf 15704391786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154581) (lf 14564384969) (lf 3514795)) (node (lf 7969822190145161576584) (lf 21475344440) (lf 827491) (lf 15369109520)) (node (lf 1859747) (lf 50033081278475) (lf 1666395641519816754) (lf 12214255651))) (node (node (node (lf 5033287691) (lf 1597552) (lf 5033287691) (lf 5033287691)) (lf 1360121175480811534) (lf 8929206034056095482002) (lf 3473719)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 121510733439131) (lf 3506539)) (node (lf 102815008776339) (lf 1679555) (lf 127558852591782) (lf 117657945423896)) (node (lf 30239724199943) (lf 8634004080183119200394) (lf 68727597867093) (lf 15436374118))) (node (node (node (lf 112709673787531) (lf 119861129461846) (lf 112709673787531) (lf 112709673787531)) (lf 63225610018867) (lf 16443416725) (lf 3227973)) (node (lf 47830836371475) (lf 101717040758936) (lf 14832853149) (lf 3252619)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 1630362445917470762) (lf 13087506460)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 208915598770268) (lf 11677769774)))) (node (node (node (node (lf 1597575) (lf 12214796342) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 62127843434513) (lf 3244315)) (node (node (lf 96217938911367) (lf 15705350250) (lf 96217938911367) (lf 96217938911367)) (lf 3825639445) (lf 118761685926038) (lf 3424599)) (node (lf 7896026202252887867526) (lf 103915929829532) (lf 1712289) (lf 3506559)) (node (lf 10805829777) (lf 14027399367) (lf 130307900154029) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 133605092925651) (lf 3326251)) (node (node (lf 3422740499) (lf 16241279088) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 14564270233) (lf 3359079)) (node (lf 32437539397651) (lf 1597507) (lf 1908965) (lf 133050571571216)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 134706483585203) (lf 1597475))) (node (node (node (lf 9597722763) (lf 1015875) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 6241853525) (lf 3473723)) (node (lf 117108525670547) (lf 66524279136281) (lf 990912328639266970) (lf 3375473)) (node (lf 120409073901723) (lf 1876169) (lf 62129454243913) (lf 128653061865496)) (node (lf 100617059377319) (lf 6241787981) (lf 134705476960436) (lf 16241680498))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 52232775721031) (lf 3211591)) (node (lf 100615582834835) (lf 1414164371814629402) (lf 6376087639) (lf 3449251)) (node (lf 10551816850382935736334) (lf 113812943986823) (lf 130307900137643) (lf 10469810204)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 3162371) (lf 11677859886)))) (node (node (node (node (lf 1335443) (lf 113262180548666) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 14027448521) (lf 3359007)) (node (node (lf 6420178585566483398790) (lf 1876088) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685058227) (lf 66526426882133) (lf 3359067)) (node (lf 48932092846089) (lf 516127) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 1335331) (lf 14564335817) (lf 62129722695761) (lf 126454441230366))) (node (node (node (lf 13745036271623) (lf 14631329882) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 133604958691475) (lf 3522863)) (node (node (lf 12013707411) (lf 16241361010) (lf 12013707411) (lf 12013707411)) (lf 100617327796375) (lf 52233044189259) (lf 3506535)) (node (lf 50031738740763) (lf 811075) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 1482925) (lf 129207314784459) (lf 134156727763122) (lf 13825761358))) (node (node (node (lf 11476787339) (lf 13825253454) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 14832804051) (lf 3408193)) (node (lf 1237015) (lf 8120639529) (lf 1810525) (lf 3482023)) (node (lf 8043618171440365453450) (lf 1026937276964864194) (lf 66528037642313) (lf 10201563160)) (node (lf 100617059360903) (lf 14832738507) (lf 1693419988130267224) (lf 1335420))) (node (node (node (lf 25840603766799) (lf 14362312790) (lf 25840603766799) (lf 25840603766799)) (lf 102816485367955) (lf 52232641470487) (lf 3342667)) (node (lf 118208171548823) (lf 103916399648923) (lf 6376054815) (lf 3219847)) (node (lf 88521357615255) (lf 127008023109831) (lf 129758144315562) (lf 10469900316)) (node (lf 12416589993) (lf 114912858300615) (lf 3293443) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 15369453626) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 941365585509941392) (lf 3522847)) (node (node (lf 1225023080250851336) (lf 15435956326) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 12416622741) (lf 66526426865689) (lf 3490139)) (node (lf 101715631349911) (lf 4228309039) (lf 8634112179769926238370) (lf 13087408144)) (node (lf 811043) (lf 15638012041) (lf 202317723664464) (lf 10604183582))) (node (node (node (lf 900812294652502150) (lf 15436636262) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218125) (lf 133605361344659) (lf 3391797)) (node (lf 14161207443) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3359083)) (node (lf 102815008792731) (lf 1859779) (lf 127008828350631) (lf 102264782405656)) (node (lf 1368103) (lf 120410416439435) (lf 68727597867123) (lf 14631067738))) (node (node (node (lf 13624500363) (lf 13825343566) (lf 13624500363) (lf 13624500363)) (lf 97318457376912) (lf 16443449557) (lf 3522881)) (node (lf 47830836387863) (lf 101717107875993) (lf 68725718556701) (lf 3424627)) (node (lf 1279072873654468620) (lf 56630687899719) (lf 128108407095464) (lf 95667980976156)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 68727329366109) (lf 13087653934))) (node (node (node (lf 96216999387275) (lf 128657491050586) (lf 96216999387275) (lf 96216999387275)) (lf 133603213631667) (lf 12617996333166656798742) (lf 3457359)) (node (lf 100615985488019) (lf 103366643826858) (lf 1810649) (lf 3441021)) (node (lf 87971601793174) (lf 7896134315035445444742) (lf 68727060930667) (lf 10603487262)) (node (lf 15637881001) (lf 114363102478534) (lf 3449251) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 1712209) (lf 3522833)) (node (node (lf 96217938911371) (lf 15435874405) (lf 96217938911371) (lf 96217938911371)) (lf 8929061900174174208146) (lf 118211661586583) (lf 3277139)) (node (lf 118209782210711) (lf 103916399599773) (lf 1777873) (lf 3408255)) (node (lf 88521357631633) (lf 5973286983) (lf 68727060930605) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 12483231802) (lf 10134610055) (lf 10134610055)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3326247)) (node (node (lf 7674638256168252850316) (lf 133056611369066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11437260579666835947558) (lf 14564384921) (lf 3162467)) (node (lf 1269787) (lf 2621502) (lf 860261) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 1666395641519685682) (lf 12215148598))) (node (node (node (lf 2885902347) (lf 16241942642) (lf 2885902347) (lf 2885902347)) (lf 1360121175480778766) (lf 1744981) (lf 3522871)) (node (lf 15944596496403) (lf 3825655833) (lf 121510733373595) (lf 3539307)) (node (lf 120407194820755) (lf 1745091) (lf 127008761233574) (lf 119856968712216)) (node (lf 56628540203047) (lf 8634058123378647646346) (lf 68727597867061) (lf 15704342563))) (node (node (node (lf 112710479093899) (lf 14362124374) (lf 112710479093899) (lf 112710479093899)) (lf 32439150206995) (lf 1761367) (lf 3260741)) (node (lf 47830836371463) (lf 101716906541208) (lf 14832803997) (lf 3375481)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 7046766631) (lf 1695823) (lf 1711436585663037532) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 12214829110) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 62127843418129) (lf 3326235)) (node (node (lf 113810124955783) (lf 917605) (lf 113810124955783) (lf 113810124955783)) (lf 7852171285) (lf 118761685827734) (lf 3473751)) (node (lf 7896026205551422750854) (lf 516155) (lf 120960776274080) (lf 3539327)) (node (lf 10805813401) (lf 14564270279) (lf 130307833233612) (lf 119857371365406))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 118211795902611) (lf 3359023)) (node (node (lf 5570453523) (lf 983152) (lf 5570453523) (lf 5570453523)) (lf 101717107957927) (lf 977398781112287384) (lf 3408231)) (node (lf 50029725442067) (lf 581699) (lf 1941733) (lf 9664659472)) (node (lf 1417385) (lf 120410416455883) (lf 133605898215603) (lf 1335363))) (node (node (node (lf 10403029131) (lf 1597564) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 7852499029) (lf 3522875)) (node (lf 954862087250813074) (lf 3825639449) (lf 120960977617050) (lf 3408241)) (node (lf 120409073868947) (lf 1745101) (lf 62129454243881) (lf 10201464856)) (node (lf 127005338443943) (lf 7315628109) (lf 66528306077785) (lf 983075))) (node (node (node (lf 25839664226315) (lf 14362214486) (lf 25839664226315) (lf 25839664226315)) (lf 92484965266054652776169490) (lf 52232775720983) (lf 3162443)) (node (lf 118207768879251) (lf 1414164371814563866) (lf 6376087631) (lf 3473785)) (node (lf 10551960982613777399830) (lf 127008023060679) (lf 129207851638955) (lf 15369207836)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 3187075) (lf 133052584837166)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 14027448465) (lf 3408159)) (node (node (lf 7600770206283894702214) (lf 1015909) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12148170901) (lf 66526426882121) (lf 3391835)) (node (lf 10330428896601853558792) (lf 4228341815) (lf 106994141352965631956762658) (lf 95667175669776)) (node (lf 319523) (lf 15638077641) (lf 1657386792527921232) (lf 128653464518686))) (node (node (node (lf 22541666230281) (lf 1597541) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 133605361377491) (lf 3162419)) (node (node (lf 14161191059) (lf 1015928) (lf 14161191059) (lf 14161191059)) (lf 828762948696850582) (lf 51133398278219) (lf 3539303)) (node (lf 85231410240267290920763402) (lf 1630403) (lf 1612345848116297766) (lf 10939990040)) (node (lf 1876141) (lf 120410282221707) (lf 1099011914909499570) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 15369617486) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 16443416787) (lf 3440961)) (node (lf 17044108140563) (lf 8120639513) (lf 68725718605909) (lf 3539313)) (node (lf 8043618172539877081226) (lf 1630279) (lf 66528037642281) (lf 86871887822876)) (node (lf 127005875364007) (lf 15906480331) (lf 1693419988130267192) (lf 100067235512366))) (node (node (node (lf 43433863553039) (lf 14630559834) (lf 43433863553039) (lf 43433863553039)) (lf 133603213615283) (lf 12617996333166656897094) (lf 3359055)) (node (lf 100615582834823) (lf 103916399583387) (lf 6375989279) (lf 3375485)) (node (lf 88521357615247) (lf 118211393151111) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 11879653513) (lf 114912858300559) (lf 3326211) (lf 12214362166)))) (node (node (node (node (lf 4765048839) (lf 126456320278586) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 1728595) (lf 3178789)) (node (node (lf 114908697059465) (lf 133056342933606) (lf 114908697059465) (lf 114908697059465)) (lf 16443187381) (lf 66526426767385) (lf 3539291)) (node (lf 7969714099905612644488) (lf 4228309023) (lf 8929260084949279064226) (lf 113259361976336)) (node (lf 1368227) (lf 1663051) (lf 1990771) (lf 10604216350))) (node (node (node (lf 900812294652559497) (lf 15704342595) (lf 900812294652559497) (lf 900812294652559497)) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 3359031)) (node (lf 12013756563) (lf 101167352037526) (lf 12765570287955624935450) (lf 3391851)) (node (lf 120407194837147) (lf 630857) (lf 127558852821190) (lf 10201096216)) (node (lf 30239724216359) (lf 129206509461643) (lf 66528306159701) (lf 1335397))) (node (node (node (lf 7453250302387237781643) (lf 133054732320846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318323159184) (lf 14564368533) (lf 3547567)) (node (lf 30238247673863) (lf 833265998702641304) (lf 68725718491165) (lf 3473779)) (node (lf 121506572230805) (lf 56630687948871) (lf 1925227) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 1711436585663037532) (lf 113261375242286))) (node (node (node (lf 87420906365063) (lf 14630649946) (lf 87420906365063) (lf 87420906365063)) (lf 133602945163411) (lf 12617996332616565440534) (lf 3490127)) (node (lf 118208171532435) (lf 103366643826842) (lf 14832836769) (lf 3473789)) (node (lf 87971601793166) (lf 8486430125394151096454) (lf 62129722712141) (lf 10940039198)) (node (lf 15637749897) (lf 936862535504150670) (lf 3482023) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 12214730806) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 62127843434573) (lf 3424537)) (node (node (lf 113810124955787) (lf 15436914790) (lf 113810124955787) (lf 113810124955787)) (lf 1482805) (lf 118761685926086) (lf 3359063)) (node (lf 118209782145159) (lf 103916332548252) (lf 14564335777) (lf 3441023)) (node (lf 10805829789) (lf 5973352521) (lf 62129722466349) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 12483264570) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 102158438020455122562727954) (lf 3424553)) (node (node (lf 1204243) (lf 15704457322) (lf 1204243) (lf 1204243)) (lf 11437260579666835947542) (lf 119311441666201) (lf 3309923)) (node (lf 32437673631771) (lf 21475344440) (lf 893029) (lf 128652524994576)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 1666395090623021106) (lf 12482723875))) (node (node (node (lf 5033385995) (lf 983107) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 5973385299) (lf 3359035)) (node (lf 29139004497941) (lf 8120639543) (lf 120410684874907) (lf 3309933)) (node (lf 102815008776331) (lf 1679561) (lf 1908841) (lf 15369175064)) (node (lf 56628540137479) (lf 1679437) (lf 68727329169461) (lf 15704809578))) (node (node (node (lf 112710479126669) (lf 15369683030) (lf 112710479126669) (lf 112710479126669)) (lf 63225878454323) (lf 52232775721043) (lf 3293509)) (node (lf 47832447049751) (lf 1531963) (lf 14832738461) (lf 3408249)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 7046897705) (lf 52232238784587) (lf 778303) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 12482797626) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 62127843385361) (lf 3490077)) (node (node (lf 113811198697607) (lf 1876080) (lf 113811198697607) (lf 113811198697607)) (lf 11363716797751741530132) (lf 118211594469526) (lf 3490135)) (node (lf 1253401) (lf 516151) (lf 1859683) (lf 85771570872336)) (node (lf 10805813393) (lf 15638012103) (lf 130307833233580) (lf 10604027934))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 133605361361107) (lf 3408175)) (node (node (lf 10134659219) (lf 1015920) (lf 10134659219) (lf 10134659219)) (lf 101717107957911) (lf 1794139) (lf 3424615)) (node (lf 50029725442059) (lf 614467) (lf 2007269) (lf 9664692240)) (node (lf 1482921) (lf 129206509478091) (lf 134156727894226) (lf 1597603))) (node (node (node (lf 11476770955) (lf 117661569302606) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 7852433429) (lf 3350935)) (node (lf 954862087519248530) (lf 8120639541) (lf 120960977551514) (lf 3441009)) (node (lf 120409073868939) (lf 1876173) (lf 66527500755017) (lf 133051108442136)) (node (lf 100616656707719) (lf 7315496973) (lf 66528306077753) (lf 1335416))) (node (node (node (lf 25839664226311) (lf 133055269191766) (lf 25839664226311) (lf 25839664226311)) (lf 102816619602099) (lf 48934106488855) (lf 3244363)) (node (lf 87421443301511) (lf 11584834533905444192282) (lf 6376087583) (lf 3539321)) (node (lf 10551960982613777399822) (lf 118210990497927) (lf 129758144512202) (lf 126454307012636)) (node (lf 11342766217) (lf 12322848423588720590862) (lf 3227907) (lf 11677925422)))) (node (node (node (node (lf 873787397950750854) (lf 119859250413626) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082649227) (lf 14027432081) (lf 3473695)) (node (node (lf 7600842263877932630150) (lf 1876092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16443154611) (lf 48934106505241) (lf 3440987)) (node (lf 10330573028832560988180) (lf 4228341807) (lf 106994141370980030466244642) (lf 100065222246416)) (node (lf 352291) (lf 14027399305) (lf 202317723697256) (lf 10604118046))) (node (node (node (lf 40133852274697) (lf 1876163) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 120410953375891) (lf 3277107)) (node (lf 10403111059) (lf 101167352135846) (lf 52232909905995) (lf 3309929)) (node (lf 87421711769747) (lf 1663171) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 1876149) (lf 129206375243915) (lf 133605831098546) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 14295916693) (lf 3473729)) (node (lf 30238247673875) (lf 66524279021593) (lf 68725718605901) (lf 3359091)) (node (lf 1286173) (lf 47834058006599) (lf 108807456308923179341512744) (lf 10469269532)) (node (lf 127005338427527) (lf 13758980237) (lf 1693419988130136120) (lf 102266258800686))) (node (node (node (lf 43433863667727) (lf 15369715802) (lf 43433863667727) (lf 43433863667727)) (lf 133602810945683) (lf 12617996333166656897046) (lf 3408207)) (node (lf 118207768879239) (lf 102816351084699) (lf 12913148743045081579550) (lf 3391869)) (node (lf 88521357582479) (lf 127007486173319) (lf 129207784521898) (lf 10469965852)) (node (lf 15637815465) (lf 114912858267791) (lf 3350935) (lf 13087719478)))) (node (node (node (node (lf 9597689991) (lf 128655343566906) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 50033618231379) (lf 3309861)) (node (node (lf 114909770817673) (lf 15436021862) (lf 114909770817673) (lf 114909770817673)) (lf 12685058197) (lf 14564384981) (lf 3211615)) (node (lf 7969822190145161576596) (lf 4228243487) (lf 8929278099347788546210) (lf 117657408552976)) (node (lf 1400995) (lf 58829979623499) (lf 63228563054643) (lf 11677319203))) (node (node (node (lf 1138699) (lf 15705071722) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 8929188018558074372242) (lf 3408183)) (node (lf 14161240211) (lf 100617260679318) (lf 12765570287405265141786) (lf 3441003)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 127558852821158) (lf 13087473688)) (node (lf 56628003282983) (lf 129207314768011) (lf 66528306159669) (lf 1876131))) (node (node (node (lf 15944059559947) (lf 13825409102) (lf 15944059559947) (lf 15944059559947)) (lf 1466419) (lf 16443482325) (lf 3178821)) (node (lf 47830433718279) (lf 101717040857256) (lf 14832853205) (lf 3506547)) (node (lf 121508719763613) (lf 47834057990151) (lf 59930565173291) (lf 102265050841116)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 208915598835820) (lf 117659421818926))) (node (node (node (lf 96217938927759) (lf 133055537627226) (lf 96217938927759) (lf 96217938927759)) (lf 133603213598867) (lf 119311441748167) (lf 3539279)) (node (lf 118209782145171) (lf 103366643761306) (lf 1810641) (lf 3539325)) (node (lf 87971601760398) (lf 8486466154191170060422) (lf 62129722712109) (lf 95668115193886)) (node (lf 1400875) (lf 114363102478478) (lf 3514795) (lf 12214640694))))) (node (node (node (node (node (lf 1335431) (lf 133053121708086) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 62127843434569) (lf 3490073)) (node (node (lf 113811198697611) (lf 15704342629) (lf 113811198697611) (lf 113811198697611)) (lf 7852171315) (lf 972895731106496662) (lf 3408215)) (node (lf 6715326495144419672198) (lf 103916332482716) (lf 1777825) (lf 3473791)) (node (lf 10805829785) (lf 7047094345) (lf 110016382146554406048989228) (lf 113260301500446))) (node (node (node (lf 13355835527) (lf 13825065027) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 120410953392339) (lf 3162411)) (node (node (lf 5570207763) (lf 15704490090) (lf 5570207763) (lf 5570207763)) (lf 11437260579666835849238) (lf 14564368537) (lf 3342691)) (node (lf 50029859676187) (lf 2621496) (lf 1876195) (lf 9664593936)) (node (lf 1417379) (lf 99740291179273090748661770) (lf 134706483716275) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 1597560) (lf 5033517067) (lf 5033517067)) (lf 97318524477583) (lf 6241820755) (lf 3391803)) (node (lf 46731190542357) (lf 66524279136297) (lf 120960977617098) (lf 3285391)) (node (lf 120407194820747) (lf 1745097) (lf 66528037642343) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 134706483601589) (lf 1335408))) (node (node (node (lf 774704907479523466) (lf 126458199326806) (lf 774704907479523466) (lf 774704907479523466)) (lf 32439284424723) (lf 48934106587207) (lf 3342661)) (node (lf 87421443301523) (lf 1414164371814629418) (lf 995415378645057692) (lf 3424633)) (node (lf 1302559) (lf 127007486189767) (lf 130307900334283) (lf 119857237147676)) (node (lf 10920940896786378440712) (lf 52232238784583) (lf 25636356158) (lf 128654538260526)))) (node (node (node (node (lf 1597579) (lf 13087752250) (lf 1597579) (lf 1597579)) (lf 129204361732267) (lf 14027448525) (lf 3522845)) (node (node (lf 113811198828687) (lf 16242221170) (lf 113811198828687) (lf 113811198828687)) (lf 12416622771) (lf 1777753) (lf 3539287)) (node (lf 48929945346069) (lf 516143) (lf 63229100089443) (lf 86871082516496)) (node (lf 10805780625) (lf 13490512009) (lf 130307430383788) (lf 15369224222))) (node (node (node (lf 7305658333200028598407) (lf 14630469699) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611234445) (lf 120410819158163) (lf 3457327)) (node (node (lf 10403094675) (lf 16241328242) (lf 10403094675) (lf 10403094675)) (lf 101717107859607) (lf 52233044189267) (lf 3457383)) (node (lf 50031738724379) (lf 680003) (lf 1892455) (lf 85772107743256)) (node (lf 1876137) (lf 113813212455051) (lf 134156727894194) (lf 13825064995))) (node (node (node (lf 10403045515) (lf 119860592590926) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 14564368595) (lf 3375425)) (node (lf 954862087519273109) (lf 3825541145) (lf 120410617757850) (lf 3457393)) (node (lf 6862900449933387776138) (lf 1876181) (lf 66527500754985) (lf 10201530392)) (node (lf 127005875314855) (lf 14027432139) (lf 66528305946681) (lf 1015843))) (node (node (node (lf 43431850270727) (lf 14362280022) (lf 43431850270727) (lf 43431850270727)) (lf 133602945179827) (lf 52232641470535) (lf 3260747)) (node (lf 100615985504407) (lf 103916399648939) (lf 6376054863) (lf 3187075)) (node (lf 10551960982613777367054) (lf 127007083520135) (lf 129758144512170) (lf 128653330300956)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 3260675) (lf 11677958190)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 14027399313) (lf 3490079)) (node (node (lf 1187857) (lf 128658296356966) (lf 1187857) (lf 1187857)) (lf 12685090997) (lf 66526426882073) (lf 3473755)) (node (lf 10330573028832560988168) (lf 4228341791) (lf 133606435250403) (lf 102264245534736)) (node (lf 417827) (lf 15638143177) (lf 202317723697232) (lf 133051511095326))) (node (node (node (lf 900812294115631238) (lf 15435874371) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906349229) (lf 133605092909203) (lf 3326259)) (node (lf 12013723795) (lf 101167352135830) (lf 12765570287955625001034) (lf 3342697)) (node (lf 87421711769739) (lf 1728707) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 2007157) (lf 14630469667))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 97318457409680) (lf 14832836821) (lf 3506497)) (node (lf 47830433718291) (lf 101717107974297) (lf 68725718605853) (lf 3391859)) (node (lf 1279072873654468628) (lf 56630151028807) (lf 108807751488355205353373736) (lf 10940022812)) (node (lf 127005875298439) (lf 14832771277) (lf 1693419987324829752) (lf 11677491246))) (node (node (node (lf 87420906365067) (lf 126458467762266) (lf 87420906365067) (lf 87420906365067)) (lf 102816619585683) (lf 12617969311018801217558) (lf 3440975)) (node (lf 118209782161559) (lf 846779546229620890) (lf 14832836817) (lf 3416479)) (node (lf 87421577519247) (lf 127008023044231) (lf 1941613) (lf 10469998620)) (node (lf 12416524425) (lf 113813078204559) (lf 3416479) (lf 113261912113206)))) (node (node (node (node (lf 11208302727) (lf 12483166266) (lf 11208302727) (lf 11208302727)) (lf 8633913991695816810658) (lf 63228026216531) (lf 3326245)) (node (node (lf 7674566190327676371080) (lf 15436054630) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443220149) (lf 119311441764505) (lf 3318163)) (node (lf 7969822186296669536392) (lf 21475344440) (lf 1876069) (lf 119856431841296)) (node (lf 1466531) (lf 58829979639883) (lf 1666395641519816786) (lf 11678277678))) (node (node (node (lf 2885804043) (lf 917571) (lf 2885804043) (lf 2885804043)) (lf 1360121175480811558) (lf 8929206032956583854226) (lf 3424567)) (node (lf 14161436819) (lf 1515577) (lf 121510733439179) (lf 3457387)) (node (lf 120407060603019) (lf 1646787) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 56628540153895) (lf 8043708269824413548682) (lf 68727329415221) (lf 15435874339))) (node (node (node (lf 24740957921293) (lf 13825441870) (lf 24740957921293) (lf 24740957921293)) (lf 32439284441139) (lf 14832803989) (lf 3195205)) (node (lf 47832447000599) (lf 101717040857240) (lf 14832853197) (lf 3539315)) (node (lf 8117288054694580748428) (lf 56630151012359) (lf 1630362445917470794) (lf 10469531676)) (node (lf 1384489) (lf 15906480269) (lf 208915598835804) (lf 119858445107246))) (node (node (node (lf 113810124972175) (lf 14630715482) (lf 113810124972175) (lf 113810124972175)) (lf 6863008549520194945170) (lf 119311441748119) (lf 3162451)) (node (lf 100615985488007) (lf 102816283967642) (lf 14832771233) (lf 3359103)) (node (lf 87421510402190) (lf 1646665) (lf 68726792478797) (lf 100066161770526)) (node (lf 32438747504683) (lf 114363102445710) (lf 3547567) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c245ac4330909 0x122245bc32b0662 0x14ca2d4c2b70b52 0xd420c9c1930332) (w 0xe241fe48b98722 0x1c0435448bb8802 0x184245fc64f117b 0x193a308c64f0e02)) (q (w 0x184419148c18e02 0x1846098816b82d6 0x1baa461c0b505f5 0x231635785d30bf6) (w 0xc94463c5ff0cb1 0x1ba437348c98d66 0x174c466c6531197 0x234616288cf864a))) (q (q (w 0x234e37386e90d99 0x14ea46ac5d30b32 0x12941a848d78a2e 0x2366380862a894b) (w 0x236e187830d0fa5 0x174246ec5470b31 0x1c242f348df8a8e 0x5bc30b85fd0e13)) (q (w 0x180437f85e691c3 0x1b8a472c6e311c7 0x1b9c2ea48e78e02 0x1c0437f48e98bf2) (w 0x23b645e86e291d7 0x23be2a388df0a62 0xc92478c7010c89 0x23d62ea88f3919a)))) (q (q (q (w 0x14dc47bc5fb0d5d 0x23ee13d801491f3 0x237a475c8eb0dc5 0x230431548fd91ca) (w 0x239c31d48ff864a 0x17dc32382e691cf 0x131a480c5e70e06 0x23142994903876e)) (q (w 0x241e15f82b6920b 0x131a484c1ef0ab1 0x8c1ff490b8866 0x8c0298014921b) (w 0x24461e788b8921f 0x1c04364491387fe 0xaf248bc6ff122b 0x246613d85b50a72))) (q (q (w 0x246e1f98395005d 0xc8a30cc5ff0c31 0x1bfc300891d8c9e 0x85c129491f8bce) (w 0x248e46c891c9243 0x9e415b49258482 0x3cc0e882ba924f 0x24ae46c86c89253)) (q (w 0x8fa496c27905f1 0xd4c23948ff91fe 0x5f405a817a925f 0x9f40a082fa9263) (w 0x1df410b87809267 0x24de0dc82bc926b 0x5f249cc3130bcd 0xc343f8493b81da))))) (q (q (q (q (w 0x50c265493d8616 0x244e4898400927f 0x73c2a081f90569 0xc3c18587d49283) (w 0x67c13e80149287 0x21841b8887684fb 0x251e20983fe928b 0x18ca4a4c18902f9)) (q (w 0x40c0bf46338dde 0x253616282a29297 0x10a424484590b59 0x25461d783f8929f) (w 0x23fa4a9c29b0b91 0x170c2ee48ff862a 0x255e2a9859492ab 0x122a00fc01f0071))) (q (q (w 0x1aa24acc3890722 0x25762c9895b922a 0x175c4afc8d30b29 0x258e2bc854712c3) (w 0x18044b2c64f0641 0x25a6478864e92cf 0x5f24b5c1d30a79 0x23c0bd496d81e2)) (q (w 0x20b43da801492df 0x128c078811a8f6b 0x1f4c04787f692e3 0x25d6041801492e7) (w 0x25de3e987f50f46 0x1f4442589750fdd 0x25e630086f292eb 0xc8a315c62b0485)))) (q (q (q (w 0x17dc328897b8616 0x1b4433c497d8dea 0x193c300862a92ff 0xfb24c0c97b0c57) (w 0x19ea4c1c6010ce6 0x1bdc328467b8d42 0x261e19189858dea 0x1e024c4c4e90f15)) (q (w 0x1c04348498b8626 0x184c37b8646931b 0x20c43dc80148c27 0x263e4c686f28f73) (w 0x264644084e910e1 0x1f463e8884b0029 0x264e40787a70029 0xcf44cac5f50ccd))) (q (q (w 0x10441a849978c3e 0x266e1b883f89333 0x179a4ccc4df1331 0x17e62fc899d8e0a) (w 0x213a24fc49f0949 0x2182252c7df011e 0x177a4cfc4eb09de 0x21442749a18dea)) (q (w 0x17ec31749a38f72 0x25c60c389708c5f 0xd424d2c64f12f5 0x13c443849a7881e) (w 0x13c442649a98f36 0x13bc3c449ab8f0e 0x1fea4d5c9ab09e6 0x524d6c7f909d2)))))) (q (q (q (q (q (w 0x26be1a887bd8f7a 0x26c60a181470029 0x26ce19a8337098d 0x193c4dac7010c75) (w 0xba24dcc2a7136f 0x1ba434449bb84ba 0x26fe3808684937b 0x175423c89c18dc6)) (q (w 0x16642ff86d29387 0x238c32746598cb2 0x524e3c97b138b 0x1c1a3d1c7f50f46) (w 0x17fc31849c98da2 0x19da4e5c2430c63 0xb1443749cd937a 0x74c15e49cf8ff2))) (q (q (w 0x274e37b86f493a3 0xba22fec5fd0c2d 0x185e32786010c8a 0x230434249d592f6) (w 0x275e047817e9183 0x5144ecc08502f5 0x2776047824e93b7 0xc8a4efc65d0679)) (q (w 0x17d430f49e18ca2 0x21c12945f58346 0x5402782528c3f 0xbf417c80bb0556) (w 0xc343bf49e3841a 0x279e041817a93cb 0x5044f4c0e702f1 0x27b629685ae93d7)))) (q (q (q (w 0x15417c49ef8a4e 0x14417f49f185f6 0x27d632b832293e7 0x12224fbc14902fd) (w 0x20c3ed49f9886a 0x67c15e49fb810a 0x5043dc49fd8336 0x5fa4ffc149028a)) (q (w 0x280e0a28a018106 0x281619983370919 0x281e187830d12e5 0x504504c30d0f45) (w 0x50400a4a0b828a 0x260c3274a0d828a 0x283e10b85709307 0x524dcc9b9064d))) (q (q (w 0x1b8c2ea4a118176 0x285628b856e9427 0x5e250bc62b0645 0x1c043394a198286) (w 0x287637b86929437 0x288625c8a1f8d0e 0x1852511c37107fd 0x23dc3454a2592fe)) (q (w 0x1df427887dc944f 0xfe402980909453 0xccc1be409187fe 0x1e3c27888649457) (w 0x1df418b87d4945b 0xc7418a8780945f 0x13cc3be4a2f945e 0x26243c44a318fb6))))) (q (q (q (q (w 0x13c427688609313 0xee426349899312 0x28d60e985409467 0x28de3c284f11059) (w 0x16451cc1d304a5 0x21c1ff83fd06fa 0x226c20f88769477 0xc44187877c947b)) (q (w 0xccc19c8542947f 0x1e64276887e9483 0x29162a385349487 0x291e3cc84f310b9) (w 0x29263cc84f110dd 0x292e3cf87d90029 0x28144fec9fd0029 0x117c0ad80cc949b))) (q (q (w 0x1ec400a40af815e 0x143c3c9415b9052 0x14b42d647b18f2e 0x8541274a4f8a4e) (w 0x66c0ed4a51810e 0x295613b82b694a7 0x17ec3674a5781d2 0x15c2b8851c94b3)) (q (w 0x8dc2b84a5b801e 0xf642c74a5d845a 0x1c0435c4a5f8a56 0x175a531c6e314c3) (w 0xffa532c59311a6 0x8141754a6786ea 0xb840d682de94d3 0x1b942fb89a085bf)))) (q (q (q (w 0x26862dc82e18baa 0xc92535c5e511e5 0x70c315c5e50c56 0x29be495859494db) (w 0x1ae236cc6e90db1 0x29c62ca86b9922a 0x1b52539c5e5063d 0x29de3278a758e02)) (q (w 0x29e61998337090d 0x177c53dc9850641 0x29fe53086f294fb 0x29d43644a818abe) (w 0x2a1621383509507 0x175a4bcc9790da9 0x3ec00a4a878dc6 0x151c5324a898202))) (q (q (w 0xa5c17d4a658af2 0x274c3724a8b851e 0x2a3e2e985db151b 0xc82548c14902f5) (w 0x1bbc2f446178c2e 0x68c000861b1527 0x8061008207152b 0x1e6254bc5bb0ba9)) (q (w 0x1bdc36b4a998b72 0x2a7653a86e29537 0x11ac1524a9f8b42 0x17dc371863d0baa) (w 0x179436a86d70c02 0xa9447385d48bef 0x17dc2d1847108ca 0x17944b244718bca))))))) (q (q (q (q (q (q (w 0x1b5c37b86aa8bef 0x1b5e2d285370c7b 0x254cca990f35 0x28aa2f4c5eb0bd2) (w 0x3e400a45eb8712 0x274c3654aa181fe 0x2a9601583fe9547 0x168a553c5b70bb9)) (q (w 0x18042fb4aa98b72 0xb0c2fbc2a70c76 0x17ac1fe4aab8bca 0x259c31d45eb8802) (w 0x2ab611582228c77 0x18b632386f70c59 0xa92557c9870bbd 0xb143a7463b8c76))) (q (q (w 0x25a41754ab18586 0x2ad616287d29567 0xbb255bc2c90e61 0x192a55cc5e504d2) (w 0x2ae655c85ff8bfe 0x177a55dc5770bc1 0x15dc2ee4abd8b72 0x2b06068817e957f)) (q (w 0x146e0d085270a35 0x5f2561c8f10de5 0x17ec3204ac58116 0x15402b85748c83) (w 0x19140fe82ea958f 0x1002322c60104a6 0x14c2ba4ac9876e 0x16e42384acb80a2)))) (q (q (q (w 0xc92566c26908e3 0x151c2eb4acf858a 0x19ce48a867295a3 0x17ec32a49158b32) (w 0x185e2f2861695a7 0xc94569cad30d9d 0x185a56bc59715ab 0xb1443f4ad984d2)) (q (w 0x2b7632a832295b7 0x9022fdc6cf0bf6 0x2e40bc4adf94de 0x26de4db82a495c3) (w 0x1afa571c14b0995 0x2b9e3248ae58da2 0x2ba61168233049d 0x1aba575c1e9049d))) (q (q (w 0x2b9c17546418c82 0x1aea573c2050ac6 0x15dc2cb46bb8dee 0x24ae495824095db) (w 0x2bbe19a8337099d 0x197433fc6ef0cfd 0x19aa578c33d0846 0xe9432e866b8dde)) (q (w 0x16e442f4af3867a 0x26440a187d095eb 0x266626e899895ef 0x2be6045808f1495) (w 0x540ce82ff0f4d 0x24ee045893a8f4f 0x133257dc5450bad 0x125c2eb4afd89fe))))) (q (q (q (q (w 0x2c062bc85e095ff 0x33a581c50907fd 0x33e060829908b6 0x12241b2849d06a1) (w 0xd942454299891a 0x10cc267445b8942 0x2c1e2bc8596960b 0x90a584c6e90d59)) (q (w 0xdc42004a6f94de 0x2c3626f83509617 0x1232587c4dd098d 0xd42588c029005a) (w 0x25642448b1388ae 0x23c1fe4b1587ae 0x9401683fa962f 0x2c6e284817c9633))) (q (q (w 0xd4258ec0b50995 0x123258fc49d0942 0x16e45094b2186e6 0x2c8e54e85d49427) (w 0x2a8e2f08aa30b29 0xb8a592c50702f1 0x2a742d14b278356 0x167a594c5b90baa)) (q (w 0x122a36ac6010daa 0x11441a84b2b963e 0x2cbe26e8b0c965b 0x17524e5c9cb0dd9) (w 0x6ac12b4b31892e 0x14040bd425784b2 0x2cce1f8848484b3 0x2cd612c805707f9)))) (q (q (q (w 0x190629a8641054d 0x2cde2cc895b0a69 0x178259cc21904a5 0x76429e4a819502) (w 0x269e20889a69677 0xccc26781770801 0x8144958596967b 0x18bc120492b8af2)) (q (w 0x104c03f83fa967f 0x2d0e04784009683 0x17940e189cb15a1 0x14ec0f781d89397) (w 0xb244e588391482 0x123c3fa873d108e 0x2814242810301e2 0x292c19c83330f5a))) (q (q (w 0x1a4004800f0026 0x20b45a188410802 0x2d16199883109d2 0x2d1e3dc84e90f69) (w 0x2d2615b81eb14a5 0x1ccc00a4b4b857a 0xcdc5a247338e7a 0x13ac43a4b45866a)) (q (w 0x1bcc2f04b4d90a6 0x1972300c601169f 0x2a4e19e80011526 0x31c06180350062) (w 0x2a5201ac115022e 0x1722063c25f04ce 0x13ac43f4267853e 0x69400a4b5190ba)))))) (q (q (q (q (q (w 0x1ee4275815a834b 0x5ea5aac0bd16a7 0x13ac3fb4b5780ee 0x13ac3a14b598ff6) (w 0x9e415e4b5b8e7e 0x213c274884c96bb 0x13bc4294b5f933e 0x13bc3da4b6190ca)) (q (w 0x9e417f4b6382b6 0x265e4cb81a296cb 0x2d9e41684ef1051 0x21a25b4c8f10d91) (w 0x1c6a5b5c85709de 0x1f7238ec71d09de 0x21625b6c7db09de 0x20525b7c86b09de))) (q (q (w 0x2d125b8c81309d2 0x2cf619a8337167a 0x2d1643384e910ed 0x2dce3ee84e90fbd) (w 0x2dd63a084e90e85 0x2dde3e982c30e69 0x2ddc16181c30e8d 0x2dde2f282a50552)) (q (w 0x15e45bcc4d70bc1 0x21ac274887a96f7 0x1dc0c4817a96fb 0x2e0614f830896ff) (w 0x5f228cc5270a31 0x7ac0db4b83810a 0xadc15e82970426 0x2e1613c82fb05fe)))) (q (q (q (w 0x16b25c3c4330911 0x10b42658b8988ba 0x2e360c389ea9717 0x269c5c7c3b707f1) (w 0x145c3f2835b0fb6 0x2e461a987e30fb2 0x2e4e07e81050029 0x2e5626783d10995)) (q (w 0x146a5cbc2790b69 0x184c0b64b998a72 0x45a18bc31705d2 0x1502309c03305aa) (w 0xf025cdc3930712 0x2e7626584c700ae 0x179a5cfc14905f5 0x18043484ba191b6))) (q (q (w 0xbfa5d1c4b70d23 0x2e960a484cf0ad6 0xe25d3c5790abd 0x2a4a01cc021071e) (w 0xd42549c421083a 0xc925d4c4a9094e 0x1b4434b4bab85a6 0x1afe2b284b70d7e)) (q (w 0xa7c17c4bad873e 0xdc42464baf852a 0x2bae57582529763 0x2ece02b804f07f9) (w 0x1bfa5dac7030bcd 0x175a4b3c5e712ce 0x16ba5dbc73505a6 0x9742d84bb984f2))))) (q (q (q (q (w 0xa942fc863e9777 0x18fe38385e68bf3 0x2d925ddc5b71775 0x1bcc2ee4bbd8436) (w 0x179c37f8701177f 0x1f5451786109783 0x2f0e37b8bb48c23 0x199c19e4bc58dea)) (q (w 0x2f1e08e87348ccf 0x2f262db85dd0fdd 0x14f25e5c31b0fa5 0x156429d8bcd805a) (w 0xd2c28b858f0356 0x2f462868574979f 0x9e44f88a5d0b1d 0x2e4c3be84ed0c22))) (q (q (w 0x116424480d10206 0xd2c3ec87e30f3e 0x179c4e486ae8c23 0x27263f485470a62) (w 0xd4c3be8a2f09da 0x2c7c14c84850206 0x2e4e3f287d90fc6 0x2e4a5e9c0f70e69)) (q (w 0x16b42d8850d04f2 0x18461a587ed0c22 0x163c477823117a1 0x174a5c9c7e30fd2) (w 0x1c043718bd1956a 0x15d428685310d52 0x1fa42c785470462 0x16dc22c848506a6)))) (q (q (q (w 0x2f563f2834b0fc6 0x151c29888ed0bad 0x5fa5ebc7e50fd2 0x9f45068bd9810a) (w 0x2f764c285e097b7 0xc6c4e4c9c90fc9 0x2f7e3e9877d09da 0x151c4aec95d0a61)) (q (w 0x2141fe84030fd2 0x2dc1a9801517be 0x143458f8299090a 0x1fb45ea85ad0b62) (w 0x1f643f1879f0c22 0x1f7c3f2834b0aee 0x544fd810a8c23 0x42e3ec879f016e))) (q (q (w 0x1df4072831b02dd 0x1f52072c7d300d2 0x42c0728bdb1272 0xf8c3ec879f0fa6) (w 0x28bc2f340e58fba 0x9ec13c801513f6 0x1e7c5e485b101ca 0x1bec1f185770fb2)) (q (w 0x1b3c36887070c2a 0x1fb43f485470b26 0xdf420083f90806 0x15dc3ec861116e6) (w 0x2c7c24240e58fca 0x42e1a587d90fc6 0x1bfa308c6a10d19 0x9f2300c5e70c02)))))))) (q (q (q (q (q (q (q (w 0x16dc5c946158436 0x1f6c1ad89398696 0x143455a8bd69727 0x1f6c1ad8b930b5a) (w 0x1b242ca4b938fca 0x1aa45edc70117ab 0x1fa45efc5470a62 0x16b42868be18fca)) (q (w 0x1fb41ad85771272 0x1f641bd810b0fba 0x24e63f280e50fb6 0x1aa438086f31791) (w 0x8c42ba850d0a62 0x1f8c3f4858f0a8e 0x1fba5e4c34b0aee 0x63c28584d1169e))) (q (q (w 0x164c20184090e26 0x14c435487010d92 0x1fa45a7c48f0a8e 0x2f242d6850d17c7) (w 0x15dc49c84970e6a 0x42c3ee87ed06b6 0x3943ed87d906f6 0x17fc38540e58fca)) (q (w 0x1782085c5e705da 0x1f5451782e91586 0x97405d8015029a 0x1e7c3ec81231362) (w 0x134422e87ef0b62 0x15dc07284cf098e 0x2dc1dd801481cb 0xbb6242848906f6)))) (q (q (q (w 0x237c3e9831311c9 0x9f43f4827b0faa 0x1f643cf83bb002a 0x236c47a45ff8fca) (w 0x645494939956a 0x11cc1f7854d09aa 0x19e42e885db08f2 0x1b4437186f30d12)) (q (w 0x1c1438387010dd2 0x179a2a6c35b0dfe 0x24e413c854d1286 0x17fc3ed83bf007a) (w 0x1f643f0879d0fae 0x16d41cd834b0aee 0x1f7c3f287ed0b6e 0x15362b385ad0fde))) (q (q (w 0x135c38086f30bb5 0x5942f387590dfe 0x8dc11c87d30626 0x163c13d80bb0faa) (w 0x1e7c1dd801504fa 0x1fbc2bb87d90fc6 0x19e60c38a3e8bff 0x179c1f484030a16)) (q (w 0x1bd437b87030cea 0x17fc3ed835b0bba 0x2dcc2a684970e6a 0xe6c1a585770fbe) (w 0x118422c85b70b6a 0x16b43f687ef08ba 0x15363ee87e50ace 0x15341de8a110995))))) (q (q (q (q (w 0x16d422c845d05da 0x159c3ec879f0b5a 0x234c2c940e581ca 0x1fa42a3854d91be) (w 0x196c32145ff8fca 0x1bd6029817a8d13 0x24e606f82c90bf1 0x12224d8c4030b25)) (q (w 0x2c7c508c4850056 0x2f961a587d90fc6 0x17fc1a9840307f1 0x16dc3f285771792) (w 0x2f243f645ff8fda 0x1f942ff87db06b6 0x1f6c1ad8bc88bff 0x1df4098831697cf))) (q (q (w 0xd4c20080690116 0x1f6a18bc7ed17c2 0xc5c3f68be106b6 0x143412e82790faa) (w 0x15dc2ff85ad0b62 0x1f7c5f287dd16e6 0xfe218bc7e501ca 0x2e822ffc3fd004e)) (q (w 0x2f863f688dd122e 0x2fa62ff84030fd2 0xc5c5f48b930fd9 0x3945f287dd16e6) (w 0x2fa45f343178fca 0x2f8c39a4b938fda 0x1f6c1ad87ed092e 0x2e4c2d6850d17d2)))) (q (q (q (w 0x3945f287dd0aee 0xafc2e94b938fca 0x74368811f0dd6 0xd4c2c984010d9e) (w 0x100c3f48bc90a8e 0x11842db85770bfe 0x1cd40798be70fda 0x2f2624787ed092e)) (q (w 0x179c5edcbdb0dfd 0x1fa42a3894317c7 0x2f242d882790fda 0x1f745b983171726) (w 0x3943f2857717ca 0xdcc0118400862f 0x257c46f4b939642 0x1f943f48bc98a8e))) (q (q (w 0x174a5f2c7ed0b6e 0x2f9e55a8ba111d6 0x2f9c13c89431781 0x2dcc5e0c7e90a8e) (w 0x116450887ed0fde 0x159c2d685b50b6e 0x3943f28577062e 0x2f02587cb0f062f)) (q (w 0x28443f687ef16da 0x16b42da85b708b2 0xc5c5878567076e 0x39607287e50aee) (w 0x5e218bc02b02fd 0x23cc2eb4b0f830e 0x2f0617a821c91e7 0x156429e82b103b1)))))) (q (q (q (q (q (w 0x6ac2c74be98a2e 0x2f3c1a5848917d2 0x16d422c879f0fc6 0x2fa607285170b5a) (w 0xde40ec83bb11f5 0x15642ba853b0a7a 0x163c28b81ab0462 0x2f3c1a587d917d2)) (q (w 0x145c2da879f0fc6 0xdec24240e581ca 0x123c24248fb9422 0xfe42ff837c979f) (w 0x14430a821c86fb 0x14345ef87ec8c2b 0x1f643cf86150aea 0x2f4230ac7e50fd2))) (q (q (w 0x1aa438086e3056a 0x151c0d6853103b6 0x14343f689530b92 0x18542d885b50b6e) (w 0xfe41fe85ff06a6 0x1f943f487e30f3e 0x2f4614a85c88c2b 0x12243ee4bdf8fc6)) (q (w 0x175c298848f06b6 0x1c0437486e30d5a 0x17e437f870501a2 0x1f4c55a88db1742) (w 0xc2c5f14be98a8e 0x151c5f482790faa 0x2f7c2d6850d0fda 0x13ac3f287e904ba)))) (q (q (q (w 0xf642c486150fb6 0x1f8c3ec835107a6 0x2f9a5efc57701ca 0x294a5f3c5470b6e) (w 0x2fa615a82b70052 0x254c2e481ad17ce 0x13ac5ef85b10fda 0xf4c2bb86150fb6)) (q (w 0x1f943f4858907b2 0x1f8c3ec80e506a2 0x2f0602a8bc08c2b 0x18545efc4c70fbd) (w 0x3941a883dd07a6 0x16d230ac7e30fb2 0x145c5e8c5ad17a2 0x1f8c072861517cf))) (q (q (w 0x1856016837a81cb 0x2e825f5c2791285 0x175c37386e90e0a 0x179a373c7d30592) (w 0x28fc2ca84ed122e 0x17fc00a80850efa 0x245e3ec879f07fa 0x25825f6c07b1419)) (q (w 0x123c251873505a6 0xaf430a848a97df 0x250c51f82790206 0x2f6c3ec85e71742) (w 0x245c3ed84eb17de 0x151c21b84330fbe 0x197230ac7e50fd2 0x245e19e86a30dde))))) (q (q (q (q (w 0x14c420385c10a2a 0x1b8c358859311be 0x1a3438086a10d92 0xd6c2a384730d0a) (w 0x1a9428a895c8d1b 0x1994389869f0812 0x142c19e8735031e 0x123c2498491092e)) (q (w 0x1f6c5b6835b0d1a 0x1fbc30a87dd06fa 0xf141e983dd07b2 0x1f643f0879d0fae) (w 0x106c2bb855b0b36 0x1fb43f4854701ca 0x9e437346158fca 0x59439a8153092e))) (q (q (w 0x135c3ac818b030a 0xe6c2b38ba30b5e 0x1fa42a3837d0776 0x1f7422984550862) (w 0x1f943f6842916e6 0x1fbc28585770836 0x8e411b842d0fbe 0xd4422784510b1e)) (q (w 0x1f8c30a80e50fb2 0x11cc4df8bd48acf 0x135c1cd8ba28d1b 0x62c28687590aea) (w 0x1a3424b8735169e 0x8c42b387db06b6 0x151c28587ef0b1e 0x10a45b987dd0fd2)))) (q (q (q (w 0x113c228842d0fbe 0x18543f187d906a2 0x39420d87e50fda 0x24b44a145678aee) (w 0x179c118823717c2 0x1c1c3f487e30b1e 0x100c2c986cf0da2 0x159c2bb87e90a8e)) (q (w 0xd44216842916e6 0x3943ec87e30c2a 0x14c22b3c7e50fda 0x63c38946158a8e) (w 0x1b3e0f882ba8d1b 0x15d25a7c0b9056d 0x8742ba4bd58736 0x10ec1e985890016))) (q (q (w 0x73c29e4bdb86a2 0x15d45e084cc97c3 0xd441e983dd0b12 0xcf25e0c517085a) (w 0xeec1bc46618cc2 0x14ec29e802d002a 0x6ac11885590aea 0x14f4016837897df)) (q (w 0xdd42a14bf18a76 0x14ec484854297e7 0xbac5e186469213 0x1f540bf877d0262) (w 0x14410d80551286 0xf4c275857503fa 0xddc1a887db002a 0x10a421b83710906))))))) (q (q (q (q (q (q (w 0x3943ec87e30f3e 0xa7c17d46478a2e 0x2fc2d785c91787 0x1e7c21d8bdb017a) (w 0x191c25680e50fb2 0x159c3f185171212 0x10c45f7858e97b7 0x1f643cf8bdb0696)) (q (w 0x145c484864701ca 0x2f32323c5670fc6 0x1540d680150ab2 0x16bc2ba84cd0b92) (w 0xd445e083d307ba 0x191c3ef842d0872 0x1f643f1879f1212 0x3962b3851701ca))) (q (q (w 0xd444d383ad06f9 0x5e45f6817c8acf 0x2f0626f84c68c8f 0x2f6e3ef8bcd8762) (w 0x2fb651f81491285 0x2e125f7c6650679 0x281c4a181030282 0x281e3f1879f147e)) (q (w 0x128c5eb82d30e69 0x1df45448489091e 0x179a544c7d90f3e 0x2f043ef4b8589da) (w 0x1c1c5038a89170a 0x14c400a86af0da2 0xff4286835300a2 0x103c2b6857107f2)))) (q (q (q (w 0x1e7c1f183ad1726 0x1f943f485470fb2 0x2e1447585d6940f 0x2f5a18dc31b0592) (w 0x2f4428687ed05a6 0x265431148eb8fc6 0x170416a81c7067a 0x1ab446f85d70a66)) (q (w 0x1c1438086e90dc6 0x28fc18d8b850dfe 0x1f843ce87d70efa 0x2f4428687ed0a8e) (w 0x40c373431b8fc6 0xd5c1af848d0636 0x151c27588eb06a6 0x2f6c3f287e90fda))) (q (q (w 0x23ec24784a30e6a 0xf140728a070fb6 0x1fb43f187d906a2 0x6b407f81da8637) (w 0x254c2e482b7056a 0x236c4a182790b62 0x1b4438385e7147e 0x1f6c1ad85310d5e)) (q (w 0x1f643cf84e90ace 0x1f943f487ed0a8e 0x1f743f18bd10a1a 0x1f641a88bdb0636) (w 0xc820edc7ef0fc6 0x78c2ab431b956a 0x1a621abc5310a6e 0x2fac46d45578d42))))) (q (q (q (q (w 0x1a660a684ce8c47 0x48c17a810b0fa9 0x9742b884cf03fa 0x2844176856c8217) (w 0x1f9447e87e88d5f 0x1b9e16988f48da3 0x1f645b6849d11f5 0x23ae31189c88e0f)) (q (w 0x1f743f287ed06b6 0xa9423685d691fb 0x5e2236c7d3156a 0x1df41dd81851542) (w 0x4bc09885710eb2 0xb9c17481fd0246 0x192c23682790faa 0x1c0432d86e30c86))) (q (q (w 0x188c2f386ff0e16 0x1e7c47587e90a8e 0x11b612e87e50fb2 0x1fb407288fd0fb6) (w 0x16b428685b10fba 0x15b402c83be8c87 0x1064285464b8ade 0x1cd407786790c8e)) (q (w 0x125c51f894311b6 0x192c28688ef1392 0x1f643cf87db06b6 0x176a323c7e90fca) (w 0xcf447ec58109aa 0x1c0437786f30cba 0x145424986ff0d46 0x188c23686d10bce)))) (q (q (q (w 0x166c3f0879d0fae 0x2832236c7e90ab6 0x5e415e817d004a 0x250c46d867901de) (w 0x6e415a465d947e 0x174c29982bf156a 0x1c0437486e30d5a 0xb8a368c6ff0e0a)) (q (w 0x6e40e382b503be 0x1aa434f85330c42 0xd8419e87010cca 0x23bc2c086e306b2) (w 0x1cd424b8be50ba2 0x179c5d0830d0cba 0x11b42da850d0da2 0x1f5c3f485470c8e))) (q (q (w 0x1f643f0879f0f3a 0x1fb4221834b01ca 0x171c2db84ad0fca 0x190c0ed87ef08ba) (w 0x116432141c78fba 0x23aa0e3c1db038e 0xd662d685b10a1a 0x236a1b0c5a70d5d)) (q (w 0x27242d3ca3f0206 0xd641b085b50a1a 0x1274244848506a6 0x76c07287d90f3e) (w 0x18543f443618fda 0x2f2c3be46218fca 0x2ad41698bd28c87 0x71e1b081c68c8f)))))) (q (q (q (q (q (w 0x240c3ed835b06b1 0x42a1acc7e509ba 0xd640ed410b876e 0x1f740e387df0fda) (w 0x1024346850a86c3 0x24541f446658806 0x1a363f287e90a8e 0x125c1698a3f11e9)) (q (w 0x142c38987350312 0x1a3420184090cca 0x1f6c3f2835b0fd2 0x117426389030736) (w 0x1fb40ed83610b6e 0xd863ee81c70fbe 0x1f741b0845906b1 0x71c3ef87ed03b6))) (q (q (w 0xd8648188fa86b3 0x259a332c49d09ba 0x127c346c73505a6 0xd2c3ec87e311f6) (w 0x16c4311810b0c46 0x1f7c1ac87ed01ca 0xd82085c1db038e 0xd64085845908ba)) (q (w 0x76c3ec81c70fbe 0x71e26e89028217 0x14240bd435996e6 0x1df402a805107fa) (w 0xbb427680150ae2 0xa6450887df016e 0x1f8c3cf849d0cca 0x1c1c1ac834b0fb2)))) (q (q (q (w 0x1434462853085db 0x151c1a983618b6e 0x121432385b10b6a 0x127414c82ed0fd2) (w 0x1f8c085870706b2 0x76c1a580e50fb2 0x1fb2085c7e50fda 0xd6c1f441db9392)) (q (w 0x6ac2ac8bf085db 0xbd400a821d1422 0x1641df84cb0176 0x6ac2ac8b3a8ccb) (w 0x9f400a821d04f6 0x1174484866506ea 0x16d42d6834b08b2 0x8b410e466580b2))) (q (q (w 0x1e7c33246af85de 0x1f8c5e887d90fc6 0x42c50a85170ada 0xdc4242410b81ca) (w 0x1b4620188dc8ccb 0xc92475c35307d9 0x34449b49158586 0x1a1435484750a66)) (q (w 0xb4c2eb86e30e02 0x236c32e8735092e 0x1e7c3f687e90a8e 0x16bc286865d8fb2) (w 0x114c3f2841b0c46 0x42c3f187d906a2 0x11b42ec85948d0b 0x1bdc3648693096e))))) (q (q (q (q (w 0x179c37f87030e02 0x1fa43f687ef0a8e 0x16ac2b6864b0736 0x1f7c3f2841b01ca) (w 0x1f8c3ec83510886 0x76a236c6850216 0xc6a349c7e506b6 0xdf41ff890f057a)) (q (w 0x1ab429981b90da2 0x1ba41a9864f0d92 0x1c142a389c90e02 0x1fa42f387ed0dfe) (w 0x1f743cf86930fb6 0x14343ec8b730fca 0x114c342846d0b5e 0x1f643f183510862))) (q (q (w 0x11b65b987dd0216 0x7a28dc3390a35 0xccc5cc401f83da 0x14660d0851883db) (w 0x762141c19f0505 0xcdc21d41d98336 0x14760d0851c8877 0xa021bcc33306f1)) (q (w 0xcdc21f4281833e 0x8760ce821c887f 0x88a10fc19d043d 0x6741104223833a) (w 0xefe19a83be8443 0x110221ec3370879 0x66c0ee4441866e 0xdee199837a83bb)))) (q (q (q (w 0x254a13fc19f04fd 0x14b42e446858a5a 0xf0e19a83c28b93 0x24421e0c3350781) (w 0x14a42ac4693866a 0x163e295858e8ab3 0x16322c5c52b0b15 0x21457c458d8a56)) (q (w 0x1ab60ce8aac8d53 0x1aba133c45d04cd 0x65410446af833e 0x155629185548413) (w 0xe9a1d4c32d0751 0xcb41d243a7865a 0x82e0ca820a874b 0x161a135c19704d5))) (q (q (w 0xcbc21245878a4a 0x108e1978422884b 0x144a1b1c32b06c5 0x66428845138332) (w 0x6660cc85148a23 0x246a28ac0831671 0xc2c18f46ff86d2 0x1c0e186894c8e03)) (q (w 0x2c52382caf71351 0x21459a479f940a 0x24460078a3a921f 0xa6248dc1a114b5) (w 0x6541004299940a 0x8061978a92832b 0x249bc1a713c5 0x17cc00045f18be2))))))))) (q (q (q (q (q (q (q (q (w 0x17b62f680008be7 0x68a000c5ef0001 0x18740d145ef8c36 0x79e31281e68347) (w 0xcf2146c6390519 0x198c19e461b8cbe 0x13d634e84f4867b 0xa322f3c70b0bcd)) (q (w 0x1ba4302428d8dee 0x79e37481e68c0b 0x1832303c6a10c0d 0x196c301460d8d42) (w 0x183e32d860e8c07 0x189a30ec6ef0d45 0x1bc434046258dde 0x186e378861a8c4f))) (q (q (w 0x19822f6c6e10bd9 0x1b1c33746398dc2 0x636380008cb7 0x17c219ec6c70679) (w 0x1a7c5f745f18d3e 0x182e326860a8cbf 0x18da314c64d0c51 0x19342f946378c9a)) (q (w 0x66e0cd80148be7 0x520d4c1a90029 0x64400a41a18342 0x6760ce80148323) (w 0x520cfc19f0029 0x1eac00a41a7834e 0x19863dd80148c9b 0x52331c77b0029)))) (q (q (q (w 0x1f2400a466f8f82 0x1a763e380148d03 0x5234fc7570029 0x1f1400a46a18f9a) (w 0x5638880148d47 0x6da003c007036d 0x440db400d801a 0x6de3d681b68023)) (q (w 0x1442289c3310a25 0xcc40cc45118662 0x144e29085128333 0x662288c5210a21) (w 0x20d43de41998a42 0x1b1e19c85188a43 0x99a28ec5270a39 0xce40d042678a5a))) (q (q (w 0x6463d481908343 0x1982326c3290c99 0x20d40db46619066 0x198e3c28662836f) (w 0x1a02337c8390cdd 0x210434e46819086 0x1a7e3b0869e8d3b 0x1a8a350c8470d41)) (q (w 0x1c6400a46a3907a 0xc5618a8a68802b 0x246a370c0031221 0x10b423646e980aa) (w 0x1f6408583510852 0x1a142d7446d8fc6 0x197405c850d056e 0x179420d87dd0876))))) (q (q (q (q (w 0x5f232ec8db0c46 0x9424586ef8a0e 0x7ac52986f1805a 0x19742d382b7057a) (w 0x1f9451f862311b6 0xec45f684cc8cbb 0x1bde1a5865d09be 0x11cc24984910cbd)) (q (w 0x6644de86a50e17 0x1f843f689c9133a 0x106c2ad859b0fae 0x42c23686f7078a) (w 0x1f742b387db06b6 0x1f943f187d916e6 0xff2388c46d0696 0x1df420783ad0d52))) (q (q (w 0x1c6627584ed0fb6 0x62c0b282930195 0x142c26b81230eb2 0xf4425b84bd0d5e) (w 0x15bc1cd83d5076a 0xd2c20d85ab0ada 0x191c19043b58e32 0x14344e483530916)) (q (w 0x2ed450e83b50b5e 0x296436885e7118e 0x10dc38c86f70c7e 0x2eda1dac7e50fd2) (w 0xfe21eac48f0946 0xf541da46af86a6 0x1fa42a3899d1196 0x10dc38c86f70fca)))) (q (q (q (w 0x191c2d48ab4876b 0xed42db86850ba6 0x151c4ce88cb07aa 0x1f943f787e90fda) (w 0x1c6407286f70696 0x1c44236810b086e 0x14340ed43b58fbe 0x2e445b683b10ada)) (q (w 0xec43ee85670ada 0x1f6437b83b50866 0xd2c08580e50fc6 0xdd448441db88da) (w 0x10b421883bf033a 0x9fa1dac05906a2 0xddc21d43d583ae 0x66a236c0bf033e))) (q (q (w 0xbec29e80bd005a 0x6c414f8559043a 0x11b42d785c9035a 0xed41a583b11212) (w 0x16408587e30fb2 0x39428b856d142a 0x19e439a41db83b6 0xbb61cf82ec876b)) (q (w 0x2dda37bca1d0ce9 0x174c3e986ed0d12 0x344323810301e2 0x2dcc276894f0efa) (w 0x188c2a3857917c6 0x1fa43f6825d0b6e 0x14642da85ad0fde 0x1f643f183510fca)))))) (q (q (q (q (q (w 0x1c460ed87e70fbe 0x15e438cc54717c5 0x1fbc3f487ed0c46 0x10a42298b730b5e) (w 0x1f9c3f285190e22 0x1f643f1835103b6 0xba456185dc8e23 0x2f8c51481490faa)) (q (w 0x15e450885470c46 0x1fbc3f6819f0fd2 0x9742db84590772 0x48c05d84c7173a) (w 0x2e2c26e85b50b5a 0x1f8c1a88711085a 0x1f9c3f287d90a32 0x9415e471183b6))) (q (q (w 0x34003819e8eaf 0x10ec05f85ae8ec3 0x1ea646383228ef7 0x17723d5ca8d11bd) (w 0x15411047ad93a6 0x172417d82f90362 0x2e45a5426784ce 0x8b418447bb800a)) (q (w 0x1f0611682208f7b 0x2f43e2c2ff05f6 0x2b4c2cb47c78016 0xdcc1d78a4a8f93) (w 0x103c35483ff07fa 0x13b43ed84370efa 0x197438c84eb16e6 0x1fa43f68bd10af2)))) (q (q (q (w 0x14643f187df0fde 0x76c3f387e50fb2 0x133232ec7110696 0x270423a47198766) (w 0x2fb447147cd8baa 0x1b442668b6d0d92 0x20ce26f83cf081e 0xbfc17d83b30f81)) (q (w 0x2fb43118943099a 0x24461d5837c8f83 0x1f044888b6d17c5 0x15e421985471066) (w 0x1fbc5e887e90fda 0x1c441a5865d09be 0x1f943ec85190fc6 0x237228cc1db0fce))) (q (q (w 0x1a24152465d95aa 0x20ce4e683ee8e23 0x16d248dc4511711 0x5b24a6c5af08a6) (w 0x12f20b6c3ef144a 0x14c1e1494f943e 0x26561ff83f912a7 0x13ac5b986650fb5)) (q (w 0x2e9c572863e9393 0x1f7a4e6c7e70fd2 0x2db42758429173a 0x2dca4f1c7d90fb6) (w 0x2e9a503c42d0852 0x14341cf85e114fe 0x134426e891b0fbe 0x16c2506c7ef0af2))))) (q (q (q (q (w 0x2b9431186fb154e 0x1fbc2bc8ba7139a 0x2f8a512c7e90fce 0x25345f886230a8a) (w 0x1f64512850d1477 0x1fa43f387ef0af2 0x169c4e687ee94b7 0x1514158853c94d3)) (q (w 0x3442fc8be30fa6 0x29a4286894d04ba 0x296c24485a70c8e 0x1fb45ce87df073e) (w 0x1f6c50687ef0af2 0x1f643f183510fd2 0x17e60ed87e70a32 0x8840c2804d02bd))) (q (q (w 0xbec17f87590606 0x12f425b812309ae 0x1b0451f89430aae 0x14342d58ba7139a) (w 0x29a620d87e70fd2 0x11543ef839f1476 0x15e43ec842d0852 0x1fa43ed8a0d0fde)) (q (w 0x28ee0ed87e70a32 0x1f7c24e839f14b5 0x283451d8b9d0bf2 0x14640ed87e70fb6) (w 0x1fa43ec87e306a2 0x17843118bc48bf3 0x1fbc268845d0b62 0x1eb63d686ca9477)))) (q (q (q (w 0xaf252dc4030b2d 0xfe41fe853902ea 0xe6c3d68a5b0a16 0x16c428685b7144a) (w 0x188c51f88db0b6a 0x1fa43f387ef0af2 0x38c07085f294ff 0x246418d40e182de)) (q (w 0x3843be81750d52 0x2f8c03485510cce 0xe741d183f907fa 0x1e743eb87e10736) (w 0x17f432787ed0886 0x238c3648a5b0e12 0x3863f487ef0af2 0x1bcc2868aa70b59))) (q (q (w 0x3845ef416f91c6 0x142c0b78a250736 0x29fc47186c914b6 0x15e451d86650fba) (w 0x3863f387ef0fd2 0x11e43be80e30401 0x1544023839d08e6 0x15843ef83530d52)) (q (w 0xfe41fe827b0bae 0x1b8c4de8ae5098e 0x267431f839b0fa6 0x188c512893911c6) (w 0x16c4169850d04ba 0x11643ee87350b5a 0x123c24e8503094e 0x1e743f08a3b01c2))))))) (q (q (q (q (q (q (w 0x1f9c3f785790fda 0x5140d040e18fd2 0x1004284837502f6 0x1aa4534839b07fa) (w 0x188c51f8943129a 0x115421884510fde 0x247c070842d0fbe 0x1f8c1a885190bf2)) (q (w 0x278a070c1db0fb2 0x38e3f387db141a 0x115c26e866516e5 0x296c35c8ba68403) (w 0xdd448483ff0a1a 0x24fc354839b1496 0x2dcc51484c71466 0x1fbc2bc85190fc6))) (q (q (w 0xc6e3f481db0fce 0x80418d849d0cc9 0x1fa40708a0701c6 0x1f8c1a8851903b6) (w 0x263c25d40e18fb2 0x135c09785e101c7 0xc6e0eb819a8403 0xe8e07f80f90341)) (q (w 0x165a2fccad312f5 0x2e8a2fec40914b2 0x134413385b10836 0x1ae6070834b03b6) (w 0x157c1a9850d1211 0x1b2450d8a6107d2 0xc9a3cec4030b2e 0xb4c204859715a6)))) (q (q (q (w 0x19e40c487350e26 0xe7c35c879d0a16 0x1fb451f86230fc6 0x14643f485791286) (w 0x1aa235cc1db0fce 0x99c1fe85b10f8e 0x103c1a581db07a2 0x10ec3548a2284cf)) (q (w 0x103c1338a7f0f8e 0x28fc4a186b90fb6 0xd2c28c81db0c46 0x157a133c4ad01c2) (w 0x1bcc5e88a610a1a 0x13445d185e10836 0x2b5a35cc34b0fc6 0x1cd438982d30812))) (q (q (w 0x178249cc18b031a 0x24e43ac84d7130e 0x15e43ce86b90a16 0x1f8c1cf87e90fda) (w 0x76c3f380e10a32 0x134430046b984ce 0x1d6426b86008f3b 0x1a360c5868c8c03)) (q (w 0x142c300c7ed0c02 0x103c3f485790f3a 0x38413386b90fb6 0x10ea133c1db0fce) (w 0xa7406546b98172 0x5e40af8163015a 0xaf4027831a815b 0x10ec2d38b2502fa))))) (q (q (q (q (w 0x250c51f85070f8e 0x27c4110415f91b6 0x17240d8829f175e 0x250c311815f0b62) (w 0xd2c28c81db0fb2 0x57e13384ad01c2 0xc8a0b1c5f30d4d 0x1eb42cb429d8f92)) (q (w 0x11cc25985e08637 0xe7c3ed83f906a6 0x106c497479d8736 0x2e9c2868bd11212) (w 0x1aec4e986110f3a 0x1f8c3ee8bb50e12 0x1f6a3cec7e90af2 0x1f261cd839f1336))) (q (q (w 0x14340b7847d1211 0x1fa42bc87e3139a 0x1e743f387c90fce 0x3841a585190a06) (w 0x76c3f38267091e 0x1c525415f82be 0x16c20b7c00d0022 0x6e42a042678836)) (q (w 0xc9a3e4c5450f3b 0x542466c5d5119a 0x57c3f7492f800a 0x9ec07c82b682bf) (w 0x267635d855e9273 0x247c26f81db0f81 0x57e070815f0fbe 0x76e2b080470749)))) (q (q (q (w 0x132a14ec5790539 0xf3c26347c18836 0x278e21b848c939b 0xdc41ff86a901f6) (w 0x13b43ed877d081e 0x27c63ef8b7309d6 0x103c263843316d9 0x1aa2503c4df079e)) (q (w 0xeac1fe84c70872 0x1232506ca2916da 0x292c0808a2386ee 0xecc1d58a310286) (w 0x28342198b95098e 0x57c4f884df140e 0xfb2070c51901c2 0x12da037c06f06be))) (q (q (w 0xd4c1f4415f8dee 0x1cd4077811c86bf 0x236c2e982bf05a6 0x1be447188cb147e) (w 0x134428085df0de6 0x16e422f84570fde 0x1f8c1a887ef0fd6 0x1fa42a380e10fb2)) (q (w 0xb2446745198fca 0x3c408187350fa6 0x2dcc27682990efa 0x114428c85e50e0e) (w 0x1fac2dc84dd0fbe 0x1f8c1a887ef01c2 0x1f943f485470fb2 0x1bde4c784b88a33)))))) (q (q (q (q (q (w 0x238a28cc5190fd9 0x34423d47078b4e 0x1df4484817906a6 0x167c09181270a1a) (w 0x49e3f1841f0972 0x49c3ee87070911 0x1bcc4df898d14ea 0x1d6426885010bbe)) (q (w 0x3843f587ed0b72 0x138c22884570fde 0x1f8c1a884dd0fbe 0x1f7a383c5190fb2) (w 0x15dc325498f9392 0x1bcc2cf85db0a1a 0x12e434a898d0db2 0x1f3606f87cc9393))) (q (q (w 0x115c28c898f0e0d 0x1f8c1a884dd08a2 0x267433a45198fb2 0x143c2bc82ed073e) (w 0x1f643ed864b0fce 0xe7c5d142ed8fbe 0x155c35847078af2 0x263453a8126933b)) (q (w 0xfba093c6f3137e 0x231c19349f192fe 0xfa2506c6fd140f 0xc92512c5930ce6) (w 0xb4c06c84751182 0x28fc39a877d092e 0x2892460c18b030a 0x15dc2c7823117aa)))) (q (q (q (w 0x146c2a3835b0c96 0x1f6c3f487d90fca 0x1a941a9870a944b 0x167c28685111212) (w 0x2ed43848a9b0c22 0x49c2ef470b8a5e 0x49e3f685b909ae 0x28ee07f80f91495)) (q (w 0x236c09c817916fe 0x23f2534c943147e 0x29a4471870b0de6 0x106451281270eb2) (w 0x12b43eb87e10fc6 0x16e420f855b0fd2 0x1fb407087eb0fde 0x296446e470b8806))) (q (q (w 0x49c2ef87e50df6 0x1fb42dc87e909ae 0x5ec07c86a891bb 0x28fc46d813902f2) (w 0x15dc2b648fd9286 0x167c2ed839b0a1a 0x263453a89d3096e 0xc8a512c64f0ca2)) (q (w 0x1d6447e89c511fa 0x142c201870b11ba 0x3843f587ef0a32 0xc8c16983b48e17) (w 0x1d6426b8a25064e 0x1fbc2dc870b1182 0x3843f587ed083e 0x16e426b8aae876b))))) (q (q (q (q (w 0x1a3634687588e17 0x5e420d81231391 0x238c51f85a70912 0x12b426b85df0de6) (w 0x12cc1af84849183 0x2afc325435f8836 0x12b43ec859f0a1a 0xd7c2ef44b38fde)) (q (w 0x1bcc54d867b0966 0x29a44718bb50e12 0x1f6c20c88c10eb2 0x1fac3f785b90fb2) (w 0x1464285840301c2 0x122c1fa817c86bf 0x163a259ca3f0b4e 0x23062ba87098462))) (q (q (w 0xfc428d89c98ada 0x2f1a53fc4850cca 0x259c15f864705a6 0xd7c2598a7f08aa) (w 0x1f643f183510a16 0x3841da87dd0a32 0x2894193435f8fda 0x1d64169841b09ae)) (q (w 0x169c0c287350912 0x1fbc2dc8a3f0cf2 0x1154385868c88ab 0xed43ee87ef06be) (w 0xd7e07087eb0fda 0x29a43f281270eb1 0x3843f5841905da 0x100c3f787e9095a)))) (q (q (q (w 0x23f446e8758824f 0x1fbc07087eb024e 0x1b2452d41278806 0x1f7409382ed91c6) (w 0x1dc52541278fd2 0x5f420c842b00f6 0x28fc2d384b30912 0xbb43ec87e306a2)) (q (w 0x147428c850b024e 0x15e4070858b0fb2 0xd7c3f387e90fde 0x135c4c285e2824f) (w 0x6141698759064e 0x1fbc33c8a3f0e6a 0x16e42bc81270c02 0x1fb41af87e70fde))) (q (q (w 0x49e3f480e10fd6 0x294a176c0250335 0x24240be81eb004a 0x1df43e982b7057a) (w 0x37c1a9825d0a1a 0x168c2cf80d101b2 0x26fc53a847508e6 0xb4c2dc85d50dc6)) (q (w 0x1cd424787ed0fde 0x12743ee841f094e 0x1f643f18351024e 0x1f3206cc0e10fd6) (w 0x135c170435f8592 0x141c06c43b58b72 0x17cc35b40d9824e 0x16e447a41278aaa)))))))) (q (q (q (q (q (q (q (w 0x1b12259c2d308ab 0x292a2c3c5870cbe 0x5ec21780ff00a6 0x2fb426684cb02f2) (w 0x23a22f1ca3f11b6 0xc9c3ee8653092e 0xb4c2dc84cb084e 0x19e439a87ef17da)) (q (w 0xd4407087eb0bc6 0x178e28c87d90fc6 0x2e9a300c07b02f9 0x16e428788df14c6) (w 0x1f7c2f187ec8cf3 0x52426640d981b2 0x1a360158a4a8bc7 0x1aa40a38b1b0802))) (q (q (w 0x247a35bc4c5085e 0x15c52540d981b2 0x131c26580b50d8b 0x1f3621384891422) (w 0x13145d985ff1495 0xff41dd87e691bb 0x296431086d10a1e 0x174c37186eb117a)) (q (w 0x3ec2dc8a4b0d52 0x28443f783530c8e 0x1f942a384850912 0x13b43be8b73131e) (w 0x1f7c27587db0fd2 0x191e0c3896c8c43 0x120c08086c50801 0x1b16354817b02fa)))) (q (q (q (w 0x1b140c2870b0eb1 0x1df4310842b0fde 0x2dcc27584ed0fb6 0x142a310c5e50fbe) (w 0x2eac52d8735030e 0x1bf437d88c714b2 0xd643f385790bba 0x2db451487ef0bca)) (q (w 0x142c35b817a86b3 0x5fa35bc42f0d52 0xffc46e83b90d1a 0x1aa435b850907fa) (w 0x2db42dc8359085e 0x1f343f787e91452 0x5f21acc7eb0c42 0x2a940be462181fe))) (q (q (w 0x1aa428185070d1b 0x132c51981431496 0x113c5b98a2916da 0x38406c8359093a) (w 0x14643ec87e306a2 0x3440be40d98fda 0x160c2c0899686b3 0x51c0a18a4a8a33)) (q (w 0x1b1615f83208d6f 0xc92368c3b71391 0x261c5bd47cd8cb2 0x196419148dd8bca) (w 0x9a44db8a728cb3 0x1eee05f87ba91d3 0x123247ec6d90d29 0x61451f496d804e))))) (q (q (q (q (w 0x5be3f1816e931f 0x176a4dbc0f10911 0x2e421f49c98af2 0x122a512c48b090a) (w 0x145c2b64a5b81e2 0x167c055842294c7 0x29fe53a8a698b42 0xfb41f480410751)) (q (w 0xea60828a228083 0x2722544c3530915 0xef426649c98b72 0x11d2550c14d1527) (w 0xe3429e4aa5937e 0xddc2454aa78a86 0xa061488280955b 0xd42557c2ff05fa))) (q (q (w 0x2f421e4ab586da 0xec45e68ad7899a 0xada57bc34b09be 0x15e42ee4af98176) (w 0x16c409189ba962b 0xb4438049bb8996 0x25f64be85e0966b 0x2c21d4b398aee)) (q (w 0xd6c2394b3b877e 0x1f1e05f87c696ef 0x142a5bdc2130b1d 0x15b25c2c3970726) (w 0x28925bdc57516f6 0x28925c4c3470712 0x13325c8c34706d6 0x2c05e8b938782)))) (q (q (q (w 0x16625cccb9d087a 0x9e415a4ba18812 0x15d41ee87089757 0x40455647098ada) (w 0x2ede080848a976b 0x14f429d802d03b1 0xaec14782829783 0x3fc0eb8bc5857a)) (q (w 0x122c03488ea978f 0x15410e48eb82fe 0x2f2e2b685750b12 0x22e25e9c1051559) (w 0x131a45cc45707ae 0x17cc3384ad795ae 0x2f5613b82bc8ce3 0x2f5e1a3834b01b1))) (q (q (w 0x2e9a2fcc5f90b31 0x9dc5254bdb94c2 0x2dde20f8b7697bf 0x144a5f2c4390b69) (w 0xf5c1a84beb922e 0x2fd613c82fa97df 0x16b248bc9170331 0x9e45f4477b8ef6)) (q (w 0x2fe611a80a097ef 0x17ba57ecafd02f5 0x1aba5fdc1990c3a 0xd2c56b46af8736) (w 0x14ea5fec6d10e12 0xe2c1be4bff86e2 0x113c4814c0187f2 0x2b5e1d58ad69807)))))) (q (q (q (q (q (w 0x872602c3ad06a1 0x24342454c078462 0x19ac1d3490d86e6 0x2ff2022c04513be) (w 0xd9451243a7876e 0x1441fe466b868e 0x30261dd857517fb 0x1232601c4571805)) (q (w 0x186c3344c0b8836 0x153c0df85328c37 0x19a61a985308a9f 0x2e9a606c3d11625) (w 0xeec1fe41db83b6 0x10dc07e8488981f 0x304e1d683f89823 0xffa60ac4370911))) (q (q (w 0x254e1b8899b12a6 0x1f641a884290215 0x15c0bd410b8fc6 0x265260cc401182f) (w 0xada60dc34506ca 0x16dc2d84c1d81de 0x30861e88b2c983f 0x9aa472c8e50bad)) (q (w 0x9742d746358c6a 0x12341fb84c89847 0x309e21784ca984b 0x1992614c44f087d) (w 0x30ae1b8848b0172 0x30b605e80b51761 0x30be29d83971211 0x1b7a618c6110db9)))) (q (q (q (w 0x30d62cf8c338f52 0x11d261bc36907fd 0x127c52d4c39883e 0x296e20f8472893f) (w 0x30ee1b284370909 0x11ea61ec0f902f1 0x121261fc4b7143e 0x1fb2620c43306ca)) (q (w 0x18dc3334c43892e 0x311633d86c08c6f 0x1462623c0ef02f9 0x175a624c5c30b82) (w 0x242216ac55305aa 0x2e40cd4c4b8a2e 0x15044004c4d8052 0x29642cc85450a8e))) (q (q (w 0xa440f4800c989f 0xbfc129824f15d2 0x236c49e821505fa 0x1e8c3ff830f12ee) (w 0x314610a82fc83d3 0x200a629c1350f45 0x31562bb85790ae2 0x25fc2cb83eb0736)) (q (w 0x7f41204c5794b2 0x18fc3178c5718b3 0x316e251848a98af 0x316c3fc84ef18ad) (w 0x1f4c46d87150812 0x22403d80270fee 0x3b40be80690116 0x102462b4c5d900a))))) (q (q (q (q (w 0x1f4c405880511b6 0x179a62bc4ef0e2a 0xc3c62fc7a909de 0x2243fb87d318c3) (w 0x1a462b4c638116 0x1fc262bc097047a 0x5044d688e3134a 0x10e42674c658286)) (q (w 0x133c2808ae098cf 0x14ec4004c69899a 0x165428685450a8e 0xfdc40185790abe) (w 0x26b4634839b076e 0x1ea436186d30bce 0x202c404880518ca 0x2143d1830f08c6))) (q (q (w 0x1ea66318c570fee 0x1c5403f8c610fed 0x16c4403407f8f52 0x25ca62bc5b70f53) (w 0x1cda62fc07f18be 0x25dc4048497171a 0x317c49e8c6300fe 0x165c1aa8c4898c3)) (q (w 0x29641f682d50baa 0x194c32a8a1b1196 0x5e216ac4ef0c9e 0xb541934355830a) (w 0x201439b840905a6 0x1ff43d087f3171a 0x1a46308809127a 0x318c4bb8c5f12e6)))) (q (q (q (w 0x1fc3e9807d0e2a 0xb4c404407f9016 0x201c38587fa85ab 0x12243ad8437086a) (w 0x3ec0bc8b25030a 0x29f262fc8091016 0x1cdc169870b18ae 0x122426b84a318af)) (q (w 0x2ec05e875b0ff6 0xc3c62f81350286 0x1fe407d880b1012 0x313c32a4c6180fe) (w 0x1c541698409064a 0x9401387370fee 0x1e8c62e808b00f6 0x202c630804f02e6))) (q (q (w 0x313e402830f1012 0x315462ec4090b2d 0x318e04280530fee 0x8c0138b250915) (w 0x1442fd8c6298cb 0x31943d18b7f0e2a 0x202c402830f189e 0x313e630807f0ff2)) (q (w 0x19f2630c21705fd 0x23ac169867d940e 0x317c0c385e50e6e 0x25dc07d8179164a) (w 0x202403f87f90112 0x1f438a88050812 0x23ae62789730fa6 0x12344bd83531305))))))) (q (q (q (q (q (w 0x50405e8b590fe2 0x201420488eb0286 0x23c38a897701f6 0x1f4c4b9807d0112) (w 0x1a403f87f9189e 0x23ae28b857480ff 0x135c4b9cc5512f9 0x1d6c3fd880b100a)) (q (w 0x15402b81470fe2 0x1c024bec145026e 0x1fdc16984ef138a 0x1fe403f89471012) (w 0x3b439b81010056 0x2d438a897d0f46 0x5244d6891e928f 0x1e8c08089470fe2))) (q (q (w 0x1fda4a3c0b512fa 0x260e1cd839f0802 0x202a4e2c4d71015 0x1a5c57285630af2) (w 0x200c4c189c50976 0x85c3ad87fb100a 0x94c09c814903fa 0x251c2f288db127a)) (q (w 0x25f43d180290056 0x251e05a812300fe 0xdcc245844f1225 0xb4c193497d9642) (w 0x1c544a389489307 0x154c28c494780fe 0x4044be4c4f8aa2 0x131462a859698bf)))) (q (q (q (w 0x141c3fb8a110812 0x1fd4080817d12fa 0x2014405807f0ffe 0x51c0a187a3128e) (w 0xdd4568880098c7 0x1cdc1ff82d3092e 0x1fc0be81870a12 0x13bc3fb88051012)) (q (w 0xedc18a880298d7 0xac12984010fa6 0x13bc3fb8c6b0052 0x1e8c03f8c630ff2) (w 0x194c46581470286 0xbac0fe865514b2 0x24f44bd864f11e2 0x179c0a487f10246))) (q (q (w 0x1fc449e897b118e 0xbd42d84c638292 0xe6c20d85b718aa 0x12ec25c85df0bc2) (w 0x1944403898d13a6 0x48c191870b0c9e 0x29c54a4c6b938a 0xa24168805d00be)) (q (w 0xc9c0ac81570972 0x1bcc463860f131a 0x267429940a78dfa 0x6e4400850d0976) (w 0x94c50a856f0736 0x313c401821718aa 0x170c2bb8579100e 0x177c2f085c10b72))))) (q (q (q (q (w 0x54463588db014e 0x1e843f98155138a 0x2024091807f0ffa 0x1fec4a388051016) (w 0x5c002800318c6 0x1fc449e89c6814f 0x29e053875b0272 0x1fc2144c13718a5)) (q (w 0x51402a805712e6 0x318c3fd89c5100a 0x24f462b49479016 0x2ec0a080bd030e) (w 0x27144a387a31262 0x202403f82890eb6 0xa2663187fb1016 0x29c5ac8c5f1359))) (q (q (w 0x1ffc3fa8c630512 0x16e43d440a780fe 0x170c62742898b6e 0x17542eb85970b82) (w 0x194c32a88cb14b2 0xb4c3fb83270812 0x201438a83ff092e 0x624284880b1012)) (q (w 0x3b401587f90e6e 0x1ff43d087f30202 0x1fc053817b02fe 0x2dc14485d48f53) (w 0x1fe408484970172 0x194c46587a902fe 0x1cdc40482d3064e 0x29c0bd880b030e)))) (q (q (w 0x16042f0428980fe 0x86c17f494789b6 0x17cc13187f112e7 0x44c146803104ba) (w 0x16642e58c4f018a 0x126c24c86670b2e 0x2c1c4018947006a 0x3443fe87a10fe6)) (q (w 0x194c302865113a6 0xb4c193865514b2 0x20140c387371012 0x1d6c40581890e2a) (w 0x1e8c01e817b030a 0x29c0bf828901f6 0x89c7a900fe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,109962371203209),(26,3122240455364105195389349438561857214248787978),(28,109412682498185),(32,6775141880085588885621298107613254),(34,2150183031385254387290908018622491),(55,100949106390483070995275783),(63,100066229608502),(72,62871780463815627174445190),(83,100066229706806),(86,544757696257681158551681302668),(87,121508115734677),(99,16616688732438838669006218255830958086),(103,4401802874728299242425065558687891),(108,112163609231406),(112,133604085973038),(113,14056842373115293548570),(114,8966185102140568354862),(133,73450914479689449346547758),(137,100066229092406),(147,18611321846558736760168833117537255430),(173,927821796849270862),(175,12359741918334014865482),(177,13097485548602093813766),(181,423372451913875478),(182,232756606401022289577106423822),(183,810743601982406702),(200,80273610948643),(201,196819561537571),(202,2170465435547780508135207559380998),(204,194621209395299),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(219,107214464712872),(227,1058466323251216591),(236,819750800968704134),(237,60154260313955814260865013033078472780),(238,1035927981128999046),(243,15532626915213766344712),(244,55011991550715683043532854),(246,133056142303399),(256,37782916783065480691146781),(260,10994736874783114616842),(261,10994736881380184383498),(270,837765199746654346),(271,1053944579064430763),(272,1053937981860438154),(273,1053944578930204810),(299,11879694480),(300,121506706440334),(307,134156727500883),(309,11289668611578937106450),(318,8965991420966902775942),(319,837769598330101906),(320,1089975025887764626),(321,1089973376486105234),(324,117659959287862),(326,15385107005820423782420),(332,8412683686994054316182),(334,563012083009585214),(362,100059383775257),(367,12416630936),(368,4612231017760148881464),(374,873790146729861258),(394,1414189110826229786),(395,896303747357065351),(397,563013732679909456),(414,14794739153262386675778),(426,87421711761558),(427,7302553858654636807934968194465862),(428,87971601694743),(431,299616551824215101230518034457),(432,74055081818198237516447800),(433,12027664488512367419398),(444,963883583378350214),(445,1035941177416278150),(446,69521130771167260737863874),(465,1022417731398590602),(466,12175256455500821782538),(467,8929282601847367581903),(468,1040449725516931207),(474,37783396492986990253768733),(479,981897982156300426),(480,1053955576194228362),(481,1053962173263995018),(490,69822329082286605218234503),(529,12470404365078758055954),(530,12470512453668838203410),(541,981902380739747986),(542,1089988771796639890),(543,1089990970819895442),(544,1089990970954113170),(554,4612231017210124419128),(557,118211393167510),(566,571994192429384540482069487754),(568,309521584070567438007627341874),(591,68916704736828746720600217),(594,8043496567099238236206),(601,4612231017210124419097),(634,14462675245236683915294),(648,194620672491619),(649,194621209362531),(650,1058442130840871051),(652,20771479616325677961960456857401491490),(653,16242229475),(654,133056612294850),(656,125903880405126),(678,299616552525281457371286798416),(679,13208413748962376736809),(682,13282160193960348811304),(683,3514715),(684,15638003880),(691,581901340111435754874072531138),(707,2271899778577775247328590166507564),(709,15906717900),(710,15906717868),(711,15906472108),(723,118209178165311),(724,74055672541911589154381974),(740,16443408564),(753,990912328102273183),(755,28991799358),(756,14351864145614343323654),(757,8486466158039661658246),(758,14647012050793696149510),(759,14315123789751604543522),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(763,3505160627971728654358),(764,62129386946619),(765,3022910),(766,1914091971287834641),(767,114363102478471),(768,720663361621205127),(769,3547409),(770,3449113),(771,3514649),(773,3350811),(774,3514653),(775,3547421),(776,3514711),(777,84629271881429188815798289),(778,13208413754460270772294),(779,427874403951722522),(780,3547423),(781,12064621030353373036610),(782,3187043),(783,932341341542989963),(784,824246703410495623),(785,133602676686911),(786,3186987),(787,3219795),(788,3350827),(789,427872754080202766),(790,2580783),(791,3481903),(792,3547439),(793,3186995),(794,14757656497436332810258),(795,11326751267404990971970),(796,14647165200672710262850),(797,279253966913945622),(798,3039591),(799,28454928446),(800,257522660594037598166517596182),(801,819750800296763438),(802,124828047983311868261785626),(803,118208171548814),(805,71335294344911141176180930),(806,80273610948675),(812,62129386946622),(813,3285323),(814,4464621029225822404664),(815,14942313105852063088706),(816,80273610948709),(817,711649014735487006),(818,1040450275608510671),(819,15052993570294320398402),(820,1612398074985767010),(821,8929206035155875651785),(823,1035908187906162790),(824,12212041833064035336198),(825,3023183),(828,309521584070648513799190675530),(829,3514703),(830,2744376),(831,3187027),(832,1089951383434608754),(834,16443408569),(836,3547447),(838,7674777867757640859783),(840,190773656911964),(841,1026940026280878283),(844,986403780672577675),(846,80273610948720),(847,702641815480746012),(848,80273610948728),(849,1053922586415644778),(852,932332543839166510),(854,1053944579265749130),(855,114363101438023),(859,8080457618041523453998),(860,981902380739747991),(861,3416427),(863,264948790558054204299589271594),(866,21476352062),(867,15705358563),(871,824256049930616982),(872,1058470171944542412),(874,1860050425496748114),(875,34760417784597621097512998),(876,3449203),(880,64685206127272410331078795),(883,544999332492328985),(884,8929287106547042967691),(887,119307683152014),(888,968365739777114247),(890,914318695958003851),(891,14056842373115293614106),(895,63174011941252126548869255),(896,21475319864),(897,1396182408629731366),(898,7895904597365226438751),(899,309519165923775802721425834063),(900,129207784677578),(901,4612231017210325745693),(904,15975159621799385645078),(908,990912328303329419),(910,963883579619401744),(921,684627416971264024),(939,824256598411174023),(944,68915929865480813025755282),(957,9003105606939157643476),(974,127558852591655),(975,8412710711340798976150),(977,819735405792378934),(979,58639469985834371799629882),(980,100066229542966),(981,14056963983500848717912),(982,202868284883052),(984,8929278060856559296542),(986,963850593868234838),(988,981864992377716826),(989,1035943925054292115),(990,103915929821340),(992,120960977158227),(994,8633918497494601515146),(995,1053958323832209555),(996,127006881423399),(998,508963937866727480),(1000,80273610948732),(1049,12654889816365401161742),(1114,1094495120471548102),(1115,196819561537603),(1116,1026942225639678146),(1117,113813011112078),(1118,3383655),(1119,2941249),(1120,1067482319471345866),(1121,846779546229465235),(1122,1616858794464968760),(1123,3547457),(1124,24092590136),(1125,3449209),(1126,66528238829624),(1127,544999333566070840),(1128,544999333566070839),(1129,3088753),(1130,4464634545523873415224),(1131,1094503917638443206),(1132,3383599),(1133,12215238719),(1134,4612194984015528943645),(1135,13872496542763753201752),(1136,423372451913842702),(1137,27716730942),(1138,4464580491881910616120),(1139,3088695),(1140,34760122474550209836146710),(1141,1094503917571096746),(1142,3088743),(1143,36574286196931022469922886),(1144,3383611),(1145,544992735422562360),(1146,544999332492329016),(1147,3481959),(1148,1914086473058533414),(1149,69521204589670402503540930),(1150,3039579),(1151,265743167494897702),(1152,423372453793120298),(1153,1058466873409683663),(1154,36574286156398625823326246),(1155,100617260548153),(1156,1040456873416392902),(1157,1094495670428688586),(1158,972895730972352647),(1159,995409880751005835),(1160,569518614656042153484305891522),(1161,68916778559838786648817806),(1162,175926021644313),(1163,282282369181081207639739269186),(1164,73450766883216111613165715),(1165,133605831188693),(1166,3375166),(1167,770110),(1168,1058448728514674830),(1169,2482238),(1170,34088014921742),(1171,1094477526137757846),(1172,828762948495417479),(1173,309519165923712735831820460046),(1174,1094478076094898346),(1175,8043618171440365387911),(1176,87971601735822),(1177,1094478076094701715),(1178,8670739917045080899614),(1179,480377561656164984347566645382),(1180,1094475876803010707),(1181,932333094467477639),(1182,12483739711),(1183,990912328638914707),(1184,1040440377856114857),(1185,12483674175),(1186,8043712770668483002454),(1188,87421241925774),(1189,968374535870169230),(1190,133605831123122),(1191,12654889822963007832090),(1192,936862535705477259),(1193,70730683825120790760251596),(1194,1711436585998581813),(1195,1657391190910009385),(1196,118211527385238),(1197,3023207),(1198,34156139369264188121284678),(1199,207265526022248),(1200,4464621031976212299832),(1201,37783396483988588098945080),(1202,27649359928),(1203,6308741176),(1204,2629947),(1205,1044962122311065775),(1206,968389378673074311),(1207,932341340871843994),(1208,968361341327933576),(1209,1058448728715903115),(1210,5866722219609308495918),(1211,55011991514685236757053486),(1212,3121523),(1213,2621499),(1214,68916704750337343626526855),(1215,3481935),(1216,279255615644418062),(1217,21475827737),(1218,3121473),(1219,3121214),(1220,119861130018911),(1221,837756396337815582),(1222,3383643),(1223,95668317429823),(1224,119861129740383),(1225,837749804301860922),(1226,8634058125577939419334),(1227,2028448957264014187371642338213922),(1228,8412710713539755106498),(1229,1040449725382910154),(1231,119861129502799),(1232,4612231017210393067576),(1233,65892323891216899329704014),(1234,3375163),(1235,1026937277300465858),(1236,117658348388447),(1237,117661569892447),(1238,981902378725531702),(1239,64080595611984007657504902),(1240,1657439569421631592),(1241,14765744323),(1242,3383607),(1243,972895731106177177),(1244,279253966913847318),(1245,777500098112323837167787294779),(1246,3449175),(1247,3383639),(1248,3088727),(1249,299616551824215101229712736278),(1252,114852565094406983399596124),(1253,2454451367624075750038007896727566),(1254,990912328639324365),(1255,117659958689849),(1256,1040432131183337622),(1257,3416445),(1258,34088820293658),(1259,932341340804694166),(1260,932333094467485835),(1261,932347937941610635),(1262,932341891634380959),(1263,14315123807345938333762),(1264,3407934),(1265,1094492920239800467),(1266,100066161844254),(1267,788217906391629963),(1268,720663361889706131),(1269,842261101920067731),(1270,133606032556210),(1271,16309330098),(1272,15680155844453767626766),(1273,842270997189091467),(1274,3506238),(1275,986391133402873998),(1276,986407080079573139),(1277,716150965162065966),(1278,7158160941804285935750),(1279,842260551895662682),(1280,788217356300238987),(1281,842269348257251467),(1282,14430003350),(1283,3547192),(1284,819735405792378943),(1285,6899902026121131114559),(1286,3121208),(1287,1062978718233223343),(1288,118761685926023),(1289,15200680133218263564344),(1290,1094504467595583658),(1291,34088014888974),(1292,986376289995899027),(1293,3383631),(1294,3416411),(1295,2842967),(1296,12654889823513367691290),(1297,1040449725516660871),(1298,8929206035155875692742),(1299,2941271),(1300,963865988372881454),(1301,1035945575462789254),(1302,125908443971679),(1303,102266259619903),(1304,927837191353917486),(1305,990912328639307915),(1306,1044962120432017583),(1307,117660831694943),(1308,1040432130981970062),(1309,6752292044734167334958),(1310,8929260079443331440723),(1311,11678236735),(1312,15503745190),(1313,119857371611231),(1314,13208413754460270542886),(1315,113260301844575),(1316,117658348355679),(1317,783706608773414958),(1318,7932924192900087103622),(1319,16309330130),(1320,932347939015483531),(1321,1035923583082487942),(1322,842274297670189203),(1323,842274297670213779),(1324,3481969),(1325,103367400751576146292432966),(1326,129206173802669),(1327,15906513068),(1328,3383659),(1329,1094504467595583690),(1330,309521583996834513706558292024),(1331,1040445877024571527),(1332,916177787583101432530488442964),(1333,25300820024),(1334,3800457151938784780302),(1335,34156139369241644710019086),(1336,199568944627816),(1337,21475614776),(1338,3383667),(1339,3039553),(1340,118761685803158),(1341,25568985144),(1342,563013731270246456),(1343,1022640630961644136171813126228),(1344,4612172466017593425994),(1345,3039601),(1346,68916852360328079795093698),(1347,1855549573910167608),(1348,118761685434439),(1349,102816753819802),(1350,3121529),(1351,37783396497499936804012088),(1352,986391133470056590),(1353,1058466873409224843),(1354,2028404384168011861222355525255174),(1355,13872496542212319518776),(1356,86869271273502),(1357,3416435),(1358,3088755),(1359,1697920838911410226),(1360,1058466873409495179),(1361,563012083076890716),(1362,15237433991633413226518),(1363,127008761258150),(1364,13651153631026661179442),(1365,427872203720302614),(1366,1040450275608019079),(1367,8929066404872709161106),(1368,10201014327),(1369,1445689569206157338),(1370,68916704772860842610278535),(1371,5829855740959857762334),(1372,130870463152294965243363354),(1373,208923115102300),(1374,1711436585998639196),(1375,208923115102324),(1376,87421510336535),(1377,3121467),(1378,932333094467453063),(1379,129207784136843),(1380,1058466322848465038),(1381,129207784038539),(1382,309521584070567438007828676663),(1383,175929981124663),(1384,13872496541113814548536),(1385,3023169),(1386,24763678776),(1387,73148129640483477639520461),(1388,4243179011357148635162),(1389,119852807692343),(1390,3473470),(1391,34156139369241644710051854),(1392,950347492976967827),(1393,990912328639144083),(1394,3481963),(1395,32644945066127222806798362),(1396,103915594293390),(1397,96218677321870),(1398,202326045237328),(1399,14698438810),(1400,2028463815567242959403672777801746),(1401,2028463814962558657141726528421898),(1402,927808051544481870),(1403,1090000317138518221),(1404,828762947153215635),(1405,1693481561116835896),(1406,8080615267668250017934),(1407,13872496536164938219545),(1408,1711436585461702748),(1409,113812742348942),(1410,1094495120404332698),(1411,1657393389933256784),(1412,3449191),(1413,1040449725315760270),(1414,8412710713539956375746),(1415,87421510426774),(1416,118211594215559),(1417,8412710712439907877058),(1418,1711436585663078507),(1419,936862535503962271),(1420,936862535503896711),(1421,114909636640910),(1422,990912328638849171),(1423,1026940026482163906),(1424,968389382498336903),(1425,1670901989993283640),(1426,119307683184790),(1427,101716906582168),(1428,37783396492985340583673906),(1429,8412683683694915371158),(1430,8412710709141372993730),(1431,1026942225773822146),(1432,13872496542762007986201),(1433,7969961829225159319755),(1434,175929981100073),(1435,4169432591649823309862),(1436,130300517253179),(1437,65894353330339971014951115),(1438,932352335920947295),(1439,1914063929647382542),(1440,932356186828955793),(1441,932356186829086879),(1442,1035947775424774239),(1443,8043744266731232739423),(1444,69519986937908557633470598),(1445,8486326530506415587462),(1446,125908712800351),(1447,950360688727310483),(1448,119860592836703),(1449,8043708237934213775455),(1450,65894242622823140103864415),(1451,720663361889640587),(1452,981897980679020598),(1453,981897978665754648),(1454,1094477526070509718),(1455,119861130412127),(1456,125908444364895),(1457,7896134285344537362527),(1458,1094477526070542490),(1459,117661570195551),(1460,3023163),(1461,1053959974374162527),(1462,963883581632667694),(1463,117661569515615),(1464,981902378993967162),(1465,981902378188660782),(1466,981902376712265752),(1467,846785747288966696202599587919),(1468,1711436585126027293),(1469,1058470170937868475),(1470,119861129642079),(1471,87421510361227),(1472,134702859387036),(1473,932333094467453067),(1474,128107870232736),(1475,1094495120471548054),(1476,8929206035155875668169),(1477,1094498968963555482),(1478,102815008759955),(1479,1058466322915647686),(1480,8929264583050610270409),(1481,70730278001249820706291850),(1482,120410617782426),(1483,1094498968359362743),(1484,4908922546521090517159659309727938),(1485,127007620407462),(1486,70730278001252019864174786),(1487,986391685037965471),(1488,1657386792259280913),(1489,37782916783066031587999818),(1490,71032767710572707816292511),(1491,13356005721448725102666),(1492,1026940025743884441),(1493,1094477526137757862),(1494,264948790558054204299589312554),(1495,134702725243050),(1496,1040449725517127830),(1497,114363102093451),(1498,1040450275608092807),(1499,972895730300870791),(1500,1099011914909311159),(1501,133604756594739),(1502,8966176068551893532811),(1503,226507784880236),(1504,8560329705972183711912),(1505,1103484725191131290),(1506,8929061901822569136274),(1507,73148535320217265558929543),(1508,4464634545524142039128),(1509,71032730754029767500349595),(1510,129207314825421),(1511,118211594469465),(1512,1094500068944937170),(1513,1040450275608289415),(1514,842273746773524627),(1515,14295613486),(1516,932332544376094859),(1517,15237573616967099367498),(1518,176480005750876),(1519,56524034381554891686461486),(1520,1044962122311065769),(1521,508966138500857918),(1522,1094498968963268755),(1523,8966176092744169717970),(1524,8486331036855090659496),(1525,282281160255261593010564563010),(1526,120408201453631),(1527,8412710709691464351938),(1528,70126220951341723301773506),(1529,1040455772629418119),(1530,1094478076094898330),(1531,73450729886136926427529384),(1532,71636529436903901433528456),(1533,282282369181081190045405478946),(1534,936862535503929483),(1535,1044962122311327951),(1536,69521241478653850850771138),(1537,1058466323519676623),(1538,71032804572534009650282690),(1539,1067455377946534026),(1540,1058470171206344843),(1541,118210788769875),(1542,8412710712439840768194),(1543,1058460275534053515),(1544,1094493471136735379),(1545,1058460275534569670),(1546,1094493471136465043),(1547,914318695957905547),(1548,7637843847213575422091),(1549,8634058129426297249993),(1550,828762948696793241),(1551,133604757094517),(1552,8412710709141305884866),(1553,134156727894067),(1554,544759813907237043329574289551),(1555,990912328840200339),(1556,1089990971155439762),(1557,1040450275608486035),(1558,1040449725315375251),(1559,1040456873416532166),(1560,3039575),(1561,3039294),(1562,522480785270915134),(1563,936862535436583047),(1564,103367400751576146292432918),(1565,8966090515553747280019),(1566,824246703410593939),(1567,232760536037201907819716591638),(1568,8966104026902922125513),(1569,783675269268750361),(1570,2974031),(1571,824246703410585742),(1572,20771641895413477735266988153133924386),(1573,8966176092744169619654),(1574,950366185211486346),(1575,20771641885508748347590385332159676450),(1576,846779546028163211),(1580,1360181099871199246),(1581,118210788794518),(1582,1657386792527716369),(1584,1058448728716075162),(1586,968361341395001479),(1587,1094495119531524243),(1588,986399379740115091)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908857,get4 s1908857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200c3fd88dd0bcd 0x1fdc1fe8c0f0772 0x1e8c0f481130812 0xc9c463828901f6) (w 0x1c543ad873705a6 0x61c4058809100a 0x5fc0c48509030a 0x1ea403f80a702f6)) (q (w 0x29e5698b0680ff 0x25ea089c08707f9 0x15ac12941e99566 0xd42131c1d50a86) (w 0xbfa144c4e509c6 0x1d6e17e84e38522 0x1ffc008800d0f45 0x1ea62dc859e8f43))) (q (q (w 0x1e823fec0bb0b61 0x113c2d647a1800e 0x85c17e494788b2 0x251e28b8946933b) (w 0x94a4e2c0870801 0x28824e3caeb03ba 0x2c32510ca5b083e 0x1ab41294a5b88ae)) (q (w 0x2f426346ad84a2 0x6140bd4ab3899a 0xffa629c13915a7 0x113c35c4c55811e) (w 0x2a1e4df8a868d73 0x2dda62bc3cf0785 0x2dda419c35b1066 0x1e8a4a7c41f129e)))) (q (q (q (w 0xefa62fc1450282 0x318e2ba856f07a6 0x14ca635c39b141d 0x1ffc3d048bf917e) (w 0x28c0f980388f43 0x151c4794039813e 0x28e4768534813f 0x7ce16985470bae)) (q (w 0x230653185171181 0x23b60be80270915 0x31b617e80bb05f1 0x31be37d8a59160d) (w 0x2b0e18a8ac31601 0x81418a8b3f0c91 0xd4422b84ca862b 0x31c60dc8242967f))) (q (q (w 0x100445c804f0991 0x2a02639c3b907f2 0x2a0c2c94c758af2 0x18f631e859e98ef) (w 0x122a2fdc5e50bf5 0x67a63cc485189a 0x2c0263dc0b70046 0x31bc2ee4c7d94f6)) (q (w 0x231c5394c7f8af2 0x3ec0a1817e9903 0x27562f289d49907 0x32162f282c30c75) (w 0xa441844c8784d2 0xbfa645c2331913 0x30a42454c8d8562 0x323e1b98b211853))))) (q (q (q (q (w 0x2fba648c0b7033d 0x2fbe26784cd08a2 0x6ac1114c938712 0x77635689c703ba) (w 0x16d42d6829504fd 0x271c02a81dc992b 0x2d0c62b83fe83bb 0x94c02a86ac98af)) (q (w 0x326616189b8992f 0xdea50cc0fb1431 0x12342448c9b8716 0x327e46585d2993b) (w 0x10cc2d682950b69 0x2abe10a8aae9943 0x25ea59fcb95167d 0x74c15d4ca3814e))) (q (q (w 0x179455889b8994b 0x329e24184ce9373 0x32a60ce819b04a5 0x32ae19983351685) (w 0xff41b88059138d 0x21460c4cad87fe 0x150c0f781d89833 0x58c0cc4caf8a76)) (q (w 0x80c00c80a904d2 0xa9c1518537040a 0x26d445e823f0486 0x1794192864f11b2) (w 0x4040be41638386 0x26062f289809963 0xdcc590844f0915 0x58e16181629967)))) (q (q (q (w 0xb9a555c0df1555 0x15b2316c2410c5a 0x5e2603c575180e 0x3ec3994cb581f6) (w 0xdc42a14cb78e82 0x100464983fc9973 0x32ee0a3817a9927 0x21e25cdc1b91735)) (q (w 0xa0c15b4cbd8aea 0x2f1452981ad03d6 0x3306614848c997f 0x167a661c2d3013d) (w 0x1eb42ca4cc58a1e 0x17de2f285f6998f 0x18942f74cc98386 0xcac30d83628c4b))) (q (q (w 0x186e2bb857286c7 0x8fa665c2d312c5 0x9a41514ccd8c62 0x14a45ff8884999f) (w 0x11f44894cd18a4e 0x19c41d24cd3889e 0x159435d86aa8ce3 0x27401d4cd58a6e)) (q (w 0x8c411c805a8077 0x2762f2862c80b7 0x123424480271935 0x326e11b858e8c5b) (w 0x335e65f80251789 0x330a544c48f1511 0x9c2a14cc38bca 0xdac59f4cd9804a)))))) (q (q (q (q (q (w 0x336e502848d0912 0x122266ec48f0915 0x1ed222bc42b08ae 0xbfa66fc0ff01f2) (w 0x193c12e88d918b2 0x31662f28915190a 0x338621e84510999 0x2c0844ce38d32)) (q (w 0x3fc6484ce58006 0x1772673c2bb056a 0x2e42d84ce9951a 0xc4c12f82e699d7) (w 0x61c5558b7484bf 0x3b43dc43139312 0x1a40be4ced81ce 0xc8c32788d90486))) (q (q (w 0x1794555874319da 0xc4e18984e91312 0x5ec0be80b5168d 0x2d7c4c483f506ea) (w 0x231c567887e99df 0x15042a285990da6 0x13a420185e519de 0x6e40e18b4516fa)) (q (w 0x22c5334cef8626 0x21e40ca856099e3 0x21f429e85170a1a 0x170c2e08545189e) (w 0x1bb42ea85d70b72 0x220443f8c810d86 0x1edc439848f16fa 0x2940dd81c1105e)))) (q (q (q (w 0x33c45a381b915b6 0xc4c0e18b4519de 0x33ce274898916be 0x16542e984931891) (w 0x31242ef4cf58bae 0x1bf467a85e10aa2 0x2df443f86d30dda 0x142c4408c8109a2)) (q (w 0x21cc6778adb19e6 0x6ec274882f0f6e 0x196c1d24adb8626 0x1594341806b0afe) (w 0x65421289250ac2 0xd4c286887908ee 0x21f42a0853d0a2e 0x11542e185c10a8a))) (q (q (w 0x21cc24b85d50bae 0x29844df84e9105e 0xc9432988cb0c9e 0x13a44cf887f0bca) (w 0x33c20cac2c301be 0x2943dc83a58a12 0x1c7c5ba8881032a 0x2d1456d8189030e)) (q (w 0x6e40e181c10376 0x13a45af89890626 0x5fc0348a16832b 0x179407c82b70176) (w 0x2c0c0be43139312 0x1ee40458029005a 0x1fec67381b90626 0x20c45af8989032a))))) (q (q (q (q (w 0x3e45a3419589d2 0x2202189c98901fe 0x2602212c87d0b72 0x6e44ff8b7100d2) (w 0x268c0bc80bb057a 0x5f404584e9133e 0x11de4c48b5f0626 0x8145a2851710f1)) (q (w 0x21f44928a6d0b6a 0x2ec4ff8b71159a 0x1a404589a3017a 0xb7c676817d02f2) (w 0x26242f2888110fe 0xafc2748b5f133e 0x11de23b89ad032a 0x9ec43e85b91321))) (q (q (w 0x150415e8375168e 0xb7c5af831310fe 0x17bc0ff8b708aff 0xa140bf85e90282) (w 0x294034806b00da 0x2d1c121823f05c6 0x154c0eb81b903d6 0x2df404f8b450afe)) (q (w 0xc4c2eb85d50a8a 0x232c43f82df092e 0xc94327865311b2 0x6240c3871f16ea) (w 0x17940ca82bf08ee 0x20bc3db88731312 0x14245d9406b89d2 0x17a42c285ee80db)))) (q (q (q (w 0xc406280c30b2e 0xd408b81150816 0xc1dd85ea832b 0x8ee11d800c88ef) (w 0x49a2bfc2d310fd 0x65419d80c30062 0x184c01a8115022e 0x21cc2978bb31582)) (q (w 0xf4274882f0f6e 0x2df2018c497010a 0x1ac0188b450a8e 0x18140c2876716be) (w 0x232c57f865514b2 0x62438f83250ca6 0x13a443f82d30bca 0x14244c4818716ea))) (q (q (w 0x13a424b887e8063 0x181c32b8a72806b 0x1edc4398035032a 0xc41ac803d105e) (w 0x13a45af806b010a 0x320436941159312 0x13a42bf8115024f 0x181401a8116822b)) (q (w 0xd644bd82cf0ca6 0xc0bd89ff16e2 0xc45be81150066 0x13a40358989010a) (w 0xe45a0403596be 0x12c01a871f0826 0x13a4086817b00ae 0x2d7c4c4806b010a))))))) (q (q (q (q (q (q (w 0x21460b40358062 0x21f201ccb5f1312 0x328c56c88791182 0x27fc4d68b71058a) (w 0x17ac43f80ef0246 0x100c207817d02f6 0x26240428b7d0006 0xff401c8b5f1102)) (q (w 0x13a401a87430072 0x2d7c4c4806b010a 0x4dc0bd40358062 0xc401a87670073) (w 0x2d7c4c4806b010a 0x28e4515403189d2 0xc60c805519ca 0x2d1201ac17b02fa))) (q (q (w 0x315c465826315a2 0xc9401586531686 0xd416984970f72 0x5ec05a85e516ea) (w 0xc42528b7302fa 0x21fc208899f1312 0xd65af8b7d09d2 0x2dc429c8ca31979)) (q (w 0x15c0a28a2b04a6 0x33b40768c1900aa 0x10445be8881006a 0x5ec0be8b5f0806) (w 0x2dcc4cf84e9094a 0x1ee201ac9890062 0xd41ff8bb30056 0x12940be817b016a)))) (q (q (q (w 0xc44c4899f09d2 0x307c43e403596be 0x21fc24b845511ea 0x1ae27485e51102) (w 0x61c5ba89ad0586 0x2e418980351312 0xffc0158c91168e 0x267c01884a516be)) (q (w 0x45627489891062 0xc840dc86450c9d 0x45e16185e51556 0x15942da850f10f9) (w 0xd2c327843b14c2 0x21e41e186c7064a 0x94c0fe82f5042e 0x504678802d168a))) (q (q (w 0xb0c08b8b7113fe 0xd40c38b750bca 0x2d7c1fe839b07fe 0x129408a817f0246) (w 0xc45b9899f09d2 0xbd415e41179312 0xb4131c253032b 0xc4e0bf83ff13fe)) (q (w 0x2ec05e890700d5 0x45c3fd831302a2 0x2dd40c2811502fe 0x2d7c5b98035030e) (w 0x13a44c48031094a 0x15fc0354115933e 0x1b841a3843b09d2 0x5fc1298ce50562))))) (q (q (q (q (w 0x454005805700b2 0x2dcc4cf84a507fa 0x2dd42748b5f0062 0xc64c48035030e) (w 0x17941698497013d 0xd4284803080d7 0x17402f8a948063 0x4ac0618156806b)) (q (w 0x17e28785a080bb 0x4562b783d30ae9 0x45e03980750e1d 0x45c3c380710e35) (w 0x4ae518891e80e3 0x1dfa189c4df0999 0xc4a18ec31d0632 0x4943b143138762))) (q (q (w 0xbf219dc8110f0e 0xd6608a856f1936 0x223c00680070d01 0x34003899287a7) (w 0x52417f44a59032 0x3b4044817c8aff 0x17a64c5877e8b0b 0x932302c14313d1)) (q (w 0x34003819d0336 0x13c1764607836e 0x190a176c24f049a 0x51417e431d863a) (w 0x190e63682ec8c27 0xbf2303c0110c0d 0x181c10686438c86 0x2792322c7850f1e)))) (q (q (q (w 0x307c3cb465b8622 0xb8626b83b505c2 0x22f425c84670a69 0x151c193864f131a) (w 0x123c24487890f2a 0x2f43c584d705c2 0xbfc09182ed0296 0x74c15782ab0f22)) (q (w 0x1e6c3a9824d0372 0x19143038303045a 0xb5c51f82bf0bca 0x1e14185878105b2) (w 0xb863c7865b0f32 0x44233c233126d 0x31ac1f54907800a 0x193c2bc8a1b0f26))) (q (q (w 0x10242f283270636 0x1a43cb879b0b72 0x10fa1f5c08d0f0e 0x262e260898188a2) (w 0x1e5413c83eb04a5 0x95417c81d10e1e 0xafc1158235126e 0x1e043c282e10f32)) (q (w 0x95651f865b0616 0x1e3c003800d0cc5 0xfac119825487d7 0xb5c51f82e1120e) (w 0xc2c3c0865b05b2 0xfaa12ac78f0f0a 0x2c02170c78f0022 0x174a1f5c4d7141a)))))) (q (q (q (q (q (w 0x1e5c3d88a99153e 0x241e3cc825d04f2 0x151c49bcce90ba5 0x253434249918af2) (w 0x38c2ef499f8b5e 0x952071c4d70b6e 0x23c52942558622 0x26b60be8ac51347)) (q (w 0x133a4d1c0251345 0x2a9c1bc49e5817e 0x2a5628b853c93d3 0x93254fc29705f1) (w 0x1a5a56dc1f103d6 0x23c1e048f991f2 0xaf25a0c4cf172a 0x2c3c12a4b458176))) (q (q (w 0x94c10786ac961f 0xbfc10987c6968f 0x2dce044817e96e3 0x2df61068ae905f9) (w 0x39c08c897702f5 0x95458780ef01da 0x2a7a073c30d061e 0x7ac1254119851e)) (q (w 0x61c2c24a9f83e2 0x95446d87f118be 0x2c3e073830d0616 0x3bc60cc18702f9) (w 0x2cda635c255161e 0xd6c40f85470812 0x74c40d862d1026 0x204441182bd0372)))) (q (q (q (w 0x2ec05e87170616 0x3bc047807d0282 0xc2c0738c6b161e 0xed44254b3784aa) (w 0x1a7c08d8843091e 0x4e401b8b97019a 0xcfc19b834313fe 0x6840d386a11326)) (q (w 0x20c03e8173166e 0xc2c15f8c6b0112 0x3bc16c82d701ce 0x1fba59bc255161e) (w 0x33408d848f076a 0x1d643f682bf17ae 0xea431640cd8fd6 0x945ae80cc8237))) (q (q (w 0x3bc16b8173003a 0x292c5f687df161e 0x250c09c8141028a 0x2cdc18780e704aa) (w 0x95458780ef1832 0x50440c8010819b 0x2fb60448a4c966f 0x5bc07780891831)) (q (w 0x12940a289fd061e 0xc2c06681b7166e 0x3bc16c82d701ce 0x542066c255161e) (w 0x7cc40f40e78866 0xc2c39c881b1046 0xd4c24781b9019a 0x122405d82bd03a6))))) (q (q (q (q (w 0x95608180bd091a 0x293216bc1b105c5 0x9564a1810304aa 0x18b4252c1d30129) (w 0x268e5d889a293fb 0xb8c0d8825b05d9 0x2c50280cd0312 0x7ac027817d00aa)) (q (w 0x2c3e12a81031286 0x15458782531285 0x2af212ac255009e 0x208c41284d7141a) (w 0x10d421b88151042 0x293404782bf0c5a 0x9544a581030106 0x16e4412462d8eba))) (q (q (w 0xfb433b88cb0baa 0x1c5c40885e50812 0x207c411848f1042 0x2fc244848d06a6) (w 0xafc0e982bd04f6 0x1f4047810300d2 0x6143164a0d9296 0x20c5268179141a)) (q (w 0xc2c08182551296 0xa3c15e42559286 0x3344a182e303a2 0x250c04482508c5b) (w 0x18b2506c1f103d6 0x24f412a8a0d0206 0x5ec0808a0a84ab 0x283612a862d82fa)))) (q (q (q (w 0x52587c1411969 0x2cde044807d0106 0x2cdc0be81031419 0xbda506c255161e) (w 0x2a7c16d828f052e 0x5c4504821518d7 0x95406681010206 0x30a264dcb37141a)) (q (w 0x1c5265acb11005a 0x2836506830d0312 0x98a65ec2f504a5 0x28345268ce583a2) (w 0x2cdc64d817f028a 0x92417f4a0d84aa 0x326e13b82bd166f 0xf02067c0cf0911))) (q (q (w 0x1c52674c4cf172a 0x5fc03e8c9b061a 0x954506814101f6 0x28360808b728e2b) (w 0x67421a8b411905 0x8540a48aef141a 0x9dc16f4b41842e 0x67407d80cd019e)) (q (w 0x320e12a8215141a 0x12dc1a989f10d2d 0x2a2c18482fa93e3 0x67464180bf041a) (w 0x320e12a8215141a 0x1fd464dc1031499 0x28346418013061a 0x282a3fac255042a)))))))) (q (q (q (q (q (q (q (w 0xb7a505c141149a 0x74415e4c83819a 0x8545058c8319db 0x9543fa82f502e2) (w 0x5fc07d8a088feb 0xc3403f4a099296 0x28140ce8bd51907 0x283450481750492)) (q (w 0x95410a87f50272 0x22418689768feb 0x2c3c3168977847a 0x40c5f6817c8c5b) (w 0x8543fa8b0f0c5a 0x252c635462d84aa 0xb6a3fac1450106 0x18b44bb8a9f0232))) (q (q (w 0x94a16dc0cd04aa 0x40c526808903a2 0x95431687f505b6 0xc343fd42db819a) (w 0x144fe8bd492ef 0x1fd438a809705be 0x5040bf808f0c5a 0x33416d80fb04aa)) (q (w 0x25c05f82fe812f 0x95431682db0282 0xb6e2158350812f 0xb8a0b7c30f02dd) (w 0x33412a81eb0232 0x6ac4c7830885bf 0xbc40bc828f05c6 0x40c06682bd04aa)))) (q (q (q (w 0x2932316c09711b6 0x1c56081807700f6 0x46a3fac5070911 0x293404580271852) (w 0x18b40b982fc8237 0x46a316c25505be 0x18b40bc81450292 0x40c16f8bd516ba)) (q (w 0x46e12a809711b6 0x52421f830f17ad 0x236c0818b5d17aa 0x46c0be894b0fea) (w 0x25c46d810304aa 0x52417e411b85be 0x1440138a4c85bf 0x293458882bc8c5b))) (q (q (w 0x18b44a5814505ea 0x27f23fac103091a 0x5fc0f589a30306 0x2c3c13b8bd5019e) (w 0x1fd4002800b0282 0x2a2c0b740cf8206 0x7ac46d827716e2 0x33c081814117aa)) (q (w 0x95404b88db0236 0x33417147f5819a 0x27f653a85a29347 0x6bc1108313163d) (w 0x10fc14789a30356 0x942278b5d057a 0x1443168a4d0916 0x33c0818a0502fe))))) (q (q (q (q (w 0x95404b88db0236 0xaf2067c7f5019a 0x51417a8a4d0de2 0x40c08d87f5019e) (w 0x25e04b825511b6 0xfba067c09502fd 0x216a08dc5e502be 0x16e4451415f95ea)) (q (w 0x1cb42dc872884ab 0x5ec02882fc8c5b 0x31ec17d46f1828a 0x2c12378c6f102f6) (w 0x85c63147f580a6 0x200618688009347 0x15d2504c30d0f41 0x16dc1334a0d842e))) (q (q (w 0x2bd6186880a84cf 0x2c460058ae119d1 0x139e1a2834709cd 0x41e2448a11020d) (w 0xd425b8cc830cb5 0x94220ac415082e 0x191220bc0230052 0x8dc11a81ab0362)) (q (w 0x16c4071878a8c8b 0x2f43a9879b0296 0x8cc181812305da 0x1e1413c82f905fe) (w 0x15bc02c856c81c7 0x318e299879097db 0x2b6c12880510445 0x88e0f881eb0356)))) (q (q (q (w 0x26aa635c5470b29 0x15c0a74c7b891a 0x33ce1cf84ba99df 0x156231ec63d0a61) (w 0x15821cbc1f9072e 0x1e3c5e84cf5840a 0x1124a3c517128e 0x12dc25c84910926)) (q (w 0x1bcc4df898d08e6 0x5943a984d70bb6 0x10e405e878b1312 0x106c3c4878d0f06) (w 0x33de6048662808b 0x16dc2e4829f0089 0x33dc21c80b30ef6 0xf7c1ec879b17a2))) (q (q (w 0xeb4531857707ba 0x156c3c7834b078a 0x1163cc83e30a2e 0x10c433183bb1181) (w 0x8dc0b287528863 0x15dc2c782010472 0x15645e042018f36 0x94267bc1ab041e)) (q (w 0x8740e5853d03ea 0x80450a8cf705c2 0x9f413d80bb0f02 0xe6c1fb83bb0cc6) (w 0x11843c589891182 0x10c42d689030b8e 0x1141a8891b129a 0x1e141b8837506ce)))))) (q (q (q (q (q (w 0x1161a985170f1e 0x1b8c08f8ab70ba5 0x1e1c27588e3128e 0x145c2d685b7008a) (w 0x336c3c544318f32 0x7e40fd83790862 0x72c29e8aa70a8a 0x145c3c782e1043a)) (q (w 0x33da218c059008a 0x6ac1078bc1071a 0x2dc3bf85e90862 0x9d413d80bb0162) (w 0x9d628b8005017e 0x2f421c6c1f90575 0x10c61df834b08da 0x1e1402280590f1e))) (q (q (w 0x28bc480446d8a2e 0x9fc1c682e1041e 0xd4421685ad0b8e 0x2fc44d5846d0762) (w 0xddc1b7802d0056 0x1e143c082750cc6 0x7f402285170f1e 0xd4213ac25d00b2)) (q (w 0x1e3c3c283b11716 0xbd41b784310a2e 0x1e3c3c2827504fa 0x9d602c80450a2e) (w 0xe361bc80050875 0x10c61bb84370cc5 0x11b61a883b10719 0xdbc32584390cc5)))) (q (q (q (w 0x2534218846d068a 0x15a402c82750b6a 0x11428b878f0f0a 0x10e41de866284eb) (w 0xdbc5e88b3b08db 0x1143c7834706d6 0x17a628b8275022a 0x2ec05b8cdb06f1)) (q (w 0x6ac2ac464b800a 0x198c1bb858f17e2 0x1141de842d0c96 0x17a41a8894d0ade) (w 0x1e143c78275022a 0x9e45e0464b8a2e 0x156410087810c8a 0x253448d856f05c2))) (q (q (w 0x1e143c7811506a2 0x6ac2c742018a2e 0x16b42e384610402 0xc02b83790852) (w 0x192c3c583bf09d6 0x15bc08a85e906a2 0x1e3c3c2839b04ea 0x80602287870a2e)) (q (w 0x16a213ac34b1181 0x2f0413785af133e 0x2b7a230c1ad0ab2 0x7d40fd80a1022e) (w 0x9fc0e7853d0a8a 0x11842e482e10b5e 0x1e545e8848308fa 0x28bc13a835107b2))))) (q (q (q (q (w 0x86c02683790efa 0xc0058acb0432 0x1143c3878f0f0a 0x7f453182310aee) (w 0x13628b82010aea 0x1e3c218827517a1 0x2f4208bc2010a2e 0x45c13a8517071a)) (q (w 0x804022878f009a 0x7ee1a5858e809b 0x19b424884930c71 0x286c4df804108e6) (w 0x1c3c20485930d92 0x2f440fa841b0142 0xf7c1ec87950ab2 0x840fd8351078a))) (q (q (w 0x2fc41bc854519b2 0x1e3c3c287891356 0xd4c2ad878d0f06 0x15dc3cc80450f0e) (w 0x8042ba8a630462 0x8602684ad0a2e 0x845828055022d 0x145c1008575009a)) (q (w 0x8fc317863e8043 0x86410d877d145e 0x26ac100857503fa 0x2a9c0dc836b008a) (w 0x2f42020c5170042 0x125c1af404d8872 0xd7c15b877e822f 0x2cc08f8731092e)))) (q (q (q (w 0x1a1420d80bf189a 0x1343bd85b717a2 0x1e244d580410cc6 0xdac1b7838f154e) (w 0x1e6401083470716 0x11428b878f0f0a 0x15641a288c08043 0x150c0f780590083)) (q (w 0x11601088d70a2e 0x9cc33181d50439 0x1362d685af017e 0x150c0f785690081) (w 0x10601088d70a2e 0x1bb2059c6330bdd 0xb142e9811f999a 0x235c2a2877d063a))) (q (q (w 0x1e642db81fd0372 0x2f4462682b70efe 0xa6c3c2878f0b8e 0x1140d8804d052a) (w 0x7ee28b80210a86 0x13443a9818b02c1 0x58625e84b7025e 0x1a5446582c50ba5)) (q (w 0x262408b873102c2 0x10dc05e878b0f12 0x75449a866308da 0xadc3bf81fb047a) (w 0xa845e8841b189a 0x171c14a829f0536 0x6c402687990b6e 0x145c2a1878f0f0a))))))) (q (q (q (q (q (q (w 0x11401088d70a8a 0x1060208a630736 0x2fc026c3d50cc5 0x16bc4a685c8822f) (w 0x84c022811702c3 0x150c0f7804105c2 0x45e01088d70a2e 0x134002827b195d)) (q (w 0x45c2da404d8a86 0xb841078213009a 0x150c0f780450082 0x10601088d70a2e) (w 0x6c40e9864504fd 0x2840388a6e808b 0x1345178acb0776 0x150c0dc88d70a8a))) (q (q (w 0x15bc2bb85750042 0x1363be85170082 0x82c16082c70c49 0x8fc12182a3007e) (w 0x165436986310d12 0xb9413c877f063a 0x974022877d009a 0xe4c1cc85c90b5e)) (q (w 0x1de43cc8559068e 0x6e42a2855b0f1a 0x8446b854303de 0x8940d887950aee) (w 0x4542c78239046a 0x11628b80410ade 0x2fc5e883471895 0x11428b80210f1e)))) (q (q (q (w 0x17240d8858e8043 0x45401085af129a 0x8628b80410ade 0xff2020c3b707f9) (w 0xc1a022c4130102 0x30fa026c3050362 0x33408e4081883e 0x208c24b87388143)) (q (w 0x7ee1c98558822f 0x80639984970d41 0x82e07c8b451879 0x83e1a3834b0831) (w 0x8e60a181470335 0x1772139ca4d0f69 0xa562cf827592f2 0x932150c6c70b69))) (q (q (w 0x2dc14142c180a2 0x32b2163c2bb056a 0xb041284305810e 0x30e461885a48583) (w 0x7bc1284307883e 0x504139431d83ea 0xd7e081894b028a 0xdbe1a283c31175)) (q (w 0x12f21bcc0f914a9 0x17941cf850f11f2 0xe344d1883c871b 0x210c337841f06b6) (w 0x20a462f8b9703a6 0x1ed418683371956 0x504505819b0342 0x48c0a4814513fe))))) (q (q (q (q (w 0xe660bf838f8372 0xf560cd8cab02b5 0xbec17e82151921 0x10c618687f887bf) (w 0x1472230c4a114b5 0x118c018446d8672 0x124e19b8c4c8063 0x262a23fc47f0d71)) (q (w 0x40c66f451d817a 0x16a619a8c0c8ad3 0x243a2e3c3371841 0x50c63445e989fa) (w 0x189600887608bdf 0x33b2317c4e91871 0x149c3744633820a 0x1ae61c88b888c97))) (q (q (w 0x25f2374c4eb16ed 0x26cc5ce47618012 0x1e165278bd08ef7 0x7a245dc005178d) (w 0xc18241e98616 0x23e65778bee860b 0x2b7a480c30d1229 0xcdc669490f861e)) (q (w 0x24d60a18b10922b 0x24424a3c4eb1759 0x149428c4911868a 0x253e275894e8a33) (w 0x313a4bec4e9187d 0x1494624498b8a46 0x249618789249417 0x31ca50ac30d1931)))) (q (q (q (w 0x26cc5cc4a2f801e 0x296e5778b3e94ab 0xefa04fc30f013d 0x29be2b6856f00b2) (w 0x2aba312c1b70c49 0x13a45104aaf8016 0x20ce27788329443 0x20255bc08f18ad)) (q (w 0x130c1e1408189d2 0x8c4b64adf80ae 0x2c460e88bc492db 0x2cee0018005029d) (w 0x2b0259fc3b70089 0xc4974ac180d2 0x15f42bd8996925f 0x2dde14882b6968b))) (q (q (w 0x2c025c4c37b0915 0x4d461e4b9993a6 0x3e413d82bc975b 0x2adc1b78a2a978f) (w 0x2ade02a82ec86df 0x2f4629e8aa70ab1 0x11e25f7c0890d39 0xd6c2a38a87950e)) (q (w 0x151c4594c0d8bca 0x2be461e4c21913e 0x3bc0bc4af981f2 0x15b402c821c9863) (w 0x294c15d4c398ade 0x339c0e8819a987f 0x3e407f8ca89893 0x313603e89489897)))))) (q (q (q (q (q (w 0x313e04680870cc5 0x1e4262bc02b1921 0x31a61a9835b146a 0x31ce2b781150b1d) (w 0x326644d8547115d 0x32b60e880ff0565 0x1c00680110d41 0x27a42a14ccd9122)) (q (w 0x2bb652c8aec93d3 0x243da85691409 0x21b42dc887099a7 0x337e1cf856499b7) (w 0x16ca676c097056d 0x3dc15b4cf78b6e 0x33ee13c899e99f3 0xd8a5efcbdf056d))) (q (q (w 0x16e444a4cfd8932 0xf4a67fc891111e 0x4435087d10b72 0x340667f8007001a) (w 0x1c00680110341 0x9b43124d038a4e 0x341e008819a9a0b 0x3426394840910b5)) (q (w 0x342e45685b91151 0x151c2d08a830b29 0xccc1fc4a838a1e 0x151c2e94c019802) (w 0x52c4f282fa9a1b 0x343e10b864293cb 0xce419a834116f5 0x30c06280349a23)))) (q (q (q (w 0x16b201ac15902ae 0x10cc50840c38866 0x198c0e88a3e9a27 0x1a661de86989a2b) (w 0x24a652b89290cc5 0x345e682830305f9 0xbfa637cc6f1601 0xac15d4d179a2e)) (q (w 0x2eac01482b69a33 0x341415b4d1b84f2 0x198a68ec029039a 0x329451c802300a6) (w 0x15bc1cd80e30a36 0x85c2f28645141e 0x198a071c30b0f02 0xd4c4e14645809e))) (q (q (w 0x7e43cc8a35092e 0x2a2c2db86c705c2 0x2d43c485b10b6a 0x105c33180fd0172) (w 0x179413c8b5d01a2 0x85410682170cb6 0xafc1858781147e 0x2a1a4e1c0cd0e62)) (q (w 0x1e640688789092e 0x198c1a98bd501fa 0x14f466c85430a8a 0xafc18587810bca) (w 0x2a2a543c0cd0e62 0xaf420b8663016a 0x8543c782e11a0a 0xc2c3c0865b041a))))) (q (q (q (q (w 0x2a642ea4d1f947e 0x26fc691c6e31a43 0x26843cd4d258f32 0x18bc3c584cb09a2) (w 0x3443c484971a4a 0x2f5407e80b9016a 0x1e5c0668731057e 0x270c18587810cb6)) (q (w 0x106c6744d278f32 0x31a437484730f16 0x85410b865b0bca 0x1e1c1858781147e) (w 0x169453a8d228dd3 0x94412e80271816 0x198c20b81d10c66 0x28fc1858781042a))) (q (q (w 0x302e32d8799057e 0xe6c1cf89e50f15 0x34824f2c30b0f02 0x18da690c799057e) (w 0x16942cf826b0b76 0x10043c345bb8616 0xd4c1cd89e50c6f 0x22f453085370aca)) (q (w 0xb8414b8d210dc6 0x349c0dc81c90492 0x1e4c10681fd1816 0x28fc1858781042e) (w 0x25ac3c849e58cb6 0x166c236865b13ca 0x28fc1858781042e 0x74c45e8c6293cb)))) (q (q (q (w 0x175c68f86e30372 0x28fc32d854503f2 0x16ba631c799057e 0x74c17086c70536) (w 0x196c13c89c30392 0x1e0451f820d042e 0x318c4f249c38616 0x196c0e987910f62)) (q (w 0x28fc1858781042e 0x2a6c2dd49e58b36 0x33543c586ab073a 0xd4c20d84350a6e) (w 0x123c24d848b0912 0xa143d8879913ca 0x198c1708791014a 0x7440e481d3055e))) (q (q (w 0xc343c687830372 0x1e4c10a820d03fa 0x28fc1858781042e 0x196c2cd80cd0e62) (w 0x105c0138cdc873b 0x1ec469386631816 0x11b41288a870f22 0x85c32d8215073a)) (q (w 0x166c51f830b0f02 0xaf417a86e8873b 0x198c6278d25082e 0x347c693849703f2) (w 0x94454387910f32 0x1cc415f82150cb6 0x85c2cd846d019a 0x1e2451f830b0f02))))))))) (q (q (q (q (q (q (q (q (w 0xe6c31b45bb873a 0x14dc2b2835318d2 0x348437188bd14c2 0x1ec43cc849718c6) (w 0x6e40e982490f22 0x1e4c0fe865b0b76 0x28fc1858781042e 0x1e242cd80cd0e62)) (q (w 0xe2c589439d873a 0x16ee244848d140a 0xb8a31bca61177d 0xb5a374c0cd052e) (w 0x125c46642d7819a 0x2d433186330f12 0xe7454c8245057a 0xafc3638cfb0f2e))) (q (q (w 0x8543cc80cd0e62 0x28fc1858781042e 0x1b8c20d8aa4848b 0x151423685d70b62) (w 0x1e2451a8543092e 0x2d433186330056 0x9140e982bd01a2 0xbe417d8215042e)) (q (w 0xafc18587810bca 0x1e6451f80cd0e62 0x1e3624b862e848b 0x3414170829b0489) (w 0x1e043c786e905ae 0xe743cb42458616 0x7c40f5824d1386 0x91632d8245147e)))) (q (q (q (w 0xb5e01280230575 0xbe417f804f15d1 0xadc05a82fe873b 0x135c37b8abc8dd3) (w 0x91437446f78bca 0xc2c3c0865b04ee 0x1bde20f86f68dd3 0xc2c3c0813d1a29)) (q (w 0x8c32248cd8cb6 0x12e42bb86908c8b 0x16c4363841b141e 0x260c39846918b5e) (w 0x1e2437e8cf9118e 0x1a443cb86f7157a 0x135c1ce82e1175e 0x1d4c09187990bca))) (q (q (w 0x5343c58057119a 0x1ba415b80290cc6 0x724185878105fe 0x196c15a8a3f03a6) (w 0x1e4a170c79b048a 0xc6c2bb85790ae2 0x14c03c870f0812 0x1e63748c4f0f0e)) (q (w 0x91403c82d70cc5 0x9e43cb8a990f36 0x1e0432d82e10f2a 0x2a0a03cc6e90616) (w 0x24843c887930af2 0x1e643ca80791472 0x1e5c54c879b04ba 0x1e0432d82e104f2))))) (q (q (q (q (w 0x151c3ca40798616 0x168436d88f70a66 0x34143c880e30f62 0x1e40dc81c903a6) (w 0x1e64122878f1532 0x9e43cb825d0dd2 0xc2c3c0865b05c2 0x8d42b74079947e)) (q (w 0x7d45e840e398e6 0xa405a866285c3 0x15417a82b5056e 0x196c122830b0f02) (w 0x133c3c5431b80f2 0xc74682439d8736 0x1a460e882d7056a 0x198c374c27705f5))) (q (q (w 0x196c122878f0d22 0x1e0451f8215041a 0x1a4618d80790616 0xc2c3c086e90cb5) (w 0xb4c483431b8636 0xad43ca87990a8e 0x1e4418d866303a2 0x24a4398869112d6)) (q (w 0x11b410a865b048a 0xc2c3c08a3f042e 0x74415a431b80f2 0xbbc51f865b048a) (w 0xc2c3c080790636 0x1e341ce85648d23 0x1e40fe89bf14c2 0x1e4c16984971426)))) (q (q (q (w 0xbcc3cb8a3f042e 0x1e418587810636 0x1cc410b87b10f32 0x34410a84931252) (w 0xbbc15a879b056e 0x1e451f865b048a 0xbce18587810636 0xad21cec0fd056d)) (q (w 0xbcc3c886e983a6 0x1a44331839d0f12 0x196c122831b05de 0x1e0403c8a3f042a) (w 0x124c15042f38616 0x9e45d582b703a6 0x28fc10a821705e6 0x196c122830b0f02))) (q (q (w 0x73c682407980f2 0x2af2122c2b70576 0x99c2ef42a192f2 0xccc1be42678972) (w 0x68a179c3b7171e 0x151c663431b8b86 0x329232dc5790b72 0x9a415246918206)) (q (w 0x9d613a85a08def 0x1e2608c8adb1a05 0x7e41228c570569 0x73c29e85431482) (w 0x241e5e18bb8919b 0x24a602a80591609 0x25e62a385791545 0x1bf446385e50645)))))) (q (q (q (q (q (w 0x19924c1c4d11602 0x26641fc8b1f097e 0x1d043a1837109be 0x1cf43a284f109da) (w 0x260e4c187489387 0x22e4228866516e9 0x1cf43a289a71332 0x2c7c61587329173)) (q (w 0x266c1ff83d1010a 0x33c439e874506e2 0x270e4e187311172 0xd9c5c789830e95) (w 0x137426f83510ea2 0x1d1445c89c316ea 0x25e43a548b98e7a 0x1d243a887470e9e))) (q (q (w 0x25e645c84d1076e 0xff404285ef0e65 0x13c439889790bfe 0x12fc1fc49798e82) (w 0xd9458f8983890a 0x25e426f84dd06a2 0x16ea4bcc73d0e8a 0xf442e383bb196e)) (q (w 0x1c2c39749c38e8a 0x10dc1a8874d09ca 0x32dc399848908ae 0xfe41fe8365010a) (w 0xc42f2873d0e8a 0x24343a184ed0e62 0x25e43a784f916ea 0x270c65b845a88af)))) (q (q (q (w 0xc448684570776 0x1d0c276873116ea 0x29f24e1c97909f2 0xf0a4f2c5b91562) (w 0x270c22b83d10bd2 0x25e43a184ed0e62 0x179432c43c38ea2 0x1d2c3a7854708af)) (q (w 0x22e43a383c30806 0x19664f2874e8787 0x1cc4241850102f1 0x1d045ad84c109e6) (w 0x22e61e1873f09de 0x40c39b85e50cb1 0x10cc3a688b90916 0x2d6c26f8b1f0ea2))) (q (q (w 0x1cc43a0873d0e8a 0xf0c39f84ef09e6 0x14c267465989a2 0x284465b814704b2) (w 0x1cc458f86590912 0x13bc27984df0e82 0x1d141e1873f16b6 0x40465b43c38e7a)) (q (w 0x3fc399465988c6 0x1c351473d81f2 0x22e64448011001a 0x25e600880070339) (w 0x270e42a81c30fed 0x2b9a4f2c1250ecd 0x4c44f24a138616 0x245968a1093cb))))) (q (q (q (q (w 0x28fe039885a946b 0x333a320c1c30c81 0x13b43c34a838616 0x1c3374a8789d6) (w 0x2a6e442800d0022 0x22721e9c01107a5 0x22d2551c8090386 0x5b21c8c3890722)) (q (w 0x269c5d9416d89e6 0x18fe185863e954b 0x31aa573c0f31921 0x22fc18f4ad595aa) (w 0x2c4e22c8684917f 0x5e2596c1fd047d 0x17725bac17b0046 0x1a9c2db85f50b06))) (q (q (w 0x2ebe28681990b5e 0xb9c17480430411 0x324467542098616 0x3ac07a819c85d3) (w 0xc461888078977f 0x26e1ca809b006d 0x8ee02880490475 0x33d21cacbdd0e01)) (q (w 0xd0c3c24bc38af2 0x16c21a1c339066e 0x2dc2444bdd84f2 0x61c4d54c0b817e) (w 0x315e1ad83ec989f 0x2f42593c1b1164d 0x87411f81ab0372 0x231c4bd4c6383fa)))) (q (q (q (w 0x32de635886a98d3 0x2fee2dc85c317f5 0x17041c28581122d 0x174c2cc85950b72) (w 0x194c32a88cb14b2 0xe1428c4917863e 0x17742cc8449198f 0x19544e98a590bbe)) (q (w 0x173c16683230ca2 0x218c415891705a2 0x2fea2e7c86f0f66 0x296446f85950b06) (w 0x151c32986551196 0x173c47982d10646 0x21bc2a387b310c6 0x1ed22e7c87110d6))) (q (q (w 0x1bc40bc4bfb81e6 0x23ce48b88f28de3 0x245e4c483a71355 0x31cc07182370c85) (w 0x336a071c2170ade 0x1f72321c5b71772 0x204c41680e3061e 0x143443485cf0616)) (q (w 0x241c55289aa8b9f 0x3bc249845302c2 0x249c5cb8bb904f2 0x1d044bd88131756) (w 0xc9415f89cf05a6 0x1b4c36488c711c6 0x21bc41688650b2a 0x1344247850a88a7))))))) (q (q (q (q (q (q (w 0x21bc2a38452954b 0x1434667c8710af2 0x33562e7850f10da 0x21aa675c05304e5) (w 0x52421d4cd599aa 0x582499c93305f6 0x2e5c4a68933053e 0xc442188bb904f2)) (q (w 0x3354499c30b1026 0x14342e7850f10da 0x335616885d28b9f 0x31ca67ac5b71845) (w 0x824173822503fa 0x31cc10c8c908413 0x1d0411282b501e6 0xb342fa81d3194a))) (q (q (w 0x2cd415f89cf05a6 0x20b43d988630e02 0x1a9c43488670a1a 0x2cd643785cf0a22) (w 0x74c5f685690579 0x245c2ee87f90aee 0x14342cd85b904d2 0x97443785cf10ce)) (q (w 0x2ebc2a98cd499f3 0x16bc0b085b7050a 0x9744718cf910da 0x23c44e988cb0412) (w 0x2cd432786510ca6 0x14343d98863047a 0x1444353862910d2 0x204c437886b0b9e)))) (q (q (q (w 0x15bc5f68c628413 0x15441e4865e8c53 0x17842ca85970b82 0x296431485770bba) (w 0x194432a88d913a6 0x1f744bd86298c9e 0x218c41588130412 0x1a9443488670a1a)) (q (w 0x21bc43585cf0a22 0x23344e785d28413 0x6e429e8bd10a8a 0x2fb40fe8213047e) (w 0x219c28688650ade 0x193c46c886f0b9e 0x1f7455f86531196 0x1434434820901c6))) (q (q (w 0x2afe32889d3105a 0x6e429e854511e5 0x1fe44e7825d0546 0x16dc66d86430b5e) (w 0x173c43388631056 0x21ac286820910de 0xa8e32789b5157e 0x31cc122821b17f5)) (q (w 0x1d042fa8a57044a 0xb444e782d3059a 0x1ecc4328863057e 0x1a9c43488670a1a) (w 0xc7c43785cf0a22 0x2fb2104c2090546 0x6c463942a38aee 0x2fc173827f03fa))))) (q (q (q (q (w 0x9fe2d785ad04ba 0x17d60eb80f30575 0xf2422585b917d5 0x2c042ee8595070e) (w 0x20ac4358579160e 0x19444e985cf10c6 0x824437865514b2 0x6ac46642098646)) (q (w 0xe1e0e98bd10582 0xe1c4b581d305c1 0x826104887085c3 0xe1e29e831d17a1) (w 0x151464882a30b29 0x14f415d82b50056 0x15c3da42a38a86 0x2f440fc82a28897))) (q (q (w 0xb843ee42a38a7a 0x14344328431061e 0xc2c40985cf10ce 0x9c64842098412) (w 0xc741608ca5056a 0x150c5e881f503f2 0x245a0fac96b03a6 0xaf415a8569133e)) (q (w 0xb9c299825d0372 0x82447888bd11c6 0x26942b781fd17da 0x21bc0fa88670a8e) (w 0xb8641680e31026 0x114c2ca8cdb0f59 0x219c2a382e10aee 0xb86437882d03ea)))) (q (q (q (w 0xe6c26884c710c1 0x2e9c4e4841b096a 0x298453a89d3198a 0x336c36486cb17c6) (w 0x15e4667859510da 0x151c10482e110d2 0x21bc41681f510ce 0x9fc66d42e190e2)) (q (w 0x97a13fc8130b6e 0x112428c856f03fa 0x17542a885530aee 0x9fc2e985dd0bbe) (w 0x194c47889d31196 0x204c18f864f0ca2 0x20b43d9882b01c6 0x2bca12fc86f0ff2))) (q (q (w 0xf1c2e083e50aa2 0x2c1c2ca80470962 0x2e9c2b08b010bba 0x298447189d314b2) (w 0xc7c32786510caa 0x97c43480478af2 0x21bc10488631056 0x97e17089cf10e2)) (q (w 0x174c2eb83831415 0x219c2a38615037a 0x19544658a590546 0x1ecc415831f0ca6) (w 0x6e44378209105a 0xaec573874084ff 0x9fc15f82d3056a 0x2fb40fe823f0372)))))) (q (q (q (q (q (w 0x21bc41685770ade 0x68a13fc8bd11b2 0x274c17289550c52 0x195452c89570ca2) (w 0xd64636844a85c3 0x89411b82e11026 0x7f42ba856f18e6 0xa8c0dc81d7047e)) (q (w 0x195452c8cb710ce 0x20b43d988631056 0x9fc191886f0fba 0x177213fc7dd11b2) (w 0x9fc48e42a38b9a 0x2cb4639427f84be 0x2f0429e81ab0372 0x16641c28a0a85c3))) (q (q (w 0xb842a285d30bae 0x8fc0e181bb10ce 0x20ac2bb856f03fa 0x232c3fc87dd0f66) (w 0xc7632a8a590ca6 0x1654433854505c1 0x195452c831d196e 0x259446c831f0fba)) (q (w 0x21a413f886f139e 0x261c2ee427f84be 0x2f0c40986430af2 0xb86437820914c2) (w 0x16542bc82a3008d 0x21bc17086c90de6 0x1f7410488631056 0x97e13f857904be)))) (q (q (q (w 0x20ac43789cf008d 0x97c13f820910c6 0x70c299425f90e2 0x318213fc8670a8e) (w 0x68413b8bd5016a 0xa8e490808d010e 0x17742e984471315 0x274c4658abd05c3)) (q (w 0xafc18f86510ca6 0x168412e8265056a 0x74c4368cdb0b3e 0x8243d9882b0a2e) (w 0x2e3c4c4431d90e2 0x100c1f3884d18aa 0x18542fc838386a6 0x238c18e88670a8e))) (q (q (w 0x21bc53a88bd0412 0x106c12e8ba4863b 0x167c2d089ab16be 0x74c4368cdb0546) (w 0x26aa1e3c2090a2e 0x2d74151892102ee 0x9e42998c610372 0xf1c433851b0a8e)) (q (w 0x29d445e820911c6 0x21a418e881310de 0xb842ef42a38fba 0x194432989d31196) (w 0x167c2d08261063e 0x1ecc415886d19b6 0x1f32170c8710412 0x219c2a386150706))))) (q (q (q (q (w 0x82447182e10a2e 0x273c4378a75117a 0x1f7415187f904be 0xcf2151c86904be) (w 0x1a0c2cc884d080e 0x2184211898b1206 0x160426884af088e 0x274c52c85dd0bbe)) (q (w 0x218c41586510caa 0x25ec170c41b0f66 0x167c2d080ab04ca 0x29d4104886d19b6) (w 0x99643888e310de 0xd8c2e884490bbd 0x16041c083e71416 0x232c52c8cb70b32))) (q (q (w 0x1944329865513a6 0x151c3d988631056 0x6f44bd831d90de 0x151c30a85330036) (w 0x824132851710ce 0x238c4378871117a 0x12bc2238af084cb 0x2ce059826a867b)) (q (w 0x15442c0833d1579 0x274c05585990b2e 0x9ae32a8a590ca2 0xe1416682d10a31) (w 0x17442e98595088a 0x176c1e4833c86c7 0x9ac1b185510b22 0x19544e988cb14b2)))) (q (q (q (w 0x9ae05586510ca6 0x3bc0d086991311 0xadc3a081d701d2 0x21bc15f82d3056a) (w 0x106c12e826b063e 0x146c66d859f0b42 0x1ecc431882b10da 0x21c4409886f0412)) (q (w 0x2eac18e86c481d3 0x14cc00d81b9037a 0x145c43385470c2a 0x21bc132881301d2) (w 0x29d445e820911c6 0xb8418f401b90e2 0x167c2d080ab04c2 0x21c4104886d19b6))) (q (q (w 0x145c13f40ab90de 0x238c43789cf0156 0x1fe453a88bd0412 0x21a4151825f0036) (w 0x218c41580468037 0x26aa023c86f0412 0xad40778c91010e 0x32940e98a390046)) (q (w 0x6840a689888157 0x249c52b82ff01de 0x1f745e1881304f2 0xb4c3a080ab0bea) (w 0x7f402382bf139e 0x15e4471856110de 0x11b45308209105a 0x97c00d855b0d8e)))))))) (q (q (q (q (q (q (w 0x6e435891d10e2 0x124a023c13716ad 0xee41fe40ab8772 0xb4c60e874081d3) (w 0x6c2188311057e 0x15a40e88b5c84bf 0x31840a081450f6a 0xc44185881304f2)) (q (w 0x6c18787dd0862 0x15a45ea87b484cb 0x28e428a808904d7 0x85c218831103a6) (w 0xc3c3ee830b1026 0x146c071427f8036 0x204c416826504fe 0x6c18787dd0616))) (q (q (w 0x2c9c10a878881c7 0x2d745d580ef0ad2 0x204c49986c703a6 0x1f7421883110616) (w 0x3072132c01b061e 0x97c4c8427f819a 0x7d413a886704ba 0x15e4436846d19b6)) (q (w 0x21a4435886f04ca 0xc3c21887dd01c6 0x6e00d8209105a 0x3122071c2490731) (w 0x72456d82530106 0x97e0668b268413 0x1d9200dc01b10e1 0xedc4c44125824a)))) (q (q (q (w 0x29ec2ee42659356 0xa8e2018ca284eb 0x10ea170c12302fd 0x99a18ec5b5129a) (w 0x2442133c9d3143a 0x137c56b431f881e 0x145c55343638696 0x7040dd80c68703)) (q (w 0xada101c1ff0406 0x8d42b84383933e 0x81417343858456 0xb0420b8c90878f) (w 0xf260e98ca5056a 0x2f821f3c50f0b49 0x248c11f442383f2 0xa4414b82b4847f))) (q (q (w 0x269c2168902888b 0x112e0398924888f 0x114e3b985b90eed 0x12c617d87bd05fd) (w 0x11ea25acc330b45 0x94a2b0c32b065e 0xb5439b4591811a 0xc3c39a42d59562)) (q (w 0x168e16781a28b43 0x17360db800d12f1 0x173e2b683351809 0xf4a2faca4f111d) (w 0x66c15a43d3911e 0x18a61878a4a8bf3 0xaea163c1cf058d 0x90c19281b9057e))))) (q (q (q (q (w 0x1a0e0fe89248c87 0x1a6619c83330a75 0x54e001800502a5 0x5b22fcc19f0bf1) (w 0x31aa0b6c32b065a 0x182409946a78aee 0xd6c29b45ed8bda 0x1b16187891e8c13)) (q (w 0x1b2e42b857910b1 0x1e863d082c51999 0x1a723d9c30f142d 0x4600680070022) (w 0x21cc3db882f132d 0x218628b8a6e8f7b 0x1b5e1ad850f0dad 0x67a431c2370add))) (q (q (w 0x8ac2e6486584f6 0x207c68688228457 0x24ac3ca48719036 0x204a439c7810f36) (w 0x22340084125824a 0x23ac1188a628023 0x213c039871e919b 0x1b2c42f48f38486)) (q (w 0x245e1558bd09223 0x247642f86cb0bc1 0x11da491c3b7180d 0xb464e49279596) (w 0x30ba499c2bb091a 0x199407e8a2f0342 0x25561d48bb106e2 0x1d824abcc2f0915)))) (q (q (q (w 0x6823b0cb4b004a 0x255a4b2c0fd020a 0x266a4abc37119a2 0x7ec3328b910156) (w 0x33445ff8c2f1212 0x2ae5e8852f06e2 0x25e65e281d704e5 0x32fa4abc52f12ad)) (q (w 0x261e3dd8bc5005a 0x14ea163c1ad058d 0x1d8415e49918a52 0x265e52f85708ec3) (w 0x269631280071695 0x340db80071a0d 0x2c2c19a8912836f 0x245c4cf49cf86e2))) (q (q (w 0x25562198954922f 0x1c94393857918d5 0x342c02f4a178e5a 0x952517c8a91142) (w 0x16e458a42558af2 0x226444f889b112e 0xcd41dc85f894af 0x21419985f894df)) (q (w 0x29ee53783fd07f2 0x23324ecc13713b1 0x14ac4a5862500ae 0x73c2fc8bed1596) (w 0xadc15d826f03ae 0x189628b89390206 0x32ea466c085181d 0x75c6734abf80ee)))))) (q (q (q (q (q (w 0x1dc60b4ad78bf2 0x2b9e07f860080ef 0x14fa48bc517122d 0x30b45264af18b56) (w 0x30f2579c04f012a 0xc2c4724b158286 0x1a844c9869d0a8e 0x2f406748e58cde)) (q (w 0x118c45d89791856 0x5f2067c1030912 0x25e6081817915e6 0x2b7a394ca3f0e51) (w 0x7404d43d187a2 0x26e0818cec803b 0x1962322c1770c89 0x3bc39e465981e2))) (q (q (w 0xbae18582ea8e7b 0x334a173c30b05cd 0x118c1af4a3f801e 0x2b7e2778c5686bf) (w 0x230a023c183008d 0x9b44834183816e 0xba600282e89187 0xc5218fc341063d)) (q (w 0xc3c19243158616 0x2bce14b8b76920f 0x161a495c30b1255 0xcbc19e45878a4a) (w 0x80e0cb8202867b 0x31a18cc3190c81 0x1e443940c7832e 0x190618589ba832f)))) (q (q (q (w 0x28fa322c0b50c89 0xc2c37b48738026 0xba600982e88def 0xf1a4ddc4eb19e5) (w 0x13a418343c78616 0x13a61878ad4860f 0x67251fc05319c5 0x237a56ac0ff01f2)) (q (w 0x2cb642c885502be 0x28be4558a2f1131 0x10f4228834b1725 0x32d41af4b3599d2) (w 0x2d5e08181730292 0x2dde4b680271851 0x13c57c82d71499 0x2be6081817902fa))) (q (q (w 0x33ba5c9c00b147d 0x16d426584c704f6 0x1c5c2048810974b 0x45e08b8812975f) (w 0x2f8640a84d70eb9 0x20aa5f1c4091255 0x4bc56145618ac2 0x21a424b8748825f)) (q (w 0x2fae13b819e9587 0x2fee61085b91931 0x1d1a000c0010c69 0xf2231ac867092e) (w 0x11da1e4c1d31482 0x103432f4477810e 0x1fac32d87e6980b 0x1fa43f687ef0fca))))) (q (q (q (q (w 0x174c08885d08cb7 0x1b3430188cb0132 0x2662048ba10da6 0x31240e8808306bd) (w 0x26c04b82770576 0x44623188730206 0x34042e985471535 0x102c60246038022)) (q (w 0x305e21984ca980b 0x32e44ab81ef0155 0x10240cb40ab97fe 0x1c43c9870f0f0e) (w 0x1e2c26b812e832f 0x4be3c087930ea6 0x13c00280e712d9 0x14e458985b281cf))) (q (q (w 0x82c608827b091a 0x13c0738273086e 0x118c081817902fa 0xe5c57882bc83df) (w 0x2ab40eb83770a73 0x4dc0be827312da 0x40c57c8bad02f2 0x7be57c81ef08c6)) (q (w 0x1e12387c4d7109d 0x1d4e2198ba51236 0xa323c3c1d10471 0x9dc1ce4957818a) (w 0x25b604b8af8873b 0x5ea578c20d0b99 0x265c6074b138472 0x67463949978776)))) (q (q (q (w 0x27e607e89f8974b 0x1ccc607c2d3013d 0x133260ec66f0d3a 0x2f52614c3b9028e) (w 0x230c0b04c3381f2 0x230e13c8bbd0d8e 0x315e13c8b4916b9 0x2d2a461c1451185)) (q (w 0x297a631c27701fa 0x93c2b883fd046a 0x8d610c83bb010e 0x18f252fc30f0fd1) (w 0x16e428783530836 0x20ec28c4c6d8a8e 0x1c245594c998f86 0x2fc5e24cb5876e))) (w 0x2d245ea4cb7857a 0xb4984ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,98967590600816),(10,657604719695413264),(13,1753174),(14,114910240563337),(15,109962371203209),(16,1094503917570736158),(24,14630510679),(26,386577386038278509654456906192164514570246),(28,720663362090942603),(29,7711639835105849180297),(32,1058466322915647630),(34,113813010899089),(35,87421711687819),(38,12685099164),(45,8744666513181148037259),(46,10478165015062468829203),(47,13651113095330943262770),(53,4464621029226829242393),(54,113810259271819),(55,100949106390483070995275783),(56,927828394320977935),(59,914318695957930123),(60,10603716638),(63,12215115830),(64,34760011924705551143452694),(72,62871780463815627174445190),(75,118209916428351),(76,299616552525263429223646896142),(77,968374537145278527),(78,3505147113873774821390),(79,4464621029226359226415),(80,7969714099905612644415),(81,1697914241036107814),(83,1445724207446843472),(85,1089998118585032911),(86,544757696257681158551681302668),(87,121508115734677),(89,2028384577732141402395546015252498),(97,1099011914909573335),(99,2028404386284037923462673126735878),(102,12416393279),(103,40213832643967232288309710283034722442),(108,112163609231406),(112,133604085973038),(113,463042471506879024606345216063),(114,8966185102140568354862),(115,73450176479295720471519367),(116,986402681496125579),(131,65289927304997658451706002),(133,73450914479689449346547758),(136,7932942225442484772927),(137,936862535503962251),(138,129207784546474),(139,963872585039945786),(140,102816753819818),(141,227808473316528056540720521230),(143,1697891147533598758),(146,7896044218846057586715),(147,24763949112),(149,927837191353647150),(151,4746623645332499790841330591457310),(169,981886983952621703),(173,927821796849270862),(175,1089984367642452046),(176,133605830852786),(177,2089323418942223355135155673251865),(181,423372451913875478),(182,2914887338908084027406),(183,810743601982406719),(193,103366643605651),(200,80273610948643),(201,196819561537571),(202,6899906536318566621334),(203,579418204928168565388786130974),(204,194621209395299),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(219,1026919682631073959),(227,1058466323251216591),(236,819750800968704134),(237,60154260313955814260865013033078472780),(238,579425458483194356600140841094),(243,15532626915213766344712),(244,3959767066),(246,133056142303399),(247,73450766905726962924519583),(249,36574175471422335722242073),(250,1040455771757142191),(253,15638077608),(256,5608467799828595417175),(257,247607957310063223079140941863),(260,58639654547863897290039442),(261,824250002012627091),(263,117112015798416),(270,837765199746654346),(271,1053944579064430763),(272,1053937981860438154),(273,1053944579802652841),(277,1026919682966642856),(282,129206509232267),(284,8080547694432385982598),(285,584376614251204040031361687691),(287,34088014921766),(290,69823878640316744065187990),(298,73148645725928042867335277),(299,11879694480),(300,121506706440334),(303,12416557119),(305,56524034363536096271450254),(306,1058463573800632415),(307,1032515441575152629865475956762),(309,529894860848465757507018604630),(313,6752183951195412414550),(314,563013732343988280),(318,8965991420966902775942),(319,824256599015235647),(320,1089975025887764626),(321,1089973376486105234),(324,1026942224498704541),(326,15385107005820423782420),(330,4612208499213330038866),(332,8412683686994054316182),(334,563012083009585214),(336,1670904189352304732),(337,941321049181347899),(352,96768768655499),(355,8929264565456276480169),(362,12215058489),(363,101167351849095),(365,68916704768357243050016915),(367,986391685037899935),(368,87421241901083),(371,172627285393450),(372,1099011909875818634),(373,172627285327898),(374,7158129430352400441490),(377,71032878391039350506381512),(386,7933036814229268979851),(387,34760233285634986286137366),(392,1294399),(393,129207314784410),(394,481917598875992078),(395,896303747357065351),(396,31435871654542306642878486),(397,1000293335139089261252850286626),(398,8966135553199758000274),(399,1035948325181448397),(413,7600896314770914394139),(414,247616723276773655335487995922),(417,1990851),(426,87421711761558),(427,7302553858654636807934968194465862),(428,1058470169796755610),(431,7932942225441410891910),(432,74055081818198237516447800),(433,1089991520709894349),(439,38884584370724171464149310769110007942),(444,842274297670262931),(445,1035941177416278150),(446,69521130771167260737863874),(448,1094503917571088550),(449,1094498966547349654),(450,129206173704365),(451,1040455770481934478),(454,19109822912278910582534009236425588762),(455,463042471359269041020626583615),(456,1094495120404390089),(458,563009333223710776),(459,15638143161),(460,463042471359269038271310643263),(462,968376736571383955),(465,1022417731398590602),(466,1040445324181889159),(467,8929282601847367581903),(468,1040449725516931207),(474,37783396492986990253768733),(479,981897982156300426),(480,1053955576194228362),(481,121506236194840),(483,1414189110826254383),(484,1040432681274704047),(488,128657693171867),(489,1089970077414260850),(490,52896666536813259746492494),(495,58639839069350577686372486),(499,13651108587333000773682),(501,4612194984015260221469),(522,1026937277300359313),(523,96768768532615),(529,1040455771153162409),(530,1089990964712218714),(536,117659958689855),(541,981902380739747986),(542,1089988771796639890),(543,1089990970819895442),(544,1089990970954113170),(546,103916131229862),(547,601709891897303383005116096706),(549,43433863757841),(553,1089956879851757596),(554,4612231017210124419128),(555,62129387069520),(557,118211393167510),(560,8412710713540292042946),(563,480377259350914093897645138054),(566,16242262243),(568,309521584070567438007627341874),(571,8671005660219421614219),(575,119861331779735),(585,116009685147786),(591,68916704736828746720600217),(594,571990564581816351695794421894),(600,842272098311438490),(601,4612231017210124419097),(602,522480784197009458),(625,851283146058317978),(627,121510666248348),(628,4464621031976144928815),(634,14462675245236683915294),(648,194620672491619),(649,194621209362531),(650,1058442130840871051),(652,2535581007851665260734022372622370),(653,16242229475),(654,133055739748507),(656,125903880405126),(668,4929197527577516890613366943694998),(678,299616552525281457371286798416),(679,13208413748962376736809),(682,13282160193960348811304),(683,3514715),(684,15638003880),(688,1540348726613663766),(691,581901340111435754874072531138),(692,824246153117778006),(703,986391134678106271),(706,788217906391621767),(707,277331515939597768003812868140),(709,15906717900),(710,15906717868),(711,15906472108),(712,932341341542989959),(720,95667712679960),(721,122105197386626057571155993),(723,118209178165311),(724,1026942225639629000),(733,8412710711340798935190),(739,1026942225236975816),(740,16443408564),(742,1026919682631098536),(743,71335294353922738880110792),(753,990912328102273183),(755,28991799358),(756,121509927706763),(757,8486466158039661658246),(758,1338782645162543749576811622776838),(759,120410080534675),(760,14942159955973048975366),(761,15089733908562725388294),(762,15369650290),(763,427872754617073686),(764,7158165463545855164550),(765,3022943),(766,1914091971287834641),(767,114363102478471),(768,720663361621205127),(769,931004058041005668197806841912),(770,986376289995923603),(771,8412526042313250930856),(772,13208332681419566997542),(773,3350811),(774,3514653),(775,3547421),(776,3514711),(777,846779545692659851),(778,13208413754460270772294),(779,427874403951722522),(780,3547423),(781,1058470170803388525),(782,3187043),(783,932341341542989963),(784,824246703410495623),(785,133602676686911),(786,601709892007961315703663288479),(787,3219795),(788,783706608773414975),(789,427872754080202766),(790,1089950282781990928),(791,12618090910408166268950),(792,3547439),(793,968374537145409671),(794,8486466127797655748697),(795,199569749999724),(796,14647165200672710262850),(797,279253966913945622),(798,35063091988392191936053318),(799,28454928443),(800,94909679945352030904270907),(801,96725208226832053887688718),(802,85222285762590),(803,118208171548814),(805,1090000867430719627),(806,80273610948675),(812,968361341193633816),(813,1089999768120573998),(814,4464621029225822404664),(815,14942313105852063088706),(816,80273610948709),(817,711649014735487006),(818,1040450275608510671),(819,15052993570294320398402),(820,1612398074985767010),(821,8929206035155875651785),(823,1035908187906162790),(824,1825610005947136739023415943446534),(825,3023183),(828,309521584070648513799190675530),(829,3514703),(830,2744376),(831,3187027),(832,1089951383434608754),(833,11476000782),(834,16443408569),(836,3547447),(838,7674777867757640859783),(840,8523364137141049614495),(841,1026940026280878283),(844,15571148995),(846,80273610948720),(847,702641815480746012),(848,80273610948728),(849,1053922586415644778),(851,1657454963121332327),(852,932332543839166510),(854,8633913992245169733770),(855,114363101438023),(859,8080457618041523453998),(860,1089990971021205705),(861,3416427),(863,264948790558054204299589271594),(866,770095),(867,15705358563),(869,1053955570891857998),(871,824256049930616982),(872,1058470171944542412),(874,1860050425496748114),(875,284758551601733291994249576486),(876,3449203),(880,64685206127272410331078795),(883,544999332492328985),(884,1040432681274720431),(887,119307683152014),(888,7158183480144327598234),(890,914318695958003851),(891,11437499272096421175318),(895,63174011941252126548869255),(896,21475319864),(897,1396182408629731366),(898,7895904597365226438751),(899,309519165923775802721425834063),(900,129207784677578),(901,4612231017210325745693),(903,8043708226386321326109),(904,15975159621799385645078),(906,7932924197847889485967),(908,990912328303329419),(910,963883579619401744),(916,8929151952371149299727),(921,684627416971264024),(926,824246153117777944),(937,601707171482145320620877136028),(939,824256598411174023),(941,102816485294234),(944,569521334776025257751789027478),(957,8634067138824709456076),(962,133605831114962),(963,66195846784856496905904283),(964,8375664084311025746090),(966,103367622207080622914215958),(974,127558852591655),(975,8412710711340798976150),(976,819754099772031033),(977,819735405792378934),(979,58639469985834371799629882),(980,13651153631026661310546),(981,14056963983500848717912),(982,202868284883052),(984,8929278060856559296542),(985,3154427918),(986,963850593868234838),(988,981864992377716826),(989,1035943925054292115),(990,539769061058762446553242501160),(992,120960977158227),(994,8633918497494601515146),(995,1053958323832209555),(996,127006881423399),(998,508963937866727480),(1000,80273610948732),(1018,8966104026349072146571),(1022,1099011913835307155),(1024,126456051843135),(1049,284757342233196325944452268046),(1072,73450951463264433928257740),(1073,1058470169930997930),(1074,8965991418767879520390),(1080,13872987473606244515896),(1081,107214665932886),(1114,1094495120471548102),(1115,196819561537603),(1116,1053941280395296874),(1117,8929264565456209174663),(1118,3383655),(1119,3837386691973436866598),(1120,1094503917571113162),(1121,8966153550553756721291),(1122,1616858794464968760),(1123,3547457),(1124,24092590136),(1125,3449209),(1126,1058460275534192779),(1127,544999333566070840),(1128,544999333566070839),(1129,3088753),(1130,4464634545523873415224),(1131,1094503917638443206),(1132,3383599),(1133,12215238719),(1134,4612194984015528943645),(1135,13872496542763753201752),(1136,423372451913842702),(1137,27716730942),(1138,569508638508957846655575195704),(1139,3088695),(1140,34760122474550209836146710),(1141,1094503917571096746),(1142,7969961801734012715143),(1143,36574286196931022469922886),(1144,3383611),(1145,747781677786245809525953519654),(1146,544999332492329016),(1147,3481959),(1148,8412701700842472407194),(1149,69521204589670402503540930),(1150,3039579),(1151,265743167494897702),(1152,21475287065),(1153,1058466873409683663),(1154,36574286156398625823326246),(1155,21475295279),(1156,1040456873416392902),(1157,1094495670428688586),(1158,972895730972352647),(1159,4169450606595873783822),(1160,128656685768782),(1161,68916778559838786648817806),(1162,8412692696942356586638),(1163,8966176092741283799208),(1164,73450766883216111613165715),(1165,133605831188693),(1166,1711496515086417998),(1167,770110),(1168,1058448728514674830),(1169,71032730817082911062605962),(1170,3154460686),(1171,8671005666816961405067),(1172,1094495120404078731),(1173,37783101309046964621795342),(1174,1094478076094898346),(1175,981886983818403975),(1176,87971601735822),(1177,69521167673662056447795350),(1178,8634062628074900676755),(1179,4612231017761222754360),(1180,1094475876803010707),(1181,932333094467477639),(1182,12483739711),(1183,990912328638914707),(1184,1040440377856114857),(1185,12483674175),(1186,8043712770668483002454),(1187,32342381650910976496230442),(1188,87421241925774),(1189,968374535870169230),(1190,133605831123122),(1191,284757342233196325944452268058),(1192,936862535705477259),(1193,70730683825120790760251596),(1194,73450766964291902170063031),(1195,126034796591680911625658393),(1196,118211527385238),(1197,3023207),(1198,34156139369264188121284678),(1199,207265526022248),(1200,4464621031976212299832),(1201,37783396483988588098945080),(1202,1022435325195247754),(1203,6308741176),(1204,2629947),(1205,1044962122311065775),(1206,968374535937318975),(1207,932341340871843994),(1208,968361341327933576),(1209,1058448728715903115),(1210,5866722219609308495918),(1211,119858981978175),(1212,571993284664942018605995917446),(1213,2621499),(1214,27808651550416138681237526),(1215,3481935),(1216,1089992620489990290),(1217,66801232180508277658476742),(1218,3121473),(1219,599232500034174211926862971030),(1220,119861130018911),(1221,2535600816102142132265419658395682),(1222,3383643),(1223,95668317429823),(1224,127008962789574),(1225,837749804301860922),(1226,8634058125577939419334),(1227,8670902054335764611211),(1228,8412710713539755106498),(1229,1040449725382910154),(1230,1058449279075868826),(1231,133605830893746),(1232,4612231017210393067576),(1233,71032730812578761746538634),(1234,569521333595312034896233693334),(1235,1026937277300465858),(1236,117658348388447),(1237,117661569892447),(1238,69520872336584250657857686),(1239,64080595611984007657504902),(1240,1657439569421631592),(1241,14765744323),(1242,3383607),(1243,972895731106177177),(1244,684599373853933590),(1245,12765628834750780792858),(1246,3449175),(1247,3383639),(1248,3088727),(1249,8486430115490425069607),(1250,932356186829086859),(1251,8486322025257252274310),(1252,114852565094406983399596124),(1253,2454451367624075750038007896727566),(1254,990912328639324365),(1255,69823878775441777262977166),(1256,1040432131183337622),(1257,3416445),(1258,52230762151962),(1259,932341340804694166),(1260,932333094467510411),(1261,932347937941610635),(1262,932341891634380959),(1263,14315123807345938333762),(1264,3407934),(1265,1094492920239800467),(1266,981870484633411611),(1267,788217906391629963),(1268,8523413693231168536710),(1269,842261101920067731),(1270,133606032556210),(1271,16309330098),(1272,492728548786953075409384194062),(1273,842270997189091467),(1274,3506238),(1275,986391133402873998),(1276,986407080079843475),(1277,716150965162065966),(1278,1860050425496617010),(1279,842260551895662682),(1280,788217356300238987),(1281,842269348257251467),(1282,14430003350),(1283,3547192),(1284,819754099772031039),(1285,2535600817311215543840439949131810),(1286,1058470170803527855),(1287,1062978718233223343),(1288,118761685926023),(1289,3984978645767281827866),(1290,30239120105494),(1291,13577857559735992901648),(1292,986406526632845459),(1293,3383631),(1294,3416411),(1295,2842967),(1296,34760011924706101771681818),(1297,1040449725516660871),(1298,8929206035155875692742),(1299,2941271),(1300,963865988372881454),(1301,1035945575462789254),(1302,125908443971679),(1303,13651680614313188261938),(1304,927837191353917486),(1305,990912328639307915),(1306,68916926151810173283926151),(1307,117660831694943),(1308,1040432130981970062),(1309,6752292044734167334958),(1310,8929260079443331440723),(1311,599229175598796675348692066443),(1312,15503745190),(1313,119857371611231),(1314,13208413754460270542886),(1315,113260301844575),(1316,117658348355679),(1317,783706608773414958),(1318,7932924192900087103622),(1319,16309330130),(1320,932347939015483531),(1321,1035923583082487942),(1322,599233709292125307270466224332),(1323,14020615495787379368038),(1324,3481969),(1325,8412701705241055789210),(1326,129206173802669),(1327,11677859903),(1328,3383659),(1329,1094504467595583690),(1330,309521583996834513706558292024),(1331,1040445877024571527),(1332,916177787583101432530488442964),(1333,25300820024),(1334,3800457151938784780302),(1335,66196326490279354777616518),(1336,199568944627816),(1337,21475614776),(1338,3383667),(1339,3039553),(1340,118761685803158),(1341,542280608987397330586077118598),(1342,563013731270246456),(1343,1022640630961644136171813126228),(1344,4612172466017593425994),(1345,11437499272096421175334),(1346,68916852360328079795093698),(1347,113260301639771),(1348,118207567044679),(1349,102816753819802),(1350,3121529),(1351,37783396497499936804012088),(1352,986391133470056590),(1353,1058466873409224843),(1354,1094503917638443174),(1355,13872496542212319518776),(1356,86869271273502),(1357,1035926881885814886),(1358,3088755),(1359,833262149740863630),(1360,1058466873409495179),(1361,1035927977906790439),(1362,114359947468889),(1363,127008761258150),(1364,13651153631026661179442),(1365,427889797047304217),(1366,1040450275608019079),(1367,8929066404873044705419),(1368,10201014327),(1369,120960977551507),(1370,68916704772860842610278535),(1371,7158129430351393734795),(1372,130870463152294965243363354),(1373,208923115102300),(1374,1711436585998639196),(1375,986376289995858059),(1376,87421509361679),(1377,8634040080387332194393),(1378,932333094467453063),(1379,129207784136843),(1380,1058466322848465038),(1381,129207784038539),(1382,309521584070567438007828676663),(1383,175929981124663),(1384,13872496541113814548536),(1385,87421711761550),(1386,7158160953350030549130),(1387,69822624248208381566926986),(1388,4243179011357148635162),(1389,101716571013289),(1390,3473470),(1391,12322888959833724805134),(1392,950347492976967827),(1393,990912328639144083),(1394,3481963),(1395,824246703410520199),(1396,103915594293390),(1397,96218677321870),(1398,233662126628944),(1399,14698438810),(1400,8412557569709665771688),(1401,103916131229846),(1402,12214829119),(1403,1090000317138518221),(1404,968375087236645023),(1405,1693481561116835896),(1406,8080615267668250017934),(1407,13872496536164938219545),(1408,1711436585461702748),(1409,113812742348942),(1410,1094495120404332698),(1411,1657393389933256784),(1412,3449191),(1413,1040449725315760270),(1414,8412710713539956375746),(1415,968376734960574611),(1416,73146875099735434166681735),(1417,66195846712790655993757830),(1418,986388934446801043),(1419,936862535503962271),(1420,936862535503896711),(1421,114909636640910),(1422,990912328638849171),(1423,1026940026482163906),(1424,968389382498336903),(1425,1670901989993283640),(1426,119307683184790),(1427,12416557208),(1428,37783396492985340583673906),(1429,8412683683694915371158),(1430,113647956303847989959131214),(1431,1026942225773822146),(1432,13872496542762007986201),(1433,7969961829225159319755),(1434,599233709255209296722970951818),(1435,6899884020519520125071),(1436,130300517253179),(1437,837756402579759239),(1438,932352335920947295),(1439,1058466322848276625),(1440,8080642281020750913695),(1441,932356186829086879),(1442,18777556488058129388781529378379333666),(1443,6862977020473640075402),(1444,69520134534379144305860742),(1445,8486326530506415587462),(1446,125908712800351),(1447,950360688727310483),(1448,119860592836703),(1449,8043708237934213775455),(1450,65894242622823140103864415),(1451,4908875494824631283617992176525458),(1452,981897980679020598),(1453,981897978665754648),(1454,1094477526070509718),(1455,119861130412127),(1456,125908444364895),(1457,7896134285344537362527),(1458,1094477526070542490),(1459,117661570195551),(1460,3023163),(1461,1053959974374162527),(1462,963883581632667694),(1463,117661569515615),(1464,1491007),(1465,788217356300238983),(1466,87971601793159),(1467,73148055835457595490033799),(1468,1711436585126027293),(1469,1058470170937868475),(1470,842269349196808334),(1471,87421510361227),(1472,134702859387036),(1473,932333094467453067),(1474,128107870232736),(1475,1094495120471548054),(1476,69521204589668203077222534),(1477,1094498968963555482),(1478,102815008759955),(1479,1058466322915647686),(1480,8929264583050610270409),(1481,73148092724462484783751307),(1482,120410617782426),(1483,1094498968359362743),(1484,1878069771674411100),(1485,127007620407335),(1486,70730278001252019864174786),(1487,986391685037965471),(1488,1657386792259280913),(1489,37782916783066031587999818),(1490,71032730704473676240208006),(1491,13356005721448725102666),(1492,1026940025743884441),(1493,1094477526137757862),(1494,824246703410618515),(1495,7600896307071447343162),(1496,1040449725517127830),(1497,114363102093451),(1498,1040450275608092807),(1499,972895730300870791),(1500,1099011914909311159),(1501,133604756594739),(1502,8966176068551893532811),(1503,7932973744041330139274),(1504,8560329705972183711912),(1505,109412398870107956040917039),(1506,8929061901822569136274),(1507,1094475325906346131),(1508,4464634545524142039128),(1509,71032730754029767500349595),(1510,129207314825421),(1511,118211594469465),(1512,127008760987814),(1513,1040450275608289415),(1514,842273746773524627),(1515,14295613486),(1516,932332544376094859),(1517,15237573616967099367498),(1518,1099011913835569335),(1519,463045192032726535539801505838),(1520,8043618171438351753274),(1521,309519165923708230582120095758),(1522,1094498968963268755),(1523,8966176092744169717970),(1524,8486331036855090659496),(1525,7158178974346951868550),(1526,129758144512139),(1527,6457076578413041500272),(1528,70126220951341723301773506),(1529,1040455772629418119),(1530,1094478076094898330),(1531,73450729886136926427529384),(1532,71636529436903901433528456),(1533,8929260026118024339561),(1534,936862535503929483),(1535,1044962122311327951),(1536,8486479672687237652682),(1537,1058466323519676623),(1538,122407908650548009959440401),(1539,8670987639222433071242),(1540,1058470171206344843),(1541,118761685672083),(1542,2454451367623817491130021256298518),(1543,4464621029226359152665),(1544,1094493471136735379),(1545,1058460275534569670),(1546,1094493471136465043),(1547,1094495670428688538),(1548,87421443293326),(1549,8634058129426297249993),(1550,569498362639491122309402132527),(1551,133604757094517),(1552,126452159619177),(1553,134156727894067),(1554,544759813907237043329574289551),(1555,990912328840200339),(1556,990912328437588107),(1557,1040450275608486035),(1558,1040449725315375251),(1559,1040456873416532166),(1560,824246703410593945),(1561,842273746773598355),(1562,522480785270915134),(1563,936862535436583047),(1564,8707921672960638042284),(1565,8966090515553747280019),(1566,824246703410593939),(1567,69520023853914703256535174),(1568,8966104026902922125513),(1569,783675269268750361),(1570,2974031),(1571,824246703410585742),(1572,58639691477383589835980938),(1573,58639654547857848767987850),(1574,96217938968721),(1575,963883580760727647),(1576,846779546028163211),(1577,102815008792718),(1578,936862535235526815),(1579,73450729886136376067539078),(1580,463036121841916483860019986446),(1581,118210788794518),(1582,1657386792527716369),(1583,6899902026121131114550),(1584,1058448728716075162),(1585,69521167570066619963170950),(1586,968361341395001479),(1587,1094495119531524243),(1588,3547195),(1589,1657391190910009447),(1590,522470845250187321020674564199),(1591,563012083009683536),(1592,1360178900847943694),(1593,129207784276138),(1594,4612194984015730278474),(1595,1670897591410032720),(1596,7969961822627082592394),(1597,7748560361343505580127),(1598,4612194984015327379512),(1599,563013732679901264),(1600,29058916408),(1601,12215115839),(1602,427872204525608982),(1603,4243179011357081280534),(1604,103915862720668),(1605,103915862761628),(1606,6899906535768877908119),(1607,73148055835488931839885447),(1608,873796744135131270),(1609,68916852324294334302339214),(1610,8966135548799832473746),(1611,8633913992245169840270),(1612,4746393366420488496021469271588904),(1613,7932924197847889428614),(1614,8486470663288824971398),(1615,1896081971361939512),(1616,1094498968963571893),(1617,563012083009585211),(1618,1040432681274695830),(1619,8080642289268698595479),(1620,7158124910807975280774),(1621,113812541137055),(1622,6789226075725204021383),(1623,8523413684433464967302),(1624,968361891486351495),(1625,968391031765778567),(1626,1058470171944542355),(1627,8929174493463661822102),(1628,1040455773166624934),(1630,6899888524119080394894),(1631,599232499111764944048062873734),(1632,8929206034604978520210),(1633,4464621029226829250585),(1634,13651113095330943262802),(1635,20771479616322353415997049023817383970),(1636,3800457151938784780310),(1637,37783396483988588098945049),(1640,125908511481958),(1643,599232499111764944048062873743),(1644,127008760782983),(1645,1089988765688963158),(1646,118210788769881),(1647,13355924648408021327914),(1648,73148092724475682144600210),(1649,599229175598864247485581377675),(1650,56524034363530048621887623),(1651,7158165463547197513866),(1652,8634062630277010899082),(1653,61359737529393626364297302),(1656,1040445877024710791),(1658,133605830336563),(1659,1094498968359288949),(1661,1094498966815842487),(1662,20106601897586539520666268628722851846),(1663,16242221173),(1664,1089970077414260853),(1665,124806650757288),(1666,8412557571359201657000),(1668,8929151952371149840465),(1669,133049028092016),(1671,8670843516337842946223),(1672,15772180667),(1673,1094495120471548039),(1675,68915671624569631903293594),(1676,896317493198766215),(1677,1094477526137757831),(1678,68915671629080378624761991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908857 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a2334c8bd0cd1 0x1a0c17f4cbb9956 0xbec13b819c8d07 0x4e434f42fb85fa) (w 0x15a45264ccd8282 0x9dc17f4ccf8286 0x14344824cd3842e 0x16d42db81b9057e)) (q (w 0x151c2d882bd056e 0xe161c2825a920b 0x275a66ac0831295 0x9ec5f24ced81f2) (w 0x33ce1db85ea99df 0x33e60a081450d41 0x2e220c0c1811861 0x2e2621f8347089e))) (q (q (w 0xf9a5fec05917f9 0xcd40cf43e7883e 0x334c10b82ff0aea 0x2e265c48c9c9a0f) (w 0x343613d87bb0b69 0xbec02c800b19c5 0xbea68acaef05be 0xef46714c5198a2)) (q (w 0x34860ba8c4a9a3f 0x2d3a68fc00b1a3d 0x1eec65f4b4f817e 0x15c02785ea9a47) (w 0x118c0a38cce9a4b 0x2ec05e85b4999f 0xb7c028894a9a4f 0x2c142f54d299a2a)))) (q (q (q (w 0x2042695c3b9010e 0x974696c4ef0c2e 0x34be15f82bd0036 0x2b9a698c42d134d) (w 0x6140be4ae78312 0xc0a881531a67 0x9741e34153800a 0x6e432782bd11e2)) (q (w 0x8142f2823f0646 0x1e4c2788868847f 0x2f0c2bc8a70878f 0x1e2c279884e90d3) (w 0x1d5c60c478b950e 0x1ac4ea873f04ba 0x13bc42e881110aa 0x2a1e07f801b16de))) (q (q (w 0x2b5a5e1cd2d0035 0x48c54381d71a5e 0x3fc00480050006 0x17c418d885e950f) (w 0x10c09481ff03be 0x23d45e1809d05c6 0x2db424b825d04de 0x1d8c15f82bd178a)) (q (w 0xb5c01280890e7e 0x5fc0c3818500d2 0x20443d78a8702f2 0x13bc42e8851104e) (w 0x5c00285e50036 0xc2416f404381fe 0x193c46c824103fa 0x2a2c5938b6d120e))))) (q (q (q (q (w 0x1a416b8089057e 0x5e40bf8187030a 0x3fc2f280430292 0x4a628480408087) (w 0x225c3a4806b1141 0x1ac39c41ff914a 0x208c40f881b0637 0x6c60c81ff047e)) (q (w 0x1fa2543c17f0292 0x1fb43f2873500d6 0x30640948a871787 0x10c045801b158a) (w 0xb4581412981fe 0x2d1c0f8825a950f 0xc0e88c4904a2 0x5245738009000a))) (q (q (w 0x34b607f808b02fe 0x2b1469683a50251 0x1d42021c0ff0086 0x7a2094c8b300d6) (w 0xc6c40f41e9840a 0x206a18dc1e91046 0x7fc5e1831b03d2 0x7fe223804083d3)) (q (w 0x15e46358b6905d5 0x324a18dc2051352 0x3cc39843a5876e 0x3ce278823f00d6) (w 0x2459d83a5078e 0x1e045148a49145a 0x13c43c889ab0f2a 0xd421d2c0430036)))) (q (q (q (w 0x2e2c18f89a7186e 0xf1c363831b0246 0x1e441d284e103fe 0x1e045248a2d0012) (w 0x6c27889ab0f2a 0x26a20ffc0431452 0x14342a283c710d2 0xdd42a185410042)) (q (w 0x26ac3ca81ff03ae 0x6c27887811452 0xdd428d40218086 0xc1db8ac9180e) (w 0x10c0798a4883ff 0xf1c27887910f2a 0x75c5f940f38086 0x840ff846d01e6))) (q (q (w 0x26ac00d84f10f02 0x240a010c0431452 0x2e3c60384fd0b56 0x81404e40f3876e) (w 0x1e0407983c7013b 0xaf412e801b09e2 0x940118027178a 0xc514802100d2)) (q (w 0x8602189ab000a 0x2b2412d802b0d9d 0x9445a386ad167e 0xc01081d1011a) (w 0x18f2010c0431356 0x2f24079c46508d2 0xc6e67d8d1a83ff 0x1e5c3d88a9903fd)))))) (q (q (q (q (q (w 0x1e442bc85470636 0x6c4d484f10f2a 0x841e38a490d8e 0x9e44a041ff8086) (w 0x299c23681fb074b 0x75c1ba85430a82 0x10c4d5802103fe 0x11b466c81fe888f)) (q (w 0x111c012802316ba 0x7e416b40218042 0xdd42a08ac903f6 0x10b4368851b03ae) (w 0x103c4cc89a71206 0x26ac01083b70bfe 0x860048043145a 0x30c021c49d0b91))) (q (q (w 0x7ee0108d131942 0x7fe1d58cd707f5 0x151c46f857912bd 0x223444a8cff088f) (w 0x2c7c44888851112 0x103c0ff4465891e 0x7ec004800508ca 0x4141b9848b0d8e)) (q (w 0x23435641ff8042 0x7fe00181ff03a2 0x1b3e3c784f310a5 0x284424584271569) (w 0x1cc2434c009163e 0x217a4a0c795181e 0x215c42c815f088e 0x2152223c94109e6)))) (q (q (q (w 0x111a4afc79109e6 0xb462d848b091e 0x4140028a31178a 0x7fc588895f148e) (w 0x7ec0108105000a 0x15742d241ff8d8e 0x258c4b082411162 0x1bb431885470bca)) (q (w 0x299e56886e314ea 0x299c4518aa9114d 0x299e56886e314ea 0x2c466858b23145d) (w 0x299c44d8b29113d 0x34c3384a679622 0x9040b48ba7040e 0x1b6c318861915ca))) (q (q (w 0x1e6428785a50dbe 0x22ac45288af0e9e 0x1f2c422889d1166 0xafc12e865b14ce) (w 0x48c03482d7057a 0xeac26683fb1632 0x11941e284df081e 0x12b400b80090bca)) (q (w 0x316c1f186c703f6 0x122c2478b210836 0x34e010810506e6 0x34c046850307fd) (w 0x8408283730916 0x291c2238a3081a7 0x2a6402f416992be 0x17a103c7970f26))))) (q (q (q (q (w 0x13cc42b885b02be 0x2b443718a75040e 0xaec12e82bf1622 0x128c0b481d10c66) (w 0x257c5238105091e 0x174c279815e80bf 0x194c53a88cb040e 0x291c2a389070c9e)) (q (w 0x1e54279885882d3 0x257c0b48a30840f 0x7c45784169840e 0x5a4120c25104a6) (w 0xaec12e826d057e 0x122c0168027057a 0x7fc06986cf00be 0x1b1c0fd8021020a))) (q (q (w 0x141426283fa80bf 0x22c562848b1296 0x8408283731642 0x2f140a4894a81a7) (w 0x41400281d10112 0x1466b86ee82d3 0x7fe0108169020a 0x111e0a48c6502fd)) (q (w 0x2f140ff802d0915 0x414002805f088e 0x17e36381fb0042 0x7ee39884f30e7d) (w 0x20920ffc6171041 0x7fc59486198c2e 0x1fac22a87ee83ff 0x10cc23685428ce3)))) (q (q (q (w 0x17c0eb83a906ee 0x293c434405f8042 0x15ca377c433179a 0x14ac367821d076e) (w 0xec45e547998366 0xc3cc88690626 0x41402f86ef0a36 0x1b4436747998042)) (q (w 0x269c2ff4a6790d2 0x16242b84af18012 0xadc68e82f50b13 0x1622588c34d020a) (w 0x123c4b042138426 0xaf417a8c728b13 0x47c2eb4b198426 0xafc08c848f03fa))) (q (q (w 0xb458889a50916 0x84c58c81b9039a 0x81c5238a310a8e 0xc4c1d88af112be) (w 0x1e64533834d0696 0x17c377851b0bca 0x45208cc021020a 0x7445338bc5042e)) (q (w 0x1bbc28d80050232 0x466010810500be 0x1b4c46386310c85 0x214c2a380731742) (w 0x1f8c442888d0e42 0x5a406985e51122 0x84082805f0dde 0x7fa08fc11915ce))))))) (q (q (q (q (q (q (w 0x2754411873905a6 0x90c039862c839b 0x23643388b2d0baa 0xc9432988cb0c9e) (w 0x1cc31541ff8bca 0x7fc395885d0fda 0x73412e82b7057e 0x316c24581b9091e)) (q (w 0x52420d8987178a 0x21a41898bcd0246 0x2b9c0698169023e 0x17c37780050232) (w 0xa0a069c021020a 0x6b40d582b9048a 0x12842948559072e 0x75c5e983770a82))) (q (q (w 0x41402f86ef01a6 0x175a010c0050042 0x22f4465853119fa 0x102c206864f0ca6) (w 0x17942a387cd14e6 0xc400d405f85a6 0x2ad208cc02101a7 0x2c7c508848b0852)) (q (w 0x13b43c8411f8012 0x13b43cd416990ee 0x303c3a141cd9102 0x3844a084ed10f6) (w 0xd1401081691486 0x122c2478c5b023e 0x7fe08c810506e6 0x122c0ff808d1229)))) (q (q (q (w 0x46408283731642 0x32cc0028b21087e 0x46408280210f16 0x1e3c2768874811b) (w 0x236010808d03ff 0x84e4a5831b02a5 0x46408280210116 0x840a9894a8637)) (q (w 0x22020a9c119020a 0x102e43d887912c6 0x215c42f896310b1 0x2152205c40b09d6) (w 0x102a206c87709d6 0x122c5ad848f05a6 0x414109802718b6 0x2345a886c70232))) (q (q (w 0x1b1c18d8021081a 0x146474213811a 0x1466b81528637 0x174a315c119020a) (w 0x285c2a38ba102be 0x29d44658a59145e 0x97432786530caa 0x2d6c15e82d3064a)) (q (w 0x252c60c817d16ae 0x10345a880050bca 0x8408c81050636 0x18ae046862b15ce) (w 0x1a321c00516ed 0x2c9c13682f5153e 0x54c3158c490c66 0x84c321894b1832))))) (q (q (q (q (w 0x8400480050006 0x1e0468119020a 0x22c18d8bb902a5 0x234003852d169a) (w 0x46408280210d8e 0xd2c1d68af0800f 0x21ec2758858811b 0x27c0168cdc8427)) (q (w 0x54c5ad8b5d05a6 0x2d4408c81051832 0x27a315c0210f16 0x9c15f848b091e) (w 0xd14070862b05ae 0x47c046821316a2 0x18ae0108119020a 0x7440448b5d02a5))) (q (q (w 0x2343c5840d0c56 0x4640828021023e 0x2240a9408d800e 0x2ee42768c390f1e) (w 0x14b40d9852b10ea 0x1c010808d0a4e 0x31ac2bb856e811b 0xbd4192865514b2)) (q (w 0x2d5c67382bd057e 0x84c4a5817d02a6 0x190c5a8878b081a 0x1c046851b0636) (w 0x2400280030bca 0x1e08c81050042 0x1092046c4eb0e3d 0x2aa20a9c15f09d6)))) (q (q (q (w 0x1c2c3b1442594ee 0x15041cb82b88c57 0x2b5a15cccb90b56 0xc15c878b0a72) (w 0xddc0eb81050012 0x845e9849d087e 0x46400383a9000a 0x25ec4b482e6800f)) (q (w 0x6c2788781040a 0x865d582b504ba 0x582082c2ad133d 0x8452982b1035a) (w 0x865148007020a 0x2f92082cd251a55 0x13c408286631922 0x28dc1e380210036))) (q (q (w 0x29ea010c6c7000e 0x25342d789a70d0a 0x3e459e86c7000e 0x17a426641198042) (w 0x4640cf81470772 0x8407c8b3d000e 0x21457e83fa8233 0x148451581470772)) (q (w 0x8407c81190692 0x2743c04021800e 0x6c2f584f100d2 0x9740cf83b91452) (w 0x1c62b8d0d1696 0x21941c1409d946e 0x28dc003809d020a 0x27601086c7078e)))))) (q (q (q (q (q (w 0x67c577812313a9 0x2f6208cc25d1326 0x4645a541ad828e 0x4660d6800718ae) (w 0x46415cc08f1975 0x1c010809d035a 0x2582010c6c719de 0x151c36582d3092e)) (q (w 0x217442a885f0e7e 0x2765b7801b09de 0x1c2b484ef02b5 0xb9e035885c8233) (w 0xe5e27788550e7e 0x85417f45398036 0x13bc0a3815a8bd7 0x27400d8c4f1862))) (q (q (w 0x26ac3638cef000e 0x191463340218042 0x6c36884f10342 0x1e0204ec007076e) (w 0x6c15f84f1072a 0x21426889a917d2 0x15c42bb858f0356 0x14426784cd0b56)) (q (w 0x21c6928bbd124e 0xedc0038cf3013a 0x2d2a04ec021063e 0x315c49181a104f6) (w 0x10e44824633800e 0x6843ca879104f6 0x6c3688a4909e2 0x1c6798633011e)))) (q (q (q (w 0x18ce04e8021063e 0x133c338c5ab1695 0x18cc0438d25124e 0x1c67983b7013a) (w 0xb9c42a409d8042 0x13341e1801b09de 0x3bc08c83bd028e 0x132a08cc9ab01f2)) (q (w 0x10e40a18c3d0a02 0x204459c885e85cf 0x6c2d584ef0ae6 0x2ef40288b4b09a2) (w 0x5fc50084cf099a 0xb9c5b183bd028e 0x2744d58b6f0232 0x1e12010c0070042))) (q (q (w 0xab453784c709ba 0x10cc2da8cef000e 0x67c26f8a32813b 0x1c04e8a050532) (w 0x10cc2da8cef149e 0x198c279815a813b 0x1d4c09f8b8a8233 0x4642198b970f0a)) (q (w 0x40c0038cef013a 0x10cc003809d193a 0x1e6c279885e813b 0x81c353857085cf) (w 0x22f4364836512be 0xd4c2868a470c2a 0xd94103895f1252 0xef426384dd06a2))))) (q (q (q (q (w 0x22d40038c110342 0x2f3458f84890206 0x293c04e83390d8e 0x1ee2010c0210866) (w 0x1e5204ec66309da 0x1df2319c87b09da 0xfe2377c7df09da 0x12742408753934e)) (q (w 0x1e3e02983fe8efb 0x11fe24e847f0f09 0x269c60489511329 0x1e6600784290906) (w 0x13b440a89e513a9 0x331a097c1cd025e 0x17442cc81bd059a 0x22dc52285dd0ba6))) (q (q (w 0x274c4658a590326 0x19443298655117a 0x151c2f283230c9e 0x187c0e686330dde) (w 0x1cc20dec78b17fa 0x2352166c74309da 0x6f42a382d30806 0x16dc1a984431486)) (q (w 0x16b424287850562 0x5a423f87990b6a 0x1c07e809d0f16 0x3dc16681ff0c66) (w 0x6f601080d30206 0x110e21484830ea5 0x290c16988c90c29 0x187e31981690bca)))) (q (q (q (w 0x1cc62a382d30f99 0x110c24283530c3d 0x143436383bb0efa 0x274007878b037a) (w 0xb340ff800701fa 0x84069810301ee 0x3c3c78442837b 0x3c21489a70906)) (q (w 0x187e2f287308887 0x14341a988ef1485 0x16d4246848f0b6e 0x9ec21b8c110b62) (w 0x1d4e23e83f88e63 0x28142148351075e 0x1cc404e81ff08b6 0x34c0de81690c66))) (q (q (w 0x5923c7c0070042 0x62c2c682370196 0x18cc280812f07c2 0x142c272812e8197) (w 0x97413780490196 0x2ecc1fe8c570dde 0xebc3c781130ec2 0x116c502842906a2)) (q (w 0x18cc398809d03fe 0x8406981bd02d2 0x9bc02140cb800e 0x32c2da85ad0912) (w 0x18cc398809d1812 0x8406981bd02d2 0x10a414c4043800e 0x19c2065c40f134e)))))))) (q (q (q (q (q (q (q (w 0x303c166412f800e 0x122424784a31486 0x15c404380e5025e 0x1b1c1dd8bfd07fa) (w 0x1c398809d0086 0x32c319816908b6 0x34c0de8a0503fe 0x127434240438042)) (q (w 0x9ec21b85b481cb 0x2145d9894a825f 0xc4069812f04e6 0x10c0de80070042) (w 0x208c11f88a482cb 0x5f42848164847f 0x1c0978273010a 0x8406981bd0062))) (q (q (w 0x3942d8412f8086 0x9ec21b8c111272 0x39446681a081cb 0x4bc29386c70196) (w 0x34c0de8a05000e 0x2b42021c0430042 0x330c5ad412f94d6 0x103424784a316a2)) (q (w 0x8402180d30426 0x27545d7861e82cb 0x30644a4812316b6 0x2d443c582131296) (w 0x282c5d0885e89cb 0x22dc2e98c6b142e 0x22f44658a590326 0x77c32786530caa)))) (q (q (q (w 0x134169823b064a 0x5e40c3818516b6 0x1c54041804f04ae 0x974137854709ca) (w 0xe0c461858b16a2 0x122c1bd834506fe 0x10345a685e502ca 0x327421b82730426)) (q (w 0x1c0de803101a6 0x13601080430f16 0x5965658ac71295 0x327421b8273009a) (w 0x1c0de803101a6 0x13601080430f16 0x82412780570709 0x20c6268a010432))) (q (q (w 0x13436385ab1696 0x327421b8273140a 0x1c0de803101a6 0x8601080430f16) (w 0x10e3da84f10cc5 0x13643384f10f21 0x1e520c9c57909d1 0x33120dec86b09e2)) (q (w 0x23bc371846f14ea 0x1ec454c80f311be 0x292427885470f2e 0x6f402680210036) (w 0x29c45d34209878e 0x8ee28785790a8e 0x8428d83a70411 0x338a104c9ab1312))))) (q (q (q (q (w 0x133a12bc00b029a 0xb6c14c438599c2 0x2f3a14cc45b0026 0x33142e883530836) (w 0x22f453a88cb0c2a 0x151c28786f30df2 0x16e4237c5dd05b7 0x1a8c34e87d10af2)) (q (w 0x2ccc26344e5800e 0x1a822e8c4270b17 0x1c340866f09ca 0x2242272c2090042) (w 0x223c44488950cf2 0xeac14c8885111a 0x137c23245dd8736 0x327424785dd1566))) (q (q (w 0x4c07e843513f2 0x824010800709ca 0x128c66582cc89cb 0x17763198169091e) (w 0x6e415f88c90a69 0x289415e82b706a6 0x842f285dd1816 0x3f414c834b039a)) (q (w 0x151c3c5820903fe 0x1e4a2eec1690c66 0x1774331c87909da 0x290c2728007013a) (w 0xd042c744e589ca 0x15d42b6819d0462 0x3272118c119076e 0x3f421a8bcd0da2)))) (q (q (q (w 0x8428d80070462 0x12221a0c4e50412 0xaec65b82bf0b12 0x243c37782170492) (w 0x1a42bb8a430a8e 0x4541fe856d03fa 0x3f414c840f075a 0x1e2c31981ff013a)) (q (w 0x1c272834102d2 0xd0610480210a36 0x96a272c4830801 0x11417689a70366) (w 0x13946918aeb0226 0x109c0a6804f00aa 0x840038a33099a 0xee4005800f0412))) (q (q (w 0xb6c4e440458682 0x225467f88910227 0x2214446888f1112 0x2ecc65383f889cb) (w 0xd041dc820909fa 0xb6c2ed4575808a 0x15e44478cff1122 0x13941a842db912a)) (q (w 0x137c26e857508b6 0x824010804509a2 0x131a022c341001e 0x13cc42d45758766) (w 0x1e4c27988568b13 0x16262c487968bbb 0x151c2dc82d3119d 0x179407b81fb148e)))))) (q (q (q (q (q (w 0x162417382070412 0x19c6022895f0042 0x16e46628a9d11bd 0x18f2342c48f148e) (w 0xd4c52385470b72 0x327420d86850916 0x81c10480070ce2 0x842c4850f05ce)) (q (w 0x116022895f0bba 0x1332089c5b90225 0x841de851b158e 0x29f2104c341008a) (w 0x82231ec5e505a6 0x146c02283bd0e12 0x19aa022c3410042 0x17ec63542098942))) (q (q (w 0x256c63545fb82d2 0x17ec521466b948a 0x198c31981cd0af2 0x13b43cb45fb808a) (w 0x16c2c7467190fa 0x2b2c563856d081e 0x1e2c2fd83bb1812 0x8428d8341008a)) (q (w 0x300452c89b0808b 0x19e446f839b0dd6 0x16e2a38579091e 0x143c33c86af11dd) (w 0xd06447888919fe 0x17ee199833507f1 0x225467f85790a99 0x12122a6c5471112)))) (q (q (q (w 0x208a342c3370666 0x272357c8a51946 0x187a398c00f0026 0x31dc66247618806) (w 0x50c613478f8af2 0x1e4e035873e8f23 0x21723ccc4ef0e7d 0x1ec6437879b89de)) (q (w 0x133421a80531499 0x40c6678c9d02fe 0x1a042dc805a90cb 0x1a7435086a30cde) (w 0x3bc171405b8fa2 0x66c0cf85f9057a 0x132a2fcc1a9034a 0x17e40a18ced0f76))) (q (q (w 0x11461489b3000e 0x143c07987aa916f 0x16e42bc85db0a8e 0x1a84351866f0d02) (w 0x176e3e8869d0f6a 0x22dc02285011629 0x51c1dc83848f57 0x11400387ab0bb6)) (q (w 0x1344010851b074e 0x13ec61247ab916e 0x9cc0bc87bb13f2 0x333c0d689d702fe) (w 0x1c3d584630206 0x336c04c4273808a 0x21bc42687410a8e 0x1a438e839710ce))))) (q (q (q (q (w 0x2c540bf81870312 0x11401080f90286 0x14e204cc27316de 0x51c5b7817f01de) (w 0x1c04c8b63008a 0x14c1c244fb84e6 0x2d8c0a384fb0a73 0x11401080070132)) (q (w 0x2c9c61f409984e6 0x2d2c6948c890356 0x6142fc8cd5197e 0x32740bc8435030e) (w 0x118c0818ccf10e6 0x8400382730132 0x9ce0698099808a 0x33b45928c0b1695))) (q (q (w 0x7244d644fb8206 0x12245a582bd0a0e 0x1c27d80bd0176 0x8fc3f644fb8206) (w 0x227c22a889a847f 0x1c27d8a4c8f57 0x13ee02282730206 0x15c65f8509162d)) (q (w 0x2144a5835f02fa 0x9cc08184fb0016 0x9ce0228021000e 0x151c1a980a30ba5) (w 0x141c5a8848b02a6 0x2a2456840a396be 0x193c45e85470a6a 0x28a27dc6531196)))) (q (q (q (w 0xaf415f8c3d0372 0x2e2405f8b4f017a 0x10341098103193a 0x11404c827316be) (w 0x272010c0070042 0x18f2022c4850886 0xb4c1da40998b72 0x9ce0a387188147)) (q (w 0x217c42e84b30e7d 0x61c00d84ef10b6 0x1e6a221c9ab0bca 0x110e221801b092e) (w 0x14d6007801316c5 0x61c00d84430f31 0x53426644439356 0x179425947198766))) (q (q (w 0x2052259c58905ce 0x217a3ccc81109d6 0x1d8a3cdc88109d6 0x23d23ddc84f16f2) (w 0x284c409484f82a6 0x158a092c4f1024a 0x1e5c1028a990c6e 0x4964d481250f02)) (q (w 0x158e1dc8bb30999 0xd442368367185d 0x28a231bc44f0872 0x2ec15e8a1303a6) (w 0x132c3c08123016a 0xf1c1cd802115c6 0x22064c48ab304ca 0x1f1c048818d0249))))))) (q (q (q (q (q (q (w 0x142c0fa83671452 0x10bc31b846d06a2 0xf1c2bc88810872 0x2acc1cd82650756) (w 0x158c4d484f10086 0x28dc4c480070036 0x6f401089ab145a 0x18c46388a288123)) (q (w 0x143437e81f5154e 0x1a42bc8a810bc2 0xfe41ff83c70736 0x26a41a88367171e) (w 0x24426884df09ba 0x28dc4c485e5037a 0x24601089ab145a 0x1cd2092c991185d))) (q (q (w 0x2364465824315fe 0xc942a2864f0ca6 0xafc29d823f0372 0xfdc3e3846d057a) (w 0x10e405f8b4f00d2 0x24fc0bf8187076e 0x50c58a8ced1566 0x30a44d985f901f2)) (q (w 0x24400385e50036 0xccc48440bf8042 0x68429085f9067e 0x140411fcb15031b) (w 0x2fc01080070bd2 0xe5205fc0d30122 0x204442f82d30d96 0x10be00d84ef10ba)))) (q (q (q (w 0x1a94336851303b5 0x2c1c26d8c050c72 0x29844e98a59123a 0x194432a85510b82) (w 0x11544b088f50c9e 0x1c74169849714e6 0x6140c4873f0ec6 0x2d7c25685e5030e)) (q (w 0x2dac413885116de 0x76e277885f0d96 0x144e0a386f50999 0x2d7c0038b1516c6) (w 0x8e45498b628c6f 0x216c28b89e919de 0x1cfc169849708aa 0x179431b818703b6))) (q (q (w 0x14d45af80210a5e 0x14d6277885f000e 0x23ac21782790d05 0x14c02883c3070a) (w 0x9646188b6d00d2 0x2c545b1814713ce 0x217429a84d10a02 0x84003801b09de)) (q (w 0x24605f8b5f0122 0x30ac63c81a11971 0x25944f140bf86e2 0x304c484846d0342) (w 0x14c05f84a1163e 0x266c1b883ff066a 0x84297800719a2 0xc54408442f8122))))) (q (q (q (q (w 0x81c0cb84f30676 0x2b8a0cbc0710bba 0xcee38c8119086a 0x14d646382d3120d) (w 0x18e600780130231 0x10cc23e846d1211 0x204427987808cdb 0x15d62ba877a8deb)) (q (w 0x16540fd85350da5 0x14ec245854501ee 0x14d621780910042 0x63c2c6801f17f1) (w 0x13c025819707c2 0xecc65b84cd027e 0xdac24183510676 0x11b40fa8a310a6a))) (q (q (w 0x4642ba8433084e 0x244010850713f2 0x1c31c8a470d9e 0xb9c10385dd0af2) (w 0x2464259401f885e 0x15d408c80fd18f6 0x128c25081fb0cda 0x8400f850b091e)) (q (w 0x10bc52386cf0122 0x16e461a401f800e 0x2b1c2c4850d0097 0x131c266841b0866) (w 0x141c4fc8119077a 0xb9c04880070bca 0x10cc25940fd885e 0x128c58f81fb179a)))) (q (q (q (w 0x7c07e850b091e 0x18e452386cf0122 0x7ea00fc007085e 0x22d407b85890132) (w 0x2c7c1a8836b0916 0x134426f84dd05ce 0x1b3c5238639003e 0x10bc0488021000e)) (q (w 0x13344fc8cea803f 0x40c2318b250133 0x2440038ccf1296 0x333c0bc8501003e) (w 0x244003801f0206 0x13ac204871e803f 0x1f6c27587de81fb 0x236046871a827f))) (q (q (w 0x20520c7c6cb0f75 0x13ac20488791946 0x1f1c0674197831e 0x33e08184890016) (w 0x23cc39480730c55 0x33c21f8bd70486 0x11b40fa853d0372 0x1e6c23188730bca)) (q (w 0x40c2838489030a 0x151432788d90042 0x29cc32988cb0ba6 0x2d6c1698189011a) (w 0x2d440a9878b030e 0x33e217801f0122 0x302c4a584a50579 0xece081800b017a)))))) (q (q (q (q (q (w 0x15c413682370611 0x51402982ff05fa 0x592252c35f0436 0x2d4c2528cb703da) (w 0x122424580cf0766 0x1c0c281890a0e 0x7c3c581030042 0x23fa067c091085e)) (q (w 0x21e440a87df040a 0x87408a818f09d6 0x12340dc81d303da 0x4d41058b0f13a6) (w 0x2c9c52686e5017a 0x128c58f804f0baa 0x5e40be82bf091e 0x54c0678af90a16))) (q (q (w 0x21cc0818b4d000e 0x2d4401084630f16 0x10bc00f879b0122 0x9e40a289f2819f) (w 0x65c109416586be 0x18942118916831f 0x65e23188730a2e 0xb4c5398985031d)) (q (w 0x61c0c48b5b011a 0x5940cb81ef030a 0x1e6c06780e516a6 0x244010800716a2) (w 0x33e217801f0f16 0x39605e804f16a5 0x12240b2c17902fa 0x40c06784f90a02)))) (q (q (q (w 0x244003801f0f16 0x13ac3b3401f885e 0x179437340918ec6 0x1dec1de84c6819f) (w 0x65e284801e831f 0x1c641218b9b0831 0x24ac36986f50c62 0x28c420a80710b2e)) (q (w 0x15d42bc81f5084e 0x842f285dd08da 0x81c31c86cf0806 0x7c28189f90232) (w 0x1c6003878b1356 0x15c428685770529 0x133420d8055158e 0x46403883bd098e))) (q (q (w 0x140c52389f90b72 0x26ac00f800705ce 0x27e2038c5890f16 0x15c1e78119163e) (w 0x1c421984cb098e 0x1e2c36789ab003e 0x7c27e80070c72 0x90c3e4859880e3)) (q (w 0x1b7c36d863114b2 0x7c20180210bca 0x204c278878083df 0x2c7c2138664843b) (w 0x7c20789b3134e 0x90e010852f19a2 0x271403481ef0ddd 0x16e41dd859f1616))))) (q (q (q (q (w 0x2ac521850d08da 0x2fc338863306e2 0x1cc458f86650836 0x103c2978cd1000e) (w 0x7340108071003e 0xf1a0f7c0710486 0x6f400f840318fe 0x6c27887970b72)) (q (w 0x2bb436d42439492 0x14340d0859f0c96 0x1b4455984cd0836 0x16e412182651206) (w 0x6c52484f10f2e 0x1c42078403000e 0x26a40de8989003e 0x26644c041ef83de))) (q (q (w 0x334461586650d0a 0x7c27b80210a5e 0x28dc51689988487 0x1c400f82431312) (w 0x33444aa81ef83de 0x90e03880210a5e 0x269c58f84290cc9 0x33441218731052b)) (q (w 0x103c010852f000e 0x90e0f7801f00e2 0x157c53086c9160d 0xe6c2bc8cef0a1a) (w 0x131c1e380430e0a 0x10b40e38a330996 0x28b40de89a71332 0x7bc1218989146e)))) (q (q (q (w 0x7c201800700e2 0x141427f809880e3 0x1c667894b02f2 0x1c42318103003e) (w 0x74c1058b528133 0x5e40be8979009e 0x1c24e8505082a 0x118c4398103003e)) (q (w 0x7be5a6802100e2 0x596038800702c9 0x2640f78489032e 0x2caa04cc0710206) (w 0x2642078cd106e2 0x14bc231810310e6 0x266038801f0042 0x7c0cbc5090c6d))) (q (q (w 0x5ea121c09900e2 0x2c545b181470a72 0x1c5af824309fe 0x90e04c8071003e) (w 0x1c6148509047d 0x84121801f00e2 0x264069801f09fa 0x65c6678c168133)) (q (w 0x264038801f000e 0x6320cbc01f09fa 0x142427e8b151852 0x7c0108007032e) (w 0x3344065400780e2 0x14240b2418d8206 0x2d7c0f781030912 0x5960388007003e))))))))) (q (q (q (q (q (q (q (q (w 0x14bc0b2818d0035 0xc44398099003e 0x1e0108071000e 0x1c3bf84f30fed) (w 0x862f288e8803f 0x14fa038c0090c71 0x5962a280998372 0x24220c6c5e504e9)) (q (w 0x26ac1a2833b06ee 0x16e40c641978d9e 0x7c52382c503df 0xb9c10385dd0af2) (w 0x106c4fe423f8b12 0x2c7c2ea8bcd0dc6 0x106c5544243891e 0x344327848914ea))) (q (q (w 0x9a412180210642 0x8616285b90bca 0x1b8c286841b0da9 0x2c7c2ea8197179a) (w 0x1c436789ab091e 0x2b8c08c4197948e 0x167a121c9ab1422 0x150c286890114ee)) (q (w 0xddc07a802903f6 0x106c21a8119155a 0x291c16281970486 0x3d6550801f1356) (w 0x65e1d886a70ad9 0xd6448382170255 0x2c7c5bd8243098a 0x1bac4638a59032e)))) (q (q (q (w 0x146c2a385d30dda 0x1bd455080f512be 0x16e4162823f0042 0x179452382e7040e) (w 0x7c2c486cf1356 0x27345ce40f580e2 0x63c05a8118832f 0x28442448bcd0996)) (q (w 0x1094380418f9356 0x2c7a11fc2c504d2 0x2b32121c3350756 0x1c278877f058a) (w 0x22142a6888c84eb 0xd661628cc88677 0x11b405583ab08c9 0x10963a984c68767))) (q (q (w 0xece07a89b30766 0xecc5c7847d1205 0x31b435143b381ea 0x1a84337869d0d02) (w 0x2acc26383f90fa2 0x2d4083442f8ac6 0x41e00384cb0912 0x1a74340823b0d45)) (q (w 0x41c21a87d10cde 0x8ee4d980f5017e 0x132c24480b5029d 0x1e8c11f8680829f) (w 0x53c20d84350fa2 0xb94003823b0316 0x10d458e829885cb 0xc22232c8910d42))))) (q (q (q (q (w 0x2efc17c81a70352 0x12240a78c91016a 0x1e9a0a7c9b30996 0x53c21a84c5033e) (w 0x119411d82e50316 0x142c217839b0756 0x3d42b1890d017e 0x8c211dc9b30766)) (q (w 0x2fc28d823b196a 0x3d41d98563121a 0x13c43fc42319366 0x1e5a11dc0070efe) (w 0x9d43cb42e589e2 0x87600d821d09e2 0x1244329898b193d 0x9840c688f50642))) (q (q (w 0x1de43cb8a9908e2 0x292427882c50f06 0x8ec00d81bd1352 0xcea118c5e50462) (w 0x149c44886d10156 0x1e3a13ac48f163e 0x33fc44488850a8e 0x223444a888f1122)) (q (w 0xece20d8427134e 0x1b442138527134d 0x162a232c40f1206 0x119423680ab0766) (w 0x103c20189b304ea 0x1f3213ac0f50462 0x2c1c0de43b3858a 0x336c2dc82e488cb)))) (q (q (q (w 0x1eb423242e59352 0x8c420181bd0af2 0xf1c52482e51352 0x95c021446584ea) (w 0x95a238c37507e2 0x15141d9448d8772 0x2b2401285e50a82 0x87455084710342)) (q (w 0x8c40de823b0806 0x3d413a82651566 0x292423283a70a36 0x3d613a89a901ea) (w 0x1c3bf84ed0ff5 0x15e42378168843b 0x1e2c4c486330156 0x198c3388a430b72))) (q (q (w 0x2c7a118c46d01ea 0x2fa13ac335075a 0xce41dd8275121a 0x1e021d3c0ab1336) (w 0x23421d9c81509da 0x18cc1d381690a8e 0x7fc3c589890bca 0x19c452185b9043a)) (q (w 0x119607a81cd0462 0x9d458f8af10e61 0x7fc3c58989093a 0x8742f28ace88df) (w 0x106c2cf86df118e 0x262405586650a1a 0x11bc3c58a430ce2 0xb1410e447181ea)))))) (q (q (q (q (q (w 0x5a42a388d50923 0x8c4201840f08e2 0x290c33881cd0b72 0x3d43c584650c66) (w 0x8c6004873081eb 0xa9408c80d11445 0x16dc2d8825d0176 0x1af434488cb0baa)) (q (w 0xb2424785e50d86 0x7ee00f84a303f6 0xe6c0fd8ba7040d 0x10cc26584c700ae) (w 0x3ac08c41fb81ea 0x7ec68981070912 0xd2c3c2850d0d8e 0x177452382e70ef6))) (q (q (w 0x10cc26584c700ae 0x62c0a740eb81ea 0x90c689850b020e 0x131c02b8a4f01d6) (w 0x3ae07a84330996 0x3ac0cb82430b15 0x26cc2198a4f098e 0xb1411d40eb81ea)) (q (w 0x2acc2ff8042820f 0x10a08cc9ab0ac6 0x2a9c21c83ff004a 0x26ac1a8878506ce) (w 0xdd40cf414f945a 0x2e2c4a689091a4e 0x28b44d5814f068e 0x53c635804c829f)))) (q (q (q (w 0x298452c8ba70a1a 0xeac539864f0caa 0x26cc2b181190736 0x26ac0de857901ea) (w 0x8ec52482c51352 0x49e0938b06829f 0xb140a7818b8806 0xf1c52489a9037a)) (q (w 0x63a075c0eb0476 0x293c4818bcd163e 0x3ac07a89b30866 0x240c6988118829f) (w 0x53c4d58a2d04ca 0x3ae07a89b301d6 0x2ec208cc96302d1 0x66c153843701a2))) (q (q (w 0x15142a081b9004a 0x1af434488cb0bae 0x2e9c1b885e50d86 0x4941cd83af0a1a) (w 0x123c4cd8371139e 0x18cc08c8b1f093a 0x128c16682c9039a 0x8740ff878b091e)) (q (w 0x290c33180f50462 0x2fa08cc0eb1312 0x53e4cd8953075e 0x27421b8c0b0b69) (w 0x1b1c0c986ef060a 0x24340e6814f02d2 0x290c08c86330922 0x2624118878b000e))))) (q (q (q (q (w 0x466075866301ea 0xa942e9825d19ed 0x1a2446582c50bca 0x151c2c986d30d9a) (w 0x5a436385791486 0x10a40688665039a 0x269c0658633163e 0x198c08c8403081e)) (q (w 0x8c410e81ff0f16 0x46607a80eb1312 0x22f430a850d0f09 0xd4c23e8ad10dc6) (w 0x266c1fc82c902d2 0x128c24e8275059a 0x290c07a821d091e 0x1e2c0ff81190c66))) (q (q (w 0x2fa0c7c0eb1312 0x7ee486899b0776 0x324417483610b69 0xc643778087013a) (w 0x243410e848901a2 0x7ec0b485470922 0x290c11880f5031e 0xd4c1fe89890c66)) (q (w 0x3ac3c5811907f2 0x1bbc2bb84e884cb 0x2745fe83050ae2 0x18cc0038265086e) (w 0x5a45218491121a 0x3d408c818f03f6 0x3ac4c4878b0462 0xc644e386ee84cb)))) (q (q (q (w 0x16d41a983f70ad6 0x10dc60580d1090a 0xeec1d6809d0532 0x7ec0b4854704ca) (w 0x18cc0c7890d0922 0x8740ff80071486 0x46407a89890462 0x290a0c7c0eb0f16)) (q (w 0x1f32132c0eb0922 0x290c2a382650bca 0x11bc214866502d2 0x100c20789a70c66) (w 0x7fc1188119031e 0x3d407589890f16 0x7c1628a4681d7 0xa9c0b285d281eb))) (q (q (w 0x1bf437c86891196 0x81c24589c901a2 0x3ac26885e506d6 0xb9c2dc85dd003e) (w 0x464089895e8233 0x177407a8a47040e 0xb9c2c484d108da 0x137c0388351163e)) (q (w 0x46636780eb09ba 0x1c2428682a10b3d 0x1344242841b097e 0x137c03886cf163e) (w 0x59607582e70b72 0xc6437a8c610255 0x324434480d10dee 0x130c1de86ed0b76))))))) (q (q (q (q (q (q (w 0x151c38485d3097e 0xdac1b6895f0a36 0x81c2dc816506a6 0xd4408c80f5148e) (w 0x162400f807105ce 0x137426f85e50d9e 0x7ec23640f581d6 0xd4208cc6850156)) (q (w 0x4ae2508891108e 0x1c3f68aa30f65 0xd4436884e482cb 0x260c08c83650a36) (w 0x137c26884f90d0a 0x3ac07a811989ba 0x180c54689c881eb 0x225444788911112))) (q (q (w 0x6d40d781b3111a 0xa945dd85d2831f 0x1acc45e86890dc6 0xb142a3850d0a62) (w 0x257c5238785040e 0xd4445a835306d6 0x179400f8071163e 0x137c2dd80d109ba)) (q (w 0x3d42198a4f01d6 0x2c7c6208350803f 0xd0c038c433149e 0x137426f80f5003e) (w 0x13f4075401f81d6 0x41c53e401f803e 0xb944d484d10bca 0x41a07ac01f01d6)))) (q (q (q (w 0x3d45244107803e 0x143454040f5803e 0xfe41cd84bf0f0a 0x26ac4cc84d106ce) (w 0x137426f8a2d06a2 0x6f42bc80f5146e 0x81e075801f1352 0x41451481c30cd5)) (q (w 0x8ec1a983690086 0x137c51683511356 0x3d451b80eb09ba 0xfe400f81bd009a) (w 0x1b1c3c284bf0872 0x13741e38579040e 0x3ac51689991352 0x292407a89ab146e))) (q (q (w 0x1782082c01f037a 0x3ac00f89a909a2 0x10e43fe84ce840f 0x15dc2b88bfd0086) (w 0x1b8c2e985b7040e 0x151c35588bd13a6 0x14341a9804d0c2a 0x1b445c78af11182)) (q (w 0x137c0de8105076e 0x3ac516899909ba 0x41c07a89ab146e 0x5a200fc01f1492) (w 0x11b431980ab0226 0x19c452184d10cc6 0x3ac4c4878b039a 0xf742e74043803e))))) (q (q (q (q (w 0x1e2c07581ff0696 0x1bdc1d9404d803e 0x1bb4377868918c2 0xb1405a85d30632) (w 0xd4c604809d1922 0x28d42dd848501a2 0x1341a88b1f08a2 0xe9c0b4851b0a8e)) (q (w 0x8c40e685b9043a 0x18cc52180eb03fe 0x26243c582090086 0x1242026c01f0ce2) (w 0x239c37b40f5803e 0x151c1d980f50ba6 0xfc40b4851b16f6 0x1e7c242866501a2))) (q (q (w 0x103c27b89a708a2 0x16e40218633009a 0x1e2c4c480eb039a 0x290c118821d03fe) (w 0x1b92021c01f0ce2 0xb240b48ad11732 0x128c2d483c31336 0x8743c584d1091e)) (q (w 0x18cc33189891486 0x7c07581ff039a 0x198c0c986ee809b 0xff4043801f0922) (w 0x16bc21b85c7033e 0x124454785b70b5a 0x7fc0e6857909a2 0x151c363866301d6)))) (q (q (q (w 0x134486814f02d2 0x26243c582310086 0x306c00f8a430c66 0x13600f878b1312) (w 0x97436980f50e21 0x1b1c2a385b30b26 0x734332857902d2 0x18cc214845d01a2)) (q (w 0x100c27b89a70196 0x3ac2f28663009a 0x8c410e81ff0f16 0x7c4c480431486) (w 0x21e0e186ee809b 0x246c3c285c70e11 0x41627c80ea81eb 0x151c2f281c3117d))) (q (q (w 0x231430a4107858a 0x12142d883530b6e 0xc1404e84371816 0x243416281070dde) (w 0x145c0b48547020a 0x1c31980f50a1a 0x290c10e81ff01d6 0x1e2c02680431312)) (q (w 0x2434022409d803e 0x12841b28c3b08b6 0x262402181ff013a 0x21a022c01f0f16) (w 0x1a242b882a90432 0x18544ae86b30aee 0xfc412e8c910a8e 0x12142d8816906a6)))))) (q (q (q (q (q (w 0x1174068850d0a2e 0x28d431980f50852 0x13dc20889a70196 0x1340228403081e) (w 0x3ac2f28a430086 0x8740ff878b1312 0x23d200fc01f0462 0x1162f280439a16)) (q (w 0x56c026c07317c5 0x264c34e86a3002a 0x50c0a486b70fa2 0x208c02688aa802b) (w 0x22cc452872b0fda 0x2b64411404d90ba 0x16544554073915e 0x2762f2884e810f))) (q (q (w 0x24007801316a5 0x89426b87bc81d7 0x4162bb858d0bc2 0x165c2f080fd0e1d) (w 0x5a42bc8c9882d3 0x1bc20dec5c10b86 0x17f432a41cd8292 0x23d4190815f0c5a)) (q (w 0x179402181ff8bca 0x8261bb853a840f 0x1f3430f8a570a8a 0x10243a887d113a6) (w 0x57c31682550ca2 0x10c23688f50642 0x81c2f2848f0946 0x9cc00f8935091e)))) (q (q (q (w 0x49419d4207803e 0x214c390847d0812 0x81c58f877b111a 0x81e23689b3091e) (w 0x14ec29e83770335 0x2b442eb87ab0a8a 0x179419086531196 0x7c0808600843b)) (q (w 0x29941f286788463 0x69c0d48bd11536 0x69434e819b0d46 0x8c43e8815b0d02) (w 0x26cc2478207157e 0x81e236801f126a 0x8c40be80890099 0x9cc3508101088e))) (q (q (w 0x7c49a849d0256 0x4ec0738cb0809b 0x15d452d81a10292 0x81c2198a4f0f0a) (w 0x127400f8935009a 0x2d4c09a80ac809b 0x196048804700ca 0x2b2073c48f0139)) (q (w 0x18e00f813700c6 0xddc0be80250a81 0x2c9209dc01f0202 0x4ec5a980fb026a) (w 0x15440de809100c6 0x175c2ea85450aa6 0x10344e988cb14b2 0x102c32886530caa))))) (q (q (q (q (w 0x1274247801f14e6 0x84c3cd84a30a0e 0x18e0758b4d163e 0x7c03b806107c1) (w 0x10dc3fe8b2480c3 0x4140308b5301f6 0x232c2eb85530aa2 0x170c328865313a6)) (q (w 0x23d419085b70b82 0x1e6c247801f0bca 0x3ac5a68b1f078a 0x18c118821301ce) (w 0x18c11880650a0e 0x2d345a880eb163e 0x1fc2838ab1009a 0x1274251801f000e))) (q (q (w 0x48c0a48072809b 0x1865e683130866 0x15c41f0822f00cd 0x232c57d813a80c7) (w 0x874329851b0342 0x123c2f280430642 0x9cc219801f1432 0x10e00f89b3179a)) (q (w 0x1bb40918ab91031 0x17545ba8101088e 0xf4c5f681fd033a 0x14ac0618c731a02) (w 0x149c0d7852d0366 0x123c0218b1f036a 0x1fc25182d51366 0x7c2838a19000e)))) (q (q (q (w 0x10c030812a8087 0x7c00382d500fe 0x10e026849d0946 0x2745f3847d11ad) (w 0xb245a6849d091e 0x1c5ac84a316b6 0x2b442a2840d16a2 0xc8432988cb0bae)) (q (w 0x2d6c164848f0bca 0x2d440038b590946 0x10e02680430426 0x15e4026c4eb10f1) (w 0x10a030c2130d96 0x13442b404389f2 0x1c162807e809b 0x9540ff4065803e))) (q (q (w 0x7c0c485e511ea 0x165c2de8b4480cf 0x154c2a885d5152e 0x19543e688cb14b2) (w 0x217c53984090ca6 0x1f3c42488930e5a 0x11403388b1114e 0x1ce00f81890bca)) (q (w 0x97440f8b4105fd 0xddc3818a830472 0x242429e81e30fd2 0x157444c85550896) (w 0x19fc35a8a690a1e 0xf2c2a289df0cbe 0x342c55e85d3031a 0x20fc44588a10e4e)))))))) (q (q (q (q (w 0x7c44688a910b2 0x1de23684ad08c6 0x15e42888a691145 0x277c0c6861d0cfe) (w 0x41629185cb0a8e 0x9542dc8d090b25 0x20ec082413b8ba6 0x6342bc8581020b)) (q (w 0x296403b813b0b96 0x26d453a89d31196 0x193c32886530caa 0x12b423185e50642) (w 0x68c130870280ef 0x15ec2be81b90cbe 0x30842a985970a7a 0x1f344da8a590a8a))) (q (q (w 0x29cc204864f0caa 0x224c456872d10be 0x22c445387cf1092 0x1cc24c849b00ee) (w 0x11b400f81890bca 0x6f62bc81ee80ef 0x1d440f1c74b0e9a 0x7c0c380770e92)) (q (w 0x29e20480a680ef 0x1d8c386876f14e6 0x132a103c7710eee 0x10cc5c3821d82e2) (w 0x1c285807f00ee 0x10c3428065003e 0x8be260817880ef 0x30c11dccff14f9)))) (q (w 0xd44293852d112a 0x1dc26884df09ba 0x10c34280650bca 0x142c22f8b0c80ef) (w 0xb540788187023a 0x224400f8007057e 0x255908e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1499231),(6,1026919682631073931),(8,98967590600816),(10,4746626127257797769012678606536838),(13,1753174),(14,114910240563337),(15,1294431),(16,319903312345942101812072908176460331049015),(24,14630510679),(26,386577386038278509654456906192164514570246),(28,720663362090942603),(29,7711639835105849180297),(32,1058466322915647630),(33,8006855316272865411167),(34,8928769128809362030648),(35,87421711687819),(37,4612231017210795671614),(38,1053962173397418079),(45,4908922549543331279217184602144902),(46,10478165015062468829203),(47,164715443024510485059145055278119161831430),(48,8634058124472924086367),(49,4787230564778853196469006429716618),(50,8120950841),(51,40213893466420919708266545424085221432),(53,4464621029226829242393),(54,113810259271819),(55,100949106390483070995275783),(56,73450324183883489157415106),(57,599233708775355213293067894840),(59,579422135007218683280825983071),(60,10603716638),(63,12215115830),(64,34760011924705551143452694),(67,202318193459304),(70,981897978128883728),(72,981897978934190108),(75,118209916428351),(76,1044962122311188519),(77,968374537145278527),(78,73148055794909252502093880),(79,4464621029226359226415),(80,7969714099905612644415),(81,37783396492986990253547545),(83,11843372707404541714449),(85,1089998118585032911),(86,544757696257681158551681302668),(87,121508115734677),(89,2028384577732141402395546015252498),(95,69823436044572409723961478),(97,1099011914909573335),(99,2028404386284037923462673126735878),(101,73450656225275166661820566),(102,12416393279),(103,544999332962304025),(105,14631485535),(108,112163609231406),(112,133604085973038),(113,463042471506879024606345216063),(114,65894242622823140439408735),(115,73148055844495579392237624),(116,986402681496125579),(117,119860593451103),(121,287236849568908836341021352023),(122,8966176091094768132296),(126,8043428996612488831055),(130,18581704767539140737600201831164309459507468294238144517701688),(131,36574175471427834958241839),(133,73450914479689449346547758),(136,7932942225442484772927),(137,532352000289206517292780544092),(138,129207784546474),(139,963872585039945786),(140,8929219547604025213135),(141,227808473316528056540720521230),(143,8966144558749073981575),(146,127008761389254),(147,4612194984015528853560),(148,5608368706890817593431),(149,977399330868134008),(151,4464621029226829250616),(157,511845829245820097466151720729152194412600),(159,981897980142149678),(167,4746655841447067855716075731173510),(169,8929206029652008542303),(173,927821796849270862),(175,1089984367642452046),(176,133605830852786),(177,2089323418942223355135155673251865),(178,1035923579860672526),(180,63145794266321769899008106521732833309),(181,423372451913875478),(182,2914887338908084027406),(183,810743601982406719),(192,824246153520562329),(193,103366643605651),(197,7711302034893602283576),(198,563013732344258616),(199,8929278100447433556024),(200,80273610948643),(201,37783396483988588098682927),(202,6899906536318566621334),(203,70730278001252020065517762),(204,194621209395299),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(214,986402128519151755),(219,1026919682631073959),(222,37783396492999086157062200),(227,1058466323251216591),(230,8080547705979137163423),(236,819750800968704134),(237,4746613747856925299845318650355799),(238,579425458483194356600140841094),(241,599208922807500421772362579992),(243,15532626915213766344712),(244,579425458483158315154711175194),(246,133056142303399),(247,4612231017211466866744),(249,36574175471422335722242073),(250,1040455771757142191),(253,71032915271017248799187138),(255,4908853198905683946427119148138552),(256,5608467799828595417175),(257,247607957310063223079140941863),(259,70729761208654888138375196),(260,1044962122311327879),(261,824250002012627091),(263,117112015798416),(265,119860592771167),(270,8117553796210123595927),(271,1053944579064430763),(272,1053937981860438154),(273,1053944579802652841),(277,1026919682966642856),(279,8154447284907231404182),(280,968361890546770015),(282,129206509232267),(284,8080547694432385982598),(285,8929255524715742085176),(287,4612231017209721741367),(288,68915671633582329186009230),(289,8412701705241391390923),(290,69823878640316744065187990),(298,542283027134292560758067421241),(299,8929210537655118815371),(300,121506706440334),(303,12416557119),(305,56524034363536096271450254),(307,1032515441575152629865475956762),(309,529894860848465757507018604630),(313,990912328303370379),(314,8670996654669971448011),(318,8965991420966902775942),(319,824256599015235647),(320,1089975025887764626),(321,1089973376486105234),(324,1026942224498704541),(326,15385107005820423782420),(330,601708682971461244880112156866),(332,8412683685344585105555),(334,563012083009585214),(337,941321049181347899),(348,7637740263871517638790),(352,96768768655499),(355,8929264565456276480169),(362,12215058489),(363,101167351849095),(365,73148461663806873517482076),(367,986391685037899935),(368,87421241901083),(372,1099011909875818634),(373,172627285327898),(374,7158129430352400441490),(377,71032878391039350506381512),(381,58639839069354975732777094),(386,7933036814229268979851),(387,34760233285634986286137366),(392,1294399),(393,129207314784410),(394,481917598875992078),(395,896303747357065351),(397,8929206034605582499975),(398,8966135553199758000274),(399,1035948325181448397),(413,73148646198865377637367888),(414,247616723276773655335487995922),(416,40213893523380369419058556848378273880),(417,1990851),(426,87421711761558),(427,7302553858654636807934968194465862),(428,4464575988829824344086),(431,7932942225441410891910),(433,1089991520709894349),(439,38884584370724171464149310769110007942),(444,842274297670262931),(445,1035941177416278150),(446,69521130771167260737863874),(448,1094503917571088550),(449,1094498966547349654),(450,8929210537655118545042),(451,1040455770481934478),(454,19109822912278910582534009236425588762),(455,463042471359269041020626583615),(456,1094495120404390089),(458,563009333223710776),(459,8486430099000099856471),(460,463042471359269038271310643263),(462,968376736571383955),(465,1022417731398590602),(466,8966158060200966676649),(468,1040449725516931207),(474,37783396492986990253768733),(479,981897982156300426),(480,1053955576194228362),(481,121506236194840),(484,1040432681274704047),(488,128657693171867),(489,1089970077414260850),(490,52896666536813259746492494),(495,58639839069350577686372486),(499,111829881547431942942285874),(501,4612194984015260221469),(518,1035947774887903327),(522,1026937277300359313),(523,96768768532615),(529,1040455771153162409),(530,66499000730108219992170698),(535,4908922549543441982200178846285958),(536,117659958689855),(541,981902380739747986),(542,1089988771796639890),(543,1089990970819895442),(544,1089990970954113170),(545,1089988771393577055),(546,103916131229862),(549,43433863757841),(553,1089956879851757596),(554,4612231017210124419128),(555,62129387069520),(557,118211393167510),(560,8412710713540292042946),(563,480377259350914093897645138054),(566,16242262243),(571,8671005660219421614219),(575,8966135553199959629975),(582,8929210537655454359691),(585,116009685147786),(591,68916704736828746720600217),(600,842272098311438490),(602,522480784197009458),(625,851283146058317978),(626,8929278100447434563676),(627,121510666248348),(634,14462675245236683915294),(637,794822490518586642600475164710),(649,990912325283471499),(650,1058442130840871051),(652,2535581007851665260734022372622370),(653,16242229475),(654,133055739748507),(656,125903880405126),(679,13208413748962376736809),(683,3514715),(684,15638003880),(688,1540348726613663766),(691,581901340111435754874072531138),(692,824246153117778006),(698,8634067138824709456011),(703,986391134678106271),(706,788217906391621767),(707,277331515939597768003812868140),(711,15906472108),(712,932341341542989959),(720,95667712679960),(721,122105197386626057571155993),(723,118209178165311),(739,1026942225236975816),(740,16443408564),(742,1026919682631098536),(744,66499000725604620700360911),(749,4908922549543220292470033726824540),(753,990912328102273183),(755,28991799358),(756,121509927706763),(757,842270998598467723),(758,1338782645162543749576811622776838),(759,120410080534675),(760,14942159955973048975366),(761,15089733908562725388294),(762,15369650290),(763,427872754617073686),(764,7158160946752088260742),(765,13960339651),(767,114363102478471),(769,931004058041005668197806841912),(770,986376289995923603),(771,8412526042313250930856),(772,13208332681419566997542),(773,3350811),(774,3514653),(775,3547421),(776,3514711),(777,846779545692659851),(778,13208413754460270772294),(779,427874403951722522),(780,6862747294004307968026),(781,1058470170803388525),(784,824246703410495623),(785,133602676686911),(787,3219795),(788,783706608773414975),(790,1089950282781990928),(791,12618090910408166268950),(794,8486466127797655748697),(797,279253966913945622),(798,4612231017760350240793),(799,28454928443),(800,94909679945352030904270907),(801,8929206034601757237383),(802,85222285762590),(803,118208171548814),(806,80273610948675),(812,968361341193633816),(813,1089999768120573998),(814,4464621029225822404664),(815,14942313105852063088706),(816,80273610948709),(819,15052993570294320398402),(820,1860096054491144290),(823,1035908187906162790),(825,3023183),(828,309521584070648513799190675530),(829,3514703),(830,2744376),(832,1089951383434608754),(833,842270997188304910),(834,14497276099),(838,7674777867757640859783),(840,8523364137141049614495),(841,1026940026280878283),(844,15571148995),(846,80273610948720),(847,702641815480746012),(848,80273610948728),(849,1053922586415644778),(852,932332543839166510),(854,8633913992245169733770),(855,8633913964754291794000),(860,1089990971021205705),(861,3416427),(863,264948790558054204299589271594),(866,770095),(867,15705358563),(872,1058470171944542412),(875,284758551601733291994249576486),(876,3449203),(880,64685206127272410331078795),(884,1040432681274720431),(895,63174011941252126548869255),(897,1396182408629731366),(899,309519165923775802721425834063),(900,129207784677578),(901,4612231017210325745693),(906,7932924197847889485967),(910,963883579619401744),(921,684627416971264024),(926,824246153117777944),(939,824256598411174023),(941,102816485294234),(944,7711284020494824366105),(957,8634067138824709456076),(958,68916778573349585799364759),(962,133605831114962),(963,66195846784856496905904283),(964,8375664084311025746090),(966,103367622207080622914215958),(967,2535588437306359771240771785211984),(968,990912328840241299),(969,510077239831343058393907257422),(972,981897980947456058),(973,119860592869471),(974,127558852591655),(976,819754099772031033),(977,819735405792378934),(980,13651153631026661310546),(981,73148498133950607374401592),(984,117661569581151),(985,3154427918),(986,963850593868234838),(988,981864992377716826),(992,120960977158227),(994,8633918497494601515146),(995,1053958323832209555),(996,127006881423399),(998,508963937866727480),(1000,80273610948732),(1018,8966104026349072146571),(1024,126456051843135),(1049,284757342233196325944452268046),(1072,73450951463264433928257740),(1073,1058470169930997930),(1074,569518917071996022524854132870),(1076,8412701704141141098631),(1080,13872987473606244515896),(1081,107214665932886),(1114,1094495120471548102),(1116,1053941280395296874),(1117,8929264565456209174663),(1118,3383655),(1120,1094503917571113162),(1123,3547457),(1125,3449209),(1126,1058460275534192779),(1129,3088753),(1131,1094503917638443206),(1133,12215238719),(1134,4612194984015528943645),(1136,423372451913842702),(1137,27716730942),(1138,569508638508957846655575195704),(1142,7969961801734012715143),(1144,3383611),(1146,544999332492329016),(1147,3481959),(1148,8412701700842472407194),(1149,69521204589670402503540930),(1150,3039579),(1155,21475295279),(1157,1094495670428688586),(1158,972895730972352647),(1160,128656685768782),(1161,68916778559838786648817806),(1167,770110),(1168,1058448728514674830),(1170,3154460686),(1174,1094478076094898346),(1175,981886983818403975),(1176,87971601735822),(1177,69521167673662056447795350),(1178,8634062628074900676755),(1179,4612231017761222754360),(1180,1094475876803010707),(1181,932333094467477639),(1182,12483739711),(1183,990912328638914707),(1185,12483674175),(1186,8043712770668483002454),(1187,32342381650910976496230442),(1189,968374535870169230),(1191,284757342233196325944452268058),(1193,70730683825120790760251596),(1195,126034796591680911625658393),(1196,118211527385238),(1202,1022435325195247754),(1203,6308741176),(1205,1044962122311065775),(1206,968374535937318975),(1207,932341340871843994),(1208,968361341327933576),(1209,1058448728715903115),(1210,5866722219609308495918),(1211,119858981978175),(1214,27808651550416138681237526),(1215,3481935),(1221,2535600816102142132265419658395682),(1222,3383643),(1223,95668317429823),(1225,837749804301860922),(1226,8634058125577939419334),(1227,8670902054335764611211),(1228,8412710713539755106498),(1229,1040449725382910154),(1230,1058449279075868826),(1232,4612231017210393067576),(1233,71032730812578761746538634),(1235,1026937277300465858),(1239,64080595611984007657504902),(1241,14765744323),(1242,3383607),(1243,972895731106177177),(1244,684599373853933590),(1245,12765628834750780792858),(1246,3449175),(1247,3383639),(1248,3088727),(1249,8486430115490425069607),(1251,8486322025257252274310),(1253,2454451367624075750038007896727566),(1256,1040432131183337622),(1257,3416445),(1258,52230762151962),(1259,932341340804694166),(1260,932333094467510411),(1261,932347937941610635),(1262,932341891634380959),(1264,3407934),(1267,788217906391629963),(1268,8523413693231168536710),(1269,842261101920067731),(1270,133606032556210),(1271,16309330098),(1272,492728548786953075409384194062),(1274,3506238),(1275,986391133402873998),(1276,986407080079843475),(1277,716150965162065966),(1279,842260551895662682),(1281,842269348257251467),(1282,14430003350),(1283,3547192),(1284,819754099772031039),(1285,2535600817311215543840439949131810),(1286,1058470170803527855),(1287,1062978718233223343),(1288,118761685926023),(1290,30239120105494),(1292,986406526632845459),(1293,3383631),(1294,3416411),(1295,2842967),(1296,34760011924706101771681818),(1299,2941271),(1301,1035945575462789254),(1305,990912328639307915),(1308,1040432130981970062),(1309,6752292044734167334958),(1310,8929260079443331440723),(1311,599229175598796675348692066443),(1312,15503745190),(1314,13208413754460270542886),(1317,783706608773414958),(1319,16309330130),(1320,932347939015483531),(1321,1035923583082487942),(1322,599233709292125307270466224332),(1323,14020615495787379368038),(1324,3481969),(1326,129206173802669),(1327,11677859903),(1329,1094504467595583690),(1333,25300820024),(1334,3800457151938784780302),(1337,21475614776),(1338,3383667),(1340,118761685803158),(1342,563013731270246456),(1343,1022640630961644136171813126228),(1346,68916852360328079795093698),(1347,932336942892302471),(1349,102816753819802),(1351,37783396497499936804012088),(1352,986391133470056590),(1353,1058466873409224843),(1354,1094503917638443174),(1357,1035926881885814886),(1359,833262149740863630),(1360,1058466873409495179),(1361,1035927977906790439),(1362,114359947468889),(1363,127008761258150),(1364,13651153631026661179442),(1365,427889797047304217),(1367,8929066404873044705419),(1368,10201014327),(1369,120960977551507),(1371,7158129430351393734795),(1373,208923115102300),(1374,1711436585998639196),(1375,986376289995858059),(1376,87421509361679),(1377,8634040080387332194393),(1378,932333094467453063),(1379,129207784136843),(1380,1058466322848465038),(1382,309521584070567438007828676663),(1384,13872496541113814548536),(1385,87421711761550),(1386,7158160953350030549130),(1387,69822624248208381566926986),(1388,4243179011357148635162),(1389,101716571013289),(1390,3473470),(1391,12322888959833724805134),(1392,950347492976967827),(1394,3481963),(1396,103915594293390),(1397,96218677321870),(1398,233662126628944),(1399,14698438810),(1400,1026937277166207111),(1401,103916131229846),(1402,12214829119),(1403,1090000317138518221),(1404,968375087236645023),(1408,1711436585461702748),(1409,113812742348942),(1410,1094495120404332698),(1411,1657393389933256784),(1412,3449191),(1413,1040449725315760270),(1415,968376734960574611),(1417,66195846712790655993757830),(1419,936862535503962271),(1421,114909636640910),(1423,1026940026482163906),(1426,119307683184790),(1427,12416557208),(1431,1026942225773822146),(1432,13872496542762007986201),(1434,599233709255209296722970951818),(1435,6899884020519520125071),(1438,932352335920947295),(1441,932356186829086879),(1443,6862977020473640075402),(1444,69520134534379144305860742),(1445,8486326530506415587462),(1446,125908712800351),(1447,116010826260627),(1448,119860592836703),(1449,8043708237934213775455),(1450,65894242622823140103864415),(1451,4908875494824631283617992176525458),(1452,981897980679020598),(1453,981897978665754648),(1454,1094477526070509718),(1455,119861130412127),(1456,125908444364895),(1457,7896134285344537362527),(1458,1094477526070542490),(1459,117661570195551),(1461,1053959974374162527),(1462,963883581632667694),(1463,117661569515615),(1464,1491007),(1465,788217356300238983),(1466,87971601793159),(1470,842269349196808334),(1471,87421510361227),(1472,134702859387036),(1473,932333094467453067),(1474,128107870232736),(1475,1094495120471548054),(1476,599232500292500697545736077446),(1477,1094498968963555482),(1478,102815008759955),(1479,1058466322915647686),(1480,8929264583050610270409),(1481,73148092724462484783751307),(1482,120410617782426),(1483,1094498968359362743),(1487,986391685037965471),(1488,1657386792259280913),(1489,37782916783066031587999818),(1490,71032730704473676240208006),(1491,13356005721448725102666),(1492,1026940025743884441),(1493,1094477526137757862),(1494,824246703410618515),(1497,114363102093451),(1498,1040450275608092807),(1499,972895730300870791),(1500,1099011914909311159),(1502,8966176068551893532811),(1504,8560329705972183711912),(1507,1094475325906346131),(1509,71032730754029767500349595),(1512,127008760987814),(1514,842273746773524627),(1515,14295613486),(1516,932332544376094859),(1517,15237573616967099367498),(1518,1099011913835569335),(1519,463045192032726535539801505838),(1520,8043618171438351753274),(1523,8966176092744169717970),(1525,7158178974346951868550),(1526,129758144512139),(1527,6457076578413041500272),(1528,70126220951341723301773506),(1530,1094478076094898330),(1531,73450729886136926427529384),(1533,8929260026118024339561),(1534,114363102224523),(1535,1044962122311327951),(1537,1058466323519676623),(1538,122407908650548009959440401),(1539,8670987639222433071242),(1541,118761685672083),(1542,2454451367623817491130021256298518),(1546,1094493471136465043),(1548,87421443293326),(1550,569498362639491122309402132527),(1551,133604757094517),(1552,126452159619177),(1553,134156727894067),(1556,990912328437588107),(1558,1040449725315375251),(1560,824246703410593945),(1561,842273746773598355),(1566,824246703410593939),(1569,783675269268750361),(1570,2974031),(1571,824246703410585742),(1572,58639691477383589835980938),(1573,58639654547857848767987850),(1574,96217938968721),(1576,58639839069354977142194310),(1577,102815008792718),(1578,936862535235526815),(1579,73450729886136376067539078),(1580,463036121841916483860019986446),(1581,118210788794518),(1582,1657386792527716369),(1583,6899902026121131114550),(1584,1058448728716075162),(1585,69521167570066619963170950),(1588,3547195),(1589,1657391190910009447),(1591,563012083009683536),(1594,4612194984015730278474),(1598,4612194984015327379512),(1600,29058916408),(1601,12215115839),(1602,427872204525608982),(1603,4243179011357081280534),(1604,103915862720668),(1605,103915862761628),(1606,6899906535768877908119),(1608,873796744135131270),(1610,8966135548799832473746),(1611,8633913992245169840270),(1613,7932924197847889428614),(1617,563012083009585211),(1618,1040432681274695830),(1620,7158124910807975280774),(1621,113812541137055),(1622,6789226075725204021383),(1623,8523413684433464967302),(1630,6899888524119080394894),(1632,8929206034604978520210),(1638,6899798441129537486876),(1639,8080642278820653785222),(1640,125908511481958),(1641,8670811988390866796691),(1642,7932924206644854997131),(1644,127008760782983),(1647,13355924648408021327914),(1650,56524034363530048621887623),(1651,7158165463547197513866),(1652,8634062630277010899082),(1656,1040445877024710791),(1658,133605830336563),(1660,842260551895662712),(1663,16242221173),(1665,124806650757288),(1666,8412557571359201657000),(1667,581900129672843494267743715462),(1668,8929151952371149840465),(1669,133049028092016),(1671,8670843516337842946223),(1672,15772180667),(1673,1094495120471548039),(1674,4908885406505379406583762569609350),(1675,68915671624569631903293594),(1676,896317493198766215),(1677,1094477526137757831),(1679,73148683042805687247913099),(1680,58639654547858948816560266),(1682,8486466158036507517062),(1684,4908885398647324667572932530233478),(1689,87421711728782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908857 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac39580a70641 0x7c2f2850b0312 0x22944598255165e 0x1dc42e8891108e) (w 0x2a1426540778086 0x8440f81490626 0x26cc00f888d1152 0x57c5d0862c8043)) (q (w 0x6240ff818d0b96 0xec403140a7803e 0x1222031c01f04e6 0x14820ffc01f043a) (w 0x14a45f686030412 0x6d429381af0366 0x29c2bb806306a2 0x194c32a88cb14b2))) (q (q (w 0x26cc03285e50642 0x109c21a8189030a 0x1fc010850b03fe 0x10c03b8007003e) (w 0x52456c88248043 0x22c41a883130246 0x26cc0328021112a 0x109c00f800700fe)) (q (w 0x10c03b850b03fe 0x10c28581ff0866 0x82650c85208043 0x8762f2823b1129) (w 0x1e8c0688c870cb1 0x210c57789ff1326 0x24007801314f2 0x7c003821d06a2)))) (q (q (q (w 0x2f9c47d4013895a 0x4c2198343149e 0x8426884df09ba 0x4e021806500ee) (w 0xd4432a8aed00c5 0x1cac21383210812 0x6140c481ff1156 0x224400f85e50a16)) (q (w 0x211c5978255108e 0x1dc009885d1122 0x9844ab40138086 0x1edc43e85190043) (w 0x126c26b8553105e 0x2742ef85d30932 0x232c32889d302a6 0xb142f283210ca6))) (q (q (w 0x18e3cd800716b2 0xa3403bc5171845 0xa14062840d0b92 0x1edc2e9898b0a8e) (w 0x135c26c85d9105e 0x1032062c79b16a2 0x79c2a781b9152a 0x77c01981990ab2)) (q (w 0x126c60285190d4a 0x1ebc4c585d708ae 0x1c5ac82c5104e 0x84c2bc85251196) (w 0x170c2e0859b00c2 0x1edc4c541df96a2 0x77c2758ba1105e 0x84c5a885c10b86))))) (q (q (q (q (w 0xd2c430840c83bf 0x177c2e980c50a8e 0x15dc030806303be 0x274c4658a5902d2) (w 0x19443298655117a 0x2d6c04683210c9e 0x61c0c482130122 0x7c2f2850b030a)) (q (w 0x2d440038b59058a 0x18e00980430f36 0x29f2062c5e518f9 0x31410941df82a6) (w 0x1c5ac82c5009a 0x1e6c03184d116a2 0x5445ba40c58026 0x283c2b8821916a6))) (q (q (w 0x41c1a880e107ba 0x103421b84290b8e 0x84c286851711f6 0x2d6400f850101ea) (w 0xa240218b51000e 0x4c5a680eb00c6 0x14740bc4043818a 0x77a062c0f1136e)) (q (w 0x1e6c03184d10086 0x4c5ac8b51058a 0x1dea009c0070bca 0x76a021c34b085a) (w 0x2dbc00f81870f26 0x1a418a406389de 0x5240be8b6d1022 0x2dd407685850246)))) (q (q (q (w 0x142c49a84ab16c6 0xd441398b6b00c6 0x7c5b08b67165e 0x4c00d84ef16be) (w 0x2d9c597804301eb 0x10e0098b5f16c2 0x32141cb85b700ed 0x1cfc06f849711ea)) (q (w 0x13bc00f85e5030e 0x145c42a4077858a 0x16145b68bcb013e 0xec4302814916c6) (w 0xd44255831304e6 0x2d845b38b2f003e 0x321204fc48f16be 0x16c439f825d01be))) (q (q (w 0x27c21684a708b2 0x142c16284ef16be 0x6c03f8b6f00ee 0x2cbc00f80070086) (w 0x4c5af8b6116ce 0x6c277885e8087 0x4c02187b0813f 0xd2c227877a8087)) (q (w 0x6c03180f50a16 0x2d845af8b67165e 0x1cfa07ac0130f62 0x2dd40c388f5092e) (w 0x20440a48aa116c6 0x216c0af885f159a 0x6c03f84ef058a 0x3d457b83510f22)))))) (q (q (q (q (q (w 0x2d9c59787b10086 0x17940098b6116be 0x225a009c01f000e 0x22644a2876d07d6) (w 0x1c0c06881c30916 0x10e23185e5054a 0x3d60cf81a902c1 0x2e0c1fd815f8116)) (q (w 0x11fc3c2843708fa 0xd0c00f899b0d8e 0xd6406884fa82c3 0x7c59e8a0483b7) (w 0x87616a832083bf 0x7c00385e5030e 0x228c1f5887c8477 0x95622985b91a16))) (q (q (w 0x1dd2130c5e514fa 0x772132c8ab11ba 0x120465489d70282 0x23c62a830506e6) (w 0x9ce0ef801f000e 0x17c0e280db1429 0x61c0c487450e42 0x1c3ff851f003e)) (q (w 0x1a7418287e880bf 0x16bc12e8c0b0086 0x29f432785b7136a 0x22b443d823b09ae) (w 0x2ac40c285e50ee2 0x1c00f807f030e 0x141c486814f0d8e 0xfac3b6404383be)))) (q (q (q (w 0x32a206dc877113e 0x1c07086a9060a 0x241a0e2c1df003e 0x7c03f81c303b6) (w 0x3ec60a41db800e 0x36c44b4285803e 0x2ac40c2804303b6 0x1c00f807f030e)) (q (w 0x77c283890d029e 0x22cc13288a48087 0xa140e2804310fe 0x141c486801f030a) (w 0x135c13040438026 0x1dc4456887b038b 0x15e412a893684c3 0x3154334864e84ab))) (q (q (w 0x22c43f7850f14e6 0x36c2a381db04aa 0x21e206dc261003e 0x36c3b788a7038a) (w 0x1dd41f588aa81b7 0x36c43f88b3114a 0x24340a7804301b7 0x6140c385071562)) (q (w 0x7c03f801303be 0x68407a4043800e 0x243414285e901eb 0x53e0ef801f0a16) (w 0x68407d8c2d1649 0x7c1b88cf1024a 0x2ac44e586a0838b 0x10dc034869d0cde))))) (q (q (q (q (w 0x1e14070817d158a 0x714363827308fe 0x127458f8161075e 0x77c0a7848f0946) (w 0x1c00f807f0026 0x31400f41618086 0x5ec1e883fc818b 0x2ac406d4255803e)) (q (w 0x77c2858289018a 0x10c003801f00fe 0x58423680130156 0x175c5fd8d0a818b) (w 0x120448940db8baa 0x99624e801f02fa 0x2ac06dca6b01b5 0x7c03f8ab108da))) (q (q (w 0x29b43f64289800e 0x9940348289113a 0x123c25182731562 0x58423680ab018a) (w 0x7c03f801303be 0x293a062c043000e 0xd020a7c14f08fa 0x26540a784e5154a)) (q (w 0x2254668888d12a6 0x10c062834d1122 0x29f439640438026 0x3d2062c5e50c5a) (w 0x3ec14c40f5850a 0x2c5c65483ad029f 0x7c46681df011e 0x1fac0f787ee82c3)))) (q (q (q (w 0x15dc60581410d06 0x15b4603819d00d2 0x23341d6811507fa 0x7ec28d890d003e) (w 0x53c00f411583be 0x7be0d38ba4829f 0x2e34558811502c9 0xeb41fe8c0700d2)) (q (w 0x1c03f8161029e 0x7ec07a851b03de 0x7c0ef88cd121a 0x223c3858894822b) (w 0x4543b588751122 0x122405e8179030a 0x3d428d81ef01f6 0x77c2f281fb121a))) (q (q (w 0x22720b0c01f119a 0x1f2c422874f02c6 0x320437685d510e2 0x2c3c05d85b10b6e) (w 0x7c3c280e10342 0x7bc5878c0682c7 0xd4c23e81630a36 0x2bc43be83f9164a)) (q (w 0x123c0ef8275162e 0x23340e28507093a 0x10c0b084a31562 0x1c00f807f0026) (w 0x3344097888c82c7 0x128c55881631122 0x10c03f8161091e 0x10e009801f000e))))))) (q (q (q (q (q (q (w 0x109c21783ab135d 0x7fc05f80f5086a 0x454597850b1852 0x243402181df003e) (w 0x143c53f40bf8026 0x223c67f86e30892 0x2ffc30182db0682 0x1b443d080c31172)) (q (w 0x22446688895111a 0x14b40d9834d0a52 0x1c0da8527035e 0xf8c25684f50c4e) (w 0x4be00f816708c6 0x2cbc05f82430849 0x4c0ef8043025e 0xcc0df81e68087))) (q (q (w 0x13340b983fc8067 0x33c40d040bf803e 0x52464a412f8d8e 0x7c003842d1716) (w 0x66c0d28bd082c3 0x19e4340416399e2 0x1f4435086a30d3a 0x7a20dfc66f0402)) (q (w 0x5fc09181490d5a 0x22c1ff802b005a 0x4bc0b08163037e 0xedc1d583510f22) (w 0x30a40c380bf0736 0x6c01885fb165e 0x6fe00f80130086 0x58e67881a102c5)))) (q (q (q (w 0xd420e2c439127d 0xbcc18f86c702c2 0x2cbc61481c502c6 0x10c00d80310bf6) (w 0x1a320f3c01f0026 0x1e440b1805b0116 0x79c1b183511806 0x2cbc61481bf0a16)) (q (w 0xc400985fb003e 0x132a0dfc0430036 0x275c12c83b90926 0x2f0411c808f162e) (w 0x7c0038cf117a2 0x6c01880130bf6 0x14a40d785270086 0x293c0c741e7837e))) (q (q (w 0xffa0c7c4d1097e 0x1314290808b062e 0xee400f8a4f038a 0xd0428780f283d3) (w 0x63c0f4888f19fe 0x79c442837d0a8e 0x223436887a11112 0x6cc1a68891112a)) (q (w 0x6fc0da8527035e 0x10c00d85fb0062 0x21f2009c0070026 0x1e62021c85b09d6) (w 0x4fc0308c59072a 0x1a402980831182 0x14042738039026e 0x1e6c0038b5909a2))))) (q (q (q (q (w 0xd141a4849f16b6 0x4045a980d1067e 0xa1400f836b0916 0x3ce5af84a11722) (w 0x5a4553851700c1 0x26e44e98a590372 0x24419086510caa 0x3cc28581850312)) (q (w 0xdac24f848b01a2 0xcfc00f85e51722 0x1c5ac8349068a 0x2d7c2508b5100ca) (w 0x3ce109879b0026 0xd1400f8101023d 0x76c09f411f8692 0x140427380390106))) (q (q (w 0x4fe1098b5f003e 0x174c0b480331415 0x232c52c88270f5e 0x194c32a80fd13a6) (w 0x23419084570ca2 0x61c0c4809116b6 0x2d6400f85e5030a 0x3d2019c547000e)) (q (w 0x236250833f023e 0x146c547870900c1 0x4fc1df808d02a6 0x151c019850b09a2) (w 0x1e6c10980f3081a 0x2d44032837f068a 0xce0098b5f0942 0x3ce1ff817508b5)))) (q (q (q (w 0x12841b281151329 0x4c1a483450036 0x17da019c0330062 0x1c40487ed1546) (w 0x4562048c6e81fb 0x47e4568d0b0bbd 0x31ac2a38ba11221 0x19444e980c5023e)) (q (w 0x1794192865514b2 0x4fe2f28a7c818b 0x3f432d835914ad 0x6e44e98aa704a6) (w 0x16419285f70ca2 0x5c40ba84cd0782 0xb541a285e501a2 0x1c00f807f030e))) (q (q (w 0x520b4c46d0a02 0x560a381731952 0x13340bf80530781 0xcfc0b48869002a) (w 0x7c0c48349068a 0x14040ff8433086a 0x6840f740158942 0x5c426683bd02d3)) (q (w 0x2a4a0b8c01f0202 0x5c44348169028e 0x14040ff8435002a 0xd241a2833f003e) (w 0x5600984a10066 0x264c0468c870d01 0x5c600f8149028e 0x2a6a046c7f50119)))))) (q (q (q (q (q (w 0x1a740d38aa70226 0x6a40cd81a50d02 0xcfc35086a30fa2 0x31452b417388da) (w 0x194465789d302ca 0x14c26783250906 0x11b40b98abf0106 0x5c412c8069011a)) (q (w 0x40407882d50786 0x1c03f85e501a2 0x23600f8a1909a2 0x31600f822f0911) (w 0x274c52c8595023d 0x21a08fc6510caa 0xc9432a811f14b2 0x6ac0ec85410a8a))) (q (q (w 0x146c2b885770b1e 0x133c38480510906 0xef44f38259160a 0x2340b482d5028e) (w 0x2864062810101e2 0x128400a850b09a2 0xcfc00f80070bca 0x560198013068a)) (q (w 0x2dba031c0630035 0x1c00d807f00ee 0x1ec4031801f0f62 0x18e00a8443002a) (w 0x1fc5b782c518f9 0x1ec400385e509a2 0x7c00a8b6b013e 0x17dc3ce839680ef)))) (q (q (q (w 0xb14277873f01be 0x1fc5b784a90716 0x21e2858b850036 0x4c00f800700ee) (w 0x1de03180150f62 0x17dc42a81b90701 0x11a423581990c2a 0x262c32f85d70d4a)) (q (w 0x274c46585e10b02 0x194c2e085c3117a 0xc8453e864f0ca2 0x156c2cd837f0bca) (w 0x1ebc4138851058a 0x6c03f8b6f09de 0x4c00f800709a2 0x1dc00a809f0f62))) (q (q (w 0x4c00f8007010e 0x1de03180150f62 0x21e43684ef10b5 0x1794268806514f9) (w 0x23600a87b10b72 0x132c0bc80b90879 0xb1456688110292 0x23400d807f09de)) (q (w 0x7c0038077010e 0x1ec40198013068e 0x5600a809f00c6 0x219a031c1cd003d) (w 0x3cc00f4077872e 0x236009801506ca 0x1c404681190a15 0xd1c1a2833f0942))))) (q (q (q (q (w 0x1c600a80330026 0x23644f81291159 0x125c6428cf511e9 0x1fc00d85e501be) (w 0x1cd2062c007003e 0x1d1c0c9836918aa 0x3143a4874b0e66 0x1c0c382d500e2)) (q (w 0x58c05f83b7025e 0xcc2808c29038a 0x7c00a8013067e 0x7c0c3808c818b) (w 0xda462a80fc811b 0x3143a786a101be 0xcfc0e28163011a 0x6c0c382d50026))) (q (q (w 0x30a4003807f00e2 0x7c00a80330a02 0x33c462a8cae818b 0x4c00f800706ce) (w 0x1ac02240f3802a 0x1ae2f284970f56 0x61c03581e30e91 0x2f6c327406b803e)) (q (w 0x2294455823b0a1e 0x23403588af113a 0xedc062846d01e6 0x6c28080bf0736) (w 0xb5403880150066 0x1ae003801f030e 0x5e459885b705d1 0xc9432988cb0036)))) (q (q (q (w 0x1c2f282d50786 0x10e4265806b00e2 0xfe41dc812f0286 0xd9c0198b8f01e6) (w 0x23600a801f0026 0x1ac0198605003d 0x22ac63a88b2817f 0x134405f808d114a)) (q (w 0x4bc0a184390996 0xfe4286839b0772 0x7c1b380f3171e 0x23601980150026) (w 0x130421c810902f1 0x1b1c12a87850116 0x4c1a3801f000e 0xcc0358071002a))) (q (q (w 0x17fc0d040c5811a 0x3141db86d10bde 0x4c1a2801f0bd2 0x3072062c0150066) (w 0xe2c48986a90116 0x142c61481c5091e 0xd241a3833f003e 0xcc03580150026)) (q (w 0x95207ec0c5011a 0xcfc00f86c702be 0x23403580150026 0xedc2ff8168811b) (w 0x2fc28585e9011a 0xcfc00f80fd1752 0x540098349068a 0x1a82046c03300d6)))))))) (q (q (q (q (q (q (q (w 0x7141c589130116 0xcfc00f850b1852 0x540098349068e 0x1a8207ec03300d6) (w 0x31405f85e91276 0x5400f808d01fa 0x2e3c236408d80d6 0xcc009836701e6)) (q (w 0x36c062c08d002a 0x234038801b092e 0x23c62c87ec81b7 0x208c0a4817b00d2) (w 0x202445780df190e 0x1c16a80db10de 0x1ac0388015003e 0x36e1e18033011a))) (q (q (w 0x16c0a18ae1127d 0x30a40628b8f0116 0x36c285838b1226 0xd241a3833f003e) (w 0x1c400a80330026 0x176a02dc08d00d6 0x146c36882550116 0x142c2f4816309a2)) (q (w 0x23402d8ba9017e 0xcc00a807100d6 0x4c19f83450692 0x13bc3fb4013803e) (w 0x1d0200ac0070ff2 0x2eda019c73f09de 0x7a02dc01f06e6 0x7dc00e406b93ce)))) (q (q (q (w 0x3c43238971023a 0x4c27b84ff003e 0x1c63b08012803b 0x49a046c4fd0025) (w 0x100c00f81871562 0x1c5ac80bf8026 0x36e0c58012818b 0x1c5ac80f38592)) (q (w 0x3f6026821316a2 0x5e4013804f01e9 0x128c0788c5b0c8e 0x2d7c00f80fd16b6) (w 0x84c3cd80c501d6 0xb240c640fd809a 0x392084c00716b2 0x26dc32381790c86))) (q (q (w 0x4245ad84a301e2 0x18406280fd02a6 0x2d445af801f0f36 0x7a026c04d0426) (w 0x4045a94061976a 0x3165af801f01f6 0x22aa072c071112d 0x334414a40fd84c2)) (q (w 0x77c009840f0a5e 0x36c07288a48213 0x100c2f287cd1842 0x1c08682d50026) (w 0x466284801281cb 0x5ec07a81451929 0xfd408c801f000e 0x53c214805b090a))))) (q (q (q (q (w 0x4c20789a7163e 0x13408486c703be 0x2254079888c823b 0x47444887ff1112) (w 0xb5432e40f3800e 0x3c43a787470e96 0x7c00385e50196 0x4240ef80130806)) (q (w 0x16c01b81208197 0xb7425180f1030e 0x32c0da81af0e8a 0x1044209801f000e) (w 0x32e02680f30026 0x7c0c280e501f9 0x3ce003810d05aa 0x7c34e89d901f9))) (q (q (w 0x2ac07240fd809a 0x47602680cb08da 0x2c7c0a7805b01f9 0xb54079811d111a) (w 0x2ac0ef840f000e 0x4c02680cb08da 0xcec09540f3821a 0x100c247849d163e)) (q (w 0x4c23680ab081e 0x1d2c55883ea821b 0x1d443a187490e6e 0x1c0c281870e5e) (w 0xb1407e411d803e 0x12bc3c740fd9156 0x1d342a385b90226 0x1d443a387430e92)))) (q (q (q (w 0x11b405584030e9e 0x13406580f30026 0x127c1fa86468157 0x103c0a780fd0156) (w 0x47403f805b0026 0x77c065810d01e6 0x2ae003801f009a 0xb7401b80f10241)) (q (w 0x2ac0da81af0e8a 0x43402d80f3023a 0x104c00f80070196 0x1340ef80130822) (w 0x51434e403781a6 0x2cf453c404d8282 0x840d140ab803e 0x165c2be857b0cbe))) (q (q (w 0x32e16280da8043 0x4c20185e50539 0xd0c597819681a7 0xdc00983910866) (w 0x3f6268813e81e7 0x23b2086c513003d 0x43434e81138202 0x115208ec01f1432)) (q (w 0x3f408e811f891e 0x22ac45482c51a16 0x3cc00385e5100a 0x22b44468119006e) (w 0x228c651882081fb 0x15e426c8104823b 0x29c55e85510b02 0xdc256813b00ce)))))) (q (q (q (q (q (w 0x7c0c48185040e 0x19c06988a480cf 0x29d40098403023a 0x232c32889d30c9e) (w 0x8ec32a8a590ca6 0x7c0c3800705aa 0xb7c14082fe80cf 0xf3c21a83c100b2)) (q (w 0x19c0a484cd0996 0x4c00f800709fe 0x19e07e8463006e 0x2292053c0db1145) (w 0x29c09f80db0b72 0x2cbc1c4849f05aa 0x7c00384d107ae 0x3cc07e80370026))) (q (q (w 0x22bc16280a681a7 0x2072053c007100e 0x6f40038803047e 0xf3c1e0406580ca) (w 0xdc00984cd021a 0x52403286ae820b 0x65c20d80a7020a 0x4c201801f01a6)) (q (w 0x3f40798067006e 0x1a1427b89b280cb 0x19601b801300ca 0xf0c4dc809901c9) (w 0xe244ac849f01a2 0x7c1eb8b2f0726 0x202c42580370026 0x172c0104067800e)))) (q (q (q (w 0x19543e68a590aa6 0x29cc24d84990ca2 0x61c3bb875100e6 0x100c00f85e5030a) (w 0x21243e788a70026 0x202c16288b11126 0x48c30c4021800e 0x22c44128269020a)) (q (w 0x19c003880b058a 0x194459802108da 0x412039c0fd01e6 0x19c01080730292) (w 0x11b407e8037003e 0x8603288b301e6 0x62455f82310411 0xd241a68419003e))) (q (q (w 0x8601b80130042 0x104427b80ab165d 0x2c7c2e840658026 0x104420781df06a2) (w 0x8401b80650026 0x52408081dc80cb 0x1f8c047817b02fa 0x2214287805f020e)) (q (w 0x223406183d317fe 0x14a444887ff1112 0x149c0d7852d0366 0x841f18065036a) (w 0x118c01b801f000e 0x27c6378b6e8043 0x1344010840316d6 0x21041a8405f8026))))) (q (q (q (q (w 0x31bc41e4065911a 0x19426884031096 0xdc26e805f0822 0x2252033c01307ae) (w 0x19c4cc888918de 0x104403284d10806 0xf5c01b84dd00be 0x2b34408405f8026)) (q (w 0x1ce55880da80cf 0x4a04cc0bf0029 0x20440108b6b0546 0x4140a4801b09de) (w 0x17c01b801f0132 0x27c0108b6f16d6 0x10b460f40998042 0x321402288f504ba))) (q (q (w 0x1d2c55880df092e 0xdc00f85e5030e 0x2014455802110d6 0x103c2088065000e) (w 0x2b12022c0990026 0x81407085910052 0x4c208801f03fa 0x159428681608053)) (q (w 0xa4175864915ca 0xe6c0918149103e 0x228421684c70996 0x1143c88c290d3a) (w 0x17c207841100ca 0x4c04c801f006e 0x1c16288048053 0x2b34548881e814f)))) (q (q (q (w 0x22c01488a9014e 0x11461487910d3a 0x17c01b801f115a 0x2014455802110d6) (w 0x103c2088065000e 0x2072014c0130132 0x100c5834045959a 0x16dc32040658026)) (q (w 0x20744d385d5085a 0x296403288891586 0x194c32a88f11196 0x2640108a730c9e) (w 0xdc4d980290026 0x200a032c2c500be 0x1c16a806501b6 0x3b460c40658052))) (q (q (w 0x131c64a83f30342 0x1c4d38791085a 0x7c4d98c290026 0x222406587fe814f) (w 0xdc0038065014e 0x196014809900be 0x224445280a700e5 0xdc00380651012)) (q (w 0x196014809900be 0xb1406580451145 0x1fc010801b0052 0x116032801f000e) (w 0x1c40480730051 0x24ea032c045114a 0x1a840328073830e 0x11444889a70f22))))))) (q (q (q (q (q (q (w 0x7c04c8c290026 0x11602f80371366 0x2aac1ba87c90f99 0xa420185e501ca) (w 0x22544d387910fa2 0xdc61480131366 0xb2400f809900be 0x202c010801b1166)) (q (w 0x1143a88007008a 0x269c3c887d100e6 0x30a40098045112a 0xdc4d9801f0132) (w 0x2c0c0bd402180be 0x52426683f307e2 0x17c01b801f0042 0x1032010c0130132))) (q (q (w 0xb24033402980e2 0x6c3d8808709de 0x3d201bc015013e 0xa2022c57717da) (w 0x2c7c34983d914c6 0x2d340108013093a 0x165a014cb5f01d6 0x29640308517008a)) (q (w 0x29cc0388655081a 0xb2407580130806 0x2d7c010800716b2 0xa61098b510052) (w 0x136c53a833d1551 0x193c06a849b0a4a 0x321c04e818d0c7a 0xc42f280910642)))) (q (q (q (w 0x9a40a982c90f36 0x1e640038b590086 0xb242f2811e808b 0x2b202fc00716b2) (w 0x10641ed89d50246 0x7c0c28013041e 0x302c06480c080c3 0x5a4062842b026a)) (q (w 0x18420a8231008e 0x1140c2805f0d72 0x1e6c0108013003e 0x2d440758b4d16be) (w 0x2d6c014804304d2 0x1e640038b59011a 0x2c7c68980f48087 0x10cc1d883bd149e))) (q (q (w 0x11601089b31216 0x2dbc28b8ad110a9 0x9742db88cb0b5e 0xc8464280cf0ca6) (w 0x37c27780210bca 0x1ec424b80150592 0x23402180450036 0x10c04680450066)) (q (w 0x28640898168808f 0x7c2818509021a 0x17e01089b30026 0x2340218047006e) (w 0x48c3e08aa8806f 0xc84327861714ea 0x9a43a785e505aa 0x1ce43a680070e6e))))) (q (q (q (q (w 0x10c02380370ea2 0x5145bf4037811a 0xa60148b5a8087 0xe2446b807100ed) (w 0x10b41a88b6f0726 0x132c5b080330f62 0x2bbc189808d008a 0x4c00f80290292)) (q (w 0x312014c021006e 0xf6424485710436 0x841a8843f079e 0x2d7c35c80eb169a) (w 0x10c5a940458026 0x2c3c022820f0462 0x2d4416480e70a12 0x1c5ad8b5f16b2))) (q (q (w 0xa401b801f0026 0xbfc10d819c8087 0x11601080070502 0xbfc20a82170129) (w 0x2c07d80b716c2 0x5e40bd8023008a 0x4c27f84dd00c6 0x8400f814915de)) (q (w 0x85c2258b6c808f 0x2aa412e82ff03fa 0x193c24b8a75109a 0x62438e823b11ea) (w 0xb24010801f0bca 0x1863d885b9002a 0x5e45ba80b90089 0x27c043806100c6)))) (q (q (q (w 0x132c20d805f0066 0x10c0a48aef008e 0xa601b801f0052 0x220c40d8837018d) (w 0x28540e181c10376 0x41c3a54033990a 0x894019874f0e8e 0x154068850d132e)) (q (w 0x5ec0be810b158e 0x5a401e8085046a 0x1fc284828500b6 0x103c00f80070a06) (w 0x42401080130822 0x71a019c02903be 0xce42938567085a 0xc41db86d11182))) (q (q (w 0x103c01080330036 0xce00980290822 0x5ec585851b158d 0x8400f80850776) (w 0x122a01bc0130a12 0x3ec498804387ea 0x77c02d803702d2 0x8400f85030a12)) (q (w 0xa4018801b0026 0xdd456440378066 0x30a455981690116 0xce4293851b165e) (w 0xcc01b83b70da2 0x10442078021003e 0x7a019c0130052 0x16c0b4403793b6)))))) (q (q (q (q (q (w 0x344400f8b0f0a06 0xcc01b80210026 0xc408c801b0052 0x1b4429388f8806f) (w 0xcc01b8149076e 0x7c014840f0822 0x3062014c0210026 0xf64531837b004e)) (q (w 0x25642148351079e 0x8400989b718b6 0x3c425180eb169a 0x2d52019c01f16be) (w 0xcc25189b70c86 0x3c40bc8c19009e 0xa400f818716be 0x2bc01381a88067))) (q (q (w 0x13c260801d090e 0x61c3028c1902f2 0x128c00f80f114f2 0x1eca00ec02900be) (w 0x23045b680691386 0xef4035831302f6 0xa40c38007028e 0xcc00e8021003e)) (q (w 0x249410187b2800f 0x2db4034812313aa 0x3b42c28c1902f2 0x214400a8029030e) (w 0x13bc408801f104e 0x56019801d0036 0x51c1de80070709 0x13bc010801502b6)))) (q (q (q (w 0x61c302801d0036 0x1e0198029003e 0x3b45b184fd1541 0x1c0a48b8d02f2) (w 0x840098033003a 0x1e00f8029030e 0x128c07880430c8d 0x1c00f80290026)) (q (w 0x24ec0b440158036 0x149c4cc8c291566 0xc41db86d10672 0x61c003840f002a) (w 0x84009801f0052 0x2e9a009c707000f 0x1c48f4015873e 0x7e00386c4803b))) (q (q (w 0x27c2010c27d0f89 0x1c244848b0836 0xc610a819c8053 0x154496403385fe) (w 0x1c239403797ea 0x11600384ba8087 0x12da023c0070971 0x1c23c404f800e)) (q (w 0x17e003847a80b7 0x12f2030c00708e9 0x1c1f64063800e 0x19e00383e880cb) (w 0x2382035c00707dd 0x1c5d14071800e 0x1de00388e280e7 0x5aa043c0070bcd))))) (q (q (q (q (w 0x1c037408d800e 0x24600386be80df 0x99a04ac0070c7d 0x1c4724099800e) (w 0x27e0038560813b 0x94a003c00712cd 0x9dc158819f0046 0x2ae0918062814f)) (q (w 0x17a016c02d1a31 0xe6c02740af8836 0x8e0118642816f 0x11205fc2cb0b45) (w 0x5144b940c1825a 0x3160058ab68187 0x2c614980b10505 0x1faa063c2d3000d))) (q (q (w 0x1d5c5a540c9803e 0x33e68d8b568197 0x18a069c41b17b9 0x66a06ac5a511fa) (w 0xaec15b81d104ee 0x37e4e08b3081b7 0x92a070c4e10611 0x16e406f40e59916)) (q (w 0x2bac00640df8f1a 0x2ca073c21516fa 0xc2c2d2859f050e 0x9dc51f819e8167) (w 0x52468a822d05fe 0x3b60e9854281d7 0x9dc17d8af30961 0x3ce0e8839881e3)))) (q (q (q (w 0x2cc207ac39f0235 0x33c15d40fb8b72 0x18a067c1010282 0x16412b40fd883e) (w 0x1a417041058442 0x2fc2083c833129e 0x41410f41098d32 0x1e15f8006820b)) (q (w 0x3a2085c41f00bd 0xc4419140e9810a 0x44e46d801c821b 0x26208cc30d0039) (w 0x184402f409989ae 0x47e188801c823b 0x24a090c4310039 0x93c06282ed0282))) (q (q (w 0xc0c18086068127 0x101c2028666818b 0xc9c1678034824f 0x281c36f403589ae) (w 0x4414b82b68253 0x4ae0e4888d1a0a 0x1341888007056d 0x3d2097c1d105e2)) (q (w 0x21ec1ad84d7083e 0x21ac03480eb10b2 0xc44088817f13ae 0x146c2b788a1003a) (w 0x1dc40978b651152 0x4ac11b822d0606 0x74c44c81d11082 0x210462840f5915a))))))))) (q (q (q (q (q (q (q (q (w 0x47a07ac0f503a2 0x3d60e880f5009a 0x2fba095ca03023d 0x8b4125812f97aa) (w 0x4ac07a80110466 0x4bc54f4011852e 0x41a097c12b01ea 0xbbc15e4107873e)) (q (w 0x3d41888011025e 0x352008c0f50576 0x48c450839f0a1e 0x5fc49088591132) (w 0x1a7404485911472 0x107c095825d04ee 0x21ac00882df10f6 0x3d45ae88a90222))) (q (q (w 0x1a72008c0f5057a 0x4ac13b82f516e6 0x3d41888011057a 0x336451c4011803a) (w 0x1a7402685ea81ab 0x13600880f901fe 0x1c63ca831100e1 0x48c3ca83110119)) (q (w 0x44068804d05fe 0x1a40418070809b 0x1341588253014e 0x13600880d11082) (w 0x13410a8ad5023d 0x133a008c0111082 0x1f1c674404d8176 0x184a038c00b0296)))) (q (q (q (w 0xd6c085408d8436 0x3d609e8d16814f 0x214085c21504a5 0x4ae10b856e810b) (w 0x1732032c40900c9 0x2d1a097c1eb1516 0x74c4f4800319b2 0x294420b83d48277)) (q (w 0x2d7209ec08f04a2 0xc9a09fc17d150e 0x52e3e982b7057e 0x143c3f38abb0add) (w 0x52c12e82f50b4a 0x263446386d90de6 0x107c023869b0d2a 0x1fbc26b831b0fba))) (q (q (w 0x4fc28d87e50fd6 0x292c35481390eb2 0x5043ef81451476 0x1f543e981230292) (w 0xea09fc0790616 0x100406686ff03f2 0x2b5c0eb8541005e 0x4fc0be8cf106ea)) (q (w 0x50451d8a4b0d52 0x1f4c18587d5028a 0xc1a017c0790fb2 0x2af43f6403b9886) (w 0x18bc09fc68713a6 0x1d6462184d701a2 0x166c24687df030a 0x1cd43f7830b0faa))))) (q (q (q (q (w 0x5ec51d81030fba 0x52e3e980f90d52 0x1fac5b2850917f9 0x28ec354817b0296) (w 0x1f4c18587d501f2 0x2bcc4c784b08297 0x22c35482fb04ee 0x52c0bc8bd902fe)) (q (w 0x1f4c3ec830b0faa 0x22c07886a88297 0x6040778bd902fe 0x1f6c3ec802f0296) (w 0x1e418587d50fa6 0x22e187802f861a 0x3c617b8ae904b5 0x52e186807f00f1))) (q (q (w 0x16d45be80811041 0x1b1c158825b0036 0x277457582530876 0x1b845fe834706ce) (w 0x3e40818c4b00ae 0x23c655830b01a2 0x31541a98b170736 0xc2c40f4081895a)) (q (w 0x26343798b010022 0x2044eb8123008a 0x53e2ad8b170736 0x27fc0e881950b21) (w 0x1e1c40a415393ae 0x275c5d981530d5a 0x54e0478cab0616 0x3a41298c8d1029)))) (q (q (q (w 0x54c625805717fa 0x32ac185855b029e 0x312a02bcb17011e 0x32ac0a9887901d2) (w 0x7444ff414f811e 0x312c40a89d71242 0xc2c0a788cd0082 0x2482020c08f1956)) (q (w 0xb4419340f381e6 0xdfc2c385191046 0x2ec04d89d11456 0x1e944068151125e) (w 0xf34145844d01e6 0x55c2ef85e10452 0x231c30786f302b2 0x48c022869b131a))) (q (q (w 0xc2c4668c4b13ae 0x31540aa808f1956 0x53e2568b170736 0x5c463860f0069) (w 0x1d240228ca90d36 0x275c60c81230282 0x1f0c41d80811406 0xc2c0a7881d110e)) (q (w 0x2c5c1cd808f1956 0x3ca022c0570082 0x1c9438b88cd1896 0x32ac1858057008a) (w 0x86451c4045811e 0x32ac0818c4b08ee 0x23c58d8057811e 0x2ec04d836e8103)))))) (q (q (q (q (q (w 0x312c4eb8ca90286 0x32b20a7c08f1956 0x83417a825b03e2 0x7442c882510d5a) (w 0x23c6558c4b13ae 0x53c05d89d082a7 0x312c4eb81531952 0x207a0a7c08f1956)) (q (w 0x3c20a9c81d18de 0x8540428aeb0562 0x216501813d028a 0x2040a7800b02a6) (w 0x52c18580450806 0x1160458079011e 0x2e005808f0109 0x26fc00d8353015d))) (q (q (w 0x33545a184c901a2 0x51c1dc81ad0d92 0x207440f8be1160e 0x22c18584030016) (w 0x20626880790296 0x204074800b1029 0x22c03c814b0616 0x22c03c814b029e)) (q (w 0x15c58d80408103 0x11426b80810ab6 0x22c03c808f0296 0x5143ae404182aa) (w 0x23c185896f0072 0x614005875c8073 0x32ac1858c4b0072 0x52c0208079011e)))) (q (q (q (w 0x3cc0a740398116 0x6143ae8a03008b 0xc2c020803902fa 0x22c0a58079011e) (w 0x209404780448073 0x275c0be806d0616 0xc2c4124041811e 0xe40208c4b0016)) (q (w 0x1e40478cab0296 0x28e4692400b8116 0x40c6258b7f00aa 0x31340478cab01fe) (w 0x52c04580790016 0x5046728ca88017 0x52c18588111052 0x5fc00580790116))) (q (q (w 0x2cdc045403980f2 0xaf4005830b1022 0x2240ad814104ee 0xc2c00588110072) (w 0x280c0a5808b00f2 0x2c408808b00f2 0x42c40840398616 0x3e40ad89fb0616)) (q (w 0x8f40a5803901fe 0x323400580790116 0x3e40ad8145042a 0x2c408803901fe) (w 0xc2c03c808b0296 0x2c0b383108017 0x27b201cc01d0017 0x2d94116812f1a06))))) (q (q (q (q (w 0x10614b81eb04f2 0x6740d08337172d 0x1564968183008b 0xadc15e804117e9) (w 0x3fc0bf404184f2 0x524036c08900af 0xbe017801c80f3 0x318a040c1451999)) (q (w 0xdc02a4085800a 0x22e08d800a80ab 0x15d2057c0051691 0x52468f40e99466) (w 0x42e1c7831081e3 0x2a08dcc0d0015 0x514694413d871a 0x39e0a280e68297))) (q (q (w 0x2e4a067c0cf15f1 0x5045ab414f829a 0x39e04180e682a7 0x337a0a6c14d0bd5) (w 0x208a0acc0630b3a 0x1aa0afc73905a6 0x27420b0ccdf188a 0x143428d85a504ba)) (q (w 0x1a403541638b36 0x2d40d085b482cb 0xef424484cb1922 0x5a648584331422) (w 0x5ae01b82211259 0x27820b8cd1b18ad 0x25c1884173943a 0xd6c287861482eb)))) (q (q (q (w 0x7940f085328307 0x9ec05a89d08317 0x322411b8572816b 0x2e34501866e831b) (w 0x63e0c380ef0b0a 0x5040c9c0890cdd 0x656501817902fa 0x44431a83b5113d)) (q (w 0x6540c2876d031e 0x10444d8379057e 0xc3c3f283110282 0x2274185881b1002) (w 0x2e7c14b8308832f 0x1040cb887701d6 0xde40a0827702fe 0x200408888390cde))) (q (q (w 0x1f940ca81851406 0xc44185881b061e 0x183c01a889e81d7 0xe7c031869b118e) (w 0x21dc51e88970246 0x1e45ae80f302fe 0x3ac00b81d10112 0x65439181850eda)) (q (w 0x1efc41b8883189a 0x1d1c08888670016 0x206c18787e5031e 0x3ae40083110616) (w 0xe2098c13100c5 0x2a4000403987c6 0xaf40fc8d048153 0xaec59385290576))))))) (q (q (q (q (q (q (w 0x2f405c8040831f 0x2e613c8b97063a 0x2f66308c891339 0x1a7a0caca8b0961) (w 0x5fa0cbc0f901fe 0x66604481d104c6 0xf7c073821509c5 0x1cd405187ec8337)) (q (w 0x4c3f440a38eb2 0xac0cc88ba8027 0x6960e980ed13d2 0x231c0d6c15f064d) (w 0x85440e8cdf0d86 0x6840418a3903fa 0x2c18580ff01de 0x74c2368bc70a1a))) (q (q (w 0x9bc17141bb8622 0x27445ae80cd0446 0x74c23681bb194a 0x93423387888377) (w 0x339c49082170112 0x6ec28b85151042 0x2dc4188830b03a6 0x111425841bb8672)) (q (w 0x3fc51d8055028a 0x9e4187831116ba 0x34c04841bd9286 0x2d9425881fd053e) (w 0x9e41888037028a 0x8201bc00b073e 0x75c01b8a4b0282 0x135c28b87e7037a)))) (q (q (q (w 0x6ec3ac89430fd6 0xc3c18883390a1a 0x26c05c402196e2 0xc3c4a187eb04f2) (w 0x173413789d0806f 0xb406a802b0846 0x2c1f189e90276 0x25ac29480ed03a6)) (q (w 0x4ee0ba869081a7 0x9444e8828f0455 0x354013802b0846 0x14a409d89e9005a) (w 0xdc0e980ed12d6 0xc442568b710042 0x692010c00b07c6 0x35600583e30276))) (q (q (w 0x14f44f4802b031d 0x250c00583e30a86 0x84188859b01aa 0x4c3f3402b819a) (w 0x1d6426b87dd083e 0x292c0a081948027 0xaac00980ed8186 0x3544a1802b03ae)) (q (w 0xc3c18880210b36 0x28ec5ef402b8016 0x86c4318d04831f 0x75c0c780c3011a) (w 0x27a20cac7e3039e 0x2c1f18543005a 0xb40ca8012805b 0x3544a1800b0056))))) (q (q (q (q (w 0xc3c18880210b36 0x123c25180a28027 0x135c005839f0052 0x1f9a014c30f0eb2) (w 0xd7c0348029032a 0x5d408182bb03ae 0xc4406a89430026 0x4e010859b061e)) (q (w 0xe7415d81ed1981 0x2da014c1750206 0x23436e8a5d0aae 0x75c12e818f0b4a) (w 0xae15d82b7048a 0xc440eb82ab01d9 0x1fb2051c943061e 0x169453a86e301f6))) (q (q (w 0x1cd405182bd04ba 0x143401582bf019a 0x11b43ac84d70a4e 0x250c01487dd083e) (w 0x12b4188859b0026 0xea015c021061e 0x28ec39a80c304ba 0x1f7401580d101de)) (q (w 0xc4425689430052 0x4c236850d061e 0x58a014c0210b36 0xafc00d841f0252) (w 0x166c23685150746 0x4ec28a8ce70622 0xce4236802903a6 0x842cd83110026)))) (q (q (q (w 0x11b406a401396e2 0x2484044819e8043 0xa66308cd30a2a 0x3fc4f7819b15a9) (w 0x845ae827916ca 0x74c52081390052 0x68404486ac8057 0x19c093881e8077)) (q (w 0x4cc2f6860b06ba 0x1b0433d85571376 0x251c66f841d0842 0xf40418a3903fa) (w 0x2f1c069850d0076 0x2c40e8021073e 0x205c3d281d302ce 0x4ec00d830b101a))) (q (q (w 0xf628b80d28077 0x17b41ae80dd00bd 0x155c02780470742 0x58c05286dd0c22) (w 0x22ec20f83a30342 0x1ce401e882101aa 0xec28a8ce7019a 0xac3d2880d0036)) (q (w 0xc2c0e9813b1482 0xee0aa81670016 0x2d943e2805118a5 0x19e4a181390c46) (w 0x2b5c0d5821101e9 0x5d4081839d048a 0x29609c83548147 0xb4c06f40b79286)))))) (q (q (q (q (q (w 0xc3c3ee87350fda 0x1fac5de806681a7 0x2dc0688a3b01a6 0x250c09c81810146) (w 0xc4401d87d90fc6 0xee5b88013061e 0x5e405680491475 0x6145eb8c530302)) (q (w 0x12618789430272 0x5ec4f380891325 0x28e044862080cf 0x82c03381371326) (w 0x1240e9802b030a 0x4c5b8803b09a2 0x34ca009c3110616 0x4dc4c980ff0112))) (q (q (w 0xae18881350616 0x5fa01dc0571325 0xc2c188803b01f2 0x6145d6403b8056) (w 0xc4401d80891326 0x2b4a01dc93d0616 0x24f4015803b0106 0x20c629402b8622)) (q (w 0xc44052802a8077 0x25fc0b28c52814b 0xe7c20f805f0d16 0x2e41ad86a30d02) (w 0x3fc1d185691346 0xf8c05280d101f2 0xac01d81110016 0xbfa052c4ad0622)))) (q (q (q (w 0x2eb40c940ad81c6 0xec052818518a6 0x4c188802b16e2 0x22c560897c8057) (w 0x2cc0c583268077 0x183c47b86d900ba 0x1a6c34b8695118e 0x2440278073044e)) (q (w 0xe7c28784d7061a 0x61c61840738016 0x2c2400a83568117 0x19d433b86b50d76) (w 0x125424b806b0cbe 0x143c0bf810700d2 0x107c01d84d309aa 0xc44005839f06b6))) (q (q (w 0xaf40e8810a802b 0x1a0420f80728123 0x19844d180b90d46 0xe8c2b4873d0322) (w 0x2c1f184ad0cde 0x3fc07c81110026 0xac407240738622 0x8540a28c5105fe)) (q (w 0xc4407f800f0106 0x2940398196814b 0x13a039c02b0622 0x107c1cf86dd0aae) (w 0x1ed434086a307ce 0x13e12e82770cde 0x2a2c159824902fd 0x268c02782ff0962))))) (q (q (q (q (w 0xf8c25680410a36 0x29618881110016 0x2d744d1804f0121 0x2940a0810b0342) (w 0x4c00583e3095a 0x1cc18881110056 0x32f4048404f89ae 0x1cc027808903a2)) (q (w 0x13c044817f0622 0x1cba027c0730622 0x1da418880150116 0x1dcc4d1876f0ebe) (w 0xf8c25680410a36 0xc4408887651406 0x2a2052c00b0eda 0x167c2d2803f0b7e))) (q (q (w 0x1b640358cdf00be 0x1a544bf8ae5137a 0xe7c28780630d2e 0x3cc3b9876f083e) (w 0x5c0e8808916ba 0xd6c05281230102 0x1db43aa875f0eca 0x4440398a03009e)) (q (w 0xc34188800b0616 0x5e5b8802b0026 0x17c2027c1890e2d 0xd416581a3025a) (w 0x1bc193854b0b06 0x10245d08c5d00ba 0x6240c387170e72 0x231c3078a1b14b2)))) (q (q (q (w 0x2c37e86f30df6 0x203440b87a50622 0x17140d140358616 0x1ce2a4854b0cce) (w 0x1b4c46380bf064d 0x17c42f980731742 0xe8406040738016 0x155c02e806f00e6)) (q (w 0x2c204860d0cf6 0x17432b81ac80bb 0x6240c387170e72 0x203440b87a50622) (w 0x17842c185810616 0x4c40d80350bbe 0xac2568be10eba 0x5c40f830b002e))) (q (q (w 0x61c08b40358616 0x2f1c041815080bb 0x3440dc817902fa 0x208440f811b03e6) (w 0x208c08b815f1342 0xd6c01584ad17c2 0x24f401a896d0036 0x1ce400580131036)) (q (w 0x1be18880170616 0x17a033cc3d00cd 0x183c4de8157021e 0x2884023869b0d2a) (w 0x20c6234047883e 0xc2c40789391892 0x9fa039c93d019a 0x288424780a10162)))))))) (q (q (q (q (w 0xc44077896d0036 0x5e2040c30b1042 0x3bc03980810246 0x25b400d835b00de) (w 0x206c49e8be1006a 0xc2c256802b002e 0x5e00983110016 0x311c0a282d71495)) (q (w 0x44c18889eb1862 0x5c1878943019a 0x107c49987dc8057 0xd600583e30836) (w 0xae18881870055 0xc2436b808d0fcd 0x292c5c481ab0fba 0x97413681b914a6))) (q (q (w 0xadc15d80af05ae 0xc44256817f006a 0x1f94089800b07c6 0xd62cd8943061e) (w 0x274c10d861b0bc1 0xe6c1cf86870fce 0xd6c20f803b00be 0x3442d38a3b0fba)) (q (w 0x1f9408983110016 0xc3c3ac84d71286 0x4c2cd851b002e 0x1440c6808c80df) (w 0x1fa433e806480e7 0x1cc525807b0e26 0xec00a839b0fce 0x5d43ee835b083e)))) (q (w 0xd403480cb057e 0x146c03780af02fe 0x44c188800b0b36 0x1f844a180130fca) (w 0xac39a84d70fae 0x5600b830f0eb2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1515582),(5,639039),(6,1026919682631073931),(8,102816619552880),(9,127001982361663),(10,5756077774067190161471),(11,96215656783935),(13,1753174),(14,62),(15,47),(16,73148646203343692121759807),(17,1089990971020664967),(20,581890458266286577235151544474),(21,84121028878399),(22,69823804974937639165935679),(23,95662746484766),(24,7158178969948368552070),(25,58639802135330033620893830),(27,68312352412897085727064127),(28,207),(30,601709892007956807705922232383),(32,1094477526070411414),(33,1540279456911474758),(34,73449143448125039587704966),(35,284754017687187872765389783065),(36,8117391646832194723903),(37,4612231017210795671614),(38,986403780672512147),(39,837758052047732752),(42,8965964399369407094918),(43,824246153319137415),(45,1540279456911376406),(46,7896044221599736078394),(47,1540278906820018198),(48,1540279456911474710),(49,1558295504352788506),(50,12322933991431280402446),(51,56221802908629140711358522),(53,1504245711217672206),(54,824254949747802247),(56,8634062628076712738963),(59,3383358),(60,8080516178032161185927),(63,12215115830),(66,8486470650642897944723),(67,3539006),(69,100615985512601),(72,56524034377051842955886655),(73,4178656755611262944001057986052230),(74,3473467),(75,118209916428351),(76,126039482614154373561032730),(77,968374537145278527),(78,69520097474238018390523960),(79,188030850195478),(81,824254949814952071),(83,103367400792108542871592982),(85,1558330689328922698),(86,3793251355433514501473658677018687),(87,8486344547653704138899),(90,8966158051953823932563),(91,783713756874195007),(92,8966135553199758074039),(94,8670811983992618975386),(97,1058448728715944075),(98,68915745429563624255717533),(99,8120680473),(100,16241770610),(102,12416393279),(103,64986662715332832934453383),(108,112163609231406),(109,58639802162356030840946826),(112,995415926857171116),(115,8412557569709665673355),(116,1053963273782313099),(117,126453904359487),(120,73148683042805687247954059),(125,113643639274792352479641625),(126,12765664862997775466522),(130,73148646149317538956542123),(132,8560329705974331457736),(133,56523739179596072250032191),(134,2621598),(136,7932942225442484772927),(137,1491118),(138,4612194984015327518737),(139,963872585039945786),(140,55),(141,299615645461891783584133873686),(142,1932092074401251350),(143,158),(144,14362787926),(146,127008761389254),(149,1062978719843836079),(151,68915671633577930871070874),(152,12765556771658043711519),(158,2332742054721546701964535277076506),(159,12655250129627109883950),(165,599229174639565999459586367622),(166,986391134678147211),(167,8929210537654111821963),(169,599227965676834873488524435611),(172,60154584807748857885839356254906302490),(173,927821796849270862),(175,102264782405689),(176,264948790447315183715521740814),(177,111834013960417611940257874),(180,73450914502215694894686402),(181,73450877464594764998754476),(182,2914887338908084027406),(183,810743601982406719),(184,73450729886136926427529366),(185,2842686),(186,14429921343),(193,886401642377635721902182555727),(200,80273610948643),(204,6899906538517120073863),(205,4624869766891562727773359695814790),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(210,599232802819099002784970039455),(211,873793445264703622),(212,873797843311214726),(219,1026919682631073959),(250,1040455771757142191),(256,5608467799828595417175),(270,175934075502654),(271,1053944579064430763),(273,1053944579802652841),(277,1026919682966642856),(288,68915671633582329186009230),(290,69823878640316744065187990),(303,12416557119),(309,529894860848465757507018604630),(319,824256599015235647),(320,1089975025887764626),(348,7637740263871517638790),(352,96768768655499),(355,8929264565456276480169),(363,101167351849095),(367,986391685037899935),(387,34760233285634986286137366),(392,1294399),(426,87421711761558),(444,842274297670262931),(449,1094498966547349654),(451,1040455770481934478),(462,968376736571383955),(465,1022417731398590602),(466,8966158060200966676649),(468,1040449725516931207),(484,1040432681274704047),(499,111829881547431942942285874),(529,1040455771153162409),(542,1089988771796639890),(544,1089990970954113170),(560,8412710713540292042946),(566,16242262243),(585,116009685147786),(602,522480784197009458),(650,1058442130840871051),(653,16242229475),(683,3514715),(692,824246153117778006),(703,986391134678106271),(720,95667712679960),(753,990912328102273183),(757,842270998598467723),(762,15369650290),(764,7158160946752088260742),(772,13208332681419566997542),(776,3514711),(778,13208413754460270772294),(785,133602676686911),(788,783706608773414975),(797,279253966913945622),(802,85222285762590),(803,118208171548814),(806,80273610948675),(812,968361341193633816),(823,1035908187906162790),(825,3023183),(830,2744376),(832,1089951383434608754),(834,14497276099),(840,8523364137141049614495),(848,80273610948728),(849,1053922586415644778),(852,932332543839166510),(861,3416427),(867,15705358563),(875,284758551601733291994249576486),(876,3449203),(884,1040432681274720431),(906,7932924197847889485967),(921,684627416971264024),(926,824246153117777944),(941,102816485294234),(977,819735405792378934),(980,13651153631026661310546),(988,981864992377716826),(1000,80273610948732),(1074,569518917071996022524854132870),(1081,107214665932886),(1114,1094495120471548102),(1117,8929264565456209174663),(1118,3383655),(1123,3547457),(1125,3449209),(1129,3088753),(1147,3481959),(1157,1094495670428688586),(1168,1058448728514674830),(1180,1094475876803010707),(1185,12483674175),(1189,968374535870169230),(1202,1022435325195247754),(1206,968374535937318975),(1210,5866722219609308495918),(1211,119858981978175),(1215,3481935),(1225,837749804301860922),(1233,71032730812578761746538634),(1246,3449175),(1251,8486322025257252274310),(1256,1040432131183337622),(1264,3407934),(1268,8523413693231168536710),(1274,3506238),(1275,986391133402873998),(1276,986407080079843475),(1279,842260551895662682),(1281,842269348257251467),(1282,14430003350),(1283,3547192),(1284,819754099772031039),(1286,1058470170803527855),(1294,3416411),(1295,2842967),(1299,2941271),(1308,1040432130981970062),(1309,6752292044734167334958),(1312,15503745190),(1314,13208413754460270542886),(1317,783706608773414958),(1321,1035923583082487942),(1322,599233709292125307270466224332),(1327,11677859903),(1349,102816753819802),(1354,1094503917638443174),(1367,8929066404873044705419),(1386,7158160953350030549130),(1387,69822624248208381566926986),(1389,101716571013289),(1390,3473470),(1391,12322888959833724805134),(1394,3481963),(1399,14698438810),(1402,12214829119),(1408,1711436585461702748),(1417,66195846712790655993757830),(1423,1026940026482163906),(1431,1026942225773822146),(1434,599233709255209296722970951818),(1447,116010826260627),(1454,1094477526070509718),(1458,1094477526070542490),(1464,1491007),(1472,134702859387036),(1475,1094495120471548054),(1476,599232500292500697545736077446),(1482,120410617782426),(1483,1094498968359362743),(1487,986391685037965471),(1488,1657386792259280913),(1491,13356005721448725102666),(1493,1094477526137757862),(1500,1099011914909311159),(1502,8966176068551893532811),(1507,1094475325906346131),(1514,842273746773524627),(1518,1099011913835569335),(1525,7158178974346951868550),(1531,73450729886136926427529384),(1561,842273746773598355),(1572,58639691477383589835980938),(1576,58639839069354977142194310),(1577,102815008792718),(1583,6899902026121131114550),(1584,1058448728716075162),(1588,3547195),(1601,12215115839),(1604,103915862720668),(1606,6899906535768877908119),(1608,873796744135131270),(1611,8633913992245169840270),(1613,7932924197847889428614),(1639,8080642278820653785222),(1642,7932924206644854997131),(1647,13355924648408021327914),(1651,7158165463547197513866),(1652,8634062630277010899082),(1660,842260551895662712),(1667,581900129672843494267743715462),(1668,8929151952371149840465),(1671,8670843516337842946223),(1677,1094477526137757831),(1680,58639654547858948816560266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1908857 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x104363821b15a9 0x44c3f5803716ca 0xd64a1830f0fb2 0x4c18884ad002a) (w 0x1aac3044015802e 0x26c04c81b90fba 0xdc3118b5d0a1a 0x1f9400584ad0fd6)) (q (w 0x28ec09187590026 0xc444a18015028a 0xde18780170226 0xee005835b008d) (w 0xec3ee8175019d 0x5040a28a4b006e 0xac39a80150246 0x44c188875909ae))) (q (q (w 0x250c009830f0fca 0x8c4a54015802e 0x1f7408180851712 0xc3c089800b07c6) (w 0x8e01a859b1286 0x44c18884d10091 0x17a015c015002e 0x1f941ad80d1027e)) (q (w 0x8c20f800b061e 0x250c00a8139006a 0x12b41888013002e 0x5c00a80b70056) (w 0x19cc5d040138622 0xafc33e8ade802b 0x4441bc889b10da 0x7418688070042)))) (q (q (q (w 0x1f442d86811a12 0x1a404780890106 0x15c4218c50802f 0x46a015c30d100e) (w 0x5fa01bc2d3092e 0x5344038ad5002e 0x210c064830d18c2 0x21f4185882105fe)) (q (w 0x5e18888b10026 0x201c62880890055 0xc44187830d0fd6 0xae18588211086) (w 0xee04480830d01 0x226c45780370e99 0x5fc51c80d101de 0x44413b886d0076))) (q (q (w 0xc343f582ef100e 0xc2c410830f0056 0x66200bc311002e 0x1fac403868101fe) (w 0xc44187830d028a 0x5c18588210176 0x1a0407f80908057 0x5140a087eb100e)) (q (w 0x2084188830f061a 0x22a401580170616 0xc8a015c087002f 0x5e01588c7002e) (w 0x192015c97f15b9 0xcd45064015802a 0x16d400b403b8672 0x12608c8808808f))))) (q (q (q (q (w 0x1b408f405796ca 0xbf400280570502 0x1a8413b8048800b 0x39c1884005800a) (w 0x7444880050eb6 0x22467c400585fe 0x141248bd48093 0x1a84186880901f2)) (q (w 0xc4404480830092 0x53c59a4005803a 0x15e00988248093 0x5a037c433002d) (w 0x16c400b407384de 0x20628b801680f7 0x5a042c59b08d9 0x166c21e40878b56))) (q (q (w 0x2662cd8440811b 0x146a050c279002d 0x2e5c00b40a58b36 0x2c631180168153) (w 0x5a059cbbd002d 0x24e400b40b796ba 0x2fe45a80168177 0x22ea060c59b14a9)) (q (w 0x2fdc00b40c98b36 0x33e2cd8aae8197 0x5a069cd1b002d 0x2eac00b40d59772) (w 0x37e5ee801681bb 0x5a071cb87002d 0x166c16340e58706 0x3b62cd814e81cf)))) (q (q (q (w 0x52a079c59b02a5 0x242c00b40f58b36 0x3c62cd80f0820f 0x412087cb65002d) (w 0x2a5400b41058b36 0x1160228016823f 0x5a020c041002d 0xe9400b405580aa)) (q (w 0x4a60b48016824f 0x5a096c16b002d 0xf400b413382e2 0x862cd8020807b) (w 0x5a09ac59b0349 0x2e400b40b5816a 0x5e5e380168173 0x2bd2024c59b0091))) (q (q (w 0x1a09bc9770026 0x4040cc40078222 0x193c323821c8203 0x22403f830d00ee) (w 0xe7c0ac40778202 0x6a409c83088203 0x5040a28077034e 0x504018819f05f2)) (q (w 0x2812018c14500ee 0x494342413982ee 0x5040d08139138e 0xc4199814500ee) (w 0x1dc0a081451936 0x155c5728100824b 0xb0c4fa8add0c76 0x281402380d10cb2)))))) (q (q (q (q (q (w 0x48c09281fd05ea 0x268c35189ff02b6 0xcdc0d081490572 0x326c62f830d0062) (w 0xc603b8141028a 0xe72023cc9b0f45 0x464023807f000e 0x17d40cd400780ee)) (q (w 0x280c007807700de 0xc40038cd5019e 0x3c09b801c801f 0x1e018800719aa) (w 0x1fbc00e80130fbd 0xc2c02b8814801f 0x614380008063 0x422023c41f0969))) (q (q (w 0x28e202bc3490a52 0x21203bc9d105ea 0x6844f4407f9242 0x15e2938056819f) (w 0x40604481d504a5 0x248408086a9019d 0x23c4f440cf842e 0xe7c0ad408f870e)) (q (w 0x5044ff80fd0d46 0x4060b980fd8246 0x1243dc85b9008d 0xd52023c10112ea) (w 0x50463080bd1922 0x27a452080850342 0x21604180890072 0xbdc12e8271008d)))) (q (q (q (w 0xec68740478202 0x42402380048213 0x20c04482df026e 0x74c09082470492) (w 0x484080875a800b 0x11e148857f026e 0x11c01d80930179 0x15c0db8005018a)) (q (w 0x72c0e98249048e 0x224041807d010a 0x320c00e40058072 0x74c03f8134808f) (w 0x11e01c8005008e 0x15fc0248c531911 0xf8c082807105be 0x3c0a48167005e))) (q (q (w 0x9c0d0402f808e 0x108c0fc854117aa 0x5fc545816f039e 0x1f8c00e8a3b048a) (w 0x52401780f10226 0x264a013c047001e 0x17e2017c143028e 0x38462840478192)) (q (w 0xd340a480790182 0x2c1f18835069e 0x4ac088852d01aa 0xc2c40c852b0a4e) (w 0x6d40d78a0902de 0x225202bc3110366 0x7402b88750026 0x1c608e89f480af))))) (q (q (q (q (w 0x3203cc057163d 0x15c122400d80ae 0x21602b824080ff 0x8aa049c057165d) (w 0x15c0db40bd80ae 0x31602b812e8183 0x1ea202bc05708c1 0x209a064c32f0662)) (q (w 0xcb409840398072 0xcc402540e1865e 0x5cc070404b865e 0x24c07440e1905e) (w 0x38c05f896506d6 0xca40fa808100de 0x1932071c1190fe6 0x13e45ca80e9016a))) (q (q (w 0x7d404080e300f2 0x1fcc03783a90652 0x1d40b640b58232 0x333c1d58783104e) (w 0x15c5ca81070246 0xc3c037832900f2 0x15e08c87f30fae 0x1934049812901d1)) (q (w 0x15c05f89f906d6 0xca403783a9016a 0x1f5a02bc1190fe6 0x34405b401f803e) (w 0x26f404a809f101a 0x20ec5d386bd15ca 0x20fc42481f50102 0xcb402b801f03a6)))) (q (q (q (w 0x4643f983310652 0x1aec5d3884880af 0xcb419586150d56 0x20ec422883f0662) (w 0x432037c057106e 0x203410b80a10afe 0x1acc47b88c7012a 0x20fc03788450c2a)) (q (w 0x4643f983310656 0x15e00f8057106e 0x1fa037c0c70e75 0x274410f812d052e) (w 0x10203ac0730362 0x27840688a1d0156 0xcbc196832b00e2 0x20bc00981190fe6))) (q (q (w 0x20441d407980ae 0x2b9430a8ba7106e 0x48c031869711ee 0xcb4195804101ca) (w 0x28441f832f0662 0x212442281190fe6 0x1ba049c057105e 0x1e4415809301ee)) (q (w 0x4643f988490026 0x1be4228057105e 0x2034185805701c1 0x31a434d407980de) (w 0xcb44a5812300c6 0x20bc037880d065e 0x1e0c08c87f300ae 0x2ac0bf406380f2))))))) (q (q (q (q (q (q (w 0x1c44f080d1143a 0xcb419580631056 0x1bc406830b065e 0x1e43c18057105e) (w 0x1ac185802a80af 0xcac01c805700d2 0xae037880d065a 0x22c02184970e75)) (q (w 0x20bc36e81490c22 0xcbc19580130192 0x2034088882b0056 0x1fcc188801f0616) (w 0x2114424804b0232 0x4440f401f8056 0xba008c30b14be 0x1fc418880670146))) (q (q (w 0xc44a1830d0616 0x33414782e28057 0xe6503868e805f 0x151c2eb88d31741) (w 0x2c185882302be 0xc44185805c8087 0x15e01c805a8097 0x12c15e835b01a2)) (q (w 0x5d4171828f0036 0x61c0af881b0016 0xc2c3f883110056 0xdc40f405b861a) (w 0xaec06881030036 0xc343f8881b00b6 0xc4401581870e72 0x291202dc30b1046)))) (q (q (q (w 0x40c45e848b06a6 0x2e84247804b0d92 0x16c0dc85470086 0x61c40d800b1046) (w 0xc4401581890e2e 0xc3418587f10022 0x339c01789d080b7 0xac40783111a42)) (q (w 0xc2c3f8805b03a6 0x182017c943061a 0xac025801b0072 0x325c4a5807501a2) (w 0x2f4039827f02be 0x8416080831472 0x250c0e9802f0a2a 0xc343f8805b0622))) (q (q (w 0x106c03d40398616 0x1cc374829b0072 0xb0451c8021017a 0x74c01780830a2a) (w 0xc2c3f8831100b6 0xc2017c943061a 0x28e464b8059099e 0x203c1118ce70106)) (q (w 0xc4418687f10392 0xc6185802f1286 0x11c4e8804d1029 0xe8c00d856b083e) (w 0x108c0ba8adb0102 0xc44018851519ce 0x250c01781c9101e 0xe6186830b0fe2))))) (q (q (q (q (w 0x6c08b811b0021 0x344077810302be 0xbc0e483110576 0x208c4a1830d0fe2) (w 0x12e40d80478616 0x10c027404d8616 0x44015830b0622 0x13416c8175022e)) (q (w 0x1fc401780391036 0x272015c30d0616 0x7e415f8017023e 0x88c0ba82d9022e) (w 0x7c412880890582 0xc2c3f8802f0392 0xe64a18311061a 0xd4c36d897f00c9))) (q (q (w 0x206c047854102c6 0xe456a87170086 0xb04034808900fa 0x7e408b8adb04a2) (w 0x2c16c817503e2 0xbc0e4880f0622 0xc2c3f880111286 0xf40184039861a)) (q (w 0xbc188869101ce 0x250c186830b0fe2 0xac18580390096 0x106c01c80468057) (w 0xc6185881b0056 0x1a4407380870059 0x106c01c80310dd2 0x250c01781c90056)))) (q (q (q (w 0xc34188830b0fe2 0x2c4c28084cc8057 0x1ba40288059001e 0xc3c05080dd021e) (w 0x2d3c56b81450006 0xb6188802b066e 0xd1c1a583c901b1 0x23404c80f50466)) (q (w 0x2b5c001802d004e 0xc3c1888337169e 0xb4c07d402d8056 0x1be42d087ed1196) (w 0x13444fb8b0101de 0x3c407480ed0fce 0x9dc56b800f0fde 0x1f640158311005a))) (q (q (w 0x3a017c30f0fba 0xadc51d82110afe 0xc3c1888027005e 0x1454067402f8056) (w 0xbc1bc81d30042 0x86015830f0622 0xa7c64682110181 0x73c5258055028a)) (q (w 0x2ec06982b70dd2 0x8406f80a101ba 0xac1878311005a 0x45400840218022) (w 0x8dc26885710fce 0x1c5407a85e30e26 0x252c00787ef00a6 0x2b5c10880f303ae)))))) (q (q (q (q (q (w 0x21cc03f82bb0162 0x25b404d8007073a 0x2c01084630206 0x86015830f0622) (w 0x3d40d5815d1911 0x945258a5310ca 0x4cc079894b0046 0x26c003839d0576)) (q (w 0xf8c231810312da 0xac18783110016 0x3b44fb40078042 0xc3c007802b0622) (w 0x4142bf4023800e 0x1ac430880a70fbe 0x30c3f3850f0a6e 0x6ac01180d10562))) (q (q (w 0xac188800314a6 0x1f9400387dd06b6 0x6e40058021061e 0xac4fb83108007) (w 0x28ec31482d7001e 0xe18783110006 0x1684011c0370021 0xaec3f680d101de)) (q (w 0x1c3ee83110006 0xe010830f0fca 0x5ec266815d1701 0x1b1c028805901aa) (w 0x5140598035021e 0x32c52580550356 0xc3c18880d30266 0x27da012c0210056)))) (q (q (q (w 0x2c1f181490092 0x92016c02b0622 0x3e405740038006 0x8401583110006) (w 0x1b5c20f88308007 0x284351810b19d2 0x20e401d81b904ba 0xadc0048337105a)) (q (w 0xf8c50180db0576 0xde400380210016 0x1e188802b0006 0x20c429b8a27014d) (w 0x2a4674835b0a1e 0x15a43378c490d46 0xde400583e30926 0x6e418880ff01a2))) (q (q (w 0xac0018c610d8e 0x17ac01080070562 0x1c15880030056 0x107c09e883c8013) (w 0x31244d180a906b6 0xe8c24985690cde 0x48c0a2814913fe 0x2c1f181b90012)) (q (w 0xac00183790042 0x26188800701fe 0x15a439e80230cdd 0xde4010814519f2) (w 0xc4400380ff01a2 0xc1c41840238056 0xcdc41e8ce90a1e 0x15a43378d070402))))) (q (q (q (q (w 0xde400583e31922 0x3bc07f80d10006 0x3740528311000e 0xad412e80210056) (w 0x94a003c0230012 0x2400382150106 0xe18880030056 0x2e40538a1f01f9)) (q (w 0x19141d189ff1242 0xf8c06880ff055e 0xc04b81670016 0xc440158149028a) (w 0xfc06b8000800f 0x17c1f3859f0032 0x26f436c806b19be 0x1a5c34a897f15ca))) (q (q (w 0x3f420f839f0a1e 0x27fc0c887330d46 0x51418683e30616 0xd6c188802b0282) (w 0xc42000c01f0016 0x268c000802b0332 0xc06683e3014a 0xc440158149028a)) (q (w 0x6003800b0a5e 0x1c00080a10121 0x524187800f0056 0x3a000c3110056) (w 0xac0a48007861e 0x1dc07540098622 0xc4401580ff0112 0x68409a866e8033)))) (q (q (q (w 0xc04b800b07c6 0xc440158141028a 0x2600080090032 0x2dc04881d70fc9) (w 0x28405c81a10746 0x25c18780010012 0x5040a481450006 0x25c00d83110056)) (q (w 0xc42000c0030622 0x5fa004c00100da 0xca00cc3110002 0xac00c80f9055a) (w 0x1f74004882d0002 0xc440018097061e 0x64041826a8033 0xac18787dd0012))) (q (q (w 0x6e1888003012e 0x20c5f5800105fd 0x24015882d0032 0xc04b830f0fba) (w 0x92400d401f8622 0xc3c3ee8019003e 0x661888003012e 0x2418880170089)) (q (w 0x58200bc02b042a 0xd6c67487b9073e 0x1a8c33783370a1e 0x400583e3033a) (w 0x5200dc1fd0032 0x6a00ac00b0a8e 0xc3c03480051866 0x241888003012e)))))))) (q (q (q (q (w 0xac10b8215041a 0x2a2c0154005802e 0x1404280010006 0x15a002c0030056) (w 0x344006812706a6 0xafc01380411516 0x640008311012e 0xc3c01582110006)) (q (w 0x1b8c45e8182801b 0x151c06885d70082 0xafc015800b006e 0x6424b80010006) (w 0x125c00687e50022 0xc06685a10032 0xc3c015821b0fce 0x1418787ed000a))) (q (q (w 0x3451d817e801b 0x140008311061e 0x540c48712801b 0x46008830f0622) (w 0x418887ed02f2 0x6418787e506b6 0x14451d80690016 0x141878311001a)) (q (w 0x5e12f8026802b 0x28ec0208003012e 0xc3c188800d00a2 0x54000802b000a) (w 0x5e40348010800b 0xc443f6800713ee 0x6418787e506b6 0x1417f82ad0016)))) (q (q (q (w 0x1e001802b0002 0x1a005c2ff0055 0xc4404b830f002e 0xc0008005021e) (w 0xa401640078056 0x15fc5778277055a 0x43c1888003012e 0x1c000802b000a)) (q (w 0x1ee400987d0801b 0xbfc13b82ad1406 0xac00280030622 0x3400380090002) (w 0xc4400480ac800b 0xc00282af0556 0x312003c0010056 0x2c0078b9f045a))) (w 0x400282ab000e 0xac18783110006 0x1d16e2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h95 h111 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1908857 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,(R (R Z2010 u111 111) u119 119),Z3341⟩,⟨⟨Z336,(R Z4132 u126 126),Z336,Z336⟩,Z1285,Z2205,Z3699⟩,⟨Z556,Z1532,(R u128 (R u112 Z2477 112) 128),Z3881⟩,⟨Z804,(R u34 Z1800 34),Z2767,Z3965⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,Z2077,Z3505⟩,⟨⟨Z402,(R Z4158 u120 120),Z402,Z402⟩,(R u82 Z1334 82),(R u112 Z2254 112),Z3763⟩,⟨Z616,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3911⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,(R (R Z2934 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4096 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u24 24) u55 55),Z2116,Z3577⟩,⟨Z455,Z1398,Z2309,Z3808⟩,⟨Z656,(R u98 Z1731 98),(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨Z934,Z1901,Z2977,Z4006⟩⟩,⟨⟨⟨Z277,Z4114,Z277,Z277⟩,Z1239,(R u98 Z2163 98),Z3635⟩,⟨Z525,(R (R Z1445 u96 96) u124 124),(R u112 Z2359 112),Z3854⟩,⟨Z720,Z1766,(R (R Z2722 u55 55) u61 61),Z3948⟩,⟨(R u18 Z972 18),Z1955,(R (R (R Z3201 u30 30) u61 61) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4048 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,Z2021,Z3445⟩,⟨⟨Z343,Z4144,Z343,Z343⟩,(R u18 Z1302 18),(R (R Z2219 u111 111) u123 123),Z3719⟩,⟨Z562,(R (R Z1552 u96 96) u126 126),(R u128 (R u112 Z2481 112) 128),Z3885⟩,⟨(R u112 Z812 112),(R u98 Z1826 98),Z2789,Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4080,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1095 18),Z2093,Z3525⟩,⟨⟨(R u1 Z420 1),(R Z4162 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1367 u59 59),(R u112 Z2267 112),Z3784⟩,⟨Z624,Z1659,(R u98 (R u82 Z2583 82) 98),Z3915⟩,⟨(R u82 Z903 82),Z1877,Z2948,Z3990⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4101 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,(R u34 Z2128 34),Z3594⟩,⟨Z492,Z1404,(R Z2324 u111 111),Z3826⟩,⟨Z660,(R u98 Z1737 98),Z2653,Z3935⟩,⟨Z948,(R u34 Z1916 34),(R (R Z3017 u124 124) u126 126),Z4012⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,Z1248,Z2175,Z3644⟩,⟨Z541,(R (R Z1470 u30 30) u61 61),(R u63 Z2394 63),Z3861⟩,⟨(R Z745 u16 16),Z1779,Z2736,Z3953⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),Z3317,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u112 Z2042 112),Z3460⟩,⟨⟨Z347,(R Z4150 u124 124),Z347,Z347⟩,(R u82 Z1319 82),Z2226,Z3733⟩,⟨Z585,(R u63 (R u32 Z1563 32) 63),Z2511,Z3899⟩,⟨Z830,(R u98 Z1836 98),Z2871,Z3975⟩⟩,⟨⟨⟨Z146,Z4084,Z146,Z146⟩,(R u82 Z1109 82),Z2100,Z3543⟩,⟨⟨(R u65 Z440 65),(R Z4166 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1381,Z2278,Z3791⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨(R u82 Z910 82),Z1886,(R (R Z2961 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4106,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3615⟩,⟨Z512,(R u32 Z1412 32),Z2329,Z3830⟩,⟨Z669,(R u98 (R Z1745 u66 66) 98),Z2664,(R Z3939 u126 126)⟩,⟨Z960,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z308,(R Z4123 u126 126),Z308,Z308⟩,Z1267,Z2183,Z3670⟩,⟨Z545,Z1479,(R u63 Z2401 63),Z3868⟩,⟨Z751,Z1789,(R (R Z2750 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u82 Z1007 82),Z1985,Z3325,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R Z2060 u120 120),Z3467⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4154 u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u82 Z1328 82),Z2239,Z3739⟩,⟨Z597,(R u63 Z1571 63),Z2537,Z3905⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R (R (R Z2884 u24 24) u55 55) u64 64),(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4092,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1121 82),Z2109,Z3564⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R Z2299 u61 61),Z3801⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),Z2636,Z3924⟩,⟨Z917,Z1893,Z2966,Z3998⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4110 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1233 u96 96) u120 120),(R u98 Z2157 98),Z3619⟩,⟨Z519,Z1428,Z2348,Z3837⟩,⟨(R (R Z695 u16 16) u30 30),Z1754,(R (R Z2699 u120 120) u124 124),Z3943⟩,⟨Z964,(R u98 Z1943 98),Z3194,Z4021⟩⟩,⟨⟨⟨Z329,Z4128,Z329,Z329⟩,Z1274,(R Z2195 u59 59),Z3684⟩,⟨Z550,(R (R Z1495 u95 95) u125 125),(R u128 (R u112 Z2473 112) 128),Z3876⟩,⟨(R (R Z773 u95 95) u111 111),Z1794,Z2755,Z3961⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3333,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z2011,Z3399⟩,⟨⟨Z340,Z4141,Z340,Z340⟩,Z1286,Z2211,Z3703⟩,⟨Z557,Z1534,(R u128 (R u112 Z2478 112) 128),Z3882⟩,⟨Z805,(R u34 Z1801 34),Z2768,Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4063 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1074,Z2086,Z3506⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,(R Z1363 u59 59),(R u112 Z2256 112),Z3765⟩,⟨Z618,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,(R (R Z2935 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4098,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u24 24) u55 55),Z2117,Z3579⟩,⟨Z460,(R u32 Z1400 32),Z2311,Z3809⟩,⟨Z657,(R u98 Z1732 98),(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z935,Z1903,Z2978,Z4007⟩⟩,⟨⟨⟨Z282,Z4116,Z282,Z282⟩,Z1241,Z2170,Z3637⟩,⟨Z530,(R (R Z1446 u96 96) u124 124),(R u112 Z2368 112),Z3858⟩,⟨Z721,Z1768,(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨(R u18 Z974 18),Z1958,(R (R Z3203 u30 30) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4049 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,Z2027,Z3449⟩,⟨⟨Z344,(R Z4145 u120 120),Z344,Z344⟩,(R u18 Z1308 18),(R (R Z2221 u111 111) u123 123),Z3721⟩,⟨Z564,(R u63 (R u32 Z1557 32) 63),(R u112 (R Z2483 u111 111) 112),Z3886⟩,⟨(R u112 Z816 112),(R u98 Z1827 98),(R (R Z2800 u120 120) u126 126),Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2094,Z3536⟩,⟨⟨(R u1 Z426 1),(R (R Z4163 u120 120) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1369,(R Z2273 u124 124),Z3786⟩,⟨Z625,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),(R Z3916 u124 124)⟩,⟨(R u82 Z906 82),Z1880,Z2958,Z3991⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4102 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3596⟩,⟨(R Z509 u66 66),(R u32 Z1406 32),(R (R Z2325 u111 111) u125 125),Z3827⟩,⟨Z663,(R u98 Z1739 98),Z2654,(R Z3936 u120 120)⟩,⟨Z950,(R u34 Z1922 34),Z3085,(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z303,(R Z4120 u120 120),Z303,Z303⟩,Z1256,Z2177,Z3661⟩,⟨Z542,(R (R Z1471 u30 30) u61 61),(R u63 Z2396 63),Z3862⟩,⟨(R Z747 u16 16),Z1780,Z2745,Z3954⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),Z3318,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4054,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,(R u112 Z2046 112),Z3462⟩,⟨⟨Z348,(R Z4151 u126 126),Z348,Z348⟩,(R u82 Z1322 82),Z2231,Z3735⟩,⟨(R Z586 u16 16),(R u63 Z1566 63),Z2512,Z3900⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,(R u82 Z1113 82),Z2102,Z3553⟩,⟨⟨(R u65 Z441 65),(R (R Z4167 u124 124) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1388 u95 95),Z2281,Z3792⟩,⟨Z639,(R u98 (R u65 Z1689 65) 98),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨(R u82 Z912 82),Z1887,(R Z2962 u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4107,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3616⟩,⟨Z513,(R u32 Z1413 32),Z2335,Z3832⟩,⟨Z670,Z1746,Z2665,Z3940⟩,⟨Z961,(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z310,Z4125,Z310,Z310⟩,Z1268,(R Z2191 u59 59),Z3680⟩,⟨Z546,Z1481,(R u63 Z2402 63),Z3873⟩,⟨Z752,Z1790,(R Z2751 u125 125),Z3958⟩,⟨(R u82 Z1008 82),Z1988,Z3327,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,Z2064,Z3488⟩,⟨⟨Z386,Z4155,Z386,Z386⟩,(R u82 Z1329 82),Z2243,Z3741⟩,⟨Z613,(R u63 Z1572 63),Z2538,Z3906⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2912,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4093,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1126,Z2112,Z3572⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3803⟩,⟨Z648,(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z922,Z1894,Z2968,Z4003⟩⟩,⟨⟨⟨Z244,Z4111,Z244,Z244⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2158 98),Z3620⟩,⟨Z520,(R Z1441 u96 96),Z2349,Z3839⟩,⟨Z704,Z1763,Z2700,Z3944⟩,⟨Z966,(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),Z4022⟩⟩,⟨⟨⟨Z331,(R Z4129 u120 120),Z331,Z331⟩,Z1277,(R Z2196 u59 59),Z3686⟩,⟨Z551,(R (R Z1496 u95 95) u125 125),(R u112 Z2474 112),Z3877⟩,⟨(R (R Z774 u95 95) u111 111),Z1795,Z2756,Z3962⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),Z3335,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2014,Z3434⟩,⟨⟨Z341,Z4142,Z341,Z341⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3716⟩,⟨Z558,(R (R Z1549 u96 96) u126 126),(R u112 Z2479 112),Z3883⟩,⟨(R u112 Z807 112),(R u34 Z1810 34),Z2769,Z3968⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4064 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z2089,Z3510⟩,⟨⟨Z406,(R Z4160 u124 124),Z406,Z406⟩,(R Z1364 u59 59),Z2258,Z3773⟩,⟨Z621,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3913⟩,⟨(R u82 Z901 82),Z1874,(R (R Z2938 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4099 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,(R u34 Z2119 34),Z3589⟩,⟨Z471,(R u32 Z1401 32),Z2320,Z3816⟩,⟨Z658,(R u98 Z1735 98),Z2647,Z3933⟩,⟨Z937,Z1905,Z2984,Z4008⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,Z1242,Z2171,Z3639⟩,⟨Z531,Z1447,(R u112 Z2370 112),Z3859⟩,⟨Z722,Z1777,(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u18 Z985 18),Z1960,(R u63 Z3246 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z2030,Z3456⟩,⟨⟨Z345,(R Z4146 u120 120),Z345,Z345⟩,(R Z1311 u30 30),(R (R Z2222 u111 111) u123 123),Z3722⟩,⟨Z565,(R u63 (R u32 Z1560 32) 63),Z2488,Z3896⟩,⟨(R u112 Z818 112),(R u98 Z1828 98),(R (R Z2801 u120 120) u126 126),Z3973⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),Z2096,Z3538⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u120 120) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1370,Z2276,Z3787⟩,⟨Z627,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),(R Z3917 u126 126)⟩,⟨(R u82 Z907 82),Z1881,(R (R Z2959 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3613⟩,⟨(R Z510 u66 66),(R u32 Z1407 32),(R (R Z2326 u111 111) u125 125),Z3828⟩,⟨Z664,(R u98 Z1740 98),Z2655,Z3937⟩,⟨Z951,(R u34 Z1924 34),Z3086,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z306,Z4121,Z306,Z306⟩,Z1262,Z2179,Z3665⟩,⟨Z543,(R Z1473 u61 61),(R u63 Z2398 63),Z3864⟩,⟨(R Z748 u16 16),Z1781,(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨(R u82 Z999 82),(R Z1983 u55 55),Z3321,(R Z4032 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4055,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1063,(R u112 Z2052 112),Z3464⟩,⟨⟨Z349,(R Z4152 u126 126),Z349,Z349⟩,(R u82 Z1323 82),Z2232,Z3737⟩,⟨(R Z588 u16 16),(R u63 Z1568 63),Z2513,Z3901⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,(R u82 Z1115 82),Z2103,Z3559⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),Z2287,Z3799⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨(R u82 Z914 82),Z1888,(R (R Z2964 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R u98 Z2152 98),Z3617⟩,⟨Z515,Z1414,Z2337,Z3833⟩,⟨Z671,Z1751,Z2670,Z3941⟩,⟨Z962,(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨Z320,Z4126,Z320,Z320⟩,Z1271,(R Z2193 u59 59),Z3682⟩,⟨Z547,Z1490,(R Z2404 u48 48),Z3874⟩,⟨Z755,Z1791,(R (R Z2752 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u82 Z1009 82),Z1991,Z3328,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,Z2065,Z3495⟩,⟨⟨Z397,(R Z4156 u124 124),Z397,Z397⟩,(R u82 Z1331 82),(R u112 Z2250 112),Z3752⟩,⟨Z614,(R u63 Z1573 63),Z2539,Z3907⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,Z2932,Z3981⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,Z1129,Z2114,Z3574⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3805⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3927⟩,⟨Z924,Z1898,Z2969,Z4004⟩⟩,⟨⟨⟨Z249,(R Z4112 u124 124),Z249,Z249⟩,Z1235,(R u98 Z2160 98),Z3632⟩,⟨Z521,(R (R Z1442 u96 96) u124 124),(R u112 Z2356 112),Z3840⟩,⟨Z713,Z1764,Z2707,Z3945⟩,⟨Z967,(R u98 Z1948 98),(R (R (R Z3199 u30 30) u61 61) u64 64),Z4023⟩⟩,⟨⟨⟨Z334,Z4130,Z334,Z334⟩,Z1280,Z2198,Z3688⟩,⟨Z554,(R (R Z1497 u95 95) u125 125),(R u128 (R u112 Z2475 112) 128),Z3879⟩,⟨(R (R Z775 u95 95) u111 111),Z1796,Z2757,Z3963⟩,⟨Z1023,(R (R Z2008 u111 111) u119 119),Z3337,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z2017,Z3437⟩,⟨⟨Z342,Z4143,Z342,Z342⟩,(R u18 Z1297 18),(R Z2218 u111 111),Z3718⟩,⟨Z559,(R (R Z1550 u96 96) u126 126),(R u128 (R u112 Z2480 112) 128),Z3884⟩,⟨(R u112 Z810 112),(R u34 Z1811 34),Z2776,Z3969⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2091,Z3517⟩,⟨⟨(R u1 Z415 1),(R Z4161 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1366 u59 59),(R u112 Z2262 112),Z3774⟩,⟨Z622,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),(R u98 (R u82 Z2577 82) 98),(R Z3914 u120 120)⟩,⟨(R u82 Z902 82),Z1875,Z2947,Z3986⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4100 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1161,(R u34 Z2122 34),Z3591⟩,⟨Z472,Z1403,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z659,(R u98 Z1736 98),Z2652,Z3934⟩,⟨Z938,(R u34 Z1910 34),Z3001,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4118,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1247,Z2172,Z3641⟩,⟨Z539,(R (R Z1469 u30 30) u61 61),(R Z2380 u126 126),Z3860⟩,⟨Z724,Z1778,Z2732,Z3951⟩,⟨(R Z995 u24 24),Z1963,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1053,(R u112 Z2039 112),Z3458⟩,⟨⟨Z346,Z4148,Z346,Z346⟩,(R u82 Z1316 82),Z2223,Z3724⟩,⟨Z569,(R u63 (R u32 Z1562 32) 63),Z2499,Z3897⟩,⟨(R u112 Z821 112),(R u98 Z1829 98),(R (R Z2805 u120 120) u126 126),Z3974⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R u82 Z1108 82),Z2097,Z3540⟩,⟨⟨(R u65 Z437 65),(R Z4165 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1375,Z2277,Z3789⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2594,Z3918⟩,⟨(R u82 Z909 82),Z1882,(R (R Z2960 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4104,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3614⟩,⟨(R Z511 u66 66),(R u32 Z1411 32),(R (R Z2328 u111 111) u125 125),Z3829⟩,⟨Z665,(R u98 Z1742 98),Z2656,(R Z3938 u124 124)⟩,⟨Z952,(R u98 Z1932 98),Z3087,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z307,(R Z4122 u124 124),Z307,Z307⟩,Z1265,Z2181,Z3666⟩,⟨Z544,Z1478,(R u63 Z2399 63),Z3866⟩,⟨(R Z749 u16 16),Z1782,(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z3323,(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1064,(R u112 Z2055 112),Z3465⟩,⟨⟨Z353,Z4153,Z353,Z353⟩,(R u82 Z1325 82),Z2233,Z3738⟩,⟨(R Z590 u16 16),(R u63 Z1569 63),Z2525,Z3902⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4091,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1120 82),Z2106,Z3561⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3800⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,Z2965,Z3997⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2154 98),Z3618⟩,⟨Z516,Z1423,Z2339,Z3835⟩,⟨(R (R Z694 u16 16) u30 30),Z1752,Z2673,Z3942⟩,⟨Z963,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨Z328,Z4127,Z328,Z328⟩,Z1273,(R Z2194 u59 59),Z3683⟩,⟨Z548,(R Z1494 u95 95),(R u112 Z2472 112),Z3875⟩,⟨Z761,Z1792,Z2753,(R Z3960 u126 126)⟩,⟨(R u82 Z1010 82),Z1997,Z3331,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4061 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1071,Z2076,Z3496⟩,⟨⟨Z401,(R Z4157 u126 126),Z401,Z401⟩,(R u82 Z1332 82),Z2253,Z3756⟩,⟨Z615,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z2541,Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R (R Z2933 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4095 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u24 24) u55 55),Z2115,Z3575⟩,⟨(R u65 Z452 65),Z1394,Z2307,Z3806⟩,⟨Z653,(R u98 Z1730 98),(R Z2644 u123 123),Z3928⟩,⟨Z926,Z1900,Z2972,Z4005⟩⟩,⟨⟨⟨Z261,(R Z4113 u126 126),Z261,Z261⟩,Z1236,(R u98 Z2161 98),Z3633⟩,⟨Z522,(R (R Z1443 u96 96) u124 124),(R u112 Z2357 112),Z3841⟩,⟨Z719,Z1765,(R (R Z2721 u55 55) u61 61),Z3947⟩,⟨Z970,(R u98 Z1950 98),(R (R (R Z3200 u30 30) u61 61) u64 64),Z4024⟩⟩,⟨⟨⟨Z335,(R Z4131 u124 124),Z335,Z335⟩,Z1282,Z2200,Z3697⟩,⟨Z555,(R (R Z1499 u95 95) u125 125),(R u112 Z2476 112),Z3880⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,Z2761,Z3964⟩,⟨Z1025,(R (R Z2009 u111 111) u119 119),Z3339,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
