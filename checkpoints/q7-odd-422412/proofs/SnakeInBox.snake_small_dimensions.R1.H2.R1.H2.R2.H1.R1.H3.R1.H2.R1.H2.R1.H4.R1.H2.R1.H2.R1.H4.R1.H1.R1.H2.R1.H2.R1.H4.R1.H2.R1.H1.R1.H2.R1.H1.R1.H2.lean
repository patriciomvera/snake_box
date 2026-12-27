import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1093446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 114912858300615) (lf 1666395641519816786)) (node (node (lf 81605370723237347941498886) (lf 131953073193006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 797232803100295312) (lf 1098999269653364884) (lf 139104060407996)) (node (node (lf 118209782161559) (lf 136355146301546) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 16980353181) (lf 3440955)) (node (lf 17044242358287) (lf 118210990497927) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 11208351879) (lf 133051376877596) (lf 11208351879) (lf 11208351879)) (lf 58827026571307) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 44531361882121) (lf 119859250413626) (lf 44531361882121) (lf 44531361882121)) (lf 133603213598867) (lf 118211594469526) (lf 3350935)) (node (lf 10330573028832560971784) (lf 12550824107) (lf 1859683) (lf 3342661)) (node (lf 10671546511) (lf 15638077641) (lf 130307900137643) (lf 3309941))) (node (node (node (lf 2885804043) (lf 133051511095326) (lf 2885804043) (lf 2885804043)) (lf 8633913990596238000266) (lf 50033618231379) (lf 136905641074869)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 12765570287955625001034) (lf 3440927)) (node (lf 50031738724379) (lf 1532063) (lf 1612345848116297766) (lf 3277139)) (node (lf 1466531) (lf 129207314784459) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 15704809578) (lf 42333143965709) (lf 42333143965709)) (lf 166029410254886) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 47830433718291) (lf 126458467762266) (lf 47830433718291) (lf 47830433718291)) (lf 12282290327) (lf 68725718605853) (lf 3359023)) (node (lf 8043618172539944263818) (lf 11953940565911115726914) (lf 66527500754985) (lf 3318163)) (node (lf 30239724199943) (lf 14027432139) (lf 1974385) (lf 119856431841296)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 114363102478478) (lf 134706483716307)) (node (node (lf 113810124955787) (lf 102266795671606) (lf 113810124955787) (lf 113810124955787)) (lf 32439284441139) (lf 52232775721031) (lf 8658067577)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628740248) (lf 6376087631) (lf 3350935)) (node (lf 1288081172555055126) (lf 127007486173319) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 58827026554891) (lf 16174948559) (lf 68727597867093)) (node (node (lf 97317584773263) (lf 131953878499386) (lf 97317584773263) (lf 97317584773263)) (lf 3557187605) (lf 66526426882133) (lf 3514795)) (node (lf 101715631349897) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3244363)) (node (lf 10805829777) (lf 1663051) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (lf 1351139264859291660) (lf 63228026183699) (lf 1135041812513849524)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3178789)) (node (lf 50031738707987) (lf 102266796621982) (lf 128108608643239) (lf 3408215)) (node (lf 1384611) (lf 120410416439435) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 918828892453732493) (lf 16644333688) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524510375) (lf 1089990970819895442) (lf 2072701)) (node (node (lf 47830433718279) (lf 136354072559706) (lf 47830433718279) (lf 47830433718279)) (lf 66524279136309) (lf 14832853205) (lf 3506479)) (node (lf 51129237020685) (lf 14228750536) (lf 62129453998121) (lf 3342691)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 1657386792527921232) (lf 133050571571216)))) (node (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 62127843434573) (lf 134156727894226)) (node (node (lf 113811198828687) (lf 126456051843126) (lf 113811198828687) (lf 113811198828687)) (lf 63225878470707) (lf 52232641372183) (lf 1056889)) (node (lf 31337759301653) (lf 32439015923739) (lf 6375989279) (lf 3473729)) (node (lf 88521357615247) (lf 1035945575462789254) (lf 59930564976683) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 10603749406) (lf 40133852274697) (lf 40133852274697)) (lf 129204361732267) (lf 14027432081) (lf 139104933028083)) (node (node (lf 3422740499) (lf 13825065027) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 66526426882073) (lf 3457297)) (node (lf 828750302635278472) (lf 139100906021021) (lf 133056612294818) (lf 3408207)) (node (lf 10805780625) (lf 50033081278475) (lf 1941613) (lf 3539321))) (node (node (node (lf 11476787339) (lf 13825064995) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 120410953392339) (lf 66528306077785)) (node (node (lf 117108257235091) (lf 14362124374) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 120960977617098) (lf 3326245)) (node (lf 120407194820755) (lf 2621568) (lf 1044962122311188646) (lf 3539287)) (node (lf 1482921) (lf 981897982156300426) (lf 130307900154029) (lf 83572547584016))) (node (node (node (lf 25839664226311) (lf 102266258800686) (lf 25839664226311) (lf 25839664226311)) (lf 11879702671) (lf 7852433429) (lf 1711438235534524508)) (node (node (lf 47830836371463) (lf 16912449637) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136297) (lf 139103053766869) (lf 3359031)) (node (lf 88521223397525) (lf 47834057990151) (lf 136905372803303) (lf 3457383)) (node (lf 127004935774343) (lf 8707854109071898132620) (lf 132506789224625) (lf 86871619387416)))) (node (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 62127843385361) (lf 133605831098546)) (node (node (lf 7600842271574581174410) (lf 138550679928886) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3195139)) (node (lf 48929945329673) (lf 1414162721943142426) (lf 1802400) (lf 3178821)) (node (lf 10805829775) (lf 7047028745) (lf 1630362445917274154) (lf 3424627))) (node (node (node (lf 900812294115631238) (lf 10604027934) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 132505178546321) (lf 139104664576181)) (node (node (lf 12013707411) (lf 16107044931) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 52233044189267) (lf 3391773)) (node (lf 32437539397651) (lf 1135011022429913244) (lf 958565) (lf 3539279)) (node (lf 417827) (lf 99740291233316286277107722) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 13624500363) (lf 14630469667) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 120410819158163) (lf 13872528070710125068344)) (node (node (lf 954862087250813074) (lf 133055269191766) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639143) (lf 990912328639266970) (lf 3195179)) (node (lf 120409073868939) (lf 614467) (lf 66528037642343) (lf 3473755)) (node (lf 30239724216359) (lf 6241755211) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 43432789794827) (lf 119858445107246) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849705) (lf 14295916693) (lf 139104127525053)) (node (node (lf 87421443301511) (lf 136354877866086) (lf 87421443301511) (lf 87421443301511)) (lf 8120639513) (lf 16980353237) (lf 3506487)) (node (lf 121506840682637) (lf 118211393167559) (lf 136904835915945) (lf 3309929)) (node (lf 6715398561535624495238) (lf 12322848423588720623686) (lf 132506722107568) (lf 102264782405656))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 114912858267791) (lf 1666395641519816754)) (node (node (lf 113809185431691) (lf 133052584837166) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026328720) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 118208171532435) (lf 138554169589866) (lf 118208171532435) (lf 118208171532435)) (lf 136901614280857) (lf 139103053717661) (lf 3473723)) (node (lf 52228882915351) (lf 127007083520135) (lf 1117024664621465800) (lf 3457387))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 114912858316945) (lf 68727329415253)) (node (node (lf 1225023080250851340) (lf 12483076154) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 6863008549520194945170) (lf 14430126230) (lf 3416479)) (node (lf 88520954929301) (lf 12550824091) (lf 63229100089443) (lf 3211591)) (node (lf 720663361889681550) (lf 14027399305) (lf 129207851638955) (lf 3342709))) (node (node (node (lf 5033287691) (lf 136350046027806) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 63228026200147) (lf 139104664330421)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3473695)) (node (lf 32437673615379) (lf 1499311) (lf 1612345848116068390) (lf 3342675)) (node (lf 1859747) (lf 120410282221707) (lf 62129722466349) (lf 3359103))) (node (node (node (lf 95117487743115) (lf 16107044899) (lf 95117487743115) (lf 95117487743115)) (lf 166029410254862) (lf 133605361344659) (lf 16712106168)) (node (node (lf 30238650343447) (lf 128657491050586) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 68725718556701) (lf 3408175)) (node (lf 8043618171440365453450) (lf 1679561) (lf 57731273269289) (lf 3514795)) (node (lf 56628540203047) (lf 14832738507) (lf 62129722695761) (lf 126453501706256)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 114363102445710) (lf 134706483716275)) (node (node (lf 113811198697611) (lf 113261912113206) (lf 113811198697611) (lf 113811198697611)) (lf 63225610018867) (lf 52232775720983) (lf 8658067569)) (node (node (lf 118209782145159) (lf 136355683172466) (lf 118209782145159) (lf 118209782145159)) (lf 1116994424628641944) (lf 6376087583) (lf 3375425)) (node (lf 1288081172555055118) (lf 127008023044231) (lf 1117024664621220008) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90067113590792198824411146) (lf 14027448465) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 133053390143546) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171315) (lf 48934106603545) (lf 3547567)) (node (lf 720660063086346376) (lf 139100906021045) (lf 133606435250403) (lf 3260747)) (node (lf 88521223381137) (lf 50033081294923) (lf 129758144315562) (lf 3424633))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 102157552558725185994768402) (lf 1135043461982617780)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501828646) (lf 121510733439179) (lf 3227941)) (node (lf 102814874558603) (lf 2621496) (lf 128108608413863) (lf 3424599)) (node (lf 1417379) (lf 129206509461643) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 1744981) (lf 68727329366109)) (node (node (lf 47832447000599) (lf 138553095848026) (lf 47832447000599) (lf 47832447000599)) (lf 3825655849) (lf 14832853197) (lf 3522863)) (node (lf 1279072873654468628) (lf 1630279) (lf 108807456308923179341512744) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 1657395039200706640) (lf 136349106503696)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 62127843434569) (lf 134156727894194)) (node (node (lf 6420178585566483398790) (lf 128655075131446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 1056881)) (node (lf 48929945346069) (lf 172627285393450) (lf 14832771233) (lf 3506497)) (node (lf 10805829787) (lf 1646665) (lf 58830516477995) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 113260301500446) (lf 92919001325703) (lf 92919001325703)) (lf 129205167038635) (lf 132505178579089) (lf 136905641320661)) (node (node (lf 3422773267) (lf 14362001475) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 66526426865689) (lf 3522833)) (node (lf 1269787) (lf 139100905971869) (lf 827491) (lf 3440975)) (node (lf 725166411895472272) (lf 58829979607051) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 133605092925651) (lf 70926621024345)) (node (node (lf 117108525703317) (lf 126458199326806) (lf 117108525703317) (lf 117108525703317)) (lf 12416639155) (lf 990912328639266970) (lf 3309863)) (node (lf 120407194820747) (lf 21475885112) (lf 127558852591782) (lf 3359067)) (node (lf 1482925) (lf 1053955576194228362) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (lf 11745452175) (lf 102762974726248130400632852) (lf 1711438235534458972)) (node (node (lf 47832447049751) (lf 128658296356966) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136281) (lf 121510733455517) (lf 3408183)) (node (lf 103914654638235) (lf 56630151012359) (lf 132506789404873) (lf 3506535)) (node (lf 127005875364007) (lf 1695823) (lf 132506990739664) (lf 10939990040)))) (node (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 12396716465226540220488) (lf 2007157)) (node (node (lf 7600842271574581174406) (lf 12482797626) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133602810945683) (lf 12617996332616565440534) (lf 3227907)) (node (lf 10330428896601853558792) (lf 12685107379) (lf 14765654176) (lf 3195205)) (node (lf 87421577519247) (lf 14027399367) (lf 1630361895557480490) (lf 3473779))) (node (node (node (lf 900812294652502150) (lf 126454441230366) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 16174948497) (lf 134706483601589)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 51133398278171) (lf 3522845)) (node (lf 50029725442067) (lf 1135011022429847708) (lf 1892455) (lf 3211601)) (node (lf 811043) (lf 120410416455883) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 133604958691475) (lf 13872528070709319761976)) (node (node (lf 954862087519248530) (lf 136353804124246) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639127) (lf 120410617757850) (lf 3244331)) (node (lf 6862900449933387776138) (lf 680003) (lf 62129454243913) (lf 3490139)) (node (lf 56628003282983) (lf 5167996941) (lf 1080994218401956012) (lf 102264245534736))) (node (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849681) (lf 16443482325) (lf 139104597410012)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 14832803997) (lf 3522871)) (node (lf 121508719763613) (lf 127007486189767) (lf 136905372803273) (lf 3342697)) (node (lf 8486322024707362447522) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 113259898847256))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 7046766601) (lf 114363102478534) (lf 1666395641519685682)) (node (node (lf 113811198713999) (lf 136351119769646) (lf 113811198713999) (lf 113811198713999)) (lf 1080961229026295952) (lf 52232775721043) (lf 1056863)) (node (node (lf 118209782145171) (lf 133057014022256) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 9298154428528259072156) (lf 3506491)) (node (lf 52228882915343) (lf 127008023109831) (lf 1117024664621465768) (lf 3309933))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 32438747488267) (lf 14027448521) (lf 68727329415221)) (node (node (lf 1225023080250851336) (lf 126456320278586) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 8929061901273685835922) (lf 14430027926) (lf 3449251)) (node (lf 101715631349911) (lf 12550758555) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 10805829789) (lf 15638012041) (lf 129758144512202) (lf 3252619))) (node (node (node (lf 2885902347) (lf 138549069316126) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 63228026216531) (lf 1135043461982863572)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 12765570287955624935450) (lf 3490079)) (node (lf 50029859659795) (lf 1499295) (lf 1612345298024710182) (lf 3391829)) (node (lf 368681) (lf 129206375243915) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 95118293049483) (lf 16107462768) (lf 95118293049483) (lf 95118293049483)) (lf 166029410222094) (lf 981902380739747986) (lf 16712007864)) (node (node (lf 47830836387863) (lf 131956025983066) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 68725718491165) (lf 3440943)) (node (lf 8043618172539877081226) (lf 1745097) (lf 66528037642313) (lf 3162467)) (node (lf 56628003266567) (lf 15906480331) (lf 13577380161132188991568) (lf 128652524994576)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 113813011087502) (lf 134706483585203)) (node (node (lf 113810124955783) (lf 117659958689846) (lf 113810124955783) (lf 113810124955783)) (lf 63225878454323) (lf 48934106488855) (lf 1056893)) (node (node (lf 6715326495144419672198) (lf 138554706460786) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1116994424494424216) (lf 6376054863) (lf 3408193)) (node (lf 1288081172555022350) (lf 963883583378350214) (lf 1925227) (lf 3441009))) (node (node (node (lf 13745036271623) (lf 100066161770526) (lf 13745036271623) (lf 13745036271623)) (lf 90068884478223274941366282) (lf 132505178595473) (lf 112434676543674628493180980)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 66526426882121) (lf 3383707)) (node (lf 828750302635278484) (lf 103916399599773) (lf 128658297348258) (lf 3342667)) (node (lf 10805813401) (lf 58829174317131) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 102158438002440724053245970) (lf 2039929)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501828630) (lf 121510733439131) (lf 3260709)) (node (lf 120407060603019) (lf 21475885112) (lf 127558852821190) (lf 3473751)) (node (lf 1482915) (lf 129207314768011) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 25839664226315) (lf 16912769148) (lf 25839664226315) (lf 25839664226315)) (lf 97318524510351) (lf 6241820755) (lf 14020102025498824900700)) (node (node (lf 30238650327059) (lf 15704342629) (lf 30238650327059) (lf 30238650327059)) (lf 3825655833) (lf 16980353243) (lf 3309875)) (node (lf 1279072873654468620) (lf 47834058006599) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 127005338443943) (lf 15906611405) (lf 1657395039200673872) (lf 138548129792016)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 62127843434513) (lf 134156727763122)) (node (node (lf 7600770206283894702214) (lf 131953610063926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3162371)) (node (lf 48929945346057) (lf 172627285393434) (lf 1802448) (lf 3522881)) (node (lf 88521357582479) (lf 5973286983) (lf 1630362445917470794) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 16174948553) (lf 136905641320629)) (node (node (lf 5570453523) (lf 14630469699) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 66526426767385) (lf 3424537)) (node (lf 32437673631771) (lf 139100905906333) (lf 860261) (lf 3457359)) (node (lf 319523) (lf 99739700883462732043010058) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 11476885643) (lf 14362001443) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 118211795902611) (lf 13872528070710125199448)) (node (node (lf 810733705035423890) (lf 128657222615126) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717107957927) (lf 120960977617050) (lf 3424553)) (node (lf 120409073901723) (lf 21475885112) (lf 127008761233574) (lf 3391835)) (node (lf 98967590600866) (lf 1053962173263995018) (lf 139104396091565) (lf 86871082516496))) (node (node (node (lf 43432789811215) (lf 113261375242286) (lf 43432789811215) (lf 43432789811215)) (lf 792729753094504590) (lf 14832804051) (lf 139104664527069)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 8120639541) (lf 139103053766861) (lf 3424567)) (node (lf 121506840682651) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3539303)) (node (lf 127005338427527) (lf 52232104534031) (lf 132506990739632) (lf 95667712540696)))) (node (node (node (node (lf 13355786375) (lf 128653330300956) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 12396716465226405969936) (lf 68727597867123)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 118211661586583) (lf 3293443)) (node (lf 10330573028832560988180) (lf 12685107355) (lf 1704096) (lf 3227973)) (node (lf 10671579287) (lf 15638012103) (lf 130307900334283) (lf 3506547))) (node (node (node (lf 1138699) (lf 128653464518686) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 8855378520966094717072) (lf 139104933028053)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 52232909905947) (lf 3359007)) (node (lf 32437539397643) (lf 1532087) (lf 57731273482279) (lf 3244369)) (node (lf 1368227) (lf 129206509478091) (lf 59930564993069) (lf 3441021))) (node (node (node (lf 15944059559947) (lf 15436374118) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 133605361377491) (lf 136905641238713)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 12282388631) (lf 1810525) (lf 3309867)) (node (lf 8043492070650799079562) (lf 811075) (lf 62129454243881) (lf 3539291)) (node (lf 30239321546759) (lf 7315628109) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 43433863536647) (lf 126455514972206) (lf 43433863536647) (lf 43433863536647)) (lf 132503030833297) (lf 14832803989) (lf 139104597409980)) (node (node (lf 100615582834823) (lf 131957099724906) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297269) (lf 16980353229) (lf 3359035)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 136905372803241) (lf 3359083)) (node (lf 8486285992611741450374) (lf 12322848423588720590862) (lf 1990771) (lf 117657945423896))))) (node (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 10920940896786378440712) (lf 936862535504150670) (lf 1666395090623021106)) (node (node (lf 96217938911371) (lf 138550143057966) (lf 96217938911371) (lf 96217938911371)) (lf 1466419) (lf 48934106587207) (lf 25636634718)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 833265998702641304) (lf 6376087639) (lf 3522875)) (node (lf 1288046537603203086) (lf 118211393151111) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 58827831894059) (lf 132505178595529) (lf 64329148440629)) (node (node (lf 1225023080250834952) (lf 128655343566906) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1482805) (lf 118211594469526) (lf 3482023)) (node (lf 101715631349909) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3162443)) (node (lf 10805829785) (lf 1044949476249747592) (lf 129758144512170) (lf 3375481))) (node (node (node (lf 5033385995) (lf 11677319203) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 50033618214931) (lf 1117027414004367540)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 31339772796967) (lf 12765561280206010400794) (lf 3522847)) (node (lf 50031738740763) (lf 1433759) (lf 128108608643271) (lf 3359063)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 16241680498) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 136905574121656)) (node (node (lf 30238247673863) (lf 133055537627226) (lf 30238247673863) (lf 30238247673863)) (lf 3825655861) (lf 12839492372788570325020) (lf 3457327)) (node (lf 1286173) (lf 1745101) (lf 66528037642281) (lf 3309923)) (node (lf 56628540137479) (lf 14832771277) (lf 1657395039200706664) (lf 131951059927056)))) (node (node (node (node (lf 89070240874630) (lf 95667980976156) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 1712209) (lf 133605898215603)) (node (node (lf 113811198697607) (lf 119858981978166) (lf 113811198697607) (lf 113811198697607)) (lf 32439284424723) (lf 52232641470487) (lf 8658034801)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 6376054815) (lf 3440961)) (node (lf 88521357615255) (lf 1035941177416278150) (lf 59930565173291) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 102265185058846) (lf 22541666230281) (lf 22541666230281)) (lf 90068884532266470469812234) (lf 16174948557) (lf 112434676557187076642734132)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 11363716797751741530132) (lf 48934106505241) (lf 3211535)) (node (lf 828746454143238280) (lf 139100906021037) (lf 133056343859362) (lf 3359055)) (node (lf 10805813393) (lf 58829979639883) (lf 129207784521898) (lf 3473785))) (node (node (node (lf 10403045515) (lf 12483584058) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 102158438020455122562727954) (lf 70926621122649)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501730326) (lf 121510733373595) (lf 3309861)) (node (lf 120409073885339) (lf 21475885112) (lf 127558852821158) (lf 3490135)) (node (lf 1417385) (lf 1053962173398221003) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 43431850270731) (lf 100067235512366) (lf 43431850270731) (lf 43431850270731)) (lf 11879702695) (lf 7852433491) (lf 1711438235534524524)) (node (node (lf 47830836371475) (lf 16107044965) (lf 47830836371475) (lf 47830836371475)) (lf 8120639543) (lf 14832853149) (lf 3391797)) (node (lf 1279072873654419468) (lf 56630687948871) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 127005875314855) (lf 15906480269) (lf 132507057856721) (lf 85772107743256)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 62127843418129) (lf 1099011914909499570)) (node (node (lf 7600842263877932630150) (lf 136351656640566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 133602945179827) (lf 12617969311018801217558) (lf 3187075)) (node (lf 48932092846103) (lf 172627285327898) (lf 14765654176) (lf 3547567)) (node (lf 10805829783) (lf 7047159881) (lf 1630362445917470762) (lf 3391859))) (node (node (node (lf 756688309946753158) (lf 119857371365406) (lf 756688309946753158) (lf 756688309946753158)) (lf 129205167055019) (lf 14027399313) (lf 139104664576213)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 1794139) (lf 3375389)) (node (lf 50029859676187) (lf 851282596235411612) (lf 893029) (lf 3490127)) (node (lf 352291) (lf 99740291179273090748661770) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 13624369291) (lf 14362632278) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 133605361361107) (lf 13872528070710125199416)) (node (node (lf 954848893111279762) (lf 131955757547606) (lf 954848893111279762) (lf 954848893111279762)) (lf 101717107957911) (lf 120960977551514) (lf 3162411)) (node (lf 120409073868947) (lf 581699) (lf 1908841) (lf 3440987)) (node (lf 1368103) (lf 1679437) (lf 132507057627309) (lf 95667175669776))) (node (node (node (lf 43433863553039) (lf 117659421818926) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 16443416787) (lf 139104664395965)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 8120639529) (lf 139103053766813) (lf 3473719)) (node (lf 121506572230805) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3211625)) (node (lf 127005875298439) (lf 52232104501263) (lf 132506990543024) (lf 100065759117336)))) (node (node (node (node (lf 10134610055) (lf 131951865233436) (lf 10134610055) (lf 10134610055)) (lf 32438747504683) (lf 14027448525) (lf 66528306159701)) (node (node (lf 44531361898509) (lf 117660227125306) (lf 44531361898509) (lf 44531361898509)) (lf 133602945163411) (lf 14430126278) (lf 3326211)) (node (lf 10330573028832560988168) (lf 103916399648939) (lf 14765654176) (lf 3293509)) (node (lf 10671579279) (lf 13490512009) (lf 130307900334251) (lf 3539315))) (node (node (node (lf 1812062219) (lf 131951999451166) (lf 1812062219) (lf 1812062219)) (lf 8633859947400709554314) (lf 1728595) (lf 139104933028021)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 52232909840411) (lf 3408159)) (node (lf 50029725442059) (lf 1532079) (lf 1612345848116297798) (lf 3162451)) (node (lf 1400995) (lf 113813212455051) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 15704342563) (lf 24740957921293) (lf 24740957921293)) (lf 25841409253391) (lf 120410953375891) (lf 16712106216)) (node (node (lf 30238247673875) (lf 14630559834) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 51133398229021) (lf 3391789)) (node (lf 8043618172539944263826) (lf 630857) (lf 66527500755017) (lf 3244381)) (node (lf 56628540153895) (lf 7315496973) (lf 1135039063399170220) (lf 117657408552976))) (node (node (node (lf 43433863667727) (lf 128654538260526) (lf 43433863667727) (lf 43433863667727)) (lf 132503030800529) (lf 16443416725) (lf 139104597278908)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297257) (lf 14832738461) (lf 3391803)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 132506789159081) (lf 3391851)) (node (lf 8486322021408760414342) (lf 12322848423038629232654) (lf 64329148424243) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa488c45d093d 0x1502489c35706ba 0x102248ac1b50376 0x1daa48bc40d0736) (w 0x1f1435e49198f8a 0x1b9248ec70b1237 0x1f14385491f8f5a 0x62448e83509243)) (q (w 0x622491c147123b 0x1440494925828e 0x2142118408924f 0x24a635587148847) (w 0x1aa4389492b86a6 0x1eaa389c6c506a6 0x24be387892d8f5a 0xbbc498c3530cae))) (q (q (w 0x1eac3d6878c9267 0x24d632b85ed0f57 0x1b8249bc52b0a99 0x15642f649398f8a) (w 0x24f62ac86549277 0x1aa43e6c7cd0d0d 0x25060c686c5127f 0x250e35687c30d0d)) (q (w 0x1f143d349458f4e 0x252648c87a6928f 0xd4a4a5c7c50df9 0x253e32c894d925e) (w 0x3a4a8c6a70ee1 0x24843704953853e 0x1bc24abc35312ab 0x1bfc1894947928e)))) (q (q (q (w 0x256634387c70d46 0x162a4adc3c709a1 0x7c205495d841a 0x25863e2878892bf) (w 0x1a1c4b1c5ed0f86 0x1aac36349658ab2 0x1f3c0a3818b0d8f 0x1c2c1a849678d0e)) (q (w 0x1f0c4b5c6ad12d3 0x24e44b4496d8d0e 0x1e224b8c26312df 0x1e4436149739272) (w 0x255c13049758dce 0x20ac11b882e92ef 0x25ee387835292f3 0x62a4bec0ff0949))) (q (q (w 0x89c131497f828e 0x260e415882f1303 0x26160e082a1001d 0x261e467838511c1) (w 0x192a4c4c2ef0595 0xe6c252498b857a 0x263e4b0876a931b 0x1eac2f349918bca)) (q (w 0x10841b449938cb6 0x62a4cac39b071e 0x1c2c1a7499792ea 0xa8a4cdc6ad1333) (w 0x93c33e499d8562 0x252c385499f849a 0x268e1a783131343 0xd2a4d2c5c70be5))))) (q (q (q (q (w 0xd424d3c6ad0e16 0x18c430a49a98d0a 0x26b6214851c9357 0x3a4d7c57b0cbd) (w 0x21c00749b190ae 0x1eda043c86f1096 0x1b84132484b8d5a 0x26ce38683508dc3)) (q (w 0x1cd24dac7b90d46 0x1ab437049b78f22 0x26e61a886e18e16 0x14724ddc68d1089) (w 0x1d8c39b49bd886a 0xd2a4e0c6e9137f 0x1a9437a49c385ca 0x1ee43dd870c938b))) (q (q (w 0x27262838836938f 0x1c124e5c7c50ea5 0x1eec37f49cd8d52 0x1d6a4e8c6bf139f) (w 0x216c00749cd939a 0x274e4e587b690b7 0x2756475850711b9 0x3a4ebc86d001d)) (q (w 0x1a84390484f909e 0xda24ecc6d106c2 0x13f427c89db884a 0x277e28c851d13bb) (w 0x276a4f0c3850809 0x1f2434349e389d6 0xda24f3c6a513cb 0x135a4f4c4fd09f2)))) (q (q (q (w 0x233a4f5c4f50776 0x1b9a4f6c5090a1a 0x24e43db49ef8d4e 0x584004815e93e3) (w 0x58620f836882bf 0x27ce422850f11b9 0x27d6419850f1179 0x27d4288850d1069)) (q (w 0x2234283888e93eb 0x27e63e286f093ef 0x27f616789fb8e16 0x1be24ffc2870629) (w 0x280636282cf0d52 0x1b04501c7ad0e95 0x281e3e28746940b 0x258435e4a098f4e))) (q (q (w 0x28364e286c09417 0x1c542f686ab0f25 0x283e4a1870a8e2b 0x1a1c37387910f95) (w 0x1baa508c2650dcf 0x284e13286eb8d56 0x285644682ef11b5 0x1ee250bc4f506d1)) (q (w 0x1aa43624a198f76 0x1ab437e83149437 0x28761a886fd8e16 0x1b1413286a90dd1) (w 0x1b1642b81d48d53 0x75242bc71906c1 0x1a84368486d90da 0xf2426b46a1838e)))))) (q (q (q (q (q (w 0x12644b587468da3 0x25ae31886628e8f 0xd5250fc45f0945 0x30c007435593fa) (w 0x2886318861293fb 0x130a511c52b0b4d 0x1cba512c6a30eaa 0x10d44f4472f8f8a)) (q (w 0x28a63dd8754944f 0x28b62618a2b8e92 0x289e4228a27107d 0x1452517c6911085) (w 0x27a41b48a31885e 0x1994519c63d0af6 0x15c44844a358cc6 0x1a4446d4a3791f6))) (q (q (w 0x233421489089473 0xb3c4d386f09477 0x28f6318865e934f 0xff451fc9b70d85) (w 0x235c2b888d29483 0x291607b812e9487 0x63248fc91f0de9 0x291e41588751482)) (q (w 0x2926415850f10ed 0x102c20280530125 0x21d4288882a9497 0x27264e48834949b) (w 0x2724287850b119d 0x293e1e484d09393 0x2946421850b11d1 0x232a529c5590a85)))) (q (q (q (w 0x236a52ac8430a22 0x63252bc8430a1e 0x21240074a598e26 0x11f40bb80da94b7) (w 0x214c0074177816e 0x2104291883c90a7 0x297e15a80da94bb 0x25d613289750319)) (q (w 0x128a4cac9950bf1 0x6f40fe4a6188aa 0x82410685f883fb 0x17d41d0858894c7) (w 0x1a9c3c74a658bee 0x20fa534c5ed14cf 0x258e4a0868712c6 0x29ae02b85ab0a61))) (q (q (w 0x29b612682570b55 0x1df2537c3e90bbd 0xe242054a718f8a 0x29d6113831694e7) (w 0xc2618581d10611 0x1a14185c6e106a5 0x179a53bc1e30dc3 0x1eb43cc4a7992e6)) (q (w 0x1df253ec70114f7 0xd323bec5e712c2 0x1f143ca49618d0a 0x2a06107828094ff) (w 0xd3a0fdc20b03f5 0x2a163388a83938e 0x2a1e2ca8a710f6d 0x2a263cb87bb0de5))))) (q (q (q (q (w 0x19c4425c84b0f29 0x41c081800e9517 0x1ea650c87a8951b 0x1a52547c6fd069d) (w 0x43648a918f66 0x8841148a93838e 0x2a562ab86568453 0x210a30fc61f0cb1)) (q (w 0x1edc3384a978c3a 0x2a6e3dd87969533 0x2a763018a890599 0x1bcc32c848b0599) (w 0x1e5c35686a30f4e 0x1962351c6850f2a 0x123c24282cd128e 0x1a8e34286a30c0a))) (q (q (w 0x1db23cac6851331 0x26e23cbc7970f76 0x2a5c4224a9f83c6 0x2a863428970952f) (w 0x1a540004aa3844e 0xe6c1c846958d2e 0x2a9650c878a8d2f 0x1812553c61b0cdd)) (q (w 0x27bc1304aa98c3a 0x1bc435687949557 0x2ab61768795859e 0x1a5e20686970811) (w 0x1b8a557c99b0de1 0x26d43384ab18f76 0xb3255ac61d1567 0xbbc4044aaf955e)))) (q (q (q (w 0x268418b4ab785da 0x2ae6342834f1343 0x2aee45682271109 0xb3a55ec2ef10dd) (w 0x109c1b44abf83c6 0x1aae35587069583 0x19ba561c61d0ce1 0xbbc4654ac58b62)) (q (w 0x14be0e1852e958f 0x1bda564c94b0f6d 0x15c2d74acb8d4e 0xf1c2064acd80aa) (w 0x2b46541866c959f 0x16ba569ca890c09 0x1a8a56ac05100a6 0xd4a56bc2910c3a))) (q (q (w 0x156432d4ad985de 0x2b762e385a695b7 0x19ea56fc6a70e21 0x1a145474ae18c36) (w 0x2b7e56f878e95c7 0xa445714ae586a6 0x2ba62e3867a95cf 0x1e3c353871106a1)) (q (w 0x255e4ab826295d7 0x134450bc4f1142d 0x27ee4fd82cc95db 0x2b82577c0f70941) (w 0x1352578c6010b62 0x1e443c1415782ae 0x1dc257ac70315e7 0x15141658acb9596))))))) (q (q (q (q (q (q (w 0x2be6148831495ef 0x89c2cc8af5062d 0x2bee3dd877e95eb 0x17aa57ec47708cd) (w 0x109c2054aff8b62 0x1e643d687809603 0x17ca3c0c6010b2a 0x25cc13147998ae6)) (q (w 0x2c0e0eb855092e7 0x9923bfcab10efd 0x16c42ca4ab183c6 0x2c1e2d885f2960b) (w 0x1c6439fc7b30e7d 0x2c2e1b0844b1613 0x2332393c7b30e4d 0x5444eb4b0d8c3a))) (q (q (w 0x13a44f14b0f93aa 0x2c4628c851d13c7 0x296a589c4290a29 0x136a58ac08d0122) (w 0x18f433f4b17878e 0x2c6e258865a9633 0x19ca56dc68515b5 0xde42524b1d8b66)) (q (w 0x145420084a4963f 0x2c7c251836908ea 0x2c8e22e84da9643 0x1dba592c5b30bd5) (w 0x29e41324b278f5a 0x2ca6275836894f3 0x1022595c4e909a1 0xde42024b2d8122)))) (q (q (q (w 0x15042c785e6965f 0x84c2c4458f84c2 0xda2598c5f30bee 0x145425283e10736) (w 0xb3c48f82609667 0x2cde55285e6966b 0x192259cc47506d1 0x2cee32f8665057a)) (q (w 0x2ca259ec2b3066d 0x66428e4b2989d2 0x2d0650987b0967f 0x19625a1c1990811) (w 0x73c1414b458962 0x2a2c3024283850a 0x127a142c6850522 0x83c1834a8b8802))) (q (q (w 0x2bc65788594968f 0xb3a5a4c1970a31 0x197a5a5c5431596 0x2d3e2ab8b4d8c36) (w 0x1e2437287710b1d 0x1bdc35686a50d4e 0x156416786f10dea 0x163e0f1868505e6)) (q (w 0x161a352c2b1060d 0x1a9e32f8663042e 0x1b963428a870ce5 0x582378c1f90a9d) (w 0x25cc2f54161884a 0x19ca4b9c5b3044e 0x89c2d9826313e2 0x93c53749f18d0a))))) (q (q (q (q (w 0x98a543c5a50b5e 0x10a42024b5193de 0x216c28389b096a7 0x1fce3f9800e96ab) (w 0x1ab45abc7b70ce5 0x1ab43c485ea96b3 0x247e48f82ce8d5b 0xd840008a910e31)) (q (w 0x32c018802d0e33 0x2a4608e811f019e 0x2d6e144828f1525 0x2d76465850911d1) (w 0x2d7e25184750a31 0xda20e4c1c9001d 0x14244454b61886a 0x14243ff4b63911e))) (q (q (w 0x14843094b658ff6 0x14741f3851896cf 0x22fc28388bc96d3 0x27640e34b6b93da) (w 0x2db6276851893b3 0x2dbe462850d11a9 0x2dc63ef850d0fb9 0x2dce43a850d10ed)) (q (w 0x2dd646b850d118d 0x22825bbc6ab0629 0x205a5bcc89f0a0e 0x23825bdc8cf0282) (w 0x21e25bec8d30a0e 0x1ffa5bfc8770a0e 0x1fd25c0c7fd0a0e 0x19ca5c1c86f05da)))) (q (q (q (w 0x2e1634285b309c2 0x2e1e46b850711c9 0x2240d180570819 0x13d41e084d69713) (w 0x2e3623d86109717 0x10125c7c45709aa 0x13b433f4b91878e 0x197c10b86629727)) (q (w 0xf7c12389d8972b 0x19cc17a82f708e2 0xd3c0b5816d0ce2 0xbd638586b70f6e) (w 0xf9412b859d0bb5 0xf7e33f867b0c22 0x11c626d83e309a9 0x1ade28780e50311))) (q (q (w 0x1afa5cbc29d0c31 0x27440c54b998f76 0x28a43e34b9b862a 0x2e7e34384c1173b) (w 0xbee01782fb023d 0x2e861d583b10e31 0xbd6348813705e9 0x2e8e1d0839b0aa5)) (q (w 0x13b45c982570cf5 0x134402b83d2974b 0x28340c64ba789aa 0x95c0ea4ba9859a) (w 0x198c5ca867b0572 0x2eb6346834e9757 0x10f24a7c691129d 0xd9428a8519035e)))))) (q (q (q (q (q (w 0xfb42ee4baf86ce 0x166c18886069763 0x13045ac87528623 0x2ed62d985949767) (w 0x85400e839f0075 0x2ee62b885f8976f 0x24945cccb990ea9 0x1c625ddc147098a)) (q (w 0x7a25dec4470882 0x7a62a2853f0aba 0x1e445dfc7cb0d0d 0x7a45e1c7711783) (w 0x434e87610da6 0xec41b7851101e2 0x156c5de849b01de 0x151429f83fd002a))) (q (q (w 0x1e443a5876f0e6a 0x14443e487cb0f5a 0x7a61d583b106de 0x2d825e2c2f906a5) (w 0x4dc2624b61885e 0x94c5d84bc7875e 0x2eca5d8c5f90be6 0x1e443ac4bc98d16)) (q (w 0x1e0e2cd84c10f06 0x4d40c44bcb875e 0x15c0278408979b 0x2f463e38686979f) (w 0x1d6c30087630f39 0x24fe49f875a97a7 0x266e343899b0f85 0x18cc0ea85cb0b15)))) (q (q (q (w 0xa1c30a4bd58c76 0xb344f386f497af 0x279e5e087348deb 0x203a5ecc61b17ad) (w 0x28341664bdb81a6 0x2f7e2e3888697bb 0x7525f0c07514b1 0x1a9c1588be38b96)) (q (w 0x22025f2c663172a 0x2f7e347868917be 0x1f5a5f3c5750a9d 0x1edc3374be98876) (w 0x1a1c3e187c517d7 0x20ac491887097db 0x2fc63dd8bd097df 0x2fd63368bf38f72))) (q (q (w 0x1d1a390c72106c1 0x19bc443474781e6 0x2f9a5fbc61b0c6e 0x2f9e0ea85df03e2) (w 0x15345fcc0290a9d 0x18dc5f381cf17aa 0xd9c29586110c76 0x20ac2858bee97f7)) (q (w 0x128c06e8109067a 0x2f0e5e1853e97df 0x1a9a5fec8810ab2 0x198a5f1cb9517c6) (w 0xa645f14bff933a 0x128c05f8be397fe 0x195a600c6330c2a 0x1dac3e287a7157a))))) (q (q (q (q (w 0x93c2d785210a7e 0x2c4c44085df0ab2 0x18dc23d849f06d6 0x300e43e83670c36) (w 0x156429f89490cb5 0x19ca4a4c87d1102 0x2ff443e49c7938e 0x1ac55e8ba897fb)) (q (w 0x142c5fe84290812 0x301606e886f1056 0x15644c8c9910a7d 0x102420784291102) (w 0xdac0078c050112 0xa1c251849f017e 0x300c30886150a42 0x21245f78c01110a))) (q (q (w 0x2fbe43c887d0b62 0x1a9a600c5ef0cbd 0x300e1c8863316a6 0x1e3a068c0d10259) (w 0x30162f28bc19782 0x22145a988810ab2 0xe44202840f1806 0x21f42d88bef16fe)) (q (w 0x1a1c35687c297df 0x18cc5f286148d5b 0x1d8c3a74c039092 0x1a1c5ac87c2980f) (w 0x302611d898496b3 0x2d640d284e1101d 0x221c3a3882b0a32 0x14242d8863708f6)))) (q (q (q (w 0x1f3a605c87506de 0x2d6425d8c0d96ee 0xd0424988710d0e 0x171c3b188870e9e) (w 0x20ac55e89490f9a 0x185429082870e8e 0x16c44378c0b0c22 0x21f443a836f0a12)) (q (w 0x18dc5f688868977 0x21d428485b10c36 0x1e242f3474790f2 0x51c5bb474f8f8a) (w 0xd14343882b0f9e 0xa745bbc8711293 0x1d1c607c615050e 0x300c44285090976))) (q (q (w 0x21d41c7849f10ee 0x2fda3a3c87917de 0x14fc3b587c50f6e 0x156412785af0a42) (w 0xd9c2d888810bbe 0x1f1417a4bf78c6e 0x20ac40787c309c2 0x14640d381ad0d0e)) (q (w 0x21cc31b847b110e 0x21d4284887b108e 0x13e45ab888685eb 0x1f5c0d8851709ba) (w 0x1e242f2840f082a 0x156429f876b0f8a 0x13845ed84808a2f 0x1944336876b89ba)))))))) (q (q (q (q (q (q (q (w 0x1eb43db876f0a7e 0x1a1c3e187c90f8a 0x145c44085c7110e 0x1fd417a86110a42) (w 0x16c43a384ad0962 0x300c442836f0a12 0x21d41c7849f10ee 0x145e43e887917de)) (q (w 0x20ac03a80f3148d 0x6c40d3840f0fae 0x1d1e43a85190a2a 0x1dbc33686510a7d) (w 0x1f243e287ad0f6e 0x2b243394b578f86 0x3c0ac8871062a 0x212409982870186))) (q (q (w 0x13c423d88870c2a 0x145c26d84d109ba 0xf2c00745178b62 0x127c251838f017e) (w 0x2fbe5bf8bec97b7 0x18dc443861b0b62 0x1352601c59d0c22 0x2f6c60183cd13fa)) (q (w 0x2124308861908f6 0x179228bc5170b3a 0x22042ac893d0f56 0x24a45d647ab90fa) (w 0x1bee38b86fa927b 0x27f607582f30de9 0x128a601c40f0bc9 0x1012608c49f004e)))) (q (q (q (w 0x2fdc3d5836b081e 0x186c43e85b11626 0x1eae319888508f6 0x1d8c03a873707f9) (w 0x10ec3e6882b0fae 0x2fdc28a8345081e 0x22143d5887506de 0x303c43e863308f6)) (q (w 0x21e4608887716fe 0x8c20247378a2e 0x1eac6054c138812 0x1ab444047ab90fa) (w 0x16c4609840f0852 0x12ec5f288849817 0x21bc3d586151816 0x21dc5bf88490e6e))) (q (q (w 0x12ee28b88791822 0x258a39bc3010cc5 0x146420681a700d6 0x2fdc2ac836b091a) (w 0x304c589840f1102 0x221425887f508f6 0x12b43fa82f50c66 0x123631988850962)) (q (w 0x1d1c26e8b570d0d 0x2f8c44284b10fea 0x1484605887506de 0x21bc24686110c2a) (w 0x21dc00285b11092 0x123643e85171822 0x4bc3d782e50cad 0x10343c780190f22))))) (q (q (q (q (w 0x2fdc2ac836b0bca 0x304c589840f1102 0x11ec23f861b0b62 0x3f417a8633110a) (w 0x221425884ad0fea 0x1d3c3e140fd8c66 0x3f460742f58d0e 0x21dc5bf84bb091a)) (q (w 0x21e428b887d1822 0x21c44a482a281fb 0x27a433f831b0566 0x14246c2871092) (w 0x2dfc28b86370c2a 0x145c07e88871822 0x2fbc44340fd90f2 0x184430d86371822))) (q (q (w 0x145c2d880fd0b3a 0x12ee158866281fb 0x2fb23a3cb2b01f9 0x18dc608888716e6) (w 0x16741e386110c36 0x145c2d880fd0e8e 0x145e2148c1281fb 0x8f23a3c94d0cb5)) (q (w 0xb44437474f864e 0x153c16f81f88f1f 0x1e3a16fc52b17aa 0x15d42a782dd03ae) (w 0x1bcc16f81cf0bbe 0x37433787b90f76 0x2fec1b385b10946 0x1864143861b1092)))) (q (q (q (w 0x14ac3088637110e 0xf2c4a942df81fa 0x15342a7838d03f2 0x73c1278bd50b5e) (w 0x2c4c1c646f38a56 0x177c0ea85750a9a 0x2fec1b382df0de6 0x186423d863b1092)) (q (w 0x3f429586110c6e 0x18542958be481fb 0x2f7c44286330c22 0x127a07ec84901fa) (w 0xe4216fcc11071e 0x8f2379c4051826 0x20aa3c7c0511812 0x14523d5c80f034a))) (q (q (w 0xda43d7c3ed07d2 0x1d3a07ec0fd0f73 0x2c9c29f474f80aa 0x254e34385570f92) (w 0x1a9a4b1c1a71055 0x3cc0c44b2b88ee 0x2f5622987b896af 0x1ebc595cb2b06d1)) (q (w 0x300428a4be381fa 0xda423b847517cb 0x2f8e07e8be30b92 0x16bc27083a91765) (w 0x11d428a4bef901e 0x2fde07e87af06d2 0x22042ac840f1809 0x114c5bf8bf70b62)))))) (q (q (q (q (q (w 0x3f43d7836908ae 0x21f45f1888517be 0x1d44b187f497ef 0x1cd424983fd0962) (w 0x1f2c3d687910e96 0xdbc3eb86870f92 0x146443a840f0876 0x2dfc43b8b130a2a)) (q (w 0xda422b845308ea 0x22145ef8bf70b92 0x21f407e843f17c6 0x2f8e2ac853e92c7) (w 0x2e841ff81810991 0x1cd424d80f101de 0x1eb43c887550e96 0x1f1c3e487cb0f76))) (q (q (w 0x3c6169866281df 0x15e42a7820b0cc9 0xda42e881d48303 0x198c5fbc4770c6a) (w 0x16ba5fdc52b0302 0xb4c3094c05847a 0x15e40f7854e9817 0x11d45d5867e981f)) (q (w 0x2eae2e6863106d2 0x17442d7874f09ad 0x115c1b483e507da 0x1c741b0474f8a56) (w 0x9640bf8bee8e3b 0x11d419183210636 0x119415181d508f2 0x184c06382d30562)))) (q (q (q (w 0x6045fd8b7f17ee 0x10fc2d884b717aa 0x2eac44389630a56 0x3a5f7c84901fa) (w 0x15e402a854f03e2 0xfb45fb85af09ae 0x1d3c1b4861307ca 0x2fbc43c845708c6)) (q (w 0x258c29580fd1092 0x3c1e5838c97df 0x16bc2a6854f0052 0x2fde0e7824f0b16) (w 0x2fee2a780290719 0x25742aa4c158a9a 0x2fc437f495d8a9a 0x2f5407e46ff862e))) (q (q (w 0x184c24685de97e3 0xd9c22d847717ee 0x2dfc07e88490f72 0x258c2958bf1096e) (w 0x162c5fc4bf197de 0x192c02a81d1001e 0xfb430985af09ae 0xda43a783e50b9a)) (q (w 0x2fc443c845708c6 0x3f44248bef12ba 0x197a3a7c9630a56 0xf446024bef8ae2) (w 0xe340fc855497e3 0xa5c14c8bf10006 0x14ac60a857503aa 0x11dc23a86131626))))) (q (q (q (q (w 0x17241b4845708a6 0x3f4424874f0b96 0x197a3a7c9630a56 0x15c41b48bf188ee) (w 0x221c34588810b92 0x1d3c5ef88851756 0x3f607e884912c6 0x19ea3a7c61b0ce1)) (q (w 0x142c4a049638c62 0x664275882b10f2 0x102428a851d00d6 0xb7c06e8161077a) (w 0x258a5d5c3690946 0x2f7e345888713d2 0x5845fbc3bd0de5 0x178c5ac4bf986d2))) (q (q (w 0xf8c2d285210a7e 0xdbc207851509ba 0x1a1c3e487ad0ede 0x3f44408bdf10fa) (w 0xc4c1a088708bc7 0x126c07982c91056 0x15142ad81e7177a 0x16ac290821d0a7e)) (q (w 0xfe41d483b10b4a 0x1d2c3b787350bc6 0x1c5c3d687910e0e 0x1a1c3e787c90f96) (w 0xf5c43d884710e6 0xdbc5b9886f06d2 0x2eac43b8bf910ea 0x21f407e888117be)))) (q (q (q (w 0x301627584d08593 0x306643c8c178782 0x258a164c3690592 0xb2460dc88709fa) (w 0x1852164c0fd06d2 0x7a260ec635052e 0x1cd430c83f90a42 0x1f2c4a48791050e)) (q (w 0x178c343882b10e2 0x211c4398345067a 0xb24162836910f6 0x2fe443a836f16e6) (w 0x22045ef8bab10ee 0xda460c887d01fa 0x7a607e83691836 0x1312164c5210a7d))) (q (q (w 0x1c7c1b045e3828e 0x20ac54684a28e3f 0x142c34349499092 0x2a346028878951b) (w 0x1dc43c887cb1292 0x14841b580510a7e 0x16942d584050812 0x156434783bd083e)) (q (w 0x192a4a4c87d1102 0x2a363088619056e 0xda407e894905bd 0x2f0a4a4c1e9110a) (w 0x2fe45d5c87506de 0x22142ac868f0a0e 0x2a34290887d1102 0x252443b81e90cd2))))))) (q (q (q (q (q (q (w 0x2bb25e1c3691832 0x103c4b24aed8782 0x22143478c058a2a 0x2bb44a48b7f13d2) (w 0xda443e8bc3110e 0xd3a0f4c88103d2 0x18d430a4949957a 0x92c0ea878f15db)) (q (w 0x304c2f985f70afa 0xef421085ab0812 0x1514101856e8f1f 0x92c11e456f8a7e) (w 0x16942d38321078a 0x1a3434343c58c32 0x14fc3b887910f96 0x21dc1b783c50a42))) (q (q (w 0x17cc2fb855705be 0x1e3c43a8509085e 0xda443e80fd1092 0x10bc59843c583d2) (w 0xda407e83c50ee3 0x15f40ea43c583d2 0xf9c1598a6d0be6 0x258c30a867d07c6)) (q (w 0xd144a4478f8c62 0x2d845984bc39056 0x21241e288870f1e 0xf160f4836901fa) (w 0x17da25dc4bb0c29 0x1541f3823d0496 0x212423884d1064a 0xd823c7c3c10b56)))) (q (q (q (w 0x1e3c43c4b099612 0x3f41b481e9078a 0x8ec16e8bfe83d3 0x2fc5ed800f0b56) (w 0xf1642484a31822 0x874190831310e1 0x1d8c3ad478f850e 0xc544e684c48eb7)) (q (w 0x21c453681410752 0xc6c5ca880f03aa 0x19f426e85030566 0xa1c319884912c6) (w 0x4dc35e81888ec7 0x1c2c41587c501e6 0x203c1838353034e 0x2c4c21484fb0a3a))) (q (q (w 0x1a345d5886f05ca 0xac43b182d3110e 0x1a9c5ca86630aae 0xf1443b8b7f0cbe) (w 0x148443e80fd096e 0x7a431986150c22 0x1af60ac84da878b 0xb6c5ed800f17fe)) (q (w 0x128c6088663017e 0x30c0788bfe8ec7 0x2eae2d584db0642 0x20aa5ffcc0d0d0d) (w 0x197a606c8710682 0x13c44b1495392a6 0x2dcc34689529833 0x2eac1e3887506de))))) (q (q (q (q (w 0x21f4424876310ee 0xf1443c8c19110e 0x1844290861501fa 0x1d4a1e2c1e90c66) (w 0x3cc16647539242 0x16942908bfc8ec7 0xb7c1b584011626 0x21f2490c515093e)) (q (w 0x2c4c4a9c88112ca 0xbe44a74965881e 0x6c43fa84b11757 0x146428a8367087a) (w 0xd1455e8bac9833 0x1cd41fe80751056 0x1f2c3e287910e16 0x10ec3eb86870f86))) (q (q (w 0x259443a836f1832 0x1454207892110ee 0x21f41e2888501fa 0x18dc443847b0c36) (w 0x142c43c492183d2 0x2d24200882b09a2 0x128c24f82df0a2a 0x2dfc4ad8b7292cb)) (q (w 0x11ec490896592ca 0xcf45bb492183d2 0x30324fec9fd10de 0x12025bbc1370282) (w 0x2ddc40784fb01a6 0x16ac1d4876b098a 0x1eec38387550f1e 0x1fd43e787c70e2e)))) (q (q (q (w 0x185414389fd0d0e 0xf14490888503d2 0x2ffa3b5c87701fa 0xc6c407887116ee) (w 0x221c33d867d0a06 0xa1c0f480fd0ed6 0xa0218dc9210c2a 0x7445fe8a65085a)) (q (w 0x14411a82a30812 0x2f6c00785ab0476 0xb7c05f82dd06d6 0xc6c251849f1822) (w 0xf1444280fd1092 0x248430885210c2a 0x64c191815a8637 0x135405c83cd02e2))) (q (q (w 0x13a424084d10a32 0xd140e982a282e3 0x154061815b047a 0x13cc2d584db0642) (w 0x21e2216c95b078e 0x18540f4831b02e2 0xb7c5b941719242 0x203c5bb8ae28637)) (q (w 0x25944388abd09f6 0x142c4158341068a 0x5c418d842d10f2 0x21244908615050e) (w 0xf1444281e901fa 0x169402c83d082e3 0x2f8c440431b8b4e 0x13a44ad442d90fa)))))) (q (q (q (q (q (w 0x1dae27c867a89e7 0x1a2444389218c6e 0x27f633d888692cb 0xf14442896502e1) (w 0xfe20b8c0fd03d2 0x103c2f641e993ce 0x1a1c5ce84c2878b 0x19ea5cec14112cb)) (q (w 0xdbc1fc4bdb93d2 0x73c2c58c1497fb 0xc9c007823d1822 0x1641e884d50186) (w 0x73c2c586f0981b 0x2614007823d053e 0x18cc4ae8c0d0712 0x1864308836708f6))) (q (q (w 0x1d45cd46f180b2 0x21c43eb882b149a 0x4cc193843b0326 0xf4426a85150a32) (w 0x2c4c143805910ea 0x21241b3847b0de2 0x1452378c6110c32 0x30361f1884987c2)) (q (w 0x14ac2d286f106d2 0x5c607e81711446 0x24ea378c385093d 0xa744a44c1b881e) (w 0x1d54261814110e2 0x1f1c3e287bb0e16 0x203c26e86870f86 0x1d40c5475589fe)))) (q (q (q (w 0x30162848c048f8f 0x129439a836b07f9 0x25043e580dd0f22 0xbb41a947358d0e) (w 0x1cd603a87348f97 0x290603a8a410315 0x2f7e5ef868f1109 0x1f3c38b87070f1d)) (q (w 0x3f430785a70d0e 0x2524442470782e2 0x1e3e415865f068a 0x14fc2ab839701de) (w 0x1c2c3a5876f0926 0x1f0c3e487c50f5a 0x211c439836f0d0e 0x254a077c87d10f6))) (q (q (w 0x22145898515081e 0x3bc43a8b131656 0x11ac5bf8877087e 0x14841b4847508ee) (w 0x11dc383861310f2 0x3be5bf817106d2 0x14b2383c0b914bd 0x6f40fc452d8386)) (q (w 0x14c60e1853083f3 0x90211ec1bf0479 0x6fc11f4241837e 0x7fe0de81fe847f) (w 0xa8a152c1c10549 0x7044ce42a38382 0x1dbe0448b148e97 0x8b20fdc1bd03f5))))) (q (q (q (q (w 0x14d42b5422d836e 0x18b629c862c8ad7 0xee21bbc35706ed 0xd641db43b986b2) (w 0xed61ac83b4876f 0x15b2117c1b7045d 0x14e4317456d8a6a 0xa560dc82948c5f)) (q (w 0x1712149c1b90525 0xd6c22745c58a6e 0x112e1ad844a889f 0x8aa226c35b0899) (w 0x6d40f5422b836e 0xdd61ab837483d7 0x1492293c1bb0a4d 0x6ec29445258376))) (q (q (w 0x14a628589248377 0x2eba3e1cb0f13e5 0x70c53547c589f6 0x8a60db82288f93) (w 0x2ef2492c3591741 0x1444520494986b6 0x2906346896c933b 0x2f9a523ca4d148d)) (q (w 0x1a740004a5f800e 0x1a7e34f80008d3b 0x234cc6990001 0x1b240e340018d36) (w 0x1b2636581c68d37 0x71a365c6cd038d 0x1b5410341c78d9e 0x92636f8248840f)))) (q (q (q (w 0xd82157c6ef055d 0x1d1423943618e36 0x1a1e3e7868688e7 0x92235cc7bb0d71) (w 0x1eec15742498f76 0x11ce3dd8472855f 0x81a35ac7ad0d69 0x1e4435842078f5a)) (q (w 0x1ace38b86b28d63 0x1d9235dc7170d75 0x1ecc36b46cd8f66 0x1b563da86d88d9f) (w 0xd8234cc7b50d31 0x1e9400043618f6a 0x1b263d286c88003 0x1caa36bc7a50e39))) (q (q (w 0x1e1c36546d98f0e 0x1a763b0869c8d97 0x1a7a36fc7610e3d 0x6f4007469f8e12) (w 0x7360e6800e837b 0x3a0e1c1c3001d 0x70400741bf837e 0x72e0e5800e8383)) (q (w 0x3a377c829001d 0x219c007470990ba 0x1c6e432800e8e2f 0x3a38ec869001d) (w 0x1c0ea400f90c2 0x2e00581d4800f 0x149a006c00d03a9 0xd7429241d586ba))))))))) (q (q (q (q (q (q (q (q (w 0x6ee1ae81ba8a4b 0x14920eac53303a9 0x14cc0dd45258a66 0x149e2878b568377) (w 0x24ea38fc50b1775 0x1543e4472b8d1e 0x115c34680ee8e8b 0x11dc5ed888708a6)) (q (w 0x3be07e817106d2 0x197c44287710859 0x2794593853f0aae 0x3bc07e86130a42) (w 0xf8c28a442d90fa 0x182460685a48ec3 0x3bc07e842d0ecb 0x1a34443442d82e2))) (q (q (w 0x16923c3cbdb0ee3 0x10bc3c386090ec2 0xdbc2168bdf1102 0x11945fc80c710ea) (w 0x5c407e8b7f10ee 0x10b6077836710fa 0x203c3b0cb7712c9 0x1e3a3c8c4dd09fe)) (q (w 0x160c39a86871252 0x10c421787d70d4e 0x160e3c88515081e 0x160c28a841f10e9) (w 0x5c4077843f0f22 0x3bc07e87648b07 0x10222c1c58302e2 0x107c1de87358ede)))) (q (q (q (w 0x142428588751056 0x1e3e1b584048ecb 0x5c423087650b05 0x27a43b8458381de) (w 0x22043b2c42f0a2a 0x3f4216858317be 0x21c2216c87901de 0x87409983250dfe)) (q (w 0xf042d584eb09ae 0x18245ed88870d1a 0xf045fc85a516e6 0x5c407e842d08ba) (w 0x1d2a077c0ef06ce 0x155433181f70642 0x184c589838912ba 0x116c23b83d1037e))) (q (q (w 0x1641b4845708ea 0x160e0fb82a2885b 0x5c45118c0d0859 0x3bc07e852b0b4a) (w 0x7041c5846481df 0x1a4444240fd818e 0x21d41d78bfc82e3 0x16cc5ed8886885b)) (q (w 0x21fc2ac85e50b62 0x2cac44286ff81de 0x28a439847a59102 0x103c214842c8f5b) (w 0x73c2c485f8885b 0x1ece59885dd04a6 0x1d2a3dac1410629 0x14b430847bb85ae))))) (q (q (q (q (w 0x10b44a947c981de 0x21dc5bf8bbf136e 0x221c344887d10f2 0x2af23e7c515081e) (w 0x142c32b882b0212 0x1e243c68943125a 0x22042ac85b30bca 0x1f3c25182df1626)) (q (w 0x221428a8689081e 0x18dc319847b110e 0xda443e87c90c36 0x1e36077887f10f2) (w 0x1e923e7ca670bcd 0x2efc4db8a67085a 0x21dc23b80ef10fe 0x103c43e836908a6))) (q (q (w 0x2cac60087868f4b 0x14543d28691110a 0x2dfc23b847510f2 0x1e1e1b4878d08a6) (w 0x21c418a8ac90cdd 0x156417a8a4902aa 0x22042d986891822 0x2c4c44388850382)) (q (w 0x186c31b86330792 0x30c2688ba7050e 0x13a430c86110266 0xda43c38457171e) (w 0x3bc43f887d0a5a 0x2c00381c08f0f 0x10bc37f88808f1b 0x1d5428a46ff881e)))) (q (q (q (w 0x1bfe5df8a670dfe 0x1dbc28a83e30811 0x142c43a882b083e 0x31c21f86ff0a12) (w 0x1e1c077852d0c26 0x22143e4887d10f2 0x1d561d78b9e8dff 0x1e4621787910a29)) (q (w 0x142c43a87351055 0x184c06387910a12 0x10bc28a83e3087e 0x3bc3c3852d0d4e) (w 0x119406386128e6b 0x1bfc39a87c88f23 0xfb42fb46ff90f2 0x22042e98bda8e6b))) (q (q (w 0x1e96344868f110e 0x1e9444287650d4d 0x21d237fc7870dfe 0x10bc20f8881180a) (w 0x2cdc33847658a2a 0x22042ac85b30f4b 0x21fc26e83e71762 0x174c59847c9910e)) (q (w 0x157c2b089d89053 0x217650c866e8abf 0x192c0e885890f91 0x186c077836713d2) (w 0x22143b2887d110a 0x1e1c37f887910fa 0x1d964a18a988b13 0x1f2626e8ab3110d)))))) (q (q (q (q (q (w 0x2fb2430cadf0bd5 0x220443a85b30a12 0x1f2428a842f083e 0x1e1c2c48631110e) (w 0x186c077887f10f2 0x18c43b845898dfe 0x1a7437647c982e2 0x1bfc3e4858890cb)) (q (w 0x13ac42484d08b13 0x1f261e184d68dff 0x219e32c8a090929 0x1452434c3bb0de5) (w 0x2674415493b883e 0x21d4099836f0326 0xf8420f87d709ae 0x2da428a840f0862))) (q (q (w 0x117443b84eb10fa 0x16263c385890dfe 0xfa42178bdf1101 0x1e1e37d82cc8dff) (w 0x2e324a9c1370a4d 0x11dc30c496588ea 0x1a244424a098c26 0x29ae31b8633110e)) (q (w 0x131254cca3f0315 0xebc3e6875b16ee 0x22042d98b58957b 0x137455e88750852) (w 0x62c4154b0f90fe 0x21c4204834100d6 0x273c26287b50752 0x1f345e88a1b0eb6)))) (q (q (q (w 0x14c1ea4b1596ee 0x2cde20584051657 0x2c3c55e8b1510e9 0x21fc43c888709ba) (w 0x21d255ec615050e 0x2c3e2848b7f0de2 0x11ec43c880f157a 0x13a427c84fb08ea)) (q (w 0x5260a4822a957b 0x252436e86950992 0x16e402086df10ae 0x166c1b8836d0b76) (w 0x1d6c1fc83fb0b2a 0x2efc3e689b715e6 0x1484423887310f6 0x2d240864b15875e))) (q (q (w 0x128c608812305ba 0x1daa091c0b90a32 0x2efc4438af3160a 0x103c0918877162a) (w 0x148423585150902 0x2f0a091c615075e 0x10ec1fd87d700ea 0x2efc60c870b136e)) (q (w 0x145420783f31286 0x1d45f488808faf 0x2bec4158a47176a 0x3741fc87311692) (w 0x21dc24f84a306d6 0x221c442840f0fae 0x186c31b86330a2a 0x2e9c43c83af0246))))) (q (q (q (q (w 0xda455e887f07e6 0x48e29080ef0b12 0x12343c48b25110d 0x103c05c88811286) (w 0x185428a84811626 0x1772246c0ef10fe 0x291e2f985f904a6 0x3bc1b48abd0919)) (q (w 0x12362c4812310ea 0x22045da8af3177d 0x2e6c4154b0590fe 0x146c205819300d6) (w 0x21c40998b050852 0xd140b9815a960b 0xacc21482a30a36 0x2c14443867f07be))) (q (q (w 0xc8c06181c10712 0x134426a8a4f0752 0x1854143848d10f2 0x14840778369157a) (w 0xf7e2c4812310ea 0x123644085b30d59 0x14545898887081e 0x48c43a83df0c6e)) (q (w 0x16241b48abd10fe 0xdac0f4412381de 0xebc3eb8877093e 0x186c43a8ba710f2) (w 0x14542078633110a 0x16240918611157a 0x7a6077887f06d2 0x103c0f48b130919)))) (q (q (q (w 0x184431b8515110e 0xda455e887f0246 0x1a52091c0ef0b12 0x1b7c42b86dd0292) (w 0xdc41b6824507ba 0x166c26084c90082 0x1d6c1fd83f90b2a 0x2efc3e689b715e6)) (q (w 0xebc423887310f6 0x14542078b248293 0x21fc4a187891102 0x19fc12b85da83d3) (w 0x221a246c76b07bf 0x7a6589848d03d2 0x1a7409d81450f55 0x13243b38371007e))) (q (q (w 0x1d6c0ea83fb07f2 0x2efc3e68149136e 0x21d41d7884710e6 0x11ac29d887f0bfa) (w 0x146428a840f10ee 0x11dc43c81e9157a 0x48c21f845708a6 0x3bc2c48369157a)) (q (w 0x114c5d388788247 0x52643a8b730a12 0x29240f4c19309a9 0x2dfa356c6f116fe) (w 0x14623d5c45708a6 0x5243d586ad8d5a 0x16240778abd0246 0x21743c5412386d2))))))) (q (q (q (q (q (q (w 0x1eae20785ea8293 0x50433989d30989 0x18cc5f747d789c2 0x16cc57587aa908f) (w 0x21ce2708bc690bb 0x105443dca670bd5 0x2c164da8672957b 0x2a0258ac93f178d)) (q (w 0x192c30a4b5784a6 0x2e36290861896b3 0xfea5cdc69f0ed1 0x21841a849e793ce) (w 0x17cc2ab8746973f 0x2e863858bac8e8f 0x154a5d7c43f0c29 0xfea5ddc55703ae))) (q (q (w 0x2a6603a84151532 0x2d9a5dec1370d6d 0x15c45d84b67850e 0x2f7e2d98b049787) (w 0x1262cb80490769 0x13525f3c5b3173d 0xf842684be9887e 0x40c23084a697fb)) (q (w 0x107c1c2840b0ede 0x142428588751056 0x2dca602c87916fe 0xf8420f84d108ba) (w 0x118c3b74c1989d6 0x2dcc1dd840909a2 0xe2c253476f9492 0x29340a88a5b020e)))) (q (q (q (w 0x11c426883c30776 0x13ac60c876f08ba 0x1624091896d180a 0x220442388848247) (w 0x221c253c68b0d12 0x211c0b8476f89f2 0x29ac3b780ef091a 0x48c1b484a7110e)) (q (w 0x10a428d40ef8b12 0x1dbe3498122894f 0x15c42f985d30ee1 0x1a44442876f1102) (w 0x48c07786ff0b12 0x19c453487be81df 0x3bc441861d09ba 0x103c1b484f9110e))) (q (q (w 0x48e43e88810ab2 0x1302224c4491249 0x1424222842d0f5a 0x10b62148875075e) (w 0x10a443a85090ec9 0x13a443c84dd0246 0x3bc44188850c3a 0x48e1b484f9110e)) (q (w 0x18742c4c4dd0ec9 0x13e444380ef1106 0x24c23b2c3690dff 0x4243fa886f05e6) (w 0x142c251882b01f6 0x21e423a876516fe 0x3bc441861d09d2 0x15641b484f9110e))))) (q (q (q (q (w 0x22123b2c87d1102 0x2b4237fc3690dfe 0x2cc43fa85b105f2 0x142c28e882b034e) (w 0x137409187650dfe 0x221430e84e910f2 0x13e444380ef1106 0x1624443412386d2)) (q (w 0x1d9658788788b13 0x1bfa3b7c0eb10cd 0x13a423a81230eca 0xebc5d9412386d2) (w 0x11143b046ff8b66 0x28923b0c80f09ba 0x1bd42c48bd10bfe 0x3745bb82db10de))) (q (q (w 0x13743b088770946 0x13e433182e5101e 0x21e427d847b08ea 0x3bc441836909d2) (w 0x1d9435345898246 0x11ec23a84e90b12 0x21fa37ac12306d2 0xb7c18d8877085a)) (q (w 0x137444184291802 0x21f4274887908ea 0x11ec0778bef0a5e 0x1d6c3b9442d86d2) (w 0xebc1b7853f0982 0x1d965078bac8ec3 0x14723b8c5b10bed 0x128c415842d032e)))) (q (q (q (w 0x1bd42c48b7f0a16 0x13a443c84750246 0x26dc1ff412386d2 0x16261c8840a885b) (w 0x2aca37ac0530006 0x177a3d6c61d09c2 0x21fe2d78867849e 0xbcc3b749318b4a)) (q (w 0x283e34f877a8edf 0x2a6c3004a258ad6 0x29ae30e894e94d3 0x1b7c3c24b0f85f2) (w 0x2e6c29245c58b8a 0x2dde22882de8f0b 0x296a5d9c0e31239 0x134426a80bd00ae))) (q (q (w 0x301622884a31822 0x1fd460d82f915c9 0x20ac28c8515034e 0x21d458988810a16) (w 0x2d242524c198a12 0x306443e8c1f870a 0x20ac284887516fe 0x2dca60cc8790a16)) (q (w 0x3fc52d4c21980a 0x69c52484a115de 0x306c356887c8943 0xbe44b0871114ce) (w 0x100444084a10fea 0x135402b8c211626 0x145428c8c1909a2 0x18742d889fc8943)))))) (q (q (q (q (q (w 0x24b453386590f56 0x12c44b0870f0e22 0x2c4c3fa888105f2 0x21dc5248b73034e) (w 0x1454250847708a2 0x25b44418c190a32 0x2214091836901de 0x17042df89d88943)) (q (w 0x21f62ab85ec8d5b 0x221a4fec61b0cbe 0x2d5c2f94a5b9482 0x2d5e16d866295df) (w 0x18f41efc3df0cf5 0x306e09984d49833 0x308621f83a909a1 0x198a498c3c71261))) (q (q (w 0x1c541a94c238c36 0x309e1728557184b 0x18f4614c6630cbe 0x30b61b7853e9857) (w 0x2dcc2848c0510f1 0x2e12617c36910ea 0x27f433849b5936a 0x1c343888a1914ce)) (q (w 0x203c44384e106a2 0x1c5638a8350901f 0x20ac0d28c2b101d 0x103c28c88790a16) (w 0x203e58988810a2a 0x27f614889fb12c1 0x21c44378b8301d6 0x69c1a083450fea)))) (q (q (q (w 0x220c60288771492 0x203c1b4851901de 0x48c250896d185e 0x1384261412386d2) (w 0xafc32344a1826e 0x21c65e984c0901f 0x203e33d880f0d01 0x2c24226488387d2)) (q (w 0x2e0e2918594889b 0x13025c2c0fb0945 0x16cc3364bd3887e 0xdac21f849e980b) (w 0x127c06084689857 0x15cc2a64c2f894a 0xdfc2a64c3186fe 0x30c62958c309867))) (q (q (w 0x30d61ce839b0be5 0x30de2fb83a10be9 0x2a3261cc0fb0949 0x14ac2d24c3b8a56) (w 0x196c156862c987b 0x18dc2298610855b 0xab615686548c5b 0x180c30080b50895)) (q (w 0x17241e085a4987f 0xfe402183b89883 0xdac252404387fa 0x1652621c53f0773) (w 0x1a7a1ecc3dd07b2 0xdfc24f406f80de 0x2c265848c3e988b 0x135a602c61d1809))))) (q (q (q (q (w 0x153a623c159079a 0x1a02624c555073a 0xf8c18d4c4b863a 0x1292626c52b187a) (w 0xe041b44c4f8716 0x314e61a849e98a3 0x314a62ac2870599 0x182433e4c538b8e)) (q (w 0x3142334c578636 0xf0460b8c5989ae 0x19ba62dc36709d6 0x4cc4ff4c5d8b66) (w 0x2f4a4ffc4d50c2a 0x242324bd38752 0xbdc1a64c5f87a2 0x19c431586290d5a))) (q (q (w 0x8cc2ef42f78ce6 0x30ba630c5af0b4a 0x30ba631c3650736 0xbda632c36506fe) (w 0x1a1c5e889291432 0xd8c2b98a4698cf 0x3141e984d698d3 0xf4e5d384670012)) (q (w 0x269418d85730a5d 0x10542f64c6b8b8e 0x16bc1f6886698db 0x41c62748678b4a) (w 0x31c608384a498df 0x1292639c5771699 0xa40fc4c758702 0x10fc1d48af098ef)))) (q (q (q (w 0x1532578c4d509ae 0xb6463bc54f18ee 0x31e62a781810cca 0xda263dc5c90b49) (w 0x15411e4c7d8af6 0x31fe2d285af0ba2 0x30ca640c5770a99 0x42c6274c338aee)) (q (w 0x321623d8b3a9907 0x2cea643c57117de 0xb7a644c3650af6 0x17242f94c8b9672) (w 0x323e3248662991b 0x1a0262ccc5909a1 0xda2648c5cf14da 0xbf43304c938b9a))) (q (q (w 0xcbc3404c958c7e 0xcac33f4c978b9e 0x19c0554c998c7e 0x2e2c2e68c4a9937) (w 0xd941d08b3a9717 0x327e1058306993b 0x19c2650c2fd0cc5 0xcd43404ca39846)) (q (w 0xb944cd4ca58b9e 0x32a617f8664994f 0x48a655c24b0501 0x1922656c36506ce) (w 0x16b2657c58703a2 0x2d844d245ad8752 0x112622184489963 0x3282646cb611919)))))))) (q (q (q (q (q (q (q (w 0x60463b4ca18c6a 0x32d612b867e9967 0x30c16983230545 0x62265bc6150562) (w 0xf9c1b44cb981c6 0x18d414c86149977 0x1e463c88610997b 0x316263cc52b18f1)) (q (w 0x32fe498886706ce 0x3162660c3850a99 0xef41b44cc38776 0x331e127823c998b) (w 0x257e1c3895f0949 0x33261b2863d0d4d 0xeda665c47706d1 0x256a1dbc8570e4e))) (q (q (w 0xda2393c47b08ee 0x11c1db4c199832 0xede1e38cbe808f 0x32fe1b485cd101d) (w 0x33361b28379185d 0x16bc667c0510811 0xef463d4cd18796 0x334e1b0872298f7)) (q (w 0x33562b081df0a81 0xda266bc3a90811 0x30c26a4cd988b6 0x1260248bb499b7) (w 0x102266ec39d0809 0x4142514cdf8796 0x18cc3084ce188c2 0x10845604ce388a6)))) (q (q (q (w 0x2b062bd8a468843 0x2cba672c369084e 0x11842514b2f884e 0x2fde1b18bf699cf) (w 0x102a674c0bf0e95 0x2cae1c289e11656 0xd8c675c379166d 0x33be30d861499db)) (q (w 0x1e82678c3e31671 0xa1c30947a18dbe 0x116622c84d499e7 0xe1425280c10de1) (w 0x33de495879e99eb 0x203a67cc61b0c09 0x199267dc3670ba6 0x320267ec579060a))) (q (q (w 0xc041a44c8186f6 0x34061be840a99ff 0x127a681c4450925 0x126a682c37908c2) (w 0xc5a515c4c11456 0xde424f49cd939a 0x27a465f4d0788ba 0x342631f8662997f)) (q (w 0xda2685c63f0ccd 0x1a4c4404d0d88f6 0x19d432f4d0f92da 0x27a42bd85f31a23) (w 0x25b40b88d138a2a 0x19ea68acd0f14b6 0x2d8431e84f90bde 0x345e5b0863d0cbe))))) (q (q (q (q (w 0x296c6878d1502e2 0x29a43a4417192da 0x18ac31486ac94b7 0x343e0a084c294d3) (w 0x257243eca6710f9 0x74c2ef4d158a56 0x3040de4d198c96 0x118c26d4d1b804a)) (q (w 0x347e17c88969a3b 0x1ab2690c52b0b5d 0x18ac691c5650ace 0x13942df86729a4b) (w 0x26864d083509a4f 0x34a627f84fb06d1 0x140c58c4d2b8a2a 0x2c6606186148a07))) (q (q (w 0x28b2696c2b30cfd 0x1342516cd03088a 0x102a681c4d7018a 0xf941e84d2f8122) (w 0xab2698c5af0b4e 0x8340ff42ad8f42 0x30f4295887e83ff 0xa6431a86128f43)) (q (w 0x34ce12885f690ff 0x34d609b850b0315 0x1e1a69bc37b06d1 0x299c5924d3981ba) (w 0x2b2458e47bf8f7e 0x2d443814ac994ea 0x13525a8c22714ea 0x2a6c5784a17942e)))) (q (q (q (w 0x9c42fb4d3b95f6 0x3216642865e9a7b 0x1a9a69fc2910c05 0x1012657cb3b195e) (w 0x1e5c3004d41884e 0x350e1f48cd08f2f 0x26326a2c68515d5 0x2a241674d4781ba)) (q (w 0x346c2524a898c02 0x2b2c2a24d49893e 0x9dc5324acb859e 0x1efc3374d4b839e) (w 0x35363428a828f7f 0x1f3a6a7c92912c1 0xbb453b4d518d0a 0x284e50987749aa7))) (q (q (w 0x2aba6aacd4f0f3d 0x355e3428aaf85da 0x355a142c61d0509 0x356e06e8d598522) (w 0x7026aec3870949 0x11d465d4d5f817e 0xa8a65dc4db09ae 0x358630c8611056e)) (q (w 0x18626b1c2ed06a9 0x2adc1aa4d6588ba 0x74c64d43558d0a 0x155410681f89937) (w 0x2e6c0dd4d678a9a 0x89400980b10522 0xb3c1658545044e 0x27e448c826104ca)))))) (q (q (q (q (q (w 0x1a141a9870b1272 0x89c13040b183c6 0x2c617680b09737 0x166a6b4c1e30f29) (w 0x2345394d6b8a42 0x2aae1138aaa9adb 0x16926b7c0eb1559 0x1662663c5af198e)) (q (w 0xe142aa477f8efe 0x10241cd8cba9ae3 0x75c5d1440d881a 0x7940ed8a929ae7) (w 0x796291860083b7 0x18126baca7d0c09 0x5242f34d778522 0x199433185570c36))) (q (q (w 0x35ee0f18d629af3 0xdd2367c6cf0d35 0x9821abc35719a6 0xa441654cd38dd6) (w 0x35fe1c284a49afb 0x25da4aac95504c1 0x14cc5494d81844e 0xe742524d8386ba)) (q (w 0x1c2c4fc82ca9b0b 0x362603b82649b0f 0x198c5ca82b9060d 0x93c12c805a9b17) (w 0x8401185549b1b 0x220455188fc9b1f 0x11d426b48819152 0x1af635e846788ce)))) (q (q (q (w 0x19ba6c8c0cd0241 0xdf458047a98f52 0xda422b8a169603 0x291c1ce840a9b27) (w 0xa241894d95884e 0x69c6b78b809b2f 0x3e442d4d999392 0x58428e4d9b81ea)) (q (w 0x34e6cd812d01a6 0x58c096c0b70259 0x99403581a30682 0x34c1a8870b1272) (w 0x1a146b787ff1b36 0x36642838b6b1392 0x58e215851c81a7 0x1854592863713a9))) (q (q (w 0x239c295845b11c6 0x367634282870522 0x3ac0d1812d0ffd 0x342096c50701ba) (w 0xb3417687ff1b36 0xe245aa8d9d025a 0x155c2a9854f0806 0x1c444fc8a670bda)) (q (w 0xd045bc89a90e16 0x103c2148161170e 0x75c28389c90d0a 0x2dac06981e316fa) (w 0x1a14534867081a3 0x34428e412d8aca 0x16e436c83b481a3 0x165c2cd874100da))))) (q (q (q (q (w 0x125c114844f12e2 0x14ac1b5852111c6 0x155c47385530a9e 0x196c535862b0c52) (w 0x22d446f84b10cb2 0x1c2c5388a070a0e 0x1a141a9870f125a 0xd8439d841a8453)) (q (w 0xc403680a30d5a 0x47408f8a9102d2 0x2e1a036c4e509c6 0x1b42578b130d5a) (w 0x216446f8b6b13da 0x138c26e8507116a 0x5a61a08b7880db 0x19c2201c9c90512))) (q (q (w 0x1b63428c2300da 0x155c2b885e7170d 0x19bc30d86610837 0x8a4474840300da) (w 0x3ac6ab850713da 0x1c3c35a870d1432 0xd4c38886b114ce 0x106a036c68505da)) (q (w 0x185447342298d0a 0xdac24b843f0bfe 0x196c30d85570aa6 0x141c34284b10cb2) (w 0x103c28a4403850e 0x2e1c4f485ed0837 0x19942ab85710aee 0x355c283840311d2)))) (q (q (q (w 0x24b43858a0701d6 0xd4c3888a670e1e 0x1a140d38b8105da 0xa3c0b444039392) (w 0x355c20188eb00da 0x20643f08b8101d6 0x3440d281a9034e 0x78c0f081d916fa)) (q (w 0x141c4e480d303ae 0x3461a2888e80db 0x1b628389c900da 0x34e473861d11d5) (w 0x4b20b4c37b13d1 0x2e1c33985ed0ace 0x1464207842909ba 0x1c4450c8a670a3a))) (q (q (w 0x277c475834d0e1a 0x237c5b5868511d2 0xb9428388b510b2 0x21f4388412d80da) (w 0x2e1c23d8bad0cbe 0x1474207842902c2 0x4b44ef88eb0a32 0xb942838b6b0d0a)) (q (w 0x3564473412d80da 0x27dc5bc863301d6 0x141c1a283410cbe 0x155c4e481a71702) (w 0x299c2148b870bda 0x1b417283530e22 0x2dac0b08685081e 0x14ac4b24403825a))))))) (q (q (q (q (q (q (w 0xdec47383d506d2 0x1024205829107c6 0x2df41a0819916f2 0x366407581e3059a) (w 0x27e40d38b8116d6 0x1a1428383530e16 0x14544e4806d05ca 0x141c068812d0806)) (q (w 0x3ac06844039392 0x10a457785f881a3 0x125e1a28308889f 0x1b409681a70806) (w 0x170c34d406d9392 0x33406585eb0d2a 0x47c08e8417005a 0x125a096c6851522))) (q (q (w 0x71a201c9c9034e 0x15b412183991b22 0xbf417f877b0016 0x3a4447869f0d3a) (w 0x237c09680eb01c2 0xf428388b510b2 0x29a1ccc64d05ca 0x1a7c3908061082e)) (q (w 0x33c06580e9092f 0x8142b48121023e 0x22d442c88df0732 0x486172803d0a0e) (w 0x9940658071092d 0xe6610282030236 0x29c1ee811902dd 0xd8403084170bd6)))) (q (q (q (w 0x122c1cc856d0eee 0x193409084ab095e 0x216446f853b0806 0x2064036803d116a) (w 0x24e40d38b81034a 0x1ad438686b90e16 0x1c443588a670e1e 0x1f8434282e506a6)) (q (w 0x4664e485070352 0x48600183cb0d2d 0x88402f85b70491 0x99400b811a80bf) (w 0x2cc04f80a10d3e 0x334157816f02d6 0x1ae438589390d42 0xd4c38786b50e1a))) (q (q (w 0x123c096409f8d0a 0x1c8406784ab08e6 0x145430d84dd013e 0x17ac3d584170cbe) (w 0xf445a885911be 0x1c3c35a81a71702 0x238c02f871114ce 0x2dac03680890242)) (q (w 0x1f8434283530e1a 0x27240d288190352 0x1214548405f8a0e 0x1dac3c8409f891e) (w 0x2d340f240a18c62 0x275404f80a111ce 0x17c2d885b50b66 0x23a409088e30a5a))))) (q (q (q (q (w 0x2df42ac855d0ab6 0x22d442c88df0232 0x20640368089007a 0x29fc0d38b81034a) (w 0xd4c38786b50e16 0x141c3f0868505ca 0x27240d4844f170e 0x2a4202fcb6b04ba)) (q (w 0x238a04fc4910912 0x14ec29f81210a46 0x4665b589c90112 0x275408dc9e90a29) (w 0xdec1e588e30b66 0x2724044840b0812 0x2c6c474424996d6 0x239c2d989d50142))) (q (q (w 0x48408c88e30a5a 0x105c04f824916fa 0x179c2f685b1081e 0x237c2278b8700be) (w 0xf412e88b510b2 0x20645b5806d0112 0x24640d38b81034a 0x1c3c35a892d0e16)) (q (w 0xb941a9871114ce 0x141c0d487e10d0a 0x284473405f9392 0x16cc04f89d50232) (w 0x161404fc5b10b6a 0x216446f85e10bce 0x69440c803d116a 0x1c2c48c81a71702)))) (q (q (q (w 0x1c44533870f0d6a 0x1f8434282e506a6 0x17c10b85570352 0x484296850711c6) (w 0x2dac03689c90112 0xe7437a40a18a76 0x2e1c21486970816 0x224001853b0142)) (q (w 0x17c5b589c900da 0x4663428b1a8143 0x8a45c383c50491 0x46447482298ae2) (w 0x17c2ab80a116fa 0x1c3c388892d14ce 0x1b434282e506a6 0x272428381a71702))) (q (q (w 0x155c342822880bf 0x1a1404f85e68143 0x141c45a885911be 0x15ec2c4409f807a) (w 0x27c5c382298852 0x2df409088e30a5a 0x299c08c88e90142 0x1c4448c892d0d6a)) (q (w 0x1a141a9870b0e1e 0x2dac03680890006 0x69c5c081a51032 0x272428381a90fc2) (w 0xe741c8409f8aae 0x18fc12d800a8143 0x14142c086750cee 0xefc02c804d06d2)))))) (q (q (q (q (w 0x1454331847b080e 0x2845b589c90112 0x286462e42498006 0x1a9c3c588eb0c36) (w 0x58421285ed1992 0x2e1c1418249081e 0x1a1409088e30452 0x6a45b580890006)) (q (w 0x8a62ab89c9034a 0x1a14124c40f0e29 0x198c23d851484b7 0x96c20483bf06d2) (w 0x8a42b88577170e 0x155c04f82f911d2 0x2dac036808904ba 0x272428381a71702))) (q (q (w 0x17c332409f80be 0xb4512405f813e 0x47c096835f0196 0x34417d8a91023a) (w 0x22d442c88df0a76 0x8a6258803d0a0e 0x16642ca82211b05 0x334065802d160e)) (q (w 0xea4068811d023e 0x15844718b870d2e 0x8a45be81210ab2 0x22401e800310b2) (w 0x69440c8b6b00da 0x1c2c53884b1013e 0x4643888a670d6a 0x1a141a9870f125a)))) (w 0x23a417c81a90fc2 0x69c5c0850700be 0x2d9392 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(22,65894353312298077264732207),(33,6775141880085588885621298107613254),(35,2150183031385254387290908018622491),(36,60154260313955814260865013033078472780),(47,75263676015285640809340975),(54,8043744262330300162095),(55,1012658830855501803807421095942),(67,55011991514685236757053486),(80,1049465171377447046),(88,2089323418942223355135155673251865),(104,8043496537961978339351),(105,9298249004114326233178),(119,133604085973038),(120,136905573720243),(126,69823509818040105039192202),(140,113643491624267574021652505),(141,16980246728),(144,8671005660219421343883),(145,918844286824349742),(150,2256042967352286637977191171881419648200071741219799179274),(164,1661898639633449068),(171,990912328639144083),(175,981886983952629915),(176,14228791503),(177,13892845713),(180,1139537714150498503),(184,11677712430),(187,121508115734677),(192,136904701657257),(221,194621209395299),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(234,194621209362531),(237,17115838850114959986196219847254360074),(242,13651113095330943262802),(244,990912328638931103),(245,10847144907794660253702),(252,819750800968704134),(253,1035929631336022183),(254,1035923583082487942),(255,1049465169229701254),(259,15532626915213766344712),(277,10994520702001000833034),(278,10994736874783114616842),(279,10994736881380184383498),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(292,114907555962984),(301,114906549256287),(321,131953275027600),(322,309521584070567440758151274551),(329,11289920813158069854226),(330,11289920815357093109778),(337,837769598330101906),(338,1089973376620322962),(342,4192714342501109059612010883309064809450373186),(343,15385107005820423782420),(356,1612413468148555846),(367,1035946125889749192),(378,576522881959002206),(379,517282369436115811950656172826407838695458),(388,136351858475160),(389,576491541783429134),(392,7505387856700126030729720984199195),(397,8707921672962785788108),(426,9150269659933791535126),(427,247614002861602096447494873094),(432,14499591248083033849922),(442,12027664488512367419398),(443,12027736550504451858438),(474,12175256455500821782538),(475,623994928667413969166757707983),(476,14429634631),(489,599233709292125307270466224332),(492,1630361895557636173),(495,9335151511563212128460),(518,986402131404865678),(525,1802321),(528,132505379938511),(529,932357836364963985),(534,15680155844453767626766),(548,2332724719933924086383570313297926),(549,12470404365078758055954),(550,2312442308819152052944432278290450),(556,990912328840200339),(563,73148092724475682144600210),(568,120410617782426),(582,76473561182725833756418252),(592,104576695506072249255059485),(595,132505916792992),(605,1121530463943016629),(633,1058466323251216591),(641,1139547609218121885),(651,132505044336775),(658,194620672491619),(659,1288077325875011610),(660,1288079525166702614),(662,15705358563),(663,16242229475),(664,16242262243),(687,20106703344301110340738612848971055138),(693,13282160193960348811304),(695,7302553858654636807934968194465862),(705,69822329082286605218234503),(711,2454451368833296749082463522988054),(726,1062978719843696715),(738,2271899778577775247328590166507564),(753,104575551798932479471476767),(783,113643749955256794804297784),(790,1139544311555875029),(791,13724936103172250435636),(835,28992077918),(842,14351864145614343323654),(843,8486466158039661658246),(844,14499438098204019736582),(845,14315123789751604543522),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,299616552599009877521965965362),(850,833265998635532440),(851,1121530463741853896),(852,157783073013774),(853,3547451),(854,20771479616325677961960456857401491490),(856,3481873),(857,3547409),(858,3449113),(859,1288077324264357913),(860,3416349),(861,3547421),(862,599229175598864247485581377675),(866,963869287847886934),(867,3547423),(868,14647165183078376472610),(869,14794739135668052885538),(870,3187043),(871,11031603344631304355874),(872,990912328437547147),(874,3219755),(875,14647165200672710262850),(879,14942313105852063088706),(880,427872754080202766),(882,37782916841616125547216970),(883,20335034462),(885,3547439),(887,711649014735487006),(888,127008023134415),(889,8486466158589753508040),(893,3547447),(894,176475576090650),(895,2596457948433337590067969590444111),(899,116560246309013),(900,1035908187906162790),(905,19261292600),(906,70376328331344),(907,1089951383434608754),(908,2028448957264014187361744988487686),(909,1080944184179867760),(910,1116972981198831736),(911,3394610777814538117142),(912,15052993570294320398402),(915,1103511116020621519),(917,1657391190909968464),(919,3383631),(922,1085489020191482032),(923,136905573720217),(927,3187027),(930,1090000867430719627),(931,72846488431803298042544184),(933,837771247731761298),(935,1711502557166149724),(937,2842945),(938,38689574254288856049926223),(941,3514715),(944,17780534069267299817583672046115242063),(945,11437373169657520209951),(946,70377133555768),(951,2596448045819238029366478682644505),(952,132505111232621),(958,1634877041063854184),(959,1364650067902414890),(960,35063092006408789468790858),(961,264948790558054204299589271594),(962,262474119589653374185372729350),(963,1950089428668399638),(966,810746350761476242),(967,114363102478407),(968,9003105606939157643476),(970,427872754617073686),(971,1616856045618741330),(972,1085497268072218825),(976,76171292834334579537576138),(978,38690238436166247409057884),(980,1697927436652413036),(982,4722929499351238271005),(983,1941709),(985,623996742093032377856596476104),(986,1414180314733232157),(988,15906537672),(989,837771247530205330),(991,38690238436166247409082448),(993,76170222540319003232927839),(994,131955691208861),(995,10551960991959626235921),(996,990912328303329419),(997,175930450829337),(998,28723642462),(999,1914100217960824936),(1003,316950432973840415854866948125),(1017,684627416971264024),(1031,9335169527061367455956),(1044,76473708761179823231574216),(1059,1121529914053157077),(1060,14765629643),(1061,3121523),(1063,837749804301860922),(1065,927821796849270862),(1067,14315123807345938333762),(1069,981864992377716826),(1070,941322699254145131),(1072,1445725856714293328),(1074,11326598117525976858630),(1075,9298240006267967611082),(1076,69521315265630145689002184),(1078,1135006073687965820),(1080,287236849347507371761057022026),(1081,856692290065372727563801321501),(1085,1914100217960824912),(1087,1121529913046163637),(1088,72544183090869442272026638),(1089,76473708765677925569274061),(1160,133605361377478),(1161,196819561537603),(1162,196819561537571),(1163,113813011112078),(1164,3383655),(1165,3383583),(1166,576512431430516758),(1167,1364621477110136854),(1168,139104530301141),(1169,4722789871266356781078),(1170,2028466290842674116885172300431366),(1171,6420237140058287759494),(1172,3547457),(1173,29059186744),(1174,3449209),(1175,3088705),(1176,76171182131347190535807180),(1177,576527280542384183),(1178,38690090862213657464012856),(1179,1094503917638443206),(1180,3383599),(1181,14765646029),(1182,29059162168),(1183,23287824478),(1184,576512431430483982),(1185,27717009502),(1186,25301090398),(1187,3088695),(1188,2028466291749516060052333485178886),(1189,3383611),(1190,25301090360),(1191,66528238829624),(1192,3481959),(1193,10551947485560401289245),(1194,176474770718758),(1195,576491541783461902),(1196,576512433309761578),(1197,1058466873409683663),(1198,9150666051479267770566),(1199,118211460325511),(1200,21475614776),(1201,1139547611231781084),(1202,133605831188693),(1203,4722789871266356781070),(1204,3375232),(1205,139104933011640),(1206,1048670),(1207,2482304),(1208,70371898638350),(1209,316950433158366397338797596686),(1210,3468199575932683599886),(1211,576491541783461926),(1212,8670739917045080899614),(1213,28186771512),(1214,118210788794503),(1215,10551960998558575091726),(1216,1360145915297783822),(1217,91280762353413126405472270),(1218,1094477525801844870),(1219,8043712770668483002454),(1220,1396182408629731366),(1221,1135043461982617785),(1222,118211527385238),(1223,3023207),(1224,316946806196426614562297086022),(1225,38690090848700109802897464),(1226,72846340956976084891861126),(1227,1364642366220353550),(1228,27649900600),(1229,8590704696),(1230,2951834874649078087697),(1231,139104596893867),(1232,70372703944730),(1233,576493191654948906),(1234,1139543212648366288),(1235,30790016876566),(1237,1139547611231568050),(1238,16174932128),(1239,136905574195401),(1240,963850593868234838),(1241,3408000),(1242,38690238422652149119541277),(1243,3481935),(1244,70371898605582),(1245,138549069357086),(1246,16174882976),(1247,3514703),(1248,2744623),(1249,2621625),(1250,3449143),(1251,1445725857519599708),(1252,119861130018911),(1253,3383643),(1254,190769227186202),(1255,3416379),(1256,2580767),(1257,3121499),(1259,1134987379708313724),(1260,2028448957264014187371642338213922),(1261,116562259992780),(1262,139103053684943),(1263,16980238496),(1264,1040449725382910154),(1265,121510733422799),(1266,28186771550),(1267,4722789865220385357838),(1268,16980353224),(1269,1139531116141191322),(1271,3481903),(1272,309519165923780306318905434126),(1273,1135024764445753439),(1274,117661569892447),(1276,3383607),(1277,1445686270402904086),(1278,4243179011357148635158),(1279,94909679945352030904270907),(1280,1292563883072208918),(1281,3449175),(1282,2810143),(1283,3383639),(1284,133605831123122),(1285,3023135),(1286,2547999),(1287,13318846477486608433158),(1288,576512432504356878),(1289,197365491613710),(1290,1117010367546572857),(1291,1139531116342476954),(1292,3416445),(1293,3514655),(1294,70372704010266),(1295,120410952876179),(1296,1139547611231699122),(1297,1094504467595583658),(1299,8154402219771483258910),(1300,3416411),(1301,232760536037201907819716591638),(1302,284754622187009192525403045914),(1303,136350046101534),(1304,16175038669),(1305,1139547611366039785),(1306,139104932995256),(1307,9298280537558256320614),(1308,136353804197974),(1309,1135022013384884302),(1310,139104933011688),(1311,2744607),(1312,1024094),(1313,9187528005075795230806),(1314,7932928698149116207240),(1315,9298244509318241714380),(1316,963865988372881454),(1317,62871780463815627174445190),(1318,927837191353917486),(1319,990912328639307915),(1320,1117012564959494239),(1321,13208413754460270542886),(1322,1117005967889727583),(1323,1117010365936238687),(1324,4722789852023024173070),(1325,1544798451580813394),(1326,8929278060856559296542),(1327,623993417178057513059625566343),(1328,118211795402899),(1329,132505111175335),(1330,9150670557827942449320),(1331,3481969),(1332,20771641895413477735266988153133924386),(1333,563016481593032760),(1334,129206173802669),(1335,1135039063399211180),(1336,3383659),(1337,1040445877024571527),(1338,1414189110826229786),(1339,3800457151938784780302),(1340,38689795678274729464348686),(1341,3449203),(1342,3039547),(1343,3383667),(1344,833263249520951440),(1345,25569525816),(1346,576529479565541432),(1347,9298240006267967512778),(1348,287236849347453308771902996502),(1349,968389382633021643),(1350,9298276039463033012434),(1351,576493191654948890),(1353,2028404384168011861222355525255174),(1354,13873000952519625441336),(1355,9298275992726473170974),(1356,34155622747824186154237969),(1357,3416435),(1358,35063091961344752762634262),(1359,576517380843626510),(1360,52229956780046),(1361,481937390890770446),(1362,3121521),(1363,1711502557166149740),(1364,13651153631026661179442),(1365,1914088669464354854),(1366,427872203720302614),(1367,576490992228835350),(1368,1360143716006092814),(1369,70377133736028),(1370,576529479901274204),(1371,136349642858551),(1372,427874403951656986),(1373,9150422825756194070571),(1374,15680308985535077670929),(1375,11437445227251558113302),(1376,76171514199766512380248265),(1377,14020102025499160502364),(1378,1711498159119638644),(1379,1117005962520502327),(1380,316950433158366403935867363354),(1381,31133455732197912253612054),(1382,129207784136843),(1383,1058466322848465038),(1384,4722929496601989447736),(1385,1400683263504826418),(1386,129207784038539),(1387,309521584070567438007828676663),(1388,175930451370039),(1389,113643491664804369251631160),(1390,1139543212648317098),(1391,3023169),(1392,139104060407925),(1393,427874403951722522),(1394,24764219448),(1395,4243179011357148635162),(1396,1139544862318485724),(1397,3022976),(1398,1121529911972372658),(1400,7505387898412236316570225952514146),(1401,3481963),(1402,3984978645767281827866),(1403,31133455732197912253710374),(1404,1414193508872806426),(1405,3416427),(1406,1103514963975757970),(1407,1657454963591094352),(1408,1085481323139809415),(1409,1044962122311188519),(1410,70377133670492),(1412,503637179181652529255754080857739783372866),(1413,2028463815567242959403672777801746),(1414,9298086821201158496334),(1415,563016481593032729),(1416,14698537120),(1417,16175038671),(1418,316944992291134308760793899037),(1419,1058466323049865370),(1420,1099011913835307155),(1422,14020102025498623565916),(1423,118211393167510),(1424,968387733030002838),(1425,1094495120404332698),(1426,13577380167729594327120),(1427,3449191),(1428,14832853192),(1429,70730683825120790760251596),(1430,936862535503962271),(1431,1085485721589465289),(1432,9150670557827942711496),(1433,990910129750237334),(1434,2066283060076317294614),(1435,8634058125577939419334),(1436,121510196510920),(1437,1135044011537268948),(1438,851282596168302748),(1439,13959946383),(1440,207261096263694),(1441,936862535503847583),(1442,113643749955257344492765209),(1443,833265998702715032),(1444,14765252759),(1445,31435871654542306642804758),(1447,16711065705),(1448,481917598875992078),(1449,132505044336838),(1451,136905573720215),(1452,76171477315273469722001586),(1453,16616688732438838669006218255830958086),(1454,1117012568180719711),(1455,118211795484822),(1456,16174973137),(1457,981897980679020598),(1458,981897978665754648),(1459,134156726853683),(1460,1679520),(1461,119861130412127),(1462,16980336800),(1463,1053959974374162527),(1464,963883579619401744),(1465,963883581632667694),(1466,1080981572138434655),(1467,8486488680436583743688),(1469,8043744272225300602907),(1471,981902378188660782),(1472,981902376712265752),(1473,13355960682703672369226),(1474,118211594150041),(1475,1080983771698561119),(1476,7637843847213575487627),(1477,9335110968170442760379),(1478,133604757094499),(1479,1094498968963555482),(1480,1058466322915647686),(1481,139104597270716),(1482,16712106153),(1483,1094498968359362743),(1484,2842911),(1485,1360145915297783846),(1486,38689094629935189986861085),(1487,70376328364112),(1488,27649876024),(1489,127007620407462),(1490,139104597270701),(1491,8634067138824709456076),(1492,28411823044005510452002830),(1493,66528238829593),(1494,21475860536),(1495,134156727500883),(1496,9298244509318241820880),(1497,4722789851473268391961),(1498,13356005721448725102666),(1499,109413823348873),(1500,1121528813870252208),(1501,127006881423399),(1502,10551947485558790660121),(1503,28455207006),(1504,24764219486),(1505,76171514199766513923891408),(1506,175930451370009),(1507,856686849419560108616812060701),(1508,309519165960669290868844937290),(1509,264948790558054204299589312554),(1510,10551960980964509982742),(1511,114363102093451),(1512,27918336094),(1513,12766097270135124099163),(1514,1094505016009056456),(1515,134156727762995),(1516,133604756594739),(1517,139104597409992),(1518,1292563883072307222),(1519,576529479364337756),(1520,38689094571369149954703377),(1521,13208413754460270772294),(1522,1121530463809020124),(1523,576529479364337744),(1524,120960977158227),(1525,1855553423610380396),(1526,576529479565672542),(1527,136905574195431),(1528,136904768659667),(1529,25569525854),(1530,4722929496601989464156),(1531,8671005660219488985293),(1532,8671005660219757420744),(1533,70126220951341723301773511),(1534,990912328639324365),(1535,576512433309761562),(1536,1121530463809020113),(1537,13577744960948678787176),(1538,940873120095347694268727517276),(1539,3514711),(1540,8966176068551625236614),(1541,1099011914909294775),(1542,1679563),(1543,1121523315976364201),(1544,14430126215),(1545,114363102478471),(1546,8560329705974331457736),(1547,129207314825421),(1548,76473745650166570851860680),(1549,120960977616923),(1550,1121529911972389045),(1551,1040452474631741599),(1552,120960976576587),(1554,576522881690370104),(1555,1049440426593755216),(1556,1121530456224702544),(1557,14429085767),(1558,13208337187768711700559),(1559,1089990971021230278),(1560,8966203116541158547657),(1561,1121523315976626377),(1562,132506990485703),(1563,132506990485680),(1564,118210788843673),(1565,76171477315286115515269330),(1566,1094504467595583690),(1567,916177787583101432530488442964),(1568,1085496717980950733),(1569,13208837113166275862626),(1570,127008023134409),(1571,1058466873409495179),(1572,127008761258150),(1573,1139540462862295195),(1574,73450951463264434129682638),(1575,127008022642823),(1576,968390481809039495),(1577,9335137998014275797193),(1578,1396214294534086678),(1579,5132051339918259620950751416254652),(1580,8929215044004330766538),(1581,1090000317138518221),(1583,65894353330339971014951115),(1584,76171182131347189529133243),(1585,1089990971021205705),(1586,1089998118048161993),(1587,21270183533374755776502249859920183330),(1588,9298244509318174605513),(1589,5132048865549338324706838818947273),(1590,13577380161131920351249),(1591,127008022716551),(1592,118210788843655),(1593,136904701452405),(1594,118210990096519),(1595,8560329705972183711912),(1596,9187573052624995147950),(1597,1085496717980852429),(1598,1121528814004502732),(1599,71032730754029767500349595),(1600,1121523315976560841),(1601,127008022913159),(1602,1135044011537268957),(1603,9298280542513911357661),(1604,1135044011537342665),(1605,8486497687635368706248),(1606,1085496718383546573),(1607,9298280542511964815540),(1608,1139539913106604205),(1609,1139541013624946888),(1610,1139547610493149365),(1611,1139539913106481325),(1612,1139547609687875765),(1613,4219246331805963177450369021198472),(1614,1135044011537080521),(1615,833265998702633112),(1616,136905506611381),(1617,14020646993490135195740),(1618,1139539913106366621),(1619,12416188510),(1620,136904768413865),(1621,797232803033186448),(1622,117109666349102),(1623,76171514204273412018962632),(1624,1139543212648366292),(1625,9187523510829667762350),(1626,1139544862049927341),(1627,1099011913835552923),(1628,10551960978765486702617),(1629,986403230916870298),(1630,1121529911972421813),(1631,9335169527061300281544),(1632,1044962122311327951),(1633,73148129640483477639520461),(1634,1058462474557808840),(1635,8670987639222433071242),(1636,1139547611030405333),(1637,134704336044232),(1638,1089990971021189321),(1639,936862535503929483),(1640,1058470171206344843),(1641,238047421874214),(1642,13208413748962376736809),(1643,114363101986891),(1644,1094490721619607699),(1645,990912328639078547),(1646,1049453076279804105),(1647,1058460275534053515),(1648,133605092679827),(1649,1121529913046393045),(1650,76171514199766512648708300),(1651,133605092409491),(1652,837771247731761303),(1653,70730204196260227071967433),(1654,8634058129426297249993),(1655,133604757094517),(1656,121510196502728),(1657,134156727894067),(1658,127008023109779),(1659,24898437176),(1660,1666466560019677234),(1661,9335169527061703000269),(1662,136904701190297),(1663,9187316319954551423129),(1664,936862535436583047),(1665,120960977551507),(1666,1094492920844198035),(1667,1094495120404373705),(1668,139104932528309),(1669,1139547610493157557),(1670,134705007132872),(1671,104575551798932480008347677),(1672,1139547610829095133),(1673,139104932995280),(1674,74962367014719950362837190),(1675,139104932995281),(1676,76171477324296063951732940),(1677,116009685147786),(1678,1094495119531524243),(1679,1116992766971658265),(1680,1094503917571096746),(1681,20771641885508748347590385332159676450),(1682,20771641895413477735289521545641738274),(1683,14020102025498623320093),(1684,14832697501),(1685,13960282269),(1686,1139544860908757171),(1687,936862535235526815),(1688,8670987648019868237962),(1689,1085497266528559277),(1690,1288079523287638030),(1691,1040448076048335047),(1692,1950141655537868850),(1693,1032518465439651539981880352866),(1694,1085497266528444559),(1695,13651113095330338922551),(1696,1085481323207401670),(1697,8744815161109466685579),(1698,3022943),(1699,118211527385111),(1700,118210788909194),(1701,9150670557827942441133),(1702,25569255480),(1703,29058916408),(1704,1914091971288039519),(1705,3800457151388491915278),(1706,24898166840),(1707,427872204525608982),(1708,4243179011357081280534),(1709,5571434676448194387993),(1710,118211392749703),(1711,98416425255046),(1712,8966135548799832473746),(1713,576490991423528982),(1714,1094498968963571890),(1715,8523413684433464967302),(1716,3800457151938784780310),(1717,1630427866859126826),(1718,1040445877024710791),(1719,427889797047304217),(1720,1040455773166624934),(1721,127007620407335),(1722,1418697662014308402),(1723,13651113095329265180727),(1724,9187307281415926587500),(1725,4722830383870988460054),(1726,11437499272096421175334),(1727,127008023109782),(1728,4722848400469125357606),(1730,128107534688406),(1731,1445686270402904102),(1732,1360130521329614865),(1733,1121530460318908568),(1734,8744666513181148037259),(1735,127008760782983),(1737,9335146996416699236506),(1738,76171219020321291960393870),(1739,1414162722278776874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1093446,get4 s1093446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1093446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e1c2b380d10259 0x299c08c802d0852 0x1c3c388892d0d6a 0x23a425882f906a6) (w 0x20643f08b8100be 0x1a140d281a9034e 0x141c45a885911be 0x2dac4e4806d007a)) (q (w 0xf62ab865e805b 0x147202fcd4f0f25 0x1a141e588e310ba 0x277c47589ad170e) (w 0x3494474409f96d6 0x286432f86730ce2 0xd4438a870d0aae 0x22d442c88df0d0a))) (q (q (w 0x23ac28c84dd08f6 0x103c4d68b8713be 0x10245b5816108d6 0x1b40448507013e) (w 0xb60168b6b1392 0x12c41a9892f15b5 0x2dfa036c68505f2 0xb64e4802d068e)) (q (w 0x27e09d80cb02d5 0x17ca065c5230c05 0xcbc33e40d18af6 0x1d2c158878d0b9e) (w 0x18440638663172a 0x16ba096c6310c26 0x1f5209dc5a707ca 0x1f72110c07700fe)))) (q (q (q (w 0x8a6110883300e6 0x99a17dca4d02e1 0x13ac26b42678dce 0x207a1c8c3c106bf) (w 0xe66454883f026a 0x20fa1e2c5cb0b4d 0x100e44a8a430a4e 0x22542018a0d0595)) (q (w 0x149c34588448807 0x1be45338a1b0bca 0x2f22227c2cb0dee 0x223c44c881109c2) (w 0x27e45d088dc88e7 0x272423982cb089e 0x155420781d70806 0x7046c783890816))) (q (q (w 0xea42ab82870796 0xe346b344038a76 0x17a2227c3d10006 0x11cc16586f714ce) (w 0x20fc09b881e88e7 0xa1c201847311ca 0x103c4e483a90aae 0x15540eb8d8f0816)) (q (w 0x113c1e581c10712 0xd0419f832302fe 0x338c4b2845708f2 0x10fc09686a706d2) (w 0x16bc09d83c505ca 0x169c12c82570b62 0xac43c6874b0466 0x31c32f8b950cc6))))) (q (q (q (q (w 0x2ea2191c6130c22 0x132c28a440381e6 0x2422239c6110f22 0x1472242c68d0d26) (w 0xe846c28307024a 0xc8c1b283a108e6 0x1e343a582330b5e 0x197c5ca86630562)) (q (w 0xc8e3098611018e 0x145428e81750a09 0x8ac34e86dc88e7 0x2c003884e8457) (w 0x11d42344489801a 0x1c00586ee891f 0x2a0c58e4491801a 0x1ea432b449789c2))) (q (q (w 0x17e41f485dc8abb 0xe409545618bea 0x15b6624838c8ad3 0x19ea2c2c52b0a9d) (w 0x17546a54589996a 0x17762e58a648b87 0xfe22f4cb610bf1 0x2e5418345ff875e)) (q (w 0xdac21687588cef 0x11541b4442d8982 0x1b6658688c888ab 0x1fa2373c61d11fd) (w 0x141237ac7ed0c3a 0x19f239dc51916d2 0xeac4a4476b8c62 0x8dc698477b8762)))) (q (q (q (w 0x1ea630d8bae846f 0x1eae1b183650a09 0x3044086485d8a32 0x361c1a6487d8946) (w 0x10c421b8368925f 0x275612784909353 0x2aca4f6c2310789 0x259428a49f78d16)) (q (w 0x28962ac85e6941b 0x153c2a6839b14c5 0x9fc2484a658afe 0x182c2974a8384fa) (w 0xd945b08c688c17 0x2ace4f486809523 0x127a577c5710be9 0x17744fa85f50a8e))) (q (q (w 0x1c2c41e8943078a 0x28bc4b88351044e 0x2d8433d84770c7a 0x9340e7822913d2) (w 0x2acc197882f04a2 0x285a2eec5d5086a 0x2541e8800502b6 0x29b42a4827500a6)) (q (w 0xcd4197824d078a 0x10bc55982510bea 0x2d8431e8d4b08ee 0x20ac21a89e90cf6) (w 0x279a04ac5d50bba 0x20d22a4c509075e 0x16c1b584451a92 0x1ac1fc84c904ea)))))) (q (q (q (q (q (w 0x1f342a489bf0eb6 0xf3c2848141075e 0x20f45d3883702be 0x18f44208a2f012a) (w 0x10bc33d863708ee 0x93420789e916c2 0x20bc19a880d04aa 0x17744158833065e)) (q (w 0x175421a8ab304a2 0x27a204ac43b0852 0x83c33342558af6 0x15f42f985f90cea) (w 0x15262f08669144e 0x14522eec3310365 0xbb44cd45f596c2 0x2e5431e85f493cf))) (q (q (w 0x18fc32f45498a92 0x27a45f28682944f 0x198c2bd863f0572 0x1524248863f144e) (w 0x1a0c15c86608a93 0x1bac3a84a278c7e 0x2c1e1d784c494db 0x14fa21cc43906d1)) (q (w 0x141c747978f2e 0x184a586c469185e 0x2c6e2ce832301e2 0x2d362958c0b0645) (w 0xc5a5aac4f50cf5 0x24e44a58263007e 0x89c2cb4b79844e 0x184c29586a696fb)))) (q (q (q (w 0x27de26e89f696ff 0x8f4025824907e1 0x30f42d58587039e 0x20fc3498343067a) (w 0xda44fb88490aae 0x186c3188633108a 0x331a124c83f16fe 0x7bc0f682a30012)) (q (w 0x18d4604849107e3 0x212629586110c32 0x18d44fbc1810921 0x14ac6a14b7f8a56) (w 0x12425d0c3cb187a 0x1e840968297181e 0x31c37783cb1742 0x14ac5bf861317de))) (q (q (w 0xef466c4b7f8712 0x93c11a8c3d0dde 0x2dfe1bd838916fe 0xf2c1b4845b0ddd) (w 0x14ac5bf85af0276 0x153a5bfc37b0712 0x174442484910af2 0xda409d83bd187a)) (q (w 0x2dfc30886330c6a 0x17461bd83890a56 0x130c25484ad008d 0x281c4e584930982) (w 0x2034270866d0f6e 0x31441b89c902fe 0x20d441c883108c6 0x33443774047887e))))) (q (q (q (q (w 0x192c15f804696ff 0x118c05d87910c36 0x17344228a8d16fe 0x16c41f683ef07d2) (w 0xef441f8c3d0d1e 0x16341b383d718f6 0x11e42183f30a56 0x25625bfcb130f41)) (q (w 0x2dfc2e3883f0d1e 0x16bc10e8c09105e 0x272437783cb187a 0xa1c4b2845708b6) (w 0x153a22dc52b1412 0x3024248857507e2 0x30f42d787a1049e 0x5fc40643f18a56))) (q (q (w 0x177c3eb825904ae 0x28325bfc8450b62 0x18ec31b83f10802 0xda4504845b0c22) (w 0xdec2e88843008e 0xdac29583850712 0x116e251838c808f 0x124411e81ed1892)) (q (w 0x174602c80470a56 0x8c463b839d08b5 0xa7c05f85d1039e 0x14ac00280c70536) (w 0x94424845d1808e 0x9462ba86810bee 0x162c0e783430479 0x1e4431c82a304a2)))) (q (q (q (w 0xd9c1f080fd151a 0x30542d08c4d07a2 0x174437783830716 0x946295804700b2) (w 0x18dc422868912b1 0xf041b484570c22 0xe2c1c189f504a2 0x14ac41785d10dde)) (q (w 0x16410e8843008e 0x2e3c1b44251850e 0x2a322e8c52b0782 0xf441b380fd0d02) (w 0xc9c1c185d1189a 0x14ac128831f130a 0x3f602c85a1008e 0x9461c6800508c9))) (q (q (w 0xc7e1c584610ddd 0xc9e1b483c104a1 0xe0c18d84630ddd 0x282418f832706c6) (w 0x168402c80fd0c32 0x1bba07ec0470a56 0x317c2e8c463079a 0xffc4e082649743)) (q (w 0x2b5402680ab0442 0x336c37749c18752 0x7b441589c107a2 0x173c33a84910412) (w 0x184430c8a8d056e 0x31244fa81d71742 0xe6c1bf8383073e 0x11c419836b06ca))))))) (q (q (q (q (q (q (w 0x14ac07e813b0b4e 0x1405f845a9383 0x73c1e2858a88b7 0x1bbc1c58a5f182a) (w 0x184431d863708b6 0x169c02383cd08ae 0x4ec4e083691412 0x2fb222dc52b01fa)) (q (w 0x1844422861b0d12 0xc1c684530c5a 0x116c41b83d10a12 0x4ec2d889c106d2) (w 0x20cc29580fd0b4e 0xfc207ec843008e 0x114c31686110c76 0xfc629583671412))) (q (q (w 0x11c001838d0f72 0x2a3222dc0fd187a 0xe2c18f83f11926 0xfc607e8c3d0a56) (w 0xda412885cd1519 0x17bc50642518a56 0x14ac1b38c3d0f42 0x104c20882ac8f73)) (q (w 0x281c53387a70bca 0x1fc425884930e9a 0x85c21f8479025e 0x20fc2c586110d1e) (w 0x1ee433485c70c6e 0x74013825108d6 0x20d460a838d0aae 0x20dc284845b07e2)))) (q (q (q (w 0x14ac2fe88391062 0x210c023883306d6 0x9e07e8c3d0b62 0x184431d863714bd) (w 0x1b5a128c36708ae 0x124c39484a9095a 0x1e243978a070086 0x2ac3ea84150bca)) (q (w 0x2a343478213087e 0xfa42e6883f0b16 0xda41eb8c4107de 0x155c6c7801d04a2) (w 0x20d44fa8c15071a 0xdac2c688391062 0x16c442180471066 0x3f42d78c3d049e))) (q (q (w 0x7601384b70a56 0x74591805507e1 0x14ac07e85af004e 0x10542fc883e803b) (w 0x2ac3ea822107fa 0x21143448bbe804f 0x31dc14b86130c72 0x26fc01382090922)) (q (w 0x20ac13086e913de 0xdac56a82390096 0x30f412788431066 0xe6c07e85af043a) (w 0x11c4fa839f073a 0x7462481d706fe 0x19d426c40278a56 0x184430c8a8d0186))))) (q (q (q (q (w 0x12c43b7404388c6 0x2ec09787f10097 0xa8430c843f1a36 0x7bc0f6882d198e) (w 0x20fc248868f0416 0x30f412785c70c72 0x30e30d852b0b5e 0x20b40f9833d198d)) (q (w 0x4bc3f884b10ede 0x1a2421f8d1b0176 0x30c4228a8d1316 0x1bbc02187910c36) (w 0x312441a89f5004e 0xd941bf8383073e 0x210c07e8c3d003a 0x27da00ec0470a56))) (q (q (w 0x2e8461e85af049e 0x11c29583630706 0x9e00e86350c66 0x4ec61e857913a9) (w 0x9c1b48327182a 0x18cc023852b063e 0x2122013c01d0c6a 0x12442bc854f0052)) (q (w 0x742958c3d049e 0xa414f86ee8087 0x10a061c54f18ee 0x18cc1b4813b181a) (w 0x10e295801d0c6a 0x1a2c4a185b117d5 0x27b4118883f0b4e 0x27dc29581cf0186)))) (q (q (q (w 0x10c2bb837f13ea 0x186c31a80270c32 0x211400e80470a56 0x184c14b8322804f) (w 0x3c415140438a56 0x14ac3088613018e 0x30c14e83228187 0x14ac01386130086)) (q (w 0x267c5114027803a 0xa5c60784910b9e 0x14ac318812d0c26 0x169c58d85ae8087) (w 0x740218027046a 0xb5433240c38a56 0x18cc1b485771892 0x124411a813b0186))) (q (q (w 0x10c0138297181e 0x32ca061c52b003a 0x4ec1b48577067e 0x18cc31a82a31812) (w 0x9c00480030a56 0xc8c061801d0086 0x30e00e852b0186 0x4ec1b4837f1741)) (q (w 0x9c00180470b5e 0x282430c801d0086 0x27da023c52b0186 0x184c31a8047046a) (w 0x7402180270186 0x15cc1b4401d8a56 0xd8c3d040278b92 0x11e31c80270b16)))))) (q (q (q (q (q (w 0xa5c3098a090c6a 0x8d461e8d670922 0x83400180590472 0x7449b852b0aaa) (w 0x31c0fa86ee8187 0x21fc3088613047a 0x7d411e40f18c6a 0x184c06382990dde)) (q (w 0x18ec02340fd8c22 0x168424880f101fa 0x14ac2aa820d049e 0x11e061801d126e) (w 0x7b632b8cd30f61 0x7be0f9833d0479 0x20ac0f6c2ef03d9 0x8740eb89370aae))) (q (q (w 0x210c42286890c36 0x3f431c81ef105a 0x155406181d301e2 0x5f2104c52b003a) (w 0x50426e880d035a 0x195a0bec4c90982 0x5f43ab892d05de 0x20d44e4804b0fe2)) (q (w 0x174423080c5106e 0x9740fa89790dde 0x1a240f7882d0412 0x18e45468845087e) (w 0x186c31d82bf0582 0x74c07880fd1086 0x24dc2ab852b0aaa 0x30f41d480c3003a)))) (q (q (q (w 0x9246b3404b808e 0x192c00285770ae2 0x11c23b860d08ca 0x83402584910462) (w 0x14ac00e8555126e 0x3f62c186ee81e3 0x3524078417d818e 0x192c2bb83690782)) (q (w 0x30c0be86131412 0x19a41198047187a 0x1554106804b0922 0x3c600e89370a56) (w 0x3f4002829f1acd 0x137434040fd8aaa 0x1a3c3e6875b0982 0x11c61e83a9107e))) (q (q (w 0x2724421843f049a 0x3c4422863108c2 0x186423188370c26 0x8cc061823101fa) (w 0x1554106804b0922 0x5f600e89370a56 0x20b204ac0950bed 0x1a3c37781f703da)) (q (w 0x210c04a883f02fa 0x186c07888450c62 0x20ac07e86130c32 0x124412582310466) (w 0x87406180470096 0x155410681d70aae 0x11e00e89370a56 0xbcc16587cf0ded))))) (q (q (q (q (w 0x359c012812f0fe2 0x1a3c2aa81d704ba 0x142417a404b905a 0x17441e588371066) (w 0x12c41581f50dde 0xa1c14b82b1056a 0xe9431c86110c26 0x20fc2c584910d1e)) (q (w 0x10c2e385cf1086 0x24dc2aa820d0aae 0x169c2d885af003a 0xa8a021c52b008e) (w 0x12e0e981f3067e 0xf2c055822914f1 0x24dc2ab80fd15aa 0x16bc00e855503ae))) (q (q (w 0x14ac02385a70b62 0xbc436740959056 0xb2c020822f05d2 0x1bac37d826104ca) (w 0xa7441685e70f26 0x12c4158095061e 0xe943258613050e 0x210c2c583650742)) (q (w 0x155c2c68839104e 0x24dc2aa820d03ae 0x20fc34585b1003a 0x94c12181d3108a) (w 0x10c09d85df04b2 0x25629580470b4e 0x15dc1b486330645 0x11c09d801d126e)))) (q (q (q (w 0x15c5bf40c38a56 0x30c14e882f01fa 0x115c23c802d106e 0x338c308804b106a) (w 0xda431989651412 0x1a2c0e980950aee 0x155449b883f0bbe 0xea409d85a7003a)) (q (w 0x211429580470b5e 0x2c4c227404b8086 0x13402b817e812b 0x203404a81f50dde) (w 0x115c41b89c90fae 0xad4308882f08a6 0x1a2414b82990566 0x12444b28a090c76))) (q (q (w 0x15cc1e280271086 0x10c422804b0ae2 0x7449b8555041a 0x16c42d783a90276) (w 0x10e29580470b4e 0x9c248829b1411 0x24dc2aa820d078a 0x14ac02385a7003a)) (q (w 0x18cc68a40278086 0x15dc1b4404b86ca 0x173c0258a8d009b 0x31c14d86110922) (w 0x7449b8555041a 0x14ac023813b0b4e 0x192a021c0270086 0x177a025c4910b9e)))))))) (q (q (q (q (q (q (q (w 0x15dc02581d30c72 0x10c3098a0906d2 0x11c2d3813b004e 0x7449b8555041a) (w 0xb84252401d8a56 0xc401789d8804f 0x10e1e384088063 0x11e21580850811)) (q (w 0x12e19c81d30675 0x25634585b31af1 0x162a061c4451455 0xe8468640c78742) (w 0x3c628e8b690a32 0x3f61b283670879 0x5f66428b3b0a2a 0xb7a0f6c84b0cdd))) (q (q (w 0x10220f7c49f073a 0x40441a41f382c2 0x84e1b18d948413 0x8861b183d5122d) (w 0x127c124c39d0cc9 0xcf41a2882e84a3 0xa6e2778518852f 0x324143861b0585)) (q (w 0x28640b583150ce2 0xb2150c6b9139e 0x1a341a8402d8906 0xab628585e28547) (w 0x1e32158c68b1649 0x109c06842b3801a 0xb563448ac2856b 0x2f1a174c68b1639)))) (q (q (q (w 0x142c25042f18a12 0xc7e28887c685eb 0x25fa193c50910e5 0x1a3c51243398a16) (w 0xe0e1ad844c8677 0x2f9a1e2c68b1591 0x6dc11543d78d26 0x8ae2848bca836f)) (q (w 0x1eb21f8c36310d1 0x144454c44118d12 0x109e34589b48827 0x1c52226c68d1509) (w 0x14dc356444f8d16 0x11e629a8d2288b7 0x349a250c53714d1 0x6d40ed44a98d16))) (q (q (w 0x12b629a855e83b7 0x1d8224bc693092d 0x1a443a344d98a1a 0x264001809a8abf) (w 0x26e3478c048133 0x1d522c1c68d1341 0xd8c63545a18a12 0x17462838a2c8b9b)) (q (w 0x30a2f1c68d12b1 0x13d45c540c38a0e 0x141e345897289eb 0xf5231cc24f0bb5) (w 0x184a31dc057099e 0x56a356ca090c96 0x17a2367c003000a 0x113445746e984f6))))) (q (q (q (q (w 0x24dc2958bfa8e8f 0x16dc2da89d88eab 0xa42a581fe8ec3 0x7fe3b481ba8053) (w 0x162a2a5ca1905d1 0x243a3b7c54f1892 0x8f23c6c8fb0ab2 0x1eb62d385a500b2)) (q (w 0x30f402c824b0479 0x23458047b99446 0x169c09d85de8f8f 0x23dc2ac890a8f9f) (w 0x15b62b685548faf 0x20e646c861d11b9 0x128a424c3af0b35 0xe9401d486988ee))) (q (q (w 0xe9604280aa8077 0x1802104c2090fe1 0x132c24f4873888a 0xd5e259835690ff) (w 0x1c005800d0385 0x25ce23b864892b3 0x1fa63f484151191 0x25e6484861d1209)) (q (w 0x3372333c5570ccd 0x195a4bfc5870742 0x117460849a18ab2 0x53e0a784d6936b) (w 0xac24e0ca191945 0xac24eac2e9154a 0x13c37749ed94ce 0x165c5388bea93ef)))) (q (q (q (w 0x28961d08664940f 0x19c24fbc01f13ed 0x1d6c3db84c30f52 0x19ba3d4c7cd1286) (w 0xa4416647718ee2 0x7b60f686028f9b 0x28ae17e82ff12b1 0x7b6346829103d9)) (q (w 0xe342b68a6503f1 0x164591438d9ace 0x132c378456d80aa 0x1ffc1c289e3080a) (w 0x28b6287850b0ffa 0x278c23a86f11701 0x33d43f94a5f82c2 0x35b41c2840b0112))) (q (q (w 0x299651687f114be 0xda41bd8b3f0815 0x29945c084e909d6 0x28b651687f114be) (w 0x1a141a28a9f0fed 0x200404887f500d6 0x297e3fe850f0fe2 0x297c1098bdf1009)) (q (w 0x1a1426e83c71006 0x13ac2748369145a 0x200a52fc4ed1016 0x17cc2d588050b66) (w 0x1c3450c86730b62 0x1ac4b88351043a 0x101420487f5073a 0x1a1426e8a5f165a)))))) (q (q (q (q (q (w 0x202c27584e906d2 0x1ff428787f109da 0x127c265840494bf 0x29a630d81e494cb) (w 0x1fcc53cc0830365 0x132c203801f032a 0x147458f849f0182 0x13ac1b48a5f06f2)) (q (w 0x2c8252fc4ef09d2 0x6640cb840907c6 0x142c3f88b810a3a 0x1c5252fca5f0ffe) (w 0x20242ac87158d0a 0x584402847b0d4e 0x297c20784250852 0x2022400ca2d1002))) (q (q (w 0x1fdc3fc843f050a 0xd141a0849f02fa 0x10d44d48911100e 0x1fc426e839b0742) (w 0x13ac27483690a22 0x202c3fd850d0ffa 0x5f64008b6509da 0x89c29785af1005)) (q (w 0xdfc22e84cb043a 0x129425180771542 0x1fe40d481970fa2 0xd1c1a0851d0fea) (w 0x13a41b485110fe2 0x1fec28687fd09d6 0x5f60be880116ca 0x186c142c2e50899)))) (q (q (q (w 0x1fd632f86650fa3 0x4cc21f8d750631 0x259a18cc4d709a2 0x1c0df480180ea) (w 0x78c4454967801a 0x4d440c4a2d9186 0x2a160c5833914bf 0x1dfe113877f1301)) (q (w 0x1c7a52fc14714bd 0x2aac37b4a99875e 0x2a860f182910596 0x229a552cb391821) (w 0x38c3fe4aab8522 0x78c5a54ac381e6 0x5040a3880c9593 0x142428588329637))) (q (q (w 0x1fdc072888c963b 0x1aa469a4ac39586 0x225c0f188f88d53 0x2ce622e84a2964b) (w 0x244259fc39d1221 0xf240f74b4b8736 0x18542a380bf0382 0x11ec4b289b51222)) (q (w 0x2ce45918b3f06d2 0x11c622e84d508e2 0x2efa5bfc161179d 0x3cc1674b818d16) (w 0x2b96572833a9717 0x26242a0861b16cd 0x24b44e28b270cae 0x2bc14782d096cf))))) (q (q (q (q (w 0xc54022822c9743 0xfbc2ef422d8626 0xc0c17e810c87df 0x6325d4c0090006) (w 0x11146bb4baf80fe 0x198c0788664978f 0x1a344e340f1834e 0x1a343b249c7975a)) (q (w 0x1a4c34889068ecb 0x2f2e2d98b7c9793 0x18525f2c2ef1335 0x2fc251429d853a) (w 0x2fb61b783fc97d7 0x13125fdc1a70a39 0x1cc0c549cd939a 0x19ca604c147180b))) (q (q (w 0x24a41514c0b8d1a 0x16c46058c0f8f82 0xda42fa84dd186a 0xedc4fa4c0b96a6) (w 0x1c2c1514c239392 0x310630d8cf2987b 0x7aa62eca15069d 0x35f400b822d038a)) (q (w 0x252c4fc87cd0522 0x7ae1ca84a0838b 0x34fa250c43f0c01 0x2c2a62fc8d91072) (w 0x335a25cc4b908da 0x1e3c29f4b0b80d6 0x31a657985968f1f 0x26c2635c1d30d59)))) (q (q (q (w 0x346a047c08f0116 0x29fc5844c938792 0x328e1e484089613 0x1d92330c5710cc1) (w 0x115c5fc4cb593ea 0x334e4fa89c9122e 0x1ff266bc4ef09ad 0x25024f3c88d13ce)) (q (w 0x336e03a8cd981ba 0x4d44678cd7102d 0x1aac18b8133028e 0x14ac1398cd30d0e) (w 0x1a3430986150b46 0x168e46a821d106a 0x146409a81ad102d 0x19c418b87fd09ba))) (q (q (w 0x1c2c3db86ab0f96 0x1a3444689430d0e 0x7ca66bc61b043a 0x272439383c704e6) (w 0x168c66b8cdd93ea 0x31722d1c8d5106a 0xc0c3314c5d8d1a 0x3172671cc5d19af)) (q (w 0xc4c4a5870b172a 0x343644688d90522 0x1ff46868ce30d89 0xc4c4a5870b0f96) (w 0x223434688d90522 0x338c66e85e299c7 0x22342d188d90522 0x168e46a8231043a))))))) (q (q (q (q (q (q (w 0x158266ec135102d 0x235c5218aef049e 0x31a45c045618a76 0x151c2054aef8b66) (w 0x31a621485f91703 0x102453980591361 0x118c22b827302c2 0x2852671c9f51392)) (q (w 0x1d9446b82e50cc2 0x148410e8ce315de 0x1582330c58d0a5a 0x198430a4aef84d6) (w 0x198644f85a30c26 0x1132686c2770d89 0x119426b8d1589ba 0x904004805900aa))) (q (q (w 0x282430c86ad03a6 0x16cc5034d238cd2 0x9ac1398c6911ae 0x1484296876513ea) (w 0x8743468a151a46 0x168c330861b0b1a 0x9ac3b84a07913e 0x1dc634689430f6e)) (q (w 0x27d44e483f119c9 0x1dc63348b610ee2 0x58460982730d2d 0x250c2cc89f50752) (w 0x16cc33787b714e2 0x874346877111ae 0x338c5c647718b1a 0x1edc53889430b2e)))) (q (q (q (w 0x1dc457785b30cde 0x1a343348a070c66 0x227c2d1858d043a 0x17da330c6610c36) (w 0x134446b826b13c6 0xea42d885b3087e 0x165c30389f51392 0x2bcc29185e30b36)) (q (w 0xc4c3808a7b0e06 0x9a42a74701843a 0x9a64698a430ac2 0x340c0d6805502b5) (w 0x27241d4851909ae 0xba42f1859909ba 0x1edc3818af30b66 0x227c10e83131296))) (q (q (w 0x19a438082688ac3 0x1ff462e85610b1a 0xc4c4a5870b0f96 0x198446c85310522) (w 0x223410e85a30b1a 0x102a134c89f0d1a 0x158669e8b31186a 0x10a437983651815)) (q (w 0x19bc49e87c08b47 0x184c380c61b0cc3 0x1a34511852b0b62 0x15842ce85a28ee3) (w 0x266a503c42917ee 0x1a345038aef93ea 0x2fca5c6c7710c26 0x16c41e3866f1392))))) (q (q (q (q (w 0x10a450385610b5e 0x186c3468aef0d1a 0x1f3a2b0c771171a 0x23c669477198d6) (w 0x27d44e483c708c6 0x16c42ae8cef011f 0x27d44e483c70b56 0x14ac46985590eca)) (q (w 0x28542b088d70ee2 0x1586346866911b6 0x1dc62e483bd0b55 0x23e30a808f0ec9) (w 0x2d84503cd150a29 0x2bbe047861b0c66 0x9dc2d583e10bed 0x15ec36283690b96))) (q (q (w 0x199431a86330afa 0x2bbe57782e50cc6 0x32d4503c161140d 0x23e047861b0c66) (w 0x1b6c2a082c70459 0x17042d386c90a42 0x1aac4a8866f0b62 0x250c3438bbf0f6e)) (q (w 0x2e3617382eb0d1a 0x2fe40b0839d1721 0x155c5c689f51392 0x198c332861b0c66) (w 0x2bbc46b808f05ca 0x97442a88d111a6 0x27d44a1408f91aa 0xda43378c810f6e)))) (q (q (q (w 0xc8c09d8a090c36 0x23c511852b0b62 0x2354346888d0ac2 0x4ee2d889c6811f) (w 0x35f22b0c44b0c0d 0x1b740e24aef8df6 0x3b4022869d0da6 0x1f341898315002e)) (q (w 0xa444fc894b0596 0x14f457787c081db 0x20e42ae866f03da 0x1a3433488db142a) (w 0xc520e2c88d11b2 0x252c4a187cd0306 0x2364148868d13f2 0x27220c1c68d1332))) (q (q (w 0x250c0f6c9f5078e 0x198c30d866f0f6e 0x16c40e2818305ca 0x234c29785a70b5e) (w 0x71641a868d111a 0x215445980ed1331 0x223446c88350d1a 0x180c2908c2281db)) (q (w 0x8b22aeca7f1286 0x148436d860314fa 0x16c42e085a70d92 0x186c2ae87b70cde) (w 0x199433185711486 0xb9450a82eb05ce 0x23440e2853b01da 0x2354346866910aa)))))) (q (q (q (q (q (w 0x3b644688d90522 0x71644681831069 0x23e12e808f01d9 0x10a42f98d3d1701) (w 0x282430d8a0681db 0x163429689f50c26 0x146427d89a8845b 0x8b44cd455d8a3a)) (q (w 0x16044bf422d8d1a 0x145467283690996 0x27d44e4816107e2 0x15f468685f68d93) (w 0x16c42d988d716c2 0x1b244a187b70cde 0x282430d86350cca 0xb9450a86190c26))) (q (q (w 0x1a34334852d045a 0x2dfc4d8422d8b1a 0xeec28b84d70d93 0x115c231836909d6) (w 0x186c56280ec8da7 0x286436986150c32 0x19a4548834f0e1a 0x304c36440ed8d1a)) (q (w 0xba41d484dd09ae 0x1c345388a19176a 0x118c1a781610e16 0x184c30a852108ae) (w 0x235c2d987010d1a 0x1d944fa89c901da 0xf5a076c58d0d1a 0x25452146c9881e)))) (q (q (q (w 0x1b4e1728a150cca 0x23c116853b01da 0x188c3a0844a81db 0x51c30186070d96) (w 0x2ffc54d82230286 0x50e3468bd10bc6 0xfc4111c4e919c9 0x2f7a116c4291626)) (q (w 0x235c364851509ba 0x50c4fa89c9045a 0x60c50a82eb05ce 0x215446888d30a46) (w 0x163441a868d0cd2 0x50e44688d90522 0x20e422684dd1625 0x1b4c0e241838cd2))) (q (q (w 0x23c07681430a76 0x2fea047c89f04d2 0xd1c04740ed8852 0x18645048464811f) (w 0x71620f83f08287 0x8b61b384eb1985 0x2aba134cb7b17fd 0x119644687fd1586)) (q (w 0x233a365c68d1439 0xa6e36581470536 0x4d440b81ad08c9 0xd44385894b062a) (w 0x20d4346808f050e 0x4d450e4465913e 0xa6e14d88348d97 0x146433184dd0e9d))))) (q (q (q (q (w 0x1edc1a782e5142a 0x4d418a894b0e16 0x23c143829b102e 0x119444f88350d1a) (w 0xcd4362408f868e 0x186c54a429b8666 0x119618f88bc8667 0xbc2369c69117c9)) (q (w 0x165446a46db9732 0x16c429083a90b3a 0x51c26b88ce8dbb 0x6b428c47018266) (w 0xb944b58a148e83 0x237428087408e9f 0x1b7433d4999811e 0x277c4fa46dd8c26))) (q (q (w 0x1c0426b818902e6 0x281e41a8529119e 0x27d4504c1610a29 0x1b7431b8943143b) (w 0x1c2c48d8a71140e 0x22343fe8ac30f96 0x18c45ca47cb906a 0xa6c3e5869111b6)) (q (w 0x1a4450e89e68537 0x19fc318863711b6 0x227c04788dd0536 0x23c46e89990a02) (w 0x135c5bf815a8537 0x27d44e4846308ae 0x1c2c53886dd1286 0xa6c30a8a15069e)))) (q (q (q (w 0x236c348808f11ba 0x95c19b82b90cc6 0x23c46e867f0cf6 0x11943ef46dd8536) (w 0x145448d81b102c2 0x1a441a7870b0a32 0x18c431b88db142a 0x4d404788dd0dba)) (q (w 0x227c41a829b102e 0x236c4d788d688cb 0x343c49f86910d26 0x27a427688cf1392) (w 0x1b7626e8615087e 0x1c2c27689c91285 0x236c50a8691069e 0x237423286dd0c62))) (q (q (w 0x227c14d8817011e 0x2740d9851888cb 0x10434c86af0102 0x1e5400a8317051e) (w 0x32e40c385111aae 0xd2c385891b1296 0xbb409a88551166 0x97441a88170ffa)) (q (w 0xf6c06783828083 0x5b40b5809f1a1e 0x1c7c35f86b91452 0xe4c46789c90a52) (w 0x10426e89e909da 0x4d423287fd1586 0x23442fe829b102e 0x23c46e888d113e))))))))) (q (q (q (q (q (q (q (q (w 0x11bc3174041906a 0xa4436588348103 0x147a067c88d11b2 0xc7c3ef81b10876) (w 0x235c58988bd02db 0x1c1450d80cf0d26 0x1d0440b8135062a 0x10446c8291106a)) (q (w 0x2a3a0c3c89f111a 0x2cf214dc135142a 0x18c44b1867f04ae 0x1d0440b80cf0536) (w 0x61c143883511ba 0x5b2067c89f011e 0x4d418a87051436 0x2c4c45e8741102e))) (q (q (w 0x227c067869311ae 0x33e0c38287106a 0xa1c148804111b1 0xd2a020c88d113e) (w 0xbb441a8ac313f6 0x104067888d0ffa 0x5b609a86fc819f 0x9e42bd8d0b0d89)) (q (w 0x285446b89e904ee 0xd441a5869305ca 0xa6e27689c8830f 0x13e4232c57b0bd1) (w 0x1a4c46d88d713d2 0x5b40c383510d22 0x33c41a8501102e 0x23c46e889f0082)))) (q (q (q (w 0x18c433f4041868e 0x33e52088dc811f 0x288c19185b1154d 0x61e020834882db) (w 0x2ffa237cb9b11a9 0x1a1c37d828f1742 0x87c03e8a928c5f 0x99417582e7044a)) (q (w 0x1a1c375876504c2 0x1f634681e30c5e 0x1bac3b282c704c1 0x178e2f1868d0d0e) (w 0x34da34cc5770cc9 0x14ac63d8d67141a 0x28540c146af8852 0x33520c1c8dd11b6))) (q (q (w 0x1a7434d87670376 0x89410f80130d2a 0x27e448c8261059e 0xa44144828f1272) (w 0x2eb4497830b0e16 0x35b2365c1e30d1a 0x60e0c186af0852 0x358426584570be9)) (q (w 0xe340018005198e 0x1a7a1c6c0410a56 0x7840578769044a 0x1f3457c85250626) (w 0x236462f82911afa 0x2daa357c8551166 0x234c3b28183071a 0x27e44a58a7f0d5e))))) (q (q (q (q (w 0x61c3658bad0e16 0x163445988d110aa 0x21dc46e88db142a 0x60e44f888d0082) (w 0xa1c3b781d10d59 0xe36130831303ae 0x73c2f3855718ed 0x87451187cf0b62)) (q (w 0x14ac0c188d7071a 0x252c53f8a670d5e 0x1c44469893913f2 0x16345d686cb0e16) (w 0x223442a88d11166 0x10446e868d10ee 0x60e50a88db113e 0xda21c6c9551759))) (q (q (w 0x78c1c646af87da 0x1b2e46a822711ba 0x1d9c2dd81d516f9 0xa3c34a869d0d36) (w 0x2de41898d970522 0x7840ec894b14e2 0x89c5d6838d0e16 0x60c46a86cb0dbb)) (q (w 0x215446888b3142a 0x10446e8877111a 0xfdc1ba4183913e 0x15042a2856306eb) (w 0x1a6c3b387250376 0x4c34a869d0d3e 0xa3c4fc8919059e 0x89410f82910512)))) (q (q (q (w 0xe34497830b0e16 0x78c3468765175a 0x1a7403887de87ef 0x22f413281c702c6) (w 0x1f43758225043e 0x22cc343862f0bc6 0x78c346885511a2 0x9844e086e280e3)) (q (w 0x2d842748b6a80fb 0x69c28c851d01da 0x11ec333871482c7 0xda22f1c40f02c2) (w 0x178c5b584e9144a 0x1464038816311ae 0x1ff40d38b690a3a 0xb9417582e705da))) (q (q (w 0x215446888b307ee 0x34fa038c58d11ba 0x197c46c85210c36 0x22342b88c791966) (w 0x18d42bc86c482c7 0x71c191854f0486 0xa3c46c869d0a56 0x75c0f081d90522)) (q (w 0xc4c6cb8317007e 0x23444598957071a 0x252c346888d10aa 0x5b201fcbad0e16) (w 0x1894301416d8a56 0x1a743b481c70a4a 0x7840ec80af0d3e 0x2be41488d7d0f9a)))))) (q (q (q (q (q (w 0x89410f816d11b2 0x29fc50c803f043a 0x1c2c38689f91296 0x215446888b3175a) (w 0x234c2c6868d111a 0xbb407887fc807f 0x1c401f80f185ca 0x1f201fc8dd111a)) (q (w 0x1ff40d3851909ba 0x1a341c682e505da 0x78c07886dc80e3 0xfc46a822700e2) (w 0x234445981870306 0x10443b888d10aa 0x2d6a01fc89f11ba 0x87c11281e103b2))) (q (q (w 0x1a7c0ff8cd480e3 0x362203ec28f16b6 0x4c13240f183c6 0x60e295846e82db) (w 0x149430180810c0d 0x1a6c35086cd0f46 0x7fe295812c8103 0x14ac30983330a9d)) (q (w 0x155c2f388d68487 0x288c2a78add0b62 0x188430142e78a56 0xbae3b381c70a4a) (w 0x17da009c01316b5 0x5b416743338b8e 0x24e44fc891900fa 0x25dc3858225043e)))) (q (q (q (w 0x215446888b3069a 0x1a446c081e30d22 0x1a44497829103c6 0x159c009407d83c6) (w 0x2b7432b82cf11ae 0x87c30d89f9125a 0x1c2c387821d044a 0xd3418589770c26)) (q (w 0x215446888b30a56 0xa4446c82870d22 0x4c6c088d48027 0x285403e88d30d22) (w 0x10443b803f11b6 0x90a009c89f111a 0xed20b6c691129a 0x166c2de84bf07ea))) (q (q (w 0x1d9c39681d516fa 0xc5c5ad869d0d3e 0x252c5388b791286 0xa441a689570e16) (w 0x5b446a8243851e 0x75c0f081d900e2 0xa1c14888d90026 0x1a4442a88d11166)) (q (w 0x236c50a807d11a6 0x227c446804110ee 0xbac17388d88027 0x874112821f0d3a) (w 0xb3418a8313015e 0x27e44a58a7f14ce 0x23541a6870b0e22 0x234c42a88d11166))))) (q (q (q (q (w 0x7640f081d700fa 0x268a03ec691125e 0x1a44009807d044e 0x21dc01f88db142a) (w 0x4e44f888d0082 0x27245b581a5094d 0x5b6561883480fb 0x27a2173c4290bf1)) (q (w 0x197c28c851d0742 0x2352175c631034e 0x234c12181ff83fe 0x25dc0f181e103b2) (w 0x223442a88d11166 0x158c39283748487 0x2d6c34f85410a8a 0xb3c0c180e711a6))) (q (q (w 0x89410f80710616 0xa3c51085210486 0x215446888b3050e 0x24644fc8939111a) (w 0x1c61a6870b1286 0x78c11381ff11a5 0x1c4497831303ff 0xd34385894b111a)) (q (w 0x234c01e854080e3 0xf629086310306 0xf40f18bef11a5 0x235c31882871442) (w 0xc4c0ff82ca807b 0x27e44a58919007a 0x1a4c1a5870b1272 0x1d3c17587fd00e2)))) (q (q (q (w 0x61c01f888d113e 0xf602088770026 0x181c31384bd0895 0x1d9c3a185250c06) (w 0x87c34e869f0102 0xc4c0578227044a 0x29fc4a187cd15f2 0x7840ec89f91296)) (q (w 0xd34497870b03c6 0x27a428c40718522 0x69c057c9bd0103 0x234c0b188d48307) (w 0x35f418981e3044e 0x1c2c4fc894b14fe 0x1c434988d70696 0x19a442a88d11166))) (q (q (w 0x223414888770c9a 0x1a4c5b5826880e3 0x146446b850109da 0x1ff40d389df0306) (w 0x2364148807105da 0x223444f8187007a 0x4e009803f0082 0xf656a80550819)) (q (w 0xfe17e82ff0d89 0x10612582530b55 0x17dc2fc85d718f9 0x1c4219843880e3) (w 0x58e113831280e3 0x60e4c080730fbd 0x8740c3c96f04c1 0x87e1a2883483ff))))))) (q (q (q (q (q (q (w 0x205c009889f026a 0x104403e8816844b 0xe5432a407d896e 0x16ec25684b90a7e) (w 0x11b405a828d07b2 0x79406582d50cde 0x29c453f8a19125a 0x1c2c386870f1232)) (q (w 0x21da05ac2a30a46 0x25c2121c0130686 0x89c2c1426980d6 0x103c48c878e851b) (w 0x1484151844f0e16 0x168c46b89310ab2 0xa3e46e88d3038a 0x14ac690803d198d))) (q (q (w 0x7b44fa89c9051e 0x97446d8013068a 0xcea01ec0cf0486 0x87a147c2a315be) (w 0x89c4b88583030a 0x1a34009803d11aa 0x33c121889f11ba 0x87e607866e807b)) (q (w 0x1f2121c3451391 0x1a344678ab509ba 0xb2e274851480fb 0x7b44fa8c0b0852) (w 0x4c03e8c5b068a 0x69428c407d91b2 0x2724208881705d7 0x236c55a84dd119e)))) (q (q (q (w 0x1284268430b8d1a 0xd1461181ed0a42 0x1c2c26e8a7f0616 0x4c03e82a3156a) (w 0x236406788dd0d1a 0x1f646d803d1072 0x215446888b30169 0xb2c1b440b58d1a)) (q (w 0x27d44e4822d0852 0x234c0098a91068a 0x20e403e88d5016a 0x236c067803d11b2) (w 0x87a05ac89f11ba 0x235405a88d70b66 0x236c01e883900fa 0xce201ec8dd0d1a))) (q (q (w 0x8940c5407d80fe 0x10c28a806b09de 0x1c0460287de816b 0xf1c05a89e30856) (w 0x13bc38040b5913e 0x19ba10fc89f044a 0x16c42f38225969e 0x87450c8a670b56)) (q (w 0xa8c2c1870d0e22 0x1a340e285a311ae 0x155c6018a428597 0x186c26e865f0a2a) (w 0x16ac2d8866f0ce6 0x28645338317043a 0x1c2c38687111296 0x87c165853b0546))))) (q (q (q (q (w 0x20d40f689f51392 0x237434680cf068a 0xf6009803d113e 0x13bc28c81af0305) (w 0x252c18b8135102e 0x4a09ac2271272 0x6144c041838686 0x24e44a58185862e)) (q (w 0x20d446a82270e16 0x21dc1a288dd0546 0x227c01e80cf0306 0x1a441a8403d8026) (w 0x1a444a1870b019f 0x137415642cb91b6 0x10ac20483a90a2a 0x1fc03988bd0fbe))) (q (q (w 0xd0c19c887700d6 0x4c44f8345106a 0xc2e46789cb1236 0x18c45d2803f12d5) (w 0x62c1d4821e8627 0x22f4207807f07f6 0x20d427680b50a2a 0x4c1a18877068a)) (q (w 0x2d409a88d4816b 0xd1441a834310ee 0x227c48d872f0616 0x28d205ac013007a) (w 0xd4434988d71386 0xb2c05a870b007a 0x2d41218012816b 0x1694304880e843f)))) (q (q (q (w 0x19ec0f6872712b6 0x89c0c242cb93ea 0xd1441a82cb11aa 0xd4438589391296) (w 0x60c43b821f09da 0x1a1401e8013113e 0x2c2c2cc4185816a 0x1c2c49c8a711302)) (q (w 0x27d42148227019e 0x2d4009889f068a 0x60c43b85b111b6 0x61401e85c711aa) (w 0x299c20d85ea8307 0x2d434280cf0e22 0x13b40c285b111b6 0x60c46b803d043e))) (q (q (w 0x60e1a289f4819f 0x13b433d863d1411 0xb2e6648a08830b 0xfc6818afd0cc5) (w 0x173c18983c712b6 0x25a201fc18509da 0x21dc01f88d5026a 0xd1441a89f50686)) (q (w 0x2d434280cf043e 0xf6009889f007a 0x25c201fc1b10a31 0x27b438840b580ee) (w 0x208430e8824819f 0x2cc4328294826b 0x2f7429341858372 0x182433141b981e6)))))) (q (q (q (q (q (w 0x18343078322843f 0x2adc68f87f6852b 0x2b0c07587f08617 0x2c4b343138906) (w 0xc8e31f8cd6862b 0x16921bac6310f21 0x78c508438d998a 0x2dc23f80da872b)) (q (w 0x207c09b88e487b3 0x20b45f2884287eb 0x1036540866487ef 0x22da208c6db1a69) (w 0x10ce1ad88b50b42 0x10e60f18a130a85 0x112e57c8a7d178d 0x2052236c28717fd))) (q (q (w 0x1992237c8bf0282 0x140ae447f8ae2 0x140b2415d8006 0x2aec48041658006) (w 0x107639e841c8943 0x130a253c7530981 0x231a224c4c50892 0x222a256c8c50b66)) (q (w 0x3438d44bd958e 0x2f1a25fc00b000e 0x22d44ec45278c36 0x104a2a7c8df10b2) (w 0x50a209c3af026e 0x1f722b1c2b3001a 0x22b22bcc8331812 0x168e45288a91342)))) (q (q (q (w 0x20ba0a1c2b30285 0x20fa159c89d00fe 0x16f641788450a0e 0x50a2ebccdd113d) (w 0x216a0a1c00d12b2 0x178e006800b000e 0x23342f3c07f1a69 0x12b43394603904a)) (q (w 0xf1c663460d919a 0x18be2e387ac8c4f 0x262a32acad50241 0x1c9c32546678e4e) (w 0x196032817e8d37 0x240a031c0630155 0x2782055c8af044e 0x31c3788c651926))) (q (q (w 0x1dbc1c28cc112ba 0x1bc423b8c2e818f 0x8ec2d746c5870a 0x176423b8ba68d97) (w 0x176633f86810c8e 0x31b2323c8690c8d 0x16cc37346dd9782 0x1b9e4cb82628dc7)) (q (w 0x232a37ec2e911c9 0x18ea380c7eb00ee 0x86401d463b87c6 0x96612c83ee8077) (w 0x27da1ecc2c107b1 0xb14189419b8336 0xfbe2868bec8627 0x31b22ffc5090bfd))))) (q (q (q (q (w 0x1a4c1a947058d26 0x123627c848c8e4b 0x100a2e2c5370b89 0xd9423244038a1e) (w 0xd6e1ad84b888cb 0x2b920d5c1ab0ab9 0x1a4c17b44b98d26 0x1576295861085ef)) (q (w 0x2c1a0cdc0bd0335 0x18dc246472d8a12 0x1c613e8070891b 0x2002224c5090891) (w 0x13b428a473d8a12 0x1d3e0398b508e83 0x34d23b2c1411049 0x1fb4475882500e6))) (q (q (w 0x1054283476f908a 0x235425888028a0f 0x1e8e20c86de8f1f 0x12b42078ca3001d) (w 0xcec63685ed0b66 0x105c3d145ed8ab2 0x9b613684088f47 0x2d2c28e47cb8b56)) (q (w 0x117416f480190ba 0x20d61d4805a9043 0x35c46bf820d018d 0x117426840c79982) (w 0x20cc20a85bc841b 0x16f6114883d0faa 0x26a242ac98d0879 0x16f441f486596be)))) (q (q (q (w 0x21a662283688b7b 0x20f243bc4e1117d 0x282c18f48b39306 0x237e06682ae91a3) (w 0x287a3e7c1bf0f9d 0x7440fe492f820a 0x199e333869b05c6 0x1a6e44e8923117d)) (q (w 0x14b24a6c08319bd 0x24741044955962e 0x114c30a420981ba 0x13de27b84d4923b) (w 0x14fa1c7c98d071d 0x118c30c45938b26 0xf1c34b4957853e 0x16602c8cce92cf))) (q (q (w 0x1ab2414c82906d1 0x6fc0e681c115ba 0xf9459849698386 0xf9659b840506c6) (w 0x18be56e824d0c5d 0x34b24bbca6303f9 0xe7c09742b7856e 0x15c02786969303)) (q (w 0x260e15c833680af 0x20a64148d851349 0x1a5a4c5c0dd175d 0x265e1e4808b1646) (w 0xf24cccc830485 0x2686641850f067a 0x140c4d1c44f13e5 0x316c5c88369081e)))))))) (q (q (q (q (q (q (w 0xa344f949a58a62 0x269400e808f107a 0x1b3c277851902e6 0x4cc524883f105e) (w 0x15dc2b883450712 0xe242a985550aae 0xcf44d0834303ee 0x320c0c18c831332)) (q (w 0x27cc1eb883c803b 0x20fc35385030e4e 0x2c4c2078161084a 0x582146c4ef0a2a) (w 0x5cc28c499988ae 0xa3636784ef051a 0xd14146850f0079 0x3542146c183003a))) (q (q (w 0x1c343888a19044a 0x89634285b306a2 0x26864fa829b0595 0x269641e8225107d) (w 0x143c46b822511a9 0x26be4f989a5934a 0xcf414649c19342 0x32bc3d78ab2851b)) (q (w 0x1b3a4ecc5f506d2 0x27640b9833d068a 0x133422883810a32 0x42c25189b5094a) (w 0x59200ec01d051a 0x7600e833d068a 0x59641e850f11a9 0x175c44f83c511ad)))) (q (q (q (w 0xf6c0b7428d8a1e 0x166414983b50552 0x29c4376872902c6 0x1a7400086bb0d56) (w 0x4e409e87c10f6e 0xf1411385b305d2 0x209c406882f107e 0x13bc4f9828d1062)) (q (w 0x58428a84dd09da 0x12dc00885fd171e 0x304a000c9f507e6 0x2f2a008c4d70a26) (w 0x1c2c538800114ba 0x268441f89f30546 0x60b2852d1076 0x458984ed0445))) (q (q (w 0x2c4414b801103da 0xb140e2803d0a1e 0x27d41a18a49003a 0x32ec5c84001868a) (w 0x16cc3be4011878e 0x30620b1c6851796 0x58c422829b13d6 0x20fc14b801102ca)) (q (w 0x15dc2b885210a1e 0x154c2aa803d0aae 0x7400081f70712 0xd144fa83431492) (w 0x30341af4001867a 0x1294228838106d2 0x74000810b0946 0x22fa008c2430003))))) (q (q (q (q (w 0x7658e88370a22 0x12941c3816f868a 0x600080110216 0x46487806d1015) (w 0x143c0d6806d0fe1 0x1b3c69d89b28447 0x34041b442938d0a 0x88c36742a982c2)) (q (w 0x2c42162cb8f1622 0x58c42282930446 0x13a4162884114ba 0x71441d85590552) (w 0x59452b89f50a5a 0x2112111c50f107e 0x107c0b08163091a 0x29cc29085310aae))) (q (q (w 0x7dc1c485550aa6 0x27d4000883f0446 0x143c14b83431492 0x88e1a28165007a) (w 0x29cc3d9829b1625 0x145c2148b010776 0xd1400089f50446 0x1ac4b788b28447)) (q (w 0xd141a186850446 0x268a111c03d0a1e 0xe242a98b930aae 0x1464297817303ee) (w 0x256c39386cf08ae 0x10944f181611976 0x145c609883f081e 0x143c11183c70c4e)))) (q (q (q (w 0x27d40018343007a 0x2bac3954003868a 0x1a1428a840f03ef 0xa149c29b0447) (w 0xb164da8003867a 0xc1afc10b1ab9 0xe044d4843c876b 0x2e9c252851508a2)) (q (w 0xf163d7880e8777 0x13b41da83bb06ce 0xb14001810b0002 0x12942288c508003) (w 0x144446142c59822 0xf5c46643bb9076 0x8a42888881118a 0x145420789a90b7a))) (q (q (w 0x13ac1a18a4d06ce 0x42c00083b5058a 0x144446340018006 0xcf400043b5907e) (w 0x14443fd4001868a 0x13ac51843db8fe2 0x4001810b058a 0x117460b82c48003)) (q (w 0xe441e08c7e899b 0x4266852f058a 0x304a000c0030216 0xcf400043c182c2) (w 0x60018c830686 0x24b429f83570cb5 0x1064385870f1232 0x15646128961082e)))))) (q (q (q (q (w 0x90a001c2f90d0a 0x142c41d43578002 0x142c422441791c2 0xd7c1ab441991d6) (w 0x230a000c001003a 0x21abc8e10a12 0x14244634001868a 0x14243f0435f91ca)) (q (w 0x1b6428480d2899b 0x145e02b899681a7 0x166652784571411 0x13b403589f113e5) (w 0xf242cc869709ba 0x143c14b883f0dde 0xcf41a1803d1492 0x14b44ab800102ca))) (q (q (w 0x2c5a2ccc183068a 0x143c0e1819b08c6 0xcf41a1803d0c4e 0xa3c41d419b8002) (w 0xf452b850f107e 0x27cc5c880a10cbe 0x224276800113c6 0x135c2d586090b62)) (q (w 0xcf432a805109b6 0x44b3819b00ae 0x19920cdc599078e 0x199c5c880a1050a) (w 0x13b44f187c30c36 0x340c26d861509ba 0x189c0e1829f08c6 0xd0c1e38001067a)))) (q (q (q (w 0x271a142c19b0b32 0x73c0fe82e305ca 0x13b42d885df13e6 0x135c2d5860f09ba) (w 0x15c32a805109b6 0x66c142808b0112 0x44b383c7038a 0x1862028c1830b32)) (q (w 0x128c22e805785ba 0x1444429419b88ba 0x199454641c58dde 0x11c426a8b8f09da) (w 0x144446641fd88ba 0x94468c4285908a 0xb7416d85ab0c2a 0x134427684e906d2))) (w 0x128c0e183cd0ada 0x66c2968c1719c2 0x146000805108ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12282028127),(1,164715443024510485059145055278119161831430),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(8,623996738809016472448807985239),(9,117660227911766),(14,119860593147999),(19,118210789040295),(20,128106460790951),(22,14630510679),(24,16617053857904990317674203731435069449),(29,128103306305670),(30,14362820694),(31,14765203601),(32,129206173704365),(33,1058466322915647630),(35,113813010899089),(36,60154260313955814260865013033078472780),(37,138551150198940),(38,1121524415823773900),(40,8966198610191946539103),(43,1094498968359329943),(44,114363102224523),(47,24763949112),(49,62870636653077122505597064),(50,66497856833785376934101131),(54,4464621029226829242393),(55,1012658830855501803807421095942),(56,1121528812594897041),(62,10551947481162623344671),(64,16980181152),(67,55011991514685236757053486),(71,1139547611231649980),(74,1121497470674542699),(76,927837191354318991),(77,114852565094406983399596124),(79,10478165015062468829203),(80,1049465171377447046),(85,9298212957725321977899),(87,16980517024),(88,2089323418942223355135155673251865),(90,576504186167181329),(97,34760011924705551143452694),(99,74962330121229603585056975),(101,13651113095330943262770),(103,1445724207446843472),(104,1121528814205796553),(105,76171255841751290015031391),(118,132505043984537),(119,133604085973038),(120,11142297334716589006865),(126,1080981022584717456),(140,113643491624267574021652505),(141,16980246728),(144,8671005660219421343883),(145,918844286824349742),(150,9335174031210683580598),(154,9298248970029465772060),(157,130300517253176),(161,8966099522201434030248),(164,1661898639633449068),(167,990912328102273181),(171,990912328639144083),(174,981871590655615111),(175,981886983952629915),(176,14228791503),(177,309519165923820842016502669359),(178,1053959971152937055),(180,1139537714150498503),(182,7896026205551489368087),(183,119860593352799),(184,11677712430),(187,121508115734677),(190,121506236194840),(192,136904701657257),(193,117661570097247),(194,282270278373146871828672757766),(195,70371898638374),(213,10537345169),(219,163425616307353245215308726278),(220,3209985700644520189978),(221,194621209395299),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,7600770207383070752863),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(234,194621209362531),(237,2089335797133173826439968242941962),(242,13651113095330943262802),(244,990912328638931103),(245,20771641895413477735217448007477035042),(246,1058463573800632415),(247,1049465171444646094),(249,116562125734030),(251,576527280341049424),(252,819750800968704134),(253,1035929631336022183),(254,8966135553749580972186),(255,94016834494502),(259,15532626915213766344712),(260,453133812519817181160886452248),(262,1094495670428688586),(265,9298244509316563935374),(271,1121529913113469112),(272,8634058125027780444298),(273,990858446059135071),(274,1121465034276167775),(276,927828394320977935),(277,32342381650910976496230442),(278,1089991520709894349),(279,10994736881380184383498),(283,71032730812578761746538634),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(289,119861130223711),(292,136902688170168),(296,1121514518809747640),(298,1139547611097538781),(300,138554573168781),(301,114906549256287),(307,4722789847075960176654),(308,78623671705642),(310,7674777890848593273003),(321,131953275027600),(322,1135020366399242335),(326,39881180769763504977879325140966563871),(329,76472454008724112150421599),(330,9187573052623585460403),(331,12281397278),(333,1139532216122196063),(334,1099011913835569335),(336,69289822828910869462437631637948964890),(337,2621565),(338,1089973376620322962),(340,954876934147391623),(342,12765561280205473407007),(343,15385107005820423782420),(344,1657393389933256784),(345,7600896314764337471503),(346,1121528814205788361),(347,139102986346675),(354,986406529585561735),(356,1612413468148555846),(357,9335174029561080545487),(362,1711436585998639196),(367,1035946125889749192),(371,132506722099376),(372,1711436585461702748),(373,14765252765),(376,104576031414278396255133725),(378,12765709898993713274909),(379,63144820480378256494269480944506781730),(381,113261375897646),(388,136351858475160),(389,136351656902713),(392,7505387856700126030729720984199195),(393,711652309847171095),(394,98967590625448),(396,544759813427198308464242081834),(397,8707921672962785788108),(399,1288072926217846801),(401,139104932503705),(403,104576695564619044209549341),(409,1139543212648169648),(412,1288079525166702606),(413,1657391190910009447),(426,9150269659933791535126),(427,1035947774887903327),(429,247616723276773655335487995922),(431,1080983771161690207),(432,14499591248083033849922),(442,76473745663672971553325268),(443,12027736550504451858438),(449,282280555275775397087943393298),(454,8707921672962383143112),(455,69521167669158457826787462),(456,129207314784410),(458,4722830405312002252814),(460,8855274911783164182555),(466,62871780364736984255660168),(474,1080977170870698079),(475,623994928667413969166757707983),(476,14429634631),(477,1035941174596911199),(480,116562125734023),(482,9335169527060293648589),(489,599233709292125307270466224332),(491,68727060914256),(492,134700644655253),(493,927828394858242072),(495,9335151511563212128460),(498,614091105900292572028834799814),(503,12322888959833724805134),(504,8486488679886492393677),(506,8855419025868774957083),(507,9150404802562128330782),(513,3209985700644520189966),(518,9187523481139364069520),(520,32342160285471891861512206),(521,34156102417216046910119953),(523,1035947771666677855),(524,1135026963469008991),(525,1802321),(526,14610325754071552163856),(528,132505379938511),(529,932357836364963985),(531,4612194984015528943645),(534,492728548786953075409384194062),(537,8634058081589755764803),(540,3837386676579804241934),(548,57491443542417847953778846112267059206),(549,35063091929836598069747738),(550,68727262117944),(551,68727060889680),(554,968389932053233811),(556,990912328840200339),(557,2535581007851665260734022372622370),(562,136905372541104),(563,73148092724475682144600210),(566,806214708352213018),(567,8043708243427744768027),(569,9298140914430573641883),(572,2535600816102142132265419658395682),(575,136905372786872),(578,16913399937),(580,837768498281513018),(582,9335147007963584700620),(583,1089992620489990290),(584,810742502202261534),(587,4612194984015260221469),(592,9150639005139001606187),(595,11843233084270147420234),(596,1711436585461456925),(598,8855491110951476633678),(604,544997684567400504),(605,1121530463943016629),(606,1117005969499996217),(607,1080962878159519856),(614,981863889979957264),(620,2170475350252355925755882562535503),(633,1058466323251216591),(634,1139539913039519931),(635,1139531116342124698),(641,1139547609218121885),(643,309519165923708230582120095758),(651,601708380407960443194759536774),(658,194620672491619),(659,111834677736913307106238519),(660,1288079525166702614),(662,15705358563),(663,16242229475),(664,16242262243),(676,9335174030106943537182),(677,1878069771674411100),(679,539769061058762446553242501160),(686,1099011915513651410),(687,8892393607397393498168),(688,7505328435577908255056601729613842),(689,73450582451812417672675496),(692,495226796502223161188336926854),(693,13282160193960348811304),(695,7302553858654636807934968194465862),(700,5801279225698446278381651045605423),(705,68723436503066),(706,1094503917638443174),(708,139104597278893),(711,2454451368833296749082463522988054),(713,108202808927172076109348907),(720,4722848418613416312911),(721,7626800101776549144912080545464376),(726,1062978719843696715),(737,9335169526511208620205),(738,277331515939597768003812868140),(742,626470808782878213465190285513),(744,34760011924706101771681818),(748,42041866003513379386973340070493716653),(750,76471531802146809119441040),(753,981883686357368922),(755,10551947481161817907229),(756,132506722140336),(758,33617214066575276809428166920445418013675882340369),(762,16175038676),(767,12322906976431257542726),(769,708177872398634426966338822175),(773,134705611301043),(774,940910601039015841513018720334),(783,113643749955256794804297784),(787,71032730817082911062605962),(790,1139544311555875029),(791,76473450479738993235148974),(796,1080994218401956011),(797,128657693171867),(803,9150688575523980214422),(816,576529479565672504),(819,2810231495835218393477777317868115205645582470),(827,9187577528733475963032),(835,28992077918),(842,14351864145614343323654),(844,136904701452472),(845,539804123670901261113053405206),(847,15089733908562725388294),(848,15089887040847405711394),(849,299616552599009877521965965362),(850,833265998635532440),(851,1121530463741853896),(852,3357519111490426347534),(853,3547451),(854,9298276039463032750258),(855,130306960687304),(856,3481873),(857,3547409),(858,3449113),(859,1288077324264357913),(860,3416349),(861,3547421),(862,599229175598864247485581377675),(866,9039994594235728453839),(867,3547423),(868,114907354636395),(869,1058470170803527819),(870,3187043),(871,837756402579759239),(872,990912328437547147),(873,8120942647),(874,3219755),(875,14647165200672710262850),(876,9298248997517256466510),(877,86744375574962615928217629),(878,4722875446808451604497),(879,14942313105852063088706),(880,427872754080202766),(881,73148645725928042867335277),(882,37782916841616125547216970),(883,3468199578131706888206),(884,1085495067773624465),(885,3547439),(887,711649014735487006),(888,127008023134415),(889,8486466158589753508040),(890,9298248963432396005392),(893,3547447),(894,114856808282398597606768730),(895,2596457948433337590067969590444111),(896,9150512881256066572303),(898,1657386792259280913),(899,116560246309013),(900,1035908187906162790),(905,19261292600),(906,62129387069520),(907,1089951383434608754),(908,2028448957264014187361744988487686),(909,1080944184179867760),(910,1116972981198831736),(911,3394610777814538117142),(912,15052993570294320398402),(914,21475762232),(915,1103511116020621519),(917,1657391190909968464),(918,12765628834750780792858),(919,3383631),(922,1085489020191482032),(923,136905573720217),(925,1135026967093182620),(926,4722776353870404902929),(927,3187027),(928,16980336848),(930,1090000867430719627),(931,9297996746458153828408),(933,837771247731761298),(935,3947868969992462745617),(937,2842945),(938,73450914556265487358607560),(941,3514715),(944,18777556488058129388781529378379333666),(945,11437373169657520209951),(946,9297861642867312123931),(949,1139547611231781052),(951,708177872841365309530366246959),(952,1085496716705767594),(957,2028466291749516073564784185065478),(959,3984978645767281827854),(960,35063092006408789468790858),(961,264948790558054204299589271594),(962,262474119589653374185372729350),(963,1950089428668399638),(966,9298276032309361516649),(967,8634040080387332194393),(968,9003105606939157643476),(970,427872754617073686),(971,35063091988392191936053318),(972,1085497268072218825),(976,76171292834334579537576138),(977,122407908650548009959440401),(978,38690238436166247409057884),(980,601692661014597149105536589850),(981,1135028616763613340),(982,8707921672960638042284),(983,1941709),(985,623996742093032377856596476104),(986,1414180314733232157),(988,73450951463264431780536494),(989,837771247530205330),(991,38690238436166247409082448),(993,76170222540319003232927839),(994,131955691208861),(995,1085481323139948679),(996,990912328303329419),(997,71335294263840300300902575),(998,11437499272096421175318),(999,623994324019996159026714984582),(1000,134702590566492),(1003,9150675058121249792105),(1012,8929151952371149840465),(1017,684627416971264024),(1018,136904767938652),(1024,9298253506070055223452),(1031,9335169527061367455956),(1040,8966153568148090634440),(1044,5132063720829809803317181830267030),(1050,6272586617478584557643),(1052,9298249001915302977622),(1059,1121529914053157077),(1060,13355924648408021327914),(1061,3121523),(1063,837749804301860922),(1065,927821796849270862),(1066,72543482218195031099097232),(1067,14315123807345938333762),(1069,981864992377716826),(1070,1135026966354985116),(1072,1445725856714293328),(1074,968388829588406417),(1075,9298240006267967611082),(1076,1040449725651370188),(1078,1135006073687965820),(1080,287236849347507371761057022026),(1081,13651113095330339184727),(1083,8043708226386321326109),(1085,1914100217960824912),(1086,7933045807683017572498),(1087,995415928602190022),(1089,76473708765677925569274061),(1128,1661871695289597969),(1135,126034796591680911625658393),(1160,133605361377478),(1161,196819561537603),(1162,196819561537571),(1163,113813011112078),(1164,3383655),(1165,3383583),(1166,1099011914171326642),(1167,1364621477110136854),(1168,139104530301141),(1169,4722789871266356781078),(1170,2028466290842674116885172300431366),(1171,6420237140058287759494),(1172,3547457),(1173,29059186744),(1174,3449209),(1175,120410953146515),(1176,76171182131347190535807180),(1177,576527280542384183),(1178,38690090862213657464012856),(1179,1094503917638443206),(1180,3383599),(1181,14765646029),(1182,29059162168),(1183,23287824478),(1184,576512431430483982),(1185,27717009502),(1186,25301090398),(1187,3088695),(1188,2028466291749516060052333485178886),(1189,3383611),(1190,1058460275534078091),(1191,66528238829624),(1192,3481959),(1193,10551947485560401289245),(1194,8486524711432424644762),(1195,1094498968963309715),(1196,124806650757288),(1197,1058466873409683663),(1198,9150666051479267770566),(1199,118211460325511),(1200,21475614776),(1201,1139547611231781084),(1202,133605831188693),(1204,74962367019223544285446278),(1205,139104933011640),(1206,1048670),(1208,70371898638350),(1209,1135041812513841332),(1210,3468199575932683599886),(1211,8892366585803186692230),(1212,9298249016208954138736),(1213,28186771512),(1214,118210788794503),(1215,8855486620551492485288),(1216,7416487435122425118868),(1217,851282596570955932),(1218,1094477525801844870),(1219,8043712770668483002454),(1220,1396182408629731366),(1221,10552217705387944960031),(1222,118211527385238),(1223,3023207),(1224,316946806196426614562297086022),(1225,38690090848700109802897464),(1226,72846340956976084891861126),(1228,1094495120135954639),(1229,8590704696),(1230,2951834874649078087697),(1231,139104596893867),(1234,75264487762126017863327839),(1235,30790016876566),(1236,14228791441),(1237,1139547611231568050),(1238,16174932128),(1239,76171514195262913155154015),(1240,963850593868234838),(1242,133605361377415),(1243,3481935),(1244,70371898605582),(1245,138549069357086),(1246,16174882976),(1247,3514703),(1248,75264487762134817714716767),(1249,2621625),(1250,3449143),(1251,68726725247032),(1252,119861130018911),(1253,3383643),(1254,28413151371721600143802394),(1255,3416379),(1256,2580767),(1257,3121499),(1258,563012083009683536),(1259,1134987379708313724),(1260,75264561531091216351428796),(1261,116562259992780),(1262,139103053684943),(1263,16980238496),(1264,1040449725382910154),(1265,121510733422799),(1266,28186771550),(1268,16980353224),(1271,3481903),(1273,1135024764445753439),(1274,117661569892447),(1276,3383607),(1278,4243179011357148635158),(1279,94909679945352030904270907),(1280,1292563883072208918),(1281,3449175),(1282,2810143),(1284,14765686991),(1286,133605831123152),(1287,13318846477486608433158),(1291,1139531116342476954),(1292,3416445),(1293,3514655),(1298,136903225057464),(1299,9335174027362191507637),(1300,3416411),(1301,1121521114201645228),(1302,8486430115490425069607),(1303,136350046101534),(1305,1139547611366039785),(1306,139104932995256),(1307,9298280537558256320614),(1308,136353804197974),(1309,1135022013384884302),(1310,139104933011688),(1311,2744607),(1312,1024094),(1314,7932928698149116207240),(1315,9298244509318241714380),(1316,963865988372881454),(1317,62871780463815627174445190),(1318,927837191353917486),(1319,990912328639307915),(1320,1117012564959494239),(1321,13208413754460270542886),(1322,1117005967889727583),(1323,1117010365936238687),(1324,4722789852023024173070),(1325,1544798451580813394),(1326,8929278060856559296542),(1327,981870484633411611),(1328,118211795402899),(1329,132505111175335),(1330,8154447287109476278470),(1331,3481969),(1332,13651694059682874056786),(1333,563016481593032760),(1334,2810159),(1335,1135039063399211180),(1336,3383659),(1338,1414189110826229786),(1339,3800457151938784780302),(1340,62567851728303307499888779),(1341,3449203),(1342,3039547),(1343,3383667),(1344,833263249520951440),(1345,8892141388778314014750),(1346,86446239585475346231975950),(1347,9298240006267967512778),(1348,287236849347453308771902996502),(1349,968389382633021643),(1350,9298276039463033012434),(1352,1135039612953878729),(1355,9298275992726473170974),(1356,32342160285471893740576790),(1357,3416435),(1358,35063091961344752762634262),(1359,576517380843626510),(1360,34760565381055563587575855),(1361,481937390890770446),(1362,995413728840712327),(1364,13651153631026661179442),(1365,8633913959255793655859),(1366,427872203720302614),(1368,1360143716006092814),(1369,139104060244156),(1371,136349642858551),(1372,427874403951656986),(1374,15680308985535077670929),(1375,11437445227251558113302),(1376,76171514199766512380248265),(1377,963870386016215063),(1380,31435871654542306642878486),(1381,31133455732197912253612054),(1382,129207784136843),(1383,1058466322848465038),(1384,4722929496601989447736),(1385,1400683263504826418),(1386,129207784038539),(1387,309521584070567438007828676663),(1388,175930451370039),(1389,113643491664804369251631160),(1390,1139543212648317098),(1392,139104060407925),(1393,427874403951722522),(1395,4243179011357148635162),(1396,1139544862318485724),(1398,1121529911972372658),(1400,7505387898412236316570225952514146),(1401,3481963),(1402,3984978645767281827866),(1403,31133455732197912253710374),(1404,1414193508872806426),(1405,3416427),(1406,1103514963975757970),(1407,1657454963591094352),(1409,1044962122311188519),(1410,70377133670492),(1412,562165746292053944971454513336003915743298),(1414,599232500292500700848365093064),(1415,563016481593032729),(1416,14698537120),(1417,16175038671),(1418,316944992291134308760793899037),(1420,1099011913835307155),(1421,711654509138894875),(1423,118211393167510),(1424,968387733030002838),(1425,1094495120404332698),(1426,9150620988537844391975),(1427,3449191),(1428,14832853192),(1429,70730683825120790760251596),(1430,936862535503962271),(1431,1085485721589465289),(1432,9150670557827942711496),(1433,990910129750237334),(1434,2066283060076317294614),(1435,8634058125577939419334),(1436,133605361377430),(1437,1135044011537268948),(1439,1094502817254269129),(1440,207261096263694),(1441,936862535503847583),(1442,113643749955257344492765209),(1443,833265998702715032),(1444,14765252759),(1445,1094495120404390089),(1446,9187577560622870356153),(1448,481917598875992078),(1449,132505044336838),(1450,1139544861982810317),(1451,136905573720215),(1452,76171477315273469722001586),(1454,1117012568180719711),(1456,16174973137),(1457,981897980679020598),(1458,981897978665754648),(1459,8539496120686536751460354921783334),(1460,1679520),(1461,119861130412127),(1462,16980336800),(1463,1053959974374162527),(1464,963883579619401744),(1465,963883581632667694),(1466,1080981572138434655),(1467,8486488680436583743688),(1473,13355960682703672369226),(1474,118211594150041),(1475,1080983771698561119),(1476,7637843847213575487627),(1477,11437373169657520111647),(1479,1094498968963555482),(1480,1058466322915647686),(1481,139104597270716),(1482,16712106153),(1483,1094498968359362743),(1484,2842911),(1486,38689094629935189986861085),(1487,70376328364112),(1489,127007620407462),(1491,8634067138824709456076),(1492,9187311814154826997899),(1493,66528238829593),(1494,21475860536),(1495,10551960991960700018710),(1496,9298244509318241820880),(1497,4722789851473268391961),(1498,13356005721448725102666),(1499,109413823348873),(1500,1121528813870252208),(1501,127006881423399),(1502,10551947485558790660121),(1503,28455207006),(1505,76171514199766513923891408),(1506,175930451370009),(1508,16644964481),(1510,10551960980964509982742),(1511,114363102093451),(1512,27918336094),(1513,12766097270135124099163),(1514,1094505016009056456),(1515,134156727762995),(1516,133604756594739),(1517,139104597409992),(1519,576529479364337756),(1520,38689094571369149954703377),(1521,13208413754460270772294),(1522,70376865120311),(1523,576529479364337744),(1524,120960977158227),(1525,118211594313875),(1527,136905574195431),(1528,136904768659667),(1529,25569525854),(1530,4722929496601989464156),(1532,8671005660219757420744),(1533,13959946393),(1534,990912328639324365),(1536,1121530463809020113),(1539,3514711),(1542,1679563),(1544,14430126215),(1545,114363102478471),(1546,8560329705974331457736),(1547,129207314825421),(1548,76473745650166570851860680),(1549,120960977616923),(1550,1121529911972389045),(1551,1040452474631741599),(1552,120960976576587),(1554,576522881690370104),(1555,1049440426593755216),(1556,1121530456224702544),(1557,14429085767),(1558,13208337187768711700559),(1559,1089990971021230278),(1560,8966203116541158547657),(1561,1121523315976626377),(1562,132506990485703),(1563,132506990485680),(1564,118210788843673),(1565,76171477315286115515269330),(1566,3375229),(1567,916177787583101432530488442964),(1568,133605830336563),(1569,13208837113166275862626),(1571,1058466873409495179),(1572,127008761258150),(1573,1139540462862295195),(1574,73450951463264434129682638),(1575,127008022642823),(1577,9335137998014275797193),(1578,1396214294534086678),(1579,5132051339918259620950751416254652),(1580,8929215044004330766538),(1584,76171182131347189529133243),(1585,1089990971021205705),(1586,1089998118048161993),(1587,21270183533374755776502249859920183330),(1591,127008022716551),(1592,118210788843655),(1593,136904701452405),(1594,118210990096519),(1597,1085496717980852429),(1602,1135044011537268957),(1603,9298280542513911357661),(1604,1135044011537342665),(1605,8486497687635368706248),(1606,1085496718383546573),(1607,9298280542511964815540),(1608,1139539913106604205),(1610,1139547610493149365),(1611,1139539913106481325),(1612,1139547609687875765),(1613,4219246331805963177450369021198472),(1614,1135044011537080521),(1615,833265998702633112),(1616,136905506611381),(1618,1139539913106366621),(1619,12416188510),(1620,136904768413865),(1621,797232803033186448),(1622,117109666349102),(1623,76171514204273412018962632),(1624,1139543212648366292),(1627,1099011913835552923),(1628,10551960978765486702617),(1630,1121529911972421813),(1631,9335169527061300281544),(1635,8670987639222433071242),(1636,1139547611030405333),(1637,134704336044232),(1638,1089990971021189321),(1640,1058470171206344843),(1642,13208413748962376736809),(1644,680113918785609742),(1645,5571493222694936371217),(1647,1058460275534053515),(1648,133605092679827),(1650,76171514199766512648708300),(1651,133605092409491),(1652,837771247731761303),(1653,70730204196260227071967433),(1654,8634058129426297249993),(1656,121510196502728),(1657,134156727894067),(1658,127008023109779),(1659,24898437176),(1660,1666466560019677234),(1661,9335169527061703000269),(1662,136904701190297),(1663,9187316319954551423129),(1665,120960977551507),(1666,1094492920844198035),(1667,1094495120404373705),(1668,139104932528309),(1671,104575551798932480008347677),(1672,1139547610829095133),(1673,139104932995280),(1674,121504424427576),(1675,139104932995281),(1677,116009685147786),(1678,1094495119531524243),(1684,14832697501),(1685,13960282269),(1687,936862535235526815),(1689,1085497266528559277),(1690,1288079523287638030),(1692,1950141655537868850),(1696,1085481323207401670),(1698,3022943),(1699,118211527385111),(1700,118210788909194),(1702,25569255480),(1704,1914091971288039519),(1705,3800457151388491915278),(1706,24898166840),(1707,427872204525608982),(1708,4243179011357081280534),(1709,5571434676448194387993),(1711,98416425255046),(1712,8966135548799832473746),(1713,576490991423528982),(1714,1094498968963571890),(1715,8523413684433464967302),(1716,3800457151938784780310),(1717,1630427866859126826),(1719,427889797047304217),(1720,1040455773166624934),(1721,127007620407335),(1725,4722830383870988460054),(1726,11437499272096421175334),(1727,127008023109782),(1730,128107534688406),(1733,1121530460318908568),(1734,8744666513181148037259),(1737,9335146996416699236506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1093446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e377850b10b5 0x20fa147ca79080d 0x1d3a203c8e50a16 0x21e445087e114be) (w 0x20aa238c50b11c6 0x10122b6c8790a16 0x18dc48e459982c2 0x175e029840a8b7b)) (q (w 0x1fc2307c4531411 0x15a32ac7ff0a16 0x90c084801d0c1e 0x12742cc460f80a2) (w 0xbe4612459988a6 0x18cc52886978ab2 0x145430a840f02c2 0x14b41e5859905ba))) (q (q (w 0x7420b86850c1e 0x101c00081050336 0x90c08481010caa 0x175c2cc460f80a2) (w 0x259424ec161093a 0x4140cd801d0c1e 0x14412181090002 0x34ac0d9405780ae)) (q (w 0x11ec0b0894d0a3a 0x127c1bc82dd0c2a 0x15c29683cb0b32 0x4140cd801d0c1e) (w 0x90c08481010002 0x114c24e405780a2 0x175e3428696893b 0x2d42307c6330d4d)))) (q (q (q (w 0x20dc41e882f1636 0x2282238c56d08e2 0x20c23846978a16 0x102419e806b0116) (w 0x114c1b483bf1a56 0x2c7c0008ce10336 0x128c028824300ae 0x15c670819b19a2)) (q (w 0x11c600080510486 0x1a760b084530945 0x1642d58bd50945 0x66c238852d0796) (w 0x1a7458f800119c2 0xd14028824300ae 0x1bba028c05102de 0x20ea02bc9b10a1e))) (q (q (w 0x12e2121c8d30a1e 0x143c41f44718b66 0xbe423844b991ae 0x58c14989f28ddb) (w 0x27045248a570ab2 0xf4287829714ba 0x90c028833d0686 0x340a0b1c1650972)) (q (w 0x58c1e383b70536 0x144297800100ae 0xf7a149c9f51392 0x8b414d8a4f15fa) (w 0x8b600489c913ea 0xa6e00481590d79 0x58a233c46709b5 0xf24233804f0242))))) (q (q (q (q (w 0x27244fa82930012 0x106c2eb412180a2 0x1c6c38481010fe6 0xcda0b1c0010e3a) (w 0xc3433f89df035a 0x58c1718647067a 0x7340de812100a2 0x13b40e481cb0382)) (q (w 0x7141658001038a 0x48449784ed0002 0x2c7c22a84a282c7 0x27a4149c93b037b) (w 0x48400e8105163e 0x58e00081630336 0x29fc5f18c2b03c9 0xb2e29187b71232))) (q (q (w 0x1a1430e830d8cde 0x3c38d89d70b66 0x2a2c268441b8002 0x1c72233c45108ab) (w 0x3c4eb841b044a 0x438b87090e36 0x24bc0b1812100a2 0x1bb420b400f8242)) (q (w 0x7408282928837 0x142c41e42938242 0x6c40be464791c6 0x1024049841b0cdf) (w 0x10642038b690686 0x191c14983e3083e 0x66c08281bd02c6 0x484007801d0002)))) (q (q (q (w 0xa4c6578a508527 0x41458f81bd06ce 0x58c007801d0336 0x3e09080510002) (w 0x7141e381bf0b5d 0x1442978001125e 0x331a0b1c00f0242 0x6f41de833d0686)) (q (w 0x58c00e819b020a 0x1442978001001e 0x13c0f9400f8242 0x13e52784d708a2) (w 0x17620b1c4ed0792 0x203c2ed81d304ae 0x7ce2768ba708a2 0x14540f983671105))) (q (q (w 0xcd4032429389da 0x6cc06c800b029a 0x1960048c951952 0xf0c26b814d0365) (w 0x26a403283a11832 0xa4c66485150a32 0x3c0b184ed0202 0x7ca06cc0510242)) (q (w 0xe3c25241f3878a 0x13b40b180d90a2a 0x36600781210002 0x3c1e4804f0241) (w 0x14741bc828e809f 0x404007816106d2 0xb2c04d41638242 0x3c1e48162851f)))))) (q (q (q (q (q (w 0x13c27784e909d6 0x58c58f836882c7 0x48402784eb09d2 0x58e1e184d0809f) (w 0x148c149c5111191 0x1e245388bb514ba 0xb2e34285b30bca 0xe3e41e85111189)) (q (w 0x792149c2931081 0x134453f83bd887e 0xb2c2f283a90f12 0x16cc34285590c3a) (w 0x32ba165c293071e 0xb2c52a8c9d16ee 0xed41dd8515081e 0x36409082cb850a))) (q (q (w 0xa3a1e2c04f00a2 0x29a4331428f8c3a 0xed46a882db0f36 0xeec1c780510526) (w 0x19b442581e48837 0x10fc20d45d98d0a 0x32142ab81ef1b0a 0x13a427583690b66)) (q (w 0xf1426e828f14aa 0xa141c780510526 0x4841dd83b501b2 0x2b3426b404f809e) (w 0x14429784ed01b3 0xf16007804f079a 0x1441e6852f01b1 0x113206cc00f009e)))) (q (q (q (w 0x1a143d2441b85f2 0xf1443380d88bb7 0x144297804f079a 0x88c20b404f801e) (w 0x27a40278a51080e 0x484027801d199a 0x351419d40d980a2 0x263c19d4223882e)) (q (w 0x88c52843c594a6 0x101c06c84190b66 0x210206cc04f0c8e 0x46a111c8e70a16) (w 0x199235eccc902c2 0xdac4c8855705b6 0x1454251849f081e 0x32bc2d9847b08ee))) (q (q (w 0x36435386bd0832 0x105c34286470a46 0x48400e8ccd080e 0x366028804f0446) (w 0x177c66481f714a1 0x103c20f81611b1a 0x334456a8acd0b4a 0x7420380d90796)) (q (w 0x1a14007804f082e 0x175a007c0510a5e 0x54422c404f881e 0x3660a986d080a3) (w 0x1fea036c06d0ff5 0x143446541218a1a 0x232a22cc8db03ef 0x1b4628688c300da))))) (q (q (q (q (w 0x150a376cc9d0879 0x1c2c48c85590772 0x3e1a2800e8773 0x13b42d88b0513e5) (w 0x1bcc5898c3509ba 0x1a1402b83c916a6 0x272400784290002 0x3c2768b128ddf)) (q (w 0x118c4aa47179392 0x19bc049471d92ae 0x189c54b82130836 0x189e26e852f1082) (w 0x14b430a80bd0ccd 0x255c14f84630e3a 0x240008a570c4e 0xf428789f30dde))) (q (q (w 0x2c4c2748369067a 0x3c21483f10e2e 0x2a0c206429f9392 0x1194672857b0b96) (w 0xa7c15a8c891942 0xfc458984e906d2 0x143c38b89c90852 0x26b4007833d007a)) (q (w 0x21fa14fc343001e 0x13a41b48b2f06f2 0xa7c0078b1309d6 0x127c24e819a87e3) (w 0xde46668105081b 0x3c214811b163e 0xa5a313c001053e 0x1eca333c33d0d2e)))) (q (q (q (w 0xf941bc8b3107da 0x11ec5ab84a28cdf 0x9a4204469788ea 0x19bc34b8ce5181a) (w 0x10a43428647044e 0x199c58983430ada 0x3c14f83f10c4e 0x199e1e5896884d3)) (q (w 0x2c7c5978ccd020a 0x40417c86548ddf 0x11d449484a3069e 0x172433983690f82) (w 0x29443778b310b62 0x2c4c26e84290d0a 0xfc400086270832 0x1726134800f053e))) (q (q (w 0xde43d581af1495 0x17dc05489268cab 0x1c5e3b884090ddf 0x19541b48c0d0f5e) (w 0x2c4c13485c90d2e 0xd0c1f88627135a 0xa7c00784290002 0x2c13e806284d3)) (q (w 0x187420d40638106 0x9a61a282688107 0x1fea13ec1530f91 0x232446688cb161e) (w 0x27d40d3803d0a1a 0xf425881f6853f 0x69c01e8121053e 0x9a40c1412193ea))))))) (q (q (q (q (q (q (w 0xf0c0ac84d68307 0x186c20d8a5482b3 0xb6c1ed861504a2 0x1174251810105ba) (w 0x9a4142801d0306 0x260438382e283ef 0x265452385cb1502 0x6c42528d85186a)) (q (w 0x25dc20d817d0202 0x322452a861d0686 0x3c28e81f70526 0x60c27484eb06d2) (w 0xa1426e84ef0002 0x9a400e851509da 0x227428488a083ef 0x23ac28488cc853f))) (q (q (w 0xf0e069894e85c7 0xfc63f082270169 0x2d820fbc34503ed 0x9a400e85c996ee) (w 0x3c0fb84350306 0x2f3c26b400f868a 0x1dfc14b41838792 0xcf41a18a49051a)) (q (w 0xea403584b90b66 0x2e44202840b02ca 0x13bc4f9836906f6 0x137427684eb09d2) (w 0x3c4fa89c90a2a 0x7dc58989f483ef 0xdec0f68d4084d3 0x13ac27483691522)))) (q (q (q (w 0x27240fb826909da 0x337a0fbc00f13ea 0x75402442698112 0x1e8c36b87670e52) (w 0x299c30682b109ca 0x15943148a711432 0x253c385870d0e22 0x12c44b08a6b1326)) (q (w 0x1fec40a8b7105f2 0x1a140d381a50352 0x23045ba8b6b096e 0x23342568b6f1162) (w 0xd140fb40498a1a 0x35240e18d7083ab 0x14c0fbc38519ea 0x44f083850816))) (q (q (w 0x55a146c1d5001e 0x189e0ac81c508be 0x195644e8511105d 0xf6a0b1c163174d) (w 0x244408082930106 0xa141b4837f094a 0x137427684eb09d2 0x7540078a550a2a)) (q (w 0x3212041c345051a 0xda41bf85771222 0x145427684eb09d2 0x20e0ea800f0106) (w 0x75628484150fc1 0x1a5e43a850910f1 0x5ba266c4cd0fb9 0x2062041c28d0106))))) (q (q (q (q (w 0x154a0b7c8150a12 0xf34268428d804e 0x24bc0e28707974e 0x741b484e908a2) (w 0x10a421a842f13ea 0x113a38ec0830002 0x8a44b8444f8aae 0x58c11384511352)) (q (w 0x744fa8685071e 0x1ebc08088548e53 0x5344d485ab0366 0x134426b845100aa) (w 0x24bc0e28729079a 0x400e89f50106 0x293419e86550e3a 0xa32394c5190686))) (q (q (w 0x13a41b4837f0742 0x27d400e872909d6 0x198a146c083001e 0x143c4174729984e) (w 0x1144378474f913e 0x1dc6007808302c2 0x1294170844f0aa5 0xe143b884070832)) (q (w 0xa34007871d081e 0x16c43a242e18106 0x17ac68184d70386 0x59453381ed1262) (w 0x27cc15183d70e22 0x1a1417089c90972 0x107c38e840f0002 0x123a170c083051a)))) (q (q (q (w 0x3c67a86f113c6 0x278c4e4444f8106 0x113e1468083089e 0x2e7a247c7710519) (w 0x1b143a2c67b0b62 0x3c342848f080e 0x20c146871d081e 0x340a247c44f05c2)) (q (w 0x8b44ae80570802 0x1c7400085311832 0xa3420f8425001e 0xb8424789c90106) (w 0x1c9c3a24771889e 0x272425c81610ee2 0x1a1422782e1091e 0x20c146871d081e))) (q (q (w 0x58422986f085c3 0x20c146800f089f 0x1e24158400f85c2 0x255c290859514e2) (w 0x15c3e183a90b66 0x13542688165091a 0x278c22b84f3149e 0x3c4e484b902c2)) (q (w 0x1c74146841f05c2 0xd14041840f0002 0x20b4288888a8003 0x1b241da400f8002) (w 0x155c5814083871e 0xb863428660851b 0x20a247cbfd174d 0x27d4247845116c2)))))) (q (q (q (q (q (w 0x181453e8af88107 0x135c5aa81330c36 0x30cc1b483e10f5e 0x4cc57c45118522) (w 0x1f32330c3e109ae 0x263451280dd05ca 0x1bec355866106d2 0xeec29186070f3e)) (q (w 0x20c14281f30a22 0xe3c00782930522 0x11445b0843f0a62 0x20e28a89f5091e) (w 0x1a1452a861d0f7d 0x2d841da85b3081e 0xe2c01285548a23 0x14443768627189e))) (q (q (w 0xe3c14986690596 0x11444d48b610a62 0x195428a89f5091e 0x312c26b42cb8106) (w 0x30cc1b483e10f5e 0xcc097438b93ea 0x6cc00380ff060a 0x135c198832f07b2)) (q (w 0xf8431389d90d4e 0x14644d48b6106c6 0x1e64c89f50a2a 0xb9430d8d5503c9) (w 0xda41d08a250cbe 0x7cc1c583bb000e 0x20c32a82cb050a 0x10fc298838f0526)))) (q (q (q (w 0x27d4247845116c2 0x2f40e240078a2a 0x128c019c4d50e0e 0x10bc5b084511822) (w 0x305c019408393ea 0xce4fa8c110946 0x1ebc18c821d0b55 0xbbc00742cb87c2)) (q (w 0xe2e06e82cc8633 0xda43cf8d391319 0x187414882cb1552 0xe4419285aa8a23) (w 0x195a313c3e10f5e 0x8a42ac81e31682 0xcfc2a98a4d0776 0xb141d0839b1a36))) (q (q (w 0x311c0e2862706d2 0x187418c85110caa 0x3c149868514aa 0x117c21f8083076a) (w 0x1c01984511352 0xf6a313c51513ea 0x6b406e82911aae 0xc940ad8c4f0caa)) (q (w 0x32bc2d58055037e 0x32741f087af0722 0x11444d486270dda 0x1464041803308be) (w 0x1454007829313ea 0x1bda02ac669000e 0x263406e87cd10f6 0x203c65f83190b62))))) (q (q (q (q (w 0x27d4207868514aa 0xb2a192c293001e 0x2b4a165c7af15c2 0x197c17287cd0c36) (w 0x26341d08a2501ba 0xa4419282cb06d2 0x20c1da800f0526 0xa140198451087e)) (q (w 0x27d4003851500aa 0x29346bd83ba8107 0x3fc19f855307b6 0xe841cd80dd1a36) (w 0x13d40e28369058a 0x11440418655188e 0x154142803308be 0x27d43428515000e))) (q (q (w 0x2d840f94007801e 0x20e02f85e480ab 0x143c41682ef15ad 0xbbc6b441c58002) (w 0x20b4287888c83e7 0x143c42042cb8002 0x143c0e28840864b 0x71600080130e9e)) (q (w 0x22543fb85d71121 0x115428a43db8002 0x11440b044f5800e 0x13d6003851509ea) (w 0x522313c2ef1849 0xac425c41498d0a 0x20e430e83248cc3 0x524330432593e6)))) (q (q (q (w 0x10a420784b90b66 0xc944f980070a2a 0x52627a816514ae 0xe24200829b00ad) (w 0x154c2ab86268537 0x70c56780210d0a 0x103c0e28c470536 0x145421484b90596)) (q (w 0x1c27a81ed1a06 0x295c0a483b70a5e 0x27cc00385150852 0x143c3ea402189ea) (w 0x10a44d241498fbe 0x84003851513e6 0x1c9c61441c589ea 0x103c3428021038a))) (q (q (w 0x13d40b084290972 0x1fc2010c0070a2a 0x143c0d683131aae 0x186c17786a2838b) (w 0x7140ad80b70902 0x1d3c28788410522 0x58416580010026 0x8428a89df14ae)) (q (w 0x2de26a800709ea 0x190c19780730921 0x292433d86810dc2 0x75c0f881f50b62) (w 0x155c53385510bd6 0xbbc4b08c250e22 0x100405b815700ae 0xb2c207868509a2)))))))) (q (q (q (q (q (q (q (w 0x10ac0a481610972 0x13d4116853114ae 0x1c28a84290042 0x1cac177805e816f) (w 0xf7c23b80b70486 0x12e4165841f081e 0x14542148a5702c2 0x2de00384f50042)) (q (w 0xa4457c8a7d0c0d 0x143c56688410a42 0x4009874f02b6 0x25820a4c1330596) (w 0x19ec2d882ef10c2 0x1a1452b80b70e4e 0x10a425c82cb081e 0x1c28a84f502c2))) (q (q (w 0xc740a440b78042 0x340c26b843f02e6 0x18f40f6895b0cfe 0x8405b85191832) (w 0x109420f84f502c2 0x1e00385150852 0x4416850b111d 0x1c589801c8043)) (q (w 0x16cc1868416816f 0x1a1405b8407018e 0x294430e801d1392 0x14c400386470446) (w 0xf2c4af81f6816f 0x142c417414993c2 0x156449941579142 0x2c4c2038149082e)))) (q (q (q (w 0x8400e89c90d0a 0x2dc1118a510c3a 0x2b6205bc0070832 0x24a40adc0210d0a) (w 0x148421f86010f3e 0x88c4e480c70de2 0x716003801d14a2 0x24d40f8c2ef0041)) (q (w 0x71420b85590d0a 0x88c20c861d081e 0x2dc214840714a2 0x43205bc007003a) (w 0x12943318025024a 0xe143628cf51ae2 0x7164e4801d0002 0x15b40fac33f02ad))) (q (q (w 0xa44565822d83c6 0x155c33282e5153a 0x127c06e836b1322 0x148c30d84770946) (w 0x16cc0e284170d4e 0x88c34286470a62 0x103c64e84190042 0x744e48161080e)) (q (w 0x1a143628c28838b 0xa6e00e84071392 0x11dc24f8401150d 0x71414d852f0d4e) (w 0x1464589840f02c2 0x272405b8515193a 0x24d205bc007003a 0x11dc24f41c58c36))))) (q (q (q (q (w 0x16c4430815a861b 0x103c34286c50cf6 0x272428a8429080e 0x1c528801d016e) (w 0x19ec2d8808282b7 0x56c20b85590d0a 0x10a42038a5103e2 0x7405b8515081e)) (q (w 0x105c2ac81c5000e 0x1a1452881f102b6 0x14542148407081e 0x1af2041c007003a) (w 0x10a421280830536 0x7405b8515081e 0x11542474007800e 0x1c041c45d0a2a))) (q (q (w 0x56e17782ca816f 0x60c6818c1300ad 0xf5c25c418393ea 0x27d45898515081e) (w 0x71605b816513e6 0x17e207805f0561 0x5b214dca771491 0x12340b0416d8626)) (q (w 0x1454189c429083e 0x1c0e280b713ea 0x11744ad8032816f 0x60a019c0b7000e) (w 0x27d40f6895b1332 0xce00380b70066 0x278459583bf03ed 0x183c0f88a50816f)))) (q (q (q (w 0x27240b084530de2 0x7428a8429084a 0x30920c1c033000e 0x29442ac81830d0a) (w 0x114c37884170c1e 0x10a42128161080e 0x272400e8515081e 0xeea003c0070066)) (q (w 0x186c2bb85b30bb2 0x198c33283b5087e 0xc6452a8c8904a2 0xa14149800709ba) (w 0xa3432b403385ca 0x1ef437d892d059e 0x129404d80dd0f82 0x1a14548837f076a))) (q (q (w 0xe3c007800709ba 0x291a04dc2850c3a 0x1c27584ed03de 0x10fc67b81e48307) (w 0x1a1414783b50306 0x13b4142861d09ba 0x26c1c783bb000e 0x13ac274836909da)) (q (w 0x13744e34183800e 0x16cc00384ed050a 0x60c52a8c89076a 0xcc29882850526) (w 0x13ac2748369071e 0x219a019c00709da 0x132c2bb81838a5e 0x295464482510cca)))))) (q (q (q (q (q (w 0x13ac1b484ed0632 0xb94019800709d2 0x9bc00d81f8838b 0x17e42a983a714c6) (w 0x2eec32b41e58ae6 0x29fc37d87a7059e 0x219c29086010f3e 0x10fc26580dd03ca)) (q (w 0x1a141bf849f094a 0x2b420f6c4ed0002 0x127c61a826f8b62 0x9bc2d2428d8d0a) (w 0x1374342828d0996 0xda427682850c3a 0x9be00384eb09d2 0x2b2432a833f05f5))) (q (q (w 0x127c06e836b0f9a 0x13b443384cb0946 0x1ec437d8007001e 0x9bc1da85590cae) (w 0x1a140f683bb0a5e 0x13a42758369001e 0xa1430e81c50066 0x716149800709da)) (q (w 0x7bc29784cb10cd 0x29546448b3b0aee 0x13ac1b484ed038a 0xce019800709d2) (w 0x226444b82251125 0x29920e2c001112a 0x13a4275836906f2 0x21f2019c0070066)))) (q (q (q (w 0x2a3405f8251024a 0x200425180011aca 0x13a4275836909da 0x7b600384ef08ba) (w 0x199452a8319138d 0x2c8c05e887d024a 0x461a85b10b3a 0x2cfc14284a309ba)) (q (w 0x14b427784ed1002 0xda4488837f03da 0x117400384e909d6 0x2f6432b40bd8066) (w 0x246437d87a7059a 0xc642ac8be30eea 0x1132112c00f0d0a 0x1f4432f426f8c36))) (q (q (w 0x89452a8251051b 0x7b429080bd076a 0xa1425180dd09ba 0xeec1b58b3f09da) (w 0x13ac1b4891106fe 0xcc22e800709d2 0x7b66838368817b 0x13a42758033017a)) (q (w 0x14c404d4033800e 0x1484544409b8526 0x26c2a9886703ae 0x127c21f800f000e) (w 0x26e14982850c3a 0x14bc1478867071d 0x132c177809b0776 0x327424f80dd14aa))))) (q (q (q (q (w 0x3c14984dd131a 0x2d841da84ed050a 0x13ac1b4839b0742 0x278c019800709d2) (w 0xda2007c033000e 0x13ac019800f1696 0x1132007c00709d2 0xc944f984dd02b6)) (q (w 0xce007800709da 0x26ba04dc00f02b5 0x2cec1ce8b911912 0xda40198a5709da) (w 0x1c4f184e909d6 0x176a019c00f13ea 0x132c5a940bd8c36 0x291c296839d151a))) (q (q (w 0x13a427584ed1522 0x90c138829a82b7 0xdec1ce806b132a 0xf1c5c880430782) (w 0x27d44f182cb02b6 0x1c27484eb06d2 0x3c52b809b0066 0x2a3429086e4844b)) (q (w 0xdec20283a90996 0xda44fa89e309ba 0x16cc01984e909d6 0x3c4f982250972) (w 0xf12142c00709da 0x15c28b8a4903c6 0x27d4165836b06fa 0x1c27484eb06d2)))) (q (q (q (w 0x3c25c82430066 0x2a342658463080a 0x5942d982850a5a 0x278c27689f309d2) (w 0x295c01989f5000e 0xa1600782250972 0xa4e26e86850ce5 0x1c276800f13e6)) (q (w 0x118c58c84da8537 0x16c42d5805900ae 0x1e9c32b861b0536 0x15643b689191432) (w 0x14841b5824317c6 0x24c45c883c10f42 0x89425c8285078e 0x13a427584ed0d0a))) (q (q (w 0xcc4fa800713c6 0x15e0078a570136 0xaf40948215060d 0x15dc1d386650cbe) (w 0x26e28e800106f6 0x197c172861b15a1 0x27cc26e86850cca 0x3c003805709da)) (q (w 0x132c05e86108253 0x26c29684dd080a 0xe742ab89e30066 0x339425c85b30252) (w 0x13b44f9816513ea 0x13a4275836900ae 0x1fd2019c00f000e 0x15c0198b91073a))))))) (q (q (q (q (q (q (w 0x27d44f989e306d2 0x13b427584e9001e 0x2caa007c00709ba 0xce33789e107c6) (w 0x744e480070852 0xa3c20b4057801e 0x14c402b8407018e 0x88c52884dd0c8e)) (q (w 0x7466689e90832 0x2f600780071392 0xf8c1f689e11661 0x59619f856c8253) (w 0x1bec16787cd0459 0x3742d8866d0f82 0x128c0f884171662 0x4a41b484750292))) (q (q (w 0x272426e86850852 0x27a420c861d0042 0x3c00e8a51000e 0xd9c1f6838c844b) (w 0x8b6007801d000e 0x15b437d87cd03e9 0x7c432b8ac90f62 0xdac00780210d0a)) (q (w 0x11d4251849f01ba 0x14bc2ac822d06d2 0x106430e8149082e 0x101c528800713d2) (w 0x7466680bd044a 0x7d600782231392 0x1f32116c00f03e1 0x55c1168657128e)))) (q (q (q (w 0x105c2978c610ab2 0x127c37880dd0802 0x107c0b084750946 0x2f4112840703ea) (w 0x33344f484190c3a 0x744e480070d0a 0x3c1118a510042 0x7d61bc89e8817b)) (q (w 0x15c4f484fd19d5 0x3c00e89c9000e 0x7c4238864680af 0x1c4f48419001e) (w 0x744af80b7082e 0x294402b84071392 0x744e48ced001e 0x8b43c34057801e))) (q (q (w 0x185c2f282870f26 0x16cc20b852d0ab2 0x11ec06e84190de2 0x1a744ef840708a6) (w 0x103c289842902c2 0x1c342864700ae 0x2f45288021003a 0x15b202bc00f1392)) (q (w 0x2bdc045822583c6 0xdac1438d5f0812 0x127c30a85210b3a 0x114c23d89650946) (w 0x840948b3106d2 0x105c4af8a5103e2 0x2f402b80070292 0x8b600789c9003a))))) (q (q (q (q (w 0x2a34121ccf110cd 0x7ac56d428592ca 0x244c5f18cd50ce6 0x246450c892d122a) (w 0xd3c385870d0e1e 0x15641428521089a 0x52420b822d080e 0x8426e868503e2)) (q (w 0x15c4e480bd14a2 0x1c4f48419003a 0x257c20641eb801e 0x7ac1bc8d05163e) (w 0x3c00e89c9017a 0xb4411c822483d7 0x1dd42d886fb0b56 0x357c2ac8be31322))) (q (q (w 0x105c1b58401050e 0x1484295849f0c2a 0xa14229847b01ba 0x1a7455289df080e) (w 0x144c214842502c2 0x15c0f5840f083e 0x1c3428a51017a 0x3c010801d1392)) (q (w 0x55c132816480af 0x2a6c0658291058e 0x1dd43b6806b0dd6 0xdac1f1853f0812) (w 0x186c23d8c2f06d2 0x7401082e50cc6 0x32142ab82230a46 0x3c4f489c900ae)))) (q (q (q (w 0x1ac13240bd800e 0x3742518cf10812 0x1dd437586fb059e 0x7400381e30a82) (w 0x32e00789c90042 0x1c2c06e89191885 0xcfc0ab834f13fa 0x1a1405e80cb0ada)) (q (w 0x105c11185230042 0x27a464285570c8e 0x15c4af80b7000e 0x2f600789c9003a) (w 0x1ac21c82710ad9 0x2d4c20485f706d6 0x105c01083e307da 0x1c4f48bb10aae))) (q (q (w 0x272400e895f016e 0x259400340cb801e 0x3c558802082af 0x128c07b81b282cb) (w 0x108c045819b08c2 0x1f0437581650ada 0x1ac2d9861b0cda 0x32c20484070d4e)) (q (w 0x2f40ab836907c6 0x257c05b84170a5a 0x147400e84dd0d0a 0x10644e480571a56) (w 0x3c323800713d2 0xf8c1f685a4817b 0x16a2065c47b06d2 0xf8c1f684090dde)))))) (q (q (q (q (q (w 0x3741b58ac882af 0xda423a84a3093e 0x32c33182e502ae 0x257c28e80210ada) (w 0x2f40a4852f082e 0x15c6428557003a 0x1c00789e91392 0xfb43e585f682af)) (q (w 0x9ec64d416587c6 0x240d98307010a 0x198c092810d0076 0xda423a847b0946) (w 0x32142be815702ca 0x1c4f4851d0002 0x7405e895f1a56 0xee00789c900ae))) (q (q (w 0x2161f183ed0e2d 0xdac172828715ed 0x127c33186150a42 0xda4229847b12ca) (w 0x1c2b681e3010a 0x105c4af851d0042 0x272400e80570292 0x55e05e803b001e)) (q (w 0x128c3318ce90c29 0xcfc1b4845308f6 0x401d815702ca 0x7402b80bd000e) (w 0x358a01dc00f1392 0x128c0f1817d01ba 0x249c304856d0362 0x10242d585a504e6)))) (q (q (q (w 0xda465783e307da 0x105c01d86a708f6 0x27a405e814912be 0x8400e80070d0a) (w 0x15c00789c90a3a 0x4944b587aa8043 0x257c086403b835a 0x33346828b1f0076)) (q (w 0x1c000851d0042 0x3c4e48057003a 0x11ec37886a68043 0x10940b080bd88ea) (w 0x7402b80210852 0x1e003800f1392 0x2a8c444400f8326 0x40438893003b))) (q (q (w 0x21ba010c06b000e 0x1dc0008893003a 0x444587d910de 0x253a00ec0070352) (w 0x1dc283405792f2 0x1fac44288ad120e 0x21e465890f1202 0x55e4858ae71159)) (q (w 0x1fdc0b2c4150bad 0x222c44b88910fb2 0x1c0d48001112a 0x23dc57388a48337) (w 0x7c61a3869683d7 0x21da111c34701dd 0x1a142f5867303aa 0x1bd455e871083ab))))) (q (q (q (q (w 0x1a144a7834f0db2 0x8b628488e2844b 0x8e61af84ad0b66 0xa3e34284331161) (w 0xc2a116c22d1189 0xa6e003800117f6 0x6a44a786e30449 0x18843b042c7800e)) (q (w 0x159432c861f0bd6 0x30944968a670ace 0x258420a870f0e22 0x22ec47887ed119a) (w 0xb1c486890310d6 0x1c0d4868500ae 0x149461f88fe80af 0xb84366873f0b66))) (q (q (w 0x14d4328855910ae 0x18743f485e48597 0xb4634286570dc6 0x33a165c8b70595) (w 0x1f4c40e8961082a 0x33e40f8825102a 0x145218cc18f09a9 0x1c1437a431d9652)) (q (w 0x89417086510db2 0x128a112c0070352 0x237a18cc0070632 0x14ac679428b8516) (w 0xd5c32582af064b 0x11e42ac82a7019a 0x19ac45a88590cae 0x2d7434284e109c6)))) (q (q (q (w 0x16141ab437d85c6 0x162c1038cd503ae 0x1d9c100802f0376 0x1c5425a87a308b6) (w 0x22c442884790cb6 0x45b182ef0d0a 0xd7c2d98537125a 0x18ac31485fd0472)) (q (w 0x216423c41bb96ba 0x6ec2848705116a 0xd7c5ae86290c56 0xe0c2c884c68377) (w 0x227404f846f1572 0x113429c88bf118a 0x19cc35c870b1396 0x1a145d6870d1432))) (q (q (w 0x4f434a409f82de 0x9dc2f182a10272 0x81c0ec81dd01de 0x22842dd81c7005e) (w 0x27c284885911c6 0x45b188570dbe 0x113429c870f051e 0x1c3450c86730472)) (q (w 0x12c0b78685175a 0x2cc42fb83410aea 0x133418484830be6 0x18ac314861d0352) (w 0x16e411c85b101a6 0x1c3450c8673045a 0x5f425a8685175a 0x11343288007034e))))))))) (q (q (q (q (q (q (q (q (w 0x137408d82e31a56 0x2d8c177851d0a2a 0x157c18e8b5d0002 0x286433985b10472) (w 0xbbc3428bad0e1a 0xb8c5ae800116c6 0x145426e831d0236 0x27e069844c805f)) (q (w 0x16c46268b310375 0x246450c8a670ce6 0x1c2c386870f0e22 0x2eb4226817d099a) (w 0x1a1428e81a70352 0x45b182ef000e 0xb8c28a84dd16ba 0x27c017831d0236))) (q (q (w 0x46c171851509ba 0xc745b18b5d05de 0x115c5d3402f8002 0x1b4024413986ce) (w 0x14345ba8007034e 0xbc18e8b6a8093 0x1b4430d8324805f 0x3ac258894f1aae)) (q (w 0x143400381a70ff6 0x3ac6ab406d85de 0x77628688cc83b3 0x261c40d849711e5) (w 0x3740f184a511ea 0x81e24182cd1312 0x2252147c6850ce1 0x223c4498811092e)))) (q (q (q (w 0x186c3098287040e 0x1c344fc8a19051e 0x14b407783530e16 0xf8c01989e1165a) (w 0x69426e802f0d0a 0x400381a70616 0xa3e2968964840f 0x81c59582a18a0a)) (q (w 0x81e0178007034a 0xc960e081cd0d59 0xee2103c2070a39 0x221c0f181f301ba) (w 0x25844f08b2d11f6 0x1c000889905de 0xf8c37882a08707 0x2424694838319e2))) (q (q (w 0x81e01782070066 0x40d3830b1759 0x24a428e82a1800e 0xcc48382e90f82) (w 0xbc103890f1202 0x1a103c9e909ba 0x81c28a4383868e 0x23fc24b88e6840f)) (q (w 0x113409a861d12f2 0x24640f38540826b 0x1e34291870b0006 0x1fb448488fb12c2) (w 0x243447888991206 0xcc0be80c7026a 0x14c424183f309ba 0x69c18581a9034a))))) (q (q (q (q (w 0xbc28a8001000e 0x1452001c51d040e 0x2adc24b89070066 0x1c0d281a71046) (w 0x444b88e9005e 0x79e0018901121e 0x34a448384271045 0x24040f3851b0066)) (q (w 0xbc00188e9121e 0x40c67340038236 0x4d20f3c0070067 0x207c48488e509c2) (w 0xc960e18324840f 0x7040e689e90d59 0x14544af81e70386 0x736003802f04d2))) (q (q (w 0x14741c6c1970945 0x11343f6438f800e 0x11d41c743b58dea 0x1454017812906d2) (w 0x1454121838e8253 0x4a408d81490a5e 0xe0178003039a 0x6f2017c1e70649)) (q (w 0x1f3a081c0070206 0xc7400141298396 0x5261a080128007 0x1c0008003005a) (w 0x1a001c5151652 0x400981bd8682 0x1352121c02d039b 0x5546b0431d801e)))) (q (q (q (w 0x1c0008457171e 0xdfc0cb84a4864b 0x2c444e43b7800e 0xdac03b88b110a2) (w 0x65c34b84a514ee 0x45b18341068e 0x1c0d484cd16d6 0x232428488e68163)) (q (w 0xeee05883568773 0x2fec28e8b65076e 0xc5b5829b000e 0x2d423783168537) (w 0x65458f43bf844e 0xde428e81958816 0x52400180070536 0xa6e01680070002))) (q (q (w 0x225c4428b250f29 0x10544ea43c18002 0x23d447d88f3078b 0x19c2203c8c30fc6) (w 0x2332206c90912f2 0x10342ac85ed0e0a 0x1c343888a1914ce 0x361220bc68506a6)) (q (w 0x108e0038419832e 0xb141da845f082d 0x101c04381fd0946 0xd1c0c981970332) (w 0xc2c0d483630682 0x14b40008007034e 0xc243a084231762 0x13740008007034e)))))) (q (q (q (q (q (w 0xc14d8515076e 0x23ec16a88f6810f 0x1dc53b41fd91f2 0xa4c44c88cd110e) (w 0x1c0d48001076a 0x271c487429389ba 0x1c3450c81fd0526 0x14bc2d285b106a6)) (q (w 0x65c2518b390996 0xc2c3a08685068e 0x13740008007034e 0x21c0018515076e) (w 0x5944bc40878536 0x70c09441658db2 0x21e043851c8253 0x3ac0f98a911185))) (q (q (w 0x745b9850d0092 0x41a083470026 0x21c22c8003000e 0x7600381a702fa) (w 0x12c4466813b0abd 0x41a080130a1a 0x84401b4049800e 0x116209dc5f9074e)) (q (w 0x21c000830b0092 0x1c0d3817d09ba 0x1434036888a8093 0x1245ba83410026) (w 0x21c00384590002 0x77446e401d803a 0x741a081208093 0x205200ec087000e)))) (q (q (q (w 0x1452043c8170a1a 0x7614d8741003a 0x2322090c54b0e19 0x14720eec8d90a1a) (w 0x654003401d803a 0x1474001801d06f2 0x740ad829a832b 0x118c0e4415b8006)) (q (w 0x6442e584db0502 0xdec1ce8c35132a 0x2e440218269165a 0xa6c0d48365078e) (w 0xc003801d0f8e 0x664205415b82b6 0xc003837b03e7 0x132c48b41fd803a))) (q (q (w 0xd940038a8d0332 0x3ac009421189da 0x414389851aae 0x7f429682108527) (w 0x84614d801d0006 0x304c0c88d1d0385 0xf1c021893104d2 0x740018363000e)) (q (w 0x13b40ad82110536 0x44484415b8536 0x1452008c8dd11f6 0x664109415b82b6) (w 0x13b400e8003000e 0x1f5c08c40038536 0x187441c8979125a 0x1a141a7844d0e1e))))) (q (q (q (q (w 0x400381a70616 0x10e0cc80428233 0x1c0d381190021 0x241c09082a08023) (w 0xc008890f1202 0x13b40be81fd0086 0x65400e829b09ba 0x14540ad8007034e)) (q (w 0x313411c40038a3a 0x19cc1dd85b117de 0x1a141a7870d1432 0xbb426e844d0c36) (w 0x45b181a716ca 0xc1718515000e 0x11346398a2c8023 0x143444582ed1ade))) (q (q (w 0x2ce4024801316e6 0x13ac274817d06d2 0xd040d3800109ba 0x14540038197068e) (w 0xc2008c0110006 0x7608e811f019a 0x4446850d1115 0x1fec28687fc8063)) (q (w 0x198c3a586168233 0x1c2208ec63308a6 0x1ac04480211aa6 0x3034596840901de) (w 0x1eac000811d0a0a 0x1c0d3817d034a 0x257c05b852d03ce 0x331a010c0030022)))) (q (q (q (w 0x70c0cb8c7b1642 0x8413483830252 0x44003895f037a 0xe1c638402183ce) (w 0x840a440b7800e 0x145401680070002 0x13a427581ec8043 0xb942268898823b)) (q (w 0x184433282930c36 0xf24265839d0c32 0x26c48b840b0a5a 0x459481990552) (w 0x13a427584dd0086 0xc00381a702fa 0x460088021023a 0x198c5ca86a50c25))) (q (q (w 0x224c04a88948043 0x422682e505da 0x4600885148087 0x197c5b5842313d1) (w 0xc28a863109da 0x167420240958022 0x27a404d839d0a5a 0x197c6c580210cfa)) (q (w 0x18c40008007034e 0x145404a80110006 0x11d41b58c2e8023 0xd5c16f85230a7e) (w 0xee41168239190e 0x2dac642855705c6 0x1eb42a384a4812b 0xd041a3819706ae))))))) (q (q (q (q (q (q (w 0x2d8c1768b6b0162 0x1c0d3817d0002 0xc1c2d881d3012a 0x28643318b950ce6) (w 0x1c2c386861b1232 0x1eac6428bad089a 0x69426e868505c6 0x5f40008b6305da)) (q (w 0xeea04ac007034e 0xbb404a89e918ca 0x5f40008b6316d6 0x2ca204ac007034e) (w 0x2542768c850832 0x1c14454409b800e 0x225208ec7db113a 0x47e44587d90e0a))) (q (q (w 0x22f422d81df1add 0x19cc45888511186 0x1c3438a8a19082a 0xd3c5ba86230c4a) (w 0xe4c6448577089a 0xc40ee8b2905da 0x155c04d8b710092 0x13740d48685190a)) (q (w 0x13b400381a702fa 0x2560088003012a 0x14340758d591139 0x26e01880010026) (w 0x25428a41218682 0xe3c6788b42812b 0x440038095199a 0xb400380010292)))) (q (q (q (w 0x61e0f1818682b7 0x3214594839d03e5 0x56c27680070022 0x22ba001c003012a) (w 0x4645388a905d2 0xe28e80030a29 0x106c6ab8bd701a5 0x2e142518b6501ba)) (q (w 0xda4171847508f6 0x2d8c5b5800713d2 0xc1f384dd0002 0x35cc59a409596ba) (w 0xd7c2c7822706ae 0x2dac4c680dd086a 0x45b182f30006 0x30e414f8b6503e2))) (q (q (w 0x1c04a839b037a 0x2d74001822d16d6 0x13e0278002812b 0x8e42f2854b0f15) (w 0x197c5f7855706be 0xb8c23a847b05be 0x103c34289e906d2 0xc1f384dd045a)) (q (w 0x19b20adcb6b012a 0x18c417182391a9a 0x289432f82e50c36 0x56c21a8c630742) (w 0xc34284dd012a 0x2d24251409596d6 0xd0414f415b88a6 0x17e02f80028323))))) (q (q (q (q (w 0x1a5a0cacc6f000d 0xd041a3829f077e 0x13344b0870b1296 0xbcc34281a50352) (w 0x1464003800116c6 0x70e116809516ba 0x2d940efc1a70a31 0x70e04a80070386)) (q (w 0x15820f6c1df000d 0x1a7c385874314fe 0x4f41a788b510b2 0x2b9c06f80e70282) (w 0xb434282911ab2 0x211c22982de83e7 0x1904183866483fb 0x8465f781810ae2))) (q (q (w 0xd5c29181f30321 0x7f429883b90422 0x17c1af8b6108d6 0x6940b7822d0006) (w 0x2d94003851905da 0x2dac04a81c303da 0x23a0c8c00116c6 0x1a0a109c6311b16)) (q (w 0x2d8431e8d8b1802 0x60211cc0030002 0x289c18382130a62 0x155c332843d07d2) (w 0xc20781a9184a 0xd7c5b18b6505da 0x1a140c882e30472 0x2540e1851903da)))) (q (q (q (w 0xb7a149c001000e 0x186c1498357077a 0x1c2c2ab8a7f0cbe 0x8e41af8961184a) (w 0x64417182130772 0x70c0f68b6505da 0x2dac001840f0d0a 0x2540008b63045a)) (q (w 0x84c02f82e28323 0x28940f68c6305ca 0x64421a835f0386 0x45b5822d012a) (w 0x33c42cc40958006 0xe1437881f71712 0x2dc2898425000e 0x25940b041918006))) (q (q (w 0x6460c8852d0006 0x2520e1c04f11e5 0x81c48341918322 0x7de00180950852) (w 0x1e3402f81351201 0x1a1418581f7184a 0x254214840f0002 0x31c694810f0006)) (q (w 0x109421481910a62 0x4d604a800309ba 0x5f45c2847502c1 0x2540018007026a) (w 0x254001851313be 0x6462278002826b 0x1e3402f81c31201 0xc2078685184a)))))) (q (q (q (q (q (w 0x70e000810f0616 0x1c103cb490d39 0x25409a822d8006 0x6940e181f68527) (w 0x4087830b000e 0x14c406381350a32 0xc04a84290526 0x201455b8496821f)) (q (w 0x202c3ff88030fee 0x40d281a70fde 0xc04a8429000e 0x43e09a810f0a32) (w 0x7ca0fbc3130005 0x207c45481f38a46 0x241444a88fd11ea 0xc04a84290002))) (q (q (w 0x7aa149c007034a 0x238440d88a50282 0x22b20f5c007034a 0x1564480882303e6) (w 0xa4c00381a50fae 0x103c3428c2503d6 0x22420f9c2930006 0xa4c0f98897009e)) (q (w 0x50457341f38002 0x1ffc3fb88070fde 0x11ac0de81f30ff2 0x10a40fb8531018e) (w 0x43c0f6830b012a 0x1c0d28001026a 0x25400181610006 0x31e12181350a32)))) (q (q (q (w 0x16d436f828b038d 0x1a9a087c5eb0b6e 0xbb4226861b183e 0x69c40f880509c2) (w 0x22542128513034a 0x1c00184290002 0x4d460c8a3a826b 0x146420f83f311ca)) (q (w 0x10a42128161017a 0x4d606380950006 0x14c436287290a99 0x103c34283850322) (w 0x4d406380950006 0x23ec21388f2838f 0x14640d288e11036 0x10a42128161017a))) (q (q (w 0x1c06380950006 0x2f9a0f9c1c7026a 0x90e001840f0d0a 0x358c0f183471959) (w 0xa2e00386851016 0x238c40e84e10085 0x7b414582431006 0x1c05e8519034a)) (q (w 0x128c06e861b026a 0x10940e386a708ee 0x25406381610852 0x19340e281f30006) (w 0xc04a80c70852 0x10a40b081c71992 0x10e0638003012a 0x1c0d28d290a31))))) (q (q (q (q (w 0x233a09ac003084a 0x10a45c388d5084e 0x25409a88170006 0x306209ac043005a) (w 0x10c09a88dd13d2 0x107c2148425018e 0x10e001802d012a 0x2565b08451091d)) (q (w 0x31e02180030a26 0x144c22e8163005d 0x1ba09ac0430006 0xd5405280df01ce) (w 0x1de42b58203040a 0x195c27286df0e42 0x25e420684b50966 0x286449686b100ae))) (q (q (w 0xa84386870f0e22 0x22e4477881f100a 0x231c44a890710c6 0x6942078685018e) (w 0x400381a70616 0xc0ca81350a76 0x1bc04a87e680df 0x10c00185130352)) (q (w 0x26d409a406f800e 0x10d42e440a58086 0x139458440c78006 0x12d4259844d0e16) (w 0x15c4bc82a10a46 0x207c402890511ea 0x31c48388b911de 0x120c02184b700de)))) (q (q (q (w 0x1c0d3830b034a 0x23f2037c0a50002 0xc289806f012a 0x2ca4247406f8086) (w 0x10c0018b4b08ba 0x10d45948518812b 0x345428c40a58006 0x225448382ef12f2)) (q (w 0x10c04a8001014a 0x114418c406f80de 0x10d45b080a51652 0x10c001806f1212) (w 0x31e1eb88fe80df 0x16fc2d984e30595 0xb1c11282d50aca 0x33c02184b705a2))) (q (q (w 0x178400381a9034a 0x33c1218900819f 0x29fc001840f018e 0x24b43868a190e16) (w 0xa843888a670e1e 0x1c0d380010616 0x23fa067c06f0906 0xc2c02f413580be)) (q (w 0x187448041638002 0xc2c09a844d00be 0x1374594839b1872 0x10c00180070002) (w 0x33c28c809500de 0x2c0c0e140cf812a 0x30e406e817d06aa 0x2ca41d0839b131a)))))))) (q (q (q (w 0x22640218003000e 0x194408741c58002 0x1c446128a670ace 0x258425a84b30e1a) (w 0x69c412880b00ae 0x103c0038685034a 0x21ac48185e10006 0xbbc48688f11176)) (q (w 0x146202bc0011132 0x243c02b8531038a 0x15e0378095019e 0x123c22e845100a9) (w 0x10c001805709da 0x15e4f1800280ab 0x109420f846706d1 0x10c02bc0570006))) (q (q (w 0x2d2c64e405580aa 0x1be00184ed1652 0x303421e821106d1 0xb7c251818f09a6) (w 0x7b402b80030002 0x1c03785190352 0x1c13e871a812b 0x32bc0ca836908be)) (w 0x327404a845116c2 0x1bc04185310006 0x67c0550086 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1499231),(1,1704031),(3,1294431),(5,98967590600843),(6,98967590600851),(7,10805796959),(8,114857251103395487123472442),(9,117660227911766),(14,25577393810344079191474197003519500690074068238353),(16,9187577560622265974936),(19,118210789040295),(20,128106460790951),(22,14630510679),(23,76171477315275114157228127),(24,117661569376310),(25,133605092483219),(29,616567589962103741432240218263),(30,14362820694),(31,14765203601),(32,129206173704365),(33,15705260127),(35,113813010899089),(36,1135024767666978911),(37,138551150198940),(38,1121524415823773900),(39,544997684231790617),(40,990912328840241299),(42,136355147079775),(43,120410953343071),(44,114363102224523),(47,563012083009708088),(49,596749970715936040035852312712),(50,2821383227403651632271058591972326056456749195),(54,41210997076760163500166510074009411639),(55,1121517817948725343),(56,1121528812594897041),(62,10551947481162623344671),(64,16980181152),(65,1094503367077224663),(66,40047760286509817958410237625177981062),(67,963883580424708124),(71,1139547611231649980),(74,75263971185738512831414367),(76,927837191354318991),(77,7896134307333226094617),(79,5111766448993292861459897107841080),(80,1049465171377447046),(82,132505849299039),(85,9298212957725321977899),(87,16980517024),(88,65894057952691829588033561),(90,576504186167181329),(91,118211392626783),(94,75264487703579776154984648),(97,34760011924705551143452694),(99,8929278042715355750480),(101,1103511116490449096),(103,1135035763387138143),(104,1121528814205796553),(105,76171255841751290015031391),(108,990912328437588107),(118,132505043984537),(119,133604085973038),(120,11142297334716589006865),(126,1080981022584717456),(129,968387733029544031),(140,963883580156272664),(141,16980246728),(142,111230030769545052141977658),(143,111230030769542853118722102),(144,7896134292489819119641),(145,918844286824349742),(148,9298240006262598221958),(150,9335174031210683580598),(154,73148645725924194308055096),(156,8966171583096624423118),(157,596757224307841808043638653062),(161,8966099522201434030248),(164,117659959287894),(167,990912328102273181),(171,614091406360364581020833865754),(172,990912328303599755),(173,1094495670160236703),(174,981871590655615111),(175,981886983952629915),(176,14228791503),(177,9150269676430358831199),(178,41875590804622416702044246613057282065),(180,1139537714150498503),(182,7896026205551489114135),(183,981897978934190108),(184,11677712430),(187,121508115734677),(190,121506236194840),(192,136904701657257),(193,76171255940846432051503306),(194,282270278373146871828672757766),(195,576517380843626538),(200,1094501717474140255),(202,127008022519903),(205,614090803521155598050967412790),(213,10537345169),(219,163425616307353245215308726278),(220,3209985700644520189978),(221,2580997893814520935357605160380679603228184595790051876881),(222,1531999),(223,94018043199622),(224,98416089710726),(225,76171477274750962170060825),(228,92918531571846),(229,95117554827398),(230,14362075222),(234,63145794266321769899008106521732833309),(236,427889797047402521),(237,2089335797133173826439968242941962),(238,1089988771393192031),(239,14765252761),(242,8892371089404626256054),(243,133605092384863),(244,990912328638931103),(245,4908912642395095600450019858513975),(246,14765203551),(247,1049465171444646094),(248,981897979135516718),(250,1139532216189706439),(251,1139544312092680287),(252,819750800968704134),(253,1035929631336022183),(254,75264598474116210959696072),(255,94016834494502),(259,8966108529952391028895),(260,453133812519817181160886452248),(262,1094495670428688586),(265,9335174031209676587160),(271,1121529913113469112),(272,8634058125027780444298),(273,133604085850158),(276,927828394320977935),(277,32342381650910976496230442),(278,1094495670160187487),(279,10994736881380184383498),(283,71032730812578761746538634),(284,9335174030110164713567),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(289,68727060914271),(292,136902688170168),(296,1121514518809747640),(298,1139547611097538781),(300,138554573168781),(301,114906549256287),(307,4722789847075960176654),(308,1058460275534192779),(310,7674777890848593273003),(311,134698563764280),(318,990912328303370379),(321,131953275027600),(322,623996742166846378499186073800),(326,1121523862980239452),(327,1094503367748329685),(330,9187573052623585460403),(331,12281397278),(334,1099011913835569335),(335,981897980947456058),(337,2621565),(338,1089973376620322962),(342,12765561280205473407007),(343,15385107005820423782420),(344,1657393389933256784),(345,7600896314764337471503),(346,1121528814205788361),(347,139102986346675),(356,1612413468148555846),(367,1035946125889749192),(368,563013732344258616),(369,1135026966690234463),(371,132506722099376),(373,14765252765),(376,104576031414278396255133725),(378,12765709898993713274909),(379,63144820480378256494269480944506781730),(381,113261375897646),(388,136351858475160),(389,136351656902713),(390,134704604553414),(392,7505387856700126030729720984199195),(394,98967590625448),(396,8117553798962191016031),(397,8707921672962785788108),(398,990912328638931039),(399,1288072926217846801),(401,139104932503705),(402,8966135553749446443103),(403,104576695564619044209549341),(409,1139543212648169648),(412,1288079525166702606),(413,1657391190910009447),(427,1035947774887903327),(429,247616723276773655335487995922),(431,1080983771161690207),(432,14499591248083033849922),(442,76473745663672971553325268),(443,12027736550504451858438),(446,20942716451134872565220654855433658093051817876532182615564313),(449,1433695),(453,1396198901371297842),(454,118211594166431),(456,129207314784410),(458,4722830405312002252814),(460,8855274911783164182555),(466,62871780364736984255660168),(475,1040449724912771167),(476,1089990970416447583),(480,74961887102073227461459990),(481,623994927855626567801660702776),(482,4612194984015327518737),(489,599233709292125307270466224332),(491,68727060914256),(492,134700644655253),(493,72544035363765327065907254),(495,9335151511563212128460),(498,614091105900292572028834799814),(503,12322888959833724805134),(504,539785383180780344019406774319),(506,8855419025868774957083),(507,9150404802562128330782),(513,3209985700644520189966),(520,32342160285471891861512206),(521,34156102417216046910119953),(524,1049456924167512223),(525,563016481660174361),(526,14610325754071552163856),(528,132505379938511),(534,492728548786953075409384194062),(548,57491443542417847953778846112267059206),(549,35063091929836598069747738),(556,1117010369157464159),(562,136905372541104),(566,806214708352213018),(567,8043708243427744768027),(569,9298140914430573641883),(575,136905372786872),(578,16913399937),(580,837768498281513018),(582,9335147007963584700620),(583,8634067138824709480654),(590,8966086009755096244363),(592,9150639005139001606187),(595,11843233084270147420234),(596,1711436585461456925),(598,8855491110951476633678),(605,1121530463943016629),(606,1117005969499996217),(607,1080962878159519856),(614,981897978128883728),(620,2170475350252355925755882562535503),(633,1058466323251216591),(635,1139531116342124698),(641,1139547609218121885),(648,21468258678392555705179336211502755909701766414391),(658,194620672491619),(659,111834677736913307106238519),(660,1288079525166702614),(662,15705358563),(663,16242229475),(664,16242262243),(676,9335174030106943537182),(679,539769061058762446553242501160),(686,1099011915513651410),(689,73450582451812417672675496),(692,495226796502223161188336926854),(695,7302553858654636807934968194465862),(700,5801279225698446278381651045605423),(705,68723436503066),(708,139104597278893),(713,108202808927172076109348907),(720,4722848418613416312911),(721,7626800101776549144912080545464376),(726,1062978719843696715),(734,1139544310817661106),(737,9335169526511208620205),(738,277331515939597768003812868140),(742,626470808782878213465190285513),(744,34760011924706101771681818),(747,4464621029226829185049),(750,76471531802146809119441040),(755,10551947481161817907229),(756,132506722140336),(762,16175038676),(767,12322906976431257542726),(769,708177872398634426966338822175),(773,134705611301043),(774,940910601039015841513018720334),(775,9187573055373639852232),(790,1139544311555875029),(791,76473450479738993235148974),(796,1080994218401956011),(797,128657693171867),(819,614091710621479308325842731142),(827,9187577528733475963032),(835,28992077918),(843,981897980142149678),(844,136904701452472),(845,539804123670901261113053405206),(846,1094492920978464918),(847,15089733908562725388294),(848,15089887040847405711394),(849,299616552599009877521965965362),(850,833265998635532440),(851,1121530463741853896),(852,3357519111490426347534),(853,3547451),(855,130306960687304),(856,3481873),(857,3547409),(858,3449113),(859,1288077324264357913),(861,3547421),(867,3547423),(869,1058470170803527819),(870,3187043),(871,837756402579759239),(872,74961887246206008931639383),(873,8120942647),(874,3219755),(875,14647165200672710262850),(877,86744375574962615928217629),(878,4722875446808451604497),(879,14942313105852063088706),(883,3468199578131706888206),(884,1085495067773624465),(885,3547439),(888,127008023134415),(889,8486466158589753508040),(893,3547447),(894,114856808282398597606768730),(895,2596457948433337590067969590444111),(896,9150512881256066572303),(898,1657386792259280913),(905,19261292600),(906,62129387069520),(908,2028448957264014187361744988487686),(909,1080944184179867760),(911,3394610777814538117142),(912,15052993570294320398402),(914,21475762232),(918,12765628834750780792858),(919,3383631),(922,1085489020191482032),(923,136905573720217),(925,1135026967093182620),(926,4722776353870404902929),(927,3187027),(931,9297996746458153828408),(933,837771247731761298),(937,2842945),(938,73450914556265487358607560),(941,3514715),(945,11437373169657520209951),(946,9297861642867312123931),(949,1139547611231781052),(951,708177872841365309530366246959),(957,2028466291749516073564784185065478),(960,35063092006408789468790858),(961,264948790558054204299589271594),(962,262474119589653374185372729350),(963,1950089428668399638),(966,9298276032309361516649),(967,8634040080387332194393),(968,9003105606939157643476),(971,35063091988392191936053318),(972,1085497268072218825),(976,76171292834334579537576138),(980,601692661014597149105536589850),(981,1135028616763613340),(983,1941709),(986,1414180314733232157),(988,73450951463264431780536494),(989,837771247530205330),(994,131955691208861),(998,11437499272096421175318),(1018,136904767938652),(1040,8966153568148090634440),(1044,5132063720829809803317181830267030),(1050,6272586617478584557643),(1059,1121529914053157077),(1060,13355924648408021327914),(1063,837749804301860922),(1065,927821796849270862),(1067,14315123807345938333762),(1070,1135026966354985116),(1074,968388829588406417),(1075,9298240006267967611082),(1076,1040449725651370188),(1078,1135006073687965820),(1080,287236849347507371761057022026),(1081,13651113095330339184727),(1086,7933045807683017572498),(1128,1661871695289597969),(1161,196819561537603),(1162,196819561537571),(1164,3383655),(1165,3383583),(1167,1364621477110136854),(1168,139104530301141),(1169,4722789871266356781078),(1170,2028466290842674116885172300431366),(1172,3547457),(1173,29059186744),(1174,3449209),(1175,120410953146515),(1176,76171182131347190535807180),(1179,1094503917638443206),(1180,3383599),(1182,29059162168),(1183,23287824478),(1184,576512431430483982),(1185,27717009502),(1186,25301090398),(1188,2028466291749516060052333485178886),(1189,3383611),(1192,3481959),(1193,10551947485560401289245),(1196,124806650757288),(1199,118211460325511),(1200,21475614776),(1201,1139547611231781084),(1202,133605831188693),(1205,139104933011640),(1206,1048670),(1209,1135041812513841332),(1210,3468199575932683599886),(1212,9298249016208954138736),(1213,28186771512),(1214,118210788794503),(1215,8855486620551492485288),(1217,851282596570955932),(1220,1396182408629731366),(1221,10552217705387944960031),(1222,118211527385238),(1226,72846340956976084891861126),(1229,8590704696),(1230,2951834874649078087697),(1231,139104596893867),(1235,30790016876566),(1236,14228791441),(1237,1139547611231568050),(1238,16174932128),(1242,133605361377415),(1243,3481935),(1244,70371898605582),(1245,138549069357086),(1246,16174882976),(1247,3514703),(1249,2621625),(1250,3449143),(1253,3383643),(1254,28413151371721600143802394),(1255,3416379),(1256,2580767),(1257,3121499),(1258,563012083009683536),(1259,1134987379708313724),(1260,75264561531091216351428796),(1261,116562259992780),(1262,139103053684943),(1263,16980238496),(1265,121510733422799),(1266,28186771550),(1268,16980353224),(1271,3481903),(1276,3383607),(1278,4243179011357148635158),(1279,94909679945352030904270907),(1280,1292563883072208918),(1281,3449175),(1282,2810143),(1284,14765686991),(1286,133605831123152),(1287,13318846477486608433158),(1291,1139531116342476954),(1292,3416445),(1293,3514655),(1298,136903225057464),(1300,3416411),(1301,1121521114201645228),(1302,8486430115490425069607),(1303,136350046101534),(1305,1139547611366039785),(1306,139104932995256),(1307,9298280537558256320614),(1308,136353804197974),(1309,1135022013384884302),(1310,139104933011688),(1311,2744607),(1312,1024094),(1314,7932928698149116207240),(1317,62871780463815627174445190),(1324,4722789852023024173070),(1325,1544798451580813394),(1327,981870484633411611),(1328,118211795402899),(1331,3481969),(1333,563016481593032760),(1334,2810159),(1335,1135039063399211180),(1338,1414189110826229786),(1341,3449203),(1343,3383667),(1344,833263249520951440),(1346,86446239585475346231975950),(1350,9298276039463033012434),(1352,1135039612953878729),(1356,32342160285471893740576790),(1357,3416435),(1359,576517380843626510),(1360,34760565381055563587575855),(1364,13651153631026661179442),(1365,8633913959255793655859),(1366,427872203720302614),(1369,139104060244156),(1371,136349642858551),(1375,11437445227251558113302),(1376,76171514199766512380248265),(1377,963870386016215063),(1380,31435871654542306642878486),(1383,1058466322848465038),(1387,309521584070567438007828676663),(1390,1139543212648317098),(1393,427874403951722522),(1395,4243179011357148635162),(1396,1139544862318485724),(1398,1121529911972372658),(1400,7505387898412236316570225952514146),(1401,3481963),(1402,3984978645767281827866),(1404,1414193508872806426),(1405,3416427),(1407,1657454963591094352),(1409,1044962122311188519),(1414,599232500292500700848365093064),(1416,14698537120),(1417,16175038671),(1418,316944992291134308760793899037),(1421,711654509138894875),(1424,968387733030002838),(1426,9150620988537844391975),(1427,3449191),(1428,14832853192),(1430,936862535503962271),(1431,1085485721589465289),(1432,9150670557827942711496),(1433,990910129750237334),(1435,8634058125577939419334),(1436,133605361377430),(1437,1135044011537268948),(1442,113643749955257344492765209),(1443,833265998702715032),(1444,14765252759),(1445,1094495120404390089),(1446,9187577560622870356153),(1449,132505044336838),(1452,76171477315273469722001586),(1454,1117012568180719711),(1456,16174973137),(1457,981897980679020598),(1458,981897978665754648),(1459,8539496120686536751460354921783334),(1460,1679520),(1461,119861130412127),(1462,16980336800),(1463,1053959974374162527),(1464,963883579619401744),(1465,963883581632667694),(1466,1080981572138434655),(1473,13355960682703672369226),(1474,118211594150041),(1477,11437373169657520111647),(1481,139104597270716),(1482,16712106153),(1483,1094498968359362743),(1484,2842911),(1486,38689094629935189986861085),(1489,127007620407462),(1491,8634067138824709456076),(1492,9187311814154826997899),(1493,66528238829593),(1494,21475860536),(1495,10551960991960700018710),(1496,9298244509318241820880),(1497,4722789851473268391961),(1499,109413823348873),(1500,1121528813870252208),(1501,127006881423399),(1502,10551947485558790660121),(1503,28455207006),(1505,76171514199766513923891408),(1506,175930451370009),(1508,16644964481),(1510,10551960980964509982742),(1512,27918336094),(1513,12766097270135124099163),(1517,139104597409992),(1519,576529479364337756),(1520,38689094571369149954703377),(1522,70376865120311),(1524,120960977158227),(1525,118211594313875),(1527,136905574195431),(1528,136904768659667),(1529,25569525854),(1530,4722929496601989464156),(1532,8671005660219757420744),(1533,13959946393),(1536,1121530463809020113),(1539,3514711),(1542,1679563),(1544,14430126215),(1545,114363102478471),(1546,8560329705974331457736),(1548,76473745650166570851860680),(1549,120960977616923),(1550,1121529911972389045),(1552,120960976576587),(1554,576522881690370104),(1557,14429085767),(1558,13208337187768711700559),(1559,1089990971021230278),(1560,8966203116541158547657),(1561,1121523315976626377),(1562,132506990485703),(1563,132506990485680),(1564,118210788843673),(1565,76171477315286115515269330),(1566,3375229),(1567,916177787583101432530488442964),(1568,133605830336563),(1572,127008761258150),(1574,73450951463264434129682638),(1577,9335137998014275797193),(1578,1396214294534086678),(1579,5132051339918259620950751416254652),(1580,8929215044004330766538),(1585,1089990971021205705),(1586,1089998118048161993),(1587,21270183533374755776502249859920183330),(1591,127008022716551),(1594,118210990096519),(1602,1135044011537268957),(1603,9298280542513911357661),(1604,1135044011537342665),(1605,8486497687635368706248),(1606,1085496718383546573),(1607,9298280542511964815540),(1608,1139539913106604205),(1610,1139547610493149365),(1611,1139539913106481325),(1612,1139547609687875765),(1614,1135044011537080521),(1615,833265998702633112),(1616,136905506611381),(1618,1139539913106366621),(1619,12416188510),(1620,136904768413865),(1621,797232803033186448),(1624,1139543212648366292),(1627,1099011913835552923),(1628,10551960978765486702617),(1630,1121529911972421813),(1635,8670987639222433071242),(1636,1139547611030405333),(1637,134704336044232),(1638,1089990971021189321),(1644,680113918785609742),(1645,5571493222694936371217),(1648,133605092679827),(1651,133605092409491),(1656,121510196502728),(1660,1666466560019677234),(1661,9335169527061703000269),(1662,136904701190297),(1663,9187316319954551423129),(1665,120960977551507),(1666,1094492920844198035),(1668,139104932528309),(1671,104575551798932480008347677),(1672,1139547610829095133),(1673,139104932995280),(1674,121504424427576),(1675,139104932995281),(1684,14832697501),(1685,13960282269),(1687,936862535235526815),(1689,1085497266528559277),(1690,1288079523287638030),(1699,118211527385111),(1707,427872204525608982),(1708,4243179011357081280534),(1709,5571434676448194387993),(1712,8966135548799832473746),(1713,576490991423528982),(1715,8523413684433464967302),(1717,1630427866859126826),(1719,427889797047304217),(1726,11437499272096421175334),(1727,127008023109782),(1730,128107534688406),(1733,1121530460318908568),(1737,9335146996416699236506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1093446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114459d855704b5 0x14c40018c9d012a 0x154021806f0106 0x2d240034083819e) (w 0x256021805500de 0xc1c0ca85870cc9 0xafc19b81cf0396 0x9f40aa8ab30cf6)) (q (w 0x2ccc60c84d707d2 0x3f422f8095131a 0x6a40418239091e 0x1bc0f68519034a) (w 0x1c000805500ae 0x2dd202ac0430006 0x2dbc0248b6113aa 0xc26e8055081e))) (q (q (w 0x10c02bc4e909da 0x20e001804313c6 0x46204acad71139 0x77428c81a70242) (w 0xc0038b610272 0x33e02a80830086 0x2dba087cab700bd 0x33c5ba80550486)) (q (w 0x2d140a4412180aa 0x17ac2d8867b0c36 0x1c3c388892d14ce 0x69c08c8ab712c2) (w 0x103c00380010d0a 0x33c5ba84590062 0x15400181210092 0x33e04185190106)))) (q (q (q (w 0x109400382270445 0x148419241218006 0xc5c3818af30b36 0x4cc0aa88a90242) (w 0x115c26884d50752 0x10941b4805111fa 0x1c0218083083e 0x48600180cf0852)) (q (w 0xc21482ef1129 0xd0445441958002 0x484482819515ae 0x235c1f980071476) (w 0x444a890700aa 0x48600180cf0852 0x285c14881551151 0x241430d84770d46))) (q (q (w 0x4840fb83df032a 0x235c483889506d2 0x15402180070002 0x1094214841f0106) (w 0x229a090c003019e 0x48409a816315ae 0xbbc00080550026 0xc20782b0826b)) (q (w 0x115c30d89fe832b 0x1e3c45381610cb2 0x252c4968a67032a 0x2584385870f0e22) (w 0xc06780550d0a 0xbbc04180430242 0x65402f8892832b 0x7b409080010616))))) (q (q (q (q (w 0x7b408741958106 0x40ca88971202 0x224a0cac1210106 0x484000813502c6) (w 0x20c00381df032a 0x225c0878120826b 0x77c09a89010002 0x3092087c083000e)) (q (w 0x70c6b783891776 0x275c090840f0d0a 0x364001816100a2 0x1c06780830086) (w 0x154009890f05e6 0x202c000810f1132 0x20c00381df021e 0x1f32028c0070682))) (q (q (w 0x1fdc40387f90916 0x43428b450cb2 0x43c0ab8896821f 0x1c2c38789f9125a) (w 0x55418589610026 0x146450b81a70266 0x5840fb861b08ee 0x10a4212805107be)) (q (w 0x404180cf083e 0x1540218003000e 0x20e0758d5880a3 0x225440288a9120a) (w 0x90c40140cf8002 0x90c55581d8821f 0x402a8013021e 0x43c1eb8892821f)))) (q (q (q (w 0xc2078001018e 0x22bc041890c818f 0x33c06388991016 0x20e00080550026) (w 0x10d45b08b290271 0x2dd2063c0430006 0xbb45b780c700be 0x77202fc0550062)) (q (w 0x3ac176805f13fa 0xc408c8049113a 0x402a80130a1a 0x58422b831c80bf) (w 0x31e00180430a26 0x31c067c9e30a31 0x20a063c0430006 0x17c06380030852))) (q (q (w 0x77202fc0070682 0x144000809b0426 0x464021805f09da 0x109460c405580aa) (w 0x144001841f0852 0x152028c04309da 0x14602f8051037a 0x1440d380570a31)) (q (w 0x69c5888043000e 0x10e003804300a2 0x34c028c55d05bd 0x2d8423a847b0836) (w 0xc26e8043086a 0x14202acb6b05c6 0x2174282847508f6 0xc1f385130086)))))) (q (q (q (q (q (w 0x13c1ab405196d6 0x34a41d0839b126e 0x27c021800300a2 0xb8c26e805506be) (w 0x2d740008b6305e6 0x4c49b86d080ab 0x2d2c1d0839b16ea 0xc0008b2916c2)) (q (w 0x345202bc4e90086 0x2d84483890912f2 0x21ba02fc00309d2 0x86c0eb8d6304c2) (w 0xe0c11a83150506 0x35c10e81bf0586 0x37408385ab054a 0x127c4c684cb08be))) (q (q (w 0x10c00380010d0a 0xe8c1cd83a116c2 0xc27489a91652 0x772041c17d09de) (w 0x2bfc041409b8136 0x1c2c388893914ce 0x103c342805f12c2 0x4184830b0006)) (q (w 0x13a432284ef0096 0x5f402a80570136 0x1434179809480ab 0x124009845903ba) (w 0x197a02bc0010062 0x34a41d082ed04de 0xb8c00184dd00a2 0x128a028c00116c6)))) (q (q (q (w 0x318c1b484751ab6 0x2d8c14f80510772 0xc1f3800116d6 0xe841468a2480a3) (w 0x1bc0248b290006 0x13740be805500a2 0xdf40dd841a80a3 0x13c1ab81d5076e)) (q (w 0x10c0018b6106be 0x1c3450c870b1232 0x1c44533870f125a 0x2d8c5ae82f3175a) (w 0xb8c5b5816f0002 0x56c00381a9099a 0xbac28c8b6b000e 0xd6c5544055800e))) (q (q (w 0x12d429b84e514fe 0xb8420d870b01be 0x5bc5d68d590786 0x34c17982e3005a) (w 0x45b183b90522 0x2d7400382eb053e 0x1560288b6500aa 0x17e0668289055d)) (q (w 0x156c1ab852b0301 0xc1c100805f0a9e 0x138433584e30c6a 0x17043fa86650cbe) (w 0x1c540ea85570952 0x5bc0218003081e 0x286400381a9034a 0xd3c3888a670e1a))))) (q (q (q (q (w 0x2d8c5b282ed0d0a 0x7f45b0405f8002 0xc02f835f086a 0x78c0f8405f96d6) (w 0x10fc3b486070a4a 0x6d445a84a30d3e 0x37406f80e7027a 0x27f45738d7d0f6a)) (q (w 0x29fc02f83b90522 0x5bc38589f91296 0x14640d282ed069e 0x2dac5b1829f00aa) (w 0x434282e316ca 0x144021858d000e 0xf344da802e80ab 0x2dd2017c043041a))) (q (q (w 0x27fc036845716c2 0x116401880430006 0x1c2c30d894b0a32 0xc41798bad1756) (w 0x1a02fc4590962 0x17c024406d85d6 0xbc009850d113a 0x464000805100aa)) (q (w 0xbe02a8051005e 0x444a85111209 0x17e001804316c2 0xedc007839106d1) (w 0x23da007c4510086 0x103c02f85d70a22 0xc640078451087e 0x181a02fc0430006)))) (q (q (q (w 0x1c541488d7d0a7a 0x17c47c890b120e 0x11445b0800f0336 0x1542078319087e) (w 0xc017805700a2 0xd3c3858a7f13f2 0x17e000830b0d0a 0xb3c1238115014d)) (q (w 0x14942eb853d0b8a 0x195c366873f187e 0x24b435883dd10ae 0x12cc25a89f914fe) (w 0x1c3c388874705c2 0x2eb430e8a6b0e16 0x228c44d87db1156 0x1a1402f88ad1112))) (q (q (w 0x10c2c68003081e 0x15c2418055096e 0x6a4000830b005e 0x594292405f800e) (w 0x1da4302860716c2 0x1a7c53f843f08a2 0x4cc09e870b09aa 0x2b9c1a780df01ce)) (q (w 0x22bc486829113fa 0x21ac45d87ed104a 0x6a402f890f1132 0xc0038685034a) (w 0x14402a80430b1a 0x4185802f00ae 0x2aa202bc0510a32 0x2b8c53f813317d2))))))) (q (q (q (q (q (q (w 0x1a14185834f0e16 0x43fb82911012 0x15c40587f9100e 0xbe0288055005e) (w 0x15e22e83190a31 0x138c39083970039 0x80c2e087f50d42 0x1c542f584a90aae)) (q (w 0x1c3450c840f0d0a 0x1c44533870f0d6a 0x7a200ec003175a 0x745ba8b6108ae) (w 0x21c00181a916e2 0x15c01882ed00da 0x2ab41448519000e 0x230401880eb1aae))) (q (q (w 0x15c28688511162 0x4c286889d0232 0x14400080570092 0x276200ec02f00aa) (w 0xc64007804b08a2 0x1c28c8c9d034a 0x46404d800f8006 0x154017801d001e)) (q (w 0x3e003834100a2 0xf041438d5707b5 0x127423d80dd0c2a 0xe0c09481610d3a) (w 0x103c0be81e7016e 0x64402180030852 0x8b4000830b001e 0x183c0b0401d801e)))) (q (q (q (w 0x10942148191003a 0x13ca00ec003001e 0xf1c3d08bf908ae 0x400e8013005a) (w 0x1094214841f0086 0x29ba00ec003001e 0x331c2d785a5046a 0x12941c284010a5e)) (q (w 0x10c0038383032e 0x7400780030852 0xbe000802d0026 0x4a437883cb0305) (w 0x40c28c80b708ea 0x10a420f804302c2 0x3c017804b8006 0x40168013003a))) (q (q (w 0x1460f181ea805f 0x15602d82590b55 0x4a40468389159d 0x14bc59480d91a06) (w 0x7401783c71262 0x10a420f8043000e 0xd04001800f084a 0x11d45c2400f800e)) (q (w 0x69c0018b610a32 0x2da41b4401d800e 0xc5c2898d08a6 0x1c5b580fb034e) (w 0x2da4432843c805f 0x3ec00e802f18c6 0x3c0d3800316d6 0x7b4007401d800e))))) (q (q (q (q (w 0x15c4c68b2880af 0x3c001800701f6 0x1ac51689b880af 0x1c0d380a480bf) (w 0x28b40ff805480db 0x214c1c883cd0f42 0x3e407a819d0342 0x4c28680430d0a)) (q (w 0x1b41a38b730002 0x1c00e8057001e 0x13a44d4809680ab 0x214c0a885190346) (w 0x4c2037c003000e 0xe8c3d0802b03f6 0xf9c59484cf0736 0x69c02180030002))) (q (q (w 0x3c00e806d068e 0x69c28c8007033e 0xae02a800f000e 0x4ac09882bb01b5) (w 0x68c27484ef0032 0x69c002802b0a32 0x15400e8007001e 0x68c3d0805e8057)) (q (w 0x1bc0a983cd0722 0x69c34280550056 0x4009850d0086 0x3c036834716e6) (w 0xae003801d00ae 0x327422c84bd15ad 0xac0ee85191652 0x4009850d113a)))) (q (q (q (w 0x1c00781a70006 0x7402b80490062 0x1a74025401d837a 0x41a0801301f6) (w 0x74003800f034e 0x33c016402b8006 0x3c0d3801d0056 0xc6a007c003000e)) (q (w 0xfa42d2401d8b8e 0x14ac22983691666 0xc4c684a30086 0x6d41ae87848057) (w 0x181c06f80e7027a 0x35641488ae71afa 0x27e453f802b0772 0xd5c1a9843f0e16))) (q (q (w 0x65c058829f0946 0x6940b782ed0682 0xc00386850a26 0x2d8c5b580430b1a) (w 0xd5a024cb650002 0xe6c49b8aad03c6 0x10c00189e90742 0x2d940008b63001e)) (q (w 0x12e00383470d2e 0x12a02ac0490a31 0xc02a89e91a8e 0x27a2025cb6b001e) (w 0x12c28c805598c6 0x2dac00780030092 0xbc02a81ec8093 0x3c0018b6b0092)))))) (q (q (q (q (q (w 0xc5a58820805f 0x18dc5b04049805e 0x10c276800315d2 0x674015404b801e) (w 0x2d2c22e8049142e 0xbc2768003000e 0x2e8c3aa402b801e 0x358c2ab81d7145a)) (q (w 0xbb428680eb184a 0x4645ba801316e6 0xd041a3802b0062 0x1c00086850096) (w 0xbc0218003081e 0x135c2288b328027 0x14640c981970632 0xae00784ed000e))) (q (q (w 0x13b400381df0025 0x462009c00f005e 0x1c1a0802b0136 0x2db2009c013005e) (w 0x1c0178013034e 0x27740014013801e 0x81c015c013001e 0x5240018013000e)) (q (w 0xbe01680070002 0x2254448804f0fed 0x4c2148001112e 0x1440ff40318006) (w 0x332401885af0616 0x2d245908d7f0a5e 0xd1c09189df02c2 0x1a1401581ed0682)))) (q (q (q (w 0x10c00780070002 0x4c2128429083e 0xb40e6802f0006 0x135c0c985188003) (w 0x4c00083c709da 0x60038043001e 0xe34786891211 0x240c466872d11d5)) (q (w 0x3e3b288ea800f 0x238a009c3e3079d 0x4520402b8dfa 0x238c03e88c4805b) (w 0x160c38582271236 0x30f2017c68d06a2 0x1d43e940319236 0x1a2434589068087))) (q (q (w 0x250403a87e08093 0x20f2025c0011246 0x13e41b88330b42 0x12e000804b0d35) (w 0x14600081470985 0x1f6c07182ed17c1 0x40d681af0ff2 0x15e21f85a080ab)) (q (w 0x17e2948b9900a1 0x1a3421f804b009d 0xe746c2849f01ba 0x144c0d78bb11a52) (w 0x10fc02f404b89ba 0x23ac24f806d81ba 0x34a41ce8d85108a 0x2d8428e8bb10096))))) (q (q (q (q (w 0x1f6a025c4fb09ba 0x1fc1ca406f99b6 0x20f444988f300fb 0x1a3447540838002) (w 0x5c413d87e0810f 0x297c018802f063e 0xbe000883711d6 0x41d78b1b1399)) (q (w 0x40a089cc811b 0x26e01688cc812b 0x204c00889d3064d 0x2e72008c8af114e) (w 0x26f204fc2df087e 0x1ea2052cd29034a 0x1412053c00108da 0x313429583ed12ca))) (q (q (w 0x11bc34680a68163 0x137446688bf014a 0x2bec6b58d60816f 0x89c2d08bd1087e) (w 0x31e000830f075e 0x31c40e8141014d 0x41a2834702e2 0x25405a87d2818f)) (q (w 0x31a04ac3af044e 0xbbc49e40b589ba 0x23a41a2888f0d0e 0xa8a05ac001016a) (w 0x25440e8d0f0ea6 0xfc447140958002 0x6a416f843f012a 0x7f45b0873b1786)))) (q (q (q (w 0x2dc01984dd016a 0x43d5834702e2 0xebc4e640958d1a 0x23ac00780ab016b) (w 0x2dc26e80951206 0x4187834702e2 0x15f46554095814a 0x323459885ab0bee)) (q (w 0x144c0d487af07c6 0xb7c23a873b0a0a 0x2ae1a387ab0162 0x29a04ac095014a) (w 0x232052c68d1636 0x137405240a7844e 0x2f9444740a5812a 0x2de00088e90d1a))) (q (q (w 0x1fc53a89d11509 0x17da063c00114be 0x2d84282802f0f5e 0x5c41a180b703fa) (w 0x29441b88e3018e 0x404a87ab0136 0x2ec40148274805f 0xd0c252843b04f6)) (q (w 0x5c403580dd0fda 0xce454c831f043a 0x1b1c422808d014e 0x1374481872d0eba) (w 0xbc475800f0002 0xd22014c0950136 0x9ac331895905fa 0x17dc2be86090496)))))))) (q (q (q (q (q (q (q (w 0x323459885a50b56 0x141428987af07c6 0x2c416f84750e76 0x25418787ab0052) (w 0xce45cc82ac8053 0x12e187804a805f 0x15e2046c0011765 0x222c1a182fb0062)) (q (w 0x6b40d787fb011a 0x34a40a3868d137a 0x446688bf1066 0x2fc576890e8063) (w 0x226443e886d0da6 0x26e000834304f2 0xb740e88ca916b1 0x172c04d83490502))) (q (q (w 0x30440f78c35132a 0x14421f84a3093e 0x51c18f86bf1452 0xb447588450fda) (w 0x30c418784dd0062 0x26f40d781ad09f6 0xa404a804b1a52 0x233402b82de8053)) (q (w 0x12e5cc872c8063 0x14600081e304cd 0x2cc204ac3e70e69 0x25204dc3e707da) (w 0x1a052c3e30082 0x437f4007927e 0x2de6208670814f 0x1e82015cbf30055)))) (q (q (q (w 0x31e0008c3b17a6 0x13ec27f804d0cbd 0x186405f87ba809b 0x1842066c4a304a2) (w 0x33e24f865f0a8e 0x1a069c47508f6 0x1a4c26e80b1001e 0x4014802d1212)) (q (w 0x28a40638902800f 0x31e0008bd10b42 0x31c02686091865 0x13fc6948869087e) (w 0x233426e800709f6 0xb4484869311d6 0x27c41240078052 0x1a4c47584dd0f56))) (q (q (w 0xb400380291212 0x10dc28e409f8002 0x1c143f681af01af 0x23343c689430f12) (w 0x36600089090d26 0x69428e8ca71449 0x34a406c89090d26 0xa40168007013e)) (q (w 0x1cf43f640078002 0x37e34981af01b3 0x37c28e89a901b1 0x27c27d8007108a) (w 0x242434988eb119a 0x243a003c02d0052 0x2fcc30640038006 0x128c0848d608053))))) (q (q (q (q (w 0x44b6402d8066 0x2fec1cd8c38813f 0x154c01381e481b3 0x147206fc57306fe) (w 0x232a073c4370362 0x50405a40f98d22 0x1a4441189010942 0x23a205ac001061e)) (q (w 0xd1c05a40fb8d22 0x7ba081c50109ba 0x25f2036cd8500da 0x16c23081c10702) (w 0x9ac13886110c26 0x17a403481b30cea 0x2d42e186e90be6 0x57c517852d00da))) (q (q (w 0x2d844de810301be 0x27c07c80fb1792 0x13f427c850113d2 0x4c187800709ba) (w 0x16e185834c8027 0x1a647486d3111d 0x128c6b080bf0c31 0x45008188817f)) (q (w 0x26f420c8cb08207 0x2f2427c89e9020f 0x43e0098007013e 0xfdc1a782f90411) (w 0x128c06e89231086 0x28a449484c3087e 0x2c6c2418bd10d0e 0x45608784dd0002)))) (q (q (q (w 0x32c44f4857300d9 0x4545e48a2f09f2 0x4c00384dd021e 0x43e2e38c3680db) (w 0x1b6003850100d9 0x1b603680fb013d 0x8208ac10b18e9 0x147401d861305ae)) (q (w 0x15dc1d08d850a5a 0x18c432f896b13d2 0x466003806d0043 0x24aa090c6311699) (w 0x130c41f875d0d26 0x48e0008b1b00be 0x20dc34987131799 0x65c091881911ca))) (q (q (w 0xe846c2851d01ba 0x197c26e89e90af6 0x44b582e50c62 0x4840f78501087e) (w 0x18c432f896b0232 0x14b2003c00700da 0xd8c308806d90d2 0x1b405f411986ca)) (q (w 0x12940128d6680db 0x2fe295837f1892 0x171c62b8c5306d1 0x1a34348890e8243) (w 0x16a094c09f0247 0x48c00086871252 0x211436d8602826b 0x4f646688251206)))))) (q (q (q (q (q (w 0x322a014c0010051 0x11d416f409b8136 0x54620a8c248293 0x2112001c0490005) (w 0x2334412890305e2 0x225c09b8cb88093 0x440488231086 0x198c1728bac82a7)) (q (w 0x24a43db86710c36 0x1a34260875d1396 0x227445388af075e 0x240a0abc0011142) (w 0x1a3409e40318062 0x3bc04f80870682 0x1c26e8157067e 0x2d845e182df087e))) (q (q (w 0x55e09487ab03fa 0x56e40a82f51065 0xebc40e82f51079 0x56e00084c102b6) (w 0xd1c44e8011105d 0xf143ed4011867e 0x227445388af1152 0x58e253872482bf)) (q (w 0x57e0d4834102bd 0x20cc44581370119 0x33a0b2c8150ff6 0x56c338843f0c36) (w 0x1c2c38689cb1432 0x57c09e868d06a2 0x1c26e801101de 0x33e09481570f56)))) (q (q (q (w 0x238c472808717bd 0x1374067816f91d6 0x1a345e840cf82ae 0x1a4c018417d8002) (w 0x56c514817d1212 0x44077815f027a 0x33c0b782df087e 0x55c3d5800709ba)) (q (w 0xc6069860e8023 0x22a441784130fb5 0x33e44e88a71026 0x55c01880110e75) (w 0x20b2008c1290f56 0x1b9a018c83b030e 0xc4069c07f026e 0x1fc02840318002))) (q (q (w 0xc440688111036 0x2112018c68d02ca 0xc4466882501a6 0x1fc54f40318002) (w 0x23840438837111e 0x28ac0d88031117e 0x9ac331828101de 0x15f410e86090082)) (q (w 0x32342d585a5012a 0xfb416f8cf10156 0x2c40a4873b0a0a 0x14609487ab0022) (w 0x14435386090b49 0x524678850507da 0x4a400880b105be 0x2fac43e40118f56))))) (q (q (q (q (w 0x13fc548836880a3 0x12c0c540ab89f6 0x10fc216404b8002 0x2c600084a3094a) (w 0x1a2055c0ab0021 0x1a6450833d0002 0x34e44e85a1114d 0x34a44de81ad0269)) (q (w 0x34c00880ef867a 0x14b44b28a8d087e 0x137400380ab0246 0x34a45b08ac08253) (w 0x1684041413589fe 0x4409a8128827b 0x4a6055852d12ca 0x28644e280b71311))) (q (q (w 0x223c5e889e503c6 0x23a419f8879067a 0x238445088eb09ba 0x4a409a8001010e) (w 0x1c055852d12ca 0x13fc43440ab8022 0x319c47e40b789f6 0x22dc42f88ed1202)) (q (w 0xe4c01480c70b42 0x13ec09184dd1a52 0xa6000843f09fe 0x446586d31115) (w 0x2ac01480b6818f 0x30cc69440298022 0x13fc02688690c12 0x44014804d89f6)))) (q (q (q (w 0x21c26e802a8053 0x1a205bc00111d6 0x440038029009a 0x22bc05388a88053) (w 0xc26e889d114e 0x2a3421f833f00d3 0x2ac014852d12ca 0xcec46140a7800e)) (q (w 0x233446584ad118e 0x5c44a18789027a 0xc26e80a7067a 0x2a3421f80690682) (w 0x2ac014852d12ca 0xaa034c001000e 0x137400088eb0006 0x3612015c0ab00d2))) (q (q (w 0x198c32f874b05ae 0x1edc336861b0c26 0x10fc23084c11396 0x426e8d29019a) (w 0x22a41d785b30d16 0x14b444e88a7115e 0xb941c58d8480d3 0x184c331865f050e)) (q (w 0x2fd44f2861b138a 0x1a3419e80011116 0x29e29688cd095a 0xebc2d08c2b07fd) (w 0x1b1c4c540cd8002 0x130403f875d0162 0x1472094c001009e 0x127c0d681358736))))))) (q (q (q (q (q (q (w 0x4a421f861900a2 0x5c41a08083075e 0x34a4053852d067e 0xa4015800700d2) (w 0x426e80110156 0xac034833d090a 0x440558029000e 0xa405580b68053)) (q (w 0x1fe43858bc48053 0x22b44de81ad1286 0x319c454402b8002 0x137469483930056) (w 0x226c451884d0022 0x1c45788ad0d12 0x4369402b8002 0x20e19f802a80d3))) (q (q (w 0x29e00880ef0055 0x2ae29580bf0509 0x214446682f7118d 0x2f4450c88c11162) (w 0x400189430e16 0x225403e883e816f 0x47a03ec00111ea 0x16c44881ab0ab2)) (q (w 0x250c3c4870b0da6 0xc05b807d0002 0x2c9403f826480fb 0x27bc03e88cb1086) (w 0xd040008003177e 0x2ac01584dd0726 0x446948029014e 0xe000808302e2)))) (q (q (q (w 0xa03ec2ef16cd 0x266a001c02b067a 0x2f82015c2ef0002 0x26343ed82e501ba) (w 0x15428e89a9144a 0x1560008347105e 0x1dc0d280d70fb5 0x1540b883950566)) (q (w 0x4444889d0d1a 0x13ec00388af114a 0x1360088d29009a 0x19940d785cb1501) (w 0x15ec4de80d108ca 0x87c128405596c2 0x219c385835305ca 0x8ec13183d11272))) (q (q (w 0x6bc1948229043a 0x121427f817b02ea 0x52c19683288107 0xc6c1e885df049e) (w 0x197c24f860910ce 0x20c28e83a10736 0x1541a0817109fe 0x13419f84fb1a52)) (q (w 0x20e00080110052 0x14424f803b0269 0xd0404182950946 0xa4001804d1a52) (w 0xd0c02a404d8022 0xb9406e8a5880a3 0x1560008a25131a 0x122405882351069))))) (q (q (q (q (w 0x155c3328ca905b6 0x6bc3ed80990dba 0x15428e847302f2 0x137434680511152) (w 0x227465084ff09f6 0x34a408a884f115e 0xd0c0b882b3105e 0x338400883450052)) (q (w 0x40038003009a 0x132001c04d067a 0xc00388a1067a 0x22b434885a08023) (w 0x229c45084dd0042 0x13f427c806d087e 0x75c06e81028053 0x14ac1bf8c49094a))) (q (q (w 0x14603a87da809b 0x43c414827b00dd 0x22b4348889d16c2 0x1560008347105e) (w 0x472036c6910119 0x1fe407387db11a2 0x154454855900da 0x20bc09b804d114a)) (q (w 0xbbc44e88a1068e 0x41c1a4404d915a 0x156403e897a80ab 0x78c02a88a900df) (w 0x1340b880bf114a 0x2224456869105de 0x32e2026c0011026 0x65c41781370e26)))) (q (q (q (w 0x1474349803b0ff2 0x15ec6c283a11152 0x18c44b5865f05ca 0x13e444488a1009a) (w 0xa4280881313d2 0x40038011113a 0x27a45b080de8053 0x26dc066404d89f2)) (q (w 0x2adc4cd4055977e 0x400889e901b2 0x45008bae8107 0x4dc03f804a811b) (w 0x23a441189011086 0x5c406380830056 0x426e8029067e 0x99406e891e8057))) (q (q (w 0x2c9438083af0162 0x6a455b86911202 0x1044480408381b2 0x28bc03f86911046) (w 0x31c01580fb0106 0x1344f489bd02e2 0x4426e8029067e 0x65c416402b8002)) (q (w 0x28a421f82f10946 0x224c3488bd10b42 0xac44788971022 0x4426e89e9137a) (w 0x2962015c001018e 0x13c177807f0002 0xcfc0b88bc90682 0x41bf84a501ba)))))) (q (q (q (q (q (w 0x13e06c805a809b 0x13447485a11201 0x13744f48869087e 0x2f2406384f909fa) (w 0x13600880290056 0x1b1c0278baf1059 0x374260875d1252 0xdfc43484a5087e)) (q (w 0x223c44983af13d2 0x137419f8171009a 0x4427c84fd0052 0x40158bc9018e) (w 0x1bec06e8c54809b 0x10fc34384a30c32 0x13e00084dd0b42 0x20e21b81a90a39))) (q (q (w 0x200c07381510fc9 0x23f409b855900da 0x13c40e883d11e6 0x210a027c52d05de) (w 0x44118901162a 0x13e26e8bc9009e 0xd04027806911d1 0x27a4063802b0052)) (q (w 0x20b2027c011009a 0x28a408f82f10106 0x15645df8bd114ce 0x20444498891112a) (w 0x27a4027888f112e 0x2f24063801109ba 0xae000804d0056 0x13f419f80bf06d1)))) (q (q (q (w 0xa4008852b0c5a 0x32c42bf8958809b 0x48418d832b065e 0x13e427e85c70136) (w 0x1f4387404f8022 0x15644458a2d0e4a 0x232c25e88c71186 0x78c03740699792)) (q (w 0x23d407887e680db 0x8bc36a872280df 0x9140f083b106ee 0x9941fd83fd04c6) (w 0x1f8c20a80770bd6 0x156403e40998002 0x1f4380826480fb 0x299c037809903c6))) (q (q (w 0x1c3c38889390e5e 0x20c55b83530e16 0x5c45e4848301b2 0x1ba04cc0010726) (w 0x1b0c40289ef01ce 0x1fc0468d3501c6 0x23d441f82ef03c6 0x40b88907103e)) (q (w 0x206c2f3883a80df 0x2340f1807c811b 0x1c94385870f1236 0x1fc354407d85de) (w 0x1f44118843164a 0x5c45e4809900de 0xbbc036406f8002 0x1bc47488e111ca))))) (q (q (q (q (w 0x2f242c6800713d2 0x13c19f817100d2 0x44015804d0052 0x5443ec406d8002) (w 0x1be06c80830616 0x1c2c08f80e700b5 0x34d4361891b14ce 0x1564037882d00fe)) (q (w 0x2044448889513d2 0x2f24036888f112e 0x13c19f817100d2 0x44015804d0052) (w 0xae00885010002 0xaa027c00100a9 0xca2010c0110042 0x1dac086859f02ba))) (q (q (w 0x147401d8d8b032e 0xe846c28461052a 0xa44f4865f03de 0x84096804d0c62) (w 0x4428080110056 0x22b434880d28043 0x1a4402b81188053 0xae44e88a7115a)) (q (w 0x10fc027802d0565 0x37c01481710a5a 0x22b4348834316c2 0xa6000889d114e) (w 0x4434843f02c5 0xb44a285a2805b 0x1fe417c802b0c36 0x229c4568691075e)))) (q (q (q (w 0x401488a9113a 0x39c06c80ce8057 0x13e44f480290056 0x8400884dd09fa) (w 0x4428080071142 0xa419e80208053 0x14ac01385548053 0xacc66c402786fe)) (q (w 0x32c408382971b0a 0xae000834302e2 0xd4c07382f90ff1 0x246c533870b023a) (w 0xacc09b818b0d86 0x22a42ac8345105e 0x27a401388a50056 0x1a44450801109f2))) (q (q (w 0xd0c0b88813115a 0x400380210052 0x8419e80110a02 0x20bc1598a58804f) (w 0x22a406e81090d26 0x197c172857b1b0a 0x431889e912d6 0x841a18171000e)) (q (w 0xcf40008011004e 0x52458640078042 0x622008c00705be 0x40c640218002) (w 0xa60008492804f 0x1312015c0010315 0x4261402d8002 0x13600084c08077))))))))) (q (q (q (q (q (q (q (q (w 0x126a027c0010931 0x424a40558002 0x16e00084c880af 0xff2034c00107f5) (w 0x41fc406d8002 0x1f600083fe80df 0x21c2046c00112e9 0x40b840998002)) (q (w 0x29e00087828137 0x1b9a055c0011a1d 0x45d740b18002 0x2de494834a8003) (w 0x8205fc68d1219 0xb406e875d0d8e 0x31e1d48c0d1642 0x42066c57b1a21))) (q (q (w 0x344c05f40119652 0x18f4600867a819f 0x2fc68b80ce81a7 0x33e1768ac8817f) (w 0x5b441640d781d6 0x1a3446e40d99586 0x3be1a081b281bf 0x2262078c0211375)) (q (w 0x1a3440541038d1a 0x43634688fa820f 0x1a3446680770fd9 0x1e4431a8562822b) (w 0x18d410781428233 0x15ec129865f0cca 0x233208ec46501a2 0x1042fb411f8d1a)))) (q (q (q (w 0xc0408340418b96 0x48607980e50206 0x1b1c01389530085 0x120421f80550ea2) (w 0x612021c1b3024e 0x1d8c489807900f6 0x254401385290042 0x1d443a686c70df6)) (q (w 0xaec240843f00aa 0x10c0d68307054e 0x26ec1b782e50206 0x9c29480508087) (w 0x14cc00a892480a3 0xfbc0378447095e 0x13c48a853f0a86 0x280c59389b700aa))) (q (q (w 0x41c02886c10d86 0x4840218301067a 0x198c5ca846b1376 0xdbc319865f0aae) (w 0xd1c04d40158a32 0x40c0758ac90087 0x540d38107068a 0x103c33182e50aae)) (q (w 0x4341b7865f0876 0x258c06f811f108e 0x7f431985151802 0x17d428c83651626) (w 0x32dc26a4015817e 0x198c00a808708ae 0x18cc28a8c0112c6 0x12200ac0bf0bea))))) (q (q (q (q (w 0x1a343b740498d1a 0x1c413b86c70136 0x14b402481190eba 0x18cc3574049810e) (w 0x40a027c65f0be6 0xa1c16987750f0e 0x185429f82e50242 0x18cc23a85210cc6)) (q (w 0x6c4018405192ca 0x9ac650809b1956 0x16942d58959043a 0xf8c04a8049014a) (w 0xdbc02883690f5e 0x37c04384dd023e 0x43405f80151a52 0x1ac20140319376))) (q (q (w 0xa1c169840b0206 0x198c30a836b05ca 0x33c4282863300a2 0x26ec01886f307c6) (w 0x155c694851d01be 0x13c2b8810d0afa 0x1852018c0bf002a 0x18cc23a86630d4a)) (q (w 0x47c1b780ce8093 0x1241b483e30de6 0x41c081809b01d6 0xc40d38345068e) (w 0x155c2be8571021a 0x37c00a80bf009e 0x2d1c2fd40318a3a 0x1e6346890280e3)))) (q (q (q (w 0xc605f811d0061 0xce019826913ad 0x11d402084bb12b1 0x141406389650c66) (w 0xcc4dd8085026e 0x15f428e895f09ba 0xc0b387ab009e 0x2fc00a80870062)) (q (w 0x2c42c9802c8067 0x1b0409b8a29164e 0x6643b789bb0d7e 0x1024054836b00d6) (w 0xda46068095080a 0xcc2968903141a 0x155c12e851d09ba 0x1eac0278a370ae2))) (q (q (w 0x21c018800302ce 0x1a342f080bf002a 0x15ec1bc813a8067 0x10669481af035a) (w 0x13e5a98cf1093d 0xd1c4dd8137018d 0x2094019809b09ba 0xc28e895f0082)) (q (w 0x540188087017e 0x3dc67340858d1a 0x11c04581b313ae 0x26c0428409165a) (w 0x10434688250066 0x2fc001851d12be 0xe00a8031010e 0x1ccc4b28b270591)))))) (q (q (q (q (q (w 0x15a2018c3a900de 0x1243a5800501ea 0x14416983211376 0x11f423a85ab0c2a) (w 0x155c0868663172a 0xc414786330cbe 0x3004086855706de 0x18cc42380df0cbe)) (q (w 0x144c5b081fd023e 0x103c21a843b0852 0xe00a80bf0006 0x21b2018ca0500a9) (w 0x34410782530d1a 0x1fb2019c43508ca 0x641d340418d1a 0x18d401940238046))) (q (q (w 0x2ca42bd865f0cca 0xe00a80bf0006 0xce31882550cbd 0x5605f80150006) (w 0x2672023cbf1174d 0x28a401d40498266 0x25428240518d7e 0x1d401340858bea)) (q (w 0x25ca052c6c7012b 0x2c65f7847f057a 0x31e34087af0879 0x332a067c10514c1) (w 0x34633286630af6 0x1b207ac07f00d9 0x175469940f7947e 0x1b044e28b8a820b)))) (q (q (q (w 0x4760aa84d68233 0x2aca093c5210455 0x6e2087c5c7021e 0x148c26c41298522) (w 0xd41808130825b 0x201444a87e70362 0x2ef44a9831f01ba 0x324447e40358042)) (q (w 0xec1d483af09ba 0x10c428f413580b6 0x1f9c4f483690362 0x2ef418f8035100a) (w 0x17f46428b12806b 0x4ee09184850006 0x11ec09189c30cc5 0x1d7449483e306d2))) (q (q (w 0x10a437983a9009a 0x111426e85fd190e 0x15ec59480870006 0x2c4c09180df0276) (w 0xf8c1e8413b890a 0x41c0d389ba827b 0x22ba0a1c0eb01e6 0x1ebc2d2414b8d1a)) (q (w 0x17f428a8c870a5e 0x54609184850006 0x44c0818737020d 0x280c0b58af900aa) (w 0x1d743ab86bb0d56 0x209400780ab0ba2 0xc04384450d1a 0x152007c123090a))))) (q (q (q (q (w 0x40c075826314da 0x6a41a28107022a 0x1a3430189bb034e 0x321c086836f0a3a) (w 0x4ec08f85fd0a2a 0x121400180df088a 0x1543a886c70246 0x87419e81030286)) (q (w 0x52c11b85af0136 0x5441b4847b001e 0x14bc26e851d027a 0x17f4643810d06de) (w 0x14543d5813b023e 0xc06f8087088a 0x3a083c123090a 0x2a6c365814b0a4e))) (q (q (w 0x30c02a83a90e92 0xc04384450286 0x3a089c123090a 0x40c19e814b0196) (w 0x14743d581070226 0x4341b7852f09ba 0xc2fe8515190e 0x4ec08f8123090a)) (q (w 0x3224594400f81be 0xc2fe8515001e 0x34a2007c123090a 0x17f428a800f1912) (w 0x3e09184850006 0x21c222812d00f1 0x2ec42ab857b1652 0x137409d811f01be)))) (q (q (q (w 0x17f428a8c87021a 0x3c09184850006 0x1ce4363802a801f 0x14bc600831a8197) (w 0x17f46438b2908f6 0x10bc09d81230006 0x12140078b61086a 0x1bc6108054820f)) (q (w 0x1bdc37c89b7180e 0x3d451f80008227 0x40c04d89bb0286 0x37c19e833f0682) (w 0x3c207813b023e 0x3c2000c1070a32 0x21c26a81330326 0xc02a843f088a))) (q (q (w 0x1b1c28c8123090a 0x3c63998a030e72 0xac04380d11835 0x26ec08a83390242) (w 0x40c1a183450136 0x1ce436380f10286 0x10ec09d80df0246 0x1464242800f085e)) (q (w 0x47c03680010296 0x41c007840f0276 0x25408c81028003 0xb9409081d705b2) (w 0x48c2b8847f0aa6 0x1d4000836b01be 0x1214007843b0082 0xdbc086813b023e))))))) (q (q (q (q (q (q (w 0x47c06f80750002 0x3c21d80410276 0x190464f402b890a 0x15c45f7847f0aa6) (w 0x48c1b5836f021a 0x2d8409d811f01be 0x26a068c485001e 0x4078c347022a)) (q (w 0x26ec0d3834501a2 0x3c21d813b0056 0x60838519090a 0x52c30382910205) (w 0x26ec08e843f068a 0x1d41d48b29174e 0x17fc036806f010e 0x1dcc3b689bf1536))) (q (q (w 0x4341b785230a7e 0x48c00185570ae2 0x103c09d811f01be 0x10ec0208435085e) (w 0x403c8485001e 0x48c59480468057 0x2d8421a842f0276 0xac0008485001e)) (q (w 0x199409089ba808f 0x14640a18103068a 0x280c026805509ba 0x17fc39887331452) (w 0x11c0438445075e 0x37c09184850006 0x3c207813b023e 0x11e015800100f2)))) (q (q (q (w 0x11c1b78c150219 0x10d400085310056 0x121400185fd001e 0x4ec08f80df0246) (w 0x10a421d80f08003 0x76c0db400f890a 0x91405982ab06e6 0x150418880450a6e)) (q (w 0x1804303853f1226 0x2c9c02d88490b2a 0x1ccc5148afb1536 0xae1d785230e62) (w 0x1a403a800f1375 0x10420783af0056 0x10fc086811f0876 0x197c2ab8451010e))) (q (q (w 0x17f464482df08ee 0x12145b084290006 0x1e2007c1230002 0x11dc600800f0636) (w 0x322429782df08a2 0x48c00080030bfa 0x12145b08429085e 0x1d407b8094801f)) (q (w 0xac0cb89ba8057 0x128c24f80dd06d6 0xc2fe800f0162 0x10420781230002) (w 0x1214214811f0876 0x14646438148801f 0x32242148b61001e 0x48c00185fd0002))))) (q (q (q (q (w 0x11d41c6400f890a 0x400785150a3a 0x257c34689d68083 0x322428a8c870022) (w 0x48c24280030bfa 0x18c022c00f0002 0x32142be80cf05fa 0x321c008804f176e)) (q (w 0x128c09280410366 0x11ec331851d08ea 0x32240078d2b0a2a 0x48c00185fd0002) (w 0x9ec1d24047890a 0x74c5d4809b00ce 0x11c08183071592 0xb945db80410366))) (q (q (w 0x128c33180dd024a 0x14741b3847508f6 0x15f42ab810d1a56 0x44027836b190a) (w 0x17f40008c89190e 0x145424281230006 0x2440d94041801e 0x2a40e983031502)) (q (w 0x3b413b8092808f 0x2a40238307001a 0x24452281b2801b 0x192416081d30502) (w 0x6ca023c0a90cc6 0x18e180804f868a 0xe40228047001a 0xda460684090152)))) (q (q (q (w 0x34ac5948041010a 0x321c008895f0a3a 0x3c28a8c850afa 0xc2fe80011912) (w 0x323a006c4850246 0xa0425181d3024a 0x22404584690366 0x1024054800d0012)) (q (w 0x1041b48085181a 0x2ca464280110afa 0x147428a8d2b190e 0x17f40008c89001e) (w 0x624281230006 0x2cbc1bc8667166d 0x13f44f48ccd1a0a 0x10a4589895f09da))) (q (q (w 0x33344f440038002 0x3658984ed0066 0x1c6a007c0030002 0x102c20280530d26) (w 0x127c25280c112be 0x58428a81f502c2 0x19fa007c001001e 0x49416d80119b16)) (q (w 0x2f44ef8d7f0cc6 0x45e48cc90c7a 0x34001403386ca 0xe000800f0066) (w 0xbc006c6911159 0x41433e860b0652 0x32ac140815d15ba 0x6641388a2f0126)))))) (q (q (q (q (q (w 0x15fc1d4806b00a6 0x17cc5a9840b07ca 0x137461a8799186e 0x26b421489e90a02) (w 0x2f2458984ed01f6 0x2e0c47c400f8002 0x242a017c9011216 0x4bc40440338d22)) (q (w 0xb94064811101ba 0x280c1a5816b00aa 0x1d743ab89290d76 0x1a4441181410156) (w 0xdac07d850109ba 0x13f42768b37073e 0x10a40008b1313d2 0x106187803d1792))) (q (q (w 0x111434887911215 0x13e4187803d0082 0x2cdc1bd852d01f6 0x2c4c4f484fd09da) (w 0x1065e484290002 0x1cc59280f30119 0xcf404d8a2f112e 0x236c3f5833f0682)) (q (w 0x10400686910006 0x2cdc1bd86750006 0x13f4276800f0b8e 0x10a40008b1313d2) (w 0x9b411f400f9792 0x276c125805907aa 0x11600084f909fa 0x1084023c63d0cbd)))) (q (q (q (w 0xcfc11f40538be2 0x19e12580590482 0xa0a029c0530001 0x3c033805304d6) (w 0x2e54126831480a7 0x18e434186630572 0x107c1b4863d09f2 0x3c2148001084a)) (q (w 0x15ec1ea86f280cf 0x17dc2fc80590ba6 0x1a4c482406b9772 0x1ce18281b280df) (w 0x239203cc65f001d 0x21634988d7088a 0x15bc02a8017141d 0xecc4a88c070a8a))) (q (q (w 0x1804053879b0f3a 0x239447e88f50a46 0x235c43188b911de 0x1e430d80850d26) (w 0xe4c0568a3d00de 0x304c37980a1037e 0x16459b83d506d6 0x13f426e821d0c9a)) (q (w 0x14c033806b0a2a 0x5e0008003001e 0x14e33182b90629 0x13f400b8169166d) (w 0x5e00080670a2a 0xc54097865d133d 0x6419180db0b02 0x6cc0028023003e))))) (q (q (q (q (w 0x102c13981991496 0x6ca00cc00f0002 0xd14183401f99fe 0x73c119801f034e) (w 0x8f418280ee803f 0xc5200fc01f062a 0x7c118834700e6 0xe7432f86650c7e)) (q (w 0x16400789e90032 0x145427c85010a3a 0x14a00bc0170002 0x267c27c867f172a) (w 0x107c1b480010c7a 0x5e0078017084a 0x2c4c4f480cd0569 0x27a200cc001001e))) (q (q (w 0x13f40078b370492 0x14ba00fc0010a2a 0x173c2d389e90d32 0x25ac28a8017003e) (w 0x12fa00bc001001e 0x504225401f8d26 0xda42c086648047 0x13f427c8017003e)) (q (w 0x6428a8001001e 0x5e000800f1a12 0x34bc04d81e3134d 0x197c2bb839d11ea) (w 0x20140d9889501d6 0x3c31f830305fa 0x235c00b82e50a3a 0x13e427e83690006)))) (q (q (q (w 0x428a85010d26 0x1bec55f40538032 0x15459687510136 0x30c47a80850752) (w 0x3ac1b5837b00de 0x20140d983a7147a 0xc1410a8217112a 0xda402984bf05fe)) (q (w 0xc34988d711ca 0x13e426e851d001e 0x6428a850109fa 0x14e00b82e50002) (w 0x28a401683a912fd 0x20fc1fa89530d7e 0x239444a8307034e 0x197c2bb8063103e))) (q (q (w 0x147428084dd001e 0x14c0e781d3002e 0x1a4c1b4800311ae 0x428a84f909fa) (w 0x1444a940598032 0xc1c0d3883f07ea 0x14640f88e5112a 0x18c4037808500c6)) (q (w 0x73c34988d700b2 0x140400b805303a6 0x428a851d09ba 0x5e00c800f0006) (w 0x3c31e80630cc5 0x107c1b4800113be 0x42029c017084a 0x13e4007863d034e)))))))) (q (q (q (w 0x107c1b4800113be 0x12fa008c017084a 0x19ec5ca83230b9e 0x431e84f907be) (w 0x3c02980110366 0x107c1b4800113be 0x643498017084a 0x18f46c585028023)) (q (w 0x3062029c001035a 0x14c17e801f194a 0x18f40088b950cc6 0x44ef84f9001e) (w 0x5c212841f06d2 0x157424640118032 0x421f844500de 0x19fc15c801e802f))) (q (q (w 0x7a00cc0011922 0x198c2c482b91626 0x18f4278867f172a 0x13b450440538002) (w 0x3c008800100a6 0x463488900801f 0x208a029c6911011 0x28bc0d280598d22)) (q (w 0x22a2031c141028e 0x1a4c40f40678d26 0x1ce34988e480d7 0x201203cc693107d) (w 0x1a4c46b40878d26 0x22e215800e8113 0x17dc61a80a90815 0x11b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2064513),(1,14430101633),(3,1094496220117393614),(5,98967590600843),(6,136351925149754),(7,13892714625),(8,136355146375274),(9,614091710363161846947245572155),(10,136905371951218),(11,4949502224333189880500564592877651),(12,604187283391403069525856682113),(14,76473450479738995181469900),(15,1080962878159519873),(16,157232243359766),(17,35063091929836598069747741),(19,157232243326990),(20,1540279456911474758),(21,2951834874649078054929),(22,1558296054712582170),(23,896343550772709526475916542026),(24,1292580927314640918),(25,136355683246194),(26,3189350970522292770995445530773902925949542426),(29,1558296054712647706),(30,14362820694),(31,14765203601),(32,74962403881174953534431291),(33,1302574),(34,70730314890234916442038401),(35,139104932921557),(36,5718850994255557812241),(37,32342160285471891861487630),(38,1558296054712647754),(39,824247252965064848),(40,2676386180789719082107665388008108795508744274),(41,136349643448344),(42,1540278906820018198),(43,1540279456911474710),(44,136349911883804),(45,1558295504352788506),(47,3394610782212584628246),(49,9150310211024551632923),(50,2821383227403651632271058591972326056456749195),(51,131953878638650),(52,1504246261309063182),(53,131951865372700),(54,1504246261309030414),(55,133057014145138),(56,596758434119136656263451410584),(57,131956026122330),(60,131951999590430),(62,1504245711217672206),(64,16980181152),(65,13490184337),(66,8855419057755753701459),(67,131951596937240),(68,131955757686870),(69,14027448449),(70,72846488431846734121148561),(71,1139547611231649980),(74,1288072926217814033),(76,35063091961364546388115530),(77,1425454),(79,128),(82,1950102071441276945),(85,12765561280206010277917),(87,16980517024),(90,5030616990238028941509873162117179),(91,3547192),(95,1121529364296507506),(97,34760011924705551143452694),(99,626470203545088054866883346576),(101,184170278240270),(105,9335174030110165213393),(107,31435871731111196889571353),(108,963870386419859479),(115,13490135185),(124,136353267327054),(125,136354072633434),(126,1080981022584717456),(130,1139543210836074669),(135,1139543212648005808),(137,770065203435651097029996232726),(141,16980246728),(142,990912328102273183),(147,68610488280743178509344810),(148,34759827313132582266462234),(154,7018340193065288623885293437181978),(156,8966171583096624423118),(167,990912328102273181),(169,708176662587380121594640662619),(172,990912328303599755),(187,121508115734677),(228,92918531571846),(244,990912328638931103),(252,819750800968704134),(265,9335174031209676587160),(272,8634058125027780444298),(318,990912328303370379),(334,1099011913835569335),(347,139102986346675),(371,132506722099376),(373,14765252765),(376,104576031414278396255133725),(389,136351656902713),(390,134704604553414),(397,8707921672962785788108),(399,1288072926217846801),(401,139104932503705),(409,1139543212648169648),(412,1288079525166702606),(432,14499591248083033849922),(442,76473745663672971553325268),(454,118211594166431),(460,8855274911783164182555),(489,599233709292125307270466224332),(492,134700644655253),(503,12322888959833724805134),(506,8855419025868774957083),(526,14610325754071552163856),(548,57491443542417847953778846112267059206),(549,35063091929836598069747738),(635,1139531116342124698),(662,15705358563),(663,16242229475),(664,16242262243),(676,9335174030106943537182),(686,1099011915513651410),(695,7302553858654636807934968194465862),(708,139104597278893),(726,1062978719843696715),(734,1139544310817661106),(742,626470808782878213465190285513),(750,76471531802146809119441040),(762,16175038676),(791,76473450479738993235148974),(797,128657693171867),(827,9187577528733475963032),(853,3547451),(857,3547409),(859,1288077324264357913),(871,837756402579759239),(875,14647165200672710262850),(877,86744375574962615928217629),(879,14942313105852063088706),(884,1085495067773624465),(885,3547439),(893,3547447),(896,9150512881256066572303),(908,2028448957264014187361744988487686),(909,1080944184179867760),(911,3394610777814538117142),(941,3514715),(957,2028466291749516073564784185065478),(960,35063092006408789468790858),(968,9003105606939157643476),(971,35063091988392191936053318),(972,1085497268072218825),(983,1941709),(988,73450951463264431780536494),(994,131955691208861),(998,11437499272096421175318),(1081,13651113095330339184727),(1168,139104530301141),(1170,2028466290842674116885172300431366),(1175,120410953146515),(1188,2028466291749516060052333485178886),(1192,3481959),(1196,124806650757288),(1201,1139547611231781084),(1205,139104933011640),(1215,8855486620551492485288),(1217,851282596570955932),(1222,118211527385238),(1230,2951834874649078087697),(1236,14228791441),(1237,1139547611231568050),(1243,3481935),(1246,16174882976),(1255,3416379),(1268,16980353224),(1281,3449175),(1291,1139531116342476954),(1293,3514655),(1298,136903225057464),(1300,3416411),(1303,136350046101534),(1305,1139547611366039785),(1306,139104932995256),(1308,136353804197974),(1310,139104933011688),(1311,2744607),(1325,1544798451580813394),(1341,3449203),(1356,32342160285471893740576790),(1357,3416435),(1360,34760565381055563587575855),(1377,963870386016215063),(1380,31435871654542306642878486),(1396,1139544862318485724),(1400,7505387898412236316570225952514146),(1401,3481963),(1402,3984978645767281827866),(1404,1414193508872806426),(1405,3416427),(1409,1044962122311188519),(1427,3449191),(1433,990910129750237334),(1435,8634058125577939419334),(1436,133605361377430),(1444,14765252759),(1456,16174973137),(1481,139104597270716),(1482,16712106153),(1483,1094498968359362743),(1491,8634067138824709456076),(1502,10551947485558790660121),(1508,16644964481),(1517,139104597409992),(1533,13959946393),(1539,3514711),(1546,8560329705974331457736),(1548,76473745650166570851860680),(1550,1121529911972389045),(1558,13208337187768711700559),(1559,1089990971021230278),(1563,132506990485680),(1574,73450951463264434129682638),(1580,8929215044004330766538),(1585,1089990971021205705),(1586,1089998118048161993),(1591,127008022716551),(1610,1139547610493149365),(1611,1139539913106481325),(1612,1139547609687875765),(1616,136905506611381),(1618,1139539913106366621),(1620,136904768413865),(1624,1139543212648366292),(1630,1121529911972421813),(1636,1139547611030405333),(1660,1666466560019677234),(1661,9335169527061703000269),(1662,136904701190297),(1665,120960977551507),(1672,1139547610829095133),(1690,1288079523287638030),(1737,9335146996416699236506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1093446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xde433a80410019 0x2342e384fd166e 0x13b400789e9137a 0x106000808b0a2a) (w 0x238c45082ed1541 0x30c3ff88e1111e 0x542a48c951586 0x39c26e803d0082)) (q (w 0xdec1bc836b0106 0xea427c86e90136 0x2a4110800b0812 0x2cdc1ce82e704fe) (w 0x2342ea84fd0b8e 0x14544f484ed137a 0x106000800f0116 0x3ec01980c31471))) (q (q (w 0xcf414c80d90cbe 0x18ec00580410652 0x2a420482210752 0xe74173804504fe) (w 0x19d459b836b06f2 0x2342ea85c70cf2 0x27a44de80e70106 0x13f427684dd001e)) (q (w 0x2e000808b0a2a 0x25ac65e829d0ced 0x10fc042806f0c62 0x1adc35f8a290076) (w 0x2f2426e80010112 0x25fa020c08700e6 0x18c451e8b950aee 0x1c7c04283a900de)))) (q (q (q (w 0x104072806700be 0x1e409b80030112 0x1cc0738083010e 0x2c5e4836900d6) (w 0x13b427c84fd0a02 0x3c000851509ba 0x2fc01940038116 0x202407588968017)) (q (w 0x18c57a400f8d22 0x13f467d4041801a 0x17e3488896808b 0x32045c69111f1) (w 0xd04033408d8682 0x23d2049c1410123 0xd1444a40a18d26 0x2a652d8028814f))) (q (q (w 0x2b60018693118d 0x2c628081af0a31 0x26dc02b877b00d1 0x1b0c1b8836d1406) (w 0x1d4013802b0d82 0x198c5ca801880af 0x1d7c273803a8167 0xeac49286d7028a)) (q (w 0x2f651489b700d2 0x25aa059c0b31791 0xa4467c40bf824a 0x53c0b980670cfe) (w 0x4268843f0a32 0x6a404180808183 0xd1410581f88103 0xe6c2a98347144a))))) (q (q (q (q (w 0x2fc25240838742 0x4d400f40bf985e 0xdb4050877b19fa 0x2fc044836f06e2) (w 0xdac51489b700d2 0x34d44ce86bf0d86 0x3f403583f500ea 0x6b419180790fce)) (q (w 0xc00081a7007e 0x1a4c47788631792 0x1cc28c8515081e 0x121c25580bc807f) (w 0x25402b86bf0d86 0x6cc072807502ce 0x218c000866900f2 0x145420788ef1172))) (q (q (w 0xfc04380730a32 0x1a4c3f3836d06e2 0x186c225806e80af 0x2cc03388950426) (w 0xebc47e8341068a 0x1a4c5e480010752 0x2522059c03f00e6 0x28c02d806100ba)) (q (w 0x1ce439886b31452 0xd1c04d807700d2 0x103c47788630166 0xdb41b880730a2a) (w 0x69403586930fce 0x1ac049851900ae 0x1cc28c8057034a 0xebc00c88fc80af)))) (q (q (q (w 0x1afc514805b0752 0x5c5de8663172a 0x1e403583f50c7a 0x6a405884311352) (w 0x41b780a100ae 0x146428a86931792 0x6601f808700e6 0x5c07280311779)) (q (w 0x1e4035863d1992 0x6a405884311352 0x146428a8bc90002 0xc6072802a802f) (w 0x15e03680770085 0x307410b825712b1 0xdd44b1808f0426 0x1114037896b147a))) (q (q (w 0x1cc5e48001087e 0x137c38c405d8906 0x249402d804d027e 0x38407484af0956) (w 0x280c02e80550052 0x15c39887331452 0xc403c81a500d6 0x6400b87e701fa)) (q (w 0x23bc45c88630006 0x146428a840f0d26 0x5e01f808700e6 0x19c0a08af9014d) (w 0x1ac39c86ab0682 0x103c28c81a500ae 0x6634980730a2a 0x5fc0a3833100cd)))))) (q (q (q (q (q (w 0x6403c81b3133a 0x1bc23480bb018a 0x10f43d783eb12c6 0x2f24000898d0946) (w 0xfc0398519081e 0x1a4c3f3801711ae 0x6628a800301fa 0x3740158b4900f1)) (q (w 0x145420787e70032 0xcbc00f40198d26 0x2f240008c990cfe 0xae42e7801e8063) (w 0x433f867b1832 0x18f43318b951792 0x421b84311352 0x7a02ec5151792))) (q (q (w 0x84c65082ff04ae 0x30bc4b58963011e 0x17407e801906d6 0x401f801711ae) (w 0x14543498bc90006 0x162432e8064802f 0xbf4085801f0e36 0x26a45e480010212)) (q (w 0x6628c81250a2a 0xfe31f82b91725 0x4cc4ce834500f1 0x1294599836b09ae) (w 0x1f9c207892f0032 0x5c34985151352 0xdac02484d68033 0x49403c84a51666)))) (q (q (q (w 0x103c00c8307034e 0x14544d487e70a32 0x2f2400b803f0d26 0x4a444a40198002) (w 0x69c18080790732 0x12603382e51792 0x325c024804f060d 0x31641f083d3194a)) (q (w 0x18c403780190112 0xc01f801f0b12 0x400b85191792 0x6634985151352) (w 0xfe13e8c6f0e35 0x273c0808af91129 0xc7c01c86bf025e 0xfc03c81b30d9e))) (q (q (w 0xcbc09983d900ce 0x135c6818c59066a 0x7c3d783e10d02 0x1bc31f843d0b0e) (w 0x25ac3318665144a 0x14645e480030032 0x26a43f38001002e 0x72200cc6930a2a)) (q (w 0xf640ac812f01fe 0x135c6818c59066e 0x10f43d783e10d02 0xc143328a250432) (w 0x146428a8003035a 0x2e5431881cf03a2 0x31a00fcbc90002 0x4740c78337131a))))) (q (q (q (q (w 0x146428a800309ae 0x2d2459940398002 0x74428c81b30072 0x14544d4801f039e) (w 0x37405287388073 0x1d41d48b3300d2 0x42c0608894807f 0xdac35f84a51536)) (q (w 0x5344ce831f0392 0xfc26b8d030266 0x103c01c81a500f2 0x26a43f380170a32) (w 0x18c403786930a2a 0x2f240008019172a 0xd1c0f1809a8073 0xac0898079059e))) (q (q (w 0x154c07580a106de 0x32a4172820b112a 0xda41cd83a1144a 0xe40448c5907c2) (w 0x2e54318801f010e 0x2f244d487e70032 0x5c28a840f0d26 0xc44c140198002)) (q (w 0x2e4c2c48663172a 0x400c87c50c7a 0x5e00b8bc90006 0x663a689b700ad) (w 0x240d18347012d 0xaec06d8177000a 0x3ac402812b0262 0x21400c805501ba)))) (q (q (q (w 0xe8c1d08a3d00de 0x27a45e480030a26 0x5c276850109f2 0x404087e70112) (w 0x26ac03740098d26 0x154143843f010a 0x1ccc37d8a03059a 0xbb407580570e72)) (q (w 0x2f240048bfb010e 0x1f9c044801709da 0x2634980010102 0x14741d3821500a1) (w 0x9406d812a8033 0x82c1838083000a 0x6428983a30aa6 0x1994037863f010a))) (q (q (w 0x2842bb8a3d0cbe 0x2254004836b06de 0x13e44f484dd1792 0x22400b84ed0a02) (w 0x161a286930002 0x28429f80b70ee9 0xdd42ab85770a42 0x2f244b58a3d05ca)) (q (w 0x5c27c84ed13d2 0x35c44a40098002 0x155c1a383450136 0xc6a00cc0a10d26) (w 0x400b84fd09da 0x197c33a852f0006 0x2fec04380090032 0x2f240448005081e))))))) (q (q (q (q (q (q (w 0x26200fc001002e 0x7c47e83af0a46 0x28400c865f0c36 0x22403984dd1792) (w 0x142078bfb010e 0x2403780850d26 0x66000801709da 0xd1403380231129)) (q (w 0x15dc32f861b0682 0x2f24004806f0032 0x140403584ed00e6 0x400b89e90112) (w 0x6c01b40098d26 0x19941d38553042a 0xdac1b780a10aee 0x142078bfb0012))) (q (q (w 0x5c4f48bc90102 0x15ba002c0890002 0x18443bc80a10a42 0x1b7c1b886310aba) (w 0x11043bd83ab00de 0xb447e843f010a 0x28a459382f10076 0xfd401a86bf0d82)) (q (w 0x1934044800500f2 0x23bc45c88631792 0x27a41c984f909ba 0x1ac27680730d26) (w 0x1600080170a02 0x1ec36b841d00d9 0x26dc01684490756 0x1afc361809d1452)))) (q (q (q (w 0x37409280210366 0x218c21f84430946 0xe4c26e88ef1172 0x19941b5806f00e6) (w 0x147427c8c2f073a 0x27a4001800718c6 0x1e41fa8bc9000a 0x5c280869309da)) (q (w 0xc6c47e40098002 0x1d5c53d86010a46 0x1e41fa80090076 0x140403984fd09ba) (w 0x319429780a100de 0xe7432f86750c36 0x13b40018007185e 0x1434989e909f2))) (q (q (w 0x2600080171792 0x98c03e821d0b59 0x23f41a3809b00ee 0x26dc53d86010a46) (w 0x1d743ac87570dd6 0x2ac04840198fce 0x1ac03984dd0032 0x14bc050806f0a02)) (q (w 0x19d430d836b18ca 0x1c617839d0cbe 0x27a427c84ed0006 0x20400b8bc9000a) (w 0x6600086930012 0x2400c843f0719 0x140038c630a3a 0x400b89e909da))))) (q (q (q (q (w 0x19d403840058006 0x26f44f48b488013 0x662518017832e 0xd040028001007a) (w 0xbaa00dc445087e 0x18c046401f8a02 0x860028001015e 0x2d842fa865d0011)) (q (w 0x431e863f146a 0xc2c0078ac88013 0x32c41a2855700be 0x8e00080af034e) (w 0x26dc03e86910e01 0xc2c00782cd0dee 0x2d40068b9700be 0x4430c83af050e))) (q (q (w 0xd1c04d80230a5a 0x2bc0d38081003e 0x1e64045836f09ba 0x1c51c8b6113d2) (w 0x1400089210bea 0x540198003096e 0x8e002843f0036 0x185405c82b701a9)) (q (w 0x9627c86370902 0x13741a380b50119 0x69c2e380250bea 0x8c019801f015e) (w 0x10fc00d80150002 0x13b40f44015800a 0x6e00080fb015e 0x8e2fa80d30a29)))) (q (q (q (w 0x15ec32f83450011 0x2bc0d3802313d2 0x10fc00a801b0002 0x171c5d34009800a) (w 0x17bc08d40158ba6 0x34442fa40258af6 0x11c0008005004a 0x960008005004a)) (q (w 0x11c016cb610be5 0xc60008005004a 0xc4519857b17b5 0x960008005004a) (w 0x4142bf83470501 0x16c433e85f3186e 0x20400285230b2a 0x1343ac8af30002))) (q (q (w 0x2c0a018c009075e 0x3c02a82cf06d6 0x28e41a2805f0616 0xc4045857318ca) (w 0x1d743ab86fb1406 0x4429883af009a 0x13744f485130b9a 0x2bc0d380090006)) (q (w 0x3ec2fe8001000a 0x120c60a4031804a 0xd0402040358006 0x9405783470136) (w 0x16c41d78001000a 0xc4574867b0022 0x9407d8001000a 0x1d6c010805a8063)))))) (q (q (q (q (q (w 0xebc29186010f3a 0x14ec297801d0022 0x17f402280090006 0x9407d8001000a) (w 0x8201bc0310c36 0x112c0464021804a 0xd1402f861b0042 0x86018802501f6)) (q (w 0x11dc01080191471 0xc4002800116c2 0x1e644f44019804a 0x64010c5150cea) (w 0x1401280370116 0x15ba00cc0310002 0x1e6c1b089510eee 0x194c1cb8359075a))) (q (q (w 0x2a43c086010a6a 0xc6291836f0f2e 0x15142cb825f0085 0x26dc4a88af307de) (w 0x45c1a5403786de 0x154014864f1012 0xc401b87110e9a 0x242f0836f0a46)) (q (w 0x1401280af034e 0xd404540298002 0x14c42d885ef0052 0x2ba433d8a390022) (w 0x10d4235847708a2 0x6c28a85f5081e 0x17f400c84b709da 0x660008005004a)))) (q (q (q (w 0x6e03183af15e9 0x64c21a8d9301f6 0x26c1a0800d015e 0x9400c8033068e) (w 0x400285d30b62 0x3ec09387908053 0x8426e84ed09f2 0x89c00480010a2a)) (q (w 0xd0400683470136 0x9400280190066 0x2d8401489208043 0xcc00280010042) (w 0x43a010c0250032 0x171c295862f0f72 0x128c22985f48053 0x440108b390026))) (q (q (w 0xd1c00b800d0052 0x400280030682 0x4e01280190066 0x248407d85b10035) (w 0x2bc00184f90272 0x640198001000a 0x3ea00bc0250022 0x17d426e84ed016a)) (q (w 0x7c002809b002e 0x341a38001004a 0x3a00bc341004a 0x1dcc6038055068a) (w 0x148451c836f0a7e 0x13f42ab801d000e 0x24842fa8cb109da 0x4c04580170b8e))))) (q (q (q (q (w 0x2400180190066 0x1401280af034e 0xebc07d40098002 0x154457d8ba7005e) (w 0x1afc23b85b10bde 0x25433f868106d6 0x6cc3f583310056 0x14542fa840f0876)) (q (w 0x2bc0048a2f0006 0x440008005008a 0x1b6c0a9400f8a62 0x13b428080fb1046) (w 0x4008800f09ba 0x1f3400682cf03ae 0x38c18580050016 0x24517805f00a6))) (q (q (w 0x27a428985cc801f 0x10ec2ee401389da 0x171c00985150d02 0x2c3e6800d001e) (w 0x38c00080af0006 0xc2c0048a2f00a6 0x1a007c00500be 0x5e2de85f509da)) (q (w 0xa1c00b8691001d 0x40028003059a 0x17c02980e30616 0x3ea007c009145e) (w 0x2c428a815309da 0x1404a87eb0876 0x17c02980e30002 0x286c3488009145e)))) (q (q (q (w 0x2ba2007c00f0df2 0xebc00bc011061a 0x1b0c1b589b700d2 0x3ec09b8d35133a) (w 0x2451780750002 0x1428a840f0bea 0x1a451f831e8033 0x134450b83a90266)) (q (w 0x103c21a801908a2 0x6b441185150bea 0x6c434887eb00ea 0x28bc0008005015e) (w 0x12c00840198012 0x3ec00385cd026e 0x137427689e90a26 0x1fac41180750032))) (q (q (w 0xc0d681b10d22 0x140578009145e 0x4dc41140198002 0x26c03f804b0d22) (w 0x30bc008839d0dd2 0x3ec00381b30b9a 0x13e428089e90a26 0x28bc00184dd09da)) (q (w 0x400280af0012 0xdac00b40078032 0x26dc034806d075e 0x17d451783390d86) (w 0x2419e800d081e 0x6400780070a2a 0x1faa007c001000a 0x5cc34040178d22)))))))) (q (q (q (q (w 0x3ec22884f7002a 0x6cc00b8075001e 0x1c28a85f50876 0x2451780030032) (w 0x1e0008005015e 0xea409980cb00d1 0x22a007c4d1142e 0x26741b78015982a)) (q (w 0x1c51c80030266 0x115c298843b002e 0x11dc33d85ef15d2 0x28bc2078435001e) (w 0x2bc2898b610012 0x5200cc0050002 0x2bec54d8af10a46 0x135c1d480690e62))) (q (q (w 0x14c400885ef0032 0x115c574867b0016 0x28bc001800f08ee 0x10d420780070012) (w 0x2d8400080af0a26 0x6b402c400f800a 0x9c69a80e500a6 0x1484439800a802b)) (q (w 0x2ba400e89210c36 0x1a41d780110b8e 0x1afc3618a9b136e 0x2d8400780fb002a) (w 0xc207842f0a26 0x140578009145e 0x2e0038a390002 0x155c2908c2d0115)))) (q (q (q (w 0x4c658801d189a 0x13f427c80030b8e 0x3ec00a86c1164e 0x28e4005851509da) (w 0x400280af000e 0x162007c009145e 0x28a4007801105e2 0x140407d80150d7e)) (q (w 0x2c28a84dd09da 0x140578009145e 0x2e0038a390002 0x3ec54c833f0019) (w 0x137427680e50022 0x9ec28a80530666 0x26c00b843b0362 0x28e4005807f00ea))) (q (q (w 0x451780af000e 0xb2002c009000a 0x27a42bd865f0cea 0x6000802309f2) (w 0x3e2002c0250009 0x1405680030002 0x13e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h24 h30 h32 h55 h59 h61 h95 h97 h108 h111 h112 h114 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1093446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,Z1985,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z323,Z4030,Z323,Z323⟩,(R Z1229 u96 96),(R Z2166 u108 108),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,Z1430,(R u112 Z2371 112),Z3593⟩,⟨Z735,Z1781,Z2693,Z3805⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,Z2040,Z2969⟩,⟨⟨Z366,Z4055,Z366,Z366⟩,Z1280,(R (R Z2218 u108 108) u111 111),Z3328⟩,⟨(R Z591 u16 16),(R u95 Z1484 95),Z2488,Z3641⟩,⟨(R u95 Z767 95),(R u98 Z1837 98),Z2736,Z3848⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3978,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1074,Z2065,Z3007⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R Z2297 u61 61),Z3463⟩,⟨Z628,(R u127 (R u95 Z1595 95) 127),(R (R Z2616 u55 55) u59 59),Z3703⟩,⟨(R u82 (R u65 Z864 65) 82),Z1886,Z2768,Z3879⟩⟩,⟨⟨⟨Z262,Z4008,Z262,Z262⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,(R u95 Z1384 95),Z2339,Z3536⟩,⟨Z668,(R u34 (R Z1729 u2 2) 34),Z2656,Z3756⟩,⟨Z934,(R u98 Z1932 98),Z2859,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),Z2946⟩,⟨⟨Z341,Z4034,Z341,Z341⟩,Z1236,Z2175,(R u63 Z3265 63)⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,(R Z1443 u96 96),(R u63 Z2396 63),Z3613⟩,⟨(R (R Z747 u16 16) u31 31),Z1791,(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u112 Z2045 112),Z2977⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,(R u18 Z1296 18),Z2226,Z3337⟩,⟨Z608,(R Z1498 u125 125),Z2513,Z3665⟩,⟨(R u112 Z812 112),Z1852,(R Z2749 u119 119),Z3859⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3982,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1100 u24 24) u30 30),Z2083,(R Z3016 u114 114)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1355,(R Z2302 u61 61),Z3488⟩,⟨Z637,(R (R u95 Z1600 95) u96 96),Z2624,Z3718⟩,⟨(R u82 Z901 82),Z1893,Z2782,Z3883⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4014,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1156,(R Z2115 u97 97),Z3177⟩,⟨⟨Z521,Z4131,Z521,Z521⟩,Z1398,(R u112 Z2356 112),Z3542⟩,⟨Z689,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2666,Z3774⟩,⟨Z938,(R u98 Z1943 98),(R (R Z2882 u24 24) u55 55),Z3915⟩⟩⟩,⟨⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u82 Z1008 82),Z2014,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z346,Z4044,Z346,Z346⟩,Z1248,Z2188,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z568,Z1464,(R u63 Z2402 63),Z3617⟩,⟨Z752,(R Z1796 u97 97),Z2710,Z3830⟩⟩,⟨⟨⟨Z159,Z3967,Z159,Z159⟩,Z1053,(R u112 Z2052 112),Z2992⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),Z2233,Z3395⟩,⟨(R Z616 u108 108),Z1536,(R (R Z2539 u97 97) u114 114),Z3682⟩,⟨(R u112 Z821 112),Z1867,Z2753,Z3864⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3993,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z2091,Z3085⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3496⟩,⟨Z657,(R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32),(R Z2643 u119 119),Z3724⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2789,Z3895⟩⟩,⟨⟨⟨Z306,Z4018,Z306,Z306⟩,(R u95 Z1163 95),(R u34 Z2137 34),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z530,Z4151,Z530,Z530⟩,Z1403,Z2361,Z3572⟩,⟨Z698,Z1764,Z2678,Z3789⟩,⟨Z953,Z1955,Z2904,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),Z2030,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z350,Z4049,Z350,Z350⟩,Z1268,(R Z2195 u59 59),Z3319⟩,⟨Z580,(R (R Z1473 u31 31) u61 61),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3632⟩,⟨(R u95 Z758 95),(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3973,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,Z2056,Z2998⟩,⟨⟨(R u65 Z440 65),Z4095,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),Z2277,Z3452⟩,⟨Z624,(R Z1549 u96 96),(R u34 (R u18 Z2561 18) 34),Z3688⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2761,Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3997,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2097,(R Z3094 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4121,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u95 Z1372 95),(R Z2327 u125 125),Z3519⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2652,Z3738⟩,⟨Z922,(R u34 Z1910 34),Z2799,Z3901⟩⟩,⟨⟨⟨Z315,Z4024,Z315,Z315⟩,Z1215,(R u98 Z2152 98),Z3223⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R u32 Z1413 32),(R u112 Z2367 112),Z3578⟩,⟨Z712,Z1777,Z2682,Z3799⟩,⟨Z964,(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),Z1991,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z330,Z4031,Z330,Z330⟩,(R Z1232 u96 96),Z2170,(R Z3229 u128 128)⟩,⟨⟨Z551,Z4161,Z551,Z551⟩,Z1436,Z2374,Z3594⟩,⟨Z737,Z1782,(R Z2694 u114 114),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z2041,Z2971⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4057,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1282,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3331⟩,⟨Z592,(R u95 Z1485 95),Z2499,Z3644⟩,⟨(R Z772 u111 111),(R u98 Z1838 98),Z2745,Z3849⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3979,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,Z2070,Z3010⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,(R Z2299 u61 61),Z3464⟩,⟨Z630,(R u127 (R u95 Z1597 95) 127),(R (R Z2619 u55 55) u59 59),Z3706⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,Z2769,Z3880⟩⟩,⟨⟨⟨Z276,Z4009,Z276,Z276⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2109,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z518,Z4128,Z518,Z518⟩,(R Z1391 u123 123),Z2348,Z3538⟩,⟨Z669,(R u98 Z1735 98),Z2657,Z3763⟩,⟨Z935,(R u98 Z1936 98),Z2871,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z2947⟩,⟨⟨Z342,Z4038,Z342,Z342⟩,Z1239,Z2177,(R u63 Z3266 63)⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,(R Z1445 u96 96),(R u63 Z2398 63),Z3614⟩,⟨(R (R Z748 u16 16) u31 31),Z1792,(R Z2699 u114 114),Z3827⟩⟩,⟨⟨⟨Z139,Z3963,Z139,Z139⟩,Z1044,(R u112 Z2046 112),Z2978⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,(R u18 Z1297 18),Z2227,Z3339⟩,⟨(R Z613 u108 108),Z1533,Z2525,Z3666⟩,⟨Z814,Z1854,(R (R Z2750 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3984,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2086,(R Z3017 u114 114)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R (R Z1363 u31 31) u59 59),Z2307,Z3491⟩,⟨Z652,(R u32 (R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31) 32),Z2630,Z3719⟩,⟨(R u82 Z902 82),Z1894,Z2783,Z3884⟩⟩,⟨⟨⟨Z300,Z4015,Z300,Z300⟩,(R u95 Z1157 95),Z2117,Z3194⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,(R u32 Z1399 32),(R u112 Z2357 112),Z3543⟩,⟨(R (R Z694 u16 16) u30 30),Z1746,Z2670,Z3784⟩,⟨Z940,(R u98 Z1944 98),(R (R Z2883 u24 24) u55 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),Z2017,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z347,Z4045,Z347,Z347⟩,Z1259,(R Z2191 u59 59),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z569,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u112 Z2476 112),Z3618⟩,⟨(R u95 Z753 95),Z1799,Z2719,Z3832⟩⟩,⟨⟨⟨Z175,Z3969,Z175,Z175⟩,Z1058,Z2053,Z2994⟩,⟨⟨(R u1 Z423 1),Z4081,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),Z2239,Z3399⟩,⟨Z618,Z1545,(R u34 (R u18 Z2551 18) 34),Z3683⟩,⟨(R Z824 u96 96),Z1872,Z2755,Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3994,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2093,Z3088⟩,⟨⟨Z498,Z4118,Z498,Z498⟩,(R u95 Z1368 95),(R Z2324 u111 111),Z3505⟩,⟨Z659,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),(R (R Z2645 u119 119) u123 123),Z3733⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),Z2793,Z3896⟩⟩,⟨⟨⟨Z308,Z4020,Z308,Z308⟩,(R u95 Z1169 95),Z2140,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z531,Z4153,Z531,Z531⟩,Z1404,Z2362,Z3574⟩,⟨Z700,Z1765,Z2679,Z3791⟩,⟨Z961,Z1958,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,(R Z2032 u48 48),Z2965⟩,⟨⟨Z351,Z4051,Z351,Z351⟩,Z1271,(R Z2196 u59 59),Z3321⟩,⟨(R Z586 u16 16),(R u95 Z1474 95),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3633⟩,⟨Z761,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3975,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R u112 Z2057 112),Z3001⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),Z2283,Z3458⟩,⟨Z625,(R Z1550 u96 96),Z2594,Z3690⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2762,Z3875⟩⟩,⟨⟨⟨Z244,Z3998,Z244,Z244⟩,Z1126,Z2100,(R Z3096 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4122,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u95 Z1373 95),(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨Z665,(R u34 (R u1 Z1668 1) 34),Z2653,Z3739⟩,⟨Z924,(R u34 Z1912 34),(R Z2802 u114 114),Z3902⟩⟩,⟨⟨⟨Z318,Z4026,Z318,Z318⟩,Z1218,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,Z1414,(R u112 Z2368 112),Z3579⟩,⟨Z713,Z1778,Z2690,Z3800⟩,⟨Z965,(R Z1982 u55 55),(R Z2911 u128 128),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z986 18),(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z336,Z4032,Z336,Z336⟩,(R Z1233 u96 96),Z2171,(R u63 Z3235 63)⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,Z1440,Z2380,Z3595⟩,⟨Z739,Z1789,(R Z2695 u114 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3960,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u112 Z2042 112),Z2972⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4059,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1287,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3333⟩,⟨Z597,(R u95 Z1487 95),Z2511,Z3651⟩,⟨(R u112 Z807 112),(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2076,(R Z3012 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R Z2300 u61 61),Z3465⟩,⟨Z631,(R u127 (R u95 Z1598 95) 127),(R (R Z2620 u55 55) u59 59),Z3708⟩,⟨(R u18 Z890 18),Z1888,Z2776,Z3881⟩⟩,⟨⟨⟨Z281,Z4010,Z281,Z281⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R Z2112 u97 97),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z519,Z4129,Z519,Z519⟩,Z1394,Z2349,Z3539⟩,⟨Z670,(R u98 Z1736 98),Z2664,Z3765⟩,⟨Z936,(R u98 Z1937 98),(R Z2880 u55 55),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z2948⟩,⟨⟨Z344,Z4039,Z344,Z344⟩,Z1242,Z2179,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z559,Z4166,Z559,Z559⟩,(R Z1446 u96 96),(R u63 Z2399 63),Z3615⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1794 u97 97),Z2700,Z3828⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,Z1046,Z2047,Z2990⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R u18 Z1303 18),Z2231,Z3341⟩,⟨(R Z614 u108 108),Z1534,(R (R Z2537 u97 97) u114 114),Z3670⟩,⟨(R u112 Z816 112),Z1855,(R Z2751 u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2088,Z3071⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,(R (R Z1364 u31 31) u59 59),Z2309,Z3493⟩,⟨Z653,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3721⟩,⟨(R u82 Z903 82),Z1898,Z2787,Z3885⟩⟩,⟨⟨⟨Z303,Z4016,Z303,Z303⟩,Z1158,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,(R u32 Z1400 32),(R u112 Z2358 112),Z3560⟩,⟨(R (R Z695 u16 16) u30 30),Z1751,Z2671,Z3786⟩,⟨Z950,(R u98 Z1948 98),(R (R Z2884 u24 24) u55 55),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),Z2021,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z348,Z4046,Z348,Z348⟩,Z1260,(R Z2193 u59 59),Z3317⟩,⟨Z574,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3619⟩,⟨Z755,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨Z185,Z3970,Z185,Z185⟩,Z1059,(R u112 Z2054 112),Z2995⟩,⟨⟨(R u1 Z426 1),Z4083,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),Z2243,Z3434⟩,⟨Z621,Z1546,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,Z2756,Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3995,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2094,(R Z3092 u59 59)⟩,⟨⟨(R Z506 u66 66),Z4119,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1369,(R (R Z2325 u111 111) u125 125),Z3510⟩,⟨Z660,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R (R Z2646 u119 119) u123 123),Z3735⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1903 u97 97),Z2794,Z3897⟩⟩,⟨⟨⟨Z309,Z4022,Z309,Z309⟩,(R Z1178 u119 119),(R u98 Z2148 98),Z3220⟩,⟨⟨Z539,Z4154,Z539,Z539⟩,(R u32 Z1407 32),Z2363,Z3575⟩,⟨Z701,Z1768,Z2680,Z3792⟩,⟨Z962,Z1973,(R (R Z2907 u119 119) u128 128),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R Z2037 u48 48),Z2966⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,Z1274,Z2211,Z3325⟩,⟨(R Z588 u16 16),(R u95 Z1476 95),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3635⟩,⟨(R u95 Z762 95),(R u98 Z1828 98),Z2732,Z3840⟩⟩,⟨⟨⟨Z194,Z3976,Z194,Z194⟩,Z1070,Z2060,Z3003⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),Z2289,Z3460⟩,⟨Z626,(R u127 (R u95 Z1592 95) 127),Z2598,Z3691⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,Z2763,Z3876⟩⟩,⟨⟨⟨Z249,Z4006,Z249,Z249⟩,Z1129,Z2102,Z3112⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,(R u95 Z1379 95),Z2329,Z3524⟩,⟨Z666,(R u34 (R u1 Z1669 1) 34),Z2654,Z3741⟩,⟨Z925,(R u34 Z1922 34),(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨Z319,Z4028,Z319,Z319⟩,Z1224,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1424,(R u112 Z2369 112),Z3589⟩,⟨Z720,Z1779,Z2691,Z3801⟩,⟨Z966,(R Z1983 u55 55),Z2912,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u24 24),(R Z2006 u111 111),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z340,Z4033,Z340,Z340⟩,Z1235,Z2172,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,(R Z1441 u96 96),(R u63 Z2394 63),Z3596⟩,⟨(R (R Z745 u16 16) u31 31),Z1790,(R Z2696 u114 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,Z2043,Z2975⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4060,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z603,Z1490,Z2512,Z3661⟩,⟨(R u112 Z810 112),(R Z1850 u108 108),(R (R Z2748 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3981,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),Z2077,(R Z3015 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1343,(R Z2301 u61 61),Z3467⟩,⟨Z634,(R u127 (R u95 Z1599 95) 127),Z2623,Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z2781,Z3882⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4012,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z520,Z4130,Z520,Z520⟩,(R u32 Z1395 32),(R Z2355 u48 48),Z3540⟩,⟨Z671,(R u98 Z1739 98),Z2665,Z3773⟩,⟨Z937,(R u98 Z1942 98),(R (R Z2881 u24 24) u55 55),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3943,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),Z2011,Z2958⟩,⟨⟨Z345,Z4040,Z345,Z345⟩,Z1247,Z2183,(R u63 Z3269 63)⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1447,(R u63 Z2401 63),Z3616⟩,⟨Z751,(R Z1795 u97 97),Z2707,Z3829⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,Z1048,(R u112 Z2051 112),Z2991⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1311 u30 30),Z2232,Z3384⟩,⟨(R Z615 u108 108),Z1535,(R (R Z2538 u97 97) u114 114),Z3680⟩,⟨(R u112 Z818 112),Z1866,(R (R Z2752 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2089,Z3083⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R (R Z1366 u31 31) u59 59),Z2311,Z3495⟩,⟨Z654,(R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3722⟩,⟨(R u82 Z906 82),(R Z1899 u97 97),Z2788,Z3886⟩⟩,⟨⟨⟨Z304,Z4017,Z304,Z304⟩,(R u95 Z1160 95),(R u34 Z2125 34),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z525,Z4145,Z525,Z525⟩,(R u32 Z1401 32),(R u112 Z2359 112),Z3564⟩,⟨(R (R Z697 u16 16) u30 30),Z1763,Z2673,Z3787⟩,⟨Z952,(R u98 Z1950 98),Z2897,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),Z2027,(R Z2962 u123 123)⟩,⟨⟨Z349,Z4048,Z349,Z349⟩,Z1265,(R Z2194 u59 59),Z3318⟩,⟨Z575,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3620⟩,⟨(R u95 Z756 95),(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3971,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1064,(R u112 Z2055 112),Z2997⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2276,Z3451⟩,⟨Z622,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z2757,Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3996,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z2096,(R Z3093 u59 59)⟩,⟨⟨(R Z507 u66 66),Z4120,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1370,(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z2647,Z3737⟩,⟨Z917,Z1905,Z2795,Z3900⟩⟩,⟨⟨⟨Z310,Z4023,Z310,Z310⟩,Z1212,(R u98 Z2151 98),Z3222⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,(R u32 Z1412 32),Z2365,Z3577⟩,⟨Z704,Z1770,Z2681,Z3794⟩,⟨Z963,Z1976,(R (R Z2909 u119 119) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3957,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1025,(R u112 Z2039 112),Z2968⟩,⟨⟨Z357,Z4054,Z357,Z357⟩,Z1277,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3327⟩,⟨(R Z590 u16 16),Z1478,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3639⟩,⟨(R u95 Z764 95),(R u98 Z1829 98),Z2733,Z3841⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3977,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1072,Z2064,Z3004⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),Z2291,Z3462⟩,⟨Z627,(R u127 (R u95 Z1594 95) 127),(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,Z2767,Z3877⟩⟩,⟨⟨⟨Z261,Z4007,Z261,Z261⟩,Z1141,Z2103,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z515,Z4125,Z515,Z515⟩,Z1381,Z2338,Z3528⟩,⟨Z667,(R u34 Z1719 34),Z2655,Z3745⟩,⟨Z926,(R u34 Z1924 34),(R Z2805 u114 114),Z3907⟩⟩,⟨⟨⟨Z320,Z4029,Z320,Z320⟩,Z1227,(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,Z1429,(R u112 Z2370 112),Z3591⟩,⟨Z722,Z1780,Z2692,Z3803⟩,⟨Z967,(R Z1984 u55 55),Z2922,Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
