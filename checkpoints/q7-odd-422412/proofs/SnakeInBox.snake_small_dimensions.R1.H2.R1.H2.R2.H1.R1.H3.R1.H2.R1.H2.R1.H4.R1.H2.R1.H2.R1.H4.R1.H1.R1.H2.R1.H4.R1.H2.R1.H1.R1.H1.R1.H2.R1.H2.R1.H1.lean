import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2570515 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906218155) (lf 68725718605909) (lf 3539291)) (node (lf 3154239499) (lf 1499191) (lf 9224444023324234498218) (lf 85772107743256)) (node (lf 12282175639) (lf 1441952) (lf 2056315) (lf 12214550582)) (node (lf 10805813393) (lf 53331750412365) (lf 3457297) (lf 10805813393))) (node (node (lf 4765048839) (lf 131403519221927) (lf 1826911) (lf 3285391)) (node (lf 927837190414786698) (lf 1405154423310975000) (lf 138554371571884) (lf 95667980976156)) (node (lf 3959660571) (lf 1630343) (lf 16846250171) (lf 13825065027)) (node (lf 1859747) (lf 114912791199888) (lf 3309861) (lf 1859747))) (node (node (lf 84122371432583) (lf 97318457409680) (lf 123710025212065) (lf 3219847)) (node (lf 7674638256168252833928) (lf 1126002723126591642) (lf 70926083956785) (lf 12482723875)) (node (lf 1286173) (lf 128656686538890) (lf 1056887) (lf 15704342618)) (node (lf 12282290311) (lf 14832804051) (lf 3473723) (lf 12282290311))) (node (node (lf 13624500363) (lf 102816619585683) (lf 1958055) (lf 83572547584016)) (node (lf 29139004497941) (lf 139100906021045) (lf 16309313747) (lf 16912449571)) (node (lf 1812127759) (lf 1695823) (lf 3195139) (lf 16241279088)) (node (lf 129204361732267) (lf 53332287234073) (lf 3162443) (lf 129204361732267)))) (node (node (node (lf 1204359) (lf 12684992653) (lf 139103322218709) (lf 3473761)) (node (lf 43433863536647) (lf 65424633258007) (lf 9224444022773874507946) (lf 100065759117336)) (node (lf 1253401) (lf 680003) (lf 8389615675) (lf 12214730806)) (node (lf 123705863905425) (lf 62128917192783) (lf 3211543) (lf 123705863905425))) (node (node (lf 11208302727) (lf 1071953480082833550) (lf 6376087631) (lf 3482023)) (node (lf 82208726765350394861289480) (lf 11585104750433446281242) (lf 7584210991) (lf 113260167282716)) (node (lf 50031738724379) (lf 1663051) (lf 14020102025499227553884) (lf 917571)) (node (lf 10773348927599370633250) (lf 63228026200147) (lf 3359023) (lf 10773348927599370633250))) (node (node (lf 5033271307) (lf 63225878454323) (lf 1013431976714698912) (lf 3473789)) (node (lf 3422773267) (lf 33539064438813) (lf 111225898279995991998988336) (lf 13825761358)) (node (lf 85837127537679366701088780) (lf 7315497035) (lf 974959) (lf 15033213024)) (node (lf 2751782921) (lf 14832803989) (lf 3309885) (lf 2751782921))) (node (node (lf 42333143965709) (lf 8929061901273753084066) (lf 130857051930790) (lf 95667175669776)) (node (lf 954862087250813074) (lf 12685058205) (lf 1126033512673722546) (lf 11677491246)) (node (lf 1288081172622131214) (lf 61028197556239) (lf 3350935) (lf 1288081172622131214)) (node (lf 129205167055019) (lf 51133398212635) (lf 3408207) (lf 129205167055019)))) (node (node (node (lf 1335443) (lf 26941189349391) (lf 139103322218653) (lf 3162467)) (node (lf 113809185431691) (lf 11437512780695877238806) (lf 68726792478797) (lf 123155503644696)) (node (lf 720660063086346376) (lf 11953940565911115726914) (lf 8255266907) (lf 113262180548666)) (node (lf 1335331) (lf 62127843418129) (lf 3408159) (lf 1335331))) (node (node (lf 13355835527) (lf 26941189333009) (lf 15101321423) (lf 3391859)) (node (lf 88520417992845) (lf 138001394393259) (lf 1958123) (lf 128653330300956)) (node (lf 6107127819) (lf 50033081278475) (lf 16980599021) (lf 123159127523406)) (node (lf 12081004706) (lf 16309199059) (lf 3522863) (lf 12081004706))) (node (node (lf 5033385995) (lf 63225878437907) (lf 13060808269526108487714) (lf 3383707)) (node (lf 14161191059) (lf 68723570745373) (lf 65428660183123) (lf 15033720928)) (node (lf 121506840682637) (lf 15906480331) (lf 1958111) (lf 138553498501216)) (node (lf 58827026571307) (lf 14161600663) (lf 3195205) (lf 58827026571307))) (node (node (lf 112711552868493) (lf 1482805) (lf 109412288176133265261609034) (lf 113259361976336)) (node (lf 1677910023) (lf 16980091037) (lf 16980533461) (lf 11677769774)) (node (lf 2214830097) (lf 100949364644899552838074382) (lf 3547567) (lf 2214830097)) (node (lf 8633859947400709554314) (lf 104576584825608357357961242) (lf 3162451) (lf 8633859947400709554314)))) (node (node (node (lf 4764803079) (lf 11142328842871013425166) (lf 1008927826794610844) (lf 3391851)) (node (lf 113811198697611) (lf 12282282134) (lf 130307900154029) (lf 133051108442136)) (node (lf 87971199090824) (lf 1468213065706651654) (lf 16980599019) (lf 128655343566906)) (node (lf 811043) (lf 123709085573325) (lf 3522847) (lf 811043))) (node (node (lf 13745036271623) (lf 11879702701) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 114910844690577) (lf 846779546229620890) (lf 1958063) (lf 11677319203)) (node (lf 102814874558611) (lf 113813212455051) (lf 16980484285) (lf 133054732320846)) (node (lf 10846928731713944436742) (lf 1744981) (lf 3522871) (lf 10846928731713944436742))) (node (node (lf 11476787339) (lf 100617462112403) (lf 893029) (lf 3506559)) (node (lf 12013756563) (lf 12685107373) (lf 13651140118578511626290) (lf 917539)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 8657969249) (lf 16912449637)) (node (lf 58827831861259) (lf 14094483606) (lf 3342661) (lf 58827831861259))) (node (node (lf 1140973575) (lf 12685058227) (lf 131407546245291) (lf 128652524994576)) (node (lf 10256632912558071889926) (lf 12685025441) (lf 1745077) (lf 138550143057966)) (node (lf 6509830161) (lf 8781650092566125297806) (lf 3457291) (lf 6509830161)) (node (lf 3020251149) (lf 53332555817045) (lf 3359067) (lf 3020251149))))) (node (node (node (node (lf 155655) (lf 12685025453) (lf 68725718605853) (lf 3318163)) (node (lf 5301723147) (lf 31339772796967) (lf 8781713157805590528170) (lf 10200834072)) (node (lf 12282159251) (lf 12617908384) (lf 8389615731) (lf 123157516910646)) (node (lf 123705863938193) (lf 53331750412361) (lf 3490065) (lf 123705863938193))) (node (node (lf 79187223900077411688054791) (lf 96218744414351) (lf 6510338139) (lf 3375473)) (node (lf 927837190414786694) (lf 1531963) (lf 1957999) (lf 100066027552796)) (node (lf 6107144219) (lf 5973286983) (lf 1135045111048913082) (lf 737347)) (node (lf 827433) (lf 123159329751184) (lf 3326245) (lf 827433))) (node (node (lf 9664798854) (lf 1466419) (lf 123709890896033) (lf 3375485)) (node (lf 1204243) (lf 1548349) (lf 13577380161132323242064) (lf 12483584058)) (node (lf 33537051025421) (lf 1679437) (lf 1056879) (lf 917594)) (node (lf 819750800901554310) (lf 1745107) (lf 3506491) (lf 819750800901554310))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 1630375) (lf 85771570872336)) (node (lf 46731190542357) (lf 103916399599773) (lf 16309313715) (lf 16912769148)) (node (lf 10551960966120767406094) (lf 44535523139655) (lf 3227907) (lf 16912449648)) (node (lf 102815948431499) (lf 1549291054346960968) (lf 3244363) (lf 102815948431499)))) (node (node (node (lf 1335431) (lf 15906349229) (lf 123709890928797) (lf 3490145)) (node (lf 5301985295) (lf 65424633159703) (lf 1941613) (lf 102264782405656)) (node (lf 84628054144109948558278664) (lf 811075) (lf 8255332459) (lf 133053121708086)) (node (lf 15100813465) (lf 53331750412305) (lf 3424537) (lf 15100813465))) (node (node (lf 13355786375) (lf 1071952929991475342) (lf 778331) (lf 3506545)) (node (lf 82209907356971112272592904) (lf 11585104750433446215706) (lf 7449960527) (lf 10469720092)) (node (lf 3959644179) (lf 50033081294923) (lf 14020102025499227553852) (lf 16241279043)) (node (lf 1417379) (lf 63228026183699) (lf 3408175) (lf 1417379))) (node (node (lf 1812062219) (lf 32439284424723) (lf 123709957996704) (lf 3506557)) (node (lf 82814444134824463330082835) (lf 68723570860077) (lf 13577380161132323012656) (lf 737315)) (node (lf 85837127663781805736280084) (lf 5167996941) (lf 14093889000144529899614) (lf 128657893703776)) (node (lf 3825606697) (lf 1745045) (lf 3350935) (lf 3825606697))) (node (node (lf 9887797121271134789642) (lf 8929043885775664726162) (lf 1925227) (lf 100065222246416)) (node (lf 954862087519248530) (lf 16980091061) (lf 2072819) (lf 113261375242286)) (node (lf 1288081172219478030) (lf 100949364644900102929465414) (lf 3449251) (lf 1288081172219478030)) (node (lf 129204361715851) (lf 50033349713947) (lf 3457359) (lf 129204361715851)))) (node (node (node (lf 89070240874630) (lf 25841409253391) (lf 139103053717661) (lf 3309923)) (node (lf 96216999387271) (lf 100617327796375) (lf 68726792478765) (lf 10201374744)) (node (lf 87971199107220) (lf 1745101) (lf 8255266875) (lf 12482986042)) (node (lf 319523) (lf 62128917192777) (lf 3440927) (lf 319523))) (node (node (lf 11208417415) (lf 62125695688745) (lf 1827023) (lf 3424627)) (node (lf 97317584773263) (lf 102816351084699) (lf 16040943823) (lf 10469900316)) (node (lf 6107389979) (lf 58829174300683) (lf 16980599005) (lf 13825253454)) (node (lf 1368103) (lf 14295916691) (lf 3162419) (lf 1368103))) (node (node (lf 80396297311661228071944203) (lf 92487031301390908245950482) (lf 16309379299) (lf 3408255)) (node (lf 10403111059) (lf 11658900734477227950124) (lf 65428660052019) (lf 1335397)) (node (lf 121508719730837) (lf 13758980237) (lf 16779165918) (lf 15704342629)) (node (lf 32438747488267) (lf 14966907031) (lf 3227973) (lf 32438747488267))) (node (node (lf 918820095555379338) (lf 3825639475) (lf 109412288176133265261609002) (lf 9664413712)) (node (lf 3691192343) (lf 139100905971869) (lf 16980533429) (lf 128654538260526)) (node (lf 6509830173) (lf 8781650092566125297862) (lf 3383707) (lf 6509830173)) (node (lf 8633913990596238000266) (lf 104576584825608357357895706) (lf 3342675) (lf 8633913990596238000266)))) (node (node (node (lf 1543626759) (lf 11142328842320922066958) (lf 1135030266232471708) (lf 3457387)) (node (lf 113811198697607) (lf 100617260679318) (lf 139104127393965) (lf 138548666662936)) (node (lf 1269787) (lf 1695943) (lf 16980598971) (lf 12483166266)) (node (lf 1368227) (lf 123709085573265) (lf 3178789) (lf 1368227))) (node (node (lf 22541666230281) (lf 97318524526737) (lf 106390194929471084095537184) (lf 3342711)) (node (lf 6493974569610265067656) (lf 1126003273486450858) (lf 16040714415) (lf 11678277678)) (node (lf 102814874558603) (lf 129206509461643) (lf 16980353213) (lf 138552290541646)) (node (lf 100617059360903) (lf 5973385299) (lf 3211577) (lf 100617059360903))) (node (node (lf 13624270987) (lf 133602945179827) (lf 1859783) (lf 3539327)) (node (lf 14161240211) (lf 12685107357) (lf 111830139851395168316571698) (lf 1335408)) (node (lf 2214813719) (lf 15906611405) (lf 1729453183732678752) (lf 15704391786)) (node (lf 90067113590792198824411146) (lf 14899789974) (lf 3162439) (lf 90067113590792198824411146))) (node (node (lf 3154255887) (lf 1482931) (lf 138004481728715) (lf 9664593936)) (node (lf 100615582834835) (lf 1540272) (lf 138554707181748) (lf 102266795671606)) (node (lf 18143888220177) (lf 8781650092566125265038) (lf 3244301) (lf 18143888220177)) (node (lf 4094042157) (lf 53332555817037) (lf 3391835) (lf 4094042157))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879686285) (lf 68725987057749) (lf 3375457)) (node (lf 3154239495) (lf 30239992635415) (lf 9224444023324234301610) (lf 10939990040)) (node (lf 12282159239) (lf 581699) (lf 8389615723) (lf 12214640694)) (node (lf 15100813469) (lf 62127843434569) (lf 3522833) (lf 15100813469))) (node (node (lf 9597689991) (lf 1071953480082866342) (lf 6510338127) (lf 3408241)) (node (lf 1187857) (lf 33539064422427) (lf 7584211051) (lf 102265050841116)) (node (lf 50029725442067) (lf 4899528713) (lf 2072701) (lf 15033172035)) (node (lf 827437) (lf 123159329734800) (lf 3211559) (lf 827437))) (node (node (lf 10201669766) (lf 32439284441139) (lf 123709958095056) (lf 3391869)) (node (lf 3422740499) (lf 33539064504349) (lf 13577380161132323242032) (lf 1335363)) (node (lf 51131384569869) (lf 5436448843) (lf 1007735) (lf 16241279066)) (node (lf 3288670247) (lf 14295916693) (lf 3522875) (lf 3288670247))) (node (node (lf 15944059559947) (lf 133603213598867) (lf 15235342503) (lf 9663963152)) (node (lf 86321931657363) (lf 139100906021037) (lf 16309182643) (lf 100067235512366)) (node (lf 1288081172622163990) (lf 61028331806795) (lf 3293443) (lf 138554706460786)) (node (lf 129205167038635) (lf 1549287205720621080) (lf 3342667) (lf 129205167038635)))) (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 139103322218701) (lf 3514795)) (node (lf 81605370723237347941498886) (lf 11437512781245968695318) (lf 68727060930667) (lf 113259898847256)) (node (lf 84628054252200188107210772) (lf 827465) (lf 8255332443) (lf 138550679928886)) (node (lf 15100813457) (lf 62127843434513) (lf 3391773) (lf 15100813457))) (node (node (lf 10134610055) (lf 1450033) (lf 778319) (lf 3539313)) (node (lf 82209907429036952849072140) (lf 11585104749883086422042) (lf 7449960495) (lf 123155772080156)) (node (lf 6107127827) (lf 58829174317131) (lf 14020102025499227422780) (lf 16912449603)) (node (lf 1482915) (lf 12470404363979179180050) (lf 3457327) (lf 1482915))) (node (node (lf 2885804043) (lf 63225878470707) (lf 1859683) (lf 3539325)) (node (lf 10134659219) (lf 68723570860061) (lf 13577380161132188794928) (lf 1335386)) (node (lf 85837127663781805736280076) (lf 14027432139) (lf 2056431) (lf 15033303136)) (node (lf 1400875) (lf 14967005383) (lf 3547567) (lf 1400875))) (node (node (lf 95118293049483) (lf 8929061900174174208146) (lf 59930564976683) (lf 102264245534736)) (node (lf 1237015) (lf 12684992669) (lf 1990869) (lf 11677679662)) (node (lf 1318945) (lf 100949364644900102929465358) (lf 3482023) (lf 1318945)) (node (lf 129205167022219) (lf 67626072629275) (lf 3490127) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 11142328842871013457958) (lf 139103053652125) (lf 3342691)) (node (lf 113809185431687) (lf 12282380454) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 84122707067016) (lf 1736908) (lf 8255135803) (lf 123157785346106)) (node (lf 352291) (lf 62127843385361) (lf 3473695) (lf 352291))) (node (node (lf 13355901063) (lf 62125695688721) (lf 1843297) (lf 3506547)) (node (lf 114909770817679) (lf 138001260109979) (lf 16040943791) (lf 133051376877596)) (node (lf 50031738707987) (lf 99740291179273090748661770) (lf 139105067049149) (lf 128656685744206)) (node (lf 30239724216359) (lf 16309182611) (lf 3309875) (lf 30239724216359))) (node (node (lf 10403029131) (lf 92487031319405306755432466) (lf 133056612294818) (lf 3441023)) (node (lf 12013723795) (lf 11658900734476825231388) (lf 13651140118578511757394) (lf 15704342563)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 8658067569) (lf 917605)) (node (lf 58827831894059) (lf 14899888326) (lf 3260741) (lf 58827831894059))) (node (node (lf 918828892453707914) (lf 4094074931) (lf 109412288176133265261412394) (lf 123154966773776)) (node (lf 3691175955) (lf 139100905906333) (lf 2072789) (lf 11677859886)) (node (lf 2214797329) (lf 8191291231262545068174) (lf 3424519) (lf 2214797329)) (node (lf 1417261) (lf 104576584825607806998102042) (lf 3178841) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 97318524510375) (lf 1135030266232406172) (lf 3539307)) (node (lf 783705509597364358) (lf 31339772813337) (lf 138554371817676) (lf 10469269532)) (node (lf 1946378259) (lf 13893165191) (lf 16846315755) (lf 133053390143546)) (node (lf 1400995) (lf 123709085556881) (lf 3195173) (lf 1400995))) (node (node (lf 40133852274697) (lf 11879702673) (lf 106390194929471084095471648) (lf 3449251)) (node (lf 7674638256168252850316) (lf 1126003273486450842) (lf 62129856946257) (lf 12214255651)) (node (lf 85772310036618) (lf 113263389532298) (lf 1139548160517701820) (lf 15033172058)) (node (lf 12282355879) (lf 6241820755) (lf 3359035) (lf 12282355879))) (node (node (lf 11476885643) (lf 102816485367955) (lf 1859751) (lf 3277185)) (node (lf 14161436819) (lf 16980091067) (lf 16846315731) (lf 16241279011)) (node (lf 2214813711) (lf 14832738445) (lf 3162371) (lf 133056611369066)) (node (lf 102816082665643) (lf 122059885166742) (lf 3211591) (lf 102816082665643))) (node (node (lf 5301739535) (lf 12685058197) (lf 138004481532075) (lf 133050571571216)) (node (lf 10268893331) (lf 1540256) (lf 7986896951) (lf 12214362166)) (node (lf 88521223381137) (lf 8781650092016033906830) (lf 3326221) (lf 88521223381137)) (node (lf 11879686315) (lf 68725987057755) (lf 3473755) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 68725987057693) (lf 3408225)) (node (lf 5301723143) (lf 65424633258023) (lf 9224435015574619766954) (lf 95667712540696)) (node (lf 819738705199775878) (lf 614467) (lf 8389615707) (lf 128655075131446)) (node (lf 10805780625) (lf 44535523123217) (lf 3424531) (lf 10805780625))) (node (node (lf 10134560903) (lf 1071953480082866318) (lf 794719) (lf 3457393)) (node (lf 26940249612303) (lf 11585104750433446281258) (lf 7584211023) (lf 10469531676)) (node (lf 50029725442059) (lf 5973352521) (lf 68726792364093) (lf 15704342595)) (node (lf 827445) (lf 1728595) (lf 3309867) (lf 827445))) (node (node (lf 1138699) (lf 63225610018867) (lf 123709958095008) (lf 3416479)) (node (lf 5570224147) (lf 68723570860085) (lf 13577312605488510795824) (lf 13825064995)) (node (lf 85835946946058649289785356) (lf 6241755211) (lf 1007727) (lf 16912449626)) (node (lf 3825541159) (lf 1810645) (lf 3277117) (lf 3825541159))) (node (node (lf 24740957921293) (lf 6863008549520194945170) (lf 16040648871) (lf 10939924496)) (node (lf 99516071190675) (lf 139100906021021) (lf 138005018599635) (lf 102266258800686)) (node (lf 1288081172622163982) (lf 61028331806735) (lf 3326211) (lf 1288081172622163982)) (node (lf 102816082649227) (lf 51133398278219) (lf 3359055) (lf 102816082649227)))) (node (node (node (lf 1335435) (lf 1433647) (lf 123709890863261) (lf 3539297)) (node (lf 96216999387275) (lf 11437512781245968597014) (lf 62129722712141) (lf 10201284632)) (node (lf 84628054252200188107210760) (lf 827469) (lf 8255332411) (lf 12482797626)) (node (lf 1008894837687255184) (lf 62128917192781) (lf 3359007) (lf 1008894837687255184))) (node (node (lf 11208351879) (lf 62125695688749) (lf 1843423) (lf 3359091)) (node (lf 82209907429036952849072136) (lf 103916399648939) (lf 7449731119) (lf 10469810204)) (node (lf 3959644171) (lf 58829979639883) (lf 114852675792889672121417788) (lf 13825163342)) (node (lf 1482925) (lf 12470512450370236071954) (lf 3506479) (lf 1482925))) (node (node (lf 5033287691) (lf 63225610002451) (lf 13060772240729089523746) (lf 3359103)) (node (lf 12013707411) (lf 68723570810909) (lf 1990771) (lf 15033172003)) (node (lf 121506840682651) (lf 14832738507) (lf 2056415) (lf 133055940280416)) (node (lf 32438747504683) (lf 14967005335) (lf 3178821) (lf 32438747504683))) (node (node (lf 112711552835723) (lf 8929061901273685835922) (lf 58830516477995) (lf 9664225296)) (node (lf 1677910035) (lf 16980091053) (lf 1990837) (lf 123156980039726)) (node (lf 2214830105) (lf 100949364644900102929432590) (lf 3514795) (lf 2214830105)) (node (lf 6862972516324592599178) (lf 104576584825608357357961290) (lf 3539279) (lf 6862972516324592599178)))) (node (node (node (lf 2617319431) (lf 11142328842871013457934) (lf 1135030266232471756) (lf 3359083)) (node (lf 113811198713999) (lf 12282380438) (lf 139104127639725) (lf 10201464856)) (node (lf 87971199107208) (lf 1630279) (lf 16980599027) (lf 12483076154)) (node (lf 417827) (lf 62128917192721) (lf 3490079) (lf 417827))) (node (node (lf 13356032135) (lf 62125695672337) (lf 53332555800657) (lf 3539315)) (node (lf 114910844559497) (lf 138001260044443) (lf 1958095) (lf 138548935098396)) (node (lf 50031738707979) (lf 99740291233316286277107722) (lf 16980484317) (lf 13825343566)) (node (lf 30239724199943) (lf 133055135768722) (lf 3424567) (lf 30239724199943))) (node (node (lf 10403045515) (lf 102816619602099) (lf 827491) (lf 3473791)) (node (lf 14161207443) (lf 12685107381) (lf 13651140118578511757362) (lf 15704809578)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 8658067553) (lf 16241279077)) (node (lf 58827026554891) (lf 14899888278) (lf 3293509) (lf 58827026554891))) (node (node (lf 1171471) (lf 4094107701) (lf 109412288176132714901618730) (lf 9664503824)) (node (lf 3691175943) (lf 9298010295745849426076) (lf 2072757) (lf 133052584837166)) (node (lf 6509830169) (lf 8781587041621250719886) (lf 3211529) (lf 6509830169)) (node (lf 3288703019) (lf 1810525) (lf 3277145) (lf 3288703019)))) (node (node (node (lf 4764852231) (lf 97318524477583) (lf 1135028616360984732) (lf 3309933)) (node (lf 927820697673220230) (lf 31339772715033) (lf 130307833036972) (lf 10940022812)) (node (lf 1946378251) (lf 13893165191) (lf 16846315707) (lf 138550948364346)) (node (lf 1466531) (lf 123159329751244) (lf 3260709) (lf 1466531))) (node (node (lf 9740205152083657170950) (lf 11879686289) (lf 106390194929471083827036192) (lf 3187075)) (node (lf 7674638256168252850312) (lf 1126003273486385306) (lf 70926084186193) (lf 12215148598)) (node (lf 102264984453258) (lf 128656552321162) (lf 1056891) (lf 827482)) (node (lf 11745419399) (lf 6241853525) (lf 3391803) (lf 11745419399))) (node (node (lf 13624369291) (lf 133603213615283) (lf 1958087) (lf 3342721)) (node (lf 15944596496403) (lf 103916399665309) (lf 16846315699) (lf 16241680498)) (node (lf 2214780943) (lf 8707854109071898132620) (lf 3187075) (lf 138554169589866)) (node (lf 96218878664843) (lf 53332287332377) (lf 3342663) (lf 96218878664843))) (node (node (lf 43433863553039) (lf 1548469) (lf 9224444023324234498250) (lf 138548129792016)) (node (lf 10268893319) (lf 12617908384) (lf 205616661282870) (lf 113261912113206)) (node (lf 10805813401) (lf 1712209) (lf 3244303) (lf 10805813401)) (node (lf 12684992683) (lf 53332555816989) (lf 3490139) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9e33a82350ddd 0xdaa24ac4590929 0x1da61c484a7084a 0x163a3b5c07b042d) (w 0x4cc38a476d8ca2 0x16a632885a88edf 0x18123b8c427087d 0x1dd60b487738eda)) (q (w 0x1dde2b9864f0a95 0x193a3bcc6510c09 0x152c3bdc6050ca2 0x16f23bfc43f0efb) (w 0xb41bd45bd8ca2 0x1e0e32886228f03 0x15c42cc47858c9e 0x160a3c4c1670f0f))) (q (q (w 0x7a411545838c1a 0x1e362d486228f17 0x1e3e3a183ff0d65 0x196a32cc6590a95) (w 0x16662cc854b0ae2 0x1e462d686290b29 0x59a3c9c0ed052d 0x10ac39e47958266)) (q (w 0x75410b4797884e 0x67c13280128f33 0x166c31f85b284cb 0x1212129c1a904a6) (w 0xf6a2d9c22700b6 0x59a3cdc55308ce 0x3cc0b4479d8f22 0x15cc321479f82ee)))) (q (q (q (w 0x1e86306860a8ae7 0x17b22f5c6290bd5 0x1e8e2d785ed8c1a 0x163a2b5c56b0b6d) (w 0x1dcc21e45738ae6 0x1e9621381630b6f 0x18142fcc6510bf1 0x1c4c283871e8f4f)) (q (w 0x1eae2b785c28f53 0x16443d6c6470b7d 0x1eae3d585fe8f5f 0x4ec366c6cd0025) (w 0x190a3d8c7130272 0x1b8c00947b38bf2 0x1b4636880128f6b 0xbda361c6c30025))) (q (q (w 0x1ede17e83010406 0x168c18885690bb1 0x103420483148f73 0xdca206c4470813) (w 0x19542a547bb8636 0x1ef6218840c8cab 0xc522d6c56d0b59 0x1e0c2c747bf8732)) (q (w 0x1f062b585928b1f 0x1f0e26585710c59 0x16c235fc6bf0025 0x77c11347c58ae2) (w 0x1f2611c82fe8f8f 0x191c32247cb85de 0x1f362b785968c8b 0x6a42dd86410b39))))) (q (q (q (q (w 0x15bc305843c8b77 0x1be411c81b08f9f 0x15bc2d747d18dc6 0x14b22b7c5970432) (w 0x173c18845978a06 0x1b8e37181b08fa7 0x15a60d485690b45 0xb6417d81fd0575)) (q (w 0x66c27781b08b47 0x1f5e16e82bc8fab 0x1f6615e805d0575 0x12023edc1e90449) (w 0x19442f347dd88a6 0x17ea3f0c6050fbf 0xc6c1bd47e38c8e 0x1f9e2f585948fcb))) (q (q (w 0x9fc0d847e986de 0x155434b47eb8406 0x67c14a47ed8d36 0xbf418087eb0336) (w 0x3aa3f8c18b0fdf 0x3ae13e83c902a6 0x10b437540cd819a 0x1fce0de822a82a7)) (q (w 0x4a3fac6bb0025 0x48c39e46c98d92 0x79c11347f78d5a 0x8643c881688ff3) (w 0x9ec26f826c8ff7 0x1ffe2cc81688ffb 0x200616b82570575 0x200e07d8261052d)))) (q (q (q (w 0x1bd22b6c56d0c4d 0x1bca313c75b095a 0x189e31384a9094a 0x201602f848508a9) (w 0x1ab43a884030e79 0x7fc1058484900f 0x202e1ab84a09013 0x185a406c3130749)) (q (w 0xc7c1bd46178ca2 0xb340ea82aa901f 0x204e15e87149023 0x18ba319c63d0c65) (w 0x90c15d462f8ca2 0x18fc2ae4815839a 0x6a4002859b102f 0x75e0e881d71033))) (q (q (w 0x86a318c6470c61 0x1574002481b83aa 0x1914312455d8abe 0x207601a837a8abf) (w 0x16aa0f9c1fd03e5 0x17122dfc5bf0c8e 0x16f432145718ae2 0x17402f84888b8b)) (q (w 0x16402d8488903f 0x179e3c185e69043 0x10623c1c1cd0455 0x93426d4823878e) (w 0x209e314861a904b 0x89a414c27f0a79 0xaa2415c1ff0406 0x75423a482d849a)))))) (q (q (q (q (q (w 0x18663238618905f 0xa9a418c48b0a79 0x1e3410b48338ae2 0x173c31f85f08f1b) (w 0x178631f85e08be3 0xf7241ac48d0a5d 0x123426448378636 0x12dc18d837c9073)) (q (w 0x1eee25b87ba9077 0xc5241ec05f067d 0x209c23a483f8782 0x210e290847e9083) (w 0x4a2d8c7c30b61 0x205c2e746858d0a 0xe43e1c311000a 0x43c07180df007a))) (q (q (w 0x206240bc17b021a 0x111a422c2450496 0xa6a423c3d70782 0xd54223429b84c6) (w 0xb6415f48498896 0x6a2426c54d1097 0x80c17e47b98f72 0xc4c20e484f8602)) (q (w 0x17c1be441b8836 0x18ae306862a883b 0x2146372807b0cd5 0x89a3eec4b10fb9) (w 0x1dcc21d4853847a 0x215e323859090ab 0x194a3bec77d0875 0x152c1f788598fc6)))) (q (q (q (w 0x108c2ab83fd10b7 0xcac19887c290bb 0xa343e081688657 0x111c0c183a08f83) (w 0x11c242fc313088a 0x218628284a5091a 0xbf2431c13302c9 0x215c2fd486582fe)) (q (w 0x4cc1f988630bf7 0xcbc09183f290af 0x18a42fe48678a22 0x77c0d8461b8c36) (w 0xeda434c1bf0026 0x9fc15d486b8a3a 0x1dcc21f486d84f6 0x21be03e838b02ce))) (q (q (w 0x154a438c12102c9 0x5c434048738a3e 0x9402248758cc2 0x20da012c0c1017a) (w 0xff41f940c18866 0x15c1bc48378a0e 0x172c2f2487780be 0x179600283350ace)) (q (w 0xc52305c62b0c15 0xe24261462b89da 0x21ee0bb868690f3 0x1df2329c6530a95) (w 0xb9c350487d880e 0xff41ff86f910ff 0x220e1fe877c9103 0xc42442c2db10c9))))) (q (q (q (q (w 0xbc443245d98bb2 0x220e2838882910f 0x10e2444c18b0f79 0x196a3bcc64f0ef2) (w 0x152c156888b8ae2 0x16e62e685b8911b 0x223e2a5828d0cb6 0xd61ea803507ad)) (q (w 0x10e2448c2cd0551 0xbf2449c4c30c16 0x179c26148958316 0xa4244bc3890ed2) (w 0x2f433448998b72 0x1dc053816d045a 0x1dce3b98166814f 0x9ec0d8489b887a))) (q (q (w 0xc5424c845309d2 0x227628e86bb09da 0x227e1ad83570889 0x1e142a548a1862a) (w 0x184431f85ce8f0b 0x35c14b45cf8622 0xc5424c81b09147 0xc42452c3c309de)) (q (w 0x229444e45d38ba6 0x14742a9489d8d76 0x1bba453c4b1114b 0x157c29448a9885e) (w 0xc7c23448ab8986 0x22b609986e6863f 0xab2457c6050879 0xc5c1ec48b18266)))) (q (q (q (w 0x21943f583009167 0x5dc0b986870d42 0x1944302843d02da 0xff4283854b0c9e) (w 0x13ac37c464f8d76 0x1fae09983f28ca3 0x152a2ebc5d70621 0x152a45ac5070856)) (q (w 0x1f8421e47798ef2 0x1b9a3f0c07d06da 0x21fe099812310fe 0x17fa2f8c5f10621) (w 0x222c2a545ff8c1a 0x11fc030833c8c1b 0x1834154488b8902 0x22d43bd843c8c1b))) (q (q (w 0xb0c17d477b87fa 0x152c42c83f0916b 0x22de16d82bc90b3 0xabe15781ff03dd) (w 0xd3445cc42f0889 0xc6c1ea48bb869e 0x22fe2e2852c917b 0x1aec0d881fd05f5)) (q (w 0x13a403082af04f6 0x114c23f86bb0fba 0xabe258851d113a 0x59a35dc18d0cd1) (w 0xc5c1b747dd80fa 0xa5c01982949183 0x1f43f481669187 0x9b60cf826c8fd3))))))) (q (q (q (q (q (q (w 0x11520e1c19b0385 0x67c13544558342 0x7be0ce81ee84d7 0x9ba0f8c19d03e1) (w 0x67c134426f833e 0x99e0cf826684d3 0x1eea3fec19f0ff9 0x6740f947bb8866)) (q (w 0xc66182831883e7 0xcd219bc307066d 0x65c12a4335860e 0xeb618483ac84ab) (w 0x76a1d7c309075d 0x64c0dc41db832a 0x11460cc84508373 0x1e7a227c199089d))) (q (q (w 0x10ac431479f884e 0x20de211883690c7 0x2042129c19704a5 0x141c42e48118a12) (w 0x217e205885e90bb 0x225a434c19d10d1 0x145442b48978ab2 0x179618385e490af)) (q (w 0x75a402c1a11009 0xc1c19541d7832a 0x21be216886e8657 0x224a441c4231105) (w 0x10b43f448938ab2 0x1dee213877a8fd3 0x122b2c5650009 0x158400245678ace)))) (q (q (q (w 0x162b180048ac3 0x14a011c5750045 0x161c06540538af2 0x158e2cd81a88197) (w 0x6a22bac59d0351 0x16840d445798b3e 0x161e2e883108353 0x13fa188c5d50621)) (q (w 0x196c2a544ff8c76 0x152e32b854a8b37 0x156a2cec65d0ab5 0x191c2c6455b8cbe) (w 0x162e31e858a8b1b 0x32a011c63d0045 0x18a42c040cb8c7a 0x14e31480528b03))) (q (q (w 0x18422c2c5cd0b09 0x18fc2ed459f8c7e 0x158632085608b43 0x161a2bac6410ae9) (w 0x18e400245878c82 0x173631c85d2800b 0xc422bcc6210af1 0x180c2b243118c42)) (q (w 0x174630185d68acb 0x159a2bec5cb0af9 0x66c00945678b96 0x6b60d680128337) (w 0x4a0d0c1a10025 0x67400941918322 0x67e0cf8012833b 0x4a0d5c1ab0025))))) (q (q (q (q (w 0x1b4c00945cb8d8a 0x175636f80128ba7 0x4a2ebc6db0025 0x1b5c00945db8d3e) (w 0x4e33380128c07 0x6c2005c00b0361 0x440d8400f801e 0x6c618584508023)) (q (w 0x6c2227c30b089d 0x115c22741b188ae 0xd5e1ab849e889f 0x215a228c4a7112d) (w 0x17440246118856 0x18a621783d68c43 0x220a31cc17910dd 0x155c3bd463b8aae))) (q (q (w 0x18fe21788a68c7b 0xaa2320c7e30bd1 0x4a444846478f5a 0x3c005819e8caf) (w 0x197602e81f08cb7 0x59a32fc7850991 0x15942da46678bf6 0x191e32385908b6b)) (q (w 0xdc434fc7e702cd 0x1a8403e81230d8b 0x5b40c681850cd2 0xdcc02d833e8da7) (w 0x1ecc1f9437386f6 0xb3420181290a5e 0x1b6e20188668daf 0x1e1c0b3807d0d75)))) (q (q (q (w 0x5b409188670c02 0x103c35083f71092 0x1b6c0c286a08d77 0x1f41b685e90fc6) (w 0x11141bf839d0cd2 0xcbc25588490d76 0x18fe31f86f30c56 0x111436fc34f0f75)) (q (w 0x18ac31f86eb0732 0x1134274462b885e 0x1dee21785528c7f 0x1fd2402c5670be5) (w 0x215e00780110016 0x1f41c6869f06d9 0x90c1d3863e8d3f 0x18ae31586508c7f))) (q (q (w 0x14f2328c1750d3d 0x123432f486f85ba 0x18ae31586ec8cbf 0x18ae315842b0dd9) (w 0x220e32c87cd02c9 0x8b4448c2c305fd 0xcae1d5832a912f 0x14b2462c7b307e1)) (q (w 0xf1c18a48c78c86 0x4a446285969193 0x231a462c50d059a 0xb3428688cb8eee) (w 0x130c2f3836a919b 0x3b41ed48cf894e 0x234e017819a91a3 0x1fd246ac2430f25)))))) (q (q (q (q (q (w 0xd242f248d780b6 0x231620188c491b3 0xc0417e82030481 0x1e163c284c291b7) (w 0x111a46ec48d0985 0x238646488df885e 0x238e21884b30aa5 0x10c4472c4b70aa5)) (q (w 0x23a6258855291cf 0x134c32b85c50b2d 0x23a2269c4030a1a 0x6341d048eb885e) (w 0x10bc47088c9088a 0x10c42a984b71193 0xe9c1eb48e19192 0x233426988c491db))) (q (q (w 0x6143508403059a 0x23be1e188bc919b 0x23ba478c4030a59 0xc5447088c90a9e) (w 0x48c20183f09193 0x23be17882fc91c3 0x14f22f8c5f1075d 0x216a440c3f71102)) (q (w 0xc6242dc4ab065e 0xdb43b488f3803e 0x1de247ac389094e 0x177a3bcc4a70712) (w 0xeac025801f0ace 0xfcc3b4836d11ea 0x177e1c4850d07de 0x104e20984150629)))) (q (q (q (w 0x1a8417888f58a7a 0x23d435048f782e6 0xfba43fc12310fe 0x12c41d3847f0652) (w 0x14a2157c2af08a6 0xe9c1ea48f5891a 0xeda47cc3ef062e 0x23ee1ed83d501ae)) (q (w 0x23f601981010385 0x5b40b988ef0d41 0xdb4479836a91ff 0x240628e82ae91e7) (w 0x12c4481c45308fd 0x241e174800e920b 0x240a484c0010631 0xafa485c4b1113a))) (q (q (w 0xd3c445490d85ba 0xf6a481c4531206 0x9e4135490f8642 0x244e16082bf1223) (w 0xafa48ac5b702c9 0x197248bc1ed0276 0x46248cc2bd03fa 0x33617e8117019a)) (q (w 0x136248dc0ed11d9 0x1f9c1b6491d874e 0x248648d83f0923f 0x243a3e7c7cf0cb1) (w 0x118c14c4923820a 0x1a1c492c10107b6 0x364135492782ee 0x14e4494c2bb057e))))) (q (q (q (q (w 0x129c37a447988f2 0x248649081649257 0xfac1ea83170ed1 0x118c1ec43eb874e) (w 0x40414c83c3125b 0x24c63228528925f 0xe9c1ec49338c0e 0x5941f880ed126b)) (q (w 0xb0c48b87f4926f 0xf642cb81050206 0x1b9c27e86e5074e 0x48c09983170d42) (w 0x14341f783f30ed2 0x18142fc87df07fa 0xaf248bc6070c8a 0x79442b82df04ae))) (q (q (w 0x48c09986a10dce 0x11fc22d89370236 0x122c48b8329090a 0x18143c385f91266) (w 0xff4286843d0c1e 0x193c27e86e50aa2 0x1be437686f50712 0x9fc27d49178dee)) (q (w 0x1a8449788651273 0x245c0bb81730d0e 0xe2432784fd0dca 0x1be4474892b0dea) (w 0x245e37b86ed0dde 0x18143c385f91241 0x1b94493843d0c1e 0xe24099864f09fa)))) (q (q (q (w 0x1bdc28686f5094e 0x1bbc37686f907fa 0x245c29086e70a9e 0x125c17a853c8c9f) (w 0x13dc42b49178a32 0xfdc1ff86a1122e 0x24ee24584c29243 0xfcc194845b08fd)) (q (w 0x1e1c258887f126e 0x24ec30285f90c1e 0x23fc21e86090ada 0x1bb4490850d0a32) (w 0x129c37783890dee 0x2322327c64f0dea 0x233437348ff8626 0x1bdc258845b1086))) (q (q (w 0x22ec49588490df2 0x1bb447d88c9113e 0x116e327842f11fe 0x116c373c51911d5) (w 0x1234455445b8c9e 0xff425586f50712 0x1bcc37b86ed0a1a 0x193e22d86ef0df2)) (q (w 0x215a421c51b1101 0x23ea179c2f305ea 0xbcc29e854f09ea 0xc5c1fb83ff0d42) (w 0x1de419185de90af 0x1da4261848b10ae 0x1ae437486f50712 0x188c32786ef065e)))))))) (q (q (q (q (q (q (q (w 0x19642ff85ed0eee 0x143422d86f30956 0x127a3bcc6f70dda 0xc4c3fa815900da) (w 0x23ec49183c50766 0xafc45643b387aa 0xfd408d83b30a9e 0x11c423a84d1039a)) (q (w 0xc5c31185f90c2e 0x143424584510986 0x1b94379832f0956 0x1bd41c486f709fa) (w 0xa5408187fc8767 0x13d447d84630532 0xecc421853d0a9e 0xfdc1ff86a105e6))) (q (q (w 0xbce37b84fd0dca 0xc8c3ef85f90bbd 0x114426188930c46 0xece1c4832f0956) (w 0x249c1e2c54f10fd 0x1f8c30483f3087a 0xfaa228c5e90bd6 0xf161f983ef078a)) (q (w 0xee447d854f11ed 0xc8c47985dd0b0e 0x1f8c303843d0872 0x11443b48317078a) (w 0xbcc1d9848b091e 0x13f437286f50712 0x1ae437486f10ef2 0xcbc25586f70a1a)))) (q (q (q (w 0x1bbc376845b0de6 0xdfc46742f38c9e 0x1aec47d88b9062e 0x232437a848d085e) (w 0x1bb422d86f3065e 0xece37c82f311fe 0x111c47d83170da5 0xcbc2558409085e)) (q (w 0x23fc376845b0de6 0xcaa179c3b305e6 0x14842a9432b8752 0xf1609983f08767) (w 0x12c41f5c5190aa5 0x132c053843c8873 0x17ac2b6860706da 0x17f43f18353069a))) (q (q (w 0xabc1c483291116 0x12c437a890b113a 0x15142a4836108a6 0xbcc37c83fd0a3a) (w 0xbcc27586ef0dda 0xdb40ae83f2814f 0x10f431187df0bf2 0xe2424689330986)) (q (w 0x152437a83fd065e 0x13ac37c86f30a8a 0x29e05386ef05e6 0x6c2157c0f302c9) (w 0x98c15e44518b9e 0x29e05386ec88b7 0x2402238c38911b9 0x11c426186f30916))))) (q (q (q (q (w 0x1bd431185ff0712 0xbcc49587770cb2 0x1bbc1fe8507014e 0xbcc27586ed0df2) (w 0x123e16c82fa814f 0x10bc268c185088d 0xbcc31580a68b9f 0xbce16688f0814f)) (q (w 0x22f418d83c311f5 0xc743c083da8bbf 0x29c2ef86ea8c9f 0xf6c47e84688d73) (w 0x178419a46bb8636 0x13d418a43358fa6 0x193c46b837a8bc3 0xf6a369c31b0f76))) (q (q (w 0x22f418d86d301ae 0x1b9608d81668da7 0xbf2378c32906f1 0x145c47247798302) (w 0xbf23c0c0a70dd6 0x140449947f585ba 0x210e28e86f3091a 0xdfc35d887b0879)) (q (w 0x12dc45e86d309ce 0x29c37586f51086 0x1be405386eb11ca 0x1ae43c086b90dde) (w 0x1aee18d83728d73 0xbf2369c27904cd 0xca41be478184fe 0x215e1a7883e9087)))) (q (q (q (w 0x29c37584330d71 0x1be41fe86ec8d73 0x22f235cc6b90dde 0xc6c21983db01ae) (w 0x36c06980c090f7 0x220621985de90ff 0x154a449c0a70dd6 0x1ae4449889d8a2e)) (q (w 0x224e0d884768d73 0x29c37584330d71 0x1ae605386eb096e 0x112a456c60b0995) (w 0x22ee47f87bf0862 0x23fc3df84310889 0x233605386eb0d72 0x2334207c40f1191))) (q (q (w 0x1b7c20f48c98d72 0x23fc3df84451192 0x1ae405386eb0862 0x1eae3d582aa8dbf) (w 0x1112464c2430529 0x23fc3df88cd8812 0x1ae405386eb0862 0x3cc30840a78dbe)) (q (w 0x1b7e2ac86f48d73 0x155437a48cf8dde 0x237605386f911af 0x1a8433481230ca1) (w 0x62c0c2818d0d0e 0x1bca343c0a70a86 0x111c343832f07d6 0x1a8637a86eb0812)))))) (q (q (q (q (q (w 0x1bb2478c0f30f81 0x237405388cf0d42 0x199e33386da8d43 0x1bca46bc8d7014d) (w 0x1a1e343832f0962 0x111a379c5710555 0x1bb437586f50d0e 0x102405388cf0d42)) (q (w 0x29c46788d70df2 0x1a8636f80a68d0f 0x237435088cd0ddd 0x1b7c27a87be8dbf) (w 0x1a84377868711ba 0x29c2ac88a88d0f 0xf1c49c40a78d0e 0x29c37a468785fa))) (q (q (w 0x1a8611682fa814f 0x229236fc52111d1 0x191429646eb8966 0x229621985528df3) (w 0x66a454c12907e1 0x8a2466c03301ae 0xc741ed48cf837e 0x235e0f58484863b)) (q (w 0xf6a46ec1e90581 0x1222460c7df1182 0x129441c48f388a6 0x20d628288349073) (w 0x15923f5c5150fd5 0x111247bc12d0262 0x3c35f48fd881e 0x14f235fc00b0022)))) (q (q (q (w 0x24c11448ff85ce 0x24060f482be8127 0x8aa485c09906f9 0xcfa0f9c22903e6) (w 0xd4419e4921869a 0xbf219ec4890902 0xba435f492785d2 0x81c29e492b85da)) (q (w 0x36415d49378406 0x10ac0b3493b857e 0x171441a493d8246 0x9aa2e2c2cd1022) (w 0x23341ed493f84f6 0x16c410c48cd87aa 0x20e40ea878c8b63 0x250606a819e8f1b))) (q (q (w 0x99e274827b04cd 0x14aa490c92106f5 0x79c48949438926 0x251e0de8298928b) (w 0x25260ce819b0455 0x11a24a5c4bb0fc9 0x7543a541c38386 0x12dc407494d8e2a)) (q (w 0x16fe2df82a6901f 0x70a4a7c31b08d1 0x101c2e249518636 0x255611a866c92a7) (w 0x13624abc4b30765 0x12cc1f544d98c62 0x256e18d83da92b3 0x257618584571031))))) (q (q (q (q (w 0x86a29dc53b1271 0xc423445bf8b7e 0xe5c3b0402f805e 0x23260d988c892bf) (w 0x1f142b88215054e 0x91416382a692c3 0xcfe23d833e848b 0x206223dc49b0a79)) (q (w 0x1222032c06500ce 0x19c240cc48106a2 0x29a4b1c08b00f6 0xe34265415382a6) (w 0x259e04587fe92cb 0x25a638881210d51 0x25ae38d81210d65 0x21e24b6c38906d9))) (q (q (w 0x20cc2cd48798ab2 0x12d40f5822a9067 0x76c2b285a692df 0x169e11e867c83b7) (w 0x1752437c51b10dd 0x2a4b8c00f0016 0x8e44b849738472 0x25de11c865a92eb)) (q (w 0x1b0e007800b0d85 0x8924bcc64106d9 0x3c005819d0336 0x89402b88d292f7) (w 0x230430248d3844e 0x1b0e00886c29183 0xafc15c851f04d5 0x25fe49d88d292fb)))) (q (q (q (w 0xafa4bdc01112f5 0x26060ee897f92fe 0xdb24c1c3c1076d 0x114c23449858bce) (w 0x262618b8468930f 0x12024c5c2e51251 0x146425a81e1092e 0x77441582be931b)) (q (w 0xe2c1cb8736931f 0xff41ff86b69323 0x1c541ff86a49327 0x265e3ef836c932b) (w 0xdb24ccc32f06d5 0x148419e499b865e 0x101c3a3499d896a 0x107a4cfc9930d56))) (q (q (w 0x7c24d0c4471092 0x3544be49a38a42 0xd6403a49a58572 0x267203ac0bb017e) (w 0x12d43c5499d83d2 0x201e4cf88068f17 0x41a4d3c2d705f9 0x233a4d4c3d7006a)) (q (w 0xe7418a48cf805e 0xb401982289357 0xa544a08551135b 0x102420c49af8532) (w 0x10661e3841306aa 0x8924d8c4a90995 0x26ce2a88201040e 0xbea4dac3890879))))))) (q (q (q (q (q (q (w 0x106429e49b785ba 0x22a628a88a88833 0x26824dcc32f07e5 0x26ee2a78447078e) (w 0x1e124dec3c30f7d 0x11ca3c2c555091a 0x11143cb49bf83aa 0x17c09f49c18842)) (q (w 0xf401d87b89387 0xdd42a88376938b 0xde01b88cc86eb 0x9ec27280dd04d9) (w 0x271e18983a086ef 0xa524e4c32f0ebd 0xddc14b49cb84f6 0x8e417782fa939b))) (q (q (w 0x16602c8224939f 0xa6414a80d504d9 0xfae25a83ea93a3 0x16ca4a5c0991295) (w 0x16411445b383d6 0xabe0b782ae80b3 0xaf415f81e71281 0x275625c855293a7)) (q (w 0x13224ebc2db05f9 0xe2437f48319062 0x26ac12049d98e12 0x277604586fe93b7) (w 0x277e28482cd0df1 0x27862ec80810acd 0xd5a3ccc4ad0f31 0xf1c29d4357840e)))) (q (q (q (w 0x260e06d89828a77 0x20ea482c51d1209 0x146c2a9483b8866 0x22f621988bc93c7) (w 0x20e23f5c42b0fd5 0x129c43c48398aaa 0x196e008865a90f3 0xc72122c5090489)) (q (w 0x155441a431d8866 0x253e25b894e906b 0x2382433c42910cd 0x141c32b48e18856) (w 0x1f7621687dc8caf 0x1e5236dc4290db5 0x10cc32747958856 0x27963cb80a68c9f))) (q (q (w 0x25724b6c4a712d9 0x15644da495d8332 0x25962538964936b 0x16ca4dfc513137d) (w 0xc242f845b3896a 0x1b5e28486d68be3 0x11c235dc4330d75 0xc1c19a44718ab2)) (q (w 0x17162aa85c4866b 0x76a4adc43312b5 0x12dc4a841db832a 0x254e2ac895292a3) (w 0x216a455c5551155 0x10b434f485b8a22 0x134e2a084d28d3f 0x240a328c4a70ca1))))) (q (q (q (q (w 0x14c423c49038a3a 0x14c6252878488f3 0xbca3c2c4ad0f19 0x155449942f38a1a) (w 0x28400380a28f1b 0x28e28d890c8143 0x25b2470c50711c1 0x10944da490d884a)) (q (w 0x25b625689be9267 0x11c235dc4b70d75 0x10cc4a544718956 0x251600689449297) (w 0x1a7a42dc42910b5 0xb34269469f894e 0x1946216865089a7 0x14c2481c4b11205))) (q (q (w 0x15543c245318a0a 0x26d6100849e8f0b 0x236002857f0119 0x15fe3a881730d6d) (w 0xbea3f9c4b90fe5 0xe2c33f49bf85d6 0xe2c35449e78e76 0x11f411349e98cc6)) (q (w 0x27ae13c829688fb 0x11124f6c00f0335 0x27be18983c10742 0x120423f806103dd) (w 0x19d41c6873083df 0x12ec04d881c93e3 0x120440c84a093e7 0x3c00889488943)))) (q (q (q (w 0x11da4b9c23912e6 0x7a44bf49f5865e 0x27e6069813c93ef 0x58e0b1832f123d) (w 0x247e16c82d712f5 0x34c15c89a30579 0x197415e49a3801a 0x27ee16b81af1002)) (q (w 0xeca4fec101052d 0x147c15d49ff885e 0x3c00881a09403 0x95c32d4a038016) (w 0x281e008819a940b 0x8e42474a09801e 0x28361e184fa9417 0x283e33e838d0e71))) (q (q (w 0x284635a84030e89 0x24ec15f805f0279 0x7a425a897e9427 0x11941ba4a158a42) (w 0x118c4664a179016 0x47c08e85669433 0x286e0788566823f 0x157e41a855f1071)) (q (w 0xb0415f82e31409 0x287e2588484943b 0xa62510c23f1409 0x98c5004a23820a) (w 0x289608182969403 0x289e131825709f5 0xaec16080571055 0x28ae1308a249453)))))) (q (q (q (q (q (w 0x98415c80d3052d 0x28be25a8488945b 0x28c625082070901 0x20e2519ca05052d) (w 0x141c4654a358c46 0x28de0c583009197 0xaf251cc24d0519 0x1a1251dc51b05c2)) (q (w 0x28f6005800f0022 0x44007800b0c05 0x44005819c947f 0x290e219872e9483) (w 0x44007800b0d91 0x291e09086aa948b 0xaea524c1670f2a 0xcbc39e4a4b8a36))) (q (q (w 0x144c1554a4d8e62 0x291e0998a46949f 0x292a528c32f0c21 0x20fc01a4a4b85ba) (w 0x20fe03f8738806b 0x294e287850b0e31 0x295637d81d50e0d 0x176c36883ff0d99)) (q (w 0x295e00780110016 0x3c008800b0da1 0x153c003803694b3 0x26662558998806f) (w 0x1bfa52dc1230d49 0x19d24cdc7071336 0x1e5252ec17502ee 0x4a52fc2170f22)))) (q (q (q (w 0xbac17e4a61801e 0x25c6008897094c7 0x1e8e10b87a306d9 0x1dd252fc07b14bd) (w 0x1b123bac9330116 0x48415746c5885a 0x3f407f819c94cb 0x1d44279874e94cf)) (q (w 0x29ae277874e94d3 0x10cc536c08b0e61 0x12bc04587fa94df 0x155427b875094e3) (w 0x10cc3984a738e9a 0x5b41168a7114eb 0x9fc3cb82fd05f6 0x3b414a81b30dde))) (q (q (w 0x29aa53bc27b052e 0x5b417e4a6b89fa 0x14342838a6894f3 0x29ee2fd88e094d3) (w 0x153c08d81331025 0x29bc0b348138e7a 0x29be3cb86590f9a 0x204c53784af14e9)) (q (w 0x1c0c53586ef04f6 0x9fc17e816d14ee 0x29a6534873c9027 0x204e5348a731025) (w 0x153c22385331375 0x12bc25687349377 0x29ae11e82fe94d3 0xbfa537c0d507ad))))) (q (q (q (q (w 0xe3432f4a73847e 0x1eac1f9465f8aaa 0x1ec0b347ab8a2a 0x75452f4a778266) (w 0x6fc18f4a5f895a 0x29f612e82bc863f 0x203a514c1e71451 0x1dc3784095812a)) (q (w 0x10f408d87728de3 0x1fe604787f88ee7 0x89a407c3fd0879 0x4bc2ae4a7f8132) (w 0x2a0e379859a9503 0x10c4542c39b0895 0x111c20589aa8863 0xe2c3e7440b8896))) (q (q (w 0x14bc23683f2950f 0x214e0e688529513 0x2aa545c2e910c9 0x18144994a8d8072) (w 0x2a4613f82f6951f 0x5aa549c18505f9 0x203a54ac2ab0f5e 0x112a407c555072e)) (q (w 0x3dc2ae4a979356 0x101c45f82a89533 0x155c28482cd0242 0x4cc1fe89149537) (w 0x44a54ec557084e 0x17ec433427d84fa 0x2a863df8444953f 0x21e2416c50f1059)))) (q (q (q (w 0x16643ee4aa38916 0x242419b4599894e 0x23ce28e88f2866f 0x2a62484c12b1501) (w 0x16b410d4a8181ea 0xaac54a85c10516 0x6dc0da88449533 0x20ca552c1cf03a6)) (q (w 0x135a419c4ad03aa 0x158c2cf8aa7889e 0x2aae11682189553 0x1be2556c791042d) (w 0x2ac62848aaf87fa 0x2ace0fe82070909 0x250255ac1d5054d 0x251c14a8059135a))) (q (q (w 0x1644d74ab7837a 0x26be13c829480b3 0x2ba55cc08b0f29 0xcbc417403d807a) (w 0x2742417c4af0a2a 0x11d255dc2190366 0x3b414c46f18de2 0x111a55ec1690366)) (q (w 0x142bd4abf8312 0x1d742558738800b 0x141428387408af7 0x2b0e28187449583) (w 0x16212ac5b504a9 0x1e4410d40598376 0x141c37c41bb82d2 0x1be42c845b58b22))))))))) (q (q (q (q (q (q (q (q (w 0x65c06482548df3 0xff4283852c8193 0x2066229881884ab 0x1d72561c5071585) (w 0x1f3a562c5050a06 0x26c1154ac7900e 0x259e25789668137 0x2b2625584a50e6d)) (q (w 0x264433883890cf5 0x123c0fe884a9597 0x14343b2484b8a9e 0x1d2a561cac30e8e) (w 0x153c3ec4acd8a0a 0x2b3e25587fe8fb3 0x2b3a568c3c7144d 0x15543a64acf80fa))) (q (q (w 0x232e1fe88ca95a7 0x2b560ee823b044d 0x290256bc08b02d1 0x3c09e4a41801e) (w 0x14443ae4ad98022 0x2a043e94adb8a1a 0x24f41dd83450102 0xc9c3c383f107e6)) (q (w 0x1f3c2cd877d0fc6 0x48c1ff88830ca6 0xd1404289e095bb 0xfcc49e83ab0776) (w 0x1f8c193878707e2 0x194c3e7859b0efa 0x1b54286812307fe 0x1d7435887530e4e)))) (q (q (q (w 0x12bc254873693c3 0x2b860cd829495bf 0x2b72571c00b001e 0x1ccc354873909fa) (w 0x290c37f87210d8e 0xe24456893295bb 0x19fc1fe8672915b 0x2b9e091874295cb)) (q (w 0x29041604ae98d66 0x143456e4aeb8cb6 0x2a7a576ca430e72 0x1d6c045816707fe) (w 0x2bbe3598ae90e86 0xb02578ca9f1279 0x2bce2a78a4115b2 0x24f257ac3f70879))) (q (q (w 0x14544414af78f0e 0x1e4c4384af98266 0x1d1a3c9c6f90486 0x1f3449e4afb8a12) (w 0x26c621b89b095fb 0xd141f94aff8c5a 0xfec32987cf0fc6 0x1d0428587449603)) (q (w 0x78c15f4b0395b6 0x1c004813c960b 0x3c5028a3a960f 0x2bce32d8af29613) (w 0x2c162a782e31609 0x2986005801114c1 0x4fa585c4070d69 0x1bea586c0070012))))) (q (q (q (q (w 0x9342ea4b0f8266 0x153c20a847a9623 0x196c57142f585ea 0x11ee0cf8ae0882b) (w 0x3e2570c51515f5 0xc1c36240f98b12 0x232410d4589860a 0x93430648c9854e)) (q (w 0x153c19e4ae389fa 0x153c494433d8aa2 0x12341c488aa95f7 0xfcc19583f09157) (w 0x1d1c288875e8657 0x123439b4ac19582 0x442ed4b138e6a 0x175a2edc00f0016))) (q (q (w 0x2c56007800b0022 0x1cfc36587230f71 0x1d5439487b88d97 0xff43a047b98db2) (w 0x7fc0f74b178ebe 0x7be2a8854f0902 0x4d609a81370ac9 0x2fa09bc5bb0541)) (q (w 0xbc01481b31556 0xa62a881c308d2 0x219a05fc1d51161 0x1ecc29442a187fe) (w 0x4458880be8b77 0x1b0c005800f147e 0x7f452048b18d7e 0x4427e85d49557)))) (q (q (q (w 0x2c4635f800b001e 0x1a9258cc24d017d 0x13dc57d4b1b82e6 0x61c4b18217039a) (w 0xb744db82fd045a 0x28fa57dc59b0f8a 0x1d7258ec6c30a26 0x294e529871d0a26)) (q (w 0x1aa258fc50b0ebd 0x22c2576caed02e6 0x19e417f8a8b047e 0x5cc0bc82c30d62) (w 0x4cc55c860d02da 0x194c3d68719049a 0x1c1c27e859b0f0e 0x29a439a874114a6))) (q (q (w 0xa8458c86a49163 0x1f8c3d680a7110e 0x1c42590ca530ca6 0x1eb44588b211632) (w 0x294c0538a690ca6 0x221c15086a29633 0x194c3f18b190dfe 0x29c4588a5314d2)) (q (w 0x1e8c17786a09633 0x13dc04583891622 0x1bfc0ea832f0e12 0x29a458c84fd0df6) (w 0x1c4a58cc0a71162 0xbfc116808b0f32 0x1e62590c17f05e2 0xbec0c3822d12c6)))))) (q (q (q (q (q (w 0x93441982c305fa 0x2c6445887131647 0x29c534859b0f8a 0x4840b34b2594a6) (w 0x2c843518b2782e6 0x22c459286fb0116 0x166c3c387c51632 0x290c52980a714d2)) (q (w 0x13f438048b19632 0x22c658c88b11643 0x19e417f823f147d 0x2ae441681790586) (w 0x1ac4545817f0266 0x1c1c39a875f05e6 0x1eb43bb86430e32 0x29a42cd87870ca6))) (q (q (w 0x2c8e59180a69633 0xe2c0bf80290cd9 0xdb4352831706fe 0xcbc04586db06e2) (w 0x2c8c38f8711014e 0x166c3e286530fc6 0x1faa592c54b0bd6 0x1bfc386832f07fa)) (q (w 0x1f8c58c8b250df6 0x11540538a690ca6 0x1c2258cc8b114a6 0x1c341fe88ab9156) (w 0x2c6427e86ff0e0e 0x22c452980a714d2 0x166c3e28b229163 0x22c43a08a690e26)))) (q (q (q (w 0x22c438080a714a6 0x27a2458c8b11642 0x2784197836d0542 0x194c2a587e30bd6) (w 0x2c6656d896314d2 0xcbc091869f0e11 0x13f438386a30cd6 0x29a456d8add1632)) (q (w 0x142c5908afa95b7 0x5fc0c38adb0e82 0x29c53487f502da 0xb6451f4adb9162) (w 0x5fc4f04add85ae 0x13f456e82fd02da 0x278653487410e0e 0xdfc4f483170051))) (q (q (w 0x22c150836d06e2 0xcbc05382fd05b6 0x5fc0c38b188053 0x194c3f1802902da) (w 0x152c2f5859b0f8a 0x115445889e10a16 0x29a457680a714d2 0xa64588885014e)) (q (w 0x13f437f88ab0e19 0x142c534899f0052 0x22140538adb13c2 0xb6457940299162) (w 0x221417e88ab85ae 0x267c543867295bb 0x221456e816d030e 0xa4590850b1486))))) (q (q (q (q (w 0x29a44588adb13c2 0xa8435a4029814e 0x194c3ae87e3110e 0x22410d48b194a6) (w 0x124c2b48135036a 0x22c43b28245106e 0x11dc0d886130c2a 0x1d5c385832f105e)) (q (w 0x1c740ea86dd0e56 0x1f8c3d680a70eba 0x166c3e286530c32 0x1ce4534874514a6) (w 0x1e8a044c0a70052 0xb0c1c482fb045a 0x4cc1978a990ec2 0x75404487450116))) (q (q (w 0x29c5348a530e3a 0xa43ae87390e16 0x4d657b86008113 0x22c2b4c2a102e6) (w 0x22444286b50e8a 0x29c01487390eba 0x93428580be8053 0x1eb438a873d0e9e)) (q (w 0x29a43a5850b0ca6 0x1d3c38184fd014e 0x5b43fa40898052 0x22c36d893d0ea2) (w 0x221439e86ad0e96 0x166c3f187870112 0x1d3c28584fd0ca6 0xa4398874b0e06)))) (q (q (q (w 0x1eaa014c0a714d2 0x1e3c38d812903aa 0x2bba044c0a70d66 0x22416182fd02da) (w 0x1d6c053832f110e 0xa42ac87370ab2 0xa42ac85570ec6 0x2242ac87428113)) (q (w 0x15643b140898052 0x22c1b6450b8aae 0x17ac413882f097e 0xcbc09482ad0b82) (w 0x1ab439e81d50a7e 0x1cc412688870e9a 0x2b4c3a848b18e9e 0x1c0c38a88b113c3))) (q (q (w 0x29c53480890e96 0x2bbc39b40898052 0x156428587f502da 0x2244428029014e) (w 0xcbc091869e9163 0x1d34543c73d14a7 0x19d444286ad0e62 0x1d2c3fa816d030e)) (q (w 0xa404488b113c2 0x1ac40458b268053 0x2922044c7190e6a 0x1cbc355808b02e6) (w 0xbac50148b18e26 0x16dc49e4a9985de 0x13ac0144ad387fe 0xbbc1758b1c95b7))))))) (q (q (q (q (q (q (w 0x5cc0bc866295db 0x2bde49e88b095df 0x1e643668ab10b55 0x44005800f0116) (w 0x1b0c5228a3f0dc6 0x8b456d80a71516 0xbf416183010406 0x144c282871e95f7)) (q (w 0x2bec27782f69633 0xbf418082030052 0x1e6439a4afb95b6 0x7543ad4b1d8e22) (w 0xa2c3354b218e36 0x8640b3816b02f2 0x19ea591c7c50f0e 0x19b433c867f0f0a))) (q (q (w 0x2b6c2858afa964b 0x2c9e3ca871e95f7 0x22c45698a490d49 0x201c21e860f0f0e) (w 0x2ca64b18acb0a16 0x2bec0b6817f030e 0x2b7457dcadb014e 0x2b1e5608ac695bb)) (q (w 0x123c17d82d715e5 0x10f4591860e9657 0x904425811b100e 0x258c5638b2b045a) (w 0x5b40bf81871596 0x2b6c57d850b15ba 0x14a563c0a714d2 0x6dc03288450666)))) (q (q (q (w 0x7ec162824b0462 0x293c15682170436 0x16442ca87ad0b5a 0x19d44b1812102ce) (w 0x5b40bf81870d5a 0x1cc439286cf0e92 0x1e12029c1d50a26 0x1cc433a89f100fe)) (q (w 0x8c411f8a588463 0x1d44180822d1026 0x1c54029874d09d6 0x1d2c01480a714d2) (w 0x157a014cac70e06 0x27c43b382c3100e 0x296416c82fc80a7 0xa60148ac7134e))) (q (q (w 0x1cf409ac1350db5 0x258c56d87510497 0x5b40bf81870d5a 0x2b1c398874b0052) (w 0x3ec20a4029814e 0x3ee1538243052e 0x17042d6808b042d 0x28fc36181d501f6)) (q (w 0x298c5348aed148a 0x8b417e82ef0586 0x4420a40fb8602 0x18144d88932882b) (w 0x16543b686390ada 0x2242ac82350242 0x1cd43ad86790d62 0x105401446398e32))))) (q (q (q (q (w 0x902409c2eb05de 0x2bd429e4ac7835e 0x16bc10387a115b7 0xa640d982190482) (w 0x5b4534854f0202 0x3ec0c38acb12c6 0x204c17d822d014e 0x1e743cc4add8052)) (q (w 0x2b742ac871b12d6 0x18e440982fb045a 0x3ec0b6818712c6 0x18e601480a7110e) (w 0x22428484070df1 0xb3438c875f0d62 0x204e38c875f0d62 0xbf41018a8b0829))) (q (q (w 0x29c256ec1870602 0x2bb639a86b102e6 0x293a57ac08b0e21 0x8542d587ad02ba) (w 0x20e257dcaf503aa 0x2c8e4b4896b0712 0x1f34311857f02d6 0x2bec10c85af0b52)) (q (w 0x2cae045896895f7 0x8542d587ad149e 0x2bec3fd8af503aa 0x6cc4f580ed15da) (w 0x8b456e82f7135e 0xbf418082c30406 0xa40538a69030e 0x5fc46d42158c72)))) (q (q (q (w 0x1eb40ea88c895bb 0x23262ca85ad0b22 0x1c6a2dfc1d50b7d 0x6cc2df895592aa) (w 0x40414b82990486 0x28d438d4aed92c6 0x8642df85a90e3e 0xa5c14c82430366)) (q (w 0x258c5658aed0202 0x4040144a359632 0x2c8c0a186b695db 0x1f3431180ad02ce) (w 0x8642d785a90b06 0x2c9457682990366 0x28d416182fb045a 0x2b744b18aef1026))) (q (q (w 0x18e428582151596 0x85601480a714d2 0x16bc42587cd0dc9 0x1b9616c84148c73) (w 0x61c409c9a705fa 0x1cdc11a8670946b 0x123c0808a3295bb 0x86431c824095db)) (q (w 0x8b408082990366 0x28d44b18aef15da 0x29c5348215110a 0x1a843cc42158052) (w 0x165446485ad0586 0x4843ee46398a26 0x28d60b6817f0d5a 0xb0c33a89631192)))))) (q (q (q (q (q (w 0x1cc418082fb030e 0x193429548c98a26 0x1d444b0848d0aaa 0x61c17e80fb0586) (w 0x232411681d50a26 0x3ee534874b0e2a 0x1eb409082c3149d 0x28d42d586ad05fa)) (q (w 0x1d4431c8799110e 0x3ec33a823100fe 0x1c540ea88c9045a 0xa4398874d0e96) (w 0xa610a80a714d2 0xbec3a8818700a5 0x14e44289b70602 0x61c11f89a714b1))) (q (q (w 0x19d40b88a8681f7 0x2214356805301f6 0x1cc43a5874d0052 0x143c5714029842a) (w 0x2a6429c81ee80a7 0x1ea207dc02905fa 0x2904250421595c2 0x1e042a8854f1406)) (q (w 0xc0417e82030052 0x5cc43840fb81f6 0x14e657b89e88463 0x1db43028a570879) (w 0x1a9231cc2eb05de 0x221e52487a995ee 0x258c0bf816d0c72 0x3ec0c38acb014e)))) (q (q (q (w 0x13ac3b0463985f6 0x59c2c887ad105a 0x156438d870912d6 0x5b417d82c30c72) (w 0x3ec0c3896302fe 0x20c43c74639814e 0x15b4302843d07ee 0x221c2a785950eda)) (q (w 0x29c4b1817f02da 0xbe411681871596 0xaa416285748f1f 0xc9401f8aa50aee) (w 0x85c0fc80170392 0x16b405680af0432 0x16442ca87ad0b02 0x19ec4b587e902ce))) (q (q (w 0x1b643aa87290d66 0x156438d87370e12 0x18e4116878f0a7e 0x258c0bf816d0212) (w 0x3ec0c38acb014e 0x484194869e807f 0x5b401f8b288393 0x29c07d818702fe)) (q (w 0x131a01fc0a715be 0xca40e684850916 0x1d9c4f8869f042e 0x16542b685ad0e9a) (w 0x19d42578a350242 0xfc39887150d5a 0x5b40bf818712c6 0xa42a8854f01f6))))) (q (q (q (q (w 0x1424371403f814e 0x14243b240fb8d86 0x140c38e41f98a1e 0x4a0fcc1f90e3e) (w 0x176c24485d70392 0x29040058011001e 0x153c3618a451406 0x48434f41c98aa2)) (q (w 0x1cec3b1867f0d6e 0xd3c41143258a12 0x280c520833c898f 0x7945098ab28aef) (w 0xbec0c382410c73 0x153c44288ab05fa 0xfe01f80290aa2 0x1ab23c7c4071265))) (q (q (w 0x9e432d482382e2 0x20c601f820313fa 0xdb438883250551 0x1e242c885ef0f5a) (w 0xc964b18adf02ce 0xc94302899712d1 0x2b7c565850b087a 0x61c4b1817f02da)) (q (w 0x19d43fb869e864b 0x201c19287310e9a 0x72440482ef0652 0x61c4fe824304f2) (w 0x20c4180816d02fe 0x29c2a8854f0586 0x10f20e4c029007e 0x22c459385570a72)))) (q (q (q (w 0x258c2d787cd0f42 0x1cec54d86a8864b 0xc9410c84af0e22 0x191c524432592c6) (w 0x1fdc3a886ad059a 0x85440383250e2a 0x131c29e432592c6 0xc9412082071566)) (q (w 0x27f414c82430366 0x29c2a8854f0202 0x61c0b688650052 0x72417d822d05fa) (w 0x18e457941c9807e 0x15442a789fd04ae 0x72444288ab05f6 0x29ca014c03f0052))) (q (q (w 0xbac20a403f85b2 0xb343c941c985de 0x1acc38d83259536 0xc943a344c78ec6) (w 0xc9610a87130d56 0x1c72014c4330051 0x1d1229cc50d0a2a 0x14e629c87130a1e)) (q (w 0x18e638085150df5 0x44007800b0d99 0x1f644fc82968c8f 0xbf40c78a21057a) (w 0x1a023c9c54f05f6 0x10523ecc17702e6 0x63c11f883189ee 0xa40e482fd05f6)))))))) (q (q (q (q (q (q (q (w 0x26e2455c435041e 0x2af410c48c98a22 0x2b6a4b0c7c50f0e 0xbc42a782071596) (w 0x265c1078240932f 0xbec17e81810c1e 0x8b44b1896105e2 0xbc417e82fb0302)) (q (w 0xbc453c8adf1156 0x292a455c4331156 0x80448249979482 0x10cc38848f391e6) (w 0x27a62198a449373 0x22c23d4caf50f51 0x183c3c388b18866 0x1e54257871093f3))) (q (q (w 0x8b44b1878712c2 0x279a4fec4330c1e 0x295e21f843b07fa 0xff43b1896115fd) (w 0x295c5658adf087a 0x10cc52bc22d12c6 0x12bc4b049fd93fa 0x8b44b189619486)) (q (w 0x19ca543c60f0866 0x1d0a54cca430716 0x18b421f843d1362 0x258c11689611532) (w 0x6044fe8a87087f 0x10cc17d82fd02da 0x1c6c4ef86b292c3 0x290c49985910ec6)))) (q (q (q (w 0xc92458c99f1162 0x27e44584325900e 0xb3437c88629163 0x29c457a86a90e76) (w 0x8544c98adf0ff6 0xa5c0d980ed0866 0x22c420a827b052a 0x8b44b0818f047e)) (q (w 0xa417e82fb02da 0x1e4a458c435041e 0xa421f89618302 0xbf44588435041e) (w 0x258452b443f85f6 0x10d41078029087e 0x10cc17d82fd1162 0x258611f8b14887f))) (q (q (w 0xbf40c080290f25 0x288c0cf4793841e 0x864130813b0366 0x90456f85a31096) (w 0x153c3c98963031e 0xbf43e2820f0052 0x10d421982fb045a 0x29e4458843f0c1e)) (q (w 0x1a043c78696887f 0xbb421a83248f1f 0x3142b34325887e 0x8c42ec8081010a) (w 0x1be41ef87951536 0x1b1c39087110d52 0xe3c39d87330d1a 0x10f419384c71266))))) (q (q (q (q (w 0x10d410780290876 0x222118c2151326 0xfcc0ea83291012 0x17e43d481330556) (w 0x183c30287870ae2 0xc944c982150462 0x153c13f841505da 0x10cc21f82c30aa2)) (q (w 0x22416b86e48113 0x5dc51e4089887e 0x2243ec82e905da 0x10fc21a820f0052) (w 0x8c60c083008113 0x1adc39d808b1279 0x5e40bb8660864b 0x10fe589873a8877))) (q (q (w 0x14ba263c9af13a1 0x222372c73b1626 0x215443140899156 0x604539479387fa) (w 0xbb417486468f53 0x1c443c9872e9013 0x212e17887788f27 0x21565628b1f0ec9)) (q (w 0x592233c46707b9 0x1dfa455c1691656 0x8d43c248b18712 0x1dd24c9c07b072e) (w 0x8140ac499f87fa 0x63c4d8c2ed05f6 0x27f6230829493f3 0xf52511c55306ee)))) (q (q (q (w 0x2242a98a2308be 0x1ea617687a89447 0x63c3fd82ed0d41 0x295e10788db12c6) (w 0xa54543c46307a9 0x118c1ee4a9989ba 0x137e26f8a98957b 0x1d1a511ca230112)) (q (w 0x1b0a54cc71f0266 0xba44f64ac5953a 0x27b63d4818105fa 0x2b163718ac50c8d) (w 0x288c439826313f9 0x267c2eb49fd8112 0x175e3da86cd0d92 0x9040c782e905f5))) (q (q (w 0xcd2366c1af11b6 0x2a741c7839307be 0x1cec39b86110f26 0x5dc388872f0e66) (w 0x16441668aae866b 0x1d8c3a1871b0d66 0xcd40458775110e 0xcd60bb8435100e)) (q (w 0x2b2c52b86cd1589 0x175c023833513da 0x42421a820f15be 0x26c2023c1b302ee) (w 0x63c00780e906aa 0x236c36683a5101a 0x1eec41d809100ae 0x2894023819b0676)))))) (q (q (q (q (q (w 0x10d423588e90a02 0x83c14a81090112 0xcd62308552808f 0x1aa21c9c2950112) (w 0x4842e243a58b8a 0x148c1c94793880e 0x27f414a8033008e 0x9ec136404781da)) (q (w 0x11e4fe804701aa 0xf721c9c2ed120d 0x9b6136846301ba 0x148e14c82970d9a) (w 0xa64136827b052d 0xe2c33e426d852e 0x22413646cd8e72 0x1c7c0ea875e84db))) (q (q (w 0x27f4023826c8f6b 0x9b612b89fa808f 0x221e5028a21091d 0x118c47d48e9852a) (w 0x3c14a84f9120f 0x4ec0ac499f940a 0x8141e383cb031e 0x123c27d82fd047e)) (q (w 0x175c4cf81af05b2 0x10d407689230206 0xf2c4fc45d78112 0xad45688a2711b6) (w 0xa5c5198335110e 0x10d410785d70532 0x5dc08482b58112 0x177a023c04713fa)))) (q (q (q (w 0x11e4fe80470112 0xcd6007800b140d 0x22c57a81330e5d 0x11a2ebc16902ca) (w 0x1e6c14c488789d6 0x241e48389d09247 0x11c04484f709ea 0x26543894887910e)) (q (w 0x28740a7886e932b 0x28140c781fd040e 0xbf4230829511d2 0x278c16e851b05f6) (w 0x221c0848089086a 0xbb420a4047808e 0x2bbc33088879516 0x23a60b682fd02f2))) (q (q (w 0x5e45778a8b14c1 0x27e61038240933f 0x1a944fdc1230e25 0x281e4938a3c93fb) (w 0x1a0450ec7a90302 0x1a544c987930cc2 0x1e4e345869b0d2e 0x229a443c88710c9)) (q (w 0xe5c3d249938112 0x198447480ed00f6 0x1a5c21a820f0a46 0x1a3c1fe8133143a) (w 0x1a12291c69b0d16 0x1a1643d87bb0676 0x11c04489930a45 0x1a341bf86848a47))))) (q (q (q (q (w 0x7040768775122a 0x2a6c1218295052e 0x1f6434084070242 0x1a2c34d86970a46) (w 0x9fc17d4523808e 0x40408a4685958e 0x13ec0e083cb0086 0x264c107868513a2)) (q (w 0x80c54847a58a46 0x23a60c3830105fa 0x148e29188870f4a 0x1e4c08084df1245) (w 0x1e9604480470a46 0x83c342892f09f5 0x1e9402385230f26 0x11c3c9888711d2))) (q (q (w 0x6cc2d845238a46 0xe5c03d84a913a2 0x8b43308ac71446 0x1a5c10782fb1096) (w 0x11c29182f110ca 0x1e9627b8a3c8f27 0xbf417d818f047e 0x11c3c98523086a)) (q (w 0xbbc1758a3c8f27 0x148e02385230f26 0x1aaa3c9c0891249 0x148a443c87110c6) (w 0x168c51e45238f26 0x1b7c28f826304da 0x248e1e188bc91d3 0x60456384fb056a)))) (q (q (q (w 0x23a416d82fd05f6 0x11c0448523041e 0x1a343c6878e856b 0x1a5434b848d0a0a) (w 0x101c04485230dbe 0x11c34d82b50d02 0x11c29188e90bbe 0xad63c9820f0112)) (q (w 0x13ee0b689d70fb1 0xbf416b82d90bb5 0x5b40b984fb110a 0x85a15ac523056a) (w 0xfdc3b944fb8f3a 0x258c0fe886f0146 0x239412089f91596 0x26dc28d8089041e))) (q (q (w 0xad416e82fd02da 0x1b7c13645df8a46 0x61c11f8a3d0ee7 0x83c4db82fd0bbe) (w 0xb7428d80470112 0x1d0a023c2b50a46 0x11405d42b5906a 0x2ee41f867c808b)) (q (w 0xa2291c34f1079 0x4ec58240298842 0x1e3e25888f28bbf 0x26a3c9c4291331) (w 0x154402c409b8976 0x1e7606a89a280b3 0x29c241ec4fd1471 0x12e455b483f885a))))))) (q (q (q (q (q (q (w 0x203e211880e91d3 0x20ca479c5131569 0x65c55248338a26 0x22b625388ac924b) (w 0x294a05fc511017d 0x109c48a492f82e2 0x1e8e25787a2884f 0x2112212c4250ee9)) (q (w 0x155c4654775832e 0x232e2168966908b 0x2b4a2dfc4ad0b7d 0x12ac32f49158846) (w 0x166621685988cbf 0x1be24b3c5051511 0x143419546f98aae 0x9562ab82548657))) (q (q (w 0x29da464c4291191 0x156445649938856 0x137e2a784de915b 0x16fa211c4231089) (w 0x5cc48a45bf8a26 0x24560c58a34908b 0xcaa32fc5050cbd 0x155c558432b8852)) (q (w 0x26661c5836c8853 0x213624781fd1099 0x265a4d1c2011481 0x2b1c17d49978cb6) (w 0x7c2511c2eb143b 0x12343a541f183fa 0x2c8411a8678946b 0x4a435b4a3983aa)))) (q (q (q (w 0x295e0ba866294a7 0x1ec538c1711279 0x19fc3a386b714ef 0x1d1453b86b49513) (w 0x5bc35b4a778cfa 0x2a960b786b29523 0x2abe16c82d712e1 0x295a558c16f10e1)) (q (w 0x105243ac87502de 0xe343c24a5785ae 0x128610584a08f0b 0x19d20cfc261033d) (w 0x1742411caef1046 0x8f44484395872a 0x1f2617687c89123 0x1ab2552caa50d2d))) (q (q (w 0x48c0b14ab582de 0x234618b88d082c7 0x2a4a1d9c4b50765 0xe441ca4ab785d2) (w 0x25ac3ee867a8723 0xbea1cac16d031a 0x1e12562c2ed0472 0x4841544785846a)) (q (w 0x5bc35a4ad3859a 0x211c4d54adb8d32 0x19fc4978746908f 0x1d8c3af86b70e76) (w 0x2b8e1168a5e95c3 0x94c2d280030371 0x25b2001c1970aea 0x714001845708b2))))) (q (q (q (q (w 0x293c10d81fb04ea 0x16b40ea8799017e 0x16442ca87ad0c32 0x1d3a001c133095a) (w 0x1d2a0dcc7150a1e 0x23220e2c7150a26 0x4a41ff89330f4e 0x9d60c2839484a7)) (q (w 0xe04580031571 0x14f21cac2ef14e5 0xbc422482ff06ae 0x3c408f44498822) (w 0x15d63e6899288af 0x281414a821d0575 0x98412b89768b4b 0x1e9e0de829511d2))) (q (q (w 0x2c224b6c3890f25 0x264e28d82bf05ca 0x78e4c981e31611 0x264e39c850d0e5d) (w 0x28163888af90e5d 0x562527c4bb06f9 0x37445143cb8796 0x36406d84e89147)) (q (w 0x2bb61e3841694e7 0x10ae215842d0e5d 0xdea216c1850891 0x1f1c007444980b6) (w 0x6844a747c792e6 0x2bbe18d887b119a 0x10aa57bc37b00b6 0xec445e4afb9102)))) (q (q (q (w 0x34c4d44aff8f7e 0x1aec19c8aee960b 0x2bfc4e046bb8f76 0x270657d842b0f2e) (w 0x193c3dd833b15dd 0x193c35d4afb8966 0x10ac25b84210856 0x1086210842b15f6)) (q (w 0x1aee3df83c11179 0x1e5c4e0842b0842 0x10ae03f87848843 0x43408780e11389) (w 0x1a8c2e28708821b 0x1d1a087c70d0e0e 0x17163af873b1192 0x1d6a3c2ca530e8d))) (q (q (w 0x1d023cbcac9094e 0xb41ed42b5856a 0x232435840318062 0xaac16686a90d56) (w 0x221c2c887ad0fc6 0x7ca4e0c421148e 0x14742a6854f1432 0x1dd432b49c58a3e)) (q (w 0x16243a987410d62 0x6dc0da81cf03a6 0x86427d8b1d0f32 0x16b42c887ad148e) (w 0x16262108a490b2a 0x86c4e082850559 0x1eb42d685891472 0x43c52485910b2a)))))) (q (q (q (q (q (w 0x27140a9862712c6 0x147428b8501148e 0x2b84210851f02da 0x43e28e8517031a) (w 0x43c018818d013d 0xabc345410f8a9e 0x19b430081890f0e 0x1c6c091892f10ce)) (q (w 0x1c4c38887190d4a 0x14741fb810f0df6 0x26a2087c4210a3e 0x13744d44153874e) (w 0x43c006854f0316 0x19ca087c9bb09be 0x108457c87ff00fa 0x43e207810e89bf))) (q (q (w 0x137e21084df1409 0x19fa1e2c4210789 0x261441c458980fa 0x23e43c94657871a) (w 0x14042a787df0bf2 0x1ae2433c421065e 0x1c0c3a58691149a 0x23e60798ace8d73)) (q (w 0x10ee21d8a5d0d21 0x1d2a4c2c0f314a1 0x22ba4ddca51153a 0x1e32457c42110ce) (w 0x14044578743091a 0x27062108557087a 0xf5c2fc83a70789 0x2a7421e80ed0c0a)))) (q (q (q (w 0x10842ab85010a9e 0x6044938a44938b 0x1cbc4e28acb0f52 0x214c0534a058e62) (w 0x1e5455c847500ee 0x1a7c3c388270cea 0x1fac09986010bfa 0x1cf43a58a4d091a)) (q (w 0x214e21087970e9a 0x29c1ae823d0179 0x1e5455c841700ee 0x18041eb87870782) (w 0x60452887eb01da 0x22bc197837f1596 0x108420d854f07ee 0x1d0c1c489c0817b))) (q (q (w 0x2f62ab83f7017a 0x1d043ad83891389 0xfdc5028853017a 0x106c28e854d0a02) (w 0x1ea452240bd8a2e 0x5e434686711516 0x20d21aec73102ee 0x188c32184c9112e)) (q (w 0x22440534417891a 0x105c417883513e2 0x17f42fc88270c86 0x29342aa848d0fd6) (w 0x1e5c3a6873d0e96 0x258418048918842 0x5e434b867b1516 0x105a44bc16d02ee))))) (q (q (q (q (w 0x5b444b838910ce 0x1ea432348978aae 0x5e434786731516 0x28fa44bc89702ee) (w 0x1a5433c8a8b0f52 0x224444b817702f2 0x2f40b6835d0f2e 0x145c20d851d07ee)) (q (w 0x2a2c3d486e2817b 0x5dc0bc869b0cfe 0x1d8c2858389115e 0x1d443af873b0e8e) (w 0x106c28e83f7017a 0x105a05ec517021e 0xe24457886702da 0x1c7c2ab84ab0e36))) (q (q (w 0x1c5438987110e32 0x145c1fb810f017a 0x1eaa05ec51f0a3a 0x43e2108129059a) (w 0x1fc3d1435d865e 0x1eae03e879e882f 0x240c1ad83c7083d 0x22460ea835c90cf)) (q (w 0x22c40887af1491 0xfba44bc421148e 0x75447984770c7e 0x185c2fc85bd065e) (w 0x17ec464463f8842 0x240c1ad8aec915f 0xe2c2db87dc86b7 0x249c52c45b78842)))) (q (q (q (w 0x2b243cb873491e7 0x2706413882e9207 0xd6a4e2c4b50aa5 0x1cd2502c867081e) (w 0xd721d2c737074a 0xa8c3ad86b31642 0x28664ea80a686bb 0x1924529c56d08e1)) (q (w 0x16ec4644649906a 0x1ecc46445bb891a 0x213c51f4ae1906a 0x128c29686430c7e) (w 0x22c2da8a488c7f 0x29c4d083a502da 0x2f41fb89d5078e 0x2bb62108133085e))) (q (q (w 0x232424689c10bf9 0xe94166835d0d62 0xfdc433813315da 0x2f421789d5014e) (w 0x1e521d2c40f0842 0x5b40c089630b6a 0x754379864c8b6b 0x193639a86e50266)) (q (w 0x19342a984ef0c7d 0x106c10a83f70b6a 0xa8c05e89d5014e 0xe243a545b58842) (w 0x2c4c46489bb0eb6 0xe9c1eb80ed0a52 0x16443f18645078a 0x6044b181330f2a)))))))))) (q (q (q (w 0x10844ea80a702da 0x5dc07984248c7f 0xb0c31f82fc8c9b 0x85405e83f70b6a) (w 0x203a2dac41b0546 0x192c33887a102f2 0x2c4c52285290f52 0x19e231fc7310e6e)) (q (w 0x17e409985b71192 0x214c565843d0c0a 0x192e210816d0302 0x1bce51f85bb1629) (w 0x4cc37982ed05f9 0x1544277863f0c96 0xe9420d835b0b6a 0xe96151821507ee))) (q (q (w 0x2c4c338878d101d 0xd722dac7310e6e 0x2754053840f10ce 0x10bc39b80bd07ee) (w 0xe942ab85550e9a 0x5b444b435d8842 0x219c4d080a70e82 0x103c1e389d50d56)) (q (w 0x10bc1ae872f017a 0x29e449943a58842 0x20243a0848d0f1a 0xa8c10a83f706b6) (w 0x1cbc1d2873d0836 0x1aec35d0e86 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282282671080404632232341659680),(2,9924645567924050935814),(5,12081004679),(7,12081004683),(8,12081004691),(9,657604719695413264),(17,127242025229758921382625287),(18,7674638256168722636940),(20,123160269013145),(23,130857051480199),(24,14899339399),(26,122060623413383),(27,16845693063),(30,673463562581079987266189926414),(31,102815948341393),(34,53198639705774138227523718),(35,824229107063308335),(41,316947410733078338533331492890),(44,1004403334030155911),(50,16616688715103144019930474951534026758),(58,435806883542358030672054009992),(68,8228072085981523329071),(70,1582191371073917348503010435743750),(73,8781442908838572466311),(74,999913480378261639),(77,932341341542989959),(80,113261375783055),(81,139100771664026),(83,11677712430),(93,8929151952371149299727),(94,138005018550478),(95,11585037213481465954351),(96,14094557334),(100,282270278373146871828672757766),(101,127242468005662085500534803),(102,121506773541000),(117,121508719665298),(124,14462490561363849658374),(125,1135009372759752827),(134,209530010094338696736556621852831749666599765115322385),(135,37782326473734976247775261),(143,15089733908563463725062),(154,37782879876059934501347342),(155,30225248653401504820248600),(169,999899183036121171),(177,18279055392630417381045287687725170702),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,842273747645841542),(208,124804368777350),(212,14905419600110310195234),(213,95117554827398),(214,99515601338502),(216,23757471843),(220,1089994267609227360),(221,272375220133727719269328928782),(225,8781668101465398689926),(226,1053965470590263392),(228,16980091063),(235,2170465435547780508135207559380998),(237,163425616307353245215308726278),(241,1139513522344116363),(247,71335294344913888814252206),(248,1053939631262097546),(249,71939720181062681064751242),(252,138554706968699),(266,16912957563),(280,11812446353),(290,11585118260682304167978),(293,554634920479748941087445852174),(297,279806791223248854758038175773),(298,1711436584387829820),(306,1094477525801844870),(307,75566829861463123251609746),(308,1089973376620331187),(309,1089971177462849682),(310,9224425981984200106158),(311,1089973376620322962),(314,10552551022343408713807),(318,851279846114009238),(333,1094477526070509718),(336,12765628837499559862301),(343,10551960978765352484889),(346,14020579407057715413052),(377,114852675792885822689599517),(378,1139533315029967005),(392,14794739153262386675778),(396,179225227747334),(398,13892763783),(399,1071980970021085319),(402,708177872398634426966338822176),(405,57491443542417847953778846112267059206),(410,12081004711),(411,817138957293764683090524438599),(414,8670987650768647307402),(415,1130528314731618442),(427,130307833077937),(429,9298253517066715504846),(430,9298253509368925364283),(441,71939720343210412343918790),(442,936862535504150670),(443,14161494195),(456,122407908650548009959440401),(457,12684861579),(458,139099832058001),(470,1522266157712302098),(471,1522279351851835410),(473,129207515963567),(482,12765696388745191374907),(485,8117526762517462990988),(501,139103993315503),(516,16980386013),(517,1013431972687749265),(518,139103322226848),(519,15101304989),(521,16980353181),(522,12282396844),(523,232756908816962640674497576977),(524,1139548160517611708),(525,138553499295900),(526,71939277553793147855814795),(528,95),(529,4612217503663067455548),(530,34155733486838173420224534),(531,38689205310393581574504470),(532,15385147560759608705083),(533,37783101309046414865981457),(534,9335178529861837504669),(536,123708950970513),(540,16980467934),(541,123155504037921),(543,1135035762783133774),(548,71939277558301698507194507),(551,23757406307),(552,34458075653734221088358466),(554,16242262243),(555,123615100178951894835863575),(557,9224466514930870706330),(563,1076482370826461334),(568,13577366650333239713871),(572,626470808709100253714046173364),(573,100615112966278),(574,75868876889454591134261390),(583,12550799533),(586,13429788191944845393964),(592,623997346445275234277795537066),(611,1089975026156232870),(616,123709958095005),(617,37783322706010695080042525),(620,15385134061507209478194),(623,34231393776213284379926112513755971606),(637,272375220170643727613908172814),(639,224308358955062),(645,16912490593),(657,128657693171867),(664,4612217505313006010448),(668,16241868923),(669,16242155709),(677,15643415502336132235358),(685,1837539574789570656),(686,14351864145614343323654),(687,37783101309053563100954672),(688,14499438098204019736582),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(692,3948040130970779885582),(693,3449143),(694,3481969),(695,10588926520659726876686),(696,3547451),(697,3121439),(698,15827716275247633399825),(699,8670974130622171545738),(700,14794739135668052885538),(701,1089999766509469807),(702,3350797),(703,1135030261869674529),(704,3481873),(705,3514641),(706,3547409),(707,14499591248083033849922),(708,1134986279256711183),(709,3449113),(710,3416349),(711,3023135),(715,14020102025498757660732),(716,316949526648496148150208380945),(717,15938563407515485061214),(718,1801510777770606688),(719,3187043),(720,3187015),(721,137451504287917),(722,75564800543959785722470572),(723,1089968428347703312),(724,3383599),(726,3481903),(728,316946806270105474226085740558),(729,9224435015571264102539),(730,38884462646534829383929628771786276896),(731,38689205310393031818690577),(732,3547447),(733,2596457951153642103676564903944218),(734,3383611),(735,32340979549720044529565710),(738,104581381609634144050708506),(741,80273610948675),(742,14647165200672710262850),(743,15101296797),(744,14942313105852063088706),(745,80273610948709),(746,1089951383434608754),(747,86445796998725565218553878),(748,15052993570294320398402),(749,98967590502428),(751,1004405532851937419),(752,2072780),(754,262466865186225991416331452422),(755,3023183),(757,3481935),(758,3514703),(760,34458075586179676921987090),(764,3383643),(765,2842911),(767,3514715),(769,1053922586415644778),(773,3023201),(774,2596450522304369832751454587600922),(776,3394610777814538125334),(779,3383659),(780,3416427),(781,2974043),(784,75566793022032467763355787),(787,15704899695),(788,15101214870),(789,133605763694638),(791,3383667),(792,3416435),(793,3449203),(796,102266796204086),(797,37783285790007848596078624),(798,37783285790007848596013088),(800,2842959),(802,3416445),(803,12081004634),(804,37783101309056312685486140),(806,34155733486838173957218329),(807,130855844044935),(808,4169319985712596197393),(809,15348267597156779409502),(810,15495841549746455822430),(811,20771479618803674029681954077615988750),(812,15790989454925808648286),(813,12081062060),(814,1053937981860438171),(815,309520677302469797786270695441),(819,2535566148037980298539400262008846),(834,12148129936),(835,138554707255456),(847,4169319985712998858769),(848,1540145),(860,38884462646546315175223054138949984288),(861,123709890896079),(863,100067639132214),(865,102266662387770),(866,33248374958270805893660686),(868,927821796849270862),(869,27203930336646697224339496),(870,8929151952371149709393),(872,1008886590141939808),(873,851282596369686674),(875,316950432973840415854866948125),(877,12765709907790410670109),(879,15772401851),(881,138550546104444),(882,7707939641897195675300508390244412),(883,16980467937),(885,133606435176655),(888,492768416337603473975611538198276272898063),(892,10588994115339423547452),(947,8264925050529462878257),(948,12322934001327489499206),(949,11142328842871013457937),(950,3383583),(951,1008908577555570715),(952,12987084341976047943712),(953,9224371938788671660206),(954,2028404386284037923462673126735878),(955,15237587132714522099806),(956,12617752721),(957,16779165921),(958,2596450522304369846280947382288416),(959,2596450522304369846280947113787424),(960,1482912),(961,1071952929722843179),(962,1134992876326314011),(963,3547423),(964,1950110317845626894),(965,1058448728514674830),(966,13023964333070158233692),(967,133606435012781),(968,2482463),(969,12322906976431257542726),(970,1288079525166710798),(971,128656685785167),(972,11142315338119512449038),(973,137453853008022),(974,6936818040514165268627),(975,1288082823433101326),(976,3514721),(977,232756908816962640674497576974),(978,139099764883480),(979,12550856879),(980,11611119761),(981,10551974502760118951953),(982,3416379),(983,2580767),(984,707150362641645626),(985,3121499),(986,9298212957725321977899),(987,1135009372759654556),(988,33853022344527157685223464),(989,13960339658),(990,139103322103968),(991,123709286916303),(992,292182261094393750386712428558),(993,2028448957264014187361744988487686),(994,3547439),(995,1071955679105892491),(996,96218878574749),(997,139099966382240),(998,3514655),(999,2596450522304369846280947382222880),(1000,1135006074023149614),(1001,14315123807345938333762),(1002,16308863143),(1003,1139548157229023386),(1004,85772108308513),(1005,8781708627814328426662),(1006,1288072926284955665),(1007,3383631),(1008,21269879237803836422893505246585421841),(1009,3416411),(1010,1071978771065200782),(1011,2744607),(1012,33248411874276951449616401),(1013,1558296054712582203),(1014,138548666703896),(1015,1499296),(1016,15100993689),(1017,100617059385486),(1018,16980074656),(1019,123155772080155),(1020,8781492448984833335435),(1021,272375220170643725414884884494),(1022,138001193001106),(1023,316949526648482645597663445006),(1024,1126002723462226090),(1025,102816619372691),(1026,12507189738243388162054),(1027,138553498763357),(1028,12684861530),(1029,138554371612844),(1030,123159598211216),(1031,106390084321065885076029457),(1032,94905289007684416478355482),(1033,12550856864),(1034,1126003273485410347),(1035,3122240455364105195389349438561857214248787978),(1036,9224466542421882806442),(1037,91277958146518317667762190),(1038,71939277558301695017074823),(1039,9224444022773874122891),(1040,9224444022773874024587),(1041,123155772473377),(1042,916112505662629218849355423799),(1043,3481963),(1044,1139548160517701813),(1045,1071960626908471438),(1046,11585073225236054728730),(1047,109411771653779054783848495),(1048,16980041900),(1049,316948317316762585062955171887),(1050,14020088508102268911676),(1051,12765709902292852490266),(1052,13577366650333239574576),(1053,13893189774),(1054,11437499272096421175318),(1055,2914801762269296590870),(1056,128452869835063674763034666),(1057,8781650092015765012555),(1058,4722803382066648162318),(1059,8302034747196278227089),(1060,123709957972128),(1061,16979828881),(1062,131404190294170),(1063,1417376),(1064,819750799357165583),(1066,138554707361915),(1067,14832787659),(1068,2596450522304369832769048921391130),(1069,38689980141205272815878223),(1070,37783285790007848596029514),(1071,1013431976244920477),(1072,13356005721448725102666),(1073,1288079525166710806),(1074,12617752729),(1075,9298253517066514055324),(1076,810744151671103634),(1077,1130532713315066002),(1078,137451504312490),(1079,139104060407995),(1080,10551960980964577091606),(1081,133606636503227),(1082,85772108693537),(1083,8781650092566124912779),(1084,1657386792527863887),(1085,1695891),(1086,21270183535852147381295922069845049373),(1087,13892804755),(1088,1982671),(1089,316949526648482645597663477782),(1090,12550643865),(1091,10552240223384739512342),(1092,139103322103961),(1093,75566645439072129009696972),(1094,2596450522304369832750904227741722),(1095,2596450522304369832749255295909910),(1096,309517351981630540618521763869),(1097,896375582879170238531899047978),(1098,15101034649),(1099,386275075136860651513390039069),(1100,15975411822828426936342),(1101,316941969976585266137389023246),(1102,139104530317534),(1103,130307229204685),(1104,130307229204692),(1105,14161469587),(1106,16779165903),(1107,16309379294),(1108,104575551798932480008347677),(1109,708163969013839079286820306966),(1110,4169401060405050474528),(1111,10588913034053053702170),(1112,21270122678718304954727089742430199840),(1113,14094090311),(1114,1441853),(1115,1126002723126485146),(1116,15101296848),(1117,15101190304),(1118,1720527),(1119,11622025295916985712700),(1120,874052768652985755752269996046),(1121,12282380423),(1122,316950433232094832887337541661),(1123,15200693646216638726204),(1124,12765628834750780792858),(1125,38690127764690308614586390),(1126,122059079606410),(1127,1071980967940710535),(1128,14898749463),(1129,8781442908838840983698),(1130,12281339927),(1131,75566645439072127398830219),(1132,269902967976462551764787347462),(1133,11678253200),(1134,9224430485583491883162),(1135,15101296800),(1136,1558314196654506013),(1137,137454725898447),(1138,16779034831),(1139,16779059407),(1140,12282364079),(1141,16779141345),(1142,14899396691),(1143,16979853469),(1144,292182261094393750386712453134),(1145,1008900885269684320),(1146,114852675792889672457085020),(1147,14942272563556993163270),(1148,21270122678716490975620771202434539537),(1149,133055806865606),(1150,123709957996701),(1151,9335178530961013301405),(1152,9224430486133851676826),(1153,15705161839),(1154,133606502392010),(1155,8929224047353415524532),(1156,14351864159359312551942),(1157,71939277553795349765021835),(1158,12322934001327489499150),(1159,14899396743),(1160,1089975025887764626),(1161,75566792792319196128297106),(1162,86444136643141245315014673),(1163,1139539913106366621),(1164,619040748739955635969806680235),(1165,14898847767),(1166,13651540941144572452914),(1167,1071960627713802415),(1168,589330189051575192122328989834),(1169,1745103),(1170,247607957310063223079140941863),(1171,12148015261),(1172,75566792796825545340256426),(1173,103916063924278),(1174,14094229654),(1175,4169446095851568209937),(1176,15385161086953734373468),(1177,12987016787981905813536),(1178,13288783955),(1179,1139548159443607725),(1180,138554707181757),(1181,1126003273486385299),(1182,1288079523354746894),(1183,133053122240658),(1184,98416425255046),(1185,114852675792889672054046765),(1186,75566792792319196463841419),(1187,12282355862),(1188,8781438389294415822982),(1189,114363102257291),(1190,8634085135073625366571),(1191,15168299174),(1192,1017927327454445702),(1193,309519165923789295375412863002),(1194,837748699420827695),(1195,129207516127419),(1196,139103993315535),(1197,1695894),(1198,29922832695026112912244742),(1199,1089933788496666641),(1200,98967925956720),(1201,113259361722383),(1202,13577380161130242375697),(1203,517286689427102108695301729244003095109658),(1204,927843788289327131),(1205,102265051283483),(1206,100949475383920686996774982),(1207,1058442130840731787),(1208,133052987965554),(1209,1071955679240380558),(1210,8929034876926873976946),(1211,810746351097077906),(1212,104878373558647647747260430),(1213,1071955679173271724),(1214,56826413423925238221193362),(1215,75566645222872955261149354),(1216,75566645222872955261149357),(1217,133055739748507),(1218,264946977058585753524415758361),(1219,1094505567106941094),(1220,130857051668551),(1221,626473226671194738295756398762),(1222,1139539913509036205),(1223,75566645218362758362513550),(1224,113256207884305),(1225,133054732394574),(1226,1008908581582118970),(1227,139100771745964),(1228,826977195281765158035220733966),(1229,55500015417953798553689371923616022542),(1230,8670987641421523443850),(1231,774703258211721249),(1232,9298172445125791449244),(1233,15906275499),(1234,56826413423925238221193367),(1235,12550840480),(1236,999914578212225170),(1237,123709286916241),(1238,1071953480082710663),(1239,103916131229862),(1240,990887036314665108),(1241,1067475718978773158),(1242,130307833036971),(1243,16980074672),(1244,122608029384762),(1246,123709219807439),(1247,16980025520),(1249,111612913737874),(1250,137454725873839),(1251,117112015798416),(1252,9298212923638247186507),(1253,12282405030),(1254,116010960478358),(1255,16979976365),(1256,1089973376687440038),(1257,75564800543955386132258950),(1258,16779034799),(1259,12550668445),(1260,927841585306673206),(1261,8301989711201145569452),(1262,927841582420713487),(1263,15385161086951720706077),(1264,138553498542176),(1265,139104194642107),(1266,15033810990),(1267,9298086833846011830353),(1268,122607627501646),(1269,103916131229846),(1270,752187459232735366),(1271,8302034749398724493456),(1272,8265069165717538734161),(1273,8191291231260732743815),(1274,896305464738879200475201789994),(1275,75566645434542688241582255),(1276,130304007585936),(1277,102258473934875),(1278,102265050841115),(1279,130857656131771),(1280,1094478076094898346),(1281,15235186860),(1282,1135040712532533454),(1283,774707107375284248),(1284,98967590592646),(1285,12550791341),(1286,138554707173556),(1287,8929151952371149840465),(1288,1089956880120168541),(1289,9224286370945775779996),(1290,1058449279075877039),(1291,623993417030397990976980574350),(1292,137453852409902),(1293,123615100178949695544115210),(1294,103366241140880),(1295,1126029664986939562),(1296,842273747646161041),(1297,139100369043600),(1298,12282380435),(1299,1135023666880766131),(1300,75566645218364407764328587),(1301,12550856851),(1302,846779546565165203),(1303,9224430507025579237546),(1304,76171551079744411880792234),(1305,102816619528342),(1306,8634085101539662078048),(1307,15100936345),(1308,70729023284802011896602667),(1309,1139513522210095258),(1310,98967590469656),(1311,128654941454442),(1312,12081004715),(1313,14966014030),(1314,113261778665550),(1315,10469466139),(1316,10552240223384739512334),(1317,139100771729578),(1318,1008919573410086987),(1319,8191286724913870004366),(1320,32342160285471893740584982),(1321,15680295474736128598095),(1322,8633913996085943459883),(1323,103916399681708),(1324,123157383315552),(1325,837755298705260571),(1326,123154966257689),(1327,32342123247851515010088977),(1328,98967590404112),(1329,16980025504),(1330,10551960980966120595481),(1331,94018513068170),(1332,128656685785135),(1333,103365838373009),(1334,1008919572671488015),(1335,122059885011091),(1336,1288079523153321998),(1337,1126033512673271955),(1338,123160268374094),(1339,10552627567043258761263),(1340,1540129),(1341,1292601818639646749),(1342,9224218816401206624403),(1343,8781582520977380950155),(1344,14351864157160289263626),(1345,2596450522304369832751454587535386),(1346,1013431975841890449),(1347,14899888295),(1348,10552672603039532548143),(1349,12147990681),(1350,673463561068343382183501725703),(1351,15200626076827052007456),(1352,1134992876326101017),(1353,15101034653),(1354,302085781556268755175642152974),(1355,1013431976177434769),(1356,138550948364315),(1357,563003283695091741),(1358,37782510941179011878092822),(1359,10588913034053053702173),(1360,1013431976714731727),(1361,1657454962584330319),(1362,85772108431393),(1363,111838699158661418466492466),(1364,503638176163533737373012752362775085645858),(1365,12081045675),(1366,10588926520659726909454),(1367,133053592068210),(1368,10551960980964375732246),(1369,9224444022772263690413),(1370,1008892084880678937),(1371,15100977309),(1372,10551947481162623344672),(1373,6125886919503621523204764672057358),(1374,122059884912790),(1375,1013431976714248337),(1376,16913350779),(1377,16913416315),(1378,11745468573),(1379,99517682008208),(1380,13825335403),(1381,113259362132049),(1382,1053965466496622688),(1383,2596450522304259152297455878586385),(1384,1135028614683091123),(1385,11585118295317188853789),(1386,8781492448434943303822),(1387,10551960991960700026902),(1388,98967590502555),(1389,1089956881932107809),(1390,927820693310414895),(1391,13825335343),(1392,309519165923766794971609792538),(1393,53498915531039119662907409),(1394,1134986277444886544),(1395,7516430363),(1396,10469900315),(1397,1126002723260825754),(1399,122059683348614),(1400,32342160285471891928621070),(1401,1004405533321822364),(1402,927843781712404495),(1403,71939277558301698507194502),(1404,316948317427443066547642564630),(1405,129207516135631),(1406,1932094270068727822),(1408,21270122678717397780733520405212692506),(1409,16242262139),(1410,8191300224714749968535),(1411,10470252679),(1413,8928926761944420720733),(1414,12483518599),(1415,837769592356388891),(1416,1089971177462792311),(1417,1053955570891857998),(1418,12081004656),(1419,1135035756072149085),(1421,837755299107913761),(1424,1053944574902657067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570515,get4 s2570515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1c4d0818d1511 0x1e142e286010f0e 0x275405383f710ce 0xd7405e840f0842) (w 0x24340458a18874b 0xcbc3f585fd0bd6 0xe943a8835b0ebe 0x1d8c3a380bd07ee)) (q (w 0xe96210835d0e76 0x1a6c3e48a8b0dc5 0x22c0b68177014e 0x17ac302836d1266) (w 0x171419785fd0bf2 0xe2425387470ebe 0x4cc1ad84210e76 0xe94217841b0ea2))) (q (q (w 0xfdc1ae87470ec6 0xd7651a874c86b7 0x1d0a1d2c48d105d 0x218231fc72f0712) (w 0x2ae439e464b865e 0x1cc4255874a8de7 0xf1628a83c48f0b 0xab2417c5f9151d)) (q (w 0x60453548538f5e 0xd6e275835a9377 0x1adc3af8a9f0649 0x238435443258e76) (w 0xcbc47086b09383 0x286621083ef1382 0x195a49ec93d0d51 0x1ac43598663065e)))) (q (q (q (w 0x24bc33646578842 0x1c4438c86a50e36 0x24f44988590946b 0x199a498c9631626) (w 0x199e210875b15d2 0x2a260b6896315e1 0x1f8c1ea83a71431 0x59c3f48591062e)) (q (w 0x2a2433c838d0246 0x258c0b689030cce 0x8d432b4a198842 0x240c50c86b30cc6) (w 0x1554498465792c6 0xc940b686570e6e 0x2b2192c16d1582 0x1e1c2c281670286))) (q (q (w 0x8d4264855f0c5a 0x19cc2468555071a 0x1d1c35587410e86 0x18ac4b183250e5e) (w 0x5b4481842f13aa 0x14a20a1c421031a 0xc9658987370aaa 0xfdc1e381431341)) (q (w 0x219c20d842f017a 0x97c0ee865a8287 0x157e1c587e084bf 0x243a2c2ca6f1351) (w 0x10842af462b935a 0xafc12f82bc8abf 0x24e0df809284bf 0x195e21088af02cd))))) (q (q (q (q (w 0x216c1b883a71165 0xa6a3f0c421065e 0x67214dc1c1020a 0x280422d805d0272) (w 0x1a4447c867480bb 0x108421d874b0e06 0x3b43f0867888b7 0x116c3e788cb0716)) (q (w 0x108421d854b0bd6 0x1f8609c81a088b7 0x11ca433c3890eb5 0x240c39d87351626) (w 0xc840df846888e7 0x4ec3f048af8972 0xdbc19788668fc3 0x1d42433c42106e2))) (q (q (w 0x4e436448b386ba 0xa6c02e48f98276 0xcbc4f8841680bb 0x10843a5874d0cea) (w 0x105e2ef800e8537 0x157a2efc28b1335 0x26ec336855f82f2 0x155419786490586)) (q (w 0x1f7c31188788c93 0x27943888af5121a 0x1c54197848d0c92 0x1c4438c871f0e36) (w 0x53c17e46499206 0x1cea12fc2db04be 0x1d9c14d45b58b6a 0x177c56b429b8e9a)))) (q (q (q (w 0x1f143c387df0436 0x116c21e860f0c0a 0x16d222dc42112c6 0x1cc434681770ef2) (w 0xa6a2dac88505b6 0x53c0c082bf039a 0xa6e16d82fd05b6 0xafc56581cd08b5)) (q (w 0xfdc0b6814f0302 0x142c17e82db1206 0xb6c1fb85b50536 0x97c02e89e5110a) (w 0x103c1fb864905b6 0x1bb43268700829f 0x221412f805d0d1e 0x1c4c3a1873d05b6))) (q (q (w 0xfdc207814f0e5e 0x2b040a1835b017a 0x2f60f3819c80bb 0x1720a1c50b13c1) (w 0x230202ec4eb140a 0x12bc212893301da 0x21620a7c4210712 0x8fc579425f8842)) (q (w 0x1d3449786748537 0xd6e39e86ad0e96 0x1444197897907dd 0xd9444d445b8842) (w 0x10f21b2c42106d2 0x1e1c302816706ce 0xd941f986010bf2 0x10840b243658842)))))) (q (q (q (q (q (w 0x5a6210816882cb 0x5aa0b3c42102cd 0x10841f9416b8842 0xda621083f086cf) (w 0x10f21f7c42107dd 0x10841fa43f18842 0xdb6210836c87e7 0xdaa1b7c42106dd)) (q (w 0x10841b8436b8842 0xfd621087fe86e3 0x1f0221ec4210ff5 0x10843be45b58842) (w 0x192621088708bbf 0x1dda376c421111d 0x108446247778842 0x166e210859a8efb))) (q (q (w 0x194a32ac4210ca9 0x108432c46538842 0x152e210854a8cb3 0x220a3e0c4211119) (w 0x108436b47fb8842 0x29e21080a68daf 0x22a23bfc4210efd 0x108429847ff8842)) (q (w 0x1f3e21087ce8a63 0x266a157c421055d 0x10843d148598842 0x21c62108a488f47) (w 0x2992306c4210c19 0x108432f48838842 0x223621089668cbf 0x2a52419c4211065)))) (q (q (q (w 0x1084580488f8842 0x22a62108a829137 0x1e22460c421159d 0x108447847898842) (w 0x2262108088918b 0x13ea029c42100a5 0x108402344fb8842 0x58e2108162808f)) (q (w 0x26620ddc4210375 0x108444348f18842 0x24c62108ab0910f 0x175a455c4211155) (w 0x108443e45d78842 0x22c621088b090fb 0x2b5a4b3c42115f1 0x2bf432c44218842))) (q (q (w 0x26662ff865892f3 0x15643b0499b8db6 0x278611380a69343 0x43a12dc25b0cb5) (w 0x2bc4352410f8806 0x281638987110e32 0x296a29dc53b0889 0x2baa50cc16510c6)) (q (w 0x15543714a4995b2 0x1f40b44a5b962a 0x29be497875e94cb 0x109c541c1230e89) (w 0x41c04a837f1513 0x3cc2a0887b07b6 0xa0418d84330d32 0x1ce41c48a88812b))))) (q (q (q (q (w 0x1ad434c80f3012a 0x6340c081870e9e 0x2bba04ac16d0a82 0x21ee41d84330122) (w 0x4cc34c88850e39 0x5a40b58a7702ea 0x16c4316828b0f0e 0x1bdc3b082350996)) (q (w 0xdfc3a285490a82 0x19f441d80770f76 0x242c577487b90f6 0xc6c25b843310f6) (w 0x20ee219883b0062 0x11a41a6833f0aa5 0xc74016803306f6 0x1c18d84b70866))) (q (q (w 0x21ee2198aee867f 0xc540e184f90f8d 0xcec19c805b08aa 0xc6c25b833f10f6) (w 0x2bba19cc83b0502 0xc0219fc4330062 0x9fc588483b845a 0x18b43c384209513)) (q (w 0x2a562d884cb0516 0x150433e8a0f046a 0xce439c808b0a92 0x2ac6217844a953f) (w 0xdfc1c48acf8e9e 0x15242a08a9495af 0x61c56b883b0116 0x1d8419c8739153e)))) (q (q (q (w 0xbf411f8a889077 0x20ec0b682810602 0x83c41d816d11b6 0xbf411c8a889077) (w 0x1d12544c2810602 0x1ad403e8a95908a 0x5fc33e8a0f0e9e 0x29c54481870316)) (q (w 0x1ce42a087611076 0x1e1c532483b8672 0x2bae1ff87449513 0xdba4c5c51b1315) (w 0xff43a248d191a2 0x1032577c42715db 0x146c4ea4af3885e 0xf7c1f085d895f3))) (q (q (w 0x13c043880495fb 0xda41b3836f075e 0x16442ca87e30bd6 0x48c0618317055e) (w 0xf043a2810707aa 0x111c35a83f7006a 0x63442f83b9108e 0x1cac1cf8315085e)) (q (w 0x1ce42a285490dba 0xa0441d86990672 0x24c022439f86fe 0x1dc04580a70b4e) (w 0x177419b40458cfa 0xf842e685870bc6 0x24cc3b8840507fa 0x1814238836f06da))))))) (q (q (q (q (q (q (w 0x16543b6856d0bd6 0x5dc2a4854102d2 0x6045858094866f 0xebc25c8044875f) (w 0x1d3c19b808b014e 0xe7c1a1839d06b2 0x1ce4395875706fe 0x20ec34c80f30672)) (q (w 0x1163b2867d0ec2 0xcde05385a70601 0x82417f43598116 0x13e449c83028413) (w 0x20ec01282091622 0x24e417e40258502 0x9411f8b1109f2 0x1d3a012c67d0502))) (q (q (w 0x114012818d075e 0x9633e87610eca 0x2543a78aeb0d69 0x1163b0818d0302) (w 0x8bc43c846d0929 0xcdc2a4883f0376 0x187c2ee83190042 0xf7c1f085d10b0e)) (q (w 0xdb44998771068e 0x15b42f5860506de 0x1e7c0bb85950eda 0x2bcc56b83590e9e) (w 0x1d5c0128525008a 0x1ce42a485410e56 0x20ec34c80f30672 0x1aa012c67d0ec2)))) (q (q (q (w 0x6405780ab046e 0x15f42ee83190002 0xf841a385d90b0e 0x1dc4499814107be) (w 0x1cac3ab874f031e 0x61c680a50d32 0x21ac0838455115d 0xf541ed89ef01ae)) (q (w 0x6625c842f0ef6 0x1ad43e489271621 0x1d3c000893315d6 0x160405285410032) (w 0xc5c1b6876d0c0a 0x5a42ca85eb06de 0x20ec34c80f302ea 0x1d84012838d00fa))) (q (q (w 0xce439c85490502 0x454f86f68003 0x1d8401280a502ea 0x1e8a000c83b0d32) (w 0x29a00cc32f03aa 0x96116823511d2 0x2742022c0ed14c9 0x1c2c3d381bd1396)) (q (w 0x29434240958002 0x3b456d883e8157 0x26bc11681b313d6 0x63417e8301124e) (w 0x25437b80ab0cfa 0x1ce4000870b0fe2 0x80c4b840ab9102 0x8260c682fd0602))))) (q (q (q (q (w 0x6cc3c380450531 0x22c4b285b10c5a 0x19f4507802502ea 0x25437b80ab0412) (w 0x15242a087f10d32 0x1ce43b080010e16 0x23440b440459102 0x2ae1dd85f0812b)) (q (w 0xdba104c95b0e71 0xfec1f8422f8116 0x9ec50642378702 0x29a140c29707ae) (w 0x1d3c2a08047128e 0xcde000870b008a 0x11c053897511d1 0x40c022874f0a82))) (q (q (w 0xcde000870b066e 0xcdc19cc1bd1395 0x1d3c2a08047014e 0xcde000870b008a) (w 0x59a1acc7e71219 0x3bc2b3439d8242 0xebe5568168873f 0xdd439c43b980f6)) (q (w 0xf7e28d853c86eb 0xc02236ca8b12e1 0x1ad42368471847e 0x5b40bc81730cfa) (w 0x12540bb8698892b 0x161e3c3859a892b 0x5b420545cd82d6 0x19f22eec4950e9e)))) (q (q (q (w 0x177634c85dd02ea 0x5b42aa840d0ec9 0x2b6a2f1c4950e9e 0x249410c45dd8bba) (w 0x187e09987448be3 0xbf4101827d12e1 0x9f62ee816d0602 0x22c402c4310e71)) (q (w 0x196409087cd02d6 0x12a4175871d03f2 0x178c37b8971155e 0x1ad40b8867d0b4e) (w 0x9f40768761066e 0x1d3c18082fd0406 0x80c236816d092a 0x17740b6830105fa))) (q (q (w 0x11b61c4873884fb 0x1a622eec1d50f81 0x1daa2f1c27d0052 0x287a3b5c4a9046a) (w 0xff41f7483b9426 0x24864908a4e90d7 0xdb246ec52111b9 0x17ec15745e78bce)) (q (w 0x26be2fd83f2928f 0x1d2a527c219014d 0x232254fc67514be 0xc5c1b84aad8bfe) (w 0x10440c1844695af 0xdb43f387dc95b7 0x2bfe08d816695d7 0x1e52580c31711f5)))))) (q (q (q (q (q (w 0xaaa4d7c133135e 0x28643894b098f5e 0xd344454887910e 0x155439d488b88fe) (w 0x15444b982289433 0x15442a788189617 0x136626c86529033 0x282c2a785a505f5)) (q (w 0x48c15745a585ae 0x2c760b885989633 0x89258fc2db1375 0x21042a54b2388ba) (w 0xcbc255855e9083 0x26564ca8a048abf 0x77416c823912fd 0x2c9e413854a964b))) (q (q (w 0x9aa594c3fd1265 0xe5c1f8426b81ba 0x2cb62048abe9657 0xd9a597c1230ff5) (w 0x6fc04d4b3187fe 0x77413d8a409667 0x2cde28d886c966b 0x19624bfc22312fd)) (q (w 0xcbc4204b398bda 0xaea420c4ab0a22 0x25ea32ec2bd0cba 0xfca59dc2e305be) (w 0x28e44aa4b3d865e 0x1f0a59fc2190436 0x1fac06383bb009e 0x6c2ff889b0ffe)))) (q (q (q (w 0x1fec32c87cd02ce 0x1f3c2ef83270242 0x1f0e03e8aea8777 0x1ffe2ab84070f9d) (w 0x22c2575c1291661 0x14344bc48b1894e 0x1cdc21787e492f3 0x2ac40c6867b00fa)) (q (w 0x1cda598c07706fe 0x1ec03e86f50976 0x1544225818d0cf6 0xd9a37ac37f1662) (w 0x2cc61fb874315d2 0x2d063a6837f1561 0x22e219ec4530679 0x2cc629f837f1662))) (q (q (w 0x43401d81cb0151 0xb3c16880e30f72 0x1b64394814d0292 0x61459840e38eaa) (w 0x5b40b385910fc6 0x2ba43a68b410dea 0x4363a68b41030a 0x1d345a0818515d1)) (q (w 0x5363dd87368293 0x5320e5c37f070e 0xb3e086832906fe 0x19c0e380e10f71) (w 0xf8c07188170216 0xe401183110bee 0x1d8419583a901e2 0x1d0c02e876306d2))))) (q (q (q (q (w 0xd8c45c83f70812 0x1ca40e582cf06c2 0x14fc1bf87550db2 0x614359818d0cf6) (w 0xd14194818b0d2e 0x16443f1858d021a 0x16542c085930b16 0x1bd40b6814902ce)) (q (w 0x1d0a011c74d1682 0xca4011814d0662 0xda2011c37f021a 0x386280803991da) (w 0x2b2c481832f0f85 0x38e33d875b0e6e 0x1962085c5a31629 0x2c9c23b410d894a))) (q (q (w 0x1d0c099871a8293 0x72e44c859a829b 0xb3e27e824d0f81 0x2b4a168ca7b1631) (w 0x93444183118f5e 0x1ebc0b5432b8a06 0x256a198cad30242 0x7ac517434581da)) (q (w 0x15543b043638676 0xea62f384c8870f 0xf8e3a7818b0d31 0x24fa2c5c0f312cd) (w 0x1ec27d45e7808e 0x1bd61f586f68bef 0x112a3d7c4091585 0x238c58147c1831a)))) (q (q (q (w 0xfb43c448178a02 0x2ec26483a90c5a 0x8d440b8993141e 0x14fc24587c10cfa) (w 0x1d8413e87450a8e 0x2ec3d7886e8177 0x106205dc5391586 0x2b0c29c82dd0a02)) (q (w 0x163c53b43a98176 0x19f411a84c9030a 0xea424582fd031a 0xb743b080bb06fe) (w 0x2b0c29c85470a7e 0x10bc5618b030dea 0xea621989e28177 0xfb629c89b71585))) (q (q (w 0x14042c7cb371251 0x1bd629c8ac305ba 0x11c40089750ded 0x14fc280893b0dea) (w 0xb741f680bb0e9e 0x290205dcac30a72 0x14e458180bb03ca 0x2ec27b8ac28177)) (q (w 0x24ec13d89768177 0x140416e8a4b13ee 0x2b0c58181e9096a 0x13dc32343ed8a72) (w 0x2c0c0f280bb0a1a 0x21da0f2cac30a72 0xe344c9842f0966 0x122c3a184c906fe)))))))) (q (q (q (q (q (q (q (w 0x14fc509813d143e 0x2ec2868b030a8e 0xb740f2893b057e 0x4f629c85011586) (w 0x4f40b887890c59 0x46c05d850d0d56 0xb7428081e5057e 0x29c03d8ac30a72)) (q (w 0x179c39e8a9307da 0xfb4053853f045a 0xb740f2893b0576 0x19cc29c85011586) (w 0x163a05dc0bb0a1a 0xaec4db80bb1442 0x14e428082dd03ca 0x22c1b840bb9586))) (q (q (w 0x79603d843c827b 0x27fa1f6c42f1659 0x243439d450d8962 0x283445e45398ea2) (w 0x27405080570146 0x123c50581fd1442 0xb412b82630cb6 0x163e33387428143)) (q (w 0x140e34d85030d31 0x1a6c33f86510e75 0x4140cf45e78ec6 0x2b441e58a26833f) (w 0x67c0f387f28797 0xf0c1db40a18142 0x28605080a68787 0x5660ac802901d1)))) (q (q (q (w 0x196a328c13b03c5 0x13d418a82570936 0x7b441d449b87be 0x1d6c32b87428ccf) (w 0x1d2c32b873c8deb 0x1bd604586f5115a 0x1cc43d7c559008d 0x83411686f50e6e)) (q (w 0xafc08d80550cb6 0x14dc33383f714f2 0x95c05086510936 0x78a24dc19f0a36) (w 0x78e0cf849b0566 0xace2a883d308d1 0x53e574814f0fed 0x22c0a786a10de9))) (q (q (w 0xc942b98164829f 0x1cbc354873b0246 0xacc0768807029e 0xf2a0a7c45510aa) (w 0x196c0a7813b00da 0x67c149825704c6 0x1b60f18a790142 0x12c432d8ab305f5)) (q (w 0x7b415f805f0a42 0x67c12b806d0a42 0x28841d088b880db 0x289c1898ad105f6) (w 0x10bc45040a180da 0x28403683df09ea 0x1b603680a10812 0x95c03682d90cb5))))) (q (q (q (q (w 0x2b2c4f8874c80db 0x1154149894e8143 0x10cc036895704c6 0xf0c1ec406d80da) (w 0x118c131806d04c2 0x10520a7c06d0532 0x1e740d6419f8b4a 0x200416b826d03da)) (q (w 0x230c0cf854f082a 0x53c2a785a3052e 0x153c452805c829f 0xe7435b419f8aa2) (w 0x8e447441e38e3e 0x95e2c3879483db 0x9b638a85150e79 0x11fc0e68329021d))) (q (q (w 0x43e2a8854f0902 0x157a159c23d11d1 0x7b420a43cb87fa 0x2ae453a43398672) (w 0x5b4238843a8937 0xaa42e187cd0936 0xa439e85150266 0x53c19c80a70e2a)) (q (w 0xa5427189d08a6f 0x16542d682190366 0x153c54f849b0902 0x8b40b684a90aa2) (w 0xbf403d81fd040e 0xce405387150e9a 0xbec11f8675029e 0x126e39e84150586)))) (q (q (q (w 0x19d43b3843b03c9 0x11740f741e58952 0x16443d688110e96 0x82c09086490ea2) (w 0xbec356816d05de 0x79411f87a90602 0x53c38a8029014e 0xa540d983390e9a)) (q (w 0x14dc121829701da 0x16ba0f2c4150936 0x6cc10c87430aea 0x13ac33d89d100f6) (w 0xbbc17d822d047e 0x150c3d781430e36 0x794023884f02da 0x10540a78339014e))) (q (q (w 0x1cc444886ac83cb 0x1c5439e874b0ea2 0x258c21e41ef900e 0x14de27b81428937) (w 0x22c2c7457383ca 0x15d639b87630d66 0xc022c3c38d06dd 0x16960c6858f847a)) (q (w 0x1062328c91f05f5 0x26d21abc37906ae 0xd5c291886f06a2 0x8a44b9827b057a) (w 0x146c16e84bb03d2 0x10664e5897686af 0xd361be834d06f5 0x118c1a689230629)))))) (q (q (q (q (q (w 0x1d9c254843c86f7 0x26f445e45238e9a 0x16c29187bb0ccf 0x3b446d816d013a) (w 0x27603b80330366 0xbf2350c0a7008e 0x1b4237ac2fb0166 0x1e76023818d0206)) (q (w 0x24401981030359 0x40e25b837b0d42 0x1ebe18082031411 0x24437a81030f3a) (w 0xcc25b837b0d42 0x80c12d4103814e 0xa5417e8301098e 0xc46188864884b7))) (q (q (w 0xa5406a87fd11c9 0x201c41a41038206 0x1a86101865a86f7 0x23ba37ac9cd07ad) (w 0x40c37a479d830a 0xc0413c86a08207 0x229c4e846a185fa 0x16b439a82190366)) (q (w 0xe7427d859503aa 0x614354896912c6 0x1cc43888adf02da 0x29c0818add008e) (w 0x1fce19c88db0672 0x142439c84eb0e75 0x16443d682a90a1e 0x1aa44b48963073a)))) (q (q (q (w 0xbec0b681850586 0x1fca3fec7110602 0x1cc412187fd158e 0xce40538103008e) (w 0x236c0b6849a8fe7 0xa5c14a80ed0366 0x40c56f8add0fe6 0x291224dc339014e)) (q (w 0xbf4180820304fe 0x40c398849b031a 0x40e19c80a7008e 0x63453187af05f9) (w 0x15642aa87310e76 0x634218449b8e6e 0x1fce11f8a088f5f 0x1fcc17d82ef1411))) (q (q (w 0x126c3d7814309ee 0x40c14a82970066 0x1a840c685368937 0xbea29bc1030936) (w 0x196a3d7c2ef047e 0x6340a187af0a6e 0x126e081849b0d42 0x135a29bca190e6d)) (q (w 0x1a8631885410a7e 0x273c17d8ae3014d 0x6f44a747f385de 0x256444e84551446) (w 0x213c0b687f28ffb 0x1d6c3a187fd162a 0x1fce33d871b12b2 0x100c3f584631085))))) (q (q (q (q (w 0xa5414b809d0e86 0x1eb43f18ad30486 0x29c03d81670b22 0x25ac0f687630cf6) (w 0x213c0b681850d66 0x50c285871b0a7e 0x3b418841ed8fe6 0x200614a82990486)) (q (w 0x2004342c1bd0d09 0x2adc359817b0ec6 0x2c543f886970cf6 0x14fc3f9814303da) (w 0x40c39b84b70e36 0x2a7c39e417b8936 0x2a840b680a70e2a 0x25642a9853309ea))) (q (q (w 0x282417782fb045a 0x12dc44e89d10382 0x1cd20f6c8db1446 0x258c27d81d50872) (w 0x1cc456e879d12d2 0x236c0b681ed0e22 0x156424d8543014e 0x29120f6c10302f6)) (q (w 0x2742299c9cf09ee 0x12ec44e81bd0ffa 0x7b624d81ed0a66 0x6f447489cb0fa1) (w 0x28744e84533841e 0x16b410c81b3098e 0x78c3da85950dd6 0x1adc090807b09f6)))) (q (q (q (w 0x236c11a816d030a 0x1c7c33f8533014e 0x15540f681430a6e 0x40c2a1849b02f6) (w 0x5ee1c387648207 0x21c20f6c1210bed 0x191412a43878f0e 0x183224dc7950b22)) (q (w 0x2872263c7fb11aa 0x14ce17489270302 0x15cc053804714e9 0x40e081842f0672) (w 0x17de28d814f0ee5 0x11c306c8e50e61 0x29c081851b029e 0x53c30646eb8672))) (q (q (w 0x1cda306c1030a36 0x1bac306855911ca 0x1836081814f0a36 0x2962375c14f11c9) (w 0x1f923b9c2d905ae 0x2ce12080b30172 0xae4231841d0335 0x8fc0fe809d145a)) (q (w 0xa5414b81c10166 0x2af204ec2fb1026 0x1b413082990786 0x153428f8773013a) (w 0x29c02387310dd6 0x40c0a7860d0286 0xa5204ec1030f4e 0xa041ea806d08c6))))))) (q (q (q (q (q (q (w 0x10bc4f18a2b0786 0xa6204ec103013a 0x272059c29500da 0x27608180b308c2) (w 0x147c13185a30fa9 0x27608180b3013a 0x127c081c1af1315 0xd843cb4261936a)) (q (w 0x627e800084c7 0x242a140c5211201 0x12d423e441d8976 0x24e25c809288fb) (w 0x2caa117c4af045d 0x1454575449f8ab2 0x4f6257813c8c1b 0x28e22c3c4a70b0d))) (q (q (w 0x14444fa46eb8546 0x116e255845a8ee7 0x96a3cbc515135d 0x1424188425b9026) (w 0x16de0bc85b68623 0x18aa131c26310cd 0x12ec490462b8972 0x986130849c8fa3)) (q (w 0x58a24ec5370dc9 0x10bc42341638956 0x1f562ab887c8dcb 0x225a288c5110b75) (w 0x12a42d845bb8282 0x1f9628488008b63 0x1cf21b2c54306c9 0x117424146b98d72)))) (q (q (q (w 0x7a425a82268907 0x1dce25587728fe7 0xcc23fec43315f5 0x156445843318a12) (w 0x14462aa85109003 0x1d42408c08b014d 0xb845014817959a 0xd640b442e185ca)) (q (w 0x2c0c2758ac085cb 0xc6c00388cc86b3 0x250a41dc951129e 0x6140f148438596) (w 0x7540dd484782da 0x29c11a843c90ab 0x15bc0b5486781da 0x15de007857690ef))) (q (q (w 0x105243eca4713f5 0x219c1ed489194c6 0x6cc2a1842f0f4e 0x2940c784630166) (w 0x278a433c0b302da 0x19fc217889788c2 0x296244cc0b3031a 0x26dc3d7823d0bee)) (q (w 0x219c44c81430cea 0x1e6a433c5550ab2 0x15cc0a1851b0202 0x40643380b30fe2) (w 0xbec4df82ef14b1 0x1d2a3cdc5590286 0x273c05384390f32 0x16b43cd822d1062))))) (q (q (q (q (w 0x50c38a839d0b2a 0x4040b685590ae6 0x13ac48347998282 0x1e6e27a842f09ee) (w 0x273c05384eb1575 0x20c61168543035e 0x504433c1010f35 0x121c53748998f32)) (q (w 0x24e426e84e10e8e 0x9fc17b81ff0416 0x6f405344878282 0x121c17d822d0432) (w 0x27bc1bb82950366 0x16b4194831707aa 0xe342ca85e70fd2 0x1c7c423842f0242))) (q (q (w 0x1fc40c688990cfe 0xd840b681010f32 0x15540a08543013a 0x204c13f87b68203) (w 0x121e427889105fa 0x2042080c1410202 0x20423ccc09d139e 0x15cc21c835b047a)) (q (w 0x1e6420a89bf013a 0x6342c4435b8f36 0x121c1ad88478ea2 0xd6e2aa8559013a) (w 0x211c3cc84f7132d 0x1554080835b1026 0x4060a0809d0ab2 0x29a1adc07d0139)))) (q (q (q (w 0xd6c33d808b0566 0x273c20a42b3813a 0x1d6c2b4874286b7 0x2743a685730872) (w 0x15e22b4c1010566 0x2b4138803b00ce 0x20c41168415015e 0x16042d681c905f6)) (q (w 0x8c34b867b0b2a 0x1fc40c682750b3a 0x1d5404e8569086a 0xacc292816d0db2) (w 0x115c0b3403b8202 0x156c3f8869702d2 0x5b436c87290e9a 0x8642d787cd0a4a))) (q (q (w 0x2cc0d987a7014e 0x26dc11681010566 0x2132033c5430076 0x17dc2a9899715fe) (w 0x1f3403384350ae6 0x29c11682190b5e 0x1e9c4db851b0366 0x150c159803b0166)) (q (w 0x59a01dc16d0202 0x19ec03e816d15d2 0x2b9a033c09d031a 0xb5c58a40af8202) (w 0x8b424782fb0393 0x1e9c0d980a70432 0x1052159c5430166 0x1c6c0b687e50d0a)))))) (q (q (q (q (q (w 0x16543b185ad0566 0x19ec03e814100ce 0xec0a1809d031a 0x8e452744578202) (w 0x120a2adc543045a 0x6f40538b2108c2 0x115c2ad82fb0416 0x1f9415581b3039a)) (q (w 0x2bc159871b059a 0x16b42f5836d0652 0x19c2c885950f5a 0x634011867b00fa) (w 0xec0a187630a16 0x150c29f809d02da 0x50424381010282 0x1adc2aa86b28077))) (q (q (w 0x10540a18ab7015f 0x40601d884f1122 0x219a159c1bd1445 0x61433186b700fa) (w 0x40401d809d031a 0x1403544578aaa 0x2b41b6834b0092 0x3c407785830bda)) (q (w 0x29c29185af000b 0x10540fa8ac50ab6 0x1a4417d807d045a 0x5fc178867513e2) (w 0x1b3c356884b0566 0x156422b81430e4a 0xec2a1809d06c2 0x126080816d0366)))) (q (q (q (w 0x29c2d78005107d 0x10540fa8ac50ab6 0xacc17882fb045a 0x1d340a1838b00fa) (w 0x6040c286970cf6 0x1acc39486d902fe 0x6cc080816d0092 0x1601d8543013a)) (q (w 0x2cc0d784eb13a1 0x140a184f7082a 0x40627b835a8093 0x12400280b30f35) (w 0x2adc4278414800b 0x12400280af030a 0x134c3be40058076 0x10bc4538743008a))) (q (q (w 0xaac2578b21098e 0x14240de87ad014e 0x25ac16687e50b22 0x1acc38d82750ec6) (w 0x6140b68005013a 0x2a24316403b8fde 0x1bd401280ed12ca 0x5b4002809d085e)) (q (w 0xf12012c03b0fde 0x19cc19b840309a6 0x16b459f842f114e 0x1e241ce86010b2a) (w 0x6cc0de80a712c6 0x48416687e5098e 0x198c336867f094e 0xd8410a80250cf6))))) (q (q (q (q (w 0x6340b68005013a 0x1434012c7ef030a 0x19e409a86728077 0x258c01d867f013a) (w 0x2741b086630cd2 0x1fbc0c2818d02da 0xee01280b3037a 0x1f34311896500cd)) (q (w 0x1410c85af0b52 0x12bc01d81b3030a 0x2cc0de80a712c6 0xd843f7818d004a) (w 0x295c17d403b813a 0x8b401d4045891e 0x225a012c025008a 0x6344fc853d0882))) (q (q (w 0x204c16e851b037a 0x9201dc0250166 0x105201dc03b0f36 0x12617d89bf05de) (w 0x1cf2012c0250076 0x1d2c4f887990032 0x79420a84390f5e 0x11c3a6871509ee)) (q (w 0x2741b08101014e 0x1241168025000a 0x21bc4c184668033 0x28040518415040e) (w 0x2aac525806d05ba 0x146c2a982210bee 0x6402480b3029e 0x19d40c0825a8033)))) (q (q (q (w 0x2744453874b0856 0xcc4356853303ca 0x90c38a80ed0116 0x27414a80b30532) (w 0x279402387510e9a 0xee00c8025000a 0xa4c12c81e51579 0x1b4451288a3004a)) (q (w 0x2794023803b0382 0x12619c8025000a 0x1cf452681330f85 0x1064474406786c2) (w 0x12400682950076 0x27c403f85b08077 0x6cc1b087670cea 0x2794023874d013a))) (q (q (w 0x94002803b037a 0x22c2b7839c80db 0x21da03fc4af02da 0x3b4257808b0242) (w 0x1ab403f82fd13d6 0x124006800713da 0x14023871500da 0xec0d981bd13ca)) (q (w 0x1fc3db809d004a 0x1ab438a81b3013a 0x34003806d13da 0x6f44f280470092) (w 0x1401280190076 0x1d3c179873c80ff 0x9fc0f240b3914e 0xe742c886450166))))))))) (q (q (q (q (q (q (q (q (w 0xbec180816d0116 0x1d4404e807f045a 0x1b44f686ad0e2a 0x11c024800d000e) (w 0x6401d81bd13ca 0x14aa03fc005004a 0x2ce16685090c8a 0x2cc2d5808b0435)) (q (w 0x1fc1ae874b03aa 0x1c5403689ed0d5a 0x6cc024800d000e 0x11c3a8809d095e) (w 0x1401d81bd13ca 0x92a036c019004a 0x5b43a8809d0116 0x53c36f874b1026))) (q (q (w 0x640de89e5008e 0x1b401d8025000a 0x188c4f8883880ff 0x86435685a913da) (w 0x1d2c116808b00fe 0x1b40a786df008a 0x11c257874d0ea2 0xec0d981bd13ca)) (q (w 0x640248007001a 0x2741b08005004a 0x660338674800b 0x14b2012c4bb14fd) (w 0xee2ab86ab059a 0xb3435886570d51 0x19142e2803b0852 0x142c886b90fc6)))) (q (q (q (w 0xee523880710e2 0x1163ec8ab50d21 0x11e022803b1409 0x1262a3812306c9) (w 0x19e1b485fb02cd 0x2902036c4331205 0x1b4219833d03c2 0x2084518822680ff)) (q (w 0x15442a7807f03d6 0x15da03fc06d08a6 0x10cc229807f131a 0x29a036c4ef00da) (w 0x1b6219806d15be 0x1fe34780f30e01 0x2764b9823d013d 0x2b042178433008d))) (q (q (w 0x44c0c38042808f 0x5fc3e440b3822a 0x45627283d88203 0x123c17e829b031d) (w 0x196c132841705b2 0x2c9432d414f885e 0x53c01485510a9e 0xcc08a414f885e)) (q (w 0x53c2a8832108d2 0x53e56a80a6822b 0xc920c7c82f06d1 0x1cec1fe83690f66) (w 0x153c2d141bd8e5e 0xf3423483350383 0x15442a7811509d2 0x81c1d1835e822b))))) (q (q (q (q (w 0x77c02a88d30476 0x2c344e1813f0386 0x16e02d87c680ab 0x4fe39781330e21) (w 0xbea071c0e30e85 0x23c1d1835f0416 0x70c02d8063043e 0x11a419a800700de)) (q (w 0x2cfc3c8816680b7 0x14e43b140638876 0x2c5c1fe85eb065e 0x19e0b380670b2a) (w 0x1be0b681570fb1 0x1d043a38a530e85 0x1bc0b380670b2a 0x6f4045806300e2))) (q (q (w 0x2152031c4eb042a 0x19e3a0871300fe 0x4cc1fe845b0e31 0x1a3c0bb806680df) (w 0x534045838900de 0x19e27580631532 0x22bc434805b0355 0xc541e7829700aa)) (q (w 0xf34234833509da 0x4542a784e9076a 0x1544219842f033e 0x18c033813e80b7) (w 0x16c01480a701d2 0x1540d983a700da 0x13b418a83cf052e 0xed41e68469066a)))) (q (q (q (w 0x67c08a854f09d2 0x16e2a88433085e 0x7f4031c1ff05f5 0xc5402d881900cf) (w 0xf34234833509da 0x16e2a8854f09d2 0x7840ff81590d59 0x206424c810f06a6)) (q (w 0xe14228406f8f1e 0x15b441384c30c96 0x14441f984010bfa 0x1bc1ae874b149a) (w 0x1c543a8874d0266 0x1d24392873d0e62 0xa5c1a1805500b6 0x13ac18a82150286))) (q (q (w 0x67c2178433099e 0xe9c08a84ed00da 0x11a419a83b5079e 0x15442a784e9079a) (w 0x16e0998b3c80ab 0x1be08a837700a9 0x154423483d30531 0x23c149892c811f)) (q (w 0x1442047c06f00aa 0x1c6c35280e98246 0x1c44389871f0e32 0x2d40ff82fc821f) (w 0x1c411d835f044a 0x15444d981f3013e 0x1c62198341033e 0x1cd439d89530d51)))))) (q (q (q (q (q (w 0x15d452380470116 0x201c0f78045021e 0x29c4d8842f0866 0x67c21780710052) (w 0x1c4033833c80e3 0x196c18a83d908c6 0x29cc06780d509d6 0x23c1338009001a)) (q (w 0x153c08a805500de 0x59a02ac4ed0866 0x1e5a033c87113fa 0x1d1c38f875f065e) (w 0x6438a406f8e76 0x89200cc7310e96 0x1544014823900c6 0x24006809e80c7))) (q (q (w 0x23e4e4874680e3 0x1cc43a588b31081 0x14e205ac1430e7a 0x33e39d8763011e) (w 0x43e0bc838b0f9d 0xa4414782730191 0x456014843a8193 0x95a0abc3ff0775)) (q (w 0x1f340b341598a2a 0x19d44f887c2833f 0xcbc0dec7310e9a 0x77e39e87310e96) (w 0x280c0e084e300a9 0x117458541c180aa 0x1540e0804700ee 0x18a023c42f100e)))) (q (q (q (w 0x11c031c42f08ba 0x19b2023c0551406 0x19ac3308679130a 0x157c099871883cb) (w 0x1f0a0f2c1e50b6e 0x2b9419789e71532 0x82e0f28b1707fa 0xff40798991084d)) (q (w 0x1cec09f868d0ce2 0xc6210fc20b0dfe 0x15f42d0806b151a 0x10141f08afd0fa6) (w 0xfc43b88333065a 0x17ac30288f106de 0x1f42ca876d0b02 0x19cc34787ab0716))) (q (q (w 0x1d0439787470e02 0x7d410f87230e7e 0x26ec080814300d7 0x10cc023814105da) (w 0x140e0806d085e 0x6f2023c0551406 0x1c5409982ed1376 0x6f63a58a4d0e7a)) (q (w 0x6f440380630d71 0x10cc22980470e2a 0x154501806d085e 0x1dca023c1c1000a) (w 0x1bcc0ea85910c32 0x1cf439887150e96 0x7543b9847280c7 0x1a3407985d6837b))))) (q (q (q (q (w 0x18743c38ab90dfe 0x6f610a8005037a 0x155c4ca87a90415 0x14388871f15ea) (w 0x7943d4803a83eb 0x1d7c58b808b0aae 0x140fa81bd0e6a 0x1aa0dec063042a)) (q (w 0x155c2dd803b0f52 0x1cbc3a387130116 0x113403181bd0e82 0x29c2298215000a) (w 0x10bc21980470052 0x70402a8a0300da 0x1ea43e481148077 0x7043db404782da))) (q (q (w 0xec0b6842f008e 0xee27580551406 0x11e1b6890d13e1 0x1cea02ac0f31539) (w 0x22c39b406387fa 0x2974532867480d7 0xee277803a80db 0x1cba08ac3a711c1)) (q (w 0x12dc02e406380c6 0x13141c4843e837b 0x2a2c41141c18996 0x12220fac43b03cb) (w 0x1772105c47f1346 0x28443b2421f895a 0x92e11e89be8443 0x85610a84eb0175)))) (q (q (q (w 0x82a12bc3890e35 0xec05d420b89de 0x96e25d831e84b3 0xf043df84490f75) (w 0x99625b831b117a 0xf0442b87bf0f75 0x9ce175889484cf 0x1efc4ed84b90139)) (q (w 0x13d445c800b001e 0x1cd204ec40909ee 0x17bc1b7867114be 0x240c51a8963070e) (w 0x19cc43e87e884eb 0x29c13a872f0d56 0xdfc11684d10472 0x111422380b902da))) (q (q (w 0x24bc38340b99206 0x9d638486a30cd6 0x8ac03883c31351 0xe6458080b8852b) (w 0x145c28c83df0626 0x81c29e854f088a 0x2e620485e10406 0xdb2103c9991191)) (q (w 0x4cc3524297865e 0x291c4fe42998246 0x1dc04589e08537 0x22d441642b38aa2) (w 0x8ba18cc5910f5a 0x12ac51f431f862e 0x1c02190ca450aee 0x1f40b14333961e))))))) (q (q (q (q (q (q (w 0x193c57b87ba8673 0xd0619185d8867b 0x4940fb821103b5 0x11d441c801f024e) (w 0x185c2b687931192 0x181430487df0bf2 0x19ec050848d1266 0x141425583610cde)) (q (w 0x4961978675080e 0x181409287df052d 0x19ec050893304a6 0x19d420384ab06c2) (w 0x1414255899a824b 0x5044118124824f 0x17401d8446824b 0x76e33e812506c2))) (q (q (w 0x49c0fbc5550cf5 0x1433581db09fa 0x48c4a386da824f 0x494093818b0cc2) (w 0xaaa092c0050cd6 0x12c44c34127917e 0xc6c19d841c83b7 0x4cc1f9421190f6)) (q (w 0xd0e03d867a84a7 0x20720c1c1830815 0x141c34d434b805a 0xcec46b43538d1e) (w 0x1b94225435b8966 0x1414086435f885e 0x14bc25e83f0821b 0xdde250848086c3)))) (q (q (q (w 0xe161bf88b90141 0x253c4a880330639 0xd361a68314870f 0x218a1ccc0d50da5) (w 0x22743a843a381e6 0xc6c1a643bb8076 0xba41768010869b 0xf3e17c891e879b)) (q (w 0x6540cc87730da9 0xc6c11187d087a7 0x1e141034223929e 0xa82103c74b0e62) (w 0x2ec19b89a11332 0x1342150c4ab0e8a 0x28c450a43d98822 0x14840f484b506ee))) (q (q (w 0x3cc442869886ef 0x1dc58e85cd0d6a 0x6fc39c822b094e 0x1d942aa83371666) (w 0xdd21efc0050e16 0x25bc4058465163a 0x1ad402b805f0c42 0x2ec1ef87e10342)) (q (w 0x24ec15f85a70236 0xcdc5928aaf142a 0x12d43b087650aaa 0x6861bb852103d2) (w 0x1f5a1bac34502c9 0xd141fa43df8a36 0x3cc1dc4401866e 0x22240518699039a))))) (q (q (q (q (w 0x15642aa874f0eca 0x1438580bb0802 0x100611a84a900f6 0x6dc03285810159) (w 0x10f414f829d0b2a 0x1a6407988c50842 0x1b740c2818b0d6a 0x1c2c19b87570e56)) (q (w 0x1960b6807b000a 0x1ad2056c0bb1195 0x3cc34c817f152a 0x143858337015a) (w 0x1d3c4d0816d00f6 0x100439c8a0f00ca 0x90c37b84a9046a 0x5b433e80d90186))) (q (q (w 0x2abc17e40658ec2 0x25c2032c065015b 0x10060c380d9807e 0xcdc46580c10e71) (w 0x1c2c34c80f30dee 0x2ec3a789a1000a 0x100406c816d031a 0x35412e80dd00ca)) (q (w 0x1d82032c005127e 0x61c05640d98952 0x1d841cb8a9481bb 0x2b40c5874f1342) (w 0x37435a867d00f6 0xfd2056c6f7110a 0x1c2c19b80f30176 0x2b42548699000a)))) (q (q (q (w 0xee206ec6f70ec2 0x63433e80f3046a 0x292c16e81cd05fa 0x26842aa874f0eca) (w 0x194002870b01ba 0x1d8425480ad0d32 0x10bc3a740658dee 0x9f434c80dd82ee)) (q (w 0x9f2032c0ad00ca 0x275c35a40dd81ba 0xcdc2cd87871632 0x1438587610952) (w 0x2ec05686990dee 0x1ef43b244018e8a 0x10044d085550e9e 0x19404587390ec2))) (q (q (w 0x2cbc3a244018dee 0x1d3c35a89a10176 0x374200818d0302 0x19403d80f30cfa) (w 0x1bdc19b87610952 0x2b434c80050e16 0x9cc177897080cb 0x1f3458c40ad912a)) (q (w 0x1ad409482ab0b86 0x1438582c305e2 0x1b9c3ae81d50176 0x1a6437b871d0e8a) (w 0x1d3c0bd8065015a 0x297c33e40ad9342 0xbf417d818d045a 0x9f4373875d015a)))))) (q (q (q (q (q (w 0x26843a7817b085e 0x1d14032871d0dee 0x37616182fc815b 0x564139c42f04f9) (w 0x1d1419b807b01b2 0x194056871d0cfa 0x9cc55c44018dee 0x19643e687450e3a)) (q (w 0x201405d8337095e 0x19437b8401031a 0x183435a4273815a 0x3641a287fa8803) (w 0x4cc39c833704fa 0x2b405d86f70866 0x1d14032871d0e72 0x1016219873881b3))) (q (q (w 0x22c55c879f0bc5 0x19438e80050e16 0x1f34139874f0e8a 0x1bdc06c84af0cb2) (w 0x19605d8337015a 0x16542d685f103d9 0x209c37840ad873a 0x108206cc54b07ea)) (q (w 0xe0c2ec427381e6 0x2bf42ef877f07f2 0xe0e32c87a1046e 0x4b43fd80c707e5) (w 0x1ad2063c6590bfe 0x14489440b9506 0x148403281e7001a 0x10740248738882b)))) (q (q (q (w 0x1ad43fd846507fe 0x4ec05d87450f16 0x46c40f805f00ae 0xcdc25a8521082a) (w 0x2684076827d00ca 0x17e252876080af 0xdfc26544158eba 0x188c116894b0ec2)) (q (w 0x79c01284150eee 0x2c0c19b89a100ca 0x169c3fc441780ae 0x105c39c88c10cfa) (w 0x2684076827d066e 0x15c3ae8b0300ca 0x244202bc0650972 0xafc4a080d5020a))) (q (q (w 0x128c3fd811b0582 0x268407683370a9a 0xb0655782b8820b 0x8ac01984179282) (w 0x1fec1fa811b00ee 0x17c0768065066e 0x1d7458189a1020a 0x1154111857a820b)) (q (w 0x19413e81050447 0x2ac42e441980ae 0xde406c83290922 0xfd403b875d0eae) (w 0x18ec31e832706fe 0xcdc4d08b030e8a 0x2ac42d40d984fa 0xc9c06c8739046e))))) (q (q (q (q (w 0x1d1431e863b07fa 0x1ddc302875d0eae 0x9f419b89a11606 0x17540618105039a) (w 0x9f4076841900ae 0x274c173840a8157 0x1fec05587650a36 0xcdc2ea80d30832)) (q (w 0x2c0c4d080ed00ca 0x1d82055c27d00ae 0xdfc4f987391266 0x181413e80650f9e) (w 0x36619b89a10eee 0xfa430981b10291 0x1cac36e874511ee 0x2c0c19b89a10eba))) (q (q (w 0x10543fd80d90363 0x3b419b80ab002a 0x4140e68b031342 0x6c200ac27d00ae) (w 0x1ce43028933010e 0x1ddc3fd83f50ec2 0x73400a84a30976 0x19419b8b03020a)) (q (w 0x15c4d080ed04fa 0xcc016878a802b 0x250406988dc8157 0x15c00a80ab0baa) (w 0xecc032401580ca 0x5ec20a87fa80af 0x2c0c19b85530a36 0x3b413e811b00ae)))) (q (q (q (w 0x1a7c2d389b681b3 0x1d8439c817b065e 0x36425184bb0ff6 0x9f419b811b0e8a) (w 0x15c3ae8b0301da 0x12e403240d980ca 0x19f45328738820b 0x1940f387f9004a)) (q (w 0xa4c148870a8363 0x6cc07683370486 0xfd403b822b0582 0x3b419b859b0b72) (w 0x416082806503ce 0x5ea11bc0570829 0x36411b81050146 0x2c0c13e806503ce))) (q (q (w 0x34c20b40a380ae 0x88a06cc0a30baa 0x19406c80a300ae 0x1ad458c8698820b) (w 0xbfc0c2818b0e16 0xdfc264822d000a 0x123423a832906f2 0x15340e6875d0ec2)) (q (w 0x1d143b280d90562 0x1ddc31186590f9a 0x5ec082854b104e 0x2c0c00a874f0a36) (w 0x1d82111c33700ae 0x88c39c8841091a 0x1d9406c81cd0eba 0x15c28d817b0e8a)))))))) (q (q (q (q (q (q (w 0x1dc1fa40d9866e 0x146c0bd810501b2 0x2c0c076827d066e 0xf7c0bd40d980ae) (w 0x48c45b86b4820b 0xcdc32c87cd02ca 0x2c0c076827d0e8a 0x34c08280d900ae)) (q (w 0x17c05189410baa 0x1d202fc0570eba 0x169c0c68b1f007e 0x1d9203ac0650cfa) (w 0xd5c11687611072 0xd2c04d89ad06fe 0x1f3453287390976 0xcdc3bb86590c46))) (q (q (w 0x1d7458180ed00ca 0x9f402b82370066 0x1c013802d00ea 0x5600a874f00be) (w 0x1944d684f712e5 0x540bd84b9005a 0x89a00ac05f00ca 0xca423a81cd0b4e)) (q (w 0x12ec33e809706f2 0x1484494402d80ca 0x220c20383e280af 0x1e1c002870b13be) (w 0x17e19b859b0ca6 0x19242c8822113bd 0x1d842538739068a 0x5ec3b2816d00be)))) (q (q (q (w 0x17e38e86b503f2 0x1d60f4852110d9 0x26e39c84a70ec1 0xcdc292817b1152) (w 0x61402f40a38a12 0x41613388bc81b3 0x149415180d91175 0xa8c06c80dd0146)) (q (w 0x1543a240d98a4a 0x1c2c17f817f0d32 0x1944dd86cd000a 0x188c29384c880ab) (w 0x1d8425387770f9e 0x26ec3668055045a 0x28c16182cd0d6a 0x142403283370e72))) (q (q (w 0x3643a7852502f6 0x183c3c3837480ab 0x190c1b040a387e2 0x22a42e185bd0f42) (w 0x19f206ec5090556 0x28c03283971376 0x37416182cd0d6a 0x1d3c292817b066e)) (q (w 0x1d3c576805501b2 0x101202ac76101b2 0x2a8c29e40a38712 0x188c16187cf07ee) (w 0x1ce43bb88a90712 0x1d943b0843304b2 0x153c19b871d00aa 0x156217874f1342))))) (q (q (q (q (w 0xff424588ff0ec9 0x232442086b507ee 0x10cc39c87450542 0x1f8c4d0854f066e) (w 0x7a4581875d0ca6 0x19419b81cd00aa 0x156217874f1342 0x59c3ee85a70565)) (q (w 0x96439c86590f9a 0x268403283370866 0x15602a842f0e9e 0xc0206cc61f0e39) (w 0x154205867d02fa 0x376217874f092a 0x1e411481b30191 0x1cac1fa80770096))) (q (q (w 0xcdc32a856b00ca 0x23c41f4810e8097 0x58421987390e8a 0x125402a85510096) (w 0x1d3c4d0854b0bd6 0x6c2025c337085e 0x28cc02c847b01da 0xa8c025870b1006)) (q (w 0x37424a855100ca 0x1d3c4d086590f9a 0x15406c8337085e 0x2ec217874f092a) (w 0x188c11684ca8097 0x1d3c4d083370eee 0x12c05d8761085e 0x1d3c05187608097)))) (q (q (q (w 0x169a025c04b085e 0x101202cc06512be 0x1a64002870b0f56 0x1d3c4d086590f9a) (w 0x2ec0258337085e 0xbec025c0650b4e 0x1ddc46340798586 0x2bb419b874f1342)) (q (w 0x2852051c42f0e9e 0x2c0c0fc88dd04f2 0x46c03287650146 0x10bc3a7849500aa) (w 0x25c427b80790096 0x1ad459d871c8097 0x1d1403281230266 0x125402a85510406))) (q (q (w 0x1e6025842f0e9e 0x153c032898101b1 0x1d3c24a80550aa2 0x28e03c804b085e) (w 0x28c0fe82bf01b1 0x15408d804b00f2 0x153c217874f092a 0x1d8425384048097)) (q (w 0x31c2b3404b8096 0xcbc14b8083010e 0x1e4c1a0854b0bd6 0x10e202ac54b0bd6) (w 0xb9c50a40798096 0xff403c87648147 0x12c13e83370f9e 0xd144b340799342)))))) (q (q (q (q (w 0x2684025827d066e 0x31c4f1871c818f 0x1b7402a87390976 0xefc03287570e56) (w 0xff43b283fb0efe 0x12c13e83370f9e 0x15603c875d1342 0x1d1203cc39f15f9)) (q (w 0x11b43b0405580aa 0x123401640c78976 0xde42a9847d0eba 0x1d841c48739012e) (w 0x209c02580650cfa 0xdfc19b89a10a96 0x1544af805500b2 0x1ea42008744805b))) (q (q (w 0x92c1bc832912e2 0xe5c39c867d012e 0x26dc3b0871d0712 0x12c032802d0eca) (w 0x268419b86530fc6 0xb602a805906fe 0x15401680c700c9 0xdfc3fe402d8176)) (q (w 0xb43b084a70e72 0x268413e8aee80ab 0x15402584390eca 0x1d842538739068a) (w 0x255c38e4055805a 0x26c02a804b0c3e 0xb60168415005a 0x8e40c2892712e1)))) (q (q (q (w 0x156016874f00ca 0xe84132803510f5 0xd64248ab1088e 0xb43a7804b047a) (w 0x15602a805f00ca 0x169c3ae865f0411 0x8b403283370342 0x12c00a87650ec2)) (q (w 0x2e404e405580aa 0x25e497867c80b3 0xb43a7805900a9 0x111c0c6809680ab) (w 0x1ad4016874f0096 0x1d143ae87390f3a 0x1941f584090ec2 0x25e025802d0e9e))) (q (q (w 0x21ec01280610839 0x115446780970636 0x19425c804b07d6 0x3b4443409780aa) (w 0xe8432c86e50f9a 0x148439c84a7081e 0x275431582110a02 0x19419b83550886)) (q (w 0xb43a7804b04fa 0x1d8404b817b00aa 0x1540168ace80ab 0x26c47e805e8137) (w 0xb43a7804b0a42 0x12c4ea8055012e 0x5580ca 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241319991),(1,282282671080404632232341659680),(2,183),(5,12081004679),(7,12081004683),(8,12081004691),(9,657604719695413264),(10,1089993168164937842),(12,4746638506658633277094459983134752),(17,70926016970833),(18,932341891634380939),(20,123160269013145),(22,16241279073),(23,130857051480199),(24,14899339399),(26,123709957603472),(27,16845693063),(28,104580274426641171142631450),(29,1990879),(30,673463562581079987266189926414),(31,102815948341393),(34,123155772538913),(35,6774879467022250653375403920015374),(36,33551270577037458050121757),(37,16242172018),(41,38689869474234035106930714),(42,133056679354482),(43,73148682903179255057121450),(44,16980385969),(45,104576584884154602153959483),(46,16309264590),(47,9298248986524824862834),(49,1135020362305347662),(50,16241770610),(51,1288131758478589966),(53,113257214238735),(54,86446460892362136071905302),(55,623992509561175410430129209358),(56,113259563843727),(58,129205167104175),(60,16617317561419301641822431885672923142),(63,100065759412247),(68,1004403330808291375),(70,1582191371073917348503010435743750),(71,1135035757279961163),(73,96768768483463),(74,827030392629586278290425118734),(75,16980525170),(80,123159127916625),(81,9335110950025614975133),(83,1425454),(85,1058448728514551943),(86,1226677109833280411750841151541088338869100558),(87,138548935139356),(89,84122707067014),(90,76170960720867708224929834),(93,1982587),(94,842269349062525062),(95,11585037213481465954351),(96,14094557334),(101,127242468005662085500534803),(102,121506773541000),(103,100954604150800157634428942),(112,104581344662072012630089754),(113,70729761154594100557905946),(116,37783101309053563839307805),(117,121508719665298),(124,14462490561363849658374),(125,1135009372759752827),(128,96218878550169),(129,9335142475223409205418),(130,15101305039),(133,1126002723260874864),(134,15790989456575076114539),(138,1558361477936275485),(143,15089733908563463725062),(146,43525941674080270886871056),(147,316950433490340225676042649626),(154,37782879876059934501347342),(155,30225248653401504820248600),(158,1504245711217672239),(159,113262180548635),(161,16913268865),(164,316949526648482652748918636586),(166,12483166235),(167,8781492447333552603182),(169,999899183036121171),(171,1427413770109361549529694571142111341777780765),(172,38689980154715519794282510),(177,264946674421302465400360058894),(178,157232310468630),(179,157232310468622),(180,157232310435854),(181,157231907782670),(189,138554706501746),(193,123709957578897),(199,2474733775414228024100663272407066),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,235847391854606),(212,14905419600110310195234),(213,95117554827398),(214,99515601338502),(220,1089994267609227360),(221,33247194222517308220424206),(222,16309412061),(224,7464550726653375630208194780602416),(225,8781668101465398689926),(226,1053965470590263392),(228,103916399591536),(229,316949526648482624158394794006),(235,2170465435547780508135207559380998),(237,133606434980006),(239,579423645832163525080832540698),(241,86447494099214436525146126),(242,1008905832602140705),(246,272364642069722099608629518353),(247,623992510225348303166047518767),(248,1053939631262097546),(249,71939720181062681064751242),(250,123157450194977),(251,79173495267344),(259,38884462646529993569952693613411131418),(261,9224466542421882978506),(264,1058467972115718278),(266,1523835),(271,316949526648469115558536011802),(272,1135040157474242653),(279,1504246261309030447),(280,11812446353),(290,11585118260682304167978),(297,12765696388194831515707),(298,1711436584387829820),(299,837722862441324602),(300,1826939),(301,124258706907271),(303,316949526648482644502111731738),(304,8929291613443661979830),(305,100953939450947229094297614),(308,1089973376620331187),(309,1089987120515678387),(310,123157785567328),(311,1089973376620322962),(313,10551893424772149936153),(314,70728875764939349811650614),(320,1058449279075868826),(330,40213974635687018090723124711691321488),(331,100949364703452945466384398),(332,102265051111451),(333,12483526683),(343,1288059731944095769),(345,1004399485336018959),(346,14020579407057715413052),(359,316949526537802161915496316954),(360,4612095891077146583065),(368,139103456174267),(370,34155733428288628478623758),(377,114852675792885822689599517),(378,1139533315029967005),(392,4611951758295341178902),(396,10589223795069578305562),(398,13892763783),(399,1504311682318065711),(400,1004415978682286191),(402,114856586867426518570336334),(405,4612203964823819755545),(408,4611951758295139794958),(409,102266795638811),(410,12081004711),(411,16241320050),(412,264946674421302465400360058897),(414,1071978771065200838),(415,13892706442),(417,79172353777679),(422,1071978771333636238),(425,138548666654744),(428,1917051),(429,9224435015573344477323),(430,1053965466496508000),(431,123705796771985),(433,9224430507025914781835),(434,302090920856209824533436432410),(435,12765696388745191309338),(436,12765696388745191374874),(437,12322920481182758551622),(438,12322920481182758551566),(439,12322920481182758518798),(440,12322920480632667160590),(441,71939720343210412343918790),(443,1135036313881764015),(445,940910600448368705852150734908),(449,4549526265345231173796813101664601765528731673),(450,120960104661073),(451,124258706964654),(456,122407908650548009959440401),(457,12684861579),(458,139099832058001),(460,851282596369686679),(462,1288061931168702478),(465,10551947470167238508569),(466,896306371543924372040243961903),(468,139104194519227),(470,1522266157712302098),(471,33247231138525652799635470),(473,129207515963567),(476,33247231138525652799635473),(477,1094505566368137312),(481,16242073746),(482,1558296054712647739),(485,38690238395625053528645649),(486,12684861587),(487,1071960627713794209),(489,1630431714076123171),(492,139103322226845),(495,139100771729562),(501,139103993315503),(502,139103321661585),(503,12765696388745191374922),(504,12987084341976316379168),(505,12765696388194831515674),(506,38690127764707350038102030),(516,16980386013),(518,139103322226848),(519,15101304989),(521,16980353181),(525,138553499295900),(528,1288072927291637782),(529,4612217503663067455548),(530,34155733486838173420224534),(531,38689205310393581574504470),(533,37783101309046414865981457),(534,9335178529861837504669),(536,123708950970513),(540,16980467934),(541,123155504037921),(542,33247231138523453776379918),(543,1135035762783133774),(551,23757406307),(554,16242262243),(568,11611144337),(572,626470808709100253714046173364),(589,37782510941168016761815054),(590,940910600817528765657033326652),(591,12987016787981905428497),(616,123709958095005),(620,38690127764710104052154418),(623,34231393776213284379926112513755971606),(637,33247231138525652799668238),(639,224308358955062),(641,1135040157205880856),(645,16912490593),(648,37783101309053563839307802),(664,563014832191529040),(667,138552290582606),(669,1089994819781656765),(677,1909596618937516142),(686,14351864145614343323654),(688,14499438098204019736582),(689,14315123789751604543522),(690,14942159955973048975366),(691,15089733908562725388294),(693,3449143),(694,3481969),(696,3547451),(698,76170960639775426738511904),(700,14794739135668052885538),(703,1135030261869674529),(704,3481873),(706,999914578212446360),(707,12322933991431280402446),(708,1134986279256711183),(709,316948317427429538156305973273),(710,3416349),(711,11745362065),(715,14020102025498757660732),(716,316949526648496148150208380945),(717,1945625415956480110),(719,3187043),(721,137451504287917),(722,15100928145),(726,3481903),(729,9224435015571264102539),(730,35665377961693285567348750),(732,3547447),(735,32340979549720044529565710),(738,104581381609634144050708506),(741,80273610948675),(742,38690127764707349635448846),(743,15101296797),(744,14942313105852063088706),(745,80273610948709),(747,10552465453942837608470),(748,15052993570294320398402),(749,98967590502428),(751,316949526648482647250957959200),(754,262466865186225991416331452422),(755,76169927378906322861375514),(757,3481935),(758,3514703),(764,3383643),(767,3514715),(769,1053922586415644778),(773,3023201),(776,3394610777814538125334),(780,3416427),(781,2974043),(787,15704899695),(788,15101214870),(791,3383667),(792,3416435),(793,3449203),(796,102266796204086),(798,37783285790007848596013088),(799,113256207958097),(800,2842959),(802,3416445),(803,12081004634),(806,34155733486838173957218329),(808,130854434504879),(809,1873567821918552174),(810,1891582220428034158),(812,1927611017446998126),(813,12081062060),(814,75566497648920365718945964),(819,15101206735),(835,138554707255456),(848,1878071970831810610),(861,123709890896079),(863,100067639132214),(865,102266662387770),(866,33248374958270805893660686),(868,927821796849270862),(869,27203930336646697224339496),(872,1008886590141939808),(873,851282596369686674),(875,38690238400125353480118301),(877,12765709907790410670109),(879,15772401851),(881,138550546104444),(885,8633724777281293246507),(886,316949526648482624708486250518),(889,86446460676180006767288352),(892,10588994115339423547452),(948,12322934001327489499206),(949,1360149213027319825),(950,3383583),(951,1008908577555570715),(952,12987084341976047943712),(954,2028404386284037923462673126735878),(955,1860057023036440686),(956,12617752721),(957,16779165921),(958,38690238431650551408582685),(959,316949526648482647250689458208),(960,1482912),(961,1071952929722843179),(962,1053965471932342368),(963,3547423),(965,1058448728514674830),(966,13023964333070158233692),(969,12322906976431257542726),(970,1288079525166710798),(975,1288082823433101326),(977,24181431311148993462222862),(978,139099764883480),(980,11611119761),(981,10551974502760118951953),(982,3416379),(984,707150362641645626),(986,9298212957725321977899),(988,33853022344527157685223464),(989,13960339658),(990,139103322103968),(991,123709286916303),(992,123709957996689),(994,3547439),(996,96218878574749),(997,139099966382240),(998,3514655),(999,316949526648482647250957893664),(1001,14315123807345938333762),(1002,309521886412770365601294319645),(1004,85772108308513),(1005,8781708627814328426662),(1006,1288072926284955665),(1007,3383631),(1009,3416411),(1011,2744607),(1012,33248411874276951449616401),(1013,1558296054712582203),(1014,138548666703896),(1017,1058448728581857422),(1018,16980074656),(1019,123155772080155),(1021,38690127764707350038134806),(1023,309521886412770365600757448733),(1024,36876591438807675395760160),(1027,138553498763357),(1028,12684861530),(1030,123159598211216),(1031,106390084321065885076029457),(1032,11677589519),(1034,1126003273485410347),(1035,1135035763991208032),(1037,91277958146518317667762190),(1039,9224444022773874122891),(1041,123155772473377),(1042,916112505662629218849355423799),(1043,3481963),(1044,1139548160517701813),(1045,1071960626908471438),(1046,11585073225236054728730),(1049,38689980141187678482087983),(1050,14020088508102268911676),(1051,12765709902292852490266),(1052,13577366650333239574576),(1053,1017935575469441198),(1054,11437499272096421175318),(1056,38689980145717118780432426),(1057,114852675792889672054038573),(1058,4722803382066648162318),(1059,9297884160865784684559),(1060,123709957972128),(1062,131404190294170),(1063,1417376),(1064,819750799357165583),(1065,10588980569902770634778),(1068,6774904225824438300009259652792334),(1069,38689980141205272815878223),(1071,1013431976244920477),(1072,13356005721448725102666),(1073,1288079525166710806),(1074,12617752729),(1077,104576695632176337960714314),(1079,139104060407995),(1081,133606636503227),(1082,85772108693537),(1084,1657386792527863887),(1085,13892665478),(1086,102265050603547),(1087,13892804755),(1088,1982671),(1089,1288061932712206361),(1090,12550643865),(1091,1288131758478589974),(1093,75566645439072129009721550),(1094,63145347830456800377835441619514777626),(1095,36874451373270504478785550),(1097,896375582879170238531899047978),(1098,15101034649),(1101,2596450522304369846279297107755034),(1102,139104530317534),(1103,130307229204685),(1107,16309379294),(1109,86445796998759650079014934),(1110,4169401060405050474528),(1111,15168036999),(1113,1135035763991093344),(1114,1441853),(1115,1126002723126485146),(1116,15101296848),(1118,1720527),(1122,35665377961693285567373326),(1125,38690127764690308614586390),(1126,122059079606410),(1128,100953496787630207906537486),(1129,8781442908838840983698),(1132,269902967976462551764787347462),(1134,1058448728716075162),(1135,15101296800),(1136,1558314196654506013),(1139,16779059407),(1140,12282364079),(1141,16779141345),(1143,16979853469),(1145,1008900885269684320),(1146,114852675792889672457085020),(1148,7600900817820719300686),(1149,133055806865606),(1150,123709957996701),(1153,15705161839),(1154,133606502392010),(1156,14351864159359312551942),(1159,14899396743),(1161,75566792792319196128297106),(1162,86444136643141245315014673),(1163,1139539913106366621),(1164,619040748739955635969806680235),(1165,14898847767),(1166,13651540941144572452914),(1167,1071960627713802415),(1170,247607957310063223079140941863),(1172,75566792796825545340256426),(1173,103916063924278),(1175,4169446095851568209937),(1176,1288061930967343126),(1177,12987016787981905813536),(1178,13288783955),(1179,1139548159443607725),(1182,86445796863615929210372110),(1183,133053122240658),(1186,75566792792319196463841419),(1188,8781438389294415822982),(1190,8634085135073625366571),(1191,15168299174),(1192,1017927327454445702),(1194,837748699420827695),(1195,129207516127419),(1197,1695894),(1198,29922832695026112912244742),(1200,98967925956720),(1201,113259361722383),(1202,13577380161130242375697),(1203,38689980154715519794282518),(1206,100949475383920686996774982),(1212,316948317611982564876964044814),(1213,1071955679173271724),(1214,56826413423925238221193362),(1215,619041957665775249499335483535),(1220,130857051668551),(1222,1139539913509036205),(1223,75566645218362758362513550),(1224,113256207884305),(1227,139100771745964),(1230,8670987641421523443850),(1231,774703258211721249),(1234,56826413423925238221193367),(1235,12550840480),(1236,999914578212225170),(1237,123709286916241),(1243,16980074672),(1244,122608029384762),(1245,103365838348433),(1248,104579684157854059401461838),(1250,137454725873839),(1251,117112015798416),(1255,16979976365),(1258,16779034799),(1260,927841585306673206),(1262,927841582420713487),(1264,1071953479747092526),(1265,139104194642107),(1268,122607627501646),(1281,15235186860),(1283,774707107375284248),(1286,138554707173556),(1291,623993417030397990976980574350),(1293,123615100178949695544115210),(1294,103366241140880),(1295,1126029664986939562),(1300,75566645218364407764328587),(1307,15100936345),(1309,1139513522210095258),(1310,98967590469656),(1311,128654941454442),(1312,12081004715),(1313,14966014030),(1314,113261778665550),(1315,10469466139),(1316,1126002723260825756),(1317,139100771729578),(1318,1008919573410086987),(1320,32342160285471893740584982),(1321,15680295474736128598095),(1322,8633913996085943459883),(1324,123157383315552),(1325,138550546104449),(1328,98967590404112),(1330,1288072926284922897),(1331,94018513068170),(1332,128656685785135),(1333,103365838373009),(1334,1008919572671488015),(1336,1288079523153321998),(1340,1540129),(1342,9224218816401206624403),(1344,14351864157160289263626),(1346,1013431975841890449),(1347,14899888295),(1351,15200626076827052007456),(1352,1134992876326101017),(1355,1013431976177434769),(1357,563003283695091741),(1358,37782510941179011878092822),(1362,85772108431393),(1363,111838699158661418466492466),(1364,503638176163533737373012752362775085645858),(1365,12081045675),(1366,15827788350986566361114),(1368,15101198496),(1369,9224444022772263690413),(1371,15100977309),(1372,10551947481162623344672),(1375,1013431976714248337),(1376,16913350779),(1379,99517682008208),(1380,13825335403),(1381,113259362132049),(1386,8781492448434943303822),(1387,12323321318042268942350),(1388,98967590502555),(1389,1139534415682314385),(1390,927820693310414895),(1391,13825335343),(1392,309519165923766794971609792538),(1394,1134986277444886544),(1396,10469900315),(1400,32342160285471891928621070),(1401,16980385952),(1402,927843781712404495),(1404,139103120613551),(1406,123314123386405014953541657),(1408,133055806865479),(1409,16242262139),(1410,8191300224714749968535),(1411,10470252679),(1412,10588980570453130428442),(1414,12483518599),(1416,1089971177462792311),(1417,1053955570891857998),(1418,12081004656),(1419,1135035756072149085),(1420,1288079524898250777),(1421,837755299107913761),(1424,1053944574902657067),(1425,1071981517696524458),(1428,106390084321065885076414496),(1433,113811198918791),(1434,102816351117483),(1435,139100771754154),(1436,1508776252101541998),(1437,8781501462231469383837),(1438,104576584884154602153959450),(1439,747786512751654516088379850766),(1440,87968447201361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e032804b13a9 0x543a2812301c1 0x103c35a82cd0e3a 0x17fc32288350136) (w 0x1d74252810d0ca6 0xcdc1fb80551606 0x1d94016874f0096 0x1563b0809702f6)) (q (w 0x1d741d3885b0e71 0x5429083d712b6 0x12c19b844700be 0x1540bd802d0e9e) (w 0x1dec04b82210e8a 0x19425c802d0e9e 0xb43a7804b09a2 0xc6c19e401580aa))) (q (q (w 0x12ac59c8792805b 0x29c108868c8097 0x129425484a70d2a 0x17e1db89a880ab) (w 0xc72032c9d5014d 0x1a54053868d0156 0x129425484a700aa 0x25e08a868e80ab)) (q (w 0x13dc44f847904c1 0x1024002886f09d6 0x1a3204dc42f13c6 0x1a3c0918599020a) (w 0x5b434b869b0aaa 0x63433081850d02 0x140c00286890002 0x6f42a9409d8136)))) (q (q (q (w 0x276217809d0a3e 0x2ae35d805d0d0d 0x26c217809d0896 0x1f44688a64813b) (w 0x255c29886948173 0x1e1c2f680b90d1a 0x1a24000859b0cb2 0x1a6c2aa8055000a)) (q (w 0x5b404d83530d2e 0x634330844506fe 0x6217809d088e 0x1b7c34a892f0d1d) (w 0x428f88e70d1a 0x13440c686810cc2 0x1a5c217809d088e 0x1f8c04b83d48003))) (q (q (w 0x1f743f48591062e 0x1a0434d86610242 0x1344275816d031a 0x1a2c217805d088e) (w 0x1a5c34684a70002 0x2c043f4405586fe 0x1a0433089c70242 0x111c268816d031a)) (q (w 0x1a5c34684a7085e 0x4345805506fe 0x26e1aa83a0812f 0x1554166812900a5) (w 0x1024340868f0d36 0x5404b809b0306 0x14344842f00aa 0x1a3425380010d16))))) (q (q (q (q (w 0xf1434740558d2e 0xc5c3f183d5074e 0x4841ce87e90b22 0x1a04330838d00fa) (w 0x23f41fb816d031a 0x129c02a84450896 0x1a2c34b842f0d1a 0x12dc01640558002)) (q (w 0x25e02a842f005b 0x25a04dc3b10785 0x5202ac0550cce 0xfec3e9409783b6) (w 0x156434b409d87f2 0x3263d48a06818f 0x1bfa06cc03b1139 0x1c0a06ec66b00fa))) (q (q (w 0x1a42082c7090ab2 0x156439e40c7818e 0x2b1c4db410d8e86 0x43e16e800500ae) (w 0x4561d788150b69 0x1c1c37d81d503d9 0x58605386a30cd6 0x5ee59085591299)) (q (w 0x6860b581330e81 0x1cd433c839b0f81 0x6c6217808b00f6 0x2aa40dec4eb0029) (w 0x164431885410f6a 0x242429f821302d6 0x6540e781b50ac6 0x1c9c3a98925036e)))) (q (q (q (w 0x29c1518a5503aa 0x155459041cf800a 0x73e05382a3039e 0x24a20edc5590eb5) (w 0x146c16e84f709d6 0x73a104c00503f3 0x10f446281cf853a 0x1bac0d880f3015a)) (q (w 0x63434a86b10cf2 0x15040b6818b030a 0x14383820f0a86 0x82438c87270ea6) (w 0x1d2c3ad85550ebe 0x26aa056c1cd03b6 0x249400a8b3f09e2 0x143838543049a))) (q (q (w 0x82438c87270ea6 0x10bc056844b039a 0x1d2c3ad85550ebe 0x73c146422183b6) (w 0x15ac2d682210522 0x3cc0d085930b2a 0x1c1c10785410362 0x1d7c1048719000a)) (q (w 0x76c3a5875b0aaa 0xc520d0c695039a 0x6841f68849138e 0x10bc05687bd0896) (w 0x1d2c3ad85550ebe 0x2ac22340ad83b6 0x68621780ab8896 0x19fa0d8c2d914b5)))))) (q (q (q (q (q (w 0x91c0eb41cf83ee 0xa340da81b7049e 0x1c220fbc541051e 0x886002870d0aaa) (w 0x1c6a111caf30341 0x7e40a142378aaa 0x14111817b03f3 0x140fc4223839a)) (q (w 0xe9c168874283f3 0x91e34b82bb0b0a 0x3841d38b051349 0x1d0c574840305a2) (w 0x1f8c2178697048e 0xd0c07981690b22 0x287400285550d2e 0x32a070c1cd041e))) (q (q (w 0x30c06f811d02a6 0x3cc14e828303ae 0x520a9c1b7036a 0x7dc08a82478a3e) (w 0x164c2b5842f02a6 0x3cc03d8169087a 0x1cb43b1869b046a 0x150c2a080e10eb2)) (q (w 0x3860e78221000a 0x4563aa85550eb1 0x296a0a9c0f30001 0x2bc07082d905ae) (w 0x62c0b680ad0412 0x7340fc818d030a 0xf42e840e18446 0x52c03483bd0722)))) (q (q (q (w 0x47406582d3028e 0x15e40eb85c701be 0x1504462829d0352 0x15540e881d5032a) (w 0x10f40db81b50b26 0x16042c8858d0a86 0x1ec07981690b2a 0xa0c0fb81bc807b)) (q (w 0x10f42c9856b007a 0x1ed4079807b02d2 0x1a2c352866d12aa 0x62c0c2818d0aaa) (w 0x1c5c387817b1642 0x142a180e114aa 0x88c0b680ad03aa 0x60c58000807b))) (q (q (w 0x152034c1db0e95 0x54c34540ad81e6 0x73c1dc81ed01e6 0x5b40c2818d015e) (w 0x50c110889505fa 0x386116803d0a86 0x13ac44a826b0b09 0x384217800504f6)) (q (w 0x24fc00681f0828f 0x1428d84f71252 0x254457a414b89d6 0x221c2c887ad055a) (w 0x31c14c80f309f6 0x61c0c0816d021a 0x9bc563800905fa 0x13ac22a814b04d2))))) (q (q (q (q (w 0x150c29f8147020a 0x90c01e820f000a 0x19a070c0e1045a 0x19e29f829b10a6) (w 0x1d8a070c0e105f5 0xebc11a89550662 0x63405781cf015a 0x150c0b6818b030a)) (q (w 0x13941eb41478442 0x52c16c83988297 0x52e13c800514b6 0x140a581b104d1) (w 0x196a0a5c0e104f2 0x38413c814b05de 0x13ac134414b885e 0x9e4002814305ba))) (q (q (w 0xe72070c0e10296 0x1ec09081711612 0x5ee079868a8297 0x5920d4c4e90029) (w 0xb7432e41b18632 0xfb451e41d18a36 0x52c4478a6101e6 0x19a0ebc08b0242)) (q (w 0xa6c27d8955049a 0xf7a033c03d0a86 0x8d427d81610236 0x142a187090cd6) (w 0x586070803d041e 0x15340edc9191495 0x1c6c2ac871483db 0x93405f810c83e3)))) (q (q (q (w 0x414275801503e2 0x16ac3d6800500d2 0x150c01e822d042e 0x83c07082fb03da) (w 0x3cc53c816880d3 0x1435188950d02 0x5ae090816a83ef 0x22540b4816f0d15)) (q (w 0x22540bd416b82d6 0xe720bdc0050df6 0x85c2d787cd14f2 0x5ec2a1803d045a) (w 0x16bc3e681f702d6 0x150c01e822d042e 0x83c07082fb03da 0x15442a68069085a))) (q (q (w 0xbf40c6824080d3 0x8da0b5c143041e 0x61405781e3073a 0x1d6a0bdc14302da) (w 0x23a0f1c75f0aaa 0x78c19787430aaa 0x11d425f8b4083db 0x7de2a1853f06da)) (q (w 0x78c285803d03da 0x82625b853683f3 0x7f415d817b03f2 0x18643e685ed02d6) (w 0x8b410b85ab0b5e 0x1534070803d0a86 0x1f340bd406980d2 0x86c0dd85af02a6))))))) (q (q (q (q (q (q (w 0x50c110803d0a86 0x1a417d416b82da 0x11d4197874280d3 0x78c01e85430a7e) (w 0x7220ddc6190a6e 0x14444941c985b2 0x158c3ba824d0b3e 0x1c6c12282ab054e)) (q (w 0x1d8c0dd84930392 0xf42a1853f0e52 0x78c08a80690586 0x239c0db81b50326) (w 0x1eb42a681430442 0x23c3d141bb8c32 0x6ec2aa8235071a 0x50c4738537007a))) (q (q (w 0xdb20ddc1cf0a9a 0x85c11a802303da 0x73c0dd85ab0bd2 0x14dc285803d0a86) (w 0x6ee2a6814311ce 0x7dc19782b5011d 0x186432285ed07ee 0x85c2d585af088e)) (q (w 0x154401e8543045a 0x78c28580690586 0x6342a688e70a6e 0x15543a1408f8286) (w 0x63404783008393 0x2aa047c1430376 0x5ac0a180ab8aa2 0x62c055408f811e)))) (q (q (q (w 0x2962047c143011e 0xbbc055cb150ab2 0x1a404781bb85d6 0x1afc0eb8a4483db) (w 0x7b447386c30bb6 0x153401e80050a7e 0xbbc17882dd0586 0x1a6034808f05d6)) (q (w 0x23e0c684b712c5 0x258c03d87bd039d 0x7b603d81ce83af 0x13dc04584b71489) (w 0x22c10441f780d2 0x14da0fbc06903ee 0x7b4045818d150a 0x23c1ca81d683f3))) (q (q (w 0x154403481f703f2 0x19d42ac8342811f 0x8fc05541d780f6 0x1a425b8a6c83ef) (w 0x12dc39b408f811e 0x1a4045808f0ab2 0x23e28d81da80d3 0x23c0f881330219)) (q (w 0x75a0edc20f01c2 0x16b410b84f703ee 0x9340ed82ad0b82 0xf42a1853f03e2) (w 0x23c2758015045a 0xbec02c820f01c2 0x23e090885280b3 0x386217818d0819))))) (q (q (q (q (w 0x10443808a710d45 0x5c40b041d7800a 0x14428866b0282 0x13443514161841e) (w 0x16bc3e681d702c2 0xf410788510ed6 0x384335842f0e12 0x1640b0c005020a)) (q (w 0x11a418f8adc80b3 0x6cc2d685eb042e 0x93415385bf0b82 0x150c29f801508aa) (w 0x8a0ebc069007a 0x258c0eb82170982 0xa9c2e085ad0a86 0x14fc01e8015049a))) (q (q (w 0x83c002883a83af 0x58416181d7085e 0x10d402c84eb08aa 0x1ec0b8806683af) (w 0xbc416e86a50cda 0x164275801502c2 0x1ac40a5867880cf 0xf429f806703ae)) (q (w 0x2ac02c82f10586 0x19e02c82eb05de 0x19a02cc1bb00b1 0x1dea02cc05901c2) (w 0x19e02c814300d2 0x25543b182cd0295 0xa142d683b90ed6 0x14fc0bd81470b2a)))) (q (q (q (w 0x5b4110803d0a86 0x5ac0c280af039e 0x50c0c5818d03da 0xe1c2ba406980b2) (w 0xee428f823508aa 0x73c034815300ce 0x5b40c5818d030a 0xf410780050a86)) (q (w 0xf602c81430442 0xf402c81a10285 0x1c6c2aa871e807b 0x6d414f828e80b3) (w 0x1a1c22340678a82 0x1ee0e4874680d3 0x153c28c851d00d1 0xe340114069807a))) (q (q (w 0x1a4475803c8047 0x51e21c803c80d3 0x1b8414e82c91551 0x934195883d105a) (w 0x1b7c00a805910fa 0x11ac2a0853f114e 0x19c07980af022a 0x164c3d686310ad6)) (q (w 0x7b407981690b22 0x6340b6803d028e 0x19e02a8069030a 0x94406f83ab0195) (w 0xaa2034c12101de 0x882065c2c50492 0x10bc01e80670872 0x37e16b82fa80cf)))))) (q (q (q (q (q (w 0x2401380eb0225 0x112c06680b70086 0x2254180842f088e 0xc62013c0670316) (w 0x13dc05540678242 0x50c01e8497019b 0x10e40a140eb804e 0x7c2089c027007a)) (q (w 0x43c3f183290fd6 0x5a40e68591143e 0x7dc4b1843b075e 0x150c29e84f707ee) (w 0xf40a18519041e 0x31c002810501e6 0x3ac0dd822d004e 0x83c014810d0286))) (q (q (w 0x44c219803b004e 0x22ac18c81f0807b 0xbc416e829b008a 0x1408280f30286) (w 0xf417d8027018e 0xa401d8433002a 0x9e013820f0226 0x2a41ea831b0ce1)) (q (w 0x840a283a706e2 0x18441f9801d002e 0x1a4350846f12ba 0x17ac2c087e30a86) (w 0x20b416480cb0b2a 0x16443d682ad03b2 0x20f40e3853f0246 0x221c2c9856b0522)))) (q (q (q (w 0x9342a081410546 0x5c3498136802f 0xa441648195038e 0x20b415680cb107a) (w 0x16442c987ad0ad6 0x48c2a0853f110e 0x934151814110ea 0x13dc4cb86c2802f)) (q (w 0x8f411c822d002e 0x2b421784eb002a 0x5e01380a7112a 0x10bc27b83d90bb5) (w 0x9c0538239002e 0x1427b86be802f 0x7601380a70472 0x7400b84f7147d))) (q (q (w 0x33401380a70472 0xbec01380a70472 0xa6c18c8882802f 0x1c0435587130d1e) (w 0x26dc00a801d800a 0x225400b823909d6 0x10bc01380a7085a 0x8627b80170c8e)) (q (w 0x1f2c11c81850039 0x146c00a84f70c8e 0x29c44a80210a2e 0x5c0868017004e) (w 0x763bd80aa802f 0x9c0538519096a 0x1ca010c4f7002e 0x14f40a880b1069e))))) (q (q (q (q (w 0x89c10685b3090a 0x1f2c11c81e1092e 0x5c25a85190042 0x220a00bc027014e) (w 0xbbc00e402180ce 0x111a00ec01705d6 0x2ac21782f90a6a 0x7400b82eb05de)) (q (w 0x7601380a70972 0x9c01ec4b9014d 0xbbc01380a712f6 0x5e00e801705d6) (w 0x8f40e7850b0045 0x7600b8027014e 0x1dec21784dd150d 0xf3c02c824d002a))) (q (q (w 0x164c2b5829105f6 0x89c0d9807702d2 0x62c05684b9044a 0x29c2a0830102da) (w 0x5c1108143004e 0x13e421788fa8047 0x296c0a1846309de 0x29c01180170472)) (q (w 0x220414a4067804e 0x1416b8895085e 0x8e452d823d0286 0x29c25c8023002e) (w 0x179a034c067004e 0x135c22a846f129e 0xab41648aa908d6 0x14fc090832b105a)))) (q (q (q (w 0x296c13881150a82 0x16412680670472 0x1fb4110801500d2 0x9c0538023047a) (w 0x50a039c193002e 0x5c11c8a5b156e 0x2a601380a70046 0x16d414881c700e5)) (q (w 0x15ac318824d0a82 0x20b416188950b26 0x1dc1ce85910f5a 0x5c425c80670456) (w 0x884011823d039e 0x16405480af0242 0x5c0a1801500d2 0x22540568027014e))) (q (q (w 0x16443d6882d0586 0x1a402c839d0242 0x5c41108143002a 0x8f40e780a9015e) (w 0x8ac03b80170046 0x9c05384b900ce 0x8c11c8a5b09de 0x8e00b8027014e)) (q (w 0x8c180827f1555 0x164010801480cf 0x5c11080df09de 0x1f40b1807a8043) (w 0x12ec034c37f0a6e 0xac40f1877b1172 0x3cc01082f703d2 0x62c0c280af0fda)))))))) (q (q (q (q (q (q (q (w 0x884033816d05f2 0x8c0ff85a5039e 0x5c01380a70286 0x12ec02e853a80cf) (w 0x8417b82b10ef6 0x2bc22184410fda 0x29c17c818b030a 0x8c0ff8143004e)) (q (w 0x2aaa010c067002e 0x8c01083010f02 0x93404789308043 0x19e01181cd0a7e) (w 0xc6c29b801d0671 0x5b427c807b11f6 0x7a40f1818d039e 0x13bc00a806700b2))) (q (q (w 0x2bc05682fb1556 0x88444a87ed030a 0x8417e81430882 0x9c0538023002e) (w 0x11143df8068803b 0x78c21784f9003a 0x54033805903d2 0x1fb417d8aab09de)) (q (w 0x73c0c280af02da 0x8c17e80ad031a 0x29c0a18021112a 0x5e00b8221004e) (w 0x12bc045819f0cb1 0x141439a401d802e 0x5dc06440218e76 0x10d40b687d90876)))) (q (q (q (w 0x9e06e88588047 0x2bd44b1823f132d 0x93410981ca80b3 0x19e00b82cf09fa) (w 0x63421784f9152d 0x1ce277801480d3 0x5203dc4f30029 0x114c00a408f8a3a)) (q (w 0x2ae26784548153 0x52057c4e70029 0x5c3b840b189c2 0x32628b8014818f) (w 0x52065c3b10029 0x139400a40cd876a 0x3ae26e801481bf 0x1332082c0170991))) (q (q (w 0x5c294410d802e 0x44e00b84c4821f 0xfc208ac0170a55 0x5c2654137802e) (w 0x51600b85968287 0x177a0a3c01707e9 0x21cc00a414b802e 0x54e00b86ec82a3)) (q (w 0x1dda0b0c4cf11f5 0x5c3be4163802e 0x5ee00b859a82d7 0x19620c2c0170ca9) (w 0x5c2a54193802e 0x67e00b87fa832b 0x1b5a0d0c01705e5 0x229c00a41bb802e))))) (q (q (q (q (w 0x7264828014838f 0x25120e5c0170efd 0x5c4b241cf899e 0x76600b87ce83af) (w 0x22320edc017084d 0x5c41941e3802e 0x7c600b88ca83db 0x2c420fbc0171135)) (q (w 0x5c04441f9899e 0x7f600b88448113 0x2202029c01700a5 0x133c0dc41ff899e) (w 0x82600b89668373 0x97a02ec05d0029 0x5c26f420d802e 0x86e26789288427))) (q (q (w 0xb3a110c4cf1419 0x5c2c54223802e 0x90600b8978846f 0x21020a4c0170291) (w 0x5c0ab4249802e 0x92e00b85cc82af 0x244a127c4cf0785 0x133c05d4251899e)) (q (w 0x97e2678b028177 0x210a130c01709b1 0x133c0814265802e 0x99e00b83ca8207) (w 0x23d210fc017043d 0x5c0ac4269802e 0xee01d801482b3 0x520e0c0170381)))) (q (q (q (w 0xeec00a420b8416 0x81e00b820684df 0x15a093c017024d 0x5c1c14057899e) (w 0x9ae267826a84e3 0x17a00bc0170095 0x36400a404b899e 0x100c5568192802b)) (q (w 0x78c155405f8956 0x14240948403059a 0x4162b6810481b3 0x1c02094c18b0159) (w 0x25b437f41e3800a 0x19aa13cc7070e12 0x5bc351427d87da 0x5dc38184110507))) (q (q (w 0x9f438142858d12 0xa1413ec17302e2 0xa1447786a2850b 0x5b4477428582da) (w 0xa3413e86a2851b 0x9f4141868884fb 0x1c0c2178ada8507 0x9f4344828302ee)) (q (w 0x5e446f870284fb 0x9f4335828502da 0x19ac2178abe84fb 0x5cc0b886890e06) (w 0x106a141c6a302de 0x462142c28304fa 0x26ac1e48a37016e 0x2de0b6842f0896)))))) (q (q (q (q (q (w 0x153c01f89a71491 0x19ac05b82828233 0xa140b7868902e2 0x2de53c892b0d46) (w 0xa0e3b687df0171 0x10bc142c40f09a1 0xa3e0548376851b 0x4e36881790025)) (q (w 0x19e25480670495 0x5e635581730e79 0x2962033c4fd00cd 0x29ac3e5829385d6) (w 0x6d41198218852b 0x12a40af8a810ac6 0xb140e9806702bf 0x14c11187c50592))) (q (q (w 0xa5437784a902f6 0x1d340dc87150242 0x5cc36787490e4a 0x1fd4002827d09fa) (w 0x7ec10b41b982da 0x7ee152827705aa 0x17240fd81ed154d 0x4ac0db85650c26)) (q (w 0x54c148812f02ba 0x16e43e2824d00ce 0x12a40c2863302f6 0x2a9a095c50f09fa) (w 0x88c0e985650c26 0x3dc07a815b043e 0x12a40c286330256 0x4ae126850f09fa)))) (q (q (q (w 0x29ac3e582eb0bb5 0x1a94359812b014e 0x14940dc869d0d4e 0x5b43fa800504fa) (w 0x54e253871a825f 0x1c220adc4a70d65 0x18cc0c2415d894e 0x1060208116836f)) (q (w 0xb20dcc5eb0329 0x2b9409b402d8866 0x2a40e141ed8cea 0x3fc25984330422) (w 0x25a0e1c3d1000a 0x35c0e181070066 0x29a04bc3d1000a 0x35c12741c38456))) (q (q (w 0x1e0c23b4097812e 0x12dc19f834c83f7 0x8f401242118866 0x2441be806112a2) (w 0xcc25b8373101a 0x25c0558005119a 0x10cc1e881610626 0x9604b80ab129e)) (q (w 0xce33683c50ce5 0x3ac05889d512a1 0x942198005000e 0x9601280cb0422) (w 0x94016809b0f7d 0x182c407402581ae 0x1e3409b402d9072 0xb61cb802c80c3))))) (q (q (q (q (w 0x1c0437d8a9d0e19 0x22f2048c0b70e06 0xe4c4324025804a 0x25e0028007020e) (w 0x6204dc0ff0355 0xa4c17e40198f0a 0x1f2447940b1939e 0x1c5406c86ad0197)) (q (w 0xec2a9873d048e 0x58c32284fd0972 0x188c31285710bf2 0x14381874b0c5a) (w 0x44a06bc8170ea2 0x35c18081ab845a 0x1d2c3a684a51166 0xf3c17d40b18162))) (q (q (w 0xec2a940d78162 0x6ac06b4211848e 0x1d3425281630c46 0x35e45988170e96) (w 0x6ae123803b13a9 0x1f4023421789fa 0x26da023c7310cea 0x29342f68047047a)) (q (w 0x2be412f84330326 0x1c0c10b80d7002a 0x1d2c3a684a5000a 0x5b4104873c81af) (w 0x1d2c3a684a50e2a 0x96012895a842f 0x6ec0ef81810d59 0xd7439e8a4d0266)))) (q (q (q (w 0x1d34252816d04de 0x245433a41bb8e96 0x1f340798691030e 0x143818193042e) (w 0x7143a5874d094a 0x13f40dd41c58e2a 0x1c540128731038a 0x2c4002870301ae)) (q (w 0x13f40a840b18972 0x6ee27e803a81af 0x20920e2c0250e41 0x77e184830b0a1e) (w 0x85e25781b90279 0x866184830704a5 0x85e1838305042d 0x87e184830710d5))) (q (q (w 0x1c8a10cc5150431 0x6f439682338a0e 0xc1c182813c84a7 0x2184258872684df) (w 0xc2c18385e90c32 0x9bc39042778e52 0xd62137c277096e 0x6f213bc2170962)) (q (w 0x1c8213bc27709fa 0x9bc3968277096e 0x1c9a13bc3a904df 0x654413886112ae) (w 0x1ca4254830b060e 0x35c13b872d0466 0x35e374843304de 0x85a119c507042d))))))) (q (q (q (q (q (q (w 0x8cc39680150176 0x54210bc26f0e46 0x1c8410b84fd0376 0x35e374826f01ae) (w 0x1f8c0a8c2190e45 0xc1c182813d0bd2 0x35e37480d70e1e 0x4f60ef850f036d)) (q (w 0xa3a06bc0d70389 0x2ec12941b7837a 0x6a406a80c0838b 0xd8c12d85cb019a) (w 0x35c0ef808f0152 0x1c8425287270c6a 0x1ca40e28193094e 0x129c43f87208183))) (q (q (w 0x6dc26d824311ba 0x1c9c184830b0c6a 0x1ca40e28193094a 0x35606b80c10e1e) (w 0xcec3c582e1142d 0x264514835b06c6 0x90c15d80d50b96 0x6dc2908b3309b6)) (q (w 0x1c84060870f03d2 0x64c25284a70e4e 0x1ca4184830b0c6a 0x2660e280d70972) (w 0x73419a8b370e59 0x1c9c0a481fb10c2 0x7140ca88270616 0xdac1c6866f15aa)))) (q (q (q (w 0x35c25c813d0e1e 0x2642f6837100ee 0x1ca40128721094e 0x10bc1d98307060a) (w 0x1da409e87250e1e 0xc140128721094e 0x17b406b8729060e 0x17fc0a840c18132)) (q (w 0x3040db870f0132 0x6f4396409981ae 0x12940ca882710c2 0x71406080990e4e) (w 0x266394830b060e 0x26425c81bb0aa5 0x186c10f40c181ae 0x1c9c396872310c2))) (q (q (w 0xc1c060808f0192 0x13f42a287290616 0xd4418a40c18132 0x2a4445885f0416) (w 0x100c39386a7011e 0x1f8c30c83ef10c2 0x22e41bf836b0bd2 0xc1c182872300ba)) (q (w 0x152439483090616 0x35c25c81bb0a8a 0x6f439680250e42 0x264060872509fa) (w 0x26400286fc8133 0x2a60c383008133 0x59a060c03b038d 0x286a06ac0830262))))) (q (q (q (q (w 0x29f206bc09901de 0x1484055413185be 0x3cc0cf413d848e 0x252440841498d22) (w 0xbea0a8c0770d92 0x6c40998a471012 0x6de2a887da8363 0x5d43a881830cfd)) (q (w 0x196a0bbca9102ee 0xafc4c780bd0262 0x123403041bb857a 0x7160de8b1680c3) (w 0x73a0e3c1870b1d 0x15442a7899d103e 0x274191801683bf 0xf5a00bc099086e))) (q (q (w 0x237a0fdc0fd019a 0xfac481420b881e 0x10bc006800910f6 0x13f405d819f042f) (w 0x240a10cc28d15d2 0x3400486df10f6 0x1d8c0d0871b085e 0x67c35987430432)) (q (w 0x164432284fd0176 0x8661468ae902ca 0x864053802515bd 0x2ec1468ae9033e) (w 0x1ac125421989fa 0x71c053421f95be 0x19ec218821f0467 0x8640b68aa502e2)))) (q (q (q (w 0x2ec1468ae90d66 0x6241af421989fa 0x2b610c80ad01da 0xe9c47082170ec5) (w 0x29c2c887e307ae 0x1f4120801d0fba 0x1cdc056867b02e2 0xa3457486b30e86)) (q (w 0x10bc07684fd0176 0x24006887b0432 0x2400287088013 0x2401d81fb0013) (w 0x1cdc36d8762815b 0x30401281bd0eb6 0x1c2458c85910fc6 0x5c634b8743000a))) (q (q (w 0x6260b280d501ad 0xa3435980ad02e1 0x2642b340098012 0x5c604c85d8815b) (w 0x15820fdc0990ab9 0x26408f42178132 0x86604c8a80823f 0x2bf210fc0991211)) (q (w 0x2640ab42438132 0x23604c808c82af 0x272129c09904e1 0x26403c409d8132) (w 0x57e04c815e80f3 0x108a04cc0990255 0x37c1ea412b8586 0x1cc085803b08be)))))) (q (q (q (q (q (w 0x42e01d82470aa6 0x24aa0abc51502ad 0x3404b425b800a 0x25e2558296801b) (w 0x1220c1c42f0305 0x5cc0ab404982e6 0x84e151821282af 0x6e656081b9019d)) (q (w 0x1d8a0d4c08f0351 0xba4530426f894e 0x54c4dc427185da 0x77c22e81b684ef) (w 0x784073801083bf 0x7ac0ce868d0166 0x8a411383a3037e 0xd9403b80ed0dfe))) (q (q (w 0x9dc099849b10c6 0x23a445a86f903be 0x15444818adf014e 0x67612c84330076) (w 0x77e39784a70e85 0x5320cec433033a 0xd943b186b30146 0x2632024c4a70092)) (q (w 0x13dc4f481e11646 0x9642a880490e76 0x2b7c0538903033a 0x18a024c43303be) (w 0x1d8a051c43309ee 0xff405184a709ee 0xc84051c43303be 0x18a0cec0490866)))) (q (q (q (w 0x7860ef83fd04de 0x78448b815b0d51 0x67448181df07fe 0x126219804907ee) (w 0x28c0f089370641 0x28e219854f07ee 0xd9c13b811b0501 0x4dc30285f90fd6)) (q (w 0x8ec5598acb0652 0x240c2a8854f0406 0x240a0adcadf014e 0x28c0ad832100ea) (w 0x2b7c053825903be 0x4320adc0490866 0x2342f289910692 0xda400d804f0756))) (q (q (w 0x15b40b381650fd6 0x181430487870bf2 0x1b1c39b81330c1e 0x43611e80a08037) (w 0x4cc1b2801b026e 0x2b7c0538ac9045a 0x6c0ad82768037 0x10cc01d81df0146)) (q (w 0x6e0248259085e 0x12639884a70e99 0x6e21784330036 0xec27e80050dfd) (w 0x4ac39d40a38866 0x6bc0ee81030436 0x3b449a82608207 0x40c3888209049a))))) (q (q (q (q (w 0x1bfc521854f08c6 0x28c12c801b000a 0x10cc217803b0e62 0x1cec03183248207) (w 0x190c19a84f700ea 0x28c12c801b02c6 0x40c219842f0e62 0x1a34161886480eb)) (q (w 0x55c11b882d0d52 0x1b1c3998711027e 0x232081c17b0ae2 0x13e24f8367009e) (w 0x1437f80750205 0x6c52187310146 0x10cc217803b04b2 0xffc091804e80eb))) (q (q (w 0x221436386a9127a 0x1cc452180f701ea 0x181439b820f085e 0x64c2ff87cd02c6) (w 0x1bfc12c801b0146 0x1aa2027c433000a 0x13c0cf8123110a 0x6c05184331486)) (q (w 0x2cd445b404f84b2 0x1dc354811b0456 0x3cc3cf8b19033e 0x15442a7804f0d1a) (w 0x1f3421787311486 0x6c12c80a30326 0x1d421980050dfe 0x88c03b8782809f)))) (q (q (q (w 0x13c388813f0f2a 0x1f3400286ff00ea 0xec2a880a30326 0x10cc521801b04b2) (w 0x1d604486fe809f 0x13f403a408d846e 0x6c01d8711011a 0x1a3405387311486)) (q (w 0x10cc217804f0052 0x13c04480a680eb 0x22621784330e62 0x52c0cf81f700f1) (w 0xffc09180850102 0x1b1c39986a9127a 0x1de203cc1930f9a 0x1e40a3896305b6))) (q (q (w 0x22437f84fd01e6 0x29c014868d00ea 0xec5218731009e 0x6c12c842f0866) (w 0x1d60568252809f 0x3c407786bd0e0a 0x1f3406a81f104e6 0x4b405640798326)) (q (w 0x35c0a3819f010e 0x35435e870504a6 0x1d2040c1930f9a 0x8c2044c6770cca) (w 0x21c0968089047a 0x3cc3d5879f033e 0x35403c80a70102 0x26ea044c1930f9a))))))))) (q (q (q (q (q (q (q (q (w 0x29c046c6731012 0x22403f81f114ca 0x2260c987cd0212 0x29c339823d0ca1) (w 0x1fc0f88a65110e 0x28e0c987cd0212 0x1abc34e812d00e9 0x1e7c58c819f010e)) (q (w 0x28c06a808101e6 0x64c3e685510112 0xdb41a381d880eb 0x2260c985ed0702) (w 0x67c043812d03f5 0x1f3406a80d7028e 0x1403a40a38326 0x1d6027801b04b2))) (q (q (w 0x29c351808b03f9 0x1afc18a89cf05ea 0x51206bc4f709ea 0x8b432282fb0586) (w 0xff409b88ad0c0e 0x1c241c480d70e1a 0x13f4027800501af 0x13f40f1803b00ea)) (q (w 0xdba03ac03b00ea 0x1a5a077c2630c7e 0x245c3d240f18712 0x67c10c80170d2a) (w 0x1f3406a86830d26 0xffc34083f70326 0xc8c0fd809c8207 0xfa41b5836d003e)))) (q (q (q (w 0x1a6c081801f825a 0x3c431e81d90396 0x64c3e685ed01aa 0x1a3c349868309fa) (w 0x35400f40f18d12 0xefc2fa83e4803f 0x5f453380408207 0x94435581cf017a)) (q (w 0x87c061811d0e26 0x21c339810303f6 0xa42a7807d0106 0x13c03a800501e2) (w 0x96400d842f0076 0x14405640418236 0xdb407b80f502e2 0xefc02081470112))) (q (q (w 0x64c3e685ed003e 0x13c12c81d90396 0x71c33940418036 0x104191836f00fa) (w 0x140788029003e 0x10bc01d804f00ea 0x17b43e681cb03b2 0x10600d82590326)) (q (w 0x3c444281870231 0x6c0278075000a 0x982028c03b04b2 0xeb40288713049a) (w 0x7641df803b0ce6 0x3d402787dd0396 0x9640c987cd033e 0x1352028c5f30036))))) (q (q (q (q (w 0xc8c1b583e7089e 0x1854028809d002e 0x3d404180ad03f6 0x1040cf816701ee) (w 0x17b43e6803b009e 0x7640c286330326 0x5e12c801b0396 0x982020c21701f1)) (q (w 0x21c02080c50756 0x35400f819f02ce 0x1d400280170e02 0x1f340e5803b009e) (w 0x9640ec81930bda 0x66426b40178036 0x10612c803b032e 0x69c18688790f71))) (q (q (w 0x116418781a50346 0x18cc1df8041002e 0x6140ec81cb0c46 0x96400d804f02c6) (w 0x13f406b8700802f 0xec0278005002e 0xa40e380a0802f 0x5c03a800501e2)) (q (w 0x10bc219803b009e 0xaca00bc01b04b2 0x1f340b38223039a 0x19d2020c4fd0326) (w 0xa403e8051847a 0x13f4020814902b2 0x1438140418266 0xec38a804100eb)))) (q (q (q (w 0x1cf4027801b04b2 0x2d2020c42f002e 0x122c10383f71052 0x1cf40e6874b0492) (w 0x1fda041c70309fa 0x2964041811b0262 0x7740f380930da2 0x1f415987f30cea)) (q (w 0x6ea041c54f00ee 0x153c0df8b3b12fe 0xcbc56b40898aa2 0x6dc055874b08d2) (w 0x1ab408d85510112 0x29c041824102ce 0x13f40c987cd0bda 0x1a42041c73d0e06))) (q (q (w 0x20c10782730052 0x1c0c27e81930f9a 0x10bc219803b000a 0x5c027801b04b2) (w 0x3cc0f840838082 0xa4348807509fa 0x13c12c803b014e 0x14203ac42f002e)) (q (w 0x1d4041804f0fba 0x1c0c27e81930f9a 0x10bc01d8017000a 0x1fda028c01b04b2) (w 0x5c0208051110a 0x8f40364041885e 0x1f34020869101e6 0x1438184fd0326)))))) (q (q (q (q (q (w 0x13c00b808300ea 0x964217803b0036 0x10ec3d488f2802f 0xc0200dc16d008a) (w 0x10600b803b82da 0x8e452c823d03e9 0x10bc00d80290082 0x8e44cf401b802e)) (q (w 0x10bc014803b047a 0x6c011801b002e 0x74c0af4017802e 0x14c11187c5058e) (w 0x12a404c806702f6 0x6e00280b709fa 0x26400d82cb00a5 0x6e00280b70952))) (q (q (w 0xbf2014c0550d21 0xa40b6817504e2 0x1062d288750046 0x5b402080cb0089) (w 0x60c47940418046 0x8c0b6803b047e 0x92c01f829a809f 0x1aa427e808b0bb6)) (q (w 0x237c034843100ba 0x3cc02080a70952 0x1aac2838005016e 0x5bc46f840902ee) (w 0x5c027804502da 0x13c55280230052 0x10ec20788748047 0x8c21d84470046)))) (q (q (q (w 0xd2011c16d002e 0x26aa01ac16d002e 0x5c2258447078e 0x1b8a01ac16d006a) (w 0x95201fc2e905da 0x1b0c1e285f90c86 0x28fc0ea81268083 0x6c02083a70352)) (q (w 0x644323813307fa 0x280c0058a590ba6 0xfc07d86c312c2 0xba41c983cd0da6) (w 0x29e416182db05e2 0xec11e823f014e 0xee0a08035000a 0xfe2ed817314b1))) (q (q (w 0x8a020c16d08e1 0xa6c00d40458152 0xd4020803e8037 0x5cc359403f8076) (w 0x6c03940418e9a 0x8f405380350082 0x1abc34e8b1b008a 0x6e01f803b02e6)) (q (w 0x1ca027c12f00f5 0x13c2bf82cd00a6 0x6c35687150242 0x12a401f8005016e) (w 0x29c01a803b0082 0x2c6a00dc045047a 0x6c0bc826d0a2a 0xfc4d380350076))))) (q (q (q (q (w 0xd40f2801b82da 0x34009403b8046 0x6c411802301fa 0x6c021403f806a) (w 0x8c0b6803f0222 0x5544428b0c807f 0xec00582ed040a 0xd400d882302da)) (q (w 0xbb41818023007e 0x208c0b6803f0016 0xfe01d80350036 0x2e005800f0025) (w 0x45c1ed802b0085 0x3404d4013802e 0xec0b6800b0026 0x208c011803f01ca))) (q (q (w 0xca005c0350036 0x5c487400d95ca 0x1f9c117401b81fe 0xa0c2038a8e8047) (w 0x61c0bf86790d62 0x1cd43ad8389109e 0x6f40128a3f0ebe 0x152427e801700e6)) (q (w 0xae00287070016 0x1d6c1c4863d0e81 0x2c01287351206 0xce0de875f0056) (w 0x98201ac1ff1205 0x93401a82091236 0x5c00287070e32 0x83201dc74104be)))) (q (q (q (w 0xfe00b819f1236 0x1ac409183ff006a 0x2c3a0803b110a 0xae019825f0056) (w 0x1c01b803103e5 0x9439a40078a9a 0xc4400875a8063 0x272018c3590016)) (q (w 0xe2412981d90146 0x1d4c36a87351206 0xf841ac87410016 0xc401586950eb6) (w 0x1eec39a4031804a 0x18441bf83890652 0x2c5c3ad80f3153a 0x84400a87190ebe))) (q (q (w 0x1d0401884fd0972 0x1a5400287070016 0x71432640158056 0x9439a8015014e) (w 0xac34a80050e0e 0x1438384fd0eb6 0x29a43a0835900f2 0x1400580250e6a)) (q (w 0x54053802b0d2a 0xc6096819e8057 0x1d2a019c1dd014d 0x129c58a40358056) (w 0x1dbc39e403b948a 0x1e1c2f680b88083 0x10e00b817b0326 0x10a022c15d0dfd))))))) (q (q (q (q (q (q (w 0x116443c40438716 0x14607b8168809f 0x1cf2029c51304c9 0x13446c4055840e) (w 0xab441b810f01ee 0x17fc321816502ce 0x18d431787870ae2 0x1bfa026c3fd0c6e)) (q (w 0x19e3808707167a 0x45201fc3fd007d 0x1f8c01c406988b2 0xe600b83fd0b22) (w 0x38a036c0170871 0xccc3f44075829a 0x1c4203cc66b0dfe 0x5c4ea407b84ae))) (q (q (w 0x14604380508107 0x1f7c30787870129 0x221a043c0170c0a 0x102422384d10252) (w 0xf0420f4089802e 0xf5c22388490416 0x24e00b80ed0252 0x5c0498285110d)) (q (w 0x1f34044c089012b 0x26610a84fd0326 0x384204838500f1 0xe9c18b816b0e1a) (w 0x1a8c38083d707b6 0x5c00286fb051a 0x271c18b81608137 0x10241c288b900f2)))) (q (q (q (w 0x19140d0870d01c2 0x26c07688870b22 0xa3438086fb0d46 0x1e600b80050132) (w 0x1f3404ac1bd0129 0x26603c82150326 0xf6c1ea80cd020d 0x494423409b802e)) (q (w 0x1fa433186730cf2 0xdc234409d86de 0x5c1ea854d015e 0xab40ea86b0806f) (w 0x2cfc03782870622 0xdc4ea80a70116 0xc5c1ea809b074e 0x30410a8435013a))) (q (q (w 0xdfc00281bd0126 0x62c268829b1172 0x1eb402e8447031a 0x16542f585ad0b22) (w 0x5c04c8079012a 0x1cd406c86a8806f 0x30401b872f0e76 0x1eb402e84d1037a)) (q (w 0x2542c886450fc6 0x1a9201bc01700f2 0x1c4438c871f0db6 0x16443f180370e26) (w 0x17404a81bd09a2 0xde00b80790182 0xb342018ae10e11 0x29c4ea80c90e1a))))) (q (q (q (q (w 0xa3438386a30006 0x1c0437f83330df6 0x1403c80c1006e 0x201c0ed4037802e) (w 0x40404d406f8536 0x17ac2c38647062e 0xb942ca81ed065e 0x1e60028169010e)) (q (w 0x1f42c48a9d0ce5 0x28403a806f00f2 0x18fa03cc0b1002a 0x1ea4403806f14a2) (w 0x5403c823d12f6 0x5c2a680070162 0xac2158074800f 0x56050801903da))) (q (q (w 0x201c0f784250ae9 0x2c541d286468033 0x5400c87a9147e 0x18642f58605019e) (w 0x22c2c885950eda 0x1cc00380a70842 0xefc19186ca800f 0xcb402980c7026e)) (q (w 0xdbc1b68a4d012e 0x2fc31f8040802b 0xa1c0da8015055a 0xd40ea881b048a) (w 0x16b42f58605019e 0x16543b687ad0c8a 0x29c210808b0b22 0x85401b800713aa)))) (q (q (q (w 0x221a003c0c1002e 0x2c4a00ac863011a 0x1914087848b0392 0xff430885910652) (w 0x1cbc398873b10c6 0x1e10a8037000e 0x1f342f680ef0de5 0x66045881b0b5e)) (q (w 0x6405380eb13a9 0x3b41eb83db062e 0x4a00cc017006a 0x1aa4522817f0f52) (w 0x1cec3468a9b00e6 0xa2c14480190e62 0x1c07680c101e6 0x1c6a003c1bd006e))) (q (q (w 0xd410a807b00c2 0x1c4c38f83fd0182 0x4e0de80370e2a 0x175c0528015014d) (w 0x8540c987cd0426 0x340c38470802b 0x1cf403f86470086 0x1cc1eb83a700b6)) (q (w 0x8540c985ff000a 0xf12006c01701da 0x1cbc398873b07fa 0xd41eb800d074e) (w 0x17fc00a80ed0182 0x6f400980070326 0x1e00b8215006e 0x6f438189d90121)))))) (q (q (q (q (q (w 0x71c344400d800a 0x99c05381890cd6 0x1c1c38680030072 0x18e406084ff037a) (w 0x1bec19986ff0e02 0x1438180050d7a 0xdc003800d01da 0x1a2411980dc8007)) (q (w 0xc0408159003a 0x1c0437f83330df6 0x1400386390e06 0x24741eb4003806e) (w 0x2ec0c28633000f 0x93400a801701da 0x1a2a006c00309fa 0x2b43368253038e))) (q (q (w 0x7c40188a65014e 0x1f3406a86c10e2e 0x34412740138326 0x1a2c1eb890f0166) (w 0x14400980ed01e6 0x3438a87130e22 0x13f40c987cd006e 0x3600b80030176)) (q (w 0x1c341fe818f0e11 0x190413c4013874e 0x2ae200ac70100ce 0x541f580a70046) (w 0xe9c18b801313b2 0x1c0405d83d707b6 0x4e00b80050dfe 0x9a00ac00513b1)))) (q (q (q (w 0x5c00283eb1376 0x22c21c88588033 0x1a8c12d8019014e 0x5404881db07fe) (w 0x3b443185950bd6 0x1bfc19986fb0026 0xc00687030e02 0xe00b8037000a)) (q (w 0x13f410a80ed000d 0x1e00b8711049a 0x1c42001c0250005 0x134003400d82a6) (w 0x1b1c126813301ea 0x6c408681da800f 0x7841b2873b000e 0x11456485470092))) (q (q (w 0x2b7c05383eb000a 0x5c0ef81331206 0x8ac038804a800f 0x7340d984f9112a) (w 0xab4148803b0586 0x15ac11e8239105a 0x16442c983190f5a 0x93400380890126)) (q (w 0x15242a384a30266 0xfac002804503be 0x944818adf014e 0x9400680170006) (w 0x23c03240078006 0xc012890315be 0xe0058017000e 0xf72003c2350059))))) (q (q (q (q (w 0x5c1ea400d802e 0x5600b85528027 0x278a00cc01707ad 0x5c36f401d802e) (w 0x5e00b89c48047 0x29a013c23d014d 0x6fc053402b83d2 0xc611280a6805b)) (q (w 0x29a01bc21d014d 0x83c31340398472 0x10641580a68077 0x29a021c949014d) (w 0x20c053404591a6 0x12e48f80a68093 0x29a026c8af014d 0xddc05340518356))) (q (q (w 0x16e10781d080a7 0x29a030c0bd014d 0x1f5439d4017802e 0xa032c7310d52) (w 0x7400140678546 0x1be12e8002803b 0xa038c5210005 0x4ec001402b8056)) (q (w 0x1e615b800280eb 0xa03dc2db0005 0xaec001407d8272 0x20628d800280ff) (w 0xa041c2b90005 0xac40014089848e 0xce0198002811b 0xa047c2dd0005)))) (q (q (q (w 0xb8c001409185b2 0x25e03387b0812b 0xa04cc5a30005 0x2694001409d90de) (w 0x29644280028147 0xa025c04b0005 0x53c00140a79476 0x8e01180028153)) (q (w 0xa056c84d0005 0x292400140af91f2 0x2de10d80028163 0xa028c0510005) (w 0xf7c001405780ae 0x14e02980028173 0x162000c0010005 0x16c001405980ce))) (q (q (w 0x186030800280b7 0xa033c13d0005 0x25f400140bd8216 0x13e02787328007) (w 0x2d60e6802b0169 0x200449983d3003d 0x18140bd87870712 0x209c0c985ed02c6)) (q (w 0x188c027801f832a 0x1f40d6404f82c6 0x36c12740bf80ea 0x1a8c091805e8183) (w 0x1c1c38686ff0e02 0x34c06d800c80bf 0xf404f8042801b 0x5404682fa8087)))))))) (q (q (q (q (q (q (w 0x9c050408d807a 0x1d6c39b87430f26 0x2d42f686230382 0x8b412f819302c6) (w 0x22b204fc02b1206 0x1c0437f870307fa 0x27c27e87090e1a 0x2c64339409f845a)) (q (w 0x75c01380010cc6 0x44c1bf843f1562 0x17c3e686230286 0x240c116819302c6) (w 0x1bfc20180e88003 0x1c1c38687010d46 0xa3412f800109fa 0xc5c012809f0012))) (q (q (w 0x29c046803708d2 0x290401e806100de 0x6019802b0156 0x132004c0810091) (w 0x2015c02b0156 0x122000c02b0016 0xa000c00100f2 0x9ac00c400380f6)) (q (w 0xce04180a30057 0x40018011012a 0xde03880168007 0x9c048800f0085) (w 0x2ba2007c03d0096 0xad403487f7003e 0x10403b81b902ce 0xb0c24e800f0022)))) (q (q (q (w 0x190c0c987cd007a 0x24403890302c6 0xdc00080030066 0x4200fc0bb004a) (w 0x18a2007c00f0122 0x3c04180a304d6 0x3e0128001003e 0x9d409a80770151)) (q (w 0x1c3438086a30dfe 0x4627e81f90e0e 0xf40018037001e 0x20a001c0250012) (w 0x4001827f04f6 0x114232800c8007 0x15c50182030062 0xc004803d00a6))) (q (q (w 0x2624362400d8002 0x66c3018151065e 0x1f403a8097015e 0x2782007c11b007a) (w 0x1f340b380770072 0x4456c89030326 0x340558903001e 0x9408d8009007a)) (q (w 0x3600080030176 0x1540ec803f0c7d 0x64c2ff88070b8a 0x304314400f9206) (w 0x46c0cf80ed001e 0x1442007c9030176 0x1c0435186ff0806 0x13f438487070e1a))))) (q (q (q (q (w 0x3405f8023001e 0x24001811b004a 0x19c00b80aa8007 0xf401681c3005e) (w 0x2400580028013 0x600280510002 0x196a001c37b0069 0x201c13440098f52)) (q (w 0x16a006c895006a 0x2912007c1af04f6 0x16417d401188e2 0x7404784b7001e) (w 0xac05c40178002 0x3b40b3811b001e 0xec0bd81470f0e 0x5c27e825f0002))) (q (q (w 0x1c0457886a2802f 0x80404e83f70826 0x23c00786bf016e 0x1c1c04080010dfe) (w 0x2772007c017004a 0x400b800f004a 0x39c127400f80da 0x6c00c80b30442)) (q (w 0x13c34740178d36 0xb0c001401b8052 0x190c00d80a5001a 0x29434b400382c6) (w 0x59c049800315d2 0x3cc0c987cd002e 0x97c534814701da 0x400784fd0046)))) (q (q (q (w 0xe9c4e0872e8007 0xc3468019014a 0x51c07680f3002e 0x29a40c985ff001e) (w 0x8c12f84fd0002 0x363c080108007 0x47c3ff838f0485 0x1aa45368065055e)) (q (w 0x61c0c0818d0d1a 0x1ccc363873b001a 0x258c042808b00d6 0x64c3e6800f0006) (w 0x97c27e800114d2 0x2ca2001c0250046 0x1c0c4ec8011810e 0x1c0409a86a3051a))) (q (q (w 0x1bfc257870d0e12 0x277401187070002 0x9400780030002 0x1a8a001c00b000a) (w 0x3e1468701026a 0x165200bc0030379 0x66079842114a6 0x1cc03d800900fd)) (q (w 0x11d409a81cd0d5a 0x64526873d008e 0x2f41ac80cf091a 0xc0448a69002e) (w 0x17ac2c886190116 0x3cc00084210b2a 0x2b2004c023006a 0x8bc18b809b160e)))))) (q (q (w 0x22e42e7837f0162 0x54002807300ba 0x2400080030112 0x421085950bd6) (w 0x1914087400981e6 0x6043548b190b22 0x18c0038671001a 0x1cc439d80010e5e)) (q (w 0x8c00b80210e6a 0x2b740828594800f 0xdfc354818d1632 0x1cbc45c85cf11be) (w 0xc39b800100ba 0x2421f8737000e 0x40118a69002e 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,115),(2,183),(3,927825089813282841),(5,33),(7,557128028415381536353905016846),(8,2535581008154376416559687427948558),(9,1720518),(10,2048238),(11,253),(17,235),(18,207),(20,10201333784),(57,1482866),(67,13023896755983721168910),(68,2056306),(76,16778674349),(82,1286297),(88,137451034476700),(111,14161436786),(1262,927841582420713487),(1332,128656685785135),(1428,106390084321065885076414496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x22c0438b290d1d 0x1a5c01483890002 0x5c003868d0d36 0x1e000802314d2) (w 0x261c480110e01 0x1c24004800f0e05 0x277437f870d0e0e 0x29a400b8005000e)) (q (w 0x2c01280010046 0x4c06f80988003 0x294039845f0162 0x40018089002a) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h79 h92 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2570515 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1109 82),Z2335,Z3741⟩,⟨(R u15 Z314 15),Z1341,Z2748,Z3918⟩,⟨(R u107 Z548 107),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z3124,(R Z4040 u109 109)⟩,⟨(R u96 Z817 96),Z2013,Z3395,(R u96 Z817 96)⟩⟩,⟨⟨(R u1 Z104 1),Z1162,Z2382,Z3823⟩,⟨(R Z350 u79 79),(R (R Z1420 u32 32) u60 60),(R (R Z2805 u114 114) u120 120),Z3943⟩,⟨(R u15 Z621 15),(R u115 (R u107 Z1792 107) 115),(R u127 Z3165 127),Z4079⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2060 u100 100) u120 120),Z3495,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z172,(R (R Z1231 u84 84) u120 120),Z2465,Z3868⟩,⟨Z405,(R Z1499 u95 95),Z2879,Z3985⟩,⟨Z671,(R (R Z1904 u97 97) u109 109),(R u63 Z3233 63),(R Z4128 u109 109)⟩,⟨(R u115 Z963 115),(R u98 Z2148 98),Z3594,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z239 65),Z1273,(R u116 (R u115 Z2627 115) 116),Z3895⟩,⟨Z471,Z1533,(R u122 Z2946 122),Z4015⟩,⟨(R u15 Z735 15),Z1958,Z3319,(R Z4162 u120 120)⟩,⟨Z1053,Z2241,Z3661,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),Z2367,Z3761⟩,⟨Z319,Z1357,Z2752,Z3923⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),(R u63 Z3128 63),(R Z4046 u120 120)⟩,⟨Z821,Z2019,Z3424,Z821⟩⟩,⟨⟨(R u65 Z117 65),(R Z1180 u95 95),(R u63 Z2396 63),Z3830⟩,⟨Z374,(R Z1470 u31 31),(R u63 Z2815 63),Z3949⟩,⟨Z628,Z1852,(R Z3198 u58 58),(R Z4095 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2070,Z3536,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z201 1),Z1242,(R Z2485 u128 128),Z3877⟩,⟨(R u1 Z423 1),Z1508,Z2883,Z3994⟩,⟨Z693,(R u34 Z1911 34),(R u63 Z3241 63),Z4133⟩,⟨(R u18 Z973 18),(R u98 Z2161 98),Z3603,(R u18 Z973 18)⟩⟩,⟨⟨Z262,Z1283,(R (R u115 Z2646 115) u123 123),Z3900⟩,⟨(R Z509 u66 66),(R u96 Z1538 96),(R Z2964 u123 123),Z4020⟩,⟨(R (R u15 Z749 15) u31 31),Z1974,Z3328,(R (R u15 Z749 15) u31 31)⟩,⟨Z1064,Z2285,Z3682,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1132,Z2371,Z3765⟩,⟨Z330,(R Z1367 u31 31),Z2761,Z3931⟩,⟨(R Z612 u92 92),(R u34 (R Z1729 u2 2) 34),(R u63 Z3138 63),Z4053⟩,⟨Z830,Z2027,Z3462,Z830⟩⟩,⟨⟨(R u65 Z127 65),Z1188,(R u127 Z2416 127),Z3835⟩,⟨Z381,Z1482,(R u127 (R u115 Z2843 115) 127),Z3956⟩,⟨(R u15 Z633 15),Z1867,(R u122 Z3208 122),Z4105⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114),(R u107 Z2093 107),Z3543,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z212 1),Z1254,(R Z2512 u51 51),Z3881⟩,⟨(R u65 Z441 65),Z1520,Z2926,Z4000⟩,⟨Z712,(R u98 Z1937 98),(R u127 Z3260 127),Z4140⟩,⟨Z1027,(R u107 Z2211 107),Z3633,Z1027⟩⟩,⟨⟨Z289,Z1288,Z2721,Z3906⟩,⟨(R u15 Z517 15),(R u96 Z1542 96),(R u122 Z2997 122),Z4026⟩,⟨(R u15 Z779 15),Z1984,Z3339,(R u15 Z779 15)⟩,⟨Z1072,Z2299,Z3697,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1154 u31 31),(R Z2377 u109 109),Z3803⟩,⟨Z342,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2789,Z3937⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1770 u43 43) u51 51),(R u127 Z3152 127),Z4060⟩,⟨(R u18 (R u1 Z840 1) 18),Z2039,Z3467,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z146,(R u96 Z1210 96),Z2456,Z3854⟩,⟨Z399,(R Z1494 u95 95),(R u127 (R u115 Z2850 115) 127),Z3981⟩,⟨Z650,Z1882,(R u122 Z3221 122),Z4111⟩,⟨(R Z941 u51 51),Z2117,Z3579,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z232 65),Z1264,(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨(R u65 Z449 65),(R u96 Z1528 96),(R Z2935 u58 58),(R Z4009 u120 120)⟩,⟨Z722,(R u98 Z1944 98),(R u63 Z3272 63),Z4151⟩,⟨Z1043,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3641,Z1043⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1319 82),Z2730,Z3913⟩,⟨(R Z536 u43 43),(R u96 Z1646 96),(R u124 (R u122 Z3007 122) 124),Z4033⟩,⟨(R u15 Z786 15),Z2008,Z3366,(R u15 Z786 15)⟩,⟨(R u18 Z1082 18),Z2330,Z3733,(R u18 Z1082 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1113 82),Z2339,Z3756⟩,⟨(R u15 Z315 15),Z1343,Z2749,Z3920⟩,⟨(R u107 Z554 107),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u63 Z3125 63),Z4041⟩,⟨Z818,Z2016,Z3397,Z818⟩⟩,⟨⟨Z113,Z1167,(R u63 Z2385 63),Z3826⟩,⟨(R Z351 u79 79),Z1447,Z2806,Z3944⟩,⟨(R u15 Z622 15),(R u34 Z1801 34),(R Z3175 u109 109),(R Z4083 u109 109)⟩,⟨(R u18 Z893 18),(R (R Z2062 u100 100) u120 120),Z3496,(R u18 Z893 18)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z1235,Z2476,Z3873⟩,⟨Z406,Z1500,(R Z2880 u52 52),Z3986⟩,⟨Z679,Z1905,(R u63 Z3234 63),(R (R Z4129 u109 109) u120 120)⟩,⟨(R Z964 u84 84),(R u122 (R u98 Z2151 98) 122),Z3595,(R Z964 u84 84)⟩⟩,⟨⟨Z244,Z1274,(R u116 (R u115 Z2630 115) 116),Z3896⟩,⟨Z472,Z1534,(R u122 Z2947 122),Z4016⟩,⟨(R u15 Z746 15),Z1959,Z3321,(R Z4164 u120 120)⟩,⟨Z1057,(R (R Z2244 u43 43) u60 60),Z3665,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1120 82),Z2368,Z3762⟩,⟨(R u15 Z320 15),Z1361,Z2753,Z3924⟩,⟨Z587,(R u34 (R u1 Z1669 1) 34),(R u63 Z3135 63),Z4047⟩,⟨(R u96 Z822 96),Z2020,Z3434,(R u96 Z822 96)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1181 u95 95),(R u63 (R u15 Z2398 15) 63),Z3831⟩,⟨Z375,(R Z1471 u31 31),(R u63 Z2820 63),(R Z3951 u109 109)⟩,⟨(R u15 Z630 15),Z1854,(R Z3199 u58 58),Z4097⟩,⟨(R u82 Z902 82),Z2083,Z3538,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1247,(R (R Z2486 u108 108) u128 128),Z3878⟩,⟨Z429,Z1509,(R Z2884 u52 52),(R Z3997 u109 109)⟩,⟨Z694,(R u34 Z1912 34),(R u63 (R Z3247 u31 31) 63),Z4136⟩,⟨(R u18 Z981 18),(R u122 (R u98 Z2163 98) 122),Z3613,(R u18 Z981 18)⟩⟩,⟨⟨(R Z272 u2 2),Z1285,Z2700,Z3901⟩,⟨(R Z510 u66 66),(R u96 Z1539 96),(R u124 (R u122 Z2992 122) 124),Z4022⟩,⟨(R (R u15 Z750 15) u31 31),Z1979,Z3333,(R (R u15 Z750 15) u31 31)⟩,⟨Z1065,Z2294,Z3684,Z1065⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1141,Z2374,Z3773⟩,⟨Z332,Z1381,Z2762,Z3932⟩,⟨(R (R Z614 u92 92) u108 108),(R u98 Z1739 98),(R u63 Z3139 63),(R Z4055 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2028,Z3463,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1189,(R u127 (R u107 Z2425 107) 127),Z3837⟩,⟨Z387,Z1490,(R u127 Z2846 127),(R Z3957 u120 120)⟩,⟨(R u15 Z634 15),Z1868,(R u122 Z3209 122),Z4106⟩,⟨Z917,(R u107 Z2094 107),Z3553,Z917⟩⟩,⟨⟨Z218,Z1259,(R u115 Z2525 115),Z3882⟩,⟨(R u65 Z443 65),(R Z1522 u32 32),Z2928,Z4003⟩,⟨Z716,(R u98 Z1938 98),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4143⟩,⟨Z1037,(R u107 Z2214 107),Z3635,Z1037⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1290 18),Z2722,(R Z3908 u109 109)⟩,⟨(R u15 Z518 15),Z1545,(R u122 Z2998 122),Z4029⟩,⟨(R u15 Z781 15),Z2005,Z3341,(R u15 Z781 15)⟩,⟨Z1074,Z2300,Z3706,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1155 u31 31),(R Z2378 u109 109),Z3806⟩,⟨Z345,(R (R Z1393 u95 95) u123 123),Z2799,Z3939⟩,⟨Z618,(R u115 (R u107 Z1789 107) 115),(R u127 Z3154 127),(R Z4061 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3488,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z158,Z1211,Z2458,Z3857⟩,⟨Z400,(R Z1495 u95 95),(R u127 Z2852 127),Z3982⟩,⟨Z652,Z1894,(R u122 Z3222 122),Z4113⟩,⟨Z960,(R u34 Z2119 34),Z3582,Z960⟩⟩,⟨⟨(R u65 Z233 65),Z1265,(R u116 (R u115 Z2623 115) 116),Z3886⟩,⟨(R u65 Z450 65),(R u96 Z1529 96),Z2938,(R Z4010 u120 120)⟩,⟨(R u15 Z725 15),(R u98 Z1948 98),(R (R Z3290 u32 32) u60 60),(R Z4158 u120 120)⟩,⟨Z1044,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3642,Z1044⟩⟩,⟨⟨(R u15 Z308 15),(R u122 (R u82 Z1323 82) 122),Z2743,(R Z3914 u120 120)⟩,⟨Z541,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u122 (R Z3016 u114 114) 122),Z4034⟩,⟨Z788,Z2009,Z3375,Z788⟩,⟨(R u18 Z1087 18),Z2331,Z3735,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1114 82),Z2341,Z3758⟩,⟨(R u15 Z317 15),Z1355,Z2750,Z3921⟩,⟨(R u107 Z558 107),(R u34 (R u1 Z1663 1) 34),(R u63 Z3126 63),Z4042⟩,⟨(R u96 Z819 96),Z2017,Z3399,(R u96 Z819 96)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1177 u95 95),(R u63 Z2390 63),Z3827⟩,⟨Z353,Z1455,(R u63 Z2808 63),Z3945⟩,⟨Z625,(R u34 Z1803 34),Z3177,Z4085⟩,⟨(R u18 Z896 18),(R (R Z2063 u100 100) u120 120),Z3500,(R u18 Z896 18)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z1236,(R (R Z2482 u108 108) u128 128),Z3874⟩,⟨(R u1 Z420 1),Z1506,(R Z2881 u52 52),Z3991⟩,⟨Z691,(R u34 Z1906 34),(R u63 Z3237 63),(R Z4130 u109 109)⟩,⟨(R u18 Z971 18),(R u98 Z2152 98),Z3596,(R u18 Z971 18)⟩⟩,⟨⟨Z249,Z1280,(R u115 Z2636 115),Z3898⟩,⟨Z486,Z1535,(R u122 Z2948 122),Z4017⟩,⟨(R (R u15 Z747 15) u31 31),Z1961,Z3325,Z4166⟩,⟨Z1058,(R (R Z2247 u43 43) u60 60),Z3670,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1126,Z2369,Z3763⟩,⟨Z323,(R Z1364 u31 31),Z2755,Z3928⟩,⟨Z588,(R u34 Z1721 34),(R u63 Z3136 63),Z4049⟩,⟨(R u96 Z823 96),Z2021,Z3452,(R u96 Z823 96)⟩⟩,⟨⟨(R u65 Z125 65),Z1182,(R u63 (R u15 Z2402 15) 63),Z3832⟩,⟨Z377,(R Z1473 u31 31),(R u63 Z2821 63),Z3952⟩,⟨(R u15 Z631 15),Z1855,(R Z3200 u58 58),Z4101⟩,⟨(R u82 Z903 82),(R Z2086 u43 43),Z3540,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1248,Z2488,Z3879⟩,⟨(R u65 Z434 65),Z1510,(R Z2885 u52 52),(R Z3998 u109 109)⟩,⟨Z695,(R u98 Z1932 98),(R u127 Z3254 127),(R Z4137 u120 120)⟩,⟨Z1023,(R u107 Z2207 107),Z3620,Z1023⟩⟩,⟨⟨Z281,Z1286,Z2710,Z3902⟩,⟨Z512,(R u96 Z1540 96),(R u124 (R u122 Z2994 122) 124),(R Z4024 u109 109)⟩,⟨Z777,Z1982,Z3335,Z777⟩,⟨Z1069,Z2296,Z3686,Z1069⟩⟩⟩,⟨⟨⟨Z88,(R Z1151 u31 31),Z2375,Z3774⟩,⟨Z333,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2778,Z3935⟩,⟨(R (R Z615 u92 92) u108 108),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),(R u63 Z3140 63),Z4056⟩,⟨(R u18 (R u1 Z836 1) 18),Z2030,Z3464,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1192,Z2435,Z3840⟩,⟨Z388,Z1492,(R u127 Z2847 127),Z3958⟩,⟨Z637,Z1875,Z3213,Z4109⟩,⟨Z922,(R u107 Z2106 107),Z3560,Z922⟩⟩,⟨⟨(R u65 Z225 65),Z1260,(R (R Z2539 u97 97) u114 114),Z3883⟩,⟨(R u65 Z446 65),(R Z1526 u32 32),(R Z2933 u58 58),Z4007⟩,⟨Z718,(R u98 Z1942 98),(R u63 Z3266 63),(R Z4145 u120 120)⟩,⟨Z1038,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3637,Z1038⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1293 18),Z2724,Z3909⟩,⟨(R u15 Z524 15),Z1546,(R u124 (R u122 Z3003 122) 124),(R Z4030 u120 120)⟩,⟨(R u15 Z782 15),Z2006,Z3343,(R u15 Z782 15)⟩,⟨Z1076,Z2302,Z3725,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1156,(R Z2379 u109 109),Z3809⟩,⟨(R Z347 u79 79),Z1397,(R (R Z2800 u114 114) u120 120),Z3941⟩,⟨(R u15 Z619 15),(R u107 Z1790 107),(R u127 Z3161 127),Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,Z3489,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z159,(R u96 Z1216 96),Z2459,Z3861⟩,⟨Z403,(R Z1496 u95 95),Z2862,Z3983⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1900 u97 97) u109 109),(R Z3227 u128 128),(R Z4124 u109 109)⟩,⟨(R u115 Z961 115),(R u34 Z2122 34),Z3589,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1267,(R u116 (R u115 Z2624 115) 116),Z3890⟩,⟨(R u65 Z452 65),(R u96 Z1530 96),(R u122 Z2944 122),Z4011⟩,⟨(R u15 Z726 15),(R u98 Z1949 98),Z3317,Z4159⟩,⟨Z1051,(R (R u107 Z2222 107) u123 123),Z3644,Z1051⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1331 82),Z2746,Z3915⟩,⟨(R u107 Z542 107),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u63 Z3031 63),Z4036⟩,⟨Z814,Z2010,Z3380,Z814⟩,⟨(R u82 Z1103 82),Z2332,Z3738,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),Z2345,Z3759⟩,⟨(R u15 Z318 15),Z1356,Z2751,Z3922⟩,⟨(R Z559 u79 79),(R u34 (R u1 Z1666 1) 34),(R u63 Z3127 63),Z4045⟩,⟨(R u96 Z820 96),Z2018,Z3405,(R u96 Z820 96)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1179 u95 95),(R u63 (R u15 Z2392 15) 63),Z3829⟩,⟨Z361,(R Z1469 u31 31),(R u63 Z2814 63),Z3947⟩,⟨Z627,(R u34 Z1810 34),Z3197,Z4093⟩,⟨(R u18 Z898 18),Z2064,Z3524,(R u18 Z898 18)⟩⟩,⟨⟨Z194,Z1239,(R (R Z2484 u108 108) u128 128),Z3875⟩,⟨(R u1 Z421 1),Z1507,(R Z2882 u52 52),Z3993⟩,⟨Z692,(R u34 Z1910 34),(R u63 Z3238 63),(R Z4132 u109 109)⟩,⟨(R u18 Z972 18),(R u122 (R u98 Z2160 98) 122),Z3602,(R u18 Z972 18)⟩⟩,⟨⟨Z261,Z1282,(R u115 Z2639 115),Z3899⟩,⟨Z488,Z1536,Z2955,Z4018⟩,⟨(R (R u15 Z748 15) u31 31),Z1968,Z3327,(R (R u15 Z748 15) u31 31)⟩,⟨Z1063,Z2281,Z3680,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1129,Z2370,Z3764⟩,⟨Z329,(R Z1366 u31 31),Z2756,(R Z3930 u109 109)⟩,⟨Z590,(R u34 Z1724 34),(R u63 Z3137 63),Z4051⟩,⟨(R Z825 u79 79),Z2025,Z3460,(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z126 65),Z1186,(R u127 (R u107 Z2414 107) 127),Z3833⟩,⟨Z378,Z1478,(R u63 Z2826 63),Z3953⟩,⟨(R u15 Z632 15),Z1866,Z3201,(R Z4104 u109 109)⟩,⟨(R u82 Z910 82),(R Z2088 u43 43),Z3542,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1251,(R Z2511 u51 51),Z3880⟩,⟨(R u65 Z440 65),Z1519,Z2912,Z3999⟩,⟨Z701,(R u98 Z1936 98),(R u127 Z3255 127),Z4138⟩,⟨Z1025,(R u107 Z2209 107),Z3632,Z1025⟩⟩,⟨⟨Z283,Z1287,Z2719,Z3904⟩,⟨(R u15 Z513 15),(R u96 Z1541 96),(R u124 (R u122 Z2995 122) 124),Z4025⟩,⟨(R u15 Z778 15),Z1983,Z3337,(R u15 Z778 15)⟩,⟨Z1070,Z2297,Z3688,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1153 u31 31),(R Z2376 u109 109),Z3801⟩,⟨Z336,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2788,(R Z3936 u120 120)⟩,⟨(R (R Z616 u92 92) u108 108),Z1746,(R u127 Z3151 127),Z4057⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z3465,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1198,Z2446,Z3841⟩,⟨Z398,Z1493,(R u127 (R u115 Z2849 115) 127),Z3960⟩,⟨Z638,Z1877,(R u122 Z3220 122),(R Z4110 u120 120)⟩,⟨Z934,(R (R Z2115 u97 97) u109 109),Z3575,Z934⟩⟩,⟨⟨(R u65 Z231 65),Z1262,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R u65 Z447 65),(R u96 Z1527 96),(R Z2934 u58 58),Z4008⟩,⟨Z719,(R u98 Z1943 98),(R u63 Z3267 63),Z4147⟩,⟨Z1039,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3639,Z1039⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2726,Z3910⟩,⟨(R u15 Z529 15),Z1551,(R u124 (R u122 Z3004 122) 124),Z4031⟩,⟨(R u15 Z784 15),Z2007,Z3352,(R u15 Z784 15)⟩,⟨(R u18 Z1077 18),Z2329,Z3729,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1161,(R Z2380 u109 109),Z3816⟩,⟨(R Z348 u79 79),Z1402,(R (R Z2802 u114 114) u120 120),Z3942⟩,⟨(R u15 Z620 15),(R u115 Z1791 115),(R u127 Z3163 127),Z4064⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2058 u100 100) u120 120),Z3493,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u96 Z1222 96),Z2460,Z3866⟩,⟨Z404,(R Z1497 u95 95),Z2873,Z3984⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1903 u97 97) u109 109),(R u63 Z3232 63),(R Z4125 u109 109)⟩,⟨(R u115 Z962 115),(R u34 Z2128 34),Z3591,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1268,(R u116 (R u115 Z2626 115) 116),Z3892⟩,⟨Z460,Z1532,(R u122 Z2945 122),Z4012⟩,⟨(R u15 Z729 15),Z1955,Z3318,Z4161⟩,⟨Z1052,Z2236,Z3651,Z1052⟩⟩,⟨⟨Z310,(R u122 (R u82 Z1332 82) 122),Z2747,Z3917⟩,⟨(R u107 Z547 107),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R (R Z3042 u43 43) u51 51) u60 60),Z4038⟩,⟨(R u96 Z815 96),Z2011,Z3385,(R u96 Z815 96)⟩,⟨(R u82 Z1107 82),Z2333,Z3739,(R u82 Z1107 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
