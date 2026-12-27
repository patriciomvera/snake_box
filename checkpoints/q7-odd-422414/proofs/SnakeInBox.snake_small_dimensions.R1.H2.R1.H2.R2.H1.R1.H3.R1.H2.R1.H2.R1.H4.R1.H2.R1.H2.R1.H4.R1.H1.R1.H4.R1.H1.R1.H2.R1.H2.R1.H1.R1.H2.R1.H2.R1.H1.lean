import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2568373 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (lf 88521357615255) (lf 12685107357) (lf 14967038111)) (node (node (lf 9887797121271134789642) (lf 105563585773596) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1876149) (lf 1663051) (lf 132507057873069)) (node (node (lf 5570256915) (lf 548918) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486540) (lf 53331750363153) (lf 8121032793)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 1089973376418857106) (lf 999917878962176150) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (lf 35736342749209) (lf 12953551024) (lf 1876195)) (node (node (lf 43433863536647) (lf 113260301500446) (lf 43433863536647) (lf 43433863536647)) (lf 3288670217) (lf 1053962173398221003) (lf 1958095)) (node (node (lf 46731190542357) (lf 12483035194) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 63228026200147) (lf 16376365244)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 3825655859) (lf 136903762043093) (lf 3473723))) (node (node (node (lf 9740205152083657170950) (lf 9664118800) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 88521357631633) (lf 1876181) (lf 1908841)) (node (node (lf 113811198697607) (lf 12886237248) (lf 113811198697607) (lf 113811198697607)) (lf 90067113590792198824411146) (lf 14832771277) (lf 1990771)) (node (node (lf 30238650327047) (lf 133053792796736) (lf 30238650327047) (lf 30238650327047)) (lf 97318524526737) (lf 6241853525) (lf 3547567)) (node (lf 8043618171440365453450) (lf 66524816023605) (lf 122610379350227) (lf 3227973))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 1368227) (lf 4899528713) (lf 1630362445917470762)) (node (node (lf 97316511015049) (lf 16643981347) (lf 97316511015049) (lf 97316511015049)) (lf 3288703019) (lf 131405532684431) (lf 16443662549)) (node (node (lf 1253401) (lf 131955220676686) (lf 1253401) (lf 1253401)) (lf 8855234388183685070992) (lf 5973401671) (lf 3391773)) (node (lf 121508719730843) (lf 35738222026805) (lf 53332555816989) (lf 3342675)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (lf 720663361889681550) (lf 12953559213) (lf 1585320401323098192)) (node (node (lf 112711552868493) (lf 10469769244) (lf 112711552868493) (lf 112711552868493)) (lf 30239724199943) (lf 58829174300683) (lf 16175177933)) (node (node (lf 10403094675) (lf 786486) (lf 10403094675) (lf 10403094675)) (lf 1360113478899417126) (lf 114912858316945) (lf 136905641238745)) (node (node (lf 50029859676187) (lf 15704342624) (lf 50029859676187) (lf 50029859676187)) (lf 3557187605) (lf 1777753) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 53330676293663) (lf 106115489988768) (lf 16040927459)) (node (node (lf 113809185431691) (lf 10604027934) (lf 113809185431691) (lf 113809185431691)) (lf 11342766217) (lf 1679437) (lf 1657386792527921232)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 120410953392339) (lf 1958111)) (node (node (lf 120407060603019) (lf 136355548954736) (lf 120407060603019) (lf 120407060603019)) (lf 3691405351) (lf 136903762043033) (lf 3309885))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 106113677910161) (lf 118211393167559) (lf 16175145129)) (node (node (lf 7600842263877932630150) (lf 14362632278) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129204361732267) (lf 14832738445) (lf 134706483716307)) (node (node (lf 87421443301523) (lf 14630469699) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 14832804051) (lf 3457291)) (node (lf 51129237069837) (lf 1531963) (lf 121510733439131) (lf 3162439))) (node (node (node (lf 10403029131) (lf 119856968712216) (lf 10403029131) (lf 10403029131)) (lf 368675) (lf 5973286921) (lf 130307900334251)) (node (node (lf 7674566190327676371080) (lf 11677491246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702989) (lf 8781650092566125297806) (lf 136905641074869)) (node (node (lf 84626873552489231146975240) (lf 14362083414) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 63225878454323) (lf 5839052823) (lf 3408159)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 14832853205) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (lf 999887088878010510) (lf 7084401006900703232156) (lf 1585320401054597152)) (node (node (lf 1171471) (lf 133051376877596) (lf 1171471) (lf 1171471)) (lf 11342766215) (lf 113813212455051) (lf 8855504637150434525356)) (node (node (lf 14161207443) (lf 16107044918) (lf 14161207443) (lf 14161207443)) (lf 97318524477583) (lf 132505178579089) (lf 136905574121688)) (node (node (lf 50029859659795) (lf 15704342629) (lf 50029859659795) (lf 50029859659795)) (lf 93091568025198314593337364) (lf 53332287348761) (lf 3162419))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 35736342732817) (lf 811075) (lf 15637995687)) (node (node (lf 96217938927759) (lf 133051511095326) (lf 96217938927759) (lf 96217938927759)) (lf 15637749897) (lf 6241787981) (lf 1657386792259289136)) (node (node (lf 954862087519273109) (lf 113262583201856) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737416605713) (lf 120410953375891) (lf 3195139)) (node (lf 102815008776331) (lf 35737953558581) (lf 1117012018828214424) (lf 3408193))) (node (node (node (lf 900812294115631238) (lf 128652524994576) (lf 900812294115631238) (lf 900812294115631238)) (lf 106113677861009) (lf 118211393151111) (lf 136905372803273)) (node (node (lf 44531361898509) (lf 1335392) (lf 44531361898509) (lf 44531361898509)) (lf 129205167055019) (lf 44535523139599) (lf 134156727894226)) (node (node (lf 118207768879239) (lf 16241279043) (lf 118207768879239) (lf 118207768879239)) (lf 106114751766673) (lf 16443449557) (lf 3490065)) (node (lf 85835946946058649289785356) (lf 1414162721943142426) (lf 999920078253867210) (lf 3359055))) (node (node (node (lf 11476787339) (lf 131951596797976) (lf 11476787339) (lf 11476787339)) (lf 1384611) (lf 13490512009) (lf 1071986469458690218)) (node (node (lf 7674638256168252833928) (lf 11677728814) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686315) (lf 53331750412365) (lf 991319)) (node (node (lf 119307817394325) (lf 131955757547606) (lf 119307817394325) (lf 119307817394325)) (lf 92487031301390908245950482) (lf 122610110881991) (lf 3522847)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 14832853149) (lf 3539291)))) (node (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (lf 18144022470673) (lf 1441187618913386528) (lf 1089999767986790562)) (node (node (lf 25840603750411) (lf 95668115193886) (lf 25840603750411) (lf 25840603750411)) (lf 3288670247) (lf 129207314800843) (lf 16175194287)) (node (node (lf 7748434236364146507923) (lf 12482797626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1071953480082866318) (lf 1080978823360118928) (lf 16443482301)) (node (node (lf 50031738707979) (lf 16241279077) (lf 50031738707979) (lf 50031738707979)) (lf 12685058197) (lf 66526963769417) (lf 3211577))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 53328528744465) (lf 1745097) (lf 130857454813350)) (node (node (lf 113810124955787) (lf 442403) (lf 113810124955787) (lf 113810124955787)) (lf 58827026571307) (lf 14027432139) (lf 1085498367919587536)) (node (node (lf 30238650343447) (lf 12885729344) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 1089988771796639890) (lf 3350935)) (node (lf 120409073868939) (lf 66524816023607) (lf 12765561280206010400794) (lf 3522881))) (node (node (node (lf 1812062219) (lf 85772107743256) (lf 1812062219) (lf 1812062219)) (lf 319523) (lf 1646665) (lf 1925227)) (node (node (lf 82209907429036952849072140) (lf 16107044899) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913991695816810658) (lf 1504245711217672206) (lf 133605831098546)) (node (node (lf 963857191877664914) (lf 13825212494) (lf 963857191877664914) (lf 963857191877664914)) (lf 132504104607913) (lf 16443416725) (lf 3424537)) (node (lf 121506840682651) (lf 103366643826842) (lf 999919527894007962) (lf 3539279))) (node (node (node (lf 13624500363) (lf 10940022812) (lf 13624500363) (lf 13624500363)) (lf 1482921) (lf 15638143177) (lf 1941613)) (node (node (lf 5570207763) (lf 133052584837166) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 62127843434513) (lf 712759)) (node (node (lf 972865490711134356) (lf 14630559834) (lf 972865490711134356) (lf 972865490711134356)) (lf 837768498751226002) (lf 118211661586583) (lf 3260709)) (node (lf 1288047087694594070) (lf 103916399665309) (lf 14967070935) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (lf 122606352326811) (lf 106115557138589) (lf 14966972575)) (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (lf 1026919682631073954) (lf 50033081294923) (lf 15906726093)) (node (node (lf 5570453523) (lf 13825065014) (lf 5570453523) (lf 5570453523)) (lf 1433647) (lf 62128917192721) (lf 8121032761)) (node (node (lf 17044376608787) (lf 136354072559706) (lf 17044376608787) (lf 17044376608787)) (lf 1482805) (lf 972895731106496662) (lf 3309867))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (lf 53328528793625) (lf 12953551008) (lf 1908965)) (node (node (lf 43433863667727) (lf 117658348077086) (lf 43433863667727) (lf 43433863667727)) (lf 3825541129) (lf 981897982156300426) (lf 1958063)) (node (node (lf 10182981059645284720658) (lf 12483076154) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62125695688749) (lf 63228026216531) (lf 15839494332)) (node (node (lf 102814874558611) (lf 133056611369066) (lf 102814874558611) (lf 102814874558611)) (lf 31339772698647) (lf 119311441764505) (lf 3506491))) (node (node (node (lf 84122371432583) (lf 102264245534736) (lf 84122371432583) (lf 84122371432583)) (lf 106113677910173) (lf 125358554317000) (lf 13282196222757233557544)) (node (node (lf 113811198828687) (lf 13825064995) (lf 113811198828687) (lf 113811198828687)) (lf 90068884478223274941366282) (lf 15906513101) (lf 7718330451)) (node (node (lf 47830836371463) (lf 136352327729216) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849709) (lf 5973385237) (lf 3383707)) (node (lf 8043618172539877081226) (lf 66524816023593) (lf 122610379350219) (lf 3260741))) (node (node (node (lf 5033517067) (lf 105563317338136) (lf 5033517067) (lf 5033517067)) (lf 1400995) (lf 5973352521) (lf 1630362445917274154)) (node (node (lf 97316510998665) (lf 16644333688) (lf 97316510998665) (lf 97316510998665)) (lf 4094009387) (lf 8781650092566125297862) (lf 16443662517)) (node (node (lf 31337759301653) (lf 133054732320846) (lf 31337759301653) (lf 31337759301653)) (lf 8855301943827363070096) (lf 5973401623) (lf 3490077)) (node (lf 103914654638229) (lf 35738222026797) (lf 53332555767837) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (lf 8191075032088930599054) (lf 12953559197) (lf 12986944727638820388896)) (node (node (lf 112711552966797) (lf 15369207836) (lf 112711552966797) (lf 112711552966797)) (lf 10846928731713944436742) (lf 58829979607051) (lf 16175177901)) (node (node (lf 12013707411) (lf 827446) (lf 12013707411) (lf 12013707411)) (lf 1360113478899417102) (lf 132505178595529) (lf 136905574121688)) (node (node (lf 32437539397651) (lf 16107044960) (lf 32437539397651) (lf 32437539397651)) (lf 4094107701) (lf 53332287348821) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3342711) (lf 13355786375) (lf 13355786375)) (lf 18143888220177) (lf 581699) (lf 15638225095)) (node (node (lf 87420906365063) (lf 15369224222) (lf 87420906365063) (lf 87420906365063)) (lf 15637749927) (lf 5436448843) (lf 1657386792527921200)) (node (node (lf 954848893111279762) (lf 133053390143546) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416622097) (lf 133605092925651) (lf 1949918)) (node (node (lf 120409073885339) (lf 136355683172466) (lf 120409073885339) (lf 120409073885339)) (lf 3691405335) (lf 136903762026649) (lf 3326269))) (node (node (node (lf 92919001391241) (lf 119856431841296) (lf 92919001391241) (lf 92919001391241)) (lf 88521223381137) (lf 14430052551) (lf 16712016073)) (node (node (lf 7600842271574581174410) (lf 14630469667) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 102815948431499) (lf 15906480269) (lf 134706483716275)) (node (node (lf 118207768879251) (lf 786499) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783057) (lf 16443416787) (lf 3244301)) (node (lf 51131384569883) (lf 1414163272303001642) (lf 121510733373595) (lf 3211591))) (node (node (node (lf 11476770955) (lf 10201333784) (lf 11476770955) (lf 11476770955)) (lf 434211) (lf 14027399367) (lf 130307900137643)) (node (node (lf 7674638247921714299016) (lf 113261375242286) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009357) (lf 8781650092566125265038) (lf 16443416757)) (node (node (lf 84628054252200188107210772) (lf 14362124374) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 32439284424723) (lf 122610110882003) (lf 3440927)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 121510733455517) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (lf 999886538786652302) (lf 1581121) (lf 1859683)) (node (node (lf 25840603766799) (lf 136349911810076) (lf 25840603766799) (lf 25840603766799)) (lf 11745419399) (lf 129207314784459) (lf 16175194347)) (node (node (lf 12013756563) (lf 16241279030) (lf 12013756563) (lf 12013756563)) (lf 131403519221903) (lf 132505178546321) (lf 16712007896)) (node (node (lf 50029859659787) (lf 15705350250) (lf 50029859659787) (lf 50029859659787)) (lf 12685058227) (lf 66526426882073) (lf 3473717))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 53328528777233) (lf 696393) (lf 16040878279)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 1044931881915957384) (lf 5436448781) (lf 132507057856721)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 62126769446957) (lf 133605092909203) (lf 3260675)) (node (lf 120407194820747) (lf 31339772813337) (lf 1794139) (lf 3440961))) (node (node (node (lf 900812294652502150) (lf 131951059927056) (lf 900812294652502150) (lf 900812294652502150)) (lf 725166411895472272) (lf 13893165191) (lf 136905372803241)) (node (node (lf 44532435656719) (lf 1876131) (lf 44532435656719) (lf 44532435656719)) (lf 129204361715851) (lf 1504246261309063238) (lf 134156727894194)) (node (node (lf 118208171532435) (lf 16643981379) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607917) (lf 14564368533) (lf 3424531)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 999920078253867162) (lf 3408207))) (node (node (node (lf 13624270987) (lf 133051108442136) (lf 13624270987) (lf 13624270987)) (lf 1417379) (lf 14564335817) (lf 1071986469458493610)) (node (node (lf 1204243) (lf 15369355310) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 53331750412361) (lf 991287)) (node (node (lf 119307280490633) (lf 133055269191766) (lf 119307280490633) (lf 119307280490633)) (lf 133603213615283) (lf 119311441649815) (lf 3178789)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 14832803997) (lf 3244381)))) (node (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (lf 35736342749213) (lf 1441187618644951072) (lf 827491)) (node (node (lf 43432789794827) (lf 10603642910) (lf 43432789794827) (lf 43432789794827)) (lf 3825541159) (lf 120410416439435) (lf 1958123)) (node (node (lf 1220629) (lf 113262180548666) (lf 1220629) (lf 1220629)) (lf 1071953480082833550) (lf 1080978823360086160) (lf 15906611389)) (node (node (lf 87421711769747) (lf 16242221170) (lf 87421711769747) (lf 87421711769747)) (lf 16443220149) (lf 53332287234073) (lf 3309881))) (node (node (node (lf 13745036271623) (lf 86871082516496) (lf 13745036271623) (lf 13745036271623)) (lf 53330676293657) (lf 1876169) (lf 127558517047462)) (node (node (lf 113811198697611) (lf 1335350) (lf 113811198697611) (lf 113811198697611)) (lf 32438747488267) (lf 14832738507) (lf 1085498367919587504)) (node (node (lf 47830836387863) (lf 15369502784) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446929) (lf 1089990970819895442) (lf 3449251)) (node (lf 8043492070650799079562) (lf 31339772715033) (lf 1558296054712647706) (lf 3547567))) (node (node (node (lf 2885804043) (lf 86871619387416) (lf 2885804043) (lf 2885804043)) (lf 352291) (lf 5436416071) (lf 59930565173291)) (node (node (lf 82209907429036952849072136) (lf 16107462768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 122609573945487) (lf 16712114419)) (node (node (lf 963853893275631750) (lf 13825253454) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030800529) (lf 9003002018649834406036) (lf 3490073)) (node (lf 86322065875085) (lf 103366643761306) (lf 1810525) (lf 3211601))) (node (node (node (lf 7453250302387237781643) (lf 95667980976156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1876137) (lf 14564270217) (lf 13429720636300764741676)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 62128917192781) (lf 1684412238985347126)) (node (node (lf 972861642219094152) (lf 15369715802) (lf 972861642219094152) (lf 972861642219094152)) (lf 1089973376486105250) (lf 122609976533143) (lf 3309861)) (node (lf 1288047087694594062) (lf 12685107381) (lf 14967070927) (lf 3473761))))) (node (node (node (node (node (lf 286727) (lf 3195235) (lf 286727) (lf 286727)) (lf 122606218076311) (lf 12953559221) (lf 1004422578034032798)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 58829979639883) (lf 15906726061)) (node (node (lf 82814444134824463330082835) (lf 14362001462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941189349415) (lf 101553901283135817486237712) (lf 8120901689)) (node (node (lf 17044376608779) (lf 827488) (lf 17044376608779) (lf 17044376608779)) (lf 3825639475) (lf 999917878962077846) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3506545) (lf 4764917767) (lf 4764917767)) (lf 35736342749201) (lf 106115489988768) (lf 1941733)) (node (node (lf 87420906365067) (lf 119857371365406) (lf 87420906365067) (lf 87420906365067)) (lf 7046897705) (lf 1053955576194228362) (lf 16040714415)) (node (node (lf 86321931657363) (lf 15369453626) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 63228026183699) (lf 134156258083004)) (node (node (lf 120407060603027) (lf 136355146301546) (lf 120407060603027) (lf 120407060603027)) (lf 3825655847) (lf 136903762043081) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 105562780467216) (lf 92919001325703) (lf 92919001325703)) (lf 88521357598865) (lf 1630279) (lf 16712081641)) (node (node (lf 6420178585566483398790) (lf 13825761358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816082665643) (lf 14027432077) (lf 7718330419)) (node (node (lf 47832447049751) (lf 13825065027) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 6241820693) (lf 3227913)) (node (lf 1286173) (lf 66524816023577) (lf 122610379350171) (lf 3293509))) (node (node (node (lf 80396297311661228071944203) (lf 113259898847256) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1466531) (lf 5436416009) (lf 1630361895557480490)) (node (node (lf 97317584773257) (lf 11677384750) (lf 97317584773257) (lf 97317584773257)) (lf 3020251149) (lf 8191291231262545068174) (lf 16712114389)) (node (node (lf 48932092846103) (lf 136353267253326) (lf 48932092846103) (lf 48932092846103)) (lf 1466419) (lf 5839151175) (lf 3522845)) (node (lf 121506840682645) (lf 35738222026781) (lf 53332555702301) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (lf 999887088878043286) (lf 12685058205) (lf 1585320401323098144)) (node (node (lf 918828891648401546) (lf 128653330300956) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218610196615) (lf 120410416455883) (lf 132507057627309)) (node (node (lf 10403111059) (lf 1876022) (lf 10403111059) (lf 10403111059)) (lf 1360113478899384334) (lf 114912858284177) (lf 16712106216)) (node (node (lf 32437539397643) (lf 16241279072) (lf 32437539397643) (lf 32437539397643)) (lf 3825639445) (lf 53332287348809) (lf 3522863))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 35736342732825) (lf 614467) (lf 15638225063)) (node (node (lf 96216999387271) (lf 128653464518686) (lf 96216999387271) (lf 96216999387271)) (lf 11879653513) (lf 6241755211) (lf 13577312604388730732592)) (node (node (lf 954862087250813074) (lf 136351925076026) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446959) (lf 133605361361107) (lf 3162371)) (node (lf 102815008776339) (lf 3691307031) (lf 136903761928345) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 9664462864) (lf 110511187435657) (lf 110511187435657)) (lf 106113677893785) (lf 118210990497927) (lf 16712016041)) (node (node (lf 7600842271574581174406) (lf 14631067738) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129205167038635) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 87421443301511) (lf 15704342595) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607919) (lf 14295916693) (lf 3326221)) (node (lf 51131384569877) (lf 1414163272303001626) (lf 122610245066907) (lf 3293511))) (node (node (node (lf 13624254603) (lf 15369175064) (lf 13624254603) (lf 13624254603)) (lf 368681) (lf 14564270279) (lf 129207851638955)) (node (node (lf 7674638256168252850316) (lf 117659421818926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 8781650092016033906830) (lf 9150688575524852891828)) (node (node (lf 84628054252200188107210760) (lf 15369683030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 63225878470707) (lf 119311441748167) (lf 3473695)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 14832853197) (lf 3473755)))) (node (node (node (node (lf 89070240874630) (lf 3506539) (lf 89070240874630) (lf 89070240874630)) (lf 1318945) (lf 1441187618913452080) (lf 13060808269526108487714)) (node (node (lf 43432789811215) (lf 10603487262) (lf 43432789811215) (lf 43432789811215)) (lf 783718705347707014) (lf 120410282221707) (lf 1974511)) (node (node (lf 14161240211) (lf 16643981366) (lf 14161240211) (lf 14161240211)) (lf 1071953480082866342) (lf 1080978823360118984) (lf 16443613405)) (node (node (lf 50031738740763) (lf 16107044965) (lf 50031738740763) (lf 50031738740763)) (lf 12148170901) (lf 66526963769429) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 53330676293661) (lf 11953940565911115726914) (lf 15235342503)) (node (node (lf 113811198713999) (lf 11677319203) (lf 113811198713999) (lf 113811198713999)) (lf 1400875) (lf 7315628109) (lf 132507057856689)) (node (node (lf 17044108140563) (lf 119859653066816) (lf 17044108140563) (lf 17044108140563)) (lf 62125695672337) (lf 133605361344659) (lf 3293443)) (node (lf 120409073901723) (lf 35737953558569) (lf 51133398212635) (lf 3473729))) (node (node (node (lf 1138699) (lf 133050571571216) (lf 1138699) (lf 1138699)) (lf 864779649745649816) (lf 14430036103) (lf 136904835670185)) (node (node (lf 44533509398541) (lf 15704342563) (lf 44533509398541) (lf 44533509398541)) (lf 129205167022219) (lf 1504246261309063182) (lf 134156727763122)) (node (node (lf 118208171532423) (lf 117661569302606) (lf 118208171532423) (lf 118208171532423)) (lf 132503030833297) (lf 16443482325) (lf 3277077)) (node (lf 85837127663781805736280076) (lf 103916399648923) (lf 999920078253801626) (lf 3457359))) (node (node (node (lf 11476885643) (lf 136349643374616) (lf 11476885643) (lf 11476885643)) (lf 1482915) (lf 15638077641) (lf 1062978719843958954)) (node (node (lf 1543675923) (lf 128654538260526) (lf 1543675923) (lf 1543675923)) (lf 11611234445) (lf 62128917192783) (lf 942167)) (node (node (lf 720660063086346376) (lf 136353804124246) (lf 720660063086346376) (lf 720660063086346376)) (lf 133602810945683) (lf 122609976631495) (lf 3195173)) (node (lf 1302559) (lf 106115557187741) (lf 14832738461) (lf 3318163)))) (node (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 53328528793629) (lf 106115557105825) (lf 860261)) (node (node (lf 25840603750407) (lf 102265185058846) (lf 25840603750407) (lf 25840603750407)) (lf 2751782921) (lf 129206509461643) (lf 16040943823)) (node (node (lf 15944596496403) (lf 117660227125306) (lf 15944596496403) (lf 15944596496403)) (lf 1071952929991475342) (lf 1080978823225868432) (lf 16376496348)) (node (node (lf 87421711769739) (lf 16643981413) (lf 87421711769739) (lf 87421711769739)) (lf 16443154581) (lf 66526963769369) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 10939924496) (lf 40133852274697) (lf 40133852274697)) (lf 53330676293649) (lf 1745101) (lf 130857454583974)) (node (node (lf 96217938911367) (lf 12482723875) (lf 96217938911367) (lf 96217938911367)) (lf 58827831894059) (lf 15906480331) (lf 1085498367919390896)) (node (node (lf 47832447000599) (lf 128655746220096) (lf 47832447000599) (lf 47832447000599)) (lf 91882494649641645356941328) (lf 1089990970954113170) (lf 3482023)) (node (lf 8043618172539944263826) (lf 66524279136281) (lf 1558296054712582170) (lf 3178821))) (node (node (node (lf 5033287691) (lf 10939990040) (lf 5033287691) (lf 5033287691)) (lf 417827) (lf 5973286983) (lf 59930564976683)) (node (node (lf 114908697059469) (lf 16241279011) (lf 114908697059469) (lf 114908697059469)) (lf 8633913990596238000266) (lf 122609439694991) (lf 136905641320661)) (node (node (lf 963857191877664902) (lf 15369617486) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607889) (lf 1761367) (lf 3522841)) (node (lf 121506572230805) (lf 102816283967642) (lf 53332555817045) (lf 3162451))) (node (node (node (lf 15944059559947) (lf 10469425180) (lf 15944059559947) (lf 15944059559947)) (lf 1482925) (lf 15638012041) (lf 16175177963)) (node (node (lf 3422740499) (lf 12482723894) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 53331750395921) (lf 2039929)) (node (node (lf 972865490711134344) (lf 128657491050586) (lf 972865490711134344) (lf 972865490711134344)) (lf 1089970077883973778) (lf 999917878962176198) (lf 3326245)) (node (lf 1288047087694561294) (lf 103916399599773) (lf 14967070879) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3178857) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 122606218076303) (lf 106115557073053) (lf 53332555800657)) (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 50033081278475) (lf 130307900154029)) (node (node (lf 10134659219) (lf 14630469686) (lf 10134659219) (lf 10134659219)) (lf 26941189349391) (lf 132505178595533) (lf 66527500640313)) (node (node (lf 32437673631771) (lf 1876064) (lf 32437673631771) (lf 32437673631771)) (lf 4094074931) (lf 999917328870719638) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (lf 53328528793617) (lf 12953452704) (lf 2007269)) (node (node (lf 96216999387275) (lf 10603986974) (lf 96216999387275) (lf 96216999387275)) (lf 11879653543) (lf 1053962173263995018) (lf 1974385)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 26941189333009) (lf 102158438002440724053245970) (lf 134156258083004)) (node (node (lf 102814874558603) (lf 133057014022256) (lf 102814874558603) (lf 102814874558603)) (lf 3825655831) (lf 119311441666201) (lf 3277117))) (node (node (node (lf 110511187370119) (lf 113259361976336) (lf 110511187370119) (lf 110511187370119)) (lf 106113677910169) (lf 12027664485213765386246) (lf 16175145161)) (node (node (lf 7600770206283894702214) (lf 14362001443) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 96218878664843) (lf 15906611405) (lf 7718199347)) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 97318524493969) (lf 14564368595) (lf 3326217)) (node (lf 33537051025429) (lf 94300641405253634983526424) (lf 121510733439179) (lf 3342661))) (node (node (node (lf 9597722763) (lf 117657945423896) (lf 9597722763) (lf 9597722763)) (lf 1859747) (lf 7047159881) (lf 130307900334283)) (node (node (lf 6493974569610265067656) (lf 105564793733166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 8781587041621250719886) (lf 16712114357)) (node (node (lf 48932092846101) (lf 119861129461846) (lf 48932092846101) (lf 48932092846101)) (lf 32439284441139) (lf 5839151127) (lf 3359007)) (node (lf 121508719763613) (lf 33539064504349) (lf 12839352759550854397980) (lf 3293529)))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (lf 999887088878043278) (lf 12684992669) (lf 1585320401323032608)) (node (node (lf 918828892453732493) (lf 131951865233436) (lf 918828892453732493) (lf 918828892453732493)) (lf 11745435815) (lf 129206509478091) (lf 15906480301)) (node (node (lf 12013723795) (lf 15704342582) (lf 12013723795) (lf 12013723795)) (lf 1360112928808026126) (lf 132505178595473) (lf 16712106200)) (node (node (lf 50031738724379) (lf 16643981408) (lf 50031738724379) (lf 50031738724379)) (lf 4094074901) (lf 66526963769431) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 53328528777241) (lf 680003) (lf 16040927431)) (node (node (lf 113809185431687) (lf 131951999451166) (lf 113809185431687) (lf 113809185431687)) (lf 15637815465) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 954862087519248530) (lf 12885450816) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688721) (lf 133605361377491) (lf 3187075)) (node (lf 120407194820755) (lf 11437233557518980268054) (lf 977398781112287384) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 15369109520) (lf 110512261243017) (lf 110512261243017)) (lf 106113677893777) (lf 14430101703) (lf 15638012073)) (node (node (lf 1187857) (lf 786467) (lf 1187857) (lf 1187857)) (lf 102816082649227) (lf 1695823) (lf 133605898215603)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849681) (lf 14832836821) (lf 3457297)) (node (lf 51131384569869) (lf 1414163272302936090) (lf 122610245001371) (lf 3342663))) (node (node (node (lf 10403045515) (lf 128653061865496) (lf 10403045515) (lf 10403045515)) (lf 10773348927599370633250) (lf 15638012103) (lf 1071986469458690250)) (node (node (lf 7674638256168252850312) (lf 119858445107246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234829) (lf 1712209) (lf 991347)) (node (node (lf 84122774184073) (lf 128657222615126) (lf 84122774184073) (lf 84122774184073)) (lf 63225878437907) (lf 119311441748119) (lf 3490079)) (node (lf 8117414157133615939724) (lf 11658630518499183001628) (lf 121510733389981) (lf 3490139)))) (node (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (lf 18144022470681) (lf 1441187618913452064) (lf 16309379299)) (node (node (lf 43433863553039) (lf 10940039198) (lf 43433863553039) (lf 43433863553039)) (lf 1384489) (lf 129206375243915) (lf 16175194319)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (lf 8781442908838841073806) (lf 941365585509941392) (lf 16443613373)) (node (node (lf 50031738707987) (lf 16108003440) (lf 50031738707987) (lf 50031738707987)) (lf 16443154611) (lf 53332287332377) (lf 3522871))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (lf 35736342700049) (lf 1679561) (lf 130857454813382)) (node (node (lf 96217938911371) (lf 11678277678) (lf 96217938911371) (lf 96217938911371)) (lf 32438747504683) (lf 6241755149) (lf 132506789224625)) (node (node (lf 17044108140551) (lf 12885688384) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 981902380739747986) (lf 3326211)) (node (lf 120409073868947) (lf 35737953558553) (lf 1558296054712647754) (lf 3506497))) (node (node (node (lf 1006739467) (lf 136349106503696) (lf 1006739467) (lf 1006739467)) (lf 864779649745649808) (lf 963883583378350214) (lf 9150666052578913616040)) (node (node (lf 82209907356971112272592904) (lf 15704809578) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 6862972516324592599178) (lf 1504246261309030414) (lf 1099011914909499570)) (node (node (lf 711652314142883974) (lf 119860592590926) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751733905) (lf 14832803989) (lf 3211543)) (node (lf 88521223397525) (lf 103366643826858) (lf 990912328639266970) (lf 3490127))) (node (node (node (lf 13624369291) (lf 86871887822876) (lf 13624369291) (lf 13624369291)) (lf 1417385) (lf 14027399305) (lf 1071985919098699946)) (node (node (lf 1812111379) (lf 131953073193006) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 53331750412305) (lf 942135)) (node (node (lf 7969714099905612644488) (lf 14630518874) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 133603213598867) (lf 122609976631447) (lf 3227941)) (node (lf 17044242358287) (lf 12953559227) (lf 995415378645057692) (lf 3375457)))) (node (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (lf 18144022437905) (lf 106115489988768) (lf 893029)) (node (node (lf 43432789794823) (lf 105563719991326) (lf 43432789794823) (lf 43432789794823)) (lf 3825606697) (lf 129207314768011) (lf 16040943791)) (node (node (lf 29138736029715) (lf 119859250413626) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 1728595) (lf 16376496316)) (node (node (lf 102815008792731) (lf 16644874360) (lf 102815008792731) (lf 102815008792731)) (lf 1098981675319574676) (lf 103972048106303450790821912) (lf 3391803))) (node (node (node (lf 9740205152083120300038) (lf 95667175669776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88521357631641) (lf 1876173) (lf 130857051930790)) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (lf 58827831861259) (lf 13758980237) (lf 1085498367650955440)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783085) (lf 5973385299) (lf 3514795)) (node (lf 8043618172539944263818) (lf 35737953542169) (lf 1558295504352788506) (lf 3195205))) (node (node (node (lf 2885902347) (lf 10200989720) (lf 2885902347) (lf 2885902347)) (lf 811043) (lf 7047028807) (lf 1630362445917470794)) (node (node (lf 88520417992841) (lf 16241680498) (lf 88520417992841) (lf 88520417992841)) (lf 1417261) (lf 122609439662223) (lf 136905641320629)) (node (node (lf 963857191810515078) (lf 128656685744206) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855301943827497320616) (lf 5973401683) (lf 3375389)) (node (lf 121506572230797) (lf 1548349) (lf 53332555817037) (lf 3277139))) (node (node (node (lf 24740957921293) (lf 102265050841116) (lf 24740957921293) (lf 24740957921293)) (lf 1876141) (lf 8560262142083443769480) (lf 132507057873101)) (node (node (lf 5570224147) (lf 12885426230) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 62128917192777) (lf 8121131097)) (node (node (lf 972865490711117960) (lf 131956025983066) (lf 972865490711117960) (lf 972865490711117960)) (lf 8929061900174174208146) (lf 8191327264458147414166) (lf 3162407)) (node (lf 1288046537603203086) (lf 12685107373) (lf 14967038159) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23c24d6c52f0af9 0x19ea4d7c84d065e 0xcec47349b18c3e 0xcb442249b3865e) (w 0x134a4d9c9b3107e 0x11cc22149b589ea 0x26e641a8766936f 0x26f60fc89bb8f5e)) (q (w 0x10624dfc8350f5d 0x167443849c19376 0x7e24e1c9a91316 0x4341ec49c5832a) (w 0x1ee63a087b8938f 0x1dbc20d873f0f6d 0x272e0ca89209393 0x18da4e6c4730b61))) (q (q (w 0x169c22149cf8c2e 0x274e41a878493a3 0x1fda4eac2290c21 0x27660fe89d79372) (w 0x1dea3cec8350f39 0x10d413787c50fea 0x27764df878493b7 0x17424efc2ab0cad)) (q (w 0xb427549e18a5e 0x279625c89b693c7 0x20d440f49e789d6 0x1424286844293d3) (w 0x27b6248844293d7 0x20623b8c7410ee1 0x10d433d87c11052 0x1d463ff87508cf7)))) (q (q (q (w 0xf6a40cc2d10639 0xc2c0c089ef856a 0x1d0c3b3878503f6 0x27ce4e9881e93e3) (w 0x223a4fac32d0835 0x1db24fbc97f0bc2 0x26a24fcc7891046 0x1bc44c749fb8de2)) (q (w 0x140c11c861093fb 0x28060a8858493ff 0x8a4501c19503f5 0x23ec37888ec940b) (w 0x1bc437c8914940f 0x25d437989049413 0x279c2764a0b9412 0x283615e830a93cf))) (q (q (w 0x283e11482251099 0x219c2f0823f1109 0x183c2c7859d12ce 0x1ac2508c2150c22) (w 0x207c20d86110e0e 0x52383c7af0fee 0x1e42509c26506ee 0x9bc1b88773105e)) (q (w 0x88c09c81fc86e3 0xbcc17b871e8f23 0x285e3ce87ae942b 0x7ba50cc67d0d71) (w 0x151c4f24a1b8816 0x287e2d48712943b 0x7f2510c6db0da9 0x842511c4191376))))) (q (q (q (q (w 0x232400a4a25829e 0x227a514c0b7144f 0x1ffc3fe4a2b8816 0x183c517c7b7145b) (w 0x1f52519c4191463 0x1ffc3eb47d59046 0x1e5251ac78b0faf 0x275c307473b8e76)) (q (w 0x1fa641a87e88f2b 0x1cfc3d14a378fee 0x28ee419879e9473 0x28e43f74a3d8ed2) (w 0x233646680149473 0x52460c8c10029 0x22fc00a48d191a2 0x28fe0cd819d117f))) (q (q (w 0x9bc3aa881d0ef1 0x113c27141238246 0x1c8c17d84248eab 0x12342ea4a418812) (w 0x168c4e84a438bda 0x2916517841893a3 0xc343c4c73d0f11 0x1e141864a478f6a)) (q (w 0x3c0de47438e86 0x234c00a41bd837e 0x189c38e41bf8886 0x27a43b347858c4a) (w 0x1ac43a088268ecf 0x2926379890291a7 0x4340af4a4b92ca 0x24cc37c88fe949b)))) (q (q (q (w 0x294637c88a2949f 0x22ec00a4a539136 0x29563a0878c9177 0x109252bc2c70631) (w 0x296e2048a59867e 0x24cc48283b912e9 0x297e2f6844294bb 0x2424482858f1229)) (q (w 0x1cfe39f876e94c3 0x1dbe44f8a33114d 0x9bc3cc88310ee9 0x27f64fe896894c7) (w 0x23264b688c90505 0x1c7a532c7bd0869 0x22ca533c6250c4e 0x22ca534c8a30de2))) (q (q (w 0x1df2535c89b0de6 0x83a39cc26f0e72 0x524106477d816e 0x1c3a537c1ad14db) (w 0x1ac449f4a718db6 0x108417883d694e7 0xfdc1ec4a7587e6 0xf6403a83d694ef)) (q (w 0x29ee4e987f694f3 0xb443394a7d861a 0x250c377894094ff 0x23fc37989429503) (w 0x2a16379898e9507 0xd342104a879212 0x2a2e36d86d29513 0x832546c6170ce1)))))) (q (q (q (q (q (w 0x20d43e84a8f835e 0x135c549c7f71523 0x2a5e41987ea952b 0x1db254cc6db0e15) (w 0x2a7626b8a9b8faa 0x1af254fc64512e1 0x192431e4aa18d12 0x2a740fe4aa3851e)) (q (w 0x138c03980c4954b 0xf9449540c589d6 0x27240fe4aa79122 0x298e53183c69553) (w 0x4ba555c8b70029 0x2ab6084855703ba 0x4ba462c8c50029 0x17bc0f54aaf872a))) (q (q (w 0x22240c489769563 0x188431386d09567 0xc344fc81fc956b 0x17d420781f0956f) (w 0x188c313870c9573 0x11cc23c86be9577 0x11cc25c851c957b 0x208255fc4eb09da)) (q (w 0xbf43394ac18e7a 0x10f428e4ac385e6 0x20d44074ac58872 0x2b1e22984ea906b) (w 0x203a564c32b0835 0x8fc1064acb93d2 0x203a567c14f159b 0x12ec252480f937e)))) (q (q (q (w 0x30c4dfc5d30bb2 0x2b4e3d7841695a3 0x105c56aca170799 0x2b66417872c95af) (w 0x2b6e13780070ee6 0x14256ec553025d 0x277420c4adf88f6 0x1cb400349dd8616)) (q (w 0xd4275472d8e5e 0x2b860d788d08e5f 0x1e1a571c2f105b9 0x1e7e3cf8ae59066) (w 0x2b9e1db83b910e9 0x23ea50bca17079d 0x27ba574c92d057a 0x142c22149ef87be))) (q (q (w 0x1d063a087a495d7 0x19da3d2c0bf0421 0x13b2576c07500ee 0x1cc33b4aef8932) (w 0xee420d4af180e2 0x2bd633e867095e7 0x1ed23e8c9e90fa1 0x15542fb473d8e7a)) (q (w 0x1cf639e882093d3 0x297a410c67d0e39 0x52c2bf4a5f8bd2 0xe5c390457f93a2) (w 0x2be60db85d295ef 0x1c7257dc8231025 0xc6257ec7230736 0xc6257fc2f305f2))))) (q (q (q (q (w 0x10143904b01854e 0x2c161b683cc9607 0x2042583c2bd0cc5 0x152c29c4b099066) (w 0x2c361a3831a9617 0xf7c587c6790e45 0x2c4e32386b89623 0x20424f9c9f30615)) (q (w 0x1554391481195ca 0x1ef441787dc95cb 0x2c561fb87208fbb 0x214a58bc31f0d5d) (w 0xcb458cc8f70656 0x26cc58c4b1b8606 0x2c7615a83dc9633 0x17621dec3bd1285))) (q (q (w 0x113c2764b1f8a5e 0x1a843aa4b218d42 0xcc01b85868eab 0x2c962a784429647) (w 0x84a593c44909c5 0x9f41b14b29835e 0x287650e85849657 0x2cb62a8847b0885)) (q (w 0x110a597c4510b0d 0xaf448b4b3188da 0x2cd62a484429667 0x1c4a59bc3930821) (w 0x27cc3574b398c82 0x1e36469878c93e7 0x3a242ec85d0029 0x294076835700a6)))) (q (q (q (w 0x1c56c87bc91a7 0xf401d87bd886a 0x5ac0b68121023a 0xe4c211403b8456) (w 0xd9c1b58ada807b 0x9c6138801486cf 0x1c3256cc0a5041d 0xfcc1ed4b3b8c82)) (q (w 0x109c17c8422967b 0x2d062a8871c967f 0x2d0e4b3818f1109 0x18325a2c46d08ad) (w 0x140c3084a45948a 0x2d2603b84ec968f 0x16025a5c7ff1049 0x27445004b4d8a5e))) (q (q (w 0x2d3e2aa86d09403 0x2d4634e849909c5 0x2d4e2c3846d0b01 0x2d5647280931081) (w 0x1832546c69b1519 0x2d660fc8b5793ae 0x2d6e2ec84bb0ba5 0x1da25aec13b03f1)) (q (w 0x121c3de4b5f9066 0x11ac31e44878906 0x185c3684b6188ea 0x174403b84a496c7) (w 0x1b343764b658ba6 0xd6435d4b67872e 0x1354549860896d3 0x191435f4b6b89ea))))))) (q (q (q (q (q (q (w 0x18325b7c72916db 0x9342114b718ac6 0x1fae5af87ea96e7 0x2d7e0ca85bd138a) (w 0x2dd624281890b79 0x204e40988230fd9 0x2dde24286650b6e 0xa3c00a82c70505)) (q (w 0xe6c1eb4b798526 0x275c3084b7b872e 0x13dc5bfc1fb16fb 0x61c0fc4b81812a) (w 0x17fc22785869707 0x2c06580831c970b 0x2e1e03b806f09d1 0x16ec5c4ca370c19))) (q (q (w 0x2e36341866e9717 0x83a3fecb4b0ff9 0x2a4c2694b4b8342 0xf7c1ed4b8f8c22) (w 0x2e4e20584229723 0x1aa25cacb7d03f1 0x1b843684b9789ea 0x13cc3084b998c2e)) (q (w 0x2e761ab84269737 0x8225cfc4f511ed 0x2dca5d0c0a50492 0x1f1c21a4ba387ea) (w 0x2e9602181748f8f 0x284a5d3c40b16e5 0x275c0fc4ba985aa 0x1e5e3dd87969757)))) (q (q (q (w 0x2eb62be80350b01 0x2ebe35487fd0c11 0x10825d8c7d10d51 0x16243894bb386b2) (w 0x2ede27a86ae976b 0x110a5dcc5890c19 0x23cc5cc8bbb8d06 0x2efe51b860e977b)) (q (w 0x1c4a5e0c14503f1 0x151c3874bc38c9a 0x2ef434186db0886 0x1f0421a4bc591e6) (w 0x2eee4798bba8f83 0x2f1e31c803708ad 0x14ac5034bc98c6e 0x281e5e28bbd1776))) (q (q (w 0x277e31b89df0c7d 0x1b425ddc6450e15 0x1b6c38e4bbd8db6 0x2f2e0ca83d0978b) (w 0x16f25e6c1810b79 0x1f1421a4bcf832a 0x2f4628886bc8f8b 0x183a5e9c6930e55)) (q (w 0x2545eac4d51526 0x1f763ee843497af 0x1fba54aca950c21 0x6e42ec47ef8ffe) (w 0x156e094855a97b3 0x1caa5edc5e90e39 0x1e42514bdd8d3a 0x1c725efc6710cde))))) (q (q (q (q (w 0x12043374be18bb6 0x2f961fa83d897c7 0x2f9e1e982f305ad 0x1c8a5f4c44f0af9) (w 0x2a3436c807917ce 0x2e6422184bb116e 0x281c30b866f11e6 0x12ec39148b78d36)) (q (w 0x2f9e32286b89733 0x1ca4106806f0421 0x2fb604a81fa97d7 0x106a5f7c44509ad) (w 0x2a740fd4bf1876e 0x42c5574a9d812a 0xdfe132837e955f 0x1bb214ac2610529))) (q (q (w 0x99c30c46ed8c4e 0xdf6132837c8c33 0xb6216bc26305ad 0x98c16e42d984c6) (w 0xb6e13182da85bb 0xdea1c0c2650701 0x9941bc437b84ca 0x1a46312869086f3)) (q (w 0x290a32bc6230cad 0x17e458f4a438bf6 0x1d562ff8754963f 0x2cb258cc4131631) (w 0x98c5714b2d8c4e 0x2d9e3138b6695c7 0x111a161c25b0585 0x187432144478856)))) (q (q (q (w 0x149e21785268c87 0xa2a160c25b0581 0x97c30a428b84b2 0x18560458ab884bf) (w 0xdc255cc5ff165d 0x98c5bc437184ba 0x121e2168486965f 0x1a39ac735000d)) (q (w 0x1cc400347378e6e 0x1e39980068e63 0x412032c74900c9 0x1dcc13741058ea6) (w 0x1d263ba826e8e67 0x9ba3a9c77704dd 0x1dec13747738ef2 0xe463c9839084df))) (q (q (w 0x10d23bac7bf0869 0x20ac37d44358f86 0x1d8641987608df7 0x4123acc82d0eb1) (w 0x208c3a74105905a 0x19641180648e9f 0x1d8a3adc7ff0eb5 0x1eec3ae47638ffe)) (q (w 0x1d963dd87648ebb 0x1f223bbc82f1005 0x20bc3bf4779905e 0x1dfe41888048ef7) (w 0x1d22398c8310e61 0x20c43ba47499062 0x1d1641487448eeb 0x1f023a9c8290ea5)))))) (q (q (q (q (q (w 0x207400347939052 0x1dce40e8772800f 0x1f3221ac81d0869 0x1fd43f347bb8fea) (w 0x1cd63fa87348f7f 0x1d1a3e0c7f50f89 0x1eb43a647478f5a 0x1eae3d687aa8e9b)) (q (w 0x5239bc7ad0e6d 0x9d400a426184c2 0x99e133801484eb 0x52131c2630029) (w 0x9cc00a426584ca 0x1eb644b801484e7 0x523e1c8df0029 0x21e400a47c591b6))) (q (q (w 0x1f3647180148f93 0x523f3c8d70029 0x341414015907a 0x460088282801b) (w 0x97a009c0130505 0x186212fc61b0862 0x152c5b342838c42 0x1fd61138b808c33)) (q (w 0xf323ffca970fa5 0x3413248039476 0x131c35e48058022 0x208e23189da903b) (w 0xb6a414c07505b5 0x20ae1ee83d905e6 0x1aba416c00f022a 0x200c3b4482f8e7a)))) (q (q (q (w 0x20c60c48bc09007 0x1b62419c549169d 0x7ea41ec6d30a96 0x225e26c88799536) (w 0x129a46bc6950e55 0x13ac27188db80e6 0x238e3f585be91bf 0x2d3e39082fd0d21)) (q (w 0x2eea5b3c19f07b1 0x101c2124b798dba 0x2fce56086ae9703 0x14da5fac6130cbd) (w 0x45c29b4bf78222 0x2fee30986d897f3 0x10625fec07105b5 0x34555482f905e))) (q (q (w 0x1b52555c0110026 0x30061b28bff8a3e 0x300e32082850c79 0x1352602c2b516f5) (w 0x2c0e0487990f2 0x25427c8878980f 0xd9428f8bfa9813 0x302e1fb872297f7)) (q (w 0x121a606c4550b0d 0x1fac2dd4c0f8a4a 0x304e4dd84169823 0x305635487d109a5) (w 0x1c8258bc679162d 0x4cc2c24c178802 0x1c7433c86a89833 0x307601782609837))))) (q (q (q (q (w 0x84260fc67d17bd 0x6d42ea4c218156 0x309618f86b09847 0x109c21182f906c1) (w 0xd4c1f98424984f 0x30ae372870e9853 0x1b945a7cb4f0e39 0x30be0c085d4985b)) (q (w 0x1cf43584c318902 0xe6c3914c338836 0x30de1cd86ec986b 0x1c8a61cc0310b0d) (w 0x19ba61bc71d186e 0x19e45fa4c3b8976 0x2aae4798aaa97eb 0x149a61ec2351489))) (q (q (w 0x12142db47dd8fba 0x31060108446987f 0x1602621c09f0f79 0x110a622c601029e) (w 0x1c8c623c5f30bea 0x312e37988e49893 0x147c33784810b6d 0x313645b86170d36)) (q (w 0x156a627c60111ad 0x5f22adc6e10a56 0x31042694c518562 0x12145c74c4189aa) (w 0x2d062a78b4098a7 0x15f262ac23b082d 0x16dc62bc4450a3e 0x102c2124c59936a)))) (q (q (q (w 0x15f4088853a98b7 0x191c31b4c5d8b0a 0xf6262fc44b0d2a 0x147c2dd4c61872e) (w 0x3196225863698c7 0x317a625cc4b11f5 0x11d435d4c678c2e 0x53c2c24c698d7a)) (q (w 0x273e34d89ce98d7 0x110a636c35d0d7d 0x10cc6204c6f8d12 0x1cc43ef87cb0a4e) (w 0x1640108101000e 0x134c26a85bd0b6e 0x18243fb8a910fd2 0x40630b866e800f))) (q (q (w 0x14ac36844338d36 0x1b8c36947df8dc2 0x31ce1e1826e98e3 0x2aaa63ac4bd0949) (w 0x108c213840506ae 0x8cc473883f1482 0x179a41fc215046a 0x422f3c7930fe6)) (q (w 0x1a4c50c47938806 0x286639c880c8fe7 0x183263bc44b0af9 0xb5a63cc417145e) (w 0x112c52f4c7b85e6 0x31fe24084d498fb 0x18e2640c69b0e55 0xf6a641c63f08de)))))))) (q (q (q (q (q (q (q (w 0x6ac1ec4c8587ee 0x32261f28c3c990f 0x185c08084bb17bd 0x322e365871e8203) (w 0xdf2646c4550b09 0xf74647c3db0726 0x324e3ca81f89923 0x325623984790fe5)) (q (w 0x325e37183730da5 0xf6a64cc40103dd 0x327616a8c9b834e 0x14e62ea81150a71) (w 0x20a2416c1171059 0xf6a64fc3d905e2 0x3172650c3f3059a 0x1752651c4390896))) (q (q (w 0x41c0974ca58902 0x7e2083c17d02fe 0x17ac2214c119822 0x55464645eb8bde) (w 0xde01b82948bdf 0x18da653c6890e39 0x239201bc639006e 0x1c3a654c8f90dee)) (q (w 0x2445f74cab8b12 0x19ba5f7c2130b0a 0x19442214cad8cfe 0x16942d084428ca3) (w 0x31963258c64995f 0x32c631b846d1791 0x32ce2d685ab0885 0x26da621c09b1885)))) (q (q (q (w 0x1c4a4dbc54f0982 0x14e42e84cb58c8a 0x1a1456187228a73 0x19043848c1a9587) (w 0x32de373870c9837 0x2e3265cc64b0e25 0xfec3904b8d8926 0x17e43954cbb8dce)) (q (w 0xf6c089837c997b 0x2dba660c3d7197f 0x103c3914cc389de 0x1b943854cc58d0a) (w 0x33263298712998f 0x2aae206840f1555 0x332e651872918c9 0x303a666c68f0e45))) (q (q (w 0x2aac3904c0f8a42 0x333e2ed85e110f6 0x1822668c5710c6d 0x23dc54b84f50ff2) (w 0x31365038645189a 0x11b4658856d116d 0x15b64e786170d36 0xda45bc6df0e1d)) (q (w 0x14d436c4cd39786 0x281c5f08c4c99ab 0x133c2b6858908f2 0x4045e2456d8db6) (w 0x1c2c34d864b140e 0x23c426785b30ada 0x297c5e2456d8db6 0x281e4798a0717c3))))) (q (q (q (q (w 0x31362368479139d 0x313466bc64b0e15 0x1b6c2b688ef140e 0x2e7a2b6cc4b1952) (w 0x22d447480070c8a 0x1c3268cce800f 0x1214360855d0e1a 0x312c36d858911ea)) (q (w 0x15942db40079952 0x1fdc54887e9136a 0x23dc66784f50c12 0x1c822b2c6450c9a) (w 0x159438648b585fa 0x162436d800711da 0x12144788c4b1952 0x183a003c56d11ea))) (q (q (w 0x1fa462c45658ffa 0x19e438f456d9522 0x32a40038a7091d3 0x4e40fc40079896) (w 0x131c25e85d091eb 0x281c2f68bc4940f 0x2e7e29785f9195e 0x2f1427a8679175d)) (q (w 0x11e43228a5f11ee 0x1c342c488f30c82 0x23bc4788c4b0db6 0x1842003cca9000e) (w 0x21ec412883f145a 0x23dc55584f51836 0x1c342c486450c9a 0x1c2ed86db0e42)))) (q (q (q (w 0x1e65488f11896 0x29c241fc4c10885 0x1e6258ca9000e 0x21ee36f83730da9) (w 0x39a477c1b507b5 0x10042fb48f1810a 0x23ce36d8bc50e3e 0x1b4a47bc68b0e3d)) (q (w 0x1082555c6d117f2 0x240ab4baf87e6 0x1a84227863697f3 0x312e3448cb29837) (w 0x1c3a62cc29913b5 0x278c2c24ca98dd2 0x1b9422149e388a2 0x3366342871e999f))) (q (q (w 0x1caa616cc2d0885 0x1c4758cdb8d42 0x337e3fe86ae99bb 0x31722f5c5eb0ba9) (w 0x1c92670c4390892 0x123c6564ce38c32 0xbc14a4cad8d3a 0x339e28f858699cb)) (q (w 0x1ce2674c4390bed 0xf5a675c3330672 0x6040fd4ced87ee 0x33c60a281fc99df) (w 0x2c92679c24f0845 0x190431e4cf58976 0x33e61fb842299ef 0x33ee29a81b70bb1)))))) (q (q (q (q (q (w 0x19143aa84bd0d71 0x138a67ec5070d2e 0x141c5754cff891e 0x142e2858b268a0f) (w 0x110a575c5330b01 0x2c9e33e8c951682 0x113c3aa88db09d5 0x2d0603b820e91b7)) (q (w 0x109264ac39306f1 0x19245b44d018486 0x340e3f581fe96d3 0x2392682c4bb1669) (w 0x8542114d078df2 0x17fc68388ec9a13 0x1e66e800711d6 0x23ae35487fd0c21))) (q (q (w 0x14ea66ec58f0c21 0x4445f44d078a8e 0x342e22785ff0b0a 0x343608a810d1709) (w 0x343e31b847913bd 0x30de21e8689186d 0xa52688c5fb19b5 0x19343864d13854e)) (q (w 0x345e2ff872a9a2b 0x1ac268cc4ef1729 0x140c5a38d1b8ffa 0x31ae4e88c6a9a3b) (w 0xf3a68fca1307b1 0x1b9c3874d219472 0x349609c8b5e9a47 0x2052693c6e30e41)))) (q (q (q (w 0x1c2435c4d298fae 0x1c7a695c6890e3a 0xc7c2104d2d85f6 0x140c66f8b469a5f) (w 0x34c668d861099bf 0x16ea699c0b30421 0x185c4ef4d35831e 0xcc08882609a6f)) (q (w 0x34ee0aa82129a73 0x34f62f0840110f9 0x48a69fc44f1415 0x59c2a1838d01f2) (w 0x74c2dd829f05d2 0x1fa420b841903aa 0x20043fb87b90eca 0x66c45d412387ca))) (q (q (w 0x350615a830a82cf 0x24526a1c2351211 0x11b452f4d45878a 0x183a6a3c5810b0e) (w 0x53c42f4d499002 0x352e48a8a610b3a 0x129a6a6c6170ced 0xc626a7c4ed0a12)) (q (w 0x151c4f34d51856a 0x354e55c84510b0a 0x24220b3c19d02cd 0xb541ee4d558466) (w 0x356624289069aaf 0xf162ce83c518f1 0x1cd263cc59513b5 0x16e26adc1910326))))) (q (q (q (q (w 0x32222dcc60f146e 0xefc20b4d5d8bc2 0x14445504d5f87c2 0xc84192826e9543) (w 0xf6c1c983dc9ac3 0x4c00888ba9ac7 0xf0c39c4d65921a 0x35a60d583da9acf)) (q (w 0x344e01783111a25 0x2e2a6b5c5331709 0x346b24d6d8bc2 0x15442a386d09acb) (w 0x35c6056831a9adf 0xc626b9c6171add 0x2ec2764d758686 0x35e62a385369aef))) (q (q (w 0x35ee18d8ae30639 0x35f62ea81150ba1 0xc6a6bfc40d0e41 0xa3c31c4d81869e) (w 0x361606184ea9b07 0x129a6c3c54717ed 0x28dc2db4d898972 0x6b445d4d8b8c1a)) (q (w 0x12f42514d8d8362 0x13526c7c6770ce2 0x24346b24d919526 0x226c11189089acb) (w 0x2e061a88b809b27 0x108a6cac37707b1 0x100c6b24d978806 0x4240f94d99880e)))) (q (q (q (w 0xbec3914d9b83de 0x2a445d4d9d85f2 0x284c66a4d9f815e 0x1b7c3694cd59176) (w 0x9242134da186e6 0x369614783149b47 0x369e1ed811307ad 0x7ea6d4c2f90d79)) (q (w 0x8cc43b4dab8312 0x36be1ef83ce9b5b 0xdf26d8ca5f0ba5 0x1c641ed4db3872e) (w 0x15f469c85849b6b 0x43c01682649b6f 0x36ee52a830a9b73 0x1e341864dbd856a))) (q (q (w 0x36fe25c85168f1b 0x161c2c0846d1b61 0x2ca60a98b289b83 0x99250bca170831) (w 0x152441f4dc3821e 0xde26e2c5d90baa 0x371e36c86d1072e 0x13aa6c4cd8909d5)) (q (w 0x54c5474a1d943a 0x372629786d8951f 0x14bc36883970db1 0x37361718ada9b97) (w 0x14bc6e583790db1 0x37461678c909b9f 0x374e13182610639 0xa526eac2f70d75))))))) (q (q (q (q (q (q (w 0x375e31b863f0556 0x10623cfc79f079d 0x16126ecc3e50462 0x376e2288ab90a8e) (w 0x1992570c1b315c1 0x1a845634ddd8c26 0x377e2258dd6958f 0x832408c8110cc5)) (q (w 0x54c42e4de182a6 0x113c31f4de390ce 0x377641a8ddc9bcb 0x110a6f3c1b3041d) (w 0x113c6eb4de98896 0x37b626385f69bd7 0x210a6f7c7210e3e 0x2aec4cf4df1865e))) (q (q (w 0x18843118c1a9be7 0x37de1968bf09beb 0x113c5908a1d1709 0x37e6227863c943b) (w 0x18fa57bc39315ed 0x16126fdc02f0062 0x2af42214dfd8896 0x36f66de88009bff)) (q (w 0x38060d085f10ba9 0x56e004800f02b5 0x1c32701c6450c71 0x25f2702ccd30aa2) (w 0x1fc56d4e078ce6 0xf4c1bc407d80fa 0x1c7c25d83930cea 0x19d203fc6830e3a)))) (q (q (q (w 0x1c7438f85c707a6 0x110c23c870c87a7 0x1b4c368811700fe 0x23ca2e3cd6f0db6) (w 0xa04312837907a6 0x45c03f8d6f0b8e 0x1c3c36d86d30da2 0x12f433b407f8db6)) (q (w 0x28c41d43d38ce2 0x24c42345c7812e 0x1ac22e3c5c71142 0x13d4475467589f2) (w 0x13d46c8861091d7 0x227c113884491e7 0x61c4414e09926e 0x259a705c91b1142))) (q (q (w 0x1352706c9070df2 0xcb44984e0f89ea 0x384635486ab09ea 0x227a709c23510ed) (w 0x1e0a70ac9310146 0x2502160c2c10e6a 0x1f0a70bc8550696 0x38664cd8011001a)) (q (w 0x386e1a2833f0019 0x2494008800d117d 0x53405e8210917f 0x387e35183189c3b) (w 0xc52710c7ff09a9 0x44006826304c2 0xc540378c1c9c47 0x4c45f4c1d8632))))) (q (q (q (q (w 0x38962ed8722917f 0xf6a3d2c6030f49 0x38a61658e278362 0x388a715cda71839) (w 0x38ac1ed4e238026 0x388c716c2c51c57 0x152429d4e2f9156 0x443d645c98b92)) (q (w 0x22ac00988ab001a 0x4400988c09c63 0x2302719c93b001a 0xf6271ac1ad0362) (w 0x2f5271bc3dd05e6 0x115a71cc4f7090a 0x185c31f4e3b9906 0x38fe30b86389c7b))) (q (q (w 0x3302720c2451841 0x152429b4e4387fe 0x180439086d51c8b 0x1bb657286ec9c8f) (w 0x1a42023c04702ed 0x1c7c16d84c70d32 0xb6a572ca150e42 0x1c8c17b86910d32)) (q (w 0x2b96572843d0aaa 0x1c7245ac8b50e39 0x10fc22086250bee 0x1a1433844418c4e) (w 0x392e34f82c91c93 0x39361628aff07b5 0x18f431d869b0505 0x13dc28189609c9f)))) (q (q (q (w 0x6c40d688d09ca3 0x167442c4e539242 0x16744344e559126 0x1a8c3954e579306) (w 0x396e34a8abc9cb3 0x397649085e110fd 0x1352712c6791c49 0x19f435d4e5f9522)) (q (w 0x398e24284d29cc3 0x3782732c48509a9 0x6b46f04e678336 0x2f41094de18c02) (w 0x2ca2734c60102aa 0x39a4131853115a2 0xb441678601036a 0x2ca634f8d8e95a3))) (q (q (w 0xf6a734c69b0c79 0x1c41ed4e6b8596 0xf62736c1b1041e 0x1c7a6dcc20f1b72) (w 0x39b46dc4e6f8db6 0x39b60398b1e9b73 0x5d2738c0971081 0x11456ec17d15ba)) (q (w 0xfc42114e73829a 0x39de26386909ceb 0x82273cc2ad02e9 0x2ca273dc1ad0292) (w 0x1a7c40c4b2985a2 0x1c7c73b87209033 0x16045d681569cef 0xa361468d709cfb)))))) (q (q (q (q (q (w 0x29a437a8bc51161 0x1acc28a4e7f9146 0xc6a359c4c308ea 0x3a06394802d0066) (w 0x175241fc555107d 0x102741c49f0352 0x146a00dc4690036 0x145a020c519086e)) (q (w 0x1d41ec4519887a 0x146e1cb839b16f6 0x1ca417b82fb0629 0x3a1e27a860e9d0b) (w 0x3a2618d807105b9 0x3a2e1aa835b1c61 0x35a2746c04d02ed 0xfdc2104d698802))) (q (q (w 0x1a2c1538e309d1f 0x10a2748c6b90d7e 0xd4c6344429854e 0x28ac2148e310d16) (w 0x8cc11e8877113e 0x1bc44514429842a 0x1b6c37a88b09457 0x28ae4518a2b1166)) (q (w 0x111c1c587790e65 0x106c20c82a3003a 0x1f5c3d780db09ae 0xc343c589d30ea2) (w 0x13bc28388a10b8e 0x191c5158e910aba 0x2254455843908b2 0x1a5441d82851152)))) (q (q (q (w 0x19f461a88208faf 0x2c4e34a8b129457 0x1f5c44f4c358d16 0xbe41a988990e3e) (w 0x31a4214831f0686 0x144c41d86950c7a 0x9f461a847508d6 0x1c8a214c68b05be)) (q (w 0xdc23ebc71f107e 0xe3407c83a10d8e 0x105c0e983cd053e 0x1ee43b287411716) (w 0x183c3b788010246 0x22a444a85e1031e 0x3e644f88a7046a 0x1b842e884b90885))) (q (q (w 0x1aea091c5f90a5e 0x22cc3b7c6450d2a 0x3e4452483f8dde 0x1c6473f812301f3) (w 0x22ac3eb83df09de 0x1c7452f80f88247 0x21dc41f88b10246 0x103c17c8409113a)) (q (w 0x13bc3eb83df07fe 0x3e634582df1156 0x1a2c17c86950d79 0x171c71c412381f2) (w 0x1d5411888ad1142 0x20ec44c889f0ce6 0xd0c1a982f114d2 0x12ec35e8be71d16))))) (q (q (q (q (w 0x229c45288770d2a 0x155452f8c470886 0x48c38f87230bb6 0x1a2c13e88ab01f2) (w 0x3e421488a681f3 0x1b9c1fd871e81f3 0x10a637b889a8247 0x194c386483f9162)) (q (w 0x226436d883e9133 0x1be444d4c359c62 0x191465b8c349c73 0x39fe24285bc986b) (w 0x1982745c5130885 0x185c03f4e91857a 0x3a5632686389d27 0x9dc1648657006d))) (q (q (w 0x17e46e04e978d36 0x3a6e7498a6a9d33 0x13a274ec0770385 0x1ca42734e9f8932) (w 0x1a5c35f44e589ca 0x3a8623a865689cf 0x164e2c7859310d5 0x164c43a8591131d)) (q (w 0x25a42ce88668b27 0x1b3408b837e9d47 0x3a8c4ba437f872e 0x102421045938b26) (w 0x1c418a4ea3867e 0x3a9e34f872a9d4b 0x3aa620384031c61 0x3aae022815102f9)))) (q (q (q (w 0x232752cea50635 0x19145354ead8996 0x3ac674d88b09d5f 0x3ace15782ab0635) (w 0x164a47ac21711e9 0x388a75ac5890e26 0x370a75bc621051e 0x370e1ec83db059e)) (q (w 0x14275cc3f50845 0x8f44534ebb88e2 0x1aba507ca0f1076 0x3afe2ed8ebd961e) (w 0x3b061ac83531ac9 0x3b0e48884f51205 0x3592374c6e90885 0x5fa762c35106ae))) (q (q (w 0x28c4814ec7824e 0x3b2e2f8887c9d93 0x28ce1f282351465 0x22ea766ccb31d8d) (w 0x16ba767c149029a 0x3b4e21b8ed1887a 0x17226c3c56f1b0d 0x17e44d645c9822a)) (q (w 0x29fe34f8a7e935b 0x2c825f3c69517cd 0x283c7044b218bfe 0x38062fe8e00941f) (w 0x2da200dc29d0035 0x17fc5f4429d8d2a 0x2f6e3708bda96d3 0x33fa551c6951545))))))))) (q (q (q (q (q (q (q (q (w 0x17f45a54be98d3a 0x142e2ff850a9697 0x2012547c601151d 0x17fc6ed48058026) (w 0x36963518da499ff 0x39826edc14d1c81 0x1a846f24e098d26 0x156e2d1855a9bcb)) (q (w 0x332a4f1c5ff13c5 0x17fc6704ccb8b4a 0x10be21787dc99c3 0x31aa3eec5ff11b5) (w 0x17fc50e48db8c02 0xb0612d82c0943b 0x39ca635c6a11bd5 0xa047664deb84f2))) (q (q (w 0x234e00488d29c83 0x3325f7c60117dd 0x572065c0cb0012 0x2d42066c1590016) (w 0x1a5c28541598bf6 0x142e2f9855a82bb 0x1f722adc5a519c1 0x1a8450e47dd8d42)) (q (w 0x2d460078dd0943b 0x234a6e8c00b1bd5 0x1a6c08048d38492 0xf1611d83c48203) (w 0x354a69bc69b1a6d 0x17f47234d538bfe 0x391e17b86909bd7 0x30e245fc925117d)))) (q (q (q (w 0x10142114c39805a 0x39ce33e89109cc3 0x2f1e4e78617178d 0x1afc35d84c30a2d) (w 0x301e0048c069d9b 0x108276aca2d0c19 0x13dc4414ed7880a 0xbdc16e4ed99072)) (q (w 0x3b7633580791db7 0x3b6e18a8ea51db5 0x145a76fc5fd0e55 0x18945ef4ed19da2) (w 0x1884771c43f1dc3 0x188c31286ba9dcb 0x3ba636d870c9dcf 0x2202629c4f518a5))) (q (q (w 0x320c32b4eeb845e 0x6741074eed8c72 0x3bc620488c89ddf 0xb5a779c8331555) (w 0x3bd6338866f00f2 0x2e4a77bc12113b5 0x28643214ef98486 0x3bee1218d969433)) (q (w 0x3bf642684f912b1 0x3bfe06080bb0f59 0x374a474c8e90d5d 0x386c0088f018026) (w 0x1f3270dc33f068a 0x267c00680110026 0x38ee71d863e9e07 0x16fa782c6f512d1))))) (q (q (q (q (w 0x12143324f07890a 0x20a641483d89e13 0x1aea785c68b0d79 0x204c3324f0d8d16) (w 0x3c3e2428e5e9027 0xf5a788c68b0e45 0x190431d4f1385ee 0x4400982669e2b)) (q (w 0x98278bc621001a 0x13e44b14f198026 0x1dcc3d34f1b90aa 0x3c7e1a284209e3b) (w 0x369c1ed80770375 0x3c8e29786d09e43 0x1cda792c52f1759 0x1cda793c1850306))) (q (q (w 0x6ac2ea4f29826e 0x1a641a783189e57 0x3cbe34d86729e5b 0x16042c3846d1649) (w 0x3cc61ff8e30964b 0x3cce35184550c79 0x3cd6372854f0e1d 0x11ce23a84730e25)) (q (w 0x3072798c3fb1e61 0x3a6c4564f37836e 0x2ee65dc87129e73 0x2cc279dc3fb07b1) (w 0x2cc63228cd31c0a 0x334e03a8079163d 0x378e2ae81551bc5 0x2172523ca470829)))) (q (q (q (w 0x3443680110026 0x15a40fe4e0590da 0x3cfe41686d49e7b 0xa8c234858b13b5) (w 0x275430784b705d6 0x36406d84190836 0x26e43a787af0fee 0x343f342a38eda)) (q (w 0xbae4c980130022 0x98a234c2c51b4d 0x255a4c9c013001a 0x23127a0c5f90bfe) (w 0x25740098011001a 0x12146c8860a918b 0x5c4095460b812e 0x36460c388868257))) (q (q (w 0x28327a1c1fb1406 0x1c32408c2bd1022 0x3d16210871f0d6a 0x3b027a3c645006d) (w 0x1b9c0098e190dee 0x2ecc7a286270db6 0x38625d9c42106a6 0x3c5c4028a8b0dee)) (q (w 0x386637e8df30026 0x35945d984050812 0x3d165d984050812 0xf3415e81871119) (w 0x3d0c3b48a3b0796 0x1c3438b829c9e93 0x2ece7a28bb30ca6 0x210c48d85e10c15)))))) (q (q (q (q (q (w 0x249c43f8921123e 0x256424289768c17 0x36460ca8d909e8b 0xda7a5c6f71ac9) (w 0x1a4c57a4f4d8d2a 0x3d3e1fb871e95eb 0xc0c7a6c6451e99 0x2cd659a8bac9ea3)) (q (w 0x2eb64b986f71209 0x219a7a9c09712c5 0x243a7aac1450272 0x23327abc8fd057a) (w 0x343e488d10bc2 0x23427acc0110026 0x3d6e0088013001a 0x3d76119822f106d))) (q (q (w 0x3d7e0c7819510ed 0x218444e813b1239 0x217c09d89049ec3 0x39944814f559eaa) (w 0x88c4264f63921e 0x27e45014f65843e 0x4400a4f678616 0x3d6e4c38f5a9ed3)) (q (w 0x13527b5ca7b0615 0x3d9a51ac30b146a 0x13dc3054f6d8126 0x21fc42182331236) (w 0xaf41138f6c8c17 0x139e28784e69edf 0x37062fc852f1b81 0x11be23784791359)))) (q (q (q (w 0x33d4419862b1359 0x2d6c58f846f0886 0x3dc629785f90ba6 0x3dce74380a313b1) (w 0xc34184805b1b99 0x3dde0c388f49eeb 0x39227bcc2490849 0xb41064e49859a)) (q (w 0x3df619684189ef7 0x3dfe1db8221082d 0x3e060a5815104c5 0x2ada7c1c0a312b1) (w 0x1b7c4c74f858146 0x3e1e37b86f3131a 0x24226a0c7891a81 0x24c5544f879f0e))) (q (q (w 0x17c43904f898656 0x25ca7c5c967110a 0x1c2a7c6c6f70df2 0x24fa7c7c6270c46) (w 0xd7a4d9cb1b1366 0xd7e07680e9055a 0x160258dc34b0849 0xd442124f91821e)) (q (w 0x3e5669085bc9f27 0x3a7e34e85fb1d3d 0x3e5e17f82fb01d9 0x13bc06980ed1091) (w 0x176c0f740d3842a 0x3db615e8f6c9f33 0x31527cdc0931145 0x6745134f9d8f72))))) (q (q (q (q (w 0x36e41064f9f841e 0x2e6a7d0c19f1b73 0x7c1454b9b8b32 0x1f0200fc3090616) (w 0x2440694fa38b2a 0x3e96641844281a7 0x7a536c19b14d9 0xf4200fc7330ef6)) (q (w 0x2d474f477b856a 0x13d428189551092 0x185c7c64e9f89de 0x3ea629a8af89f4f) (w 0x19ea057c0af158d 0x2ec18c467b896a 0x1cdc3e784469f57 0x3ebe05181fa9f5b))) (q (q (w 0x34e27d8c19d15b1 0x30c43324fb38936 0x30c63ce8835079e 0x3a527dac6450e19) (w 0x1a7c30b8e95851e 0xd241a188c89f6f 0x3eee11489689f73 0x8227dec33b0ce9)) (q (w 0x14da7dfc1490336 0xc627e0c6d9107a 0x10ba7e1c2b5063e 0x2446a84fc588c6) (w 0x1caa6a8c1fb079e 0x100c5b94fc78d32 0x3f2e12684269f93 0x35427e6ce891b49)))) (q (q (q (w 0x23226a8c7710e82 0x3f2c7e48345067e 0xf3c51e81fe9f97 0x3f3e0a0872c83ff) (w 0x144c6598b790885 0x1cb25bccb6f0a22 0xe9c20b4fd1813e 0x1e7439f89c50f5e)) (q (w 0x259c0ca83cd0f46 0x118c3de4fd39146 0x3f561c98a8888c7 0x3f5e206840f1191) (w 0xcec774865312e1 0x24cc20b841914ba 0x1c8c6348c469fb3 0x1bcc4ba4fdb8d16))) (q (q (w 0x3f5c1578ee91fbb 0x3f86093839e9fbf 0xd0c1a488c90dc6 0x1abc712860e9fc7) (w 0x1ed43db8ac1145a 0x1c842638cb29c4b 0x297436d870f1cde 0x3f962818e250836)) (q (w 0xc7c7ef8fe312e2 0x3f8e499890512da 0x1b4a7f3cbc51415 0x1c5c33e8edb1d6e) (w 0x3f727f4c6991fce 0x140c3578679178a 0x2b047f489710676 0x79c7eb8fd90f6a))))))) (q (q (q (q (q (q (w 0x24141ef840d081e 0x1b6c5054fd99266 0x3f727f5c7211fd3 0x2fdc0bd4fdd8db6) (w 0x232475b804f0dae 0x1c5433e8edb073e 0x311c0f28abd18d2 0x3f6c7f585f10be6)) (q (w 0x3f8c7ec896d0d32 0x13e4b4824b1092 0x13c4b8833b1fc9 0x25a44248fe31fb2) (w 0x13e499896d0496 0x25a20f2cc630da9 0x3ba450546d78a06 0x25a25fbcfd7055e))) (q (q (w 0x318e1a788491fc6 0x212456086d70d5d 0x232420d83470f6a 0x1b8c33c82fb14ba) (w 0xc7c39087230db6 0x390446446d79266 0x25d41a08347009a 0x25a47f186f31092)) (q (w 0x25c436b8c470bea 0x24144b68bf718c6 0xaac3418eda97ef 0x318e3878ee91966) (w 0x1c5c3518fd99416 0x2fdc7eb896d1fce 0x12ac2174fdb809e 0x2f3c306860f0a7e)))) (q (q (q (w 0xdac3f888010b76 0x25a40ca8fd31aa2 0x311c4b384590d46 0xf7c7ed85db0be2) (w 0x241448e896d12d6 0x24cc4518bf70d82 0x39bc5054fd3809e 0x1da454b81e49fb7)) (q (w 0xc640488a0303cb 0x1a8c0ca88c9142a 0x1c543518fe11fb2 0x176c2f889671fb6) (w 0x13c5fb8fd31fd6 0x13e451891d12da 0xf3a50ac34f04ad 0x3a7c39b896f057e))) (q (q (w 0x178c4b384ff0f8e 0xafe6ae89d50bca 0x5040bd85891912 0x28b45c18133027e) (w 0x1ebc3db89b90f3a 0xd8c072841912d2 0x9e41cc8a1512e2 0x25ac4a382f90822)) (q (w 0x61c49983e5118e 0xc7c48e88a3110a 0x23241a3825686c7 0x1c8439186e305f6) (w 0x13fc2a187bc97ef 0x291409f814100ae 0x2e0c0fd8e2509f6 0x231c4b5894712d2))))) (q (q (q (q (w 0x74c0ea87af1372 0x10643d88761030e 0x2fdc74fc5db07ca 0x24141b18a1512e2) (w 0x228c02788851266 0x2b7a1b1c31f123a 0xe640bc81750052 0x7540688a32942b)) (q (w 0xf9420c87b10ec2 0x28ac0048ae281a3 0x176c23d8051063a 0x3440bc8175142a) (w 0x2e0c0fd81330122 0x25a420c87af1372 0xc7c48e818707ca 0xd3c42482790732))) (q (q (w 0xafc52240d19146 0x4fc0a081790b12 0x251c4b48b830266 0x26e40c388c712d6) (w 0x1edc51687af0f3a 0x3444b883e50832 0xbe420883990d46 0x13c4428363063e)) (q (w 0x247448289331146 0x16243858a0a81a3 0x2dd215fc9691912 0x1ad415f43638fd6) (w 0x1b8c390871f0bb6 0xc7c1a183491192 0x25c474f86d6857f 0x241418f80d1057e)))) (q (q (q (w 0x228c02788851266 0x18b476d40d1923a 0x282c5458ee90c2e 0x183215fc6a30e3a) (w 0x35444008a0b1956 0x11ee351818707ca 0x1b5236bc6451dd1 0x176c23d47b18b82)) (q (w 0x24cc4b48fe9057e 0x228c027891d110a 0x1b6c5ff404f81a2 0x3f7c7ee872081a3) (w 0x282c7598ee8857f 0x26e40fe80910d46 0xf7c7eb84170f5e 0x7944e2447b9266))) (q (q (w 0x176c2f88967032a 0x247423d8fe90e42 0x24cc43383b71eaa 0x3adc76d41e5920a) (w 0x13c0f288a288f7 0x26e43d78f7e83cb 0x22141f2818711ea 0x2474027886703ca)) (q (w 0x13e4518933120a 0xf32077c04d01dd 0x23220f2c79d0756 0x34d250acfd71a4e) (w 0x19f43b74ae38bc2 0x2ffe048831897ef 0x1a243298cb30e25 0x35460278bac9913)))))) (q (q (q (q (q (w 0x241274fc40d06f1 0xf327e9cbad057e 0x19347744fd9830e 0x1b6c3908fd71fbb) (w 0x2cda7efcbad1416 0x1b6c5e2872105fa 0x35447ef8bad1416 0x1c9c1258eac966f)) (q (w 0x9f41cb81ed03e2 0xdec00781130216 0xbfc756437b8702 0x42c0f681f10496) (w 0xdfc6e3800f0226 0xdec39087230d96 0xdb4027897286f7 0x13e482891d06ca))) (q (q (w 0xdfe0c388031eed 0xe0629f84ab0f79 0x183c09f814100ba 0x280c5e785bb0c1a) (w 0x1cfc3f78a2d138a 0x25a40ca83cd0f46 0x17c4623896708b2 0x231c4b6896b128e)) (q (w 0x2b52393c5db1146 0x15c39647ef830e 0x2e0c0fd813f0282 0x7541748733030e) (w 0xf343d187630e7e 0x106420b83b50762 0x2414463896b128e 0x1fbc0c385db1266)))) (q (q (q (w 0x228c4828727110a 0x50402d838080af 0x16ec306860f027e 0x7e40fd83d1179e) (w 0x26e43ce87e9145a 0xe060ca87af0f6e 0x1741e88a39179d 0x4fc0a0872d00b6)) (q (w 0x16e0ca81f903f6 0x16ec30685210b3d 0x1da44dc8a970fee 0x1efc538897300b6) (w 0xed42d6873304de 0x25ac4a38a5d0772 0x11640b08905118e 0x3ba02ec933032a))) (q (q (w 0x21244b8824b0a26 0x24439983370672 0x25ac4a381fb00b6 0x16e18f8195118e) (w 0xb0c19b84850a09 0x1e0c1378ceb0fb6 0x12ac3e087c70eea 0x183430780630a7e)) (q (w 0x1fdc1e88bcf0b76 0x1da44dc8a3b152e 0xe0402e841b00b6 0x259c22c8969032a) (w 0xf8444285f1188e 0x251c02b83e307ca 0x2414463896d12d6 0x176c45189330606))))) (q (q (q (q (w 0xf8c29f8c5880af 0x12ac2dd83af0c1a 0x1fdc7bf8d5f0836 0xe046498a970e76) (w 0x2d7c3b4876b1372 0x11644b48195138a 0x251c2f88c4712ce 0x176c463896d12d6)) (q (w 0xf941bf405b876e 0x219c7aa805b110a 0x24740278b3700ae 0x13e4518933120a) (w 0x15e1a083471429 0x24cc4518fbb009d 0x16e6318fd6809f 0x3e9c206840f08f5))) (q (q (w 0x2a2c5e287210d46 0x1764828a0b0db6 0xd941b68973057e 0x16a031c905123a) (w 0x1b6c5e2837b0d46 0x3f4c4b68a0b00ba 0x3be09281ec80b7 0x83410781491451)) (q (w 0x241402d8f8c8293 0x1c846d28fd680b7 0x282c1e586db056a 0x1e747e98f8d123a) (w 0x219c1db84170f5e 0x24cc482806300b6 0x18e11e896880b7 0xafe433823b12d1)))) (q (q (q (w 0x18c42480571f19 0x3efc70e8f9e80af 0x17474f837a86db 0x18c42480b11f7e) (w 0x24cc02d8057042a 0x16c15f804f120a 0x15e4828f8d1266 0x52405b819b144d)) (q (w 0x16e11f8e1d06da 0xf7c4828feb1f19 0x1784519405780ae 0x18e11a896880bb) (w 0x3e320a4c6db0e41 0xafe4828a0b0dae 0xdb620b83a10799 0x3a1c40087b90e82))) (q (q (w 0xdfe0a48f8c86f7 0x8d41bd82bf12e1 0x259c5a189690bc2 0x396430185fd12aa) (w 0x247402b888507ca 0x15e0278933120a 0x311c7c6864b1dd1 0xd9406842bf92da)) (q (w 0x2c141e68ae312e6 0x208a068c79d0fd2 0xec42a184b305d2 0x754307860d076a) (w 0x1fdc20b841903a6 0x8d406887af0ebe 0xafc4428b4307ca 0x17f44b389691416)))))))) (q (q (q (q (q (q (q (w 0x13c02b85db1cb2 0x231c4b589471266 0x109a027c905123a 0x3f747c64057848e) (w 0x101420480d19192 0x13c5058905057f 0xba6505890506fe 0x108c47482150ac9)) (q (w 0x212446485030dce 0x25c418f834b067e 0xafc2108f1f1766 0x282c17485db12d2) (w 0x2f9a027c905009e 0xea41e542bf89de 0x2cc21bdc30905d3 0xdfe30b89cf195a))) (q (q (w 0xdee4e9879d06f5 0x1af455e84c70885 0x11ee1d181fc8703 0x12ae4b88a9f09cd) (w 0xc3a273c13f1f9d 0x7fc3d083ad0f12 0x1dbc4b841ff879e 0xc2433c831f065a)) (q (w 0x185c4b782bd0cc2 0x1ebc20a45058c26 0x151c637437b86f6 0x1a545dd876f157a) (w 0xdec18f832d12e2 0x1b547d3896f057a 0x25b41b283a11516 0x3e9c03f44158db6)))) (q (q (q (w 0x12ac6584521920a 0x2a7c42486951776 0xc7c196832b12e2 0x1e2457d83090a0a) (w 0x25bc15e83cb0f42 0x1b6c48284150a42 0x1dbc62588668a0b 0x1ebc4b88c551776)) (q (w 0xdec3ce831f065a 0xe944b782bd0796 0x1b6c28284150a42 0x23b4482891d12da) (w 0x24147c68969009e 0x20521bdc9331416 0x219c748823b1daa 0x185c2c48cb312de))) (q (q (w 0x192c555870b0c26 0x17cc62385f50be2 0x39bc0a486790bb6 0x3e344b4896d0db6) (w 0x282c1f2888507be 0x241448e893306f6 0x2d0a1bdc04f11da 0x82410982430bfa)) (q (w 0x60409981f71146 0x101477841f78122 0x34c30444159a2a 0x28b42c4830f0c1a) (w 0x205c40a870b14aa 0x3a4417d82ff0c96 0x152433c86910886 0x1c8473785db098e))))) (q (q (q (q (w 0x2a2c36a8613082a 0xaf436d8bb312da 0x19e473740d392de 0x1b6c30984151d22) (w 0x10f44198c2c882b 0x297c39045058872 0xde477484050c96 0x1b4428281171556)) (q (w 0xf2c3d08afb082a 0x1b6c5d9896d06ca 0x2474749896f057a 0xba2282c04f11da) (w 0x34c20a88170e82 0x25bc15e85051516 0x25a41bd89051d26 0x282c48e804f11da))) (q (q (w 0x1cd2174c9051f1a 0x228a282c09d0132 0x212413785051b46 0xc7c191832f0652) (w 0x25ac4a3830f0612 0x15965d98971118e 0x9f436bc11706f1 0x10543488a8b0da2)) (q (w 0x39bc0a4896f098e 0x23b448e8e930db6 0x2ecc17483df009e 0x107a20aca0b06f6) (w 0x3de44518f5504a2 0xc2c18f832f1092 0xea406941f783ee 0x1592393cf8d06ca)))) (q (q (q (w 0xebc1bc838b01e6 0x1a4413e879701a6 0x7dc7378149098e 0x1d044b4872707a2) (w 0x2954290896f057a 0x24147c68415102e 0xf7c5058bb312e2 0x13c476837b05d2)) (q (w 0x62c39a40d3923a 0x1dcc3d383ef031a 0x3404451418b84de 0xf9c4428f8b032a) (w 0x34c14482870316 0xb7c17d872707a2 0x205c15e86910e82 0x52420a896f098e))) (q (q (w 0x3e3429086db1cde 0x25ac4a38a0b1766 0x23b4482891d118e 0xdec2098969009e) (w 0x1af2027c2e907be 0x3e92069c67d0d26 0x62e34d86170dc2 0xe020c6cf551145)) (q (w 0x27e418541f78a9e 0xdee30b8e3a85d3 0xe063ba87e30b3d 0xfbe17882fb0ce5) (w 0x1af435f868d0ca1 0x15962888e8a882b 0x2322328c2bd0795 0x3b2346c35b06aa)))))) (q (q (q (q (q (w 0x31cc20d4727810a 0x1dce63487d68ebf 0x38923cbca9f196d 0x11e462347a189ea) (w 0x1e9e5388ee90292 0x39da3dfc5891671 0x1f6e13e86e70726 0x62a3f1c5131625)) (q (w 0x144c35f418b8d06 0x19e45e245138c8e 0x2f0a401c5db0fdf 0x1b9c73b48238b12) (w 0x1f8e3f18c4891d3 0x247632585ad0e25 0x19ca4b9cb090cc9 0x28c5014a1598fe))) (q (q (w 0x28e62428b069453 0x283252ec5db1949 0x7ca3cfc2bd0f3e 0xd7c07482f902e6) (w 0x2c1604b830a95ab 0x2bca583c32b1489 0x27bc1854af38656 0x1ee452a89ef8832)) (q (w 0x27643084b319002 0x2cde1678c9a93b3 0x240a5a1c2f503e1 0x27e41874b5f8bf6) (w 0xbdc1ed49f983fa 0x194c4884c4985fa 0x13dc5af4c4b9aca 0x212a5afc841120e)))) (q (q (q (w 0x316604985c70bf6 0x25f404a85fb12bd 0x316400382d110a2 0x162c27e87c698b3) (w 0xcdc20d458d8b1a 0x2d0c1ed4c63876a 0x18342b38baa9687 0x158c60845679716)) (q (w 0x135a5d5c5670abe 0x1fdc3b88a911e7a 0x15845524c119002 0x2a9660886110ac6) (w 0x17ec5af8903012a 0x2d7e37c88410b66 0x288a608cf1d07d9 0x185c1e94c738126))) (q (q (w 0x326e1d88d6098ff 0x32b637c86f51225 0x354643b85fd110d 0x387622186550e25) (w 0x3a2e17e82f90edd 0x31ca060c0c10639 0x107418c431d8656 0x24c41c4c7387b6)) (q (w 0x36aa74fc83119e2 0x2d54483860d13ae 0x24424ebca6110fa 0x11f40284a618c8a) (w 0x211c27a88529d5b 0x31cc0034e519ca2 0x2442e38c590302 0x316610a8cf11782))))) (q (q (q (q (w 0x31ce5d782f11679 0x7f25acc18916b1 0x1e243b687fb16e2 0x193431e4b718616) (w 0x3bc627e87bc9dab 0x79e0f381d907b1 0x16ba78ec6f91221 0x1c3c386854f08f2)) (q (w 0x194c1ad86be9e7b 0xd0418c4f778a1e 0x226a7d2c2c51f17 0x28bc5084ec99d92) (w 0x2b9c6a2885e9423 0x2b9c1de88629a8b 0x3d5409e885a877b 0x28c0fe4fa78aba))) (q (q (w 0xdfa7e7c13b1f77 0x444c9437f8c8a 0x32ec0a4837c9327 0x3f4e20081a303b2) (w 0xb6c0f886830119 0xdf417b800f024a 0x5ea046c1490e46 0x1b941be8aaf021e)) (q (w 0x348c025870f14e2 0x16245388cac955f 0x3f7e36d8aaa9faf 0x2abe6918aaf1009) (w 0x37b60a48ded1cdd 0x522557cf8f155d 0x1bd430689410bb6 0x24c67889b90fee)))) (q (q (q (w 0x854200824b108a 0x20c42f08b569fc3 0x24d47f088811063 0x2d5e10a889f11fe) (w 0xad42ed832b16e1 0xf6c0a4884116aa 0x854200824b1fa6 0x6242b34b55800e)) (q (w 0x2d542b3c87d0bc2 0x1be46568e0d1136 0x17fc10a8fd716ae 0x2d5630180070bf6) (w 0x2d545abc6f91211 0x2dc632a844296ab 0x264c3418cb31c39 0x1c8417b86e505b6))) (q (q (w 0x29e45338cbb0e46 0x387620081e707ae 0x6ea7f0c04b02f5 0x226a7f1c0130022) (w 0x1be470689090ace 0x8545aa8e1d1fae 0x159e30185fb0bfe 0x1c8a5aac1891755)) (q (w 0x387662384430d12 0x3f961ff83fb1eb5 0x2b247f3c3a50619 0x3fae3dc8a551fd3) (w 0x2b227f6c2a7006d 0x1cfc3d781fd074e 0xad4185878b13a6 0x8544828fd307b6))))))) (q (q (q (q (q (q (w 0x212420080930656 0x23227f7c0070496 0x16ac3268ded07fe 0x3e341b98a711dd2) (w 0x3fc62ff89050bf6 0x3fce0a387310ead 0x180c4518fef1fe1 0x3fbe2ff85671266)) (q (w 0x29c436a8f3f1af1 0x17ec7c685210db6 0x3fbc290c5ff120a 0xfac13745678ace) (w 0x27d420c83c30782 0xd6c4024fef865a 0x163c4184ff586aa 0x26a433e89a49fef))) (q (q (w 0x3c4e1ff8f129ff3 0x262a5acc5e116b1 0x16647784ffb865a 0x183430781930b2a) (w 0x4fc4dc8a2d03f6 0x3e243d787b70282 0x282a778c09315e6 0xf622b3c5ff0ace)) (q (w 0x6ac65d808d811a 0x95c6b485f10802 0x10641ef81489ffb 0x1aac41387b914be) (w 0x1c3453886410b5a 0x3ffe36d86790c4a 0xbdc45a85c507b5 0xcb47ff500187fe)))) (q (q (q (w 0x201438686531e3a 0x85436d83732002 0xbdc65f4f1d8c4a 0xb6c6d34cbf84fa) (w 0x39dc373837d001e 0x45c2eb4fff997e 0x1c6c348837d097a 0x3ffc1ff83fb07aa)) (q (w 0x1a466598aae87ab 0x3c741ea86890d16 0xf5631280070496 0xf5434286830d21) (w 0x1574302824b0c4a 0x2abc55a8cb287ab 0x2f141ff85c10bda 0x92c1ea8cad1cde))) (q (q (w 0x159c2ae86051ffa 0x1a467ee8f1687ab 0x2a2c36a85cd1e76 0xf5a78ecf130db6) (w 0x3c7465648299052 0xf542b3855d0c0a 0x1c8c2e283d89e3b 0x1b6c3d88bc49fff)) (q (w 0x194c1ad86ba8f63 0x264c33850038e52 0x32b2802c7291e2e 0x18141ea8f1d0f62) (w 0x157452785670aba 0xdcc7ee880487ab 0x31246568f1d8c4a 0xffc7378caca00f))))) (q (q (q (q (w 0x2f0c2c48b06a013 0x293c37c88411aca 0x39bc5e283df0bb6 0x183a583c1230aba) (w 0x176c15a900b9ed6 0x32b2806c72307b6 0x1c8039009160e 0x1064357893e960f)) (q (w 0x20043fd87b91582 0x194c72889b30c22 0x264c38785890e1a 0x1c31286790e2e) (w 0x1064539500787be 0x1ee45608e511366 0x20043fd86410ca6 0x176c2c4860d0e1a))) (q (q (w 0x2a2c5e28a711e2e 0x32b400382150db6 0xf741ef83ff200e 0x85458383d91e76) (w 0xf5412282030ace 0x1dcc20a43d596ae 0xf6c47b82f10dca 0x105639483ff1892)) (q (w 0x400a3b9c3ff1e21 0x17143b94a739912 0x16b452f4b07882a 0xb6a644ccbb1a46) (w 0x31242eb80790cd6 0x1c841ec87230c32 0x35a42f884010356 0x2fce5f9876c8c33)))) (q (q (q (w 0xcb427a8e2513e9 0xf561ea8a08a007 0x19ae03c866b18e9 0x5243918b0b0bae) (w 0x17c420081ab0e42 0xcb45db4b0b9ad2 0x1efe3df8610976f 0x1ff65db87fd1d0d)) (q (w 0x31d648186f712c5 0x15660848559025d 0x346e27a8d1b1d0d 0xdf4803c6cb0ced) (w 0x1ca41eb8da71e42 0x40261968d1a9b4f 0x1c72889b32015 0x28c627b8a30a017))) (q (q (w 0x403e447818912fd 0x40467438a2f13e9 0xc32630c3f918c1 0x29543b88ac908f6) (w 0xe0223dc32b0f72 0xee4778501388ba 0xf6c3b88cee9de3 0x402c30782b51002)) (q (w 0x13c463c500b9ca2 0x3ff43024c7987d2 0x1784598860e9ffb 0x17f4101888512ce) (w 0x25c1958ffd047e 0x24cc4aa884909ee 0x1c1ea8567042a 0x3ff636d8bba9663)))))) (q (q (q (q (q (w 0x402a80ac6f712c6 0x405472889611d7e 0x211c195847b104e 0x85445089031262) (w 0x100400386010b8e 0x13dc23d8d489d7f 0x1bdc7fe88549a93 0x304280bcd49202b)) (q (w 0xc341c582e30536 0x295456484190616 0xcac30788010f72 0x242c45c884109ee) (w 0x1c80b900aa033 0x406e1718c10a02f 0x318c20c830b0762 0x20043dc8a551592))) (q (q (w 0x20ec27b832b0c1e 0x406480b88951152 0x225600385c70792 0x60420a8cc91c65) (w 0x183c400877103f6 0x227c422900b09ee 0x1c2e38f8f112a 0x10d437b8998882b)) (q (w 0x150422e859f0fca 0x135c308842d095a 0x11ec3ec880109aa 0x2341ed489589ee) (w 0x2dc450f408d8802 0xf5c41489930d06 0x1b940468fd31e26 0x10542ed87210e46)))) (q (q (q (w 0x95c0e284011d7e 0x16a43008d231f1e 0x2362b382151662 0x215a20ac6f312c9) (w 0x40646a488a98de6 0x1c54181c50792 0x20ec5188af29663 0x2cc444f889b1166)) (q (w 0x28c60038a4b0b8e 0x3fe2598c9790bcd 0x117459884850de6 0x2edc21684ad0a82) (w 0x209c26a84d70c22 0x13dc23d87d91002 0x176c39188a90cf2 0x3d8c5db8e7296e3))) (q (q (w 0x318e33c87d9104e 0xc2c1e183c12035 0x1ee452a8ac90832 0x245427b832b18c6) (w 0x242c45c8841120e 0x2a0c2ed872316e2 0x18645258a3114d6 0x95c2e381c50802)) (q (w 0x28c600383c9042a 0x25d427b8a1115e5 0x24cc4aa89051092 0x23451886010bfa) (w 0x1c1ea8567042a 0x1bdc7fe898c811b 0x262c59c8fbc9423 0x25c23d88271422))))) (q (q (q (q (w 0x8542d4884d12b2 0x242449b80070ace 0x2344b48601114e 0x27c43d74a1187aa) (w 0x28444c78af313e3 0xcac12b88a70802 0x24244268601012e 0x2344b4893712b2)) (q (w 0x1c1ea8567042a 0x29cc58388c8811b 0x3dd2508c96d1912 0x4fc0a083a314aa) (w 0x13d43078f731002 0x7ec33c8bf29463 0x28c42ed81cb0e46 0x38941d883b50832))) (q (q (w 0xcb427a80a32006 0xa142228cf69463 0x2b0418684d70d62 0x1ebc3da89d31522) (w 0xcb451883df0832 0x28c508897109ea 0x241430288a3110a 0x25ac463893312aa)) (q (w 0x3c4a508c729128e 0x29c463a4b07997e 0x369c38f4b718b52 0x3f825f9c685059a) (w 0x6ec4c9814b0212 0x2abc53c83d707b2 0x32262d48d230bf2 0x40242ed8b070e45)))) (q (q (q (w 0x16a450f8a710c82 0x7ec2f08362960f 0x403c4bf89a10146 0x17da67bc88f115e) (w 0x1b946d3c6bd0a22 0x1dcc47b868b06aa 0xd8c6d54e738e52 0x24d449e85e106c7)) (q (w 0x2c1c440889f1c2a 0x32245f98e7319ee 0x16a469185f90882 0x33de59c86b097e7) (w 0xcb420c87b51582 0x1bdc4d34ebf89ea 0x3f8c1ee4f759222 0x1bdc4a04fd39326))) (q (q (w 0x194c7ba8ebf11fe 0x2abc5388fd3143e 0x2dc45f983df07fe 0x17e42d484411a46) (w 0x91412582151422 0xcb47f389f4955f 0x3224739898b17e7 0x1db43c48909130e)) (q (w 0x2acc0fd89b90f5e 0x3fea644c8a70bf2 0xf7c7f2841914e6 0x26e43d789871912) (w 0x229c2fc8ab303f6 0x24dc4ac88a70146 0x92c10a8aaf12d2 0x27c420d4aaf848a)))))))))) (q (q (q (q (q (w 0x17942f187c693e3 0x238451888929913 0x400c1dc8953133a 0x36ac4dc87069463) (w 0x28c4483887d122a 0x28c605184f5065a 0x2e6c3078c790c19 0x1fdc1908325082e)) (q (w 0xee44dc89f10f5e 0x26544d481fb0bc2 0x253c807897f11b2 0x31e6051888f1222) (w 0x1a2c3b985551b4d 0x27a22aac72911ee 0x34c391871f0a22 0x1bcc44945118cfa))) (q (q (w 0x15561aa85549b4f 0xd6c1858c051e05 0x3fe4288871f063e 0x2a5c3c48b75134a) (w 0x17846d587690eda 0x1bcc2aa80a31306 0x30162fc80071b4e 0x1c7c1ad86e31ac9)) (q (w 0x2dd4487867d0a22 0x1bbc3b48913152e 0x21f448a85e11b56 0x31e42aa8c05120e) (w 0x1c2fc80a31462 0x381a288ca8314d6 0x12042da86790cba 0x7ec7078bb71d0e)))) (q (q (q (w 0x26e45488ac1145a 0x1ebc3da87b7056a 0x1ca4196841913ba 0xee460945558146) (w 0x244480789a903f6 0x276e27889da9463 0xe342a1832109e6 0x105c20c860f0c1a)) (q (w 0x1d843d787f703a6 0x36ac14b87691372 0x260c78185e10312 0x254c4ce88e11126) (w 0xc844ed4c058146 0x183c306838d0a86 0x74c20b84191736 0x26e43b087af0fee))) (q (q (w 0x36ac0c482970ed2 0x241c43e8d650bc2 0x1bcc48588b91202 0x2a0c53580a3180a) (w 0x14441ef83ff07f6 0x2a1c1c6c0070bf2 0x9145578a0b1496 0x854003808d0496)) (q (w 0x183a046c3d50ace 0x1dc46d543d58bb6 0x159e0ca8baa8a23 0x23f24edc5fb1c19) (w 0x3db44874aaf8df2 0x32b44208e930656 0x1c4ed8aaf0df2 0x23410a89db809e))))) (q (q (q (q (w 0x180c046804f1c72 0x178437c887c980b 0x17ec5578e0d0ace 0x38e463cc04f16ae) (w 0x8543018c050496 0x2d5a602c08d009e 0x8540fa860516be 0xcac02e4e07809e)) (q (w 0x241c420887d09ee 0x181411f86f91206 0x17f471c405d800e 0x30147038aaf00ba) (w 0x13c5ab808d009e 0x19145dc405d811a 0xa1c39c8c891773 0x248c48c88bd156e))) (q (q (w 0x26845bc89a2850f 0x3a4c5fb89a69c0f 0x3e461a4bf79c0e 0x2fda703c32d115e) (w 0xcb41e786f5057a 0x28ec3d78419063e 0x61c0fd87691372 0x226c43e80a307ca)) (q (w 0x2abc37c890d1206 0x9141258007042a 0x2340278c0500ba 0x212c1dc8f8880bb) (w 0x1745044bf79306 0x176527808d009e 0x298a3ccc799078d 0xc341f483eb0536)))) (w 0x1e2c3db84190836 0x38e655d87a6980b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,1188999232510689289),(15,50180385215554181418736295569766285346),(27,1071984269831028904),(29,3122240455364105195389349438561857214248787978),(30,106115020251296),(32,131955422773392),(35,65289410570967669760229511),(39,14362820694),(43,106114684543129),(45,67103278983292823385874518),(46,8228211732759511834777),(49,963817603619627037),(50,128451098641342737766514699),(62,16616688715103144019930474951534026758),(63,136905507037410),(70,8228112650818930614425),(87,999913480378261639),(96,8781582520427289559175),(98,4827763193918320733557128191672454),(101,927837191354318991),(102,117658348617879),(104,9187442417995203919927),(105,132506923434160),(119,66497856775238581778325651),(124,132502762274846),(128,8966180598542350631118),(130,127242468005662085500534803),(131,65289816489413132611166344),(145,136905036882101),(149,8006841779632104186002),(164,136905506914492),(172,1058466322915647686),(173,117657945956491),(174,1085485721589465289),(179,716158662817660982),(197,9039999101135031664806),(198,963857191877132311),(222,981886983952629915),(223,7822338331537795268742),(242,15237280853301016084503),(243,995398333932773533),(251,72846562308902719162286256),(255,148570638399438489150583685134),(303,23757471843),(304,91819019944070),(305,94018043199622),(306,98416089710726),(307,124804368777350),(311,14905419600110310195234),(312,92918531571846),(313,95117554827398),(314,99515601338502),(321,16242262243),(323,144816906508387913957518587062125448572704166630293167531389796366),(325,1324087979945549830),(326,8781442908838773792903),(330,95668787273862),(334,132506990420137),(337,214768032062890090241803503869556212477074084810858510),(351,136905372827729),(352,163425616307353245215308726278),(353,10994736874783114616842),(363,837765199746654346),(364,1053944579064430763),(365,1053937981860438154),(366,1053944578930204810),(372,1292559484488859662),(373,1053941280395296874),(398,19647258389713345988182033),(431,4868293345967603203088656224075916),(433,264946977058585738679398146062),(435,16616688732438838669006218255830958086),(438,792376528217830102324822147098),(440,282280554095039643588122443794),(444,102266662445202),(445,73451025250231382111993990),(446,133052988022930),(447,616567590700063595069364101294),(448,2434136767347830231678982132613144),(454,2765595972215987819065522396728666317830873120),(456,128150416794022560659816468),(478,1116998270905163831),(482,4464548965583463874585),(489,1071985919098724522),(490,1585388571379499040),(503,1071985917487882413),(522,136353266909239),(532,10604142622),(535,282280555275775397087943393298),(537,133606502392010),(538,14794739153262386675778),(544,15369715868),(547,1468220762355195910),(561,16617155289764583561958757454873444358),(564,846779546028318867),(567,1094502817254269129),(569,16711819465),(573,1072075721095061590671534202894),(579,2028466290842674116885172300431366),(597,75263528409816103434190934),(626,936862535504150670),(627,117570471175457090184601610),(642,122406174417886809864421391),(643,1085492868750647503),(645,1094492921246490777),(648,15975290212992829071374),(649,1085498365570318481),(652,959381633421082768),(653,134702725243019),(656,75263860451215479735173206),(659,12470512451469814947858),(668,73148203431966121018425546),(682,37056652227601894265845969801175105567),(684,1103480875222524053),(685,9187568539678377894089),(690,1085492868750647441),(691,29319845736439718850330655),(694,68625898512183373512982781257176440906),(703,564567761230167837053526679699),(710,1010189298781429888547734175761),(713,136353804386393),(732,240188176272891670371462545434),(739,927828394320977935),(740,133055739748507),(755,247616118703174372530829410332),(757,68916963058801972490772634),(759,999917878961758343),(773,38884340952089902338810253204984905775),(778,923333041904107668),(780,1117013116661907613),(801,1621361843598065704),(808,11585037196439035723823),(811,1117024664621220008),(821,130305953980587),(826,13577312602188029493265),(829,269902968788200383292715319340),(838,8892294512816187121750),(840,1121529913113215148),(857,130307765969102),(875,116010960453811),(884,9187582055974079889589),(886,9150688575525389566132),(893,1837534626315943990),(899,1020099166546597742856454406176),(915,62870636653085369849487502),(918,14351864145614343323654),(919,71939277558301695017074823),(920,14499438098204019736582),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,3449143),(926,3023169),(927,3514655),(928,3547451),(929,1860013037537509390),(930,3252489),(931,3350793),(932,14499591230488700059682),(934,3350797),(935,3481873),(936,3514641),(937,14647165183078376472610),(938,118211460325578),(940,3449113),(941,3514649),(942,3547417),(943,67132504457823135167041255073621753888),(944,3416349),(945,3514653),(946,3547421),(947,3023135),(951,136905372827824),(952,3547423),(953,132505916629165),(954,14499591248083033849922),(955,3187043),(956,3187015),(957,1414224295198343194),(958,8191142586633432547467),(959,3219811),(962,1876188),(964,3481903),(966,34155991687194967395319822),(968,10551974489564368805902),(969,68915893012521213693763723),(970,1292586425543950368),(971,1121513967107047510),(972,118479157797546218477649944),(974,3383611),(975,32340979549718945017839630),(976,97023233508805795570384928),(978,932333094467453063),(979,1121529913180389533),(981,3350845),(982,711649014735487006),(984,9187573053174146883762),(988,3547457),(989,3318087),(990,2028448957264014187361744988487686),(991,12987629281929610264608),(992,14942313105852063088706),(993,1089951383434608754),(994,1080944184179867760),(995,15052993570294320398402),(996,702641815480746012),(998,1116972981198831736),(1000,3023183),(1002,3481935),(1003,1062974870412394684),(1005,1121528264315543731),(1006,8634058129426297249996),(1007,133605831139541),(1009,8892393618397006635153),(1011,1053922586415644778),(1012,3383643),(1013,2842911),(1015,136905506914413),(1017,132506923630800),(1018,3579064710499651502097),(1022,279807093454708262015361998880),(1023,2842959),(1025,136905506005085),(1026,1026919683100868776),(1031,2974017),(1032,32644945066125572801159182),(1033,1562807901146923050),(1036,1058448728514674830),(1038,8892402621749313249456),(1040,134156593750236),(1041,16711491673),(1044,8633923006042299809964),(1045,8633918497494601515146),(1046,1053958323832209555),(1047,34156139261156903793066016),(1048,240187873930778806523334483997),(1049,133605831188693),(1050,3383659),(1054,133605831123122),(1055,16241639454),(1070,684627416971264024),(1084,24181431311140196295327758),(1085,1121529911972421813),(1098,181096861215840918409029130617378101904136015832031246),(1099,23879015370781403396653070),(1100,136905574195369),(1108,136349105971216),(1114,16376365229),(1115,136905506881717),(1117,80273610948662),(1119,837768498281513018),(1120,864771402066083904),(1122,927840490828922958),(1124,963869287847886934),(1126,981864992377716826),(1128,80273610948704),(1129,515043509754858294182025461899),(1131,1974494),(1133,8412683683694915084441),(1135,589330189051624734467613622470),(1137,1292583126337929242),(1140,9187559541273404022956),(1141,34156139369260888915304480),(1143,986391685037899935),(1144,53199119357155448965939336),(1145,34155733468823776722681870),(1146,10551785325185745502233),(1147,134156593365165),(1166,16711753881),(1209,1878059875062857770),(1225,1026919682631098536),(1238,1094495120471548102),(1239,783705507583754289),(1240,1639370194860736556),(1241,8855301942176215605295),(1242,12322934001327489499206),(1243,125359158403281),(1244,3383583),(1245,2629919),(1246,1445673074652561430),(1247,70730351788228314701971594),(1248,1292568831210160160),(1249,1117024659184681049),(1250,10551947470165694996502),(1251,846779546229465235),(1252,1292568830941724704),(1253,837722313356206107),(1254,1117012018828288152),(1255,133606435258566),(1256,1026940026482163865),(1257,3383599),(1258,12986944725439260139551),(1259,337596333789322600181753086538594553954335),(1260,29319698112917294823948302),(1261,41376744876048026454915850629193924639),(1262,19647258394225192691040270),(1263,74962256325244460224544966),(1264,8966117539901095993546),(1265,8781623074816718921863),(1266,1026940026280878283),(1267,589328375662890811123247399054),(1268,1103503419372044444),(1269,1026937277300465809),(1270,8412670174545636294795),(1271,6491118845475226862268143154495502),(1272,3813556014708317592197497857761294),(1273,34156139261147557071765518),(1274,11806425149669892284448),(1275,8855419025868775497821),(1276,14206428078128464511811598),(1277,136355548889175),(1278,16644751456),(1279,12987016787981636935697),(1280,68916963040788673358667911),(1281,10551947470165694996494),(1282,86441775180659589822799886),(1283,1067475172176052429),(1284,2031703),(1285,2031830),(1286,11142315338119512449038),(1287,105563720646689),(1288,186344292805572611513758465918975127216927262577647648),(1289,1094477525801844870),(1290,827015886036822736235708145678),(1291,19647258443765338347929626),(1292,297137347420929252496962289698),(1293,8117436675131752792204),(1294,1026938926433222798),(1295,136904768675993),(1296,136905506832562),(1297,19647258394216945615552526),(1298,8191322730618527359118),(1299,963850593868234838),(1300,86441553765684210439553055),(1301,132506923532469),(1302,3514721),(1303,2892097),(1304,41210936187426277828673976077046243342),(1305,29319845686888028321480733),(1306,24181431311148993462222862),(1307,2892123),(1308,109411771653779054783848495),(1309,3416379),(1310,2580767),(1311,6862904954082770862138),(1312,120959232483488),(1313,120410416455834),(1314,29319845722916825407553568),(1315,19647258430254539801411598),(1316,13825417294),(1317,16644685902),(1318,963857192078991494),(1319,14362869824),(1320,117658347823134),(1321,14362591262),(1322,3547439),(1323,8781442908839042203787),(1324,869298093920985248),(1325,106114617548960),(1326,999919524135018571),(1327,125359158419656),(1328,136904834940982),(1329,2434136757675242939008448914014232),(1330,14315123807345938333762),(1331,1876156),(1332,136353804435486),(1333,16644292638),(1334,8191075032089131950227),(1335,8191196629828960985235),(1336,16712098008),(1337,75264524628597516058960017),(1338,106115422896301),(1339,106115422896282),(1340,103366643826827),(1341,2892079),(1342,1589797059895279630),(1343,1062978718233223343),(1344,136355683762240),(1345,16644571200),(1346,16643784759),(1347,2031712),(1348,132504104698031),(1349,136905506963634),(1350,133606502391978),(1351,986406526632845459),(1352,3383631),(1353,2892111),(1354,29319698112943135964528654),(1355,3416411),(1356,136905507012824),(1357,2744607),(1358,24181431293125797785845777),(1359,1121524414682103894),(1360,1085498365838753937),(1361,132504440135849),(1362,29319661219454985995280398),(1363,8929061886975671803965),(1364,19647110820264355939139598),(1365,9003105606939157643476),(1366,121508115734677),(1367,12482961466),(1368,66196252509633430609363084),(1369,981870487116439579),(1370,16309330130),(1371,14508844000472858901004302),(1372,968389382498336903),(1373,2040037),(1374,1085498366644265136),(1375,594283158134581366046397169806),(1376,3481969),(1377,1071985918696046765),(1378,131955691233424),(1379,999913480378237063),(1380,11806208971939372072977),(1381,3023211),(1382,8191070527389791625366),(1383,8191322730068637335705),(1384,8080642281020750913695),(1385,1855518784631537696),(1386,21924977937335040451526762787863459353353304260748),(1387,19647258443769736931311642),(1388,8191075032088930558091),(1389,2028404384168011861222355525255174),(1390,54407565543407564495143048),(1391,977373487780929670),(1392,986375739971518560),(1393,12765583798204147130397),(1394,8818597626656576594058),(1395,1116976274834137143),(1396,9150422825756194070571),(1397,8966117537701803770003),(1398,1071985919098314891),(1399,71939757236704607076925582),(1400,1071985919098216587),(1401,96718529974000387191210001),(1402,132506923581610),(1403,14765433011),(1404,8191345281055680061587),(1405,3481963),(1406,15839494325),(1407,1071960626908471438),(1408,1071952929991499918),(1409,134155184119989),(1410,11142189231282564972561),(1411,2776735451293265728114680477458744319049850912),(1412,3416427),(1413,75263712908798533414658194),(1414,8781438401940410212494),(1415,14765490285),(1416,14764843069),(1417,132506990543049),(1418,134155184119995),(1419,1657454966879428688),(1420,1080959577744744497),(1421,869298093920878737),(1422,102816283836459),(1423,1094495120404332698),(1424,118211393175694),(1425,999917328870465671),(1426,68916963067816319242567830),(1427,1085496718115152076),(1428,71032730812578761746538634),(1429,8855301946026721869968),(1430,134704738697353),(1431,8412526041763226640530),(1432,539769967974524117407022727196),(1433,7084387452663326171179),(1434,564567761451555793583522513031),(1435,846779546028187787),(1436,16711876713),(1437,16712106089),(1438,869297544030929050),(1439,12953428128),(1440,8191268687422998823051),(1441,66497856896844568011686036),(1442,977398780709625990),(1443,12987016787981636993041),(1444,71939277553793147855814795),(1445,986376289995956366),(1446,8966117539351138853014),(1447,1099010266179010764),(1448,1089973925906169995),(1449,999917328870744214),(1450,29319845736439717038383133),(1451,786519),(1452,29319808829410534100279318),(1453,999919527894032538),(1454,10551929440923711389721),(1455,67405694765991539767509023),(1456,130855911104678),(1457,134156727967954),(1458,70730351792736862400528588),(1459,846779546229530781),(1460,118761685926095),(1461,34155733486843123370377230),(1462,1121528814340014256),(1463,1121528813333381296),(1464,1121514518540918862),(1465,106115489833113),(1466,104576031414278396255133725),(1467,32342381650910976496230442),(1468,616567590700018552472530526353),(1469,134702725243050),(1470,1292586425275514912),(1471,29319698112917294823981070),(1472,869289846577012881),(1473,10551803340134145040406),(1474,118211594543254),(1475,8781650092566124912779),(1476,1562802403186245664),(1477,29319845736440270149648410),(1478,1071985919098839245),(1479,29319698112943136233275424),(1480,102815746965565),(1481,12953321629),(1482,29319698112917294823981078),(1483,13577312604388730871887),(1484,129756131057852),(1485,12987052816778052313120),(1486,106114214789265),(1487,9187573048775831920855),(1488,7121159369465101688971),(1489,106115422724249),(1490,5903647236803349586055),(1491,12953297049),(1492,8966176068551625236614),(1493,29319845736439717038383130),(1494,16242098262),(1495,106115422879917),(1496,1508768004824694864),(1497,16712081601),(1498,16712007769),(1499,111225344855148633803726895),(1500,12987629356696401051680),(1501,136905574195416),(1502,136905506963666),(1503,1562802403186180128),(1504,10551929453568162258970),(1505,16711876777),(1506,136905507045596),(1507,73451025250241278253842632),(1508,8781695138458473447624),(1509,11584965138294637936671),(1510,1558330689396105290),(1511,12765561280205473407007),(1512,8892402629995448893585),(1513,16175161566),(1514,29319845686895725909377038),(1515,240188175867049786649616834577),(1516,8191340772507713495179),(1517,133606502260949),(1518,15772401871),(1519,71939794188743398680805580),(1520,9187573053174482428104),(1521,1071986469458690123),(1522,869297544366366874),(1523,136905372827856),(1524,8670969628123868012742),(1525,1076448282543308939),(1526,10551893412126692425745),(1527,827009236169709322316370542671),(1528,11806208971389683367961),(1529,792372903211281205311991709710),(1530,1630433372470599754),(1531,41210489791179922667625741099267776534),(1532,711652314142883979),(1533,133597307232307),(1534,1053937981860438159),(1535,1071953480082866191),(1536,134156726722611),(1537,130855172120615),(1538,4772522824638343840398824986836989585221943310),(1539,981886983818403975),(1540,34155069322960886986653713),(1541,129757137608891),(1542,999917328870326407),(1543,2332724719933924086383570313297926),(1544,247606446115881701997610811420),(1545,1292568831210225696),(1546,34156139369251542462447686),(1547,134155184070813),(1548,999917878962077719),(1549,127558517186767),(1550,8781442908838840983698),(1551,72846562340430665400041676),(1552,8191075032088662122631),(1553,8191345281055143190687),(1554,1657421977235554384),(1555,8855306445777454497936),(1556,1085473625619144864),(1557,16711876821),(1558,75264487762133718606119112),(1559,999920078253801499),(1560,8377184878184582828580199610146858),(1561,34155991687204313848217632),(1562,1121528809910419486),(1563,1117025764669882573),(1564,999917328870269063),(1565,8781713157805590683853),(1566,29319845722916825407553565),(1567,12765628834750780817487),(1568,100957333602311148436799560),(1569,16617053865335653605904364094353457167),(1570,972895731106177177),(1571,125359158263965),(1572,130304678666394),(1573,9187527986388124172342),(1574,133606435135689),(1575,16174997663),(1576,8597155608787634299030),(1577,279806791223248859707182989344),(1578,11806353092076122865689),(1579,999917878961135687),(1580,214032350081307587677236198382752647001565088939696159),(1581,106114684551325),(1582,73148203422957272563351750),(1583,132506319511753),(1584,1103484725190959258),(1585,588047312597173359223325799137436036882446),(1586,1121527164267323593),(1587,1094507216374522057),(1588,1085498367919333552),(1589,1017931727178678406),(1590,8892402627796627103889),(1591,1085497817626738888),(1592,133605830860978),(1593,106115422855322),(1594,16242032718),(1595,999917878962176201),(1596,67405510582326512094281759),(1597,851282595832750218),(1598,1026942225773945031),(1599,1094505567106998442),(1600,1925342),(1601,130857051955366),(1602,106115422830746),(1603,986391685037965469),(1604,123314123386407213708361757),(1605,1094504467058360499),(1606,999917878961684615),(1607,8929066403223441719442),(1608,1089973925570625682),(1609,29319845686869884500394006),(1610,103916332540050),(1611,133605830910133),(1612,8117409653533988569228),(1613,1000285777286411092848720338978),(1614,1058449279075721355),(1615,70729097265498520244568235),(1616,1058452027854921882),(1617,8929224050653963935945),(1618,999920078253408331),(1619,134156593627341),(1620,136903694917813),(1621,16712106073),(1622,1982551),(1623,1121521666105204940),(1624,8781695138458674839758),(1625,1121521666105114777),(1626,16712081624),(1627,16712007861),(1628,16711876809),(1629,136903963140277),(1630,15973703895),(1631,8929291588153753624749),(1632,1089974476467503274),(1633,1121528813333119057),(1634,129207381631133),(1635,136904768684245),(1636,136905372663977),(1637,9187568544076625797321),(1638,120960037912749),(1639,1121531012692148424),(1640,8781695138459077517527),(1641,1094495120404078731),(1642,73450582456301171074187318),(1643,136905573990601),(1644,134156190711981),(1645,1818831),(1646,12987052816778589241376),(1647,34156139337730741036646417),(1648,8929206035155875651785),(1649,9150648031032437604531),(1650,95668787273871),(1651,999917328065019987),(1652,995415378108162204),(1653,123616834470152191827386402),(1654,106115422896298),(1655,1288114707726852110),(1656,10551929453568162258958),(1657,106115489833105),(1658,1026942225639629000),(1659,13577925153312284999728),(1660,12953542816),(1661,8966117539350199099539),(1662,1121528812796502221),(1663,968391031765778567),(1664,869298093987979421),(1665,1562766114872803342),(1666,1026942225236975816),(1667,1089990971155439762),(1668,12953550881),(1669,118761685901459),(1670,118211392790675),(1671,74962256325244460224684230),(1672,1794255),(1673,11879637135),(1674,16712106153),(1675,15973671119),(1676,63169953139549035506647062),(1677,34155991763780352463994912),(1678,34155991763778151360233489),(1679,8965964399367460831366),(1680,1562782060006162458),(1681,16711876789),(1682,227808473021290068920909422617),(1683,133605428265141),(1684,2974031),(1685,75264524673631866286899405),(1686,134153036505261),(1687,12953550897),(1688,34155991763778153507848224),(1689,8191286701821508370577),(1690,12765561280206010277917),(1691,74962367014719950161510598),(1692,116009685147786),(1693,8191322730068435910791),(1694,6973711486325084610614),(1695,16644694215),(1696,1914123853098246158),(1697,35737752051741),(1698,136349642924089),(1699,68916963067818518601416854),(1700,16118755626189814193650019795971743758),(1701,9150301215920327696438),(1702,1094505567106973866),(1703,39549279508159773321316679840215187594),(1704,1004388484850630684),(1705,71939498950755776856178823),(1706,29689028780049),(1707,1058448728715903115),(1708,981843547941068854),(1709,122407096840658888262115334),(1710,29319808829428677921341469),(1711,11806208973589042167833),(1712,122105197422654854925770786),(1713,102816485294234),(1714,98967590600758),(1715,1012671525831125987457279295522),(1716,120409073991837),(1717,1094492920843780243),(1718,29319808829438021958082586),(1719,133605831155925),(1720,8781442908838572466311),(1721,133606435135701),(1722,8892402596458196713614),(1723,71939277553795349765021835),(1724,981904030141407378),(1725,71939720181062681064751242),(1726,999920078253801619),(1727,134155184021661),(1728,8892402596457726746766),(1729,1071984269831037097),(1730,71939277558301698171461791),(1731,119861331779735),(1732,4827792908710909820252891741536394),(1733,29319845736440270149992480),(1734,842260551895662646),(1735,71939757254718455763255434),(1736,981870484633411611),(1737,86865042743321),(1738,1094478076094660755),(1739,106115020095645),(1740,869298643206905910),(1741,8117414157133615882380),(1742,14765400237),(1743,932325396946477110),(1744,1121529913046163637),(1745,106114684543121),(1746,96768768688297),(1747,136349911277596),(1748,8892402629995650326701),(1749,10551947455322220896270),(1750,5829873742162616893457),(1751,1414234190802927642),(1752,8412715217139449528474),(1753,134706416214162),(1754,1103503417291391130),(1755,8191327264457341853834),(1756,8191201148272062488730),(1757,1950085030084952078),(1758,1589864679927570446),(1759,941365585442832528),(1760,8966144560948835467414),(1761,6936818041062713122950),(1762,68916963058805820916039834),(1763,1094498968359354514),(1764,1094498968963571890),(1765,1094498968963571893),(1766,16616688737389691836617105506075492358),(1767,8966135553749580988562),(1768,6235720160275852370055),(1769,8781438389294415822982),(1770,8892402627794479456427),(1771,1071980969417097350),(1772,11806208973588706598929),(1773,999886538719502471),(1774,1860111447855022122),(1775,8781668110812522594438),(1776,968376734960574611),(1777,7932816107608877383704),(1778,124259244040358),(1779,8191340745017036750987),(1780,1026938926769209543),(1781,73753441118518285442474130),(1782,9187573043277803782300),(1783,1098998170074448028),(1784,6862837375892594237487),(1785,1876088),(1786,15369691343),(1787,96718234826095207838384153),(1788,1071984269093101734),(1789,130857051480199),(1790,999917878962102422),(1791,72846562308900519803453616),(1792,120410080534685),(1793,1121528814340161702),(1794,810742502202212376),(1795,9187190153185897865246),(1796,132506923630768),(1797,7600896314770914394139),(1798,14631485530),(1799,12322934001327489499150),(1800,911186135677808726171221499951),(1801,5829873742164764401694),(1802,7600923336362504347663),(1803,8929021365024385925136),(1804,1121495274805854263),(1805,71939498851661743459262606),(1806,8892357580804700209309),(1807,96768768688270),(1808,1562793056464879630),(1809,71939498793112749145948328),(1810,97023233508805795637493792),(1811,846779545692659851),(1812,846779545893986443),(1813,8781496958631842013354),(1814,8781496958631842013357),(1815,4827679007647792551463010193096734),(1816,810742502202261534),(1817,864790096045736000),(1818,7084391984856363483200),(1819,102816283992218),(1820,136905506652317),(1821,8781668110263102259334),(1822,1094505567106941094),(1823,1094505567107219622),(1824,75263159357832243644145800),(1825,1089973926241869994),(1826,995415378779332754),(1827,1080994218401956011),(1828,1071985919098577069),(1829,129207784300717),(1830,8781492448434943377550),(1831,133056477839526),(1832,1080977169931051089),(1833,716157561896435770),(1834,9150287705671201398812),(1835,9150566928848098377817),(1836,1818799),(1837,132505715417264),(1838,837755298839748666),(1839,1860030631871332366),(1840,12953493664),(1841,12322906976431257542726),(1842,12322906976431257542670),(1843,8191322730618527391891),(1844,129208187142310),(1845,846779545893945483),(1846,8966104026349072146571),(1847,136905507045564),(1848,648561780674912271),(1850,106115422920864),(1851,1099010266178748588),(1852,6530908598401405993108),(1853,6899802946929194852494),(1854,67103352950441140932509842),(1855,12765628834750780792858),(1856,1004399485672153223),(1857,8670969634721742692491),(1858,1067475718978773158),(1859,12987016787981905813536),(1860,589330187723269991831885406374),(1861,136905372442797),(1862,65289410570967669760229521),(1863,12953542832),(1864,13355929156955920621615),(1865,16712098027),(1866,1121527164266995881),(1867,74962256311732560085754027),(1868,8412701704141543784598),(1869,133606434652190),(1870,8043694749126906568850),(1871,5801155427461321985286155127750687),(1872,1117024664621293736),(1873,12953444525),(1874,1071953480082833547),(1875,15772401839),(1876,7121294485151041167390),(1877,7969961806681882173575),(1878,1049431081818857606),(1879,132506788806686),(1880,129203220398110),(1881,1071984816164249742),(1882,127557711364185),(1883,71939461899624601726845095),(1884,106115422748829),(1885,896308694488260742),(1886,13577794533529928466480),(1888,1085473625149415478),(1889,1080977166776803382),(1890,869293696008462390),(1891,7969808679346547925128),(1892,927828388281180175),(1893,121510732152860),(1894,72846562326908870193447056),(1895,716156463526002742),(1896,65592121861922765657014416),(1897,119311374590104),(1898,1121527162387898534),(1899,12953493680),(1900,7600761199081552486428),(1901,71939831077705953421156518),(1902,130305752514731),(1903,15973703839),(1904,71939757268233653497479372),(1905,8781708650907428405454),(1906,1071985919300157646),(1907,132507124932784),(1908,16712098024),(1909,7084252339176946802713),(1910,9150666055327558205606),(1911,8191075032089131860107),(1912,11053721301619726183210795354219865268137601785873),(1913,9003105606939359002838),(1914,71939794188743396533059756),(1915,136125575894832257351907518491613175422997),(1916,12953313437),(1917,106115020087453),(1918,927820695659610193),(1919,7637740263321761865758),(1920,4827778040735130712100415426609286),(1921,1116991675178483832),(1922,14362239072),(1923,12765628834200420999194),(1924,13355924648408021327914),(1925,1085498366040080557),(1926,1085498367650693293),(1927,15237492540077366697998),(1928,132505916637357),(1929,130304678707373),(1930,124258102853737),(1931,124806650757288),(1932,68915413320611904489603206),(1933,8929151952371149840465),(1934,9187573053721486450860),(1935,106115489980585),(1936,65893947393870761792094364),(1937,1099011914909573335),(1938,8966117539351138852999),(1939,123615100178952994481725446),(1940,1012654900665982928595003260938),(1941,8191345281055143190685),(1942,1085463728873414798),(1943,129758144315562),(1944,851283145185804318),(1945,1044953322795352199),(1946,16711917781),(1947,71939166783244619765596315),(1948,133601266843678),(1949,102816485359770),(1950,1121530462466654360),(1951,73753441168057331587858579),(1952,122609975640142),(1953,86446239585456102966550542),(1954,981897975645864011),(1955,9187564047074604728488),(1956,38884340828257813667862648739894386702),(1957,98967590600819),(1958,1121528813534429352),(1959,134156257861819),(1960,1121528813534380079),(1961,8929151935873978343439),(1962,117657944973335),(1963,1053944571010342955),(1964,68916815309192502525001821),(1965,98967590600800),(1966,684626314707345437),(1967,711654509138894875),(1968,7896044219949998620695),(1969,100953939941839588544659470),(1970,79167052046361),(1971,225322920576877649162462814222),(1972,564555065922452710034360025104),(1973,1589797059895312398),(1974,264946673646399610962649014289),(1975,264948488215770193770485899281),(1976,8966167083895043580058),(1977,279803768724178316658479456278),(1979,9187564047073329619089),(1980,869298093987979409),(1981,8191075032088930541703),(1982,11806425149670160719904),(1983,11806208974138932191257),(1984,968367938397724810),(1985,927794302950825999),(1986,23878056036510077672480790),(1987,16443154528),(1988,19647110815760756311769105),(1989,8781438404139701903502),(1990,16242098231),(1991,16711983320),(1992,8191327264458147258515),(1993,869298093786661009),(1994,27808651491857247890653210),(1995,8744693534779314937998),(1996,6936696433977169379421),(1997,7895918079570966880271),(1998,15975317252734481530905),(1999,4503224818710384533219968612876374),(2000,8191201148272062488733),(2001,1002768005516987078039959044162),(2002,8781492448434943303822),(2003,711652309847171095),(2004,8966117539901095764115),(2005,8781582520977380950155),(2006,212947450041573385342862573574),(2007,10551893420373096783898),(2008,8191075032089131884683),(2009,8080624277619236724887),(2010,16712106225),(2011,1121529913650045097),(2012,8892294512816187367510),(2013,10551893420373096783894),(2014,13577312602188029632529),(2015,5903674262249740066958),(2016,8966135553199758000274),(2017,1071952928111468587),(2018,2312442309725920209139147519655954),(2019,16175055023),(2020,106115020071065),(2021,7896075754493575372886),(2022,589330187723269991831885389990),(2023,86441406191725022686732313),(2024,963141229284086599958348816394),(2025,4624929188013632979045581614989468),(2026,1085473625216540847),(2027,16710836311),(2028,11584825526706189361181),(2029,133606502219964),(2030,16712097961),(2031,9187573047676253159636),(2034,103916399558752),(2036,6491118808599336832133614406869006),(2037,1072075721095066102517565890574),(2038,8781695138455990157479),(2039,67132504457827065467285634022837059613),(2040,616561544816357210539087306838),(2041,1744450650320982378149293051691014),(2042,8892357563211104788625),(2043,299610809315886946104511815709),(2047,8707867625916953223346),(2048,9003078583692192866477),(2049,465499610504731267044357824544),(2050,71335294353921087464898728),(2051,74055672641001777280737450),(2054,39216039431696626680518061058286682126),(2055,8855419025868774957083),(2056,279803768724178326555694850080),(2057,2434136767347830231678982065504280),(2058,9187564034974472921104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568373,get4 s2568373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c42739ca711161 0x63c4414ebf881e 0x1bc442b4f1192ae 0x3f8615386ba9eeb) (w 0x36fa7f1c5e10acd 0x19f433980d318d2 0x29c444a4dbf8e52 0x1bf40b088959a92)) (q (w 0x246c2ae85a911fa 0x1bcc47e4fe78bfe 0x3f9c7fdc92d1ff3 0x17fc2e382151086) (w 0x1ebc7f44fe78c02 0xcac3b689b90f12 0x240c7a08847140a 0x3fa630085ff0b8e))) (q (q (w 0x285244ac6fd1129 0x243c15a87d518c6 0x3db47b3876d0ee2 0x13dc44a89071452) (w 0x22560b087290656 0x3a4c4d98a0d10a1 0x1e2437b8855202a 0x21044258a290eda)) (q (w 0x17e42ae8fe9112a 0x16a430085ff0b8e 0x26ec5024895800e 0x25947a0884715e6) (w 0x18042ff85c71206 0x12b42ca8b309367 0x200426a8b9b13aa 0x25246a4847b0fb2)))) (q (q (q (w 0x285627b8983120e 0x20400d87450e95 0x364186860f096e 0x1d3c3c487f701b6) (w 0x1db44dc82bb056e 0x6545148f670fea 0x6e19584f7142a 0x6c15bc8a91081)) (q (w 0x17fc2e385f91366 0x3f9c44a801b8c02 0x234003821502c2 0x1743008257038a) (w 0x12de37b898c8577 0x2a1c4c489091d26 0x21341958f6d0e8b 0x85415d892112ee))) (q (q (w 0x1742fc808d000e 0xe2c1d182868577 0xc3420d841905c6 0xc7c06942878616) (w 0x1db43c482870747 0x1fdc30784ef0f5e 0x3012143cdab1372 0x58437e82870746)) (q (w 0x13bc39f8923117a 0x36ac4dc87f70c1e 0xb8c1c58d66850f 0xc7c185841b0832) (w 0x24b42ca87c701a6 0x13c42798929050e 0x1834743892709de 0x1ebc3fb8b750c1e))))) (q (q (q (q (w 0x1db44dc8a970f12 0x28c72e8dab0ed2 0x248c48d891f10fe 0xf3a143c8bd1232) (w 0x1edc3d18419060e 0x3d425984628747 0x2714307860d0a86 0x1cfc51681d303aa)) (q (w 0xf942f083a30ec6 0x256c7a08f111106 0x28c04c89451186 0x2662fc85ff013a) (w 0x40c25986c71f89 0xf34307860d0a7e 0xf942f08ae303aa 0x256c7a08f111106))) (q (q (w 0x2762fc85ff0aba 0x15544bf8645143d 0x1fdc04e888707ca 0x1d8451d8a971372) (w 0x17e404c8f430ed2 0x1bdc538889083ab 0x242c1b8446390fa 0xc941c486c70742)) (q (w 0xf340e981030642 0x17845718419082e 0x28ec3b0846307ca 0x26e43d78769152e) (w 0x3d0c2d481d5032a 0x7562fc80070132 0x260c1c4c6f3120d 0x272259c5f908c7)))) (q (q (q (w 0x1da454b8a3b0ec2 0x2647a189b90fee 0x369c43e409d8bf2 0x13bc069890e8a87) (w 0x2dd4518831f0742 0x106420b83cd0c1e 0x150c1f285e10aaa 0x1ebc3b48a971476)) (q (w 0x3d0c0ca89b90fee 0x18342418fa28e97 0x1f023b1cb9b179e 0x2e6c3b185df0bba) (w 0x12cc3a5809c8ec7 0x854143809903aa 0x17e42ff808d000e 0x26615d824b00ba))) (q (q (w 0xf3420b83a11211 0x1da44dc8a3b0f5e 0x22245598a2907ca 0x264490895912ee) (w 0x1c10a82bb0496 0x1742fc85ff011a 0x226c37b8e728133 0x26453586010b52)) (q (w 0x2a0a04cc05d0c02 0x10d43f2859f0dfa 0x1fd4307845d0bba 0x13dc54e892f1272) (w 0x211427b84d50906 0x24dc2ae821502c2 0x17fc4988601113e 0x353204ec5f9126a)))))) (q (q (q (q (q (w 0x2a0421781030ef6 0x1f942cf86fd0dde 0x1834279853f086a 0x65449789390c1e) (w 0x24f424084830bc2 0x17845718b75179e 0x1fdc04e824b1102 0x26e451d8a970faa)) (q (w 0x280c0ca87690eda 0x227c4988e15126a 0x17e404c8937122e 0x1742ae86010bfe) (w 0x1ca410a808d000e 0x242c531405d82c2 0xb8c1c583a5011b 0x2b2420c82590536))) (q (q (w 0x1e243d7830d0616 0x1bf4114876d1372 0x241a04cc0930656 0xfb204ec967028a) (w 0x27c41c583c704da 0x27741e4822907be 0x1bf40e283db056a 0x1ea43cd81810656)) (q (w 0x7ec04e81431ab6 0x7f40a289011172 0x24c11481610132 0xe9c4f841038802) (w 0x40c48284010452 0x58404c81fd0656 0x210204cc2290126 0x26442481038df2)))) (q (q (q (w 0x2fda04cc5fb000e 0x50e1148907013a 0x282a0eacf751091 0x8a45af40998132) (w 0x2643028955050f 0x26e46d5409983ea 0x2b240a287af10fa 0xaee04982291f12)) (q (w 0x32243e0858b0c19 0x1ce413784fd0a02 0xfa41f583b50546 0x11ec18e8f891002) (w 0x241c04e8cf104df 0x25e44658949110e 0x276049832b0452 0x21f4602873f1b55))) (q (q (w 0xe86114890b1172 0xcac049809d0df2 0x1bf404c800702c2 0x148204ec1030bf6) (w 0x27604c809d1fe2 0x33c4195814504dd 0x171c42388831206 0x25544a288c312b6)) (q (w 0x275a081c22903ea 0x1632137c87d0bc2 0xfac15188310e72 0x254c4ce88e11126) (w 0xee41da83b1063a 0x8a415d81451d3e 0x3bc2049c0930656 0x231c4ba88850bc2))))) (q (q (q (q (w 0x8a4049894712d6 0x215c7fb88388127 0x50c13780931092 0x1c08185fb013a) (w 0x264a049c0990452 0x201204cc3d71e26 0x2665338099197e 0x26480282cd1981)) (q (w 0x181c67b409d9d26 0x26439141038b12 0xd5439340998292 0x2f0c691809c8287) (w 0x100471c409d94ce 0xdcc414426f995a 0x52215dc3f90547 0x32ca18ec5db1a7a))) (q (q (w 0x7b40f4870f0992 0xed609383f918c2 0xbc4131804301cd 0x2141ed8d950596) (w 0x21c07443c787fa 0x12c5e18cb30a12 0xed41e388c887d7 0x192c23f43b592da)) (q (w 0x17d46238cb30a1a 0x10c22984010292 0xed40d381a3144e 0x25b40488f8d07d6) (w 0x1e245f943b5920a 0xf1e4dc87af0eda 0xdfc34683550575 0x25b439489710956)))) (q (q (q (w 0x27c41ef8a468577 0xf1c0fe83ad074e 0xed47c682bb065a 0x8a4003826f120a) (w 0x29c42d58dec84df 0xcb452283df0577 0x21f418e8b5486ff 0x8a437c8cad1c1a)) (q (w 0x174049826f0bf6 0xed62c48a70863b 0x259c44285e106fe 0xdfc7da897086ff) (w 0xc744828f8d0db6 0x8a4003805d04de 0x1f8a049c5fb0126 0x282a137c67d0802))) (q (q (w 0x3bc58540938126 0x3be0d584010be2 0x24c48186f912a9 0xc7604281ee8127) (w 0x6ea1bfcd610ebd 0x19c21f5c0090016 0x10d63948c49059a 0x2752255c8051fa5)) (q (w 0x39aa259c4d72026 0x1934159452187fa 0x133c077458b850a 0x133c302805d0c32) (w 0x262077c1f50126 0x4c7b440999976 0x178c259458d801a 0x35243ec88010bca))))))) (q (q (q (q (q (q (w 0x241444284f708f6 0xa1c4a3896b1092 0x1c051822902c2 0x7d404984cf0c0a) (w 0x32b223dc6fd01de 0x13d453044b39442 0x1be46568aa51dd2 0x1c05182290b3f)) (q (w 0x7d423d8a110126 0x1c04984cf0452 0x70a049ca0b01de 0x50a077c0090016) (w 0x440e141438a1e 0x2eac706447b8026 0x14240768ad50bb6 0x21402782291966))) (q (q (w 0x14247cb84cc8c0f 0x49455684431d3a 0x5f40bc804d0252 0x29340c080850c0e) (w 0x50c55d81f501de 0x366c17e84cc8287 0x1624659860d0bb6 0x26e409287f702f2)) (q (w 0x137426d81fb0386 0x2140a180910152 0x3bc52681810452 0xd7a0a1cabb03ea) (w 0x32cc0e185090152 0x5d40be812503b6 0x50c23d8f770096 0x7d40778a4d0e52)))) (q (q (q (w 0x3c5c7a340ef9576 0x1ba438741438e52 0xd7e7208cb3009a 0x3a3223dc19511f9) (w 0x366c2fa8c471966 0x214207827f024a 0x13363428c2c84ff 0x18943c281e10e3d)) (q (w 0x17ec07741e18c4e 0xd7c2fa872081df 0x3bc1afc6e7081a 0x3be11489db03c2) (w 0x14dc0f0c3790965 0x2140f48129024a 0x4a62fd827d081e 0x19540be800d02bd))) (q (q (w 0x1c3c3728443009a 0x12ca26eccb30e26 0xde426e843d0a6e 0x12ce2fd804f03ea) (w 0x32cc623808703d5 0x4c025817f0b5a 0x12ce1af84b3024a 0x12ca303c6f91ac9)) (q (w 0x13c4ed80ef0252 0x176c2b340ef8452 0x3bc3c2892512f6 0x3be02782290bf6) (w 0x240a094c40f0639 0x174077831d8df2 0x782077c093009e 0x1e141af81a50b9a))))) (q (q (q (q (w 0xabc07841e18be2 0x1ec435981731e2e 0x32b47748a711516 0xde426e80871562) (w 0x17c4094878506be 0x5ce0fa84cf0c0a 0x12c0438cb302fd 0x5cc092801303d6)) (q (w 0x17c4094878506be 0x7840fa84cf0c0a 0x3bc2678605050e 0x24c02781f500ba) (w 0x5ce093817481df 0x1c3c372891d0885 0x33320bfcabb1966 0x7b20f0c40f0bea))) (q (q (w 0x31e2143c127081a 0x3be04980ef0452 0x3bc18e80a30b3d 0x24c0278229000e) (w 0x3be04180e68127 0x282a1afcae91349 0x17fc5b840938126 0x6044f744b38126)) (q (w 0xe9c7c244dd83f6 0xeb43a14567874a 0x1866554859f8f5e 0x8a432ac5670836) (w 0x2c1c6b2468d8146 0x100450f8a611786 0x1a3448383a11a46 0x16a42fc822902c2)))) (q (q (q (w 0x26021d0c0070146 0x1ba67c786f716f2 0x17e4483897f1096 0x50a393c0930b52) (w 0x1afc62486531a46 0x31223a1c7290d7a 0x39dc2ed8485179a 0x1b6c0a48e6f1342)) (q (w 0x183a04ec9a7013a 0x1d7e4dc87f71986 0x1dee50f86530131 0x2743bd85db0ebd) (w 0x1da454b85a90dee 0x1dec38a876e8f37 0x16a43cd89110e1e 0x1dec27783d48f37))) (q (q (w 0x2a5c516809d0e86 0xeb418787870f16 0xad42d480070dee 0x29cc0a1409d87b6) (w 0x1c3c36d837d04fe 0x2444420887d1a46 0x4cc0c083d9013a 0x1e6c0fe81fb1b56)) (q (w 0x1c05185a91f1e 0x1c5c3b789a6813b 0x312a13fc6f714e2 0x1c3c1cd827f07fe) (w 0x1c9c04e85a9143e 0xcac196831f0452 0x17404984b30742 0x142c221409d800e)))))) (q (q (q (q (q (w 0x144c3f189ab0d12 0x24544cf87290dee 0x215c1c6840104ff 0xc7c19689a90656) (w 0x259411481f50d1a 0x245400380930bfe 0x8c7f9409d813a 0x12ce2ff8a488743)) (q (w 0x1ca42898c6f0fc5 0xe262fc83888e4f 0x13723a1c093013a 0x8a43dc8a550ee2) (w 0x97c330890e89bb 0x1ddc13782ed05c6 0x244443e8a651822 0x13c42f085dd1082))) (q (q (w 0x275430684f709ea 0xf041e486ef0e0a 0x22e4485890d0786 0xf7c4f883b91202) (w 0x13744008b9b102e 0x9be11480070146 0x1c9a1dcc6f30139 0xf0637789130a16)) (q (w 0x1bf411481f5071a 0x2444486831f07be 0xcac1dc8841065a 0x24c259874304de) (w 0x51a137c007013a 0x6441d041478eae 0x274c0fd830d0326 0x106451187af1372)))) (q (q (q (w 0xe3420083c08743 0x244448686fd03ea 0xcac420831f0aaa 0x28c45c89010742) (w 0x9bc37981610452 0x17e404e84b30e86 0x27600380930aba 0xc7c19686e912fd)) (q (w 0x8a400388950d1a 0x16a42fc8f41123e 0x17e44c185f9120e 0x1c2c3598f9684df) (w 0x2f0c36d8e6f118a 0x348c04886f712c6 0x1b6c47b8142871b 0xf1c4b189611786))) (q (q (w 0x348c1c68a050dee 0x240c114800707be 0x106464d8416871b 0x79409f87af0a0a) (w 0x8a41d1873f138a 0x1ebc1b641e5832a 0xdb63b489b91476 0x16a41c681e5140a)) (q (w 0x25947f48903032a 0x246c4a288c312b6 0x7962ff8229000e 0xe3611488951085) (w 0x3e3c4958b791251 0x28e474989a08773 0x39bc2ed86790ebe 0xf063b48b090292))))) (q (q (q (q (w 0x1dbc3458bc30285 0xee451483c1134e 0xc7c196832b071a 0x8a4003868d0dee) (w 0x50e2d48d2307be 0x400c186829b0119 0x32d4488438d865a 0xf0445c838c8783)) (q (w 0xf8c1f0876d0f12 0x16a40a188fd1452 0x794051822902c2 0x174049809d04de) (w 0x26a20a1c3df000e 0xf1c00d831f04fe 0x1d2c51483e50d1a 0xf7c0a1892d122a))) (q (q (w 0x28c2fc822902c2 0x24c04e826f03ca 0x210a00dc00700ba 0xdb451441438772) (w 0xc7c1958143032a 0x8a4003868d0dee 0x105c1c2808c8287 0x26e451d87af079a)) (q (w 0x28a419083250ed2 0x240447e83a1032a 0x50a046c0a31172 0x1c2fc85550b52) (w 0x31fc4d241438452 0x142c15a8ae90886 0x1d2c0ca81ff0a26 0x267c4d489ab10ae)))) (q (q (q (w 0xc7c1958143125a 0x1554046868d0dee 0x8a40b087290036 0x79405185f90aba) (w 0x174049809d04de 0x1d8c1bf401b800e 0x1bcc48588b91202 0x26e454b87af0fee)) (q (w 0x28a41f183e10ed2 0xe2411484b31ff2 0x1d8c1c28d60811b 0x1ebc3fb83cd082e) (w 0x1da44dc8a3b152e 0x23f41d081951452 0x1bcc48588b91202 0xe240468a490146))) (q (q (w 0x5842ff855d0452 0x10b444b408d800e 0x1ca455041438856 0x274046801a83cb) (w 0x2d5c4b4401b8126 0x25a2049c01b011b 0x3e1c376409d8df2 0x262c5bc884c84df)) (q (w 0x261c18f832d0656 0xf7c1d68a4684ff 0x28c2b389f11552 0xc9622a85828643) (w 0x1bdc4c7827f1319 0x192c623427f8de6 0x22247f280990e16 0x86c2d48bc30db6)))))))) (q (q (q (q (q (q (q (w 0x1bdc190898f131a 0x17fc4ac89870de6 0x242413f89091242 0x26600d80070126) (w 0xb3434284a30ce5 0x17e42ff872903c2 0x1ca42b88d0e8643 0x19e47a2881086ff)) (q (w 0x12dc7498e6f1312 0x17fc4ac80a3150e 0x1d121c4c9090bf2 0x28c1c483df0f3e) (w 0x25dc0ca85ff12b2 0x40439143898bf2 0x2641c48006871b 0x2422049c01b0126))) (q (q (w 0x1c00d809304fe 0x17ec30188a48037 0x22842fe89568127 0x1ca46c740938126) (w 0x9fe2fe8e0c8133 0xe2644d85fd120d 0x9fe00d827f14a2 0xe8611a823d1071)) (q (w 0x3c74624819f0575 0x1b6c02e8e7b1bd6 0x312478e405d9cde 0x39bc02e820707b2) (w 0x29442d98f8d00bb 0x3bca103c01b04fe 0xee638f87210cd2 0x32b2103c2071415)))) (q (q (q (w 0x241413f85b300ba 0x282c00d82071136 0x81e557804e80bb 0x311c709405d80ba) (w 0x176c457864b0ffa 0x38c447b870b0cf2 0x1b6c73781491a46 0x29ac45885a91786)) (q (w 0x17fc45088ab0dee 0x3ac213fc6011136 0x303c2dd43c38dee 0x25cc3c343c78b7a) (w 0x128e14283090c26 0x6c003827f00b9 0x1ca433f8bd080bb 0x1a041b9880484ff))) (q (q (w 0x185c3248bdf107a 0x144c2218729178e 0x9fe13f87291dce 0x2444259c6f912e1) (w 0x4478b809889bb 0x14162fe86031326 0x4400680130f91 0x34637c80d08a17)) (q (w 0x35942aacfdd1959 0xfec1ff80d1120a 0x34602e82071416 0x29ac2d48bc31e61) (w 0x6c0688601113a 0x4c3e2405d80ba 0x220a068c011001a 0xbcc77a4207846a))))) (q (q (q (q (w 0x1b4a330c7290ce2 0x2f0a338c6d10dae 0x1a240bf46818b52 0x282c37c89110ede) (w 0x13c003832d063e 0x3ba2346c05d0792 0x1a9c37c8cad14c2 0x2aac6ee881e8dd3)) (q (w 0x29c432085ab0d62 0xaf424286db1dd2 0x240c74984f5121e 0x180c37c8cad0712) (w 0x1be437489110bfa 0x176c33c87fc8713 0x1a341c48a0a8dd3 0x1c02e83c9009e))) (q (q (w 0xe2600d8a530036 0x13d43328acb0d61 0x1c2c45786130c82 0x381c6918bbb0ce2) (w 0x22c415e84850db6 0xf0c37b85a9115a 0x22841e4889b14d6 0x18042fc88a50bfe)) (q (w 0x6c003805d0712 0xe265cc866e80bb 0xe22137c26f0e3d 0x2321c4c7290cc2) (w 0x17400d88a70c02 0x17664583d68037 0x199432f82b50cf2 0x9ba046c6130506)))) (q (q (q (w 0xffc348426f871a 0x19e41418123011a 0x2f7a1c6c6130cbe 0x25021c4c7290712) (w 0x1804527468d9d26 0xffc33846918036 0x19e44a086db1cde 0x2a4440f8e110dee)) (q (w 0x1c4c49f86411c1e 0x24c447f88e7196a 0x1bb65e18d231c66 0x2c241c68b330cc9) (w 0x2eec49f8e0f0fa6 0x1bb430982830db6 0x16cc24286050b52 0x3854498893d126e))) (q (q (w 0xe3600d88e70d22 0xe3449a85f9149d 0xe3600d8a830036 0x6c1c685ff149d) (w 0x23fc37b868c871b 0xf4a1c6c01b071a 0xe34541468d9752 0x1b2c386401b8036)) (q (w 0x19842e18722871b 0x2202348c7290cde 0xaf45e546ed843a 0x1d0e2f088808e4f) (w 0x2f9a3a2c21d16b1 0x17845ba474b8d12 0xaf44098bce8eaf 0x64c24585be8ebf)))))) (q (q (q (q (q (w 0xe2634883888917 0x108a348c1a71181 0x1dde1fb8763848e 0x1dee15782f11325) (w 0x4c3cdc6f70f85 0x1e7e6b2800d0022 0x32123d4c2f11981 0x176c2e2860d1b7a)) (q (w 0xf741f989928f63 0x1bdc48747e387b2 0x28d42048d2e8fcb 0x348c05184f50f3e) (w 0x121441f89111786 0x18045d985a9057a 0x245447e890d1206 0x32b437786f7009e))) (q (q (w 0x1f9600d80070fca 0x241a408c18703f5 0x1bdc02788138bf2 0x22fa3f2c7e5195a) (w 0x3024488483186ae 0x21045d984850312 0x20fc48a890f10fa 0x225663a86ef0dee)) (q (w 0x32b437b88131209 0x9341288247112a 0x1f9400d8cf9042a 0x108418f8a348fcb) (w 0x7fc4d383df09ea 0x28c0ca8485196a 0x26ac45889810b52 0x3e3437986010bf2)))) (q (q (q (w 0x1c00d892b057a 0x1f944d189631226 0x87428887f09027 0x225605185118eae) (w 0x18042fc88b11302 0x204c5d188911f1a 0x1f9448989631346 0x24223f2c0070036)) (q (w 0x302225bc7e5096e 0x3f023f2c4850312 0x3d0a409c8050026 0x229444380a3043a) (w 0x3c5a454c91f12ae 0x282a463c409080a 0x231c55548cb9766 0x3ba421185ab0c9a))) (q (q (w 0x91c3008a710db6 0x10e408348e78bfa 0xa9c31e8457168a 0x231c6e882ad055e) (w 0x1ca42118427080a 0x282a47bc2470c02 0x12dc00d860111ce 0x24663798f0291cf)) (q (w 0x10141ac891d9d82 0x2ecc21184270812 0x61c0ff492f8036 0xbac45f8d65057a) (w 0x101420e8ecd0c92 0x24720ffc3df0812 0xdc35a871f0dc6 0x2ecc394835906a6))))) (q (q (q (q (w 0x150c62f81ff0842 0x9442e38a6b1416 0x1c3948ba7125e 0x6c5d988e7096e) (w 0x109c1ac88c68d6b 0x14cc2c1491d8846 0x1ec14882670296 0x112c04784a10c7a)) (q (w 0xb6432484370b4e 0x1ca420488c703fe 0x2474126854304a2 0x6c5d98a0b0bf2) (w 0x99c0a8832483ff 0x1ec29586d506ea 0x23c2fb84a113a2 0x1b8c390871f098e))) (q (q (w 0xd641a98f1705b2 0x2474128824d0c42 0x6f40ff84210bf2 0x32c5358a0b0bf2) (w 0x247412682510b8e 0x1c00d8bb30d6a 0x195a047c8e7096e 0xab46138037009a)) (q (w 0x282c1bf8427020e 0x19c431386db0dc2 0x6c394840b080a 0x6c211808f096e) (w 0x17843ca8daa820f 0x150c2fc8463037b 0x7fe2e38a6b1416 0x13c5298b5f0c09)))) (q (q (q (w 0x7fc53885a905b3 0x85412682511ca2 0x128632688c6864b 0x7fa35acee90846) (w 0x87421383571ca2 0x29ac20588c70a86 0xc9408386b50846 0x1c00d88e7011e)) (q (w 0xa9c31c408f896e 0x1ca42138107855e 0x874113883883ff 0x9f42028e76864b) (w 0xd4c40288288d6b 0x3a3c1a982a306b2 0x39da151c3f714ce 0x1b6c73782bb2002))) (q (q (w 0xd84365810691cf 0x41e39488291cee 0x1b2c1f582951dd9 0xbec6058f4f0b8a) (w 0x41c13b8a7518e6 0xfdc3948e8f11ce 0x9441518247049a 0x6c25b808f19f2)) (q (w 0x41e4028fc0811f 0x204e2fe86011025 0x24be1c9839b0da5 0x25262bb856b02f1) (w 0x26824b9cdab1151 0x204a4bac929057a 0x17e446448139e2e 0x1b2c65849b38956))))))) (q (q (q (q (q (q (w 0xd9c244806493af 0xdac193828900fa 0xc2c18782e707ce 0x28ec3c483cf07a2) (w 0x61c0fd87690eda 0x222442688a70b8e 0x8541268251048e 0x25644a588cf130a)) (q (w 0x3ba45424065857a 0x24840328427055e 0x39bc542407d9312 0x1f47ad840905f6) (w 0x248403284271cc2 0x12dc003801b1312 0x6a032c08f1212 0x27203ec06519f2))) (q (q (w 0x262c3f289770bf2 0x26244ac84b70546 0x222410a80651212 0x23c453884d049a) (w 0x6c03e8251048e 0x9e413e836080cb 0xc946d6883a80fb 0x246c051889c811f)) (q (w 0xa266f88928813b 0x2224453818717d9 0xa8e10a824d048e 0x2e9c20284410a09) (w 0x17f4213842305f2 0xc9e2c78964864b 0x19433e891d0711 0x23dc0ff43678036)))) (q (q (q (w 0xc9619281ff974e 0x4c00886710f35 0x19843128717001a 0xbe45ce8ec5118e) (w 0x6c2118405084e 0x18145af804e86d7 0x150a1f3c877011e 0x109c15783e7143e)) (q (w 0x12262228e6887cf 0x12de3b687d509ae 0x171c25b881114a5 0x183c172867a8f37) (w 0x165435780d90616 0x1d3c3c487f70b32 0x1db44dc87f51582 0x25fc4bc884b1306))) (q (q (w 0x61c0de8f430286 0x1e6c2fc8a1f14d6 0x394418f865907ce 0xc942e38ba7011e) (w 0x50e21382a7055e 0x17e402784b719e1 0x21fc44e81bd123e 0x23c728814311fa)) (q (w 0xabc19285c7174e 0x18420a1c427054e 0x13c3fb8ee9064e 0x1bdc7a089b912c6) (w 0x220c70581bd03f6 0xabc0a189031142 0x309c728808f0b8e 0x109c032832506d6))))) (q (q (q (q (w 0x6c5d3800706ce 0x10140ff8f5a8287 0x7fe213842305f2 0x61c10c84891539) (w 0x3bf442681ff114e 0x22245ce82af054e 0x25644908f5b1316 0x1945d384050286)) (q (w 0xd9c213842305f2 0x8745c141438036 0x1d436485d683ff 0x145c16b8821186e) (w 0x31a433682f314be 0x1ca46df80d30842 0x19f41c486211766 0x2414a8b6081a7))) (q (q (w 0x297c33982d71626 0xd641a987230b86 0x188439480d3083a 0x231a069c67d0712) (w 0xb9670484210c92 0x3b6427b8dab1075 0x22a42e38c750c1e 0xc2c3c5873f145a)) (q (w 0x17dc25d8673056a 0x3c5c2ed86eb0dc6 0xd641a987230e3e 0x34c172831f083a) (w 0x854394867d0712 0x226a172c0070b8e 0xb9403243258786 0x50c1238251049a)))) (q (q (q (w 0xcbc33a42e58036 0x91c10a82d8864f 0x6c0a182d984a2 0x150c197810286cf) (w 0x1a0423141039072 0x3d644fb8103037a 0x2b043fb860f0c22 0x1024003876d1372)) (q (w 0x17e4220801b080a 0x3d0c4b9887e8207 0x194192810306d7 0x91c2e3824d042a) (w 0x50c1288e51000e 0xb941b385f90036 0x6a081c01b0842 0x3af44fb42d985b2))) (q (q (w 0x2b043fb860f0bb6 0xdac1b3c76d1372 0x19416c85f9064a 0x91c2e3824d042a) (w 0xc7c1288e51000e 0x12da16cc01b083a 0x1abc1b08961055e 0x176c39186790d0a)) (q (w 0x1fdc186860f050a 0x1db44dc8ac10f12 0x1c12385c7042a 0x107418f82511ca2) (w 0xb9416c8102864b 0xad46d741038286 0xb966df842105b3 0x34c172841d04dd)))))) (q (q (q (q (q (w 0x34e4908bb30cfa 0x19e473486410d59 0xad414284450ce6 0xc2c1868a9d0902) (w 0x262c4d78efd1812 0x28ec560878901a6 0xa8c0c387690eda 0x2484444884d114e)) (q (w 0x91c2e3810312b2 0x50c10a824d04a2 0x6c00380650e52 0x19dc2e787e281a7) (w 0x14144c988050956 0x10947738f1707ea 0xd745ce8e751852 0x3b8a081c72904a2))) (q (q (w 0x17f473a85051e2e 0x18320a1c729048e 0x5ec2c48dbb1002 0x6ec21b89c700a2) (w 0xf647ff83eb0bee 0xe741cb8215056a 0x3e1c5bd851b0dd6 0x108c53390050bb6)) (q (w 0xfdc33e87230e3e 0xd4c0a185c7063e 0x2e8c0818e8f06b2 0x6c032800701a6) (w 0x26477189928207 0x108a137cf170e52 0x50e123814307e6 0xb341f785cf1e41)))) (q (q (q (w 0x108412883611942 0x2e8c0a183f70846 0x34c00d80650e52 0x1ddc06941438206) (w 0x9445ce42a38036 0x6c1fb80d285cb 0xad433c89f286d7 0x6048078c85201a)) (q (w 0x3944535836703f6 0x111431e43678b8e 0x21345598efd153a 0xd9c4ac88a71316) (w 0x2e8c3948605143e 0x108418f8423042a 0xad47b5861086cf 0x3ba43898cc10b12))) (q (q (w 0x108418f8423042a 0x337c3d88b0e8713 0x22cc41d88a30b1e 0x31621e1c5f9115e) (w 0x1ca44888971064a 0x401c39043258cb2 0x33041eb85c50b9e 0x40321f3c729190a)) (q (w 0x7ec35781810cf2 0x8541c483c3064a 0x39442fc85b30846 0x274c40f878b0e7e) (w 0x171c1f382b50616 0x9e4210831f000e 0x108415782a706ce 0x50c15182e506d6))))) (q (q (q (q (w 0x19400380d30206 0x35043b643258036 0x229c4b48c5907ce 0x16cc2fc83251212) (w 0xc7c15782a706ce 0x171c1b584230842 0x50c13c82a305ca 0x1ca400380d30206)) (q (w 0x19603286590036 0x232a069c2191111 0x40e00d80650bfe 0x6c20484050c0d) (w 0x50e03285ff009e 0x17ec50482bb1959 0x13c00d8ba700ca 0x50e0a180650bfe))) (q (q (w 0x27a2151c5ff1415 0xfbc391871f091e 0x1084128836105f6 0xc962fd87290846) (w 0x9441b0807d0f51 0xfdc47384230842 0x50c0328ba30546 0x39da1b0c1030036)) (q (w 0xc921b3c27d0dc6 0x40c1b083f71746 0x40e0a1801b00ca 0x40a0a1c3f31f25) (w 0x1942ff804f0aaa 0x40c15180648207 0xc966568bac8207 0x2e9c2fd85ff0576)))) (q (q (q (w 0x6c08182a307ee 0x29e40dd401b80ca 0xd4c210406587b2 0x21c411d893e8207) (w 0x8a411188628547 0x8a411d885a8577 0xdae37989a886c3 0x33445e143899222)) (q (w 0x102c67943c38e52 0x4c78b810687cf 0x4400688cc820f 0x87442c43eb8026) (w 0x8bc43b441d8446 0x34220ec41d10b6 0x16744b240d1932e 0x1bc44aa448990ca))) (q (q (w 0x65449644ab92ca 0x25ec1f544b79306 0x14162ce892c87d7 0x13dc42b859d106d) (w 0x146e306860f0912 0x33b22aac3511ef1 0x8e4424458f9326 0x213c2c6459590ce)) (q (w 0x216411c88388b1b 0x8bc28545c39eba 0x10242aa45c59c0a 0x353417b84328b9f) (w 0x23142ff88c88baf 0x141628288608c0f 0x19b62c985f91cad 0x19d64328e0b16b9))))))))) (q (q (q (q (q (q (q (q (w 0x19de1ab824f084d 0x183c24484f51385 0x8e442d44898c1a 0x88c41b4681844e) (w 0x220a356c6811076 0x25c2375c865045e 0x8bc447477793f6 0x8bc445479b90e2)) (q (w 0x24f22e2c5c51c0a 0x175e24084850bae 0x7a40f785570259 0x155e6f9880483d3) (w 0xe323d4c8051515 0x18d42c347b18c52 0x212e68785848fc7 0x16c2427c24f1701))) (q (q (w 0x101c3c948a9887a 0x258c27b88548f27 0x232e05188f2918f 0x212e2278df51095) (w 0x2da46518fb30ea9 0x306c68789df1d42 0x2336776844f1bea 0x339a467c4bd0ba9)) (q (w 0x13d44ec48e7888a 0x188c31b48f78146 0x1fdc27b8e5e923b 0x2da42a58c5c92e7) (w 0x113c2c24979889e 0x40e204810292f7 0x2616008800d1e31 0x255a4d7c4851195)))) (q (q (q (w 0x7e4051809d032a 0x1f7c2d849c383fa 0x16042c3846d0c66 0x27666968e76938f) (w 0x16c24edc40919b1 0x27762c0858708da 0x27a6210840b04a5 0x27be22786a113cd)) (q (w 0x247a4f8c44b1831 0x19dc75449f39cba 0x20ec12789fb8846 0xf32340c41d0d02) (w 0x1e4c20f4a059ebe 0xcbc68e4793849a 0x142e445850a9423 0x25c2445c6f51145))) (q (q (w 0x379a50ac8710b22 0x2945a04a23814a 0x6cc55a8dc09463 0x11dc0294a398a5e) (w 0x322029c0e701da 0x3d4c42a447780e6 0xe761ce8558948f 0x3c922acc0c31dfd)) (q (w 0x53c6f14a498bf2 0x29463118f70949b 0x1482531c69b1a99 0x17ec5774521834e) (w 0x29e63018d8494e7 0x3efa289c6950a25 0x1a940604a81847e 0xf0e32683c28183))))) (q (q (q (q (w 0x288a550c2411f61 0x14841904a238bfa 0x27be2ff89ee8643 0x3ada50cc61d1431) (w 0xddc79f4aad8d46 0x19ee30f867a955f 0x3e220c5c6270315 0x8643f24ab1844a)) (q (w 0x1f962ff89788433 0x232425c5ff1095 0x17fc466408d8cb2 0x25e63008a24919b) (w 0x90c5a54a25848e 0x29ce34e8a729593 0x7da53cc6a514f1 0x8740de41f79dce))) (q (q (w 0x2b2e27b84d4837b 0x264a28cc4390a31 0x20142c74ad585ee 0x2b8e0c78d6c8b1f) (w 0x2e0a577c2f105b5 0xcbc4284af38276 0x2342583c2bd12ea 0xfcc2aa4b0b9542)) (q (w 0x2c3e5238a0c8aab 0x23c42680d3114d 0x34e2038a58811f 0x3062203c2171111) (w 0x39544444a59888a 0x2cce16483189663 0x1fa41e68c011a69 0x2fac0e04b418f3a)))) (q (q (q (w 0xaac4664b45841a 0x1a8460d8de51096 0x233631985869097 0xa2a5aacc770885) (w 0x1d241b887810006 0x187c748400384ba 0xe1c14c80030c36 0x1c9c1e7830f05ce)) (q (w 0x1e24001c2bd141a 0x1da43b68a3b1612 0xd94393425d832a 0x189440286d28517) (w 0xa664ed871f1e2e 0x22821b8ce890629 0xd1421343878cea 0x19d62f089828c37))) (q (q (w 0x1e067438a371cfd 0x2d660c789db8bc2 0x2d767af8d911149 0x28a25afc18f1cfd) (w 0x3e4a5b8c0a304ba 0x30747364b798812 0x227a5bdccd30632 0x21125c0c2bb06c2)) (q (w 0x9145374b998472 0x2eae27a8e629753 0x87444081a30d21 0x1c92348ce35113e) (w 0x10047d047258cf2 0x6b40cf87c8975b 0x1c0c3dc89f4978f 0xcb43088d311002)))))) (q (q (q (q (q (w 0x1ac439e89f49797 0x2f3619687010e0a 0x5d25cccb9910c5 0x227a5e8c1250496) (w 0x178474346ed8dda 0x2fce35284ec97d7 0x1c0e20d87030d61 0x24d25fbc52b0da9)) (q (w 0x8a443b47438e86 0x2282376c6ed046a 0x174a602c9310452 0x2b7c0ba4c0f8be2) (w 0x8a43d64adf82f2 0x1bb434881a31833 0x306660c88c09853 0x3df261bc04d01d1))) (q (q (w 0x6c43e64c4b8f72 0x1a5c2764c59835a 0x318e132882a98c3 0x1b62271c50709c5) (w 0x20da637c113022a 0x2f1a639c23d0476 0x1a4634881b1046a 0x69e37681a71851)) (q (w 0x110a614c2350f91 0x8cc4224c758a8e 0x24ea1d0c3a11102 0x562455c8ab0452) (w 0x3cba0acc4991b8a 0x2ae2166c2cd0d0e 0x1a1e0058cff0a76 0x2ae635280c31ba5)))) (q (q (q (w 0x13aa5fbc6e117ed 0x295c0084c7780e6 0x189435c4a579c36 0x6e42ea4c798c46) (w 0x24746874c7f892a 0x36dc1338de4923b 0x2be2644c44f1a16 0x11dc2ea4af98a62)) (q (w 0xa1431d44778d46 0x326e41a865e9917 0x264a0c6cfa70319 0x5546104ca186a6) (w 0x32fe2e4820c9843 0x84a575c15315d5 0x5343d24cc382b6 0x9841388eec999b))) (q (q (w 0x33666f489ac99a3 0x240c4208fbd1221 0xf601e837899bf 0x339e0d681b10f89) (w 0x30ca679c1b30f85 0x265c2214cf7876e 0xef61de88fe932f 0x33fe018802d0b09)) (q (w 0x1fac687c1950b75 0x34944534d1d938a 0x24244c4886b1e8a 0x12145e78eae9a4b) (w 0x21440ca8bec9a5b 0x1dc43f48d2d115a 0x349428d88010fee 0x3dbc423451b88c6))))) (q (q (q (q (w 0x2564450895f12ae 0x21ac7b288a69a5b 0x30144ac46ad8d5a 0x34be110886a980b) (w 0x34d648786f31349 0x34f62428f5f1f29 0x26f25f8c33b17e1 0x3b824decf7f0272)) (q (w 0x2fec2db4d418c42 0x121415e86510cca 0x2fee41a87e90f3a 0x13dc04b89730c1d) (w 0x352636f8bba92e7 0x31cc43582371099 0x1fae3f58e7e846f 0x2fb2001c3ab0005))) (q (q (w 0x20723cac4f70f2a 0x3484687481d8982 0x34b40034c73832a 0x348618f835d069a) (w 0xfbe25d83ef1039 0x17ba5aacab516a9 0x18ac36845ef8c02 0xa2c3694d2d8e16)) (q (w 0x1d7c3f886130e82 0xa2e0ca84851cfe 0x1d7e11181391ee5 0x2f3a6a6c0a3000d) (w 0x12146adc229177e 0x359e1db8c549ac3 0x22b26b6c2d70ce5 0x13d44bf4c3f987e)))) (q (q (q (w 0x186c78b4d8592ae 0x363e1268fc901a6 0x36464bb8a29114d 0x2e261148b89179d) (w 0x22826d3caeb1b8d 0x280268ec9571a3a 0x2d7c69a4a01889a 0x2d7e3f484630a86)) (q (w 0x2a1c54182350a85 0x9ec31180369b5b 0x2d6454340378c42 0x36be1c485431a6a) (w 0x292a5e5cbcd1795 0x39640034dbb9b5e 0x13d4519832d1b7b 0x24d4443897712fe))) (q (q (w 0x176c6d68a4b1b76 0x15b43fb4dbf91ae 0x34d454384851d0e 0x37462ed8dc58712) (w 0x352c6e9c6f310e9 0x26d42228585029e 0x1fb43fb87d50c12 0x121411d85b70ada)) (q (w 0x2a0c69a8a8709ea 0x147c2ed8dd10712 0x292c2fa85f316aa 0x15b66df88d708c6) (w 0x2d7c6a283e515a5 0x229a569c5431506 0x1bb449b88890436 0x235c2318dbb0ddb))))))) (q (q (q (q (q (q (w 0x43c36c4d4b8ada 0x311a6ddc5811b8e 0x176c4ae8d1d13e2 0x27c66878c3e92bb) (w 0x2d5428f8dc512b9 0x25762ed85f50be6 0x2a1c53582291505 0x352c2b6895d187f)) (q (w 0x10622b6c46311ae 0x6c69e80911f86 0x2b4c1f285110f5e 0x150c5418d3516be) (w 0x2a1c5258a6b0e52 0x144a569c6010bb6 0x18045354d1d869e 0x317c5fa8b129a7b))) (q (q (w 0x13bc57d8c79188e 0x121473f8d5b0fda 0x6542ed8a831a6a 0x2ad42ba86369627) (w 0x188e39486210c46 0x1ca45438b131a79 0x34d427a8d609627 0x34f45fac3891506)) (q (w 0x292c54385db1626 0x5da569c56d15a6 0x29aa589c1250296 0x6c3008d1d17ea) (w 0x2a1c4558b81188e 0x2b4c6028a0f0dda 0x118c2b686010bb6 0x19f43498c688adb)))) (q (q (q (w 0x2b4e640856c9157 0x185c26387df0bed 0x10dc6744bf58202 0x255c5cb897e980b) (w 0x1fec3f48ac11a1e 0xe540bd84890fee 0x11f428f8577100a 0x2d8c36982ab0c82)) (q (w 0x1a1438a8c83139e 0x3a6c633844b0cf2 0x18042ed81010c2e 0x1ca46a085f30886) (w 0x2a1c5698bf50bea 0x1b8c78b43958ada 0x1c54763867088fb 0x2e0402681010c2e))) (q (q (w 0x17cc6a08443150e 0x180450786ed0bea 0xe5410a8ad30e52 0xe5653883c90ada) (w 0x15b611b8b99126d 0x34d4525828b14d5 0x18cc6d3428b88c6 0x170c6e24ad38afa)) (q (w 0x234c2318a4b150e 0x18cc1338585029e 0x132420283790da6 0x15242fb8def0982) (w 0xf242ed85ef15a6 0xa2a569c72b15d6 0x235c5698dbd0bb6 0x1092145cc05072a))))) (q (q (q (q (w 0x2764680895d042a 0xe5446b828b0816 0x4e44fc428b88c6 0x2b4e6d7846292bb) (w 0x1c645258423042a 0x2d8e1ca88d70516 0x383a5ccc2430845 0xe242428e591a9a)) (q (w 0x1f545438d3514d6 0x292c23189f10fda 0x147c3648b9918be 0x1b841ca85db16aa) (w 0x2d8c62385f50e32 0x340a145c28b0c4e 0x375a38cc9f1032a 0x112c64185850066))) (q (q (w 0xa2a5b1c69b0c2e 0x189c14c4b9997ea 0x110a13dc28104f6 0x17cc205827b16c6) (w 0xa2c7538b990bea 0x3b6c35d428b872a 0x43c2c1862b0c6a 0x20cc5fb8fd506f2)) (q (w 0x1ca41a6881d0bee 0x292c44a8a6a8533 0x22565438d350a86 0x319e0038b9988c6) (w 0xa661e486010532 0xd34047801b0a35 0x207435c835d1a42 0x15242fb84c1098e)))) (q (q (q (w 0x1ca41ca85db0532 0xa665fa828b0c02 0x292c535821d1b5d 0x146e2318a870a86) (w 0xa2c300829917ea 0xa642058a888533 0x1c5436a4c69872a 0x55c14a810f053a)) (q (w 0x112c2c1863d0066 0x6c30087290c8e 0x31e655a8c47053b 0x65405180030e31) (w 0x2bec69a8a6b0e4e 0x1fc43f68a550e82 0x31e428f8a4b13e2 0x1b042ed8c69000e))) (q (q (w 0xa641458601072a 0x2c6c356400388c6 0x2dcc38cc489042a 0x12145e787e90fee) (w 0x2a1c69a8a4b14d6 0x3c3c3fb49f18816 0x34d472885c71496 0x8541278d250912)) (q (w 0x27c4003801b0846 0x176c00184630816 0xe5414c828b0c02 0xd641a9847c8007) (w 0x19f44558bdf0e3e 0x2b043208b9688fb 0x112c3fd86790c6e 0xe2438c81010c2e)))))) (q (q (q (q (q (w 0x2dcc2ed8a871496 0x3504623847d0c02 0x1c6639485f50816 0x19c421083e700f9) (w 0x1c6408086170e2a 0x3504623847d0792 0xc39485f50816 0xe14583950532)) (q (w 0x17d46a0847d188d 0x93c58d428b8816 0xe53880028533 0x1fda103c2071261) (w 0x36b4525860d16be 0xc7c251863c872b 0x7dc23c846d18be 0x121401b89b7188e))) (q (q (w 0x34d45258695057a 0x35045934037800e 0xcb46ae447d8d26 0x128e49e888d1342) (w 0x16242ed8395150d 0x19921cacbf50006 0x1dfc398825f04b6 0x843e58199032e)) (q (w 0x26d46208e7f0856 0x1fdc54887e9106a 0x121427a8b6b0c12 0x65e69a8a4b0712) (w 0x176c2ae85b108b2 0x6662a785890d82 0x1b4c12fc53306f1 0xa043108627156a)))) (q (q (q (w 0xc1e4819913a2 0x2a1c1ca85f511ae 0x153c62685b08333 0x274431281008c4f) (w 0x17d400181990c4e 0x106a080c463072a 0xc7c54181999a8a 0x65c55a89b703ee)) (q (w 0x116439486c10aba 0x2e0430688010f72 0x17d44e88a870b12 0x15ac55a8395188e) (w 0x176c00181010c02 0x2ad41ca8c47189a 0x118c00181010ad6 0xe566268c468203))) (q (q (w 0x1ca400d834d03ed 0x30142d8810111ae 0xc2a785f70982 0x14cc4668c6e83ef) (w 0x53c3958b45041a 0x39640038895048e 0x180428d46278792 0x30142d881f70c4e)) (q (w 0x7de08080030a9e 0x7dc0018fc7006d 0x2af41a680368a37 0x299c623851b0e52) (w 0xc0fb81010816 0xdc3608196806f 0x102c5338c4708b2 0x16242ed855d03ee))))) (q (q (q (q (w 0xde54381010006 0x9ec1ca419797ea 0xc01b81970816 0x396201bc4630202) (w 0xf341b286d50ad6 0x1fc415e8741000e 0x3d140c78e7f1f2a 0x1b6c4ac89891112)) (q (w 0x131c2608be68203 0xc01b854f0bee 0x2fec78883ce832f 0xaf440087f70e82) (w 0x81c27a82a283ef 0x128a103c60d0c12 0x30042dd427b83ee 0x20043a08f5f140a))) (q (q (w 0x36f21a6c7f70fd2 0x16240cb820704f6 0x37bc1ef81010b52 0xc01b86db0a9e) (w 0x2f9c10341978bb6 0x16240cb8601069a 0x17dc26384c10b52 0x153c6f783df0202)) (q (w 0x176c00180370db6 0x1bac0fb860c832f 0x63c5a0420792be 0x7de3fb81f7111a) (w 0x183430484f50f35 0x20120fbc1f7040e 0x39642b58a211a2a 0x1ad420481f7000e)))) (q (q (q (w 0x176c08081971766 0x17dc21f85a90b12 0x1b6c2a78def07be 0x241a080c003006e) (w 0x20043dc8c55076e 0x16242ed89350c1a 0x1b6c2a78def07be 0x16a44348887045e)) (q (w 0xc01b810112ee 0x10247ee83ea832f 0x4040cb8bb30d6a 0x1b6c001854f1bde) (w 0x2aec6234101806e 0xc01b85a50202 0xcb411d8a448203 0x7de5fa8100832f))) (q (q (w 0x102c00381971275 0x299c4cb869f07be 0x11f44c38d4110da 0x4040fb85f5188e) (w 0x153c01b85a90b4a 0xe2ed80030b12 0x22bc488858b12b9 0x12144b9403790e2)) (q (w 0xdcc16288048203 0x7de27b8bd6832f 0x347a103cf911cf9 0x65c1ec427b966e) (w 0xa4c6b8419787b6 0xe563f581fa869b 0xb6a1f5ca131055 0x111a21fc083010a)))))))) (q (q (q (q (q (q (w 0x1804567447d8ef2 0x90c7d044a3833e 0x2a6c3c8451b87ea 0x375c0198c828b17) (w 0xe2424288f28c4f 0x13d44d046719a6a 0x1a8c1478ed48e33 0x1154149863e8eff)) (q (w 0x98c1eb47eb8d46 0x2cdc13d8a130346 0x21b63518e948347 0x136426b84850e31) (w 0x148629080108e33 0x21c4455c1391f75 0x7a466c911115e 0x18741c582ed074a))) (q (q (w 0x346c80887fd1efa 0x7da00fc259065a 0x180428d41f7844e 0xc7c1ef8e2a84b3) (w 0x12ec53f47fd882e 0xedc808493b898e 0x2ce468d495d8476 0xfbe34983ee930f)) (q (w 0x246c44e809d0a21 0xf7c1db8f9c932f 0x18346f788611002 0x176c2c4854f0b52) (w 0x29c4490887f046a 0x27c636d891711fa 0x311c502ccaf19ad 0x1b6c4f88a7f8bea)))) (q (q (q (w 0x27c600189251ff6 0x3b255dc0031ff5 0x2441248b791062 0x26dc5b5860b0992) (w 0x265c3878589195e 0x24942ed8e59000e 0x246c48f8927090a 0x2ecc49486db0d6a)) (q (w 0x2efa264c00310fe 0x180444e8757043a 0x247c2ed887f0992 0x2ecc49484f5124e) (w 0x1b6c53f80031236 0x248449289f11576 0x31345b140038006 0xc7498aba8993))) (q (q (w 0x22041b1893c8007 0x20c619d8aa88c17 0x2fdc2fb4881812a 0xd34167881d1426) (w 0x215c40ecf2d069e 0x23ec28881f70122 0x150c3798a6b090a 0x176c5438d35112a)) (q (w 0x292c0018c4f0d2a 0x23ee7528a12912b 0x239a44ac89508c5 0x16c45c78d8b029e) (w 0x121427a85890a9e 0x34d41c48dad1b8a 0x18045258463150e 0x239e44a8c050bb6))))) (q (q (q (q (w 0x1d5a492c6f31305 0x150c5358e87146e 0x24945438d350712 0x225447386ed1496) (w 0x207447248958bb6 0x7dc04880a31082 0x1a54627889b0a22 0x1214484887d0bb6)) (q (w 0x3964472481d920e 0x226c196860111cf 0x1fa45608b750e06 0x20043fb87fb0f72) (w 0x207448884f51d0e 0x242448788ff046a 0x241c481891510fa 0x1c0e00185db112a))) (q (q (w 0x1c0a3fec7fd0835 0x322c184470397ea 0x1ebc5aa89d308f2 0x1c7c0cc86cd0d96) (w 0x90415a8e471632 0x128c6dc83db07b2 0x1c2258401033e 0x159c808481d9cb2)) (q (w 0x1bcc4d488b3065a 0x105446b881d150a 0x311c2f985f50bb6 0x1c381840114ce) (w 0x232a20ac0031cb2 0x244444d84f5179a 0x243c24288d7103a 0x241c48189151212)))) (q (q (q (w 0x17d472c8007082a 0x10045338c470be6 0x132220ac7030006 0x299c62384151d4e) (w 0x105638180030802 0x13264c782291165 0x17ce48482291135 0x8547d084c90de6)) (q (w 0x1c0c0018401082a 0x3a1402e44159506 0x193c1b3800d058a 0xa4c3f58f330c8e) (w 0x1762008a670346 0x2343c88771102d 0x29ac24288750146 0x2a1c2318d350de6))) (q (q (w 0x2332323c60118be 0x122480888010ee2 0x35143008647150a 0x1fdc41a808c8c8f) (w 0x1674488860d18be 0x243c42f9011090a 0x191c48389151212 0x1c00d8d451496)) (q (w 0x299c623840100ba 0xc38184150802 0x34bc453408d8bb6 0x23402e801b06c2) (w 0x10545338c470c02 0x23638180030802 0x273c64b864f04dd 0x3274190844b0c2e)))))) (q (q (q (q (w 0x10545338c47011a 0x2a0c38180030802 0x39dc4ec8bae811b 0x3714231441587ee) (w 0x1b842d88423042a 0xfdc2ed8a4b082a 0x2341fb876311ae 0x39640038b990006)) (q (w 0x18ea323cbf5180a 0x81c0ab84791646 0xf6436586cd138e 0x105421181d91b2a) (w 0x235c225872b07ee 0x299c62382591746 0xc046864707ee 0x3a3a103c72b0d36))) (q (q (w 0x108c1298c670696 0x1804001808d07ee 0xfdc5444259840e 0xcfc1a289b28c8f) (w 0x6c32383671d1e 0xfdc533855d04b2 0x81c3008003011a 0x311c02e820684b3)) (q (w 0x2341fb8a6704b2 0xd6472d46478006 0x1b3c7a7829d15aa 0x79c64283730d96) (w 0x317c1fb8a6703b2 0xd661ac8ca0853b 0x81c323829d0845 0xfdc5338259188e)))) (q (q (q (w 0x160a14ec003011a 0x1ca4225837f0c4e 0x79c36686cb00ba 0x81c14e84150846) (w 0xfdc5338259188e 0x3d3a02ec003011a 0x17212cc6cb0cd2 0xd14402429d97ea)) (q (w 0xb446768e2b06e6 0x108a1bfc3f714ce 0xe20f3c3f703ce 0x15ac2bb847f0556) (w 0x9645ef87150da2 0x93c64280410196 0x108c226804903b2 0x79c1b98a13100a))) (w 0x299c62385f50c02 0xdfc1fb8c9d0516 0x1ca402e829d0642 0xe6001808d040e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8966113035201688486074),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,14966702233),(15,3568530311641453258307915508682694391587201056),(27,2776769477535750707772284714097597741980188686),(28,9150679556780054995150),(29,3122240455364105195389349438561857214248787978),(30,869296994677686418),(32,131955422773392),(35,65289410570967669760229511),(39,14362820694),(41,435805674616520401644369838214),(43,106114684543129),(45,67103278983292823385874518),(49,963817603619627037),(50,65893393987040002270527634),(62,1080963428250927248),(63,136905507037410),(71,86871888756769),(73,122601586933790),(76,71032730835103358228185226),(78,7600896314764337471503),(87,999913480378261639),(96,932341341542989959),(98,4827763193918320733557128191672454),(102,117658348617879),(104,1080962878159519856),(105,869290946961080477),(119,53198639728292136364368008),(124,132502762274846),(128,264948488252807814148411097105),(129,16174817453),(130,127242468005662085500534803),(131,73450656238788712510881960),(145,136905036882101),(148,8117346603139205382289),(149,8006841779632104186002),(161,869297544030847121),(163,118477903405421912725274630),(164,136905506914492),(172,581900735427187533923858563226),(173,117657945956491),(174,1085485721589465289),(179,716158662817660982),(185,6678442016945168629896),(191,16711778457),(197,1103515515275272358),(198,963857191876878359),(203,73450656103665879947215002),(204,11807033183448947097632),(209,8965964399368870273158),(211,58035339135439730027274273),(222,3579078221848289452046),(223,7822338331537795268742),(234,136353804320784),(240,13758734493),(242,1085490119501545617),(244,465519862336850895076083253388),(251,3579082724901046706193),(255,10551974491763392094230),(268,34156102417216046910119953),(283,83572547919905),(302,5821333838919109726230351664373774),(303,8966086009753687195827),(304,91819019944070),(305,94018043199622),(306,98416089710726),(307,124804368777350),(311,581899224122280501407271682186),(312,92918531571846),(313,95117554827398),(314,99515601338502),(317,73449180359629785277874310),(319,40380189014580523814341855242523902097),(321,16242262243),(323,8117382631936224346265),(324,8855274904080005603375),(326,8781442908838773792903),(330,95668787273862),(332,869298093920854161),(337,8855301930079440609313),(347,16644177936),(349,864774697848676383),(351,136905372827729),(352,163425616307353245215308726278),(353,10994736874783114616842),(358,1058458625931436205),(363,837765199746654346),(364,1414234198319259674),(365,1053937981860438154),(366,1053944578930204810),(370,106114214731921),(372,1292559484488859662),(373,1053941280395296874),(398,13825138766),(400,8670974135570443640989),(402,1982678),(403,13577312602188029485073),(422,1071953480082661511),(428,8892357570357997478059),(431,9150639005139001606187),(432,711652310518341665),(433,264946977058585738679398146062),(435,1094506666551378101),(437,136355548889143),(438,86742825904327642453377050),(440,71939720181063231424790694),(444,102266662445202),(445,73451025250231382111993990),(446,133052988022930),(448,2434136767347830231678982132613144),(451,5801279234161443803774831741747232),(452,16644964464),(454,1121529913449144499),(456,128150416794022560659816468),(458,264946977058585738679398121486),(462,134700644655253),(464,864776900026572833),(465,1059696320886729280101571313679),(474,16712097881),(476,73753441172577976061493419),(478,1116998270905221177),(480,136903694090294),(481,1121520566996230313),(482,4464548965583463874585),(483,57491443542417847953778846112267059206),(489,1071985919098724522),(490,1585388571379499040),(499,12953297041),(501,73450877460084016599351430),(503,1085496717645291693),(515,702614320642777113),(522,1099010266178789563),(526,711654513232846881),(532,10604142622),(535,282280555275775397087943393298),(537,133606502392010),(538,8670987650767372263578),(543,8633859946850014077069),(544,15369715868),(547,1468220762355195910),(561,16644784218),(564,846779546028318867),(567,1094502817254269129),(569,16711819465),(571,4848045607149192620700532959469702),(573,837719562094108699),(574,1751947538879537158),(579,2028466290842674116885172300431366),(580,871584749913088801011032358944),(581,12765628834200420605963),(592,1121524415555182781),(593,968376734893449369),(597,136353804828750),(601,131955757547575),(603,9150566947541339070491),(612,1116979577060073505),(614,616566683858079887263585075373),(622,16107880560),(625,596759038434535576228230414534),(626,936862535504150670),(627,117570471175457090184601610),(642,9150422813660022513722),(643,1085492868750647503),(645,810742502202245148),(648,32342344752912628957028366),(649,132504641470609),(652,117112015798416),(653,999905232698990749),(656,8412557569709195894923),(659,12470512451469814947858),(668,73148203431966121018425546),(673,16644276252),(682,869297544030838929),(683,810746350761476216),(684,932341339932188702),(685,9187568539678377894089),(690,1085492868750647441),(691,23878388113937700028153887),(694,105563317993505),(703,564567761230167837053526679699),(709,12359755408787904864270),(710,810742502202146832),(711,8412584595156056244392),(713,136353804386393),(714,7895891089862395871265),(719,11843057419692470886414),(732,240188176272891670371462545434),(737,702645114417979425),(738,54408008319310178454085665),(739,927828394320977935),(740,133055739748507),(743,106114483216529),(747,601710797263290781109953585216),(755,247616118703174372530829410332),(757,68916963058801972490772634),(759,118761685508231),(761,86865781112865),(771,8228058599376661692494),(773,38883813485617791311710777597212483598),(778,923333041904107668),(780,6510814431904284138174343830298638),(781,106114617516192),(785,133606032531671),(801,1621361843598065704),(808,11585037196439035723823),(810,195614173281016867888986054670),(811,1117024664621220008),(816,71335294344913888814252206),(821,130305953980587),(822,9150589446846235230297),(824,5030631863650210773352926176083982),(826,9150566911255912357917),(827,106114214764689),(829,32947139713123221101887532),(832,7121154864762405003294),(835,8929206034605582499975),(838,601710798849949524908637053062),(840,58035339139943329654644769),(854,86871620321313),(857,130307765969102),(858,1099010266178789557),(875,116010960453811),(884,586850375942205011821372760096),(885,7600761203479598972961),(886,105563720744993),(893,1837534626315943990),(899,1020099166546597742856454406176),(908,827016490425324027076103684110),(914,134155184078957),(915,94904624852840169098043423),(918,14351864145614343323654),(919,71939277558301695017074823),(920,14499438098204019736582),(921,14315123789751604543522),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(925,3449143),(926,3023169),(927,3514655),(928,3547451),(929,8043645193034236928064),(930,3579078226246335963158),(931,3350793),(932,14499591230488700059682),(933,136905372598477),(934,3350797),(935,3481873),(936,3514641),(937,14647165183078376472610),(938,118211460325578),(939,104576031436796394391986205),(940,3449113),(941,3514649),(942,3547417),(943,279803768724178321057532600345),(944,3416349),(946,3547421),(947,3023135),(951,136905372827824),(952,3547423),(953,132505916629165),(954,14499591248083033849922),(955,136355549724784),(956,3187015),(957,1049464069583937707),(958,8191142586633432547467),(959,136902486646953),(960,279806791223253364956077490202),(962,1876188),(964,3481903),(966,34155991687194967395319822),(968,10551974489564368805902),(969,68915892953972218776461451),(970,29319845682366284873023505),(971,1121513967107047510),(972,118479157797546218477649944),(973,8855139800492855271457),(974,3383611),(975,1089996466230231208),(976,97023233508805795570384928),(978,932333094467453063),(979,1121529913180389533),(980,75264598415575460902961320),(981,3350845),(982,711649014735487006),(984,1121529913918906547),(988,3547457),(989,3318087),(990,2028448957264014187361744988487686),(991,12987629281929610264608),(992,14942313105852063088706),(993,1089951383434608754),(994,1080944184179867760),(995,15052993570294320398402),(996,702641815480746012),(998,1116972981198831736),(1000,3023183),(1002,3481935),(1003,1062974870412394684),(1005,1121528264315543731),(1006,8634058129426297249996),(1007,133605831139541),(1009,8375821726793006899350),(1010,9039994587088768655567),(1011,1053922586415644778),(1012,3383643),(1013,124259243778183),(1015,136905506914413),(1017,132506923630800),(1018,3579064710499651502097),(1022,792353563128780953336347557920),(1023,2842959),(1025,136905506005085),(1026,1026919683100868776),(1031,2974017),(1032,10551803340134145040398),(1033,73450656261288018413158559),(1036,1058448728514674830),(1040,134156593750236),(1041,16711491673),(1044,8633923006042299809964),(1045,8633918497494601515146),(1046,1053958323832209555),(1047,34156139261156903793066016),(1048,279794095989244148338743451662),(1049,133605831188693),(1050,3383659),(1054,133605831123122),(1055,16241639454),(1061,9150675063626324959439),(1063,106114483200145),(1070,684627416971264024),(1078,136904365695145),(1084,24181431311140196295327758),(1085,1121529911972421813),(1088,279798327561762279809043578897),(1093,117658348314654),(1099,23879015370781403396653070),(1100,136905574195369),(1108,1117012018358452376),(1109,86441110935733452277014553),(1114,16376365229),(1115,136905506881717),(1117,80273610948662),(1119,837768498281513018),(1120,864771402066083904),(1122,927840490828922958),(1123,8929151952371149709393),(1124,963869287847886934),(1125,279803768576604378913216659487),(1126,708174243850270131006313193504),(1127,8744756611016581292186),(1128,80273610948704),(1129,515043509754858294182025461899),(1131,1974494),(1133,8412683683694915084441),(1135,589330189051624734467613622470),(1137,1292583126337929242),(1139,14898610222),(1140,9187559541273404022956),(1141,34156139369260888915304480),(1143,986391685037899935),(1144,53199119357155448965939336),(1145,34155733468823776722681870),(1146,10551785325185745502233),(1147,279803768576604364068803043350),(1149,601710797078850408706309668998),(1164,1116991675178483767),(1166,9150666055327558607046),(1175,133605830926517),(1181,1058467422225785007),(1188,8228216246803560079508),(1198,279803768724178326555627741209),(1209,29319845682389375690997777),(1210,8855491099955487432747),(1212,968361891486441614),(1213,999917878962151574),(1218,1026919682631073959),(1219,616559425727779627280248471584),(1225,1026919682631098536),(1238,1094495120471548102),(1239,2292177233700854658721241505202207),(1240,1639370194860736556),(1241,4624941567414025805824533147648086),(1242,12322934001327489499206),(1243,125359158403281),(1244,3383583),(1245,2629919),(1246,19647258425742143007178777),(1247,70730351788228314701971594),(1248,1292568831210160160),(1249,5801308950768048777592174132060182),(1250,10551947470165694996502),(1251,614091710547633789634365030550),(1252,1292568830941724704),(1253,837722313356206107),(1254,1117012018828288152),(1255,133606435258566),(1256,1026940026482163865),(1257,3383599),(1258,12986944725439260139551),(1259,606664070275073056933605392563),(1260,1099010266178748593),(1261,279806791223248854756226211866),(1262,74961592138866218084008086),(1263,74962256325244460224544966),(1264,8966117539901095993546),(1265,8781623074816718921863),(1266,1026940026280878283),(1267,589328375662890811123247399054),(1268,7121235934507594612880),(1269,1026937277300465809),(1270,8412670174545636294795),(1271,8412692696942423695502),(1273,981886983817895994),(1274,11806425149669892284448),(1275,8855419025868775497821),(1276,14206428078128464511811598),(1277,7121163875264222076958),(1278,16644751456),(1279,12987016787981636935697),(1280,68916963040788673559994503),(1281,10551947470165694996494),(1282,9187577552375190749385),(1283,1067475172176052429),(1284,2031703),(1285,2031830),(1286,11142315338119512449038),(1287,105563720646689),(1288,34155991763778151293124625),(1289,1094477525801844870),(1290,8855401009271242760281),(1291,19647258443765338347929626),(1292,36271648728982117673140258),(1293,8117436675131752792204),(1294,1026938926433222798),(1295,136904768675993),(1296,136905506832562),(1297,986376289995858059),(1298,968380033428299918),(1299,963850593868234838),(1300,86441553765684210439553055),(1301,132506923532469),(1302,3514721),(1303,2892097),(1304,8191268687422998847627),(1305,29319845686888028321480733),(1306,24181431311148993462222862),(1307,2892123),(1308,8966104026349407748235),(1309,3416379),(1310,2580767),(1311,6862904954082770862138),(1312,120959232483488),(1313,120410416455834),(1314,29319845722916825407553568),(1315,8929151952371149299727),(1316,1094495120471548039),(1317,16644685902),(1318,968361341193633816),(1319,14362869824),(1320,1094502817254269082),(1321,14362591262),(1322,3547439),(1323,589328374592813001318297878667),(1324,999917878961037335),(1325,106114617548960),(1326,999919524135018571),(1327,125359158419656),(1328,136904834940982),(1329,133606435012778),(1330,14315123807345938333762),(1331,1876156),(1332,136353804435486),(1333,16644292638),(1334,8191075032089131950227),(1335,8191196629828960985235),(1336,16712098008),(1337,1058466322848465038),(1338,106115422896301),(1339,106115422896282),(1340,936862535235526815),(1341,2892079),(1342,1589797059895279630),(1344,716158662683549838),(1345,16644571200),(1347,2031712),(1349,136905506963634),(1350,133606502391978),(1351,986406526632845459),(1352,3383631),(1353,2892111),(1354,29319698112943135964528654),(1355,3416411),(1356,136905507012824),(1357,2744607),(1358,24181431293125797785845777),(1359,1121524414682103894),(1360,999886538987937931),(1361,132504440135849),(1362,29319661219454985995280398),(1363,8929061886975671803965),(1364,19647110820264355939139598),(1365,9003105606939157643476),(1366,8375632554165831827623),(1367,9003105611335123452051),(1368,2398328957001978265617),(1369,981870487116439579),(1370,16309330130),(1371,14508844000472858901004302),(1372,7637740263871517638790),(1374,1085498366644265136),(1375,594283158134581366046397169806),(1376,3481969),(1377,1071985918696046765),(1378,131955691233424),(1379,999913480378237063),(1380,986394431937814670),(1381,12322861933837510909966),(1382,8191070527389791625366),(1384,8080642281020750913695),(1385,614090803668783591082493960224),(1386,1067478468093370536),(1387,19647258443769736931311642),(1388,8191075032088930558091),(1389,2028404384168011861222355525255174),(1390,54407565543407564495143048),(1391,50780788071051228687237254),(1392,986375739971518560),(1393,29319808829438023770046493),(1394,8818597626656576594058),(1395,1116976274834137143),(1396,9150422825756194070571),(1397,8966117537701803843731),(1398,1071985919098314891),(1399,1053939631262097546),(1400,1071985919098216587),(1401,86441406101644783734988825),(1402,132506923581610),(1403,14765433011),(1404,8191345281056015605907),(1406,15839494325),(1407,1071960626908471438),(1408,1071952929991499918),(1409,134155184119989),(1410,11142189231282564972561),(1411,594281947880267333963476230187),(1412,3416427),(1413,67101249760372774411485280),(1414,8781438401940410212494),(1415,6125886925546811478000937264873519),(1416,14764843069),(1417,65289927079803932852248712),(1418,134155184119995),(1419,1657454966879428688),(1422,102816283836459),(1423,1094495120404332698),(1424,118211393175694),(1425,999917328870465671),(1426,68916963067816319242567830),(1428,71032730812578761746538634),(1429,8855301946026721869968),(1430,134704738697353),(1431,8412526041763226640530),(1432,1116978479696125980),(1433,8781708621766947348622),(1434,564567761451555793583522513031),(1436,16711876713),(1437,16712106089),(1438,869297544030929050),(1439,12953428128),(1441,66497856896844568011686036),(1443,12987016787981636993041),(1444,71939277553793147855814795),(1445,986376289995956366),(1446,8966117539351138853014),(1447,1099010266179010764),(1448,1089973925906169995),(1449,999917328870744214),(1451,786519),(1452,279806791223248854758038175773),(1453,999919527894032538),(1454,981871590654828571),(1456,130855911104678),(1458,70730351792736862400528588),(1459,846779546229530781),(1460,118761685926095),(1461,34155733486843123370377230),(1462,1121528814340014256),(1463,1121528813333381296),(1464,2312459641490674747247342876098591),(1466,104576031414278396255133725),(1467,32342381650910976496230442),(1468,106114483224721),(1469,601710798259604159010306146443),(1470,1292586425275514912),(1471,29319698112917294823981070),(1472,864778000075071521),(1473,10551803340134145040406),(1474,118211594543254),(1475,8781650092566124912779),(1476,240188176272918688670088126495),(1477,29319845736440270149648410),(1478,1071985919098839245),(1479,29319698112943136233275424),(1480,102815746965565),(1481,12953321629),(1482,29319698112917294823981078),(1483,13577312604388730871887),(1485,12987052816778052313120),(1486,106114214789265),(1487,9187573048775831920855),(1488,7121159369465101688971),(1490,5903647236803349586055),(1491,12953297049),(1492,8191196629278802469009),(1493,100949475383920686996774982),(1494,999901932352168093),(1495,106115422879917),(1496,1508768004824694864),(1497,16712081601),(1498,16712007769),(1499,111225344855148633803726895),(1500,12987629356696401051680),(1501,136905574195416),(1502,136905506963666),(1504,10551929453568162258970),(1505,16711876777),(1506,136905507045596),(1507,6899798441129537486876),(1508,8781695138458473447624),(1509,36574175444396339576037408),(1512,5792966772361025167496),(1513,16175161566),(1514,29319845686895725909377038),(1516,8191340772507713495179),(1517,133606502260949),(1518,15772401871),(1519,71939794188743398680805580),(1520,9187573053174482428104),(1521,1071986469458690123),(1522,869297544366366874),(1523,136905372827856),(1524,8670969628123868012742),(1525,106389641527147222668673053),(1526,10551893412126692425745),(1527,827009236169709322316370542671),(1528,96718234826095206831693841),(1529,8191286724913870004366),(1531,133605092925618),(1532,711652314142883979),(1534,1053937981860438159),(1535,1071953480082866191),(1537,130855172120615),(1539,981886983818403975),(1540,34155069322960886986653713),(1541,129757137608891),(1542,999917328870326407),(1543,999919527893639322),(1544,247606446115881701997610811420),(1545,1292568831210225696),(1546,34156139369251542462447686),(1547,134155184070813),(1548,58034269170230913495998497),(1549,127558517186767),(1550,8781442908838840983698),(1551,72846562340430665400041676),(1552,8191322730618527293575),(1553,8191345281055143190687),(1554,1657421977235554384),(1555,8855306445777454497936),(1556,47153494035810483368894497),(1557,16711876821),(1558,75264487762133718606119112),(1559,999920078253801499),(1560,8377184878184582828580199610146858),(1561,34155991687204313848217632),(1562,1121528809910419486),(1563,62871558931738411075223692),(1564,999917328870269063),(1565,8781713157805590683853),(1566,29319845722916825407553565),(1567,136352328040481),(1568,100957333602311148436799560),(1569,16617053865335653605904364094353457167),(1570,972895731106177177),(1571,125359158263965),(1572,130304678666394),(1573,15975389310328519385120),(1574,133606435135689),(1576,8597155608787634299030),(1577,279806791223248859707182989344),(1579,999917878961135687),(1580,9150427321111833264248),(1581,106114684551325),(1582,73148203422957272563351750),(1583,132506319511753),(1584,8892330556458291216526),(1585,70729060313450381449445510),(1586,1121527164267323593),(1589,1017931727178678406),(1590,8892402627796627103889),(1591,133605830647955),(1592,133605830860978),(1593,27808651527886044909617183),(1594,1026940026213728456),(1595,71939277558301698507194507),(1597,851282595832750218),(1598,1026942225773945031),(1599,8191345281055344517259),(1600,1925342),(1601,130857051955366),(1602,106115422830746),(1603,986391685037965469),(1604,8191327264457945596038),(1606,999917878961684615),(1607,8929066403223441719442),(1608,1089973925570625682),(1609,29319845686869884500394006),(1610,103916332540050),(1612,8117409653533988569228),(1613,1860046026913366090),(1615,70729097265498520244568235),(1617,8929224050653963935945),(1618,999920078253408331),(1619,134156593627341),(1620,136903694917813),(1621,16712106073),(1622,1982551),(1623,1121521666105204940),(1624,8781695138458674839758),(1625,1121521666105114777),(1626,16712081624),(1627,16712007861),(1628,16711876809),(1629,136903963140277),(1630,15973703895),(1631,73148203436465318974972054),(1632,1089974476467503274),(1633,67103278911232480233242763),(1634,129207381631133),(1635,136904768684245),(1636,136905372663977),(1637,9187568544076625797321),(1638,932333094467477639),(1639,1121531012692148424),(1640,74962256325243355343700102),(1641,1094495120404078731),(1642,73450582456301171074187318),(1644,73450656243293413999018188),(1645,1818831),(1646,12987052816778589241376),(1647,111230030769521959713120310),(1648,8929206035155875651785),(1649,9150648031032437604531),(1650,95668787273871),(1651,8855279415932480438384),(1653,123616834470152191827386402),(1654,106115422896298),(1655,1288114707726852110),(1656,10551929453568162258958),(1657,73148092476746912555384946),(1658,1026942225639629000),(1659,279805883901577738494843027481),(1660,12953542816),(1661,8966117539350199099539),(1662,1121528812796502221),(1663,999917878961627271),(1666,1026942225236975816),(1667,1089990971155439762),(1668,12953550881),(1669,118761685901459),(1670,118211392790675),(1671,12765561280206010277919),(1672,1794255),(1673,11879637135),(1674,16712106153),(1675,15973671119),(1676,63169953139549035506647062),(1677,34155991763780352463994912),(1678,132504641462417),(1681,16711876789),(1683,133605428265141),(1684,2974031),(1685,75264524673631866286899405),(1686,9187577560621595115719),(1688,34155991763778153507848224),(1689,8191286701821508370577),(1690,16644915306),(1691,74962367014719950161510598),(1692,116009685147786),(1693,8191322730068435910791),(1695,16644694215),(1697,35737752051741),(1698,136349642924089),(1699,68916963067818518601416854),(1700,1121529914053034165),(1703,39549279508159773321316679840215187594),(1704,1004388484850630684),(1705,71939498950755776856178823),(1706,29689028780049),(1707,1058448728715903115),(1708,981843547941068854),(1709,240188176272882659873069162527),(1710,29319808829428677921341469),(1711,11806208973589042167833),(1713,102816485294234),(1714,98967590600758),(1715,11806353092076122857497),(1716,120409073991837),(1717,1094492920843780243),(1718,589330793994077818007768629386),(1719,133605831155925),(1721,133606435135701),(1722,8892402596458196713614),(1723,71939277553795349765021835),(1724,981904030141407378),(1725,71939720181062681064751242),(1726,999920078253801619),(1727,134155184021661),(1728,8892402596457726746766),(1729,1071984269831037097),(1730,8855419053355559501905),(1731,119861331779735),(1732,4827792908710909820252891741536394),(1733,29319845736440270149992480),(1734,842260551895662646),(1735,1022423230030520473),(1736,708167594758010030823435526176),(1737,86865042743321),(1738,1094478076094660755),(1739,106115020095645),(1740,869298643206905910),(1741,8117414157133615882380),(1742,14765400237),(1743,932325396946477110),(1744,1121529913046163637),(1745,106114684543121),(1746,96768768688297),(1748,8892402629995650326701),(1749,10551947455322220896270),(1752,8412715217139449528474),(1753,134706416214162),(1754,1103503417291391130),(1755,8191327264457341853834),(1757,73450582469827918042906810),(1758,1818670),(1760,8966144560948835467414),(1761,6936818041062713122950),(1763,1094498968359354514),(1764,1094498968963571890),(1765,1094498968963571893),(1766,16616688737389691836617105506075492358),(1767,8966135553749580988562),(1769,136349642842136),(1770,8892402627794479456427),(1771,1071980969417097350),(1772,11806208973588706598929),(1773,999886538719502471),(1775,8781668110812522594438),(1776,968376734960574611),(1778,124259244040358),(1783,1098998170074448028),(1785,1876088),(1786,15369691343),(1787,96718234826095207838384153),(1788,1071984269093101734),(1789,130857051480199),(1790,999917878962102422),(1791,72846562308900519803453616),(1792,120410080534685),(1793,1121528814340161702),(1794,810742502202212376),(1797,7600896314770914394139),(1798,14631485530),(1799,12322934001327489499150),(1802,7600923336362504347663),(1803,8929021365024385925136),(1804,1121495274805854263),(1805,71939498851661743459262606),(1806,8892357580804700209309),(1807,96768768688270),(1808,1562793056464879630),(1809,71939498793112749145948328),(1810,97023233508805795637493792),(1811,846779545692659851),(1812,846779545893986443),(1813,8781496958631842013354),(1814,8781496958631842013357),(1815,4827679007647792551463010193096734),(1816,810742502202261534),(1817,864790096045736000),(1819,102816283992218),(1821,8781668110263102259334),(1822,1094505567106941094),(1823,1094505567107219622),(1825,1089973926241869994),(1826,995415378779332754),(1828,1071985919098577069),(1829,129207784300717),(1830,8781492448434943377550),(1831,133056477839526),(1832,1080977169931051089),(1833,716157561896435770),(1835,9150566928848098377817),(1836,1818799),(1837,132505715417264),(1840,12953493664),(1841,12322906976431257542726),(1842,12322906976431257542670),(1843,8191322730618527391891),(1844,129208187142310),(1847,136905507045564),(1848,648561780674912271),(1850,106115422920864),(1851,1099010266178748588),(1852,6530908598401405993108),(1854,67103352950441140932509842),(1855,12765628834750780792858),(1856,1004399485672153223),(1857,8670969634721742692491),(1858,1067475718978773158),(1859,12987016787981905813536),(1861,136905372442797),(1862,65289410570967669760229521),(1863,12953542832),(1864,13355929156955920621615),(1865,16712098027),(1867,74962256311732560085754027),(1868,8412701704141543784598),(1869,133606434652190),(1873,12953444525),(1874,1071953480082833547),(1875,15772401839),(1877,7969961806681882173575),(1878,1049431081818857606),(1881,1071984816164249742),(1882,127557711364185),(1884,106115422748829),(1885,896308694488260742),(1887,132505916514461),(1889,1080977166776803382),(1890,869293696008462390),(1892,927828388281180175),(1893,121510732152860),(1895,716156463526002742),(1896,65592121861922765657014416),(1897,119311374590104),(1899,12953493680),(1900,7600761199081552486428),(1901,71939831077705953421156518),(1902,130305752514731),(1903,15973703839),(1906,1071985919300157646),(1908,16712098024),(1909,7084252339176946802713),(1910,9150666055327558205606),(1911,8191075032089131860107),(1914,71939794188743396533059756),(1915,136125575894832257351907518491613175422997),(1916,12953313437),(1917,106115020087453),(1918,927820695659610193),(1920,4827778040735130712100415426609286),(1922,14362239072),(1923,12765628834200420999194),(1924,13355924648408021327914),(1925,1085498366040080557),(1926,1085498367650693293),(1929,130304678707373),(1930,124258102853737),(1931,124806650757288),(1933,8929151952371149840465),(1935,106115489980585),(1937,1099011914909573335),(1939,123615100178952994481725446),(1940,1012654900665982928595003260938),(1941,8191345281055143190685),(1943,129758144315562),(1945,1044953322795352199),(1946,16711917781),(1947,71939166783244619765596315),(1948,133601266843678),(1949,102816485359770),(1950,1121530462466654360),(1953,86446239585456102966550542),(1954,981897975645864011),(1956,38884340828257813667862648739894386702),(1957,98967590600819),(1958,1121528813534429352),(1959,134156257861819),(1960,1121528813534380079),(1962,117657944973335),(1963,1053944571010342955),(1965,98967590600800),(1968,7896044219949998620695),(1969,100953939941839588544659470),(1981,8191075032088930541703),(1982,11806425149670160719904),(1983,11806208974138932191257),(1984,968367938397724810),(1985,927794302950825999),(1986,23878056036510077672480790),(1989,8781438404139701903502),(1990,16242098231),(1996,6936696433977169379421),(1997,7895918079570966880271),(1999,4503224818710384533219968612876374),(2000,8191201148272062488733),(2002,8781492448434943303822),(2004,8966117539901095764115),(2005,8781582520977380950155),(2006,212947450041573385342862573574),(2007,10551893420373096783898),(2010,16712106225),(2011,1121529913650045097),(2012,8892294512816187367510),(2013,10551893420373096783894),(2014,13577312602188029632529),(2019,16175055023),(2020,106115020071065),(2021,7896075754493575372886),(2022,589330187723269991831885389990),(2023,86441406191725022686732313),(2024,963141229284086599958348816394),(2027,16710836311),(2028,11584825526706189361181),(2029,133606502219964),(2030,16712097961),(2031,9187573047676253159636),(2032,8892402629997260775591),(2033,29319808824921777947009053),(2034,103916399558752),(2037,1072075721095066102517565890574),(2038,8781695138455990157479),(2039,67132504457827065467285634022837059613),(2042,8892357563211104788625),(2045,16644522042),(2055,8855419025868774957083),(2056,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262c4268219114d 0x1264bb88891312 0x381202ec6291dd1 0x359406888c512ba) (w 0xffc1fd8e331fca 0x1c6c2608be71fba 0x176c79a8def0bee 0x1c01c86db0006)) (q (w 0x3c5c3d4408d9cb2 0x2342d48a708197 0x3f744d9408d8072 0x3cd46f783fb07fe) (w 0x110430086db0aba 0x23601c8003011a 0x79e34986530d71 0x29c2103c56b1441))) (q (q (w 0x3d3c53384c7195e 0x1b6c001808d07ee 0x299c502408d8072 0x311c2fa86db0802) (w 0xe4046840114ce 0x38842db40038006 0x32fc2c04039890a 0x1bcc37b89aa811b)) (q (w 0x244c377891484b3 0xc64003428b84b2 0x3d540c6889a853b 0x155c1f98378831b) (w 0x1c3a1bfc4210726 0x1be442f44418dba 0x249c1b1887e8aaf 0x21222fbc91f1236)))) (q (q (q (w 0x2540fe46279f36 0x193e1688a628c8f 0x23e44d1832f161d 0x1a8c34d86a1134e) (w 0x2632334c0cf0d2a 0x1ac44128a2d0c1e 0x2602381c32f042a 0x324c22181890a52)) (q (w 0x2bc277850d0a12 0x2da4685858502ae 0x21cc41f81391336 0x14367c6844f0bfe) (w 0x14244c0848d0ea9 0x14342c48caf0e8a 0x4e47c682591336 0x2602286c873107e))) (q (q (w 0x1a8c0c48715997a 0x1d7c27a80071926 0x21cc09c850d12c6 0x9444c6883f1122) (w 0x8547c68249049e 0x1c6e2fc8e588a1b 0xa1432e8e691345 0x1d7e18586af0c82)) (q (w 0x23e41978703061a 0x269a381cf8d0e36 0x1114381876391ae 0x3e342fc84d509ae) (w 0x2a46578c888e07 0x2c843aa85ff0a12 0x1f9459a871c8f53 0x12e41418667195e))))) (q (q (q (q (w 0xb401984eb0c7e 0x17fc4cd855b0d0e 0x9647c6844f0d42 0xa0c6db8de48ccf) (w 0x266c2468499195e 0x199c24cc44f0bfe 0x199e7c682590012 0x20fc42a81391061)) (q (w 0xa0c6eb8a79016a 0x24411d83b7134e 0x27944398cfd091e 0x16a4657898d13de) (w 0x1a8412c899b0b42 0x1a1e3338f8d089e 0x24aa40ec31f1c3d 0x10644e283df1b86))) (q (q (w 0x1ac441387b90ee2 0x1e42c28133103a 0x19046eb807700e6 0x269c4c082831836) (w 0x13bc12c87e51776 0x199c644849d11be 0x17fc3438c5d087a 0x20763508f8d089e)) (q (w 0x85410d81eb1121 0x32240368077103a 0x156c4cd8d050cce 0x17fc62e854d04b2) (w 0x3e343438b69089e 0x85418f8cf68437 0x53c3be831910e6 0x237c277821b1162)))) (q (q (q (w 0x1f9421e8bbb134e 0x1e42c2825918ba 0x113c6eb807700e6 0xa0c60d86410d42) (w 0x199c3438c89093a 0x322424d8f8d0bfe 0x199c7c685ff0d0e 0x126624d84988437)) (q (w 0x2d418889e9084d 0xa0c6eb8de514f2 0x32bc4f789e5091e 0x266c64485a10b52) (w 0xc4622786a10bfe 0x375c4368ca914ad 0x1cc1418caf0886 0x156c188849d0922))) (q (q (w 0x199c10d89410932 0x113c35082591336 0x55c5c2421b9f1a 0xc462d085a90a76) (w 0x1f9421e8bbb0a39 0x2e4054831118ba 0x113c2ff8009001e 0x156c10d8b210eaa)) (q (w 0x3222188cf8d04b2 0xc3224cc5ff19fe 0x23e41978d311806 0x1dc43c888b10186) (w 0x8e44ff880114aa 0x21cc28489a710aa 0x16a4657898d09c6 0x9644cd85890b42)))))) (q (q (q (q (q (w 0x13bc22786a10bfe 0x86c59080910eaa 0xa1455b449d9f1a 0x26345b0832f044e) (w 0xa0c2718159134e 0x23e4635883f0a52 0x2e4037831110aa 0x126409987a91aee)) (q (w 0x12745b4858519fe 0x86c3aa8b210122 0x266c2ff86a1089e 0x27d20accf8d04b2) (w 0x250210dc32d0c32 0xc4618f832d084e 0x2cfc24ec39b0f3d 0x16a45e184230e1e))) (q (q (w 0x2aa229dc2591f1a 0x28c4c682290ace 0x1614099814f107e 0x5644b187130c5e) (w 0xc443948f8d0b52 0x1a544d386a311f2 0x266c29d894104b2 0x14ee114898c8623)) (q (w 0x53c2c2862f0e25 0x1ca412c8f8d0b52 0x96450f8f8c8ab7 0xcb42b3821a8c33) (w 0xc9c42a421b8146 0x2b0410d894104a2 0x16140998fbb0eda 0x20fc30c86410c5e)))) (q (q (q (w 0x23e418882150ab6 0x1ca434a86a3134e 0x3e342d4815912c6 0x1dc47dd431184b2) (w 0x1e3435883ad104e 0x215478d832f064f 0x156e0ac89630146 0xc9a2b3c4f51319)) (q (w 0x10243cf43278146 0xc9c18f841f0736 0x266c2ad82510ace 0x1c3c5e1815912c6) (w 0x32d44d387130c82 0xc9e12c8f8d0b52 0x5f461380e1084d 0x16a40a78247144a))) (q (q (w 0x108c1a8849c81c3 0x16a43878bc3084e 0x8544cd82591f1a 0xc0c070883f064e) (w 0x9642d48cb51786 0x89c4c646199f1a 0x20fc193861910aa 0x32d45e1830301c2)) (q (w 0x38612c8f8d0b52 0x109c211833f0939 0x3e342d4870f1786 0x6f438a432784b2) (w 0x263441f8891012a 0x91c12688551e36 0x384003832704a2 0x258c4cd8cb5134e))))) (q (q (q (q (w 0x9647c685a902b2 0xe740bd40e18622 0x53c11f8bef00a2 0x2a4432388b10bde) (w 0x209c40f83a70ee2 0x3c6c19d8fbd1866 0x25040ac896310aa 0x32d44d3821501c2)) (q (w 0x14612c8f8d0b52 0x1dc420c81cb03f1 0x30cc41383a70f72 0x72e27a86b11a36) (w 0x3f42193c5e10e29 0x7f439981850306 0x60e1d383b103f2 0xf7c55382c50601))) (q (q (w 0x1e7c0448183082e 0x19e437286e70886 0x1ee43b88ac10d52 0xc9c74388010ff6) (w 0x72c18f83330672 0x20fc448898d09ea 0x266c02882450496 0x258c46e89511332)) (q (w 0x3844a0831102b2 0x32d44d38bc3042a 0x1c4c32586410e1e 0x14612c8f8d0b52) (w 0x2e0c1d583a715ad 0x2244553818706da 0xb1472141839256 0x1f62180c183030b)))) (q (q (q (w 0x13dc19584d71fd6 0x2154523898d088a 0x18040a782450b0a 0x3e342d4815912c6) (w 0x854070894104b2 0xe762cf841a86db 0x20fc10d8cb5134d 0x258c02888f906da)) (q (w 0x9647c685a902b2 0x14610a80e11282 0x7aa1b6ca5909ad 0x16a465c43ab8106) (w 0x1e7a1d8cf8d04b2 0x6c691883f0602 0x3844a0899b0c02 0x3e3412c85a91786))) (q (q (w 0x2360a7808c8603 0xec462383011cb1 0x144046449d9336 0xc047c682590b52) (w 0x2364cd83b1188e 0x6f44d1867d057d 0x86c0518395134e 0x23e4046883f0312)) (q (w 0x311c4c08891093a 0x266c2ed83b114be 0x3844a0815912c6 0x1c8a046c259131a) (w 0x1e7c221868f1d16 0x266c5dd86e70dca 0xffc0c142bf84b2 0x1c741cd879f081e))))))) (q (q (q (q (q (q (w 0x25040c1c99b0e46 0x16a45e1808d01c2 0x1332180cf8d04b2 0x23415f83010d1e) (w 0x16a45e18d230f3e 0xafe4cd82591f1a 0x319414186850305 0x3844a08311057e)) (q (w 0x2f0c691879f011a 0x266c12c8f8d0b52 0x45403787c2811b 0x53c6228211041a) (w 0x22c40c1c6010bde 0x9647c685a9011a 0x1440c1408d80a2 0x14612c8f8d0b52))) (q (q (w 0x234028853b107d 0x2eea028c0e11282 0x130c65784430dca 0x144c046c76f0d7e) (w 0x215434a8645063e 0x28c55889a71552 0x3e3412c899b0436 0xedc09c815912c6)) (q (w 0x38602888730442 0x191468e834f0119 0x1a8c7c682591336 0x23641f80e1000e) (w 0x46c0e381f11121 0x1d747bf816b07be 0x13140c088010f72 0x32bc4db8b950c22)))) (q (q (q (w 0x3e3412c899b0b12 0x21cc11083b70272 0x47c0b4411b80a2 0x1d1c6758737007e) (w 0x27c2cb859b0f8e 0x28b43c889d50136 0x1ecc3db89b90eb2 0x8841db81390f5e)) (q (w 0x1f1a0c1c33909ea 0x2b6a0e3c5970b36 0x26c04f838f01ee 0x1dc43ae879102d6) (w 0x4e45ca86111002 0x7845e1879e857f 0x33ac1c183e91122 0x3dfc15f8589038e))) (q (q (w 0x266c19983390306 0x96446e89511332 0x1444398221076e 0x5644b1898d09ea) (w 0x6442f343018952 0x166c0e38f270e6e 0x7e474389d50b2e 0x1ebc3db89b9145a)) (q (w 0x2aa420d809b013e 0x25444cc84a90602 0x8841db813911ba 0x263427a805110e6) (w 0x30ca180c15912c6 0xc4627a82211672 0xb14141886d0f3d 0xf844958cc105a2))))) (q (q (q (q (w 0x3dfc67583df0706 0x1c46e8183038e 0xc04657831101c2 0xedc4c68f8d1336) (w 0x5644b1805110e6 0x60e4cc895104b2 0x1dfc387844b199d 0x3e3412c899b195e)) (q (w 0x31042578b96872b 0x1fdc3fd8a911582 0x2ec462043b189ea 0xec474384ad096a) (w 0x13d43e7880d0c86 0x1e7c0c2892a8763 0x1c7bf839507c2 0xec4675838301c2))) (q (q (w 0x237437c82210672 0x3e344cd8caf0622 0x21cc1db898d134e 0x1bcc0ac896300a2) (w 0x5a20c2c99904b2 0x27c39b803f01ee 0x1d643c881f90136 0x6143d787b31372)) (q (w 0x166c0c183b10e8e 0x88409c86f911ba 0xc0465783110672 0xedc4c68f8d1336) (w 0x5644b1805110e6 0x269c4a882590de6 0x20043dc8f7e807f 0xce401f8611057e)))) (q (q (q (w 0xc0465783110666 0x33c04689a709ea 0x23744a889991336 0x5644b18f8d04b2) (w 0x1444398221076e 0x32d201fc83f131a 0xc7c32286bf0236 0x2544408aa9134e)) (q (w 0x1a8c01f8855118e 0x8844c680e1000e 0x5644b18259076e 0x144439883f0272) (w 0x2365d98258807f 0x3860038e17084d 0x111a08dc9410146 0x1dd40ab87cb002e))) (q (q (w 0x12042cd85851afa 0x135c26a8611088a 0x1db44dc87d50fee 0x396447c80a31f76) (w 0x178c27a89810bf2 0x22442ed85e50bc2 0x854127850d131a 0x1be47c689511332)) (q (w 0x21cc09c815912c6 0x250404689a700a2 0x26c20b4c83f007e 0xc8c3218b970cba) (w 0x3847c289f90652 0x206c3e58447004e 0x166c3e087751016 0x3a1c30884ad0b2e)))))) (q (q (q (q (q (w 0x1f543fb84d709aa 0x88c3b689b91582 0x159c08d898d0f22 0x1bcc4a8899902d2) (w 0x4e40ac89630df2 0x2344d3805110e6 0x215441f803f1282 0x14341938890804f)) (q (w 0x1c351811b049e 0x20043b887911f76 0x263411184f50c22 0x3e3442a80270b12) (w 0x21cc09c815912c6 0x250404689a700a2 0x202013c83f007e 0x7406d80d7066a))) (q (q (w 0x1d343e584470002 0x166c25687c70eea 0x184474381c50b2e 0x25444cc898d04a6) (w 0x627c80cf10e6 0x22440698d970f3d 0x26340008e87064e 0x9644cd86a30efe)) (q (w 0x1fdc3a786f91f1a 0x135c22284d51372 0x87c0fe876d0faa 0x25402888730272) (w 0x2344d3802709f2 0x258c41f803f1282 0x1d7c7c2400182b2 0x447c832f0ab6)))) (q (q (q (w 0x1f5426b84d5088a 0x7f43b68ac10f12 0x33c04a84f9043e 0x250404689a7004e) (w 0x4e40ac8963007e 0x60288873107e 0x24aa013c6011cb1 0x6c44c0889116b2)) (q (w 0x54c3e181b31542 0x1804108820f02aa 0x30cc51687be807f 0xedc6fb832d0f6e) (w 0x14443982491282 0x5644b184f50002 0xfc4d1408184b2 0x23e404086011902))) (q (q (w 0x258c0008f8d004e 0x291c6de403f82b2 0x43008159007e 0xfe4c680911f1a) (w 0x844107815519e5 0x1caa040ca8f0c02 0x18043e181b308ee 0x2360408a8f0bb6)) (q (w 0xa0c06bcf151421 0x23e42c48c81131a 0x115405e8cff005e 0x18040ac80cf011a) (w 0x2367c680010102 0x215451180ab0f85 0x3e345478081011a 0x17844c6408d8002))))) (q (q (q (q (w 0x268a046c08d1302 0x2a4426a84851902 0x13d4067ce870fee 0x5644b18981131a) (w 0xfc7c680010c02 0xc7c21340db811a 0x108c1fb892b141a 0x200452a871b11f2)) (q (w 0xfc0ac89631d0e 0x36c64089a3011a 0x26347c680010c02 0x121415e8a34811b) (w 0x23477c889081b7 0x1784067408d8002 0xfc7c6860112c6 0x92478d82431122))) (q (q (w 0x4046898d02b2 0x2a445608702819f 0x20043fb87fb14aa 0x215401f89631d0e) (w 0x26340ac82491e36 0x29ec30840e18002 0x16144958589141a 0x12042ea8201036a)) (q (w 0x258c26b84d5088a 0x3e34000860102b2 0x24ac33c8c0a8237 0x295440f86690d5e) (w 0xcbc08d87d91522 0x176c19386a311f2 0x260464089a301c2 0x215478d898d019e)))) (q (q (q (w 0x23412182491122 0x3e34000860102b2 0x904553408d807e 0x2c418c808115a2) (w 0x1c42a831f0d46 0x37dc20b8bf10836 0x25041db80011f1a 0x2060288873011a)) (q (w 0x17bc3e181b314b9 0x11142c2857d0222 0x47c686010b12 0x1edc51686111d0e) (w 0x1ebc54884d509ae 0xfc0ac89630102 0x159c4b14081931a 0xbbc2ee867a819f))) (q (q (w 0x364743845f090a 0x28b426b84d50d5e 0x30cc5488ac10e9e 0xcec3d787b50f6e) (w 0x3172070c3b717e2 0x18442228589198e 0x1edc5488a2d09ae 0xfc30089630f5e)) (q (w 0x56400080cf0102 0x46e4c682591f1a 0x25043008df71b79 0x21cc7c68001011a) (w 0xccc33d416980a2 0x30cc24285dd0b36 0x13545cb8e870c22 0x2a445608a2d0c82)))))))) (q (q (q (q (q (q (q (w 0x1ebc3da87b70236 0xfc4b1895102d2 0x21cc0468941076e 0x33c040898100a2) (w 0x263201fc98d02b2 0x213c3cf40818476 0x21544488efb0cee 0x25044c68239045e)) (q (w 0x21cc4cd803f0102 0x18043b1800100a2 0x1dba000cf8d0002 0x2a4275403f8d12) (w 0x2061b681fc80a3 0x23629f855f085d 0x32d2067c0a309ad 0x177c307411b8b12))) (q (q (w 0x12e428a415989e2 0x60e54d8e0e82d3 0x1cda0c2ce250835 0x1a646ba421f826a) (w 0x96617481fc849f 0xafe2a280f70f79 0x17c011829b1b99 0x7ec186830b01f6)) (q (w 0xe2c3b88a5503fa 0x17e34a8b6c8047 0x25ea14dc68b1b51 0xbec02f42e98bfe) (w 0x90410642ef97ce 0xa9450c4301833e 0x106c01184188623 0x3dc0fc40238f72)))) (q (q (q (w 0x244a07bc13502d6 0x77c07440018002 0xc8e0d88d5683bf 0x7aa193c4c31e5d) (w 0x3cba194c083033a 0x13d454a43358d06 0x2edc1ef87248707 0x1fec3dc8ac10832)) (q (w 0x13d419686111002 0xec6123820c872b 0xcd21f4c59d0c19 0x29c7d24335891e) (w 0x11de6c48bf2885f 0x12760db8111137d 0xb3c7268b010021 0x13163e884d4895f))) (q (q (w 0x13360aa81531181 0x2322286c4851349 0x3c0229dc04f1976 0x93a29fc011001a) (w 0xef2127c3431baa 0x10040a443bd9a8a 0xc1e18380068a8b 0x36c42408181112d)) (q (w 0x238c501455b8ba2 0x2acc4de455f832a 0x159e49b890910d6 0x167e33784b917bd) (w 0x179634c83431c59 0x2bd41f782f30e45 0x8844de43ef8d16 0x2f2423586368bcf))))) (q (q (q (q (w 0xb261648f8a8c33 0x199e3948e1b0635 0xe4e1cd83930da9 0x19a642c813b0c8d) (w 0x7ea337c18911e9 0x289a33bc8a30c4e 0x6c6ed8aa11752 0x18e03189328d0f)) (q (w 0x1a6602782151ce9 0x50c34c8b9d1191 0x18c0a1c215009e 0x370c1fc84ae80c7) (w 0x824540814d144e 0x67c02d80b10e52 0x8a443388a30d0e 0x18c44289690476))) (q (q (w 0x25b40a1804f1266 0x2a047cf4063842a 0x6c11388a3042a 0x24cc11988851f96) (w 0x25a42ca8849047a 0xfd41ed414380c6 0x1bc038804f07eb 0x6c5368143144e)) (q (w 0x221411388a31f96 0x212411e89330466 0x85403189690b2a 0x12be0cf804e8287) (w 0x6c0a1814d0762 0x24cc44288a31f96 0x8f41198595044e 0x18e031884912d2)))) (q (q (q (w 0x10620a1c2fb1cdd 0x165619587b91722 0x200234cc5db1931 0x18c499860f0b2a) (w 0x255427b869907ea 0x289c05c806700e2 0x8341078849029a 0x8fc0278a6f0d0e)) (q (w 0x12bc4b4805b11da 0x7ae09281ea80b7 0x12be0538469144d 0x22b22cac9f30bed) (w 0x229c45788a516b2 0x17de43b88a1113a 0x1a1e4b786f9121d 0x1a6643d811504e9))) (q (q (w 0xc22381c62b0e15 0x1ee452a841b074a 0xe761d3839c8e2b 0x1c9633c83ff1cdd) (w 0x39ba32ac0a30ca9 0x1cce50583fd1892 0x181c326838d0c71 0x13a303c6a106e6)) (q (w 0xa1430347478802 0xf6415a83090e66 0x604442874707b6 0x26e44e981f90cde) (w 0x38341db841b0f5e 0x6c2fd8867031a 0x19544aa86a10e56 0x3e34505806303ea)))))) (q (q (q (q (q (w 0x181e181804f120a 0x219c4aa87a11bed 0x2414031801b0c06 0x25a430388a30606) (w 0xb6c5fe8cc28e67 0x255404b80e08e9b 0x90435088491ca2 0x16c7d0872b10ce)) (q (w 0x18c4a389710e66 0x181c451804f120a 0x10fc0f440e192d2 0x21241208ff504fe) (w 0x1ebc4e9830b012e 0x219c4aa83b70836 0x38446b801b0c06 0x228c181896d0b66))) (q (q (w 0xf641b98d950c0e 0x13c7c683db056a 0x2eda070c063120a 0x1d344b889550e4a) (w 0x16c64088d70d42 0x3844b385fd1dbe 0x228c1818a0b12d2 0xad438a88270c0e)) (q (w 0x24140278f8d07b6 0x200c5db405b80c6 0x25c435089551d0e 0x282c03188d70e56) (w 0x3ad2070c9051f1a 0x1ccc0f4c60d153e 0x6c2fe8e0d0bc2 0x16c442896901c2)))) (q (q (q (w 0xad438a8801104e 0x2414505806307b6 0x181c4518303009e 0x178474381e880b7) (w 0x38344aa8747110a 0x38400d85fd0c06 0x228c1818a0b12d2 0x28b43da8ac10c0e)) (q (w 0x18c1ef84190f6e 0x1a1c3c0895481c3 0x1cac64089710d42 0x18320f4c06311ae) (w 0x2a7c3db8a2d1d6a 0x25541db895d0836 0x7a400d860310ce 0x221470689690bc2))) (q (q (w 0x16c0c0819f036a 0xc0c30388a301c2 0x24145058063009e 0x1fa43fb8bb880b7) (w 0x25bc240864e81c3 0x23220f4ce7f0b7a 0x185c7db84351b42 0x184c64d87f684ff)) (q (w 0x13bc30c86790c1e 0x21ec7dc8b6f0ede 0x18c24285b70a3e 0x10d632289550d46) (w 0x10d40c0827f12dd 0x255403180e103d2 0x17842a2888481c3 0x275c1ec427f8bb6))))) (q (q (q (q (w 0xf7c0c087130e1a 0x1ee43f4841903d2 0x346c40087f70c82 0x9fc07089711d0e) (w 0x3b7c3018e0d12aa 0x39643518a0b00c6 0x3e34027805b000e 0x114c13140e1920a)) (q (w 0xf6c6ca877f059e 0x3f7450541e9832e 0x307221ac9051f1a 0x232416284690286) (w 0x16ec28f887b086a 0x1c0f481810d46 0x282c4828f8d00b6 0x7e20a1c04f12da))) (q (q (w 0x1ee43b8841b074e 0x7a40c081430fe2 0x282c4b68063009e 0x16c00389051f1a) (w 0x2320a1c0e11146 0x6242dd81f9027e 0x183c44284ff09f6 0x26e43f48a2d0e8e)) (q (w 0x106452287af0f6e 0x16cc302814307be 0x396437b806312d6 0x228c482805b000e) (w 0x3ba20a1c96901c2 0x255468d81e98c82 0x18c0a189670bf6 0x16c0038e591416)))) (q (q (q (w 0x50e4b489051f1a 0x282c0a18a9f1dd1 0x14ea0a1c9051f1a 0x176c3b986db1132) (w 0x3e340278a0b0286 0x2ed44ea443f920a 0x1aba234c825145a 0x255427a85db0fde)) (q (w 0x282c13f89670bf6 0x24147c6804f1cb2 0x22140d5819689f7 0x193420c81cb07be) (w 0x209c23487b90c82 0x10fc4b884f509f6 0x9fc4b385fb12aa 0x25a407088a30286))) (q (q (w 0x3964505896d00c6 0x3e34027805b000e 0x48c464405b920a 0x38aa070c6790e4a) (w 0x50e16283f3067e 0x11b426f803108ad 0xa3c3bf8bc30cce 0x396435181431192)) (q (w 0x3ba47c6403192da 0x259a0e5ca0b120a 0x135415a848511de 0x108a13fc0970616) (w 0x1c72c81970406 0x2322101c96d04fe 0x108a1f8c3f107e6 0xfc410188490492))))))) (q (q (q (q (q (q (w 0x4542e68d788407 0xc40cb887b116e 0xc61f8896d1cb2 0x151c1ec81d70255) (w 0x22dc1cf8423105a 0x4ae43d86df06e6 0x212433b84f904fd 0x3ebc451427f80c6)) (q (w 0x9fe031827f0aaa 0x28c26882031145 0xf6c15a830b0cc6 0x1c070827f0302) (w 0xfc4018812b1192 0x213c44242038cb2 0x219c3c8866f0c4e 0x3834301801b1146))) (q (q (w 0x1a8468889690e56 0x4ac464820312aa 0x20d41f88031000e 0x207c52a87711522) (w 0x2a7c07086ab104e 0x19640e586410c9a 0x13c4828f8d1416 0x25ba02dc05b1266)) (q (w 0x24147c6805b1d26 0x193454c405b9416 0x3e941ff84ae81c3 0xd3465b812b9192) (w 0x16c18f833b1092 0x10d401889330d46 0x13c50589051f1a 0x80e74585e48397)))) (q (q (q (w 0x21ec6a485471bfd 0x2dbc26182031192 0x80e351896d0ede 0x18b475286991e75) (w 0xd340e583731b42 0x80c4b8833b1092 0x10d401889331cb2 0x13c50589051f1a)) (q (w 0x4ac351805b063e 0x25c419d8849069a 0x396401889330406 0x24147c68a0b0d46) (w 0x10d402d831f009e 0x24cc18f8bae8063 0xc4003805b065a 0xe341eb412b809e))) (q (q (w 0x3d343b78e8b15aa 0x23240958971153e 0x24147c68a0b12da 0x10d402d831f009e) (w 0xfc4210412b8062 0x4ac3cb832d1266 0xc7c21a8031000e 0xc60278a0b00b6)) (q (w 0x16e5388cb31e79 0x14da095c28f0635 0x1b6441e81150b9a 0x72e1b9892f07b2) (w 0x1842101c5030c1d 0x17842de427f89ea 0xe7e56284e4871b 0x13aa1f8c27d11d1))))) (q (q (q (q (w 0x194c77444359a26 0x115e66f88fe887f 0xc2234c09103f5 0x3b3c10644af8dea) (w 0x137e0fe889a89a3 0xc341878b070511 0x13ee37c80308513 0x8321c6c18f0719)) (q (w 0xe3c56d44ff82ce 0x5ac150801905ce 0x7f40b6841b01ee 0x13ac2368cf481ef) (w 0x185c04c42a189d2 0xfec1ff80d08133 0x3de07b841685cf 0x262a1c7ca7501a1))) (q (q (w 0xaec49b44e98452 0xc8c16a8c8e8577 0xc2619683088647 0x2eda29dc3e119d5) (w 0x131435745cd8e7a 0x6dc41689be898b 0x17347be45e5801e 0x181e2f88f2a8b9b)) (q (w 0x275230cc24b1d19 0x4e45544627945e 0xa9c40c464f876e 0xb46168869f0632) (w 0x194e200819f07b5 0x37e0bd80df02f1 0x389a333c40116cd 0x7640ef467785aa)))) (q (q (q (w 0x77e05184d883b3 0x1a6619d89c117d9 0x229c15dc2210575 0x20da392cb8110d6) (w 0xbd416d47338b22 0x12e4193473d81d6 0x1d1e34a8e02864f 0x77a3a6ca151315)) (q (w 0x262a3a7cfbb1536 0x5a23afce511dfa 0x345c001416988ea 0x2aaa3b1c729197a) (w 0x170641986d10b82 0x21e22b0c56109ad 0x10147ad477d890a 0x1e361a58ed68f03))) (q (q (w 0x9760ca825d03f5 0x1c42086a31f49 0x1e5e04880a3012a 0x16ba3d0c6df1f69) (w 0x3ed465a8551157a 0x117c35447a98d2a 0x12e4275445b88b6 0x1b6c4ec47b389da)) (q (w 0x1efe1248d328f7b 0x138a3e0c27d1c85 0x189456a44e38d2e 0x372429787e28c4b) (w 0x14602880c48f87 0x107a062cc0f0dd9 0x100464347cf86ae 0x1f8e0d88bc68fa3)))))) (q (q (q (q (q (w 0x2baa3f2c5f913c1 0x17f461147ef8c02 0x202e34d8e3e9007 0xaea406c5f915f1) (w 0x1d8c2e042bb82c2 0x206e12887ce8b83 0x35da10bc21715e5 0x1a8c1a6481d8d4a)) (q (w 0xca61208328869b 0x2c1a412c6a31b05 0x10dc500482d8792 0x1276007849c9063) (w 0x1f5a110c2210c9d 0x7d44e1464f94ce 0x21262ff8c888faf 0x11da3cac2270f29))) (q (q (w 0x2402844778d4a 0xc8e007832280a3 0xc2242ac729138d 0x10ec418401f803e) (w 0x10ee3498c1e8613 0x2b32418c00f16f5 0x82a439c5fd0342 0x3c5a440ce0100e6)) (q (w 0x39ba442c3ff07f6 0x22142218721098e 0x224636d864d0c96 0x1c820c1c18303f9) (w 0x11541334895910a 0x28e46e08587035e 0x161a451c52f0bf2 0x27bc6db48b182aa)))) (q (q (q (w 0x37946fd844f0012 0x224477448c798d6 0x28c59980069193 0x101469348dd8122) (w 0x16f671085bc91d3 0x163e1fb8a670b1d 0x9be1378ee50021 0x16fc2db81811f31)) (q (w 0x9be394826e91db 0x3eaa47cc565018d 0x1b7469646a58d4a 0x182e3a1860a8dbb) (w 0x241649a89371262 0x101e20e840710d5 0xfa645383e91165 0x22bc5e2868b1869))) (q (q (w 0xfa64538e8707d2 0x30d445781e9172d 0x2f140a4867905fa 0xfa453587fb1582) (w 0x229c43b85e11142 0x216c453841d114a 0x1d8c30085f90bfe 0x58e0b181d283d3)) (q (w 0x74e5948af105a1 0xb4630b8e4b04dd 0x1a245098bf70885 0x112c22a8edb1d4a) (w 0xd24551828f0d76 0x1ae21a4c7290c92 0x19fc2cf86bd0ef6 0x1ae621d83e987a6))))) (q (q (q (q (w 0xe2235ec1570b05 0x2a445258d351756 0x1dee23184890fee 0x1072069c24d01a5) (w 0x21de10a8b811d72 0x1dc418c84691c5d 0x65c40082fb0302 0x1dcc1ff84890e46)) (q (w 0x21dc3948805058a 0x209415788fa88d3 0x1ca423488fb851e 0x1a36394868c88d3) (w 0x20143248fe10c71 0x1dce39487730d12 0x112c221868d0ef6 0x1ca42348dd7088a))) (q (q (w 0x1f7c3b185f90bfe 0x11a630088770c46 0x9bc22181d31bbd 0x17fc3948e490d1a) (w 0x74e31187df0bf2 0x1b34225891d0b05 0x1d8c3948b4f0886 0x26bc488426f8c46)) (q (w 0x240c44d890f120e 0x1d3a489c59d0de6 0x260c4d28139090a 0x244c48a88b312ca) (w 0x21d4379885e9227 0x241c6298910924b 0x16743798903121e 0x68e20081a29257)))) (q (q (q (w 0x24ac4c185e11126 0x11144928913000e 0x1ca4137843713be 0x55c31185f90bfe) (w 0x110a495c60106ee 0x74c4958c5f0ee6 0x21dc31187df0ec6 0x160a0e9c4690c02)) (q (w 0x1c3a234c6d10e12 0x11a6234856b0d9a 0xddc0ab87290c6e 0x15d45de47738c02) (w 0x38b20e9c1d30ee6 0x1ca41ff872305f6 0x1dce402801b0ec6 0x6c47d81d30c46))) (q (q (w 0x36920e9c72903a6 0x1dcc412c825055e 0x2344311801b059e 0x1ff2167c37703a6) (w 0x50e0a18937076e 0x110c7a2868d1311 0x28c222844b09b2 0x1ebc0a180071bae)) (q (w 0x7e43b689b90faa 0x14841658ab3080e 0x1f7c2fc8729100a 0x23442ff89590c46) (w 0xb3c435813906ee 0x18040e988a71212 0x50c1e18a868287 0x213c15d414383a6))))))))) (q (q (q (q (q (q (q (q (w 0x19bc7dd88890d5a 0x74e453886b0272 0xedc18f8baf126d 0x1cec3c483af061a) (w 0x4e40e9876b0eda 0x2564484886b0146 0xcf20e9c8a712ee 0x175c3c78e0f1596)) (q (w 0xdfc49a89390ea6 0x1bcc1db83b30776 0x96c39d87d5075e 0x27e43b5876d063e) (w 0xd940518fbb1f0a 0xaee09c822305be 0xaec2ff84691495 0xa1431b83770bf2))) (q (q (w 0x3aa15dc7290c7e 0x210443e82cf810a 0x243c27784f70eae 0xc7c15a80991ec6) (w 0x1e243ea830d061e 0x240c3b4876d152e 0xff45a1433d920e 0x36ac0fd887d0302)) (q (w 0x240c4838797067a 0x17e42ff82230576 0x1ca431f82850ec6 0x1ab467783da8577) (w 0x2161fe808505ea 0x7cc0c0821503f5 0x2161fe808503e2 0x21420e8dab10b1)))) (q (q (q (w 0x13bc1678836810b 0x1d5c26a8acb10b2 0xad404c886f090a 0x1f54186830f063e) (w 0x1da43b68a970f12 0x21a443280a3010a 0x37ec00487630576 0xa41bb87df025a)) (q (w 0xa4440281d30066 0x115431f82850c46 0x1fac00d80070e52 0x17e430083650286) (w 0x52453540298bfe 0x201401481e907fa 0x115400d863f0522 0x180439481430fd6))) (q (q (w 0x1c8a014c6230ec6 0x2614042c3ff1e26 0x15d431b863f0556 0x1d8c39480290db2) (w 0x65478340298c46 0xa6c27785b88287 0x1c8c2f0821d0312 0x62675f868b0a86)) (q (w 0x2b045978c250631 0x24405187ed000e 0xe624280390b6e 0x27c05181910581) (w 0x122c0a185bf0cc6 0x2a443f488351c1e 0x2e5c60a881f0856 0x150c20787230cf2))))) (q (q (q (q (w 0xe2427a80390bc2 0x34d452584850312 0x17fc5438a6b08c6 0xb7c320851f0bf2) (w 0x18dc31f82ab130a 0xe630087290aea 0xb4434286610e45 0xaac4c28a8b0072)) (q (w 0x14cc2ba86370c7e 0x17e42ff87290db2 0xe601486230ec6 0x62601c802904bd) (w 0x244c10a84271701 0x20940038a87124a 0x141447941d385ba 0x118a12fc91b1252))) (q (q (w 0xf2c3d1873f1406 0xaec12f89208577 0x24406380f1042a 0x3acc24084bf056a) (w 0x3bd42cf8433151a 0xac4157872307be 0x74c0c58e9b0c92 0x192415782b102f6)) (q (w 0x18e436d8365100a 0x1652078c63f088a 0xc5400385c71e92 0xbe407c85650dda) (w 0xa6c08183df05e6 0x1a3c776872307d2 0xd9407882770c2a 0x15c464184430db6)))) (q (q (q (w 0x17e42ff87290c7e 0x188c3ef87630c02 0x42c637800f0016 0xe40148dc7021e) (w 0x2bfa078c1890da2 0x201414a829b11f2 0x3e43248fe081f3 0x317c22186890e46)) (q (w 0x111404c81d281f3 0xa3c31b801b05ae 0x1ca413b82ab054e 0x105c4dd8f428133) (w 0x24142ca80df1a8a 0x1bb404880c70bee 0x15c41ef840915fe 0x185434789df0e46))) (q (q (w 0xa54725826f086e 0x3c407c8099100a 0x17e42ff87290db6 0x1b4431187df0ec6) (w 0x31bc007800b0c02 0x6246e3810f0216 0x70a014c0390052 0xddc36c403995da)) (q (w 0x274c50640998a66 0x3e6394824e81e3 0x40e005800f018d 0x6260f181d704f5) (w 0x5245e282fd1009 0x7bc376418b9516 0x13244a141c3842a 0x1c8c58b842083a7)))))) (q (q (q (q (q (w 0x15942358516849f 0x97e35d86bf0d12 0xa43b186cb1129 0xa478b8763010a) (w 0x9be5698594810b 0xaf43b48b091e11 0x256449089891b22 0x4e43eb427b92ee)) (q (w 0xa56450890310ca 0xa6e300840703d1 0x102439182fb0841 0xaee0148f170ec6) (w 0xb060a482fd1789 0x9be2fb826f1495 0xc54048862d0d76 0xbcc17e8aff0dda))) (q (q (w 0x7c413742cf881e 0x70c020847f02de 0x52c1338c1d014e 0x18d414985830122) (w 0x274422183190c5a 0xbfc74286c90dc2 0x1c84345868f0c4a 0x17fc39482cf0e46)) (q (w 0x6c15d86010c42 0x3c5c16080850bf2 0x1d8c6ce87630052 0x197a020c0291e2e) (w 0x118c5258d35090a 0xa430b804082df 0x70e110886a8083 0x9be32f8d2909a9)))) (q (q (q (w 0xa4e309861704f5 0x34d4379835f1e11 0x1e443b48b0908c6 0xb3e6e980070146) (w 0x241c47e825d121d 0x97600380a3059e 0xa4c30b82d194d6 0x292c30986c1000e)) (q (w 0x180439287630582 0x5ba149c5ff0bf2 0x1da43918b090cf2 0x4e42f389c507be) (w 0x118c4968915032a 0x23cc3128bfe85af 0x3afc20783890e46 0x178442085430682))) (q (q (w 0x23f40ca8b890fea 0x121416b859d0de6 0x1ca42318d351506 0x292c3098617124a) (w 0x29ac14985ff0e4a 0x1040148f170582 0x18043b180850576 0x1d8c1608a870bf2)) (q (w 0x1a020c0291e2e 0xaf4784408596e2 0x2284452889d1e72 0xd1c394828c8527) (w 0xaee0a58bd0851b 0x2c4a17ac24b1625 0x168422042fd93a2 0xc3630b802885ff))))) (q (q (q (q (w 0xcb40e1c1c31211 0xc5645389371316 0x23f219ecf83114d 0x226c483890f16e2) (w 0x15c454c437f9206 0x974326863d0767 0xc0c02087290d82 0x184c392830d04f6)) (q (w 0x17fc2fc86010052 0xcb438a88168777 0x22bc44e8293057a 0xdfc30983bb1e72) (w 0x180418680290e4a 0xeee36085ff0bf2 0x219414a89bb1bed 0x20d4149429592c2))) (q (q (w 0xcb46fb87af0caa 0xa4c10d885a8527 0x97405180368527 0xaa414988af12ea) (w 0x10414a83bb054e 0xdfc309827b0606 0x180418680290e4a 0xde36085ff0bf2)) (q (w 0x218c09c84850305 0x24f470a825d927e 0xdc44f89351262 0x17fc360827b06fe) (w 0xa418686130bf2 0x2a0a01bc6010e4a 0x13d40ca8b951046 0x24fc43189170272)))) (q (q (q (w 0x227c49b88ff126a 0x15c438942938e4a 0xb5a14ac64d0efe 0x210216bcdd30de6) (w 0x23cc3fa8091161a 0x23f42ce8485032a 0x241c487885f1222 0xa4c16b89151212)) (q (w 0x292c535828f0e4a 0x1ca401b8007052a 0x184c3b185f90bfe 0xa418686010082) (w 0xc6c1a382b6806f 0x1df2149c091012a 0x2a1c1c48d3509ea 0xa4c7fd8463032a))) (q (q (w 0x98a149ca6b1496 0x12c7528da50576 0x1bb415bc347069a 0xa3c14a8293141e) (w 0x17fc39480370036 0xc3402086010bf2 0x1bb415b8724806f 0xa3c3008729141e)) (q (w 0x24dc30589348527 0x19c42314295913e 0xb5e52582b7950e 0x14cc31585830b12) (w 0xd3402582630566 0x3e0414985f90bfe 0xc6c0488ea51b4a 0xa41868041051e))))))) (q (q (q (q (q (q (w 0x95c56e42b38e52 0x1b3c0f183d88777 0x3aac2c1817b03ae 0x1141dd82d70b12) (w 0xacc063810308aa 0x369418d8f810122 0x17e42ff87291d4a 0xa4c14780370c02)) (q (w 0x75e0148041061a 0x5f40bd818904ad 0x18f4799857b0ae2 0x75c15782ad068e) (w 0xa3c01b86010e52 0x2a4473141898082 0x1ebc5258d3508c6 0x75e3bd87430332))) (q (q (w 0x68c0eb804912b1 0xabc31e8f33088a 0x18042fc8729063e 0xc34149828f006e) (w 0x17fc3af81890082 0x159c0de866c8093 0x7a40328b3107be 0xb5c60b86010bf2)) (q (w 0x3a042c186cf0d92 0x244063810308aa 0x1d7c0248ea50636 0x1d8c2fc85ff0e52) (w 0xa4c14780370c02 0x6240148041061a 0x150c288846280cb 0x40e52580c79a6a)))) (q (q (q (w 0x2440d181e9150e 0x1ca41a3834d0636 0xa3c01b85f90bfe 0x6260c48041061a) (w 0xc6c2c4809105ad 0xa4c0c4804900ca 0xa3c2fc85ff0e52 0x1dfa024c30d0082)) (q (w 0x104024864d0766 0x1ee45e181988093 0xe0c26b85890fb2 0x1c62032c32d09ea) (w 0x6264bf88cd1536 0x227c47f858b10c5 0x62427a806509ae 0x24d412e893c80cb))) (q (q (w 0x1f620c4c89f11fe 0x22e44858f630046 0x666196821b120e 0x216c1db84010309) (w 0x6640c2c89b03d2 0x6242ff84f5065a 0x17e43008725062a 0xebc1b288288333)) (q (w 0x3c247bf830507be 0x26e4584873b0f5e 0x8841db87690ed6 0x21c448888cd0272) (w 0x664457897f1342 0x17e4032842b0312 0xc3402082770c26 0xc5439280370052))))) (q (q (q (q (w 0x1804024801b000e 0x2194196822080cb 0x2284481893112c2 0x1c00d85ff00ca) (w 0x220a032c6010092 0x292c4dc866f0a8a 0x240c4328df70f5e 0x6120c4c8a112ae)) (q (w 0xcb40c480a309ea 0x385439287630bf2 0x6162ff8601067a 0x61445780a312c1) (w 0x12400d800700ca 0xde30085ff006e 0x1afc60b86e10ac9 0x171c051835b03d2))) (q (q (w 0x19243b185ff0e52 0xdc1a480070036 0x10418680290c42 0x1b2c41440498c02) (w 0x6162008c1700cb 0x6c13b876303d2 0xa431080370692 0x40a0c4c041061a)) (q (w 0x17e418f81c31dd2 0x9dc00d81850c92 0xdc1a485ff0ec6 0x10418680290c42) (w 0x1b3c1bb86bc8333 0x40c1ef856683af 0x396c14881d71052 0x97c22188c90c7a)))) (q (q (q (w 0x1afc35d85190d12 0x17e42ff87290332 0x61430087250c92 0x188401b83490036) (w 0xa40208277061a 0x31c2b341038ec6 0xbfc370872107be 0xd6c28981e50886)) (q (w 0x6240c282950206 0x9dc3b185f90092 0xdc1a4801b0e4a 0x10418680290c42) (w 0xb3c53540498c02 0xdfc309827b087e 0x1c00d87250092 0x10431080370692))) (q (q (w 0x17e4300830d0052 0x292a024c6c10bfe 0xd6c35f856505fe 0x4e41db8ab1108e) (w 0x2284481893110ca 0xd2400d80070092 0x1ca418680370c92 0xa431086010bfe)) (q (w 0xfdc03240378082 0x2ab47e64049962a 0x185c032c2770e52 0x10400d83451d1e) (w 0x122063c0370052 0x9dc3b183f71e3e 0xa418680370082 0x1961a280648093)))))) (q (q (q (q (q (w 0x85452582d104f5 0x1c36081490846 0x9ec1678a4a8207 0x7a41bf8fdd000e) (w 0x1c081840b0536 0x1b04186804900ca 0x1d8c30085f90bfe 0xdc02080290c26)) (q (w 0x81c6914029818e 0xde014876315ee 0x1d8c5814041950e 0x12601486e30052) (w 0x1c8436a83991291 0x196014876315ee 0x40e01480c78dc6 0x5ee2b5857702f5))) (q (q (w 0xa43b183930e41 0x5ec1cc8720830b 0x1b8c0148763030a 0x396014810301ca) (w 0x1804072825700c9 0x19601486e30092 0xa43008257018d 0x20d40b740c78092)) (q (w 0x249a072c60f0fee 0x3614639891b16ee 0x2b4c52540e581ca 0x329c2fb80e513e6) (w 0x110c13a82b505a6 0x37c02680430632 0x15ac2bb853302f6 0xfec1cc86130a3e)))) (q (q (q (w 0x2fdc36a867907be 0x2bf4390803718e2 0x17e42ff872915ee 0x10401482810ec6) (w 0x6c02486010dda 0xa437180c700ca 0x105c407816e8083 0xef43098a830c2e)) (q (w 0x1c84638867907be 0x17fc3718af715fa 0x1bb401487630bf2 0xdc02080490c02) (w 0x1063718d7e806f 0xa60148763006e 0x3f2404740378e56 0x1a0c65740498d5a))) (q (q (w 0x151c03a85391e5e 0x19624f85d10baa 0x1a0c3918c7b1e5d 0x1962f680650926) (w 0x222449b82311099 0x13d449840c78742 0x13d449440df927e 0x40e33f81e681cb)) (q (w 0x5be08a81131441 0x1b8c57b8c750da9 0x4c41e81be82f7 0x44402800d1e2e) (w 0x312c400417b82f6 0x141c63b815c830b 0x229a0aec6970892 0x8644874189883a))))) (q (q (q (q (w 0x666488887d1082 0xdcc1b383b907ad 0x28c14e41bf87f6 0x33a0ebc7290122) (w 0x89434c41e5888a 0x7a623d890683cf 0x1d5427580731091 0xa4145420793c6)) (q (w 0x61c48a8bc1009e 0xa110c893125a 0x90442b4225963e 0x72406c42319126) (w 0x140c3a88a2d0406 0x14ac2d185808393 0x36dc64142578052 0x185c014844b189a))) (q (q (w 0xa446b425d8d36 0x21ac11a886284bf 0x8b4444427b90b2 0xa0623282be845b) (w 0x38f2149c6011901 0x14bc61c42958d36 0x30ec21d429b8bf2 0x3d3214ec6930cfa)) (q (w 0xace3a3876f054e 0x3eb202dc6db00b5 0x8402c85230a4a 0x39942698e7f0b6e) (w 0x862428a910fd2 0x110a15fc2b11d59 0x82a167cd73189a 0x7ba168c0ab029a)))) (q (q (q (w 0x3c041812d0732 0x17f47bd8b4a825b 0x2bbc39e41ef8342 0xbfe27488ae85af) (w 0x2f72182c02d0e5d 0xcb4698430d8bfe 0xc6e51187c8862b 0xc1219ec2791655)) (q (w 0x128438643458a1e 0x5540a987cc8693 0x6bc0da8dce869b 0x3c8a1b2cdc11146) (w 0xa42e98dc71b6a 0x321454143678a5e 0x1c4d48a8712ba 0x53c43a802711ae))) (q (q (w 0x126c4b285d30bb6 0x334c29780290bb2 0x267c1b2834d0366 0xc437b80010de6) (w 0x9c574437f8df2 0x1fdc41a86650743 0x184c24f89a50902 0xdfc0a98cd306ce)) (q (w 0x14bc01481b30bb2 0x44cf8365069a 0x1bcc37c80310dee 0xebe01b800086ff) (w 0xece37c80310dee 0xecc34a8489150d 0x53c107821506fe 0x126c03985d30bb6)))))))) (q (q (q (q (q (w 0x6cc29780290bb2 0x1bcc4cf8365069a 0x1be401886f70002 0x674052820a86ff) (w 0xc40148c808767 0xee637b80010df2 0x437c825f0061 0x66c3e643bb8dee)) (q (w 0x17844ae43c3833a 0x118c3798231150e 0x25c732423186fe 0x1ebc548823109f2) (w 0x26941bf84631bee 0x8c610a86f30772 0x150c543822f15a5 0x8c400343d992ca))) (q (q (w 0x1cac01386a112ca 0x1be401880290de6 0x26a443a86f70002 0x8c637989430776) (w 0x150c4b2818113b5 0x53c11f8a1d0426 0x437c80310052 0xdfc231899f0dee)) (q (w 0xeec4d483b9134a 0x8fe54382150de6 0x1a84003810112c9 0x150c39580270bc2) (w 0x8c4124824310ae 0x437c80310052 0x26941bf84630dee 0x2a1c10a86f30772)))) (q (q (q (w 0x2c841ec4101847e 0x316443a8077125a 0x5540a7834d0786 0xeec080820f0422) (w 0x437c80310052 0x1bcc1dc837f0dee 0x150c11a8bea8203 0x3c244a182b50ca6)) (q (w 0x19e458487f71816 0x383c13787d31522 0x2594001848509ea 0x1bdc00086f90062) (w 0xee44d2837f08c6 0x2a1c08080910de6 0x2e462c83ea8463 0x411880c3017e))) (q (q (w 0x4041dc86f30dee 0xd346b587cc8463 0x3c2211fc0bf0172 0x383c3e98b090742) (w 0x12140488a870462 0xc4080823f12ca 0x1bcc1dc89a50df2 0x1bdc000837f08c6)) (q (w 0x83410a82b68463 0x1f343f78c6f0b12 0x2441dc8029069a 0x1bcc080823f12ca) (w 0x8c430986a706fe 0x1bdc00086f90062 0x131432d8a3484df 0x215c00384f9065e))))) (q (q (q (w 0x24405280b7056f 0x1fac05582b6816f 0x8c430980b704de 0x8fc4b284850122) (w 0xc437b80010202 0x1bcc1dc89a50df2 0xe2205bc37f08c6 0x1be401880b704be)) (q (w 0xec205bc6f70002 0x2dc4594231829e 0x29c4000423f8de6 0x293411c801484df) (w 0x1d1a15bc15302aa 0x10d21a6c9851e2e 0x113c60d8de50d6e 0xcc6a9437f8d2a))) (w 0xe866f28c6b19ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,1094496220117393614),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,14966702233),(15,435611610307794587195790467368492967723040),(16,68623728024447678939348061541171216418),(17,71946493676246668789299004826024402958),(19,14429839519),(20,16309280983),(24,1753174),(27,16309403863),(28,589330491430653578616667070610),(29,3122240455364105195389349438561857214248787978),(30,869296994677686418),(31,136905372573872),(32,133605428207773),(35,65289410570967669760229511),(36,869294244489199649),(39,14362820694),(40,589326561757607511420547874955),(41,435805674616520401644369838214),(43,106114684543129),(45,9187573048775966113996),(46,136905507070179),(47,136905372598448),(49,14362001441),(50,41377130293830325675561129407789088942),(62,1080963428250927248),(63,136905507037410),(64,55501070142877549440903508809371344910),(66,3529421553706471058399054065303583),(70,34458075608697675058839570),(71,86871888756769),(73,122601586933790),(76,1094498968694907027),(78,7600896314764337471503),(87,999913480378261639),(91,16644300855),(96,932341341542989959),(98,67103463608377689448333345),(99,105563586428961),(101,9187573048773214306472),(102,117658348617879),(103,12322785372643577421855),(104,1080962878159519856),(105,869290946961055897),(107,4584314844855425441466253473742865),(109,264946674421302480245042307086),(111,8855365002463449587776),(112,136905506881705),(114,8855274878243026100282),(119,53198639728292136364368008),(120,15237492522483032907790),(123,239478555724302879372056982676053456799775627191435274),(124,8892375601248845799566),(128,136350113316919),(129,9187564045424129581225),(130,127242468005662085500534803),(131,73450656238788712510881960),(141,16712081497),(145,136905036882101),(148,8117346603139205382289),(149,1071953480082858126),(150,4462655047742850250367179798225035),(161,104576031409769848825667615),(163,118477903405421912725274630),(164,136905506914492),(172,12986944727088460570656),(173,117657945956491),(174,596756015898594085573387427979),(177,5760432126540293277546574053056535),(179,716158662817660982),(180,1080992017700995275),(183,136905506381971),(185,6678442016945168629896),(189,601707775981957633178883948712),(191,16711778457),(193,279803768244540444497489870862),(194,13023910258534991126560),(196,711654513232322590),(197,75264598415575463587381416),(198,117658348617751),(203,73450656103665879947215002),(204,594281946773462707135102500895),(209,1094477525533565062),(211,58035339135439730027274273),(222,3579078221848289452046),(223,73753441195095974198337717),(225,5608242579709280641038),(227,123314123386405014953541657),(228,8701433523733667265032464413892622),(229,8966135555948537143477),(233,1116998271308333089),(234,136353804320784),(235,8228040583872667443215),(236,66800826086393288456257672),(239,12322780866295170981919),(240,13758734493),(242,12323321301549594304543),(243,34155069282443883503108113),(244,981886976972283931),(245,66496823744058005826723980),(247,986376289995956359),(251,3579082724901046706193),(255,10551974491763392094230),(257,12987016787981905428497),(259,71939277594334893908287686),(267,10551929455767118389273),(268,34156102417216046910119953),(269,34155069282441135797829663),(271,1012654900665982928595003195398),(272,708176664100139236426242064415),(274,8966113033551817031834),(278,702614322790277145),(280,8191322748760469225625),(283,83572547919905),(287,16643448862),(295,13577794536283740971088),(299,1094492921246458006),(300,14508844018487257410486286),(302,1094503916497346698),(303,16309428439),(304,91819019944070),(305,94018043199622),(306,98416089710726),(307,124804368777350),(311,16711876722),(312,92918531571846),(313,95117554827398),(314,99515601338502),(317,864776900562919448),(319,12987016787981637378080),(320,136128400686889749762659555718424179056646),(321,16242262243),(323,8117382631936224346265),(324,747788327911460538984306098190),(325,2031858),(326,1004398935513636999),(329,15772344479),(330,133606434980006),(332,869298093920854161),(333,1094495120403849351),(334,8892389113700082729166),(336,589328375662908828270603133070),(337,8855301930079440609313),(345,1121528814205943982),(347,64985629549024475609833505),(349,7932807100959110078600),(351,128102769434758),(352,136905506914477),(353,10994736874783114616842),(356,8781708621217057087630),(358,1058458625931436205),(359,1094503917369893068),(360,67101286662872519668801671),(363,579418808948415062281202778248),(364,1414234198319259674),(365,1053937981860438154),(366,1053944578930204810),(370,106114214731921),(371,1080967826968477808),(372,118761685901462),(373,1053941280395296874),(375,136905372598445),(378,65289927066290934544212104),(382,564565645203929936007949082760),(383,1080950779504238625),(384,8191196629279070929041),(386,8781650092566124880007),(387,95660800303119),(388,999917328266371207),(390,15772344527),(392,36271648728984866989113378),(394,279805884528870633537433624608),(397,542266100106548402828392579100),(398,13825138766),(400,8670974135570443640989),(401,8929282580402863816843),(402,1982678),(403,129206643695786),(404,8117283551094550700171),(410,129206509478058),(414,1080969475833340048),(418,72846562281873420386967687),(420,1121530462869135549),(422,9187564041573959565480),(428,8892357570357997478059),(431,9150639005139001606187),(432,711652310518341665),(433,264946977058585738679398146062),(434,8966144560948835508374),(435,73450582456316566384623762),(437,136355548889143),(438,827011049595584393299989028878),(440,71939720181063231424790694),(444,102266662445202),(445,73451025250231382111993990),(446,133052988022930),(447,8892348579104010395825),(448,2434136767347830231678982132613144),(449,34155733468823776454246414),(451,5801279234161443803774831741747232),(452,16644964464),(454,12765583798203610259485),(455,72542670462362300680831088),(456,128150416794022560659816468),(457,133604757184693),(458,4949452671064026619587861047271456),(462,19647073926784454924361742),(463,72543408422209337580191886),(464,71939499000299774629232808),(465,1059696320886729280101571313679),(469,66496823744058005491163275),(471,15973671026),(473,67101286662874168734916747),(474,16712097881),(477,1974327),(478,136352327991353),(480,136903694090294),(482,4464548965583463874585),(483,57491443542417847953778846112267059206),(489,1071985919098724522),(490,1585388571379499040),(499,12953297041),(501,73450877460084016599351430),(503,1085496717980836013),(504,1121528264315601077),(506,869297543829495962),(515,711654513232322591),(522,1099010266178789563),(526,711654513232846881),(532,10604142622),(535,8781492448434943303819),(537,133606502392010),(544,136905506881749),(547,1468220762355195910),(555,111230030769548350676860982),(557,1657386792527667271),(561,16644784218),(567,1094502817254269129),(569,16711819465),(571,579423041812259350695612891274),(574,1751947538879537158),(579,2028466290842674116885172300431366),(588,972895730904719498),(590,70730351788226114403623059),(593,968376734893449369),(597,136353804828750),(599,1753203),(601,131955757547575),(603,9150566947541339070491),(614,7932964730244871307328),(616,67101286662872519668744246),(622,16107880560),(623,10552249208591949676558),(625,72846193346994698733568198),(626,936862535504150670),(627,117570471175457090184601610),(637,1753143),(639,67101286662874168734826550),(645,810742502202245148),(646,9150638968849547518027),(653,999905232698990749),(659,12470512451469814947858),(669,1012669107979486760398422941730),(671,71939498793112199188775054),(673,16644276252),(682,869297544030838929),(683,10201260056),(684,932341339932188702),(685,310374409171451304110629795672867597443086),(687,27506087995559712257204238),(688,12322825909438941618190),(694,105563317993505),(703,564567761230167837053526679699),(710,810742502202146832),(711,869297544500707496),(713,136353804386393),(734,27808651518889292021841934),(736,1099011914909606109),(737,702645114417979425),(738,54408008319310178454085665),(739,927828394320977935),(740,133055739748507),(742,279807093454649707523289243680),(743,106114483216529),(754,70730351788226114403811475),(755,2398346975798534291481),(757,68916963058801972490772634),(759,118761685508231),(761,86865781112865),(771,999919527357014173),(780,65289410557456870878118033),(781,106114617516192),(787,11843246592869267939359),(801,1621361843598065704),(803,10551893412126692392977),(807,129756399468732),(808,11585037196439035723823),(809,102815747006621),(811,1117024664621220008),(819,102816283877533),(820,5801155429879026014521381324292113),(821,130305953980587),(826,9150566911255912357917),(827,1058449279075737739),(829,32947139713123221101887532),(832,7121154864762405003294),(835,15705227370),(840,58035339139943329654644769),(850,932341891634380939),(854,86871620321313),(857,130307765969102),(858,1099010266178789557),(860,596759038692817022555247984820),(875,116010960453811),(878,9187573042178359443655),(884,586850375942205011821372760096),(885,7600761203479598972961),(886,105563720744993),(893,1837534626315943990),(897,1121530462869323975),(899,1020099166546597742856454406176),(908,827016490425324027076103684110),(909,14698602671),(914,105563720712225),(915,94904624852840169098043423),(918,14351864145614343323654),(920,14499438098204019736582),(921,5608458770086332391440),(922,14942159955973048975366),(923,15089733908562725388294),(924,15089887040847405711394),(927,3514655),(928,3547451),(930,3579078226246335963158),(932,14499591230488700059682),(933,136905372598477),(934,1080981568514555993),(935,23879015370789649801011222),(936,3514641),(938,118211460325578),(939,104576031436796394391986205),(940,3449113),(941,3514649),(942,3547417),(943,131955220938833),(944,3416349),(946,3547421),(947,3023135),(952,3547423),(954,14499591248083033849922),(955,136355549724784),(956,3187015),(959,136902486646953),(960,869298643475431520),(962,1876188),(964,3481903),(966,106115020218513),(968,10551974489564368805902),(969,68915892953972218776461451),(970,3579082724898160984081),(972,118479157797546218477649944),(973,8855139800492855271457),(974,3383611),(975,1089996466230231208),(976,136905507086517),(978,932333094467453063),(979,1121529913180389533),(980,1121528812729139352),(981,3350845),(982,711649014735487006),(984,1121529913918906547),(985,8781650092016235233422),(988,3547457),(989,3318087),(990,9187573055373908082865),(991,8191286719963450228881),(992,133053457735850),(993,73450434882363977245188246),(994,1080944184179867760),(995,15052993570294320398402),(996,702641815480746012),(998,1116972981198831736),(999,869298093518225553),(1000,120409074057373),(1002,3481935),(1005,1121528264315543731),(1006,8634058129426297249996),(1007,133605831139541),(1009,842260551895662620),(1010,1094495670428688586),(1011,1053922586415644778),(1012,3383643),(1013,124259243778183),(1015,1094493471136538771),(1017,132506923630800),(1018,3579064710499651502097),(1023,2842959),(1025,990912328102273183),(1029,133606435258534),(1030,990912328974688403),(1032,10551803340134145040398),(1033,73450656261288018413158559),(1036,1058448728514674830),(1037,869298093518168209),(1038,8191286724913870004363),(1040,134156593750236),(1044,8633923006042299809964),(1045,8633918497494601515146),(1046,72544182901655031775617067),(1047,34156139261156903793066016),(1048,73451025178174335816687755),(1049,133605831188693),(1050,3383659),(1055,16241639454),(1060,972895730904678534),(1061,9150675063626324959439),(1063,106114483200145),(1066,74962367010205354209509526),(1070,684627416971264024),(1078,136904365695145),(1081,986375740105891990),(1084,24181431311140196295327758),(1085,1121529911972421813),(1088,549711572035007005252333518987),(1090,124807254859944),(1093,117658348314654),(1096,75264598438094561705885883),(1098,1099003118413635752),(1099,23879015370781403396653070),(1100,136905574195369),(1108,1117012018358452376),(1109,86441110935733452277014553),(1112,8191322758108935348359),(1114,16376365229),(1115,136905506881717),(1117,80273610948662),(1119,837768498281513018),(1120,864771402066083904),(1122,927840490828922958),(1123,589328375810487283360663724206),(1125,279803768576604378913216659487),(1127,8744756611016581292186),(1128,80273610948704),(1129,515043509754858294182025461899),(1131,1974494),(1133,8412683683694915084441),(1134,71939757029513726859141135),(1135,589330189051624734467613622470),(1137,1292583126337929242),(1139,14898610222),(1140,133605428306101),(1141,34156139369260888915304480),(1142,856711332602670283501880361034),(1143,986391685037899935),(1144,53199119357155448965939336),(1145,34155733468823776722681870),(1146,10551785325185745502233),(1147,279803768576604364068803043350),(1164,1116991675178483767),(1166,9150666055327558607046),(1181,1058467422225785007),(1209,29319845682389375690997777),(1212,968361891486441614),(1218,1026919682631073959),(1219,616559425727779627280248471584),(1225,1026919682631098536),(1238,1094495120471548102),(1242,12322934001327489499206),(1243,125359158403281),(1244,3383583),(1247,70730351788228314701971594),(1250,10551947470165694996502),(1252,1292568830941724704),(1253,837722313356206107),(1254,1117012018828288152),(1255,133606435258566),(1256,1026940026482163865),(1257,3383599),(1258,12986944725439260139551),(1262,74961592138866218084008086),(1266,1026940026280878283),(1267,589328375662890811123247399054),(1269,1026937277300465809),(1270,8412670174545636294795),(1271,8412692696942423695502),(1274,11806425149669892284448),(1275,8855419025868775497821),(1277,7121163875264222076958),(1278,16644751456),(1281,10551947470165694996494),(1283,1067475172176052429),(1284,2031703),(1285,2031830),(1286,11142315338119512449038),(1287,105563720646689),(1289,1094477525801844870),(1291,19647258443765338347929626),(1293,8117436675131752792204),(1294,1026938926433222798),(1296,136905506832562),(1297,986376289995858059),(1298,968380033428299918),(1300,86441553765684210439553055),(1301,132506923532469),(1302,3514721),(1304,8191268687422998847627),(1305,29319845686888028321480733),(1307,2892123),(1309,3416379),(1310,2580767),(1311,6862904954082770862138),(1312,120959232483488),(1313,120410416455834),(1314,29319845722916825407553568),(1316,1094495120471548039),(1317,16644685902),(1318,968361341193633816),(1319,14362869824),(1320,1094502817254269082),(1321,14362591262),(1322,3547439),(1324,999917878961037335),(1325,106114617548960),(1327,125359158419656),(1328,136904834940982),(1329,133606435012778),(1330,14315123807345938333762),(1331,1876156),(1332,136353804435486),(1333,16644292638),(1335,8191196629828960985235),(1336,16712098008),(1337,1058466322848465038),(1339,106115422896282),(1342,1589797059895279630),(1345,16644571200),(1347,2031712),(1349,136905506963634),(1350,133606502391978),(1351,986406526632845459),(1352,3383631),(1353,2892111),(1354,29319698112943135964528654),(1355,3416411),(1356,136905507012824),(1357,2744607),(1358,24181431293125797785845777),(1360,999886538987937931),(1362,29319661219454985995280398),(1364,19647110820264355939139598),(1365,9003105606939157643476),(1367,9003105611335123452051),(1370,16309330130),(1371,14508844000472858901004302),(1372,7637740263871517638790),(1375,594283158134581366046397169806),(1376,3481969),(1377,1071985918696046765),(1378,131955691233424),(1379,999913480378237063),(1380,986394431937814670),(1388,8191075032088930558091),(1391,50780788071051228687237254),(1392,986375739971518560),(1393,29319808829438023770046493),(1394,8818597626656576594058),(1395,1116976274834137143),(1399,1053939631262097546),(1400,1071985919098216587),(1406,15839494325),(1410,11142189231282564972561),(1412,3416427),(1413,67101249760372774411485280),(1416,14764843069),(1418,134155184119995),(1422,102816283836459),(1423,1094495120404332698),(1424,118211393175694),(1425,999917328870465671),(1426,68916963067816319242567830),(1430,134704738697353),(1437,16712106089),(1438,869297544030929050),(1443,12987016787981636993041),(1444,71939277553793147855814795),(1446,8966117539351138853014),(1447,1099010266179010764),(1448,1089973925906169995),(1449,999917328870744214),(1451,786519),(1452,279806791223248854758038175773),(1453,999919527894032538),(1454,981871590654828571),(1456,130855911104678),(1458,70730351792736862400528588),(1460,118761685926095),(1461,34155733486843123370377230),(1464,2312459641490674747247342876098591),(1466,104576031414278396255133725),(1468,106114483224721),(1470,1292586425275514912),(1471,29319698112917294823981070),(1473,10551803340134145040406),(1474,118211594543254),(1475,8781650092566124912779),(1477,29319845736440270149648410),(1478,1071985919098839245),(1479,29319698112943136233275424),(1481,12953321629),(1482,29319698112917294823981078),(1483,13577312604388730871887),(1485,12987052816778052313120),(1486,106114214789265),(1487,9187573048775831920855),(1488,7121159369465101688971),(1490,5903647236803349586055),(1491,12953297049),(1493,100949475383920686996774982),(1494,999901932352168093),(1497,16712081601),(1499,111225344855148633803726895),(1501,136905574195416),(1502,136905506963666),(1504,10551929453568162258970),(1505,16711876777),(1506,136905507045596),(1509,36574175444396339576037408),(1513,16175161566),(1514,29319845686895725909377038),(1516,8191340772507713495179),(1517,133606502260949),(1520,9187573053174482428104),(1521,1071986469458690123),(1522,869297544366366874),(1523,136905372827856),(1524,8670969628123868012742),(1529,8191286724913870004366),(1532,711652314142883979),(1539,981886983818403975),(1540,34155069322960886986653713),(1541,129757137608891),(1542,999917328870326407),(1543,999919527893639322),(1544,247606446115881701997610811420),(1545,1292568831210225696),(1547,134155184070813),(1548,58034269170230913495998497),(1549,127558517186767),(1552,8191322730618527293575),(1556,47153494035810483368894497),(1557,16711876821),(1558,75264487762133718606119112),(1559,999920078253801499),(1560,8377184878184582828580199610146858),(1561,34155991687204313848217632),(1563,62871558931738411075223692),(1564,999917328870269063),(1566,29319845722916825407553565),(1567,136352328040481),(1568,100957333602311148436799560),(1569,16617053865335653605904364094353457167),(1571,125359158263965),(1576,8597155608787634299030),(1579,999917878961135687),(1581,106114684551325),(1582,73148203422957272563351750),(1584,8892330556458291216526),(1585,70729060313450381449445510),(1586,1121527164267323593),(1589,1017931727178678406),(1590,8892402627796627103889),(1591,133605830647955),(1598,1026942225773945031),(1599,8191345281055344517259),(1600,1925342),(1602,106115422830746),(1606,999917878961684615),(1608,1089973925570625682),(1609,29319845686869884500394006),(1610,103916332540050),(1615,70729097265498520244568235),(1617,8929224050653963935945),(1618,999920078253408331),(1619,134156593627341),(1621,16712106073),(1622,1982551),(1623,1121521666105204940),(1624,8781695138458674839758),(1625,1121521666105114777),(1626,16712081624),(1627,16712007861),(1629,136903963140277),(1632,1089974476467503274),(1634,129207381631133),(1636,136905372663977),(1637,9187568544076625797321),(1638,932333094467477639),(1640,74962256325243355343700102),(1641,1094495120404078731),(1642,73450582456301171074187318),(1644,73450656243293413999018188),(1645,1818831),(1646,12987052816778589241376),(1648,8929206035155875651785),(1649,9150648031032437604531),(1651,8855279415932480438384),(1653,123616834470152191827386402),(1654,106115422896298),(1656,10551929453568162258958),(1660,12953542816),(1661,8966117539350199099539),(1662,1121528812796502221),(1663,999917878961627271),(1667,1089990971155439762),(1668,12953550881),(1670,118211392790675),(1671,12765561280206010277919),(1672,1794255),(1674,16712106153),(1676,63169953139549035506647062),(1677,34155991763780352463994912),(1681,16711876789),(1685,75264524673631866286899405),(1688,34155991763778153507848224),(1690,16644915306),(1691,74962367014719950161510598),(1692,116009685147786),(1693,8191322730068435910791),(1695,16644694215),(1697,35737752051741),(1699,68916963067818518601416854),(1703,39549279508159773321316679840215187594),(1704,1004388484850630684),(1706,29689028780049),(1708,981843547941068854),(1709,240188176272882659873069162527),(1710,29319808829428677921341469),(1711,11806208973589042167833),(1713,102816485294234),(1714,98967590600758),(1715,11806353092076122857497),(1716,120409073991837),(1718,589330793994077818007768629386),(1719,133605831155925),(1724,981904030141407378),(1725,71939720181062681064751242),(1728,8892402596457726746766),(1730,8855419053355559501905),(1731,119861331779735),(1732,4827792908710909820252891741536394),(1733,29319845736440270149992480),(1734,842260551895662646),(1735,1022423230030520473),(1737,86865042743321),(1738,1094478076094660755),(1740,869298643206905910),(1741,8117414157133615882380),(1743,932325396946477110),(1745,106114684543121),(1753,134706416214162),(1755,8191327264457341853834),(1757,73450582469827918042906810),(1758,1818670),(1760,8966144560948835467414),(1764,1094498968963571890),(1765,1094498968963571893),(1767,8966135553749580988562),(1769,136349642842136),(1771,1071980969417097350),(1772,11806208973588706598929),(1773,999886538719502471),(1776,968376734960574611),(1778,124259244040358),(1783,1098998170074448028),(1785,1876088),(1786,15369691343),(1787,96718234826095207838384153),(1788,1071984269093101734),(1789,130857051480199),(1790,999917878962102422),(1792,120410080534685),(1794,810742502202212376),(1797,7600896314770914394139),(1798,14631485530),(1802,7600923336362504347663),(1804,1121495274805854263),(1806,8892357580804700209309),(1809,71939498793112749145948328),(1812,846779545893986443),(1816,810742502202261534),(1819,102816283992218),(1821,8781668110263102259334),(1826,995415378779332754),(1831,133056477839526),(1832,1080977169931051089),(1833,716157561896435770),(1835,9150566928848098377817),(1836,1818799),(1840,12953493664),(1841,12322906976431257542726),(1842,12322906976431257542670),(1843,8191322730618527391891),(1844,129208187142310),(1847,136905507045564),(1848,648561780674912271),(1850,106115422920864),(1851,1099010266178748588),(1852,6530908598401405993108),(1854,67103352950441140932509842),(1855,12765628834750780792858),(1856,1004399485672153223),(1857,8670969634721742692491),(1859,12987016787981905813536),(1863,12953542832),(1864,13355929156955920621615),(1865,16712098027),(1867,74962256311732560085754027),(1868,8412701704141543784598),(1873,12953444525),(1874,1071953480082833547),(1875,15772401839),(1885,896308694488260742),(1887,132505916514461),(1889,1080977166776803382),(1890,869293696008462390),(1892,927828388281180175),(1893,121510732152860),(1895,716156463526002742),(1896,65592121861922765657014416),(1897,119311374590104),(1900,7600761199081552486428),(1902,130305752514731),(1903,15973703839),(1908,16712098024),(1909,7084252339176946802713),(1911,8191075032089131860107),(1914,71939794188743396533059756),(1915,136125575894832257351907518491613175422997),(1916,12953313437),(1917,106115020087453),(1922,14362239072),(1923,12765628834200420999194),(1924,13355924648408021327914),(1925,1085498366040080557),(1926,1085498367650693293),(1931,124806650757288),(1940,1012654900665982928595003260938),(1943,129758144315562),(1945,1044953322795352199),(1947,71939166783244619765596315),(1949,102816485359770),(1950,1121530462466654360),(1957,98967590600819),(1959,134156257861819),(1960,1121528813534380079),(1963,1053944571010342955),(1965,98967590600800),(1968,7896044219949998620695),(1969,100953939941839588544659470),(1982,11806425149670160719904),(1983,11806208974138932191257),(2002,8781492448434943303822),(2004,8966117539901095764115),(2006,212947450041573385342862573574),(2010,16712106225),(2013,10551893420373096783894),(2014,13577312602188029632529),(2019,16175055023),(2020,106115020071065),(2023,86441406191725022686732313),(2027,16710836311),(2028,11584825526706189361181),(2029,133606502219964),(2030,16712097961),(2031,9187573047676253159636),(2033,29319808824921777947009053),(2038,8781695138455990157479),(2039,67132504457827065467285634022837059613),(2042,8892357563211104788625),(2045,16644522042),(2055,8855419025868774957083),(2056,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32521d8c7b30885 0x1b6c5de86d30a66 0x14cc0a98b848773 0x27bc05f80b904ce) (w 0x6cc13340bf8c42 0xd945ad815502a6 0xd9631080290a5e 0x27ba1e1c2410765)) (q (w 0x522061cdf50186 0xf6600183b98772 0x54c74c40c38186 0x14bc6e781af156a) (w 0x37d435088c687d3 0x168401483d9086b 0x1bdc00083c907d2 0x1be401881f5047e))) (q (q (w 0x1bdc00083e90186 0x7d411f85a10792 0xda061c6f90062 0x1bdc21dc0010d46) (w 0xda21fc6f90062 0x1bdc00080c300ba 0x7d411f86f90062 0x113c6fa83b080bb)) (q (w 0xec61218eee8187 0xa45b4852b0185 0x1196381857c8893 0x32bc22186dd0af9) (w 0x301c10444698052 0x399a05ec0bd029a 0x1804018446b8c02 0x4f6099813d0426)))) (q (q (q (w 0x80a23dc249041d 0x2f52101c32f14fa 0x17642e984810bb6 0x1fdc1ea85d088ff) (w 0x7ec43c89b90902 0x20621eac47f0302 0x11da23fc033005a 0x71a23bcbf300f2)) (q (w 0xa9c734421f843e 0x1a846fc42a7855e 0xdee34d837a8913 0x81a0aec43902b9) (w 0xdb4323448b889e 0x1a84245436d812a 0x127e2ab88668917 0x128643583610c02))) (q (q (w 0x219a14ac2950001 0x177c53244c58df2 0x11ac42e44c98bba 0xca2269caa11842) (w 0x154c09644d9825a 0x1312096c19d0652 0xd8410a885f09a6 0x21ac209827b0942)) (q (w 0x11042214237846e 0x1fc000427b995e 0xca62f88a1a80ff 0x218a1b0cdc90001) (w 0xca21f3c23707ce 0x2b240d0885d00ce 0xf9c35681ef151e 0x19e10a823710c6))))) (q (q (q (q (w 0x288c6108a8f10b9 0x17e4033841d0b86 0x2033c86b042a 0x18220f7c85f0dee) (w 0xeec43884f5076a 0x39fc3f487f7016e 0x2c84531886510de 0x21a42f0885f03de)) (q (w 0x1d40c08a3110d6 0x308442e80a5041e 0x7be1dd885e80eb 0x16f42428c8110dd) (w 0x21940f7887109ea 0x8440c780910166 0x1d46f0815310c2 0x85442c841d0bc2))) (q (q (w 0x19e033886910d6 0x1d642080951205 0x7be42b809512c9 0x22cc42b8227131d) (w 0x3a3c17d8fda8653 0x39da1dac32507ee 0xed41fb86db1d26 0xc9650583251766)) (q (w 0x2bba1dac6030f7d 0x1b6400043e7801e 0x13161fb88288943 0x33b2269c6e30001) (w 0x1ef400044e9993e 0x141e7f686388a0b 0x2287c6e30d69 0xc5e245119442)))) (q (q (q (w 0xa9e2b882a68a27 0x39c228bcbb307e1 0x293a28cc9031d8a 0x193465845218052) (w 0x17043c28a710316 0x148e01487290db6 0x225438f868f00b5 0xa43108f17110a)) (q (w 0x151611b88628a73 0x151e00d80b50c09 0x1ca41a383410a7d 0x155e03a8f628a7f) (w 0x210a1fcc3f91e2d 0x246c45f809706ae 0xdf22b2c3f70812 0x8fa1f3ccc107ce))) (q (q (w 0x6c464283590f7a 0x7d42b28a670a32 0x524366885486b3 0xf6c0018201162a) (w 0x91c1ac8aef11de 0x159427483e7006e 0x163a01bc3250606 0x8062e3835106ae)) (q (w 0x9244214037806e 0x27648d809d012e 0xdc10082930649 0xf242b28423013a) (w 0x40437b8504806f 0x9f428c82f90122 0x2761a883530b8e 0xbec37b8a8d0001)))))) (q (q (q (q (q (w 0x27413e851905e2 0x4061578ee8813b 0x1b7c7da8e930a1d 0x292c08088c50403) (w 0xd742874293813a 0x8fc01488411902 0x28c04b82011416 0x4042c642018526)) (q (w 0x28c11f8097013a 0x40610085190526 0xdc71883e907b1 0xc408083571e2e) (w 0x80428c86f9047e 0xde04e82930146 0x13bc484822f1a61 0x190423c88d30b12))) (q (q (w 0xe6c65b80690e1e 0x108c42f810d1176 0x24441078c210422 0x924512860110fa) (w 0x210441f8efb06ba 0x240c28c80970146 0xa2c65686f70062 0x24418f80370002)) (q (w 0x2762978000806f 0x2080c3730001 0x1b7c000420186ea 0xabe36a80008527) (w 0x2178c6170001 0x1b0414142f99426 0xbee36580008507 0x21a9c6cf0001)))) (q (q (q (w 0x1b041be43598d92 0xdce36d800086bb 0x21bac6e10001 0x14b4000437d8a56) (w 0xf66360853c8737 0x21f3c5350001 0x1b3400043e98a66 0xdde1bb800089d3)) (q (w 0x2282cb1f0001 0x1b0462e4519978a 0x14b63ef80008a57 0x2297c9cf0001) (w 0x2f6c00045339066 0x10ce21980008a6b 0x229ec6c11945 0x2e7c0004565935a))) (q (q (w 0x15ae55580008acf 0x22bac8b70001 0x1b04665457799f6 0x160e3608ce08af7) (w 0x22c5cd370001 0x373c000458f9ade 0x167e6e580008b2b 0x22dbc6c116a1)) (q (w 0x1b042e445b999aa 0x17066ca80008b7b 0x22e3ca8b0001 0x39bc00045c99492) (w 0x175677480008ba3 0x22ebc87b0001 0x2f8400045f799a6 0x182e52880008c13))))) (q (q (q (q (w 0x230acdc10001 0x11bc0004617955e 0x5260a4800088df 0x2310c7a70001) (w 0x3ea400046239d26 0x18d63608cc08c4b 0x231bc6c10f3d 0x1b0442546399026)) (q (w 0x196e3d880008cab 0x2330c8310001 0x1b04145466398de 0xe00180008517) (w 0x2336cdbb0001 0x65c000466f8fca 0x19c666c8000832f 0x233fc7ef0001))) (q (q (w 0x1b0472743eb87d6 0x41e08380008d0b 0x2345cfdf0001 0x2a64000468d977a) (w 0x1a663608db28d27 0x20e5c1cb0001 0xe4c00046bb9016 0xc8e36083228727)) (q (w 0x235ec7a10001 0x1b0464846bf9122 0x1b2e3608d068d93 0x1f02366c7c30001) (w 0xb0400046cf8d82 0x5be0b780008583 0x20dfc1bf0001 0x32c00041a38346)))) (q (q (q (w 0x89611280008197 0x2368c8e90001 0x62c00040418082 0x38607080008317) (w 0x2014c0290001 0x1b0403240998132 0x5ee0bd800080cb 0x212fc25f0001)) (q (w 0x97400043b98772 0x16e02d800084bb 0x2167c2cf0001 0x11a400040bf817e) (w 0x1126224800088d3 0x2220c4410001 0x95c00046c1969a 0xd961b2800084af))) (q (q (w 0x21b3c3670001 0xdec000429b8536 0x9ee13d800086f7 0x2369cfdd0001) (w 0x144c000450f8a1e 0x148629080008a27 0x2291c5230001 0x18042c240018a72)) (q (w 0x2c65788488a73 0x19d44c746d5801e 0x1b6604e89be8ceb 0x154c0f183990261) (w 0xfa42c0811902e2 0x54c6f083770b82 0xd0400841198c02 0xc7c20c4131868e))))))) (q (q (q (q (q (q (w 0x78e3018cda82e3 0x240c53088eb1211 0x1b6e28f81428aa7 0x2c2a36ec23b046d) (w 0x13d45c746df9842 0x1b8e37b88fc8dc3 0x243c4888bab1205 0x13fe76784fe8e07)) (q (w 0x9c68d83071e11 0x362c44d845f0d86 0x3d8c2428b750042 0x240445c890f0e06) (w 0x1fdc41a87e91522 0x240c27a85890c1a 0xa9c74740219222 0xa5c00f88ff0e56))) (q (q (w 0x3cbc0038637056a 0x8449d82cd0d36 0x2f9c3aa89111206 0x29542f68123120e) (w 0x8bc30688010f72 0x217c26384bb1212 0x16242ed85a9195e 0xa2c43e890d136e)) (q (w 0x359416286ce803f 0x32ec39585710efe 0xa2c00f81238d46 0xb363478828854f) (w 0x1c8a183c3f71816 0x32ec406835d059a 0x17e44868caf1902 0xe543aa8902859b)))) (q (q (q (w 0x130c25e87171222 0xa4434243958d12 0xe5438e870908aa 0x23fc16683ff1aca) (w 0x32041ae88bb060e 0x16242fc880d18fe 0x32bc65d8909000e 0xfc4884291921a)) (q (w 0x29147be831f059b 0x1ee41ef83f711fe 0x82183c60d1002 0x1a2426184bd0eaa) (w 0x178418387230d06 0x7c2c48291120e 0x243465782a7000e 0x16a442f8909045e))) (q (q (w 0xaca00fc28b10fa 0xa2c14180218d12 0x290c13f89028523 0x1edc4838181145a) (w 0xcb47be8d5d142e 0x162411a82911222 0x3d5c47e887d07ca 0xa464848007003e)) (q (w 0x241c516818f0745 0x124c488827f11e6 0xc9c3f989030902 0xbcc38483351e5e) (w 0x2bf4391871d0822 0xa2c34184130b12 0x23f443e83e5046a 0xc7c19682cc854f))))) (q (q (q (q (w 0xa2c15385db187a 0x162400382911212 0x7c47e887d07ca 0x178438d89068523) (w 0x58c0ff42a790fa 0x9c44d4163830e 0x1dc43b2841702c6 0xa9c30688010f72)) (q (w 0x8d414585a910be 0x23f443e83e50b12 0x58e1488909003e 0x58c4868caf0515) (w 0x8d621b88a882c7 0x20d46188b111d21 0x60446787228523 0x1b141e583d107be))) (q (q (w 0x20043fb87410522 0x10d47ab890304fe 0x243452f8e59000e 0xa0c48788fd0b12) (w 0x2424117801f0bf2 0x16844868caf10fa 0x10d2148c28b0b4a 0x2d6448185ff1cb2)) (q (w 0x2ecc4888291120e 0x7c47e890f0506 0x168443e8909045e 0xa460b188ff0516) (w 0xd2c3c688dd1c45 0x1fd427a8841037a 0x2d7448189070efe 0x17fc2fc85711136)))) (q (q (q (w 0x16244868e59004e 0x2ecc488869b10fa 0xad42408f2e854f 0x1d043f483d1071a) (w 0x1b1c30688010fee 0x63e0c78ae30bc2 0x63c48385f900c9 0x23f42c48683054e)) (q (w 0x8bc0b188ff003e 0xa2c657887d1212 0xa2a00fc291121a 0x7c42f80658b52) (w 0x194257401f895e 0x3f3c2c88b7c80cb 0x21f4117890882c7 0x109477d8ec4831f))) (q (q (w 0x23fc420887d0816 0x8ec11c822f1136 0x217c48482150446 0x108c2028ec48523) (w 0x355442042a79b46 0x242215ac215054e 0xad444d42cd843a 0xad66a188ff059a)) (q (w 0x8f444d8ef911fd 0xad443e8909044e 0xecc18488ba860f 0x18040a785a705ea) (w 0x49445d42f5809a 0x3b3a193c3b30c32 0x243462383271542 0x5340ee8618864f)))))) (q (q (q (q (q (w 0x2434623832705a2 0xb4405581d8829b 0xc9e0418ece85a3 0x134219ac20b01d2) (w 0xb440b38335014a 0x311c026814d136e 0xc9c104414d921a 0x24520ecc1d901d2)) (q (w 0x39c29f86f11a46 0x24341048ecf0106 0x81430c42d18162 0x7644db82d103ba) (w 0xc40a6801b0162 0x2434623804d05ea 0x17cc5c988fe809b 0xc1c420804d029b))) (q (q (w 0x85414882b510fa 0x53610a814c809b 0x2ac0b381eb1175 0x37610780dd014a) (w 0x37606e8ddb02cd 0x20c0ed8ecf02e9 0x37606e80e9066a 0x37405280ab09fd)) (q (w 0x4a41438d6481bb 0x12e021804b02ce 0x82429f80ef1d9d 0x3592074c0b1050e) (w 0x5cc486853f11e2 0x3a40b38205051a 0x12c06e801b0162 0x24340268215029a)))) (q (q (q (w 0x23fc153889a8097 0x12c43e8d43059a 0x63c42f404b842a 0x8ec484404d8096) (w 0x12c42f8ef911fe 0x12c42f8d93009a 0x13606d890e8097 0x12e02583071081)) (q (w 0x6c06ec34b084d 0x23fc1de80f681d3 0x282c145800281df 0x26e4548836c8253) (w 0x19043228456829b 0x5ce2458a0a82cf 0x8320c7c5f90af9 0x12450741d9833a))) (q (q (w 0x6c2a38d808093 0x77637881d283b7 0x52102c6f900c5 0x12a104c8d1044e) (w 0x192c34942278dee 0xa460fa8406850f 0x11ac5508c211181 0x8ec11642a78c02)) (q (w 0x8b47758936845b 0x1804033422d8a8a 0x1634119850a80cf 0xb3c4868670856b) (w 0xb3648685e90bda 0xd84331810f0c29 0x3fd407542d18b2a 0x13d427b89111082))))) (q (q (q (q (w 0x11bc31d40eb921a 0x15942c7868d0b62 0x6e42dc81510066 0x161c48682d10ba6) (w 0x7e217ac09d0052 0x200459287710266 0x1624484860d0bda 0x6d42dc889b0b92)) (q (w 0x274014804b0372 0xc1e2ed890d05a2 0xa459180350c75 0x27448686150c16) (w 0x22ec2fb8366864f 0xb441b08377064e 0x6041834327921a 0x3ac5c74307864e))) (q (q (w 0x110c4818909097e 0xac2c4858f13ca 0xa6c2e4844d08a2 0x12040dc84450b72) (w 0xc1c33785d305ea 0x12c1b0859f05a2 0x3ae04e8029121a 0xbc45b28d19158d)) (q (w 0x303217ac5d30302 0x2442183c09d0052 0x8d44818be704fe 0x13bc17a8ac7140e) (w 0x26e448487f7172a 0x5440aa889b03f2 0x17242c483070266 0x604075804b0536)))) (q (q (q (w 0xbd6014809d0ba6 0x2447648d7b11c9 0x240c36688970c66 0x1544221848d0926) (w 0x1b04157844508da 0x434089889b0b0e 0xbd445d8625035e 0x174c240818100ee)) (q (w 0xa4486804b0cde 0x297c089c0eb013a 0x23dc47242af921a 0x99c44d8b231e66) (w 0xbd602581b9036a 0x396447f8fef11c9 0x17dc6208c850f76 0xbd428286d90902))) (q (q (w 0x22e448582cd093a 0x1ee427a80eb0aba 0x9fc3fb8a911002 0x12c2c489031212) (w 0x169448a846f08b2 0xabc21b8b250266 0x243404e80290226 0x239a17ac1131d96)) (q (w 0xb344878665057a 0x1fdc41a80eb0c26 0x1624481890904fe 0x23f401481130096) (w 0x22ea15ec91105ea 0x324c44d81550366 0x12041128181021a 0x10dc5928133057a)))))))) (q (q (q (q (q (q (q (w 0x12c48884f5055e 0x24242ed809d0052 0xabe481890d0226 0x351a15ec6951dbd) (w 0xaf444d81f90266 0x1dc404e80290302 0x2434484860d1002 0x44c2ed85890096)) (q (w 0x12c5c18eca857b 0xb3476f889a859b 0x23f415e86150266 0x242430688010ee2) (w 0x176c2c4804b121a 0xaf615786950226 0x1644208c6d01dd 0x217c0fc81f703fa))) (q (q (w 0x185465789d10266 0x12042e584bb0c16 0x26dc48088b91216 0x20043ae87710f72) (w 0x12c48689090c1a 0x240c08985db0b12 0xabc34a8edf1136 0x3b246c088e481df)) (q (w 0x7ec14d8b231082 0x2f640c082670f2a 0x226c07782250aee 0xabc34a82bd1dbe) (w 0x3ac04e80291206 0x242430688010ee2 0x44c2ed85890096 0x4cc0a984de81df)))) (q (q (q (w 0x172c24d861504ce 0x1834400877101d6 0x1624025890d1212 0x24407781130bb6) (w 0x6bc44d42258536 0x6045c381fb04ce 0x24414d82250a0a 0x26dc07580290542)) (q (w 0x242430688010ee2 0x176c2c4804b121a 0x3bc35080ef0226 0x44c4868c7c81d7) (w 0xc2075c0eb0aca 0x243437a828b195e 0xa941c58c1081df 0x27d47be831505da))) (q (q (w 0x20043dc84f5176e 0x44e13f87fb1582 0x3314112c69b1ad9 0x17d424986831d06) (w 0x3b240c08b7e8543 0x12c70085eb1136 0x61447f42a5921a 0x24441ef840b04fe)) (q (w 0x12e425e8be70e46 0x24420c2c5f50096 0x61415284f50042 0x344448182a10506) (w 0x10dc484801f0b12 0x12bc2fc88e501de 0x2a4c7b140218516 0x240c27b80970c22))))) (q (q (q (q (w 0x23940258283086a 0x13bc08189108543 0x1edc5168611168e 0x102c47f832b0832) (w 0x2bf43918d6507be 0x17d40258683198a 0x13dc0ca8b7e8207 0x1804481889b1d92)) (q (w 0x12c08182a10bfe 0x40e47e88e5087a 0x13bc27a8d2b1221 0x226c764819516fe) (w 0x1ca42ff86011206 0x2442150c04b0b12 0x3bc48484f50e96 0xa0c21a42a589de))) (q (q (w 0x3bc21e848f055f 0x13bc15289030eaa 0x84483828b0542 0x7c2fa84af11fa) (w 0xa9648480ef11ca 0x10d42278be90505 0x89215ec43d13d6 0x23943418cc5030a)) (q (w 0xf7c47641858bea 0x3c2436286c30ca2 0x6144878f57090a 0x28a42148241025a) (w 0x1fa441a82bd1206 0x20043fb87710e82 0x21c15082a50c22 0xa2c2d481031082)))) (q (q (q (w 0x162447e8021120e 0x2394484890d0096 0x12bc077801f0bea 0x23fc560824e8043) (w 0x13d413f81130ff6 0xf2402588b91216 0x240c2ff82ae8207 0x10f470e89110206)) (q (w 0x2424472890d086e 0x1a0c2578589038a 0x17d401084010e46 0x48a010c0ef003e) (w 0x84077801f0bea 0xfe1a7803e803f 0x10dc11a801f0b5d 0x7e03280ef087a))) (q (q (w 0x1b1c22d8b110799 0x20043a085bf0dc2 0x1fec56087f70fd2 0xb64339406584fe) (w 0x121448786830e46 0x176c26480650902 0x1d0447e89011216 0x196025827f1002)) (q (w 0xf341e882e30585 0x1946878e7f0d8e 0x1fa439687350f06 0x20043fb81350e82) (w 0x244427a827f172a 0x1d404f809b007e 0x22e404889ef1206 0x10f4486804b1202)))))) (q (q (q (q (q (w 0x16a442f86a3032a 0x226c00f88fd095e 0x162448480ef0606 0x2d44f740658042) (w 0x13d428189031082 0x2dfc277874b1222 0x12c2c4819500ca 0x3bc21e8909121a)) (q (w 0x7c47e889b0042 0x3964010401f895e 0x12bc00f89070bf2 0x9c010401f8516) (w 0x12ba00fc4af003e 0x23ac06840218c02 0x162433c88c51eb6 0x1c7445a86410c9a))) (q (q (w 0x19679e870d0e1e 0x2302068c6f5009d 0x8f446040ef9852 0x5d2081c01511a2) (w 0x1ccc4264045808a 0x13bc02f875e8227 0x4b61aa87a88247 0x3a1a0c2c4f70c21)) (q (w 0x1bcc6f941c58bb6 0x30644684225921a 0x5744f684e2847b 0x13920aec2250bfe) (w 0x238a127c0a913d6 0x110a150c9c5032a 0x1ecc1418b610736 0x18fc2fd8a73060a)))) (q (q (q (w 0xa96112802d0d42 0xeaa127c225049d 0xcc15242af8496 0xa96088815f006a) (w 0xaf621e869d169d 0x30423f8edd0e39 0x129c28e83050036 0x2406682bd073e)) (q (w 0x57c01680350066 0x152c21e84391c8a 0x30608882a50a6e 0x6c74086b70c79) (w 0x242538c6109ca 0x1a5c01680350066 0x57c06680c11042 0x14dc2a5843d1c8a))) (q (q (w 0xd12060c111054a 0x76e019869703b6 0x10f425380330529 0xd427680090a6e) (w 0x57c15283d9005a 0x195c31e42958222 0x3a04146853f0aea 0x76c15e82950036)) (q (w 0xf6421c854b0182 0xa946bc8e450a6e 0x3340198035005a 0xd6112811102be) (w 0x8243d640c1861a 0x57e69c8de4819b 0xd4060809d0506 0x76c40e843483b7))))) (q (q (q (q (w 0xa0c29485790bfe 0x76e0608035013a 0xa0c0ed849b02bd 0x57e0608035013a) (w 0x34e424c8b610185 0x1a842bc856f040e 0x1a4c11f41db8bfe 0x1a842ff80c308ea)) (q (w 0x1c4411f420986fa 0x146411f42958c5a 0x2d8422184c30982 0x15646358359052a) (w 0xdf40ed80090412 0x15bc103889b0222 0xd42ff86a10af2 0x30b432a4209844a))) (q (q (w 0x89421e82830b06 0xa541bf86a4852b 0xcc635855908ee 0xa0c2a48de51b6e) (w 0x17fc08882090a56 0x30401a85790ade 0xa8447e420982be 0x11dc3524295920e)) (q (w 0x17fc635837f0176 0xa962ff8db70506 0x31aa14ac6f70529 0x1a9215ec0330b6e) (w 0xaf414a86ed0696 0x1e403b82af18d6 0x2b1405484ed0902 0x55c35088df054a)))) (q (q (q (w 0x147c0998db70066 0x30414181110412 0x14ac2a4854d087a 0xd42ff856f0af2) (w 0xd41418de502be 0xd4c1ee40338182 0x1e423a8c1b00ef 0x1a8410384ed0892)) (q (w 0x1dc63540798bfe 0x1e400480bb00e2 0x1c40378b4880e3 0xcc2b785ff0d42) (w 0x118a038c0350af2 0x15bc0af803304de 0xea44204077806a 0x1ac4416832f07a2))) (q (q (w 0x26841d4872680f3 0x122432080791222 0x2c840488289050a 0x1e2440e8007032a) (w 0x1db42408a3b1582 0x17fc4e282a10ed2 0x2ee1378ffa80f3 0xa8403c8481049d)) (q (w 0x57428f80770176 0x824019807106fa 0xd42b785790182 0x9bc0b940718266) (w 0xcc2ff807109de 0x110a038c0350ade 0x93c248806d186e 0x1b611289eb0152))))))) (q (q (q (q (q (q (w 0x1c3c1ac8e5918d5 0x12c03686f30652 0x240ab8071042a 0x15e42b785ff0222) (w 0x76c01a803306fa 0x78c01a803306fa 0xd65e589148067 0xec2038c58904dd)) (q (w 0xaa43c940778172 0x9341a58ea501ce 0x279a035c22500d6 0x8942ff85730b46) (w 0x245d3815680f3 0x2e60a882728153 0x2ee1128caf1cf9 0x2742060c2250885))) (q (q (w 0x89452f40e7844a 0x576112857e8223 0x42009c2250025 0x8940064011844a) (w 0x57e1128cae801b 0x159a0b9c2251859 0x89465941db844a 0x81e112858a83c7)) (q (w 0x311a104c22511b5 0x89450e424f844a 0xa16112860884e7 0x1882144c2250c29) (w 0x8944c94295844a 0xaa61128638854b 0x19c20cbc225032d 0x8942ad42af844a)))) (q (q (q (w 0x41e1128106857b 0x1afa161c2251309 0x89446342cd844a 0x32e11280ca85b3) (w 0x5ea0c5c2250315 0x89435c417b844a 0x16e112805a85c7 0xe82167c225059d)) (q (w 0x89423442f5844a 0xc1e112834c860b 0x14fa13dc22504f5 0x89436a4315844a) (w 0x4c61128130864f 0xb4217ec22505f9 0x10fc4844225844a 0x192c13d805a85a3))) (q (q (w 0x5242e884c70baa 0x5ac140816c84f7 0xa419242818962 0xcc174433591ae) (w 0xa44a342e996d2 0x235c1a2c6f70df2 0xd560af82e8869b 0xd14395435999fa)) (q (w 0x10ac4da894a868b 0x76c1574361885a 0x1c7428985350bda 0x1f4c584865f0cf2) (w 0x10c4216837306c2 0x1a8434d894d128a 0x1bcc37c8953128e 0xd344a783450dee))))) (q (q (q (q (w 0xd362f48172868b 0x57a1b0c58f0ad5 0xd9e1b9826f194e 0x24021b6c3e51fb1) (w 0x1bdc2904345868a 0x64c0fd437d91fe 0x4d4794437f8136 0xfe40cb4135868a)) (q (w 0xd9e0018366871b 0x9422f80611f59 0x23dc1c18b7f01f6 0xd1427a80a31196) (w 0x1860148604804b 0x7ea07dcc1303f1 0x6d469d43839392 0x2ae0558212872b))) (q (q (w 0x12a1cdc3e904c5 0x163c345439f8df2 0xa41b043a18052 0x1b045c682ce86c3) (w 0xe8e34d82f10052 0xa406082cf1bf9 0x1604646839a859f 0x2f4c103439b8052)) (q (w 0x2422a825d00fe 0xa9203fc2f10052 0x1fcc74b8ef5051e 0x3a5a103c69b0c62) (w 0x292a12ec43707de 0x85454383890dc2 0xa9432482b102ea 0x111410386bb04ba)))) (q (q (q (w 0x12842c382010216 0x8d42c483e90132 0x125c289839b04c6 0x10cc24084b9091e) (w 0xb3c21b83d30d06 0xbc4014852d0746 0x21c2100c07f0d36 0x2cec5cb42078b52)) (q (w 0x28aa12ec6790e2e 0x2d5c027429d853a 0x882167c5f90563 0x2a443b887f719ba) (w 0x13dc3fa85610fb2 0x224c42b81ef030e 0x13c2fd892d1166 0xb3c2fe808f0bf2))) (q (q (w 0x12ac2fc804f0de2 0x240a110c5f90bf6 0x18421cdc7711782 0x34ac0f143a38236) (w 0x46c30685db196a 0x46e39483a309de 0xe8e3af8fd70c21 0x382c1cd88010236)) (q (w 0x13c2fd85b30126 0xb3c2fe808f0bf2 0x17ec1d1411b8442 0x18421cdc5fd011e) (w 0x78a1d1c7d90ac2 0x1bd41b9826f194e 0xb3c110839b0bb6 0x3c2a1d4c5f9009e)))))) (q (q (q (q (q (w 0x1ca4691858d0686 0x162427784f71992 0xe6c1d4860d0c1e 0x17f404785f9009e) (w 0x46c11082cf0036 0x20445e080748443 0x210c41d8839030e 0x33c440888fc859f)) (q (w 0x17f4529439b812a 0x46c1cd85f90753 0x8844008771059e 0x17f42fc804f011e) (w 0x33c443e439b8bf6 0xb3c1cd8d51012a 0x46c11088010ee2 0x17e402785fb0b66))) (q (q (w 0x354208dc5fd011e 0x20447b042218cd2 0x294c167c0950c8e 0x17ec2d983870442) (w 0x46c04785f9009e 0x1644308439b8bfa 0x24c42d84f70757 0xeac5ab4093914e)) (q (w 0x3bdc0e843b1809e 0x357c06a8331066e 0x1da43b083e51bb2 0x3561a289b90f5e) (w 0x13c1d884f716ad 0xe8a0e8c9b90fee 0x2540e8886b09ee 0x26e43fb80930ee2)))) (q (q (q (w 0x13c047811b0736 0x24e2d985fd0bf2 0x140406a8bb31261 0x382c1d58e5109fa) (w 0x21944ad88c31236 0x13c2fd809312b2 0x46c2fe808f0bf2 0x24e1cd89b90fee)) (q (w 0x222476c83ab10b1 0xe6c4dc87f70126 0x23c2fc804f0bf6 0x27f2049c11b0bfa) (w 0x17f404780930756 0x12aa06ac5f9009e 0x17ec06a89fd09ee 0x29a206ac5f90126))) (q (q (w 0x1dc41c38221059e 0x13c2fd85b31002 0x46c04985fd011e 0x61443241d18bf2) (w 0x164c0e880d510d6 0x23c2fc85fb0126 0x48a049c11b0bfa 0x2ecc42283e502e2)) (q (w 0x26e43af87af03aa 0x61c09d8217172a 0x20dc421883b1072 0x46c049884d0226) (w 0x13c2fe85fb011e 0x32dc18340938bf2 0xbbc02f864506b6 0x13bc049891101ab))))) (q (q (q (q (w 0x17e402786f909ea 0x23f410b8a528127 0x17e402786f910fa 0x184440087710bfa) (w 0x13c04986f910be 0xa7417140938bf2 0x24fc80785e68227 0x48e1ef83f70802)) (q (w 0x5c600181490711 0x61659086a11b11 0x21c4488812302e1 0x6140aa88af02a2) (w 0xa40048455005a 0x27dc6c5402d80fe 0x16a458a8c170546 0xe242c4897f06e6))) (q (q (w 0xb42c3851f191a 0x25fc24284550052 0x133c001807f1342 0x336c4b0402d9316) (w 0x11ea016c029005a 0x27dc4b98853014a 0x339c28d83eb0f36 0x25fc4d08485000e)) (q (w 0x6dc0dc87c48247 0x1ddc37a816e82e3 0x4e448841b792e2 0xaf20e8c1af115e) (w 0x18342ed85e31886 0x26e427984f10fee 0x25840e881f9172a 0x2d4c22285891a1a)))) (q (q (q (w 0x236407985870b02 0x4540868181132a 0x694447821d0bf2 0x262c1a281af115e) (w 0x74637b8910835f 0x25c40d782070d81 0x244408686f90712 0x6da0d7c9110dee)) (q (w 0x12920d7c1af0bf2 0x14145ad82f1064e 0x25c41f385f9044a 0x244437c86f70712) (w 0xc9a0dbc1af001e 0x25c42fc86d916b6 0xbc448883890df2 0x74417c83e70942))) (q (q (w 0x6be0d7800f0016 0x1be402e867f12e1 0x6be0d781b683ab 0xdb2087c10f0a21) (w 0x19fa0dbc1ff147a 0x7d411f86f70b52 0x1be4488897103ff 0x1bdc0ea42079222)) (q (w 0x27dc3cd860c83ab 0x88610a846a842f 0x85e4c5874d042d 0x4620eac1d51221) (w 0x24a408cc1ad0dee 0x24fa14ec91103aa 0x20043dc83251ace 0x17041ef8667042e))))))))) (q (q (q (q (q (q (q (q (w 0x25c448886f505f2 0x3c005898b053a 0x6b41038871035e 0x206a0eac1d51252) (w 0x52c2c042078816 0x16240878580842f 0xe2426e83e90052 0x102c2f3893e821f)) (q (w 0x18342ed814907be 0x1d144dc888f0fee 0xa76111813903f2 0xa7443885a9042d) (w 0xa41f48389021e 0x6bc4bf891109ba 0x43e4c581d5115e 0x1cda01dc3450075))) (q (q (w 0xd145324217868a 0xaf61a287c68547 0x1cb2167c3450ee9 0xd1439842e3868a) (w 0xc9e1a284e6860f 0x8a198c3450cf5 0xd140e34023868a 0x3de1a280f6838f)) (q (w 0x132219bc3450701 0xd1410f435b868a 0xa061a28280843f 0xb9e1b98d1505cd) (w 0x175c31480010e55 0x1524299870b01c2 0x5241b98def0a9e 0x16cc173829505ce)))) (q (q (q (w 0x18bc274857c81c3 0xb9e01487130e1e 0xf6c2fb81231315 0x339c01380290cee) (w 0x48e24a8bd8804f 0xfdc2118247004d 0x2582013c37704ca 0xa439580270d42)) (q (w 0x48c4bf40278012 0x39c2b7898b0e8a 0x403a091c1330b12 0x4340d7810f17ca) (w 0xe3a086c7c505f2 0x1cac2ba8bc305ce 0x2a444781230712 0x22bc086800f02ae))) (q (q (w 0x9c53b410d8052 0x4340ea87c519ce 0x4360b88288804f 0x3864bf80e10711) (w 0xdaa013c027021a 0x24440dd85c903b6 0x7d4013800b0012 0x43c0d5802c821f)) (q (w 0x6d4016410f804e 0x43e013810f115e 0xe22016c02d004d 0x2d6c0a881550176) (w 0x43c016809d0512 0x9e01480270016 0x3dc3c8805903f1 0x20043dc87710eba))))) (q (q (q (q (w 0x2444438860d15ce 0x4cc0a885db0176 0x265414485d316b6 0x6bc04e802911b2) (w 0x8a40fa85c90b12 0x5ac0e6860c805b 0x1dac4dc87590fee 0xedc09c85e711ea)) (q (w 0x54460640598452 0x6ac447805910e2 0x9c49f802d0302 0x24442e485891316) (w 0x22ba016c029013a 0xa414d802d072a 0x26a40af8692805b 0x23bc43883df078a))) (q (q (w 0x262c013893f029e 0x176c086860b16b6 0x17dc014809d0ba6 0xb40b881af0f8a) (w 0x4c4351866080b3 0x11143a780071ac6 0x7dc0738853031e 0x16445782ff02ae)) (q (w 0x120424d85db12c2 0x174c5ad81330bee 0x5c408687c50bb2 0x24fc014898b005a) (w 0x3840d7809d004e 0xb601481ca804f 0x62202cc00f0151 0x1a7c16440a98522)))) (q (q (q (w 0x3863008c208177 0x69a07bc4050a2d 0x88c0b1410d8d22 0xa6014866c821f) (w 0x722091c4d3037d 0x19c05441318466 0x58e2fc86d880cf 0x30a0b8c5ff05b1)) (q (w 0x2742e940c38d42 0x69e1958b048313 0x184400c81930501 0x5b40fc87910c1a) (w 0x88c3ad873f145a 0x13d41ea40198272 0x195c2d48c8c8327 0x1820d7c30902a2))) (q (q (w 0x18042ff85f90852 0xe2c23383108377 0x1fdc20c841b04fe 0x31940b941bf8f5e) (w 0x1bdc48141c98506 0x17e42ff80610397 0x7840e441cd8c02 0x17fc0308729198a)) (q (w 0xf1a0e4c6010bf2 0xfb20eac1fb013e 0x71c10f87ab04d6 0xa8a0fbc1370bbe) (w 0x135422384830ef2 0x183c3fb8a9109ae 0x106c20b833303ee 0x280c0fe813702ca)))))) (q (q (q (q (q (w 0x165c3dc877106fe 0x4de27a81bd0b36 0xccc3218331172d 0xbb40df41f78672) (w 0x7dc20c86b10d5e 0x111c4dc80050f5e 0x16d43bc880903f6 0x56430782a3059e)) (q (w 0x209c26b84d51cca 0x165c09b87d91002 0x1aba002c4f50b36 0x1f644138e630662) (w 0x5944e283ec826f 0x1dc420c841b077e 0x7e209bc1370f72 0x190c0c886b10ece))) (q (q (w 0x9a41368135042e 0x1eac4048447026e 0xd6c0e382cf0ef2 0x166c2cb85e10bbe) (w 0x1404f809b09ea 0x183c51b83c6826f 0x47c082876a82cb 0xdfc09a81f8820b)) (q (w 0x2b0c0eb8f62823f 0x348c3278d6505e6 0x130418f84730e52 0x5a435985150d62) (w 0x1c4c23986410c9a 0x1fdc3fd8a911582 0x1bdc00f828b0c1e 0x3d2a09ac4f50d4e)))) (q (q (q (w 0x21f469181c91786 0x6ec09a85db0bc2 0x7c1e086a7039a 0x17fc03086f70516) (w 0x3b209ac6010bf2 0x24403a831f0112 0x9542f081bd1a36 0x359406081e110fa)) (q (w 0x192c3268d230dca 0x4d438787130c82 0x6ec20983c109ea 0x7c1458161039a) (w 0x17e42ff80610dee 0x28c0de40898c02 0x3a8c0f0800710fa 0x348c3728d650182))) (q (q (w 0x244432584f50e1e 0x7c5e18cb50e26 0x6ec145808906fa 0x17fc03086f7039a) (w 0x1bdc48386010bf2 0x17e430085ff00c2 0x3b637b890a8113 0x51a09ac6f710bd)) (q (w 0x271404f8147860e 0x243a0b4c37f1406 0x398c6b28191998a 0xcdc43e845d1a46) (w 0x5642ed85410bc2 0x1f543fb860f0c22 0x566485876d1372 0x35940e4cebf0391))))) (q (q (q (q (w 0x176c2f0887d1a46 0x1bdc00f8bc3120e 0x17e42ff80610516 0x2ec48741d78c02) (w 0x6f43ab809100ea 0x65419088fc8177 0x11642bd81d50506 0x2ec43e81c9049e)) (q (w 0x22e400d8d231aca 0x7c5e181591216 0x1bdc377828b120e 0x75c30787f9152e) (w 0x6ec0e68089026a 0x17fc2fc860100c2 0x17c14540bb8aba 0x6c4888841069e))) (q (q (w 0x18040308089026a 0x13d427785ff0bf2 0x1bdc0e680bb09ee 0x18042fc85ff00c2) (w 0x22637b890880bf 0x17e42ff806100be 0x17e403082270c02 0x93a02fc5ff0c02)) (q (w 0x5445d240bb8b4e 0x10e021817c826b 0x5660708a8f0635 0x6ee0258223047d) (w 0x72600a82b70f49 0x10720e6c5a10881 0x1a020eac6ad13f6 0x1bdc28841d78446)))) (q (q (q (w 0xed40198153007a 0x1dc0e440338792 0x85402f85c308d6 0x1f8c51f887e80ef) (w 0x2cc0708033041e 0x85402f81d700ee 0x6ec11782390096 0x155473a85c48067)) (q (w 0x1de10a8b9d10fe 0xa9445f819f07e9 0x8bc03b8efb109e 0x386203bc215173a) (w 0x2e74025884f1df6 0x8320cfc1bb042a 0x5be02f815302de 0xd2c003803701b5))) (q (q (w 0x83c0348053063e 0x13d40b787c9014a 0xeec640888f111a 0x1bac0ac88870dee) (w 0x3845ce8077033e 0x8bc025821500be 0x170a019c0330376 0x88c0ea80331df2)) (q (w 0x100c14a4033842a 0x1de20e822700a7 0x1dc702840b0f9d 0xcc20e86ad042a) (w 0x374c20e86ad109e 0x170a03bc0330096 0xcc03b8ef900ce 0x11ac02f86de8067))))))) (q (q (q (q (q (q (w 0x394c56c88d080cf 0x38402f83c91bc2 0xd5c1a8878080ef 0x8ac4268d091b46) (w 0xcc4358ef91112 0x56610a842681b7 0x2a1a0b7c21518b5 0xd447ad86f700a6)) (q (w 0xcc025815906ae 0x36c35680db0152 0x54402c82708067 0x2a6103803280a7) (w 0x38c07385f51b35 0x49c0a582bb02f2 0x5e405d81f281b7 0x36c13a80590106))) (q (q (w 0x246206dc127026a 0xcc06d82270196 0xd4405482150096 0x3d6a054c40b02de) (w 0x36e2858e31043a 0x854054881b16f2 0x36a071c4090066 0x2a401980e305ca)) (q (w 0x36e2d48d228153 0x2a605482151cc1 0x1e6139807905d1 0x2a40478fc90065) (w 0x544022800c81c7 0x52c02c80cc808b 0x49e054808f0066 0x39c0bb802b0b09)))) (q (q (q (w 0x17c0a880450116 0x5d4156841e826b 0xbf475d815c82b3 0x4540ac80130116) (w 0x1a409a8127019a 0x85402f81ed03e6 0x38c054808f0066 0x1a6054808f0816)) (q (w 0x11e2d38151008d 0x17c2d384710b09 0x2a40478033049e 0x5da045c12700d2) (w 0x854093808b0176 0x1a4054808f0066 0x22c023824e8117 0x23c019821500d2))) (q (q (w 0x4406640478152 0x112c0604011801a 0x1c4c0298c5080d3 0xac15f40538b52) (w 0xae02f817d0b0a 0x4401580590171 0x8542d4871300a6 0xcc023812501c6)) (q (w 0xca2015c0a9011e 0xac054804b0de6 0x541f485868057 0x25e402f8ccd09c2) (w 0xa6c0014015829e 0x17d43e440478192 0x8241f488d10466 0x333427080150b0e))))) (q (q (q (q (w 0xebc118897900de 0xcc02f802b029e 0x1a8c0234015842a 0x8544bc806f002a) (w 0xebc019805f0462 0x316c15a40158056 0x85430d82d10626 0x11477c812e808f)) (q (w 0x1a8406440458016 0x29043688047008a 0x53c12b83af002a 0x8c410a897900de) (w 0x56019805f0056 0x4240098e7900ad 0x12c37b8014808b 0x1bdc2e380b6802b))) (q (q (w 0x173c022826706f2 0x398400a80e119f2 0x25e4037814f0096 0x17c0158231042a) (w 0x8fc02540158066 0x17c2d48cfe8057 0xae0fa802a8067 0x1b2c2c340338066)) (q (w 0x842022c05f0a72 0x55410a805f0066 0x854070856c8067 0x1c92019c033002a) (w 0x283a023c033002a 0x85402381510086 0x12a021c033002a 0x16a461f40478de6)))) (q (q (q (w 0x1c940198043002a 0x312019c033002a 0x1bb402f8531034a 0x89c0c44043802a) (w 0x10c11e85f10352 0x54376803300be 0x151452688728087 0x5446888c10476)) (q (w 0x10c10a8a8f0066 0x8540a7888080a7 0x288c2b6405780be 0x540298057042a) (w 0x3bc46840538086 0x31c0a7820b014a 0x5402f8053045a 0x10c10a8a8f0066))) (q (q (w 0x6840778ae080a7 0x10c54780530366 0x10e0198015042a 0x70411681ff0095) (w 0x842029c043002a 0x83202bc05f042a 0x53c02f821500a6 0x842029c015045a)) (q (w 0x31c0a78053014a 0x5410a805f045a 0x14c10a806680a7 0x8dc37b825680b3) (w 0x5410a82a70476 0x1be02c80530096 0x540a786dd0999 0x2a636e82a68117)))))) (q (q (q (q (q (w 0x2a8402c808b00dd 0x22a02cc05300be 0x2cc02b406f9542 0x136202bc05f00de) (w 0x89c001406f833a 0x8540a7808b00de 0x5410a80a880df 0x66c0f5408b80a6)) (q (w 0x99c2e3802a8153 0x21c05482650066 0x17c01983c3042a 0x22c2fa804b0dee) (w 0x10c02c805700de 0x11c40be402b80a6 0x1b7410480c101ce 0x5410a82211182))) (q (q (w 0x1bc02f83c30066 0x14c021805900ae 0x14c10a80670056 0xcc11081028057) (w 0x85402f81d9002a 0xac00a856d029e 0x2a6c067402b80a6 0x14e2d4826e8087)) (q (w 0x1c9437986f703a6 0xac02bc04b002a 0x16602f85868057 0x53c03b810d0419) (w 0x85402f822d018e 0xac02b8033002a 0x19c11d82a68067 0xcc25185450ada)))) (q (q (q (w 0x85400a802b00ae 0x37841318652802b 0x2a8418081550482 0x2ae4635402b80be) (w 0x62a019c0e104ce 0x894001827504e2 0x99c45d80b70dee 0x11ac02f8aa10066)) (q (w 0xae015824101c2 0x2405784531a9d 0x15e00a86868067 0x34d2033c05f0e55) (w 0x243c37b868700a6 0x1de05183d480df 0x1a1a043c14b04cd 0x22e48786f70876))) (q (q (w 0x2a635080670d0d 0x57c1828439055d 0x22ac45681b516b6 0x268413f88010ee2) (w 0x15c37b88d7013a 0x1c037886f121e 0x17c054895f0116 0x17dc59e40af8d0e)) (q (w 0x39f43f382eb036a 0x2742e485751786 0x162402f890f0dee 0x1bc05485e5015e) (w 0x2be343805f0116 0x1bdc02e8365055d 0x2cc03b88ac8167 0x2744d081cd09ea))))) (q (q (q (q (w 0x249c37b83bb044a 0x15c343805f015e 0x1c054895f121e 0x1c447b40778116) (w 0x257c045800700ae 0x21bc48781390152 0x2c74187407180de 0x2be37b83a50cb6)) (q (w 0x474230801d090d 0x2bc0b5816d0242 0x264446a871916d6 0x22c003806f10de) (w 0x20043ae8a5500ce 0x178430787f71522 0x1c4456851b111a 0x15c4be890f0dee))) (q (q (w 0x17c46b89a109ea 0x2a44af80770d0e 0x83c1248850803b 0x1c00e8091012e) (w 0x22b4054895f0116 0x17c46b89a100e2 0x7648786f70d0e 0x16ec3f3851f1161)) (q (w 0x18cc00e81810362 0x1fdc3f4811900ce 0x146c44685e10c1e 0x243c37b8071115a) (w 0x268427a805712fa 0x1dc343805f11ae 0x35a00ec0a912be 0x2ac1098851005e)))) (q (q (q (w 0x161c28f8b8b0302 0x17c02b815508aa 0x80c1d2803a805f 0x2e8410988510122) (w 0x1bc437899111aa 0x1c4456808b000e 0x20043ae890f0dee 0x15c4be85e10c1e)) (q (w 0x17c46b89a109ea 0x12a42c480a912be 0x15403b868702be 0xec2b7868c8077) (w 0x7401787e70362 0x178408c808b000e 0x1c4456851b111a 0x26844be890f0dee))) (q (q (w 0x1dc343805f11ae 0x244101401d8b12 0x6c45d0813d10a2 0x1bc437890f00ae) (w 0xee099808b000e 0xd4c5c581811055 0x115401785870a3e 0x4cc1d6803b0fce)) (q (w 0x1c02b8589003a 0x22342f081190116 0x268403888ad0a36 0x17c48786f711ae) (w 0x7603b897d0d0e 0xbac3f383f31c51 0x745e185ef0aea 0x268403888ad0232)))))))) (q (q (q (q (q (q (w 0x1bdc343805f11ae 0x174137401d921e 0x1c4456801d124e 0x243c37b88d71342) (w 0x7669a868700be 0x219c2c986f506e5 0x17c2c98cab00be 0xbc2c88030805f)) (q (w 0xbe02f8f0500be 0x17c2c4826f0b25 0xf8c20c402f805e 0x15617881128077) (w 0x15e1c683fd032d 0x12ba02ec05f1415 0x1b9c79e406780be 0x1be02e805f1976))) (q (q (w 0xb02038c05f0061 0x103414a40779e7a 0x22c03b81068117 0x24243a2887d06e6) (w 0x1be4483802f00be 0x3592045c05d0da6 0x17c40208b4f1132 0x17ec481802f0126)) (q (w 0xbe02e862306e6 0xbc03786d31ac9 0x22c1378ed31212 0x1be402f805d0276) (w 0xdcc03b806700e2 0xbe033805d00be 0x4b465a84731da1 0x1be02e805f05de)))) (q (q (q (w 0x222a038c05f0c09 0x86017805f0042 0x3cf43258ed302f5 0x9f402f85d504de) (w 0x174369805d0526 0xdcc03240778042 0xaa4037805d00be 0x17401086d300ee)) (q (w 0xbc02f83a900e2 0x19602f8a528043 0x8601780210c06 0x17c010839f00c5) (w 0x8402f849e8043 0xbe4e589768043 0x109a031c6f7120d 0x1be08d834b04a2))) (q (q (w 0x3600682c31c75 0x34c1268d8f0c36 0x8402f87291f92 0x34c009801080e3) (w 0x85430d8049011e 0x1ca400640118042 0x3f8c43e400d80be 0x1be4706890911fa)) (q (w 0x1af2009c05f009e 0x136c07c404980ce 0x13a03bc2ef0c8a 0x41a045c05f1412) (w 0x1b4c02f804900ee 0x1b46bd407780ce 0xdc419e824b0a8e 0xd84386862b0c5a))))) (q (q (q (q (w 0x15d414986230b56 0x1dc02f872904fa 0x8400d806700c2 0x93c0f1828680c3) (w 0x19c01082c103c2 0x186030810700db 0x4c04586d300be 0x774027407780ce)) (q (w 0x1bb2047c07700be 0x1b4c03b805f00c2 0x1860328067011e 0x6c10a80dd0021) (w 0x34c08340118042 0x19c010805f1f92 0x194008801280cb 0x184033808b0da6))) (q (q (w 0x17c52980210036 0x14dc1c983f08023 0xcf40588d7b001e 0x1c341b0862d06e2) (w 0xa4c31180490b56 0x19c394827d0aea 0x4402f80210036 0xd0c78640138116)) (q (w 0x8400d87290c8a 0x1b4c00880130552 0x2442030c0670116 0x240c47e887d16b2) (w 0x1be470686870096 0x13c29182f100da 0x4c154860300be 0x19c04586d30022)))) (q (q (q (w 0x17c158401380c2 0x361c56f40138026 0x41c2ba83930732 0x109c05e8423067e) (w 0x4c12380e900ca 0x17c008808b0da6 0x46010801b00ce 0x19c13c80570059)) (q (w 0xdcc00083a08027 0x603386d304de 0x17c03380490245 0x4402e80010022) (w 0x190437c85528003 0x4433c82848023 0xa4c2c485ad0e1a 0x13c2fd808b0aea))) (q (q (w 0x19c376802100be 0x32008c0010bfa 0x17b40f1400d9e2e 0x19c010826f0582) (w 0x17ec008800d0116 0xdec1b840118002 0x9dc1478347051a 0x6c033805f0e52)) (q (w 0x4400085fb0042 0x4600080210236 0x4403385f10081 0x1b404540418002) (w 0x42fd8041001a 0x1b4c04540118022 0xe8a008c0670022 0x2544dc87710fee)))))) (q (q (q (q (w 0x1be442084f70c8e 0x12602f80310083 0x2b479b82f91c6d 0xb142178fa50682) (w 0x8400d80670e52 0x2f0c6b240578002 0x3cea030c0670aea 0x4aa032c0670202)) (q (w 0x194036cd65062a 0x6043b881fd0122 0x13d413f8b951002 0x16240f1803f1222) (w 0x1ca437c805700c2 0x17c01880210036 0x12602e80110092 0x1962b185691529))) (q (q (w 0x514420807509ee 0xa4c166870c80eb 0x2440368067005a 0xfc48884f500ca) (w 0x15c03085ab03c6 0x1ca4024814500ea 0x42fd80210036 0x174008805f0062)) (q (w 0xc400085fb063a 0x42fe8a5300be 0x17c0188b5700be 0x3414681a2805b) (w 0x4c50780570bf6 0x17f401686ed0356 0x6c00880670002 0x1bc00d400d8042)))) (q (q (q (w 0xc9400680010042 0x17ec010801b00e2 0x6006805f0002 0x235a006c69500a9) (w 0x1b6c2c040118002 0x4e000801f121e 0x4cc0a28201009d 0x39c09c88748037)) (q (w 0x862c4898f172a 0x21a016c2611bc9 0x157c28f8b851872 0x8d4240809102e2) (w 0x1d5402884eb087a 0x113c17481f50fba 0x117c188403f8002 0xf8c1f08ac11f7a))) (q (q (w 0x2a740f3876d0706 0x215c501833b09f2 0x126470819503de 0x2afc281809116fd) (w 0x42c4898f10ae 0x156048807880a3 0x396202bc0110711 0x17e003805d8002)) (q (w 0x18627a81bf0d61 0x20c1698af100f5 0xa843e680390902 0x1fc014851f07d2) (w 0xa635181f505e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,995415378846400626),(2,10962522408214554370479063757878135211033087909902),(3,1425454),(6,1085496717443973234),(8,241),(9,57493857433904421848078933768557477919),(10,1761313),(12,71281879755114352782148243267682295833),(13,8670807446850034196503),(14,128655813328993),(15,14563565622),(16,41210469684592261009592775615952707610),(17,8782530966035846037480816169443342),(18,18777475333657287292751875249528897567),(19,1080982120619196528),(20,12455210551962287992990398372546038567479860820468083988881430),(21,118208171581585),(22,8338896709045854486662),(23,981886979790856219),(24,1753174),(25,589330189051624733913696551047),(26,614052415218981403631745884192),(27,927847637989056527),(29,11806208973588706730016),(30,869296994677686418),(31,2765616392315446977347120218092650690423029791),(32,43524908566333550380703766),(33,10588791429714879569951),(34,65894390160749132589973619),(35,991265),(36,337594338527426540030175983273294233337887),(37,442401),(38,4746309176523072062011986095235086),(39,14362820694),(40,2765619115238976040527616942222933181669302298),(41,136903627317362),(42,1071974922706952207),(43,2031728),(44,118211594469526),(45,1121517817613090930),(46,175),(47,46),(48,560846487607681650124239878966894871724064),(49,14630674522),(52,118211728736455),(53,4827691383421075819448055796711563),(60,1071974922706952334),(62,1080963428250927248),(63,129207045775474),(64,55501070142877549440903508809371344910),(66,3529421553706471058399054065303583),(68,942176),(70,34458075608697675058839570),(76,1017931725836279922),(78,120410953375858),(85,8191070525740255682695),(91,16644300855),(95,68614547118448677620015218),(96,14228750536),(97,8191322759209051291790),(99,105563586428961),(101,1121495274805854322),(103,12322785372643577421855),(104,14362820723),(106,136905372598417),(109,136903627546777),(111,8855365002463449587776),(114,8855274878243026100282),(117,120410952581174),(118,942181),(120,15237492522483032907790),(123,136904902713525),(125,19647258430245742634549270),(130,710602367484690443780088840211),(134,7084391982655930638369),(135,29319661219454987001913369),(136,14832853192),(143,8296213657101981575848109505986585),(148,136354274689230),(152,1062186709440144928164131512334),(155,89804983568093629735312061499730327769652164070465561),(161,104576031409769848825667615),(163,212942008510136900825406062598),(164,136903963148402),(166,8377184876975509313405343580282897),(173,117657945956491),(175,136903762043084),(177,70730241089747271422132338),(178,1282428977981034861928598644399261375155879942),(179,111230362932546567190741046),(180,389298149470488493894053819065873750753298),(185,9187559541275551695048),(191,16711778457),(193,279803768244540444497489870862),(194,579423041812295384441977684106),(197,9187496483181502464114),(198,117658348617751),(199,986407080080064710),(200,990887036314271798),(201,4503237213220652761497982344617998),(204,594281946773462707135102500895),(211,11142189240628413808657),(215,72544146359533425185202311),(219,29318849468124207614500886),(222,3579078221848289452046),(225,5608242579709280641038),(226,12987503185538090393632),(227,15052993577442018426905),(229,13825368142),(232,16107069552),(233,1116998271308333089),(237,1121516718302879858),(239,12322780866295170981919),(241,136903761952921),(242,12323321301549594304543),(244,981886976972283931),(256,129207045898354),(258,14361747489),(267,1841990940500246534),(268,34156102417216046910119953),(269,34155069282441135797829663),(271,16617317561419300461217300369379508230),(275,942113),(282,136354006147224),(287,16643448862),(295,14832697501),(299,968391028141899890),(300,14508844018487257410486286),(302,111230362950551614549401679),(303,16174997618),(305,94018043199622),(307,124804368777350),(311,16711876722),(313,118211392749710),(317,16711647346),(319,12987016787981637378080),(321,15705333875),(324,986406526230118514),(325,2031731),(332,869298093920854161),(333,986406525491798130),(334,338961116605600279790607406148592083353625),(345,1121528814205943982),(350,1837523629186318408),(352,136903963025522),(359,1769969634775760968),(363,579418808948415062281202778248),(365,1053937981860438154),(366,1053944578930204810),(369,1751918947952836614),(372,14497276111),(376,15772442738),(378,8781668110812925247656),(380,842271545871089778),(381,134705409581170),(390,15772344527),(401,8670811975195317854323),(402,14362878139),(403,14351814606019314769930),(410,132504104689778),(411,297135835857889432578000748568),(420,1121530462869135549),(422,75264487762128770334032072),(426,136903627759820),(428,136905372655823),(429,14315123814493904920648),(430,98968060182643),(431,9150639005139001606187),(433,264946977058585738679398146062),(435,9187564036078750515314),(441,16712114290),(442,16443416690),(452,16644964464),(456,128150416794022560659816468),(462,19647073926784454924361742),(471,15973671026),(476,9187496483183851421810),(477,1974327),(478,136352327991353),(489,1071985919098724522),(500,118211661160562),(504,1121528264315601077),(522,1099010266178789563),(547,1468220762355195910),(561,16644784218),(562,75264635304557812087709906),(574,1751947538879537158),(590,70730351788226114403623059),(599,1753203),(601,131955757547575),(603,9150566947541339070491),(610,8633945524040436662444),(637,1753143),(643,1071984269831053486),(646,9150638968849547518027),(647,1080992566382862450),(649,9187541518080613662834),(652,136905037152370),(659,12470512451469814947858),(662,124259244089458),(663,129208187142258),(665,124259646742642),(669,1012669107979486760398422941730),(670,8191336272207493537907),(673,16644276252),(683,827014676003788606187160125471),(690,986407080079966322),(734,121510196109427),(739,136904365719666),(742,279807093454649707523289243680),(744,136905036890226),(754,70730351788226114403811475),(755,2398346975798534291481),(763,986406527370879090),(771,999919527357014173),(779,9003065053099081228402),(785,16712032370),(787,11843246592869267939359),(794,846779546363838579),(801,1621361843598065704),(808,11585037196439035723823),(810,9150666048729750560883),(819,102816283877533),(821,130305953980587),(826,1117012562409136157),(838,136904365981810),(841,136904768684146),(844,134702188085363),(858,1099010266178789557),(868,842266599142604915),(873,16711491698),(875,116010960453811),(877,104579868404599722252656671),(880,34155733468823776722993184),(881,12483190842),(884,586850375942205011821372760096),(893,1837534626315943990),(897,827016490425814922734827257910),(899,1020099166546597742856454406176),(914,105563720712225),(924,15089887040847405711394),(928,3547451),(932,14499591230488700059682),(936,3514641),(938,118211460325578),(943,131955220938833),(952,3547423),(972,118479157797546218477649944),(974,3383611),(980,1121528812729139352),(988,3547457),(1000,120409074057373),(1002,3481935),(1005,1121528264315543731),(1012,3383643),(1013,124259243778183),(1023,2842959),(1025,990912328102273183),(1045,8633918497494601515146),(1047,34156139261156903793066016),(1078,136904365695145),(1084,24181431311140196295327758),(1098,1099003118413635752),(1109,86441110935733452277014553),(1117,80273610948662),(1131,1974494),(1141,34156139369260888915304480),(1145,34155733468823776722681870),(1166,9150666055327558607046),(1209,29319845682389375690997777),(1219,616559425727779627280248471584),(1242,12322934001327489499206),(1244,3383583),(1250,10551947470165694996502),(1254,1117012018828288152),(1257,3383599),(1258,12986944725439260139551),(1262,74961592138866218084008086),(1274,11806425149669892284448),(1278,16644751456),(1284,2031703),(1285,2031830),(1286,11142315338119512449038),(1291,19647258443765338347929626),(1300,86441553765684210439553055),(1302,3514721),(1305,29319845686888028321480733),(1309,3416379),(1312,120959232483488),(1317,16644685902),(1319,14362869824),(1321,14362591262),(1324,999917878961037335),(1325,106114617548960),(1333,16644292638),(1335,8191196629828960985235),(1339,106115422896282),(1345,16644571200),(1347,2031712),(1352,3383631),(1355,3416411),(1362,29319661219454985995280398),(1364,19647110820264355939139598),(1371,14508844000472858901004302),(1375,594283158134581366046397169806),(1376,3481969),(1394,8818597626656576594058),(1425,999917328870465671),(1430,134704738697353),(1447,1099010266179010764),(1452,279806791223248854758038175773),(1464,2312459641490674747247342876098591),(1468,106114483224721),(1471,29319698112917294823981070),(1474,118211594543254),(1478,1071985919098839245),(1479,29319698112943136233275424),(1482,29319698112917294823981078),(1485,12987052816778052313120),(1494,999901932352168093),(1497,16712081601),(1499,111225344855148633803726895),(1501,136905574195416),(1505,16711876777),(1509,36574175444396339576037408),(1521,1071986469458690123),(1532,711652314142883979),(1540,34155069322960886986653713),(1541,129757137608891),(1543,999919527893639322),(1549,127558517186767),(1557,16711876821),(1559,999920078253801499),(1560,8377184878184582828580199610146858),(1561,34155991687204313848217632),(1568,100957333602311148436799560),(1579,999917878961135687),(1585,70729060313450381449445510),(1586,1121527164267323593),(1589,1017931727178678406),(1590,8892402627796627103889),(1599,8191345281055344517259),(1600,1925342),(1602,106115422830746),(1606,999917878961684615),(1609,29319845686869884500394006),(1618,999920078253408331),(1634,129207381631133),(1640,74962256325243355343700102),(1645,1818831),(1649,9150648031032437604531),(1653,123616834470152191827386402),(1654,106115422896298),(1660,12953542816),(1674,16712106153),(1681,16711876789),(1690,16644915306),(1695,16644694215),(1708,981843547941068854),(1709,240188176272882659873069162527),(1714,98967590600758),(1716,120409073991837),(1724,981904030141407378),(1730,8855419053355559501905),(1734,842260551895662646),(1740,869298643206905910),(1743,932325396946477110),(1758,1818670),(1771,1071980969417097350),(1773,999886538719502471),(1776,968376734960574611),(1778,124259244040358),(1787,96718234826095207838384153),(1789,130857051480199),(1798,14631485530),(1802,7600923336362504347663),(1833,716157561896435770),(1835,9150566928848098377817),(1836,1818799),(1841,12322906976431257542726),(1842,12322906976431257542670),(1854,67103352950441140932509842),(1855,12765628834750780792858),(1859,12987016787981905813536),(1875,15772401839),(1889,1080977166776803382),(1892,927828388281180175),(1897,119311374590104),(1916,12953313437),(1923,12765628834200420999194),(1957,98967590600819),(1959,134156257861819),(1960,1121528813534380079),(1963,1053944571010342955),(1969,100953939941839588544659470),(1982,11806425149670160719904),(1983,11806208974138932191257),(2013,10551893420373096783894),(2019,16175055023),(2045,16644522042),(2056,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568373 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26940a18c571cc5 0x2a5c3ea85430052 0x1da43b685e10b12 0x2a1c4e28c93172a) (w 0x47fd81951416 0x398c22e827e8053 0x1fb43f487d50fee 0xd6c3f085270286)) (q (w 0x177404d8327042e 0x26942428d5b10f2 0xa400d8141027e 0x2454024821b000e) (w 0x13d4504899d11c2 0x3fec0ca8a4b150e 0x3ec29d82bc8053 0x177c38285990e0e))) (q (q (w 0x324c5ca89b90bba 0x23201cc195138a 0x50c13f8b9b01fe 0x1da44dc8a970fee) (w 0xf843ea83908093 0x3f407a8ceb136a 0x30cc0b482bd088a 0x1c142ce85990b0a)) (q (w 0x1bcc2c487010dfe 0x177c2ee80390266 0x19600084f51ab6 0x11143f486db0b0d) (w 0x19413f86e10fee 0x12146ad85df0092 0xe40998201121e 0xa4379890b1172)))) (q (q (q (w 0x282c5048ffb09ea 0xa60008a871496 0x36f201cc0011901 0x260c4bb8d851796) (w 0xa2c00880010052 0x3c0ab402980ae 0xcc1398079030a 0xce00086a1016a)) (q (w 0x244420850316fd 0xe240288abf0de6 0x454385891a7e 0x2f2c01089148093) (w 0x1c01f84ef0a12 0x7d454380490066 0xba469f83890d42 0xbc423181951416))) (q (q (w 0x3fec69f82e9123a 0x1a8414580111416 0x27f2010ca830052 0xa60108229002a) (w 0x8401480471285 0xa640f80608043 0x13a019c7af0076 0x4395403b8df2)) (q (w 0xcc4e9830a807f 0x26a41af80a3065a 0x23844b2892d131e 0x74c0088e59000e) (w 0x11e000803903ea 0x11c024c00119b5 0x282c37980ea808f 0x84145804700a3))))) (q (q (q (q (w 0x47e340219506 0x243c7838902808f 0x40c94057920e 0x207a030c9a9131e) (w 0x59c4208903029a 0x13c01086f70002 0x443af87130dea 0x1bdc00f40658042)) (q (w 0x3b0a032c06500cf 0x1b604480110dee 0x412037c6f703d1 0x47c675852506de) (w 0xd6c15e821f05c6 0x27c0b281370bbe 0x166c00285970136 0x12141278190800b))) (q (q (w 0x1c60de887910fa 0x21f422e8cc50e05 0x177c2f087d5066e 0x324c3b685db0bba) (w 0xb1c18b4075938a 0x161407986311176 0x27c03a8133028e 0xd0403880910136)) (q (w 0x217c06d81af1e96 0x1bf437b88b9000a 0x432686a30aba 0x18ac5f185be800b) (w 0x16042c280130a3e 0x1fdc09986790fd2 0x27545ca88eb0dee 0x3b432086a3000a)))) (q (q (q (w 0x1b8c03780630002 0x74438980010a7a 0x44010806500da 0x13447e40058396) (w 0x72c05186f7120e 0x14003832d1902 0x4403681d10112 0x1606880670002)) (q (w 0x32a009c0e51235 0xa74438404d8da6 0x12cc13785890b52 0xf7c2f3886480c7) (w 0xc13781490b52 0x65403184f50076 0x4e7618d850026 0x179c43580530075))) (q (q (w 0xbc484827b07be 0xedc00c8814805f 0x21842c486130cbe 0x14c13783b90cf2) (w 0x22f449180030a26 0x247c48d848511fa 0x18e47e89270076 0xe1448587390df5)) (q (w 0xa7c1d3825b05c2 0x106420b83cf079a 0x2e5440087b90e82 0x5242c483df13aa) (w 0x1bf42ae800304de 0x15a4548870280cb 0x27545ca86f90fee 0x194027826f0b12)))))) (q (q (q (q (q (w 0x3dfa031c063032a 0x21a42c483df0c4e 0xc029826f0292 0x4c03189071c1a) (w 0x440028623005e 0x11c00340058042 0x20043b880808027 0xbe00087f71522)) (q (w 0x11e32585a50e25 0x2eea031c1db04dd 0xca032c37303b6 0x19e000833b029a) (w 0xa0a036cc2b0181 0x1b2037c0011902 0x1b634d8b8d18ca 0x19740fc8a591369))) (q (q (w 0x20bc50b89b91522 0x1e62038c0010066 0xda46758749038e 0x61c0db80fb172a) (w 0x18c438940758672 0x14c445d80a7062e 0x1d409985810b0a 0xbcc43e818700e2)) (q (w 0x1a3c39183df081e 0x348c7a582df0682 0x319408881730952 0x242c351886d0fd6) (w 0x22e448880671082 0x1bc036890f0dfa 0x437b8021003e 0x28c078803280cf)))) (q (q (q (w 0x243c0338007065a 0x2444761806f00da 0x1bdc48188b9003e 0x1192033c0210dfa) (w 0x19c371406d8002 0x19e06880050022 0x8403380630009 0x1c62f6805a80df)) (q (w 0x1c40a4825d0a31 0x162413f87fb1582 0x1be4481891104de 0x14037804f0022) (w 0x522002c02100ce 0xc1b983b90692 0x1904297403b8076 0x399422286a91a6a))) (q (q (w 0x1c8c05180cf0cf2 0x150c72c840b000e 0x1db433a8ac10faa 0x13d423181f91926) (w 0x107a033c001150e 0xc6403582dd05e6 0x93400386a30696 0x150c42b80910146)) (q (w 0x12145ac8c0910f2 0x6c09c89a510ea 0xe2425b84f500ce 0x292c0948ffb08c6) (w 0xec54383bb0de6 0x3964042890e8037 0x241c48186230077 0x36f2033c00111fa))))) (q (q (q (q (w 0x375a035c00116e2 0x3a9c761800703ca 0x1a6c03f82f1001a 0x19c505806b003a) (w 0x24244e2876d0faa 0x447e8903120e 0x19e00d8066801b 0x19c50582010075)) (q (w 0x240c483800d0266 0x36000801b11fa 0x1ffc381401b8dee 0x28a201dc90700ae) (w 0xec75380070086 0x147c2228bb31d86 0x240c48385810b0a 0x210201dc001003e))) (q (q (w 0x13dc34a864518da 0x10e48184ef1d86 0x475382990aad 0x28c6408f6280cf) (w 0x21f46cc8067000e 0x1f540218c930bc2 0xec09989c50eda 0xa2c5e186f5009e)) (q (w 0x240c0f488fd003e 0x3400d8909120e 0x444652400d8002 0x4222844b03be) (w 0x161429480688037 0x18201dc0010b02 0x1441dd8a0b013a 0x1bdc02e80070146)))) (q (q (q (w 0x13a028ca4b001a 0x14400686f900c6 0x30bc0fd40518dee 0x1f6430787710bb6) (w 0x1c76480cf005e 0x14c445d849500ba 0xec2c28581088a 0x10c48181f5191a)) (q (w 0x4cc068803b8002 0x2424145801f001a 0x5c0ab406180a2 0x14c43e58161088e) (w 0x12b40c782cf066e 0x33c26a844508ba 0x183c30887d50a82 0x3b247dd802f0eda))) (q (q (w 0x157401d805d000e 0x242c481800d03ea 0xa2c02186fd003e 0x34403080511212) (w 0x5c0758a0a802f 0x2a92017c00d00a2 0x10c72c80071d92 0x5c075804f005e)) (q (w 0x3402889091206 0xb2006c00103ea 0x1684061401784ce 0x32016c00105d2) (w 0x2622006c00119b6 0x54400b401d803a 0x5410240178296 0x36006802f8096))))))) (q (q (q (q (q (q (w 0x171c34681170079 0xdcc314870c8077 0x4395803b007b 0x1bdc006823f0077) (w 0x1465d9823e8087 0x1e2c51681c51481 0x1c1978037141a 0x102452d8841084a)) (q (w 0x3dc5e18d6516f2 0x242447e89110516 0x1e00f801d1206 0xe40038bb30515) (w 0x150a003c0490086 0x3ac4838b591df2 0xec48a86f1009e 0x3444d890311fa))) (q (q (w 0x235c4848911003a 0x10c01c80070002 0x188c11f40078092 0x8fa01bc6f7001a) (w 0x1b5c346403b801a 0xf439540438b8e 0xec01b850f0086 0x161201bc0010dee)) (q (w 0x4109403b8002 0x1760008580809f 0x29ba030c001041d 0x459140678002) (w 0x1ae0008c8c80d3 0x376a037c0011cf9 0x461840718002 0x1de00089dc80eb)))) (q (q (q (w 0x31fa03dc001181d 0x424e40818002 0x21600085e48107 0x181a043c0011759) (w 0x405540898002 0x3402880368003 0x6040488060806f 0x22e1338cd080a3)) (q (w 0xb6a046c3030191 0xc0c415408f8606 0x24e1818dd68123 0x185a04ac30318d5) (w 0xc0c03e409b8606 0x27e1818c6280fb 0xaca042c3030109 0xc0c17a40a78606))) (q (q (w 0x2ae18182d68153 0x1312056c3030a0d 0xe448740af8606 0x73c1e740b1806e) (w 0x28b409880d91d0e 0x1e1c3c58a3b0ea2 0x25c488832f141a 0xfc02f86951eae)) (q (w 0x196447e824310fa 0x12448184f70162 0x12c00382491082 0xdc484800d1136) (w 0x3619686aa800f 0x10a01bc4390699 0x1bdc01c85c70fb6 0x25e05f82e88087))))) (q (q (q (q (w 0x19e451681c50a31 0x2c67be85cd0f6e 0xf7c0a486e90ba1 0x8411f40b18162) (w 0xf401f4021800e 0xf601080430dee 0x229c45780b11141 0x4c01e4043913e)) (q (w 0x5fc0af87a88027 0x3d4405686891786 0x29e3228695014e 0xd64032c06506cd) (w 0x29c14186f90062 0x8401e80390026 0x8617484ae8027 0xb61aa84370059))) (q (q (w 0x9ba01bc43d006d 0x14484403d9af2 0x4c00388ff1136 0x9447540058092) (w 0x176c3628074804b 0xf9451989070ca2 0x2104015887d16b2 0xe47ab890f034e)) (q (w 0x23f401989d30f3a 0xcb448180051172 0x12402f8ec31796 0x4c488800711fe) (w 0x4c484400581a2 0x1c47f4005800a 0x3b0c01a40078026 0x1c02480130057)))) (q (q (q (w 0x2c4481403380be 0x1c01980490026 0x2d3a002c00500be 0xdcc1378ed300b6) (w 0x4c0028910800f 0x4c02580131212 0xf434640058022 0xce1e480048027)) (q (w 0xd600283af0649 0x17c403d866b19c5 0x6ac20080890fa2 0xfec002403d800a) (w 0x16e16a80048097 0x1203ac2f90009 0x6d4002407b8372 0x2b60d680048113))) (q (q (w 0x12059c3d70009 0xfdc00240b58802 0x2ee16580048173 0x1205ec3ff0009) (w 0x3634002406780ce 0x30e6058004817f 0x12062cc850009 0xcc72940918122)) (q (w 0x3266b480048067 0x12066cde10009 0x33b400240d19e9e 0x26e04d800481a7) (w 0x1204fc09f0009 0x105400240818102 0x36631a800481af 0x12041c0830009)))))) (q (q (q (q (q (w 0x21400240db9006 0x3761918004810b 0x12070c6c90009 0x225400240e38cce) (w 0x26604c800481cb 0x12073c3350009 0xc9400240e994ee 0x21e043800481db)) (q (w 0x12077c10d0009 0x33e400240af815e 0x16013800481e3 0xca013c5e11cfd) (w 0x664231403381de 0x3be53586f31496 0x9f405783970d69 0x3ce12880f0815f))) (q (q (w 0x252016c02d0ca9 0x17c350802d1bf6 0x6c6ac81de805b 0x6e02f803b088a) (w 0x17c14180a70515 0x22ec04081728077 0x4542de818100ae 0x1ac02e801b0a3e)) (q (w 0x11c481890f003e 0x242200dc7f10fb2 0x9644dc82b90052 0x8c00d813303fa) (w 0x1bbc48588b9065a 0xa2c37a803100be 0x6e48789111206 0x93c483836310f9)))) (q (q (q (w 0x30c06085db0bda 0x36405d82f715ca 0x2e40578bc31aca 0x11c00d88ff007e) (w 0x240c37a828b0062 0x6e487801f00be 0xec00d802d095d 0x6e37b889b0506)) (q (w 0x7c00d80211d91 0x6e01c805f0dee 0x379460d82ab0151 0xf406440218d42) (w 0xa602583f08047 0x187430f800d1329 0x6e113801a801b 0x27a016c26301c1))) (q (q (w 0xee02f8061014a 0x261a01ec6f7017d 0x21f4483832d0bc2 0x7c481890911fe) (w 0x200fc05f0dee 0x7c0e8400182aa 0x12e22a8044803f 0x44404f80810181)) (q (w 0x7c02f8085006e 0x7e0188039008e 0x24005835d0121 0xe4014805f003e) (w 0x11540aa8044803f 0xde04480ad007a 0x7c40b984cb0e45 0x2d4127835d0216))))) (q (q (q (q (w 0x11c01b801f01c6 0x6c01c80290062 0x2940ad804e803f 0x17c01d809f048a) (w 0x7e37a801e806f 0x3841ae827d011d 0x54c027403b8122 0x37402f808d005a)) (q (w 0x12400f40458036 0x12a00fc28b044e 0xb2023c089015a 0x11a016c01b01ba) (w 0x9c487404782aa 0x9e481887d120e 0x33200fc011003d 0xb400d80450492))) (q (q (w 0x3a2016c01f01da 0xb402f80af06ba 0x232016c011003e 0x54c066804f0492) (w 0x6c02f802d001e 0x3e00f80ed003e 0x3a4210807d06b9 0x17c00580010172)) (q (w 0x600f801b001e 0x19f4074869901a1 0x7c02f803b0002 0x3b4007800b0012) (w 0x6c01e8001803e 0x2402380008013 0x600f80ed0036 0xa0c0104009861a)))) (q (q (q (w 0x3b4000805f0012 0x112c0494001803e 0x402f869b05e2 0x218c06f810e8013) (w 0x240a005c9371262 0x24d2007c865076e 0x399422285890aca 0x19406f80cf0c22)) (q (w 0xe449e80011506 0x1fdc3b687d51c2a 0x23fc44f88ab1372 0x6e02f88631262) (w 0x6c01880110015 0x1c9402f889f126e 0xcb405881c28017 0x28c0008065000a))) (q (q (w 0x3940c5401b80be 0xae0158a86803f 0x1402f801b0436 0x4031401b8002) (w 0x9bc2c48018805b 0x37dc3db802d12ae 0x21944818a4b001e 0x6c4ad88c312b2)) (q (w 0x97c000805f000a 0x354761400f8002 0x24240208aa509de 0x282c37c8ec91206) (w 0x17c0078031031a 0x2fe2005c00b0e4a 0x3e14481630106 0x402f80650085)))))))) (q (q (q (q (q (w 0x294c005872514d6 0x11f4403400b8016 0x23ac22f86430142 0x16245c7829711e6) (w 0x9bc24286790196 0xc49a85130582 0x17c4988029005a 0x24f437e80150aba)) (q (w 0xe406f8001000a 0x24dc541800100ca 0x40034019949e 0xc160804c800f) (w 0xe40008029005a 0x1432003c039000e 0x120406d8e571796 0x119c16787cb1882))) (q (q (w 0x30cc2ed84b50a82 0x13d48088bb704fe 0x1ebc548832d0aba 0x2b0400687b7145a) (w 0x292c00a89f50f6a 0x17c00c800b150e 0x1400383bd0072 0x440038a0b0002)) (q (w 0x1a6c01a40078092 0xa005c0070002 0x360008149005a 0x2ac31d82fb01a5) (w 0x11e40ab829b00d2 0x16c44e68573165a 0x1bc1298077046a 0x214011809d00f6)))) (q (q (q (w 0xdd402f8423001e 0x3b405c800d01ae 0x400380350d2a 0x21d409c8182801f) (w 0x1bcc23180a3090a 0x745438a6b1496 0x24242ce80248033 0x22e4481885f122a)) (q (w 0x30c33c80191136 0x14006800f0006 0xd405c805f0d2a 0x1c076855d0002) (w 0x86442b40038016 0x25944c189a51126 0x124001400b9166 0x1a8405c800c8007))) (q (q (w 0x3600380ed007e 0x3600680b70005 0x3d8c013824900a1 0x25cc54887e91082) (w 0x240c30784850fee 0xe43508ec3003a 0x178401f805f01ce 0x21f448480eb120e)) (q (w 0x1c00180011df2 0xbc00380ed001a 0x2adc1d28aa88007 0x30402d83d2800f) (w 0x26429680090116 0x1a6c00082f100fe 0x34542f6801e8013 0xa4137837303c6))))) (q (q (q (q (w 0x13ea006c0030002 0x304299854900da 0x131c0f186930c96 0x32c16080bd0ba2) (w 0xc01483731a2a 0x3e1dd80390002 0x240a003c39d000d 0x244400080b10092)) (q (w 0x242400888ff00be 0x66541800f801e 0x292c00386a100a9 0x282c1c4821b065a) (w 0x17c00780030032 0x5c1f48b84800f 0x1d5403c80731b3e 0x282c35080030002))) (q (q (w 0x13bc76185031082 0x242448a89111796 0x17c007800711fe 0xbc0078a6b0022) (w 0x131c0f18692800f 0x2f400985d10c52 0x26c06580530582 0xdcc01f80291a2a)) (q (w 0x4001805f001a 0x25c010400d8072 0x4e0068a82801f 0x95c007823f0055) (w 0x402f814f000a 0x3400381f50006 0x4400680131416 0x1c40198036801f)))) (q (q (w 0x19c00a8087018e 0x1c001800f042a 0x1d405940078072 0x312007c00104c6) (w 0x3b4000807b0bee 0x115402c4011800e 0x274008800f02a2 0x2e4001805f010a)) (q (w 0x4073800d0012 0x1a007c00701da 0x3bc005401181e2 0x140078011049a) (w 0x3cc073800d0012 0x1c07680010006 0x412380108003 0x2480070006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h91 h92 h95 h97 h112 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568373 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,Z751,(R u126 Z1536 126),(R u127 Z2427 127)⟩,⟨⟨(R Z272 u2 2),Z3946,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z914 82),Z1852,Z2783⟩,⟨⟨(R u1 Z424 1),(R Z4036 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1126,Z2029,(R u59 Z3079 59)⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R Z1287 u91 91),(R Z2219 u123 123),Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,Z783,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z319,Z3969,Z319,Z319⟩,(R u18 Z982 18),(R Z1899 u97 97),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z472,(R Z4056 u112 112),Z472,Z472⟩,Z1184,Z2070,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,(R u59 Z1345 59),Z2252,Z3594⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3901 u91 91),(R Z165 u2 2),(R Z165 u2 2)⟩,Z805,(R u98 Z1742 98),Z2647⟩,⟨⟨Z345,Z3988,Z345,Z345⟩,Z1044,(R u98 Z1942 98),Z2912⟩,⟨⟨Z529,Z4076,Z529,Z529⟩,Z1211,(R u34 Z2128 34),Z3339⟩,⟨Z669,Z1407,Z2303,Z3635⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z385,Z4013,Z385,Z385⟩,(R u18 Z1077 18),Z2003,(R u126 Z2997 126)⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,Z1231,(R u59 Z2178 59),Z3452⟩,⟨Z707,Z1501,Z2333,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z771 u95 95),(R u126 Z1541 126),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z289,(R Z3952 u112 112),Z289,Z289⟩,Z934,Z1868,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z437 65),(R (R Z4041 u91 91) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1151 u31 31) u55 55),Z2041,Z3111⟩,⟨⟨Z622,(R Z4136 u112 112),Z622,Z622⟩,(R u18 Z1296 18),Z2223,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,Z787,(R (R Z1658 u92 92) u128 128),(R u115 Z2621 115)⟩,⟨⟨Z330,Z3973,Z330,Z330⟩,(R u82 Z999 82),Z1905,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,Z1189,Z2091,(R u127 Z3260 127)⟩,⟨⟨Z653,Z4163,Z653,Z653⟩,(R u59 Z1356 59),Z2259,Z3603⟩⟩,⟨⟨⟨Z177,Z3907,Z177,Z177⟩,Z811,Z1777,(R u115 Z2680 115)⟩,⟨⟨Z349,Z3996,Z349,Z349⟩,Z1053,(R u98 Z1949 98),Z2946⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,Z1215,(R u98 Z2148 98),Z3366⟩,⟨Z680,Z1447,Z2309,Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3930,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z886 18),(R u34 Z1814 34),Z2733⟩,⟨⟨Z401,Z4020,Z401,Z401⟩,(R u18 Z1088 18),Z2008,Z3007⟩,⟨⟨Z586,(R Z4115 u112 112),Z586,Z586⟩,Z1242,(R u59 Z2190 59),Z3462⟩,⟨Z718,Z1512,(R u126 Z2361 126),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z775 u95 95),Z1547,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z300,Z3958,Z300,Z300⟩,(R u115 Z953 115),Z1882,Z2802⟩,⟨⟨(R u65 Z447 65),(R Z4046 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1161,Z2053,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z631,Z4143,Z631,Z631⟩,Z1311,Z2230,Z3553⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,Z791,(R u34 (R u1 Z1669 1) 34),(R u115 Z2630 115)⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,(R u82 Z1012 82),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4067,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1196,Z2103,Z3319⟩,⟨Z658,Z1395,(R Z2275 u112 112),Z3615⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3913,(R Z190 u66 66),(R Z190 u66 66)⟩,Z820,Z1790,Z2690⟩,⟨⟨Z357,(R Z4000 u112 112),Z357,Z357⟩,Z1064,Z1962,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z547,Z4097,Z547,Z547⟩,Z1222,(R u98 Z2157 98),Z3397⟩,⟨Z692,(R (R Z1473 u31 31) u61 61),(R Z2323 u125 125),Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3936,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z901 82),(R u98 Z1829 98),(R Z2748 u125 125)⟩,⟨⟨Z405,(R Z4025 u112 112),Z405,Z405⟩,(R u82 Z1103 82),Z2013,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z604,Z4120,Z604,Z604⟩,Z1259,Z2201,Z3467⟩,⟨Z722,Z1527,(R u126 Z2365 126),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,Z779,(R (R Z1630 u31 31) u64 64),(R Z2539 u97 97)⟩,⟨⟨Z314,Z3963,Z314,Z314⟩,(R u18 Z971 18),Z1892,(R u127 Z2841 127)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,(R Z1179 u95 95),(R Z2061 u112 112),(R u126 Z3222 126)⟩,⟨⟨Z638,Z4147,Z638,Z638⟩,(R u82 Z1331 82),Z2240,Z3582⟩⟩,⟨⟨⟨Z139,Z3896,Z139,Z139⟩,Z795,(R u98 Z1736 98),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z341,(R Z3983 u91 91),Z341,Z341⟩,Z1027,(R u98 Z1932 98),(R Z2906 u128 128)⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,Z1200,(R Z2114 u97 97),Z3328⟩,⟨Z664,Z1401,(R Z2298 u47 47),Z3619⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3918,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R u1 Z833 1) 18),Z1799,Z2700⟩,⟨⟨Z377,Z4009,Z377,Z377⟩,Z1071,(R (R Z1984 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z561 u91 91),(R Z4105 u112 112),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1226,(R u98 Z2163 98),Z3434⟩,⟨Z701,(R (R Z1496 u95 95) u125 125),(R Z2328 u125 125),Z3688⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3942,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z907 82),(R u98 Z1839 98),Z2753⟩,⟨⟨(R u1 Z415 1),Z4031,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1113 82),Z2021,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z614 u92 92),Z4125,(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z1282 u91 91),Z2211,Z3493⟩,⟨(R (R Z747 u31 31) u47 47),Z1532,(R u127 Z2420 127),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,Z754,Z1538,(R u127 Z2428 127)⟩,⟨⟨Z275,Z3949,Z275,Z275⟩,(R u82 (R Z916 u66 66) 82),Z1854,(R u126 Z2787 126)⟩,⟨⟨(R u1 Z426 1),(R Z4038 u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1129,Z2031,(R u59 Z3080 59)⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1288,(R Z2220 u123 123),Z3524⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,Z784,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z320,Z3970,Z320,Z320⟩,(R u18 Z984 18),(R Z1900 u97 97),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨(R Z483 u2 2),Z4057,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1186,Z2076,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,Z1349,Z2253,Z3595⟩⟩,⟨⟨⟨Z172,Z3902,Z172,Z172⟩,Z806,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2671 u51 51)⟩,⟨⟨Z346,Z3993,Z346,Z346⟩,Z1046,(R u98 Z1943 98),(R u59 Z2926 59)⟩,⟨⟨Z530,Z4077,Z530,Z530⟩,Z1212,(R u34 Z2132 34),Z3341⟩,⟨Z670,Z1412,Z2304,Z3637⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3925,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z391,Z4014,Z391,Z391⟩,(R u18 Z1081 18),Z2005,(R u126 Z2998 126)⟩,⟨⟨Z568,Z4111,Z568,Z568⟩,Z1234,(R u59 Z2180 59),Z3456⟩,⟨Z709,Z1502,Z2342,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,Z772,(R u126 Z1542 126),(R Z2457 u47 47)⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,(R Z941 u51 51),Z1872,(R u126 Z2794 126)⟩,⟨⟨(R u65 Z440 65),(R Z4042 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1153 u31 31) u55 55),Z2043,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z624,(R Z4137 u112 112),Z624,Z624⟩,(R u18 Z1299 18),Z2224,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3857,(R u65 Z118 65),(R u65 Z118 65)⟩,Z788,(R u34 (R u1 Z1663 1) 34),(R u115 Z2623 115)⟩,⟨⟨Z331,Z3974,Z331,Z331⟩,(R u82 Z1000 82),(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z507 u66 66),Z4062,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1190,Z2093,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z654,Z4165,Z654,Z654⟩,(R u59 Z1357 59),Z2265,Z3604⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,Z814,(R u115 Z1780 115),(R u115 Z2681 115)⟩,⟨⟨Z350,Z3997,Z350,Z350⟩,Z1057,(R u98 Z1950 98),Z2947⟩,⟨⟨Z542,(R Z4085 u112 112),Z542,Z542⟩,Z1216,(R u98 Z2151 98),Z3375⟩,⟨Z681,(R (R Z1469 u31 31) u61 61),Z2311,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3931 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z887 18),(R u98 Z1826 98),Z2736⟩,⟨⟨Z402,Z4022,Z402,Z402⟩,(R u18 Z1093 18),Z2009,(R u126 Z3010 126)⟩,⟨⟨Z588,Z4116,Z588,Z588⟩,Z1247,Z2197,Z3463⟩,⟨Z719,Z1514,Z2362,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z776 u95 95),Z1606,Z2488⟩,⟨⟨Z308,Z3959,Z308,Z308⟩,(R u115 Z962 115),Z1886,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z449 65),(R Z4047 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1165,Z2056,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z633,Z4144,Z633,Z633⟩,(R u82 Z1319 82),Z2233,Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,Z792,(R u34 Z1720 34),(R u115 Z2632 115)⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,(R Z1021 u92 92),(R u34 Z1918 34),Z2897⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1197,Z2106,Z3323⟩,⟨Z659,Z1397,Z2276,Z3616⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3914,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z825 u112 112),(R u115 Z1791 115),Z2691⟩,⟨⟨Z362,Z4004,Z362,Z362⟩,Z1065,(R (R Z1979 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,Z1223,(R u98 Z2158 98),Z3405⟩,⟨Z694,Z1478,(R Z2325 u125 125),Z3682⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3937,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z902 82),(R u98 Z1836 98),(R Z2750 u125 125)⟩,⟨⟨Z406,Z4027,Z406,Z406⟩,(R u82 Z1107 82),Z2016,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z606,Z4121,Z606,Z606⟩,Z1268,Z2205,Z3488⟩,⟨Z723,Z1528,(R u126 Z2374 126),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,Z780,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z315,(R Z3964 u91 91),Z315,Z315⟩,(R u18 Z972 18),Z1893,(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,(R Z1180 u95 95),(R Z2062 u112 112),(R u126 Z3223 126)⟩,⟨⟨Z645,Z4148,Z645,Z645⟩,(R u82 Z1332 82),Z2241,Z3586⟩⟩,⟨⟨⟨Z146,Z3897,Z146,Z146⟩,Z796,(R u98 Z1737 98),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z342,(R Z3984 u91 91),Z342,Z342⟩,Z1037,(R u98 Z1936 98),(R Z2907 u128 128)⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,Z1202,(R Z2115 u97 97),Z3333⟩,⟨Z666,Z1402,(R (R Z2299 u47 47) u61 61),Z3620⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3919,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2707⟩,⟨⟨Z378,Z4010,Z378,Z378⟩,Z1072,Z1993,(R u126 Z2992 126)⟩,⟨⟨(R Z562 u91 91),Z4106,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1227,Z2166,Z3437⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),Z2329,Z3690⟩⟩,⟨⟨⟨Z244,Z3943,Z244,Z244⟩,(R u82 Z909 82),(R u98 Z1840 98),(R Z2778 u62 62)⟩,⟨⟨(R u1 Z417 1),Z4032,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),Z2025,(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨(R Z615 u92 92),Z4126,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1283 u91 91),Z2214,Z3495⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1533 126),(R u127 Z2422 127),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3767,(R u1 Z10 1),(R u1 Z10 1)⟩,Z763,(R u126 Z1539 126),(R Z2430 u112 112)⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,Z917,Z1866,(R u126 Z2788 126)⟩,⟨⟨Z429,(R Z4039 u91 91),Z429,Z429⟩,Z1130,Z2034,(R u59 Z3081 59)⟩,⟨⟨Z620,(R Z4133 u112 112),Z620,Z620⟩,(R u18 Z1290 18),(R Z2221 u123 123),Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3831,(R u1 Z103 1),(R u1 Z103 1)⟩,Z785,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z328,Z3971,Z328,Z328⟩,(R u18 Z985 18),(R Z1901 u97 97),(R u127 Z2852 127)⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,Z1187,Z2083,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,(R u59 Z1350 59),Z2257,Z3596⟩⟩,⟨⟨⟨Z175,Z3903,Z175,Z175⟩,Z808,Z1746,(R u115 Z2678 115)⟩,⟨⟨Z347,Z3994,Z347,Z347⟩,Z1051,(R u98 Z1944 98),(R u59 Z2927 59)⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,Z1213,(R u34 Z2135 34),Z3353⟩,⟨Z671,Z1413,Z2306,Z3639⟩⟩,⟨⟨⟨Z218,Z3928,Z218,Z218⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z396,(R Z4017 u91 91),Z396,Z396⟩,(R u18 Z1082 18),Z2006,(R u126 Z3003 126)⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,Z1235,(R u59 Z2184 59),Z3458⟩,⟨Z710,Z1503,Z2344,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z773 u95 95),(R u126 Z1545 126),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R Z296 u66 66),Z3956,(R Z296 u66 66),(R Z296 u66 66)⟩,Z949,Z1880,Z2795⟩,⟨⟨(R u65 Z443 65),(R Z4043 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1154 u31 31) u55 55),Z2044,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z626,(R Z4138 u112 112),Z626,Z626⟩,(R u18 Z1302 18),Z2228,Z3543⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,Z789,(R u34 (R u1 Z1666 1) 34),(R u115 Z2624 115)⟩,⟨⟨Z332,Z3976,Z332,Z332⟩,(R u82 Z1008 82),(R u34 Z1910 34),(R Z2882 u55 55)⟩,⟨⟨(R Z509 u66 66),Z4063,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1191,Z2096,Z3317⟩,⟨Z656,(R u59 Z1361 59),Z2269,Z3613⟩⟩,⟨⟨⟨Z185,(R Z3909 u112 112),Z185,Z185⟩,Z815,Z1781,(R u115 Z2682 115)⟩,⟨⟨Z351,Z3998,Z351,Z351⟩,Z1058,Z1955,Z2948⟩,⟨⟨Z543,Z4093,Z543,Z543⟩,Z1217,(R u98 Z2152 98),Z3380⟩,⟨Z690,(R (R Z1470 u31 31) u61 61),Z2315,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3933,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z890 18),(R u98 Z1827 98),Z2745⟩,⟨⟨Z403,Z4023,Z403,Z403⟩,(R u18 Z1094 18),Z2010,Z3015⟩,⟨⟨Z590,Z4117,Z590,Z590⟩,Z1248,Z2198,Z3464⟩,⟨Z720,(R Z1525 u62 62),(R u126 Z2363 126),Z3738⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3808,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z777,(R (R Z1628 u31 31) u64 64),(R Z2512 u51 51)⟩,⟨⟨Z309,Z3961,Z309,Z309⟩,(R Z964 u91 91),Z1887,(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨(R u65 Z450 65),(R Z4048 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1177 u95 95),(R Z2058 u112 112),(R u126 Z3220 126)⟩,⟨⟨Z634,Z4145,Z634,Z634⟩,(R u82 Z1322 82),Z2235,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,Z793,(R u34 (R Z1729 u2 2) 34),(R u115 Z2636 115)⟩,⟨⟨Z336,Z3981,Z336,Z336⟩,Z1023,(R u34 Z1922 34),Z2898⟩,⟨⟨Z513,Z4069,Z513,Z513⟩,Z1198,Z2109,Z3325⟩,⟨Z660,Z1399,Z2285,Z3617⟩⟩,⟨⟨⟨Z194,Z3915,Z194,Z194⟩,(R Z826 u112 112),(R u115 Z1792 115),Z2693⟩,⟨⟨Z369,Z4007,Z369,Z369⟩,Z1069,(R (R Z1982 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z556,Z4103,Z556,Z556⟩,Z1224,(R u98 Z2160 98),Z3417⟩,⟨Z695,Z1479,(R Z2326 u125 125),Z3684⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3938,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z903 82),(R u98 Z1837 98),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1108 82),Z2019,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z612 u92 92),Z4122,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1271,Z2207,Z3489⟩,⟨Z724,Z1529,(R u126 Z2375 126),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,Z781,Z1646,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z317,Z3965,Z317,Z317⟩,(R u18 Z973 18),Z1894,(R u127 Z2846 127)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,(R Z1181 u95 95),(R Z2063 u112 112),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z646,Z4149,Z646,Z646⟩,(R u82 Z1334 82),Z2242,Z3589⟩⟩,⟨⟨⟨Z159,Z3899,Z159,Z159⟩,Z797,(R u98 Z1739 98),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z343,Z3985,Z343,Z343⟩,Z1038,(R u98 Z1937 98),(R Z2909 u128 128)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,Z1208,(R Z2116 u97 97),Z3335⟩,⟨Z667,Z1404,(R (R Z2300 u47 47) u61 61),Z3632⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3921,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2710⟩,⟨⟨Z383,Z4011,Z383,Z383⟩,Z1074,Z1999,Z2994⟩,⟨⟨(R Z563 u91 91),Z4107,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1228,Z2170,Z3439⟩,⟨Z704,(R (R Z1499 u95 95) u125 125),Z2330,Z3697⟩⟩,⟨⟨⟨Z249,(R Z3944 u91 91),Z249,Z249⟩,(R u82 Z910 82),(R u98 Z1841 98),(R u126 Z2781 126)⟩,⟨⟨(R u1 Z420 1),(R Z4034 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1120 82),Z2026,Z3071⟩,⟨⟨(R Z616 u92 92),Z4128,(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1285 u91 91),(R Z2217 u123 123),Z3496⟩,⟨(R (R Z749 u31 31) u47 47),Z1534,(R u127 Z2424 127),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3793,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z765,Z1540,Z2446⟩,⟨⟨Z288,Z3951,Z288,Z288⟩,Z922,Z1867,Z2789⟩,⟨⟨(R u65 Z434 65),(R Z4040 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1132,Z2040,Z3091⟩,⟨⟨Z621,(R Z4134 u112 112),Z621,Z621⟩,(R u18 Z1293 18),(R Z2222 u123 123),Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,Z786,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z329,(R Z3972 u112 112),Z329,Z329⟩,(R u82 Z997 82),(R Z1903 u97 97),Z2859⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,Z1188,Z2088,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z652,Z4162,Z652,Z652⟩,(R u59 Z1351 59),Z2258,Z3602⟩⟩,⟨⟨⟨Z176,Z3906,Z176,Z176⟩,Z809,(R Z1770 u51 51),(R u115 Z2679 115)⟩,⟨⟨Z348,Z3995,Z348,Z348⟩,Z1052,(R u98 Z1948 98),(R u59 Z2928 59)⟩,⟨⟨Z536,Z4081,Z536,Z536⟩,Z1214,(R u98 Z2145 98),Z3359⟩,⟨Z677,Z1418,Z2307,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3929,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2732⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,(R u18 Z1087 18),Z2007,(R u126 Z3004 126)⟩,⟨⟨Z581,Z4114,Z581,Z581⟩,Z1236,(R u59 Z2186 59),Z3460⟩,⟨Z713,Z1506,(R Z2354 u62 62),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z774 u95 95),(R u126 Z1546 126),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R Z299 u66 66),Z3957,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u115 Z950 115),Z1881,(R u126 Z2799 126)⟩,⟨⟨(R u65 Z446 65),(R Z4045 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1155 u31 31) u55 55),Z2047,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z628,(R Z4139 u112 112),Z628,Z628⟩,(R u18 Z1305 18),Z2229,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z790,(R u34 (R u1 Z1668 1) 34),(R u115 Z2626 115)⟩,⟨⟨Z333,Z3977,Z333,Z333⟩,(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4065,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1192,Z2102,Z3318⟩,⟨Z657,(R Z1362 u31 31),(R Z2271 u112 112),Z3614⟩⟩,⟨⟨⟨Z187,Z3911,Z187,Z187⟩,Z817,(R u115 Z1789 115),(R u115 Z2683 115)⟩,⟨⟨Z353,(R Z3999 u112 112),Z353,Z353⟩,Z1063,Z1958,Z2958⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,Z1218,(R u98 Z2154 98),Z3395⟩,⟨Z691,(R (R Z1471 u31 31) u61 61),Z2317,Z3651⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3935,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R Z2747 u125 125)⟩,⟨⟨Z404,Z4024,Z404,Z404⟩,(R u18 Z1095 18),Z2011,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z593,Z4119,Z593,Z593⟩,Z1254,Z2200,Z3465⟩,⟨Z721,(R Z1526 u62 62),Z2364,Z3739⟩⟩⟩,⟨⟨⟨⟨Z88,Z3809,Z88,Z88⟩,Z778,(R (R Z1629 u31 31) u64 64),(R u115 Z2525 115)⟩,⟨⟨Z310,Z3962,Z310,Z310⟩,Z970,Z1888,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1178,(R Z2059 u112 112),(R u126 Z3221 126)⟩,⟨⟨Z637,Z4146,Z637,Z637⟩,(R u82 Z1323 82),Z2236,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3895,(R u65 Z130 65),(R u65 Z130 65)⟩,Z794,(R u98 Z1735 98),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z340,Z3982,Z340,Z340⟩,Z1025,(R u34 Z1923 34),Z2904⟩,⟨⟨Z517,(R Z4070 u112 112),Z517,Z517⟩,Z1199,(R Z2112 u97 97),Z3327⟩,⟨Z663,Z1400,(R (R Z2297 u47 47) u61 61),Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3916,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z827 u112 112),(R Z1794 u97 97),Z2699⟩,⟨⟨Z375,Z4008,Z375,Z375⟩,Z1070,(R (R Z1983 u47 47) u55 55),(R Z2963 u125 125)⟩,⟨⟨(R Z559 u91 91),Z4104,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1225,(R u98 Z2161 98),Z3424⟩,⟨Z698,(R (R Z1495 u95 95) u125 125),(R Z2327 u125 125),Z3686⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3940,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z906 82),(R u98 Z1838 98),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z411 1),Z4030,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1109 82),Z2020,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z613,(R Z4124 u112 112),Z613,Z613⟩,Z1280,Z2209,Z3491⟩,⟨Z735,(R u126 Z1530 126),(R Z2377 u112 112),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,Z782,(R (R Z1653 u92 92) u95 95),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z318,Z3966,Z318,Z318⟩,(R u18 Z981 18),Z1898,(R u127 Z2847 127)⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,Z1182,Z2064,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z647,Z4150,Z647,Z647⟩,(R Z1337 u92 92),Z2247,Z3591⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3900,(R Z164 u2 2),(R Z164 u2 2)⟩,Z804,(R u98 Z1740 98),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z344,Z3986,Z344,Z344⟩,Z1043,(R u98 Z1938 98),(R Z2910 u128 128)⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,Z1210,(R u34 Z2119 34),Z3337⟩,⟨Z668,Z1406,(R (R Z2302 u47 47) u61 61),Z3633⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3923 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z384,Z4012,Z384,Z384⟩,Z1076,Z2002,Z2995⟩,⟨⟨(R Z564 u91 91),Z4109,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1230,(R u59 Z2173 59),Z3451⟩,⟨Z706,Z1500,Z2331,Z3703⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,(R u82 Z912 82),Z1850,Z2782⟩,⟨⟨(R u1 Z421 1),(R Z4035 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1121 82),Z2028,(R u59 Z3074 59)⟩,⟨⟨(R Z617 u92 92),Z4129,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1286,Z2218,Z3498⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 Z1535 126),(R u127 Z2425 127),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
