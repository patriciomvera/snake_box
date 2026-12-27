import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2253226 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (lf 1466531) (lf 5436448843) (lf 1630362445917470762)) (node (node (lf 918828891648401546) (lf 126454307012636) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 63228026183699) (lf 136905641074869)) (node (node (lf 46731190542357) (lf 16643981370) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796967) (lf 8120901705) (lf 3375389)) (node (lf 50029859659787) (lf 47834058006599) (lf 12987084340327049003040) (lf 3440975))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 8707854109071898132620) (lf 132507057873069)) (node (node (lf 81605370651179753903570950) (lf 15704342558) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 166029477330958) (lf 1089988771796639890) (lf 136905573990584)) (node (node (lf 47830836371475) (lf 133054732320846) (lf 47830836371475) (lf 47830836371475)) (lf 16711622825) (lf 1794139) (lf 3309867)) (node (lf 33537319477269) (lf 118211393151111) (lf 893029) (lf 3440987))) (node (node (node (lf 110512261177481) (lf 126453501706256) (lf 110512261177481) (lf 110512261177481)) (lf 7046897705) (lf 114363102445710) (lf 132507057856689)) (node (node (lf 114910844559501) (lf 1876131) (lf 114910844559501) (lf 114910844559501)) (lf 32439284441139) (lf 16443449557) (lf 1056889)) (node (node (lf 48930482233367) (lf 136354072559706) (lf 48930482233367) (lf 48930482233367)) (lf 12685058205) (lf 120410617757850) (lf 3473719)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 127008761233574) (lf 3342691))) (node (node (node (lf 11476787339) (lf 126454038577176) (lf 11476787339) (lf 11476787339)) (lf 58827831877675) (lf 114912858284177) (lf 134156727894194)) (node (node (lf 5570256915) (lf 1876022) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 119311441649815) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 133056611369066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 581699) (lf 778331) (lf 3309885)) (node (lf 2214846481) (lf 99739700883462732043010058) (lf 136904835915945) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 827433) (lf 7315529805) (lf 130307900137643)) (node (node (lf 1140973579) (lf 136349911810076) (lf 1140973579) (lf 1140973579)) (lf 11879686285) (lf 120410953392339) (lf 66528306077753)) (node (node (lf 99516339658901) (lf 1876035) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 136903762043093) (lf 3440927)) (node (lf 85232590957988797898440714) (lf 56630151012359) (lf 1859683) (lf 3162451))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 6912663591) (lf 44535523106831) (lf 16175177901)) (node (node (lf 113259362508938) (lf 442403) (lf 113259362508938) (lf 113259362508938)) (lf 7583703085) (lf 6241820755) (lf 16443613373)) (node (node (lf 47832447049751) (lf 15369683030) (lf 47832447049751) (lf 47832447049751)) (lf 33539064487979) (lf 12765570287955625001034) (lf 3457327)) (node (lf 86322065875085) (lf 1035941177416278150) (lf 1941733) (lf 3244381))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 62127843434573) (lf 132506990543024)) (node (node (lf 7674566190327676371080) (lf 15704809578) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284424723) (lf 16443416725) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 15705350250) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1548445) (lf 6241869853) (lf 3211577)) (node (lf 18144022454287) (lf 14027399305) (lf 62129454243881) (lf 3457383))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 58827831861259) (lf 941365585509941392) (lf 2007157)) (node (node (lf 10403094675) (lf 16241279030) (lf 10403094675) (lf 10403094675)) (lf 7852236853) (lf 118761685926038) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 136355683172466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 630857) (lf 6376087639) (lf 3195205)) (node (lf 10625473221738958618640) (lf 129206509478091) (lf 132506789159081) (lf 3285391)))) (node (node (node (node (lf 89070240874630) (lf 3506553) (lf 89070240874630) (lf 89070240874630)) (lf 1482915) (lf 15906480331) (lf 129207784521898)) (node (node (lf 5301739535) (lf 475166) (lf 5301739535) (lf 5301739535)) (lf 15906218125) (lf 120410819158163) (lf 13872528070710125068344)) (node (node (lf 954862087519248530) (lf 16241279043) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 136903762043033) (lf 3293473)) (node (lf 119857237680274) (lf 98531217821732469624815622) (lf 106994141370980030466244642) (lf 3359063))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 12322848423038629232654) (lf 70926084186217)) (node (node (lf 26940249612303) (lf 1335363) (lf 26940249612303) (lf 26940249612303)) (lf 11879686289) (lf 7852499029) (lf 16376496316)) (node (node (lf 118207768879251) (lf 133055269191766) (lf 118207768879251) (lf 118207768879251)) (lf 1414163272303001642) (lf 121510733439179) (lf 3211569)) (node (lf 121506572230797) (lf 5973286983) (lf 1612345848116297766) (lf 3440993))) (node (node (node (lf 2885902347) (lf 10939990040) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 5436465169) (lf 64329148424243)) (node (node (lf 7674638256168252833928) (lf 16643981347) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031301390908245950482) (lf 48934106587159) (lf 3326211)) (node (node (lf 101715094462601) (lf 16242221170) (lf 101715094462601) (lf 101715094462601)) (lf 1548465) (lf 14832853205) (lf 3391803)) (node (lf 10551960966121102983182) (lf 8560262142083443769480) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 95117487743115) (lf 10469425180) (lf 95117487743115) (lf 95117487743115)) (lf 1417261) (lf 1728595) (lf 13724918087123332661300)) (node (node (lf 12013723795) (lf 14362001466) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 5973401685) (lf 3162391)) (node (lf 32437539397651) (lf 1679561) (lf 6376054815) (lf 3342661)) (node (lf 10805780625) (lf 129207314800843) (lf 8855486620552901755048) (lf 3457393)))) (node (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (lf 1482925) (lf 14027432077) (lf 13429720636300764741676)) (node (node (lf 2080497671) (lf 14630469662) (lf 2080497671) (lf 2080497671)) (lf 3288653839) (lf 133605092909203) (lf 136905641107641)) (node (node (lf 30238650343447) (lf 15369617486) (lf 30238650343447) (lf 30238650343447)) (lf 12416622745) (lf 977398781112287384) (lf 3260709)) (node (lf 33537319477275) (lf 127008023060679) (lf 1089999767986790562) (lf 3490135))) (node (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 113813078204559) (lf 13577380161132188991536)) (node (node (lf 79724190736521) (lf 14362632278) (lf 79724190736521) (lf 79724190736521)) (lf 132503030800529) (lf 14832804051) (lf 134156258083004)) (node (node (lf 117657945956486) (lf 126458467762266) (lf 117657945956486) (lf 117657945956486)) (lf 1548349) (lf 120960977617098) (lf 3309875)) (node (lf 121508719730829) (lf 5436416009) (lf 127558852821190) (lf 3539297))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 7583965201) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 13825065014) (lf 1812127763) (lf 1812127763)) (lf 133052988022946) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 119307280490633) (lf 131956831289446) (lf 119307280490633) (lf 119307280490633)) (lf 1450145) (lf 14832853149) (lf 3522875)) (node (lf 18144022470681) (lf 58829979639883) (lf 136905372803303) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 63227623530515) (lf 16443662549)) (node (node (lf 14161436819) (lf 15435874362) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 66526426882073) (lf 3424537)) (node (lf 50031738724379) (lf 1876173) (lf 6241787937) (lf 3162443)) (node (lf 417827) (lf 981897982156300426) (lf 59930565173323) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3277173) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 6241755211) (lf 1630362445917274154)) (node (node (lf 918828892453707914) (lf 128653330300956) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 102157552558725185994768402) (lf 16443416757)) (node (node (lf 10182981059645553156114) (lf 13825065027) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 31339772796951) (lf 5973286937) (lf 3522845)) (node (lf 50031738740763) (lf 56630687899719) (lf 12987084340327048937504) (lf 3457359))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (lf 3691323431) (lf 1695823) (lf 15906726093)) (node (node (lf 113809185431691) (lf 16107044894) (lf 113809185431691) (lf 113809185431691)) (lf 166029074677774) (lf 1089990970819895442) (lf 1121530463204868280)) (node (node (lf 47832446984211) (lf 136353267253326) (lf 47832446984211) (lf 47832446984211)) (lf 16711622809) (lf 51133398278219) (lf 3359023)) (node (lf 51131384602653) (lf 127007486173319) (lf 958565) (lf 3473755))) (node (node (node (lf 110512261243017) (lf 128652524994576) (lf 110512261243017) (lf 110512261243017)) (lf 7046766601) (lf 113813011087502) (lf 132507057660081)) (node (node (lf 114910844559497) (lf 15435874339) (lf 114910844559497) (lf 114910844559497)) (lf 63225610018867) (lf 14564368533) (lf 1056881)) (node (node (lf 48932092846103) (lf 15435874405) (lf 48932092846103) (lf 48932092846103)) (lf 1548469) (lf 1810525) (lf 3506487)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 1908841) (lf 3359079))) (node (node (node (lf 13624270987) (lf 128653061865496) (lf 13624270987) (lf 13624270987)) (lf 3959775243) (lf 132505178595473) (lf 134156727763122)) (node (node (lf 5570453523) (lf 15435874358) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 118211661586583) (lf 3326223)) (node (node (lf 7969822190145161576596) (lf 136355146301546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 614467) (lf 778327) (lf 3350935)) (node (lf 2214830105) (lf 99740291179273090748661770) (lf 128108608430249) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (lf 10773348927599370633250) (lf 7315628109) (lf 129758144512202)) (node (node (lf 1140973575) (lf 286750) (lf 1140973575) (lf 1140973575)) (lf 15906250925) (lf 133605092925651) (lf 66528305946681)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 119311441764505) (lf 3473695)) (node (lf 120407060603027) (lf 56630687883271) (lf 63229100089443) (lf 3277139))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 6912532487) (lf 12322848423588720623686) (lf 15906480301)) (node (node (lf 113259362508934) (lf 1335350) (lf 113259362508934) (lf 113259362508934)) (lf 7583703081) (lf 7852433491) (lf 16443482301)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 33539064487963) (lf 12765570287955625000986) (lf 3506479)) (node (lf 103914386186389) (lf 1035945575462789254) (lf 2007269) (lf 3342685))) (node (node (node (lf 1812062219) (lf 85772107743256) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 5436465225) (lf 132506722107568)) (node (node (lf 7674638247921714299016) (lf 16107462768) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3227907)) (node (node (lf 84122774184073) (lf 16107044965) (lf 84122774184073) (lf 84122774184073)) (lf 12685058205) (lf 6241820701) (lf 3277113)) (node (lf 18144022421519) (lf 15638143177) (lf 66527500755017) (lf 3506535))) (node (node (node (lf 7453250302387237781643) (lf 10469228572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90068884532266470469812234) (lf 1080978823360118928) (lf 66528306159701)) (node (node (lf 12013707411) (lf 16643981366) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 118761685827734) (lf 3490067)) (node (lf 1269787) (lf 696393) (lf 6376087631) (lf 3227973)) (node (lf 88521223381137) (lf 113813212455051) (lf 136904835670185) (lf 3375473)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 1417385) (lf 13758980237) (lf 1941613)) (node (node (lf 2080497675) (lf 548894) (lf 2080497675) (lf 2080497675)) (lf 8707709976289488486540) (lf 133604958691475) (lf 13872528070709319761976)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 136903762026649) (lf 3178789)) (node (lf 119857237680266) (lf 118211393167559) (lf 133606435250403) (lf 3408215))) (node (node (node (lf 13355901063) (lf 9664118800) (lf 13355901063) (lf 13355901063)) (lf 92370185240710) (lf 114912858300615) (lf 62129722695729)) (node (node (lf 44533509398543) (lf 13825064995) (lf 44533509398543) (lf 44533509398543)) (lf 16174686381) (lf 6241820693) (lf 16376365244)) (node (node (lf 118207768879239) (lf 136353804124246) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001626) (lf 121510733439131) (lf 3244337)) (node (lf 103914386137229) (lf 7047028807) (lf 1612345848116068390) (lf 3473761))) (node (node (node (lf 5033385995) (lf 10200989720) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 7583965261) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 16644333688) (lf 1204243) (lf 1204243)) (lf 92487031319405306755432466) (lf 48934106488855) (lf 3350935)) (node (node (lf 119307280507017) (lf 16643981413) (lf 119307280507017) (lf 119307280507017)) (lf 1548449) (lf 121510733455517) (lf 3440955)) (node (lf 10551960966121102950414) (lf 1663051) (lf 108807456308923179341512744) (lf 3342697))) (node (node (node (lf 112709673787531) (lf 10469457948) (lf 112709673787531) (lf 112709673787531)) (lf 3288703019) (lf 50033618231379) (lf 16712114419)) (node (node (lf 14161207443) (lf 14630469690) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 5973401673) (lf 3277079)) (node (lf 50029725442067) (lf 1745097) (lf 6375989279) (lf 3162439)) (node (lf 1335331) (lf 120410416439435) (lf 9150634525732254580904) (lf 3482023)))) (node (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 1876141) (lf 15906611405) (lf 13429734148748914294828)) (node (node (lf 43432789794823) (lf 827422) (lf 43432789794823) (lf 43432789794823)) (lf 2886000655) (lf 133605361344659) (lf 136904835801273)) (node (node (lf 47830836387863) (lf 126457662455886) (lf 47830836387863) (lf 47830836387863)) (lf 16711622837) (lf 1117012018962530456) (lf 3309861)) (node (lf 51129505521691) (lf 118210990497927) (lf 1876069) (lf 3211609))) (node (node (node (lf 110511187370119) (lf 119856431841296) (lf 110511187370119) (lf 110511187370119)) (lf 3825541159) (lf 114363102478534) (lf 13577380161132188794928)) (node (node (lf 97316511015053) (lf 14630469667) (lf 97316511015053) (lf 97316511015053)) (lf 16174686353) (lf 16443416787) (lf 1056863)) (node (node (lf 117657878806662) (lf 128657491050586) (lf 117657878806662) (lf 117657878806662)) (lf 33539064504349) (lf 120960977617050) (lf 3359031)) (node (lf 6936696433977169445004) (lf 7047028745) (lf 127558852821158) (lf 3162467))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 132505178595533) (lf 134706483716307)) (node (node (lf 3422740499) (lf 14362001462) (lf 3422740499) (lf 3422740499)) (lf 133052920774802) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 119309428007061) (lf 133056342933606) (lf 119309428007061) (lf 119309428007061)) (lf 12685090993) (lf 14832803997) (lf 3178813)) (node (lf 18144022470673) (lf 50033081278475) (lf 132506789404873) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 63228026216531) (lf 16443662517)) (node (node (lf 7748434236364146507923) (lf 15704342586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 8120901717) (lf 3490073)) (node (lf 32437673615379) (lf 1876181) (lf 5973352481) (lf 3244363)) (node (lf 811043) (lf 1053955576194228362) (lf 59930564976683) (lf 3424627))))) (node (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (lf 368681) (lf 7315497035) (lf 1630361895557480490)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 102158438002440724053245970) (lf 9150688575524852891828)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 8120901657) (lf 3359007)) (node (lf 50031738707987) (lf 56630687948871) (lf 12987084340326780502048) (lf 3490127))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 44535523139655) (lf 15906726061)) (node (node (lf 113809185431687) (lf 16241279006) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 1744981) (lf 136904768684216)) (node (node (lf 30238650327047) (lf 119861129461846) (lf 30238650327047) (lf 30238650327047)) (lf 136901614182553) (lf 51133398278171) (lf 3408175)) (node (lf 51131384569877) (lf 127008023044231) (lf 1876195) (lf 3490139))) (node (node (node (lf 900812294115631238) (lf 131951059927056) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 1712209) (lf 132506990739664)) (node (node (lf 114910844690577) (lf 15436374118) (lf 114910844690577) (lf 114910844690577)) (lf 63225878454323) (lf 16443482325) (lf 3162371)) (node (node (lf 48932092911641) (lf 15436914790) (lf 48932092911641) (lf 48932092911641)) (lf 12684992669) (lf 6241869909) (lf 3522871)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 66528037642343) (lf 3408231))) (node (node (node (lf 11476885643) (lf 131951596797976) (lf 11476885643) (lf 11476885643)) (lf 7181131819) (lf 132505178579089) (lf 1099011914909499570)) (node (node (lf 82814444134824463330082835) (lf 15704342582) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094107701) (lf 118761685926086) (lf 3457297)) (node (node (lf 7969822186296669536392) (lf 133057014022256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 680003) (lf 778319) (lf 3547567)) (node (lf 2214830097) (lf 99740291233316286277107722) (lf 136905372803273) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (lf 1384611) (lf 14027432139) (lf 129758144512170)) (node (node (lf 2080514063) (lf 1335326) (lf 2080514063) (lf 2080514063)) (lf 12684992653) (lf 118211795902611) (lf 13872528070710125199448)) (node (node (lf 117110136348821) (lf 15704342595) (lf 117110136348821) (lf 117110136348821)) (lf 1396146124410372118) (lf 136903762043081) (lf 3490079)) (node (lf 120407060603019) (lf 98530627489893313900199942) (lf 106993846205060452603936802) (lf 3293523))) (node (node (node (lf 11208351879) (lf 9663922192) (lf 11208351879) (lf 11208351879)) (lf 56628540137479) (lf 12322848423588720623630) (lf 8855504637150434525356)) (node (node (lf 113259295359110) (lf 475171) (lf 113259295359110) (lf 113259295359110)) (lf 7583703057) (lf 6241853525) (lf 15906611389)) (node (node (lf 84022336846697872777953286) (lf 128657222615126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33539064422427) (lf 12765570287955624935450) (lf 3522863)) (node (lf 121506572230805) (lf 1646665) (lf 1892455) (lf 3318163))) (node (node (node (lf 2885804043) (lf 10200793112) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 62127843434569) (lf 1085497268139327664)) (node (node (lf 7674638256168252850316) (lf 16241279011) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225610002451) (lf 1761367) (lf 3260675)) (node (node (lf 101715094462613) (lf 16108003440) (lf 101715094462613) (lf 101715094462613)) (lf 12684992669) (lf 6241755165) (lf 3309881)) (node (lf 17044242358287) (lf 14564270217) (lf 66527500754985) (lf 3539303))) (node (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 94569476931722) (lf 1080978823360086160) (lf 66528306159669)) (node (node (lf 14161191059) (lf 548922) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 118211594469526) (lf 3178773)) (node (lf 32437673631771) (lf 696397) (lf 6376087583) (lf 3260741)) (node (lf 10805813401) (lf 129207314784459) (lf 9150666052579048063176) (lf 3408241)))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (lf 1482921) (lf 14832771277) (lf 62129722712141)) (node (node (lf 43432789794827) (lf 13825064990) (lf 43432789794827) (lf 43432789794827)) (lf 3288686631) (lf 133605361377491) (lf 136905641238745)) (node (node (lf 30238247673875) (lf 119860592590926) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136281) (lf 136903761928345) (lf 3195173)) (node (lf 119857170497674) (lf 127007486189767) (lf 1053968771944571042) (lf 3424599))) (node (node (node (lf 13356032135) (lf 9664151568) (lf 13356032135) (lf 13356032135)) (lf 126455045701766) (lf 114912858300559) (lf 62129722499121)) (node (node (lf 82209907429036952849072140) (lf 13825761358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879653521) (lf 7852433429) (lf 15839494332)) (node (node (lf 83573018345606) (lf 14630559834) (lf 83573018345606) (lf 83573018345606)) (lf 1414163272302936090) (lf 121510733373595) (lf 3309873)) (node (lf 121506572181645) (lf 5973352521) (lf 1612345298024710182) (lf 3490145))) (node (node (node (lf 5033517067) (lf 10201022488) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 7583965257) (lf 1666395641519816754)) (node (node (lf 1812111379) (lf 475190) (lf 1812111379) (lf 1812111379)) (lf 133602810945683) (lf 12617996333166656897094) (lf 3449251)) (node (node (lf 119309428007063) (lf 16644874360) (lf 119309428007063) (lf 119309428007063)) (lf 1515697) (lf 14832853197) (lf 3473723)) (node (lf 10551960965571011592206) (lf 50033081294923) (lf 108807751456828358694338600) (lf 3359083))) (node (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (lf 4094009387) (lf 63227757764691) (lf 136905641320661)) (node (node (lf 12013756563) (lf 827450) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 8120901719) (lf 3293463)) (node (lf 32437539397643) (lf 1876169) (lf 6241853521) (lf 3211591)) (node (lf 319523) (lf 129206509461643) (lf 9150666052578913616040) (lf 3506545)))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 1876149) (lf 14832738445) (lf 16175177963)) (node (node (lf 5301723143) (lf 1875998) (lf 5301723143) (lf 5301723143)) (lf 166029477363750) (lf 1089990970954121427) (lf 136905574121688)) (node (node (lf 47832447000599) (lf 128656685744206) (lf 47832447000599) (lf 47832447000599)) (lf 136901614280857) (lf 1117012018962432152) (lf 3326245)) (node (lf 51129237069845) (lf 127007083520135) (lf 827491) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 9664503824) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 936862535504150670) (lf 13577380161131920359472)) (node (node (lf 97316511015049) (lf 14631067738) (lf 97316511015049) (lf 97316511015049)) (lf 1080961228892078224) (lf 14295916693) (lf 25636634718)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 33539064438813) (lf 120960977551514) (lf 3408183)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1044962122311188646) (lf 3260771))) (node (node (node (lf 13624254603) (lf 10201374744) (lf 13624254603) (lf 13624254603)) (lf 3959791659) (lf 114912858316945) (lf 134706483716275)) (node (node (lf 5570224147) (lf 14630469686) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 119311441748167) (lf 3383707)) (node (node (lf 119309428007049) (lf 136354877866086) (lf 119309428007049) (lf 119309428007049)) (lf 12416589985) (lf 14832738461) (lf 3244349)) (node (lf 2214846493) (lf 58829174300683) (lf 132506789404841) (lf 3506539))) (node (node (node (lf 112711552868493) (lf 10469810204) (lf 112711552868493) (lf 112711552868493)) (lf 7315365933) (lf 50033618214931) (lf 16712114389)) (node (node (lf 15944596496403) (lf 16107044922) (lf 15944596496403) (lf 15944596496403)) (lf 16443154581) (lf 5973385241) (lf 3522841)) (node (lf 50029859659795) (lf 125358554317000) (lf 12987084340327049003088) (lf 3342667)) (node (lf 1368227) (lf 1053962173263995018) (lf 58830516477995) (lf 3473779))))) (node (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (lf 434217) (lf 6241787981) (lf 130307900334283)) (node (node (lf 17043571204107) (lf 133051376877596) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 117108257235091) (lf 14630469699) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3408159)) (node (lf 50031738707979) (lf 47834057990151) (lf 12987084339227268874272) (lf 3539279))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (lf 3691307015) (lf 44535523139599) (lf 16175177933)) (node (node (lf 79174434898054) (lf 16643981342) (lf 79174434898054) (lf 79174434898054)) (lf 3288702993) (lf 5973385299) (lf 16443613405)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 1116994424494424216) (lf 51133398212635) (lf 3440943)) (node (lf 85837127663781805736280084) (lf 963883583378350214) (lf 1908965) (lf 3539291))) (node (node (node (lf 900812294652502150) (lf 133050571571216) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524455) (lf 5436465229) (lf 132506990739632)) (node (node (lf 6493974569610265067656) (lf 15704342563) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225475784723) (lf 14832803989) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 15704342629) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1548461) (lf 6241869901) (lf 3178809)) (node (lf 18144022454295) (lf 15638077641) (lf 62129454243913) (lf 3424615))) (node (node (node (lf 13624369291) (lf 133051108442136) (lf 13624369291) (lf 13624369291)) (lf 7181000715) (lf 132505178546321) (lf 133605831098546)) (node (node (lf 10134659219) (lf 16107044918) (lf 10134659219) (lf 10134659219)) (lf 7852204085) (lf 972895731106496662) (lf 3490065)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 811075) (lf 778271) (lf 3178821)) (node (lf 2214797329) (lf 120410416455883) (lf 136905372803241) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 14832738507) (lf 129758144315562)) (node (node (lf 43432789811215) (lf 442398) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 133605361361107) (lf 13872528070710125199416)) (node (node (lf 954862087250813074) (lf 16107044931) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 119311441666201) (lf 3522847)) (node (lf 85772310036618) (lf 98531217785703672605851654) (lf 106994141352965631956762658) (lf 3342675))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (lf 88859811120682653817520134) (lf 12322848423588720590862) (lf 1974385)) (node (node (lf 1187857) (lf 1335354) (lf 1187857) (lf 1187857)) (lf 11216124826914660876304) (lf 7852466261) (lf 16376496348)) (node (node (lf 84023517438318590189256710) (lf 131955757547606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3178801)) (node (lf 103914386186381) (lf 5436416071) (lf 1612345848116297798) (lf 3375457))) (node (node (node (lf 5033287691) (lf 10200834072) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 7583965263) (lf 1990771)) (node (node (lf 7674638256168252850312) (lf 16241680498) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878437907) (lf 48934106587207) (lf 3293443)) (node (node (lf 119307280507029) (lf 16241279077) (lf 119307280507029) (lf 119307280507029)) (lf 1548473) (lf 12839352759550854397980) (lf 3359035)) (node (lf 10551960966121102983190) (lf 15638012041) (lf 66528037642313) (lf 3178857))) (node (node (node (lf 86321394720907) (lf 10940022812) (lf 86321394720907) (lf 86321394720907)) (lf 1053936882281627786) (lf 1080978823225868432) (lf 13724904574675183108148)) (node (node (lf 10403111059) (lf 13825065018) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 1777753) (lf 3277077)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 6376054863) (lf 3293509)) (node (lf 10805813393) (lf 120410282221707) (lf 9150666052579048063144) (lf 3441009)))) (node (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 1876137) (lf 15906513101) (lf 62129722712109)) (node (node (lf 5301723147) (lf 14362001438) (lf 5301723147) (lf 5301723147)) (lf 3288686607) (lf 120410953375891) (lf 136905641238713)) (node (node (lf 17044108140551) (lf 13825253454) (lf 17044108140551) (lf 17044108140551)) (lf 11511308765289616048152) (lf 1117012018962530504) (lf 3227941)) (node (lf 1286173) (lf 113812943986823) (lf 1089997568963535010) (lf 3473751))) (node (node (node (lf 84122371432583) (lf 113259361976336) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 114912858267791) (lf 13577380161132188991568)) (node (node (lf 82209907429036952849072136) (lf 14362001443) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16174686377) (lf 14564368595) (lf 134156258083004)) (node (node (lf 117657945956498) (lf 15369715802) (lf 117657945956498) (lf 117657945956498)) (lf 1414162721943142426) (lf 120410684874907) (lf 3162419)) (node (lf 121508719730837) (lf 7047094345) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 5436416017) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 548918) (lf 3422724115) (lf 3422724115)) (lf 98968060313746) (lf 12617996333166656897046) (lf 3482023)) (node (node (lf 101715094446217) (lf 128658296356966) (lf 101715094446217) (lf 101715094446217)) (lf 1515681) (lf 121510733389981) (lf 3506491)) (node (lf 1318945) (lf 58829979623499) (lf 108807751488355205353373736) (lf 3391851))) (node (node (node (lf 112710479093899) (lf 113260167282716) (lf 112710479093899) (lf 112710479093899)) (lf 7315234859) (lf 63228026200147) (lf 136905641320629)) (node (node (lf 14161240211) (lf 1876026) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 5973401625) (lf 3375385)) (node (lf 50029725442059) (lf 1745101) (lf 6241853473) (lf 3342663)) (node (lf 352291) (lf 129207314768011) (lf 1925227) (lf 3539313)))) (node (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (lf 1026919682631073954) (lf 15906480269) (lf 132507057873101)) (node (node (lf 5301854223) (lf 15435874334) (lf 5301854223) (lf 5301854223)) (lf 166029477363726) (lf 981902380739747986) (lf 136905574121656)) (node (node (lf 30238650327059) (lf 131955220676686) (lf 30238650327059) (lf 30238650327059)) (lf 12416524441) (lf 1117012018828214424) (lf 3211559)) (node (lf 51131384569883) (lf 127008023109831) (lf 860261) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 15369109520) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 114363102478478) (lf 132507057856721)) (node (node (lf 97316510998665) (lf 1335397) (lf 97316510998665) (lf 97316510998665)) (lf 1466419) (lf 14832836821) (lf 8658034801)) (node (node (lf 31338296188951) (lf 133055537627226) (lf 31338296188951) (lf 31338296188951)) (lf 1423171020843745308) (lf 990912328639266970) (lf 3424567)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 127558852591782) (lf 3309923))) (node (node (node (lf 10403045515) (lf 15369175064) (lf 10403045515) (lf 10403045515)) (lf 7181017131) (lf 132505178595529) (lf 134156727894226)) (node (node (lf 3422773267) (lf 827446) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 119311441748119) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442483872) (lf 995415378645057692) (lf 3277117)) (node (lf 2214846489) (lf 58829979607051) (lf 136904835915977) (lf 3539307))) (node (node (node (lf 112711552966797) (lf 15369207836) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 63227757748243) (lf 16712114357)) (node (node (lf 29139004497941) (lf 16241279034) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424759956) (lf 66526426865689) (lf 3244315)) (node (lf 32437673615371) (lf 1630279) (lf 12986931216839938277408) (lf 3359055)) (node (lf 1400995) (lf 1679437) (lf 1630362445917470794) (lf 3506547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18624b5c49509c9 0x1594215496d8b42 0xdf24b8c44f12df 0xef421f4973878a) (w 0x23414f49758886 0x1f0e40e87c292ef 0x1c9a382c81d0e09 0x25ee3e38979901e)) (q (w 0x25f64b3850510c9 0x29a4bfc183039d 0x117421f498180c2 0x2616407880c9307) (w 0x261e406880f0fdd 0x16e24c4c3c50a3d 0x143c1be498b8b26 0x1c8e40e8722931b))) (q (q (w 0x2036406880f0f61 0x1714346498f8b0a 0x24e40c188f89323 0x265638287ae9327) (w 0x206c35e499783a6 0x207440549998dba 0x267640e87ae9337 0x1ebc4cfc81d1035)) (q (w 0x268e2c289a18d7a 0x1d3a4d2c7c31015 0x1164416474f903a 0x1eb438d49a79146) (w 0x26a61b7820b0ede 0x16d44d5c6d70f91 0x267e4cf880a935b 0x1cea4d7c9910d7a)))) (q (q (q (w 0xfc429c499b9336 0x26ce12585f49363 0x25ca4dac02b0881 0x26e622089b7881a) (w 0x26ee40d881d0fd5 0x26f622e846106f9 0x1c3a4dfc3eb06f9 0x20243f149c18db6)) (q (w 0x18661b786190ed6 0xa72373c7b70dcd 0x1c8c3f549c38452 0x271e41286bc938b) (w 0x1c3c35e86db104d 0x1ca43f9870a8e1f 0x272e23084409393 0x24924e6c13309d5))) (q (q (w 0x7424e7c5610ac6 0x26e422149d18306 0x15842b388989373 0x2756132829e93a7) (w 0xe7c42049d79122 0xe7c49c49d99072 0x205439b49db924a 0x82c16887130e6f)) (q (w 0xaac2e8863893bb 0xef41e284ea8ba3 0xea422d837c93bf 0x27240e849e1877a) (w 0x77c08c81d293c7 0x279e17582d693cb 0x7024f4c61d0c89 0x12dc4db49eb8692))))) (q (q (q (q (w 0x27be28886a493db 0x182a4f8c6730cc5 0x179434e49f38c3a 0x27de18f816893eb) (w 0x1ed24fcc8b90021 0x1fcc3c149fb8f6e 0x1e163db87848f07 0x1b5439f49fd8e56)) (q (w 0x27fe4ca85828dab 0x28060c5818d0021 0x1ebc3cec81d0f39 0x281636c87569407) (w 0x1c1c503c8190ea1 0x281650287a49413 0x28064578a0111e5 0x4245ec8bd0021))) (q (q (w 0x1b4c3b848af915e 0x10ea505c71d06de 0x208435e4a0d873e 0x15541f3853c9043) (w 0x2636285898c941f 0xc2a508c6d70e51 0x2c0c84a13861e 0x15c448941918326)) (q (w 0x15bc44b4193912a 0x420c9c1930ae6 0x1cea460c37d1182 0x1b643a14a15903a) (w 0x16a42d586ae942f 0x1e5640787949433 0x287626c8a1b8e12 0x1c223c8c81d0f21)))) (q (q (q (w 0x1b6c3fb4a1f8daa 0x3bc09d4a218c7a 0x22ae45580109447 0x1af439487f31045) (w 0x1cb2512c2a10e53 0x15541be4a278db6 0x236c27a88ea9453 0x28b63c887ae9457)) (q (w 0x1c32517c32302d1 0x1444350470d8db2 0x1d2440b87149463 0x1ed42c147498416) (w 0x22e410f46d98db2 0x1d9c1b748b99252 0x16a42d586b09467 0x82c369871c946b))) (q (q (w 0x1c7633986a08da7 0x28de2d285ab0cc1 0x28e615087230f5d 0xc341998a070e79) (w 0x28f633986609477 0x1dfa51fc5930c19 0x29063d7877f903a 0x1e4c521c8190f3d)) (q (w 0x29161c984408f27 0x229a523c6730d39 0x189c3244a498d82 0x293636088ea9497) (w 0x44239fc9790e7d 0x6de17c84c7036e 0x110421d8063014d 0x25e650e81d285f3)))))) (q (q (q (q (q (w 0x14e23c0c80f0f01 0x17142d94a4f87e6 0x22d645a801094a3 0x294e2b18567112d) (w 0x228252ac567113d 0x159c4528a578b16 0x296e177811094b3 0x223252ec5671139)) (q (w 0x1b044ae4a5f8ace 0x16942d5865e94c3 0xa844e481d294c7 0x27864f0864a94cb) (w 0x1236285848d09d1 0x299e122824b0c95 0x23e444f816d1101 0x20963db882494d3))) (q (q (w 0x259a535c70f03a5 0x1a7a536c6c30d82 0x192a537c5a70b56 0x11ba538c3c50796) (w 0x110422183c5081a 0x1fc636b87f094e7 0x29d6033860f0b31 0x29de140828f0c1d)) (q (w 0x29e61b9837708dd 0x11023eac81d0fa9 0x864193481d8746 0x203c3fd4a7b8426) (w 0x31a53fc75314fb 0x139a540c05b00c2 0x103c1fd4a838912 0x24e2542c53b0a82)))) (q (q (q (w 0x1cf2543c8dd0452 0x1a4a544c7f91032 0x11142204a8b9016 0xa8c39f8306951b) (w 0x1cfe39f82a2951f 0x2a3e1658265151d 0x1c4c548c8150d89 0x99c549c20b0006)) (q (w 0x170c347426784be 0x2a5e3358690952b 0x1fe254cc5050d21 0x2a241844a9b9032) (w 0x9941514a9d8caa 0x2a8605e815e953f 0xa551c3cd0089 0xeaa362c6c70d8a))) (q (q (w 0x281c3e246c7877a 0x1b7439d8308954b 0x110236ec80b057e 0x266c349473b8066) (w 0x1b1c21f499b8616 0x206439246c78886 0x24023a8c751154f 0x1841364aa984ca)) (q (w 0x2ab622f837c9557 0x2a6236dc6db0eb1 0x8a42da4759862a 0x80c2d285969533) (w 0x1b5e36b87408b2f 0x2abe03280670c21 0x1842558c3f10885 0x18f2559c06100c6))))) (q (q (q (q (w 0x1aec55ac459055a 0x2ae630e860c956f 0x2aee2b285671129 0x1aba55ec9d307e2) (w 0xce43594abf8cd2 0x1aba561c6691583 0x159c4264ac58c3a 0x2b262b3888e958f)) (q (w 0x28a2565c2cb0cb1 0x2b3629c8a298aa2 0x1a1252fca5f0021 0x4c42734acf8982) (w 0x170c1e844e7931a 0x1e2440a871295a3 0x8a45474ad38416 0x2b5617886b2951f))) (q (q (w 0x2afa3fccaa70ff1 0x1aca56bc6530c26 0x2b6e2a18ad98cd2 0x1f6a56ec5671141) (w 0x2b863aa8adf8fe6 0x2b8e35a82fb0d5d 0x16d418386d70f91 0x1f2616583328daf)) (q (w 0x1f5a572c2650c05 0x2ba639e8ae79032 0x2b8619a8ae10c01 0x31a575c4bb0941) (w 0x117c2204aed856a 0x2bc6321862c95df 0x1f62579c6130d69 0x18143fdc7fb101e)))) (q (q (q (w 0x1b6c1984af58ca6 0x2be62ed864495ef 0xa7a57dc7f1156d 0x2bf61568ab7138a) (w 0x1f5a57fc2210b79 0x131435a47d7954e 0x1e2640a8788954f 0x20543bc4b018ece)) (q (w 0x2c0e1f885408ef3 0x1102582c67d0d65 0x12542a04b07872a 0x2c2e40787c69613) (w 0x13b2586c39f0885 0xdf2587c031006a 0xe4c21d4b11897e 0x2c561f3837c9627))) (q (q (w 0x17ca4f6c9ed09d5 0x2c5e322864904a2 0xdf258cc4c106f9 0x13b258dc4c1079a) (w 0x14dc2744b1d8742 0xdf425f853a963f 0x2c8e1df837c9643 0x17fa592c4b906f9)) (q (w 0x170c3524ad795ae 0x1a8412a85f0964f 0x2b7c3014b298d3a 0x1cb6510872c9657) (w 0x1d9a428c8510021 0x28861b780031522 0x2a4616082c91525 0x2cb603a83450375))))))) (q (q (q (q (q (q (w 0x1a7a106c20d0021 0xce435a4b2f8b86 0x2cce26086ae9663 0x165259ac4b70a71) (w 0x1041be45958b4a 0xefc1d34041842e 0x2ce622c8584966f 0x1fd259dc0670885)) (q (w 0x125427447f58f6e 0x15541f6853c967b 0x27364c689cc967f 0x14ec5a0c4c50cbd) (w 0xfc421d4b43891e 0x17ac286869c968b 0x1a7412a86a0968f 0x13b41df84e89693))) (q (q (w 0x2d3604688329697 0x14ea5a7c9950b01 0x73a5a8c541081e 0x1c1a5a9c5710236) (w 0x267c34848199032 0x26842c0499f8d7a 0x2d56521881e9343 0x28825abc6bd0a52)) (q (w 0x16fa1eac3d507b6 0x197a1edc3c7077a 0x19c1fd4b598b26 0x74a5adc53b0a72) (w 0x191a5aec309143e 0xf0c0234b5f856e 0x2d8e1298b618052 0x1e7a5b2c5d90c95)))) (q (q (q (w 0x14b44bf879f9032 0x11cc51048198306 0x5bc2964b6788fa 0x1fcc3d14b6987b2) (w 0x26542c247a38fb6 0x11445b5c1d10fb7 0x5b40e74b6d811e 0x14144c7869296df)) (q (w 0x13dc50e498f8b8a 0x11a50ecb530236 0x8e06880cd0046 0xbe25b8c39f09d9) (w 0x10fa5b9c441005a 0x16025bac06700be 0x1df25bbc52b1406 0xc1f186d10ec6))) (q (q (w 0x2dee311860a96f3 0x1fd43da4b7d87d2 0x171c22a86368f6b 0x82c2578a0a8feb) (w 0x1614520842a9417 0x285e50b879896ff 0x73a5c0ca1f0611 0x113c31b47db8fb6)) (q (w 0x2e162a489a09707 0x16125c3c6790cbd 0x20943cc4b898896 0x25fa412c4d90d7a) (w 0x207c35e4b8b8e1e 0x1dc63b8836e903f 0x15f25c6c03702bd 0x1e6240dc81b133a))))) (q (q (q (q (w 0x4a441247998f6e 0x267636d8826904b 0x1d125c7c6bd066e 0xc2441387458eca) (w 0x47418a8b918d7a 0x139401984e89727 0xdfc222843a972b 0x10fc017843a972f)) (q (w 0x2e6e01584429733 0xc325cecb1d0742 0xea42724b9f8e8a 0x2e641d54ba1972a) (w 0x26540e84ba38876 0x2e9e311837c974b 0x1af25d4c129039d 0x20543b349bb9376))) (q (q (w 0x20123b3c36f0f76 0xdbc337876f0f5a 0x2eb62e285ae9757 0x17842dd82470d49) (w 0x1dae3b5836e975f 0x16e42dd8035074d 0x16e44d985c09763 0x2ece339865e9367)) (q (w 0x183a5dac6730d5d 0xcda5dbc25b07a6 0x60c2964bb98306 0x1dbe3b7836e9777) (w 0x1af25dec3ed0a71 0x9ec30c48239046 0x2036406868c8c33 0xdba40dc81b0d79)))) (q (q (q (w 0x144c3504b019602 0x1e963db87a4977f 0xc224cec99d0d79 0x42c2654bc18252) (w 0x26764ce83329787 0xfe25e2c5510d5d 0x2f1e306860b00d2 0x14aa3c0c7810f8d)) (q (w 0x10aa3e3c6bd16aa 0xe7c2724b55870a 0x2f2e2ec86449793 0x296a5e6c37f085d) (w 0x80c2ca4a5b81d6 0x8ce0fe82328b2b 0x1a1211ac1fd0469 0x80c2cc46858b56))) (q (q (w 0x9b60ff826c8b33 0xb6a137c1ff04dd 0x80416c42db8402 0xb5e10082d685b3) (w 0x17ba316c5a90c59 0x169c2f645ef8b4e 0x17c62d385f08bdb 0x17ca2fac5a70be9)) (q (w 0x8044f345f38b4e 0x2c6e2d58b1a93cf 0x2642567c5ab159d 0x167c2e949918d7e) (w 0x19be2d1866e8ba7 0xf921c8c3610721 0xd8c1f143e586c6 0xf861b183e087c7)))))) (q (q (q (q (q (w 0x1752135c1f704d5 0x167c2eb45d58b3e 0x19c62d186708baf 0xb42169c1f905a5) (w 0x168430d42d183f2 0x121e1b284868c37 0x1212241c3650905 0x7d4117448586ca)) (q (w 0xe3e1b0838e845f 0x163a1c6c3610719 0x7ec2c6458f83f6 0x16460fd85908b1b) (w 0x12324f2c56713c9 0x1b043ac448d8262 0x2bc62d48af08eb3 0x17424bfc56d12fd))) (q (q (w 0x1b0c59c45d18d7e 0x27760fc89dc9673 0x2de2555c1ff1555 0x80c53a4b7986c6) (w 0x99e0fb826694eb 0x2dfa1eac36307a9 0x15cc5b64b7f8aca 0x28762b38a1c96db)) (q (w 0x1f6a5b3c36516cd 0x15845bb47db8ace 0x263e360898e96ef 0xa367c6cf0005) (w 0x1b2400146d18da2 0x1b2e36580028d93 0x392001c6cd0005 0x1c4c10540e58dd6)))) (q (q (q (w 0x1bae38a820a8d9b 0x82a389c7170415 0x1c6c10547158e32 0x1c5e3b4836e8417) (w 0x1af21b7c76d06dd 0x203c37c46bd904e 0x1b963f986e48df3 0x39237dc7b70df5)) (q (w 0x1d9437440e58f6e 0x1bf63b286fc8dd3 0x1eea381c7650e05 0x20543b94719902a) (w 0x1bc640a86f08e37 0x1baa364c8170d91 0x205c38b46eb902e 0x1b2e40486ca8e2f))) (q (q (w 0x1daa389c8090e25 0x1fa43de47659012 0xe3f480028ed3 0xdba38ac7e90e29) (w 0x1eb437a436f8fd2 0x1c463d687108deb 0x1b3a3b5c7ad0f19 0x1eb43b746cf8f5a)) (q (w 0x1b8e3b186e28edb 0x42368c7630da1 0x84400841fd83fa 0x80e10180108423) (w 0x420f9c1f30021 0x80400841ff83fe 0x83e10780108403 0x423b1c8b10021))))) (q (q (q (q (w 0x2234008476f917e 0x1e3646280108ee7 0x423d6c8cf0021 0x21bc00847b79196) (w 0x1ef646980108f77 0x423f4c8c90021 0x2410f40119062 0x36006821e8013)) (q (w 0x163a007c00f043d 0xd9c2c6421f86ce 0x163e1b385908b1b 0x163210fc59d043d) (w 0x16742c7458d8b3a 0x16462d285988b1f 0x2ea22ccc41715e1 0x15b440c47f38ae2))) (q (q (w 0x203e0328a749013 0x287240ac1e116d9 0x15c4412481783be 0x20961bf843a9033) (w 0x802413c3d916a9 0x1922418c00d0012 0x17344d4486f8836 0x1b3c39c488d8b96)) (q (w 0x22fe3a283089163 0x2c5a462c16f0fe5 0x12e45a048c98c4e 0x198425d86669197) (w 0x234e03183fc919f 0x18b24d4c4410876 0x2f2250ec6b3051e 0x290c40f4a758916)))) (q (q (q (w 0x2d065b985be95e3 0x199a5aac0f9093d 0x1b443e04b6d8b12 0x1e3a5d4c21f16e7) (w 0x11c43314bcf8da2 0x11c45b64bd1857e 0xf9c21f4b6d857e 0x5ac238853a97a7)) (q (w 0x271c38681ce97ab 0x2f6624083d497af 0x13aa5edc4bb0d65 0x47426b4bdd8226) (w 0x2f8601681fc97bf 0x2f8e1c3838107a9 0x1f425f2c6690ca5 0x18745e347d18eda))) (q (q (w 0x2dce5b9858c97cf 0x2f5a5f4c3f10a79 0xe3a5f5c11b03b2 0x1aba5f6c6d10eee) (w 0x2fbe33e8a1d943a 0x13a25f8c16b0a79 0xbec35a4bf388e2 0xbee17d868497eb)) (q (w 0x7140e080e9021d 0x2fe601784ec97ef 0x1ad25fdc5c30c89 0xe4217dc6af05f6) (w 0x103c3054bfd8eea 0x2c06580848497ff 0x2d5a600c3d90a51 0x741c84b5787b2)))))))) (q (q (q (q (q (q (q (w 0x301611085ba9807 0x174a40dc44f1035 0x15741be45d38482 0x302635a8c078ab6) (w 0x2f0a605c5890cb1 0x59a5e1c6790916 0x1b4c3f34c0d84ae 0x2cce25f8b32981f)) (q (w 0x3cc2514c1185f6 0xe64609c4eb09ca 0x305e2ed85b8982b 0xdcc60a4c198732) (w 0x306e1cc84ea982b 0x30761e083bd0c89 0x307e32483c70c8d 0x300e2168c030855))) (q (q (w 0x10c2610c2bb0c95 0x308e1c384d90032 0x19ba612c5930c15 0x197a613c69305ce) (w 0x1a32614c6790916 0xd241af4c27984e 0x30b633d86609857 0x30be20384030855)) (q (w 0x10ac02780190da1 0x3742434c31885e 0x1e3a619c4d509b2 0x136406e84871862) (w 0x174c3484c3589aa 0x1ea42a745d38d1a 0x38c24147a98eca 0x182a071c6550ca6)))) (q (q (q (w 0x3261bc61f07da 0x13c1f24c398682 0x186261dc42f0856 0x171431b863d0816) (w 0x30fe1bf84ea987b 0x310620584030bfd 0x1912621c2bb06bd 0xe642724c458d4e)) (q (w 0x3126140826c988f 0x2c22625c3991451 0x19a43304c4d831a 0x17041e085ba989f) (w 0x314e2e18c2098a3 0x164c612840f178d 0x315e1d284ea98ab 0x73a62ccc1d09c9))) (q (q (w 0xf2c4f44c5b93fe 0x187462c8c5d878a 0x2f1c32d86b098b3 0x14f407b84a098bf) (w 0x318e319868e98c3 0x31961fc800b093d 0x121a633c38509a9 0xef46094c698f1e)) (q (w 0x44c5f94c6b86e6 0x31be238865698db 0x14f2638c3d30a79 0x128400580f707f6) (w 0x39c08843fb96b6 0xdf2073c16702d2 0x28ca639c5570aa6 0x271a63acc3b0ef2))))) (q (q (q (q (w 0xd411946d98db2 0x31de31386ae806b 0x14f423883d315ad 0xd42dc4ad78a76) (w 0x143427540358b76 0x13bc3504c798732 0x2ebc01a4c7b861e 0x1434284837c98fb)) (q (w 0x32062ef85b898ff 0x320e2dc83bf1761 0x321628a851306f9 0x25ce25f841512e5) (w 0x1ad2630cc610a71 0x1ad253bc62514ee 0xc8c3524c87974e 0x322e0c5853a9913))) (q (q (w 0x184c646c3490d69 0x2dee1f68b7a991f 0x194a648c0850195 0x16ca649c82114fa) (w 0xd3435a4c958b86 0x1ad264cc625192f 0x11dc5ec4c9b8c56 0x3276222864a97b3)) (q (w 0x2ed2633c47b18cd 0xa3c3594c9f9452 0x328e3da85829943 0x14e2652c119039d) (w 0x2ed2653c41b0822 0x125463f8ca70aaa 0x1d9e3b3821e9953 0x31a655c41506f9)))) (q (q (q (w 0x18a43584cad80f2 0x197c5aa8660995f 0x20961e9882496ab 0x16e2658c6690d3d) (w 0xefc5d14cb3873e 0x12dc4d84cb58876 0x32e61f38c60996f 0x9b21b4c369071d)) (q (w 0x162c2d74cbb850a 0x1a0634086a0997b 0x26d61d089b509d5 0x32fe1b9867d1651) (w 0xf8a660c0a30885 0x19c21f1ca330ef2 0x330e329865905c6 0x1ac2662c67d06f9))) (q (q (w 0x12ec4d84cc78c4a 0x13dc5ef4cc9898a 0x2fbe5f7837c97bf 0x18ea65cc3771971) (w 0x14f2665c5830f6a 0x7c1c74ccd98e6 0x304a1c7c4d709aa 0x10fa667c3730726)) (q (w 0xfd43088cd180c2 0x3174599851699a7 0x12fc65b4cd58c3a 0x33245148ac4996f) (w 0x335e22d845f06fa 0x157a66cc7170ee9 0x8942d84cdb86e6 0x4a40e942258b9a)))))) (q (q (q (q (q (w 0x337e1a486b299bb 0x8ca670c3d3087d 0xa9431c4ce3805a 0x103c5884ce58b86) (w 0x33a607a853a99cf 0x197a675c3f5087d 0xfa44c14ced8cea 0x283420886449307)) (q (w 0x10ea677c45b0bb2 0x116c5564cf187d2 0x33ce22f8b12955b 0x33d61b883e91745) (w 0x187462e8b3306f9 0x33e6126864a99ef 0xe7c50688d30881 0xdc41bb851691a7))) (q (q (w 0x33f6094897e99f7 0xb5a67fc3931351 0x17745af4d0185da 0x341630e8c1e9a07) (w 0x1a72592c40f1649 0x1db44024d078bbe 0x18dc3da85849a13 0x343613486049a17)) (q (w 0x128a645c49b1915 0x3cc5e44d0f896e 0x1ad2688c39f09d6 0x3bc5b84d138822) (w 0xf2c4d94d1581ee 0x20342c24d178b72 0x1ffe3cc87fe901b 0x34661bb862705f5)))) (q (q (q (w 0xc962f083250d49 0x8ca640c3951901 0x34246614d1b848a 0x347e20b837c9a3b) (w 0x18f2690c4110875 0xe5c2204d238f6a 0x349e23d84d69a4b 0x1392694c47b09a9)) (q (w 0x6ea695c3930932 0x281419a4d2d8682 0x34be1c984e4940b 0x31744d44d31892a) (w 0xb4a699c371077e 0x19fc3504d358e6e 0x34e633f86b09a6f 0x1a9269dc67f0d3d))) (q (q (w 0x4645ae4d3d86ae 0x34fe33d86b296bb 0x1f726a0c67b0d61 0x1b6c19a4d438f0a) (w 0xdf420d86449a8b 0x352619086a49a8f 0x189c35786950c89 0x353614586b09a97)) (q (w 0x353e1e582510be9 0x14aa6a8c4130101 0x3cc0fe4d5382f2 0xefc5144d558062) (w 0x13aa6abc4e909da 0x18425e6c77f179a 0x12dc4dc4d598b26 0x356e58e83a109d6))))) (q (q (q (q (w 0x1b426aec463087d 0x1b3a6afc17b02fe 0x2c126b0c17d0302 0x11945254b058ab6) (w 0x2d8c12b86a49497 0x344554d6396c2 0x346a6b2c8e1001e 0x15245bb4d1b805a)) (q (w 0x35960048d649acf 0x35a626084b70cbd 0x20524cac99513a1 0x7744384d6b8306) (w 0x35be2cb86109adb 0x127a6b8c5931ad1 0x13c5bc4d73896e 0x35de67b88e69aeb))) (q (q (w 0x35e629e80f70a71 0x1aca6bdcd1b0b75 0x7844474d7d8696 0x25e608d89789aff) (w 0x14726c0c40d07f9 0x309a28dc51b06e6 0x23846b2451d9a12 0x35960ef888e9a13)) (q (w 0x324066824f16c1 0x36161a08d089b07 0x26942d94d87868a 0x3a40e249a58d26) (w 0xf3c0114d898382 0x1ad26c5c0d104ae 0x26426c6c2870516 0x28c4554d8f930a)))) (q (q (q (w 0xf2c1be4d91814a 0x6fc14680809b27 0x2dd4455428d837a 0xc7c6844d9581de) (w 0x15b40e84d978632 0xe541be4d9982de 0x18da6ceca0f1b37 0x1e14224842b080a)) (q (w 0x367e3e187eb0f96 0x13b41bf82290dad 0x294c0cb818f01de 0x274c29b8abb07e6) (w 0xb2c55e8add0b16 0x26e43098b328daf 0xc243a08adf0bfe 0xe8458e81130056))) (q (q (w 0x1b5c435818b14be 0x14dc1f983d30596 0x2b1c63f88a7062a 0x274c55d83e7131a) (w 0x162c2b38a5d14a6 0x159c4488abd15ba 0x204c08988be8daf 0x19a452f8759163a)) (q (w 0x199c32f82bf01ea 0x16b42ca86d7114a 0xc5429b83f3157a 0x26345638c7f114e) (w 0x294c4e98abb07ce 0x198a36bc56714ba 0x170c26086930dba 0x17042df89b90b22))))))) (q (q (q (q (q (q (w 0x44c52f8b0f0056 0x227c5b88d15073e 0x229c56383150dae 0xfcc29b8c7f131a) (w 0x297435d8abd07ce 0x159c4e98abb14a6 0x96c57e46d789de 0x116c20b860f1146)) (q (w 0x20b41be85910b86 0x12244ef85c10b7e 0xac01680a5092a 0x21402f8a5f173a) (w 0x3454506839f0886 0x274c55d8a5314ba 0x277c68f46dd8ace 0x275a409cb450c16))) (q (q (w 0x20b422d88a3055a 0x277c04280a506fa 0x204c56e8b990886 0x122436e84950b2e) (w 0x274c2b383a1163a 0x2bf652e8a531576 0x2afe4008abf0ca5 0x2afa587c1e510d5)) (q (w 0x165c513881314b2 0x105c36e8afd14aa 0x277c4b9837d0a7a 0x125424488a51732) (w 0xe8458e84eb08e2 0x274c55d8a5314ba 0x1b6c19c833495fb 0x10fa55fcabf0d6a)))) (q (q (q (w 0x12245664b33814e 0x297452989d306fa 0x368636b8ac8973b 0x10cc27289730a76) (w 0xdf42448abb173a 0x11844e98a5314ba 0x297a5cecabb08ba 0x29745664da381de)) (q (w 0x2aec5298b1313a6 0x29f45f24b13973a 0x180419c87d90d66 0x2244309826515c2) (w 0x11c40b585330842 0x2aec051843e95c3 0x29421e4be5973a 0xe4c5664da58742))) (q (q (w 0x274c24b8b129b4f 0x2f9452f4b1394a6 0x2aec5298da51626 0x2942204b13973a) (w 0x36842744be58742 0x2f9452f849701de 0x2c4c1f98a53173a 0x14ea6d2cabb13a6)) (q (w 0xe4c6d28da99452 0x297c24b8a5d0882 0x2c4c1f98b9d17ca 0x369652989d31576) (w 0x3bc6d482bb14e1 0x369421c84e509da 0x29745f28a5f092e 0x2c4c1f98b9d14a6))))) (q (q (q (q (w 0xc2a6d2cabb13a6 0x1624110860515d2 0x22926d5cd170b7e 0x29542ca8a8f0cce) (w 0x21444882651b56 0x2b741e98b9d0882 0x13b40898da5157a 0xf9c52984e518fe)) (q (w 0x29744e98abb1626 0x29540788a5e94ab 0xfcc5ce831517ca 0x139463f88a709da) (w 0x2aec58983e714a6 0x2b1c5648a5d13a6 0xe4c272850f0796 0x2b5a52aca531576))) (q (q (w 0x229a547cae71536 0x170c2e283d118fe 0x125c5f28a5e958f 0xfcc5ce8a5314aa) (w 0x29565898abb13a6 0x2b5e5298da109c9 0x1f1457382650c09 0x30a452c85c50b5e)) (q (w 0x294c56e85ad0b2a 0x1f141cf889e8f8b 0x13a44488509114e 0xdfc1d08a5f01de) (w 0x28a4244853b15ae 0x294c52e8a5506fa 0xfcc1f38abd07a6 0x228c55d89d31626)))) (q (q (q (w 0x117c21d4a559b4a 0x2e7633486a29627 0x334a57ec02b15f9 0xe4c52f837d082e) (w 0x182c5298a5d0742 0x13926d0cabd1576 0x369c4d88b4512e6 0xac0308a5e9b4b)) (q (w 0x18446d088130886 0x125c24a84890b2e 0x294c52e8abd1b4a 0x282a409c9d31576) (w 0x185430b82e30486 0x196405b8587156e 0x27ec3f586010ca6 0x1c8c5738a9b0dce))) (q (q (w 0x275c13287250e56 0x228c0f282ad1122 0x15641d6845f10d6 0x283c29e837d0a86) (w 0x21457e8a5f00be 0x1aec21d8443088a 0x224c4458abb14ba 0x2b7452a882d1136)) (q (w 0x2294244849708e2 0x294c4e9849514b2 0x18ea05bc5ad1026 0x2a2418542438c26) (w 0x1a94334830f0ca6 0x105c55f4a0b8d3a 0x1640b5847115c2 0x2b7429e889104ca)))))) (q (q (q (q (q (w 0x204c24a8a59114a 0x125c1d08a5f0b5a 0x2dc1c9837d1452 0x274c52984891576) (w 0x99444840b794ba 0x184c357866915ea 0x1aec22c82ad0c76 0x29c415289d69513)) (q (w 0x117c22089b5010a 0x1c943f68a891146 0xdf452f8393151e 0xf9c1f985370a62) (w 0x229452c80b707a6 0x11c424b84950912 0x20b455d8a5314ba 0x204c56e89d314aa))) (q (q (w 0x368c27440b78b5a 0x14ec56b86d70742 0x2aec5298a4f0a72 0xac17c46d793a6) (w 0xe4c22f8b4b0882 0x28a436b8ac88fdb 0x2aec5298a5d0fda 0x1fb605b89d314aa)) (q (w 0xdf445387c51121 0x2b5c1bf839317de 0x14e429d83d307ce 0x274c55d8a5314ba) (w 0x228c05b85ad1026 0x2b1c57d87b28f8b 0x13bc4b983cd0b0e 0xe4c43584e503ca)))) (q (q (q (w 0x150c51485550ab2 0x1fb445184590f8a 0x2aec5298a5d0d76 0x2dc52a882d13a6) (w 0x25cc1e58b40816f 0x2f2456486d71452 0x227c1cf8a5514ba 0x274c5298abb016e)) (q (w 0xdf460c8d168b0f 0x2af41f3859118fe 0x2dc44f839f14ba 0x294c24484951576) (w 0x25cc29e46d793a6 0x297436b8a0d0dba 0x2dc44f8abb14a6 0x90a36bc58713a6))) (q (q (w 0x1644391860f0fd6 0x228c65982ad0542 0xf6c67983c70442 0x283c52f837d00c2) (w 0x1b7457e8445010a 0x297435d8a0d0886 0x227c1cf8a55105a 0x125424b8abb016e)) (q (w 0x274c52985870912 0xdf46aa8c508d77 0x2af41f383f30b22 0x122436b84eb0d76) (w 0x274c52e8587092a 0x2aec05b889f073e 0x355427540b794a6 0x159c05b458789ca))))) (q (q (q (q (w 0x1aee39682a0816f 0x80236bc40d08d1 0x12e465546dd81e2 0xb5a396c5410a7a) (w 0x1f16333865f05e2 0x11023f6cd810881 0xefc1d4481393da 0x199a4e9c4ed09d2)) (q (w 0xbc433349ed892a 0x2a4a529c4950cbe 0xb5c3334a5584ea 0x2c82529c49514a6) (w 0x92c1194a5996a2 0x2a4a52ec5b90b82 0x12dc2754a5f844e 0x1812544c3a1163a))) (q (q (w 0x155c29e4a8f8b12 0x13a45a58a58956f 0x1d463a883309577 0x2af63088cbb0c15) (w 0x22ba55fc3cb0b7d 0xe7c2e04ac78596 0x2b5e1bf85b49593 0x110c21f83bd0e59)) (q (w 0x2b861cc837c95bb 0x196257ac39f14b9 0x106c2af4afb88e2 0x195a57ec6b30d62) (w 0xab441a4b2194fe 0x368616586569b03 0xe32537ca6f12a9 0x195a66cc36119b2)))) (q (q (q (w 0x289c14e4da39536 0x369e16583069b4b 0x16942d38cb31289 0x2c344098b709b57) (w 0x13744dc4813873e 0x167454944dd896e 0xe7c2df4dad86ce 0x16a4322894c9b5f)) (q (w 0x13b455d84330b4e 0xf0427544338a82 0x28a429e4db18796 0x8a42c64db387de) (w 0x2b561768ad49b6b 0x30fa3a8c7510545 0xbc2e04c3f89de 0xe6452c4db7805a))) (q (q (w 0x18e252cc4ed09d2 0x36c42f64db98b86 0xdc44ef8cfe9b77 0x36f6579860299ff) (w 0x2bba6dfc4b90941 0x123c6d44aef872e 0xf042204dc186fa 0x15445ed8da89b87)) (q (w 0xe5455f4bdb86e6 0x371e5e58cb49b8b 0xeaa6e4c3c10755 0x3f40d34dcb877e) (w 0x279c35040fd82e6 0x8746c9869e82e7 0x3e40b982d713ce 0x364e33986610cbe))))))))) (q (q (q (q (q (q (q (q (w 0x37363118d010d61 0x37340b98d691b25 0x19cc330865f01f2 0x1834208861082e7) (w 0x24404f882c9b27 0x225404688369b9b 0x113c6854dcf9b9a 0x27c5354d0b8d86)) (q (w 0x374e09484d69ba3 0x21da6eac07b01a1 0x375e477889502da 0x23f4451816d1109) (w 0x376e227842c9bb3 0x1af25c1c6c31705 0x243d64af795ee 0x22ba6eec951001a))) (q (q (w 0x377e47b800d0012 0x377a5e6cbcd0f5d 0x150c35a4ddf801e 0x14cc25c84a29bc3) (w 0x2400687729bc7 0x379644e800f113a 0x16ea6f3c5930b81 0x12e424f4de98b26)) (q (w 0x2a9e55386849bd7 0x1aba6f6c03b02c1 0x116448f4ca19942 0x1f40684def88a2) (w 0x2504282885a80fb 0x79c22c898e9be3 0x37ce2a48872931f 0x10b26fac6131bc1)))) (q (q (q (w 0x18743234df78efe 0x37ee3e0821e9bf3 0x10b2215c3d90855 0x12644e94dfd87b2) (w 0xc6c190800893a7 0x380633986b09bff 0x238a701c38511b1 0x10640414e058b16)) (q (w 0x18b220cc0c7019e 0x381e35886b30836 0x14f2655c4c51955 0x11b2704c3f7031a) (w 0x11a2235c46b06e2 0x934323446d86ee 0x28c0528772849b 0x383622785829c17))) (q (q (w 0x299a707c5c50c71 0x17a42dd85b9077a 0x384e01f81609c23 0x9141af4e1583e2) (w 0x2fd45624e17848e 0x32ac35a4bf58c3a 0xacc60f4cab8d62 0x19c0c74e198c52)) (q (w 0x38641a38caa9c37 0x196270cc629113a 0xc6c34f4e1d94fa 0x1a9c1264e1f8cfe) (w 0x9362f38b490d4a 0x22744b985e719f1 0x33e4622869e99f3 0x179c44e824d12e6))))) (q (q (q (q (w 0x31162f38d48849b 0x1a8267cc61d0d61 0x379433f8e218636 0xd0c3594c45988a) (w 0xd0c3584e238d2a 0x388c25f837d0c4e 0x179c2f286951bca 0x3792711cc45113a)) (q (w 0x9367118e1f049a 0x99440f8ae70c01 0x389615b864a9c3f 0x19f4713c3210d3d) (w 0xadc323862706fa 0x379471283c5113a 0x1a7a622ce23188a 0x311433f86b305e6))) (q (q (w 0x26a2126ce23049a 0xf6444c4c45872a 0x38961ec852c9c47 0x1aba714c46706f9) (w 0xf2c2fa4e2b8aaa 0x38be13286009c5b 0x38c61e583bf1315 0x3092719c78312e1)) (q (w 0x5ca71ac3e90c46 0xce40e14e378b26 0x281c0bc833110d6 0x228c35f881f171e) (w 0x19402d88910c3a 0xfd4612861104b6 0x124c44c89cf0ee6 0xafc465848f097a)))) (q (q (q (w 0xd2249c593119e 0x2e1a71cc2130bea 0x229c71a837d0926 0xe7c1d183951c6e) (w 0x9b2249c593113a 0x315435a4e3580d2 0xd41e083a714b2 0x3c471a82130502)) (q (w 0x227400380f901ea 0x296630484930b26 0x1ad432482871bc9 0x84c1364e3b8bba) (w 0x2d5433d8e3b0bea 0x31541fc8377081a 0xe741d28bb10c12 0x124c0348a590ee6))) (q (q (w 0x123c5c34e3b8b26 0xfb471ec37d170f 0x29643b9839d1c76 0x29660348593113a) (w 0x38ee1d38007093d 0x38fe1d284990ee5 0x38ee1be83ed1c75 0xe745e3849b0ee5)) (q (w 0x233c71f8e3b06e2 0x18240348a590cce 0x29662498593113a 0x319424d83f70ee5) (w 0x38ee00582d698cb 0x38ec1fc8ce90ee5 0x197c33382f10d4e 0xdcc1cc839d18ca)))))) (q (q (q (q (q (w 0x29646c9860d0926 0x364c71e839d8b26 0x31962c9889d14b2 0xfe40028c29074d) (w 0x364c1ce837d18ca 0x124c2c9889d14b2 0x2e9c2c98c28873b 0x29661ce8c25113a)) (q (w 0x18dc22684490a39 0x1e5c3c887f11016 0x59442684f909aa 0x1afc12a8471097a) (w 0x19e445185f50cbe 0x2e9c2528d710c3a 0xe9c2e180290066 0x15ac52c88971762))) (q (q (w 0x226c449889d1132 0x22541bf85930c9e 0x309430988a70926 0x2e1c5d343a7873a) (w 0x164c1ce8c25113a 0xa9406543a7874e 0x1126151829d1b9e 0x20b46e68451085d)) (q (w 0x91401a444d8196 0x1cac3c2844d0f2f 0xdfc559805b0892 0xe74308825b112a) (w 0x64c1e183c1077a 0x314411083990926 0x2af202dc593074e 0x38dc1ce805b0b26)))) (q (q (q (w 0x64e0028a5c80b7 0x32ec1cec05b0b26 0x112639b86cc874f 0x11361ce821904d9) (w 0xb5c249c00714b9 0x1e946f0852894b3 0xf4c45186bf138e 0x11c414083a7184a)) (q (w 0x19cc24c89cf114e 0x199c24d88990cc2 0x92c2268de514b2 0x16c4c585930b82) (w 0x2e9e70c8648970f 0x1c8c3f584590c79 0x32c41682ad053a 0xf1c1e787731b6e))) (q (q (w 0x228c2fa8b870d7e 0x198433988a7174e 0x379413f828314b2 0x96c1ce83a7089a) (w 0x170412582210b86 0xe7602d898b0b26 0x1b4c27f88070cdd 0x1744349868f0552)) (q (w 0x28543f8880b0c72 0x213418a83070e82 0x222c52e803102ca 0x1afc2e082211136) (w 0xafc17582ef111e 0xf3c16e867b0cc2 0x228c2fa8d171bca 0x38dc30e8625114e))))) (q (q (q (q (w 0x92c2e1864f113a 0x184c02d898b0b82 0x16e2c9839d0c1a 0x6521cec5df06f9) (w 0x26b441143a780ce 0xf1c2fa444d8b16 0x13d427b886889ff 0x1c8e28288588ba3)) (q (w 0x24ca4d6c5051099 0x244a2e8c5d10e46 0x2e82391c85709ee 0x218a50ac4e50782) (w 0x19fc6f24a5989ee 0xd141a08de4970f 0xc441608b90974f 0x16420f808098cb))) (q (q (w 0x32ee0df81c50d6a 0x33a615b82b31bc9 0x3736190831b1bc9 0x196270cc05b1149) (w 0x1ffe23d8d270ffe 0x38ee1b883fd12e9 0x1fa2652c1d91949 0x25246ff800d001e)) (q (w 0x1126ffc3210636 0x26340b44e3d8786 0x18ea71fc07b017e 0x206c3f5854315e6) (w 0x35f2720c44f1332 0x288c0df4e438cf6 0x10fc1df803319ce 0x293472088d90882)))) (q (q (q (w 0x57c2778c85016e 0x2fc71f88e702d2 0xa9415d80bb0182 0x288a71fc07b11c2) (w 0xf340af80c90056 0x2a8421f45178a2e 0x26345f2840f1b2a 0x12fc28b88e112e6)) (q (w 0x6ec0e288e112e6 0x3652722c35f1c7e 0x58c0b480250186 0x10fc0778aa09c8f) (w 0x32142ab840f032a 0x391c4b98e4516ea 0x38fc0dd81c511c2 0x390446c4aa186be))) (q (q (w 0x342436181091542 0xaec15882b511ce 0xd441aa8359054a 0x15fc4ca88dc9543) (w 0x2656470854318e6 0x74405a86e50e15 0x6fc0e2816b00da 0x371a372c1e1132a)) (q (w 0x371a722c413083e 0x39140e28ce70836 0x116422888e711b2 0x144428a84ef0dca) (w 0x1b9605b88e1190a 0x11444738dc711b1 0x339c20d899508b2 0x144428a84ef11aa))))))) (q (q (q (q (q (q (w 0x78405b88e1190a 0xacc6844995911e 0x1b40e04dc7856e 0x1ba40e880b502d6) (w 0x116459c87b91382 0x4244ca8dc711ce 0x2d3441981e10dca 0xd441ac82a51542)) (q (w 0x2dc27788d5111e 0x1ba60ee8b848dcb 0x32446c8413087d 0x2656042809f169a) (w 0x2394550c6230d69 0x16041328543170b 0x1c1450887af053e 0x5b427781d10e16))) (q (q (w 0x2f4c46c4e4583ba 0x23747228085013e 0x371a374c4ef0dd2 0x1b0c47386271a72) (w 0x2dc37288710dd2 0xd4415288e1190a 0x352a372c8d5111e 0x239430f860f081e)) (q (w 0x284414f825b04ca 0xaec5a681d10e16 0x76446a816d054a 0x1ba63728853111e) (w 0x236415a8b610881 0x21404f8b4d132a 0x39124cac88f06b2 0xa9437488e70d86)))) (q (q (q (w 0x265446a888f06a2 0x238460346e98dca 0x239c22788d896c3 0xa7c1328b8497a7) (w 0x7025c2c70b1422 0x5ac46e853d0826 0x2d845c281d113a2 0x2654374887103be)) (q (w 0xd441ac82a506e2 0x1b9442988d5111e 0xd44582837c8dd3 0x151c296499591c2) (w 0x23741e9818316ce 0x11c446c89b1196a 0x8ac4bc84d7070a 0xf2c1df85bf11c6))) (q (q (w 0x9944728995075a 0x1e54508829f04c6 0x1c2438582211486 0x22a40e98a650e0e) (w 0x13bc46a82a511be 0x77c63f88db0236 0x1b9442988e10dd2 0x2074100422b911e)) (q (w 0x6fc17f85f101ea 0xdf426084c30d3e 0x34241df8d8300ba 0xac415a8441087e) (w 0x27c5a688d90576 0xd64470822b010a 0x1b94447835106aa 0x26e446c422b8dd2))))) (q (q (q (q (w 0x223c4708085013e 0x239462e88e6932b 0xa7c2c082650d86 0x1c2c3828a110f5e) (w 0xdf41df899503a6 0x223c4708543097e 0x14b24cac4ef11aa 0x32d446e83d30a92)) (q (w 0xe1423888d91362 0x13bc471897909ae 0x1e543838a4302da 0x77c46a8b6f0e12) (w 0x25e644788db0236 0x2c8a5b0c6950d65 0x2d8434f85bf0982 0x88413288e512f2))) (q (q (w 0x28444ca8a65053e 0x77c46a8b6f0e16 0x238463f88db0236 0x1740414979911e) (w 0x110421f8d8316c3 0x27c5a688d90562 0x8ac4388979010a 0x236c08d81df132a)) (q (w 0xa9447086e918fe 0x223c1a8835506b2 0x183a115c6e510a6 0x1ad2372c8e504b6) (w 0x23844b98351082e 0x25e626086b28dd3 0x23844b986e906fa 0xd4405b822b078a)))) (q (q (q (w 0x1ba60e088708457 0x7444cac16b02da 0xa2431e87f71382 0x20cc15e81e108b2) (w 0x239c36182a5169a 0x150c651863c8fef 0x20cc3fb81e108b2 0x19fc6e347f78562)) (q (w 0x21c463981be970b 0x27440b5816d11ba 0x34da651c8e103a2 0x3422722c3550456) (w 0x239c3618e450fee 0x170c12880b7170a 0xa9411586a10d4a 0x223c1a8835506b2))) (q (q (w 0x150c374422b91aa 0x160c036816b02da 0x1c344fd80b503a2 0x20cc22c89c70dce) (w 0x3422036c6bf169a 0x1b205ac2b1056a 0x2d46e388e7054a 0x23ac46a835106b2)) (q (w 0x223c0f0888f0456 0x214a036c0b51066 0x112373c8db17d6 0x4240b446e9804a) (w 0x46c4ef88da8fef 0x27c46c4b858226 0x371e2ac887097d7 0x39160c1816d11ba)))))) (q (q (q (q (q (w 0x44c5c2816710a5 0x1fdc4384b858792 0x316c0ef81dd10a6 0x111405b83c9170a) (w 0x239c0ee8cca9c8f 0x301c309864310e2 0x25cc7228e471956 0xd5415288e1088a)) (q (w 0x2dc03688d506a2 0x29342a18359111e 0x10fc46c4ccb8456 0x21404f83d31c8f) (w 0x27043ce81d10a5a 0x10fa724c7b90f5e 0x27c27488d9164a 0x73c0e88113010a))) (q (q (w 0x27c7234e4b91c2 0x20ca723c88f010a 0x383422888e70576 0x1c3c7254e4d8b06) (w 0x2dc72485811456 0x8ac5268543111e 0x28a446e4e499996 0x2e92724c8e11c92)) (q (w 0x13bc67385811c8e 0x223c05b88e11c92 0x332c1158a4d0a86 0xbe40798d90974b) (w 0x26d422084e509d6 0x13bc51588d90726 0x150c05b85811c9a 0x3926665822b149a)))) (q (q (q (w 0x236c0b3811b10a5 0x11041c983bf0786 0x44c042809f11b2 0x1ee44e081cf03a2) (w 0x2dc1aa8ba51c92 0x39146658359111e 0x145a5d2c88f11aa 0xdcc01f87f70a1e)) (q (w 0x38fc0dd8c070212 0x20cc42988710212 0x2e940f081df03ba 0xd441aa88e11996) (w 0x223c05b806d0456 0x38fc374451786b2 0x4243fb81c502c6 0x2e645994ba5842a))) (q (q (w 0x43458a83a69667 0x2ccc6a881c51b12 0x20cc40a88d916ea 0x5ac10c888f11c2) (w 0x205617e86b2874f 0xd4405b806d0a2e 0x332e04986d0962b 0x1ec1be86831af9)) (q (w 0x23841d38b15038a 0x2e944298505149a 0xd541a880b700da 0x8ac47583590a2e) (w 0x23746b588d89afb 0x1dc29e8b331066 0x4341be841300f6 0x14146be81bf0382))))) (q (q (q (q (w 0xd544708ba510a6 0x1b447588d506a2 0x145c526888f016e 0x147a5d2c22b06b2) (w 0x147a261c4c30212 0x7141d38e3f12f2 0x2e9427784c3037e 0x2dc036835106aa)) (q (w 0x8ac1ac8517149a 0x58c27486e6874f 0xd4440a44c3816e 0x328a373c0b700da) (w 0x104472389c70e1a 0x1ad4359868306fa 0xe9c43881dd162a 0x1b446a835111c2))) (q (q (w 0x145c526888f016e 0x130a1d3c22b06b2 0xe4c1df83f1093a 0x236415d84410c5a) (w 0x21404f8b4d1c8e 0x8640e781d10226 0x5b41d3837306e2 0x1acc33d86b503ba)) (q (w 0x8ac05b806d149a 0x145c1ac8355111e 0x2dc38788d506a2 0x236a24ec22b149a) (w 0x11041bf8393102e 0x27c2278b6a8987 0x14140ef84c311b2 0x2ec71f88e710a6)))) (q (q (q (w 0x5ac02c80810576 0x127443881bf038a 0x864475835106aa 0x293444780b700da) (w 0xdc411583590a2e 0xe9e28b86e7074e 0x184c13283d30dc9 0x1e0c31d829f085a)) (q (w 0x2e1224ec7f11422 0x1a0c1be44c3878a 0x1b9e20b86b30dcb 0x75426188158d6a) (w 0x1afc4ca849d0e16 0x238415d80c111ce 0x23541a88355054a 0x2dc036822b11d6))) (q (q (w 0xe9c222851706b2 0x1ad2115c88f013e 0x8ac24ec2bd0c86 0x1b410c821506a2) (w 0x8ae1d38517016e 0x86410a83510939 0xe9c28b80b700da 0x12742308814893b)) (q (w 0x2dc036835111c2 0x8ac46c83a70a2e 0x1acc20b8b1880db 0x8ae1e289731956) (w 0xe9e642831d0fed 0x378a24ec28b0b31 0x1746a844c381ee 0x166633c8bc48a2f)))))))) (q (q (q (q (q (q (q (w 0x20c2321c56d1775 0x15c46e94815801e 0x20c62b48d26902f 0x2da2407c5a5101d) (w 0x142c5e149798ad6 0x209e2b58826932b 0x274258ac3c518d5 0x15ac63349d18ada)) (q (w 0x2da61e28d329633 0x342a2b8c57119b9 0x7ec6d64b6b8aca 0x2e963618e0c970b) (w 0x32fa580c3651601 0xd8c1f14bbb86f6 0x2f0e1bd8bda87c7 0xe9a4d7c6bf135d))) (q (q (w 0x15bc61143a7843a 0x206e361881a978b 0x2032446c59f1119 0x16a4373480d8d82) (w 0x2f6e2b28e408dcf 0x2a605480050155 0x2ae09b80070271 0x265209bc6c30fe9)) (q (w 0x158c5ef41398ab6 0x1fd62b48d288ac7 0x376a4cac50d199d 0x15945d24bdf8aca) (w 0x206e2b2881a974b 0x30f25abc56b16ad 0x1b0c5ed4c238d7e 0x30f60f880aa97b7)))) (q (q (q (w 0x319e033853507f9 0x2fe2635c8f71bbd 0x1c0c74bf98056 0x150c29d4ca3800a) (w 0x33762c585b0997f 0x9ba685c3f115b9 0x9be3048069050a 0x163a304c3850b65)) (q (w 0x16a45e34d278f82 0x34ce2d283791a53 0x35462d385a90c8d 0x10ba6b5c6730d3d) (w 0x31442fa47818f02 0xd1c45c4d7d8b76 0x36ce6d98dc09b5b 0x374e3068e350c15))) (q (q (w 0x2d9a6edc35b0d61 0x1a7c4534ddf8706 0x25a26f1c5c30b8a 0x1ef2706c95b0b8a) (w 0x2554004800d001e 0x141fa86c692ab 0x38fe1ec86049c6b 0x4d2720c4bb09d1)) (q (w 0xf3c0234e4581de 0x392620f80829c8f 0x194a3d1c7a30c09 0x7bc4354e4b88f6) (w 0x18a45538cae9c9b 0x3400782029c9f 0x7f2728c5a50012 0x46c4184e53801e))))) (q (q (q (q (w 0x395e2e2868e9cab 0x1dca72cc4951729 0xefc5884e5b80be 0x1a8272ec4e909da) (w 0x1a9272fc67d097e 0x10f2730c3c7078a 0xac72d4e63872e 0x3996156882c9cb7)) (q (w 0x32fa733c0ef0ee5 0xe1444a4cbf88e2 0x30d61c28c349cd3 0x229402dc05b1141) (w 0x13e408e899a9cd7 0xb2c18444f9862a 0x389c18d8e509337 0x18444314e278d3e))) (q (q (w 0x3400788509cdb 0x214642f800910be 0x5ac2388b21066d 0x1fa2590c53d0a72) (w 0x2524007800d0012 0x3c00481fe9293 0x3400488b49cdf 0x236248cc919001e)) (q (w 0x3362738c91b0452 0x1aa43234e738956 0x8ac3254e758d3e 0xadc2f38e778d4a) (w 0x29bc73b4e79842e 0x32ac3244e778d0e 0x39ee33e837d0c4e 0x1acc3138e5f06f9)))) (q (q (q (w 0x39dc2f28e7b0d62 0x1a7a72fc68714de 0x21ea73bc6b10c82 0x7444e88e7b82da) (w 0x39de73b8e5e9cfb 0x162c71787fb0ca9 0x176401a47fb8596 0x19543fc829c9cff)) (q (w 0x1e342c582290ff3 0xa9403682cb1cfe 0x22bc15982651ca2 0x37740ff8ab91292) (w 0x3944007800d0012 0x19a42d586730cfe 0x397c1598e791cee 0x19542e18cb09cbf))) (q (q (w 0x26ac53e85b11963 0x1d543a9858b0452 0x99473f83310f1a 0xce455c89490596) (w 0x28f46ee81ff18d6 0x340048e51102a 0xd1c3438a6f001e 0xd1c6848e5f0686)) (q (w 0x1c22537ce5f0686 0x220a73bc65514fa 0xcc4199826502da 0x39e673e8707140e) (w 0xadc72f85e71ce9 0x11941be4a6f94de 0x39d60c18e7a9cbf 0x8a47178ae9060d)))))) (q (q (q (q (q (w 0x39ee1a78a6e95d3 0x39ec53786970d65 0x4a41ec88089cf7 0x28546e689191172) (w 0x34241918d8b1666 0xd5c34d831b0642 0xff404187bb03c6 0x28a460384b9117a)) (q (w 0xdf46358e7b0a86 0x19042f285d90c7e 0x252419188510c4e 0x3400780090c3a) (w 0xc6c19086290b52 0x162c57445e594de 0x1e3463588098596 0x28f43d685e5006a))) (q (q (w 0x205400780091292 0x18a46848e51001a 0xc3c2d486130c3a 0x179653783210636) (w 0x175c20284ab0fa1 0x196432a83b3047e 0xa742d885b50c0a 0x28442c582651012)) (q (w 0x2a6c3a08adf1356 0x8a416583070e7a 0x1f4455c8dfe8fa3 0x28f46ee8c6b1013) (w 0x7fc3b787630f1a 0xc3c343862f0402 0xc6c1908e511a12 0x20246ee476394de)))) (q (q (q (w 0x18bc4f3826d147a 0x3944684830f0d0e 0x23dc537831b0642 0x242cd8909128a) (w 0x29bc190831b0ec6 0x37fc6ed8df88ec7 0x279c51e8ddd0fa2 0x169c484894518d6)) (q (w 0x1d8c00685ab0b36 0x179418786870c5e 0xc6c1908e511a12 0xd6c323459b94de) (w 0x17942cd800f0b4e 0x1ac4537831b0642 0x17942cd800f0b56 0x39fc53783210636))) (q (q (w 0x29bc18d83211ca2 0x191c34b8cae86b7 0xd6c1a382b314de 0x46442c435b8bca) (w 0x994472459b8252 0x1b0436c45e591aa 0x6fc02c80808ec7 0x1b044d14809838a)) (q (w 0x5e40c1886a9213 0x2ba60b7887294df 0x166c429811b11b5 0x23946fe88d88b37) (w 0xa7c4e489d09667 0x37f600680109bb7 0x3400780090f19 0x3c6ee4945928a))))) (q (q (q (q (w 0x2341148a649bbb 0x20d447c88910232 0x27f42164dff90aa 0xf4c3014e7b853e) (w 0x2346ed4e7f8c26 0x36966d286bc9d03 0x3a0e13281e11d01 0x2aea742c4630c95)) (q (w 0xf2c4b54e87892a 0xf144b54e898782 0xfcc50a4e8b877a 0x198c2db80f10402) (w 0x13144658e5912d6 0x2c24744837d19ce 0x125429d8b511d0e 0x2e9404f89969d13))) (q (q (w 0x3a36094830a932f 0xa8414e804d14a9 0x3a3e187835e94ab 0x74436a81d7060e) (w 0x3a4619c832d1042 0xc32749c16d1949 0x3a5e06c8e958592 0x168c11d82e70415)) (q (w 0x4c409981fe9d33 0x35262f08d489d37 0x27a26d0c47b1b41 0x169c34e4e9d955a) (w 0x8a44ab4e9f8b56 0x3a8615089d511ca 0x1922751c385085d 0x14b2752c61d0576)))) (q (q (q (w 0x1be43d84a05940a 0xa4414580cc9d4f 0x60c04681d09d53 0x3ab61f889129d57) (w 0x2e22757c0b71331 0x1efc10f4b898a02 0x114c13b896c9d63 0x1b4a759c63d0c72)) (q (w 0x27e275ac3130622 0x8a42d849f987ee 0x3ae604284409d6f 0x338275dc0a51039) (w 0x60c2414ce1810a 0x3afe56f86009d7b 0x120a760c3f11af1 0xfcc6aa4ad395a6))) (q (q (w 0x2e661f88b989d87 0x1af2762c17f0d89 0xfa43074d459a8a 0x183a764c61f1d8f) (w 0x2672765c61f07da 0x225c49289cf0306 0x3b3621285ae939f 0x3b3e33388cf093d)) (q (w 0x1b12710c6771c41 0x19a454a4ed1824a 0x3b4e60f8a28952b 0x249276ac32b1721) (w 0x3b5e0b581830a7a 0x354a76cc23f0d1d 0x12ac3384edb8a92 0x3b7e05b881e9dbb))))))) (q (q (q (q (q (q (w 0x31ba770c333140e 0x2dc35e4c6f8cd2 0x3b960c38b8e9dc7 0x1b32773c6730d65) (w 0x152436c4ee9867a 0x16d41d985d69dd7 0x3a5c4ce45d78b62 0x3a5e35e87450592)) (q (w 0x1924538841b06f9 0x3bbe15d8e849ddb 0x3bc61898223060d 0x3bce15181cd0619) (w 0x3b42762c17b1d89 0x163c2d84ed1823e 0x89c1118a909deb 0x15f277bc25d04c6))) (q (q (w 0x99457b4ef98a02 0x742c785b495ef 0x349c1124efb8f82 0x349e1648a910da2) (w 0x3bf636687190b19 0x28f449682bf15ed 0x170c2d8858902e6 0x2c2c11486730d3e)) (q (w 0x24ba77fc8db1042 0x3b7432c4f019bf2 0x201c2c68edd8caa 0x1b3436987191e07) (w 0x198454a85ba9e0b 0x98c7724a958b26 0x19ac06e84830d9e 0x207c54d86550cb2)))) (q (q (q (w 0x15645794ee58ed6 0x61c02989250c06 0x3c260e688969e0f 0x3c2e43c816d112d) (w 0x7b47854f0d8692 0x21647868f0f86be 0x3c24185830f062a 0xcd414e82a3054a)) (q (w 0x3c02789c2291e23 0x16cc15285c30b8a 0x3c0600c801f0542 0x24bc15082a51bf1) (w 0x16d42e185c5003a 0x3ad43e0858f0b62 0x9746938f010616 0x24144968f1304c6))) (q (q (w 0x349e11488b7124e 0x2a4a788c2651e21 0x98c12e83111e02 0xcc47788307061a) (w 0x8a445b8927120a 0x2a4c1658d269527 0x1d145858f11125a 0x208474b8a07144e)) (q (w 0x2a4e114881f0d7a 0x3c3a693c3431b59 0xa941858f0d061e 0xcd4151829d1e12) (w 0x8c424d89f89b5b 0x22e42978c51124a 0x364c31283d306fa 0x96c1978a3f1ab2))))) (q (q (q (q (w 0x19a43ac88591b5a 0x199c33088cf08e2 0x1e9449482bf185a 0x164c4108985138e) (w 0x281c5138f11125a 0x24ac35e8745103e 0x225a118c6c11526 0xc4436688599da2)) (q (w 0xc34131825d13f3 0x8c41988ef1060e 0x281c45b8927120a 0x1b0435e8745103e) (w 0x301c1ed8af88463 0x184c30b86b5125e 0x2a443df821f1c5e 0x3c2c1a48f070d9e))) (q (q (w 0x3bdc54a8335125a 0x241415f82c90602 0x193c45b8929124e 0x88c11382211256) (w 0x170c31c892e9b5b 0x28fc2dd8ab90c26 0x96c14a8a3f8b26 0x36b457b8331125a)) (q (w 0x2a4c49582310442 0x261440f8ae7140e 0x1b044cc87eb1042 0x369c4fc830c8463) (w 0x3bc445b8927120a 0x19b432a49f98596 0x36b63df820b0b1a 0x1b3c77bc17b112d)))) (q (q (q (w 0x9744fc82271b5a 0x2bdc1988ef104c6 0x8c449882cb0f92 0x1af45038a9b0e8a) (w 0x249c4828a93103e 0x2dc46d88f1116e 0x397a118c9330d82 0x18743248c1f0b32)) (q (w 0xaa4153892f1072 0x37e2153c2a51252 0x170c2e2892f056e 0x22e430e8d4093f3) (w 0x17144fc892f1a4e 0x1da4401866e93f3 0x1a3c349858f09f6 0x37e23b4c6c10b62))) (q (q (w 0x17144fc892f0566 0x2c2c3b449f98b86 0x75444b4769930a 0x397e6af88969527) (w 0x27452e83951225 0x3ab455e4f018026 0x3c045488049012e 0x2414151829d054e)) (q (w 0x236c47888b7124e 0x2dec15f88cf06fa 0x1652153c9290b26 0xafc7008a3d0c4a) (w 0xc841838d271172 0x16b477f830f0636 0x236c35e87450452 0xfc45ef89129d5b)))))) (q (q (q (q (q (w 0x273c3088eff87a6 0xc34784892d04b6 0xb2c3e48af70662 0x1d1475689310b2e) (w 0x207c35e8785140e 0x236c2d68229138e 0x3ab61ad892f0d86 0x349c780c5e11c4d)) (q (w 0x184c7004d27868e 0x19cc2c48d271c5e 0xddc4658bee9e17 0x28a43594f0d86e6) (w 0xb5c6b583430bbe 0x3c3407c8b5513ce 0x1d5456f8f0b0cbe 0xd6c49482bf0662))) (q (q (w 0x38dc49682650ce6 0x2b9c40f4f0d91e2 0x24b47868a3d1e16 0xd6c49786c31c6e) (w 0x23c405b8ead1256 0x12ac5694f0d8462 0x162432a865905ce 0x273c2908eff0c22)) (q (w 0xc3478482a10556 0x22dc4938da71d2e 0x2a6c4e38785133a 0x24b435e8745144e) (w 0xcc412e825b15ee 0xb2c361881f140e 0x3acc2e18e26939f 0x1b3c35887e50c4a)))) (q (q (q (w 0x196433480e11a4e 0x22dc48285890caa 0x24b41ad892f0d86 0x16ec3098db88fcb) (w 0x89c14a87e50c1a 0x96c13189cf0442 0x2a6c3f5892d0662 0x266457b899d140e)) (q (w 0x3c3449882cb103e 0x236c4788ead1256 0xd6c49786c3016e 0x24c36742318462) (w 0x82c44b87e58132 0xa7413c8eb4939f 0x1f0416083290ed2 0x2c2c11485b10b1e))) (q (q (w 0x9e412e829c8ed3 0x17dc4fc876895a7 0x1da632788b7124e 0x24cc3608c4f0d1d) (w 0x1ccc04482ae989f 0x17142e687131522 0x24141858019189e 0x24cc11488b7124e)) (q (w 0x273a044c2c1057e 0x22dc49389050626 0x1da42ca80890b9b 0xb2419482a3053a) (w 0x261449985ad0582 0x3bd2044c22915a6 0x1cce32785f713f2 0x1da65c78f090545))))) (q (q (q (q (w 0x1f04399892d04ca 0x224183830d1d6a 0x289c3a28b0b15a6 0x24cc36086bd1042) (w 0x8a405b88b7124e 0xc6c19088b88113 0x16242d885c31ad6 0xb5a399c1730c4a)) (q (w 0x197c10c88b981f2 0x16544e7c62d147a 0x1b0c4108b0b0e66 0x3804773892f0836) (w 0x23c4044835b0ce6 0x16b41188339016e 0x1da2044c8db0452 0x2162399c6bd144e))) (q (q (w 0xc44366873304c6 0x369c3b4c30d1de2 0x1af4513874515a6 0x249c48289330d82) (w 0xe3242cc2cb116e 0x113c22a87e10e36 0x1b0c2d9863d1d66 0x1d2c08a831693f3)) (q (w 0x27e42e4871514aa 0xb9411482a10032 0xa5c7488896822b 0x1ccc1328115054a) (w 0x1fac5698da7061a 0x1c3451387451616 0x271c35e88211332 0x1a1c1ad892f0d86)))) (q (q (q (w 0x22449882cb10b2 0x22dc49389050452 0x8c405b88db11e2 0x2494027852e8113) (w 0x1a3c11f82a71522 0x1984333866908e2 0x22dc49389050b26 0x20844c289c70f4a)) (q (w 0xc2c00c829d057e 0x289c15188db0e8a 0x3b6208ac8f10d7a 0x13c3588a910cd2) (w 0xa9e71786050c26 0x1bd43f28759025d 0x87c33087bf0cd2 0x45449682a70b12))) (q (q (w 0xa742e6830b0032 0xb2419583290546 0x249c48282bf0582 0x207c5738339116e) (w 0x2b4c41089850e8a 0x24cc36086bd144e 0x22449588591262 0x23c446d80b70462)) (q (w 0x4543b48306822b 0x22dc493890515a6 0x1d14513823111b6 0x2dc49986c10d7a) (w 0x13c5d4411591e2 0x9f44ea86031c5e 0x19a463142a784f2 0x13c358861b13aa)))))))))) (q (w 0x38bc3028613080a 0x1b4c38c87e7043e 0x24b41538a910d9a 0xb241948301152a) (w 0x249c48282bf0582 0x8844958339116e 0xca63278223044e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,515043509127709532471063355532),(26,127558852821160),(32,954875282531164297),(45,133606165790750),(54,1450038),(62,62871706577759590912499848),(68,14362140758),(84,13825605775),(85,14362542231),(90,98967925956662),(91,95),(113,916177787583101432530488442964),(114,129660319644891343849947155),(115,534854176828936409132123234440),(126,703177750965524787600633831443),(138,136353803845670),(155,1657386792527913033),(156,1094492921246490777),(185,136905507037410),(200,14631010459),(201,127008761233547),(219,121508719665298),(249,80273610948643),(254,91819019944070),(255,94018043199622),(256,98416089710726),(257,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,194621209362531),(274,13208413748962376736809),(277,125358889902268),(279,10847144912192706764806),(280,14362001468),(281,11275657350),(282,15436406918),(289,13577871061738244931632),(294,136905372303390),(307,264949393987766173110248816646),(309,10994736881380184383498),(310,11544125578),(311,15906463915),(326,544755278406032920444406988938),(339,33069842112323196457813509918715703678394645495814),(360,11289920813158069854226),(361,11289920815357093109778),(363,12081062034),(364,16241819827),(365,16241811602),(380,936862535235272838),(381,1117025764334338260),(402,1121523315305160857),(404,281389673048134709265968714731684444439685242095558695),(429,2040049),(436,12027736546106740891654),(439,14794739153262386675778),(454,12027664488512367419398),(455,6937391252185562137352696987500616),(456,12027736550504451858438),(462,9187528014429429596364),(467,75263159357832243644145800),(490,2028466290842674116885172300431366),(493,127007620407462),(496,12175256455500821782538),(497,262473514573395310948597170186),(498,12175328519691929477130),(509,599233709292125307270466224332),(524,435806883542358030672054009992),(533,100949253964441708053258310),(537,66196621669722373959630960),(548,11326751249810657181730),(550,38689869460746878073749542),(565,131955422773392),(566,959381633421082768),(577,12470404365078758055954),(578,12470512451469814947858),(579,12470512453668838203410),(582,118211795427475),(585,127008761233555),(590,130307833077937),(609,133055739748507),(622,8412692696942356586638),(627,68916704763853643288092819),(636,38690090808156164995727385),(639,1117024664621293736),(651,111611974123661),(653,136354006220952),(654,511805949951477851509452113648690531991618),(689,1540278906819895321),(696,10551929453568162258958),(707,972895730300936330),(710,194620672491619),(711,194621209395299),(712,16242262243),(714,15705358563),(715,16242229475),(716,133606502260949),(717,117657944973335),(744,136353804386393),(745,7627077366491404415415201427030088),(746,13282196222757367775272),(747,891425031574052344718489354278),(754,15703916587),(758,1117024664621465800),(759,1117024664621465768),(760,1080992019110232232),(761,1117020816129196200),(762,1117024664621220008),(772,13208337187767973437478),(780,269902968788159846498022473777),(781,1639371844329504812),(790,1080994218401956012),(801,12765561280205473407007),(823,1675403390463148084),(824,1675405039931916340),(832,1121515068766748853),(834,1117027414004367540),(861,38689795660247136882442254),(862,28992077918),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,941365585442832528),(876,576512435524599840),(877,3547451),(878,98416425255046),(881,3350799),(882,1103507266723184821),(883,8744747597768737390773),(884,900812294585450633),(885,14499591230488700059682),(888,3186967),(890,3318039),(892,3449113),(893,3514649),(894,3547417),(897,3547421),(898,3383583),(902,3514655),(903,19261292638),(904,3318049),(905,14647165183078376472610),(906,14794739135668052885538),(907,14499591248083033849922),(909,3187015),(910,136905506881720),(913,963883580156223566),(916,20335034462),(918,8412701700842472407194),(921,4340752596244444394739418223919127),(923,3186995),(925,936862532081139847),(927,170976877002766),(930,3547447),(932,11548112178695171801122),(935,3383611),(936,2213875028713770631182),(940,1693419988129865753),(945,544987238133006368),(946,14647165200672710262850),(947,282281160255261593010564563010),(949,3318099),(950,14942313105852063088706),(951,80273610948709),(952,15052993570294320398402),(953,80273610948638),(956,3187019),(959,3383631),(960,13245185627274198171662),(961,3481935),(962,3514703),(964,3187027),(966,1035908187906162790),(968,3383639),(969,2842967),(970,3449175),(971,1044962122311016615),(972,3514711),(974,3383643),(975,2842911),(977,1562807901146923050),(978,3514715),(980,247616118703174372530829410332),(982,1089951383434608754),(986,3023201),(987,1080944184179867760),(989,702641815480746012),(990,1116972981198831736),(993,3383655),(994,133605831098514),(995,4722789871818260496410),(996,11585073225236054728730),(1000,19940752691209069401735408180678557751),(1002,3383659),(1003,2973999),(1005,38688873214930670927953942),(1010,14942159955973921456143),(1012,1053922586415644778),(1014,70730204160228680669446282),(1016,3481969),(1017,10551929453568162258970),(1018,12618090910408166268998),(1019,65288783476248604570755208),(1020,35063091961341453757923366),(1021,35063092006408789804146743),(1023,284755831186615783449415794710),(1028,544755279439118145865691332752),(1030,36574286156393677350109216),(1031,1090000867430719627),(1033,8523422700980246069390),(1034,1026919683100868776),(1035,12617969311018801094687),(1036,4722762847470307696671),(1037,62128581705807),(1038,1040445877024571527),(1039,27918336094),(1040,28186771550),(1041,28455207006),(1042,114363101438023),(1043,100949254004974105169363023),(1048,12618090910408166268950),(1064,810742502202212376),(1079,1085489020191482032),(1094,2454431560583041301546289728946210),(1109,80273610948662),(1111,80273610948666),(1112,11326598117525976858630),(1114,927821796849270862),(1116,14161445043),(1118,981864992377716826),(1119,1950089428668399638),(1120,7822338331537795268742),(1122,86441553801710807428620317),(1124,74962293182703809416765640),(1125,133605831188693),(1127,133605831123122),(1129,70730683825120790760251596),(1156,544987237864570912),(1164,927840490828922958),(1186,1035926881885814886),(1188,1053941280395296874),(1194,1116991675178483832),(1205,1094495120471548102),(1206,1639370194860736556),(1207,1504246261309063238),(1208,1504264403250921542),(1209,125359158403281),(1210,113813011112078),(1211,1360113478563782673),(1212,104576031414278396255133725),(1213,2941231),(1214,1117024659184681049),(1215,10551947470165694996502),(1216,94017909022854),(1217,1058459725644046478),(1218,3449209),(1219,3088753),(1220,1117012018828288152),(1221,1094503917638443206),(1222,1026940026482163865),(1223,36574175471425633317494801),(1224,13872496542763753201752),(1225,1035947767907999771),(1226,9187568539678377894089),(1227,34155622806373730156273686),(1228,27717009502),(1229,11437499272096421175318),(1230,4722789854223926706202),(1231,4722911482202540408888),(1232,576512435524665376),(1233,576512435256164384),(1234,316949223900487379383126261798),(1235,131951059673118),(1236,8634058125577939419334),(1237,3481959),(1238,83571004612638),(1239,4464634545523806421080),(1240,1058466873409683663),(1241,74962256293719262832951494),(1242,972895730972352647),(1243,1026940026280878283),(1244,8412692695292820635790),(1245,24764219486),(1246,1026937277300465809),(1247,8412670174545636294795),(1248,3547423),(1249,1360143716006101034),(1250,3023151),(1251,28723642462),(1252,2482463),(1253,932355637073027214),(1254,8412683683694915035271),(1255,616567893005314483320665161932),(1256,10551947470165694996494),(1257,73450730012249808406995078),(1258,1360145915297792014),(1259,1360145914559447054),(1260,7637848342013284106256),(1261,8043712770668483002454),(1262,282280554095039643588122443794),(1263,118211527385238),(1264,596757225119620152176533700742),(1265,11179150264627227738126),(1266,1288059732078305294),(1267,12416606354),(1268,132506923630800),(1269,990879889489084556),(1270,1094498968963571890),(1271,1121523864993988761),(1272,136905506832562),(1273,132506923581642),(1274,1121530463808848073),(1275,7969754636150751002760),(1277,3514721),(1278,2744623),(1279,10589007610744807227424),(1280,707150362641645626),(1281,2892123),(1282,232760536037143348928926007322),(1283,3416379),(1284,2580767),(1285,5050894460773731803735194545209366),(1286,1040449725382910154),(1287,120410416455834),(1288,3481903),(1289,1396217593001721878),(1290,8597218685024632193230),(1291,2810167),(1292,1876188),(1293,2810143),(1294,1099010266179010764),(1295,2547999),(1296,2028448957264014187361744988487686),(1297,117658147283078),(1298,576512432571465742),(1299,3547439),(1300,125359158419656),(1301,136353803870262),(1302,2892119),(1303,9187451414198067822728),(1304,1121530462063755417),(1305,14315123807345938333762),(1306,1876156),(1307,16309330098),(1308,194067023839246),(1309,18136064257745605194104854),(1310,136905506963634),(1311,61149417013541459335671784744782839856),(1312,2892111),(1313,3416411),(1314,968388282987126926),(1315,136905507012824),(1316,16644055070),(1317,132504909906065),(1318,16644055094),(1319,990912328639307915),(1320,13208413754460270542886),(1321,1094498968963571858),(1322,411077715929231053555777610326019267510278),(1323,1053905541636317214),(1324,1053925882802675799),(1325,116560246309013),(1326,127008761233542),(1327,16616688722534411402086033104557981706),(1328,136354877939814),(1329,16309330130),(1330,28411527819529241829228558),(1331,132505111175335),(1332,126454307012635),(1333,4722789838828884639758),(1334,16644964481),(1335,85768014356507),(1336,132505715417264),(1337,8855414550312466382990),(1338,8966158070098450620623),(1339,129207381868717),(1340,131955691233424),(1341,136351858401432),(1342,3449203),(1343,3039547),(1344,6494024117452704669832),(1345,8080646800016091431062),(1346,8634062630277010899082),(1347,126458467663911),(1348,968391031765778567),(1349,15200693644016407478328),(1350,113812742193233),(1351,1630427866859126826),(1352,16616688732438838669006218255830958086),(1353,86446091732295179397414926),(1355,113643749955256794804297784),(1356,1612345298024710199),(1357,3416435),(1358,35063091961344752762634262),(1359,1360145915297710094),(1360,129207381893308),(1361,977373487780929670),(1362,2941243),(1363,9150688575525389566132),(1364,136347495784491),(1365,11544125583),(1366,1085492868750647503),(1367,129207784136843),(1368,1058466322848465038),(1369,129207784038539),(1370,1657395039200673809),(1371,986401031893262490),(1372,132506923581610),(1373,8412701704141543784598),(1374,129207784521866),(1375,1040450824424702118),(1376,16376365117),(1377,14764908605),(1378,134156593750236),(1379,5387070839946763231283),(1380,1040455773166624934),(1381,13651108582383788974135),(1382,1026941125658230984),(1383,1117027414004408500),(1384,7969930299079226622057),(1385,1360120626530328614),(1386,14765433011),(1387,1612398074918617126),(1388,14765490293),(1389,12617424989),(1390,8412701699742960402574),(1391,3481963),(1392,8523422700980582056135),(1393,15839494325),(1394,1630362445917274171),(1395,3416427),(1396,702611573541429275),(1397,1103514963975757970),(1398,6235720152578331345032),(1399,1085481323139809415),(1400,23287824478),(1401,14765490285),(1402,1040455773166624902),(1403,4722848419710847377458),(1404,1085497268072218825),(1405,1666447868322136114),(1406,1098998170074448028),(1407,1044962122311188519),(1408,282280555275775397087943393298),(1409,1058466323049865370),(1410,136903493386397),(1411,1040445877025054862),(1412,1094495120404332698),(1413,3449191),(1414,1040449725315760270),(1415,85764121804817),(1416,1026942225639637192),(1417,1085481323207401670),(1418,1089990971021205705),(1419,74962293209726508034818248),(1420,103367400792108542938767439),(1421,134704738697353),(1422,968389382498336903),(1423,8080646800015419990166),(1424,544759813427198308464242081834),(1425,1026940026280837319),(1426,1026942225236975816),(1427,136903694680169),(1428,75264635363109006095352008),(1429,1914089222441615402),(1430,6383294111765882896523),(1431,136905573728361),(1432,15839494205),(1433,827014676003563426205791600654),(1434,990912329109119178),(1435,977398780709625990),(1436,12987016786332369551377),(1437,932353984919879819),(1438,1094495120471548054),(1439,129207314784410),(1440,8560329696078256980112),(1441,1094498968963555482),(1442,1058466322915647686),(1443,1121530462063894697),(1444,136905573990569),(1445,118211594494102),(1446,79168461332495),(1447,10589007610744807292960),(1448,120410617782426),(1449,10551929440923711389721),(1450,9003105606939157643476),(1451,4722848418613416312911),(1452,1099011915513651410),(1453,8634067138824709456076),(1454,232749654376493142173167067150),(1455,132506990739625),(1456,918845935957803149),(1457,109413823348873),(1458,1121528813870252208),(1459,2028466291749516060052333485178886),(1460,1085487371528036553),(1461,4169450606598625550368),(1462,133597307232307),(1463,86441664356061815668711446),(1464,1040449725517127830),(1465,262474119589653374185372729350),(1466,114363102093451),(1467,38689020838453646253621274),(1468,262466865186225991416331452422),(1469,129207784661197),(1470,129207784562893),(1471,38688873214956512337248288),(1472,1292563883072307222),(1473,1657386792527921231),(1474,29922832695026112912244742),(1475,1121531008933756958),(1476,106390195037557474279890976),(1477,38689094625413994817773590),(1478,55616491349509745386070151),(1479,4722789853673566847002),(1480,4722789852024635015190),(1481,38690090763120168722120729),(1482,118761685926023),(1483,113813010128967),(1484,1058466322915647623),(1485,932356186828890247),(1486,1121523865061097589),(1487,1950088878576943126),(1488,8486475169637500305608),(1489,8486466158589753508040),(1490,1585329197416046624),(1491,103915124400158),(1493,289712427268365160154757873716),(1494,13208413754460270772294),(1495,1121523315976634537),(1496,8560329705974331457736),(1497,136905506963666),(1498,136905507045596),(1499,129758143275051),(1500,11584965138294637936671),(1501,1121528264047395029),(1502,1058466873409683661),(1503,1121530461929537689),(1504,11437373169657520209951),(1505,120410818969754),(1506,103375480398456633684475911),(1507,8707921672962785788108),(1508,1040450275608510671),(1509,1121528814205984976),(1510,874050957662513207375844466702),(1511,12507189738243388162054),(1512,134156726722611),(1513,131955220422710),(1514,120960976576539),(1515,4722789838828884672534),(1516,2332724719933924086383570313297926),(1517,846738858258849840),(1518,118761685827607),(1519,1504264403250921486),(1520,91819019985034),(1521,2028466291749552967052931537059858),(1522,968388282986668167),(1523,8892389113699881304268),(1524,1058466873409659034),(1525,113253321793551),(1526,2068998919981883390543564107759622),(1527,75264487762133718606119112),(1528,120960977551387),(1529,118761685434451),(1530,132506923532469),(1531,544757697290793403921059741836),(1532,118211594018951),(1533,132506990542953),(1534,14462706768234112671750),(1535,1062978719844114637),(1536,104576031423286146071412815),(1537,6775131975356348764950071230414920),(1538,127558852821031),(1539,125359158263965),(1540,1062974869808316573),(1541,1666456664415027250),(1542,70427898814747242860322966),(1543,13466573562360965169186),(1544,1117025764334338265),(1545,8929206035155875692742),(1546,8929264583050610270409),(1547,1085494518957547718),(1548,1085494518957662409),(1549,1040450275608436886),(1550,132506990485703),(1551,132506990485680),(1552,132506722107537),(1553,500915750973232424705161973518060919259202),(1554,1094504467595583690),(1555,931043344366741608341088960596),(1556,133605831139541),(1557,101166882226333),(1558,133605830860978),(1559,12322848430735546228806),(1560,67963555842068352477073370509482319890),(1561,6937420966373282454330931436748870),(1562,31243321877582079523831428445331070963849705832482),(1563,1085496717980950733),(1564,8412566572510404124811),(1565,6775141880085588885621298107613254),(1566,117658549936273),(1567,118207567044679),(1568,1630361895557636173),(1569,1085470876638642321),(1570,70730683825116942402420937),(1571,1040450275608510665),(1572,12684976266),(1573,8523422704279586791623),(1574,8966104026352293486731),(1576,127008761258150),(1577,132505110978665),(1578,73450951463264434129682638),(1579,1040450275608019079),(1580,1085496717242679497),(1581,316941063208379509286795165718),(1582,132506923507913),(1583,601710194387003692096840892604),(1584,8929215044004330766538),(1586,38690090763104775559356438),(1587,1053963822531436699),(1588,15053056623988175429650),(1589,98967590600762),(1590,118761684885527),(1591,1666466566462398514),(1592,120960977158219),(1593,1026942225773822109),(1594,3724368744495445259213762556098501381221564482),(1595,134156593627341),(1596,1121523315238314134),(1597,136905572950073),(1598,1121523866068074712),(1599,1121521666105204940),(1600,1121523315976560841),(1601,8560329705974532849870),(1602,1121521666105114777),(1603,8670996656319037505724),(1604,136904768684185),(1605,1094495670428213395),(1606,15839494301),(1607,14765236333),(1608,7674638247921580048399),(1609,4722888963654916227154),(1610,1612416766616059942),(1611,129757137445021),(1612,129207381631133),(1613,120960037912749),(1614,132506721845329),(1615,9187573053174482428104),(1616,16376365229),(1617,10470252679),(1618,86441664338046867269173273),(1619,130306826453197),(1620,9187573048775831920855),(1621,1062974870412394684),(1622,53199119357155448965939336),(1623,134156593365165),(1624,111834825621627466419028018),(1625,1044962122311327951),(1626,8486479672687237652682),(1627,1058466323519676623),(1628,8929215044004330725581),(1629,66497856829283426775498896),(1630,13208386729564038815814),(1631,120406858768467),(1632,932356186828841099),(1633,112443752355270242096283730),(1634,1121531012692148424),(1635,134156190711981),(1636,1103511116020621519),(1637,123615100178952993743429638),(1638,8412701696994047139994),(1639,8929206035155875651785),(1640,936862535503929483),(1641,1058470171206344843),(1642,1117025214511390934),(1643,8892389114799460065487),(1644,247614002861602096447494873094),(1645,995415378108162204),(1646,13208386729564038815782),(1647,16376365213),(1648,114363101437967),(1649,11275657359),(1650,13577853074278777233516),(1651,1026942225639629000),(1652,132503232192542),(1653,1058460275534053515),(1654,1121529913046376658),(1655,9187564043225576104141),(1656,1058460275534569670),(1657,1085485721589465289),(1658,8671005660219488985293),(1659,1085496718115152076),(1660,134156593750204),(1661,136354006221005),(1662,86441553801713007995387935),(1663,8634058129426230091926),(1664,12685041810),(1665,132506990731433),(1666,132506923376816),(1667,1121530463137759433),(1668,98967590600758),(1669,8670996655768945770638),(1670,13355924648406880313355),(1671,1089990971155439762),(1672,1040450275608486035),(1673,120960038035644),(1674,1040449725315375251),(1675,74962256293719262833090758),(1676,1117025764669882573),(1677,11879637135),(1678,61479228978961233119319965065135325250),(1679,1067478470241165512),(1680,1067467474789310662),(1681,13023977838920633810992),(1682,936862535436583047),(1684,8671001163217602461900),(1685,8966090515553747280019),(1686,6678442016945235722380),(1687,972895731106570441),(1688,8966104026902922125513),(1689,129207985979598),(1690,14352080331592878678034),(1691,136903694680245),(1692,136905036890293),(1693,136904768422069),(1694,136904768684193),(1695,133605428265141),(1696,133606502006965),(1697,2974031),(1698,4722789854223926640666),(1699,72846340947973834312122568),(1700,136904701575337),(1701,9187564037178396377293),(1702,134153036505261),(1703,1117024664621359281),(1704,16175112368),(1705,104575551798932480008347677),(1706,116009685147786),(1707,8412710713540157784214),(1708,1094503917571096746),(1709,8412683685340961161351),(1710,1085481323206942862),(1711,123615100291544634567647238),(1712,122407096840658888262115334),(1713,1121515067826962569),(1714,3624149017),(1715,38688983931451398062055450),(1716,133605831155925),(1717,136905507012792),(1718,85765531115551),(1719,1090000317876617386),(1720,1094503917571219669),(1721,981904030141407378),(1722,262466865186225991416331493382),(1723,8670996654669232472118),(1724,120960977551507),(1725,1044962122311016591),(1726,9150666051479267508390),(1727,3624149009),(1728,79172420976689),(1729,62871485144761566481203340),(1730,851274898848587830),(1731,103915124400182),(1732,8117414157133615882380),(1733,70427603630808318149271692),(1734,14765400237),(1735,15532703509397612847192),(1736,932325396946477110),(1737,129207784546474),(1738,7674777865008324853814),(1739,101716369547318),(1740,10551947455322220896270),(1741,8523422699330979070151),(1742,69823878784447326914666650),(1743,888879638002563292213115723846),(1744,111829918476942290041921591),(1745,1878064824006098994),(1746,576512432571498534),(1747,11437499272096421175334),(1748,1026941125658214554),(1749,125908511481958),(1750,549957784193497929607120731413282958934050),(1751,1044962121573064870),(1752,128107534688406),(1753,8966144560947828834443),(1754,1594332548849655847),(1755,127008760782983),(1757,9150666052579047956630),(1758,13356433604645011144746),(1759,1089992620221554834),(1760,8966144560948097646746),(1761,1049453076279795854),(1762,1040450824827379878),(1763,121510732152860),(1764,1049465171377447046),(1765,1035947225669755014),(1766,136901614207006),(1767,13825605647),(1768,4722789864667475075094),(1769,129758144512172),(1770,62871706577752443885592712),(1771,113260167282715),(1772,131951865233435),(1773,27505239328229385457360910),(1774,8929251051358054056050),(1775,17115838912022541379696567684838801414),(1776,15839232093),(1777,9002839832431151603742),(1778,98967590600734),(1779,1094503917571063974),(1780,1094503917638443174),(1781,995415378779332754),(1782,65289410570967669760229511),(1783,131955220422673),(1784,1117012564556595289),(1785,85768148836410),(1786,12617359453),(1787,15237433987234829778958),(1788,132506923630768),(1789,224308023312483),(1790,564555065922452710034360025104),(1791,569498362565505945845088256032),(1792,136905507045564),(1793,927798153926205494),(1794,1035891143395270710),(1795,1099010266178748588),(1796,1058466873409249419),(1797,932325396946477086),(1798,9150675058121249792105),(1799,111225898316026438285582384),(1800,1085494518957547689),(1801,65289410570967669760229521),(1802,7969898747490334834833),(1803,103365435777184),(1804,129208119345182),(1805,111610900471954),(1806,1896078671618916402),(1807,4722852930459850752059),(1808,136905506881717),(1809,981843547941068830),(1810,104576031423286146071388186),(1811,1121530463204958380),(1812,8892357580805304320145),(1813,134156258074829),(1814,1117024664621359272),(1815,1630362445917470779),(1816,1094503917571219657),(1817,1914091969341636678),(1818,8671005660219421343883),(1819,136905507037415),(1820,9150666051479267770541),(1821,8634058125027780444298),(1822,896308694488260742),(1823,13355924648408021327914),(1824,1103500670391722134),(1825,133605428207773),(1826,85222352937094),(1827,1049431082355728518),(1828,1067447680156934282),(1829,13651113095330339184727),(1830,88520417067036),(1831,9150675064173530349741),(1832,124806650757288),(1833,68915413320611904489603206),(1834,103367400738063698075312153),(1835,113643749955257346237980728),(1836,1094495120471548039),(1837,698140965169389598),(1838,8412710711340798935190),(1839,1012699632839927698219654668294),(1840,136903225057464),(1841,7674777890850203615367),(1842,79172420902942),(1843,698140964632444958),(1844,927798153926205470),(1845,127001244287006),(1846,8338838141910135947288),(1847,8412526040113959207050),(1848,126457662259239),(1849,2373289537630070148210128476233734),(1850,981870484633411611),(1851,1292596872448065586),(1852,38884340828268089574263395281212268558),(1853,28412708595820634847920142),(1854,708167594684214036332414230542),(1855,1630433370859986986),(1856,27505239328229385457360913),(1857,3948013091778749259793),(1858,1085495067438088337),(1859,8966144560948835467414),(1860,8966167083895043580058),(1861,1094495120404390089),(1862,11437373169657520111647),(1863,103365905481785),(1865,86441664356074460052430873),(1866,11437247068317056942099),(1868,14905496164052754554914),(1869,968367938397724810),(1870,8892389116999087325391),(1871,16711983320),(1872,11142887389281170882574),(1873,100949106390486919353589774),(1874,132506923434129),(1875,2892057),(1876,8744693534779314937998),(1877,86441664500191847218667537),(1879,3383424),(1880,222109000056931),(1881,911233885886500261489287757867),(1882,123617129618052973334986786),(1883,1612345848116297783),(1884,114363102445583),(1885,1040445877024596103),(1886,836873461561465615949014196242),(1887,1914089222441812010),(1888,1058466873409659027),(1889,8080624277619236724887),(1890,117570471193471488694116358),(1891,1062978718568915114),(1892,1085496716705767594),(1893,1085496717511073962),(1894,108202698242201285848326219),(1895,8966135553199758000274),(1896,117570471175457090184601610),(1897,8892393618399221735600),(1898,316941062064586814320378339350),(1899,66498816195042559985442843),(1901,12765570287405265018909),(1902,112443752355270242096021554),(1903,3408000),(1904,576493741612089370),(1905,3539072),(1906,36995687607346961306994354975636376364281185361926),(1907,136905506914492),(1908,960671695881713977011655163933),(1909,4722789871267766075421),(1910,72846193342493848220860592),(1911,132506722099345),(1912,1396182408629731369),(1913,767614100285683726121861111835),(1915,963817603216924691),(1916,106390195037557475152363593),(1917,1010267275124060900622499700743),(1918,262474119626695491017844785186),(1920,9187577554025263235241),(1921,8276139300913315486818514239914034),(1922,503637843795665278203456558679590902759458),(1923,60151907710435533764081425526848446475),(1924,963817601069408271),(1925,7342848844112235772631351244275771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253226,get4 s2253226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf4195c6790d65 0x60c4928b7b1452 0x24a42c98c51112e 0x1a3c319861a8b9b) (w 0x1ac436886690fce 0x1814309840500a6 0x3c1c43c47199c5e 0x37ec38c474b82ea)) (q (w 0x3644ea82a70da2 0x22dc48283091e12 0xa9a38cc3390e96 0xa9e45b89051dee) (w 0x1da63af8171067d 0x216636687150d8a 0x1d2c38c8311054e 0x24145c785cd125a))) (q (q (w 0x24ac19c88b7124e 0x1d14513881f15ce 0x193c41089850d7a 0xa5451f892c854f) (w 0xca4153825b04ca 0x289c40f8ae71256 0x1fac41089850d7a 0x88c11382211332)) (q (w 0x1b4c1748758854f 0x16340bf87c1025e 0x36b437a8ee50d9e 0x3c2406c829f04f2) (w 0x2a6c45b8927120a 0x261435e8a27103e 0x1b041658b8f1042 0x244c2ac8be88653)))) (q (q (q (w 0x225c0c1809f124a 0x9e419e829f10f2 0x19ac24145cd82d6 0x195432c817902e2) (w 0x1f043af858d067e 0x36b475a87150ed6 0xca476a8c650b9a 0x2a6c45b89270bee)) (q (w 0x2e3c35e8a27103e 0x4ba194c6c10596 0x195c3ac84fb1d7a 0x1bcc36682e9133e) (w 0xc36282790f1e 0x3c2406c89d50da2 0x22dc49389051336 0x1d14513881f1536))) (q (q (w 0x1b0441089850d7a 0x301c76b412f8596 0x21e41e98c51112e 0x24a413e833d0c06) (w 0x1d2c097831110b2 0x2e3c194892d0b22 0xce445b8927120a 0x1b0440f8ae71256)) (q (w 0x1b4a097c9310596 0x163432b87c10cda 0x2a6c6d68ee501ba 0x36b43678a93103e) (w 0x98c12e832d0536 0x24c4165812f04ca 0x8841138223054e 0x207c3868a9b022a))))) (q (q (q (q (w 0x241449986c1138e 0x236c47888b7124e 0x4560448231016e 0x38dc51e8f0b1259) (w 0x236c15f82cb1262 0x106c78589ce825f 0x19cc7008ee7125a 0x8c419c88f11c6e)) (q (w 0x224495811506b6 0xca63e08f02854f 0x1f8400c8ed10141 0x18f4759844f08b2) (w 0x1b4c11e82410542 0x99413183290dc6 0xc1c18682e50e66 0x22dc493890515a6))) (q (q (w 0x1d14513881f1536 0x1b0c4cc87eb0d7a 0xc8c0f8835e8b9b 0xab441c88970b36) (w 0x1b8e784829f054a 0x1bce45b89051cbd 0x18ec31c83b70ba9 0x2e122eac27904fa)) (q (w 0x1d2c2ea87150ed2 0x1f4c40383291dba 0x1b8c76a82e50de6 0x236c45b8927171e) (w 0xd6c49786870672 0x1fac35e8a271536 0x207c573812f1332 0x3744cd43299256)))) (q (q (q (w 0x16343e086d105ca 0x3c1417486550cae 0xca4132826304ba 0x24c42e682270446) (w 0x2a6c3a2812f054e 0x241440f86bd15ce 0x236c47888b7124e 0x1a1c4958231016e)) (q (w 0xd6c49786c30112 0x18743244089822a 0x4be2cd8896822b 0xa7a118c4bf1dd9) (w 0xf6450242a79392 0x2acc0328adc8653 0x1e6c28345cd8c22 0xa2c30745078e2e))) (q (q (w 0x119471446bd84fe 0x1bce13283308dc7 0x35ac77383cb180d 0x119c57c46f58e3a) (w 0x1a4c257866e8e2b 0x303c30d44af8d1e 0x176c233864a8e2f 0x1cce1e9843c8e33)) (q (w 0x381a3a5c3bf0b7d 0x1c54604475f8cfe 0x1da604f89d08e2b 0x180a3b5c3d915c9) (w 0x54c064479b99c2 0x20e603c81c4900f 0x16fa42cc8b105a5 0x177474248b186fe)))))) (q (q (q (q (q (w 0x1b2c37f8188916f 0x74c4e482a28313 0xd841b284da8dff 0x7e406f885891b7) (w 0x4a45c087f290b3 0x24a64e087f29227 0x20aa495c3851531 0xf3c02249c9811a)) (q (w 0x20dc2278844939f 0xf2c28c49f99bde 0x2816350869f097e 0x118c2f382b90c95) (w 0x28fe5f5888e8bcf 0x13342cd811d1099 0x2a5604f81d29527 0x1a82569c00d1cdd))) (q (q (w 0x3b1a18ec67f063a 0x15245a74ae58c46 0x134429548c5918a 0x26ec31e4b4f8f4a) (w 0x28961148a249377 0x26844e38b4f17ad 0x1e6429284d6969f 0x2ea64e389a117ae)) (q (w 0x37725f4ca6312a1 0x170c64e4beb92a2 0xdf42f589189813 0x113c6918ba4981f) (w 0x296e2648a5a989f 0x318e2a6854b0ee1 0x2d3a632c9c11b31 0x5e443b4b4f8306)))) (q (q (q (w 0xcb414f4c9d922a 0x348e2ec86a499c3 0x2496492812911b9 0x14b2693c25b0545) (w 0x207c36c8a430802 0x118c08a4db98a8e 0x37be03c81c09bbb 0x37f2714c03d018d)) (q (w 0x20526fec009001e 0x1c0ca4e5f85e2 0x60c46a4e6f800a 0x3a5e03d81bc9d23) (w 0x6f26f7c34d1bdd 0x6fa756c5530216 0x22d2759c1090696 0x258a45ac18d0316))) (q (q (w 0x17743254aa99552 0x22de15c88b69d7b 0xc32763c03102cd 0x1bc064473f8e7e) (w 0x2676165899c9dab 0x239a76bc03d02bd 0x112c77c4ed9974a 0x1dfc3c88c349dbb)) (q (w 0x18261148608986b 0x5826dec5431b79 0x962772c4bf098e 0xf1c6554eed846a) (w 0x3bd66fc81150c3a 0x34004800f0f75 0x144c08581629def 0x2400787b68a27))))) (q (q (q (q (w 0x11ec32c4ef9801a 0x61c3674eff8596 0x18cc1574f03830a 0x1d263a483169e0f) (w 0x1362784c4751441 0xcda6efc4d71bbe 0x2ee253fc65914fe 0x15244bc4bb984ca)) (q (w 0x9943d1864292f3 0x20c40e3852a8f47 0xf0c0b34f0b88f6 0x3c3e13f8ad29e1b) (w 0x7744394f1184a2 0x3c561148cdc9e27 0x1e9a78bc3471c9d 0x25e64bc81dd18ca))) (q (q (w 0x31964af835b12c5 0x23ec4508eab1085 0x27c0ee8e7c9e33 0x23cc48a889910f6) (w 0xd1c1a18e509e37 0x366278fc2b71e3b 0x3c726ccc54913fe 0x7844154f218bc2)) (q (w 0xd0c703482b83ba 0x39944514f238432 0x3b3e40a8ece9ccb 0x257a792c1e11069) (w 0xaf2793c8fd04ca 0x20b2794c2150432 0x2242415c82b161e 0x1d42587c8ef013e)))) (q (q (q (w 0x360447e475184ca 0x247c15688369b03 0x3cb60ee8b6e9e57 0x832797c5a91ba5) (w 0x3c6449d4f3187ee 0x23160ee88c49e33 0x2ea627b811b1751 0x3b3e0078e511d9d)) (q (w 0x3c00680091179 0x77c0ee884a9e67 0x21340f1886a9097 0x18746814f359096) (w 0x25364a68ef89e6f 0x3be642b85051245 0x3ce647e87691279 0x3cee4a081831201))) (q (q (w 0x2402799c9371e65 0x20fc6fe4f3d8a0a 0x35641428c249bfb 0x3d0604688349e7f) (w 0x253279ecf3d10a9 0x25f27a1c2b10576 0x16042c18ef9089e 0x7840f3884c92fb)) (q (w 0x20b40ef88289df3 0x24441d4ef99df2 0xab41504f45922a 0x3d1649e883b1e8a) (w 0x3d1e42b81e310ed 0x3d2643281e31109 0xd7a7a5c239045d 0x2faa7a6c1ef0562))))))) (q (q (q (q (q (q (w 0xfc455e4f4f8682 0xd141a08f329ea3 0x3d5640a8a3c9ea7 0x3d5e6e88dd717ad) (w 0x3c5a28ec4b10a39 0x18746e94f178432 0x3d6e5598e349eb3 0x113c4d14f5d957a)) (q (w 0xa4c1ae81c49ebf 0x1aa1aec34500ea 0xd147a64f61881e 0x283420886489e9b) (w 0x3d8e23182bb11a6 0x70a7b2cd1709d5 0xd74032834500ea 0x2d8c1e684ea8387))) (q (q (w 0x60c41a435d808e 0x74c0e7808d1076 0x3d9e1bb851e96c7 0x3d9261cc3451871) (w 0x33027b2c39f1b56 0x3b0c5064cc187ea 0x26cc27f8bc9182a 0xe7c6d58cb31a2e)) (q (w 0x3d9268bcd7d0b5a 0x11446fb4ec38b5a 0xe7c2754df78f5e 0x340048e529ecb) (w 0x2a2e4cc8a8a9ca7 0x27c58781831229 0x381a7b4c1d3039e 0xd1c6634d4d9a9a)))) (q (q (q (w 0x13b41df851e998f 0x17145454e0789d2 0x3db61cf89b89ed7 0xd1c3128aa7198d) (w 0x37ce6f988f2954f 0x1a127b7c3d106f9 0x6fa567cacf1c82 0x3dc61a48e4183de)) (q (w 0x202c22984550a39 0x266448489a1135e 0x138459b451d8b8a 0xa2c15e4b378066) (w 0x7b461c835e8517 0x21cc0b788f29ee7 0x3dd605680cc82df 0x2ad27bbc2a506bd))) (q (q (w 0x17144dd4ab58b8a 0x2dbc4bf887a9377 0x3dee0ff86109ef3 0x3bda4f1c9e3053d) (w 0x13dc4974ef790fe 0x2964496492f90ca 0x215427b88f094b3 0x3341e480469efb)) (q (w 0x3dac3db4f7f818e 0x319a7c0c78d0f7a 0x95c7234c67881e 0x39261488e489c8f) (w 0x3a62744c5a71d11 0xad47a14e9983ea 0x3a8e2b78ea29e87 0x3b6a215c56b0855))))) (q (q (q (q (w 0x159c7964edb8ac2 0x3c5e1ad8f169e5b 0x2e22553c219154d 0x1afc7074b898aca) (w 0x3b763608edc9c1f 0x393a55ac6bf1569 0x15844624e4f8432 0x1c5e2d08716918b)) (q (w 0x316a4f0cd5113c1 0x16ac74e45678ace 0x265e2b2899698b7 0x2a42102c2050ba9) (w 0x15cc6e845d583f2 0x15862b08d988ae7 0x377a548c5691e15 0x15bc61a4d998ad2))) (q (q (w 0x30d60778e5a8adf 0x3b725c4c6c11711 0x15ac71245658aca 0x15b62b68eaa8ad7) (w 0x1ffa627c6c3189d 0x354411845698ad2 0x15860ee85608463 0x11b23ffc4510859)) (q (w 0xa14569446d86e6 0x359e0bc8d66850b 0x28a43598d190dc9 0x130c72e46e5843a) (w 0x250455a893c9ba3 0x227a6efc9391076 0xab44214e259cd2 0x2dba72dc2651e4e)))) (q (q (q (w 0xd041af41d983b2 0x236e46d89049cd3 0x261e70789871321 0x363a478c4f511e1) (w 0x8466c4d8f89ea 0xdfc5ee4e9d8b62 0x3aae3bb838c97bb 0x1e741998bd11aa5)) (q (w 0x92c68b4edd8e9e 0x345e6598ac91d86 0x211a761c4950a71 0x311c1be4f0b855a) (w 0x2fce2778bf29f07 0x277438f8001045d 0x38ba000c1f90dd6 0x8e4000859d0b42))) (q (q (w 0xcd4151827905c2 0x284413289d51772 0x1c1c3858a0715ce 0x275c45040018306) (w 0x277615f8bb8845f 0x39442d488150cc1 0x24027c2ccc70d62 0x280c2b54f8791e2)) (q (w 0x280e0bc8549174a 0x3e265378e751131 0xd7a7bbc30f1eed 0x113c7514f8b856a) (w 0x3e3e0518e349f1b 0xdf235bc6130d6d 0x33aa7c8c393141e 0x7ac0af4ceb8146)))))) (q (q (q (q (q (w 0xf40064f93820a 0x3e5e24586629f2b 0x14ea7ccc1eb0375 0x2a8c0af4f9b8ab2) (w 0xfc0644aa382c6 0x26845f9852a9f3b 0x2f5c08989c70f4a 0x7e40fd865897e7)) (q (w 0x1a60348cd09f3f 0x2ae2464c8c906f9 0x2c5a668c20303fe 0x10ec1b883790822) (w 0x116c4644fa19352 0xebc2d94fa386ee 0x2ae41408f589f4b 0x3ea61e183a89f4f))) (q (q (w 0x2b3a769c6ad1da5 0x2ab421d4fab85fa 0x19c02f86c69f5b 0x3d407b86669f5f) (w 0x22842b588949f63 0x3c2623f8f089f67 0x3ed61f8872d1689 0x2ac455e83a30b2d)) (q (w 0x2c727dbc00507e2 0x2a260038a890946 0x86e2d2821b1e5d 0x1102797c6791f2d) (w 0x138c2a04f9780c6 0x3eee1f785389f73 0x3ef61bb841118c1 0x3efe2d385a90c89)))) (q (q (q (w 0x34442c382031591 0x3eec5ad4d11873e 0x22fe45f87de9f77 0x3442097ca93025d) (w 0x2a4e4da8a0d07ea 0xf4453380270465 0x234a533c5db0b7e 0x16fa7e0ca0d081e)) (q (w 0x5d43624fc3805a 0x123c5ad4fc582e2 0x141fe4fc786ee 0x33c14480829f93) (w 0x2b844b542898192 0x320e2ec8c829f97 0x43a7e6c3bd09c9 0xd9c5b9410f81da))) (q (q (w 0xbc01584ea96e7 0x22545ab88a09f9f 0x60c2954fd19132 0x60c5f94fd3816e) (w 0x2454741883697e7 0x376a741c895123a 0x33a44a48f3304ca 0x34a26edc2b7054a)) (q (w 0x2db42944d298b4a 0xf6413286f30c0a 0x2dc3ea879d0e9e 0x2446fb85828e9f) (w 0x2d5a3eac0b708a2 0x1ca41514b6d88e2 0x21ba394c0b70452 0xaec741486f882a))))) (q (q (q (q (w 0x106c58b4df7854a 0x1af44374e83882a 0x9943944fd5881e 0x3e0a7ebc8dd013e) (w 0x3f4c7e84a6394c6 0x3f6624c82d69f07 0x225442b81df12f9 0xe241ea497d816e)) (q (w 0x257c79383289fb7 0x3c44f34329816e 0x2ca674f8b289fbb 0x162436d89dd0cc1) (w 0xf642b587a30f4e 0x4644cb47a38306 0xc6c7ec49dd83be 0x3f66350865f0cc2))) (q (q (w 0x3f7e44a8af11fa5 0x30044504fe1816e 0x2454227893c9803 0x21940ef88a29fc7) (w 0x3f9605b89a11036 0x2dc5ab8d531105 0x3f9e05b881f1486 0x27327f4c39914cd)) (q (w 0x37c44d0439b8736 0x169c01a4feb816e 0x22122d3c5a5042e 0x13940bc837f12e2) (w 0x290c3c284710ad6 0xf6440f89c71fce 0x3b6c43b4971816e 0x3efc6034fed922a)))) (q (q (q (w 0x3c43334fe99fd2 0x16547f7c4e90f8a 0x3e0c2388ff194c6 0x3fce05b881f1486) (w 0x300605b8fd31801 0x156c2ae85431fe5 0x30065788c009fe7 0x225458080dd16dd)) (q (w 0x3fd605b891710ee 0x15ac2138e7d1141 0x36e41da84a71fea 0x3e0c29685830b02) (w 0x271c521870d13f6 0x109e05b8a6f103e 0x3fd6082813102c1 0x164c20d8c290abd))) (q (q (w 0xdc466d4ff798aa 0x2fce05b8bf299b7 0x3fe644a844f1145 0x2e8474184b90abd) (w 0x2e0c30c863c9ff7 0x113c40d85c509f6 0x21d444288810aca 0x354c7f6888910fa)) (q (w 0x271c3d787eb0f4a 0x1c3a2b2c0b71332 0x2dc4a08f1b0d82 0x186432784268c33) (w 0x248c3d18c64884f 0xd7a387c6c11492 0x279c16b87a38686 0x21bc2af8f2f091a)))))))) (q (q (q (q (q (q (q (w 0x75c4158f350576 0x133430c870f084e 0x25024ccc62f0a86 0xcda387c6c10e1e) (w 0x4c416b4ffd9412 0x27da7ffc4e90cc6 0x2bf43308f1d007a 0x126425c82d70222)) (q (w 0x75c4158f351ffe 0x29b42a184cd084e 0x1652213c9991e46 0xdcc1b8865f14c6) (w 0x8cc0f68e1693ef 0x277c1ed8031026a 0x298e1a485951fd2 0x245449d8fd71271))) (q (q (w 0x3f444e387a51f06 0x298c60c8f83816e 0x11c42a1862f0e1e 0x16a460389f70932) (w 0x298e21383490d62 0x298c2138a6d1fe5 0x3f4470f893a9fa3 0x29b416b86610b12)) (q (w 0x27dc24c8a631e46 0x1ac42d48613180e 0x109e05b84270692 0x25524fbc6c11245) (w 0xadc1598a638d82 0x3ccc4bc89489c3f 0xacc6748dcf1dee 0x340c43782bb1bee)))) (q (q (q (w 0xdf46558b171bef 0x1aac35386790b56 0x3f4666d84270cf6 0x2bc605b8af11fd9) (w 0x21dc44a81dd1ead 0x3cb44414fd7816e 0x271c4b8870d1142 0x18645368fd7016e)) (q (w 0x3f9a30cc4e90226 0x7745d2497194da 0x25c443d893d1132 0x11c45788eaf0f5e) (w 0x3f442a18a6d0c32 0x25c63608aa88c33 0x3f4c554c6c11281 0x25c415187251486))) (q (q (w 0x27dc526809f0452 0x30647c18a4914c2 0x2dc7ef891495e3 0x2dc5368c009fa3) (w 0xe644e68a5c9803 0x24f440d8df11f06 0x2bc45368fd11802 0x150c7f884710cb6)) (q (w 0x1864603855d0cf2 0x1932213c4270b56 0x34cc7fd46198566 0x273630e8c5519b6) (w 0x3144275803114b9 0x1592578c5930732 0x27147a2456594da 0x7744ff49c59bbe))))) (q (q (q (q (w 0x24f422788991e36 0xffc2b2891510f6 0x2e8423884b90abe 0x273466d8ff714da) (w 0x2dc21385f70a86 0x317c62c837c8acb 0x3e124e6c61d1a52 0x27fe10e82170b56)) (q (w 0x229c4518bad113d 0x247c5d6891a9803 0x60c0ea809f1246 0x20843868b0b1802) (w 0x2eb2600c0b7138e 0x24e404f844f0f02 0x24544a0893d1132 0x44c1bf85891802))) (q (q (w 0x29b427484e51fde 0x27fc1be8af1139a 0x15942ae855b0692 0x16ca3c0c0b7084e) (w 0x171411484fb1fb6 0x227c44781851036 0x229c44d888b1146 0x2c2c7e985290a56)) (q (w 0x3f844e388210f4a 0x2e0a5d6c0b714da 0x1ac43e186130fd6 0x30062c4865b0b62) (w 0x315616b89e70fed 0x315433086a718bd 0x27140f6803f1802 0x277411485c510b6)))) (q (q (q (w 0x24f444c88dd1272 0x12645d689151282 0xeb4578878108e2 0xd244e689ff06fa) (w 0x150c2b2855d0ab6 0x37dc2af4427884e 0x159633c86a70cf6 0x1aac2b28cab162d)) (q (w 0xcca2b2ccdb0d4e 0x12e4272478194de 0x106c2ef85b706fa 0x3c746638e010b2a) (w 0x2d247ec831b1ca2 0x19cc38e8e9f0d3a 0x3fdc7414427884e 0x99454749c599b6))) (q (q (w 0x2eb66948cf6951f 0x1862600c2b30c91 0x15944cc46198c52 0x109c25f855f06f2) (w 0x266640d88848acb 0x3ecc62ac1dd10ee 0x207c4d08a4314de 0x150c2b28a6d016e)) (q (w 0x3be22b2c42709de 0x13bc2a189a11842 0x12fc28f83cb1312 0x376c326481f816e) (w 0x77c04f86a70cf6 0x27dc4348a490e1e 0xf2c30c881f0d82 0x12fc2a1851f1312)))))) (q (q (q (q (q (w 0x15744c6862f084e 0x109c2b28349146a 0x27ec7f2897c8a3f 0x193605b8a6d138e) (w 0xd2451a898d0a3e 0x13bc2a185650aba 0x31547fc451f884e 0x271c4d089fb0afa)) (q (w 0xde44e280b714da 0x12fc27785430abe 0x19321bcc51f084e 0xd245d689ff131a) (w 0x150c28f83790aba 0x22621bcc42709de 0x13bc2a189a103ba 0xde443d89410d82))) (q (q (w 0x226228fc0b7084e 0x25043608feb03be 0x147c2ae898d10b6 0xde421389370a86) (w 0x1d3c64e833486f3 0x9943dc87af0db6 0x1e045e8852a8a3f 0x1e743dc86db14de)) (q (w 0x16022b2c0b70f5e 0x2dc48e8f470a3e 0x1c3e0bc8edc8c9b 0x2dc3d7851f1106) (w 0x15f42278f488a3f 0x193605b864d0b02 0x247c44281790651 0xca628f864d0d86)))) (q (q (q (w 0xca228fcf010b29 0x1444277854306b6 0x19cc25f8afd0672 0x24f2194c42706f2) (w 0xca448a835b1036 0xde421384ef0a86 0x19361a48a348653 0x1434194874f980e)) (q (w 0x21da194c42706f2 0x1e7605b8c9d1dba 0x1e744cc80b70e1d 0x290c5808fd28e1f) (w 0x69c07e87070202 0x22144328f390896 0x1b0c7fc891f1296 0x3cd453785810afe))) (q (q (w 0x193c38787010f5e 0x13bc266835b016e 0x40619c85110ce6 0x3fc1c48fc5034d) (w 0x1f8c3bc87131876 0x313c13d896d0fc2 0x1dfc3f885c31706 0x1ebc3d98d6b0e06)) (q (w 0x2e9411b83210f72 0xd0c49e8f33089e 0x24e40f1835b198e 0x22ec48a885b10f6) (w 0xce40808907126a 0x3fdc2af8afd07fe 0x144433984bf0a86 0xca42fb842706f2))))) (q (q (q (q (w 0x34a46034101816e 0x143419481010aba 0x20ca080c42706f2 0x315a194c8410452) (w 0x12fc5d043798266 0x8a447344278972 0x2db432f470192b2 0x25e2387c8fb0b2a)) (q (w 0x23cc4778891161e 0x1e76080887311f6 0x207e42a81df1121 0x3fc4277898d1342) (w 0x23ec47b8b5708e2 0x156c05b89010d82 0x23cc2a1879d0aba 0x1c3a49bc10111de))) (q (q (w 0x15746038c7f1a0e 0xd6c47e86c30f3a 0x23dc2a189370ce6 0x1c3e08088ef11e6) (w 0x113c4488b0f0ac1 0x109c2af89c511fa 0x1b0447788f311ee 0x3fdc4398cdb1202)) (q (w 0x2bc2213c70f0202 0x44c5e645619c62 0x2dc2278997174a 0x24de0a681ba8f3b) (w 0x34406389df00be 0x1bc35d82a506be 0x20d401f8ff5115e 0x143c1cd879d03c2)))) (q (q (q (w 0x2c3c4ee885503da 0x23e411485c51122 0x273447e844f0ac2 0x1c3c46a88ef0a86) (w 0x156c2ae89010d82 0xd2408088f7180e 0x3fc0d34427884e 0x1f8c362871302ee)) (q (w 0x9ec4b6822d0fc2 0x170c6278b6b0b62 0x3f411b83211ad6 0x3c740f187030f86) (w 0xffc3dc87af0672 0x31fc2be8afd10aa 0x2ca427784bf0a22 0x23dc2a18cdb10e6))) (q (q (w 0x23b447a88f3115a 0x1b0c47c85890ce6 0x2dc1ad88fd089e 0x1bd418d8f8481fb) (w 0x3f46038349168e 0x109c33981731c6e 0x23bc46a870f0bee 0x1f1a07ec10111ee)) (q (w 0x388c45040ff816e 0x5de7288f548203 0x74a0d3c0b7039d 0x2dc26a41cf816e) (w 0x8b605b858483a7 0x742213c0b70b01 0x2dc0ea41d1816e 0x135605b852c83ab))))))) (q (q (q (q (q (q (w 0x14a2295c0b70a55 0x2dc2c14529816e 0x158605b857e8a5b 0x13622bec0b70af9) (w 0x2dc26d44d9816e 0x135e05b84d689b7 0x10b2297c0b70a5d 0x2dc217442d816e)) (q (w 0x10c605b8430885f 0x29922bfc0b714d5 0x2dc4d04581816e 0x161605b8b388b07) (w 0x2e42381c0b716dd 0x2dc5c9470f816e 0x1f1e05b899e8f3b 0x271a410c0b71041))) (q (q (w 0x2dc411494b816e 0x25e605b8c029047 0x2e3a4bec0b71861 0x2dc6194989816e) (w 0x266605b8bd6932f 0x31d24cfc0b7185d 0x2dc1c749a1816e 0x268e05b89a2871f)) (q (w 0x354a4e2c0b71b3d 0x2dc22649c7816e 0x273605b8c92889b 0x263a406c0b71019) (w 0x2dc36c498f816e 0x26be05b89ae8db3 0x2cca4eec0b71949 0x2dc73d49ff816e)))) (q (q (q (w 0x29ae05b8e7c94cb 0x3a4a578c0b71bfd 0x2dc4844b01816e 0x1d8e05b87629213) (w 0x2bda599c0b71cf1 0x2dc7754af7816e 0x2d1e05b8da49673 0x28925a7c0b7169d)) (q (w 0x2dc6dc4a25816e 0x2dbe05b8d4496db 0x2d725c7c0b71751 0x2dc4ce4b5d816e) (w 0x147605b851c933b 0x278a5c8c0b71e31 0x2dc7b549e3816e 0x1bfe05b86fe9727))) (q (q (w 0x3e023ffc0b70ffd 0x2dc7bc4ba9816e 0x2d8e05b8b62975b 0x2a2a0ecc0b703b1) (w 0x2dc7ab4a8b816e 0x2f4605b8f68979b 0x3d7a46dc0b711b5 0x2dc4dd4bd7816e)) (q (w 0x2e2e05b8b8a9377 0x259205bc0b71529 0x1a0254ac6c306b6 0x2e7c3e646818636) (w 0x30be3cc84d89807 0x4be2cd812f111d 0x1cfa578caf111a9 0x1af43244c318452))))) (q (q (q (q (w 0x286c26d4c338c42 0x69c4bf8ae89877 0x313e1e9852895d3 0x73a62ac08f039d) (w 0xf9c5064c59811a 0x31d67e78d1098bf 0x6f25eecbdd085d 0x31b42974c9380de)) (q (w 0x13f42818770993b 0x22c6458842e89fb 0x73a652c0a30881 0x10441be4cdb97ba) (w 0x24fc55d8ccd0912 0x73c4e8816b0226 0x18ea683c95103a2 0x1ebc3f5852d0816))) (q (q (w 0x27c217440b88a6 0x111c2a3852c9a53 0x17c66d885f09a67 0x73a6a2c16d03a1) (w 0x8b2153c08d054e 0x28826a9c7050f5e 0xa726cfc4a901c2 0x3545104da58476)) (q (w 0x125c5b840d58966 0x36c6520852c8967 0x13d44a589fb0af9 0x2bb45f54db98d82) (w 0x2bb61a28341035e 0x16cc18b823f168d 0x2de41c6899104ca 0xdb41b584a70956)))) (q (q (q (w 0x1d343ba878b090a 0xb043f286c90006 0x8a4186830b0592 0x2644908b0d12b6) (w 0x26ac0ea84d5013e 0x1c343d287451016 0x3b8c7578823099a 0x23a451180ff1296)) (q (w 0x229408988cd1222 0x2faa1b5c6c302d6 0x4240638f4d056a 0x7121b6c14b029a) (w 0x2fac1b583410a86 0xac415d82b512ca 0x3dca1b5c86706da 0xdac063803d02a2))) (q (q (w 0x63403388ff127e 0x14024806f00be 0xdae423886712a2 0x5a4242c31917d5) (w 0x7144b982b1056a 0x25441b680c9018e 0x16fc4c3895a96f3 0xbfc3348c110c26)) (q (w 0x25a42778d4f05b6 0x2fac18c83a702d2 0xa9415d82b512ca 0x6c403d807915da) (w 0x12120d8c8870352 0x6c41af8485863e 0xcc5768b7900f2 0x1eb40158031004a)))))) (q (q (q (q (q (w 0x211c43380ef06d6 0x121461541b1910e 0x24824c3c07906d7 0xdf41df844117b6) (w 0x1fdc72084ef097e 0x25945f581090682 0xaec15a80c1017e 0x1ec2428987054a)) (q (w 0x261e443895100f2 0xd045f582b51c51 0x261c1b681bb068a 0x25cc0b4436d910e) (w 0x4246964987837a 0xdac05d82b517d6 0xd1449b8f4c86d7 0x6c41b6836b00f2))) (q (q (w 0x7744338847110e 0x75c45281df03c2 0x277c6dc89308363 0x344222841506fa) (w 0x150c263815712d2 0x3d340e081bb0646 0x25441588079068a 0x105615a8c2a86d7)) (q (w 0xdac242810917d6 0x6ec01e8f4e926f 0xdac242893702be 0x2bb67c58bea926f) (w 0x6ce24281090366 0xf405f8e6917d5 0x121449b81b302be 0x211c44381b386d6)))) (q (q (q (w 0x75c45281e103ba 0x2fc0af436b8362 0x24de0d781a906be 0x38341c282291349) (w 0x24842df84f512b6 0x294017802d1262 0x17c27f87ad1f9e 0x4140ad80c701a2)) (q (w 0x25a44b2830f02ae 0x5844b980d0805f 0x34b601f8c0696f3 0x353e4a881c516f2) (w 0x42c01786e301a1 0x25a43608d4f02ae 0x1e41a28f4d0646 0x23a44a882130562))) (q (q (w 0x6ac76b8bea805f 0x7120d5c4850682 0x2fac084815f1a5a 0x24dc0d5835f056a) (w 0x211c443802f090a 0x75c4a881e103ba 0xbe452836b0362 0xbc43381df1149)) (q (w 0x6ae06081c4805f 0x3b8a0d8c16b03a9 0x24de0ea836b9382 0x3b52696c4170c1d) (w 0x5640684d4f8146 0x11a0acc07b037a 0x9944c44047879a 0x136400e8d9e9bb7))))) (q (q (q (q (w 0x46c0bf81cf09ae 0x2904217411b96a6 0x121a5a9c44f045a 0x377e26c84db09e2) (w 0x37de452870311fd 0x24c46fb812911d1 0x221c01784410726 0x211c23080850ab2)) (q (w 0x254451488a5011a 0xf141df8b449bef 0x388e3618b8e9bff 0x25a24bbc2ad12ed) (w 0x110a54ac6c1152a 0x11ec07f47ed8fda 0xb2c0b689129c53 0x39a623d852e9227))) (q (q (w 0x1a8473cc2f30d65 0x9344534e7b8cfe 0x1e7e3cf852e849b 0xfe265ec9ab1979) (w 0x27040e84e7d881e 0x1747244e838f0e 0x266a749c43f0196 0x1a5c3584ed5943e)) (q (w 0x372c7e48cb48d2f 0x38fa65ac9a918fe 0xb2c3fc4edd84ca 0x27f415147f98452) (w 0x9f413b833493fb 0x9f6165830c84ef 0x2bfa775ca150d39 0x3a0c2164aff86fe)))) (q (q (q (w 0x3c662ec8bb09d07 0x74264bc629192d 0x289446a4f1b811a 0xcd2750cea111f2) (w 0x319c07d4a099412 0x2ba447940fb8a62 0x18746554ae9975a 0x182c2068bc69e73)) (q (w 0x3f5414086b4978f 0x14b27a2c6291572 0x41c0b44f478a86 0x3d3e3f888229e93) (w 0x136a7aac3830b5d 0x368c76f4f578f32 0x7dc0fd86049b47 0x3da604f81d49ebf))) (q (q (w 0x208a7b5c4630c91 0xf643ff4b2b9656 0x6a401581608fff 0x3de601b80d1019e) (w 0x119603d846501a1 0x228c44c8a031141 0x280e43588951122 0x208a7c0c5b70d39)) (q (w 0xa641854f8395be 0x1c746428a049f0b 0x3f1601682349f17 0x366a6b7c64f1add) (w 0x26f421f844107ce 0x3f2622c852c9b37 0x8b2583c461160d 0x152426a4fd1889e))))))))) (q (q (q (q (q (q (q (q (w 0x1d7e10c875e9fab 0x11027ebc7851295 0x2caa68dc5bd1a36 0x3dc24f4b2b87b2) (w 0x36827ecc4b90a66 0x4a440b899b0d16 0x29f43ca87a70e8a 0x223a3d0c47b0f42)) (q (w 0x126c5f047a79ada 0x2f86396854107b6 0x29c33184c51379 0x14cc52e820301ea) (w 0x10ec22185a717c2 0xf6c6398ca28a67 0x110c5f08533005a 0x208a299c5a70876))) (q (q (w 0x396c6c04be19422 0x2f846b6c2a10546 0x8cc12386a314da 0x117c1e383db0442) (w 0x356439685410cb6 0x28c02f8a5d12e6 0x169c299800500c2 0x91e22180850876)) (q (w 0x374253804f1441 0x1e945b689c70c86 0x252c38681d10032 0x160c1da816d1332) (w 0x10041f043b58db2 0x13c427987708a67 0x209e7eb88268b4f 0x20c25f0ccf31999)))) (q (q (q (w 0x396e27b822d145a 0x252a7eac1791fa9 0x3f6e1c28c2f985e 0x14ea7efcb6703a5) (w 0x18127f0c5391c36 0x249444c4f839f06 0x15c27f2c7f509b2 0x3f9e47488a5005e)) (q (w 0x3fa649e818311f9 0x393a5cfcb9f1dc5 0xb2c4c44e4f8c9e 0x3fb6238852e9fd7) (w 0x32764bf81831939 0x32c06681f11c8d 0x17415d8e859d0a 0x3fc622083a1087e))) (q (q (w 0x7bc2468e47019d 0x1044148808306fa 0xaec3258f6b1d0a 0xe8421f89510f5a) (w 0x391e7f884410726 0x221c361854917e5 0x2d1a742c02f03de 0x3a1406682a50d86)) (q (w 0x99447488a50452 0xfcc02e8961127e 0x23fc2cb843f19a6 0x2594220839f12b6) (w 0xd540674cd39c8e 0x12343528d3d1ac6 0x360a69ec37d18fe 0x24fc7428c9d0a22))))) (q (q (q (q (w 0x170c69e83e70826 0x270452885b312d2 0x20847718a431616 0xdfc1e989511dbe) (w 0xe8466987ad11fe 0x25944748229114a 0xbc21f83931c8e 0x1b0c220839f12b6)) (q (w 0x28921d0ce4712ca 0x23a4452808d055a 0x256c1d088470d86 0x31a264ec441073e) (w 0x5ec26d86d1094e 0x33f409480990126 0x22947f387f31032 0x3b8c3ca89c111d2))) (q (q (w 0xbc46689111042 0x24c4220837f11fe 0x13d44b44c69993a 0xf140654c9d86b6) (w 0x1832669c37d0082 0x1ad2140c6b50502 0x2d3c4984cfd8522 0x2fce452802f17e6)) (q (w 0x74269ec36b13a1 0x341c35a436b86d6 0x1bcc443833918e6 0xc1449f816d18a2) (w 0xa8c3b481d10442 0x270436d895b1262 0x3b8c3948129144e 0x27c01789510ae6)))) (q (q (q (w 0x17dc2c88265114a 0x3c32683c8e9152a 0x7b4275837d090a 0x263424485591932) (w 0x5b459f8abb110e 0x1da40e8893f02d6 0x4a44e088671262 0x15cc77181130232)) (q (w 0x23a40178951152a 0x341c4b088a5013e 0x258620b8cc4890b 0xd5c35a86b31cc2) (w 0x25843594abb86a6 0x59c43349618d6a 0x3cb458082570226 0xd0c352888717d6))) (q (q (w 0x22941a78349068e 0x3c2c31d4cc591d2 0x1ad44b0861308c2 0x150c2778abb198a) (w 0x254422286d9045a 0x1ebc2428921005e 0x3b8c4e08eaf0fd6 0x4647c24961952a)) (q (w 0x1a94433830f13ca 0x18dc31d85c31912 0x2aee54a88e9114a 0x2fac4f280851d51) (w 0x2fae191832110ce 0x2fac1af8ce50d49 0x229455d8459108e 0x2fae3098a9511d2)))))) (q (q (q (q (q (w 0x24c443384530235 0x31fc28a89a30b06 0x23344a7891109de 0x2704452802f12a2) (w 0xdc44a587991dc6 0x2c04443411b875a 0x211c0f881ef10ce 0x19fc55d8beb08b2)) (q (w 0x229435a86b30c26 0xd4c6624abb91d2 0x332c0e84abb9576 0x5b4631811f024a) (w 0x18ac5764beb9e5a 0x1acc1be867f0d32 0xd240f78b050d6a 0x211c22a8beb110e))) (q (q (w 0x46c2c289a30b06 0x253c4888abb09de 0x22940178951119a 0x3abc3f587af11d2) (w 0x2a5477187451382 0x5b4443411b92c2 0x24fc6fb855903a2 0x2294017854317e6)) (q (w 0x14741d8838c92c3 0x38343bb82290b66 0x24c40986d112b6 0x4a40e88931010a) (w 0x5b4089811f024a 0x23344a789111e5a 0x2484452802f12a2 0x20845858ee31382)))) (q (q (q (w 0x277c37348cd92d2 0x44c4988c69159e 0x229401789990fe6 0x221c1a486b30d6a) (w 0x2584474811b119a 0x2a544b28ee31382 0x1b9e47f84851242 0x1b9c0b5836d0365)) (q (w 0x2294042808d108e 0x19a43ac886703da 0x3abc40583490d66 0x46c466888712d2) (w 0x248477189c112c2 0x23a42428a9512ca 0x3eac0df41b391fe 0x3f9c089816b1262))) (q (q (w 0x7b40d9857f03a2 0x1acc334875910ce 0x25a446688870692 0x229401789610236) (w 0x23fc242892111d2 0x3b8c4e08eaf1016 0x206208dca9512ca 0x1104498837f193a)) (q (w 0x23442384630742 0x248447488a5010a 0x46c54a88ff090a 0x26344da87ac8367) (w 0x2ab45f083e707e6 0x24c42198489092e 0x44c08c812910ce 0x5b449f88870afe))))) (q (q (q (q (w 0xbc4a8816b0306 0x6cc1b5862f114a 0x12144908a950236 0x23fc452802f11d2) (w 0x46e02b8082805f 0x17320d9c0cf01a2 0x4645c5436d87e2 0x10ce04f8bde8743)) (q (w 0x27a2242c1eb1c25 0x25d22e6c11504a2 0xdc41cd46e787e2 0x1eb612d8a648737) (w 0x5a2423c08d13c5 0xf345884867807e 0x2a2443c15f02c6 0x6aa452c6e3155a))) (q (q (w 0x2c8c35240c5818a 0x10c20d5c69f0cfa 0x2342c048cd813e 0x23fe28884ea91d3) (w 0x15c2488c1f101a1 0x8c2490c1291876 0x1b0c451423192e6 0x227c0ef88609263)) (q (w 0x160c65f84d6927f 0x2d824a8c8210f2a 0x103469644138826 0x258625d84a292b7) (w 0x1a824b2c25701cd 0x16424f1cd0f12c2 0x2a565648b0d07ea 0x2aee00280711efd)))) (q (q (q (w 0x13624fbc35b13ed 0x3eba576c4f7023a 0x10342204b23800a 0x19cc6a6440d8886) (w 0x2f86361891e96c3 0x21225f5cdb7014d 0x5b44234bf38d82 0x31a62aa8cb8908f)) (q (w 0x264264ec5551a31 0x13d42134cbf89ea 0xdcc2448da8998b 0x33962aa8dd09997) (w 0x198a142c5a90509 0xbe22d4c679091e 0xc7c1af4d07994a 0x3f22696c1f1056a))) (q (q (w 0x1b0c7e84d638d86 0x37de20d8fbc9ba3 0x102a527ca4f1f75 0x3544118440b8d86) (w 0x2aee1098aba8463 0x2c5a1bdc37b1995 0x28d46554b179f7e 0xd76129835c9957)) (q (w 0x341a665c1eb1ef1 0x77c5c74d07800a 0x26ee35f89ba971f 0x367a706c6270d69) (w 0x7ac0ac4d9f86ca 0x334e10b8cd282b3 0x3c22709c4cd1fc9 0xdd41cd4e4786ca))))))) (q (q (q (q (q (q (w 0xe6e35f8b9286eb 0x2f5a35fc6c316a5 0x77c7114b538d86 0xc7c18c80089727) (w 0x1acc20d8e0097af 0x3a164de8be49c47 0xe7c0028f6d0b0d 0x161e57a8ac91b6e)) (q (w 0x3aa64ba8d1f087d 0x3c2630187d70545 0x294269fc3431a7d 0x229c451889f1c4a) (w 0x17c55d4f0b912e 0x17c031872c9577 0x3c367ee86628e5b 0x19127b6cad51029))) (q (q (w 0x187c5e386491e22 0x23725e3cbe71b26 0x712788c85b0232 0x6460ca819100b2) (w 0x5940b181f10089 0x3de618a87c682cb 0x225448a818311dd 0x39d45048a6a9eff)) (q (w 0x29ac0b781d09413 0x3e1602f819494d7 0x3eae0f084510db1 0x229a7d7c2df10b1) (w 0xed272bc89f1cae 0x29bc5b743b58a92 0x20b418a898e9f77 0x223c453884d1146)))) (q (q (q (w 0xef4234498f913e 0x191c32586270dc6 0x3b9c1478bb488d3 0x350e6a1842c851f) (w 0x3b7402d4fbd8bfe 0x16e44a88991122 0x3e4a6a9cd5303a1 0x26347fa4edd8262)) (q (w 0x192412886449f27 0x3f467eb8bde9f93 0x3f96451809f123d 0x39e20c8c191037d) (w 0xe140e94e7985ee 0x14f46df85409fcf 0xe3c38d87ce9b7f 0x182c14286109fe3))) (q (q (w 0xc3450b84da850b 0x238c094889e942f 0x183c3118c7e9fe7 0x14f425b806518c2) (w 0x183a7fac3f70a72 0xfb431186b51892 0x3222624c5551fea 0x339c35e4ff5990a)) (q (w 0x12fc4b98d468d7b 0x238c08e88609a8f 0x31327fbcfe709ae 0x28b40e94c4d87ee) (w 0x3fee22788fc945b 0x1b7407782030ccd 0x2e541fb84e90a76 0x26827ffcec3092a))))) (q (q (q (q (w 0x40064b7840306c6 0x74c40b8e031fe5 0x380e0e98e2509ae 0x399e5ca8e6709d1) (w 0xe4c5568f9719e5 0x301c706837c99e7 0x13d472c80889c1b 0xdc6564f9789de)) (q (w 0x400e07882da9fe7 0x136a802c31906bd 0x401e23d89c70f26 0x582804c3d90859) (w 0x5ba17ac16705ea 0x46c067416f9cea 0xad402081b28237 0x39d63398b488367))) (q (q (w 0x3af2805c26516dd 0xdfc694500d856e 0x1f245618da0a01f 0x2372808ca9b140e) (w 0x17f477f4e919d22 0x290c54d83370a5e 0x2ba423d8707140e 0x220c435887b02de)) (q (w 0x34422fec8730596 0x26d4506844100c6 0x16be74e85aea027 0x11ec4188793138d) (w 0x271e00389d28f27 0x17fa4e9c1231d29 0x16c2200c4010812 0xa02120c2410476)))) (q (q (q (w 0xbcc0bb42818c4a 0x3b9c38e8e751d3e 0x10262c98fb085e7 0x3a56245850b09d1) (w 0x23e2195c55b0655 0x239274ec8fb0b16 0x13d44d14e059c0a 0x405613289c29d3f)) (q (w 0xdf280bcc9d19ed 0x35280cccb71bfe 0x1e14218501b8772 0x9ae390826aa03b) (w 0xbca390c49517f1 0x2ffc5f3501f851e 0xe245104be78c3a 0x120423b8e3f00a2))) (q (q (w 0x15ac2188401075e 0xf648048b570b16 0x1e944118adf0f06 0x134c18543899296) (w 0x163c3e08eb51516 0x1d1441189ab0b62 0x19cc7c544019dc6 0x273e12b89ce9443)) (q (w 0x1e8623d87a11fa5 0x2d5e6b88e3106f9 0x268a5ffcf3913d1 0x26c20f3c45103ce) (w 0x342c2478ca318e6 0x12ec50e4d7186e6 0x3e2e0c1852e9e73 0x3d3c31e502188f6)))))) (q (q (q (q (q (w 0x253c72589269e9f 0x16762d1859d126a 0x249e422808d1145 0x25044348e55114d) (w 0x388a499c93312d2 0xfa455e494f8ce6 0x1cee015873a92d3 0x3f22711caad1f41)) (q (w 0x392e10b8599155a 0x39561fa80690c1d 0x3f2607980ef1605 0x1aa632c6c118c9) (w 0x2dd41f5807300d2 0x21449040698146 0x9546be407386fe 0x95c2fa49218b76))) (q (q (w 0x3c847134b75879e 0x340435586629c4f 0x338c0188d5a9e43 0xdf2811cac915ea) (w 0x38c46735025881a 0xe7c21d90131f82 0x25cc53a4e3181fa 0x29d607e8e31155a)) (q (w 0x19d42748f0d0d41 0x30cc1364f0d8916 0x30ce22d8ec907d2 0x34025d0cfcd1741) (w 0x19cc5d986610932 0x3f3608c897e9f83 0x161a7e0cfc11dcd 0x36ac81250279b56)))) (q (q (q (w 0x2f242458dab873e 0x3e067c084e4a04b 0x40a61a08345001d 0x4644ee83151701) (w 0xab451c8d6293bb 0x89c04582a29473 0x2e0615d8ddc8117 0x1e6a6eec36d1ea1)) (q (w 0x1e6e411857f15be 0x2da7a8c66919f1 0x31c45ef502b8232 0x374297502d8a86) (w 0x252c3d2817d1332 0x40be09486fe81bb 0xf4c2a18db10859 0x14e26d8c5410a76))) (q (q (w 0x1c141e987af1e8e 0x36c40b581d11d06 0x3a0e18a830a9b63 0x19627a3c18303a9) (w 0x1b143b282c708f2 0x186c38b87e10fc6 0x7413d823f0c66 0xa8c5a383b3009e)) (q (w 0x26ac7718a2719ba 0x101476f8a9b1046 0x33ca163c58b1f06 0x12e4331447986e6) (w 0xe7c809461b898a 0x10ae7eb842a8c67 0x315238bc8051985 0xba3f0c08f17ba))))) (q (q (q (q (w 0x134429547e39bce 0xe1c2174bdd8aee 0x15dc29483d5013a 0xf56279857b09e2) (w 0x33ce2a285471465 0xf5426d80d917b9 0x15f21eac3851fce 0xba5eec547088e)) (q (w 0x1ec6c14de7929e 0xba6c1c45d081a 0x15644f54fd782e6 0x40c6037818d13d7) (w 0x155c2a98c7f1f95 0x16543038c8ca067 0x40d62ac8c8b14a6 0x219404f86c31fa1))) (q (q (w 0x218c1f88ab910ae 0x184c13786690ff6 0x15641a486b50d66 0xf4c81a802f0b2e) (w 0x2184426885510a6 0x9942c58a7e84df 0x165c1658abd10c6 0x3b0c238816b005e)) (q (w 0x218442a85390a7a 0x3f464f6802e94ff 0x214c137855914fd 0x3fac017426fa062) (w 0xf4c29e8ec302d6 0x29fe4118adf0c06 0x1b0c434835b10c9 0x99453f50358d82)))) (q (q (q (w 0x3fac5ea8da294ff 0x2d5c7ff4bd58596 0xf4c21988569fff 0x19542c48abd1bba) (w 0x252c410878514fa 0x3ffc01782cb10be 0x218c550861d10ca 0x184c334903514fe)) (q (w 0x15641a486b50d66 0x3cd477c903104de 0x214c42f8855109a 0xb94366426f83ae) (w 0x212404789228867 0x217e48488a6811f 0x249c47387010e7d 0x1b0c47349098d86))) (q (q (w 0x229c0f0884894ff 0x40c6361893c9fff 0x3d0281bc6c10459 0x27244cc857f02da) (w 0x1b0c79349c98afe 0x31924b8c97106b6 0x25ec78a4c658d86 0x2cbe597897b9386)) (q (w 0x189c08c88872069 0xd647b686b11492 0xd6c52682b3056e 0xbbc178821d0226) (w 0x29340948a489e4f 0x298c1758f269edb 0x3c9e15b82b306b6 0x21245248fff054d)))))))) (q (q (q (q (q (q (q (w 0x3c9c360835b12e2 0x373a793c2a50576 0x397a81cc0850882 0x76c42345ab8b56) (w 0xb645b08a6c83b7 0x211e7938d4d05e2 0xc8c300812f117d 0x197c5108589061e)) (q (w 0x3c407c86131cba 0x19cc773894f1c02 0x29fc3af82d905ae 0x319451a82bf14da) (w 0x36a46038ae8917f 0x8841af83db03ae 0x1d14184830d061e 0x180409487df1382))) (q (q (w 0x16242ca8089201a 0x197c3098e5d102a 0xafc35886b3195e 0x3e407a80f1146a) (w 0x1b8c6e7481585ae 0x29843258c31155a 0x16ac0948e110bd2 0x307c5a586290112)) (q (w 0x205432e867906fa 0x319451a8847057e 0x22fc1ad8a49149a 0xb5c07c80f112e2) (w 0x189c65586488b57 0x24a4044465d86e2 0x16543008a750fbe 0x301c465816f0b12)))) (q (q (q (w 0x298240ac37d1452 0x1cfc618822107b6 0x277c0444929949a 0x373c49481131eda) (w 0x3f2494c46708be 0x27da53ac96b1f42 0x285c29883850876 0x29d40448b550252)) (q (w 0x298432f822908e2 0x192c2ed83c10b2a 0x184c40a83731252 0xd7c358823103ae) (w 0x16ac17582f115aa 0x28d442382bf0cba 0xd6c5248a4d18ca 0x3c52178c971117e))) (q (q (w 0x29842e182291806 0x29344948c510c96 0x27743ca89328b57 0x5bc81a85d10e12) (w 0x301c0b28ae90bfa 0x22409485ab1452 0x8c41198e5d03ae 0x1c07c835f10de)) (q (w 0x85417582ef15aa 0x164416c82db2006 0x293452482f1005e 0x28d463288bf06b6) (w 0xb6e42382bf12e2 0x31ac77b81db107d 0xadc15d8ce9001e 0x372c81c41db854a))))) (q (q (q (q (w 0x232406584cb1852 0x95c35686a91c92 0x165432586490bd2 0x3ac0ed82171d7a) (w 0x298c003800b01f2 0xd1c1ad8d0105b2 0xb6c17689710692 0x118c5f940cb810a)) (q (w 0x292404f808d13ee 0x2402065c35b0196 0x15c404441db8d82 0x1d5c3868b331d0e) (w 0xb6c19c89710662 0xc7c76b42ef857e 0xbbc0eb8f351056 0x3d4075821703b6))) (q (q (w 0x298c5268a4901e2 0xd1c1ad8d0105b2 0x32c16d82ed0692 0x16547808e508197) (w 0xb6407c86731766 0xbb453683471a02 0xcda065c2db0196 0x289c3a286db1de6)) (q (w 0x3e66fd860081d7 0xb6648c8e3f1e65 0x1aca16dc667005d 0x298c1be83430d06) (w 0x28641ad86290c4e 0x2b8c1438a6285db 0xa1e1ad86b50c92 0x34fc32585911a35)))) (q (q (q (w 0xbb453185db072a 0xd6c80682870c52 0x18042c5802e85df 0xa1c53186131a7e) (w 0xa1e1ad82b70566 0x184c2d988251e11 0xa1c32586490b86 0x1c943938ae71616)) (q (w 0xbbc53082290546 0xd6c5268c6512e2 0x20ac2b8428793ee 0x30a435980890692) (w 0x2b8c53142f18cf2 0x184c78b8b5f0b57 0x162c78a86010b86 0x2c2c38682f1005e))) (q (q (w 0x1c94393872b15ce 0x165453082290546 0x2345268c6512e2 0xbc61ad8a4917e6) (w 0x16ae1ad8d030b55 0x3be41a4810b1975 0x1cfa333c1d71056 0x4a40ed82cb180a)) (q (w 0x16ac31f8cb30112 0x25c401785911e2e 0xa1c55682f1149a 0xd6c5248bf3011a) (w 0x2822178c9f71432 0x328419c83490cce 0x19e40ed85a90d66 0x25c41438aad05e2)))))) (q (q (q (q (q (w 0x2fcc0468a190196 0xbc64fb835b1492 0x29822d5c2ed0b55 0xbc33487fb05de) (w 0x29346328d3f0d66 0x3dac0ed861308c6 0xd0c1ad89f70576 0x7bc74942ef85e2)) (q (w 0x95c1438085019e 0x118c31482ef14c6 0xbc415d8eef1ed6 0xcc2143c9f706b6) (w 0xbbe1658cdd154a 0x388a178c67b005d 0x199e2f983730782 0x1a0e1a3834314c5))) (q (q (w 0x3c543fdc5c31ddd 0x3ac04687cd17e6 0x293416582291862 0x11ec3d28fd2902b) (w 0x192a412cbb90eae 0x20fe2ed83951a36 0x211e2a88a29155a 0x2aa441290230111)) (q (w 0x1a0c2a18a35108e 0x20961ad8a4d0596 0x167c1d984051ce5 0x180430286550cb2) (w 0x1f7c4008f150b6a 0x3ac09481250f9a 0x2984114858b102a 0xd6c52682cb104a)))) (q (q (q (w 0x193c2c881db13ee 0x29241438c6512e2 0x300453140eb86b6 0x30b455686a7102b) (w 0x1a0c51a88cf0cc2 0x3bbc5a0482586b6 0xdf455685db072a 0x1ac433186270972)) (q (w 0x2ab440a4847946a 0x211c35384c50cf6 0xbc51a88250b2a 0x27dc065868301d6) (w 0x211a075c28706b6 0x205668186ad0d4e 0x198455686a70c91 0x85c40a85950c36))) (q (q (w 0xbbc0ed4815856e 0x298465582290672 0x340c3248c1f0b86 0xadc1ad8a4d16be) (w 0x2aa480385fc85df 0x28a40ed8f6d03ae 0x22470b837f180e 0x32cc2dd85b908be)) (q (w 0xd6c52685dd1d7a 0x17f615b82170a86 0x3bbc5f9808d1491 0x2c2c1518f150b86) (w 0x18043ef87d9144e 0x17f453082290b16 0x293463286130d5a 0x20542c8802f06b6))))) (q (q (q (q (w 0x32c4fb828701d6 0x205401782ef12e2 0x31944fb828701d6 0x32aa075c0cb12e2) (w 0xadc143c649183e 0xf4c5848aa88bfb 0x10b4804816b0112 0x281c3c283351d46)) (q (w 0x24415187250e56 0x8a422286e317e6 0xbbc01788cf149a 0x17f419c81db0c92) (w 0x25c4681859514c2 0x3194075835b0196 0x2922177c2b7042e 0x302475145fd813e))) (q (q (w 0x2aa44f680890c12 0x1cac1ec8b0b0f0a 0x17f41518f090e4e 0x319407580cb12e2) (w 0x8a41778613056e 0x16b42ca835b149a 0xf6429e8aa8902b 0x3ef2412c35b07a6)) (q (w 0xcd40b588250bfa 0x162430087df0db6 0x25c435686a90cc2 0x184c63280eb0196) (w 0xadc75e844505de 0xd6c40a8a6103b6 0x211e6a18602904b 0x2247b681d70dfd)))) (q (q (q (w 0xf6c74582211c2e 0x2aa42d48a4906fa 0x25c42fe884707b2 0x85c63280eb0196) (w 0x111417786270c26 0xd6c40a8a611d7a 0xce44124815856e 0x2bfc2174815902a)) (q (w 0x3af422285fd0ea2 0x18042c58a610bba 0xcc43aa878315be 0x293419c81db0596) (w 0x14fa3a8c2b706b6 0x292425d81190362 0x34b435989c1206a 0x10bc23685510f0e))) (q (q (w 0x2934211837f08d2 0x11a615b821706b6 0x162c15187d70c01 0x11a4554446d8452) (w 0xd6c42383d307b2 0x177475e85b9088a 0x1d442fe846d14c2 0x184c40a802f0b22)) (q (w 0x3ac4b882b705de 0xbbe1ad8a4d18ca 0x28d46558a2905d9 0x2c82234c35b0d06) (w 0x19a401781db0596 0x14fe52686b31a7e 0x11b42c8803514c1 0x31944b88a4d0c9e))))))) (q (q (q (q (q (w 0x40ba2eec2ef06b6 0xf6c1108a491056 0x1d467458089149a 0x298411489fd1d45) (w 0xbc74580890ea2 0x298c29f85590bba 0xf4c3418a4d0c52 0xf64554846908ce)) (q (w 0x3ac4b88445108e 0x119e177835b18ca 0x8847b6827d03b5 0x298460c85bd0112) (w 0x1b54017859108da 0xa7c53187270cf6 0x1ac414382a50566 0xef43418a4d08ce))) (q (q (w 0x211c1ec8aa908d2 0x31940758971088a 0x11a41e382ef06b6 0x111442383d91552) (w 0xbbc63280eb12e2 0x3db426d446786b6 0x298c33d866508e2 0xe1430485c30c32)) (q (w 0x2c2c55489ed0112 0xbc39383d90f2a 0x8a423682a31e12 0x32c4b8859514c2) (w 0xbbc5268c6501d6 0xd2234c46706b6 0x1c9457386010b12 0x176c32582a5053e)))) (q (q (q (w 0x119c1778c6512e2 0xdfc2e0446d88d2 0x1f7411087850862 0x136e1ec86031e12) (w 0x2aa45148f170b55 0x25c4327859109b6 0xbbc1ad8c6501d6 0x119c2348fbf08da)) (q (w 0x298c159865c88d3 0x1a0c4678c2d06fa 0x186c1be44db86b6 0xa94324865d05da) (w 0x18043ef8a27053e 0x11a401784db0b12 0x25c4233846d1f7e 0xbbc3418c650196))) (q (q (w 0x1ffc55442ed86b6 0x2fcc6328af90dca 0xacc5318d410576 0x25ea233c35b0d06) (w 0x31942338a6117f6 0xa7c3958785149a 0x35040178971054a 0xbb430982b314c6)) (q (w 0xbbc34180eb0bfa 0xb2c0ed446786b6 0x1ac433484698caa 0x119c2228a650bf2) (w 0x1c9454d8d41005e 0xa94159829f14c6 0x184c5268c6512e2 0xbbc34185fd05da))))) (q (q (q (w 0x184c143835b01d6 0xbbc34185fd05da 0x3eca075c0eb06b6 0x23f2176c89914de) (w 0x1b0c44242ef8d86 0x11b62ea833088cf 0x1d7a26dc6c31299 0x1b0c493453f8686)) (q (w 0xac415a84da8b57 0xc3c3348b2e8b7b 0xd8c31887d10ff2 0x167c57386050c02) (w 0x270c2c5897b0e4a 0x1b0c4ac45dd8d0e 0x18663cb85ba8bf3 0x301c1be8c9b09b5))) (q (w 0x8842dd8c510bc2 0x7bc2d589090dfe 0x28d429f8971160a 0x186e0eb80eb1262) (w 0x119c580816d1ff9 0x24c44b881190c36 0xbbc01782cb0b22 0x61b81d6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,515043509127709532471063355532),(23,1982578),(26,127558852821160),(32,954875282531164297),(35,977373488317800582),(45,109416752833195137668235294),(52,936862535705043083),(54,1450038),(57,60149335686491133622616095),(62,62871706577759590912499848),(68,1753174),(69,1360117326854365191),(71,9150512881256066441231),(84,13825605775),(85,14362542231),(90,98967925956662),(91,1288072926284996630),(98,66498631664601462463430801),(101,15704940673),(106,16617236399593237087901235419493253126),(110,4722776351119813894163),(113,916177787583101432530488442964),(114,129660319644891343849947155),(115,534854176828936409132123234440),(117,16175153281),(124,123323789556871279865020458),(125,579422739617679909790434885779),(126,1094496220117393614),(127,576511335945879578),(128,1053962164874338334),(135,954879131560116373),(138,132506923434160),(141,4219246330294658346999938901188744),(151,14362542103),(155,1657386792527913033),(156,1094492921246490777),(172,4462667441652123926058495919726737),(178,534850550051423518200377278598),(183,119857236664347),(185,136905507037410),(187,9187573048773214306472),(196,1825580289944514897476308764278790),(200,66498963705985443386523794),(201,127008761233547),(211,1288047087694594070),(213,9187523509178924064952),(216,1288114707659669518),(217,524949448326667491403189420177),(219,121508719665298),(225,71334740757916602867024011),(231,1288047087694561294),(232,1288047087694594062),(233,1540279456911474758),(234,1288046537603203086),(236,10551803339584254976022),(237,16644055098),(243,576509136116850705),(249,80273610948643),(254,91819019944070),(255,94018043199622),(256,98416089710726),(257,124804368777350),(258,911232676960712175905661231149),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(269,1925349),(271,194621209362531),(274,13208413748962376736809),(277,125358889902268),(278,1585337443484827680),(279,1360215733547810830),(280,132505983983792),(281,11275657350),(282,15436406918),(288,1612345298024603689),(289,13577871061738244931632),(291,73450766932766704241557702),(294,132502694854686),(307,264949393987766173110248816646),(309,14905446625006609326090),(310,11544125578),(311,986406526094942232),(315,1414190210337841178),(318,11437499272096353927190),(320,129207784669357),(322,1058470170803470504),(323,132506990379184),(324,515044717463179285298995609736),(325,1080994214576455824),(326,544755278406032920444406988938),(327,136905506914477),(339,1771076599854733115409),(355,174243681727007498558889462503939061891106),(360,11289920813158069854226),(361,11289920815357093109778),(363,12081062034),(364,7342772080645354432000200985559082),(365,124258908258418),(374,856725237389638849465598566430),(375,16107184186),(376,16443154546),(377,1121529912643748012),(378,7969808679346279465096),(380,936862535235272838),(381,1117025764334338260),(398,136903694655641),(402,1121523315305160857),(404,126453501190160),(405,133604958503069),(429,2040049),(430,7932933201199121899654),(436,12027736546106740891654),(437,576478346570055694),(438,8670996659618042208395),(439,14794739153262386675778),(442,118210990121095),(444,1040450275608043655),(445,120410953392282),(452,174243681686432774924282416076835116040206),(454,12027664488512367419398),(455,846849518089030855946956030024),(456,12027736550504451858438),(461,544997684231733304),(462,9187528014429429596364),(464,38688983800832165461352473),(467,75263159357832243644145800),(474,2596396044780768522501843235102749),(490,471007627089978492081130994017802704404513),(493,127007620407462),(496,12175256455500821782538),(497,262473514573395310948597170186),(498,12175328519691929477130),(509,599233709292125307270466224332),(512,11693362448918108144847275701522611863064840290338),(516,1094503917570711699),(517,1855545174051389472),(518,113813212414094),(521,111611974221965),(522,828755250907422865),(524,435806883542358030672054009992),(531,1585337443753328672),(533,4722848418062922276934),(534,1504246261309063182),(535,1504246261309030414),(536,1504245711217672206),(537,117269494126184688160931874),(548,11326751249810657181730),(550,4722884455657577693222),(562,72845344589573134576918664),(563,131951865372700),(564,111834788480441889921450039),(565,131955422773392),(566,427411269541433626037819477481425268195334),(572,8892357582454437519499),(577,12470404365078758055954),(578,65289410557456870878118033),(579,12470512453668838203410),(582,118211795427475),(585,127008761233555),(590,130307833077937),(599,931043344366741608341088698420),(601,8523382168583599734931),(609,133055739748507),(618,1558296054712582170),(619,1540279456911474710),(620,1540279456911376406),(621,1080962878159519873),(622,8412692696942356586638),(627,68916704763853643288092819),(636,38690090808156164995727385),(638,15052993573043099418649),(639,1117024664621293736),(643,2434136767347830231678982132613144),(649,75263491412736369298186390),(651,111611974123661),(653,136354006220952),(654,2596448045215476163395106697134112),(655,9187577555674530676905),(660,1558296054712647754),(661,1558296054712647706),(662,1585337443753263136),(663,1558295504352788506),(665,12175256457150223441930),(671,136905305702581),(688,1585317652275527712),(689,1540278906819895321),(690,874059421176295198406792937531),(691,38689020788883260604366870),(692,34760233285634986286137366),(693,12765628834750780792858),(694,10551947470165694996497),(695,562165413741641321675455296180960576946210),(696,10551929453568162258958),(697,576504185160458262),(702,1585337443753328720),(703,576478346570022926),(704,1771058585456223633422),(705,70374918914080),(706,1585329197147226129),(707,8523422707028097401039),(710,194620672491619),(711,194621209395299),(712,16242262243),(714,15705358563),(715,16242229475),(716,133606502260949),(717,117657944973335),(718,1666464917665529957),(723,15052993573043837698114),(724,133605361361074),(725,131951060066319),(727,59485062437019639940397353020015870024),(734,1080962878494875777),(742,132506923434153),(744,136353804386393),(745,7627077366491404415415201427030088),(746,2028404386284037923462673126735878),(747,891425031574052344718489354278),(750,5050639414599966944729353064677418),(754,15703916587),(755,1121528812259319953),(758,1117024664621465800),(759,1117024664621465768),(760,8855486620552029077654),(761,1117020816129196200),(762,1117024664621220008),(764,131956831428710),(766,136348099534863),(772,13208337187767973437495),(780,127558852821169),(781,616567288210129053710192926745),(790,1080994218401956012),(793,1040450275608494287),(801,12765561280205473407007),(806,1876125),(819,5030634339535307484578848320381096),(823,1675403390463148084),(824,1675405039931916340),(832,136903694917813),(833,136352126795905),(834,1117027414004367540),(843,1121526065225236665),(859,134155184078957),(861,38689795660247136882442254),(862,71032804613071903653241005),(863,4169360520860974448654),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,941365585442832528),(876,70374918848544),(877,3547451),(878,98416425255046),(881,1085492868750647441),(882,74962330125726604397609141),(883,1058466322848489614),(884,900812294585450633),(885,14499591230488700059682),(888,3186967),(889,1414189110893436978),(890,9187573048773751275677),(892,3449113),(893,3514649),(894,3547417),(896,131956831289383),(897,10551803340134145040406),(898,3383583),(902,3514655),(903,576491542320398358),(904,3318049),(905,14647165183078376472610),(906,72846488535441069550313617),(907,122115158912187275493933138),(908,1085494517279621265),(909,3187015),(910,136905506881720),(912,1094495120403849351),(913,963883580156223566),(916,576517380843585550),(918,8412701700842337722507),(921,936862535235256395),(923,3186995),(925,114363102060679),(927,2029367051181713702926),(930,3547447),(932,297135834677144667480610062360),(933,1044962121707233446),(935,14832697501),(940,1693419988129865753),(943,1121528264315601077),(945,66526628151328),(946,14647165200672710262850),(947,282281160255261593010564563010),(948,10551947481162623221791),(949,13355929156955451023419),(950,14942313105852063088706),(951,80273610948709),(952,15052993570294320398402),(953,80273610948638),(956,3187019),(959,3383631),(960,11585257889863274291250),(961,3481935),(962,3514703),(964,3187027),(966,1035908187906162790),(968,3383639),(969,284754017687192385712879280150),(970,3449175),(972,3514711),(973,4219253743425422801911143379230742),(974,4722911466257004249113),(975,1292583126337929242),(976,299616249518986732075724759071),(977,101167217901728),(978,3514715),(979,10469425185),(980,247616118703174372530829410332),(982,6309146804614532038670),(986,3023201),(987,1080944184179867760),(989,702641815480746012),(990,1116972981198831736),(993,3383655),(994,133605831098514),(995,576527280542253112),(996,11585073225236054728730),(1002,4722780857471038914577),(1005,38688873214930670927953942),(1008,6775032974612055878588697816588305),(1009,1058472919313989746),(1010,14942159955973921456143),(1012,1053922586415644778),(1014,8634058125027579117706),(1016,3481969),(1017,10551929453568162258970),(1018,12618090910408166268998),(1019,65288783476248604570755208),(1021,132505043869801),(1027,537328847096122237376208683148),(1028,544755279439118145865691332752),(1030,4464634540574997348384),(1031,1090000867430719627),(1033,8523422700980246069390),(1035,12617969311018801094687),(1036,4722762847470307696671),(1037,62128581705807),(1038,1040445877024571527),(1039,10201022497),(1040,3440768),(1041,3473536),(1043,38689574294820702671994959),(1045,10470162465),(1048,12618090910408166268950),(1052,66497856833787026402869393),(1055,8892371099300700741833),(1061,85772107784223),(1064,810742502202212376),(1068,282270278373146871828672757766),(1071,1116941091468476446),(1075,65289410679057909309145233),(1079,132505983885488),(1091,564567458592767445992035500180),(1094,2454431560583041301546289728946210),(1106,1085492868750647439),(1109,80273610948662),(1111,80273610948666),(1112,100953866267494516076961806),(1114,8080601732130087682126),(1115,1085494517682217105),(1116,14161445043),(1118,981864992377716826),(1120,7822338331537795268742),(1122,38688983931454148384645149),(1124,74962293182703809685225672),(1125,133605831188693),(1126,1504245711217672223),(1127,133605831123122),(1129,70730683825120790760251596),(1133,188030850195478),(1140,1771058585456223633425),(1144,117655865073722),(1151,1121514518004048022),(1156,72544035327740925073244182),(1160,7674638252319962136712),(1161,284752505349182113926925770781),(1164,927840490828922958),(1168,9150666051479267647654),(1170,981902372550991895),(1171,131951059927055),(1173,13208332681419566997559),(1175,1080981568514555993),(1176,16107184158),(1179,576477796478664718),(1183,126454038577185),(1186,1035926881885814886),(1188,1053941280395296874),(1189,3506304),(1190,1080962878159519856),(1191,136905506791612),(1192,66194370797584786510839830),(1194,1116991675178483832),(1197,129206643695786),(1200,1103514964244193426),(1202,4726336291827668145193789743661209),(1204,1058470171139219594),(1205,1094495120471548102),(1206,1639370194860736556),(1207,1504246261309063238),(1208,15704530987),(1209,125359158403281),(1210,113813011112078),(1211,1360149212691685393),(1212,827042477460455760500823244872),(1214,8296332496021207130562548075782162),(1215,10551947470165694996502),(1216,94017909022854),(1217,1058459725644046478),(1218,3449209),(1219,37887237359087562859652910133361606792),(1220,576493191252230170),(1221,1094503917638443206),(1222,1026940026482163865),(1223,9150666050924545441822),(1224,13872496542763753201752),(1225,1035947767907999771),(1226,9187568539678377894089),(1227,846853145309220565352855535686),(1228,576478346570055702),(1229,11437499272096421175318),(1230,4722884429816101527578),(1231,1504253408134668358),(1232,454634856505781752285016908601761049657410),(1233,70374650413088),(1234,316949223900487379383126261798),(1235,131951059673118),(1236,8634058125577939419334),(1237,3481959),(1238,83571004612638),(1239,544999334170386520),(1240,1058466873409683663),(1241,74962256293719262832951494),(1242,972895730972352647),(1243,1026940026280878283),(1244,8412692695292820635790),(1245,544997684231667760),(1246,1026937277300465809),(1247,8412670174545636294795),(1248,3547423),(1249,1360143716006101034),(1250,108505815185859775874834502),(1251,8966153565948462940307),(1252,5756032739714613370902),(1253,932355637073027214),(1254,576524531696156754),(1255,128102769434758),(1256,10551947470165694996494),(1257,11437373171306787553299),(1258,1360145915297792014),(1259,1360145914559447054),(1260,7637848342013284106256),(1261,8043712770668483002454),(1263,118211527385238),(1264,72846340956976084891861126),(1265,9187568539678109270162),(1266,1288059732078305294),(1267,12416606354),(1268,132506923630800),(1269,986376289861714060),(1271,1121523864993988761),(1272,136905506832562),(1273,132506923581642),(1274,1121530463808848073),(1275,132504976629838),(1276,131955220938833),(1277,3514721),(1279,100953939941839588544659470),(1280,707150362641645626),(1281,72544183235002225486200862),(1282,9187577548526832779416),(1283,3416379),(1285,5050894460773731803735194545209366),(1286,1040449725382910154),(1287,120410416455834),(1288,3481903),(1289,1396217593001721878),(1290,8597218685024632193230),(1293,2810143),(1294,1099010266179010764),(1295,2547999),(1296,75264598415572714405855416),(1297,117658147283078),(1298,576517380843634702),(1299,3547439),(1300,125359158419656),(1301,136353803870262),(1302,1589819052812550214),(1303,9187451414198067822728),(1304,1121530462063755417),(1305,14315123807345938333762),(1306,1876156),(1307,16309330098),(1308,4169378512716945301518),(1309,18136064257745605194104854),(1310,136905506963634),(1311,13824868367),(1312,2892111),(1313,3416411),(1314,968388282987126926),(1315,136905507012824),(1316,16644055070),(1317,132504909906065),(1318,16644055094),(1319,1053963273782313099),(1320,13208413754460270542886),(1321,1094498968963571858),(1322,411077715929231053555777610326019267510278),(1323,1053905541636317214),(1324,1053959970750283865),(1325,134702188167317),(1326,127008761233542),(1327,16616688722534411402086033104557981706),(1328,136354877939814),(1329,1116991675178483841),(1331,8892371093803142553798),(1332,126454307012635),(1333,10552519480644684996622),(1334,16644964481),(1335,85768014356507),(1336,132505715417264),(1337,8855414550312466382990),(1339,129207381868717),(1340,131955691233424),(1341,136351858401432),(1342,3449203),(1343,16107184182),(1344,6494024117452704669832),(1345,8080646800016091431062),(1346,8634062630277010899082),(1347,126458467663911),(1348,8929206034605582499975),(1349,576527279736946744),(1350,113812742193233),(1351,1630427866859126843),(1352,7018560508610361091499881717309471),(1353,8671010164919097753807),(1354,73148535450834849361936523),(1355,113643749955256794804297784),(1356,1612345298024710199),(1357,3416435),(1358,35063091961344752762634262),(1359,1360145915297710094),(1360,129207381893308),(1361,455612715245090992391564951686),(1363,136355684114605),(1364,136354072633434),(1365,11544125583),(1366,1085492868750647503),(1367,129207784136843),(1368,1058466322848465038),(1369,129207784038539),(1370,1657391190909968401),(1371,986401031893262490),(1372,132506923581610),(1373,53199119357154349924098187),(1374,129207784521866),(1375,1040450824424702118),(1376,16376365117),(1377,14764908605),(1378,134156593750236),(1379,5387070839946763231283),(1380,1040455773166624934),(1381,13651108582383788974135),(1382,1026941125658230984),(1383,9150688575523980214422),(1384,7969930299079226622057),(1385,1026919682631098536),(1387,1612398074918617126),(1388,14765490293),(1389,12617424989),(1390,8412701699742960402574),(1391,3481963),(1392,8523422700980582056135),(1393,15839494325),(1394,129206509478058),(1395,3416427),(1396,10552519480644684996630),(1397,1103514963975757970),(1398,1540278906014588953),(1399,1085481323139809415),(1400,8486186900218483965984),(1401,14765490285),(1402,1040455773166624902),(1403,576519580202524722),(1404,1085497268072218825),(1405,1666447868322136114),(1406,1098998170074448028),(1408,10551803352778528759833),(1409,1058466323049865370),(1411,1040445326866129038),(1412,1094495120404332698),(1413,3449191),(1414,1040449725315760270),(1415,13824901135),(1416,1026942225639637192),(1417,1085481323207401670),(1418,1089990971021205705),(1419,9150670557827942711496),(1420,103367400792108542938767439),(1421,134704738697353),(1422,968389382498336903),(1423,8080646800015419990166),(1425,1035945575932190859),(1426,1026942225236975816),(1427,136903694680169),(1428,9187577558973267247304),(1429,4722852930459380867114),(1430,6383294111765882896523),(1432,15839494205),(1434,990912329109119178),(1435,119310837670039),(1436,576510785451458589),(1437,932353984919879819),(1438,1094495120471548054),(1439,129207314784410),(1441,1094498968963555482),(1442,1058466322915647686),(1443,70371965747238),(1444,136905573990569),(1445,118211594494102),(1446,79168461332495),(1447,38689020838453094954303519),(1448,120410617782426),(1449,62128313196576),(1450,9003105606939157643476),(1451,8966176092744169758924),(1452,1099011915513651410),(1453,8634067138824709456076),(1454,16926990841650492131713038),(1455,132506990739625),(1457,10552519474047615229974),(1458,1121528813870252208),(1459,2028466291749516060052333485178886),(1460,1085487371528036553),(1461,4169450606598625550368),(1462,576510785250131994),(1463,576493741612023834),(1464,1040449725517127830),(1465,32040297801453765893636102),(1466,136355549880457),(1467,38689020838453646253621274),(1468,37887480728195765903539943364824760456),(1469,129207784661197),(1470,129207784562893),(1471,38688873214956512337248288),(1472,132506923425937),(1473,1657386792527921231),(1474,29922832695026112912244742),(1475,1121531008933756958),(1476,1585333594590093344),(1477,4722776342873476685846),(1478,55616491349509745386070151),(1479,576510785921212441),(1480,10552591572331100192800),(1481,508956791510655001),(1482,118761685926023),(1483,113813010128967),(1484,1058466322915647623),(1485,932356186828890247),(1486,1121523865061097589),(1487,576490992228941846),(1488,8486475169637500330190),(1489,8486466158589753508040),(1490,1585329197416046624),(1491,103915124400158),(1492,5030631862443092946351995080081464),(1493,289712427268365160154757873716),(1494,86446239585456102966550550),(1495,1121523315976634537),(1496,8560329705974331457736),(1497,136905506963666),(1498,136905507045596),(1499,129758143275051),(1500,11585037213481465954335),(1501,1121528264047395029),(1502,1058466873409683661),(1503,1121530461929537689),(1504,11437373169657520209951),(1505,120410818969754),(1506,103375480398456633684475911),(1507,72846451628441025751138484),(1508,1040450275608510671),(1509,1121528814205984976),(1510,7600761190281096978454),(1511,12507189738243388162054),(1512,10552519508132475691030),(1513,131955220422710),(1514,544759810697080185555228483626),(1515,1026922431410020487),(1516,2332724719933924086383570313297926),(1517,846738858258849840),(1518,12987084338677513052237),(1519,1504264403250921486),(1520,131955220815950),(1521,2028466291749552967052931537059858),(1522,968388282986668167),(1523,8892389113700082729166),(1524,15369650290),(1525,1040455768401371274),(1526,2068998919981883390543564107759622),(1527,75264487762133718606119112),(1528,120960977551387),(1529,136349106577424),(1530,132506923532469),(1531,544757697290793403921059741836),(1532,118211594018951),(1534,14462706768234112671750),(1535,8892389116999087227068),(1539,125359158263965),(1540,132502963167313),(1541,1666456664415027250),(1542,70427898814747242860322966),(1543,5050896940284166988145769875603534),(1544,1117025764334338265),(1545,8929206035155875692742),(1546,8929264583050610270409),(1547,1085494518957547718),(1548,1085494518957662409),(1549,1040450275608436886),(1550,132506990485703),(1552,132506722107537),(1553,500915750973232424705161973518060919259202),(1554,1094504467595583690),(1555,931043344366741608341088960596),(1556,133605831139541),(1557,101166882226333),(1559,576509136654090262),(1560,3800277004654282457102),(1561,1085496716705767562),(1562,85222285762590),(1563,1085496717980950733),(1564,1026924630164873355),(1565,1292580927314640918),(1566,117658549936273),(1567,118207567044679),(1568,1630361895557636173),(1569,1085470876638642321),(1570,70730683825116942402420937),(1571,1040450275608510665),(1572,75264561553613613004693709),(1573,8523422704279586791623),(1574,8966176086146227085451),(1575,1558357077675171922),(1576,127008761258150),(1577,132505110978665),(1578,10551893412126692392977),(1579,1040450275608019079),(1580,1288047087694561297),(1581,9039990092836063838415),(1582,132506923507913),(1583,8523382168583667310797),(1584,8929215044004330766538),(1585,15052993575241854238749),(1586,15704531050),(1587,128657693171867),(1588,1089991520709894349),(1589,98967590600762),(1590,118761684885527),(1591,1666466566462398514),(1592,120960977158219),(1593,1026942225773822109),(1594,8523368657784717566090),(1595,134156593627341),(1596,1121523315238314134),(1597,136905572950073),(1598,1121523866068074712),(1599,1121521666105204940),(1600,1121523315976560841),(1601,75264524642109967430238414),(1602,1121521666105114777),(1603,8670996656319037505724),(1604,136904768684185),(1605,1094495670428213395),(1606,15839494301),(1607,14765236333),(1608,7674638247921580048399),(1609,66496823744058005491163275),(1610,1612416766616059942),(1611,132505916514461),(1612,129207381631133),(1614,1117025764669874381),(1615,9187573053174482428104),(1616,16376365229),(1617,10470252679),(1618,936862535235281035),(1619,130306826453197),(1620,9187573048775831920855),(1621,129756399468732),(1622,53199119357155448965939336),(1624,111834825621627466419028018),(1625,1044962122311327951),(1626,5050899416769298818574337200218316),(1627,1058466323519676623),(1628,8929215044004330725581),(1629,66497856829283426775498896),(1630,15680250435441118732358),(1631,13872496542763753201751),(1632,1058459725174284427),(1633,112443752355270242096283730),(1634,12987084355170455969824),(1635,16376488109),(1636,1103511116020621519),(1637,534852967607865303783185719431),(1638,8412701696994047139994),(1639,8929206035155875651785),(1640,1085496712611577990),(1641,537330057645358923178858102924),(1642,1117025214511390934),(1643,8892389114799460065487),(1644,247614002861602096447494873094),(1645,6775032974612055878588697816588302),(1646,13208386729564038815782),(1647,16376365213),(1648,11142108172536653242382),(1649,11275657359),(1650,73148424797398605227057302),(1651,1026942225639629000),(1652,132503232192542),(1653,1058460275534078091),(1654,1121529913046376658),(1655,9187564043225576104141),(1656,1058460275534569670),(1657,14315123812294747291714),(1658,8671005660219488985293),(1659,1085496718115152076),(1660,134156593750204),(1661,136354006221005),(1662,120958896939149),(1663,8634058129426230091926),(1664,12685041810),(1666,132506923376816),(1667,114363102445707),(1668,98967590600758),(1669,8670996655768945770638),(1670,13355924648406880313355),(1671,1089990971155439762),(1672,8523368657784717525126),(1673,120960038035644),(1674,1040449725315375251),(1675,74962330121229603585056975),(1676,1117025764669882573),(1678,61479228978961233119319965065135325250),(1679,1067478470241165512),(1680,1067467474789310662),(1681,1121528813870317752),(1682,936862535436583047),(1683,166037731721230),(1684,1504246261309030431),(1685,8966090515553747280019),(1686,103365435662481),(1687,972895731106570441),(1688,8966104026902922125513),(1689,12987084338676909056032),(1690,14352080331592878678034),(1691,136903694680245),(1692,136905036890293),(1693,136904768422069),(1694,4722776342873476685838),(1695,16309256373),(1696,133606502006965),(1698,10551803340134145040398),(1699,8892375604000712237256),(1700,136904701575337),(1701,9187564037178396377293),(1702,1099010266178748593),(1703,62871780292669494613074056),(1704,16175112368),(1705,38688873214930670927953934),(1706,116009685147786),(1707,8412710713540157784214),(1708,1094503917571096746),(1709,8412683685340961161351),(1710,1085481323206942862),(1711,123615100291544634567647238),(1712,122407096840658888262115334),(1713,1585329197415661585),(1714,3624149017),(1715,38688983931451399874019357),(1716,133605831155925),(1717,136905507012792),(1718,11142914413083662532622),(1719,1058472369826644083),(1720,601709891897298876106819092615),(1721,981904030141407378),(1722,262466865186225991416331493382),(1723,8670996654669232472118),(1724,120960977551507),(1725,1044962122311016591),(1726,9150666051479267508390),(1727,3624149009),(1728,131951059484721),(1729,62569475050789542951002254),(1730,851274898848587830),(1731,103915124400182),(1732,8117414157133615882380),(1733,70427603630808318149271692),(1734,14765400237),(1735,15532703509397612847191),(1736,932325396946477110),(1737,129207784546474),(1738,7674777865008324853814),(1739,101716369547318),(1740,465523393786755840861655188370248951742470),(1741,69823878784447326914224270),(1742,69823878784447326914666650),(1743,2028471242300489109506482273075206),(1744,111829918476942290041921591),(1745,576524531696025650),(1746,1360118426768850985),(1747,11437499272096421175334),(1749,69823399137573463825432678),(1750,549957784193497929607120731413282958934050),(1751,1044962121573064870),(1752,542281210535253142710180372494),(1753,8966144560947828834443),(1754,1594332548849655847),(1755,127008760782983),(1756,66526628208720),(1757,9150666052579047956630),(1758,13356289444925774839850),(1759,8929210537655118545042),(1760,8966144560948097646746),(1761,1049453076279795854),(1762,1040450824827379878),(1763,121510732152860),(1764,1049465171377447046),(1765,1035947225669755014),(1766,136901614207006),(1767,13825605647),(1768,1585329197147611168),(1769,129758144512172),(1770,62871706577752443885592712),(1771,113260167282715),(1772,131951865233435),(1773,576519580135342106),(1774,1058471271926030543),(1775,846853145309220564801958363154),(1776,15839232093),(1777,9002839832431151603742),(1778,98967590600734),(1779,136902956515442),(1780,1094503917638443174),(1781,995415378779332754),(1782,65289410570967669760229511),(1783,8117346603139205382289),(1784,1117012564556595289),(1785,119857237172282),(1786,12617359453),(1787,1090001416650145997),(1788,132506923630768),(1789,224308023312483),(1790,810742502202146832),(1791,1058466323519627465),(1792,136905507045564),(1793,12618608887587232473170),(1794,1053968764360220726),(1795,9150553451042148909206),(1796,1058466873409249419),(1797,932325396946477086),(1798,8892357580804700209309),(1799,13577348635934797389872),(1801,12618554794363924963398),(1802,7969898747490334834833),(1803,103365435777184),(1804,129208119345182),(1805,111610900471954),(1806,1896078671618916402),(1807,1117025210820075649),(1808,136905506881717),(1809,5030634339535196795101708847538374),(1810,1035941169831927838),(1811,9187577554025263374508),(1812,4722884447410435317786),(1813,134156258074829),(1814,1117024664621359272),(1815,1630362445917470779),(1816,73450766964293001883082960),(1817,1914091969341636678),(1818,8671005660219421343883),(1819,136905507037415),(1820,9150666051479267770541),(1821,8634058125027780444298),(1822,896308694488260742),(1824,8117414155484147122321),(1825,133605428207773),(1826,85222352937094),(1827,2332724718724998253256490438705158),(1829,8966203117090108989609),(1830,88520417067036),(1831,1117025211356913779),(1832,124806650757288),(1833,1026919682631073959),(1834,1062978718636040331),(1835,931005871429500872170928537630),(1836,1094495120471548039),(1837,316947410032070549528281030678),(1838,8412710711340798935190),(1840,136903225057464),(1841,7674777890850203615367),(1842,131951059410974),(1843,7969961829221534875678),(1844,12765664862997775466522),(1845,127001244287006),(1846,8338838141910135947288),(1847,14631002247),(1848,126457662259239),(1850,136905506881705),(1851,1292596872448065586),(1852,14765465781),(1853,136903963377845),(1854,995415378242396298),(1855,1630433370859986986),(1856,27505239328229385457360913),(1857,11437526291493953937430),(1858,8412683688093565460615),(1859,8966144560948835467414),(1860,1094502817254269082),(1861,1094495120404390089),(1862,11437373169657520111647),(1863,103365905481785),(1864,119850391560219),(1866,1094492921246458006),(1867,66498483964537087903039633),(1868,1819518574713471015),(1869,968367938397724810),(1870,1053968764360220730),(1871,576527278596030496),(1872,11142887389285801394190),(1874,132506923434129),(1875,2892057),(1876,8744783628215493673102),(1877,15052930516600733884422),(1878,66196547657538609962229900),(1879,3383424),(1880,222109000056931),(1881,8117382631936224346265),(1882,123617129618052973334986786),(1883,1612345848116297783),(1884,114363102445583),(1885,1040445877024596103),(1887,1914089222441812010),(1888,1058466873409659027),(1889,1094495670428688586),(1890,117570471193471488694116358),(1891,65288783413198209518993543),(1892,1085496716705767594),(1893,1085496717511073962),(1894,108202698242201285848326219),(1895,73450656238788712510881960),(1896,117570471175457090184601610),(1897,8892357585753777610928),(1898,10588949044705781800982),(1900,12987588742384930177056),(1901,1558295504352665629),(1902,64986551913254707258335368),(1903,3408000),(1904,576493741612089370),(1905,3539072),(1906,8154420235271450837128),(1907,136905506914492),(1908,960671695881713977011655163933),(1909,75264635318065312367788238),(1910,70126183868681498328629382),(1911,132506722099345),(1912,1396182408629731369),(1913,767614100285683726121861111835),(1914,1085496718114914480),(1915,810742502202245148),(1916,10201727009),(1917,1010267275124060900622499700743),(1918,262474119626695491017844785186),(1919,111829881506892948957519927),(1921,122407096840672632358789126),(1922,503637843795665278203456558679590902759458),(1923,91882384153824787821821968),(1925,886440030384621484793053626398),(1926,1121529912375304405),(1927,1026919682966642856),(1928,981868287690530839),(1929,85765799551007),(1930,13208386729564038815799),(1931,16242319533),(1932,75264524642109967228846280),(1933,1288047087694594065),(1934,15235260584),(1935,132506386407601),(1936,1094496219580309650),(1937,134156526633141),(1938,79168729784351),(1940,131953543487632),(1941,1080977169930895409),(1942,1288061931101593622),(1943,133605092925618),(1944,8670956114573656211590),(1945,981883686357368922),(1946,10470228001),(1947,132506923622569),(1948,8855491118653964443852),(1949,1117012562408628251),(1950,136349643120698),(1951,1094503917571096749),(1952,79168729767951),(1953,98967925956720),(1954,1085496717980836013),(1955,10551947470165627813902),(1956,65289853400915678338375816),(1957,10847144912193310744582),(1958,101166680875153),(1959,576522881690370096),(1960,132506923270261),(1961,981888633891168346),(1962,13208337187768711700553),(1963,1932092074401251350),(1964,132506923581612),(1965,8671005666816961405067),(1966,8671005666816961405130),(1967,199018785882147),(1968,66800715464475091397607563),(1969,72846414748459278966317201),(1970,1040450275608486038),(1971,1117012018358452376),(1972,1288072926217846806),(1973,1085497266461343889),(1975,574473094970082798742581854344),(1976,990878240020267153),(1977,68915560912578892004532363),(1978,515045322516402917370663878790),(1979,103364830896177),(1980,4722911482202137485337),(1981,8670987639219748421766),(1982,117657945448506),(1983,119860592492571),(1984,75264635322574959376261330),(1985,576519582752784426),(1986,119857170497679),(1987,136353803870266),(1988,119857236893723),(1989,12765556771658043711519),(1990,12322934004626561294350),(1991,8671005660219421368459),(1992,68916852360328629752225946),(1993,564565645203929936007949082760),(1994,68915413320603656676008073),(1995,1094495115034959961),(1996,56825306493165181198278796),(1997,120410617389210),(1998,62871558931738411075223692),(1999,203417369329699),(2001,74962293182703809349656776),(2002,13208337187767570735142),(2003,132506923581629),(2004,1035941177348661382),(2005,576511335140155409),(2006,8892357580805170086086),(2007,282270278373169389826809610246),(2008,133605830647955),(2009,104580717400684026562592794),(2010,71032804604059206840533146),(2011,8929282597998270988423),(2012,8080642289268698595479),(2013,5755960661781489606698),(2016,1121529913046434007),(2017,1044962120431689863),(2018,15436406927),(2019,8966171583096624423118),(2020,1058466322848080019),(2021,601708682971479263127449272524),(2022,86441553675610017862246425),(2023,118761685377159),(2024,1017933926738837618),(2025,12765561280206010277919),(2026,1558295503815794717),(2027,136904970092658),(2028,121510397894811),(2029,4722830402015615115286),(2030,12416606359),(2031,465522895143708307142464802077541291606022),(2032,990912328638890130),(2033,1080983771161509969),(2034,131955220676623),(2035,12618036865563303231567),(2036,1080983764852793371),(2037,4722884429266077171738),(2038,1558361475654434842),(2039,1094498968762245330),(2040,893896075285153764909821575240),(2041,435807185773817442327222927495),(2042,1121523865866567833),(2043,103371643763920228542201935),(2044,131955220422686),(2045,131946831798330),(2046,1292565532004139034),(2047,136349106503713),(2048,55497419007054343473973257905663180870),(2050,846776247560437913),(2052,12322906976431257542670),(2053,576519580202524698),(2054,132506654998697),(2055,1504311682318065695),(2056,1032508487927246966222481711130),(2057,8523368657784785199302),(2058,11142315362309506523184),(2059,74962330125735402369933529),(2060,8670996655769617293516),(2061,136128400686889749762659555718424179056646),(2062,1932087675817869326),(2063,136905506914520),(2064,104576326557677776622018591),(2065,8523422707028097360040),(2066,601708682528739386011101020262),(2067,8523413693781327339622),(2068,1026924630164873363),(2069,10551893424771143295001),(2070,100953386305342292135370766),(2072,131956026122330),(2073,616567590331083669901714055325),(2074,10201604120),(2075,1585333595194130464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253226 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac0b68ffd1a89 0x40d40f681f108ce 0x24c44b881d70c36 0x3ac177802f0596) (w 0x40c42ac84668c37 0xcdc5dc8d8d02da 0x1c942f08a0709b6 0x16ac2fc829f0c32)) (q (w 0x25c415285bd0bba 0xb2c2c889310a7e 0x16f607582ef005e 0x40c42ac8cfd13d5) (w 0xcdc5dc846702d6 0x1cf43868a071602 0x40d408c899b0e86 0xc3c190832309b6))) (q (q (w 0xb2c30d85bd06be 0xbbc29f8971005e 0x22229fc0eb1262 0x1e54277850d102e) (w 0x18042ef87d90d3a 0x184c23884b906fa 0x3b9c4a785890b2a 0x28f4700867313e2)) (q (w 0x32c4b889310a7e 0x29fc6328a3501d6 0x3ac53f453f81d6 0x19cc28f81768b7b) (w 0x31a4709451f947a 0x16e45d8808906fe 0x13bc28a8511190a 0xbc10b8baf0bc2)))) (q (q (q (w 0x162c6588f148bbb 0x2c0481a85dd0bf2 0x26ac386879914fa 0xcc43aa87570ea6) (w 0xbc2c889310596 0x119c10b83210a3e 0x25c463282ef09b6 0xd1c19c80eb0196)) (q (w 0x16f429f83490686 0xbc51b851e8197 0x147e33d8f22842f 0x32e07580cb14d9) (w 0xcca075cd8115e1 0x1eb229fc33b058a 0x16f6305860d07a6 0x165a2eec5432021))) (q (q (w 0x183c306840f073a 0x1aac1af82511e1e 0x86c33f871d0d4e 0xe7635084c50196) (w 0x1aa426d825106bd 0x136a30dc0cb0c4a 0x1ad41a3834912ca 0xd6c33f867d0c36)) (q (w 0xc8c64486a1073a 0x27e441585608c37 0x40c42b28cf51222 0xd242a18973083a) (w 0x1abc71585970672 0x9442f082570d62 0xbbc28884ef0d2a 0x32c10d8c850c46))))) (q (q (q (q (w 0xb2c2b49030883b 0x10746b5802f1892 0xc8c26d8dd30b12 0x24c409482ef09de) (w 0x188c288808914fe 0x1076065821b190a 0xd1c35a86bd06bd 0x10741a18d388ac3)) (q (w 0x86c64286230ac2 0x186c28a83230196 0x1e4c818441d86b6 0x253c2a18a29005e) (w 0x119c64281291542 0xd6c53f82ef1262 0x13bc28a85110112 0x7b41a980cb0436))) (q (q (w 0x17ac26d4561883a 0x18346c9862506fa 0xcdc32a825b0b12 0x1c1c1658a071536) (w 0x19f40b68d45005e 0x16ac2338d370e3a 0x86c53f82ef1262 0x7b40f881d70196)) (q (w 0x1a843348c89083a 0xcde1ad83230ac2 0x19a418785891539 0x352434e86a5006a) (w 0x15861a78696883b 0x182c5d685891ced 0x301c514840f03ae 0x136c1a38aa1073a)))) (q (q (q (w 0x15843508d370cd2 0x352410d83710c46 0xbc17782cb083a 0x24c408c80cb1c6e) (w 0xd6c53f8337206a 0x1a0466384da873b 0xe742ef837d0cfa 0x352401782cb083a)) (q (w 0xbbc065821b1c6e 0xd6c53f89310232 0x136a1cec337206a 0x331c3508b490636) (w 0xa04607441d8196 0x40c42ac8b7b1362 0x1394044847b0c12 0x5cc017865708e2))) (q (q (w 0x2c042c4837f08ce 0x1c3454d85b10b66 0x1d043a1873d1356 0xbbc065821b061a) (w 0xcdc81a89310232 0xe742fc82291776 0x107433f866914fe 0x40c20b9c5c306b6)) (q (w 0xa042a185590c86 0xa1426d846707a6 0x1c343d283211602 0xc340b987430d4a) (w 0x19cc01785970596 0x17e4114841d0cfe 0xbbc4988119073a 0x40d4065835b14fe)))))) (q (q (q (q (q (w 0x32444844173866e 0x3c3c14183cd1862 0xa143068ce704b6 0x24c408c85ad0b2e) (w 0x189435a903514fe 0xa0e26d83470196 0x3d342ac81df16c5 0x20044e08b0108ce)) (q (w 0x17e401a85890caa 0x1ad401782cb0506 0x19a434c86950ce6 0xd1c66386250456) (w 0x5cc065821b09b6 0x29fc498811905de 0x2c42141c337206a 0x1ac435983cb0c46))) (q (q (w 0xc6c1a1867f0d3e 0x9b472a80fc850b 0x188c305860f0b2e 0x178463f8ce71452) (w 0x84c34f8a050796 0x301a1cec21b12e6 0xc3423382210e96 0x20044e087451602)) (q (w 0xb2c2c485970caa 0x19cc353802f1ba6 0xbbc1ce86690d2a 0x40d453f89310232) (w 0xa0c1908213066e 0x32c10d8173050a 0x20044e081d8873b 0x16241a4865508ce)))) (q (q (q (w 0x4640658dd30d6a 0x29fc17782cb1262 0x15a4630903083b3 0xbc06585890c0e) (w 0x26c45f043cd8112 0x205c818838508e2 0x1d0c3cc883109b2 0x16e42fc8229061a)) (q (w 0x31fc0d58089079a 0xbc16581d90c46 0x19a426086950ce6 0x24c408c82ef09de) (w 0x84c19b903514fe 0x5cc14282830642 0x7661ce80cb0436 0xb2c1e6c9f1005d))) (q (q (w 0x5b425b8a3b057e 0x17e4233837d0452 0x178419c83490c46 0x1a7c35986af0796) (w 0xa0c190839d03b2 0xbbc4988119050a 0x40d4065821b14fe 0x3be20b9c173066e)) (q (w 0x3daa0ecc1d71886 0xd6c0b9421b8576 0xa0e04f8f4682e7 0x76a142c0fd1769) (w 0x2924415825b1d02 0x38346738aa90c1e 0x13141528c5d202e 0xaec5f986b519f2))))) (q (q (q (q (w 0x3bd41598a631a82 0x3cdc341861d146a 0xbbe0b980cb14da 0x44c09484eb0111) (w 0x2934524882b054e 0x3bd415d8bf3054a 0x27cc2db8e0d05de 0x103c307825b17fe)) (q (w 0x28d467c84c506fa 0x187479b86830d6a 0xa9e065817314da 0x1e0c14f8bb70859) (w 0xa9440087fd144e 0x27dc2fe8af9088a 0x131415385db18b6 0x187451a8ef50d6a))) (q (q (w 0x32c79b868319f2 0x2932177c17314da 0xbc67c866908d2 0x3bd41598a631a82) (w 0x187479b8683146a 0xbbc0b98a6d0196 0xbbc2c485bc85df 0x316c22289f70bfa)) (q (w 0x131415385db15f2 0x1ad477a8cf9054a 0x187479b8683146a 0xa9e0b98a6d0196) (w 0x28d477a82b31ba5 0x5cc53682ef8c3a 0x29b40658fa70196 0x1b04444433782e6)))) (q (q (q (w 0x2edc26a439d82e6 0x3b4c5548179066a 0xce40ed85a50a86 0x1e943e686db056e) (w 0x2d7c2e185b10f96 0x29b4065861d1e3a 0xcdc2c48a4d0452 0xd241ce82a714c2)) (q (w 0x349c30741db82e6 0x2fcc4fb86d70122 0x2b1433c86e3155a 0x16c43e68a2703b6) (w 0x17345af8d050b86 0x32c30e8f1d056e 0x2934530822914da 0x165c2d2858902e6))) (q (q (w 0x387a0edc2a7066e 0x165c0ed8ef51a82 0x187415383370b4a 0x32e065817314da) (w 0xba0b9c35b0ebd 0x9540b441db938e 0xdaa12acb750bea 0x3d3a153c0cb013e)) (q (w 0x1ba40b143378196 0x8543fb81090792 0x7e40fa873e86d7 0x2f8c216439d83ee) (w 0x119e04f8d29083b 0x11ec23986150ecd 0x1e947c185290c06 0x32c4118adf1296))))))) (q (q (q (q (q (q (w 0xb2c14d8b9e88d3 0x34ea26dc0cb1fd6 0x228c7fc8f4f0b86 0x14440b145618196) (w 0x46404488570212 0xcc22b2c1130252 0xa6c3e986cd040a 0x357c762823b0452)) (q (w 0x159426d899b061a 0x240c48b88b3123e 0xb742b0809f0132 0x28fc165831b0d0e) (w 0x1b545878eaf0fd6 0x32c77186db1042 0x19fc5188088840b 0x2c0426d88570252))) (q (q (w 0x2c3c43b88951bae 0x27c2b04565947e 0xc6c4a5870d0aca 0x90a102c0cb040a) (w 0xd0c33f86b11ff2 0x3abc3f580cb1146 0x4645e642438196 0x7c4121809f10ae)) (q (w 0x28fc10281d703de 0x32c01782a50576 0x8141ad8f28840b 0x3de456d8582840b) (w 0x229a121c0cb0a0a 0x12540174561935a 0xb5616a802e892b 0xba2b2c677005d)))) (q (q (q (w 0x197c01745698cc2 0x16f6331802e8b57 0x1a122c9c593005d 0x193c2c845cd8c9e) (w 0x17e632d802e8b23 0x8b2251c64f0945 0x32c213422d8196 0x17f6339802e884f)) (q (w 0x1a42305c679005d 0x32c349461b8196 0x196e065868c8c63 0xba32ec0cb0d1d) (w 0x123c017448b8916 0x128632784a0891f 0xba24dc49b005d 0x32c31d44998932))) (q (q (w 0x18de06586368c77 0x14b231cc0cb0c71 0x32c2be452d8196 0x197e33a802e8afb) (w 0x15fa31ec0cb0c79 0x193c407457f8196 0x198e584802e8cc3 0x165a332c64f15d5)) (q (w 0x32c54b45978c9e 0x160e06585828ce7 0x2dfa33acb43005d 0x32c38746778196) (w 0x19ee5da802e8cf3 0x1f6a33fc0cb0f39 0x32c5bb46818196 0x1a1606588188d07))))) (q (q (q (q (w 0x304a17dc64f05f5 0x30a4017468d8c9e 0x1a464c5802e8d1f 0x1f1a349c0cb1d5d) (w 0x32c2e946958196 0x4e609c802e8ba7 0x208234bc0cb1dc5 0x32c76f469f8196)) (q (w 0x1aae065894a8d53 0x309a358c0cb1045 0x32c4c446bd8196 0x1b0e465802e8d83) (w 0xba374c8cf005d 0x32c4cc45998b32 0x1c3e612802e8dff 0xba392c64f1829))) (q (q (w 0x193c1fd472792d6 0x1cae654802e87f7 0x2c5239fc64f18c1 0x2d5401747418c9e) (w 0x1d463278cce8e97 0x34623a9c64f1821 0x35a401747558c9e 0x1d7e695802e8eaf)) (q (w 0x26523b3cd31005d 0x322c01747978c9e 0x1eb6529802e8f3b 0xba3e3c0cb1345) (w 0x32c4e247cd9b82 0x130e32784c28fa3 0x2732226c0cb0899 0x28f401747d78196)))) (q (q (q (w 0x1f6e72c802e8fb3 0x1b623eecdb3005d 0x32c2b346d98196 0x1f7e700802e8acf) (w 0xba27cc0cb09f1 0x327c01747c58f8a 0x1ff60658ee08ff3 0xba3ffce89005d)) (q (w 0x3a1c01748019d16 0x20560658af6901f 0xba40ccee7005d 0x1bd4017471d8e3a) (w 0x208671b802e8deb 0x2ce2257c0cb095d 0x356401748238196 0x211e0658b46904b))) (q (q (w 0x231245fc0cb169d 0x32c51248c58196 0x15ce06585729197 0x2dba467c0cb16d9) (w 0x32c5c749098196 0x24c606589a49253 0x2672499cf3f005d 0x32c28e494b8196)) (q (w 0x253e3278d168a3b 0x2a9a4b2c64f159d 0x2d64017496b8c9e 0x25ee0658ba892e3) (w 0x359a372c64f0dc9 0x193c78b49898196 0x26560658a8a9317 0xba4ccc0cb1799)))))) (q (q (q (q (q (w 0x32c5c5499d9e5e 0x26963278df69347 0x2a224d6c64f1939 0x193c7db49c58c9e) (w 0x27367d8802e938f 0xba3eac0cb0fa9 0x32c39440fd81fa 0x27767f7802e8e53)) (q (w 0xba4f6cfc7005d 0x3f2c01749f19d86 0x3fe06580fe93e7 0x34ca35dc0cb0d75) (w 0x32c71449f78196 0x2816767802e93fb 0xba504c0cb1d41 0x291c0174a179766))) (q (q (w 0x2896710802e9433 0xe8251dc0cb1fd5 0x37a401743a18196 0x291e0658e5a947b) (w 0x3e0a524c0cb1fb5 0x91c0174a4d8196 0x294e0658b2a848f 0x32e21dac0cb0769)) (q (w 0x32c4134a618c9e 0x298e0658cc4904f 0x24da4a8c0cb12a1 0x32c61749378196) (w 0x278e32789e294cb 0x343a536c64f18d1 0x32c6d14a758c9e 0x16a62d4802e94ff)))) (q (q (q (w 0xba544c64f1529 0x193c4b04a37946e 0x2a2e3278ce492c3 0x36fa54acced005d) (w 0x32c6a94a978c9e 0xa3e147802e953b 0xba179c2f3005d 0x5dc017405b80b6)) (q (w 0x2a8669f802e82ef 0x376a552ce43005d 0x32c72b4aa78196 0x2b3e0658f789553) (w 0xba56ac0cb1a79 0x3e5c0174adb9cea 0x2bc6626802e95d7 0x3eea57bc64f1891))) (q (q (w 0x3f040174aff8196 0xcae195802e9603 0xba582ce4b005d 0x38c40174a219442) (w 0x2c46065900a9613 0xba204c409005d 0x3c840174b1596ae 0xe2606583889643)) (q (w 0x1672595c0cb1f55 0x4094017459d8c9e 0x2cce80f802e965f 0xba59ccf0d005d) (w 0x3a540174b3d967a 0x79e06581e69683 0x1e6a5a1cd71005d 0x1c84017479b8196))))) (q (q (q (q (w 0x2d1e0658db08e43 0x100206ec0cb01b9 0x32c74f44018196 0xb1e06582c6969f) (w 0x2f72215c0cb0855 0x40cc0174b558196 0x2d660658bd496af 0xba065c0cb1391)) (q (w 0x147c01749c99a82 0xbe142802e8a3f 0x35b2102c64f0409 0x125454242859b9e) (w 0x1ac42c58ebe8c9f 0x2d8627a8940950b 0x24ec4ed8cbd0d61 0x113447c49db86fe))) (q (q (w 0x269c31d4b6d91f6 0x295c7174b6f9146 0x18ea5bbc89f1142 0x6540e04b7f8fe2) (w 0x3b6c4444b8b9b12 0x2e7e2e28cdc971f 0x23525d4c0851519 0x2eb647d88f91e2a)) (q (w 0x19da5d7cdf30b05 0x2d4c4774bb1889e 0xb2c33c4bb391fa 0x220c0ee88a0976b) (w 0x2f361658aa6976f 0x20e61a488391b2d 0x2f562de86690d29 0x223a0bcc17913f9)))) (q (q (q (w 0x2f862c18bdd83ba 0x2f8e43884ef0a86 0x20cc1cf8d910881 0x11145a9845911b2) (w 0x2fee1b88f6697e7 0x19b4299888d1d99 0x38c2ff826904c2 0x22a44718e05150a)) (q (w 0x2b7c34f8a7d1616 0x1de41b7878b0d62 0x17dc46b88df1466 0x23645a988e681c7) (w 0x38c6598c1904d3 0x1f1c26685f70b22 0x14ce1e583ad09de 0x239467b8b4504d1))) (q (q (w 0x111447083bf0a66 0x14ce46e84ef0f8e 0x238465b8cf704d1 0x4034702477989de) (w 0x1de44728a1d0bfe 0x2b341a183d31a12 0x130424486b31942 0x184c5fd853306fa)) (q (w 0x152c22288dd0ea6 0x2b7c2a185490a9a 0x23ac35885830f8e 0x4f446a84ef11c2) (w 0x330a299c87103c6 0x14e457b8e0508e2 0xdbc1f38803141a 0x239c5a9845511b2)))))))) (q (q (q (q (q (q (q (w 0x152c222835b11ba 0x1f1c53e85430a92 0x235c46f869f0b06 0x1a1c43881e309de) (w 0x23842998c7f07fe 0x14ce5ee842683c7 0x1f1c5f9845501c5 0x10444728d7917ba)) (q (w 0x239c3a986130c46 0x15242a588dd135a 0x1a4c3d78be30a66 0x263428883ff11d6) (w 0x133446a81e310a6 0x38e43884ef11c2 0x2d412c8fc519a5 0x2b8c64086991a12))) (q (q (w 0x1644316841305f6 0x13041be83cb1636 0x1bfa0f1c8e1143a 0x223c642816d0b36) (w 0x1cfc0f182190b9a 0x298480c8a1d0982 0x2d4c2c288d91066 0x23742a188e10c5e)) (q (w 0x235427788710a92 0x179430141e381c6 0xbee30988e507a6 0x2b7c17d8b350e7d) (w 0xd6c3a980e30d62 0x78c473835b19aa 0x152446e854301c6 0x12dc1fd40e390e2)))) (q (q (q (w 0xfb439f41e396b6 0x1a4c3d742fb86ee 0x38e4388bdd01c6 0x38c43884ef17c1) (w 0xfb42aa873e81c7 0x1b41af453386ee 0x17fe3ca869e8b37 0x13c73446999062)) (q (w 0x1cfe0898e06809f 0x77c42983230b35 0x143c54880888ea7 0x214c2ac8c0711ba) (w 0x160c3cc87a503be 0x13bc47085430d56 0x1a523bcc88f01c6 0xd242cd830f15b2))) (q (q (w 0x23ac071888d89de 0x192447347798ef2 0x13bc3e3844516a6 0xdf40a689de94c3) (w 0x1ad41af84171072 0x23845508139016a 0x13242e64af78692 0x166c35983191072)) (q (w 0x20cc1a48af70ea6 0x77c0f0887110a6 0x2bde0eb888f03ba 0xef458dc68d01f9) (w 0x15642ad8c07137a 0x7740f088711066 0x2cd644788e112e6 0x238a5f0cd6510a5))))) (q (q (q (q (w 0x239c1ed8a2b0736 0x24444528ce3166a 0x365c05a8079195a 0x166c475830f0632) (w 0x223c1a487531a5a 0x301c6bf8833007e 0x2f845ee88710ab6 0x1a52452c1d711c2)) (q (w 0x1acc57b86691456 0x2d40ab80791222 0xc3c18c88391b2e 0xd243a9859b11d6) (w 0x1e9c45281d7111e 0x35fc41940b597c2 0x131c44340b5816a 0x2142bf475386ee))) (q (q (w 0x44c7b2812e8f4f 0x22964e086969073 0x393a57bc3491031 0x18a41434b35869a) (w 0xacc1434bdd8566 0x2f8e1a38bdc97c3 0x1b625ffc4511b71 0x307460b4c018a86)) (q (w 0x301604688ca9807 0x16c44d5c9ab0d61 0x18a41a68be0981f 0x23c446288908c53) (w 0x2316044887311e6 0x2242478cb8f1281 0x14b25c7ce8d1b4e 0x114c2be4be18f5e)))) (q (q (q (w 0x33e478f8f589823 0x2b544474c139bf2 0x33a60ac8d511ba 0xf3c3338c17815a) (w 0x1b8c38c8c210bd2 0xaec6a88ef51c1a 0xd241ad800b000e 0xc6418f800e8ccf)) (q (w 0x3bc51a8c1f910e 0x3be404081050376 0x15741a48be30cce 0x2c0eb855b0ab2) (w 0x22740ee887e8ccf 0xdf401f8910984b 0x16f2613c2bb0dc6 0x3cc43c88730f42))) (q (q (w 0x2c00386dd0262 0x307a3d0c35b1112 0x154443d87a1020e 0x150c0418c27098a) (w 0xaec52547a18016 0x3cd40ee87a090f3 0x75c4158879184a 0x1e8633380b517c6)) (q (w 0x231427a87930b79 0x44c36e81310112 0x13142a88c1f1132 0x3cd461381070972) (w 0x20c3d0824d10d6 0x2d45f18c2510f2 0x1c00586671056 0x5a2333c54303ae)))))) (q (q (q (q (q (w 0x3236ecbd7006e 0x3e523c9c319063e 0x1e4c1af81690686 0x12fc26386dd0ee6) (w 0x309c01f811a898f 0x3cd426386e306fa 0x21e415d8c250cce 0x46e5f181d71056)) (q (w 0x3412bc25702d1 0x6dc1a182310c8e 0x6de3c9835f0d5a 0x1062263c1dd0f75) (w 0xdc6138ee50056 0x3cd40db8083098e 0xaec43c8be30236 0x199c0eb882b184a))) (q (q (w 0x2f3435385688107 0x22f43f48183050e 0x2f5c4f38203115e 0x46e15d8ef506be) (w 0xd7a3d0c1e10021 0x1e845eb8009056e 0x46c04081bb0212 0x156433381d7032a)) (q (w 0x2f8c04183490aba 0xf0c346411b816a 0x263423c816901fa 0x3408488870276) (w 0x1e4c0db837d056e 0x199c0eb811b000a 0x20c2ae85590ab6 0x2e3c044411b97c6)))) (q (q (q (w 0x1a5c114868d0e8a 0x165449f83c10ad2 0x8c438c8c210d4e 0x156c1be86e3050e) (w 0x199c4f3830f0aba 0x156415d8ef503b2 0x2d404183491df2 0x2c6a08dc11b032b)) (q (w 0xec1e1813b05f2 0xc643fb888706d6 0xdf415d8ce90212 0xd7c5eb87728463) (w 0x2ffc44a41b7836e 0x20b42878b690112 0x229c0db82bb0462 0xd6c1a4819517c6))) (q (q (w 0x150c0eb811b06fa 0x15742ac855b0cce 0x20e041864d0106 0x227a08dc64d1849) (w 0x656110822918a2 0x6541838f77108d 0xb2c34b874504ca 0xd2405a81d70b22)) (q (w 0x46c2ad855d06fa 0x311402d41b79142 0x2b7c44f858907b6 0x1ac41108229032a) (w 0xd241af82a5108e 0x16e450889104ca 0x11a40808c451129 0x227c1ed8b090112))))) (q (q (q (q (w 0x226c2a182210452 0x22841d688991126 0x61c71d8fb2832b 0x21400c85d50092) (w 0xaa454f83070616 0x289c3a287a50556 0x226c34b86ab108e 0x228413288991126)) (q (w 0x211c152835f061e 0x75c0ca88a104ca 0x6dc45082650a86 0x228c1a480b51122) (w 0x46c2ad855d06fa 0xe6a0cac0830ab2 0xc8c45341b789ea 0xc3c18581b7025e))) (q (q (w 0x294412e84008463 0xa9445388470b8a 0x224118835f0dea 0x222c44d834903ae) (w 0x2c2c34b87450452 0x26ea118c0b50d3e 0xa9445388cb1752 0xdae1a4835f0dea)) (q (w 0x397421d8471189d 0xc3c185811313be 0x8c407e839306d6 0x1a5c35587450f4a) (w 0x386444f88910452 0x226405a854303ae 0x15741be88a30ab2 0x221a118c5f70ab6)))) (q (q (q (w 0x2d2c42684a301da 0xc341878113027e 0x1a5c3a282291b4e 0xdae165837d03ae) (w 0x3aec200ce170465 0x206c77c85bf112a 0x1d04277850f0796 0x227c1cc81d70d1a)) (q (w 0x228c1be854306d6 0x96c04581e886d7 0x1efc30887111e06 0x17dc44588930b1a) (w 0x3d7444a408b8b12 0xf4c04585ad07aa 0x3bfc2b185290b12 0xdac04489fd08f6))) (q (q (w 0x226c0cb85431122 0x1a5c51388991116 0x1aac3d287990f0a 0x654118869f14fa) (w 0x156c08d80b50106 0x22e1a4855d0ab2 0x6560028ae114b9 0x92c67184ff1a49)) (q (w 0xe5462885b914ba 0x2af473e837d1902 0xdf42008c508463 0x8c60eb8231000a) (w 0x3974392850f0269 0xf2e1df8abe86d7 0x178c4b582f50019 0x59a17ac5df16ea))))))) (q (q (q (q (q (q (w 0x32241e1896b0f26 0xbd61e582f50b7e 0xf5642d8eff10a9 0xdac044813b05ea) (w 0x1400584010946 0x1a7c53e81df03ae 0x22c118837d0b12 0x20c05a85590692)) (q (w 0xbd608d855b0aba 0x266c41d830f10cd 0x28bc7c3436b9dfe 0x23cc41a8a91007e) (w 0x4a41ea810506d6 0xf2c39281d70112 0x77c0eb82030802 0x215a1b5c58903c2))) (q (q (w 0x190c0098e8517b2 0x1e643d28a7d06d6 0x1a7c17a80ff0e8a 0xeb40c186970d56) (w 0x156c1a48c0710b6 0x215477c8f3504de 0x16942a1884f10ba 0x136c49b40138b22)) (q (w 0x156c009823085eb 0x2ee4431811b0aba 0x215442d86db0596 0x20c2ac80b50d2e) (w 0x35bc0ef884b0692 0x28ec1e9886304b6 0xb2c0c186431772 0x1aac36d87a510aa)))) (q (q (q (w 0x150c0ef885b0d2e 0x4e42580b50ab2 0x215423d818301fd 0x4c04481df10b6) (w 0x4e2a1884b0ab2 0x22a08dc7450d2d 0x21ea009cf350026 0xaac150423183ba)) (q (w 0x72c76886cd0446 0xcfc13c829e86d7 0x1952196c32d05ca 0x9741e5c58d1d32) (w 0x1d841968331102a 0x8a411386cf0f7e 0xc340bf81c902f6 0x289c16582f50cf2))) (q (q (w 0x29f434b86db0e8a 0x36d432a432d8d3e 0x1efc17282e91b4e 0x97413186cf06d6) (w 0x71c553894b1476 0x29f41968125023e 0x1a5c34f8a270e8a 0x21cc44281c78596)) (q (w 0x774436887d10ea 0x26dc0d9432d816a 0x15442aa860f01ce 0x96c450831f007a) (w 0xcc440a8de51132 0xd1c35683430f02 0x297a0d9c8910672 0x229c33c830d0626))))) (q (q (q (q (w 0x226c0b3831d0226 0x1a5c3a2888b1126 0x2f6c6eb43d585ba 0xfc1ea84ef2032) (w 0x9744508a290aaa 0x205444c817502e2 0x21ac3c087fd0662 0x11a634b86db1122)) (q (w 0x225457290190abd 0x156e27784bf17b6 0x1b3c08982270619 0x11c4240808909d2) (w 0x1d1416580ff02f2 0x5e651d82630d2e 0x11fc44f8c470111 0xc34072822908e2))) (q (q (w 0xfc1ea81670226 0x82c0bc88991452 0x156c18e88a71de2 0x28ec450825b04c6) (w 0xcf40cc81a1154e 0xc641af82a508d2 0x224c44d854305ba 0x1d14355886b1116)) (q (w 0x228c34b86db0366 0x20c19688910596 0x4c4158c25016a 0x248444f40e583ae) (w 0x25ac11082290b22 0xd7c18783231b4e 0x34b40728de50562 0x1a5c3a286db0366)))) (q (q (q (w 0x2d419688910596 0x4c0eb8083184a 0x3b416d40139056 0x132417e8a5b0222) (w 0x15bc2558fe681cb 0x203a088c791089e 0x1eb47e889cd01e2 0x1a020d0c8e102f3)) (q (w 0x164c5ad881d088a 0x35da0d9c53b02d6 0x16541f68677089e 0x2c741bf83a511b2) (w 0x125447080b509da 0x13bc4f883d30342 0x37446bb43a58fb6 0x23841f883ed11b2))) (q (q (w 0x1ebc3ed84ef13e2 0x2d444781a70e0a 0x14ec0b583a50226 0x374447343d5892a) (w 0x329c5fd88d91796 0xf542ca81b3103a 0x1c143d78681088a 0x44c099888f034e)) (q (w 0x1c843ed84ef074a 0x14ec0b581a1016a 0x2ec447341b3892a 0x23641d485b70c8a) (w 0x26dc1be8ca707ce 0xdfc1df84ef0982 0x3d42768b3d0b7a 0x19c0d988ab01de)))))) (q (q (q (q (q (w 0x2d44f8853b07a6 0x6ce0d0849511c2 0x355a1d2c567111d 0x5ac44781a70226) (w 0x109c3dc89c1092a 0x150c27780b511c2 0x1c0c6e343a98366 0x203c089888f016a)) (q (w 0x1ee44e088d50752 0x13bc05a88e1084e 0xe921d4c1b30a86 0x2c0c0b58d95088a) (w 0x125405a8bc90b2a 0x1f6c0d985430342 0xe961d48b3d0226 0x1c143d789e91db1))) (q (q (w 0x235444788710e06 0x2d407788ab15e2 0x44c3ed81b30a86 0x2e8450a88d9167a) (w 0xea41d281a10b26 0x1b4427e43d5892a 0x109c223809b012a 0x1e0c3d7896f0862)) (q (w 0x237c05b870b0e0a 0x150c05a88d71152 0x2364089837f0366 0x34c1e983a50e4e) (w 0x80c447813110a6 0xf5433183f70342 0xe961d487db167a 0x23841d28c4b0b29)))) (q (q (q (w 0xea439381b30342 0x1e144cf89a08343 0x13c427986ab0db2 0x2d446b88df0f8e) (w 0x113c0d080890a42 0x286c0e841b38bee 0x1b443c48095132e 0x49c3b88a331abe)) (q (w 0x300c1be43a58242 0x164c61b861d0b32 0x111c1d243a991c2 0x23ac5158b4f1712) (w 0x2d446b88a911be 0x27ec0d080890a42 0x12a47f343a58d56 0x23ac51583a514c6))) (q (q (w 0x1e640d08089016a 0x27d21d2c6ab13f6 0x18743fc85fd18ba 0x239c1d488e3074a) (w 0x6ce46a88e10366 0x14c424d8d010d71 0x19a438789710ad2 0x113c5b5880d0c26)) (q (w 0x2d4473882111d6 0x1a442e1859309a6 0x684044838511c6 0x1f121d2c1b306fe) (w 0x176c1be848f0926 0x164c34883a5186e 0x6cc1bf838511c6 0x6ce0d0808911c2))))) (q (q (q (q (w 0x2d41d2c4450f8d 0x11d43d443a989de 0x237c4718ff71632 0x33dc2c88c8311ae) (w 0x108c227844b11ce 0x101c071819709de 0x238463f8089190a 0x17642c8861887ab)) (q (w 0xea44708cf716ca 0x16446408bee88d3 0x2374494888e8927 0x11a424984c9a032) (w 0x214c63f80890a86 0xf5446c88e1190a 0x160c3e3869f0f2a 0x222234c0b509de))) (q (q (w 0x32144298c7f0992 0x1e541ea88d911c2 0x13bc2c187c70d3e 0x148465a4493816a) (w 0x12c43eb44c991c2 0x11ec38b447588ea 0x381423a87a90eda 0x235c46f84550926)) (q (w 0x160c20380e3032e 0x29f427780b50f8e 0x31fc04486870d3e 0x3d52249c46911c2) (w 0x381423a87a9076e 0x124c4738cf70992 0xf5446c846911c6 0x235c46f8c7f0112)))) (q (q (q (w 0xea4071819711c2 0x2d43e38583080e 0x1a7c585879509de 0x11a623d838e87ab) (w 0x16b446c88d30112 0x161c04444758a42 0x16b447088d908d2 0x2f2c3aa449386ee)) (q (w 0x124c22788e70c4e 0x235c46f8cf30e36 0x1a7c3ca85430b22 0x13bc2c187c7088a) (w 0x352c4d64493816a 0x11142c185430993 0x2d45a988e70f8e 0x30640f144fd89de))) (q (q (w 0x13f43d484a506fa 0x235c46f84230b22 0x38c0cb88dd11c2 0x239c2c184070a86) (w 0x13bc05a87c716a6 0x2b24125902283c7 0x3fc42e9424b9966 0x11d22adc4b10952)) (q (w 0x156c3d48a330e36 0x1e54203824b0112 0x1a7c3e383a9130a 0x13bc67b85910b06) (w 0x2d446b88df0b5a 0x2364071819711c2 0x223223ac8eb0c5e 0x1164419851b03d6))))))))) (q (q (q (q (q (q (q (q (w 0x160c2a180e30f8e 0x13bc05a88e711d6 0x6043628cf28a37 0x15fc0e888dd022e) (w 0x34c042888f2032 0x2fcc22088530b22 0x146c1cf898d129e 0xea41ea870d08aa)) (q (w 0x13bc2c186ab0f8e 0x2d446b88a911be 0x45e47388d911c2 0x1fd41a586e511b9) (w 0x92c45b80891a12 0xebc2c88b351066 0x11d467b83ad08ae 0x1f1c1ea81170f2a))) (q (q (w 0x2d427788d90d3e 0x235208bc0e311c2 0x22340f788330ada 0x1c342c1854301c6) (w 0x23741ea88eb0d56 0x92e44780b509de 0x1ea425884a90fad 0x236408b90191c0a)) (q (w 0x7bc419845108ae 0x238446b88df0ef2 0x92c29080e3032e 0x160c3e3840707aa) (w 0x19c208bc0b509de 0x61432b87fd05d2 0x24c4e8424b859e 0x1bc4125812d0d8a)))) (q (q (q (w 0xebc3b68a33100a 0x11ec3fa8545003e 0x1e543e385830d32 0x1aac386869f14fa) (w 0x29b427e88d8803f 0x4f446a801f11ba 0x22467d85190d0e 0x235c45488df09de)) (q (w 0xffc1bb8371016a 0x409c46c401f822e 0x2394702858b03c6 0x1624290811706ee) (w 0x12a4329858916f6 0x235c46f87a90962 0x45c07183ff032e 0x13bc2c1801f0a42))) (q (q (w 0x4b634f8a7d016a 0x4b422a84c911cd 0x2d427787c7088a 0x4b608b80e30aba) (w 0x2fec07181eb0ef1 0x1d5447341e3822e 0x1f1c0f1883308b2 0x38c2ae80b509de)) (q (w 0x148c68e41e3822e 0x293422b854514fa 0x38143e385830d3e 0x239405a88d711be) (w 0x8b452089fe8497 0x409c46c84510122 0x16442f2824b0b5a 0x188c6464091816a))))) (q (q (q (q (w 0xffc1bb80910aba 0xae453040918d0e 0x189c35a834b1a12 0x2d422788e7192e) (w 0x92e08b80e30aba 0x189c35a85e71b09 0x293215cc55d192e 0x23942f284931c0a)) (q (w 0xb3e08b83d307d2 0x188c47285e51509 0x283421088e30c26 0xae44738455059e) (w 0x1ec222824b11b2 0x78c27780911066 0x157400f812d11ba 0x13bc3e3811701c6))) (q (q (w 0x3940b1401f816a 0x38e05a82688123 0x57a072ca7d0d3d 0x11ec53f40398072) (w 0x28dc45c8be8822f 0x5b444e412d843a 0x23dc470812d1296 0x28d41a4887f0672)) (q (w 0x78e1568c04825b 0x21408981b11869 0x13d42ff84d68363 0x92e44b88a7043b) (w 0x4b423c89bf1f59 0x28c4de843c84d3 0xb3e2e1863c8573 0x15fa1a5c1830f3d)))) (q (q (q (w 0xf6c59743a9811a 0x25fa1eac5ad1512 0x3ae42bf434b8696 0x17403381bc88af) (w 0x124e4528b6288eb 0x1aaa15cc12d0571 0x7ac64944a99eae 0x210478a88428993)) (q (w 0xd6c23744fd9066 0xcc015840d0e76 0x3cc25083730276 0x14642318bee8a33) (w 0x1cec55884a106e6 0xac20684430a62 0x4b4079813b0066 0x228462c88428943))) (q (q (w 0x32142508b328a33 0x110c298840d0156 0x3cc09d802b0066 0xea442444a1825a) (w 0x11c4089821d114e 0xd7a10ec4a10112 0x27ac1a480811b1a 0x75c415828d029a)) (q (w 0x103400280ab043a 0xcc22185310a6e 0x206079813b0056 0x2042318f391379) (w 0x14c439d840d1562 0x4ec01580330886 0x23a2040c12d01e6 0x11bc39d421d855a)))))) (q (q (q (q (q (w 0x127c1bb83730276 0x110a146c0f30102 0xac019800507fa 0x37ac09d828d158a) (w 0x20424f84bb06ee 0x331c36e428d81e6 0x12ec25e812d187a 0x1424f837707fa)) (q (w 0xa3401580330886 0x4ec0408d730156 0x5dc2f7403381e6 0xdf401f83d11572) (w 0x834101820f0422 0x3294678813503fe 0x3cc4de8e850c66 0xcc24584e309be))) (q (q (w 0x10d47b74081825a 0x33443088d930bde 0x4b40ff820d0406 0x10d60f0883a851b) (w 0x872237c6250c1d 0x20ec49e8a8703c2 0x2dfc380421d9132 0x127e0e785810e16)) (q (w 0x2d40f088cb1081 0x1aea24fc085093e 0x228c45382290b8a 0x21424f888f113e) (w 0xa943c98258893f 0xf1c237800d093e 0x1114309841706fa 0x18421d860f046a)))) (q (q (q (w 0x122c14683f504d2 0x164c52e428d825a 0xf2468f860e88df 0x29c17c898107ea) (w 0x3cc089828d025a 0x4cc23780810916 0xa3601984df09c6 0x105c1be83c71431)) (q (w 0xbe44c083f50c1e 0xa34096848b014e 0x4cc04084e309be 0x3dcc57e428d8066) (w 0xa2c0968f1d0f26 0x9a4030860f0bf2 0x86410883f51566 0x122c079828d042a))) (q (q (w 0xcc27181330102 0x1e844d188ae851b 0x110c1fa8773117a 0x3cc0898133051a) (w 0xa36040803309c6 0x3be407589a30439 0x2040898a19131e 0xf1c55680310fc6)) (q (w 0x138c015840d06fa 0xa3409a89b50916 0x4b401984df01e6 0x26d45628a788103) (w 0x12e40798961026a 0x137c27180810d1a 0x7b40de40eb8066 0xa363d08772843b))))) (q (q (q (q (w 0x4cc5628a7905f1 0x12e4079896101d6 0x137c27180810d1a 0x2a3431b40eb8066) (w 0x184c2e287eb010a 0x18343de86930afe 0x80c5628bbb0f6e 0x83c1088d11128a)) (q (w 0x4cc74d8773041a 0x12e407989610226 0x137c27180810d1a 0x181c35743c98066) (w 0x1f1a20bcbbb1592 0xd2c79e446f9be2 0xf4c08987c70ac2 0x105c015846f0886))) (q (q (w 0xac22284630886 0x11c41e4813517ca 0x1a3425c80f312c2 0xcc26f84e30102) (w 0x10621a5cd5501d6 0x331c35983510692 0x75c09a80250056 0x1dcc66f84c6804b)) (q (w 0x3ac1a580250266 0x137c271868d0972 0x3cc019808112c2 0x22640ef885a804b) (w 0x3ac66080248103 0x2dba012c03309c6 0x1fc40e780eb9cca 0x14b43dc87b31382)))) (q (q (q (w 0x150c30985591056 0x17c030853d0c1e 0x1114558808507e2 0x80c308434b968a) (w 0x3eb44de834b03fe 0x2ac41f88b450056 0x3cc08980250912 0x96096803309c6)) (q (w 0x1e342c58ac70cb1 0x11c401587e91156 0x78c00841ff81e6 0x1dcc45587b70f1a) (w 0x29f40ff84428023 0x16446aa8ac90d3e 0xcc2718025092a 0x229c2e18a0a8697))) (q (q (w 0x2ad419b858b0452 0x228c4d38e65113e 0xf2644788a1105a 0x170c3eb8b9d1091) (w 0x210c27e858b173e 0x8a434f8b0b03c6 0x249c0f081ce882f 0x284c20b446f908a)) (q (w 0x105e34b87450452 0xea642081e10751 0x2d424fcb4d0afd 0xf2423783a9082e) (w 0x1a4c35587eb0e1a 0xd2c00282b915ea 0x137c23881131f5a 0x12542c8848909c6))))))) (q (q (q (q (q (q (w 0xd2e09680250066 0x4cc20b8ef9093d 0x44c00883a908de 0x1c3426f80f308e2) (w 0xfcc6aa8ac90d56 0x125401285910696 0x1e843d340118066 0x44556873b0882)) (q (w 0x122427180f30226 0x4b4019834b07e6 0x29f40ff84408023 0x138c00889bd0d3e) (w 0xfcc6aa8ac90912 0x125401285910696 0x2872008c12d0066 0x295c57787d70cd2))) (q (q (w 0x443b9889f0056 0xfcc1be8d551592 0x16441a5853107ce 0x3cc23884950912) (w 0x4609680250066 0x3cc3b9802b0fd9 0x94019801109c6 0x21ac0f6805a83ff)) (q (w 0xfac294837d0a92 0x2aa4187844307a6 0x165444c84710fb2 0x1aac3d286931016) (w 0x16e096888f1146 0xd2e15f82290619 0x1d14271811300b6 0x44447889f0d2e)))) (q (q (q (w 0x7fc0028135004a 0x16e019848b01e6 0x223c089834b0ad1 0x1d142ca805b0cd2) (w 0x16e012889f0d2e 0x2147058e651195 0xc3c35188a683ff 0xc2c5cf85c30697)) (q (w 0x16c4b082291e2a 0x3cc08988a303fe 0x1a5c3a288a109be 0x223c44f869f1616) (w 0x16e01280330022 0xc2c2e186890695 0x295c3eb82291e2a 0x1d14450847112c2))) (q (q (w 0x7fe34f8b0b0d2e 0x9a455689b50ee5 0x227c02d81ff0916 0x138c26f80f30226) (w 0x223c00880250066 0xf6c6d5405b825a 0x404c2d68d5518ea 0x34d20ffc4e309be)) (q (w 0x37c67982df065e 0x14bc294830b061a 0x1a5c52687a50e8a 0xf1c65985890d56) (w 0x36ac11083d3075a 0x226c23883d5161a 0x122c2d688991126 0xd2e50886b084d3))))) (q (q (q (q (w 0xcda1e4c2210542 0x39941e485bf0b86 0x228c0ff8269010a 0x44c2458aad137a) (w 0x94450888f0022 0x138c26f9013088a 0x9a6096803300b6 0x16443a88bef129d)) (q (w 0x1aba1e4c12d06ee 0x12e42dc83c90c7e 0x9a434689610b22 0x137c079805b2026) (w 0x44012803309c6 0xc457a823480b7 0x9a601980250b22 0xf265b184c915d1))) (q (q (w 0x6f423a80570885 0x14ac26d8df2837b 0x6f40b7823103aa 0x6f61e481d7016a) (w 0x1e940de805f1675 0x1409a86ab0e1a 0x3cc02d84710226 0x138c34684b9097a)) (q (w 0x6f6019801109be 0x162c34f82cb1c39 0x22ac3f4878d115e 0x11c40de83fd1736) (w 0x138c346837701e6 0x9a4564801109be 0x6f601285910066 0x1bc0f58f9d1649)))) (q (q (q (w 0x4b44de80a30572 0x9a6089845683ab 0x4b424589bd0925 0x16c008811304d2) (w 0x9a601984e3037a 0x1ad40a6849d06bd 0x26f441583490322 0x6f424580250022)) (q (w 0x3cc00281350066 0x341c096826903ae 0x157a1bbc03309c6 0x75615c81d507d6) (w 0xf2641a8fd31075 0x75435587a503c2 0x4423883770a86 0x138c0de848b00b6))) (q (q (w 0x3cc00281350066 0x4cc77c41d584d2 0x150c59943778f42 0x15fc04287ec87ab) (w 0x138c079811306ee 0x75402d80250022 0x138c22040118066 0x6f42458011137a)) (q (w 0x22ba008c12d0066 0x1fa43c6872904ca 0x3cc00880850056 0x122c0ea81ff004a) (w 0x9a405a8033037a 0x9647889008023 0x4b4270850b1371 0xfcc0c685408067)))))) (q (q (q (q (q (w 0x6f60088d2e80b7 0x24da0eac01109c9 0x276c5d68b770306 0x192432586130b86) (w 0x289c5738a09054a 0x1a7c34b86a91616 0x10dc04285971566 0x87459081ba83ff)) (q (w 0x1654764837d0216 0x17c02b81ff13ba 0x16c0f684cd00c2 0x3c920ffc12d1792) (w 0x2d4114830d0596 0x1aac38683a916c6 0x9f2134c69f0daa 0x227c44788910452))) (q (q (w 0x9a634f86d504d2 0x10fc55684630272 0x4b45e4805b03fe 0x23e40c182f483ff) (w 0xdde44f88e31272 0x23f41d4ca511201 0xc342e182cb1912 0x223a1edc2290b66)) (q (w 0x2d446e88d51346 0x2c2c36a837707b6 0x2f241bf81130d3e 0x4ec09a801100b6) (w 0x4e46434377800a 0x27742ca8349180e 0x2f2408981ff06ee 0x4d40ea8011037a)))) (q (q (q (w 0x4e609680050276 0x16544ee837709c9 0x445e4813907ea 0x2d7a0dec0050276) (w 0x1ab43c9800d04ae 0x6ec10e8341068a 0x6f423c837d0216 0x4e403383eb00ba)) (q (w 0x1409d813503da 0x9a4590405d825a 0x6ec10e8987141a 0x1dc1f5805b03da) (w 0x17c019405b825a 0x142c1f582b900b6 0x53c0aa8153131a 0x44c008805d09c2))) (q (q (w 0x4b400281350276 0x301c1a4819080b7 0x143c0f6818d025a 0x7b41a481ba80bb) (w 0x174096898d00ee 0x1409a813b029e 0x7b41278c2a80bb 0x4e6002813502a2)) (q (w 0x3f20a7c12d1871 0x1bc15e41538946 0x3dcc0a781bb00ea 0x4d40f681510272) (w 0x1e4a09cc12d000a 0x7b409c8169165a 0x4b402e8005026a 0x6f639282688273))))) (q (q (q (q (w 0xd2c50441d581fa 0x6560968591032a 0x103c1be89eb03a9 0x3d3405481c100d6) (w 0x7b41af807504fe 0x12547cd406b825a 0xfbc798819483ab 0x6d429e4195800a)) (q (w 0x11ac7dc83d083ff 0x6540ff81c118e6 0xa94085814b03aa 0x42400682511a5a) (w 0x4b40f6814d06be 0x1dc7b081c0832b 0x7540de837c83ab 0x1a5c513829f04b6))) (q (q (w 0x6f609681ed0226 0x289c2178e710541 0xe6435586970f0a 0x27e41be83d106fe) (w 0x3f40e0807708d6 0x2a46e78195037a 0x1ac0068d2d04a2 0x4ec089835f054a)) (q (w 0x53402e805b03da 0x4e408581090296 0x1ae0968005026a 0x2a6380829512ed) (w 0x8ba035c34900d5 0x289c6e789371cca 0x2d42bf41398d2e 0x232c44f414b911e)))) (q (q (q (w 0x10bc44a4195926e 0xdfc35589370f0a 0x27e40a581950b7e 0x6f61af82a51b9e) (w 0x34b41af8251048a 0x7560b581ed063e 0x24dc33c82cb1121 0x5340e181ff81fa)) (q (w 0x6340b58113061e 0x7b415e828b037a 0x754002823302d6 0x7fc0c841bd8226) (w 0x70e089830f029a 0x7b40e181bd06bd 0x1ac0c6834902d6 0x1409d813500b6))) (q (q (w 0x4e20dec1130296 0x10841be87251266 0x42c006819508d6 0x273c0b487f7035a) (w 0xa2c1528059037a 0x373c0a581c306be 0x19c0ea81ed02d6 0x44c02d83490276)) (q (w 0x4d402e806b031a 0x32033c12d000a 0xd7c7a680c30fee 0x31a061c12d03da) (w 0x6420cac15106aa 0x324084803f180e 0x6547a680c3001a 0x16402f81ed00ce)))))))) (q (q (q (q (q (q (w 0x1ac0c6834903aa 0x1409a805b00ba 0x30aa02ec12d0226 0x19e0f6831f056e) (w 0x714330818d01f9 0x17cc03b8a5d0376 0x2cdc288898d0a1e 0x144e786410fee)) (q (w 0x712035c12d0212 0x1fdc4c68d4700ee 0x4b40848005008a 0x13942ac8152808b) (w 0x143c40481690786 0x1ac022837106e6 0xaec159800d0212 0x4b40a781ed1ee6))) (q (q (w 0x373c0e1814a808b 0x5ac02f818d018e 0x1e4c15980750376 0x53c022814d02a2) (w 0x7b402d805d00ce 0x44c002813b026a 0x3f40c84045825a 0x279c4578bb51fa2)) (q (w 0xd244558203061e 0x114089813303da 0x18a45eb405b829a 0x16e096805b0276) (w 0x2514114811b0615 0x394c728813b1592 0xc3c08980091b2e 0x83a02ec12d0632)))) (q (q (q (w 0x18a402e40678266 0xaec232405b80b6 0x4b41be405d83de 0x1d6096898c80d7) (w 0x139a03bc12d1451 0x4b44d940c3825a 0x52e09689b8826b 0x32007c12d001d)) (q (w 0x4b4004400d825a 0x53e0968c7e8013 0x33da0cac12d17dd 0x4b439541ad825a) (w 0x70e0968972837b 0x32120eac12d18e5 0x4b46ad41ff825a 0x9160968812845f))) (q (q (w 0x1f32128c12d15b9 0x4b45664257825a 0xa2e09684dc84ff 0x2ab215cc12d1b39) (w 0x4b43ee434b825a 0x8ae096822a86ef 0x203a1bec12d0ff1 0x4b437a43d1825a)) (q (w 0xfae096871487b7 0x33321fac12d15a5 0x4b44644417825a 0x10de0968fac8843) (w 0x3ed222bc12d1f45 0x4b47c84465825a 0x11be09689f288d7 0x2de223ac12d0dc5))))) (q (q (q (q (w 0x4b45024479825a 0x127609688868927 0x366a24fc12d1379 0x4b466b44a1825a) (w 0xdb6096836c898f 0x394a264c12d1d09 0x4b40d544db825a 0x1376096872c8357)) (q (w 0x2a2a26fc12d0b0d 0x4b475444e1825a 0x139e0968bd689c7 0x5da27ec12d1fe9) (w 0x4b46854177825a 0x14ae0968bc68a37 0x2c52297c12d1441 0x4b47114537825a))) (q (q (w 0x157e09690288ab7 0x2d0a2b3c12d1bb9 0x4b480c4569825a 0x15be0968b568adb) (w 0x1d4a2c0c12d1de9 0x4b47c94587825a 0x16e609686dc8b4b 0x5e22f1c12d0f25)) (q (w 0xcec774412d825a 0x5d40b888150d8a 0x88c1138bcd0596 0x179e08e8e8282f3) (w 0x129c0708bcf090d 0x26c1c28a490952 0x3862bf86ff0096 0x101c0a3901b0291)))) (q (q (q (w 0x107620e842e890f 0x213444b812f148d 0xf5627783d4894f 0x4a446d45ef914e) (w 0x99452645f3920a 0x1866476836706c6 0x18965e480111ec9 0x62c0df4627829e)) (q (w 0x32dc21b462983aa 0xd941b38aca8c67 0xd941b18f8a8c7f 0x396072863e86cb) (w 0xfc4312839f0c65 0x164c5f18dd28c67 0x243430e8619121a 0x18fe47680e50c32))) (q (q (w 0x16d2072c0e511d9 0x18fc48582291356 0x2a622dac36706c2 0x1ac21b3c36706c2) (w 0x243c1b183611c66 0x164c2b343618b6a 0x18943ab84de86c7 0x37fc3b345b58b26)) (q (w 0x18fe24a83f104fe 0x1f2c3d28365120e 0x17cc2da890b06ce 0x186407285ff121a) (w 0x23b41b089031126 0xd8631a86d881cb 0x1aa1b2ce4516a1 0x31dc0a743678822)))))) (q (q (q (w 0x235a2f9c5fd1666 0x6040e840e581ca 0x19a463d4095812a 0x17fe53f86790d32) (w 0x19222f9c0fd0be5 0x46437f461988ea 0x176e2ed85be8c6b 0x1f9a320c48900d5)) (q (w 0x63a321c96d1d6a 0x9fa326c53d1af2 0xe4c0ed46538912 0x160a0edc49909da) (w 0x367c26b46578a0a 0x3a340258fae8cc3 0x1d143f98571061a 0x2eaa333c0e51382))) (w 0x19de07285470a8a 0xdfc1cf86850111 0x2cf45bd85368d13 0x68d8b26)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(9,121506504794145),(15,14563565622),(17,515043509127709532471063355532),(18,12766263911571834994770),(23,9187541518080613662834),(25,8006855315719552426126),(26,127558852821160),(28,55616823422429918951276679),(32,954875282531164297),(34,86321797415051),(35,977373488317800582),(39,104576326557677773400432651),(45,72844606683779739640062098),(46,1085480220675416200),(51,7932879158553416450186),(52,936862535705043083),(53,14228750536),(54,1450038),(57,60149335686491133622616095),(58,119311441690777),(59,14832853192),(62,62871706577759590912499848),(64,119856968712225),(65,16175046689),(68,1753174),(69,121506571231262),(71,9150512881256066441231),(72,4969749967081199627422144073482354),(74,10551947481160811274251),(84,91282754853914738222686225),(85,14362542231),(90,442401),(91,1288072926284996630),(97,7933045819780329840787),(98,66498631664601462463430801),(101,702640708854734870),(106,16617236399593237087901235419493253126),(110,409868250168680467),(112,18943588250979731433760804757630607382),(113,131955220480054),(114,67),(115,534854176828936409132123234440),(117,1657456613932236830),(124,123323789556871279865020458),(125,579422739617679909790434885779),(126,995415378846400626),(127,50583642456090),(128,1053962164874338334),(135,954879131560116373),(136,562165912425303196434465659302221768572962),(138,132506923434160),(139,522480784801194034),(141,311),(150,124259512541298),(151,14362542103),(154,9150666051479267770566),(155,1657386792527913033),(156,8855491110952751022102),(165,977397681265098894),(167,136903762043084),(169,66801195282514881545879698),(172,4462667441652123926058495919726737),(178,534850550051423518200377278598),(183,119857236664347),(185,136904902672565),(187,1121495274805854322),(188,2332742053813929896458838541090845),(196,1825580289944514897476308764278790),(200,66498963705985443386523794),(201,127008761233547),(202,9187559541275551695048),(208,120410952581174),(211,1288047087694594070),(213,1121523864255914168),(214,132506923507916),(216,157240565883023),(217,71032472089717540651261975),(219,544997684231725112),(222,1121516718302879858),(225,14832836817),(227,19109944599301335621813346263277756444),(231,1288047087694561294),(232,1288047087694594062),(233,1540279456911474758),(234,121510733349021),(236,1085470876638576673),(237,8486470658337264525426),(241,508963386432938001),(243,48383813427217),(249,80273610948643),(254,91819019944070),(255,136903761952921),(256,98416089710726),(257,124804368777350),(258,9187406389748276551695),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(267,9187532489988154687602),(269,132506990534801),(270,8117274542246364086412),(271,194621209362531),(274,13208413748962376736809),(277,14564335804),(278,193519952724000),(279,968387729405624455),(280,981870486713802783),(281,11275657350),(282,15436406918),(288,1612345298024603689),(289,846743254090383385),(290,1040449725315334286),(291,69823620530027545866322034),(293,1117010360835227670),(294,132502694854686),(296,986402131404865678),(298,614090803631881119930512515220),(299,986400482003206258),(307,264949393987766173110248816646),(308,1035947770727260182),(309,14905446625006609326090),(310,11544125578),(311,986406526094942232),(315,1414190210337841178),(318,11437499272096353927190),(319,120410617757896),(320,129207784669357),(321,10551947481162623213590),(322,11142914413087824150566),(323,132506990379184),(324,515044717463179285298995609736),(325,977399330801049742),(326,657604719695413281),(327,136903963025522),(339,43432857034778),(348,8523382166934332694682),(355,19109863487005265641663498873737625634),(359,1657452763560935472),(360,11289920813158069854226),(361,11289920815357093109778),(362,99517816004722),(363,12081062034),(364,7342772080645354432000200985559082),(365,124258908258418),(374,856725237389638849465598566430),(375,132506923581628),(376,16443154546),(377,1121517267991232626),(378,4243016879569862082582),(380,936862535235272838),(381,8670960626972396986483),(398,136903694655641),(402,1121523315305160857),(404,126453501190160),(405,117110606110834),(406,1080949680193675295),(411,62129386946608),(421,132505379938511),(429,2040049),(430,7932933201199121899654),(432,508966687450996768),(433,1058472920723611762),(434,8080619772916675043462),(435,130306356633800),(436,12027736546106740891654),(437,3367566349224661081091790306551469954692210698),(438,1058470171944542347),(439,14794739153262386675778),(442,118210990121095),(443,986398279892820082),(444,1040450275608043655),(445,120410953392282),(446,1121526064285810802),(452,19109822912281631034617071769791774734),(454,12027664488512367419398),(455,846849518089030855946956030024),(456,12027736550504451858438),(461,544997684231733304),(462,30238918754318),(464,3357573164031870754841),(466,14026473504),(467,75263159357832243644145800),(468,108208010949533258513596454),(474,247615513354708236595070492701),(484,104580126825650490355998736),(485,67133519155187911042231414372339908647),(486,136903291977842),(488,986406526230118514),(490,136896848830553),(493,1121499673657581682),(496,12175256455500821782538),(497,262473514573395310948597170186),(498,12175328519691929477130),(501,8892393620046274076817),(506,98967590625448),(509,579422437386274564424498511987),(512,103365301502086),(516,1058472916428152946),(517,1855545174051389472),(518,113813212414094),(521,111611974221965),(522,828755250907422865),(523,986399382491603098),(524,435806883542358030672054009992),(526,55497297290311987246705503494408912910),(528,9150670554528199868616),(531,193520221224992),(533,481935193277063238),(534,1504246261309063182),(535,1504246261309030414),(536,1504245711217672206),(537,117269494126184688160931874),(538,981863889644036127),(539,1085484072322023622),(548,11326751249810657181730),(550,517972787932479526),(555,9150670554527864299720),(562,8670956116774760267930),(563,55497297290311987246705503494409019410),(564,6937391256114866212516770131591240),(565,8080642294766793973914),(566,427411269541433626037819477481425268195334),(567,69823546729544850863652978),(570,132505379938449),(572,4482848325663525781442146834940040),(577,12470404365078758055954),(578,65289410557456870878118033),(579,209530010150096005081521412084636491548285924710367238),(581,118211795902578),(582,118211795427475),(583,120410819158130),(585,8043744285425212391538),(586,120410953375858),(588,118211661160562),(589,120410684416114),(590,66800678634040638034854036),(591,116562259992721),(592,8523382166934332252302),(593,981901281160478835),(595,64683139677545058846113822),(596,47834259308566),(599,113652751966364216383176756),(601,8523382168583599734931),(609,121510196109427),(611,1085496717511106767),(612,968390482009923719),(618,1558296054712582170),(619,1540279456911474710),(620,1540279456911376406),(621,98967590600871),(622,986403230782185611),(623,1040455773166665935),(624,8154447287105919041651),(625,1067469673812541582),(627,101716369547399),(636,4464580488031405129753),(638,136904768585881),(639,1117024664621293736),(643,2434136767347830231678982132613144),(649,75263491412736369298186390),(651,111611974123661),(652,10552591531646619222038),(653,1058466322848104590),(654,299615948062349129858532524064),(655,131957100290162),(660,1558296054712647754),(661,8892389113699881304244),(662,193520221159456),(663,9187473961886441472114),(665,1058466323318284403),(667,1058472920589369458),(671,11585073224685896048666),(685,614091105900292572029103235270),(687,103915124400275),(688,136349643120670),(689,1540278906819895321),(690,136905640812658),(691,129207784661199),(692,71032472535644278411550834),(693,12765628834750780792858),(694,1058466323519627468),(695,75264155662188648540119154),(696,10551929453568162258958),(697,43432857034774),(702,193520221225040),(703,17594266599438),(704,132506923270320),(705,6174736416),(706,1585329197147226129),(707,8154420248466060157078),(710,194620672491619),(711,194621209395299),(712,15705333875),(713,129208120270962),(714,15705358563),(715,15436898419),(716,129757070663794),(717,103366442352694),(718,1666451723256750181),(722,64987289796530653948436616),(723,15052993573043837698114),(724,120410818887794),(725,134155586912370),(727,59485062437019639940397353020015870024),(730,1058472920455176306),(732,65288340659811394471993479),(734,134154512908402),(742,1117027411990839411),(744,136353804386393),(745,931039717331005828323848421448),(746,2028404386284037923462673126735878),(747,891425031574052344718489354278),(749,1085494517279801510),(750,1032476752812825342963425402906),(753,101716369547403),(754,15703916587),(755,11437526309087280939033),(758,1117024664621465800),(759,540494633689096222),(760,8855486620552029077654),(761,9187564036078750515314),(762,1117024664621220008),(764,134705409843314),(766,16712114290),(767,616528899539132577154924429334),(772,13208337187767973437495),(773,16443416690),(780,1085497266796888209),(781,1693419988130136120),(786,127008090284239),(787,1121523315238363340),(788,66196068168295132548989075),(790,1080994218401956012),(792,1693419987324829752),(793,8892389116448727556303),(794,247715573772009497),(795,1657386792527921232),(796,1657386792527921200),(797,1657386792527724592),(798,1657386792259289136),(799,1058466323385409650),(800,986406530055766216),(801,2454441465010640245104871907622946),(806,990912328102019210),(807,70730241089747271422132338),(809,986406530189967560),(811,66526627758105),(813,1693419988130267224),(814,1693419988130267192),(815,136905641074802),(816,3813563557349565451057300626683036591835922438),(817,986406529451376754),(818,1103499570611110003),(819,71946777681972486200700469567958466566),(823,1675403390463148084),(824,1675405039931916340),(825,13872496542212319518776),(826,1017933926604423282),(827,35365286531787805273161780),(828,30790016974870),(829,136905037152370),(831,544983387359035417),(832,3246987262537337356310),(833,3394610785512663023642),(834,396364600662482975),(836,8523328116583991533599),(838,8671010166568364720242),(839,124259244089458),(840,1058473471284658290),(841,413),(842,66528238829624),(843,432),(844,517963990832963606),(847,420),(852,416),(853,428),(856,424),(859,134155184078957),(862,113652751966364216383438932),(863,4169360520860974448654),(864,32438948806682),(865,124259646742642),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,3449143),(875,941365585442832528),(876,6174670880),(877,3547451),(882,74962293133148819010527347),(883,1058466322848489614),(884,124259109585010),(885,14499591230488700059682),(889,1414189110893436978),(892,3449113),(893,3514649),(894,3547417),(895,17594266632214),(896,131956831289383),(897,10551803340134145040406),(898,3383583),(902,3514655),(903,1062978720179503218),(904,3318049),(905,14647165183078376472610),(908,1085494517279621265),(909,3187015),(910,136903694680178),(913,963883580156223566),(914,8523377665534265466995),(915,986407080079966322),(916,56628540162062),(921,936862535235256395),(923,3186995),(927,9150553451042148909079),(930,3547447),(932,297135834677144667480610062360),(933,9003029041347177382002),(935,14832697501),(938,1117025213504659571),(940,1693419988129865753),(943,7969961827575354515570),(945,66526628151328),(946,14647165200672710262850),(948,10551947481162623221791),(949,13355929156955451023419),(950,14942313105852063088706),(951,80273610948709),(952,15052993570294320398402),(953,80273610948638),(959,3383631),(962,3514703),(964,3187027),(970,3449175),(971,9187460451637516640371),(972,3514711),(973,515045622238861879591110434838),(974,990912325082046578),(977,101167217901728),(978,3514715),(980,247616118703174372530829410332),(986,3023201),(987,1080944184179867760),(993,3383655),(994,124258907996274),(995,5906235424),(996,11585073225236054728730),(1000,13245271208861257801798),(1002,414374601393700881),(1004,136904365719666),(1005,986407080079450226),(1007,136905036890226),(1008,6775032974612055878588697816588305),(1009,1058472919313989746),(1010,14942159955973921456143),(1012,1053922586415644778),(1017,10551929453568162258970),(1018,12618090910408166268998),(1019,65288783476248604570755208),(1021,132505043869801),(1022,32989308665882),(1023,1049459124130234482),(1024,986406529921523826),(1027,537328847096122237376208683148),(1034,58827899101234),(1035,12617969311018801094687),(1036,136903963148402),(1037,62128581705807),(1038,1040445877024571527),(1039,10201022497),(1040,136904970133618),(1041,50033148035101),(1042,1058472919582457970),(1043,3948067152569081397327),(1045,10470162465),(1048,12618090910408166268950),(1052,1040450275071164439),(1055,8892371099300700741833),(1059,3221569574),(1064,810742502202212376),(1068,282270278373146871828672757766),(1071,1116941091468476446),(1079,132505983885488),(1106,287),(1109,80273610948662),(1111,80273610948666),(1112,100953866267494516076961806),(1114,8080601732130087682126),(1115,1085494517682217105),(1116,14161445043),(1118,981864992377716826),(1119,3394610784961363705887),(1120,7822338331537795268742),(1125,56628540211214),(1126,1504245711217672223),(1127,50032946708506),(1151,1121514518004048022),(1156,32989308600346),(1160,7674638252319962136712),(1161,284752505349182113926925770781),(1164,927840490828922958),(1168,9150666051479267647654),(1170,981902372550991895),(1173,13208332681419566997559),(1175,1080981568514555993),(1176,36573843430029008950460454),(1179,17044175241230),(1183,126454038577185),(1186,1035926881885814886),(1188,1053941280395296874),(1189,517946946456313882),(1190,1080962878159519856),(1191,74962256293718162583183475),(1192,8080367507011749019670),(1194,1116991675178483832),(1197,129206643695786),(1202,9150688560678224183411),(1204,1058470171139219594),(1205,136355213844595),(1208,1099007517198532722),(1210,113813011112078),(1211,1360149212691685393),(1212,827042477460455760500823244872),(1213,614090803520885369427733446712),(1214,8296332496021207130562548075782162),(1217,1058459725644046478),(1218,3449209),(1220,3357703783266283421725),(1221,16174653555),(1223,9150666050924545441822),(1224,13872496542763753201752),(1225,1035947767907999771),(1226,66527433523256),(1228,927827287293026326),(1229,11437499272096421175318),(1230,118211795632242),(1231,1504253408134668358),(1232,454634856505781752285016908601761049657410),(1233,409860003831472150),(1234,1067473522573025395),(1235,131951059673118),(1236,8634058125577939419334),(1238,1117025213437550707),(1239,544999334170386520),(1240,1058466873409683663),(1245,544997684231667760),(1248,3547423),(1249,1360143716006101034),(1250,8043748803866770071667),(1251,8670956116770867437683),(1252,129754990026866),(1253,932355637073027214),(1255,128102769434758),(1256,10551947470165694996494),(1257,11437373171306787553299),(1258,1360145915297792014),(1259,1360145914559447054),(1260,7637848342013284106256),(1262,1017932277471658098),(1263,118211527385238),(1264,72846340956976084891861126),(1265,9187460449436949430387),(1266,1288059732078305294),(1267,12416606354),(1269,986376289861714060),(1270,8634067138824910782578),(1271,1121523864993988761),(1272,990912328974811250),(1274,1121530463808848073),(1275,1585317101915709472),(1276,131955220938833),(1277,3514721),(1278,517964540790104090),(1280,707150362641645626),(1281,72544183235002225486200862),(1283,3416379),(1284,1360215745761771534),(1286,1040449725382910154),(1287,120410416455834),(1291,136904365981810),(1292,136904768684146),(1294,1099010266179010764),(1295,2547999),(1297,117658147283078),(1298,136903694655602),(1299,3547439),(1301,136353803870262),(1302,1589819052812550214),(1304,1121530462063755417),(1305,14315123807345938333762),(1308,4169378512716945301518),(1309,517946396431958042),(1310,1058473471284396146),(1311,13824868367),(1313,3416411),(1314,968388282987126926),(1317,132504909906065),(1318,58830449360938),(1319,1053963273782313099),(1320,13208413754460270542886),(1321,486447589735653418),(1322,411077715929231053555777610326019267510278),(1323,1053905541636317214),(1324,1053959970750283865),(1326,127008761233542),(1329,1585333595462623264),(1330,48384350666774),(1331,8892371093803142553798),(1332,126454307012635),(1333,10552519480644684996622),(1334,986405980031524979),(1335,85768014356507),(1336,132505715417264),(1337,8855414550312466382990),(1338,981904029939548275),(1339,129207381868717),(1341,136351858401432),(1342,3449203),(1343,63779392602162),(1344,6494024117452704669832),(1345,8080646800016091431062),(1346,517973337956999210),(1347,126458467663911),(1351,1630427866859126843),(1353,8671010164919097753807),(1354,1121520566325100658),(1355,8080637785666051260531),(1356,1612345298024710199),(1357,3416435),(1358,3246987262537337356302),(1359,1360145915297710094),(1360,14765432946),(1361,455612715245090992391564951686),(1362,120958427046002),(1363,58827831918618),(1365,11544125583),(1367,129207784136843),(1368,1058466322848465038),(1370,1657391190909968401),(1371,986401031893262490),(1373,53199119357154349924098187),(1374,129207784521866),(1376,16376365117),(1377,14764908605),(1378,134156593750236),(1380,1040455773166624934),(1383,544999332492271641),(1384,7969930299079226622057),(1386,409860003831472142),(1387,1612398074918617126),(1388,14765490293),(1389,136903694557298),(1391,3481963),(1393,15839494325),(1394,129206509478058),(1395,3416427),(1396,10552519480644684996630),(1397,986362543550120025),(1398,1540278906014588953),(1400,8670956121169920614514),(1401,14765490285),(1402,1040455773166624902),(1403,136903962894450),(1404,1085497268072218825),(1405,1666447868322136114),(1406,1098998170074448028),(1407,702611573675876394),(1408,1121520566794903666),(1409,1058466323049865370),(1410,8892393613450479476850),(1411,1040445326866129038),(1413,3449191),(1414,1040449725315760270),(1415,13824901135),(1416,58827899101210),(1417,1085481323207401670),(1419,9150670557827942711496),(1423,8080646800015419990166),(1425,1035945575932190859),(1427,136903694680169),(1428,9187577558973267247304),(1429,50582836731921),(1432,15839494205),(1433,136903963377778),(1436,1121515068901204082),(1438,986407080079573106),(1439,129207314784410),(1440,968391028141899890),(1442,1058466322915647686),(1443,66196436616743308373516302),(1444,136905573990569),(1445,118211594494102),(1446,79168461332495),(1447,66526292607008),(1448,120410617782426),(1449,62128313196576),(1450,1585317102519705677),(1452,66499000275189672045895722),(1453,8634067138824709456076),(1454,16926990841650492131713038),(1455,132506990739625),(1456,1117012560395837527),(1457,10552519474047615229974),(1459,2028466291749516060052333485178886),(1462,8634112117636982063142),(1464,1040449725517127830),(1465,32040297801453765893636102),(1466,136355549880457),(1467,109416420787241579843117086),(1469,129207784661197),(1470,129207784562893),(1472,132506923425937),(1473,1657386792527921231),(1474,29922832695026112912244742),(1475,1121531008933756958),(1476,1585333594590093344),(1477,66498963705985443386458250),(1478,55616491349509745386070151),(1480,10552591572331100192800),(1481,508956791510655001),(1482,118761685926023),(1483,113813010128967),(1484,1058466322915647623),(1487,108203325485551235583762470),(1489,8486466158589753508040),(1490,1585329197416046624),(1491,103915124400158),(1492,113812741693455),(1494,13208922725540399218746),(1495,981870486579789856),(1497,1080977166172635168),(1498,517946396499173398),(1499,128653330300961),(1500,11585037213481465954335),(1501,1121528264047395029),(1502,1058466873409683661),(1503,1121530461929537689),(1504,11437373169657520209951),(1505,120410818969754),(1506,103375480398456633684475911),(1510,517972784979566618),(1512,10552519508132475691030),(1513,131955220422710),(1514,7748434218219788238904),(1517,846738858258849840),(1518,16174776493),(1519,1504264403250921486),(1520,226505569992736),(1521,1974445),(1522,968388282986668167),(1523,8892389113700082729166),(1525,1040455768401371274),(1526,2068998919981883390543564107759622),(1528,120960977551387),(1530,132506923532469),(1531,544757697290793403921059741836),(1532,118211594018951),(1534,14462706768234112671750),(1536,14831714336),(1540,132502963167313),(1541,1666456664415027250),(1542,70427898814747242860322966),(1543,57181517660198),(1544,1585329197416120397),(1545,1099010816002031788),(1546,119850391568398),(1547,515045322516402917370529644678),(1548,1085494518957662409),(1549,1040450275608436886),(1550,132506990485703),(1552,132506722107537),(1553,500915750973232424705161973518060919259202),(1557,101166882226333),(1561,1085496716705767562),(1565,1292580927314640918),(1567,118207567044679),(1568,1630361895557636173),(1576,127008761258150),(1577,132505110978665),(1578,10551893412126692392977),(1579,1040450275608019079),(1583,8523382168583667310797),(1585,15052993575241854238749),(1587,128657693171867),(1589,98967590600762),(1590,118761684885527),(1591,1666466566462398514),(1592,120960977158219),(1596,1121523315238314134),(1598,1121523866068074712),(1600,1121523315976560841),(1604,136904768684185),(1606,15839494301),(1607,14765236333),(1610,1612416766616059942),(1611,132505916514461),(1612,129207381631133),(1616,16376365229),(1617,10470252679),(1619,130306826453197),(1621,129756399468732),(1622,53199119357155448965939336),(1629,66497856829283426775498896),(1631,13872496542763753201751),(1635,16376488109),(1636,1103511116020621519),(1637,534852967607865303783185719431),(1644,247614002861602096447494873094),(1645,6775032974612055878588697816588302),(1648,11142108172536653242382),(1649,11275657359),(1652,132503232192542),(1653,1058460275534078091),(1655,9187564043225576104141),(1656,1058460275534569670),(1657,14315123812294747291714),(1661,136354006221005),(1663,8634058129426230091926),(1664,12685041810),(1666,132506923376816),(1670,13355924648406880313355),(1673,120960038035644),(1674,1040449725315375251),(1680,1067467474789310662),(1681,1121528813870317752),(1682,936862535436583047),(1684,1504246261309030431),(1686,103365435662481),(1698,10551803340134145040398),(1700,136904701575337),(1702,1099010266178748593),(1703,62871780292669494613074056),(1710,1085481323206942862),(1711,123615100291544634567647238),(1712,122407096840658888262115334),(1713,1585329197415661585),(1718,11142914413083662532622),(1722,262466865186225991416331493382),(1724,120960977551507),(1725,1044962122311016591),(1726,9150666051479267508390),(1729,62569475050789542951002254),(1731,103915124400182),(1732,8117414157133615882380),(1733,70427603630808318149271692),(1735,15532703509397612847191),(1736,932325396946477110),(1739,101716369547318),(1740,465523393786755840861655188370248951742470),(1743,2028471242300489109506482273075206),(1744,111829918476942290041921591),(1746,1360118426768850985),(1747,11437499272096421175334),(1749,69823399137573463825432678),(1750,549957784193497929607120731413282958934050),(1751,1044962121573064870),(1755,127008760782983),(1756,66526628208720),(1757,9150666052579047956630),(1758,13356289444925774839850),(1761,1049453076279795854),(1762,1040450824827379878),(1764,1049465171377447046),(1765,1035947225669755014),(1766,136901614207006),(1767,13825605647),(1769,129758144512172),(1770,62871706577752443885592712),(1771,113260167282715),(1772,131951865233435),(1775,846853145309220564801958363154),(1776,15839232093),(1777,9002839832431151603742),(1778,98967590600734),(1779,136902956515442),(1781,995415378779332754),(1782,65289410570967669760229511),(1783,8117346603139205382289),(1786,12617359453),(1789,224308023312483),(1790,810742502202146832),(1793,12618608887587232473170),(1794,1053968764360220726),(1795,9150553451042148909206),(1796,1058466873409249419),(1797,932325396946477086),(1799,13577348635934797389872),(1802,7969898747490334834833),(1803,103365435777184),(1804,129208119345182),(1805,111610900471954),(1810,1035941169831927838),(1811,9187577554025263374508),(1814,1117024664621359272),(1815,1630362445917470779),(1818,8671005660219421343883),(1820,9150666051479267770541),(1822,896308694488260742),(1824,8117414155484147122321),(1827,2332724718724998253256490438705158),(1830,88520417067036),(1832,124806650757288),(1834,1062978718636040331),(1840,136903225057464),(1841,7674777890850203615367),(1842,131951059410974),(1843,7969961829221534875678),(1845,127001244287006),(1846,8338838141910135947288),(1847,14631002247),(1848,126457662259239),(1852,14765465781),(1853,136903963377845),(1855,1630433370859986986),(1862,11437373169657520111647),(1863,103365905481785),(1864,119850391560219),(1867,66498483964537087903039633),(1870,1053968764360220730),(1874,132506923434129),(1875,2892057),(1877,15052930516600733884422),(1878,66196547657538609962229900),(1880,222109000056931),(1881,8117382631936224346265),(1883,1612345848116297783),(1885,1040445877024596103),(1888,1058466873409659027),(1890,117570471193471488694116358),(1891,65288783413198209518993543),(1893,1085496717511073962),(1896,117570471175457090184601610),(1898,10588949044705781800982),(1901,1558295504352665629),(1902,64986551913254707258335368),(1909,75264635318065312367788238),(1910,70126183868681498328629382),(1911,132506722099345),(1912,1396182408629731369),(1913,767614100285683726121861111835),(1915,810742502202245148),(1916,10201727009),(1917,1010267275124060900622499700743),(1918,262474119626695491017844785186),(1919,111829881506892948957519927),(1921,122407096840672632358789126),(1922,503637843795665278203456558679590902759458),(1923,91882384153824787821821968),(1925,886440030384621484793053626398),(1928,981868287690530839),(1929,85765799551007),(1930,13208386729564038815799),(1932,75264524642109967228846280),(1933,1288047087694594065),(1934,15235260584),(1941,1080977169930895409),(1942,1288061931101593622),(1945,981883686357368922),(1946,10470228001),(1947,132506923622569),(1949,1117012562408628251),(1952,79168729767951),(1953,98967925956720),(1954,1085496717980836013),(1956,65289853400915678338375816),(1957,10847144912193310744582),(1958,101166680875153),(1960,132506923270261),(1961,981888633891168346),(1964,132506923581612),(1965,8671005666816961405067),(1967,199018785882147),(1969,72846414748459278966317201),(1972,1288072926217846806),(1973,1085497266461343889),(1976,990878240020267153),(1978,515045322516402917370663878790),(1981,8670987639219748421766),(1982,117657945448506),(1983,119860592492571),(1984,75264635322574959376261330),(1986,119857170497679),(1987,136353803870266),(1988,119857236893723),(1990,12322934004626561294350),(1991,8671005660219421368459),(1996,56825306493165181198278796),(1997,120410617389210),(1999,203417369329699),(2002,13208337187767570735142),(2003,132506923581629),(2004,1035941177348661382),(2017,1044962120431689863),(2018,15436406927),(2020,1058466322848080019),(2022,86441553675610017862246425),(2023,118761685377159),(2024,1017933926738837618),(2025,12765561280206010277919),(2026,1558295503815794717),(2027,136904970092658),(2028,121510397894811),(2030,12416606359),(2031,465522895143708307142464802077541291606022),(2032,990912328638890130),(2033,1080983771161509969),(2034,131955220676623),(2036,1080983764852793371),(2038,1558361475654434842),(2041,435807185773817442327222927495),(2044,131955220422686),(2045,131946831798330),(2047,136349106503713),(2048,55497419007054343473973257905663180870),(2050,846776247560437913),(2052,12322906976431257542670),(2054,132506654998697),(2055,1504311682318065695),(2058,11142315362309506523184),(2062,1932087675817869326),(2064,104576326557677776622018591),(2069,10551893424771143295001),(2070,100953386305342292135370766),(2075,1585333595194130464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253226 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8e03585371835 0x374c1b88f451c71 0x188c38783e9005e 0x164c347868d0d46) (w 0xfa624584e8805f 0x39404e80970d89 0xa9c0288ed0813b 0x1114399468d81ca)) (q (w 0xba408b46a389aa 0x745f6411785c2 0x12a4279804b02fa 0x11ec34c857f0dfe) (w 0x2f9c5fa42e981ca 0x1ab627a90368d4f 0x8b235ccb4f114d 0x3b4467946bb89ee))) (q (q (w 0x160c386844b012a 0x1b7607286ab0f8e 0x15d467983b10855 0x112c5fe43b181ca) (w 0x49421684310d92 0x394355857f0f0a 0x10c6353852a8857 0x14ae1848a1f034d)) (q (w 0x19ea353c49f19d5 0x19f403546e38822 0x22140ee88a28de3 0x53c1f6827e8deb) (w 0x1c562888b3c8e17 0x1ce28d80731689 0x1aa38bc3390661 0x75429d82fb0922)))) (q (q (q (w 0x1cae0ea853a8e43 0x107635587850839 0x2bd4396c4711815 0x179e11485e68e67) (w 0x1b442fd80210545 0x394202877107c6 0x228c7f289368043 0x17ee1a48d2c880b)) (q (w 0x109c17183b70ced 0x26143d7861b0c62 0x1a0429587090e0a 0x4c4274473b834e) (w 0x99e07282668e83 0xa365c0e50d95 0x394367400381ca 0x1b4607286d08d9f))) (q (q (w 0x1ea23a8c0e51845 0x3943b2475381ca 0xdbe072836e8eaf 0x28ca3b2c0e50ed9) (w 0x3943b8476781ca 0x1b1607286c48edb 0x25f2364c0e50d91 0x3944d0477181ca)) (q (w 0x1e060728d608ef3 0x29523c1c0e51abd 0x3943f2478d81ca 0x1e4e0728ed08f23) (w 0x3b122eac0e50ba9 0x394631479f81ca 0x62607281888f43 0x3c0a3d3c0e510b1))))) (q (q (q (q (w 0x39428e47a981ca 0x35607280d48a3b 0x169a283c0e50a0d 0x3941da45a781ca) (w 0xe260728388876b 0x11b2163c0e5058d 0x394679446d81ca 0xdae072836a8f5b)) (q (w 0x4420e3c0e5038d 0x3940bc411181ca 0x38607280e082f3 0x1c72072c0e5090d) (w 0x2c02244878646 0x5ce1a18172808b 0xed20a9c1531bd5 0x29d45b843b583ba))) (q (q (w 0xfcc128471d8c4a 0x2140518d6c8f67 0x11041e284e48f77 0xf1626180770726) (w 0x130e0948c3b0fe5 0x1ef64738d631065 0x4423589df0879 0x1f2e29e85410972)) (q (w 0x1f366e581c30879 0x20b444f8ab5114d 0x156441547d79146 0x28c4f5882a8fbb) (w 0x15e0eb87b300ae 0x4421d89df09b9 0x122423587b307e6 0x3994054832888d7)))) (q (q (q (w 0x1502054c0a30f76 0x192a194c3f308d6 0x2a41a584371b92 0x1a5c5138a09054a) (w 0xca43d98085000a 0xfcc2a0853d0972 0x2a415c82468153 0x12e4194800b152e)) (q (w 0x2a61f985410a7a 0x20b444f82291471 0x91e30e888f1146 0x23ac5158a2d14c5) (w 0x1cc1bf8dc90d3a 0x91c044834b086e 0xdb42fc841b0ada 0x2a4030860f104a))) (q (q (w 0x11c429e85430972 0xca40058a970a82 0x1ecc04280a300ae 0x2f8215cc00507e6) (w 0x1cc2b884450e0a 0xab43da863a80e7 0x20cc47387bd08b2 0x184c04482b900e6)) (q (w 0x1843078825048e 0x11c429e85430152 0xca40058a970a82 0x1ecc04280a300ae) (w 0x15444f8405787e6 0x183c71a859709c6 0x17c03283f306da 0x194c1a5406180ae)))))) (q (q (q (q (q (w 0x144ba843f0d8e 0x1ce02b805f07e6 0x2d344218bcd1069 0x1aac38681d11e36) (w 0x4a45a681d08147 0x4b459140a98e1a 0x15c0b580a3048f 0x91a15cc0610b2a)) (q (w 0x91e02b80610b2a 0x29343be861507c1 0x179446a86d11c5e 0x22a470288e511ce) (w 0x1aa457381290242 0xce41e286b48653 0x235471783350c26 0x5ac70288e50bca))) (q (q (w 0x2b9c34b86db00be 0xcd603080570d52 0x1b442e38eab0899 0x23e44568bad0452) (w 0x258a1e2cbcd11fa 0x34b477885f113de 0xa5c18783390f1a 0x369c165894b0a7e)) (q (w 0x220c43182291476 0x231c4a3895711f6 0xcd408f8119078a 0x74400c83290112) (w 0x1d1436d8b0b0226 0x1a7c37f870d144e 0xae412386ab0d2e 0x5ac02485210846)))) (q (q (q (w 0x15c0308073031a 0xe2c00c8dde852f 0x22436685d50f12 0xb2413c87990556) (w 0x1ca4423812d05c2 0x2f343608b110d56 0x224445182650452 0x226c44588a1113e)) (q (w 0xae62ca8521111e 0x4a4194c2f51e25 0xae414b80b50112 0x634039804902d6) (w 0xcd602b8061048e 0x8a41e282cd0619 0x24dc47c88fb0132 0x2c2c34b874505ea))) (q (q (w 0x14fc1b5446b8d3e 0x251c47d88830552 0x72c1e28a09118e 0x1334235811f024a) (w 0x289c36d8b0b066a 0x1bd412386970d3e 0x1cc15c8297016a 0x5ac024842300c2)) (q (w 0xca2030c057031a 0x2d4094818d02d6 0xfcc0308b0d0112 0x16f2039c05700be) (w 0x293c262858713ce 0x20ac79a84a1091e 0x2c34511818d0016 0x20940eb800500be))))) (q (q (q (q (w 0x18402b806507e6 0x162457d827e848f 0x1a7c4508a7d06da 0x224414bcbcd0596) (w 0x5ac05a824700e6 0x15c02f83f312ea 0x91e238827e80e7 0x223c4ba816b052d)) (q (w 0x15c448805f07e6 0x1dc27186b4852f 0x2a9c19c82bf0b52 0x224414b8e6b1622) (w 0x17c030897502d6 0x1bfa14bc3f300ae 0x5ac25086ab0152 0xfcc0308b0d0112))) (q (q (w 0xa5c039805700be 0x2a4247827e8153 0x15c1f9805f12ea 0x235456089088153) (w 0x11c433284c30bca 0x5ac005827f00ee 0x1cc221837f12ea 0x1845868089052e)) (q (w 0x15c054805f07e6 0x5ac12384c28153 0x1cc221837f12ea 0xfcc5868089052e) (w 0x91e030805700be 0x91c5a7869d11d5 0x16dc271856d1992 0x2a41b6860f12b6)))) (q (q (q (w 0x10fc044844500e6 0x17c0308b0d0886 0x15e1f9805700ca 0x80c02b8ec11ef5) (w 0x1362030cd7900ae 0x125429d40658852 0xb34362876680e7 0x3e92054c3090ce6)) (q (w 0x30fc52842478b96 0x395461942978736 0xb6a15cc45b0c3e 0x267c2d343299fda) (w 0xcd609184d30ee2 0xdae1d784071b3d 0x1aec2c1804b003a 0x1ebc0ef89e50fe6))) (q (q (w 0x47426b870d0d26 0x2e8a08ec6ab0f32 0xf74686436d9626 0xcc40288332878b) (w 0x542a380d487bb 0x51c213822d0772 0x1d0c37d89fb0292 0x2d74184852b0096)) (q (w 0x39206ac11903be 0x109c11680150302 0x27ec0a481a713ca 0x4640ef86fb0e1a) (w 0x151c3288682802b 0x1b141b782d30302 0x40c37686ef0e6e 0xeec00b80d7096a))))))) (q (q (q (q (q (q (w 0xb8c0ef8149028e 0xedc05487a681af 0x8b40c0801b0a8e 0x1ee40d389e5084e) (w 0x35c37b86fd0e0a 0x1d64318830b05c6 0x35400a88110e86 0x5628281df0232)) (q (w 0x2a6491831510ad 0x1865cc83f100c1 0x35e42281e11145 0x40e23881d51361) (w 0x712184c5930f89 0x2d1a1f9c079069a 0xb1c5424429889e 0x20c42bb89fc88b7))) (q (q (w 0x1aaa0e5c1cb0392 0x18ea235c385203a 0x15243f5886b191e 0x3fe436c86930a86) (w 0x90c42644b59146 0x10b420186d88973 0x10b63558785088e 0x111e3b384fb0b05)) (q (w 0x1e4c36e84fb0ecd 0x130e355870d012a 0x1d3a26ec50f0e9d 0x42c0354485890a) (w 0x151e78988908a57 0x161e43481df114d 0x3cd40458ad9159d 0x2d40ef85870ac2)))) (q (q (q (w 0x228a2c3cf350692 0x26541cd85c31dde 0x11c3af8e0a8b8f 0x2f9406880cd0046) (w 0x172e2848b38808f 0x36ba023c047093e 0x8a449f86250d36 0x46c6d346158442)) (q (w 0x1e415880470c2a 0x2d418783211b9a 0x33c2023c1d71df2 0x1704313859108ba) (w 0x884114893f073e 0x4fc18646159df2 0x1d1409fc2cb1b4e 0x228230ac6150d2e))) (q (q (w 0x2141368a9f15ca 0x3d3422e8d8300d2 0x1aa30fc697144e 0x1a946f2865f0bd6) (w 0x17ae0a78a250d42 0xb5616a85650b79 0x36bc44f82290c3d 0xad40688d8b0492)) (q (w 0x382c24c82d51bca 0x17ac22e807b1b06 0x207c0238f4d0c2a 0x2d40eb8ef91e6a) (w 0x22c2023c58703be 0x1aac19b87850b86 0x2e9c6e683da8493 0xa84110824885ab))))) (q (q (q (q (w 0x1a5c4658a27127e 0x228c7fc82d5040a 0x37941af81d9054a 0x11c44a80b5174e) (w 0x77c6e681d71e6a 0x3cd46e684150b0e 0x77c0eb85871df2 0x2bc43ed8f748493)) (q (w 0x7542ca814f1002 0x3f4096856f0aae 0x399a150c5cb17ee 0x2fdc55d84bd0a12) (w 0x15f42a181c1038a 0x24fc63c8023088a 0x5043a2813f0452 0x2ed434b87af0226))) (q (q (w 0x3d3418782a10d26 0x84c1a280790562 0x3cd440f82490432 0x77c2c380471df2) (w 0x2d2011c0b503ae 0xc841af4047838e 0x11c42a4141856a 0x213c42e835b10ca)) (q (w 0xf6a124c197109a 0x3cd4124831b0682 0xd240a042d58046 0x3be40eb82d510a2) (w 0x24da16ac0231e6a 0x344042835d0226 0xa8424f84c9019a 0x3d3442a81830b96)))) (q (q (q (w 0x8641a280790562 0x216c0eb824905aa 0x213479a8ef904de 0x29ec7a642498046) (w 0x264425580fe8543 0x114c00e8cd90392 0x91c2bd8579089e 0x17144dd85b31196)) (q (w 0x2c2c349880b0452 0x16d428f42478d3e 0x184c387886285ab 0x2f7c31d900907a6) (w 0xb5442b809f089e 0x1fac3c2824710c2 0x217426686930d56 0x21941af82a510b6))) (q (q (w 0x1054428834103b2 0x9bc42680b510d2 0x3be412482a103ae 0x39b20ecc0231e6a) (w 0x1dac13683f90bf2 0x184c03d806f1c0e 0x1ad43598bf70226 0x215c07e82831cf2)) (q (w 0xd2419582a110b6 0x1cfc49b428390aa 0x33c10680850932 0x94e24f82531a9e) (w 0x16f4150c47101fd 0xbdc73c82eb0a86 0xa0c2648253064e 0x1aac358870d15be)))))) (q (q (q (q (q (w 0xcac42a818306aa 0x9bc42d81d70692 0x9244268f351df2 0x1aca0ecc1d90046) (w 0x11a124c11312ca 0x3cd40cb884f10ba 0x94e011884d03b2 0xaec5e6858110c5)) (q (w 0x3be40c1825310ca 0x2d479a884d0692 0x8c137885b03b2 0x168c3664023903e) (w 0x97413186550d8a 0x2e140ecc1f70596 0x97413185d484a7 0x1a5c36d83331212))) (q (q (w 0xd62c9803484df 0x24da141c6c90ee9 0x83216ac2f5161e 0x8a175c133008a) (w 0x3e1465642f78bf6 0xfcc6f78d8902ae 0xc6435a8c6b0522 0xc6e2a1834906be)) (q (w 0x139c03d89df1181 0x32b406380cf0bc6 0x6440858157029a 0xfcc007432186be) (w 0xe4c0564327820a 0x70403d806f00d6 0x5347e78f8509d6 0x644190810b02b6)))) (q (q (q (w 0xd241af8319064e 0x75c01182f7015b 0x56c7e743278a86 0xcce03c820f038a) (w 0x34423a892112f5 0xc3c0e2810b02ae 0x44c76a81b0866f 0x2e40d4807502c2)) (q (w 0x136c096833700f6 0xccc72884e718d6 0xd7c18c8323061e 0x2c7a05cc18d0316) (w 0x16c7658abd00ea 0x11c5e687b70fd2 0xfd4096876f03e6 0x379472884e718d6))) (q (q (w 0x8c18c8197016a 0x6a60c6818b02d6 0x2e40d48ff3041d 0x2d40c5818d0aee) (w 0xd7c193854305ee 0x305a05cc02303ae 0x1ac27583bd0726 0x56c0ab814d09ce)) (q (w 0x1ec03c806f0216 0xd7c05c81c11c82 0xd242a181d70046 0x1acc02d89648173) (w 0x7cc0e385590f6e 0x31ac004812d0ede 0x2d46f285e31ca2 0xc6419182f7032e))))) (q (q (q (q (w 0x8c0eb834906be 0x32b40ea8332829b 0x6a6107803706ea 0x7540ab89df01a1) (w 0x1140c681c10376 0x8c0a680790352 0x5360eb834906be 0x414314850f1c29)) (q (w 0x8c1a4814d0262 0x574274414d83ae 0x2e2c7cc847901ee 0x4c4082800f00f2) (w 0x12140c841a98016 0x5740e18dd48363 0x6c60c881b100ea 0x6d40a9849f01a1))) (q (q (w 0x56c0ab84e9015a 0xc640d481b10216 0xa844ee415386be 0x7cc4a68183008e) (w 0x22bc3b982030ede 0x16c0aa88bd041e 0x6a40a98133008a 0x8c0cb835f0632)) (q (w 0x53405c82f703ae 0x4cc5c6405b8692 0x1d42ae8d888173 0x4c476e8163017e) (w 0x13740e2414d8212 0x844022806f02c6 0xc6408480b9029a 0x2d40e3812c829b)))) (q (q (q (w 0x1dbc7288c6b032e 0x24007800d03e6 0x2bd45ed891882ab 0x91c07f89450aee) (w 0x5dc3e2895508e2 0x5547998183008e 0x24007876f03e6 0x3d0c6f28e51001a)) (q (w 0x65c266814d18d6 0xbdc0eb80b50046 0xd2402d82b1054a 0x3bdc0ee8de480b7) (w 0x574115807c82ab 0x18ac035407d80ea 0x2a040688293077a 0x1394107815100e2))) (q (q (w 0x1a52038cb9509d2 0x5bc07f86690aee 0x1254245823115fa 0x2674038415188e2) (w 0x54427481311fba 0xc3c5f1807d065a 0xac41af83231112 0x8c696815503ae)) (q (w 0x3daa038c1dd00b6 0x44c18541518c42 0x3f820bbc229052e 0x2cf41cc813100ee) (w 0x22620d4c4950e4e 0x22540d481011faa 0x5dc44f8e190c4a 0x1a7c3d287451616)))))))) (q (q (q (q (q (q (q (w 0x6a643586ab0d2e 0xb2c00982490cf1 0x2d4187807d0352 0xac41af8323114e) (w 0x34b40aa81d70a8e 0x1f6038805b0046 0x1c403e8be31145 0x16c0118d2d02aa)) (q (w 0x1c203ec34f00e3 0x144456d41a9868e 0x26740838d008363 0x3bb20ddc0e702d2) (w 0x382c50681311b76 0x24445f280cf0826 0xf415a84451ff2 0x14e41f688a083e7))) (q (q (w 0x66c44c8b11092a 0x1ebc2be85430a92 0x1d452581f30d26 0xce40d881bb09de) (w 0xad42a3803d10d6 0x1c402d81d71bca 0x83e011807d0352 0x15f41bd84ef01cd)) (q (w 0x1ebc0b5819b1f12 0xce40f986931296 0x37942a3803d10d6 0x6a4038805b03ae) (w 0x2d4107802300fa 0x3d6479b859683e7 0x2d2433e80e68423 0x228410881f30a22)))) (q (q (q (w 0x151c10782cb102a 0x1f40d48de5007a 0x16c01180b503ae 0xcb403ec0710672) (w 0x2f342a341f380b6 0x12f47f0816f176e 0x1d40738169020e 0x7cc0098a4b0422)) (q (w 0x55415a803d063e 0x16c01180b503ae 0x39e038834700fa 0x3f1411a80050831) (w 0x374a002c5ed04b2 0x193a0f9c6230b26 0x5ac0b78377141e 0x140f98bb71622))) (q (q (w 0x6ec0d8850f00ea 0x55415a803d063e 0x8c0eb8547068e 0x1f4038833900b6) (w 0x1d40dd400581ce 0x55401e831f1496 0x39c00282bb0352 0x16c01181d700e2)) (q (w 0x75c15d87a2800b 0xf601180050632 0x1418c81d70f45 0xd0c00240718046) (w 0x2204549887680fb 0x18ec7078445089e 0x1d444486930fd6 0x147c20d8a310c26))))) (q (q (q (q (w 0xcb455082f11392 0x1418c81dd00fa 0xf437a82a50046 0xc7203ec07100b6) (w 0x35f444f40e78a22 0x184c32a8e0f0b12 0x4c35986b50cd2 0x55645380b50596)) (q (w 0x184c70c8e0f113d 0x6a61a189c90a3e 0x1acc11982fd0171 0x29f40d4801302aa) (w 0x229c349869f0fd6 0x1f4448834301ce 0x8540eb8071054a 0x1bd401180050632))) (q (q (w 0x1952002c05b007a 0x189201ecef11dfa 0x32ea019c2450066 0x86410a82bd0106) (w 0x20ac1a0835f0212 0x75c0118319000a 0x139c01c800880b7 0x11414640398266)) (q (w 0x1441580230262 0x57c127835e80e3 0x38f4061407d863e 0x1f4007807f0b4a) (w 0x39bc038828d01ee 0x75c0df81c500b2 0x16c002882b0046 0x3e002882b0692)))) (q (q (q (w 0x20ac0c6818b0519 0x87428b841680b3 0x2a8c0af804300b2 0xd1401c8071069e) (w 0x14415802303ae 0x1aa021c00f00b6 0x58401d80291506 0x4cc01c807f00ea)) (q (w 0x10c0df81c500b2 0x20ac01181d7001e 0x37b2007c05b000a 0x13aa01cc50f0266) (w 0x8c3a7850f0786 0x1c400780051056 0xec26e81608077 0x20ac01181d700e2))) (q (q (w 0x1d3a01dc00f000a 0x75c007803b0072 0x3e002882b0046 0xacc67481e11bf9) (w 0x341464039856e 0xe6403540098012 0xd7c18f8008801b 0x20ac0eb834917c6)) (q (w 0x3c082805b0072 0xe6002882b0046 0x322419182eb1819 0xa44e7403b8a22) (w 0x19a021c16709d6 0xec0048043008a 0x75c28883231912 0x8c007810500b6)))))) (q (q (q (q (q (w 0x1c2004c0051056 0x105a01dc0230266 0x1a4c3f5405987de 0x399435a86130c76) (w 0xe406b808b134e 0x16e002882b0692 0x2cf424a8ca700e9 0x28344fc863a80cf)) (q (w 0x10441af8841054a 0x1d40ad822b135e 0x3caa038c61309de 0x26bc31d8d2913b2) (w 0xdfc1e485770af2 0x1c427484eb08e2 0x1fac3c287a500ce 0x184c33486930d56))) (q (q (w 0x3ffc26686b50d66 0x20d40e3803b0012 0x35c41e81d7001e 0x16c0f0882f0072) (w 0x20ac1a480b5032e 0xbe2004c023000a 0x3f41ba89df0726 0x71c00487dd0e9e)) (q (w 0x78441e882f106a 0xe401d80d700b6 0x2d4002882b032e 0xdfc56840058046) (w 0x214152842f0c7a 0x10fa004c0c901a2 0x13bc312400f893e 0x224458888a08047)))) (q (q (q (w 0xee2888b328073 0x28ea02dc23b0e91 0x3dc74b407182d6 0x41424684e900d6) (w 0x274366407d8262 0x21545e6886280ff 0x228408c82f4813b 0x224205cc09d179a)) (q (w 0x27604e80b90c6a 0x2e6275828b09d9 0x2472015c02b0275 0x1ac40d89571b8a) (w 0x19a42608543135e 0x3bc11982ff1c82 0xaec4af800701e2 0x1fdc277810902be))) (q (q (w 0xd7c05f83a712c6 0x1e44a481d70632 0x1e03d83491a5a 0x206c0358d251239) (w 0x30e2778543097e 0x5ac7b484411239 0x1fa445080c3037e 0x1e6426c837f000e)) (q (w 0x1aac27781130e1a 0x2fc4af87f702be 0xd7c06082bb0176 0x1e44a483190212) (w 0x2240eb806f00f6 0x1e1a48d2d000a 0x1102015c02b100d 0x2f445087cd0d12))))) (q (q (q (q (w 0x2394015815f006e 0x4ec0b1402b98ce 0x2472037cf4d0b72 0x13bc0e1802b1036) (w 0x3e640e2854300de 0x252415d810912be 0x140eb8f4d06be 0xae00383491a5a)) (q (w 0x1be0e1815d1221 0x334665805f0fd1 0x4a44cd85bc80f7 0x239445088fb13ce) (w 0x261430d8669061e 0x15f43dc87b10e8a 0x3f64037807b088a 0x75c7cc81c50a86))) (q (q (w 0x258c27a830f000e 0xac400280890646 0x34b401583191292 0x3f0c3f4407b8692) (w 0x704217805f06fe 0x1aac4ab85430f0a 0x257c27f81b71036 0x111424f8475123a)) (q (w 0x55c65680d1010a 0x13d4158807b0216 0xc8c18c89631292 0x2240eb802b061e) (w 0x1c1a48d2d000a 0xac403784848057 0x17e69683191292 0x33ec17f86990ac9)))) (q (q (q (w 0x12740b1894909de 0x24ec094805f1e9a 0x62c07a80ef1142 0xac0828d891f32) (w 0x75c1a48d2d000e 0x1e47280050112 0x1c43181df1141 0x210c0f088a0800f)) (q (w 0x348a003cbb7000e 0x14043a8402b8646 0x255c4a3896300bf 0x121a037c4ad12be) (w 0x31b407f407b8a22 0x11444140bb8dfe 0x44c09887030fd2 0x11c427480bd972a))) (q (q (w 0x1c3447d82cb14fe 0x28c4334807b0d56 0x239400385110646 0x1143f4407b9142) (w 0x1162748b950262 0x1acc15d85591721 0x2fe1a4835f1a9a 0x1142388a7f0cd2)) (q (w 0xb2c34b89c103da 0x1b32061c8e511f6 0x13419e87931de2 0x5b451d894b0a7e) (w 0x3261658f2d1a8a 0x257c77881771df9 0x19b4138834d17ba 0xc6453f86591292))))))) (q (q (q (q (q (q (w 0x30c238830f063e 0xb2c0648883008a 0x1c4a388c711f6 0x1d144e088a111ca) (w 0x1ec4b186970db6 0x1a7c58586a91536 0x3362388a7e8187 0x494365877b07c9)) (q (w 0x1b740bd817f0856 0x2474153809f0ae6 0x1c4a388c709be 0x164426688a111ca) (w 0x1d41ff850b09de 0x35e47d85ad0186 0x143c03a807b08ad 0x562073c0d70186))) (q (q (w 0xa9c44182bb02d6 0x11442a180c91086 0x27043a286db088a 0x247434b87c70b06) (w 0x251c46388fb01ce 0x258c45088e5000e 0x30c03a84ef00f6 0x2fc064888281cf)) (q (w 0x116442181f111f6 0xc3c4e087450db6 0xe6c34b87c70cd2 0x255c073895f135e) (w 0x1c4a388c701ae 0x1ec4b188a111ca 0x220a05fc0c309de 0x24ec69685490692)))) (q (q (q (w 0x2a844a4812d1722 0x1aac2c1870d0a86 0x165405f800717c6 0x150c1a483208187) (w 0x2b547e98883010a 0xaec2388499076a 0x2e444ee893b03e2 0x251c46388fb025a)) (q (w 0x1e9405f88a1000e 0x13bc2ca86ab0e1a 0x15d403740c38186 0x1fac28e84ef0176) (w 0x4b449d81830d26 0x255c061895f11f6 0x228400389470b2a 0x1be05f807b12c6))) (q (q (w 0x1ebc4d189f70985 0x4c40c740bb8d26 0x2cf40398a4f008a 0x150c05d893b092a) (w 0x1404312891d174a 0x1c4a388c709de 0x1ec4b188a111ca 0x1ebc47d806f017e)) (q (w 0x274449d40458d26 0x283403a808507ce 0x111448e86250066 0x1c02287c716a6) (w 0x1c3447d806f1142 0x2a844a440458d56 0x11142a1900d17c6 0x2fc00387c70b06))))) (q (q (q (q (w 0x2f459e40c380de 0x247405d893b092a 0x30c27785010c4a 0x1aac386804512be) (w 0x23940038947118e 0x2fc03d89631142 0x23ea022c8fb00de 0x24b409480071346)) (q (w 0x24ec45088e5008a 0x13d4243896280df 0x4a400386fe80f7 0x23944508045125a) (w 0x17341ad862c8177 0x1acc0858291083e 0x3acc0df81c10d6a 0x5b444181ed0692))) (q (q (w 0x23ec45080bb02d6 0x298c19e805a817b 0x1ebc3e4853f061a 0x1c243828a070daa) (w 0x5b479689130e0e 0x2f42a185591106 0x4f40038947118e 0x2284022892d0252)) (q (w 0x239447d82cb00de 0x2f60b5895080b7 0x239409480070176 0x258c27a806f1142) (w 0x150c02d83491032 0x2ea05fc045125a 0x23ec05f888302da 0x2f43f940bb9142)))) (q (q (q (w 0x1c21387b91382 0x2394022892d0252 0x1be05d806f1142 0x16c022807b1259) (w 0x1e0a022c06f09de 0x30244ca405b8136 0x474342406f8f8e 0x1be18a806e80f7)) (q (w 0x150c22286e31419 0x1c143d78427045a 0x16444508119039e 0x142420684df010a) (w 0x18941cf862709de 0x11443188e5000e 0x23ec1d088a08177 0x23940228863000e))) (q (q (w 0x46418640bf9276 0x23ec09688a10596 0x8a405f86970e8a 0x239405d859512ae) (w 0x228205dc04510c6 0x23944a388c700f6 0x2ec52c892d10c6 0x40ac450407b808a)) (q (w 0x239400386ab0e1a 0x1ec48e804510c6 0x208c2128fd480f7 0x60c165873a8177) (w 0x228408c801501aa 0xc540038947118e 0x1ec4b1850511ca 0x1d4a00ac04510c6)))))) (q (q (q (q (q (w 0x109c25883b7080e 0x26143d787590c62 0x1a040d387090e0a 0x2fe08c8505062a) (w 0x40dc213801701c9 0x1b543d781490616 0xc5438487050df2 0x43c72040178a0a)) (q (w 0xd247cd85591786 0x5ac0bf80170a32 0x1c4a388c7017e 0x24ec441807b12c6) (w 0x23944508119002a 0x5647d804510c6 0xee420384b10ea5 0x52481b84270eb2))) (q (q (w 0xc5437b87af1016 0x251c29086930a0a 0x218c03d8963000e 0x228200bc8e5008a) (w 0x218c00387051f9a 0x5c49d88e5008a 0xeec5da8676817f 0x52421387590c62)) (q (w 0x2fc37b87af1016 0x1c4a380171276 0x258c28288e5062a 0xb74022886300f6) (w 0x228200ac8fb002a 0x239400a80178232 0x239200ac04510c6 0x5e0228863002e)))) (q (q (q (w 0x201433782e30cf1 0x3a9c0a440bf8eca 0x2fc1db83bb045a 0x5c2828315132a) (w 0x114431807b12c6 0x152c4a3800711ca 0x141456780150a9a 0x114431807b12c6)) (q (w 0x258c282858311ca 0x1c022886300f6 0x1ec32b8962817f 0x30e003804510c6) (w 0x51c0ce81a50f91 0x1d0c39e86fb140e 0x2fc06188fb1336 0xc542828015002e))) (q (q (w 0x114431807b12c6 0x1bfa00ac00711ca 0x74226401782fa 0x14c52640458036) (w 0x8f46d240bf80a2 0x48426987708187 0x28642ef80768193 0xcac1a540d59666)) (q (w 0x15fc3cc806481af 0x1982032c7c70d56 0xebc00e804b080e 0x1bfc2bf85830f32) (w 0x24d43e386ab14ca 0xdaa072c6991176 0x160c3e389171166 0x15fc025801d00ca))))) (q (q (q (q (w 0x1aac3cc84d70dfe 0x1c6c3d6401d94ca 0x1e643fa83af08d2 0x39e35585830f8e) (w 0x9f2077c5fd198d 0x49c36840f78252 0xba446785a70242 0x2d4c4ac40e781ce)) (q (w 0x11543e341099236 0x7dc0fa82a2821f 0x4c62e1865a823b 0x3a44073804f15a9) (w 0x3e7c35587a511aa 0x13e23d86a91536 0x3e7c027812905d1 0x11ec3548a9b0b3a))) (q (q (w 0x28ac071404f8112 0x23541da887081c7 0x4a449288df1152 0x39e0b780890dfe) (w 0xd2a099c4f50a39 0x1474475413d8c16 0x1b620a3c8e311be 0x31544244149934e)) (q (w 0x2d3c38688a71246 0x23c21741558d56 0x1e1426988a71246 0x1aac0aa87c7169e) (w 0x4a40d988d8811f 0x2574070892282ab 0x7600e84f511a2 0x3863c280c90b4d)))) (q (q (q (w 0x55e2c786d10f81 0x23720acc18116cd 0x22a446a8871076a 0x2e24261415b91be) (w 0x27dc47a890111aa 0x1f820aec6ab13f6 0xbc044415f89de 0x4ea0b0c1130252)) (q (w 0x5a40b1803701e6 0x8e011808881e7 0x4ee64b8aa51ca1 0x5a616887910e71) (w 0x5a20bbc1fd1591 0x27420cec2e101b6 0xdfc6ef40018002 0x69e0c182a6834b))) (q (q (w 0x1f425184bd0321 0x1f60f584e90e4a 0x64627786251f0d 0x13bc27a86250111) (w 0x314429582548363 0x6ee29b8593147a 0x1a622e806912d1 0x1a2404289cb0269)) (q (w 0x1e140af4135926e 0x1a5c35587c71382 0x131c03b806082bf 0x123c20483088383) (w 0x10ea0e1c5930cea 0x19020f5c39508c2 0x7ce0c6853b00b2 0x30644d6864116b5))))))))) (q (q (q (q (q (q (q (q (w 0x11440af41fd8b22 0x167c2d08b8282bf 0x11c427a8816841f 0x26b40fe8b5b0112) (w 0x8665988b10842b 0x87607b82210b81 0x1ca115c55918e1 0x160c37f854302d6)) (q (w 0x8041018fd0845b 0x12542ac879d149e 0x73e09281ce8403 0x1bfa119c3d10111) (w 0x117c53340bd817a 0x13d405e4235872a 0x1bfa124c129048f 0x1b4202dc57f00b6))) (q (q (w 0x16e02d8125023e 0x8b2127c32f0619 0x125427784ed0226 0x22212ac625073e) (w 0x2d62124c2550492 0x24d436642598cd2 0x35d213ec1830f3e 0x27f481081210806)) (q (w 0x13ec02f428b8032 0x13ec3a8405f8fd6 0x113c5a98ba51712 0x9ec300428d841e) (w 0x15143ab426184c2 0x2cfc68282568523 0x1ad42fc8fa68527 0x8ca14bc61d158a)))) (q (q (q (w 0x1aa119c1130252 0x1082150c49f148a 0x1a3c1a5855b0726 0xfa403542a38b2a) (w 0x2e415c8393035a 0x2d0415041ad8546 0x210408c898310c2 0x14e215ec11311c6)) (q (w 0x186403b86d7052e 0x18742cc8d05022a 0xa5e2148966822b 0x1ab42a1844500c1) (w 0x30741b6406194c6 0x18fc30e81c1098e 0x17c3b141c187e2 0x36e202fc69316a6))) (q (q (w 0x4446c742d18d46 0x44627a87eb0fde 0x153a16ec22901ed 0x23ba171c7ab085a) (w 0x3f401d42e99ff6 0x26e04d81ce8077 0x1dfc3dc89c119b5 0xf5436c41cf8f5e)) (q (w 0x23f417482eb96a6 0x169c26c42f191de 0x17cc04483850252 0x27dc04a809b0da2) (w 0x1ebc386879901ba 0x23ec34986ab07b2 0x22b447c88ef11aa 0x6f406a42f791ea))))) (q (q (q (q (w 0xdcc286846e837b 0x63402c42f986e2 0x6367d382ee80b3 0x11c47c0850d0e15) (w 0x164432a86590cd2 0x12b417142ef8b12 0x20641478e2685c7 0x2f4217ec5fd1602)) (q (w 0xbf217fc6ab0e1a 0x4a417f42fd81fa 0x23ba17ec2fd0112 0x34b4056431d8ae6) (w 0x20ec152834903de 0x1da44ea8a6b1e22 0x58400a815f013e 0x1a5c51386ab0e1a))) (q (q (w 0x38bc3c88eb0815b 0x21dc1a486b50c26 0x22cc48e83b515aa 0x16b40568915122e) (w 0x2b9c08f816101fa 0x23ba056c2ff0d52 0x2b445688f302ba 0x2452056c2fd05fe)) (q (w 0xc744d18b6100ca 0xbf405680890252 0x236474882a6815b 0x13aa056c0ad05fb) (w 0x3c447f18511201e 0x44c3558785034e 0x1f4021431d86b6 0x21dc19c874f03da)))) (q (q (q (w 0x252c191851113de 0x22cc7bf8857076a 0x31e418e8915122e 0x44c09481190112) (w 0x278a021c0ad05fe 0x13a462b816501da 0x13bc63c83231a92 0x46436e808910aa)) (q (w 0x23bc2b981130252 0x10c47a88ad11e6 0x2f346d64043815a 0x245c1da833f040e) (w 0x1b3c3ad81a71246 0x7dc13a804d0f26 0x60c56a8a3b1296 0xb2c34f8a7d0b5a))) (q (q (w 0x174a026c125023e 0xe4427d866b0d7e 0x1e0c3bb87d30eda 0x2e2404f82a7085a) (w 0x250445d8935122a 0xbfc0948125009a 0x1a4c40587af0b5a 0x111a026c043015a)) (q (w 0x57400b86c50f5a 0x2e244fb809b012a 0x22b448088f311de 0x1c34021804d11ea) (w 0x10e34986ab0f5e 0x11442ec8c211065 0x13646c844517a6 0x153a021c04305f9)))))) (q (q (q (q (q (w 0xabc5a98ba5095a 0x2a7c4ea822304f2 0x1cbc21583e5102a 0x1e7c0bf877d0f56) (w 0xa9c2168d450f06 0x289c03ec09f023a 0x1a5c0af87af0e1a 0x16b416586930d56)) (q (w 0x49408f81290a42 0x233403b8c70812b 0x1d52056c37f0732 0x143c03a8bb300ee) (w 0x5ac05684eb09de 0x44c3558785054e 0x4a4044809510aa 0x3204ac1190086))) (q (q (w 0x3627484eb0912 0x36b204ac0950ae5 0x7445e6825d0f22 0x29f4355870d1476) (w 0xb2c34f86d51de2 0x1acc75985cc815b 0xdec1a481ed0ab2 0x215c056816b1bae)) (q (w 0x4a408f81190112 0x245c49180430b5a 0x2b604a88b311de 0x15646968eb31231) (w 0x1b341388dcf0692 0x2a400d86c503da 0x5ec6eb83130622 0x19e4186804b02d6)))) (q (q (q (w 0x1b54056857f0dfe 0x23bc45982cb0d3e 0x10c04a8923122e 0xf440b582a6812b) (w 0x4a404480950086 0x150c10c40a98226 0x247442b858300ce 0x5ac27780a911de)) (q (w 0x46404483d1167a 0x25408981610252 0x2a62b980678086 0x2d44277855308dd) (w 0x22424a822d00e6 0x1bfc0b58dd7048e 0x25403380a91246 0x31bc27440678086))) (q (q (w 0x25619185111462 0x14842d682cb00f9 0x1a5c51386930f5e 0x57c355870d0136) (w 0xba4807407d8112 0xc8c2888d2309d6 0x464044807d10aa 0x10c0898129023e)) (q (w 0x15cc03386ab0f0a 0x22404a885680fb 0xb2c08981290232 0x81448c409591de) (w 0xcc419c835f0282 0x373c14d8f4d03de 0x266c1868dd7061e 0xb2c04a857f0dfe))))) (q (q (q (q (w 0x29f436d807d11de 0x19c34f86970daa 0x4a40de808880fb 0x15fc03e80670086) (w 0x1c5442b409b813e 0x44c09481190112 0xc8c7a689188153 0x1c8c6e78a25064a)) (q (w 0x2f42bf899909de 0x26c05481bd0112 0x19e021806700fa 0x35140b58ab710e1) (w 0x22ac1f78a3f054e 0x315c00684e9092e 0x1aac386801f11b2 0x12f4079407d8226))) (q (q (w 0x7c41fd8b5b1b2e 0x20cc3aa898b1d4a 0x298c22284510a86 0x224071812f169e) (w 0x7c46a804300fa 0x23ac46c86930f5e 0x19c46c857300ce 0x150c5f881d080fb)) (q (w 0x73c3c3852d1382 0x22ac1f78a3f1a52 0x13ac274837f092e 0x13446c8c57001a) (w 0x3244cf876c801b 0x1e1427884f309a6 0x22435586d90f8e 0x23640218113001a)))) (q (q (q (w 0x13400f88a911be 0x23642b9806700fa 0x1e0c07c400d80ce 0x192415385e50c26) (w 0x1aa42228ae700da 0x49c47280e3169e 0x235446c85ad0366 0x68447580891152)) (q (w 0x1940218067001a 0x68404488d91456 0x1960218067001a 0x1f1c2b9842d01c1) (w 0x1940268a3f0d56 0x22a400681a10112 0x10c03388d911be 0x150c7b880a6801b))) (q (q (w 0x3b43868a6b0b06 0x2714355800b1a2a 0x18945b884ef0e3a 0x4a40448245010a) (w 0x5da005c00d0226 0x84c55540438406 0x2d142b685f512b6 0x16446d78dc50c66)) (q (w 0x12cc0218db7005a 0xe7c122800b00ae 0x44c09480890c4a 0xe94220400b801a) (w 0x10e312839f09de 0x10c04484f501c9 0x15fc37f80851e76 0x1f1a026c00b001a))))))) (q (q (q (q (q (q (w 0x13bc032c57f1752 0x19e0068625073e 0xc5a036c68900c9 0x30c3c882e50e9a) (w 0x5ec13288d1102a 0x13d427b82cb1336 0x5403680891f0e 0x289c042816b0a36)) (q (w 0x1a5c2bf86ff0daa 0x134033800d0d3e 0x274442a400b8016 0x91428880851e22) (w 0x4a408c80890c4a 0x102c2d3404d8226 0x348c3c1893d0532 0x266c07b830f0036))) (q (q (w 0x39447988bb09de 0x10c044859d009e 0x1342bf86ff010a 0x1a4c00684230b5a) (w 0x29f436a86ab0e1a 0x317a00dc00b0d3e 0x1894277814f074a 0x2c00681290112)) (q (w 0x14246d540438036 0xc5a033c5ad0c4a 0x8ec17286c50e8e 0x5ec07b881503ea) (w 0x14ea03ec2cb1336 0x128435084c50976 0x1f47be88350646 0x13bc27b8099011a)))) (q (q (q (w 0x19c044807b00da 0x5ac28d85911902 0x15fc37f80850096 0x1a7c36a801b0086) (w 0x2e006800b0d0e 0x20ca00dc04f11b9 0x58c72381f1010e 0x186c32d830f076e)) (q (w 0x124408384cb0cd2 0xdfc1ca806b03a6 0x10fc22088ab07ce 0x22a446f8085103a) (w 0x10e2228057003e 0x13e4ea8f4b153d 0x7440bf86c90e3e 0x23942a184070086))) (q (q (w 0x28ac5a7806114c6 0x49c09088390036 0x22a421185ad0226 0x2354349880b0f5e) (w 0x289c35587990e1a 0x7c31280890d2e 0x10e00588eb001a 0x196532837f00c9)) (q (w 0x189404480431456 0x10e005800d003e 0x21e6c381ed0b35 0x2145a6867d0941) (w 0x1a8404388711a8a 0x16b441c83230036 0x1aac38688d50846 0x10c6a4800d0c4a))))) (q (q (q (q (w 0x21a00dc00b003e 0x13dc03240878646 0x1c0c438808710a6 0x1c340218d490036) (w 0x7c31280890d56 0x2e006800b11aa 0x123c1c783ad00d5 0x14ec3bb83e708e2)) (q (w 0x108c0b587830a7a 0x14ec07a85a88037 0xf9c1ca849b00d6 0x207421f84411156) (w 0x150c00d81d1010a 0x2d3c27a8a63088a 0x1a4c3d788a90b5a 0x15c35587990e1a))) (q (q (w 0xcac1ca83668037 0x10fc22083490d6a 0x2d3c53184450a86 0x1ebc005800d02b6) (w 0x237456a80850d26 0x2c006801b11aa 0x22409388eb11aa 0x239404280008037)) (q (w 0x684017824511ba 0x342d681130036 0x3a42000c8d50016 0x23ac04486ff048e) (w 0xbe4d188dc8037 0x2c000801b0342 0xf9c412400191aa 0x13c13684fd00f6)))) (q (q (q (w 0x21c38f82130bc2 0x35140bf88710d92 0x22a446a85ad03a2 0x1c34005800d00ae) (w 0x434b8a270d56 0x10e32f8bbe8037 0x13e04284a11699 0x419180430036)) (q (w 0x484093800d0016 0x166a00dc12f0112 0x1960ad81ed0692 0x409783230036) (w 0x364422c88328037 0x21424c88e7153a 0x2dc42778e9119de 0x18940d08627048a))) (q (q (w 0x2c00681130036 0x1cac43840018002 0x5ac0b68373091e 0x42bf86ff009e) (w 0xbc006800b11aa 0x1282000c00111aa 0x293442485890cea 0xf4c00a82650492)) (q (w 0x2340b582510a36 0x342b887f3010a 0x2294044800b0002 0x6c12389008037) (w 0x6e00080890252 0x6c006800b04a9 0x3427a806c8037 0x2504000802f8252)))))) (q (q (q (q (q (w 0x224094801b1346 0xbc044404f8002 0xbe02789010002 0x2b5445e8a8f1b6d) (w 0x21424c83d300c6 0x9145b88015141a 0x2b9c0898161088a 0x2c354806d0f8e)) (q (w 0x1894277801b0002 0x26a2027c00d005e 0x11141a48a0d1a26 0x1f1c5d781610a86) (w 0xe7c000806d0b06 0x2c017862509de 0x6e027801b001a 0x3d7c52686d11bf5))) (q (q (w 0xbe3548ae704ca 0x13e1e9817b00f6 0x293424785891529 0x20d447d829b0942) (w 0x146c1e9804f0cce 0x264046816b04a2 0x1bfc34b80850096 0x342d681290afe)) (q (w 0x13e005801b0002 0x19c5b88bf906c9 0xbe431384950a22 0x3402780890c4a) (w 0x2d8a027c01b0016 0x3ccc031c3231e9a 0x18c635406790b6 0x352403381831efa)))) (q (q (q (w 0x1b427784f7144a 0x1bfc355816f0e1a 0x2c00680890252 0x2e027801b0002) (w 0x1aac2bf870d0099 0xe7c313840d010a 0x6c0058001009e 0x33ec29b4001801a)) (q (w 0x362c9818c8017 0xd3c4f38409037d 0x4407883088037 0x42c00d81628023) (w 0x164c36186e903da 0x6c00886e88037 0x1362888c888037 0x1742027c9d5000d))) (q (q (w 0x2dd410684ef1e92 0x35f41d1868900d6 0xc3c2e08c510b76 0x75c07b899b0442) (w 0x1a7c36a85910252 0x18e05a80050112 0x20d47cd816b0269 0x205c2a381e108e2)) (q (w 0x4a453680630322 0x22435587990b22 0x15c00080b5000a 0x12a423d8b6080c7) (w 0x19e094837f0d12 0x1a62036c5910439 0x1b4043c8f30322 0x1a7c36a812900ce))))) (q (q (q (q (w 0x405a80050112 0x764038406380c6 0x11c423f82e71606 0x196432a82270446) (w 0x19e436a8a7d01ee 0x1b609482cb0d3e 0x2ac423280a51401 0x78441a868903d6)) (q (w 0x148405a81910a8e 0x14044806d07e2 0x2944e34071816a 0x159c2c480708137) (w 0x872031c0630002 0x14044869f0daa 0x11a038c001016a 0x162477f893d03ba))) (q (q (w 0x1b5407b81f500e2 0x22434f8a7d0b3a 0x11e00080b5000a 0x2d40948067010e) (w 0x18c00080050112 0x5fc0a2807c80c7 0x1ec2e08bcd0d12 0x4a44cd86870b22)) (q (w 0x1b5407b82270442 0x2d400280890d3e 0x159c2c4806c80cf 0x2d4002808900ce) (w 0x157c0df40678002 0x22bc27781051a92 0x2d40eb83a30d12 0x52c0b3406d8002)))) (q (q (q (w 0xc4013802d0a26 0x1b2013c5c114ba 0x75401383a31402 0x148400081d71902) (w 0x2802013c32300ae 0xfc40f584170136 0x78441a80270b22 0x4033881f0a8e)) (q (w 0x71a013c0630a42 0x12a423d893d03ba 0x11c07b837f03ea 0x29f42ce86d50252) (w 0x1404480270d3e 0x18da016c001016a 0xb340c080210b86 0xc8c49b85290d4a))) (q (q (w 0x13bc27884a90bfe 0x72c2bd857709e6 0x23f434c847b103e 0x167401688ad11e6) (w 0x1e643d28a7d144e 0x1aac34f86970fd6 0x22405a81290d26 0x18c2118001000a)) (q (w 0x15640094021804e 0x27542c681d88027 0x289c34f8a7d053e 0x1c5c1af40278d2e) (w 0x1952016c2a5052a 0x2754013858d05ce 0x88c3c187c1005a 0xc3c1ce80f7044e)))))))) (q (q (q (q (w 0x1b5453e8a270db6 0x1a5c33c81c902f6 0x16b416582d50d3e 0x22405a812903ae) (w 0xc60108001000a 0xe1c40b84031b3d 0x1e64342881b0702 0x29fa023c0530d56)) (q (w 0x1a8416680638cd2 0x133c1c383230312 0x11c69484ef1f0e 0x1aac3c28bdf00a6) (w 0x113c0ee881f05aa 0x22b447788fd161e 0x2d4094803111ea 0x8400080050112))) (q (q (w 0x5f4278841c80a7 0x23bc58782e90d32 0x14c16a88f5115a 0x22405a81290062) (w 0x860108001000a 0x97436787c10795 0xf74198817b0f06 0x29f4165894b0de6)) (q (w 0x7d434b86db0d3e 0x7246704031844e 0x3dc016803105ea 0x1b5451386db061e) (w 0x75c34f86970cf2 0xb2c00280890252 0x40140404031816a 0x75c0c18f331ea6)))) (q (q (q (w 0x16b4018800080a7 0x4142af862880cf 0x118c45b8ebb115e 0x1b615d871900ae) (w 0x164478c82151201 0xaec38c81d50f32 0x75c0f0883500da 0x207c05a80050d56)) (q (w 0x401080670a8e 0x3ab403c85b880e3 0x1ac45784b7097a 0x382417d87210a76) (w 0x23bc7b4816b00e2 0x4a40eb81d500da 0x20d415d8719103e 0x1aac386802103c2))) (q (q (w 0x1404480670a8e 0x3e1a038c001016a 0x23ca015c4ef0056 0x2d409480710d32) (w 0x19c40f802b0112 0x8600080050042 0xdfc052820314b9 0x11c424784a90942)) (w 0x19e02b879d0a76 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15502409759),(1,1805962143481282566),(2,1761313),(3,15704342561),(4,4103791769665216156920305522187614789680365647),(5,9150643533480527052914),(6,132506923622514),(7,954876934013198478),(8,8671010159968879042674),(9,121510732652577),(10,1917034),(11,409845160357314579),(13,4766938253468571156361528965537906),(14,5030607096387571513239377558102038),(15,14563565622),(16,15503089695),(17,127007485272150),(18,12766263911571834994770),(19,481858941281440145551566191744523545198598),(21,8892371092699939020858),(22,94907465962175894657572903),(23,282282671486210483853398720518),(24,517970036200316959),(25,1040449725315358862),(26,1058473471284412530),(28,128646887227418),(29,9187460451637449138290),(30,33800682143498843958459825928895316611495287423010),(32,954875282531164297),(33,1121513417552896114),(34,517972787932028935),(35,18777373899326045837535579875397853211),(38,136904768675993),(39,11142887295272188387342),(41,4422001100479901662812665498820635),(43,14698537099),(44,986401031759044747),(45,1012658830597341971164761939978),(46,1085480220675416200),(47,299615645572639809168768360480),(48,106394143082204136831901728),(49,134697892593714),(50,981885884104622111),(51,38385921050682554108723587936143728662),(52,1058470171139219601),(53,14228750536),(54,4888632708974528714468016335757370),(55,72844274430679290652917785),(57,990912328974418034),(58,119311441690777),(59,14832853192),(63,247611886060673007947937366031),(65,16175046689),(68,1753174),(69,121506571231262),(71,9150512881253852250144),(72,4969749967081199627422144073482354),(74,916150892304028929301604982807),(78,8633760836865040318490),(81,8633724808066477842458),(85,14362542231),(90,442401),(91,1288072926284996630),(92,968387732626915470),(93,104575441059910245935218717),(94,8080070268882895757334),(95,58830448975883),(97,166030081343529),(98,66498631664601462463430801),(101,702640708854734870),(102,116006262300722),(106,1121523315506872434),(107,8892272009662195540082),(110,409868250168680467),(115,981902376980185119),(117,1657456613932236830),(119,136904969658482),(121,534854782287988410825334489233),(125,579422739617679909790434885779),(126,995415378846400626),(127,50583642456090),(128,1053962164874338334),(129,8670956116774759931987),(132,8855473096551423475744),(135,62128313147424),(136,7484508759695528735560896631922722),(138,8892389109850785054834),(139,517963990765641781),(141,311),(142,20267163662),(150,124259512541298),(151,14362542103),(152,1693481561117065304),(153,36574212409954727765925920),(155,1657386792527913033),(156,8855491110952751022102),(157,8892353081600971612274),(158,1103514413884366962),(159,93695994037013331371630617),(160,1121499672650973329),(163,74961886831853401058754592),(164,1080943081580396574),(166,532371043084753985566204436625),(167,136903762043084),(168,8892389103251701997713),(169,36225824068722396351962589126143950993),(170,71032472504067950037426199),(171,34458297014635613919461382),(172,16617195862012035563948715911994892294),(173,119857236852767),(174,614045765462791640282032234519),(180,282266651374322586111426314255),(183,119857236664347),(185,16712024245),(188,284758551490926711916334432285),(196,222846737750257574251306500102),(198,16175161570),(201,127008761233547),(202,9187559541275551695048),(206,282268767068293888007320297487),(208,120410952581174),(210,846853148445275145374047322130),(212,911196411141483112993753792542),(213,1121523864255914168),(214,5030634338325828195076464012542066),(216,127007485534297),(217,71032472089717540651261975),(219,544997684231725112),(221,41210936229538909918150507829535121522),(224,8892389115898971676786),(225,1058472920723660914),(232,1288047087694594062),(234,121510733349021),(237,8486470658337264525426),(241,508963386432938001),(243,48383813427217),(245,1040445326933696657),(249,8117553798961519894667),(254,5030634339535233652561609204809843),(255,136903761952921),(256,8634062633022501470322),(257,124804368777350),(258,9187406389748276551695),(261,14905419600110310195234),(263,202317723639887),(264,1085496714356662387),(267,9187532489988154687602),(269,132506990534801),(271,194621209362531),(274,13208413748962376736809),(277,120407060594763),(279,968387729405624455),(280,981870486713802783),(281,8080367521303252688919),(282,1085494518286508233),(288,1612345298024603689),(289,846743254090383385),(291,8080218887670598983702),(293,1117010360835227670),(294,132502694854686),(295,93693927983656080322551830),(296,986402131404865678),(297,503637011892226689828896520214076341698566),(299,986400482003206258),(300,74054824005140013426073642),(304,13355924648405873598509),(307,32342455257716895141478406),(308,1035947770727260182),(309,14905446625006609326090),(310,11544125578),(311,30225359365397191783038982),(315,1414190210337841178),(318,4421711386238358975924283461820422),(319,120410617757896),(320,129207784669357),(321,1472695771055865862),(322,11142914413087824150566),(323,132506990379184),(324,515044717463179285298995609736),(325,3858185466848698294028083097479201133080797199),(326,911230258850787000569763061792),(327,136903963025522),(328,14647165205621519253576),(329,8892389109848771608690),(331,5030631859120908044558163366895630),(336,7933054828629254611086),(337,614091105900292572029304561778),(339,43432857034778),(348,132506923425997),(350,39050737862767527694014198898151841808),(355,2332747007691072466023374716715042),(359,1657452763560935472),(360,7018226289886809605346773397331994),(361,11289920815357093109778),(363,12081062034),(364,7342772080645354432000200985559082),(365,124258908258418),(366,93695994235189308571443231),(369,1010187182902991141513409560590),(372,131955220422714),(373,9186992021192653266976),(374,856725237389638849465598566430),(375,916150893226870613671655923762),(376,9187559525875274170400),(377,1121517267991232626),(379,338961285193281095766812231335890030690335),(397,4422001099270680695344541534494778),(404,104580422126690152271659034),(405,117110606110834),(410,55497297295264351977437296352259489815),(421,132505379938511),(429,2040049),(432,508966687450996768),(433,1058472920723611762),(436,12027736546106740891654),(439,1805998431794724936),(444,1040450275608043655),(446,1121526064285810802),(452,2332742054721878788405404268511246),(454,12027664488512367419398),(461,544997684231733304),(462,30238918754318),(468,108208010949533258513596454),(472,117269752556261899925921871),(474,3689758674745876013085),(482,13355924648407215857675),(486,136903291977842),(493,1121499673657581682),(496,12175256455500821782538),(497,262473514573395310948597170186),(498,12175328519691929477130),(501,8892393620046274076817),(512,103365301502086),(514,1080977167782985750),(517,1855545174051389472),(518,113813212414094),(523,986399382491603098),(534,43435876941838),(536,1085496717980942542),(537,117269494126184688160931874),(538,981863889644036127),(539,1085484072322023622),(548,11326751249810657181730),(557,284758551601791832739608313890),(563,55497297290311987246705503494409019410),(565,463918595677175822),(566,52174227224088951577941800193437548550),(577,12470404365078758055954),(583,120410819158130),(585,8043744285425212391538),(586,120410953375858),(588,118211661160562),(589,120410684416114),(591,116562259992721),(592,8523382166934332252302),(595,64683139677545058846113822),(596,47834259308566),(599,113652751966364216383176756),(602,8855364946934823649310),(604,6936660385382296453150),(612,968390482009923719),(618,1558296054712582170),(619,1540279456911474710),(620,1540279456911376406),(624,8154447287105919041651),(625,1067469673812541582),(627,101716369547399),(636,4464580488031405129753),(638,136904768585881),(643,297135835857889432578000748568),(653,1058466322848104590),(654,36574212409954727765934112),(655,131957100290162),(660,1558296054712647754),(662,193520221159456),(663,9187473961886441472114),(665,1058466323318284403),(667,1058472920589369458),(675,10469457953),(687,103915124400275),(688,136349643120670),(689,1540278906819895321),(691,129207784661199),(692,71032472535644278411550834),(693,12765628834750780792858),(694,1058466323519627468),(696,10551929453568162258958),(697,43432857034774),(703,17594266599438),(704,132506923270320),(705,6174736416),(706,1585329197147226129),(710,194620672491619),(711,194621209395299),(712,15705333875),(713,129208120270962),(714,15705358563),(715,15436898419),(723,1837523629521952844),(724,120410818887794),(725,134155586912370),(727,59485062437019639940397353020015870024),(734,134154512908402),(739,62567261265830621227712542),(744,136353804386393),(746,247605841542286926641138581510),(747,891425031574052344718489354278),(749,1085494517279801510),(750,1032476752812825342963425402906),(755,11437526317885521584153),(759,540494633689096222),(760,8855486620552029077654),(764,134705409843314),(766,16712114290),(772,13208337187767973437495),(773,16443416690),(780,1085497266796888209),(786,127008090284239),(787,1121523315238363340),(790,1080994218401956012),(792,1693419987324829752),(795,1657386792527921232),(796,1657386792527921200),(797,1657386792527724592),(798,1657386792259289136),(799,1058466323385409650),(801,2454441465010640245104871907622946),(806,990912328102019210),(813,1693419988130267224),(814,1693419988130267192),(817,986406529451376754),(824,1675405039931916340),(827,35365286531787805273161780),(828,30790016974870),(829,136905037152370),(831,544983387359035417),(834,396364600662482975),(836,8523328116583991533599),(838,963141228878298764383592112151),(840,1058473471284658290),(841,413),(842,66528238829624),(843,432),(844,517963990832963606),(847,420),(851,1058462474557333643),(852,416),(853,428),(854,1585333595127021600),(859,134155184078957),(860,1116940541712662558),(862,113652751966364216383438932),(866,1751918947952836614),(867,8486466158039661658246),(868,1769933346462318598),(869,1787947744971800582),(870,14315123789751604543522),(871,1823976541990764550),(872,1841990940500246534),(873,15089887040847405711394),(874,3449143),(876,6174670880),(877,3547451),(878,2028466292051599846406918072688663),(882,74962293133148819010527347),(883,1058466322848489614),(884,124259109585010),(885,14499591230488700059682),(888,136905641001160),(889,1414189110893436978),(890,131951865233441),(895,17594266632214),(896,131956831289383),(897,10551803340134145040406),(902,3514655),(904,3318049),(905,14647165183078376472610),(908,1085494517279621265),(909,3187015),(910,69823509831548701609443443),(916,56628540162062),(918,1666456670857748530),(921,916145452470314473285120581682),(928,972895731106128019),(930,3547447),(933,9003029041347177382002),(937,30226576990133590396829724),(946,1824012830304206920),(947,1747451636638908488),(949,13355929156955451023419),(950,1837523629186318408),(953,80273610948638),(956,55497419007053436558229603100800909382),(960,14942272545964605792262),(961,15089702383366206349318),(962,3514703),(966,50180385232885341968700090921890496518),(968,1823976542863245327),(969,14351814606019314769930),(970,3449175),(971,9187460451637516640371),(972,3514711),(973,515045622238861879591110434838),(974,990912325082046578),(975,14351832620417824284678),(976,1837523629790265373),(978,3514715),(979,34456525915544701768908806),(980,14942272559708702466054),(982,1747451637243011144),(990,12987588770973104914464),(993,3383655),(994,124258907996274),(995,5906235424),(997,66196621656208829452599438),(1000,13245271208861257801798),(1002,414374601393700881),(1003,13577920662914649423902),(1004,136904365719666),(1007,136905036890226),(1009,1058472919313989746),(1017,10551929453568162258970),(1021,132505043869801),(1022,32989308665882),(1023,1049459124130234482),(1024,986406529921523826),(1034,58827899101234),(1035,12617969311018801094687),(1036,136903963148402),(1037,62128581705807),(1038,1040445877024571527),(1039,10201022497),(1040,136904970133618),(1041,50033148035101),(1043,3948067152569081397327),(1045,10470162465),(1055,8892371099300700741833),(1059,3221569574),(1071,1116941091468476446),(1079,132505983885488),(1109,80273610948662),(1111,80273610948666),(1114,8080601732130087682126),(1115,1085494517682217105),(1116,14161445043),(1119,3394610784961363705887),(1125,56628540211214),(1126,1504245711217672223),(1127,50032946708506),(1151,1121514518004048022),(1164,927840490828922958),(1170,981902372550991895),(1173,13208332681419566997559),(1175,1080981568514555993),(1176,36573843430029008950460454),(1179,17044175241230),(1183,126454038577185),(1189,517946946456313882),(1191,74962256293718162583183475),(1192,8080367507011749019670),(1205,136355213844595),(1208,1099007517198532722),(1210,113813011112078),(1211,1360149212691685393),(1212,827042477460455760500823244872),(1217,1058459725644046478),(1220,3357703783266283421725),(1221,16174653555),(1223,9150666050924545441822),(1224,13872496542763753201752),(1225,1035947767907999771),(1226,66527433523256),(1229,11437499272096421175318),(1233,409860003831472150),(1234,1067473522573025395),(1235,131951059673118),(1236,8634058125577939419334),(1239,544999334170386520),(1240,1058466873409683663),(1249,1360143716006101034),(1250,8043748803866770071667),(1252,129754990026866),(1257,11437373171306787553299),(1259,1360145914559447054),(1264,72846340956976084891861126),(1270,8634067138824910782578),(1272,990912328974811250),(1274,1121530463808848073),(1275,1585317101915709472),(1277,3514721),(1278,517964540790104090),(1280,707150362641645626),(1281,72544183235002225486200862),(1284,1360215745761771534),(1287,120410416455834),(1291,136904365981810),(1294,1099010266179010764),(1299,3547439),(1301,136353803870262),(1304,1121530462063755417),(1309,517946396431958042),(1310,1058473471284396146),(1311,13824868367),(1313,3416411),(1317,132504909906065),(1318,58830449360938),(1320,13208413754460270542886),(1321,486447589735653418),(1323,1053905541636317214),(1326,127008761233542),(1329,1585333595462623264),(1332,126454307012635),(1335,85768014356507),(1336,132505715417264),(1337,8855414550312466382990),(1339,129207381868717),(1342,3449203),(1343,63779392602162),(1346,517973337956999210),(1347,126458467663911),(1356,1612345298024710199),(1359,1360145915297710094),(1360,14765432946),(1363,58827831918618),(1367,129207784136843),(1368,1058466322848465038),(1374,129207784521866),(1377,14764908605),(1380,1040455773166624934),(1386,409860003831472142),(1387,1612398074918617126),(1393,15839494325),(1394,129206509478058),(1395,3416427),(1396,10552519480644684996630),(1397,986362543550120025),(1398,1540278906014588953),(1401,14765490285),(1403,136903962894450),(1404,1085497268072218825),(1407,702611573675876394),(1408,1121520566794903666),(1409,1058466323049865370),(1410,8892393613450479476850),(1411,1040445326866129038),(1413,3449191),(1415,13824901135),(1416,58827899101210),(1419,9150670557827942711496),(1427,136903694680169),(1428,9187577558973267247304),(1429,50582836731921),(1438,986407080079573106),(1440,968391028141899890),(1442,1058466322915647686),(1445,118211594494102),(1446,79168461332495),(1447,66526292607008),(1449,62128313196576),(1450,1585317102519705677),(1452,66499000275189672045895722),(1455,132506990739625),(1457,10552519474047615229974),(1462,8634112117636982063142),(1464,1040449725517127830),(1465,32040297801453765893636102),(1466,136355549880457),(1467,109416420787241579843117086),(1469,129207784661197),(1470,129207784562893),(1472,132506923425937),(1473,1657386792527921231),(1474,29922832695026112912244742),(1475,1121531008933756958),(1476,1585333594590093344),(1481,508956791510655001),(1483,113813010128967),(1484,1058466322915647623),(1487,108203325485551235583762470),(1490,1585329197416046624),(1494,13208922725540399218746),(1499,128653330300961),(1500,11585037213481465954335),(1501,1121528264047395029),(1502,1058466873409683661),(1504,11437373169657520209951),(1505,120410818969754),(1506,103375480398456633684475911),(1510,517972784979566618),(1514,7748434218219788238904),(1517,846738858258849840),(1519,1504264403250921486),(1521,1974445),(1525,1040455768401371274),(1536,14831714336),(1541,1666456664415027250),(1543,57181517660198),(1544,1585329197416120397),(1545,1099010816002031788),(1546,119850391568398),(1552,132506722107537),(1557,101166882226333),(1568,1630361895557636173),(1576,127008761258150),(1577,132505110978665),(1589,98967590600762),(1598,1121523866068074712),(1600,1121523315976560841),(1604,136904768684185),(1606,15839494301),(1607,14765236333),(1610,1612416766616059942),(1612,129207381631133),(1616,16376365229),(1617,10470252679),(1621,129756399468732),(1622,53199119357155448965939336),(1631,13872496542763753201751),(1635,16376488109),(1649,11275657359),(1652,132503232192542),(1663,8634058129426230091926),(1680,1067467474789310662),(1684,1504246261309030431),(1686,103365435662481),(1698,10551803340134145040398),(1700,136904701575337),(1710,1085481323206942862),(1713,1585329197415661585),(1718,11142914413083662532622),(1725,1044962122311016591),(1733,70427603630808318149271692),(1736,932325396946477110),(1739,101716369547318),(1740,465523393786755840861655188370248951742470),(1744,111829918476942290041921591),(1747,11437499272096421175334),(1750,549957784193497929607120731413282958934050),(1751,1044962121573064870),(1756,66526628208720),(1758,13356289444925774839850),(1761,1049453076279795854),(1764,1049465171377447046),(1766,136901614207006),(1767,13825605647),(1769,129758144512172),(1772,131951865233435),(1775,846853145309220564801958363154),(1776,15839232093),(1777,9002839832431151603742),(1778,98967590600734),(1779,136902956515442),(1783,8117346603139205382289),(1786,12617359453),(1793,12618608887587232473170),(1794,1053968764360220726),(1797,932325396946477086),(1802,7969898747490334834833),(1803,103365435777184),(1804,129208119345182),(1805,111610900471954),(1810,1035941169831927838),(1814,1117024664621359272),(1815,1630362445917470779),(1827,2332724718724998253256490438705158),(1830,88520417067036),(1832,124806650757288),(1840,136903225057464),(1841,7674777890850203615367),(1842,131951059410974),(1845,127001244287006),(1848,126457662259239),(1853,136903963377845),(1855,1630433370859986986),(1862,11437373169657520111647),(1863,103365905481785),(1864,119850391560219),(1870,1053968764360220730),(1874,132506923434129),(1883,1612345848116297783),(1885,1040445877024596103),(1888,1058466873409659027),(1891,65288783413198209518993543),(1901,1558295504352665629),(1909,75264635318065312367788238),(1911,132506722099345),(1912,1396182408629731369),(1913,767614100285683726121861111835),(1916,10201727009),(1917,1010267275124060900622499700743),(1919,111829881506892948957519927),(1922,503637843795665278203456558679590902759458),(1923,91882384153824787821821968),(1925,886440030384621484793053626398),(1928,981868287690530839),(1930,13208386729564038815799),(1933,1288047087694594065),(1934,15235260584),(1942,1288061931101593622),(1946,10470228001),(1947,132506923622569),(1949,1117012562408628251),(1952,79168729767951),(1958,101166680875153),(1960,132506923270261),(1965,8671005666816961405067),(1969,72846414748459278966317201),(1972,1288072926217846806),(1973,1085497266461343889),(1983,119860592492571),(1987,136353803870266),(1988,119857236893723),(1990,12322934004626561294350),(1991,8671005660219421368459),(2004,1035941177348661382),(2020,1058466322848080019),(2024,1017933926738837618),(2026,1558295503815794717),(2027,136904970092658),(2031,465522895143708307142464802077541291606022),(2032,990912328638890130),(2033,1080983771161509969),(2036,1080983764852793371),(2044,131955220422686),(2048,55497419007054343473973257905663180870),(2052,12322906976431257542670),(2054,132506654998697),(2058,11142315362309506523184),(2070,100953386305342292135370766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2253226 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c69683191ca1 0xfc06881b900f2 0x3ec0da8d8a80e3 0x19e420082bf0b7e) (w 0x34203dc30f069e 0xd7c2af81b90082 0x80c03880ab00f6 0x11845a280a514ba)) (q (w 0x155c1ca8b0703d6 0x10602b81d50aa6 0x32b40d784e706bd 0xcaa038c037018e) (w 0x2c44003407b869e 0x70c03d835f0672 0x5ac49b80850942 0x4a40eb804100ce))) (q (q (w 0x40028089016a 0x43406240418042 0x1f141018e511d76 0x128424785530f3a) (w 0xac41a8804f010a 0x10451382a5056a 0xd8c02b80010d2e 0x10cc5e040418042)) (q (w 0x89c2ea846d0f3e 0x2a7c43e82390552 0x5b40bf839d053e 0x1a7c36a81290392) (w 0x22434b86db144e 0x128203dc265000a 0x2a9c04282bf0b52 0x1bd45db807b126e)))) (q (q (q (w 0x841b181290082 0x405a80050112 0x1c115802e8083 0x5fc0bd8d6d044e) (w 0x1a5c513816b0392 0xf4c017407d9056 0xcac16484e30103 0x2a9c2ac83490d6a)) (q (w 0x264049808d1086 0x20ac03e8937010a 0x4a42d683630082 0x40028089016a) (w 0xc3c5e040418042 0xaa4113835f0baa 0x24d41a482a50556 0x5fc7f4804f153e))) (q (q (w 0x1b540eb81c90306 0x22434b8a270d3e 0x1f600380b5000a 0xcac1648081001d) (w 0x21404c80930692 0x16b403e8937154e 0x1404480b50252 0x400380210082)) (q (w 0x38bc3098caa810f 0x1efc1e9821f087e 0x24c3c88b07005e 0xb2419c80850132) (w 0x2ee457f893703f2 0x994043823102de 0x10409485ad000e 0x2b9c34b86db0042))))) (q (q (q (q (w 0x2d400280890d52 0x10e452e40878002 0x164c00d409b814a 0x2af404d8b068037) (w 0x26e03486a700d6 0x374c3098639125d 0x6e2c9801b1e9a 0x11c479a809112e1)) (q (w 0xdfc34484a90036 0xb451e87e30b86 0x2f04186830f0442 0x26c37482bf0022) (w 0x21c2c980690a6e 0x1a5c3f586d50db6 0x4a40eb86930d3e 0x40028089016a))) (q (q (w 0xcac04d40118042 0x10fc2718caa8037 0xbc19583d312ea 0x26404983490592) (w 0x1f449b8aa7010a 0x2d409485ad000e 0x8402080050112 0x1a600080111056)) (q (w 0x2072043c1830869 0x10040358035078e 0xd240dd832b1c2e 0x24dc042882116fa) (w 0x22405a812903ae 0x44158ef9000a 0x1a404380210b26 0x4602080010022)))) (q (q (q (w 0x14f42ac807b0de9 0x2a7c113802f07a6 0x5ac0e4817f02f6 0x2462020c697144e) (w 0x1d6c696833f04e2 0x7740ef86c510ae 0x22cc19c82c10592 0x2c4455380990126)) (q (w 0x10409c89371ed2 0x8409485ad0a3e 0x1aac38680070022 0x405a80050112) (w 0x1ee03e816e80d3 0xcfc10f827105b1 0x215c3ad87c11a5a 0x7740ef86c50da2))) (q (q (w 0x22cc19c82c10592 0x2c4455380990126 0x1ec09c89371ed2 0x1c3457380690a3e) (w 0x1c35586a904ca 0x22405a81290b5a 0x440108001000a 0x29741e78ec680d3)) (q (w 0x205c1bf85d10d22 0xc3c16d84710952 0x884186830b057e 0x2dec005806b18a2) (w 0x1a7c3cc86d51042 0x2d409481d70d56 0x70c2c980050112 0x2e01080690002)))))) (q (q (q (q (q (w 0xf4c1bf81931579 0x3dfc7f18bdf1a52 0x1f60e481831fd2 0x13d401a86690261) (w 0xcac4918d2d0e96 0x21dc42b88210692 0x3da46e781dd03be 0x1c343c2807d126e)) (q (w 0x4a434986ab1016 0x40028089016a 0x8403485930022 0x694221400b8016) (w 0xbc00183d30f16 0x26404981f90592 0x4a449b8aa7010a 0x8d2008c6ab0f32))) (q (q (w 0x13c12b82a514e2 0x440b581c9141e 0x2c01085ad0a42 0x22434b8a27000e) (w 0xd600080b5000a 0x118c344883d0b4d 0xf4c1eb843f0886 0x7e4164802f0da2)) (q (w 0x21404c8093011a 0x16b449b8aa70022 0x2f8c02940118252 0x5bc04382bb116e) (w 0x1404480350022 0x1c0058021016a 0x176c03540118002 0x377c247886f06fe)))) (q (q (q (w 0xf4c3c785410a7a 0x884113802f0f06 0xe740278a9f054a 0x5ac0e4817f02f6) (w 0x1e6400381290b5a 0x22434b8a270d56 0x22d201ac521000a 0x215c1e9841700e2)) (q (w 0xaec38c802f10ee 0x24c16481dd03be 0x3da40428dcf0132 0x16b401a8937154e) (w 0x2c010812903ae 0x224355870d000e 0x4400080b5000a 0x14e10f8260806b))) (q (q (w 0x1e0c39787c1055e 0x78411c82270f3e 0x7241ce804f153e 0x1a5c51380070252) (w 0x1404486a915ce 0x205c2388bd4809f 0xc3c19185a71246 0x1b441af885707ae)) (q (w 0x24540ef82bb005e 0x7e415f82c9122e 0x373c04c80930672 0x24dc5888aa71ed2) (w 0x1e640088035009e 0x16b400386ab0e1a 0x22405a812903ae 0x18bc0108001000a))))) (q (q (q (q (w 0x2c010800d0016 0x2e2ac8066800f 0x14d408583490389 0x1c4221849f0182) (w 0x28041d18ebb014a 0x3222005c5210016 0x105c2778f870bbe 0x1e145ef83d3008e)) (q (w 0x2d400280890d56 0x207c2a388ad11ea 0x24dc0b58001000e 0x2c4778b0f001b) (w 0x22405a812903ae 0x207c2a38021000a 0x400381e1106a 0x2dd434485be8017))) (q (q (w 0x127c75d80d10802 0x24047c38db905d2 0xac403c83230636 0x34b419584931e9a) (w 0x23f400583490a3e 0x2d4002808903ae 0x207c0f088350042 0x2e00080070a8e)) (q (w 0x16402e8037115d 0x7544f6879d00d6 0x4615d871900da 0x118c7b58d211351) (w 0xe1c0ac8f68806b 0xd44778b550702 0x1c343cc837f102e 0x1a4c35586850f5e)))) (q (q (q (w 0xac15d801111e6 0x2d409481d70016 0x23d401080050112 0x20d440f8547115a) (w 0x2e003800103c2 0x22405a81290019 0x23bc5878001000a 0x23f4010800b06c6)) (q (w 0xd2400d400d800e 0x42a381e1106a 0x1c010800b0b26 0x119c27880468023) (w 0x24dc3c2817d17be 0x2c3c17481290d56 0x34479801111de 0x1404480b511fa))) (q (q (w 0x400388ad11ea 0x840058593031a 0x1e2ac8c8c8003 0x127c14483c30879) (w 0x154403b8555010a 0x1c438864d1a8a 0x25dc30983d31066 0x38144738a850c0a)) (q (w 0x1aac386826511c6 0x1aa45738697144e 0x18b2005c0570002 0x156400388411bde) (w 0x8a4507888112ee 0x3bcc0b5816d0e02 0x99400582cb179a 0x1a5c513869f0daa))))))) (q (q (q (q (q (q (w 0x13843e5400b8002 0x1dc089812f010a 0x21c43268f2d1a8a 0xf4c419800703e2) (w 0x2a1430289770c26 0x9944718e0511ce 0x1a5c51386ab0e1a 0x15c00086a915ce)) (q (w 0x2102006c0150016 0x8a4440897703de 0x2f34779816d0e02 0x994005800d0596) (w 0x289c34f86d5002a 0x21c2005c0010d2e 0x2a146a28613000e 0x3613288e3147e))) (q (q (w 0x4245d2809f05c5 0x1c041148e7100b6 0x3bcc0b6817f03ea 0x2c00682cb179a) (w 0x1c3434987af04ca 0x289c34f86d50d56 0x148400080150d2e 0x2d416e80308017)) (q (w 0x1d82006c0050112 0x36c162833f0d9e 0x2c4413b80990126 0x2a140cb89a31772) (w 0x56c46e8e91182a 0x1b6c13288e31152 0x1a7c36a800d0d2e 0x2a1c77940118002)))) (q (q (q (w 0x441658bcd1772 0x289c36d800d0016 0x434f86970daa 0x398a005c01504ca) (w 0x126c23088ab1b22 0x4602b8541082e 0x285c3ec849b05ad 0x239c28f813311d6)) (q (w 0x4b404488e311be 0x6e00085950016 0x14f2010c4f7062d 0xae2ac80071cfe) (w 0xc615582a90ba9 0x4054114830d1bb2 0x264015888110fa 0x15c4381816b02fe))) (q (q (w 0x99400d81290fe6 0x2c0968089002a 0x1a7c36a86ab0e1a 0x1aa45738697144e) (w 0xc2a00dc0010b2a 0x405411482a51d1e 0x7243948040809f 0xda41f0404184ca)) (q (w 0x1dec3ba802f1bbe 0x1b2c364804f0f16 0x7e416483390006 0x2a9c58880990126) (w 0x4a40208f69126e 0x289c00d81d7016a 0x1a5c38687990daa 0x4b404486ab0d3e))))) (q (q (q (q (w 0x5400085950a42 0x67458840038016 0x22a460a89a3154e 0x2c00a8e9111ba) (w 0x264018401b8006 0x8a439489351de6 0x60c0bf8fe9202a 0x1a7c36a82651326)) (q (w 0x1752020c697144e 0x94257859f047e 0x11c413c833f032e 0xb6c4238761100a) (w 0xc0c04987910fb2 0x7e415f82c1060a 0x2c440e8811f024a 0x1e9402086ff154e))) (q (q (w 0x1a4c355880b0e1a 0x99400085950036 0x6e001800b002a 0x7747178617067d) (w 0x1efc3b08959043e 0x289c5738791009e 0xb0416483390daa 0x1a5c354893703f2)) (q (w 0x4a45538b110d3e 0x1404480b500f6 0x2c001801b03ae 0x120a001c0150002) (w 0x2e32c86550956 0x51a00dc47100c5 0x2192012c8e71456 0x23345ef837f11fe)))) (q (q (q (w 0x10b43c1877d07ca 0x49408c8095023a 0x1aac3c28113039a 0x1a5c513869f14fa) (w 0x39c4186404182fe 0x33414b40598ae6 0x2e1418882e71246 0x232c6d3825d047a)) (q (w 0x2c2c682290e52 0x1e0c02087c10f1e 0x5fc0bd81cd023a 0x1a5c5138a7d0bee) (w 0x4a404481250a42 0xc2cb856700b2 0x434f86d50596 0x246410289228017))) (q (q (w 0xd7c36682b11de2 0x7c4696830f05ca 0xce412e87931b4e 0x39c442b88370126) (w 0x252c51d88b3122e 0x2c1538f1b03a2 0xc2b380590232 0x1a7c36a86ab0e1a)) (q (w 0x2e16580010b2e 0x7c446582a51855 0x20ec0e68f11061e 0x2a1c0f1830d1b4e) (w 0x60c4c98fe902de 0xb2c000869f0daa 0x17c40d580b88083 0xc5c04a823715ca)))))) (q (q (q (q (q (w 0x44c00080030d0e 0xcfa02dc30f0232 0x254c4a0805d876a 0x18c778825280c7) (w 0x1d1c3ad82e500b6 0x97414d86c51b4e 0x24c04481f704b6 0x28ec08f8125010a)) (q (w 0x1bfc0e887f31296 0xb2c0058041054e 0x29f436a86ab0e1a 0xc44e1400b8d3e) (w 0x245c48f8041865e 0x26428d80591236 0x8cc2bf8573010a 0x1a7c36a816b02fe))) (q (q (w 0x215a02dc697144e 0x150c4d88bbd00ea 0x2cf424a84ef0b06 0x1fcc08981190112) (w 0x1c3402d82a70dfe 0x170c026405b8d56 0x163c18885b11e76 0xaac3e0830704fa)) (q (w 0x232c3c1832f04ba 0x4944928f110e52 0x1a7c58586d5039a 0x22ec0008a871326) (w 0x26402040638306 0x24d4031857f061a 0x5fc4c98fe9150e 0x289c34f86d50306)))) (q (q (q (w 0x215a020c0010d2e 0x7ec0ab403b8076 0x16c42e2892280c7 0x246c48f8e710076) (w 0xee153869f1616 0xaf405c822915ad 0x24c04480630076 0x47c0928119010a)) (q (w 0x1bfc0e887f30226 0x2c02d80411e36 0x1aac38680030bee 0x2e000869f1616) (w 0x236451f902d1749 0xee0b58e910ace 0x1b42020c501021d 0x1043b683e301ba))) (q (q (w 0xa842528bbb11d6 0x2374467828b0112 0x26404989830ace 0x74446c8833010a) (w 0xec1538f1b0dfe 0x1ebc38687850f4a 0x165c349801f0d56 0x22a446f80010bee)) (q (w 0x150c3de401f91ce 0x461f880110a7a 0x4446c81550ae5 0x68404486930f5e) (w 0x5ac0b68e9110e2 0xc8c021800e8023 0x7444758833010a 0x1ebc38680611e36))))) (q (q (q (q (w 0x236434986ab07e2 0x6840d98089025e 0xd2419582a08077 0x23640428b4d1306) (w 0x2374153815b15aa 0x7c008803b00b7 0x92033c00b0006 0x39c45f854315ee)) (q (w 0xec46e80670112 0xc005801f0022 0x7c00886ff0002 0x32005c0030016) (w 0x11c5ef400d8236 0x25644ae891b09ea 0x12a2008c9431186 0x1b1c1bf8ca30206))) (q (q (w 0xfc428d86e71562 0x39840da8008803f 0x105c27780f3007e 0xf4c02385410a7a) (w 0x2104191844f17be 0x256449f8a691236 0x2d404481d71286 0x1e1434987eb03c2)) (q (w 0x5ac00080050d56 0x93c39440098392 0x2400840258452 0x1aac3c280b50112) (w 0x260e48001000a 0x2c0c052849b0405 0x242b380570a36 0x7241ce80251082)))) (q (q (q (w 0x2d4044812902d6 0x1b54001800d03c2 0x400580050d3e 0x9042e283168013) (w 0x1e44031874d0b62 0xc3418589d30582 0x101448d88b31ce2 0x3da434f8b0b0daa)) (q (w 0x24c04c86ab0e1a 0x7c008c129126e 0x340048937010a 0x400185f703be) (w 0x2d400280890252 0x72401240098016 0x7e00280890252 0x264a023c00d0015))) (q (q (w 0x22409481c9004a 0x1a7c36a8009016a 0x19e000800b000a 0x13f424f8dc300d5) (w 0x1af2021c3230086 0x1b1440287ad0b9e 0x11f423982d10f22 0x13d434284d706fe)) (q (w 0x21044c1804312ba 0x230c4ac893f1272 0x1a4c40581e11286 0x21435587a50f32) (w 0x4a449b80930132 0x1a605a80050112 0x1754036c2790f19 0x303c120859f04de)))))))) (q (q (q (q (q (q (q (w 0x274c0fc82c100c6 0x1a4114830d0616 0x24dc00880990126 0x2c2c513804700ce) (w 0x17dc34f86970daa 0x22409480010006 0x77c00480b5000a 0x15a41d540038016)) (q (w 0x263738ab100d6 0x2a1c114802b14d1 0xb2c0b581831de6 0x1a7c36a8265179a) (w 0x1aa45738697144e 0x1ca449c400b8002 0x460b581cd0466 0x44065802b16c5))) (q (q (w 0x1c34132816b0306 0x43548ae70d56 0x32544f040478016 0x8bc1528b4106fe) (w 0x21442388290172 0x20dc08981190112 0x1fcc0e883051082 0x2a9c1538f1b0dfe)) (q (w 0x1aac3868265008e 0x2c000869f1616 0x91c3a38020808f 0x1e7c11e8089017a) (w 0x405409682c10616 0x3dfc02c8e711166 0x289c34f86d51236 0x1aac38680b70d2e)))) (q (q (q (w 0x60c008857f0132 0x8600082650016 0x118c7b586130f35 0x9940c180110042) (w 0x8615d800b0002 0x24542d9837f0171 0x82411f805d1272 0x1cbc3ad8279055e)) (q (w 0x24c3c98847025a 0xc140898089010a 0x1fcc0e881f90582 0x2a9c1538b110dfe) (w 0x2c02380af0042 0x1aac34f870d1616 0x99400085950c5e 0x3a4401588708017))) (q (q (w 0x2b9c132816b02da 0x86c46c40218d52 0x184c01082a70146 0x2c4718265150a) (w 0x2c01040478002 0xb840b481d08043 0x2c4437f870d01b6 0x11c01086ab154e)) (q (w 0xc00a800b1152 0x862cb818c8017 0x11e000800b0006 0x90410583110bad) (w 0x1a7c36a8b0b060e 0x18c197825d0f9e 0x24d400887930d9e 0x8cc54388bb1272))))) (q (q (q (q (w 0x47c0b5818302fe 0x181c58b4011824a 0x1f1c2a1844513e2 0x12542778b4b0b06) (w 0x186202cc12d167a 0x373c42b82bb1682 0xd6c02c861d035a 0x1aac38681d1010a)) (q (w 0x4a404481190226 0x4402cc001054e 0x462fb862f0002 0x181c6e782bb0c8d) (w 0x4b4331851b0ffe 0x1fec2d8405d810a 0x264c7bf8a871076 0x234031805d00cf))) (q (q (w 0x1a7c2bf8b0b0132 0x5ac2b985f70002 0x146c1ad801c80bb 0x15fc04280890002) (w 0x2340318067003b 0x1a7c2bf8b0b0132 0x5ac2b985f70002 0x60c0bf817b00ba)) (q (w 0xc00580470022 0xc02380110dfe 0x27d447540118016 0x1842b685f9082e) (w 0xae42b38b0307e2 0x7434981550f5e 0x3a4443881a10112 0x840b5816d0306)))) (q (q (q (w 0x2c00080030022 0x840d0805a803b 0x2c00080030022 0xaec0a84047803a) (w 0x3c6c03288331b2e 0x1c3446c812f0076 0x11c35582a70dfe 0x2c0088021003a)) (q (w 0xaa005c0030002 0x463548ae704ca 0x264a006c00d0015 0x5ac00f8a690056) (w 0x1a7c36a8265016a 0x7600086a915ce 0x210448d83d31ab9 0x264049804f005e))) (q (q (w 0x3da41648339010a 0x745538b11126e 0x1a5c38686d5144e 0xc00a86ab0d3e) (w 0x224094800103ae 0x2c0f080b5000a 0xaec149401d801a 0x1b5400f89931082)) (q (w 0x40f080b50d3e 0x5ac001800d003a 0xce4137401f8016 0x18c187824106be) (w 0x39c415d89d30616 0x1b546e7891b122e 0xeaa01dc69f1616 0x110406783c1006e)))))) (q (q (q (q (q (w 0x210415d84631dde 0xde00281d7127e 0x167c105806d04dd 0xb041208c0f0f22) (w 0xc34185806303f2 0xec01b822913a6 0x21404f80990126 0x24dc36a8b0b144e)) (q (w 0x4a40eb869f0d2e 0x7c05a80050112 0x784006801d0bee 0xe00580030002) (w 0xacc78e89c91ca1 0x18740c68115056e 0x23bc178815c8017 0xe32006c8f3115a))) (q (q (w 0x4a4092811f0506 0xb341618266803b 0x1b542bf830d0132 0x13442a401f8d3e) (w 0x7c09481190112 0x170c2e4890108b6 0x23d45d68b6d173e 0x1a7c58588fb115a)) (q (w 0x447c88d50452 0xd246968152803f 0x7340b788cb054a 0x46442a81f10226) (w 0x4b447c81e3106a 0x165446a81290112 0xde001801f0002 0x103c5288b011201)))) (q (q (q (w 0x2e400782a106fe 0x3401b81d1010a 0x22442a812d1682 0x165408981290232) (w 0x1a7c58586ab0e1a 0x23e40f188350452 0x23f400f88d50002 0xb7c3d3400f8006)) (q (w 0xc2c04c8093006f 0xee37f857f061a 0x23e4114801f001e 0x434f86d511aa) (w 0x31aa007c00311fa 0x3d341a4851f1a5a 0x1a7c36a8e8d061e 0x151c46a80050112))) (q (q (w 0x3c0f08835103e 0x235447c82290006 0x99a00fc0030002 0xb34161845b0716) (w 0x2eb41868b6d0b92 0x23e445688f50452 0x2c2c36a88fb11aa 0x224094801f0d3e)) (q (w 0x235447e800f000a 0x10da007c0010006 0x170c20885b306fe 0x33fc325864900d6) (w 0xbdc0ae401f8696 0x4b447988ad11de 0x165446a81290112 0xaec7a08a08808f))))) (q (q (q (q (w 0x434b8a27054a 0x4b45a0801e809b 0x464023808910aa 0x2c2c2ca81130252) (w 0x23e446a82290d3e 0xc007804d0002 0x235447c82290076 0x4001869f0daa)) (q (w 0xde01b830a803f 0x3bbc00e81810145 0xee46a88ad0846 0x1b741c485752011) (w 0x23d401d88ef161e 0x1aac3c288fb115a 0x2db41d985c3001e 0x2eb447c88d50452))) (q (q (w 0x400f869f1616 0x2fc051403b8006 0x22b42118eef003a 0xecc2e18e9d11f6) (w 0x23e446a822916da 0x434f8b0b175a 0xabc3d08b2a803b 0x8fc0c486d10e5e)) (q (w 0x232c05f825f0d1a 0x23bc58782a70e52 0x2db41d9803b003a 0x22b447a8229175a) (w 0x1a7c58588fb11f2 0x7c74e800f0c5e 0x235408f81250002 0x3bbc41a401d8006)))) (q (q (q (w 0x2eb4587808d0b86 0x7c00e857f0002 0x3c001869f1616 0x7e1878c2a803b) (w 0xaec114803b8616 0x7842a38129106a 0x740eb80050112 0x23e434f86d5001e)) (q (w 0x3e00188d50002 0x13a41bf85110751 0x1324457401d89da 0x125424c800d0d4e) (w 0x8a40f18835003a 0x1a7c58588fd11f2 0x215409480891682 0x3c08988d50232))) (q (q (w 0xc32006c0010006 0x12c1148099006e 0x3437f857f003b 0x447c869f0daa) (w 0x9aa006c00311aa 0x23cc02882730f02 0x73411987291196 0x22b4092805902d6)) (q (w 0xc46a800111f2 0x36006800f0bee 0x1bfc2bf86d50039 0x235400088f90d3e) (w 0x1122006c00d0006 0x232c16982730556 0x760e480df0e52 0x36641c186771821))))))) (q (q (q (q (q (q (w 0x3e1c4798a51197e 0x260c02180091202 0x2140498099161e 0xc2c16f801d126e) (w 0x22b447a8229061a 0x4a440f800f11f2 0x20d446a80050112 0x1ebc47e800d03c2)) (q (w 0x1aac3cc86931016 0xc34f8b0b0daa 0x1b5401d40098002 0x2415d82290d3e) (w 0x7842a38129106a 0x340eb80050112 0xc46a800111f2 0x9cc367826a8013))) (q (q (w 0x73439488cb00a2 0x1d9a006c11f024a 0x2eec46789010082 0x1d415088f3094a) (w 0x2c3c4c187930ace 0x340e880850126 0x22b447a81e3106a 0x165c00785f711f2)) (q (w 0x1aac38688fd0012 0x215409480890002 0x3600188d50232 0x114c0a685a70111) (w 0xd7c2c186d918d6 0x4dc1a487ad1a5a 0x23f447a8dd30c26 0x3d340f786930fd6)))) (q (q (q (w 0xa840a78bba803b 0x2e4c18a80891202 0x1b44187801d10aa 0x26418589830d8a) (w 0x2ba400b822904d2 0x23e4456851b11e6 0x242cb800f11aa 0x1b54355870d11fa)) (q (w 0x12c042816b0d3e 0xc00686ff0afe 0x342bf8b0f0002 0x15dc294400d8006) (w 0x23cc1e9869908f6 0x3c7ad8567157a 0x1aac3d280090b2e 0x1404481290002))) (q (q (w 0x5e001800d11aa 0x5c4778b0f1f19 0x1e1400680050112 0x447c88fd0d56) (w 0x63400740038006 0x400180090b2e 0x126c2cb8abc8003 0xfc4581851b1c16)) (q (w 0x7c183400380ae 0x232c39482a5065e 0x8a47c486970e8a 0x1b2436f4009913e) (w 0x3e00c800d8142 0x224444c81870012 0x108c00080d91116 0x1b4c77d4009815e))))) (q (q (q (q (w 0x270c06182a90062 0xc3416f82cb065e 0x61c01282290616 0x224444f88991146) (w 0x289c000889b1116 0x1a7c58586970e8a 0x660008890802f 0x242fb8b81002d)) (q (w 0x260b580010006 0x11c432c85890acd 0x2dcc77f40179606 0x2714399401d8256) (w 0x44c00e808916e2 0x9a00ec2cb0b5a 0x1634050865505ce 0x1b4436587c10dc2))) (q (q (w 0xc3c11d8227005a 0x61c00e899b061a 0xb2c00b8899030a 0x17dc00485ad1cd6) (w 0x29f434b86db0e8a 0x108c05780190d3e 0x26000816b1116 0x9602580d9001d)) (q (w 0x33c035803f1099 0x127c23883e70ac6 0x1ba416d82510112 0xc3415f82cb1fa2) (w 0x1ca41528085004a 0x641328229202a 0x22844458423015e 0x16540b58001113e)))) (q (q (q (w 0x941a4804e804f 0x9c7c482650e52 0x289c3558799113e 0x2bc00c86970e8a) (w 0x24450888b0846 0x5e404040278002 0x1ac43581eb02ea 0xce4507802b1786)) (q (w 0x2a7c11383050de6 0x289c21180d9004a 0x1aa457386970db6 0x222c44d816b015e) (w 0xde13285ad0002 0x1b6c33c830f0059 0x4400c402d8d2e 0x1f04029403b82d6))) (q (q (w 0xb40bc86d10baa 0x275c54f8239044e 0x1aa45738697144e 0xfe000888b1136) (w 0x1b6c37983391785 0x14ec26285bc8087 0x10c15f82cb091e 0x5c401f80850942)) (q (w 0xdc01d886b02ea 0x445080190d2e 0x22201dc5ad02d6 0xfe2c881171592) (w 0x87c29383611c5d 0xabc105803f005e 0x1bcc3df873504f2 0x88411383050f52)))))) (q (q (q (q (q (w 0x944eb8a9f0472 0x1a5c36d8a270846 0x222c44d86a915ce 0x6142d680011142) (w 0x1efc0294025830e 0xb43d485d50596 0x275c54f8239044e 0x1aa45738697144e)) (q (w 0x61c000888b1136 0xc2c152801e805f 0xbc0068227053a 0x6140c38265004a) (w 0x16b401d88991f12 0x289c00488a1004e 0x2bc00c86970e8a 0x26000888b0846))) (q (q (w 0x382c2228c011d81 0x13f2006cab1168a 0x183c453884d134a 0x22412d806115da) (w 0x39ac1cf85b71476 0x159c2c48a99113e 0x2c2c35589fb0f32 0x22441f885f70d3e)) (q (w 0x3400cc37f0002 0xa4200fc0090002 0x184c3ae84d5026e 0x1844306833f07a6) (w 0x96c12e82e51146 0x252c51d8da7031a 0x8a4448889b0b2e 0x1dca012c001113e)))) (q (q (q (w 0xefc1cb8e15020a 0xa84220806b025e 0x1a9c24f81131306 0xc40958088804f) (w 0xc3c035830703b6 0x96c131835f15ca 0x382c4658729054a 0x3a944518027010a)) (q (w 0xd24012832b093e 0x1d1435587a5032e 0x226c34987eb0d2e 0x444f82291122) (w 0x13a404440258226 0x11c42c184ef09a2 0x944358edb0a92 0x233c44886ab0f4a))) (q (q (w 0x7c44c81130002 0x3792012c0010012 0xad445388a30352 0xd7c1ed82a50576) (w 0x228a013c3491e9a 0x3a941bf88a714a2 0x11c4222843b079a 0x3f5476d882307a6)) (q (w 0x1aac3d2802710d6 0x1a7c58586930fd6 0xc2c15f82cb061e 0x227c1148025061a) (w 0x226444886970e8a 0x222012c001003e 0x7406981230e3a 0x262419f401d8226))))) (q (q (q (q (w 0xb2c782803d0d16 0x120417287130eba 0x8ec172820b0d9e 0x74186899b044e) (w 0xb2c51d825d04c6 0x942d68e6b1296 0x1a7c53e86970e8a 0x2244445889b0bee)) (q (w 0x24000801f1132 0x229c27a85c6803b 0x224097835f0646 0x13c09682a50606) (w 0x289c44f8595202a 0x444886970e8a 0x38bc783865c803f 0x162433488a70e62))) (q (q (w 0xb6c2de83cd0dd6 0x126c13c82390602 0x21470589d7153e 0x1a5c51385a90942) (w 0x1aa457386931016 0xafc445889b015e 0x9600088910582 0x2a9c5888339003e)) (q (w 0x240008891179a 0xca200fc01d002a 0x13c394800f07be 0x2f34445889f0b2a) (w 0x2a9c16482bf04ca 0xf7c6de84d4805f 0x222c1828a9f001e 0x3e16482651132)))) (q (q (q (w 0x92c53185231b79 0xc645388990112 0xcc7168ce31b5d 0x34b401886251ec6) (w 0x544538243109a 0x150c07f40318002 0xc41e6881908e2 0x1aa457386ab13f6)) (q (w 0xbc00780011132 0x2a9c58882bf0672 0x224444c8bcd04ca 0x1aac3d284230002) (w 0x2b9c34b8745144e 0x7c00a80af0d52 0x29a004c01d0012 0x150c36c84451732))) (q (q (w 0xfc402b851b0a7a 0x1b6430e89a6803b 0x196423889b10a86 0x96c308860f0b12) (w 0x1a7c53e82cb1476 0x229a00fc3f11122 0x1842778a7705e6 0x52404487c70a86)) (q (w 0x27ec0e0863f134e 0xbe70c83f10d56 0x400e816b003e 0xa7405986d8803b) (w 0x21ac0bc819f153e 0x289c13286f30056 0x1aa457386970db6 0x5ac416888b1136))))))))) (q (q (q (q (q (q (q (w 0x5400088910596 0x2f8c5a7824c8063 0x4b473280b30112 0x227c2ca90150e52) (w 0x44488265105a 0x52427782348067 0xa3c10b403d8b06 0x22416b812b0496)) (q (w 0x2a8436884710936 0x150c3d0853b00e6 0x5d40b88033007a 0xeb4132802b10d6) (w 0x1a5c5138a0f04ae 0x222c44d86a915ce 0x5ac00e80011122 0x160c5318022807b))) (q (q (w 0xf2011c6ab13f6 0x2400e80150062 0xf4c5f584e28063 0x184c71786030b12) (w 0x150c011403d84ca 0xf43ef86b5114e 0xcc15f83390b52 0x1a5c5138aa71622)) (q (w 0x224402b86a915ce 0x540188bcd0002 0x240008891003a 0x21ac2a18c8e803b) (w 0x399441186d90c76 0x1a4c3f589a71146 0x3c746f080228063 0x262c1088597114e)))) (q (q (q (w 0xc430e818d06b6 0x7401ec0011132 0x4f4609403f8012 0x16242d885c30c8a) (w 0xc430e818d17c6 0x227c114869f1616 0x226401f80011c32 0xfe0048001003a)) (q (w 0x162c11482c71531 0x1a7c585889f16ee 0x222c44d86a915ce 0x19a435b404384ca) (w 0x14942938a7f0c06 0x11e3548ae70a86 0x269c025c35b114d 0x10c02386d90046))) (q (q (w 0xb2c379833904ca 0x444886970db6 0x444c8891179a 0x2cc5a7404d802a) (w 0xa8c80a87290112 0x229c4488265113e 0xd2406b900c809f 0x1524550886b1bca)) (q (w 0x229c02780230a86 0x289c018835b17c6 0x441688990d2e 0xfc00a804d009f) (w 0x4447801d0012 0xe1410790008013 0x13cc278844f174a 0x13ac0148fa8803b))))) (q (q (q (q (w 0x74426808902ce 0x22545a984ef0286 0x1aac4fd8785113e 0xc3c08986930fd6) (w 0xfc0c688a2807f 0xc342cb85f70a42 0x1a5c3a28da70596 0x444f82291122)) (q (w 0x374c3098136807f 0xcd4140828d0a0e 0x2e940a185430a8a 0x17dc4518ff916a6) (w 0x1e1444f888b1136 0x22644fb86930fd6 0x444a86ab13f6 0xc346d3803f0862))) (q (q (w 0x8a434b82cb0e8a 0x42cb8891113e 0x3fe435c403f8012 0x14624b8740809b) (w 0x14f42388c0b155d 0x1443b983f70a72 0x36b415484b480a7 0x14c44c89f70eca)) (q (w 0x104778808906f2 0x17dc453804d0ac2 0xb2c445889b0b5a 0x29f434b87451122) (w 0x2d4c25684ef0d3e 0x27ec4518ba50a86 0x16600088950d56 0x39ec17782811bc9)))) (q (q (q (w 0xb3a02dc69f14fa 0x21341868c89005a 0x222c44d84f7066a 0x1a5c3a286ab0f0a) (w 0xb627786930fd6 0x39ec4358c991bc9 0x22402d88991046 0x150c02c8d49005a)) (q (w 0x3fe45a98ba509de 0x2244165803f1146 0x2444a86ab13f6 0x3d4432a402d8002) (w 0x3cdc0c685891e3a 0xb2c34f8a7d005a 0xb6000803f1122 0x1db433686170da5))) (q (q (w 0x310432a84ad1706 0x2e942e28041044a 0x229c1658a5716a6 0x224444a889f1146) (w 0x1aac4fd889b1116 0x29f458586930fd6 0xfe3548ae70d3e 0x3e3427980451c8d)) (q (w 0x19a42388eeb0112 0xf1462086550cb2 0x2d4c5d28a5709de 0x225444f88a30596) (w 0x1e1444d888b1122 0x1a7c53e86ab13f6 0xfe01f86a915ce 0xb400480150002)))))) (q (q (q (q (q (w 0xec438d8978808b 0x1aac3c288990202 0x31440f940599136 0x41402c84010ee6) (w 0x1584020808906f2 0x16b42c888a7009a 0x150c5a984ef1ff2 0x1aac4fd88a3174a)) (q (w 0x18da02dc001112a 0x16c63e85c315e6 0xce40cf886b037e 0xcc40b584ef0a86) (w 0x2f341658b53174a 0x22544518ff904ca 0x164400a80011122 0x1a5c36d86ab13f6))) (q (q (w 0xb400486930fd6 0x1fc54f4045808a 0x5e419d833d02e2 0x289c1658815179a) (w 0xfac416405b8d2e 0x1dac02387d50c26 0x99401588990202 0xce43548ae702d6)) (q (w 0x3bc402d886b102a 0xb2c5e6888b1136 0x12c02186970e8a 0x540228891112a) (w 0xb60048001005a 0x39ac44f889b00bd 0x14470d40458bee 0x22403989f10402)))) (q (q (q (w 0x13bc2b08aeb0a86 0x229c5a986d9169e 0x1142f786d8808f 0x3fe4451889516a6) (w 0x2d7c09d40458002 0x2242e1886b01fa 0x2a6449585b10176 0x224430e818d0b12)) (q (w 0x386444f8229112a 0x2c2c35587a51132 0x11400580010d3e 0x417580468017) (w 0x294a022c0011146 0xd2444c86d91bea 0x1145018001112a 0x5413288951ff2))) (q (q (w 0x2be2022c0011122 0x184c1e9827f1002 0x16242ca8e2f149a 0x2b9c132812d092a) (w 0x17a403540478d52 0xaec5258c211bca 0x150c41689ed1542 0x2d3c531844508a2)) (q (w 0x2f8c45380470112 0x1aac4fd889506b6 0xa1a023c0011122 0x12e1a489c919d2) (w 0x294c7ea861310d6 0x1e9402388990202 0x5413280450d56 0xb444888950016))))) (q (q (q (q (w 0x223a004c0090002 0x26004802d8002 0x19340b581ef003d 0xfc402b80010a7a) (w 0x5c0b58018803f 0x150c6b1882d001a 0x1a7c4fd8a7d003e 0x444882cb0d56)) (q (w 0x3600088a30012 0x115402a847707c5 0x3f5476d8a3b119e 0x226c4358a6f1046) (w 0xf200bc6ab0f4a 0x108c004801703de 0x226445188910bee 0x16ba006c00d0002))) (q (q (w 0x189444f8a570b8a 0x12b42a684ef0112 0x21ac6b185850d5a 0x7c40f6882d134e) (w 0x1aac4fd889b0846 0x228c020869f1616 0x253c44f40178002 0xc5433f839b0112)) (q (w 0x229c00b884d0ac2 0x224416588a30b22 0x295c44f40178002 0x6543348c810caa) (w 0x150c32683e7143a 0x7c40f6882d1ac6 0x1aac4fd88a30b22 0x15c000869f14fa)))) (q (q (q (w 0x5e401b830c8033 0x222c44d81ef10d6 0x2f3434b87450596 0x29ca00fc0011122) (w 0x18941cf801f17d6 0x22442c880150086 0x27200fc0570002 0x4bc27b895102d6)) (q (w 0x64426801f0112 0x400b88910596 0x27200cc009001a 0x22440f881ef1f12) (w 0x295c32a401f8002 0x1894594889f0cd2 0x129c34f8a7d0f2e 0x208c277886b03da))) (q (q (w 0x7c41689a70b0a 0xb2c45180191132 0x5c35589fb1122 0x36004800d0002) (w 0x22444f837900a5 0x226c453804d00be 0x22544518b5309de 0x1b642a1869f14fa)) (q (w 0x3f8200bc5f71ff2 0x660288a310036 0x1efc267858d0cb1 0x7427987650ef2) (w 0x5c19180190112 0x21ac411854d1132 0x1e14277889b03da 0x1a4c3f586ab13f6))))))) (q (q (q (q (q (q (w 0x12b42a1869f14fa 0x228c5a98ff90db2 0x5e2fb8001112a 0x7bc3a98e650815) (w 0x66451889b032e 0x29fc4cd82e70ce1 0x139427584710226 0xdbc3bc880306fe)) (q (w 0x226c00c886b0a9a 0x1e1427786930596 0x12b434b87450d56 0x664518b530db2) (w 0x644118e4d0061 0x13dc28185050112 0xb2c7fc8017109a 0x22544518b531122))) (q (q (w 0x3400485f70002 0x21ac0bc8284802f 0x226c00481f103da 0x1a5c51388911116) (w 0x40068017002a 0x328413282588033 0x5cc6a480591bca 0x21342b084f70a06)) (q (w 0x224401f85ad0032 0x22544518b5309de 0x347fc86d90a86 0x3600b80150002) (w 0x99440a8ac316b1 0x208c44c40178596 0x7b44d3802f10d6 0x171a00cc00103e2)))) (q (q (q (w 0x227c4c7801b862a 0x38644538561109a 0x3400480010032 0x227c6f18eb68033) (w 0x16241ab8b0b1146 0x20847eb85fd0d3e 0x3400480010032 0x280a005c00d0016)) (q (w 0x4b40f881ed009e 0x4cc28e80890ac2 0x165400a800d0012 0x229c00588a31136) (w 0x3aa00cc001113e 0x90c309884d03e2 0x1fac2a183530d6a 0x229c02286930046))) (q (q (w 0x64000800b0012 0x22e450b4019801a 0x189c297401d8fb2 0xd4c1ab88191bce) (w 0x147c00e8595008a 0x3400c800b0012 0xd641a985808017 0x2242006c00b0012)) (q (w 0x12e200cc0010086 0x13a00fc1ed0692 0x6434b8a270066 0x6a017c00d002a) (w 0xbc0f8884d0ac2 0x245f1835b049a 0x6e000889f0016 0x22444c80190259))))) (q (q (q (q (w 0x21ac228808f1046 0x240f881ed105a 0x22540068595002a 0x2c000835b0036) (w 0x1114629882c805f 0xc5442f81e7132a 0x934017884d0ac2 0x22540058be306b6)) (q (w 0x93200dc01b0002 0x40048be3003e 0x164441f401f8016 0x37941a18aa10dca) (w 0x6c442f8445201a 0x8c2a185491132 0x8e000824d06b6 0x164044854303f9))) (q (q (w 0x114442f808f0a5a 0x1aac4fd85ad105a 0x1584037402f912a 0xc615d81f1109a) (w 0x23c296804700b1 0x20b4017845110be 0x8c44a8b890062 0x5400486ab13f6)) (q (w 0xd6c00d85ad001a 0x21ac0058be3049a 0x1932004c001003e 0x27f2005c3f100ae) (w 0x64450400d8bba 0x1404440198002 0x8a42b38f0a8037 0x142cb869f1616)))) (q (q (q (w 0x385200fc001113e 0x1dc7e480e90ada 0x9b4005818f15ca 0x19a41878cc7004e) (w 0x1f5c4c886310006 0x16c43e187eb1016 0x159c27c8589109a 0x13d40eb80570452)) (q (w 0x229c45185c50036 0x24000801f113e 0x24c43e886428007 0x18f413d82290c12) (w 0x38947fc81111706 0x226c4458003112a 0x171400d84f50bee 0x148444f88a71146))) (q (q (w 0xe0048001003e 0x3f541528c2b10d5 0x2af430983d30c72 0x3e3c2c4826d0c1a) (w 0x8a43eb8f0b181e 0x290c1878669198e 0x6dc4d787eb1616 0x2264349869f0d52)) (q (w 0x75c45185c50006 0x13d444f8891000a 0x2400d8001114e 0x33a430c882a8007) (w 0x1abc571804b0c16 0xc30e80830042 0x2c9a001c0090002 0xc3c426860903fe)))))) (q (q (q (q (w 0x159c6d3813f112a 0x6c00285970a66 0x444f82291122 0x37346f18c0e8017) (w 0x17f47eb80ef0b12 0x227c114800b003f 0x1a7c58586970e8a 0x445180030012)) (q (w 0xd2404586b28017 0x368400686691f12 0x7c006c8990036 0x1a7c53e86a90452) (w 0x227c44888a30016 0xd6c00180090002 0x14c41fe40038006 0x110c2d58049143a))) (q (q (w 0xdfc1c58b85081a 0x274c60782a9010a 0x405454f8f0b14a2 0xc4433482291e2a) (w 0x17140db8cbf0626 0x228444f80051146 0x289c349880b0b2a 0x1a7c58586970e8a)) (q (w 0x224400180090036 0x1b1a005c001114e 0x944416864d00e2 0x213404280b107a6) (w 0x40542f38a9f0c06 0x2c14309822904ca 0x224400281d700ae 0x1d1451388a1113e)))) (w 0x6c3548ae70d2e 0x45508de519d2 0x1f97c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,31),(1,15772467255),(2,1761313),(3,15839486109),(4,450592),(5,136355549855799),(6,1032553826445619864998326312990),(7,270912167810075433688257380941101327148007430602022928),(8,986374640392560699),(9,121510732652577),(10,1917034),(11,8117553743979696578615),(12,128658296430647),(13,704545),(14,136904365736050),(15,40047740026386762234066338341705932833),(18,4685778898748004098799841910906931),(21,13356429084006107930666),(22,54),(26,72846414689906435355443345),(28,128646887227418),(29,579425761932246950865940176923),(33,70730646467702498093621278),(65,16175046689),(69,121506571231262),(106,1121523315506872434),(160,1121499672650973329),(255,136903761952921),(264,1085496714356662387),(293,1117010360835227670),(365,124258908258418),(374,856725237389638849465598566430),(405,117110606110834),(429,2040049),(446,1121526064285810802),(565,463918595677175822),(620,1540279456911376406),(625,1067469673812541582),(638,136904768585881),(655,131957100290162),(665,1058466323318284403),(691,129207784661199),(693,12765628834750780792858),(714,15705358563),(813,1693419988130267224),(829,136905037152370),(831,544983387359035417),(841,413),(842,66528238829624),(843,432),(847,420),(852,416),(853,428),(888,136905641001160),(904,3318049),(918,1666456670857748530),(930,3547447),(962,3514703),(970,3449175),(994,124258907996274),(1007,136905036890226),(1022,32989308665882),(1034,58827899101234),(1037,62128581705807),(1043,3948067152569081397327),(1045,10470162465),(1205,136355213844595),(1240,1058466873409683663),(1299,3547439),(1313,3416411),(1321,486447589735653418),(1342,3449203),(1359,1360145915297710094),(1360,14765432946),(1363,58827831918618),(1393,15839494325),(1395,3416427),(1407,702611573675876394),(1416,58827899101210),(1450,1585317102519705677),(1475,1121531008933756958),(1483,113813010128967),(1506,103375480398456633684475911),(1510,517972784979566618),(1517,846738858258849840),(1521,1974445),(1612,129207381631133),(1725,1044962122311016591),(1750,549957784193497929607120731413282958934050),(1756,66526628208720),(1764,1049465171377447046),(1778,98967590600734),(1793,12618608887587232473170),(1804,129208119345182),(1810,1035941169831927838),(1815,1630362445917470779),(1911,132506722099345),(1912,1396182408629731369),(1916,10201727009),(1946,10470228001),(1988,119857236893723),(2026,1558295503815794717),(2031,465522895143708307142464802077541291606022),(2044,131955220422686),(2054,132506654998697),(2058,11142315362309506523184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2253226 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x1f1429d80f505b5 0x20c00f8e0308e2 0x13d434f87950b2a 0xc0058019114e) (w 0x66004801b0002 0x3bbc06780291b91 0x2c44168463006a 0x405454f82a5010a)) (q (w 0x227c00281d70452 0xc34b8a271142 0x2c00480011122 0x25c7ef400b8032) (w 0x209c2358bc50896 0x225471283d916aa 0x13d400c88990016 0x227c44d888b114e))) (q (q (w 0x1e5434987af1142 0x6c35587850d3e 0x2e00080030012 0x10c00cc51f0039) (w 0x224400185951142 0x2c1ad80010016 0x159c39689b08007 0x1c441548dac8017)) (q (w 0x65c1a481e917b6 0x6c27a889b1116 0x1ff200ec69f14fa 0x2f6a00fc1a30336) (w 0x21ac1a4801d055a 0x2c44a881b003e 0x29f4778800d0026 0x1a7c354867f0e8a)))) (q (q (q (w 0xb2c2fb85ad0d2e 0x13d40018e191122 0x2e004801b0002 0x8440418ae31bc9) (w 0x25ac00588a30c3a 0x229c0018e190012 0x2e1c359400b8002 0x761a48c990282)) (q (w 0x7fc2ef86f10d41 0x3cd200fc32309fa 0x4c00f8ef9003a 0x1aa453e800d0a66) (w 0x386400281d70d3e 0x2400188910016 0x5ac008400b8002 0x20540cc800d10d6))) (q (q (w 0x1aa400a82cb179a 0x92a008c69f14fa 0x162418187c508e2 0x2a9c3348e2f0d2a) (w 0x5ac0c586b30c26 0xd24015808b000e 0x2b9c00a8265000a 0x6c45384f50d52)) (q (w 0x24448800b0022 0x66440a40058002 0x94588401d954e 0x7e00088910076) (w 0x40d1819b0071 0x20c5508de48043 0x11147fc900d17c6 0x7400f80211b72))))) (q (q (q (q (w 0x75c002886b1056 0x229c00a80030036 0x24448800b0022 0x35ec1af40058002) (w 0xf4c18785c309c6 0x1a5432d8589112a 0x19a47178a530c06 0xcac35a86b30c26)) (q (w 0x9940eb83490116 0x1aa457386931016 0x136200fc01b09ea 0xf4c6dc82ed172e) (w 0x742b58339001e 0x2bfc0f28fd50a92 0x54132886b1f12 0x1a7c3ca8697144e))) (q (q (w 0x13d43548ae71486 0x226400f88990036 0xc4538011000a 0x400580151122) (w 0x4c00b40058012 0x1c28a8f34801f 0x1624717861306fa 0xd6c007801901aa)) (q (w 0x2b9c00a88910006 0x2c00480010d52 0x343544003800a 0x2bfa003c69f14fa) (w 0x19ec3ef808b0672 0x642c48e2f0c26 0x54132835b000e 0x2c3548ae71122)))) (w 0xc44c80050012 0x2d0002 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h96 h97 h112 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2253226 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z296 u66 66),Z3955,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2083,Z3007⟩,⟨⟨Z472,(R Z4063 u93 93),Z472,Z472⟩,Z1343,(R u48 Z2240 48),Z3451⟩,⟨Z633,Z1751,(R u48 Z2458 48),Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,Z1955,Z2783⟩,⟨⟨Z322,(R Z3976 u79 79),Z322,Z322⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2114 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,(R u96 Z1438 96),Z2276,Z3524⟩,⟨Z683,Z1790,(R u34 (R u18 Z2560 18) 34),Z3737⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,(R u18 Z985 18),(R (R Z2009 u111 111) u119 119),Z2898⟩,⟨⟨Z395,Z4004,Z395,Z395⟩,Z1236,(R u98 Z2157 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z572,Z4131,Z572,Z572⟩,(R u96 Z1538 96),(R (R Z2328 u111 111) u125 125),Z3577⟩,⟨Z721,(R u98 Z1828 98),(R (R Z2646 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3934,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1032,Z2044,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),(R Z4043 u91 91),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),Z2205,Z3385⟩,⟨⟨Z613,Z4159,Z613,Z613⟩,(R u34 (R u1 Z1663 1) 34),(R u63 (R u48 Z2385 48) 63),Z3603⟩,⟨(R u48 Z786 48),Z1874,Z2682,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z893 18),(R u34 Z1917 34),Z2736⟩,⟨⟨(R u23 Z303 23),Z3959,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u82 Z1114 82),Z2091,Z3086⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),Z2252,Z3463⟩,⟨Z643,Z1765,Z2488,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z935 23),Z1965,(R u126 Z2794 126)⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z3983 u91 91),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u23 Z1186 23),(R u34 Z2122 34),(R u126 Z3221 126)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,Z1452,(R Z2297 u61 61),Z3540⟩,⟨Z702,(R Z1795 u97 97),(R u98 (R u82 Z2586 82) 98),Z3745⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,(R u82 Z999 82),Z2014,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z401,Z4008,Z401,Z401⟩,Z1247,(R u98 Z2163 98),Z3319⟩,⟨⟨Z590,Z4144,Z590,Z590⟩,(R u126 (R u96 Z1542 96) 126),(R u48 Z2333 48),Z3582⟩,⟨Z726,(R u98 Z1838 98),Z2654,Z3789⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1043,(R Z2059 u112 112),Z2965⟩,⟨⟨(R u65 Z437 65),(R Z4047 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3399⟩,⟨⟨Z617,Z4165,Z617,Z617⟩,(R u34 Z1719 34),(R u63 Z2394 63),Z3633⟩,⟨(R Z798 u32 32),Z1881,Z2692,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3863,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z903 82),(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u23 Z310 23),(R (R Z3965 u79 79) u93 93),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1121 82),Z2097,(R Z3094 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4097,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1398,Z2259,Z3473⟩,⟨(R (R Z667 u79 79) u93 93),Z1770,Z2513,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,Z953,(R Z1984 u55 55),Z2870⟩,⟨⟨Z361,Z3991,Z361,Z361⟩,(R u96 Z1222 96),(R u34 Z2134 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z542,Z4121,Z542,Z542⟩,(R (R Z1469 u31 31) u61 61),Z2307,Z3546⟩,⟨Z706,(R u34 Z1801 34),(R (R Z2616 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3921,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u48 Z2020 48),Z2922⟩,⟨⟨Z405,Z4013,Z405,Z405⟩,Z1259,Z2174,Z3327⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R u96 (R u95 Z1634 95) 96),(R u126 Z2361 126),Z3591⟩,⟨(R Z748 u31 31),Z1850,Z2665,Z3799⟩⟩,⟨⟨⟨Z276,(R Z3944 u91 91),Z276,Z276⟩,Z1076,Z2064,(R Z2991 u62 62)⟩,⟨⟨(R u65 Z446 65),(R Z4054 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),(R u48 Z2224 48),Z3422⟩,⟨Z624,(R u98 Z1735 98),(R u63 Z2401 63),Z3641⟩,⟨(R u96 Z820 96),Z1892,Z2696,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z910 82),(R u98 Z1944 98),(R Z2778 u62 62)⟩,⟨⟨(R u23 Z317 23),(R Z3971 u79 79),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1135 23),Z2106,Z3113⟩,⟨⟨Z518,Z4107,Z518,Z518⟩,(R u96 Z1432 96),(R Z2271 u112 112),Z3493⟩,⟨Z674,Z1780,(R Z2539 u97 97),Z3722⟩⟩,⟨⟨⟨Z175,Z3907,Z175,Z175⟩,(R u18 Z971 18),Z1997,(R Z2881 u55 55)⟩,⟨⟨Z380,Z3996,Z380,Z380⟩,Z1227,(R u98 Z2148 98),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4127,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1500,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨Z717,(R u34 Z1812 34),(R (R Z2641 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,(R u48 Z2031 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),(R Z4038 u91 91),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1283 u91 91) u93 93),(R Z2195 u59 59),Z3337⟩,⟨⟨Z606,Z4154,Z606,Z606⟩,(R u96 (R u95 Z1640 95) 96),(R u126 Z2365 126),Z3596⟩,⟨Z778,Z1866,Z2678,Z3805⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,(R u18 Z1087 18),Z2074,(R u126 Z2997 126)⟩,⟨⟨(R u65 Z452 65),(R Z4059 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),Z2233,Z3434⟩,⟨Z628,(R u98 Z1740 98),(R u48 Z2450 48),Z3661⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u97 97),Z2706,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3847,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z298 u66 66),Z3956,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2086,(R u126 Z3010 126)⟩,⟨⟨(R Z484 u2 2),Z4079,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1344,(R u48 Z2241 48),Z3458⟩,⟨Z634,Z1754,(R u48 Z2459 48),Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z922 23),Z1958,(R u126 Z2787 126)⟩,⟨⟨Z330,(R Z3977 u79 79),Z330,Z330⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2115 u97 97),(R Z3121 u123 123)⟩,⟨⟨Z528,Z4112,Z528,Z528⟩,(R u96 Z1439 96),Z2281,Z3536⟩,⟨Z687,Z1791,(R u34 (R u18 Z2561 18) 34),Z3738⟩⟩,⟨⟨⟨Z187,Z3913,Z187,Z187⟩,(R u18 Z986 18),(R (R Z2010 u111 111) u119 119),Z2901⟩,⟨⟨Z398,Z4005,Z398,Z398⟩,Z1239,(R u98 Z2158 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z575,Z4141,Z575,Z575⟩,(R u126 (R u96 Z1539 96) 126),Z2329,Z3578⟩,⟨Z722,(R u98 Z1829 98),Z2647,Z3784⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u23 Z1037 23),Z2047,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),(R Z4044 u91 91),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2211,Z3390⟩,⟨⟨Z614,Z4160,Z614,Z614⟩,(R u34 (R u1 Z1666 1) 34),(R u63 (R u48 Z2388 48) 63),Z3613⟩,⟨(R u48 Z790 48),Z1875,Z2683,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u23 Z306 23),(R Z3961 u79 79),(R u23 Z306 23),(R u23 Z306 23)⟩,(R u82 Z1115 82),Z2093,Z3087⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),Z2253,Z3464⟩,⟨Z651,Z1766,Z2499,Z3703⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z936 23),(R Z1979 u55 55),(R u126 Z2799 126)⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R Z3984 u91 91),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R u23 Z1189 23),(R u34 Z2125 34),(R u126 Z3222 126)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1453,(R Z2299 u61 61),Z3542⟩,⟨Z703,(R Z1796 u97 97),(R u98 (R u82 Z2587 82) 98),Z3749⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3918,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u48 Z2016 48),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z402,Z4010,Z402,Z402⟩,Z1248,Z2166,Z3321⟩,⟨⟨Z593,Z4145,Z593,Z593⟩,(R u126 Z1545 126),(R u48 Z2342 48),Z3585⟩,⟨Z729,(R u98 Z1839 98),Z2655,Z3791⟩⟩,⟨⟨⟨Z244,(R Z3940 u79 79),Z244,Z244⟩,Z1048,(R Z2061 u112 112),Z2968⟩,⟨⟨(R u65 Z440 65),(R Z4048 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3408⟩,⟨Z618,(R u34 Z1720 34),(R u63 Z2396 63),Z3635⟩,⟨Z814,Z1882,Z2693,Z3826⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R u82 Z906 82),(R u98 Z1938 98),Z2753⟩,⟨⟨(R u23 Z314 23),(R Z3967 u79 79),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1126,Z2100,(R Z3096 u59 59)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1403,Z2265,Z3488⟩,⟨(R (R Z668 u79 79) u93 93),Z1777,Z2525,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3901 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z964 u87 87) u91 91),Z1985,Z2872⟩,⟨⟨Z363,Z3993,Z363,Z363⟩,(R u96 Z1223 96),(R u34 Z2135 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z547,Z4122,Z547,Z547⟩,(R (R Z1470 u31 31) u61 61),Z2309,Z3547⟩,⟨Z714,(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3761⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3923 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),(R u48 Z2025 48),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,Z1260,Z2179,Z3328⟩,⟨⟨Z600,Z4149,Z600,Z600⟩,(R u96 (R u95 Z1635 95) 96),Z2362,Z3593⟩,⟨(R Z749 u31 31),Z1852,Z2670,Z3800⟩⟩,⟨⟨⟨Z277,(R Z3945 u93 93),Z277,Z277⟩,(R u18 Z1077 18),Z2065,(R u126 Z2992 126)⟩,⟨⟨(R u65 Z447 65),(R Z4055 u93 93),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),(R u48 Z2228 48),Z3427⟩,⟨Z625,(R u98 Z1736 98),(R u63 Z2402 63),Z3642⟩,⟨Z830,Z1893,Z2697,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z912 82),(R u98 Z1948 98),(R Z2779 u62 62)⟩,⟨⟨Z318,(R Z3973 u79 79),Z318,Z318⟩,(R u23 Z1141 23),Z2109,Z3117⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R u96 Z1433 96),(R Z2272 u112 112),Z3495⟩,⟨Z675,Z1781,Z2541,Z3726⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R Z2883 u55 55)⟩,⟨⟨Z382,Z3997,Z382,Z382⟩,(R u96 Z1228 96),(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4128,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1506,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨Z718,(R u34 Z1815 34),(R (R Z2642 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,Z2040,Z2946⟩,⟨⟨(R u1 Z420 1),(R Z4039 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1287 u91 91) u93 93),(R Z2196 u59 59),Z3339⟩,⟨⟨Z607,Z4155,Z607,Z607⟩,(R u96 Z1643 96),(R u126 Z2374 126),Z3598⟩,⟨Z779,Z1867,Z2679,Z3806⟩⟩,⟨⟨⟨Z288,Z3951,Z288,Z288⟩,(R u18 Z1089 18),Z2076,(R u126 Z2998 126)⟩,⟨⟨Z455,(R Z4060 u93 93),Z455,Z455⟩,(R u82 Z1332 82),(R u48 Z2235 48),Z3437⟩,⟨Z630,(R u98 Z1742 98),(R u48 Z2453 48),Z3665⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u97 97),Z2710,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z890 18),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z300,Z3957,Z300,Z300⟩,(R u82 Z1109 82),Z2088,Z3015⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1355,(R u48 Z2242 48),Z3460⟩,⟨Z637,Z1763,(R u48 Z2460 48),Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,Z1959,(R u126 Z2788 126)⟩,⟨⟨Z333,(R Z3978 u79 79),Z333,Z333⟩,Z1182,Z2117,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,Z1440,Z2283,Z3538⟩,⟨Z690,Z1792,(R u98 (R u82 Z2577 82) 98),Z3739⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3914,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),Z2011,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z399,Z4006,Z399,Z399⟩,Z1242,(R u98 Z2160 98),Z3317⟩,⟨⟨Z584,Z4142,Z584,Z584⟩,(R u96 Z1540 96),(R u48 Z2330 48),Z3579⟩,⟨Z723,(R u98 Z1836 98),Z2652,Z3786⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3936,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1038 23),Z2053,(R Z2963 u125 125)⟩,⟨⟨Z429,(R Z4045 u91 91),Z429,Z429⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨⟨Z615,Z4162,Z615,Z615⟩,(R u34 (R u1 Z1668 1) 34),(R u63 (R u48 Z2390 48) 63),Z3620⟩,⟨(R u48 Z792 48),Z1877,Z2690,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z901 82),(R u98 Z1932 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u23 Z308 23),(R Z3962 u79 79),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1119 82),Z2094,(R Z3092 u59 59)⟩,⟨⟨Z504,Z4093,Z504,Z504⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3465⟩,⟨Z653,Z1768,Z2511,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3897 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z937,(R Z1982 u55 55),Z2802⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z3985 u93 93),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u23 Z1192 23),(R u34 Z2128 34),(R u126 Z3223 126)⟩,⟨⟨Z533,Z4119,Z533,Z533⟩,Z1455,(R Z2300 u61 61),Z3543⟩,⟨Z704,Z1799,Z2594,Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3919 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),Z2017,(R Z2911 u128 128)⟩,⟨⟨Z403,Z4011,Z403,Z403⟩,Z1251,Z2170,Z3323⟩,⟨⟨Z594,Z4146,Z594,Z594⟩,(R u126 Z1546 126),(R u48 Z2344 48),Z3586⟩,⟨Z735,(R u98 Z1840 98),Z2656,Z3792⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,(R (R Z1070 u87 87) u93 93),(R Z2062 u112 112),Z2969⟩,⟨⟨(R u65 Z441 65),(R Z4051 u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3412⟩,⟨Z621,(R u34 Z1723 34),(R u63 Z2398 63),Z3637⟩,⟨(R u96 Z815 96),Z1886,Z2694,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z907 82),(R u98 Z1942 98),Z2756⟩,⟨⟨Z315,(R Z3969 u79 79),Z315,Z315⟩,(R u23 Z1130 23),Z2102,Z3111⟩,⟨⟨Z515,Z4104,Z515,Z515⟩,Z1404,Z2269,Z3489⟩,⟨(R (R Z670 u79 79) u93 93),Z1778,(R Z2537 u97 97),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3902 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z969 u87 87) u91 91),Z1988,Z2875⟩,⟨⟨Z377,Z3994,Z377,Z377⟩,(R u96 Z1225 96),(R u34 Z2137 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4125,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R (R Z1471 u31 31) u61 61),Z2311,Z3550⟩,⟨Z715,(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3924 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),(R u48 Z2028 48),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z411 1),(R (R Z4034 u91 91) u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1271,(R Z2191 u59 59),Z3333⟩,⟨⟨Z601,Z4150,Z601,Z601⟩,(R u96 (R u95 Z1637 95) 96),(R u126 Z2363 126),Z3594⟩,⟨(R Z750 u31 31),Z1854,Z2671,Z3801⟩⟩,⟨⟨⟨Z281,Z3947,Z281,Z281⟩,(R u18 Z1081 18),Z2067,Z2994⟩,⟨⟨(R u65 Z449 65),(R Z4057 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),(R u48 Z2229 48),Z3428⟩,⟨Z626,(R u98 Z1737 98),(R u48 Z2446 48),Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),Z1894,Z2699,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z914 82),(R u98 Z1949 98),(R u126 Z2781 126)⟩,⟨⟨(R u23 Z319 23),(R Z3974 u79 79),(R u23 Z319 23),(R u23 Z319 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2111 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1436,(R Z2274 u112 112),Z3496⟩,⟨Z678,Z1782,(R u34 (R u18 Z2551 18) 34),Z3733⟩⟩,⟨⟨⟨Z184,Z3910,Z184,Z184⟩,(R u18 Z981 18),(R Z2006 u111 111),(R Z2884 u55 55)⟩,⟨⟨Z385,Z3998,Z385,Z385⟩,(R Z1231 u87 87),(R u98 Z2152 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1508,(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨Z719,(R u98 Z1826 98),(R Z2643 u119 119),Z3771⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3932,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1025 23),Z2041,Z2947⟩,⟨⟨(R u1 Z421 1),(R Z4040 u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,Z2198,Z3341⟩,⟨⟨Z611,Z4156,Z611,Z611⟩,(R u96 Z1649 96),(R u126 Z2375 126),Z3601⟩,⟨(R u48 Z781 48),Z1868,Z2680,Z3808⟩⟩,⟨⟨⟨Z289,Z3953,Z289,Z289⟩,(R u18 Z1094 18),Z2077,(R u126 Z3003 126)⟩,⟨⟨Z460,(R Z4061 u93 93),Z460,Z460⟩,(R u82 Z1334 82),(R u48 Z2236 48),Z3439⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u48 Z2456 48),Z3670⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u97 97),Z2719,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),(R u34 Z1916 34),Z2732⟩,⟨⟨Z302,Z3958,Z302,Z302⟩,(R u82 Z1113 82),Z2089,Z3071⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,(R (R Z1363 u31 31) u59 59),Z2247,Z3462⟩,⟨Z638,Z1764,(R u48 Z2461 48),Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z934 23),Z1962,(R u126 Z2793 126)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z3979 u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u23 Z1185 23),(R u34 Z2119 34),(R u126 Z3220 126)⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,(R Z1444 u91 91),Z2285,Z3539⟩,⟨Z694,(R Z1794 u97 97),(R u98 (R u82 Z2583 82) 98),Z3741⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3915,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z998 82),(R u48 Z2013 48),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z400,Z4007,Z400,Z400⟩,Z1245,(R u98 Z2161 98),Z3318⟩,⟨⟨Z588,Z4143,Z588,Z588⟩,(R u126 (R u96 Z1541 96) 126),(R u48 Z2331 48),Z3581⟩,⟨Z725,(R u98 Z1837 98),Z2653,Z3787⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3937,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1039 23),Z2056,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),(R Z4046 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1303 18),(R Z2218 u111 111),Z3397⟩,⟨⟨Z616,Z4163,Z616,Z616⟩,(R u34 (R u1 Z1669 1) 34),(R u63 (R u48 Z2392 48) 63),Z3632⟩,⟨(R u48 Z795 48),Z1880,Z2691,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z902 82),(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z309,(R (R Z3964 u79 79) u91 91),Z309,Z309⟩,(R u82 Z1120 82),Z2096,(R Z3093 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4095,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1394,Z2258,Z3467⟩,⟨(R (R Z665 u79 79) u93 93),Z1769,Z2512,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3898,(R u65 Z127 65),(R u65 Z127 65)⟩,Z941,(R Z1983 u55 55),Z2859⟩,⟨⟨Z353,(R Z3986 u93 93),Z353,Z353⟩,(R Z1208 u32 32),(R u34 Z2131 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z534,Z4120,Z534,Z534⟩,Z1464,(R Z2302 u61 61),Z3545⟩,⟨Z705,(R u34 Z1800 34),(R (R Z2615 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3920,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),(R u48 Z2019 48),Z2912⟩,⟨⟨Z404,Z4012,Z404,Z404⟩,Z1254,Z2172,Z3325⟩,⟨⟨Z595,Z4147,Z595,Z595⟩,(R u96 (R u95 Z1633 95) 96),(R Z2354 u62 62),Z3589⟩,⟨(R Z747 u31 31),(R u98 Z1841 98),Z2664,Z3793⟩⟩,⟨⟨⟨Z275,Z3942,Z275,Z275⟩,(R Z1074 u93 93),(R Z2063 u112 112),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z443 65),(R Z4053 u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2223,Z3417⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R u63 Z2399 63),Z3639⟩,⟨(R u96 Z817 96),Z1887,Z2695,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z909 82),(R u98 Z1943 98),Z2757⟩,⟨⟨(R u23 Z316 23),(R Z3970 u79 79),(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1132 23),Z2103,Z3112⟩,⟨⟨Z517,Z4106,Z517,Z517⟩,(R Z1420 u32 32),(R Z2270 u112 112),Z3491⟩,⟨Z671,Z1779,(R Z2538 u97 97),Z3721⟩⟩,⟨⟨⟨Z172,Z3906,Z172,Z172⟩,Z970,Z1991,(R Z2880 u55 55)⟩,⟨⟨Z378,Z3995,Z378,Z378⟩,(R u96 Z1226 96),(R u98 Z2145 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4126,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R (R Z1473 u31 31) u61 61),Z2320,Z3553⟩,⟨Z716,(R u34 Z1811 34),Z2623,Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3928,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),(R u48 Z2029 48),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),(R Z4036 u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1282 u91 91) u93 93),(R Z2193 u59 59),Z3335⟩,⟨⟨Z605,Z4153,Z605,Z605⟩,(R u96 (R u95 Z1638 95) 96),Z2364,Z3595⟩,⟨Z777,Z1860,Z2673,Z3803⟩⟩,⟨⟨⟨Z282,Z3949,Z282,Z282⟩,(R u18 Z1083 18),Z2070,Z2995⟩,⟨⟨(R u65 Z450 65),(R Z4058 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),(R u48 Z2230 48),Z3432⟩,⟨Z627,(R u98 Z1739 98),(R u48 Z2448 48),Z3651⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,Z2700,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z2782⟩,⟨⟨(R u23 Z320 23),(R Z3975 u79 79),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z524,Z4110,Z524,Z524⟩,(R u96 Z1437 96),(R Z2275 u112 112),Z3500⟩,⟨Z681,Z1789,(R u34 (R u18 Z2557 18) 34),Z3735⟩⟩,⟨⟨⟨Z185,Z3911,Z185,Z185⟩,(R u18 Z983 18),(R (R Z2008 u111 111) u119 119),Z2897⟩,⟨⟨Z391,Z4003,Z391,Z391⟩,Z1235,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨⟨Z571,Z4130,Z571,Z571⟩,(R (R Z1526 u32 32) u62 62),(R Z2327 u125 125),Z3575⟩,⟨Z720,(R u98 Z1827 98),(R (R Z2645 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3933,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u23 Z1027 23),Z2043,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),(R Z4042 u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),Z2200,Z3384⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,(R (R u96 Z1658 96) u128 128),(R Z2377 u112 112),Z3602⟩,⟨(R u48 Z784 48),Z1872,Z2681,Z3809⟩⟩,⟨⟨⟨Z293,Z3954,Z293,Z293⟩,(R u82 Z1103 82),Z2080,(R u126 Z3004 126)⟩,⟨⟨Z471,(R Z4062 u93 93),Z471,Z471⟩,Z1337,Z2239,Z3445⟩,⟨Z632,Z1746,(R u48 Z2457 48),Z3680⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z2721 u55 55) u61 61),Z3840⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
