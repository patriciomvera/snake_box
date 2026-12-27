import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2577287 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369224222) (lf 90119) (lf 90119)) (lf 53328528777233) (lf 1663171) (lf 16175136944)) (node (node (lf 17043571204107) (lf 138550679928886) (lf 17043571204107) (lf 17043571204107)) (lf 90068884532266470469812234) (lf 13893189830) (lf 3482023)) (node (node (lf 1220629) (lf 14362280022) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 53332287332377) (lf 3162443)) (node (lf 50029859659787) (lf 66524816023593) (lf 15101296856) (lf 102264245534736))) (node (node (node (lf 2617434119) (lf 13825761358) (lf 2617434119) (lf 2617434119)) (lf 10773348927599370633250) (lf 118211393167559) (lf 68727329415221)) (node (node (lf 113809185431687) (lf 13087801408) (lf 113809185431687) (lf 113809185431687)) (lf 7315234829) (lf 7584096273) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 138553498501216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 100617462112403) (lf 1558296054712582170) (lf 3318163)) (node (lf 102815008776331) (lf 1414163272302936090) (lf 15637995687) (lf 10939990040))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 100616656707719) (lf 14564270217) (lf 8121032761)) (node (node (lf 7600842271574514024582) (lf 14631329882) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1360113478899384334) (lf 6241820755) (lf 3326247)) (node (node (lf 118209782145159) (lf 16107110512) (lf 118209782145159) (lf 118209782145159)) (lf 12416622771) (lf 68725987057693) (lf 3457387)) (node (lf 846763051944411276) (lf 68723839311901) (lf 58830516477995) (lf 138548666662936))) (node (node (node (lf 13624270987) (lf 11677925422) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 8634058124478159274122) (lf 1711436585663037532)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 5973401623) (lf 3506491)) (node (lf 119307280490633) (lf 101717107957911) (lf 139103053652125) (lf 3449251)) (node (lf 10671538318) (lf 1441187618913452080) (lf 110016824868412175078228012) (lf 133051376877596)))) (node (node (node (node (lf 1204359) (lf 10604183582) (lf 1204359) (lf 1204359)) (lf 53330676293657) (lf 1646787) (lf 64329148424243)) (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 102815948431499) (lf 113813011087502) (lf 3244301)) (node (node (lf 99516339658901) (lf 15369715802) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 123709622509781) (lf 3539279)) (node (lf 85232590957988797898440714) (lf 101717107974297) (lf 8929278099347788546210) (lf 113259361976336))) (node (node (node (lf 13355786375) (lf 14631067738) (lf 13355786375) (lf 13355786375)) (lf 1417385) (lf 118210990497927) (lf 1135041812513980596)) (node (node (lf 96217938911371) (lf 123158187999296) (lf 96217938911371) (lf 96217938911371)) (lf 15906218155) (lf 102158438002440724053245970) (lf 3440927)) (node (node (lf 87421443301511) (lf 16108003440) (lf 87421443301511) (lf 87421443301511)) (lf 133602945163411) (lf 14698569931) (lf 3473761)) (node (lf 8043618172539944263818) (lf 12550824091) (lf 127558517047462) (lf 105563317338136))) (node (node (node (lf 900812294652502150) (lf 105564793733166) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745419399) (lf 58829979639883) (lf 2072811)) (node (node (lf 97316511015049) (lf 1876163) (lf 97316511015049) (lf 97316511015049)) (lf 96218744414351) (lf 7852433429) (lf 3408175)) (node (node (lf 7896026205551422750854) (lf 16912449656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685090997) (lf 123709890977949) (lf 3260781)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 1630361895557480490) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 7315628109) (lf 16980484285)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 35737416572945) (lf 119311441748119) (lf 3375425)) (node (lf 972861642219094152) (lf 101167352135846) (lf 9298154428528259072156) (lf 3391869)) (node (lf 35736342749213) (lf 106115557171377) (lf 132507057873069) (lf 10940039198)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 417827) (lf 1745097) (lf 16443662515)) (node (node (lf 43432789794823) (lf 12483076154) (lf 43432789794823) (lf 43432789794823)) (lf 129204361715851) (lf 7583948873) (lf 3293463)) (node (node (lf 954862087519248530) (lf 14630715482) (lf 954862087519248530) (lf 954862087519248530)) (lf 8855234388183685070992) (lf 119311441666201) (lf 3342675)) (node (lf 120407194837147) (lf 106115288703129) (lf 893029) (lf 15369109520))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 1876141) (lf 14430036103) (lf 991287)) (node (node (lf 113810124955783) (lf 133053792796736) (lf 113810124955783) (lf 113810124955783)) (lf 12684992653) (lf 133605361377491) (lf 3178789)) (node (node (lf 118207768879239) (lf 1876088) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 53332555817037) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 35738222026805) (lf 66528037642281) (lf 117657945423896))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 129206509478091) (lf 1990875)) (node (node (lf 792713258540826760) (lf 16107724912) (lf 792713258540826760) (lf 792713258540826760)) (lf 96218677297294) (lf 14832836821) (lf 3162419)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 121510733389981) (lf 3482023)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 15772442795) (lf 13087506460))) (node (node (node (lf 112709673787531) (lf 119858981978166) (lf 112709673787531) (lf 112709673787531)) (lf 1400875) (lf 13758980237) (lf 3187075)) (node (node (lf 12013707411) (lf 138552290541646) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 118761685926038) (lf 3506497)) (node (lf 1269787) (lf 100617260679318) (lf 6510321697) (lf 3539325)) (node (lf 53328528793625) (lf 12953551024) (lf 9298240007368016167084) (lf 105563719991326)))) (node (node (node (node (lf 873787397950750854) (lf 12886237248) (lf 873787397950750854) (lf 873787397950750854)) (lf 1466531) (lf 1876181) (lf 133605898215603)) (node (node (lf 96216999387275) (lf 133053390143546) (lf 96216999387275) (lf 96216999387275)) (lf 3288703019) (lf 7583948817) (lf 3277083)) (node (node (lf 30238650343447) (lf 128657893703776) (lf 30238650343447) (lf 30238650343447)) (lf 32439284424723) (lf 977398781112287384) (lf 3391835)) (node (lf 120407060603019) (lf 1531963) (lf 1941733) (lf 9664659472))) (node (node (node (lf 13745036271623) (lf 16241279011) (lf 13745036271623) (lf 13745036271623)) (lf 30239724216359) (lf 14564270279) (lf 1684412238985347126)) (node (node (lf 7600770206283894702214) (lf 13826023502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1433647) (lf 8929188018558074372242) (lf 3326245)) (node (node (lf 118209782145171) (lf 133056611369066) (lf 118209782145171) (lf 118209782145171)) (lf 3825639445) (lf 68725987057749) (lf 3309929)) (node (lf 121506572230797) (lf 68723570860077) (lf 16175145129) (lf 128653061865496))) (node (node (node (lf 11476770955) (lf 15369355310) (lf 11476770955) (lf 11476770955)) (lf 89464347826477860678582280) (lf 129206509461643) (lf 1794235)) (node (node (lf 1204243) (lf 1597560) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 14832803989) (lf 3211577)) (node (lf 119307280507029) (lf 3825655831) (lf 139103322218701) (lf 3252619)) (node (lf 87421510402190) (lf 9298023808194401697964) (lf 62129722712109) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 128655075131446) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 1062970472097464460) (lf 3293443)) (node (node (lf 12013756563) (lf 15369683030) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 66526963769431) (lf 3227973)) (node (lf 50031738724379) (lf 66524279136281) (lf 15101296856) (lf 86871082516496)) (node (lf 18143888220177) (lf 614467) (lf 16175169768) (lf 117658348077086))))) (node (node (node (node (node (lf 155655) (lf 128653464518686) (lf 155655) (lf 155655)) (lf 53330676293661) (lf 1728707) (lf 1990771)) (node (node (lf 17043571204103) (lf 105565599039546) (lf 17043571204103) (lf 17043571204103)) (lf 102816082665643) (lf 113813011087502) (lf 3514795)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 66526963769417) (lf 3359055)) (node (lf 50031738740763) (lf 66524816023577) (lf 1859683) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 1384611) (lf 13893181639) (lf 68727597867093)) (node (node (lf 96217938927759) (lf 113262583201856) (lf 96217938927759) (lf 96217938927759)) (lf 11879686315) (lf 1728595) (lf 3522845)) (node (node (lf 87421443301523) (lf 15704342629) (lf 87421443301523) (lf 87421443301523)) (lf 133602945179827) (lf 1558295504352788506) (lf 3375457)) (node (lf 120407194820747) (lf 1414162721943142426) (lf 15235342503) (lf 95667712540696))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 12282306727) (lf 15638012041) (lf 8120901689)) (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (lf 1360112928808026126) (lf 7852433491) (lf 3375401)) (node (node (lf 6715326495144419672198) (lf 138554572243056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685058227) (lf 123709890978005) (lf 3506539)) (node (lf 990878240020267148) (lf 95509714816837451367415836) (lf 1630362445917470794) (lf 86871887822876))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 1679437) (lf 1711436585663037500)) (node (node (lf 3422740499) (lf 123159127523406) (lf 3422740499) (lf 3422740499)) (lf 62125695688721) (lf 5839151175) (lf 3522875)) (node (lf 119309428007061) (lf 101717107859607) (lf 9298167940976811344076) (lf 3187075)) (node (lf 87421510402190) (lf 1441187618913452064) (lf 110016824881924623227781164) (lf 10469965852)))) (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 53330676293649) (lf 1679555) (lf 7718199347)) (node (node (lf 25840603750411) (lf 117660227125306) (lf 25840603750411) (lf 25840603750411)) (lf 129204227498123) (lf 6510207053) (lf 3162391)) (node (node (lf 117108525703317) (lf 128657491050586) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 119311441764505) (lf 3162451)) (node (lf 87421711769747) (lf 106115288719529) (lf 1876069) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 15033172003) (lf 10134610055) (lf 10134610055)) (lf 1482921) (lf 14430101703) (lf 1135041811574325428)) (node (node (lf 113810124955787) (lf 15369502784) (lf 113810124955787) (lf 113810124955787)) (lf 12685025453) (lf 120410953392339) (lf 3473695)) (node (node (lf 100615985504407) (lf 16241279077) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3490145)) (node (lf 8043618171440365453450) (lf 12550758555) (lf 15570878630) (lf 10201096216))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 12282290311) (lf 58829174300683) (lf 2072795)) (node (node (lf 97316510998665) (lf 15704342595) (lf 97316510998665) (lf 97316510998665)) (lf 96768768688294) (lf 14564368595) (lf 3457327)) (node (lf 1253401) (lf 12416622741) (lf 139103053766869) (lf 3342701)) (node (lf 990895282651824268) (lf 106115557138589) (lf 15906726115) (lf 102265050841116))) (node (node (node (lf 9887797121270329483274) (lf 13087719478) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637881001) (lf 7315496973) (lf 139104664395965)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 62126769446929) (lf 119311441649815) (lf 3408193)) (node (lf 972878684850667668) (lf 101167352135830) (lf 9298167940976408625308) (lf 3416479)) (node (lf 53328528793629) (lf 106115490054320) (lf 139104396091597) (lf 95668115193886)))) (node (node (node (node (lf 1597579) (lf 12215148598) (lf 1597579) (lf 1597579)) (lf 811043) (lf 1876169) (lf 16309313747)) (node (node (lf 43433863536647) (lf 15369453626) (lf 43433863536647) (lf 43433863536647)) (lf 8633913991695816810658) (lf 5302198289) (lf 3375385)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 8855301943827363070096) (lf 123709622493337) (lf 3359063)) (node (lf 102814874558611) (lf 106115288604825) (lf 958565) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 1876149) (lf 7896134315035445444742) (lf 942167)) (node (node (lf 113811198697607) (lf 12885884992) (lf 113811198697607) (lf 113811198697607)) (lf 15906349229) (lf 120410953375891) (lf 3195173)) (node (node (lf 118209782161559) (lf 16912449637) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 68725987057755) (lf 3260771)) (node (lf 86322065875085) (lf 35738222026797) (lf 13282160193960214593576) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 119858445107246) (lf 2885902347) (lf 2885902347)) (lf 3825541159) (lf 113813212455051) (lf 1990843)) (node (node (lf 96766755192972) (lf 16241279043) (lf 96766755192972) (lf 96766755192972)) (lf 1450033) (lf 16443449557) (lf 3277107)) (node (lf 84628054252200188107210760) (lf 1499191) (lf 139103053766813) (lf 3539313)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 1062978719843958954) (lf 113260167282716))) (node (node (node (lf 95118293049483) (lf 123157516910646) (lf 95118293049483) (lf 95118293049483)) (lf 32438747504683) (lf 15906611405) (lf 3195139)) (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 118761685827734) (lf 3522881)) (node (lf 32437673631771) (lf 1515577) (lf 6510288929) (lf 3383707)) (node (lf 35736342749201) (lf 12953518256) (lf 9298226494919463764140) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 1859747) (lf 1026937276964864194) (lf 1099011914909499570)) (node (node (lf 113809185431691) (lf 12483231802) (lf 113809185431691) (lf 113809185431691)) (lf 4094009387) (lf 6510190609) (lf 3293467)) (node (node (lf 47830836387863) (lf 131956428636256) (lf 47830836387863) (lf 47830836387863)) (lf 63225878470707) (lf 1008925627771322520) (lf 3473755)) (node (lf 120409073885339) (lf 33539064422427) (lf 2007269) (lf 138548129792016))) (node (node (node (lf 40133852274697) (lf 16241680498) (lf 40133852274697) (lf 40133852274697)) (lf 30239724199943) (lf 15638012103) (lf 8121131113)) (node (node (lf 7600842263877932630150) (lf 14362001475) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189349391) (lf 8929206032956583854226) (lf 3162407)) (node (node (lf 100615985488007) (lf 15704457322) (lf 100615985488007) (lf 100615985488007)) (lf 7852204085) (lf 53332555767837) (lf 3342697)) (node (lf 103914386137229) (lf 68723570860061) (lf 1080992018976014504) (lf 131951596797976))) (node (node (node (lf 13624254603) (lf 128654538260526) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 8043708269824413548682) (lf 1135040162709586106)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 26941189333009) (lf 9003002018649834406036) (lf 3359035)) (node (lf 101715094462601) (lf 3691405351) (lf 123709890863261) (lf 3277175)) (node (lf 87421510402190) (lf 9298010295745849426076) (lf 68726792478797) (lf 15369207836))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 1695823) (lf 3326211)) (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 53332287348761) (lf 3260741)) (node (lf 32437673615379) (lf 35737953542169) (lf 15101296856) (lf 10939924496)) (node (lf 35736342732825) (lf 680003) (lf 132506990739632) (lf 119857371365406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951999451166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342700049) (lf 1859779) (lf 7852679251)) (node (node (lf 25840603766799) (lf 12482797626) (lf 25840603766799) (lf 25840603766799)) (lf 96218878664843) (lf 13893189774) (lf 3547567)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 53332287234073) (lf 3408207)) (node (lf 50031738707987) (lf 94300641405253634983526424) (lf 13060808269526108487714) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 113812943986823) (lf 68727597867061)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 12684992683) (lf 50033618231379) (lf 3359007)) (node (node (lf 100615582834835) (lf 15705350250) (lf 100615582834835) (lf 100615582834835)) (lf 102816619585683) (lf 14832853203) (lf 3408225)) (node (lf 120409073901723) (lf 12685107379) (lf 15571108038) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360903) (lf 1044953874296258696) (lf 13872496542763149099064)) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (lf 97318524510351) (lf 5704933397) (lf 3162411)) (node (node (lf 7895918115861830975622) (lf 16241328242) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170901) (lf 123709890977997) (lf 3539307)) (node (lf 990895282651873428) (lf 106115557187765) (lf 1630362445917470762) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 630859) (lf 1711436585662906428)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 35737416605713) (lf 5839151127) (lf 3277117)) (node (lf 119309428007049) (lf 100617327796375) (lf 9298167940976811344028) (lf 3219847)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 139104396091627) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 11677319203) (lf 1597575) (lf 1597575)) (lf 319523) (lf 1745091) (lf 63228563054643)) (node (node (lf 43432789794827) (lf 119859250413626) (lf 43432789794827) (lf 43432789794827)) (lf 102816082649227) (lf 5302231057) (lf 3211543)) (node (node (lf 810733705035423890) (lf 131956025983066) (lf 810733705035423890) (lf 810733705035423890)) (lf 7084346957107568115856) (lf 123709622509769) (lf 3277139)) (node (lf 87421711769739) (lf 106115288719513) (lf 827491) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (lf 1876137) (lf 118211393151111) (lf 991347)) (node (node (lf 113811198697611) (lf 128655746220096) (lf 113811198697611) (lf 113811198697611)) (lf 11879686285) (lf 133605092925651) (lf 3490079)) (node (node (lf 118208171548823) (lf 16242221170) (lf 118208171548823) (lf 118208171548823)) (lf 8929061900174174208146) (lf 1810525) (lf 3514795)) (node (lf 8043618172539877081226) (lf 846779546229620890) (lf 15168225446) (lf 13087473688))) (node (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 2072763)) (node (node (lf 792713258540826760) (lf 15705071722) (lf 792713258540826760) (lf 792713258540826760)) (lf 96768768688270) (lf 14832804051) (lf 3506479)) (node (lf 13745439023113) (lf 16443187381) (lf 121510733455517) (lf 3285391)) (node (lf 1302559) (lf 139101174472885) (lf 130307900334251) (lf 105563585773596))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 15637749897) (lf 14832738507) (lf 1139544861982818492)) (node (node (lf 10134659219) (lf 133054732320846) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 118211661586583) (lf 3440961)) (node (lf 972878684850667656) (lf 828762948696850582) (lf 1843297) (lf 3473789)) (node (lf 18144022437905) (lf 106115490054320) (lf 139104396091565) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 1745101) (lf 16309313715)) (node (node (lf 43433863667727) (lf 128655343566906) (lf 43433863667727) (lf 43433863667727)) (lf 8633913990596238000266) (lf 7584096335) (lf 3424537)) (node (node (lf 17044108140563) (lf 15033213024) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 123709622395033) (lf 3539287)) (node (lf 120407060603027) (lf 864792845495992488) (lf 1876195) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 1026919682631073954) (lf 729161) (lf 942135)) (node (node (lf 113811198828687) (lf 138551351017536) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 133605092909203) (lf 3260709)) (node (node (lf 100615985488019) (lf 16913309820) (lf 100615985488019) (lf 100615985488019)) (lf 7852171315) (lf 53332555816989) (lf 3309923)) (node (lf 103914386186389) (lf 35738222026781) (lf 13282196222757233557544) (lf 123155503644696))) (node (node (node (lf 9597722763) (lf 123156980039726) (lf 9597722763) (lf 9597722763)) (lf 3825606697) (lf 120410282221707) (lf 1925339)) (node (node (lf 96766755192968) (lf 16241942642) (lf 96766755192968) (lf 96766755192968)) (lf 35737416622125) (lf 14564368533) (lf 3309875)) (node (lf 84122774184073) (lf 3825655859) (lf 139103322218709) (lf 3359091)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 58827026571307) (lf 14832738445) (lf 3227907)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 118211594469526) (lf 3547567)) (node (lf 50029859676187) (lf 35737953558553) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 53328528793617) (lf 1597507) (lf 1974385) (lf 13087522846)))) (node (node (node (node (lf 1543626759) (lf 1597603) (lf 1543626759) (lf 1543626759)) (lf 434211) (lf 1630279) (lf 2007157)) (node (node (lf 87420906365063) (lf 138550948364346) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 7584096329) (lf 3375389)) (node (node (lf 47830836371475) (lf 133055940280416) (lf 47830836371475) (lf 47830836371475)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3490139)) (node (lf 102815008776339) (lf 1414163272303001642) (lf 15638225095) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 983075) (lf 84122371432583) (lf 84122371432583)) (lf 10846928731713944436742) (lf 13490512009) (lf 8121131097)) (node (node (lf 7600842271574581174410) (lf 14362894422) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1360113478899417126) (lf 8929206034056095482002) (lf 3211559)) (node (node (lf 118208171532423) (lf 138554169589866) (lf 118208171532423) (lf 118208171532423)) (lf 4094074901) (lf 68725987057741) (lf 3359083)) (node (lf 121506572181645) (lf 68723839311925) (lf 1925227) (lf 133051108442136))) (node (node (node (lf 10403045515) (lf 131953073193006) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 8634004080183119200394) (lf 2072701)) (node (node (lf 3422724115) (lf 16913031292) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 1761367) (lf 3391803)) (node (lf 119307280507017) (lf 3691405335) (lf 139103322218653) (lf 3309943)) (node (lf 10671571094) (lf 1581121) (lf 68726792478765) (lf 128653330300956))) (node (node (node (lf 112711552966797) (lf 133053121708086) (lf 112711552966797) (lf 112711552966797)) (lf 58827026554891) (lf 1504245711217672206) (lf 3350935)) (node (node (lf 14161436819) (lf 131955757547606) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 66526426882073) (lf 3293509)) (node (lf 50029859659795) (lf 66524816023605) (lf 1843420) (lf 95667175669776)) (node (lf 53328528777241) (lf 811075) (lf 132506990739632) (lf 123155906297886))))) (node (node (node (node (node (lf 1138823) (lf 133051511095326) (lf 1138823) (lf 1138823)) (lf 53328528744465) (lf 11953940565911115726914) (lf 7852679219)) (node (node (lf 43432789811215) (lf 13087752250) (lf 43432789811215) (lf 43432789811215)) (lf 129204361732267) (lf 13893157006) (lf 3383707)) (node (node (lf 86321931657363) (lf 14630559834) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 66526963769369) (lf 3457359)) (node (lf 50031738707979) (lf 106115288719541) (lf 16309379299) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 14630469667) (lf 11208302727) (lf 11208302727)) (lf 1482915) (lf 14430052551) (lf 112434528969722038816768052)) (node (node (lf 113811198713999) (lf 119859653066816) (lf 113811198713999) (lf 113811198713999)) (lf 11611234445) (lf 63228026216531) (lf 3408159)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 133603213631667) (lf 121510733439131) (lf 3440993)) (node (lf 8043618172539944263826) (lf 12685107371) (lf 15571108006) (lf 102264782405656))) (node (node (node (lf 900812294115631238) (lf 102266258800686) (lf 900812294115631238) (lf 900812294115631238)) (lf 12282355879) (lf 1663051) (lf 2072819)) (node (node (lf 97316511015053) (lf 1876035) (lf 97316511015053) (lf 97316511015053)) (lf 97318524477583) (lf 5973385237) (lf 3359023)) (node (node (lf 7896026202252887867526) (lf 138554706460786) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16443154611) (lf 139103322218715) (lf 3244397)) (node (lf 990895282651873420) (lf 106115557187757) (lf 1630362445917274154) (lf 95667980976156))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 630797) (lf 1711436585126035516)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 12617969311018801217558) (lf 3350935)) (node (lf 828746454143238280) (lf 828762948696850582) (lf 9298167940976811278492) (lf 3375485)) (node (lf 18144022470673) (lf 1441187618644951072) (lf 132507057873101) (lf 10603487262)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 352291) (lf 1679561) (lf 13651113095330339110962)) (node (node (lf 25840603750407) (lf 123157785346106) (lf 25840603750407) (lf 25840603750407)) (lf 129205167055019) (lf 6510207049) (lf 3277079)) (node (node (lf 954862087250813074) (lf 133055537627226) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827497320616) (lf 123709622509721) (lf 3293523)) (node (lf 102815008792731) (lf 101717107875993) (lf 860261) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 13893165191) (lf 991319)) (node (node (lf 96217938911367) (lf 131954281152576) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 118211795902611) (lf 3522847)) (node (node (lf 100615582834823) (lf 983141) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 53332555817045) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 1548349) (lf 1908841) (lf 113259898847256))) (node (node (node (lf 2885787659) (lf 113261375242286) (lf 2885787659) (lf 2885787659)) (lf 1384489) (lf 120410416455883) (lf 1990891)) (node (node (lf 79724123619464) (lf 16107044931) (lf 79724123619464) (lf 79724123619464)) (lf 96768768655502) (lf 14295916693) (lf 3522863)) (node (lf 48932092846103) (lf 12685058197) (lf 139103053766861) (lf 3457393)) (node (lf 17044242358287) (lf 106115557073053) (lf 15772442827) (lf 10469531676))) (node (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (lf 8560118009301034123400) (lf 15906480331) (lf 3162371)) (node (node (lf 10403094675) (lf 13825409102) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 118761685926086) (lf 3473729)) (node (lf 972878684850651272) (lf 101167352037526) (lf 6510321753) (lf 3506557)) (node (lf 35736342749209) (lf 12953551032) (lf 132507057627309) (lf 102265185058846)))) (node (node (node (node (lf 1597587) (lf 12483584058) (lf 1597587) (lf 1597587)) (lf 1400995) (lf 1876173) (lf 16309182643)) (node (node (lf 87420906365067) (lf 131953878499386) (lf 87420906365067) (lf 87420906365067)) (lf 8633913991695749628042) (lf 6510206993) (lf 3522841)) (node (node (lf 17044108140551) (lf 15369764960) (lf 17044108140551) (lf 17044108140551)) (lf 32439284441139) (lf 1008925627905638600) (lf 3359067)) (node (lf 102814874558603) (lf 864792845361676440) (lf 1908965) (lf 133050571571216))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368103) (lf 860233) (lf 712759)) (node (node (lf 6420178585566483398790) (lf 13825065027) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 3309861)) (node (node (lf 118208171532435) (lf 131957099724906) (lf 118208171532435) (lf 118208171532435)) (lf 4094107701) (lf 68725718605853) (lf 3342691)) (node (lf 121506572230805) (lf 68723839311931) (lf 16175145161) (lf 15369175064))) (node (node (node (lf 10403029131) (lf 11677769774) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 120410416439435) (lf 1925307)) (node (node (lf 96766755176584) (lf 983107) (lf 96766755176584) (lf 96766755176584)) (lf 26941189365777) (lf 16443482325) (lf 3326259)) (node (lf 101715094462613) (lf 3825655847) (lf 123709890928797) (lf 3342709)) (node (lf 1288046537603203086) (lf 139100905906333) (lf 68727060930667) (lf 119857237147676))) (node (node (node (lf 112711552835723) (lf 15369420854) (lf 112711552835723) (lf 112711552835723)) (lf 58827831877675) (lf 15906480269) (lf 3260675)) (node (node (lf 14161207443) (lf 14362124374) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 1777753) (lf 3178821)) (node (lf 50029725442067) (lf 66524816023607) (lf 15101296856) (lf 85771570872336)) (node (lf 53330676293663) (lf 581699) (lf 1657386792527921200) (lf 113260301500446)))) (node (node (node (node (lf 2617368583) (lf 13825064995) (lf 2617368583) (lf 2617368583)) (lf 434217) (lf 43435608825863) (lf 68727597867123)) (node (node (lf 96216999387271) (lf 12885450816) (lf 96216999387271) (lf 96216999387271)) (lf 3288702989) (lf 6510157841) (lf 3391773)) (node (node (lf 47830836371463) (lf 15033368672) (lf 47830836371463) (lf 47830836371463)) (lf 102816619602099) (lf 1558296054712647706) (lf 3539291)) (node (lf 120407194820755) (lf 1414163272303001626) (lf 15638225063) (lf 86871619387416))) (node (node (node (lf 92919001325703) (lf 1335416) (lf 92919001325703) (lf 92919001325703)) (lf 100617059377319) (lf 15638143177) (lf 8121131065)) (node (node (lf 7600842271574581174406) (lf 14630469699) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1360113478899417102) (lf 1744981) (lf 3309863)) (node (node (lf 118209782210711) (lf 133057014022256) (lf 118209782210711) (lf 118209782210711)) (lf 7852171285) (lf 53332555702301) (lf 3391851)) (node (lf 121508719730837) (lf 68723839311917) (lf 59930564976683) (lf 10201530392))) (node (node (node (lf 11476787339) (lf 133052584837166) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 8634058123378647646346) (lf 68726792364093)) (node (node (lf 5570207763) (lf 117661569302606) (lf 5570207763) (lf 5570207763)) (lf 35737416622097) (lf 5973401683) (lf 3473723)) (node (lf 101715094446217) (lf 101717107957927) (lf 139103053717661) (lf 3424633)) (node (lf 10671571086) (lf 35738222010417) (lf 110016382146554406048989228) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 12214796342) (lf 1171471) (lf 1171471)) (lf 58827831861259) (lf 113813078204559) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 133055269191766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 66526963769429) (lf 3342661)) (node (lf 32437673615371) (lf 35737953443865) (lf 1843416) (lf 100065222246416)) (node (lf 35736342732817) (lf 1630403) (lf 16175169712) (lf 10604027934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21224a5c4b109dd 0x1e0a4a6c2e305d6 0x25364a6877d05c2 0x247c4a7c49511dd) (w 0x254e20e84ee92a3 0x1ba4352c7730d49 0x12124abc1d112ab 0x1dcc374495980be)) (q (w 0x246c28387ba92b7 0x60c0e8495d9282 0x202444d81f712bf 0x1a1437949619222) (w 0xf9c34186f08de7 0x1d843af49638d5a 0x259601584868ebf 0x16924b3c183111d))) (q (q (w 0x144420d49698b0e 0x25b63b986c692d7 0x7544b7c6a50e45 0x1b6e3b986da92e3) (w 0x12843bc49738e46 0x1c8435b4975900a 0x101c4bbc2210dfa 0x1b1e4ad86c692f3)) (q (w 0x12024bdc37306d5 0x9842dd497d8856 0x260602e848492ff 0x121a357c6850d5d) (w 0x1d643a349838142 0x178620385e10df2 0x1e6237cc28f05a1 0x261648f87478942)))) (q (q (q (w 0x1f7a4c3c2e107cd 0x1aaa4c4c90d0a6a 0x1f7a4c5c6cb0ea2 0xed43eb498d876a) (w 0x4c4279498f87c6 0x264e0c181d29323 0x18bc428499583ee 0x21fa4ccc861132f)) (q (w 0x21ba4cdc62f0c6e 0x26764cd89010c62 0x1e3a4cfc27b057d 0x1b424d0c1f703e6) (w 0xc7435886d18ec6 0x4fc0f149a38442 0x269e2298480934b 0x18aa4d4c3b707c1))) (q (q (w 0x16c42fb434d869a 0x9c02442dd85ba 0x26ae4c581d28b63 0x1ba24d6c3410655) (w 0x17942fc49af8db6 0x26ce12385a69363 0x26d61f2895503a9 0x1c924dbc5150afd)) (q (w 0x7824dcc7690ed6 0x4b40ee49bb825a 0x26fe3f58851137b 0x774095812d10dd) (w 0x270605a81de90df 0x270e45e88250031 0xe3c0b349c58152 0x1cae396872a938f))))) (q (q (q (q (w 0x1d4438349c98de2 0x272e18383f28e0f 0x27363b4876b0dd5 0x1c8c4e7c7730e2d) (w 0x274e34186e093a3 0x1a9c4eac76b0db9 0x274e4e9871c93af 0x20a646088290031)) (q (w 0x624ecc9cf0ecd 0x624edc84311ba 0x6240cc8a11032 0x62416c82d118a) (w 0x63440bc887102e 0xaac1ed49dd8316 0x27861f783f313bf 0x144c20d85590af9))) (q (q (w 0x106a4f1c57f0a2a 0x25aa2aac5590aaa 0x151c2be496b8a16 0x1b2e34086ca8a8f) (w 0x69a4f2c6ef0582 0x620d3c1a9001e 0xe7a0d4c41b105e 0x18bc4a4482f862a)) (q (w 0x18c443649e79206 0x204c00c49e991de 0x4ac0b3481390d6 0x1a1436749eb871a) (w 0xfc24f6c2c10d9f 0x91c1b849ef85da 0x153e2a7841a93e3 0x1ab23b4c76b0ed1)))) (q (q (q (w 0x256c38949f38d06 0x22a41bb891e8e27 0x1d9435949f590e6 0x247a4fbc2210db2) (w 0x77a4fcc8f50c5e 0x27f60d089fb8156 0xb324ffc2ed0469 0x1a0c3664a01816a)) (q (w 0x8d2341c6ad0582 0x101a356c8f9104a 0x210c11a48258dee 0x18bc44d4843926a) (w 0x18bc4044a039116 0x143c4ce4a058ff2 0x1fb43188808940f 0x88433e86b89413))) (q (q (w 0x101c19c89768cfb 0x1ae605481de8673 0x6744bbc12303b9 0x27fe17989fe9417) (w 0x13c2506c9c907c9 0x8641b84a0f8966 0xa3c1654a11842a 0x285605481e29427)) (q (w 0x285e1ff840309e9 0x2866459862d1161 0x286e43386311165 0x28764398631123d) (w 0x287e45286331161 0x772510c9e507c9 0x1dcc3814a23833e 0x28963b587188e07)))))) (q (q (q (q (q (w 0x1aaa513c42b090d 0xc041f84a298e0e 0xda2516c3d11457 0x442517c2150432) (w 0x28c61a784d9037e 0x121c2408061016d 0x1004236841a816f 0xda2519c57d0902)) (q (w 0x3b45184a358686 0x5bc0b6857b146f 0x15140d380689473 0x28d44ff4a3b88da) (w 0x23e24ffca2f048e 0x442517c9310c5e 0x13541a780ef036a 0x4ac4f58a3903ba))) (q (q (w 0x16aa51ac38d07de 0x91c1684a39848e 0x2b42428067147b 0xedc1da87e4947f) (w 0x1f841da88989483 0xffc20285ac9487 0x17fc15482ca948b 0x258c0ea4a4785e2)) (q (w 0x24bc4fb83849493 0x203c426801893ef 0x285c50880189497 0x13640db81109423) (w 0x208400c4a4d81de 0xd1408848219172 0x1f640ba89048223 0xb044c581d4949f)))) (q (q (q (w 0x142c25784f094a3 0xd1c308832c895f 0x184621f8600868f 0x2412340c6810e9d) (w 0x1d3e3ec89210a6e 0x121a529c7730e79 0x9ec1d04a55885e 0xb7c1f34a578776)) (q (w 0x296e4f283e694b3 0x17fa3aac7730ea9 0x256c39e47738baa 0x8a411783948e7b) (w 0xc36131830c94bb 0x297e1ff84010901 0x772530c9cd07c5 0x9ac2224a638316))) (q (q (w 0x29961a483da888b 0x62533c4a111f9 0x17ca534c13d026e 0x26bc1cf4a6b8b32) (w 0x1d8c3374a6d87c6 0x88400286b114df 0x9d613a827d14e3 0xb0a539c2d30bfd)) (q (w 0x3240b34a7584f6 0x29e6220804694ef 0x29ee15f86c707c9 0x19be338866f0009) (w 0xa52338c19f1059 0x1dac3644a7d8546 0x1efa540c6dd14ff 0xf8a541c37506ee))))) (q (q (q (q (w 0x26bc1d04a85935e 0x226c13d8860935f 0x21141bb8848950f 0x1a1634286e29513) (w 0x1d9a371c3bb0fad 0x2c40f04a8b8db6 0x2a3e25088ea951b 0x1e2a548c4a10f75)) (q (w 0x152c2a74a6794ce 0x153e3a887408a97 0xc6c1cf4a938dbe 0x2a5613d85c68637) (w 0x2a4e2e38a930741 0xe8254bc76b0e7d 0x19fe33f83af0dba 0x1cfa36ec5b70bf1))) (q (q (w 0x1d8c385473f94fe 0x1c0253fc6f70e17 0x101c22686f70ec6 0x1c0622080d6889b) (w 0x2a6642e82df0f29 0x2a6254dc2b905c2 0x175c3334a99929a 0xde61bc88b2953b)) (q (w 0x2a7e286842109e5 0x1222550c499115d 0x151420d4aa38856 0x2a9e1dd87cc954b) (w 0x1212554c4d10835 0x12643c14aab816a 0x1424286841a955b 0x2ac621684f4955f)))) (q (q (q (w 0xe5a559c5d514e5 0x2abc2794ab58452 0x2ae62a18aa4956f 0x122255dc29105a1) (w 0x1e8400c4abd816a 0xd241f847a18f5a 0x1d9c3334abf87e6 0x29bc37b46878d0e)) (q (w 0xe437bc407000a 0x54c08281030076 0xfba01cc1f902a2 0x26b4195803b8686) (w 0xc5c18c8a70820b 0x19ac1a8862a82a7 0x1cc1e781c0862f 0x88e11180188633))) (q (q (w 0x15fa335c09703bd 0x26b620784150a32 0xfba537c38b07dd 0x1f52560c3f30556) (w 0x10ca561c8f302f2 0x28342ba4ac58872 0x159420a8566941b 0x159e03284888acb)) (q (w 0x2642193c32706e1 0xbe4166499192d6 0x11ac1508978958f 0x199c1be83810992) (w 0xf8c0d781b10cca 0x2b26374869d0ece 0x742565c96f0ae9 0x1dac3534acd8236))))))) (q (q (q (q (q (q (w 0xe7c4eb81d2959f 0x2b22568c3b703e6 0x2b260f483c102ea 0x2b34569c9d70741) (w 0xf041f14acd82e6 0x17ce23985f295ab 0x1a1e28e86870e2d 0x136e27684eb09b5)) (q (w 0x12256bc5d70b85 0x9a4014c029087a 0x1c66567871895b3 0x2b3e0c1852112be) (w 0x144e28a85130835 0x2b6e22481750a41 0x18042fc82af0be5 0x1d043a8871a95bb))) (q (q (w 0x1d462e4851d0e83 0x12ea56fc5ef0835 0x742570c6550c9e 0x79c3ce4ae382e6) (w 0x940244ae58eea 0x13d2573c0d701a6 0x14cc2904ae98856 0x121c01680b695d7)) (q (w 0x2606032898095db 0x2bbe28f89d10ae9 0x2172578c09703b1 0x16e42d34af3892a) (w 0x141c2ba4af58486 0x2be61e983ee95ef 0x59a37fc6ff080d 0x4cc3d14afb807a)))) (q (q (q (w 0x2bfe05581e295fb 0x742580c9cd0ccd 0xeec3e3496f92de 0x13bc01984f09607) (w 0x2c1e1dd839e960b 0xda2584c26306dd 0x90c2d34b0b8716 0x2c3e21785ac961b)) (q (w 0x25fe2d2897f0b59 0x1482588c1830745 0x4cc28d4b138306 0x101a58ac4ef09ea) (w 0x27400c46fd8dfa 0x63453481e10316 0x26fc3f587c70efa 0x203c0fb82030416))) (q (q (w 0x101a407c4dd109a 0xc2c3be4a6994fe 0x29fe0fb81f51092 0x1c5a38ec72d0e39) (w 0xe0c57e471792b6 0x15fa4adc8491512 0x2bf62be8a8989a2 0x13ba58bc0b1090d)) (q (w 0x2a2c3324b198856 0x2c7604381d29637 0x4422d8c25f0b61 0x864196411181e2) (w 0x93610a824c865b 0x162225bc403096d 0xffc21945898436 0x12ee20184ba8867))))) (q (q (q (q (w 0xa52149c2170525 0x100422d4295842e 0x12e620184b888b7 0x18a225ec4030979) (w 0x86419546298b36 0xd362cd834c8657 0xa5a315c59b0c55 0x100422f4297842e)) (q (w 0x1176200845c88bf 0x16ea230c40108c1 0x16642f845bb8b2e 0xd1e10c83468be3) (w 0x29f254cc3dd1531 0xffc5624a7d842e 0xc5e26b8316958b 0x16ca570c40315c1))) (q (q (w 0x83c14045b38b1e 0x16d62c785b48503 0xc72313c5930c4d 0x16442f1431d8422) (w 0x177e2c885de8bc7 0x8f2254c3fb0951 0x84c2c2423d841a 0x12be09384ae8427)) (q (w 0x4122c2c0a91575 0x8444d141058432 0x27fe1f489fe9347 0x28ea4fbc83d13ed) (w 0x83c13a4a3b8ab6 0x2aee2078a3284eb 0x1233cc6790009 0x19cc002467b8cf6)))) (q (q (q (w 0x19d633a80048ce7 0x882002c6770009 0x1acc11046778d62 0x1ace35a82208d63) (w 0x962110c6b70441 0x1bec20342598d86 0x1ad63ad8638880f 0x1a7a31cc75d0c71)) (q (w 0x1d8434a469f8ed6 0x1a8639686a08d2b 0x1a8a34bc6f50d2d 0x1d8c39846a38dea) (w 0x1a2e3b1868a8d6f 0x1b1235dc7630d75 0x1d9433946c38ec6 0x1ac63b286b08ce7))) (q (q (w 0x1cca33ac7590ce9 0x1d343a446c58e9a 0x163a680048deb 0x101a359c74d0d65) (w 0x1c8434844078e9a 0x1a6e390869a8d23 0x19e237dc7210e1d 0x1c8437e46798e42)) (q (w 0x1b0637386c08dfb 0x19ea36bc6e70dad 0x85400c467b8dce 0x89e1138018842b) (w 0x6210dc21b0031 0x86400c4217842e 0x89611280188433 0x62373c81b0031)))))) (q (q (q (q (q (w 0x20ec00c470f8fd2 0x1cb641b80188e43 0x62398c7c50031 0x20cc00c4733907e) (w 0x663bd80188e93 0x8d2005c00b0469 0x5411a40118022 0x8d640e8234802b)) (q (w 0x84e2c683fd0425 0xc5a2c4c5950b11 0x101410d43178b36 0x166e1fa86e68437) (w 0x1c3a11ac8c90469 0x235439046e78fea 0x1c86468872c8e1f 0x1cca396c7d10e61))) (q (q (w 0x23343a4473191b2 0x663c380188e67 0x2b323a4c4751475 0x105c55d474d83ca) (w 0x1d6e0bc8b068eb3 0x1d76008800b0431 0x15f23b0c55b0af9 0xed41f147638a5a)) (q (w 0x1dae23985fe8ecb 0xc7425486fb0da9 0x156c58186648ef7 0xe6c2e347c58a5a) (w 0x206e11b836e8fd3 0x207623e8a2903a5 0x1fc419c17103bd 0x18422f48378a42)))) (q (q (q (w 0x20ee243848108bf 0x20fe2bb85091331 0x17e430082af14d5 0x28ee38c8522919b) (w 0x121255dc3bf0cf9 0x27642904acd888e 0xeec29b81790cce 0x77c02a81c29607)) (q (w 0x4d410d4b07831a 0xf3c1f84b1f8276 0x20fe544883e9643 0x2a2642688590836) (w 0x43a591c53715b5 0x70c0e380ed069e 0x25f442740ed83ba 0xf92592c4470892))) (q (q (w 0x2c5254b2785a6 0x2662594c011002a 0x193c42d8b25964a 0x268c11b82589657) (w 0x44c071814d06e2 0x1e8c0fc8039035e 0x266431f88450a1e 0xc54312877d0c62)) (q (w 0x16bc169830b04fe 0x17fc1d0839f0f8a 0x1a8c342876715ba 0x1c7c4e7885d0d2e) (w 0x2c0c29085dd0bae 0x212c42b88591656 0x216c2318603101a 0x11cc29688610c9e))))) (q (q (q (q (w 0x156c3e383bb02f2 0x191c4318653108e 0xe6544857f09ee 0x1f14169863f1351) (w 0x217437987670bfe 0x14842eb871f139e 0x14b44308b251606 0x156c3e3817908e6)) (q (w 0x53401c8848829b 0x218c327885b1512 0x15f432988470c8e 0xca409a836a8073) (w 0x96618a897a829b 0x214a34bc5d71605 0x13d201cc0390ca2 0xebc1f847c58862))) (q (q (w 0x147a4bdc2d3101b 0x18b44304a8993b2 0x147a595c85f164b 0x1dcc3334b2d8e32) (w 0x2a24332477385a6 0x147a544c3bb02f2 0x1c1c23e4b2f939e 0x1d6c304851e9663)) (q (w 0x25541f14b338cca 0x17a42ff4b3583a2 0x2ce60168214966f 0x78259dc0611495) (w 0x14dc5444b3d813a 0xfbc15583109513 0xf1c1f84b3f87e6 0x2c6c3ad4b418602)))) (q (q (q (w 0x181629b860b0c0a 0x2cca305c4a309e1 0x217a599c53702f2 0x14dc28f4b438c5a) (w 0xe341f74b4582ea 0x2d2620e84f4968f 0x2ca25a5c02f09e9 0x80c5064b2990b2)) (q (w 0x29a653484a8969b 0x824278812d0f45 0x29fc18587eb1092 0x15d424b85ff0efa) (w 0x2d4609684f0969f 0x157e2af85610835 0xf8a2b0c67d0e95 0x191c5a1474b8412))) (q (q (w 0x1e8a5a1c86110c6 0x3dc25d47a3901e 0x1692407c4f309de 0xfc25a9c4270b6e) (w 0x8243d14b558616 0x2d5e07484a88f47 0x1cd25acc12d09e5 0x3a410984a90df6)) (q (w 0x294c575851d0b86 0x2d6e3308767139e 0x2d6c5aec64710c5 0x1754327885b0892) (w 0x92c2d64b5f90be 0xf9c4244b618862 0x1df437982d30616 0x15cc24b871f0bfe)))))))) (q (q (q (q (q (q (q (w 0x2bac5ab851c8ae7 0x176c203870d0ae6 0x1124425885716b6 0x2d7c327885b1686) (w 0x13e428186430c7a 0x2184592885f09fe 0xc2c300457395e6 0x1f1c07687ea8bb7)) (q (w 0x211c5818183137e 0x11cc23b88630ca6 0x29a425f841b0bd6 0x148428e817101d2) (w 0x212c42b8859109a 0x19823e3c5d510be 0x1cd45a186fd0c46 0x153c3b385c30426))) (q (q (w 0x215c3e3871b139e 0x193c42d88611096 0x23322e1c5d510be 0x170c20785b70c8e) (w 0x1124317848f0916 0x2174430864f10b6 0x170e592885f092a 0x29fc28d886f0fd5)) (q (w 0x15b42ba85ff169e 0x256c191836a8f8f 0xc2c3228b2906e6 0x17fc2d785b90606) (w 0x1c9c3af88610bf2 0x29a425f84c30f8e 0x14740b880e90946 0x112442588570a42)))) (q (q (q (w 0x217c422864f10b6 0xc2c3d1884881d3 0x1b7407447a38bfe 0x1e8c2ba8723139e) (w 0x123c24584970efa 0x18c44cc862f0b86 0x21842b9849510ba 0x14cc5ae40e9964a)) (q (w 0x3a6592885f01d2 0x422b9c24306dd 0xc2c1f945c38796 0x1df623880ce8dbb) (w 0x1cea3d1c1410f89 0x109c277473b8cfa 0x19944dc85748f8b 0xf8c4e485748f8f))) (q (q (w 0x18b4328885e8fd7 0x3a6074885310c2 0x169a137c04304dd 0x2d32422c5ad0876) (w 0x10c42794847876a 0x215e21f89b090a7 0x216e09881271495 0x2b2242ec0f906d5)) (q (w 0x28dc0b7495b8a6e 0x15e24d8c3ef02da 0x14342bf45798a1e 0x1044213880e937f) (w 0x2cac4df8038901f 0x3a607488551332 0x215620785b71199 0x7424e4c50d1331))))) (q (q (q (q (w 0x19f43ab4a37965a 0x15442a6841a94ff 0x2b2609e88528a9b 0x169c2d280350499) (w 0xdbc1a0832c95e7 0x4ec1258b2986e2 0x2d0e0a08852965b 0xdba5a6c3b707c5)) (q (w 0xedc1f24b4f8b42 0x2d6e192837096af 0x15da5aec04302d9 0xedc5064b5f8a5a) (w 0x2986530866496c7 0x25a621c843f12d1 0x72a5b2c11903a1 0xf1c1f64b67855a))) (q (q (w 0x73e0e7851e96d3 0x2cca5b5c4510901 0x2940ef4b338776 0x2dbe21585a496db) (w 0x2596216896509e5 0x121a5b8c4570901 0x10ac4be89651676 0x2cec07b84f29677)) (q (w 0x75259dcb190856 0x187c3324b738226 0x2dde25184f496eb 0x121a5bcc3311345) (w 0x11b45544b7b80fe 0x2dfe357895e96fb 0x121253fca7f0c4d 0x4e42784b8188b2)))) (q (q (q (w 0x2cec4274b83896a 0x12d42784b3b81d2 0x292c01685ac970b 0x216c57484b50c26) (w 0x146c2158487134e 0x3a4427840f082a 0x117c243485b9656 0x216c22fc42b12fa)) (q (w 0x213c59586510c9e 0x105428b40e981d2 0x3a44cc484f881e 0x103c210883a81d3) (w 0x269e1a1832a90b7 0x193c41d843b1199 0x265a21dc40f0ca2 0x3a643080e91676))) (q (q (w 0x1722466c42f0911 0x92c587499784fe 0x2c3e26584ba9497 0x10ac27980f71631) (w 0x3ec0798ae89677 0x169421f897e970f 0x2e2e12d824c9713 0x26625acc96b16b1)) (q (w 0x21642bf8761155e 0x772426c0e9109a 0x274c1d04859826a 0x15a44e485769333) (w 0xe4207884d107e 0x19440748b2510be 0x13ba01ccb2510be 0x20ea074c4b10842)))))) (q (q (q (q (q (w 0xc541b444218872 0x10e442b883a907f 0x191c595483b881e 0x46456740398072) (w 0x106c23985f8909b 0x150410087c690af 0x2c9609581e09393 0x147a595c0a503c1)) (q (w 0x3dc10a4b8d82f2 0x9241674b8f8062 0x2e4e24b886c9723 0x2d8a5cac4a10efd) (w 0x10ac4ce4b638a66 0x2e6624a886c972f 0xa7c23384c70671 0xa7e0d881af04aa))) (q (q (w 0x21ea19cc18b1025 0x143c27944c78932 0x21b424c877e9737 0x2e7e24b8872973b) (w 0x21ca5d0c4a110f5 0x25f25d1c87b092a 0xe0c43f4ba5888e 0x2ea61da83e4974f)) (q (w 0x199a5d5c063042d 0x9c41664bad8776 0x2e665cc887a975f 0x2d5a19cc18d0671) (w 0x16cc3224bb19602 0x141c1c187ea8b67 0x5ec0bf867a9767 0x2ede1de83e2976b)))) (q (q (q (w 0xcec3324bb986fa 0x19da19dc3bd07c6 0x2d5a5ddc2d505b2 0x19e25dec3b7135e) (w 0x106a5dfc17d0302 0x211a5e0c55b0aae 0xb6411048478a6a 0x444094bc385aa)) (q (w 0x2e2a5e2c877002a 0x2ba2163c02d058e 0x2c5e24b8b896a 0x2f1e04f82ce978b) (w 0x12225e4c2f10599 0x132c25b4489815a 0x2f362be88729797 0xb42552c4d11549))) (q (q (w 0x1dfa53ec2cf14fa 0x274428e4b9f973e 0x67440949d18aea 0x21dc5e24bcf8342) (w 0x2f461c983f2978b 0xe441f74bd3860a 0xbfc5904bd58796 0x2f663b0851297af)) (q (w 0x2f125edc3cb07dd 0x72a5eec3cf0796 0x2b9a5efc1c701de 0x9b606b826d0886) (w 0x295a221c7230ae9 0xe4c5e24be182f2 0x5d40e94be38722 0x2f9e10087c297cb))))) (q (q (q (q (w 0xeec52b8a8b1539 0x10b405084829517 0x260e216898297d3 0x2fae2778b8f09e5) (w 0x12025f6c6cf057d 0x195422e4bef889e 0x2fce4d783e497e3 0x8625facb0f09e5)) (q (w 0x26040d54bf781ea 0xb440318a7c97f3 0x288e09b8a2297f7 0x29c25fec4990f1d) (w 0x91c1b74a718536 0x85c10a82d097ff 0xffc2008abc9803 0x16b4130824c957b))) (q (q (w 0x9ec48c424d8b4a 0xed40ff83e49807 0x2ac426584f2980b 0x68c3384c07885a) (w 0x1954601888e8ce3 0x2a041ce4c038cb2 0x1cfe39f85c69813 0x16aa605c13703b9)) (q (w 0x4dc3d04c0d887e 0x10ac2d64c0f8f62 0x304e0d181de9823 0x93260ac4270835) (w 0x2fd427a4c178856 0x306e17187809833 0x30762ca859716dd 0x2da260fc6c70579)))) (q (q (q (w 0x111c2e44c218602 0x19d4344806a9847 0xb401785ac80d7 0x4ec09a89c28ceb) (w 0xe7411b883e8d13 0x20fe3678685057a 0xdbc1b4813b17ed 0x309e55983e4984b)) (q (w 0x2952614c07f03c1 0x108c6064c2b8162 0x30b60c681de981b 0x40e0bb8103035d) (w 0x5de44484990f01 0x1de2617c4951145 0x1e22618c089012a 0x30c661887f7010a))) (q (q (w 0x22ba619cbfd11c5 0x2e7c4364c35892a 0x1fc40fa8782973f 0x12543fe4c379152) (w 0x12544734c398fee 0x30f60c781dc9877 0x1f4a5d1cba310d9 0x30fe44487f702e6)) (q (w 0x225c40281730fbd 0x30e661c88049883 0x310e47e849511bd 0x24b4008800b0e1d) (w 0xb2c1528294988b 0x440058816988f 0x2bc0f04c499126 0xb2a626c1291897))))))) (q (q (q (q (q (q (w 0x440058217042a 0x17459c4c4f846a 0x1e0259cc2cd0596 0x546244c51892e) (w 0x314e24a88889893 0x1fda627c015189d 0x133425d4c558932 0x4437345278a4e)) (q (w 0x200400a88010016 0x4400a881898af 0x206262cc8ab0016 0x85a62dc0a9015e) (w 0xb2c1678285015e 0x125c4514c5d85e2 0x206262fc7831152 0x1e0a630c19d0342))) (q (q (w 0x21142194c63892e 0x318e63188a28867 0x3196131825d0595 0x12da633c41d0b59) (w 0x1040b44c69899a 0x31ae07c83708083 0x31b6168828714f9 0x2a3a637c4991281)) (q (w 0x12843bb4a8f892e 0x14d43f24c718fbe 0x6744164c738a66 0x1e0263ac88f0342) (w 0x1c8263bc8970942 0x12c40d54c798932 0x31f624a890c98f7 0x141c3ce4c7f91c2)))) (q (q (q (w 0x141c3d94c818fc6 0x5dc44b4c839222 0x1174295865a990b 0x223c29a87ca990f) (w 0x322e2f285fa9913 0x323633e87370425 0x15fa647c18b1815 0x324e3b08c91955e)) (q (w 0x62605c19d1815 0x325605780a30152 0x1e52617cc2f115d 0x2cc438d4c97892a) (w 0x2842598c51d083a 0x9141b84c99827e 0x25c04e8a109937 0x2fd43d14c9d827e))) (q (q (w 0x6840d28a11005e 0x328601781e2993f 0x328e5fb80bb03c5 0x1e4a650c13d1941) (w 0x125c3c64ca5892e 0x32a624b8798994f 0x15044894cab91de 0x2382639cc730fae)) (q (w 0x12843cb4cad892e 0x1d1c4a04caf927e 0x32ce30f89389963 0x21ca60cc6531831) (w 0x13442b44cb58afe 0x32e61e283ee996f 0x31921d5c3ab05a1 0x2ff448d4cbb874e))))) (q (q (q (q (w 0x325c3c44cbd91c6 0x325e65e8a8f951e 0x32fe20784110ad1 0x15f23a7cc730e9d) (w 0x175c4014c73997e 0x13c45828142997f 0x2e4633a8b909983 0x330e0158031059d)) (q (w 0x331604d80a10dcd 0x331e167805f0529 0x98c12e822918ca 0xc0c1848c5684bb) (w 0x3326022816898cb 0x332e3f68635100d 0x16ea666c4490a41 0xc72667c26b087e))) (q (q (w 0x1afc36a823d043e 0xe8400f80e70cf2 0x1b6c15e82bf073a 0x9ec1f086e912da) (w 0xafc02883a0843f 0x1ba4028c96d0db6 0x87e13d83e1043e 0x1712028c27b00a1)) (q (w 0x14cc3fd4cd184f6 0x335603281ac99a7 0x1ed266bc2b30bfd 0x247a27ec4f909fa) (w 0x13f627e87bf09f6 0x336647a85070f61 0x216266dc38b07e5 0x852635c13518d6)))) (q (q (q (w 0x240266ec19f0346 0x24f227ec4fd19b2 0x28444e14cd98892 0x315662a880499bf) (w 0x2012670c05f0595 0x3d41964ce3892a 0x315a672c36f06d2 0x289a673c3cf0796)) (q (w 0x33841674ce9815a 0x33ae289857e99c3 0x33b6183830118ad 0x33be316864f100d) (w 0x33c667283a506d1 0x1dd25b2c1e516c9 0x10f40234a919522 0x13cc0b68035087b))) (q (q (w 0x1de410587fc99e7 0xc045e249a19342 0xc145e24cf5860e 0x15242be4cf785fe) (w 0x33ee2ad8cea99f3 0x204a552c50d1549 0x162267ec1230252 0x100c5c74589880a)) (q (w 0x149e07d8526971f 0x1a222f9c5990be5 0xe345f14689827e 0x26864d08c3697c7) (w 0x33125bec40116f9 0x4ac67e4c37814a 0x1d7600a875c998b 0x326a67ec1291679)))))) (q (q (q (q (q (w 0xf744fa4c9b8282 0x1d6620a875893eb 0x29a24c8c00d1321 0x245964a6987f6) (w 0x2f400380be965b 0x2fe11a875c817b 0x18123aec6591831 0x8245d946058776)) (q (w 0x116e5f8845a9767 0x2d2a5f8c8931891 0x9145944b4b8056 0x172e2e585889833) (w 0x1504624c72b0ae9 0xe1c1e683ec99ff 0x23c424b879a9a03 0x338415482949a07))) (q (q (w 0x11245814d058596 0x4c00b88189a0f 0x342e1a1836a9a13 0x34362cb85990bf5) (w 0xdba682cd050bfd 0x62c42c4d0f8056 0x4d419483709a23 0x89268acc5b1a27)) (q (w 0xc8c1948c59050a 0x8d410a4d099a12 0x1f3268cc0111a2f 0x18c59c4d1b83fa) (w 0x169c42285ba9673 0x315662a87789a3b 0x347e47784990f31 0x2162690cb7d0af9)))) (q (q (q (w 0x2692691c13510ba 0x4ac0ee4d2599ba 0x16d639d85b49a4f 0x300239dc25b19c9) (w 0x782694c1350276 0x2b43734d2b8146 0x91c1b44d2d8166 0x34c600a8c009a5f)) (q (w 0x2c00880150e61 0x16b269ac9311a67 0x4d442e44338866 0x270c3448a1690bb) (w 0x11242914d37801a 0x34ee22485c89a73 0x17fa69ec5ed0bfd 0xa1c1654d3f8be6))) (q (q (w 0x350e099836a9a83 0x17226a2c5cd0bf5 0x156c55747418e82 0x24b430f89349a8f) (w 0x187c6224d499262 0x4400a873113b6 0x23b26a4cd490016 0x352e49f87970932)) (q (w 0x2c00880150435 0xc7c05f4d4d8b2a 0x354600a82149a9f 0x354e3f185371221) (w 0x1b926aac4990eed 0x187c43f46e58d66 0x233605988cc9aaf 0xb326acc1170cf5))))) (q (q (q (q (w 0xc146a74d5b85fa 0x64c1d64d5d85fe 0xe2c62b4d5f8792 0xcc1b74d61870e) (w 0x359632b85889ac7 0x13d450b84391551 0x17451e4d6789e2 0x343e0168d0e9ad3)) (q (w 0x1de26b5c1330f3d 0x4e41b54d6d85c6 0xdbc1218d4e9adf 0x26e45ba4d7186d6) (w 0x16e430049b98aea 0x8826bac3071ae7 0x193c4014d778c4a 0x2ffa6bdc8071af3))) (q (q (w 0x4f46074d7d827e 0x4ec3d04d7f89ba 0x27941f04d81826a 0x4400a87a09b07) (w 0x36163db800b0f6e 0x54008800b0e65 0x1b1c1f04d87924a 0x2c10b46c7857e)) (q (w 0x2c4104d89802a 0x362e47380150022 0x264c6c6c1730fad 0x1a0e3418d8f83a6) (w 0x1cfe13d873f133d 0x36462cb85990bf1 0x2412549c27b1525 0x36326c9c8e30892)))) (q (q (q (w 0x11245674d8d8306 0x219413d88789b2b 0x34cc1c38af29b2f 0x16245794d998b12) (w 0x543168c4495e7 0x2bce6cc8af3070e 0x4400a800b1059 0x8040fe87749b33)) (q (w 0x98c17d8af29b37 0x60c3e145998b32 0x5d43e54af382f2 0x17b42cc86009b3b) (w 0x166632386490bf2 0x367e0f681f10f1d 0x368615f898b1325 0x36626d1c0110031))) (q (q (w 0x18b448e4d99922e 0x17e26d3c91f1b4b 0xfba2fcc3ef0cd2 0x546224669879a) (w 0x36ae22385c69b53 0x17e26d6c62d1135 0x2146d045998b32 0x36be316891e8bf3)) (q (w 0x36c63f1862d0fc1 0x36ce49c862d1275 0x17e26dac62d1221 0x36e613d8db783ea) (w 0x2d926ddc09508f9 0x134c1a64dbd82e6 0x370617083e49b7f 0xdd61ba81ef07c5))))))))) (q (q (q (q (q (q (q (q (w 0x158a6e1c09514a1 0x37160e281c100f6 0x371e16f80851491 0xc7431386d70ead) (w 0x25344574335866a 0x2c044d446279536 0x1d5e2eb8cd08daf 0x1f542ad88bd0a25)) (q (w 0xfc24a6c50f11f2 0x28c6ad4a9b85f2 0x372617f83f09603 0x148255ac22f1569) (w 0x1a943494dcb9332 0x373631788f28d27 0x87a417c82f06e1 0x18b431883b106fa))) (q (q (w 0xad415780d29b9f 0x60c04281d29ba3 0x375613d85f89ba7 0x1d2a6ebc5390df9) (w 0xef455d474b8706 0x37660c689c29577 0x37640ef4ddb989a 0x15c62b88a9c9bbb)) (q (w 0x377e29e85390dfd 0xaf26ebc53d1bad 0x18946464c099812 0x3236331861f8c3e) (w 0xaf415f801f0479 0x37860c78b6c803f 0x14f429c84950899 0x1da454e849d0a66)))) (q (q (q (w 0x702226c3e50dd6 0x62c4bb4de380da 0x19dc35d801e92ef 0x379613883a2803f) (w 0x77a6f3ca3f14f9 0x11a42f04de98146 0x17860c6866a88d3 0x19926f5c457171d)) (q (w 0x190c6244ded8c7a 0x37be3328a610ede 0x37bc31f863d0fd5 0x5fe0bf866e8fd7) (w 0x26a2613cc270ccd 0x1c5c5894def85a6 0x2f642bf4df187c6 0x15fc4a687b097b3))) (q (q (w 0x37d65ec87d49be7 0x23e40fb81e911ea 0x37de0f787b1117a 0x7fc3d889770fa9) (w 0x2a43c589c3040a 0x270a6fcc0a3015e 0x62c0ec4dfb80c6 0x330c6fd4dfd8246)) (q (w 0x14826fdc0f3059a 0x1f526ffc6670b7e 0x8140ff87b11bb6 0x37e40f081df01e6) (w 0x14cc2be88f49bb7 0x175c1db86d70a5a 0x2b1e1388ac68daf 0x2eba700c3cf0d59))))) (q (q (q (q (w 0x2ebe0e983a100fe 0x75a700c3cb1c01 0x1802701c3a113ae 0xbf46fd4e058b6e) (w 0x376c0ef81e10f16 0x193c47d4ddb9bf2 0x7421a86f69c0f 0x119c02684c901b6)) (q (w 0x74c0e885750cca 0x1cac3b381b1035e 0x1b8436d86a113e6 0xeec0b98541073e) (w 0x36e32888f2809b 0x5ac0b3802714f1 0x2b6a233c349069e 0x15742be46a18e32))) (q (q (w 0x29e629a8b8c8def 0x271256dc173073d 0x27160ee81df0246 0x38266fe8c4d1bb9) (w 0x2714054818b1385 0x77a4e2cc4d1c12 0x72a6fdc1e11bf6 0xd541cf4e0989aa)) (q (w 0x322c12e4e0b87c6 0x1abc58e4c8b84d6 0x383e1e886ac9c1b 0xd6e15e835b0739) (w 0x3762708c4491525 0x1e2c5b68cfd0316 0x82410587d50f62 0x1b6c1ad4dd98406)))) (q (q (q (w 0xd5c604435b92da 0xd6c37489a906aa 0x11cc20d4355876e 0x33421abc5ff0c22) (w 0x193c47f435b8426 0x302642a841a8c23 0x2cda0bfc17b02fd 0x14cc3324e138602)) (q (w 0x385e2f285fe9c2b 0x383a70cc5eb0835 0xb4c1604e0f879a 0x387626883569c37) (w 0xafa701c0951c05 0x9c45de498b9316 0x1fac29980da9c3f 0xedc47a81f701b7))) (q (q (w 0x2c92710c9011116 0x2ecc3f587b11bf2 0x23d432888f30a66 0x2674480888b076e) (w 0x2402710ce210ff2 0x240c1db81f701b6 0x372a06dc8f51116 0x237c0b88e238892)) (q (w 0x1fac3d88dd910de 0x194447985331766 0xd4c32788fb04f6 0x240444583b711ea) (w 0x1fe47108851133a 0x23fa06dc90301b6 0x240406d8dd98c5a 0x38862c3843281b7)))))) (q (q (q (q (q (w 0x2402712cdd71785 0xe82713c8ff0c5a 0x11245894e299bfe 0x101e20386b49c57) (w 0x175c028844d0b8d 0xf943748a5304f6 0xcd2028c3b705c2 0x9ec1ce444d81d6)) (q (w 0xe740738b788d6b 0x9c451e40e78742 0x330c5fb4b7980fe 0x91c5ff836919c2) (w 0x38b605284849987 0xe8206dc0db1149 0x2de60c1899316f2 0x3762645c2f71915))) (q (q (w 0x36c4808e2f8c8e 0x38c609289c281b7 0x178a586c26b1619 0x1b6c07345618ac2) (w 0xf9410f86e90702 0x19042fb45e384f6 0x178c10f85d90c83 0xf94377862d0d02)) (q (w 0x60c5d745d985c2 0xd0c1a48368975f 0xb4c1b98cc29c67 0x38d61db8b5707c6) (w 0x1846480862d0c21 0x28f271bc0b51bcd 0x229444588331c3e 0x18541b84e1f933a)))) (q (q (q (w 0x2bc34484331c73 0x1fe471b8e1f0152 0xedc32888f316f2 0x1ba436d86a5048e) (w 0x222c4ce88a51c6a 0x27145614b79917a 0xa543fc83a1156a 0xb2c6708baf04e2)) (q (w 0x194416988f31986 0x18b447f824716f2 0x1a9436d89010c22 0x22f44ce8e350dd2) (w 0x222c48188a5076e 0x18ec2fb461190a2 0xb7c335878a938b 0x1fc0ee8a7b0d12))) (q (q (w 0x23cc0c187f91066 0x222c1db899d0ca2 0x178a5bcc171114a 0x22ec2ea85dd14e6) (w 0x26741a9882311ee 0x178e452888b076e 0x153c3b38c8d19a1 0x1b7c36d82d905aa)) (q (w 0x9ec1db83a1177a 0x176447e85e316f2 0x180c32788fb04f6 0xd4c41188f71176) (w 0x229444583b7133a 0x376448186111202 0xd5c2bf45d99202 0x2544c9435795fa))))) (q (q (q (q (w 0x240471785d88bc7 0x18462248a948bb3 0x1e2a539c23f19c9 0x253424281ff014a) (w 0x23fc21d851916fa 0x15fc57e89010c5a 0x37dc3fc88f90afa 0x253645285d901b6)) (q (w 0x2a566fb8ddb0ff1 0x1fc3d883830d8d 0x372c0b8883310de 0x193c47d827b0892) (w 0xedc1a9862d11fe 0x37dc3fc88f31116 0x1b1e4ce85d9114a 0x14b454a88511202))) (q (q (w 0x240c2ec80db0afa 0x25364a688df114a 0x9ec4cf8a810741 0x7ec4db87b09503) (w 0x15143ea841b152b 0x15f45bcc5490a86 0x15f25d7c8bd11f2 0xb4c45e88f906ae)) (q (w 0x36c2ec8baf129a 0x2a543ea4357914a 0x15f44a6c55d0aaa 0x22941ab88bd11f2) (w 0x36a1abc5d901b6 0x7fc6f94a958afa 0x176445280db040a 0x29436388de975f)))) (q (q (q (w 0x4ac69581e110a2 0x17644528df70ff2 0x2dd447f46c7933a 0x1bac47d87690c9e) (w 0x1ec41c189a90dae 0x23f45d7878b0d8e 0x229444583b706ae 0x2de2363c8f30a5a)) (q (w 0x37ea36bc8bd11f2 0xb4c17088511bf2 0x2a5448086d70d8e 0x36c4528df70ff2) (w 0x240c1ab88fd0bb2 0xd5c4a68a9486af 0x36c45288bd11f2 0x119c1b340db8bb2))) (q (q (w 0x374a1abc3430456 0x1aa1b3c5331596 0x45c235804f0542 0x6c41d08667022a) (w 0x1a8c342876915c6 0xeec39787250d5e 0x3724356404f82e6 0x36c1c3838b1c02)) (q (w 0xc14700406b933a 0x36c03583ef07e6 0x1ab47078dc880d7 0x267406d83870716) (w 0xfcc1828e0e8543 0xa8606d82a107de 0x119e31786331289 0x17664a485331221))))))) (q (q (q (q (q (q (w 0x1c3a351c5331595 0x18bc45946c78c66 0x214631787988daf 0xe24a6c4a11285) (w 0xb7c53d4a95859e 0x15d4272896e96eb 0x138451b496f95de 0xf0a270c96f09be)) (q (w 0x2144da43c38dca 0x25be24a893e8dcb 0x1f8251bc495126d 0x14c1614b798c66) (w 0x2cc1684baf846e 0x1b9616f86e4991b 0x1e5a6ecca251689 0x32b26edc8ed092e))) (q (q (w 0x18dc43d4cad8a66 0x32b665685749be7 0xb326fcc263059d 0x12544784dfb85de) (w 0x2e9c3d24e0f9286 0xde43d44ba79506 0x2540ea43799506 0xb3a717c11b1c3f)) (q (w 0x1ef271ac2f5047e 0x38ee3df8e378c5a 0x362271ec62d0e61 0x13826c4c2350022) (w 0xc2405f4e3f82ea 0x2efc5e14e418606 0x341ff824c9c87 0x36a64968da89c8b)))) (q (q (q (w 0x391e16f808914f5 0x2baa724c21506d1 0x14cc4864e4b8892 0x14cc3c64e4d9286) (w 0x334c4054e4f8f36 0x1f7c1e0894299a7 0x1f7c0ba890c9ca3 0x1a863508be49ca7)) (q (w 0x14ec37f4e558a6a 0x18c43f14e578a7e 0x396e3578be49cb3 0x138272ec62d128d) (w 0x38fc3e544e18306 0x23840bc87d29cbf 0x398e1218ce49cc3 0x14d4732c62f0fc5))) (q (q (w 0x39a6317893a9ccf 0xf9c11b837306dd 0xaec1d04e6b8582 0xaee37886e107ca) (w 0x1e2a72cce590f91 0x14cc4ed485190a2 0x39be03c80ce9cdb 0x18cc4878e3f0fc1)) (q (w 0x39c62338e269c7f 0x1ab4739c62f1a69 0x399673287d49ceb 0x1e6273bc4970031) (w 0x39ee3cb8e798c5a 0x368e00580151b45 0x219273ec5410fc1 0x1ec0e14e7f8306))))) (q (q (q (q (w 0x39162028e449d03 0x335623c8bdf19a9 0x59a741c53309c1 0xb7c6ea4e858212) (w 0x392610c8e489d0f 0x252212fc25f06dd 0x280c31789111d06 0x2a1e543893a9d13)) (q (w 0x2ebe1b78baf0cf1 0x2d72745c62d11d9 0x18c44384b5d871e 0x3a3e34681209d1b) (w 0x243a748c5330fd5 0x8341614e938c5a 0x1ba47054e95841e 0x382e35386a513aa))) (q (q (w 0x3a5e1c483231a85 0x377a74cc63110c9 0xfe440e4e9b891e 0xcbc5e14e9d87ee) (w 0x335666a81c69d3f 0x3a86101820b0eed 0x2022751c495112d 0x2740ec4ea599de)) (q (w 0x175c47541d98252 0xddc4774ea791d2 0x543964ea990da 0x1f52755c0110016) (w 0x6345784b7996f2 0x2c00a87209d5b 0x80c3e94eaf8022 0x209c45f89789d63)))) (q (q (q (w 0x14cc4854979920e 0x12544104eb3927a 0x97e12f816c9d6b 0x1f32633c23718cd) (w 0x9ec5884eb783d6 0x3ae629a87cc9623 0x2292345c68b1049 0x1d045894ebb8c5e)) (q (w 0xacc2fd474184f6 0x3afe0cb88189d7b 0x23a2760c2a31b11 0x5cc0e94ec3812a) (w 0x396e72d871e9d8b 0x3b1e3fb8dd30f11 0x1f5c04a81eb1b1d 0x3b2644688e10ff6))) (q (q (w 0x24ea765c3011a99 0x34d2766c89b04f6 0xe441c98be30c62 0x3a3674689109d9f) (w 0x3b460f581f50eed 0x24426b6cd6d1009 0x24ec4a487e317c2 0x5cc52b4ed39136)) (q (w 0x25243f188091dab 0x2f947644ed79136 0x22244cf88e89db3 0x225c13d89369db7) (w 0x22744c9880a9dbb 0x4473b8d8a9dbf 0x252273bc0150016 0x2c8a770c8810c62)))))) (q (q (q (q (q (w 0x2f9c3bc4e5b9cb6 0x2543f74be79da2 0x306c44b4ee39112 0x23ac17187889837) (w 0x3b9e0f58ae29dcb 0x363c76cced90f95 0x250c24c879a9dd3 0x18c444d4eeb91e2)) (q (w 0x1f62777c8651ddb 0x5cc3bb4ef183ce 0x3bce62082e30f02 0x397a77ac3c71b91) (w 0x3b9a72fce6709c2 0x7d41b34e678226 0x3b9e18083ec86cf 0x199406e84c50669))) (q (q (w 0x6bc3ad8b451666 0x1a7c4ea8a250ed2 0x2140f38be50d4e 0x82445740dd8776) (w 0x7c43d443358f76 0x8243cf44c583ee 0x178c3cf4ef783ee 0x3be63d787b30f4e)) (q (w 0x21ec77dc6311281 0xc141c38d349dfb 0x3bfe1f883ef05fe 0x54008800b1051) (w 0x18bc08d87be9e03 0x7c40f5879c9e07 0x1e7c0fe87c29e0b 0x24a47574f079e0a)))) (q (q (q (w 0x3c2631789409d5f 0x23ba785ca2d1a69 0x1254786c7af0a0e 0x237a788c95d1e1f) (w 0x1e32789c8ef0c5e 0x243278ac7810bc6 0x3c0278bc8970bc6 0x141c44d4f019212)) (q (w 0x3c3477c85e31e33 0x141c3ba4ef99906 0x15d478684970f32 0x1ec4103878a9e37) (w 0x3c7e3c88da29e3b 0x366c3ce82070eed 0x3c861e88dc89b37 0x2522744c4dd1d11))) (q (q (w 0x3b62791c7c10a0e 0x1e9a76cc7ef1dc6 0x38bc3df4f199e32 0x1abc26e862f140a) (w 0x15043f14e2f8e5e 0x1f4c2a088f09e4b 0x15d42998d029e4f 0x23c440f804e9e53)) (q (w 0x1cbc35785e30fa6 0x393c2508e4c9e57 0x3c6c2998f229c9b 0xbfc1858eae9e5b) (w 0x3c9679289489e5f 0x2442794cf2d1e51 0x3a2c4774dcd9b9a 0x3cc631688069e5b))))) (q (q (q (q (w 0x18b46d44f339012 0x3cde18283f29e6b 0x221444d8bbf1aed 0x74c4c98117102a) (w 0x2f926bbc59303aa 0x3ce63f288f1012a 0x3c462b68f110ae9 0x3cee0fa82070f3d)) (q (w 0x3cec3bc81f10ee9 0x3cfe1808e749e7b 0x272a739ce731c01 0x18bc3ea4f418716) (w 0x1f545f088fa9e87 0x2384044878c9e8b 0x3b4c3178f449e8f 0x3d166e689e71406))) (q (q (w 0x3d263d781fd0fa5 0x1254784cf0911f9 0x1eec0fe87de9e97 0x3d3e7198ce49e9b) (w 0x3d464788ea70ccd 0x1c660e987191999 0x7040e384d9021d 0x14cc565895e89b3)) (q (w 0xbfc1808a8e9597 0x13743288e709ea7 0xf3c1e58f009eab 0x7c47aa8e889eaf) (w 0x222456588e09d13 0x29560158a549597 0x3a247acc6471ce1 0x8ac7314e8989ba)))) (q (q (q (w 0x3d6e3298e709cc7 0x3a267448f5d89ba 0x1f52193c02b064d 0xc0402683ed079e) (w 0x208c45d88f71116 0x30fa7afc6ad1206 0x30fe0ea81d1012a 0x4e45b8821b1711)) (q (w 0x1e8c574842b1632 0x28946668e0696e3 0x60c29985e30d4e 0x23cc481888b11be) (w 0x3b644af8ec891bf 0xfb2703c72f0d5e 0x3d8617f80d10562 0x210c5f88533159d))) (q (q (w 0x381c7884f639e02 0x3c5a703c56d0e9e 0x3b2278bcf1505c6 0x1abc4e78ee9039e) (w 0x381c788872f0e46 0x3b220e7c56d0e9e 0x1cbc3578ed91e56 0x1d3c0e78f1107f6)) (q (w 0x361c2248f629ecb 0x32b27b1cf011b16 0x3ca472789131906 0x2bdc7694cad9e36) (w 0x1a9c35289d50e46 0x2bba57bc56d0e9e 0x3be476c8ec90306 0x52c2b6874f15ee)))))))) (q (q (q (q (q (q (q (w 0x141c5774ef983e2 0x2fc469a85330306 0x3ca60f88f011086 0x32b276fcedf1225) (w 0x2b2a4b8cc3112e2 0x3d8a565c8f11e1a 0xb4c1f583cf0796 0x44c11b8acb1b86)) (q (w 0x13d27b3c36b06d2 0x2547744f698b42 0x3d9c0898af71596 0x3d9e0f8814b06d6) (w 0xd944b886dd1a39 0x3dae0f8814b0226 0x3db61808ebd07d9 0x3dbe1e780730395))) (q (q (w 0x3b6476480851e55 0x3c44764c3fb1dd2 0x3dbc3a781cf15ee 0x135426880bf1eda) (w 0x109c2d0851b0832 0xdbc27a84f11422 0x185430b87a31ed6 0x15b47b383230652)) (q (w 0x3a2432888df0296 0x16b20e7c64f03e2 0x180226ac36309da 0x146c2798f2b8b42) (w 0x35a7b3cb530602 0x103c2d88a8f05fe 0x1cc7b38f6f0ac6 0x13541b8824b042a)))) (q (q (q (w 0x184c77c8f29021e 0x100c25184b5095a 0x194446f814b0ada 0xe1c32781f11d12) (w 0x2c8457b4073839e 0x3d8c17f809503aa 0x7c40a589711596 0x134e269861a89ab)) (q (w 0x13c421385a30a36 0x15b4039837109ea 0x7c474488df0296 0x73c1c384d50226) (w 0x15d2039c6510c9e 0x1d3c57b8ef91d92 0x13dc05f83011642 0x34742d384f10b2e))) (q (q (w 0x1cc30a861706be 0x73c1c384d50226 0x3a2432888df0ada 0x25c2039c64f03e2) (w 0x90c1b781131e6e 0x3c5c77241cf8716 0x1cbc36786af0582 0x1ca1afcc31195a)) (q (w 0x19440f8814b039e 0x14042828a6880e7 0x2c4428f857501d6 0x11944ea8a250e46) (w 0x257c56786a70d4a 0x73e0c1853303e2 0xdac1918ac1017d 0x193c47d81cf0226))))) (q (q (q (q (w 0x240c47b88f91116 0x15d226ac60311e6 0x2c443c948df9c9a 0x754042878d0f02) (w 0x237c39786af0d0a 0x22740c189129643 0x141c3a3895c9c9b 0x25762158aec8e8f)) (q (w 0x3b261b286151821 0x117c4be846f0bfd 0x346278bc30b1df3 0x346656083ef0796) (w 0x346457b8b7b03a9 0x7c41b4842b183a 0x3b2409c81410226 0x194403984d50c9e))) (q (q (w 0x10ac05b4af79d12 0x52c2b6874696f7 0x3b2604d84868e8f 0xdac794c61715d1) (w 0x3dae5c484f29ec7 0x3a2426a8af71ec5 0x23ea26ac0730ca2 0x240c47b888b039e)) (q (w 0x3c5c05b41cf91e6 0x16ac3098b19199e 0xd8c15c842b1822 0x44c0e7814109aa) (w 0x180c32880730c9e 0x2f5c3ea41cf9d12 0xd9c2ba878b009e 0x222c35684fd0a66)))) (q (q (q (w 0x23cc48188231176 0xd9e0f8814b0ada 0x10ac78b8aed06e1 0x1cc15c864f1e52) (w 0x13541c38367039e 0x25fa356ce890ca2 0x10ac60e885b0c26 0x237a411c64f15d2)) (q (w 0x110427947478e8e 0x208a46fc04915b2 0x3a240e783670d5a 0x13541c380730ca2) (w 0x1e340c1878080e7 0x1abc0ea81d1010a 0x44c6ba87470e5e 0xe2c79b865103e2))) (q (q (w 0x1cc1c5857300e6 0x73e20a851a80e7 0x135609c81410435 0x25f2039c65300e5) (w 0x25f22b9c2150802 0x15ce2b986ad88b2 0x1d1e2a081731515 0x251247bc09b1545)) (q (w 0x141c6418c811666 0x2b662ba8f191e46 0x370c576c2d307e5 0x8dc32a85731596) (w 0x39c40a0813906d2 0x52c0f880730226 0x35241d78e148ae7 0x2f5c5aa88431e02)))))) (q (q (q (q (q (w 0x2bdc3a78ad895ef 0x275451287690e46 0x2540ea86a70d4a 0x52c2b689711596) (w 0x173c4be4acb83e2 0x2b2c57bcc1115b3 0x34d2565c1130caa 0x3dbe5eb8d499e6a)) (q (w 0x195457b8e0712e2 0x15cc1c383631596 0x1cc0f8814b1ce2 0xf3c2e145738226) (w 0x30c45768a508b87 0x2bb676b893a9597 0x2b2a57bce7d128d 0x2b2e08981f10dba))) (q (q (w 0x2dee15c8b7b1ce1 0x29aa703c03100e6 0xfb42d082b317de 0x381c18585db0bfe) (w 0x8dc039865b1596 0x18b44b78f268bb7 0x27543918aed1e22 0x29ae61f86a70d4a)) (q (w 0x2b2e498862d1259 0x4e45658d1914d5 0x3a240f8814b1886 0xc601880730226) (w 0x2e24277852912f9 0x196c738842b183a 0x16241b485db0062 0x17fa018c0730ae6)))) (q (q (q (w 0x40418084db15be 0x18a408981511a92 0x29142d6856f0203 0x14b42d38b530b2e) (w 0x1a9434a87231e36 0x39c461881d50d52 0x162408981f10296 0xe1c1b980730ae6)) (q (w 0x39c22b7c03106c6 0x2b2e2c485db9822 0x2fbe0ea80851cf5 0x1cc2b98acb0add) (w 0x4022b7c03106c6 0x1a5439185750a5a 0x2f5c61f86a90d4a 0x40608981f11a92))) (q (q (w 0x2f5c0ea89d715d9 0x141c7868d33012a 0x21142d685970202 0x7c40a585a7148a) (w 0x176c73885890226 0x1cc2b985890ade 0xc41b1838706e6 0x5045bd8a8e8203)) (q (w 0x3dbc535456f9ce2 0x39c460881f10296 0xe1c1b181010ade 0x1cc2b985890062) (w 0x66429540318226 0x1cbc3578bee8203 0xcb471983ee8adf 0xc407a836106ca))))) (q (q (q (q (w 0x3b1c470403180e6 0x35dc70a40f59112 0xb5c1f683af1eae 0x3c5416082d305b6) (w 0x1da47748edf01ea 0x1cbc39286cf0d5e 0x7c40a58c31195a 0xee01d836a81eb)) (q (w 0xcb47af80fd15d1 0x3d41b583150076 0x8dc0f88e8900e6 0xb5e32a803106de) (w 0x3d7c7b680fd1ed1 0x34341a180bf065a 0xb5c16dc30b07da 0xdbc0f88e8900e6))) (q (q (w 0xb5e018836b062a 0x146c7b68419017d 0x13d42788b530b42 0xec1968f5f0966) (w 0x7c4744856d01ea 0x8dc1b583150296 0xb5c2c4803106de 0x115c4be40f580e6)) (q (w 0xc84738824b19be 0xd962598ae886c3 0x196c1b0832d1ebe 0x15ce1b5831506de) (w 0xb5c2b982db01e9 0xc41b5836f062a 0x3d60f88e8900e6 0x174a16bce131a91)))) (q (q (q (w 0x17ec2cf80cd00c2 0x44037828b0bd2 0x52145c30b1a1a 0x237c1458215166e) (w 0x343450b83870496 0x1cc16b428b8616 0x321a16bc0f5070e 0x134420a85891822)) (q (w 0x13d427884390a36 0xdc400780f901fa 0x3cac27a42db9652 0x35241808f670956) (w 0x196c2c4814b0ada 0x15b40a5838705b6 0x15ce3168caa85b7 0x3d416b82db1c4d))) (q (q (w 0x3d674480730062 0x30c16bcbd71ec9 0x19541b38ae9151e 0x52c2b68d1d1a9a) (w 0x1343f142db83e2 0x235c41e892f1292 0x3f416d43679136 0xc459483710642)) (q (w 0xb6e07a8e8900e6 0x2fa01dc3870075 0x109c28d84191ec2 0x30427a84f10052) (w 0xdac196800f01fa 0xec16b8d488b3f 0x8dc2b6835f0186 0x7c4039803101ea))))))) (q (q (q (q (q (q (w 0x2b645c442d78296 0xb5c2158c1d09e6 0x1cc01886551ce2 0x24fa16bc2db01ea) (w 0x125479342db8c5a 0xb6c792435f8aea 0x1f8a2e9c57506be 0x20f44a48f25009e)) (q (w 0x237e0f8889b11ae 0x275e16d84951d15 0xdbc125803b0b3d 0x3d415c8c430ada) (w 0x52c74480730062 0x1f842a0804e8077 0x234c44c8839128e 0x13e0f888df0c5a))) (q (q (w 0x3c442e985071e49 0xe1c6a48bd7009e 0x52c0f880c30076 0x3d454780f500e6) (w 0x10ac60e8f6a8077 0x39c42c4803b009f 0x1cc01880f505ae 0x227413d893c8063)) (q (w 0x203c6f5897c8077 0x30745c4897f1632 0x337a07acd1d0856 0x250216bcb290496) (w 0x1cc731459f929e 0x2dda018c0310716 0x11f428e8113083a 0x1abc38189cf03aa)))) (q (q (q (w 0x2542ba872f0e46 0x252447785330892 0x174e49d89111202 0x2da41f683c51e69) (w 0x2b7c15b48df8616 0x434144806f09b6 0xf1c5eb82250aca 0x18a46a48a450b5a)) (q (w 0x343446f838706c6 0x2d4c0a081390616 0x174c0898e7112e2 0x15b40a580730b12) (w 0x3a2401886570cb2 0xb4c4f6406f83e2 0x30c465683ed0e5e 0xdbc46f83a5046e))) (q (q (w 0x376a086c65906d6 0x25472a42898c5a 0x23b449c890f0fc2 0x35241448bd70c5a) (w 0x174c037810d070e 0x195c32c8e8903e2 0x1be0a5803100e6 0x4366088f1712b9)) (q (w 0x1cc32b8e071595 0x3c5c71342898062 0x257460843a58cb2 0xae403783a51c4e) (w 0x1cc32b85891d12 0x35745b4406f8062 0x275c2e943a59a9e 0xd8c68e45d38cb2))))) (q (q (q (q (w 0x7c474485d28c53 0x1cc018865700de 0x237e70d83ec8ba7 0x25022d2c5970b49) (w 0x3cb424a82db85b6 0x257607a8e70929f 0x39c24b8c6570b12 0x195c4ebc589009e)) (q (w 0xc403985d312e2 0x90c678406f80de 0xe2c18383ed0456 0x27b631689408ba7) (w 0x1cbc79686af1c3d 0xfb41e482db06be 0x16242ed8a8f060a 0x90c6b886570226))) (q (q (w 0x174c1c5822d0452 0x7c4039803100de 0x3044356858880df 0x44c2b78cac86bf) (w 0x19646108d710dba 0x35245eb8ca88adf 0x3954640856f070e 0x24c40f88f0d012a)) (q (w 0x24ec0a586591906 0x13ca2b7c5070cae 0x15bc2158f170512 0x15b432b865909fa) (w 0x1bc27b80310296 0x3c3c4a0428980e6 0xa2403785070296 0x1ab621584f28adf)))) (q (q (q (w 0x15b42b784fd12e2 0x13dc01880730296 0x174a144c28900de 0x23ba2b7c28900e6) (w 0x5045fb849506be 0xda427e88d91282 0x8a42b682431ae2 0xa242b7838b045a)) (q (w 0x1cc018806f0a0e 0xf4477340318296 0x8d40058d5080df 0xfbc1e68cf10022) (w 0x16642cb85d300de 0x11240c1881c80e7 0x3cb449c890f012a 0xa2631688990c5a))) (q (q (w 0x16b420e8f0b0bb6 0x1624039838706c6 0x192c32385d30c92 0xdac33480be80e7) (w 0x1be2cc859700de 0x13d46d484cb1ecd 0x39c431685ad09e6 0xa262c48289083a)) (q (w 0x3c2c144810d1ce1 0x192c039806f070e 0x16242b682b90ba6 0x7c401886470c92) (w 0x1be018864d0296 0x254771818311c1 0xc2039c1d503a2 0x10e428d42898c8e)))))) (q (q (q (q (q (w 0x3cb21afc4f109ea 0x1bc4a7456f892a 0x398c4ae45db8512 0x18a24aec6490b12) (w 0x19242c4895d0716 0xa2403780310bb6 0x176c32489d68c53 0x1bc01882890c52)) (q (w 0xa2662486e080df 0x1ba2edcc891119 0x1b82018c0310c9a 0x3d54669406f99fe) (w 0xc40a58e2f0aea 0x11f420e8b148c53 0x19e42548093097e 0x84c5a987350df6))) (q (q (w 0x61c0c284a30b06 0x294c666851d0b92 0x15d43918703139e 0x19443fd8cd30892) (w 0x1fe43f387f30ada 0x193c401827b0c06 0xc43fb86290fde 0x338c01888091e62)) (q (w 0x339a049c0310fee 0x172636e8b550716 0x18a61f78f3719cd 0x3cec3bc85c919c5) (w 0x1fdc0a580931e0e 0x141c40440938062 0x2da049c0310126 0x17262158f630282)))) (q (q (q (w 0x17241c38ced1df1 0xae43278651140a 0x202479880930062 0x3c5c50245c98062) (w 0x1724798864f0ca2 0x172601888090126 0x2a7433083b90c3d 0x1a043b4875705ba)) (q (w 0x1c8c394872514a6 0x2dc216ec5d70aea 0x334c50283b98962 0x2004327880305ba) (w 0x202440587ff0fce 0x18b440442dd900a 0x187c16e88068c3f 0x358216ec8090a0e))) (q (q (w 0x3cec3bc862917ae 0x24c2e482dd1e0e 0x191c01887ef0296 0x24e01888091e62) (w 0xc404986531e65 0xeec0428a808063 0x24dc62087df0f2a 0x1dda049c943112e)) (q (w 0xb7625087810e8e 0x3aba2e4c4a10f35 0x295a314cbd5079e 0x18a462087df00de) (w 0x1be4a18897126e 0x1bee5ea83cf1b0d 0x1cbc1b586af1ccd 0x15040268575062a))))) (q (q (q (q (w 0x20c449186fb0fba 0x1cd644a893d1196 0x5cc04282e31501 0xb7444e87e50f36) (w 0xcc2758ac485bb 0x36141e58f068eaf 0x15d44b983a092bb 0x1eca4b8c5330306)) (q (w 0xfbc1d789710ca2 0x1e9c3e087b904f6 0x25c24b9c64f0062 0x3d5c5f8884304f6) (w 0x25c61d78bd5079e 0xc5479486b51db1 0x1a147a281331a86 0x1d3c2ba872f0d5e))) (q (q (w 0x1cd41d7856d12e2 0x1944327897307de 0xc143288b2092e3 0x44c18a83f3060e) (w 0x25c4121836f06d2 0x3cdc4ae49718c9e 0xfbc1f982ab0eea 0x1e445ea8da292bb)) (q (w 0x15c24b9c1f51da2 0x210c13d883f0ee2 0x2f5437d862917e2 0xfcc15582d3075e) (w 0x3a5c7a1457187de 0x15c2314c3db0fc6 0xfcc15589730616 0x18bc3c5457187de)))) (q (q (q (w 0xc141b78cb10266 0x18a42b88243060e 0xfbc1f982ab12ba 0xc44b881eb03ea) (w 0xc5402645718c9e 0x24ec3a387e2809b 0x1b743ba46299282 0xebc29989b892bb)) (q (w 0xf3c7ab88431b52 0x22324b8cbd507de 0x74c6c787cb02ea 0x2f544b88d349373) (w 0x275e6a18e7092e3 0x25c4535c3db0686 0x38ec1f783f30556 0x2f546a449718062))) (q (q (w 0xfbc1f982ab1b62 0x195471d897103d6 0x25c62b88e630062 0x2f541f783cf1a91) (w 0x226402687e0958b 0x350c46988391256 0x3974026ce710c5a 0xd9c30389c89597)) (q (w 0x25244a287990fc6 0x1b741f783af1596 0x1b745628be7158a 0x15c473180311c76) (w 0x2b045ed8d849393 0x1eec3dc87470f3a 0x172256cc7a70f82 0x32c41698093009a)))))))))) (q (q (q (q (q (w 0x1cd416e806e809b 0x2b1402683ed075e 0x29aa026c03115b2 0x1341f783f305fe) (w 0xc44e48ad9158a 0x1362b88e6312e2 0x2b1402681eb1b61 0xc44b889c915b2)) (q (w 0xd9a026c5711cc6 0x39c45658d43062a 0x4cc027856e80df 0xfb216ece7105b6) (w 0x374c16986a70cfe 0x60c13d81f51baa 0x1ee43d9895d0adf 0x2fc6a145718f4e))) (q (q (w 0x13842b78e010f22 0x25cc5f888430a66 0xfbc37d83cf1eae 0x185c27845c997aa) (w 0x244237dc1331a86 0x222a39ac4f91cbe 0x23ec3c588f30ade 0x2f9c37d873511e7)) (q (w 0x35d42b886dd0b92 0x13dc018864f0ca2 0x4cc6794571809a 0x34d427c8e010b93) (w 0x2f541f78ce5079e 0x5cc06e46fb89ee 0x226c3cc87e31222 0x2f9c03740dd9292)))) (q (q (q (w 0xc471d86dd0df6 0x1be2b88e63009a 0x38ea2b8c9d514ad 0x2b1237dc0310c9e) (w 0x29aa39ac64f1cc6 0x1cd41f783f30556 0x5ac26781108e6b 0x4460998d4309e2)) (q (w 0x1bee37d864f0e69 0x4cc1b782430b91 0x32c427c8a9114ce 0x3cdc56c45c989ee) (w 0x13403786fb0b92 0x18f433147358062 0x9ec41f85d70ee2 0x2fc44218eaf1a6a))) (q (q (w 0xebc16983051b0e 0x2b045ea83ef07e6 0x2524314889a8c7b 0x240c3a3888a8c53) (w 0x13e447d88fd0faa 0x1cd431e81110c52 0x13427b80310b92 0x32ca026c6fb00de)) (q (w 0xc144ba406f8bae 0xfbc1f98ce719da 0x134018879f17aa 0x4cc7948d428b93) (w 0x372c2248a050fee 0x200c32887fb15e6 0x1f0c2a083bb0c9e 0x193c401827b0b92))))) (q (q (q (q (w 0x1fbc40580310f3e 0x1360268f33009a 0x36142e4c3cf1455 0x1341c6838b070e) (w 0x2f5c54846298062 0x18a41c583871b0a 0x18a6018804d071a 0x1cac3b38ded0ae9)) (q (w 0x150452b86e10db6 0x193c3de463d8776 0x5cc31e87b90c5a 0x1efc3148f050f3a) (w 0xe343cf87a70f82 0x38da026c031009a 0x13401887bf0c8e 0x1341e98b470c53))) (q (q (w 0x1bee323804c8c7b 0x1f6c1e683051d55 0x3b441f783f31582 0x192c488473583d6) (w 0x24ec44d87990ade 0x15be1c686dd0c92 0x38fc3198535121d 0x1b7415088f28dbb)) (q (w 0x13c2cf42a196f2 0xe3432582a10266 0xa862b786490b12 0x15be571895f0fad) (w 0x18f431486fb0541 0x289c79642a1809a 0x1b2c161807f012a 0xc5411b83a30dbe)))) (q (q (q (w 0x350c13d817306de 0x226449c87e10266 0x134324862d1ce2 0x1bec314838d0c7a) (w 0x18f402687350542 0x3cc2150c629071a 0xa8402688090c8e 0xa8601887be809b)) (q (w 0x30842e98d4f13ad 0x167e1c686531262 0x35c411483a51961 0x24c473881331a86) (w 0x194c2cf804d071a 0x38da114c04d0542 0xc4114804d0ca6 0x35c461082dc8063))) (w 0x18b4738892d0266 0xc41c686530b12 0xc602686570452 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,50180385215554181418736295569766285346),(20,109412682498185),(24,869295344000442415),(28,1425454),(29,9298212957725321977899),(32,7969898747490334834823),(39,1080988169812959382),(40,20771479611373918284407259527203119136),(53,963872585375948886),(55,73148645725928042867335277),(57,5801308950768048777592174132060182),(73,343044507442723927354699666677722037739551),(91,7637843854910089724038),(94,927837191354318991),(95,1026919683100868776),(109,117660630597718),(110,41875103893079294094951551464693424159),(115,52174511276858908223245567086349860904),(116,8966104026902922125513),(118,66498742214450520209424524),(122,73148867541772172833128599),(128,8117553796212875042955),(129,703177750965524787600633831443),(130,869296994879168658),(134,4888640138730790687170358377037982),(136,7969961814929762910361),(166,1094475876803010707),(169,16616688732438838669006218255830958086),(187,927843787484307514),(191,117570471193471488694116358),(211,981886983952629915),(212,64080595611984007657504902),(231,1008925627301560472),(236,716157013416091783),(265,23757471843),(266,873790146729820294),(267,873792345753075846),(268,873796743799586950),(269,124804368777350),(271,155186539079191546771280519075977541050402),(272,14905419600110310195234),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(282,107214464712872),(286,1324087979945549830),(294,1017922379652120710),(300,100615380738099),(302,1053944579802652841),(303,7969822202790619062422),(310,1049435480402305164),(311,70124486732194071539032209),(314,2170465435547780508135207559380998),(320,10994736881380184383498),(324,1418687215110389792),(325,328071252145356826242304391035524226400401),(329,1053944579064430763),(330,1053944578930204810),(331,1053944579064422538),(335,25942769225122153478127861994331950864809295323162),(349,1059696320886729280101571313679),(355,100067437764751),(363,73146875099721690002833494),(365,16242311280),(390,7084382987553988771984),(395,16443482301),(396,7121222421509420777611),(397,11585073225236054728730),(398,11289920813158069854226),(403,8965959893569615552647),(405,837769598330101906),(406,1089973376486105234),(410,8855301930079440609313),(412,6715331001493094449206),(413,114859759342597481028821024),(419,134702658117778),(422,138554908508345),(426,37781330205429361757511722),(427,57128534202868601499861136),(429,109420847483397865002721327),(431,8265109735504090431638),(432,4908885404389574727793628167716950),(434,986406529786888339),(435,623978000606368375088116662303),(442,11806208974138932191257),(444,105563317280823),(469,842269348727054478),(476,73451099005685228941992119),(481,2515266397298923014271456770277404),(515,2434171432993476226266909538533430),(528,8634058130525741744329),(537,1017931177355690118),(541,1135040712935071945),(542,896308694488260742),(545,1855536378965327904),(546,7969898772231695442056),(550,36272091640008665855344691),(557,113263389532298),(558,1053955576194228362),(559,1053962174002225356),(560,1053962173398212746),(563,1982551),(564,2515288693821595332952751874785324),(580,932356186829086859),(596,12470512451469814947858),(599,118211795427475),(603,981902380739747986),(604,1089988771796639890),(605,1089990970819895442),(606,1089990970954113170),(610,864774697848676383),(611,1080963971429089297),(617,8966135552649935339698),(618,1022435325195247754),(620,56826155056903920744022156),(621,73752592532275843088703636),(624,29319845736439718850330655),(638,123159664853081),(649,8412728726838417309849),(659,133055739748507),(675,16980386011),(677,9335079443522806939842),(678,8412710713539151020189),(679,3481963),(682,9335079445721964413122),(687,9335079443521531822237),(688,2515296122368525333366585419956258),(690,1135030266232520860),(691,932353984919879819),(695,86446239585456102966550550),(696,126035128862761117727039514),(697,113259362279521),(700,123709823836313),(706,1058442130840871051),(708,16242262243),(716,139104396050625),(717,80273610948675),(722,15369781446),(728,109962371203209),(729,7627077364375599745621268613234728),(730,297137347420929252496962289698),(733,131957033337000),(737,8412584596254762442891),(740,132504104575133),(741,16242286819),(745,1090003613928317097),(748,1135026960918650973),(749,8265123232005697019962),(751,13429734148749316948012),(752,87421711687819),(753,86441553765684210439553055),(760,1135039063399415980),(761,1135037413930541228),(764,225322920576877649162462814225),(770,4612203982417885093917),(773,118761685434451),(776,109411771653779054783848495),(783,10604142622),(787,8855301942176215605295),(789,138554908508340),(796,1819520227806462006),(800,13577348635934797013040),(820,139101174431925),(821,87421510361227),(823,14351864145614343323654),(824,8265127720761850642528),(825,14499438098204019736582),(826,15167774855),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,1878104952422088730),(832,3481969),(833,4421951548721748129503201106059278),(834,3547451),(835,37782916774058281973399612),(836,824246153117778006),(837,10293733599277256081474),(840,3318039),(841,2351385),(842,3449113),(843,37783101309053012942479389),(845,3318043),(847,3416349),(848,264946977058585738679398146062),(849,10588994101595125514272),(850,3383583),(854,118761685901462),(855,3547423),(856,14499591230488700059682),(857,14794739135668052885538),(858,11585037196439035723823),(859,3187043),(860,96217939001483),(861,3186983),(864,3350823),(865,3186987),(866,3285347),(867,1089951383434608727),(869,3481903),(871,3547439),(872,3186995),(875,12885614656),(877,3383611),(881,8043483046404751335483),(882,19647258389713345988182033),(883,711649014735487006),(889,3547457),(890,3285357),(891,16980385949),(892,1058448728514674830),(894,14942313105852063088706),(895,15052993570294320398402),(896,977391631870337164),(897,3383631),(899,3481935),(901,3187027),(903,1089951383434608754),(905,2810177),(907,2842945),(908,264946977058585738679398121486),(910,3514715),(912,1080944184179867760),(917,3514721),(918,702641815480746012),(920,80273610948728),(921,1053922586415644778),(925,73146875104243433854083241),(926,2974017),(927,32644945066125572801159182),(928,264948790484262715057731133471),(932,557139818393957665187208216715),(933,11806461196059701379097),(934,26296350451642499535708185),(935,1135030266030686301),(936,32342381650910976496189482),(938,3383667),(939,119310837670039),(940,123708951339206),(941,11585118278274758623261),(942,968382784086392978),(943,3449209),(944,15101173917),(945,1843293),(946,11806208973589243494429),(948,3416445),(949,132505983885488),(953,14020610932255106760753),(957,282276323961615250046836957202),(958,923349533773119624),(976,684627416971264024),(977,118211594346631),(994,118761685926089),(995,37783211944482009621430304),(1012,109411771653769707727052827),(1013,37783396411922745173442592),(1030,12953452605),(1031,1089990971088363721),(1033,819735405792378934),(1035,837749804301860922),(1036,864771402066083904),(1037,101167351906343),(1038,23879015370781403396653070),(1040,927821796849270862),(1041,8966198603594608533654),(1042,14315123807345938333762),(1044,981864992377716826),(1046,1008886590141939808),(1047,94907429095759373452927002),(1049,10671472667),(1051,12765863021931404017679),(1053,9335137988668561154249),(1055,1072111691360620170398830813226),(1057,1135006073687965820),(1058,15168250022),(1059,29319808829428677921341469),(1062,227808473021290068920909422617),(1063,123159866687693),(1064,14362476560),(1065,118761685434503),(1066,138554640253129),(1067,72846340947973834312057026),(1068,100615985512595),(1069,1053962174002225353),(1070,828762947421692051),(1079,716157013415608374),(1126,113813010899079),(1135,91281020670894842747076622),(1147,968387732895309963),(1189,1094495120471548102),(1190,1135039055814991889),(1191,133057014775905),(1192,123159127720049),(1193,118761685925959),(1194,2629919),(1195,1445673074652561430),(1196,113813010866315),(1197,560806112327559904653583697038207839625245),(1199,10551947470165694996502),(1200,708167595791306944670606041110),(1201,1292568830941724704),(1202,118761685901447),(1203,8264979067335235330075),(1204,133606435135689),(1205,8412692696941886718105),(1206,3383599),(1207,1090003058870198351),(1209,477896845173195353846318374943),(1211,87421711753363),(1212,539769061058762446553242501160),(1213,12952510513),(1214,14430101706),(1215,1080989270062727366),(1216,13892804747),(1217,118211392708743),(1218,123154966970481),(1219,11806425149669892284448),(1220,8855419025868775497821),(1221,1292559484488859662),(1222,8855139778499468304443),(1223,792347517355601883927392223264),(1224,8412683683694915035271),(1225,10551947470165694996494),(1226,86441775180659589822799886),(1227,13355924648406880313355),(1228,1562782060006162458),(1229,1491031),(1230,1753270),(1231,11142315338119512449038),(1232,1008911880251637793),(1233,282280554095039643588122443794),(1234,968374535870169230),(1235,851282596369686674),(1236,11806479192865622130736),(1237,1364608281359892494),(1238,123709421101208),(1239,1445688469694529562),(1240,8154433764214355206280),(1241,127558516924591),(1242,19647258394216945615552526),(1243,15101141145),(1244,86446239720617418101612558),(1245,118208171548814),(1246,118208171557017),(1247,15101255881),(1248,113811198828698),(1249,963850593868234838),(1250,13577348638134156230704),(1251,6752269523437428572296),(1253,132504104665257),(1254,3121473),(1255,3383643),(1256,29319845736440270149992480),(1257,2842939),(1258,3416379),(1260,3121499),(1261,1134987379708313724),(1262,6862904954082770862138),(1263,9298010295745849467036),(1264,9298028310144627409052),(1265,1139536065151385753),(1266,1445681871819423758),(1267,16913186940),(1268,13825917006),(1269,7121267458605139001480),(1270,16107069552),(1271,106115489980589),(1272,100617260753046),(1273,3514655),(1274,1008906378532102201),(1275,36269877760486248263516184),(1276,15034138720),(1277,113810125045899),(1278,113812004135051),(1279,8412584596255769239727),(1280,932341891634380959),(1281,14362820666),(1282,14362591262),(1283,123709622239385),(1284,12215107614),(1285,102815008759955),(1286,29319845722916825407553568),(1287,986407080079573139),(1288,7932924192900087103622),(1289,1058448728581857446),(1290,788217356300238987),(1291,14430003350),(1292,16241918016),(1293,12886392896),(1294,15033876576),(1295,133055269830720),(1296,19647258394225192422604814),(1297,120410952949907),(1298,3416411),(1299,14430101646),(1300,2744607),(1302,139104395731117),(1303,1876182),(1304,121508719665298),(1305,8412728724089839616198),(1306,8301904128513366237320),(1307,1080992560543703119),(1308,127556637876399),(1309,1292583126337929242),(1310,100617059385486),(1311,113811735830667),(1312,1134992872366907451),(1313,8929061886975671803965),(1314,1597606),(1315,132502896615590),(1316,19647110820264355939139598),(1317,124258706972807),(1318,121508115734677),(1319,8265123215508995563547),(1320,14508844000472858901004302),(1321,3383659),(1322,13892771975),(1323,94905289007684416478355482),(1324,11806208971939372072977),(1325,19647110820272602746191886),(1326,105565532897453),(1327,1695939),(1328,37783211921949166198521888),(1329,87421711728787),(1330,9298010295746184970396),(1332,282280555275775397087943393298),(1334,19647258443769736931311642),(1335,106115490046121),(1336,16616688737389691836617105506075492358),(1337,73146875104243433854066857),(1338,11142315338119445266446),(1339,55617118538808251510825103),(1340,12765583798204147130397),(1341,19647258394225192691040270),(1342,8633913992245169733770),(1343,2434178864865468816020628893401122),(1344,32340979549718945017839630),(1345,83567246254135),(1346,1418669620776599584),(1347,1053944579064004651),(1348,4612208486017445355549),(1349,309519165923766777377276010522),(1350,113810125013127),(1351,131955220938849),(1353,32644945066126123295170586),(1354,96768164479022),(1355,3416427),(1356,1080959577744744497),(1357,106115489980561),(1358,14020088508102268911676),(1359,1013428127551529110),(1360,1080969468987310097),(1361,118211393175694),(1362,68917073748282960992985282),(1363,7084252354570109820987),(1364,8412710712439907877058),(1365,113813010899103),(1366,864770300876283968),(1367,8412728726839155589314),(1368,968389382498336903),(1369,16174129201),(1370,105565532823704),(1371,68917073721253115616313494),(1372,8412728729038447247554),(1373,123617277192009961460531234),(1374,113812541137055),(1375,12953493680),(1376,12953518253),(1377,8043744272225300602907),(1379,869290945081884715),(1380,118761685508231),(1382,13892698187),(1383,27808651491856696322809878),(1384,309504657042854804172140847118),(1385,1292566082363932698),(1386,11806479192865420607517),(1387,13356005721448725102666),(1389,11584825526706189361181),(1390,9298244509318241878237),(1392,129206845071506),(1393,10551803340134145040406),(1394,5756068777307792465944),(1395,7379490355387416322188),(1396,118211594543254),(1397,12765709902292852490266),(1398,777502515631768517173306130479),(1399,29319845736440270149648410),(1400,716157013214765195),(1401,711654509138894875),(1402,132506319249577),(1403,9298248970028995846237),(1404,139101174431901),(1405,6789090952341408063623),(1406,1843413),(1407,932332544376094859),(1408,1085463728873529489),(1409,4612172457219889520669),(1410,118761685926023),(1411,990879339733221515),(1412,824256049930616982),(1413,869295345343209638),(1414,124257230577833),(1415,1089990971155439762),(1416,94904624852840169098043423),(1417,12765561280205473407007),(1418,67707778953249512037597367),(1419,113812742332551),(1420,118761685926095),(1421,1418702609883824188),(1422,10551893412126692425745),(1423,1022417731398590602),(1425,104576695564619044209549341),(1426,100615985504398),(1427,1441249191900184608),(1428,8929061901822569136274),(1429,113810125013137),(1430,1089973376687267975),(1431,1860037229746470938),(1432,60147454136610015368790030),(1433,940939013525403965817992208413),(1434,19647258430245742634549270),(1436,7158129430351393734795),(1437,118761685901459),(1438,87421241925767),(1439,8855306451275415355536),(1440,132504104689837),(1441,118761685704839),(1442,12765709898993713274909),(1443,106115490046105),(1444,118211594076231),(1445,118211594018951),(1446,11806479192865622130720),(1447,1049448126933819542),(1448,972895731106177177),(1449,132506319511753),(1450,132504104698001),(1451,11806479192865622065184),(1452,68916704736828746720600217),(1453,842273746773524627),(1454,7969817691493336531089),(1455,15101263965),(1456,124259243843719),(1457,309514329630174497402702397472),(1458,10551785325185745502233),(1459,8117414166480538542228),(1461,129206509478086),(1462,113810125045905),(1463,127558517186767),(1465,1288112508703596558),(1466,19647258389718843613388814),(1470,1026942225639629000),(1471,15975290227836303171606),(1472,129206508961931),(1473,1094493471136735379),(1474,1094493471136465043),(1475,118211392790675),(1476,1080989270062866630),(1477,1094492920843780243),(1478,12765561280206010277917),(1479,116009685147786),(1480,124256626532487),(1481,927841585306451985),(1482,819734304602726454),(1483,13893165238),(1484,1080977172481187894),(1485,1013428126947156118),(1486,927841588461051958),(1487,1008919578443644982),(1488,1080963972637048849),(1489,1080987069697146934),(1490,14430101579),(1491,100065759207481),(1492,11806208973588706623517),(1493,873792346357121158),(1494,14020088505352482938909),(1495,4516311994377647635237340834997019526157156358),(1496,309517654212968340240143351840),(1497,4464548965583463874585),(1498,123615100291544634567647238),(1499,11806479192865420779552),(1500,11806479223652350337056),(1501,117269494144196338226946082),(1502,37781330205425513064038426),(1503,122407096840658888262115334),(1504,8412728729037172129949),(1505,122105197422654854925770786),(1506,819754099772031030),(1507,792729752825897095),(1508,1085463729074946190),(1509,981904030141407378),(1510,120958493655094),(1511,6899902026121131114550),(1512,106114684625049),(1513,106114214731921),(1514,106115020071065),(1515,106114483200145),(1516,1026944423119003801),(1517,106115221594269),(1518,7121294492848293650486),(1519,990895282651816076),(1520,94905289007702009469853725),(1521,869296444452053046),(1522,10551947455322220896270),(1523,711654512695975969),(1524,968387732895309959),(1525,7969961822627082592394),(1526,1950085030084952078),(1528,837768498281513018),(1529,19647258443765338347929626),(1530,73148055835491134084399250),(1531,873796744135131270),(1532,8043712763525281833106),(1533,8633913992245169840270),(1534,1008885488952279119),(1535,101167352111254),(1536,7158124910807975280774),(1537,1008926719497068587),(1538,11806208973588706598929),(1539,968391031765778567),(1540,76171219020332837369381058),(1541,118210050646163),(1542,119310904795302),(1543,48060409819999336426815512),(1544,124259244040358),(1545,120407194714251),(1546,8412683688093364576450),(1547,8338896709048270700678),(1548,73146875099735434166681735),(1549,8855274904080005603375),(1550,15369691343),(1551,1445681871819456550),(1553,1630414672719790122),(1554,7158165463547197513866),(1555,940931152814351823320633540640),(1556,10671538191),(1557,13892837511),(1558,87421711663243),(1559,1080977173152276544),(1560,927828394320977935),(1561,1008919575893254240),(1562,1080969470195392576),(1563,932325396946477086),(1564,1080987069696950302),(1565,125907906732129),(1566,102815008792726),(1567,5801279234161443803717103689916438),(1570,8929034874177625145458),(1571,70729134154481968390389898),(1573,96217938968711),(1574,96217938993287),(1575,8412526042313250930856),(1576,837748702038319162),(1577,927843785403801658),(1578,1080977170870960158),(1579,810742502202261534),(1580,864790096045736000),(1581,7084337941660231131200),(1582,72844938756707060769087634),(1583,1008919579114733632),(1584,7084391984856363483200),(1585,927847086019059776),(1586,8892141388778314014750),(1587,15167184935),(1588,995415378779332754),(1589,100616455315603),(1590,6862977020473640075402),(1591,131949449043985),(1592,1080949682140356636),(1593,1135030815786868892),(1594,8264857502583775559738),(1595,1080966174814773306),(1596,8855094756801476419601),(1597,601703846640862854327546560650),(1598,1080983763846643791),(1599,1080983771161567322),(1600,702645111263797276),(1602,1080977172750008378),(1605,9335137971074227364009),(1606,932341341542989959),(1607,118208171581587),(1608,1026944424528675010),(1609,1026944424528593053),(1610,788217355763310608),(1611,131956429406352),(1612,7932924197847889428614),(1613,968374537145409671),(1614,7932924197847889485967),(1615,4908875494824631247585896018624655),(1616,968383331963191431),(1617,4178656753193337445729113929236614),(1618,1053921484756230223),(1619,981863890114265167),(1620,79172891058255),(1623,1090003060883603553),(1624,131951059992673),(1626,118759470399542),(1627,9298154428528594616476),(1628,106115422945461),(1629,851283146326794409),(1630,1080987069696835680),(1631,8633787863964255625246),(1632,65289927304997658451706002),(1633,873799495061995695),(1634,716156463526002742),(1635,70729023428980979902275750),(1636,7969898747490334834833),(1637,133053122068510),(1638,12765628834750780792858),(1639,131957033476281),(1640,13355929156955920621615),(1641,9298140884736309698590),(1642,4787193425973100968219012987330700),(1643,132503836164269),(1644,9298212923638247186507),(1645,106115154444457),(1646,8080547694432385982598),(1647,6752183951195412414550),(1648,96768768655499),(1649,1080950778497720350),(1651,7121294485151041167390),(1652,118211392954507),(1653,1026944423790395545),(1654,8892199937224012447774),(1655,129203220455454),(1658,8892199938323725557814),(1659,7121262966551994310710),(1660,15101288605),(1661,8412728729036769173657),(1662,87421443252359),(1664,1139516820879220912),(1665,1135020365459718241),(1666,8892384588107202551974),(1667,37782916841612276182507549),(1668,4929100957977402469016370397888576),(1669,851281496925184150),(1670,16175112368),(1671,101167351849095),(1672,100615985537171),(1673,1094475325906346131),(1674,601696894284332867983982583872),(1675,54408008319316225365721222),(1676,564558995374088326893951664262),(1677,7084252339176946802713),(1678,131956563312806),(1679,113259362320497),(1680,1026944424662884552),(1681,101167351980179),(1682,542282724127961797874964086918),(1683,100615985512601),(1684,58639654547857848767987850),(1685,96217938968721),(1686,7637740263321761865758),(1687,101167352135855),(1688,4624869764775942602002249773301894),(1690,98967590600824),(1691,7195054434899507363926),(1692,12765628834200420999194),(1693,13355924648408021327914),(1694,139104395591853),(1695,9298244509317503254700),(1696,1058442681200779430),(1697,968375087236792473),(1698,8892389116999019921579),(1699,68917073748281861346967709),(1700,133052987965608),(1701,1090003065044598898),(1702,124806650757288),(1703,8412557571359201657000),(1705,981870489063325789),(1706,702640714290946076),(1707,819723859510845494),(1708,1012654900665982928595003260938),(1709,1085463728873414798),(1711,7121285483450149871763),(1713,896317493198766215),(1714,16242204859),(1715,8412710711340798935190),(1716,824254950486007947),(1717,7932924197298468274200),(1718,8855148803289835233310),(1719,968375087236792467),(1720,8412557571909225906326),(1721,16174678185),(1722,16174817449),(1724,133601266843678),(1725,86869069873182),(1726,968375087236767903),(1727,7932816107608877383704),(1728,6752224486891466080280),(1729,19647258430254539801411598),(1730,810742502202212376),(1731,1053941280395296874),(1732,1026919682631098536),(1733,927840490828922958),(1734,981870484633411611),(1735,86446239585456102966550542),(1736,1974501),(1737,8265123242997524987979),(1738,264946977058585753522872246294),(1739,8633913996085943459883),(1740,1008905284121591904),(1741,702645114417979425),(1742,6862891406993494630427),(1743,1008885483583037465),(1744,225322920576877649162462814222),(1746,133055940337760),(1747,16242180192),(1748,1089970077414260850),(1749,1630414672786972714),(1750,12483190842),(1751,15033327712),(1753,16242262122),(1754,14630674522),(1755,240187872860692005465337618449),(1756,264948488215770193770485899281),(1757,12322780866295170981919),(1758,10551803352778528759833),(1759,138554908549305),(1760,11806425149670160719904),(1761,23878056036510077672480790),(1762,5111721883152100232445456947511441),(1763,19647110815760756311769105),(1764,106115489964177),(1765,27808651491857247890653210),(1766,14631485530),(1767,2454436501159933558788927737159714),(1768,130303738912910),(1769,86441553675605619815735313),(1770,264946673646399610962649014289),(1771,122408351372412926619615298),(1772,15385147557460469604381),(1773,1089984369185931361),(1774,64683398121143515860746326),(1775,123315045737123898500644930),(1776,932347937874485393),(1777,6936682921528617214091),(1778,1414224295198343194),(1779,70729798237272470224945294),(1780,96217939001489),(1783,11806713413031996907576),(1784,1866207010990629628061817726304287),(1785,131953610063959),(1786,68917073716744015410020380),(1787,963817603619627039),(1788,833262149673730190),(1789,788225053955334286),(1790,716158662683549838),(1791,7708172341677700124820318760296474),(1792,7896075762190894997590),(1793,195612662271311795843720495126),(1794,16174882992),(1796,8117544790661948219532),(1797,86742825904327642453377050),(1798,15975236169797300600849),(1799,1135039061318140001),(1800,267427390608980069483643527194),(1802,14020088509750865256508),(1803,139104396075184),(1804,76473450488747293545136322),(1806,8892357585753643434160),(1807,10551893420373096783894),(1808,8966176083396844109958),(1809,264946977058585754074440089626),(1810,170157800778040553344717729201773397532706),(1812,63145348290970494991996903881989120026),(1813,104576031414278396255363103),(1814,113813010768017),(1816,64684283546847403920375894),(1817,103916131229862),(1818,824254950418817166),(1820,1094499516303065238),(1822,80273610948723),(1824,8892357563211104788625),(1825,136128068075627420567365118791552516448262),(1826,13087719598),(1827,23878683284360327426474001),(1828,7158165463545855164550),(1829,104576695564622343550132250),(1830,9298140900131283918875),(1831,9298140877039728304144),(1832,9298239962829606625341),(1833,8855419025868774957083),(1835,123314123386407213708361757),(1836,12215091228),(1837,309517351944682983435171766286),(1838,138554706460793),(1840,8043708243427744768027),(1841,1089973376754573481),(1842,14362574876),(1844,15704342615),(1845,6491118844266153468700924303376398),(1846,76167713706561583562072155),(1847,779209056929824904),(1848,1982678),(1849,64684652643874409897328797),(1850,117659825176744),(1851,68916372587334733495664737),(1852,9664618512),(1853,16241524752),(1855,6863008500583537827867),(1856,8117490716677812420753),(1857,37782510941182860168790047),(1858,6789217056979600720008),(1859,264946673867810079443064709137),(1862,14631223386),(1863,118477903405421912725274630),(1864,37783396411922195417628704),(1865,133055537684570),(1866,166029410197518),(1867,1094492919233421465),(1868,102266796187706),(1869,123315045737123898500702274),(1870,2914887322415409610766),(1871,122108185952827929656680482),(1872,702640713217089569),(1873,1080966171660509242),(1874,15771877406),(1875,8855491110951476633678),(1876,927841584031473721),(1877,8412526040113757782044),(1878,716158662482206859),(1879,1080962878159519856),(1880,7600761173241754034209),(1881,9298212975316300472413),(1882,7600716159789227188321),(1883,7084252339176946802719),(1884,7084252339178893434944),(1885,117660630065216),(1886,1085495066230128813),(1887,58035339130936131205513280),(1888,1026919682966642856),(1889,8634004026296579121167),(1890,10551803340134145040398),(1891,5801279225698446264863704062746656),(1892,113812742217867),(1893,8892353066758370107560),(1894,1053944575439527979),(1895,106115288629401),(1897,777502515631912647754544775215),(1898,94905289007684416478371869),(1901,747786513489713412628992614414),(1902,8855491099955487432747),(1904,16912924796),(1905,7600896314764337471503),(1906,8855364976073895190575),(1909,1135039061318303868),(1910,12482723895),(1911,12483739706),(1912,8264843959342521901073),(1913,4868238866329340970683740094455835),(1914,106115422855313),(1915,711652310518341665),(1916,8892384605702006104240),(1917,16107044919),(1918,16107618416),(1919,869298094457626744),(1920,981883686357368922),(1921,83568722436119),(1923,711654513232846881),(1924,16107880560),(1929,14362984526),(1931,72846414689910834006073489),(1932,837753100084912186),(1933,106393072869272050417238048),(1934,7895891089862395871265),(1935,810742502202146832),(1936,139101174341777),(1937,1134990677303369817),(1938,1134992876058189917),(1942,16242032718),(1943,7121253957702868148336),(1944,133051511152670),(1945,16241639454),(1946,1089970077414260857),(1948,5801393130689613225708247631265823),(1950,711652313672720417),(1951,8892294519963214291112),(1952,132504104657065),(1954,777502515631912663149721124911),(1955,8043708236831480209423),(1956,7600761203479598972961),(1957,131955757424719),(1958,8855139800492855271457),(1959,8929075414271926919334),(1960,940910601039015841510602686524),(1961,927847637990088801),(1962,1794135),(1963,8043649714780571410522),(1964,2072790),(1965,1753275),(1966,1531991),(1972,1049456924771541142),(1974,1085495066498629805),(1975,8929093425370827563153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577287,get4 s2577287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13612182670b4d 0x3aaa114c9ab057d 0x2fc1b542a18fb6 0x3c74103813f0f22) (w 0x34d4283862f0aea 0x14cc13d883f0e5e 0x2fc46c288431b0e 0xebc1e78f5705a6)) (q (w 0xc45ed83ef07e6 0xb763278d750ca2 0x1d3c7a284fd0511 0x10641af42898ada) (w 0xdac1918617017e 0x185c7b443a5827e 0xe941b5836f1eda 0x366c14443a5827e))) (q (q (w 0x35d41d2865105ba 0xb762b680310c9e 0x311409f86331c01 0xcb41e7836b074b) (w 0x167e6888bdb07de 0x18a620084591c91 0x1e043cd875b0eed 0x328a31ec0891e8e)) (q (w 0x342c196800f10ba 0x18f416082d307da 0x3cb439786cf0d0a 0xc459682b91e36) (w 0xc542b6874f1b36 0xfb61b7823706d6 0x13cc26580fd15c1 0x285c1f6842b15d2)))) (q (q (q (w 0x39c41f6c13f06d6 0xb7432a85d30b3e 0xf3c1d2459f8062 0x2f6c0c883ef03ba) (w 0xb7473843a59a22 0x3c943168af68c7b 0x1b3c1a188de8dbb 0x3c6c007872f065a)) (q (w 0x1bee03f82b90176 0x2ba41b084b30659 0x1b7437d436189ba 0x8dc66e81e306c2) (w 0x4fc1b5836f142e 0xe946cd8b2d0c7a 0x167c01885d30cb6 0x18bc47d42dd85ba))) (q (q (w 0x2c2c30a804c86c3 0x2cfc12183f3074b 0x18f615c82dd0b3f 0x1e6a39aca9d1219) (w 0x6344fd4747929a 0xfcc39d8b3e8f23 0x18f416e82b917b6 0x18f41f680308e77)) (q (w 0x18f473886550e76 0x32c4037866687db 0x1da463883bb0cca 0xb6c36e85750e4a) (w 0x1be3a38d9b18ee 0x10ac32d86fb1a49 0xdbc50b84f3046e 0x13f42a0813f06d6))))) (q (q (q (q (w 0x1bc27b8f231902 0x366c018856d165a 0xb7431e873b07da 0x6346878e4880df) (w 0x285c16ec1dd03c2 0x39221f6cd11027e 0xb760a682dd0276 0xfcc5ed83050469)) (q (w 0xb7656085e105ba 0x3d240528bf903bd 0x18f61448f4d092a 0xdac327813f0ca2) (w 0xbfc18583db0646 0xb740a683ef07e6 0x304a36ec03100de 0x92c61246fb812e))) (q (q (w 0x37442f8473b9c92 0x217609d8b3c8e8f 0x1c3c1f6863300d5 0x1bc688885d0bc2) (w 0x39c2035c6dd0062 0xf6c685888b827e 0x1ac1f783f305fe 0x1ae018806f0dba)) (q (w 0x3274037c13f03c1 0x5b412f80468dbb 0x2844204840d0a2e 0x1740a68d0f1c92) (w 0x11e09581dd03c2 0x1024206851702d5 0x39241f6832d068a 0x78402e836b1a1e)))) (q (q (q (w 0x97e688812b03ba 0xfbc1f9835713bd 0x11e095804704be 0x53416e86510355) (w 0x348c3638cde829b 0x5340ee81e100ba 0x78402e804719fa 0x15b4035812b03ba)) (q (w 0x18bc34440478062 0x18bc66f406b8e62 0xc4688873100d6 0x446868a8e80d7) (w 0x15426c83e9079e 0xe1c0c681df0156 0x536688838b071a 0x2c1e78f5307e1))) (q (q (w 0x2a341c58387145e 0xc40a6806b0276 0x2d9c1f8425f808e 0x158c00582dd879e) (w 0x146c087840f0826 0x97c2798b4b095a 0xe2c1c683870ada 0xbc0ee81911a22)) (q (w 0x534035813b03c2 0x134a035c031008e 0x53627a835f0b46 0x1f5c3ee86110fa5) (w 0xcb60558a2684bf 0xfc21a2c6190b51 0x2ea1abc3011d7a 0x1740d58b870012)))))) (q (q (q (q (q (w 0xa2409f81dd03c2 0xc415c864f0ca2 0x11c1c6806b1b36 0x2ec5c38a1080d7) (w 0x2f5c73940bb80ba 0xfb466b8a6487db 0xd5a1f6c30b16aa 0x31ac00a84f50b42)) (q (w 0xfb409f86dd096a 0xe2c1c3830b1a1a 0xd5e018806b008e 0x86c5eb8d171a39) (w 0xe2c1c38d110bc2 0x67c42c43ed90ba 0xa247a58f4889a7 0x3472144c1e1014a))) (q (q (w 0xa2409a83630436 0x1ac1f6865110ba 0xe2c1ab864f0062 0x18f2144c047071a) (w 0x19441c68289001e 0x193c018806b07da 0x31aa144c04706ae 0xca425a8b83029a)) (q (w 0x15b4144813f0dba 0xc40358047071a 0x536599891080d7 0x226c4a487e3128a) (w 0xd5e0358e708513 0xb5c1f6c18d03b9 0x344473884dd027e 0x77405d81e08c7b)))) (q (q (q (w 0x2cb473886c7827e 0x237e03580310572 0x4d41b18a450449 0x31ac145865a91e7) (w 0x23cc73886dd1446 0x299415880d3012e 0x11c1c5838d0c7a 0xc45aa885d00d6)) (q (w 0x253a023c8df0616 0x4fc36e81dd170e 0x1ac46f804706ae 0x22447740478062) (w 0xea40f1406b8f32 0xd5e125867506e2 0x10ea1d4cf5b008d 0x2d4696443b8c8e))) (q (q (w 0x189e15c86268c7b 0x360246fc12d1afd 0xc1479748f38256 0x253e0098d36929b) (w 0x16d24aec3491a15 0x1644234458f8b1e 0x16d60f986e488d3 0x35b2372c1f31b8d)) (q (w 0x16442b049719de6 0x87610e8dce8ac3 0x253a0a9c21102a5 0x343470e494f802e) (w 0x26ae1c38d4892eb 0x7741ab81a11421 0x7821abc13f1816 0x272660581dd193e))))) (q (q (q (q (w 0x275e5a5802f17e9 0xea409f89c9008d 0x11e02386530062 0x336a154c2a91b11) (w 0xe1c33443a9860a 0x27267ac80468cd3 0xe341af84190029 0x348c07d8f210752)) (q (w 0x193459682d70176 0x78402e866909ba 0x284205dc13f03ba 0x78402e8d231a1e) (w 0x2ea4efc13f03ba 0xc402389c90c8e 0x2462018c2b90ada 0x2f843fd40478bae))) (q (q (w 0x2ee32986510fde 0x2b8a4e4c6491231 0x19443a74a2b8236 0x3b74171879294cf) (w 0x1a9c4ea83a104f6 0x348c39d4a6b875e 0x2a460b88b2e8e77 0x20b2562ce63167d)) (q (w 0xe1c65c4acb8bc2 0x15fc57e851895b3 0x2b7e09d8a8c8a33 0x28d40f080c907e5) (w 0x1f9251ac12b071a 0x14dc3e54ae182f2 0xc946af4ae3911a 0x1ee40f6879295ef)))) (q (q (q (w 0x155c704857a9617 0x1e340f687b28aaf 0x7b43bb4b218ff6 0x2cde1e78d34965f) (w 0x1e7a5b3c1831501 0x7943f24ae595ca 0x7943ef4b699016 0xf1469a4b71900a)) (q (w 0x18b446c43c7878e 0x2f5c1e58d3496ef 0x33aa5bdc7e316f3 0x2cba5f7c57d0a8a) (w 0x1462597cae503ca 0x10864d6857f0842 0x3c4a5fac64f0ca2 0x21445fa8bf98932))) (q (q (w 0x27e473a82ff1e12 0xe341c38a6f0062 0x2fd673883ef07e2 0xfbc1f883871e7d) (w 0xe92537ca6f17ea 0x9ec1b043a584b6 0x1b7c36582bd150e 0x38cc11b86511e8a)) (q (w 0xe941b0ce750796 0x194c15582d31406 0x193c15c8e7114de 0x14dc54543a59ce2) (w 0x2b0e3ea8dcd1586 0x2b0a5fac1730451 0x279c50188fb0ca2 0x2fe65fc88509587))))))) (q (q (q (q (q (q (w 0x354c609c1791515 0x24ec32887e31b9a 0x279c5018ac30c5e 0x2afc73a83cf1e12) (w 0xe941f986530716 0x2b9a1d2ce7114de 0xac4380c57f0e02 0x39c432783a49587)) (q (w 0x39c43298a02874b 0xb4c15583609843 0x194c3278a6f07e6 0xae473883a51e82) (w 0x215428c43619842 0xc41b0838d13f2 0xd8673883a50c9e 0xd821d2c2ff1909))) (q (q (w 0x284a1b0ce710c8e 0x91c68e4519847e 0x1f7a537c0391427 0x28ae3dd88051456) (w 0x30861238a451985 0xe1c1f74c258072 0x16546a689ff1883 0xbb617682f31426)) (q (w 0x2f9c3c78ef10ff9 0x2e060568b8093ff 0x28ae47e8a2b112d 0x20325f3c5330ae9) (w 0xf3c4f7480d85f2 0xfc46708c4693df 0x193c621c2ed048e 0x39c41b086530072)))) (q (q (q (w 0xbec1238d04988b 0x193c1b086530072 0x1eea622ce71188a 0x2da43e04b7196e2) (w 0x31260f287d8988f 0x1e4a638cd1f1281 0x9ec41f4c778932 0xb3413883a0907f)) (q (w 0xd9e1b3891e9903 0x1fc042806f1011 0x29ce1158a7280df 0x3d2641c0311b49) (w 0x2dbc608804f04c2 0x39ec24c8f2c809f 0x13c2e7848081eb 0xe2c73142618856))) (q (q (w 0x5cc5338a8a990b 0x1f6444787fd1232 0x321e1dd8ada94cf 0x1f0c3fd85371825) (w 0x1982609c7ef1006 0x1aac3b48681138a 0x175c0428be50d4e 0x306c3c08ae3111a)) (q (w 0x295a644c7cb112a 0x175c4cf825f12e2 0xc46d34c9f9862 0x16a4275857e9947) (w 0x8b412182671ae2 0xfbc1f982ab167e 0x13ac1d48f3489d7 0xf141f982ab1946))))) (q (q (q (q (w 0x311432b858907de 0x370c79643c58072 0x20fc76182c089d7 0x7943f0483f8d9e) (w 0x3cc4275862d0f7a 0xe42c4804f09d7 0x18a447b84d4967f 0x44c59f84eb009e)) (q (w 0xd0c4ae8d431ade 0x3d3c1ed82370496 0xaac1e28ac50072 0x277c1f783f305a6) (w 0x3d416d4343988a 0xf162c4804f01eb 0x3522275cc450cae 0xe2c1c384eb1dea))) (q (q (w 0x67c32d44eb8686 0x4fc0ee86c70dba 0x2545404629965a 0x2fc41dd817311ef) (w 0xbfc1508d871b16 0x2b0c53242a185a6 0xe1c150c2a107e2 0x13c01c838b071a)) (q (w 0xf147988e5d0b12 0x31141a18da50c52 0xf1627580390062 0x2ada275c2b115cd) (w 0x16ac3ac840506c6 0x3d42158c1d009e 0x19546d28c730b76 0xbfc56183f081eb)))) (q (q (q (w 0xe2c1c683871e6a 0xc41e28da501ea 0x31141a1838b0072 0xd0e609880481eb) (w 0x15f42bf8759196d 0x2484533891a878b 0xf1621583c48eb3 0x1e9c44481e51b85)) (q (w 0x1a9c2b888e892bb 0x15c60b98c3f1b86 0x7943dc88f70f5d 0x15c64ae81730ae2) (w 0x1d1412f85d70fbd 0x15c43e587dd107e 0x5cc701425f8686 0x1f9401d880b11e2))) (q (q (w 0x1d641e2825f113a 0xdac32882370226 0xf6c1918e971c66 0xfcc1d782d30556) (w 0xc432789df07de 0x31ec5a5425f8072 0x186a2b8c05d0012 0xca427a85a31b7e)) (q (w 0x337c25a8c6b1706 0x7740f0805d0ae2 0x208a2b8c4dd027e 0x30741dc85ab06c6) (w 0x31dc76d483f8856 0x275454b86cb193e 0x30fc64486a70d56 0x347247bc3431862)))))) (q (q (q (q (q (w 0x23dc08983710c2a 0x363a47bc3430126 0x306c4b883f114d6 0x8dc341495d85a6) (w 0x257404988f702ee 0x3bac6188343165e 0xe1c15083428127 0xc43ac838b071a)) (q (w 0x19fc35342a18072 0xbfc5b48f3907e2 0x202c3e0891302e6 0x22743f2803b1086) (w 0x20fc32880930542 0x15c43ac89bf0b76 0x97c1c3838d0716 0x193c32980390062))) (q (q (w 0x2992049cc4501ea 0xfc416583a7054a 0x24c12382ed07e6 0x6463c88208127) (w 0x32f42ab84bb0f46 0x2bdc26c819b032e 0x2d1c18882ad0546 0xc41f8838b070e)) (q (w 0x3dbc1e483ef0072 0x13c1f783870716 0x195c32983c90b12 0x337a07ac093188a) (w 0x4fc68881dd031a 0x3a4a0cdc4dd165a 0x24e21a1c27b1b42 0x3cb21a1c3430c5a)))) (q (q (q (w 0x2c2c2eb873f0892 0x30c40bb83431642 0x18b417187968687 0x32f467c8343074f) (w 0xb6c72e80390062 0x66c2c4804f18aa 0x2b141c68c450126 0x7b42f1434381ea)) (q (w 0x3cb43de8899121e 0x1b344f9862d1cf6 0x29142ca8c9289b3 0xe9c160467f9a3a) (w 0x32146d2867f046e 0x136416d80390062 0x30c432a838d1e62 0xe4562834304c2))) (q (q (w 0x311404980f50336 0x339c6208c5684c3 0xfbc1e58f348687 0x3d464283a79356) (w 0x986049826117ae 0x10c4667834506e1 0x337c5a588530496 0x34440ee818d03c2)) (q (w 0xd1626e813f13be 0x1e6c48981ed1b41 0x136644e803b0f82 0xee441f885b0b75) (w 0x361a2ddc64f183a 0xebc1e78f5716ce 0x2abc3e2841a8d07 0x347452286130ec2))))) (q (q (q (q (w 0x285c649436386c6 0xab4118855706c6 0x5dc34183f10622 0x194461883871866) (w 0x167c1c585bb18aa 0x193c62283450062 0x60c70842ad8072 0x1e4c3c683af0bae)) (q (w 0x306c77282e307e2 0x315432882ad05a6 0xd142cf838b0b76 0xab601c864f188a) (w 0xab43cd82e309b1 0x31543288c31071a 0xd142cf838b0b76 0xab601c864f188a))) (q (q (w 0x7b41f882d31ba9 0x1eec3ca890d079e 0xab444b89371d5e 0xe2c2dd865118aa) (w 0xe42cf8387071a 0xab662283450c9e 0xf2c68c80bf06d1 0x208c1f781410272)) (q (w 0xea460e83b90b76 0x1944341431197ae 0xb4c5f88d8b012a 0x2f5c1f783f30796) (w 0x2a4c4bd873e86c7 0x175c04a81830892 0x210c6c38d8b1e02 0xe1c3288bf11d5e)))) (q (q (q (w 0x2f5c1a1831106c6 0x193c1a282ad0752 0x311407a803904c2 0xbcc66140938126) (w 0xbb416540f58716 0x98650985890ba2 0x24c1238a4501ea 0x161c3298c42855b)) (q (w 0x3d450982ad05db 0x24e0498247148a 0x31c477f83a9078d 0xab632b8589009e) (w 0x2dec0b987631515 0x23bc24c87991dfe 0x18a449d804f1012 0x321443089410b12))) (q (q (w 0xc464a482ad1136 0x19fa1b1cb2d0d8d 0x1b2c14482c1046e 0x1aac4ea8a250ed2) (w 0x60c0f681d30d4e 0x1bc3df83631012 0x2b143cc838d05c6 0xab444d8c851282)) (q (w 0x247c18886551222 0x24c62288610062 0x31cc2758a648513 0x277c0cd8a3507d2) (w 0x18146ec43b9990a 0xfa60c181d30d4e 0x4461c6850f0221 0x2541f481e50f7e)))))))) (q (q (q (q (q (q (q (w 0x25243f183c511de 0x2024488889b128a 0xc448f8eff0772 0x3bfc5bc8093188a) (w 0x321418886550512 0xc448f8c45055a 0x23ba144c09310c2 0x1cfc24c844712fa)) (q (w 0xab62eb82e300de 0xc464ef83450ae1 0x97c2dd86510541 0xab43cc83110752) (w 0x2504327893b1136 0x194c04988611292 0xea45bc8c450512 0x226c15687991dfe))) (q (q (w 0xa2432786531276 0x25044a48c4510c2 0x91c130425f8126 0x97c04988d901ea) (w 0x91c07a8d1d05da 0x24e04988d904be 0x248212fc4f70c15 0x2f6a130c8630062)) (q (w 0x3b5449c4289870e 0x34d2150c7e11132 0x3d045a083c71882 0x1fc5138c30855b) (w 0xc46641803885db 0x199431186250ef5 0x243c29b8103168a 0x1da41508c870caa)))) (q (q (q (w 0x1a9c34f89d5144a 0x201c1dd817303a6 0x251c3de87e11132 0x16241ab43458c5a) (w 0xa2c63543578cae 0xd5c314836305ae 0x7740f0838d00ba 0x174c26e813f13be)) (q (w 0x2d0456c8f348517 0x2cbc1a243578ba6 0x44426e835305da 0x29921a2c3571e62) (w 0xfcc57385ff056a 0xad65aa830b1c0a 0xd5c1888111068a 0x24c622828b0ba6))) (q (q (w 0x15f418589748623 0xe9a1a2c2ed0afe 0x24c2e983110b92 0x150c2a28c088623) (w 0xad406e43578caa 0x14b415683530222 0x2364622857d06ae 0x24c018891f1262)) (q (w 0x17241448d3481bb 0xe4188880901ba 0x24c62285d30516 0x1e040428be481bb) (w 0x3b1a145c88d0f96 0x27cc223844912fa 0x2bcc29b86e11b96 0x1fec13d83bb0176))))) (q (q (q (q (w 0x1fbc3e1880b1006 0x14845d288888177 0x5d43538a251646 0x2b8c3e588950516) (w 0x8f2145c89d111a 0x1ac44d186bd0006 0x164466840038422 0xccc12880030b1a)) (q (w 0x2c441d082c3053a 0x1b4a001c27b133e 0xcfc18e85df0dea 0x199c332827308d6) (w 0xe840d881af0206 0x1ee41dd8c870a6e 0xc0d8c93d0fba 0x242c52b87d68423))) (q (q (w 0x1b2c6c682111226 0x1a7c4ea8a970ed2 0xa2c6c786a70d56 0x2a5c36580028423) (w 0x94635386ab13aa 0x172466f8d4d0ce9 0xe1c2b8818b00ba 0x4fc4ef81dd03c2)) (q (w 0x374a145cd7509ba 0x27cc78b878f13fe 0x9ec6e586e11b26 0x1d3c52783bb17c2) (w 0x1ff43ec8919120a 0xe4018888f04c2 0x1de40fc80ba84c3 0x84214ec7c30f3e)))) (q (q (q (w 0xad4176829d165e 0x17d41a982610222 0xe43278d750c06 0x60c12842118ca2) (w 0x84c32f874084a3 0x1b4c16986c50e7e 0xebc199831d07e2 0x9ec58883a101c6)) (q (w 0x319c23e42618306 0x1b7c36587070586 0x4346c5844904c2 0xd140c1825103ae) (w 0x8d46cc8f0104f6 0xd0c4218d4d1b0e 0x8442e4828917e2 0x194401c80310516))) (q (q (w 0x180c32786531aea 0x24c622835301ba 0x4361c58a7281bb 0x330c1c382a90bfd) (w 0x91c1658a4501ea 0x24c06e82fb1a1a 0x1c8475a882c8127 0x5cc037822881bb)) (q (w 0xe454387e30f32 0x1de03b847880df 0x25043cc82e300dd 0x7e43bc406f8072) (w 0x3d65978ae50f86 0x223a0ebccc70595 0xbcc1f9421198a6 0x2bcc6c687fa84c3)))))) (q (q (q (q (q (w 0xaa60bc8ccc853b 0x178a156cca30071 0xab215ac09504a2 0x2fd2156c0930c8e) (w 0x18b473d87e105c6 0x9ec799806f05b6 0x3522037c0391862 0xd8433483631e42)) (q (w 0xb8e64280930072 0x2fc41e883a507e1 0x36cc07a806e85db 0x1bdc0888d491e42) (w 0x321402782e305da 0xd8433482ad0b12 0x24c324864d0072 0x284a037c0930c8e))) (q (q (w 0x191c3268589021a 0x1be049864900de 0x366411a85550af9 0xe40188669145a) (w 0x16dc2cb86470ba6 0x43603780930b32 0xbec6808d3d189d 0x16642e98597021a)) (q (w 0x1be049806f0c8e 0x3382049c3251add 0xca46b7410d847e 0xab603c80d68223) (w 0x1fc2171c139141d 0x1e0a176c4c51dee 0x82c64a4311840e 0x8243d3433398b6)))) (q (q (q (w 0xebc1d6433f9106 0xd5e1db88988687 0x3f61b880fd1651 0x30021b0c5e10e41) (w 0x64c75f4363957a 0x31843f881eb0f9a 0xe2e0998e30870f 0xe360d081970f85)) (q (w 0xe960ce818f0e59 0x1ea21d3cc1f07c9 0x41c0b343b98622 0xf1e75b87f0878b) (w 0x13dc27c84f101b5 0x67c3448a1087a3 0x12fc0a5835e833f 0x1c4434784a90242))) (q (q (w 0x74072867b000a 0x128c357895f1326 0x15b42ba8aef0e5e 0x4e45ad414b8306) (w 0xfa675c88a686bf 0xf1c10181f70f85 0x228c0fb87f6878f 0x13660fb86e688d7)) (q (w 0x64e1e383870326 0x320226cc4d91031 0x1abc4b044eb8d0a 0x52c2ba81130e5e) (w 0x244444d88d7107a 0x2a44d2414b9012 0xd2c0b1839689f3 0x2e0c1b880ff047e))))) (q (q (q (q (w 0x4e419484b50222 0x186c3238dbe81ff 0x6740d087308223 0x163603389588aaf) (w 0x14cc2c8c3b70fd5 0x43617b810c8b33 0x8fe17b823f0595 0xe822cfcbb91c49)) (q (w 0x68c0cf45b7876a 0x8243ba419f89ba 0x7dc62c45bb8416 0x17462b689a118ca) (w 0xe1c0d082030749 0xf1c0cb8192870f 0x65e101872c8327 0x3a843e682010f05))) (q (q (w 0x20040fb88aa874b 0xf8c12c839e8ba7 0x1ad212cc6f10dc2 0x2cc53e45df862a) (w 0x7bc3d7460b848a 0x301c25d8ab08c53 0x244eb465f8012 0x16ac667836c8cd3)) (q (w 0xd8a1b6cc110c32 0xb4c6704363816a 0x100c1ff84ee8cff 0xdc409583968d07) (w 0x88c10a82191c92 0x1a141d0468f844e 0x261c17089e48d7b 0x16962d28b888d8b)))) (q (q (q (w 0x2cec5f5821b1821 0x16841b846cd8856 0x1b4e27884f30c2e 0x1b1a36fcb0d1cc5) (w 0x114455746f58dba 0x236420d44518802 0x117a3a0c50d1262 0x21ea3acc97d08da)) (q (w 0x7fc3ba4763973a 0x208e09e8b3c8f8b 0x1dda293c52703b9 0x2e1241fc1fb040a) (w 0x1f143ce4853826e 0x1e5410287ba8f8b 0x21860948a8c90b7 0x218e10a82231a39))) (q (q (w 0x6247bc3c11539 0xd341f74959840a 0x1a0c60a4317862e 0x23dc44e434d9296) (w 0x23de3e58895112e 0x135e26684d70c35 0x252e0ce81a10e41 0x234649488d10835)) (q (w 0xe24aec1a10cd5 0x20fc3e24971947a 0x25ee31888788f8b 0xe44d5c2e11df9) (w 0x1f2a4dfc2d3059a 0x3b824ebc7a703f6 0x219a4f2ce590776 0x3334489437986f2))))))) (q (q (q (q (q (q (w 0x1cc2507c93d11e2 0x2b844894a358c62 0x295e54283a0949f 0x147c39ac7351215) (w 0x29963b48a25141e 0x164c38682550d65 0x12a45ab833b0532 0xa661f186650986)) (q (w 0x164e017802b09e5 0x1a9448585e311d1 0xf945de86e904f6 0x299e2eb8d068d67) (w 0x229c45688a3116a 0x2012535c8af0f9a 0x1fdc40187c314ce 0x54c3ad4a858ff6))) (q (q (w 0x3a74491890b0fba 0x8ec11c827304f2 0xb041148edb133e 0x1b2c35389d51b1a) (w 0xa620a9cd8f0d56 0x29941cf820f01d6 0x1da44ea8a410742 0x83e35386a50dd2)) (q (w 0x8e65428d8d1b1e 0x2894532851f0dc5 0x20846ca88288477 0x44c0a086e70e66) (w 0x1da45208c2684f3 0x1b8e35286e90d4e 0xe413d81b11215 0x7a43bb41b19b1a)))) (q (q (q (w 0x299c3d9477783e6 0x7945b887b90f5e 0x36544924a65950a 0x24ea533c90911ce) (w 0x4643db4a8b8c62 0x2a0c1f14ab190ee 0x147a3b1c3b70ec6 0x21c3cd4a838306)) (q (w 0xedc5d988ee956f 0x14b447188a30f5e 0xedc5d94ac38afe 0x22b449d87b9158b) (w 0x4fc3694ad99232 0x2b8e652891895c3 0x1ba40ee84a31521 0x2b0c1f1812d16a2))) (q (q (w 0x228c10583b71d52 0x14b447188e10f12 0x28d419c4a918afe 0x77425a8593031a) (w 0x28d60968b5103c2 0x17543798def0bfd 0xedc28e86870e3e 0x273c41b847c8d0f)) (q (w 0x1dcc4d448378e06 0x1dce1db86e90ece 0x1dcc2518953106d 0x3a342248ba70d0e) (w 0x1a1e51a8ad91436 0x15942968ae11522 0x191c3278d9115ba 0xc5c30d49538afe))))) (q (q (q (q (w 0x167409b810509ae 0x194c32384ef09e2 0x18c43bf410595c2 0x1b3c4cf808900d6) (w 0x3a34224851d0e3e 0x41425189e915c6 0x15fc327852d15c2 0x17fc16982fb0072)) (q (w 0x15944a985c90be6 0x191c6c88add0afe 0x1a1c4f4406b8c9e 0xc2c69f41058c9e) (w 0x2b8408243178b92 0x135e13d8354820b 0x2b7403583170209 0x1594327852d1b22))) (q (q (w 0x2482035c6470afe 0x214c4ed41059a06 0x1ac08285e11592 0x1ae323857f0aca) (w 0x1e62343c1330da5 0x2c4c2cc871f1c1a 0x287450d8a090306 0x1a943b949538892)) (q (w 0x1e4c0c18377163a 0x200c43c88ad1276 0x329c482437792a6 0x1ff21bbc9e906ee) (w 0x24643da8d93109a 0x2c4c504484d90e6 0x60c58e49538892 0x273c4a988030f26)))) (q (q (q (w 0x3c6c39787230d5e 0xdda426ce8d109a 0x1e7a1bbc9a10a5a 0x1ff43f88809158a) (w 0x24442c888a692a7 0x44c4a98d95120a 0x26843278ad90da6 0xddc3438ac30d0e)) (q (w 0x364456e806b0a5a 0xdde32786470afe 0x23a44708db90f11 0x36824d4c8e30fee) (w 0x33b46c38f0104f6 0x213251ac30705a6 0x30c42e48a3517aa 0xb4c17d80391352))) (q (q (w 0x1ed46cf87fc909b 0x25cc6cc49a99e7a 0xc1c4d48bd519da 0x28d4144884c92e7) (w 0xbec01c8c3112e6 0xddc2e485f30bfe 0x15fc03585650a5a 0x191c082864f0c8e)) (q (w 0xd6443f41058afe 0x273c50d85990ee6 0x60c6ca8ccd143a 0x17ce545887886ef) (w 0x193c5048e8d06ee 0x15fc035852d13d2 0x11ae23588e286ef 0x213650e81f71435)))))) (q (q (q (q (q (w 0x2a2e48c81f71159 0x2822548c1f7114d 0x1ac1bb884d909a 0x14b44a943778afe) (w 0x191c6c88add0d0e 0x2b143d949538c9e 0x36544828911114e 0x193c3698ad90226)) (q (w 0x1a1c2968ac30d0e 0x193c3238d9115ba 0x15fc035837712a6 0x22a40f787b48da7) (w 0x1a1c4a986d305da 0x193c3238d9115ba 0xdde1bb806b0afe 0xc5e3278647062d))) (q (q (w 0xe42b182fd0ed5 0x1abc27885e3099a 0x2c4c567871f0226 0x244c45a844903ee) (w 0x2484405893d11e2 0x1ac082831706ee 0x15fc2b2864f0a5a 0x1254416406b8c8e)) (q (w 0x325c2f08ac90e42 0x228c1058788820b 0x82c3c9437791c6 0x325c2f080dc8da7) (w 0x15943b5c8531592 0x254e2bf864700d6 0xcc41ac80e31345 0x257c1cf825505ce)))) (q (q (q (w 0x1abc3428b5707c6 0xedc7a887710de6 0x23ac47088a30306 0x2a72173c7f711ca) (w 0x1ff41db8b1313b2 0x246c48289191b26 0x2d344574ac39152 0x2c4c38f83590de6)) (q (w 0x1254402887b1b2a 0x962562cc7d0892 0xedc0898acf8e3a 0x22bc0c18d951626) (w 0x31f42248495100a 0x180c1738a37158a 0x2b163278ac30c8e 0x2b6661a81f719c5))) (q (q (w 0x200a548ca910ff5 0x2b642354a8b9516 0x14b44a98ac3158a 0x254e2bf806b0c9e) (w 0x2482562c4951285 0x15fc4a98ae19c1e 0x2a3a4a9c06b0c8e 0x208647188210bc2)) (q (w 0x246c41685e117f9 0x2b9631888ee95c7 0x21b414483a91b15 0x238c5478bd715ca) (w 0x1fc56380388513 0x1e3c4c985e30b8e 0x1c6c24c86af0a9e 0x1ff42eb8b130e3e))))) (q (q (q (q (w 0x246c48289191b26 0x2b1e17c80d28753 0x158c03f803908ea 0x1abc26689930bc6) (w 0x2c4c089871f09e2 0x125454788051b2a 0x28dc63e852d0892 0x14b43b582890752)) (q (w 0xa2632385650c9e 0x13364298ac91041 0x362c02183931361 0x1ebc3c48bd517ae) (w 0x13343fb81f103ea 0x81c3dd44cd91c6 0x17840ee8795025a 0x412390c721031a))) (q (q (w 0x203401c410590a6 0x1d9c3088a9d1866 0x1dae38d89cf0a9e 0x364c3fe85d71626) (w 0x203648d89051232 0x25344d8cecf07e5 0x1eec3ca8bd517ae 0x125440281f103ea)) (q (w 0x1334082880d146f 0x1594327852d0512 0x1ac4a98ae10c8e 0x205a035c6470afe) (w 0x194c42985e11592 0xe0c3af8644820b 0xd4c2ba814b0e4e 0x29a466085010986)))) (q (q (q (w 0x333428e817d0946 0x1124448860309ba 0x2b742d7848f0916 0x1e0408287ef03ee) (w 0x222444a8565092e 0x14b42bf888f111a 0x1e9c32786471126 0x27420a5c65300d6)) (q (w 0x112458284a31e32 0x193c2968889112a 0x2e0c777417d8ca6 0x53c2ba42898ca6) (w 0x1abc39183e71c3e 0x1c7c4e780390de6 0x9b40a582d305fa 0xa244498add0f4e))) (q (q (w 0x12c08287ef03ee 0x220c24b878100da 0x14b444788890c9e 0x15fc2b2806b0ca6) (w 0x1a1c0be88170c8e 0x2b741448eed10ca 0x1e0408287ef03ee 0x224c2b28883092e)) (q (w 0x223c3278889111a 0x194c323806b0afe 0x41418b8c50820b 0x15fc44788890aca) (w 0x3a8c329864700d6 0x15fc035888f1112 0x1da46ff406b8ca6 0x2d3437486eb139e))))))))) (q (q (q (q (q (q (q (q (w 0x2f041c18e6114ae 0x14341db88ef0f5e 0x239c47088a30a1e 0x14b447188e911e2) (w 0x52e2b889de820b 0x1ba40bc89cf1999 0x3b840a7cb571cb2 0x2f04169814b1436)) (q (w 0x14b42868d9112ea 0x5f603586530c8e 0x1c34002841f106d 0x61426184a914d2) (w 0x333428e8665030e 0x1ba437589cf0ed2 0xedc4ba82d316ae 0x230c41588a908c6))) (q (q (w 0x5f42b18921122a 0x180c29684dd0892 0x193c035810509a2 0x52c438417d8c8e) (w 0x14344888bc10c62 0x194c0be89051212 0x21e20bec64700d6 0x24ec5e086310296)) (q (w 0x191c48c89250a1a 0x1ac0be86530c9e 0xe417e878282fb 0x1f343f88be1163a) (w 0x61657982d316ae 0x6143f28ba91169 0x1c7c37986af0d0a 0x6161698af3199a)))) (q (q (q (w 0x2c7401c82fd0f19 0x36341db86e30d66 0xb4c3fd8913114e 0xe417e8792830f) (w 0xedc37186b3163a 0x614401893d115a 0x2f04169818715e6 0x14b42868d9112ea)) (q (w 0xb4c3798b56830b 0x1ff458989750e3e 0x241448c88a91b26 0x14b40be81851242) (w 0x191c327806b020a 0x7740b88ccc82fb 0x53c374813f139e 0x4f4396418596ae))) (q (q (w 0x5e40ee86b9026e 0x4fc12c418782e2 0x1c7c38e86f30ec6 0xedc54c8187199a) (w 0x277c4d5426d830a 0x35c05182690072 0xb4c136870101a6 0x15a45358475030a)) (q (w 0x27345a641858a5a 0xe0c1db866704db 0x1d0445587b70bae 0x6142ad8bc111a2) (w 0x143428784d10a5a 0xf8c38b8ccc830b 0x2f045208383149e 0x24d445a89490f82))))) (q (q (q (q (w 0x1434287852d030a 0x1f5c1368bac830b 0x1ecc5e085d70706 0x244c48688a71222) (w 0x14b40c2826d9212 0x1dea0c2c50d0a1e 0x8ec1cf86310206 0x1ba437586db0d3e)) (q (w 0x2d340bc86250c46 0xedc1c187dd14c2 0x22b449d87b91782 0x614492893d1216) (w 0x14b426e850f0a1a 0x193c03586470c06 0xdcc4ef89f48207 0x2a743b886f3169a))) (q (q (w 0x2464454891b076e 0x41429681031242 0x5f4323864f00d6 0x9644df814e8207) (w 0x1fc089871d04e2 0x8e46ca8b131b96 0x29ac5428af3076e 0xedc567414f8892)) (q (w 0x60c58981131562 0x2f044008a671156 0x53e224852d029e 0x2f0452083831be1) (w 0x22d44a487c11016 0x14b4224814f126a 0x28420a7c52d04da 0x33c3a480ff004e)))) (q (q (q (w 0x9c4089887905a2 0x15bc6de80390f26 0x1fc04a808714ae 0x11d40d387dd041e) (w 0x36341db82390706 0x24ec3dc8aaf1782 0x2494401893d115a 0x1374287850d029e)) (q (w 0x193c32386030a5a 0x2482013c06b0ca6 0x40c01380ff9586 0x191c296810502fa) (w 0x1f4a013c06b0c9e 0x14345e087af03f6 0x238c47388a30a1e 0x3a341548e588207))) (q (q (w 0x3b843b989cf020b 0x5f60fd87dc829f 0x286c5d3814f0f72 0x14346c88bc10296) (w 0x193c323852d0a1e 0xe20a7c06b0ca6 0x36641b982f1043e 0x287474b835313be)) (q (w 0x20ac46186030a36 0x24841db864f1232 0x99c16988a90c8e 0x245c2078add12ea) (w 0x193c323814f0ac6 0x1ac013810309a2 0x1d9c54e8efc829f 0xb8439f4185939e)))))) (q (q (q (q (q (w 0x1f7c01c807f0bae 0x5c40bc818703be 0x2a74695885a830f 0x9ec3b3813f0072) (w 0x33346e589cf030a 0x61e1db8449030e 0x83e3d981fb0fad 0x18c443b4187830e)) (q (w 0x8b41cb89df0473 0x156c5e087410466 0x143c268852d030e 0x7ec3f241878a1a) (w 0x61c49a87c11782 0x2f020c3c50d0a1e 0x5f211dca6b1156 0x61c49287b91782))) (q (q (w 0x5f6287850d0476 0x5c40c3cde90071 0x273c5298ccd0c22 0xedc2eb8a9d0ece) (w 0x2464454891b197a 0x53c0be8921120a 0x40c32786470a5a 0x372a0a7c06b004e)) (q (w 0x1f5a0bec44915e6 0x5f4136c7fb03d2 0x7943f8417d9482 0x5f2144c7cd0f52) (w 0x7a43ee417d84f6 0xe4144817d1006 0x25d45e080f505fa 0x14b4287850d1b22)))) (q (q (q (w 0xaa613d803882fb 0x60c4ba8dcb05fa 0x364c3fe89a1076e 0x248448289191152) (w 0x40e081852d02fa 0x2a140bec1ef0f39 0x1eda20fcc4714ca 0x107c5e0880103de)) (q (w 0x3fc287850d0476 0x14b4013814f0206 0x9e035864f0c8e 0x11240bc83bb1b95) (w 0x40e72c8e8d01ff 0x33340448bed0e3d 0x40c4898a4f0f36 0xa2c4f485f304f6))) (q (q (w 0xb4c18582fb0072 0x14346c889751782 0x194c32786470a5a 0x2f5428d410380d6) (w 0x25d41838d99029f 0x15942b185c9081e 0x1ac26886470206 0x1bc4f44103804e)) (q (w 0x6164f281848477 0x3b82082c06f020a 0x25ea082c10500de 0x414145c93b00de) (w 0x1bc11c41058476 0x8e62ad8bc10e82 0x1344296850d020a 0x175c3b588e2820b))))) (q (q (q (q (w 0x4dc09e8ae2883f 0x107c666817103ba 0x241447189191236 0x40c08285651242) (w 0x1ac32786470a5a 0x54c0d84103804e 0x1a7c4ea87690076 0x363c6c686a70452)) (q (w 0xbec01c83450176 0x25d45e082d30616 0x180c287850d1b22 0x1ac329864f0c8e) (w 0x2ee2fa8103004e 0x60c3c78e0d0e3d 0x364c3fe83171626 0x159448288e31232))) (q (q (w 0x193c323852d0176 0x3a3205dc103004e 0x1bc6c68185199a 0x1bc4404105950a) (w 0x1f044058d950232 0x8ec14581051226 0x299c0378ab082a7 0x14340a98bc11002)) (q (w 0x238a0a9c52d0a1e 0x2ec0a989210752 0x1ac32786470a5a 0x3d205dc103004e) (w 0x36444ba8bc10616 0x25d207ac50f0a1a 0x159418b85c912e6 0x1f7207ac64701ea)))) (q (q (q (w 0x8ec623810514ca 0x14b4287850d0472 0x2034471410589a2 0x2ec07a81051242) (w 0x191c29680270206 0x27a2013c06b0c9e 0xc0c3d78d8b1d2e 0x228c5b183770412)) (q (w 0x15b427b88f111c2 0x286a05dc2d30c8e 0x5c4081c51b1a4e 0x2d5c45388ad199a) (w 0x1cbc39186f3139e 0x103c27b852d0aea 0x416268856d0ac6 0xedc5128ccd114d))) (q (q (w 0x54e4cf8a810d92 0x1ccc1058cfd0f25 0xccc01c8153115a 0x1fc0b8818d0316) (w 0x54e09681e103ba 0x61645682090f71 0x14b408281530a35 0x15b42b1840f0aca)) (q (w 0xe044a4410589a2 0x283c1cd85c70ac2 0x1bcc4e78a5307ce 0x1cbc39183b30762) (w 0x24f427b8575141a 0x298c4ed41b19082 0x1f042f08cfd025a 0x6c410582090f36))))))) (q (q (q (q (q (q (w 0x24f448988b50892 0xb4c13380bb020a 0x14b42fa8add12ea 0x118c20b85650c9e) (w 0x1ac268856d0ac6 0x208205dc647004e 0x237c67e81dd0316 0xddc10485e10f5e)) (q (w 0x3d443b7872b0aea 0x15b447888a3076e 0x8e65b18c34820b 0x249c26185dd14fd) (w 0x38543338255106a 0xedc19d8b4d153a 0x2a742eb87e88477 0x147411c823b115e))) (q (q (w 0x1cbc3798ccd0892 0x1da43918a53139e 0x1cd211cc5750e4a 0x40a11dc8a7076e) (w 0x333411c81710b32 0x15d439189cf0ada 0x28c069410389ee 0xbac16980390f26)) (q (w 0x22b449b8b6305c2 0x1c943b4823b0206 0x2a62081c4f70aea 0x1c8419988af19fa) (w 0x7840ee818b092a 0xcd20a9c12d02a6 0x2b140818153092a 0x180c29680bb020a)))) (q (q (q (w 0x103c2b284f70c9e 0x13442b6856308ea 0x2ee323802700d6 0x2384451846b16c5) (w 0x1fc2081c56d11e2 0x2d5c45388ad1c56 0x1cbc39186f3139e 0x3a5c42641058aea)) (q (w 0x268417683030ba2 0x99c2b6864f020a 0x191c27b82d30206 0x11240fb81b0820b) (w 0x24f448988b51016 0x25d41698103020a 0x193c29685f515ba 0x158c231841709ee))) (q (q (w 0x9c03584d10ada 0xb9a081c0bb0c8e 0x1fc2082c8f108d6 0x112411c8b130b32) (w 0x54e2ba8723139e 0xedc1d080e50531 0x22b40c1895f1506 0x1da40a988031062)) (q (w 0x1bcc3578685139e 0x15d439787230e4a 0x4145628c7d15b2 0x14b426e80bb0206) (w 0x13dc32786470c06 0x2ee013856d00d6 0x1724133814f1ced 0x193c18b8add12ea))))) (q (q (q (q (w 0x13442b18417081e 0x40e323856d0aca 0xb4c2fb863b11dd 0x3d4433083af07e2) (w 0x1ca439286810ed2 0x23ac4788ea70aea 0x208467e8a8e820b 0x146c09681dd0316)) (q (w 0x3aba0a9c4d10ada 0x2f5c5ea894d17a2 0x15b424a8a8f0a36 0x103c2b2810302a6) (w 0x191c013856d0ac6 0x40e05d806b09a2 0xe4618814f1469 0xc5c4ba830105f6))) (q (q (w 0x103c2b2864f01ea 0x191c013856d0ac6 0x40c05d806b09a2 0x13dc296810481eb) (w 0x53e18280d6820b 0x2f5c5ea8d8b0086 0x7d40f887890f5e 0x11d42b287f7020a)) (q (w 0x416268856d0ac6 0x12544868e2b1009 0x13dc2ba8723139e 0x2b1c3c941538a5a) (w 0x264c58e803900fe 0x200c48581830bc6 0x15d439786af02a6 0x41451b84f70a5a)))) (q (q (q (w 0x11d405d810301ea 0x9c2b685650ac6 0x1ac268864f0c8e 0x191c0a58e98804f) (w 0x224c2868bc11136 0x18c443740bb8ca6 0x14840b8889b0a36 0x13742ba8723139e)) (q (w 0x112426884f70a5a 0x193c44a80bb111e 0x62c40b40f58ca6 0x1e040ee8ead19fa) (w 0x220c19f820b025a 0x158c447840f01ea 0x1ac26880bb0aca 0x191c0138889111a))) (q (q (w 0x1c5c1f340bb8ca6 0x275c3e583831646 0x143c5e0889b0f4e 0x4cc5a740f59126) (w 0x40e21f851b162a 0x1bcc43283e706e6 0x274439784a31dda 0x3d444781f70aea)) (q (w 0x2b744ba843f05a6 0x224c26884f70a5a 0x2254446844900d6 0x227444188890c9e) (w 0x2ec01387ef0c8e 0x276459140f58ca6 0x227444a87cb11ee 0x52e24a888e820b)))))) (q (q (q (q (q (w 0x3d444b81051a8e 0x14b444180bb0fde 0x2234323889300d6 0x194c01388890c9e) (w 0x226c0378e9880d7 0x9e013806b0ca6 0x9e4035c1ef1141 0x4c09f806f0fea)) (q (w 0x18c440940bb802e 0x1d0428787ad0176 0x1a0c50b88870ac6 0x103400980170816) (w 0x193c3298027001a 0x3fa013c52d0c8e 0xedc72340bb84f6 0x4644ab40f584f6))) (q (q (w 0x10442b1410586ea 0x9ec7234153881e 0x8e636989188363 0x16ec3da82050f1d) (w 0x9e654889048477 0xa660c189991505 0x2874173c4951df9 0xc5e63f89048603)) (q (w 0xcd654e89d91999 0x2c421a2c6bd0ee1 0x32fc402437586ba 0x5f60f4817c86ef) (w 0x1b72023c0471235 0x1bc50e43a99a22 0x107e2eb86108823 0x2642130c39304c1)))) (q (q (q (w 0x61448c443f8852 0x5e41da8dca830b 0x1f640f487fc88c7 0xb3a1e3c3c71152) (w 0x49c0b444c385fa 0xdf433b44cd820e 0x229c10187d68a37 0x8ec1dc88a88ac3)) (q (w 0xb9e17389e88773 0x228a2b1c50d0aa9 0x1cac12c45659d62 0x263445742598aea) (w 0x16be66180388ae3 0x7fc3d0895d0ee9 0x19ac41f45bb83f6 0x16ec3ce872d071a))) (q (q (w 0x7ec3e1438d839a 0x2743e245bb8f3e 0x302c1c6813d03c2 0xa240be85ba871b) (w 0xa26287857e82fb 0x16ee3f281e91169 0x21fc2e3c17516c9 0x17463df87e31012)) (q (w 0x2cc22eec249178d 0x184627884f30946 0x1e82311c18f1379 0x52c44b463b8bc2) (w 0x9242d6414b9112 0x11c49042498862 0x19163188930808f 0x702330c29109a9))))) (q (q (q (q (w 0x1a84456468782ae 0x7fc3bc46b38f9a 0x159447146bd8f86 0x247c0fb88088acb) (w 0x21cc0fb87ec8da7 0x1c3622486108dc7 0x13c235ec7770d79 0x18d44a245278a4e)) (q (w 0x18b443f47218c62 0x1ca6390887d0e4f 0x1cd65e08d47101d 0xdc464d8139042d) (w 0xd9e1b388088e93 0xdc41b9831514d9 0x36a23b1c24717fe 0xd46b1476b84c6))) (q (q (w 0x1cfe224873e8edf 0x222444a86a10f95 0x274c5c646a1911a 0x7444af8d9c8ee7) (w 0x1dde04381d48eeb 0x19923bdc02b0cd1 0xd6453647898782 0x19344a3435986ba)) (q (w 0x1ee603681c28f5f 0x77407d805d0e1d 0x152439a47e983c2 0x1bfa39ac8d5125a) (w 0x2d323fdc5010a0a 0x16ba406c99312aa 0x379a2d7c37305a6 0x2262407c039048e)))) (q (q (q (w 0x20ae48788218cb2 0xf8a418c7af1485 0x16be1f28dc10b5e 0x1cea41bcbc10b01) (w 0x2c43f4473b80ba 0x21f409f8a2715d2 0x17ea41fce710e42 0x352c2e5c5a70b96)) (q (w 0xdbc41f826b04c6 0x1c8443e8e71027e 0x143c293857a907f 0x217c6148a208a4f) (w 0x1bc4588237048e 0x39c4390887d027e 0x213663586dc9083 0xdbc1a0883f072d))) (q (q (w 0x149c4208371109a 0x21f4738806f027e 0x62c64e483f8e42 0x7840ee87970fc2) (w 0x1ef441f820503f6 0x4fc03788b10a4e 0x20fe738872110fa 0x2ad41a085b9189d)) (q (w 0x35f429383710b96 0xb7c49f8039048e 0x1bc458892d05d6 0x39c4390887d027e) (w 0x180449f452785a6 0x13d417085a10b97 0x34ac42687e910be 0xb4c293879710ba)))))))) (q (q (q (q (q (q (w 0x21f409f806f1162 0x290a293ce710e42 0x210636e8d111816 0x2463582470d8d) (w 0xb5c0d286688d8f 0x77402e86c70e1e 0x210409f846703c2 0x1bc4588527107e)) (q (w 0x149e390887d1ce2 0x2ad46a7824f0479 0x19e41b783710d7e 0xb0415f8053046e) (w 0x45c352896d03a6 0x1b943748113022a 0x7cc04282df07ce 0x2c3428c8588849f))) (q (q (w 0xdc455a8d4f04c6 0x292228cc24717fe 0xb4c51e866980fe 0x4e43878ce1051a) (w 0x91c28c81130282 0x1ef41c1824f0072 0x251441c88d3125a 0x39c403788b103e6)) (q (w 0x149c403872110fa 0x192455a81d6849f 0xe44a38cc3048e 0xf9c52c8b4d05a6) (w 0x7cc46a86a50dd2 0xe0c44c8527100e 0x21f403788b10f7a 0x37e235fc9450e42)))) (q (q (q (w 0x3c57483970172 0x2ca407e83410012 0x1b1e1238bff06e2 0x25b44cf86551271) (w 0x374c52c890f0dd2 0x1b1c42f808505be 0x2264293880703e6 0x1bc45887bd0706)) (q (w 0x2514390887d1ce2 0x2a8a363ce7b0d7e 0x23b403f890f08ae 0x1ddc0ea895f0e1e) (w 0x226408981410272 0x7cc12786bf0d8e 0x39c403788b11cf6 0x149c403872110fa))) (q (q (w 0x39c2127ce710512 0xb842e546bf8512 0x23b404a8a5b05a6 0x201c0f7842b0b42) (w 0x1bc45883830a4e 0x217c11b89451ce2 0x172e390887d048e 0x1ba43ae86db0541)) (q (w 0x251c0608ad5001e 0x179c3f080d112fa 0x1d8423b846f0bd6 0xb4c170893f0bfe) (w 0xe0c293880703de 0x92c4a2806f1162 0x1c8443e824710be 0x24b412788d5155e))))) (q (q (q (q (w 0x172c279850d0b62 0x30635f8e710f7a 0x1fc04a8a2711d9 0x7bc0608a5b0543) (w 0x1ef41c18527100e 0x39c403788b10d7e 0x91c42f8237128a 0x23b2060c72110fa)) (q (w 0x11de03f8095090e 0x16c406a80550e01 0xb4c170893f1c0a 0x4e4387847714b6) (w 0x90c42f85cb0182 0x93c11b82470496 0xe0c293880703de 0x1bc45886bf0f7a))) (q (q (w 0x2514390887d1ce2 0xf8c56a88308183 0x5cc41544778fc2 0x1ba435281d317ca) (w 0x201c0f787e108ee 0x1bc45883830a4e 0x16c64a2872110fa 0x39c42d887350af9)) (q (w 0x1fc2d8c6bf0f7a 0xb5c19087488b97 0x162437c829109aa 0xbf41778d1d1b52) (w 0xe471a8a3d059e 0x3042e585b10542 0x119c390887d11aa 0x93c29388071ce2)))) (q (q (q (w 0xc417088b08183 0x30448e872110fa 0x840708120849f 0xb5e0ea82c103a6) (w 0x1a2a293c07f144d 0x25423e82d708ca 0x1c0c20e842b11da 0x1ba427986a512da)) (q (w 0x190c3de83e70266 0x234c49589450a0e 0x7dc23388ff09ee 0x1c8443e80311162) (w 0xc6060891d100e 0x22c203bc5ef00ed 0xb5e390887d00de 0x11960a081390e1d))) (q (q (w 0x16c617882ef195d 0x29222e5c26314e5 0x201c17687bd0706 0x2ffc6be81130266) (w 0xb5c1ee80c1123a 0x28f403f89451ce2 0x21f412382cb05a6 0xbb452445e78e42)) (q (w 0x44c09f8133100e 0x30448e872110fa 0x36a2345c2d707ba 0xdc413183410b62) (w 0xb4c2f383730d16 0x247451e82cb00fe 0x21f41238e710182 0xa8c3b545b18e42)))))) (q (q (w 0x7242af89468bcf 0x211452183b70d7f 0x16241ce80f101f2 0xa9c15288991652) (w 0x23544968283050e 0xc542d8827105ae 0x1c8443e824706e2 0x12542fe893e854b)) (q (w 0x28e42e6842b11da 0x36a4586826b0b12 0x247437486db054a 0xd042f38e710182) (w 0x21f4123836f06e2 0x152c5b10e42 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4036862325767564787850139144829966806031745038),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,50180385215554181418736295569766285346),(19,1094496220117393614),(20,109412682498185),(24,599210735790257346260511359023),(28,1425454),(29,9298212957725321977899),(32,7969898747490334834823),(35,9298240005718076661856),(38,124257096310953),(39,1090003066387357903),(40,20771479611373918284407259527203119136),(53,878307482668359705),(55,1581239),(57,5801308950768048777592174132060182),(59,8892321548159524642955),(73,968376736571383955),(91,7637843854910089724038),(93,309517351981630540618521763869),(94,927837191354318991),(95,1026919683100868776),(96,16242188402),(109,117660630597718),(110,8855446074956612452486),(115,52174511276858908223245567086349860904),(116,8966104026902922125513),(118,66498742214450520209424524),(122,309517351501898090115840081937),(126,8929174493463661822102),(127,309517351981630540618521722909),(128,8117553796212875042955),(129,576947766159740945808932405431),(130,19647258425742143007178777),(134,1085468127255666827),(136,8966135552649733808306),(165,1080987069697179706),(166,7708172398803540427430645098569757),(167,869287646546985096),(169,1135030266232520905),(187,927843787484307514),(190,864778000343957537),(191,117570471193471488694116358),(194,8634085138375918829601),(195,87421510361134),(201,58035339135439730027274273),(203,47153494035810483368894497),(205,8929192507862171246749),(207,8080642278820653785222),(211,981886983952629915),(212,64080595611984007657504902),(216,264943047090355745753244368913),(231,1008925627301560472),(235,8633913992795529773222),(236,716157013416091783),(263,8043483061248158343201),(264,1008919578711826490),(265,23757471843),(266,873790146729820294),(267,873792345753075846),(268,873796743799586950),(269,124804368777350),(270,299613830707999702000601530415),(271,155186539079191546771280519075977541050402),(272,14905419600110310195234),(273,873791246241448070),(274,873793445264703622),(275,873797843311214726),(276,14508844018487257410519054),(282,107214464712872),(284,8634085111984552419361),(285,1008889889078911009),(286,1324087979945549830),(287,1085468127255675049),(292,124259243778183),(294,1017922379652120710),(295,1089933789570146351),(296,5821333838919109726230351664373774),(300,30409133005208674505372812331022811162),(302,1053944579802652841),(303,118207567044691),(304,106114617516185),(310,8043492070646436339745),(311,70124486732194071539032209),(314,2170465435547780508135207559380998),(316,8265123235304366096417),(320,10994736881380184383498),(324,15101255833),(325,15705055338),(329,1053944579064430763),(330,1053944578930204810),(331,1053944579064422538),(332,27808651527886044909617183),(334,981871590654828571),(335,25942769225122153478127861994331950864809295323162),(336,8929192468270624792591),(338,1445788533038170226),(340,95664692748331),(342,792728652710289544),(346,2312459641490674747247342876098591),(349,1059696320886729280101571313679),(355,100067437764751),(363,16241279040),(365,16242311280),(366,990898032504709268),(369,986407080079843475),(371,131955221250145),(374,864778000075071521),(384,131956429209679),(390,7084382987553988771984),(392,7084198295981418356761),(395,1080987070502649946),(396,7121222421509420777611),(397,11585073225236054728730),(398,11289920813158069854226),(403,8965959893569615552647),(405,837769598330101906),(406,118211392823435),(409,58034896418080613427060769),(410,309519165923766794971609792538),(412,6715331001493094449206),(413,114859759342597481028821024),(415,7084387477404552478753),(417,842270998262923325),(418,1715904447336759322),(419,134702658117778),(422,73450656243293413999018188),(426,37781330205429361757511722),(427,8929061869933241573437),(428,19647258443769185967489047),(429,109420847483397865002721327),(431,968376736504135827),(432,72541415948638605697663088),(433,7637740263871517638790),(434,986406529786888339),(435,623989486508630527713980334112),(438,40380168687602660638472565512914387094),(442,777458686794466667999950790679),(443,8855491084563197567006),(444,864791194214334521),(451,58035339139943329654644769),(453,6752197464743073595478),(454,64986662602727998372716577),(466,864776900026572833),(467,19647258394225192691089440),(468,968374535870193809),(469,842269348727054478),(476,1008911879848984609),(481,2515266397298923014271456770277404),(482,6789108968389319221384),(483,1008911880251736097),(488,63475689917244338323857497),(500,8043645193034236928064),(502,87421711728779),(515,2434171432993476226266909538533430),(520,15033966688),(527,896306371543924372040243961903),(528,8634089656273358938264),(537,1017931177355690118),(541,133606837706953),(542,896308694488260742),(543,8412683683695116361863),(545,1855536378965327904),(546,7969898772231695442056),(550,36272091640008665855344691),(552,71032804631086303169601739),(557,113263389532298),(558,1053955576194228362),(559,1053962174002225356),(560,1053962173398212746),(561,27808651491859996669722653),(562,8929192506210756149362),(563,1982551),(564,307042076882487431396084695084),(565,8265069192108837552161),(571,96722994495926227794591776),(580,932356186829086859),(596,12470512451469814947858),(599,118211795427475),(603,981902380739747986),(604,1089988771796639890),(605,1089990970819895442),(606,1089990970954113170),(609,1085463728604979342),(610,864774697848676383),(611,1080963971429089297),(614,7969961800084342595720),(617,120408805466259),(618,1022435325195247754),(619,37782879758955350617096239),(620,58034269170230913495998497),(621,73752592532275843088703636),(624,29319845736439718850330655),(629,130872714015405558066536474),(636,7932924206644854997131),(638,123159664853081),(649,8412728726838417309849),(652,599231894870234084965979717782),(653,960678044181140015910979174434),(659,14430101519),(675,16980386011),(677,9335079443522806939842),(678,8412710713539151020189),(679,3481963),(682,9335079445721964413122),(683,842260551895662712),(687,9335079443521531822237),(688,8043645193034236903457),(689,76472970819354333613318338),(690,8265069192108703334433),(691,932353984919879819),(695,86446239585456102966550550),(696,8855301932278463569979),(697,113259362279521),(700,123709823836313),(706,1058442130840871051),(708,16242262243),(710,13892935819),(711,36271648728982117673140258),(712,37783396411922745173434400),(713,118761685377159),(716,37783396411922195417620512),(717,80273610948675),(719,29231426707906249435325580566021436396928479019040),(722,131956563714246),(727,96721223730091791860858912),(728,133052652404850),(729,7627077364375599745621268613234728),(730,2398346971400487747601),(731,11584848044703789326362),(733,9298023790048297885727),(737,8412584596254762442891),(739,10551947467966604615705),(740,132504104575133),(741,8929061901823307538601),(744,86444911428943329501315163),(745,1031429878388105249),(748,1135026960918650973),(749,8265123232005697019962),(750,96768768483463),(751,11585361481450796834863),(752,87421711687819),(753,86441553765684210439553055),(755,8929057396574412693618),(760,1135039063399415980),(761,15704965226),(764,225322920576877649162462814225),(770,4612203982417885093917),(773,70729798237272470224715911),(776,534855082268526168386226962446),(783,10604142622),(785,968376734893449369),(787,1080969473349263407),(788,7600743148397011410975),(789,138554908508340),(796,1819520227806462006),(797,48060594291948071934803992),(798,932341339932188702),(800,13577348635934797013040),(802,1876023),(815,8929206034605582499975),(816,71032767692543465094471831),(820,43221496380180544797007894),(821,87421510361227),(823,14351864145614343323654),(824,8265127720761850642528),(825,14499438098204019736582),(826,15167774855),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,96218408640561),(832,3481969),(833,14497276099),(834,3547451),(835,56826339524344657906688140),(836,824246153117778006),(837,73147944866742979831136270),(839,58639986625279972223303814),(840,3318039),(841,2351385),(842,3449113),(843,37783101309053012942479389),(845,3318043),(847,3416349),(848,38884340952089902338576044580126580750),(849,10588994101595125514272),(850,3383583),(854,118761685901462),(855,3547423),(856,14499591230488700059682),(857,38883813485617791311710777597212483598),(858,11585037196439035723823),(859,3187043),(860,96217939001483),(861,3186983),(862,711654512695713825),(863,329431218234310601025807683993712618078322),(864,3350823),(865,3186987),(866,34154552733070276633559054),(869,3481903),(870,7969961827574884679814),(871,3547439),(872,3186995),(873,1008893186003181601),(875,12885614656),(877,3383611),(878,968374535870103697),(879,1089995367121346729),(881,8264961087019841667105),(882,2398328957001978265617),(883,711649014735487006),(889,3547457),(890,7932924206095099117702),(891,16980385949),(892,1058448728514674830),(893,120407194738827),(894,14942313105852063088706),(895,15052993570294320398402),(897,3383631),(899,3481935),(901,3187027),(902,534855082268593722931198681102),(903,1089951383434608754),(905,2810177),(907,2842945),(908,264946977058585738679398121486),(910,3514715),(912,1982519),(915,12214755382),(916,1982646),(917,3514721),(918,702641815480746012),(920,80273610948728),(921,1053922586415644778),(925,7158165463546727719055),(926,2974017),(927,267427390608980068933149515790),(928,8302012232500166361208),(931,9298240007368015487118),(932,532372856547274895651708911754),(933,11806461196059701379097),(934,26296350451642499535708185),(935,1135030266030686301),(936,32342381650910976496189482),(938,3383667),(939,119310837670039),(940,1053963823471059151),(941,11585118278274758623261),(942,968382784086392978),(943,3449209),(945,453138950417373309717425946650),(946,11806208973589243494429),(948,3416445),(951,109413756493959),(953,11621863147636018077725),(954,86445058993852977741291542),(957,1089990971020664967),(958,923349533773119624),(964,14020088509750529499165),(968,113810125070475),(976,684627416971264024),(977,118211594346631),(983,133053457334386),(988,8117274542246028517515),(994,702645114417717281),(995,37783211944482009621430304),(1012,8929174478618039992434),(1013,37783396411922745173442592),(1021,123314123386405014953541657),(1030,309512515282083774287235506190),(1031,8634008573885799317550),(1033,819735405792378934),(1035,837749804301860922),(1036,864771402066083904),(1037,101167351906343),(1038,23879015370781403396653070),(1040,133055604736058),(1041,118208171483271),(1042,14315123807345938333762),(1044,981864992377716826),(1045,133048558108730),(1046,1008886590141939808),(1047,94907429095759373452927002),(1049,10671472667),(1051,8412728726288393060509),(1053,9335137988668561154249),(1057,1135006073687965820),(1058,15168250022),(1059,29319808829428677921341469),(1063,123159866687693),(1064,14362476560),(1066,138554640253129),(1067,72846340947973834312057026),(1068,100615985512595),(1070,100615985438855),(1072,113810125037703),(1073,8855455075558797426822),(1093,133053189185687),(1126,113813010899079),(1135,968361341193633816),(1145,824246153117777944),(1189,8855279415932480438384),(1191,107214665932886),(1192,123159127720049),(1194,2629919),(1196,44131105699797613446176793),(1197,560806112327559904653583697038207839625245),(1198,102815008694411),(1199,10551947470165694996502),(1200,708167595791306944670606041110),(1201,1292568830941724704),(1202,118761685901447),(1203,8264979067335235330075),(1204,133606435135689),(1205,8412692696941886718105),(1206,3383599),(1207,1090003058870198351),(1208,100616723611694),(1210,1085489020795371696),(1211,87421711753363),(1212,539769061058762446553242501160),(1214,14430101706),(1215,1080989270062727366),(1216,13892804747),(1217,118211392708743),(1218,123154966970481),(1219,11806425149669892284448),(1220,8855419025868775497821),(1221,1292559484488859662),(1223,792347517355601883927392223264),(1224,8412683683694915035271),(1225,10551947470165694996494),(1226,86441775180659589822799886),(1227,13355924648406880313355),(1229,1491031),(1230,1753270),(1231,11142315338119512449038),(1232,1008911880251637793),(1233,282280554095039643588122443794),(1234,968374535870169230),(1235,851282596369686674),(1236,1008893188151312417),(1238,123709421101208),(1239,1445688469694529562),(1240,106114684649625),(1241,127558516924591),(1242,19647258394216945615552526),(1243,15101141145),(1244,86446239720617418101612558),(1245,118208171548814),(1246,118208171557017),(1248,113811198828698),(1249,963850593868234838),(1250,13577348638134156230704),(1251,6752269523437428572296),(1252,139103254167648),(1253,132504104665257),(1255,3383643),(1257,2842939),(1258,3416379),(1259,6862891440529069260833),(1261,1134987379708313724),(1262,6862904954082770862138),(1263,118209849516191),(1264,9298028310144627409052),(1265,1139536065151385753),(1266,1135007172124975163),(1267,16913186940),(1268,13825917006),(1269,7121267458605139001480),(1270,16107069552),(1271,106114617548957),(1272,100617260753046),(1273,3514655),(1275,36269877760486248263516184),(1276,15034138720),(1277,113810125045899),(1278,113812004135051),(1279,1008893188419747873),(1280,932341891634380959),(1281,14362820666),(1282,14362591262),(1283,123709622239385),(1284,12215107614),(1285,102815008759955),(1286,29319845722916825407553568),(1288,7932924192900087103622),(1289,1080988167665213608),(1290,788217356300238987),(1291,14430003350),(1292,16241918016),(1293,12886392896),(1294,15033876576),(1295,133055269830720),(1296,19647258394225192422604814),(1297,120410952949907),(1298,3416411),(1299,14430101646),(1300,2744607),(1301,5801363422547628973613459480379424),(1302,139104395731117),(1303,1876182),(1304,121508719665298),(1305,8412728724089839616198),(1308,127556637876399),(1309,1292583126337929242),(1310,100617059385486),(1311,113811735830667),(1312,1134992872366907451),(1313,8929061886975671803965),(1314,1597606),(1315,132502896615590),(1316,19647110820264355939139598),(1317,124258706972807),(1318,121508115734677),(1320,14508844000472858901004302),(1321,3383659),(1322,13892771975),(1324,11806208971939372072977),(1325,19647110820272602746191886),(1326,105565532897453),(1327,1695939),(1328,37783211921949166198521888),(1333,5111761502069282085085689812615227),(1335,1080988167665156142),(1336,16616688737389691836617105506075492358),(1338,11142315338119445266446),(1339,55617118538808251510825103),(1340,12765583798204147130397),(1341,19647258394225192691040270),(1342,8633913992245169733770),(1343,2434178864865468816020628893401122),(1344,32340979549718945017839630),(1345,12765561280206010277919),(1347,1053944579064004651),(1348,4612208486017445355549),(1349,8634085138376321482785),(1350,113810125013127),(1353,32644945066126123295170586),(1354,96768164479022),(1355,3416427),(1356,1080959577744744497),(1357,106115489980561),(1359,1013428127551529110),(1360,1080969468987310097),(1361,118211393175694),(1362,68917073748282960992985282),(1363,7084252354570109820987),(1364,8412710712439907877058),(1365,113813010899103),(1366,864770300876283968),(1367,8412728726839155589314),(1369,16174129201),(1370,105565532823704),(1371,9297807599670978142223),(1372,8412728729038447247554),(1373,123617277192009961460531234),(1374,113812541137055),(1375,12953493680),(1376,12953518253),(1380,118761685508231),(1381,67705712670180088998838368),(1382,13892698187),(1384,309504657042854804172140847118),(1385,1292566082363932698),(1386,11806479192865420607517),(1387,13356005721448725102666),(1389,11584825526706189361181),(1391,113811735699591),(1396,118211594543254),(1397,12765709902292852490266),(1398,777502515631768517173306130479),(1400,716157013214765195),(1401,711654509138894875),(1402,132506319249577),(1404,139101174431901),(1405,6789090952341408063623),(1406,1843413),(1407,932332544376094859),(1408,1085463728873529489),(1409,4612172457219889520669),(1411,990879339733221515),(1412,824256049930616982),(1415,1089990971155439762),(1416,94904624852840169098043423),(1417,12765561280205473407007),(1418,67707778953249512037597367),(1419,113812742332551),(1420,118761685926095),(1421,1418702609883824188),(1422,10551893412126692425745),(1423,1022417731398590602),(1425,104576695564619044209549341),(1426,100615985504398),(1427,1441249191900184608),(1428,8929061901822569136274),(1429,113810125013137),(1430,1089973376687267975),(1433,940939013525403965817992208413),(1434,19647258430245742634549270),(1435,7121294491748782022776),(1436,7158129430351393734795),(1441,118761685704839),(1442,12765709898993713274909),(1443,106115490046105),(1444,118211594076231),(1445,118211594018951),(1446,11806479192865622130720),(1448,972895731106177177),(1449,132506319511753),(1450,132504104698001),(1451,11806479192865622065184),(1452,68916704736828746720600217),(1453,842273746773524627),(1454,7969817691493336531089),(1455,15101263965),(1456,124259243843719),(1457,309514329630174497402702397472),(1461,129206509478086),(1462,113810125045905),(1463,127558517186767),(1464,8855148809893817745441),(1465,1288112508703596558),(1466,19647258389718843613388814),(1467,1597555),(1470,1026942225639629000),(1471,15975290227836303171606),(1472,129206509232267),(1473,1094493471136735379),(1475,118211392790675),(1477,1094492920843780243),(1478,12765561280206010277917),(1479,116009685147786),(1480,124256626532487),(1481,927841585306451985),(1482,819734304602726454),(1483,13893165238),(1484,1080977172481187894),(1485,1013428126947156118),(1487,1008919578443644982),(1488,1080963972637048849),(1489,1080987069697146934),(1491,100065759207481),(1493,873792346357121158),(1495,4516311994377647635237340834997019526157156358),(1496,309517654212968340240143351840),(1498,123615100291544634567647238),(1499,11806479192865420779552),(1500,11806479223652350337056),(1501,117269494144196338226946082),(1502,37781330205425513064038426),(1503,122407096840658888262115334),(1504,8412728729037172129949),(1505,122105197422654854925770786),(1506,819754099772031030),(1508,1085463729074946190),(1509,981904030141407378),(1510,120958493655094),(1511,6899902026121131114550),(1512,106114684625049),(1513,106114214731921),(1514,106115020071065),(1515,106114483200145),(1516,1026944423119003801),(1518,7121294492848293650486),(1519,990895282651816076),(1521,869296444452053046),(1522,10551947455322220896270),(1523,12987070831177367224352),(1524,968387732895309959),(1525,7969961822627082592394),(1527,1026944424797028505),(1528,837768498281513018),(1529,19647258443765338347929626),(1531,873796744135131270),(1532,117661569777777),(1533,8633913992245169840270),(1535,101167352111254),(1536,7158124910807975280774),(1537,1008926719497068587),(1538,11806208973588706598929),(1541,118210050646163),(1542,119310904795302),(1543,48060409819999336426815512),(1544,124259244040358),(1546,8412683688093364576450),(1547,8338896709048270700678),(1548,73146875099735434166681735),(1550,15369691343),(1552,101167352119471),(1553,1630414672719790122),(1554,101167352119342),(1557,13892837511),(1558,87421711663243),(1559,1080977173152276544),(1563,932325396946477086),(1564,1080987069696950302),(1565,125907906732129),(1566,102815008792726),(1572,8264843959342521901081),(1573,96217938968711),(1574,96217938993287),(1575,8412526042313250930856),(1576,837748702038319162),(1580,864790096045736000),(1582,72844938756707060769087634),(1583,1008919579114733632),(1585,927847086019059776),(1588,995415378779332754),(1589,100616455315603),(1590,6862977020473640075402),(1591,131949449043985),(1593,1135030815786868892),(1594,8264857502583775559738),(1605,9335137971074227364009),(1606,932341341542989959),(1607,118208171581587),(1608,1026944424528675010),(1609,1026944424528593053),(1610,788217355763310608),(1611,131956429406352),(1612,7932924197847889428614),(1613,968374537145409671),(1614,7932924197847889485967),(1616,968383331963191431),(1620,79172891058255),(1626,118759470399542),(1629,851283146326794409),(1630,1080987069696835680),(1633,873799495061995695),(1634,716156463526002742),(1636,7969898747490334834833),(1637,133053122068510),(1638,12765628834750780792858),(1639,131957033476281),(1641,9298140884736309698590),(1642,4787193425973100968219012987330700),(1644,9298212923638247186507),(1647,6752183951195412414550),(1648,96768768655499),(1651,7121294485151041167390),(1652,118211392954507),(1653,1026944423790395545),(1655,129203220455454),(1658,8892199938323725557814),(1659,7121262966551994310710),(1660,15101288605),(1661,8412728729036769173657),(1662,87421443252359),(1665,1135020365459718241),(1666,8892384588107202551974),(1668,4929100957977402469016370397888576),(1671,101167351849095),(1672,100615985537171),(1673,1094475325906346131),(1674,601696894284332867983982583872),(1677,7084252339176946802713),(1678,131956563312806),(1680,1026944424662884552),(1681,101167351980179),(1683,100615985512601),(1684,58639654547857848767987850),(1685,96217938968721),(1687,101167352135855),(1688,4624869764775942602002249773301894),(1690,98967590600824),(1692,12765628834200420999194),(1693,13355924648408021327914),(1694,139104395591853),(1696,1058442681200779430),(1698,8892389116999019921579),(1699,68917073748281861346967709),(1702,124806650757288),(1703,8412557571359201657000),(1705,981870489063325789),(1706,702640714290946076),(1707,819723859510845494),(1708,1012654900665982928595003260938),(1709,1085463728873414798),(1714,16242204859),(1715,8412710711340798935190),(1716,824254950486007947),(1717,7932924197298468274200),(1720,8412557571909225906326),(1721,16174678185),(1722,16174817449),(1724,133601266843678),(1725,86869069873182),(1726,968375087236767903),(1729,19647258430254539801411598),(1731,1053941280395296874),(1734,981870484633411611),(1735,86446239585456102966550542),(1736,1974501),(1738,264946977058585753522872246294),(1739,8633913996085943459883),(1740,1008905284121591904),(1744,225322920576877649162462814222),(1748,1089970077414260850),(1749,1630414672786972714),(1750,12483190842),(1751,15033327712),(1754,14630674522),(1755,240187872860692005465337618449),(1757,12322780866295170981919),(1760,11806425149670160719904),(1761,23878056036510077672480790),(1762,5111721883152100232445456947511441),(1764,106115489964177),(1766,14631485530),(1771,122408351372412926619615298),(1773,1089984369185931361),(1774,64683398121143515860746326),(1775,123315045737123898500644930),(1776,932347937874485393),(1777,6936682921528617214091),(1778,1414224295198343194),(1780,96217939001489),(1785,131953610063959),(1786,68917073716744015410020380),(1787,963817603619627039),(1789,788225053955334286),(1790,716158662683549838),(1794,16174882992),(1797,86742825904327642453377050),(1802,14020088509750865256508),(1803,139104396075184),(1804,76473450488747293545136322),(1807,10551893420373096783894),(1808,8966176083396844109958),(1809,264946977058585754074440089626),(1812,63145348290970494991996903881989120026),(1814,113813010768017),(1817,103916131229862),(1818,824254950418817166),(1820,1094499516303065238),(1822,80273610948723),(1824,8892357563211104788625),(1825,136128068075627420567365118791552516448262),(1826,13087719598),(1827,23878683284360327426474001),(1829,104576695564622343550132250),(1830,9298140900131283918875),(1831,9298140877039728304144),(1832,9298239962829606625341),(1833,8855419025868774957083),(1835,123314123386407213708361757),(1836,12215091228),(1837,309517351944682983435171766286),(1840,8043708243427744768027),(1842,14362574876),(1844,15704342615),(1845,6491118844266153468700924303376398),(1846,76167713706561583562072155),(1847,779209056929824904),(1848,1982678),(1850,117659825176744),(1852,9664618512),(1855,6863008500583537827867),(1856,8117490716677812420753),(1857,37782510941182860168790047),(1858,6789217056979600720008),(1859,264946673867810079443064709137),(1862,14631223386),(1863,118477903405421912725274630),(1864,37783396411922195417628704),(1866,166029410197518),(1867,1094492919233421465),(1869,123315045737123898500702274),(1871,122108185952827929656680482),(1874,15771877406),(1878,716158662482206859),(1881,9298212975316300472413),(1885,117660630065216),(1888,1026919682966642856),(1890,10551803340134145040398),(1892,113812742217867),(1893,8892353066758370107560),(1894,1053944575439527979),(1895,106115288629401),(1897,777502515631912647754544775215),(1902,8855491099955487432747),(1904,16912924796),(1905,7600896314764337471503),(1911,12483739706),(1915,711652310518341665),(1916,8892384605702006104240),(1917,16107044919),(1918,16107618416),(1920,981883686357368922),(1921,83568722436119),(1923,711654513232846881),(1924,16107880560),(1929,14362984526),(1932,837753100084912186),(1933,106393072869272050417238048),(1934,7895891089862395871265),(1935,810742502202146832),(1936,139101174341777),(1938,1134992876058189917),(1942,16242032718),(1962,1794135),(1966,1531991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b44a38c8b12dd 0x28e444c842b169a 0x24b41c7826b0a32 0x39c41ee80c1123a) (w 0x91c1b78373054a 0xe7616b872110fa 0x3c407c88450d7d 0x2ca45218589169a)) (q (w 0xa0c14382a71132 0xf8c1d7839d1b52 0xb5c46a892d054a 0xdc41a083730b62) (w 0x1c8443e824706de 0x201c051879681e3 0xb3c07881f70416 0xdbc1b883410bce))) (q (q (w 0x91c16b80c1123a 0x3c62d8872110fa 0x23b404382fd0f2d 0x2a8c1c18a491426) (w 0xbb42e5858905a6 0x338403388070f7a 0x4cc02f828d0522 0x3c40898465027e)) (q (w 0x39c44a282470b62 0x30448e872110fa 0x752078c2d707ba 0x512152c0851316) (w 0x1ef2153c007001e 0x7dc10488070256 0x30448e872110fa 0x192c487439d85ae)))) (q (q (q (w 0x21f444588068a33 0x94c15e45b18e42 0x173623388fe8b97 0x247428285010061) (w 0x1416078885f0182 0x16c407882a110bd 0x26c51345e78b9a 0x1c8443e85cd08ca)) (q (w 0x141c280840688cb 0x54419e8bc2880f 0x18e41c1874b0d16 0x3c442f82d71072) (w 0x101c37486a90d2a 0x754352848f0916 0xe742f385b10226 0x4cc3de846511da))) (q (q (w 0x24742e684dd10fa 0x24ac46987210182 0x14bc28c8946867b 0xcf437e8dd70a03) (w 0x123c24584070aea 0x234c495846511da 0x1ef426e80c1123a 0x1c8443e85cd0266)) (q (w 0x179c0ea86a50e46 0xcf62d8839d0226 0x127c6eb85010dfd 0x4cc3de85050aea) (w 0x2474390887d11a6 0x88433e81cd0182 0x1b945288253066e 0xb7c152829b1072))))) (q (q (q (q (w 0x1c8c49582d70b6a 0x1e5c04281d50d4a 0x44c078885f067a 0x126c73885b1073a) (w 0x30448e833d0f2e 0x841298a70867b 0xb0415f80e100a6 0x1abc36781d503a6)) (q (w 0x289c47f439d866e 0x24ac33b866f023a 0xaf2203c83911a6 0x1c8443e829b1036) (w 0xa6e19e80f110be 0xf9c15ec3811289 0xd0a1c0c2d70de6 0xdcc16183e304e2))) (q (q (w 0xc945ad836b046e 0x26c0e9870f02e2 0x217c16b807f0142 0x1c8443e833d01e2) (w 0x11965138e708687 0x217c16f87970686 0x39c21a1c2d701e2 0x2654387890f06ca)) (q (w 0x119403f80a10136 0x30448e83431132 0x217c16f8797067a 0x22621a1c2d701e2) (w 0xb5c1d883bd0f5e 0x14c11e82c28937 0x38436780950cf2 0x127e35d86af1c3e)))) (q (q (q (w 0x14bc30881630205 0x243c25d8dc50892 0x11dc32c864d0c02 0xa0444c83ad064a) (w 0x1ef416182710736 0x47c08b802111fe 0x1b0c25f849f0002 0x126c5e18bbb0dfa)) (q (w 0x234c49583e3075e 0xcf4390887d1072 0x122c24780951bb6 0xb6416980c1123a) (w 0x1b3c0b882d705aa 0x3c442f86af1c3e 0x377c3f5410391da 0x17fc7028e18823f))) (q (q (w 0x2354496811f128e 0x30448e88d31256 0x45c5d7428185ae 0x1b6425f8281070a) (w 0x2f0c33e86b10dfa 0x21f441c88d31256 0xb64169833d0e42 0x384078885f05aa)) (q (w 0xa0616b83df06e6 0x40c140837d1289 0xb5c36786af1c3e 0x123c078885f012a) (w 0x30448e88ed0916 0x36a437e8e9e8207 0x17ac20d85b9097e 0x17fc70286010bda)))))) (q (q (q (q (q (w 0x25142cf89470503 0x24b4081872f0aea 0x20e4469892b11aa 0x123c078885f05ae) (w 0x30448e88ed0916 0x24b4140410385a6 0x20e4469892b11aa 0xb4c078885f05ae)) (q (w 0xdf431285b28503 0x377c6eb867d0e72 0x24ac4a28281128e 0x30448e883911a6) (w 0x217c16a82d90bea 0xe6e2ba82d701e2 0x1bb4378875f0e56 0x23b4245848f0206))) (q (q (w 0xe6a081c0c1123a 0x1aa4352875f0e46 0x217c04a810303a6 0x23b4245848f01e2) (w 0xf0a081c0c1123a 0x19f439b8e5706b6 0xcdc32e80c1123a 0xf9c1f2839d0e8a)) (q (w 0x20e4078885f05ae 0xb5a1adc92b11a6 0x35c444c42bd857a 0xdcc15e835b0766) (w 0x21f449683e707ca 0x25419e82d70e42 0x62215ec0f110be 0x1a6437f8e570a5e)))) (q (q (q (w 0x8402980050cf6 0xb0415f899f01c2 0x1a944b68e1f03a6 0x17b449c82bd0dd2) (w 0x20e4469892b0bca 0x217c04a80c1123a 0x19ea002c5d501e2 0xafc070802100a6)) (q (w 0x25b470f81d30582 0x2082029c0950d4a 0x243c02986e916ae 0x144a38ddf0a66) (w 0xb5c41c88d31256 0x122c24780f110be 0x40c060891d11da 0x14cc5ab882a800b))) (q (q (w 0xaf616b80c1123a 0xdac7208321068d 0xafe336864d0bfe 0xebc15f82bd128d) (w 0x24b41f383e506e6 0xcf416b872110fa 0x377c28042bd8a5a 0xaf437480530dfe)) (q (w 0x20e4469892b000a 0x123c078885f1bb6 0x30448e88ed0916 0xe741f340058206) (w 0x15d4506872f0de6 0x23b404a8103000a 0x247441c88d31256 0x3c442f82d70182))))) (q (q (q (q (w 0x5fc5df882a800b 0x101c33b822103a2 0x1fc047808b0702 0xdcc19b839d0536) (w 0x1abc1a18a0d07ce 0x15d439786f30d9e 0x247441c88d31256 0x3c442f82d70182)) (q (w 0xafc4a34053800a 0x243c32f8533016e 0x1ef44b5846f089e 0x25f4215838309e6) (w 0x23544968e71128a 0x30448e872110fa 0x14b4002833d01e2 0xf9c1b9880700a6))) (q (q (w 0x23e16b83e5075e 0x8dc60885cf0b11 0x217c150897d0582 0x1ba44b68e7101e2) (w 0x23e4038005011e 0x14cc4a38e171df1 0x24747388365121e 0x284387833d0182)) (q (w 0xb7c23287970136 0x14029808f05a6 0x201c078885f05ae 0x13dc19e86ac800b) (w 0x14e002846711fe 0x251428184ff0061 0x3c442f80c1123a 0x243c299870c8063)))) (q (q (q (w 0x17a420d89390956 0x247446a892d0bde 0x23e19e84f10182 0x19f46b88357023d) (w 0x24b46d4832f0712 0x21f441c88d31256 0xb5c060891d0e42 0x23c2ff4103867a)) (q (w 0x201c02988ed012a 0xb4c279842710be 0x13dc19e80f10062 0x23e002846711fe) (w 0x90c2dc838f04dd 0x12ac15a890e823f 0x35c449c841b1132 0xe2470b85ff0bd6))) (q (q (w 0x24b40818da9128e 0x14c476880711aa 0x13c428182d505b2 0x13dc19e84f3084e) (w 0x1ef408f846711fe 0x30448e89450a0e 0x3c442f82df0f2e 0x1401882d305ae)) (q (w 0x251a029c72110fa 0xb4c029808f1a7a 0x13c2002c0050062 0xcf47388ac90fd2) (w 0x772018c4f7000a 0x24742cc890f033e 0x2cb419e82d70182 0x2514002872110fa))))))) (q (q (q (q (q (q (w 0x66c3f040539132 0xb5c060891d108e 0x23e44c872110fa 0x23b4247848b0501) (w 0xcf4060891d15d2 0x251c325890f011e 0x1fa4002803100a6 0x1c8443e833d165a)) (q (w 0x1fac4a24031800a 0x30448e83c10a82 0x30f43f0405385ae 0xc4326894700a6) (w 0x16738833d000a 0x7a018c2570b1d 0x8dc52d401f8b96 0x106c3de8c0d0706))) (q (q (w 0x1fc5b5896b0996 0x2ba421586ad0b12 0x1254476804f144e 0x235449689451ce2) (w 0xcf416b80c1123a 0x217c002893f049e 0xe741f2400581e2 0x39aa029c6f307ce)) (q (w 0x1c3a047c6f30d9e 0x3ab4693818b19fa 0x201c3de87e10f2e 0x7dc10482030416) (w 0x247416b833d000a 0x16390887d0182 0x2f22060c1b9019d 0x29340b440f18152)))) (q (q (q (w 0x3c59c41038af6 0x70c0b080d6823f 0x70a0dcc07b0337 0x1472121c06d031a) (w 0xac406b424f8a66 0x3234056821884af 0xa0612385ac84df 0x20620f1c3ab03c5)) (q (w 0x95a14dc13d026e 0x2c69842578556 0x2e9c1bc42a18022 0xaf634188bc8563) (w 0xafe00980170031 0xb060c18a3b1325 0x223216bcb5f0e31 0x412190c56f0eea))) (q (q (w 0xa1c6fd410583de 0xcf60f487d2850f 0xe21a1c4e503a1 0x37dc3fc4347848e) (w 0x33f44ae89c286af 0x26721adc7f91416 0xd6c3d8437980de 0x229406d81fb03d2)) (q (w 0x1a244ce435b86f2 0xde406d866b187a 0x3a021c0c35b0faa 0xe041ab438f8ab6) (w 0xd5a1c0c379114a 0x229406d8381031e 0x63e1ad87d506f2 0x7d43fc8dfd1bb9))))) (q (q (q (q (w 0x3c743c582010faa 0x26721abc18f11ea 0xd5c4e1805d1a4e 0x1f540fa87f912ee) (w 0x23d478e878b0402 0x6d45a34357831e 0x784012899d13d6 0x1fe41ab812903ba)) (q (w 0x3c740fa88a50faa 0x1e2c47a820b0402 0x37d43d84129831e 0xde4452820503fe) (w 0x22f40c7878b0252 0xde406d412991f2 0xfc09789c681b7 0x63e13180d6807f))) (q (q (w 0x1a821abc1070385 0x18dc43c435b8bb6 0x8bc187438191f6 0x26dc2aa422b8456) (w 0xe6e29a8520861f 0x121a163c2c7090d 0x263c453439d814a 0x74434981508757)) (q (w 0x37e25480e501be 0x15f2072c1790735 0x7720a8c57f12ea 0x33140ee439b8672) (w 0xb94174851a8787 0x2df21efc3e507c6 0x101e24284870872 0xb6a21cc1e90ec9)))) (q (q (q (w 0x9b445342db8ca6 0x101e203857e84db 0x1f72227c57d014e 0x3482232c93d0a6e) (w 0x9b41d5446f8a2a 0x11bc2bf43ab911a 0x11de3278e7088df 0x1f8a24dc57f0a1e)) (q (w 0x18bc24fc8b303d2 0x29ea25fc1290953 0x1f8c32983c1150e 0x279c06d862f1166) (w 0x143c50284bf0ca6 0x278c24d8e710072 0x15fc2878bd905a6 0x121422780a500fe))) (q (q (w 0x1bc503444f88de 0x225a227c44f0afe 0x22a2237c90d0306 0x4fc4fc449b898a) (w 0x128c29144bf943a 0x13960538a26898b 0x2aa21c5c12f0715 0x11060b3816b0882)) (q (w 0xb2c05fc2f1017d 0x126a18fc31f047e 0xbb43da87fd03de 0xc7e146831e85db) (w 0x36ea24dccd30ff9 0x245a280ce1f1452 0x125c42845038ba6 0x238c05d87d88a0b)))))) (q (q (q (q (q (w 0x223c48289191242 0x297c45c40bb8e9e 0x5d41a18b448a2b 0x20241a1c9cf0d4a) (w 0x29fa28cc62f0dd2 0x1e2419d82d50992 0x1a743b38039035e 0x23640ba83431986)) (q (w 0x202443f892f107a 0x14dc31786330c6e 0xf9412a82d306e6 0x220a0d7cad50782) (w 0x6bc45943438ca6 0x119a0d7c62f0a32 0x9440e944678c9e 0x10dc01842518306))) (q (q (w 0x3d7444d40318bee 0x2e0469444378c5e 0x1552264c0b5157a 0x15fc2a3857d1076) (w 0x182470a45199b22 0x28943b4839f1506 0x264c0c186a713aa 0x4e427a451b8a66)) (q (w 0xc9a2a3c42b096a 0x18a43fb4327805a 0x2de76480b68adf 0x163e182839307d5) (w 0x1f343f881e70f05 0x14243a041e78d7a 0x47e009811e8b33 0x2faa078c28501e1)))) (q (q (q (w 0x14dc07f42858d06 0x10fe207843e81ff 0x1ca2cfcb711455 0x8d41504073839a) (w 0x2de00380b68543 0x10fa1b6c36d15d1 0x10ac1b6443f8826 0xe0c1800286db)) (q (w 0x772152c2df0549 0x280401c45b18322 0x19d451345b385a6 0x5e43ec45b5982e) (w 0x148c3068d3a8b97 0x2444591893a8b9b 0x202a2e7c9490fc6 0x2243ca45d3956e))) (q (q (w 0x179613d89c88bb7 0x1aca19fc33f111d 0x229c45488a307d2 0x3c1c62487b487d3) (w 0x17a60e2817c8bcf 0x6b40d380570395 0x244c15a889c80af 0x69e478880b127a)) (q (w 0x17ae3d383831135 0x1fdc47081831111 0x17be0c18d388bdb 0x17d66c68ad31b1d) (w 0x17a212dc25b1611 0x1740d645e980ae 0x24f422482c08bef 0x23c44058913113a))))) (q (q (q (q (w 0x2400780b88bfb 0x182666c89128c03 0x22ca306c1c7078d 0x12544f446258da6) (w 0x18e65bf87448c53 0x14a32fc6310f7d 0x25408b81d31c86 0x1cbc1de86af00e6)) (q (w 0x3c642998be70fd6 0x205444288910f4e 0x1de2336c88d1112 0xbae3f8880505d6) (w 0x23c21e2c1270789 0x1c5c59146898a66 0xf0444e468b95aa 0x722349ca410f96))) (q (q (w 0x71202ac0550bee 0x1a24470405780ae 0x2fe17b80be838b 0x1e320e4c26f05a1) (w 0x1ec0e3426f85be 0x26a45ea89fe8d13 0x1a661db8bb08d2b 0x4945fb82910391)) (q (w 0x7265ff8d2f048e 0x31cc7168d210afd 0x134626888568523 0x1f6445481ff0f1d) (w 0x3a6c2ba43a5874a 0x1e7c1c188088d3b 0x1aa609f8d6a8d43 0xf8214fc435053d)))) (q (q (q (w 0x1db437986810c82 0xd1433344358ee2 0x268413d8b74868b 0x18f461b80390ef2) (w 0x20da320c7f100fe 0x1e7c354850f153e 0x190453d86bd040a 0xe43bc827b05be)) (q (w 0x200403f863d186e 0x289c31ec3dd0fea 0x1bc3f88d790a8e 0x18f2320c6530fde) (w 0x151c3f887ef0d26 0x2824401806f0ca6 0x9c5e085550c9e 0x18f640087f51572))) (q (q (w 0x103c28680e908bd 0x3a6513864f0c7a 0x15142a1850d0699 0x200407480271572) (w 0x9a074ca050fea 0x187c4038a050c82 0x2ae403787f10782 0x2f043e185551016)) (q (w 0x332a1a6c8010fea 0x1ca21a6c34d01d2 0xd2c0b44543804e 0x2bcc3e5463d82da) (w 0x5d66c6888d02ea 0x36a11acbd30469 0xed445146418c66 0x9ec47446a98fa6)))))))) (q (q (q (q (q (q (q (w 0x1af631788d88d67 0x21c235fc06108f1 0x18436646c39cfe 0x1b1e4b2897d090e) (w 0x15d22b7c56f1145 0x1c8c1f283e3053e 0x1a9c352869f0dd2 0x278c48f429f876a)) (q (w 0x23640fd82030f7e 0x1944013469f9262 0x247c10587988d9b 0x1b9632980048da7) (w 0x3cc4f846ed8c6a 0x26bc21c46f18652 0x142c2784701876a 0x35d4765470d895a))) (q (q (w 0x1ed410187a88e1f 0x7ec3ec47178f3a 0x1cd658d83a08e43 0x2eaa39bcbc10af9) (w 0x37a45808c4d0246 0x18b445947399a56 0x1d2e3298a188e83 0x71a3afc38918b1)) (q (w 0x3c036810f069e 0x92c71c85ac821f 0x206450f8a55085e 0x2b7c176424b80de) (w 0x60c291434f80de 0xb7c0428052885f 0x1bc56f89a08ec3 0x1efc0f788088ed7)))) (q (q (q (w 0x1dd63298d648edb 0x1dde5a6895512bd 0x2fa23c4c0091831 0x28421689910efa) (w 0x1bc42e8503007a 0x1df61c48e84885b 0xdc08584250a2d 0x2c120803f16ba)) (q (w 0xf1c281877d1cde 0x28401e842d15be 0xde097806f0ed6 0x1f415b8473038d) (w 0x1f6003860a807f 0x1f6a01bc037069d 0xa240be412f83d2 0x4bc4004241878e))) (q (q (w 0x1bc120412f9156 0xd3e2bf83c6856f 0x5941b5442580de 0x1094289847501ae) (w 0x5c22781250652 0x4bc0be83c703ce 0x18b424f436b80de 0x15f41b5800500de)) (q (w 0x1cb21b5c06f078e 0x10b6125842583d2 0x28401e844f01a9 0x1c46754473801a) (w 0x4c04d844f01a6 0xf1c1b58473085a 0x1bc09781e702fa 0x109440c41e7856e))))) (q (q (q (q (w 0x1f0c1ee84a886d7 0x169c1358d1c884b 0x11ce31687e2885b 0x11d62bf85630af9) (w 0x1b6431681170709 0x88435889a30cf2 0x21fa110c0e30662 0x21d41db866f07be)) (q (w 0x36a1c2c8691022 0xe1408e83df944e 0x1b6c43686e9070b 0xe7c03f80870106) (w 0xe6413f822115a2 0x21a44088875076e 0xe12172c2e505d2 0x21b403f80810106))) (q (q (w 0x27cc3748b1d03a6 0xb941d086e10db6 0x482040c3b70732 0x1b54346831d0c66) (w 0x88433c867306fe 0xe7c04180e30662 0x9dc35286db03a6 0xf945de86e904fe)) (q (w 0x204443a83b70102 0x266c1ef408190d2 0x2c740e9886d00fe 0x20e1cc86e90d4a) (w 0xedc041808107c5 0x20e30187288103 0x16fc291865110e1 0x3ac43f863f0cc6)))) (q (q (q (w 0x1b440418005063a 0x9dc19882e90cee 0xe841cf8b5707c6 0x275451287690dd2) (w 0x2040e886a70d4a 0x2061db88751022 0x204705835903a1 0x4dc3984081876e)) (q (w 0x194400240eb827a 0x388a172c6350443 0xba644d893b150e 0x18d41acc64f0009) (w 0x6340c58730870b 0x4f46748c1687bf 0x145e3ab85a4893f 0x9c28b857b0601))) (q (q (w 0x23bc31a8005133a 0x3c6a180c63106a6 0x273c58085178e46 0x27940fe80e505d2) (w 0x15f43238a1d0e9e 0x155c031889b0602 0x30b40ef8e5902e2 0x127c47780270892)) (q (w 0x4f409680eb0f7e 0x18d4002899d03c2 0x24ec1a982e51d1a 0x145a180c631070a) (w 0x273c50e82fb074a 0x33342be811f1602 0x2794477802705d2 0x18c44d8d531546)))))) (q (q (q (q (q (w 0x3ac2ab83df00ca 0x7840b8813d025a 0x24ec1728e8d03be 0x191c7708631070a) (w 0xd4c4ce8635000a 0x127e3238ee0823f 0xd4c31a800515ae 0x354c24f45178892)) (q (w 0x145c3a1871d199a 0xf7c0328aa311de 0x7840b8813d01d6 0x160c08f894103be) (w 0x18d4002899d0602 0x24ec1a982e51d1a 0x1208fc631070a 0x127e31a83018c8e))) (q (q (w 0x2ac0758b8b0e61 0x184c5a545178162 0x18d4002811f0cea 0x28722abc353133a) (w 0x9c24b85a78afa 0x1408f851711de 0xb94318899d0c6a 0x5c40ee45bf86a6)) (q (w 0x11f43828a2515d6 0x1cc425a84f5083a 0x15f404b8a1d01d6 0x1fc2ab85bf0f32) (w 0x145c4778449004e 0x267431a8005023e 0x3a3431883851276 0xd4c24f8ee105ca)))) (q (q (q (w 0x47e318880901d7 0x3b8474681830101 0x141a986470ca2 0x1e6445981f30c6a) (w 0x20640482fd05f6 0x15f21c2c0eb0c62 0x1a544f285179a8e 0x1e6404285f91502)) (q (w 0x60c50d830b0e1e 0x19447708e8d09ae 0x267401c8a870c8e 0x3ac404839906a6) (w 0x24ec169893111b2 0x18c431a80050b0e 0x142c3893b070a 0x2021c2c6310c6a))) (q (q (w 0x142c3893b01d6 0x3a32040c6310c6a 0x15342abca1d1b6e 0x23641a988551782) (w 0x1b244ea8aed1262 0x24ec4048085133e 0x2161cc80eb0c62 0x2142bd86510aad)) (q (w 0x135c50d830b0f32 0x3b840408039150e 0x161c49d8385093e 0xe6431a800506a6) (w 0xb4c07586311012 0xd4c0fa85a68103 0xe163278a86810b 0x2142fc86511d19))))) (q (q (q (q (w 0xd5450d830b0f32 0xd4c3238ee1070a 0x20241cc8635000a 0xe416980eb0c62) (w 0x19442da8026810b 0x20431a8005010a 0x3042042c353133a 0x3b82163c42b058e)) (q (w 0x2c743238e0b076e 0x3a340c182c711de 0x1e64459865103e6 0x20404282fd05f6) (w 0x18d40028353133a 0x20607586311012 0x2872042c3b71c15 0x26742e78aeb1926))) (q (q (w 0x1124770893111b2 0xd4c74686311276 0xd746f282cc858f 0x1a144c9895f00fe) (w 0x193c163871f0d5e 0x60c0408635000a 0x18c440483531d1a 0x98459b42c781d6)) (q (w 0x2afc1f887bf0fc6 0x287431281f103d6 0x18c440483530afa 0x98432382c684c3) (w 0x3ac0408635000a 0x2afc2e48d3484c3 0x35cc54380ff0fc6 0x18d4002864f1276)))) (q (q (q (w 0x23bc74680810732 0xb1e1a98ee10c62 0x287431280851329 0x22cc404818306a6) (w 0x3b84163857d0c62 0x98401c80950c8e 0x3a3431a800511de 0x3ac318880906a6)) (q (w 0x26743278ef884c3 0x2041a98635000a 0x18d4002865104c2 0x1d644b48b7c8103) (w 0x9c21584810d8e 0x24c4040865104c3 0xd4c4ce863111b2 0x257a040c635000a))) (q (q (w 0x4dc57441198232 0x13d2163c6130436 0xb1a185c59d0c26 0xb1e51380b10156) (w 0x24821aac0b5144d 0xf3c00a435d8c8e 0x78c59643858796 0xa04219802f0066)) (q (w 0x2bc53e4557848e 0x4f40f0457b8436 0x169e32987288b3b 0xfca2dfc11f10fd) (w 0x2c42ce45cf84ca 0x17e60c889bc8b3b 0x15f42bf844f12e9 0x182e0de816e889f))))))) (q (q (q (q (q (q (w 0x27c2309c18d0d71 0x91c5ad463f8682 0x19de037874a8ceb 0xb2c5c8826b1a11) (w 0x1a36123806f1842 0x193e037864f1431 0xa5411281251569 0x1bc50c412580de)) (q (w 0x151c36b88a48d2b 0x1a5405980ad1032 0x1f32358c06f1092 0x22d445380551cb6) (w 0x7b432386510d9a 0xd2c1c487a9054e 0xbc432980111c66 0x1fc430080b919c2))) (q (q (w 0xac45187831156 0x1bc68a464780de 0x2fc30a868c8d73 0x9ac32389f10682) (w 0x1ac432788ad1156 0x212412386950d72 0x15dc1f4426b80de 0x7b4366865100aa)) (q (w 0x27c43d482a70eae 0xc8c719834b0712 0x338417886530022 0x28e401780b9021a) (w 0x1fc432788ab04d6 0x91c34a86b90c02 0x1bc3c186b11092 0x308419180be80ab)))) (q (q (q (w 0x22ac02a80b99a5e 0x2a8403786951092 0x1bc3c186b11146 0x12642c688a280ab) (w 0x28e4697876f17ee 0xc4c12d826704c6 0xa8c3c188a1115e 0x91c02a82cf147a)) (q (w 0x512086c06f1092 0x3c0038aa31556 0x1b342be414580ce 0x228c24b88a91d76) (w 0xe244598783028a 0xc8c4f888ab0172 0xa8c08682f718b2 0x91c02a82cf147a))) (q (q (w 0x7b603788490d2a 0x22cc0f687491d75 0x43417b8c590646 0x15451e82cf0546) (w 0x1a5442482471142 0x21c451405580de 0x1bc131875e821b 0x22cc0378eba83db)) (q (w 0x10ac086426b80de 0x99c09f8a390fe2 0x1fc167806f04b6 0x21c3f8410d848e) (w 0x1d240a2813f1146 0x31641918e9713e2 0xb3c151826b021a 0x1e0c02a807f147a))))) (q (q (q (q (w 0x1bc42482471142 0x18e469d40558d2a 0x1b3445388a30bd2 0x9c403386511546) (w 0x1fc404c8883147a 0x4fc09c84d50ca6 0x44c719864f115a 0x160c1a581ed13e2)) (q (w 0xc8c6978247085a 0xbbc17a8c590d2a 0x154037884905fa 0x19e03788b31d76) (w 0x193c61086530249 0x1a5440c832913e2 0x91c45082cb19c2 0x212402a80670bba))) (q (q (w 0x18b4002405580de 0x436316822080cf 0x1bcc59341458f7e 0x14842ea871f0bfe) (w 0xedc29b8b0302f2 0x15f4130806683db 0x5143df87ad0f6e 0x51621586c680cf)) (q (w 0x271212dc3151a5d 0x10d437786630d02 0x62c10b426187ca 0x18dc3d84267831a) (w 0x14bc298882484d7 0x208c64787a08547 0x43c12142f78bc2 0x2174688863a821f)))) (q (q (q (w 0x1e9417b826a8487 0xf7438b8ef70486 0x23ba121c23b0f6a 0x247a135c799010e) (w 0xbde404879903ea 0x15a2068c04901a1 0xa442be84170832 0x28f4513899c8523)) (q (w 0xd7c3984313815a 0x28f473880b3048e 0xc4e18985a70ca6 0xc5602e8a3d0b4d) (w 0xd2e37883270e61 0x1cc401781410eb9 0x91c1a58e7106be 0xc562d38315147a))) (q (q (w 0xd7c3988d650491 0x169c32982471ce2 0x24c418f8c6e8697 0xc7e04c8799048e) (w 0x38cc65d8133072d 0xc7c1d68d2f13e2 0x194c51e82471ce2 0xc5418988ef00de)) (q (w 0xa3c18ac5a70696 0xc9409a89f0863f 0x16fc05480af0e62 0x2643984325839a) (w 0xb145c8434b813e 0x236418a828d042e 0x85a162c31f0b12 0xc544cd828d064e)))))) (q (q (q (q (q (w 0xc2c2d5431f91b2 0xbc01589010492 0xa3410b82c9063e 0x180446c8315058a) (w 0x1ca2061c3250186 0xb243298e7106be 0x1e641a58315058b 0xb1418940c38186)) (q (w 0x30c05680b30e62 0xadc25480da8187 0x15fa15bc7f10732 0x5f415b82c5940e) (w 0x4bc5f742b7878e 0x3a42bc412f82fa 0x109409440e9940a 0xf1c0f4817d0512))) (q (q (w 0x3a61e3817d01d2 0x3a607482b70685 0x1ea2164c33d1145 0xadc441430b8486) (w 0xc4e5358882856f 0xc560c183b7073d 0x350218fc3b70741 0xedc28d42f185e2)) (q (w 0xcf62ed88ea864b 0x121a1c4b10009 0x186c00243238646 0xd7e2c380048697) (w 0x121d6c6030b11 0x180c25d44258c32 0x12a62568004886b 0x12f2256c6030971)))) (q (q (q (w 0x12d400244b18c06 0x12e630b8004896b 0x1225dc6030cb5 0x180c59643298652) (w 0x14865c18004897b 0x2ca221dc43b0009 0x180c73845318c06 0x13e301804e8b0f)) (q (w 0x122c4c6031e59 0x180c3bd41118222 0x3f630180fc8b57 0x1b7a1b6c36d0009) (w 0x9c00245bf8c06 0x176e3018b0e804f 0x12193c3270009 0x1b3400245478a8e))) (q (q (w 0xb1e16380048bd3 0x1e221aec35d0009 0x180c2ab46158c06 0x180e38680048aaf) (w 0x1230bc6f10009 0x2e400246199a26 0x186e71080048173 0x225a002c0e90009)) (q (w 0x82418840e98ae2 0x78c01a875c8623 0xd6057813d0012 0x2f3a0f1c4490b99) (w 0x6740d08c990dda 0x32644094571806a 0x4dc33a85a68b9b 0xd601a86ed0b9a))))) (q (q (q (q (w 0x15c401a84f90b4d 0x14dc1dd8e28806b 0xbbc00843bb82f2 0x1dcc3ad42ef85ea) (w 0x13e60c68a1485eb 0x15d416984eb0e5d 0x3fc3e644eb941a 0x36a2b8c8ad1146)) (q (w 0x6b40e345a792fa 0x29e43f1463997be 0x824121463b923e 0x193e4118aca8c8f) (w 0x194603780830601 0x178467e8cc50735 0x80c371877f0f92 0x1944433820b0c8e))) (q (q (w 0x103c0e7439b8ada 0x19460b080ce839f 0x15543e481fd10e5 0x155643588770abe) (w 0x208c64785e11025 0x21b4211839c8ca7 0xf4c5aa887b092a 0x1fb4433877f0f92)) (q (w 0x7c4104820703fa 0x158c4ce439d8aaa 0x1e941ce88730afe 0x33da1cec86b10ee) (w 0x2f8c1f983ef079a 0xc3c43943cd9e42 0x21dc1e6877f0402 0x21ca187c39d10d6)))) (q (q (q (w 0x21ac43b820313c6 0xf341878866879b 0x28b45d0430f873a 0x82c4338af917c6) (w 0x1f242ae8873073a 0x27406043cd861e 0x1b466240c183b2 0xf0a211c1db019e)) (q (w 0x30419c8423012e 0x21dc435855f008a 0x2f8c67b82ac8183 0x219c1e983ef0722) (w 0x1dfc02280c10dc6 0x1f242af855d079a 0x21ac43b839d061e 0x15f41cd88728183))) (q (q (w 0x82c5e640c18182 0x2d444ce430f90ce 0x372412b89e102ca 0x7f43d280c1045e) (w 0x7ac3f682010efe 0x29dc1f941658f92 0x3ec077816517c6 0x204c0ee81e11416)) (q (w 0x7f43d28cfd198a 0x7ac3f682010efe 0x2672077c7c910e6 0x1fb407780971376) (w 0x1e94100877f03d6 0x15f4077c87303fa 0x20c1ac41658f92 0x3be07787c883fb))))))))) (q (q (q (q (q (q (q (q (w 0x9c4d64201858a 0x3042a282910106 0x80610080ef02ca 0x5940608afd0ad1) (w 0x2672100c20101de 0x80455c857f0a1a 0x3bc0b2886b10ee 0x80616287a482cb)) (q (w 0x3bc0b2877f03f2 0x15fc07741658f92 0x1fb40f287a5140e 0x3be07787c902ca) (w 0x8020b2ccf701ad 0x219c101887303f6 0x1602077c7c901de 0x33da100c5130c16))) (q (q (w 0x1b8c433825797aa 0xa460778167198a 0x33dc21186e310cd 0x80414881090366) (w 0x33c06a807b00da 0xa46077886b10ee 0x204c43381d90dc5 0x6ec0d9810707d6)) (q (w 0x33da162c0ef00da 0x274409439b8796 0xac409439d812e 0x144a1e1c05d01e6) (w 0xe6c0e0438f871e 0xe121cdc0ef01ae 0xe6c06383eb17a6 0x3cc1c786e310ce)))) (q (q (q (w 0x21ac43b8cc51026 0x59c015816f01de 0x20c2f440c78522 0x26c02e81490386) (w 0x31c007809700da 0xa4407781670056 0xe3e5ec86e2818f 0x21ac43b8cf710ce)) (q (w 0x804162439b81de 0x21ac43b80d700f6 0xe6a100c0c701de 0xe7410080ef0212) (w 0x3bc14880c7020e 0x8061c88164818f 0x1b8c0678c8f0739 0x25ac03d820110ce))) (q (q (w 0x3bc43588770a1e 0xd245e24201818e 0x8044ce429184c6 0x6cc0ec88128403) (w 0x8046628169020e 0x219c1c780ef00da 0x21ac43b807917c6 0xf620d9c0c701de)) (q (w 0xf0c0e041d98556 0xe4c67b8bdd019a 0x3360ab80ef0722 0x70452e829101ad) (w 0x55c077881301e6 0x33606381b3019a 0x5240e187270bd1 0x3c04b809b00ba))))) (q (q (q (q (w 0x55c077802b019a 0x6cc06780c70366 0xf740c78394819b 0x33431e81b3018e) (w 0x59443340c78402 0x6cc066863d018e 0x9c0e140c78402 0x1b8c1ce8221020e)) (q (w 0x3bc5ee862d10ce 0x204c02f803e819b 0x70408581070836 0xfe077886b10ee) (w 0x17e22080cd109d 0x41c052816b0386 0xe54371839d0246 0x8bc01f8bdd10ce))) (q (q (w 0x21fc077886b10ee 0x48c02f816a807f 0x219c371839d014a 0x7040e183490796) (w 0x21dc01f8bc50212 0xfe43f80ef10d6 0x2f741f58bd717c5 0xfc19c86e310ce)) (q (w 0x10c01e804501de 0x2f6406380c50192 0xfe077886b10ee 0x2f6202fc3490729) (w 0x31643b80ef10d6 0x219c371833903bd 0x10c01e80ef17ba 0x326062803f018e)))) (q (q (q (w 0x76c0aa8de31989 0x31c01e80ef0672 0xfba066c0c9007e 0x334371886702b6) (w 0x3ce06380c9018a 0x219c01f825701a5 0x3bc06280cd0dc6 0x1e45f18440807f)) (q (w 0x21ac43b803f00f6 0x334371886701de 0xfaa01fc0f3018a 0x3bc084815f19ee) (w 0x32c5f183ea81e7 0x3cc01f81cb00f2 0x32406686e310ce 0xfe07780c7018a))) (q (q (w 0x2c1c1328cc502cd 0x7d45e640c797a2 0xfbc5ee80c70fda 0x31e01f877f01de) (w 0x3bc06382dd17c5 0x31e01f877f061e 0x218419c89fb1025 0x7d43f689770193)) (q (w 0x21ac0638cfb10e6 0x3bc01f877f10ee 0x31c67d88731726 0x1dfc43b886b01de) (w 0x160464b40c7807e 0xfc40b18cf50197 0x6d4084803f07de 0x33140ee80c7036e)))))) (q (q (q (q (q (w 0x7740db830f01de 0x31c01f877f198a 0x2f6443940cd81de 0x1dfc1058cb481e7) (w 0x31c0ee8159007e 0x131a0afc0ef031a 0xfbc1f98bdd060e 0x7740ab815f10ce)) (q (w 0x1dfc07780cd031a 0x33643680c7007e 0x3343f681f501e5 0x1dfc43b886b01de) (w 0x3243f640cd807e 0x334062887303ea 0xfc3bf80c7020e 0x351c4ce403f81de))) (q (q (w 0x15f4077886b10ee 0x194c4ce40c58afe 0x7c43f682070efe 0xfc3d280c510e6) (w 0x324c4ce403f81de 0x1b1a062c86b10ee 0x21dc4ce8b970a2e 0x150c4ce40c790d6)) (q (w 0x3362a480268193 0x1f8a077c0811ddd 0x22ca079c8b30d3e 0x80c447415f8da6) (w 0x1eb20b1c8830f96 0x59645087d103f6 0x24420c7c5cb1209 0x23120d9c7e302f2)))) (q (q (q (w 0x7d6006801309b2 0x4a2060c6350181 0x18bc31242018c66 0x95e18182ac840f) (w 0x42148c6370251 0x20b2156c3910726 0x1bc06042c58262 0x4c60a824c8183)) (q (w 0x208c40c42dd800e 0xc44181cc8f0bc2 0x1574176830b1152 0xea401f43078402) (w 0xbb4183823b0c6a 0x8ee2ae82010182 0x22a2183c2090e41 0xc1e18583071a36))) (q (q (w 0x22ac2bf8aaf0b0d 0x8ec183855902ca 0x1edc0fd87da861f 0x15fc55782008623) (w 0xc1c2ac830f0622 0x306060823b02ca 0x1f8a100cf070ff9 0x2d320ffc79903fe)) (q (w 0x2dac1d6423b86e6 0x2bc199882c861f 0x65c40c43118152 0x20b41058818832f) (w 0x1c4c52c43338032 0xe3e2ec891e8673 0xe463498aa71169 0x6a21cacd571511))))) (q (q (q (q (w 0x9c2be41a98bc2 0x24c43168b6f0737 0xe7651785970b2a 0x2d421e1c64510ed) (w 0x4341ce43cd8a1e 0x2dbc61d410d9262 0x23e460e8c3a873b 0x24a408689170c66)) (q (w 0x23e21ecc3011b22 0xd641cec633073a 0x43448b85970b2a 0xf0a1eecd911252) (w 0x108e2cb85951366 0x3c7c688885d0351 0x82c28188770fb6 0xb8402884d70406))) (q (q (w 0xf7449284230072 0x104c44983d91086 0x231c2c58419082e 0x8cc1168c591192) (w 0x24a408689170462 0xe7437241a99b22 0x43448b85970b2a 0x4366c889290352)) (q (w 0x436086806f0785 0x26c0d4c4d91059 0x1964258420b9342 0x100c0a2422d8dca) (w 0x2814119c4e90463 0xf0e2bf89a0873b 0xf664af81831475 0x86a1eec57f05d9)))) (q (q (q (w 0x2e3c07b85ad14aa 0x33e410584828827 0x1c037845703ce 0x1b42b381c2882f) (w 0x14003820b1342 0x1940e1441980de 0x160420c406580b6 0x31a425b84b1099e)) (q (w 0x104a20bc4171796 0x9ec2db4419947e 0x229c485888d0fae 0x1a9c4ea8a250a46) (w 0xe4032832102ea 0x44c22384590832 0xe7420b806f0946 0x8b425b84cf18d2))) (q (q (w 0x105e07b82330826 0x105c20cc489016d 0x115c20c44178826 0xa92209c413082e) (w 0x21444598359150e 0x36a152c0db0c5e 0x13b407b822d1eaa 0x1b9406d44178826)) (q (w 0x280c56683d88833 0x189404d84a31222 0x160431786e500de 0x31a425884191796) (w 0x31a45e5857687b3 0x28fc15280388833 0x1b9403789a100de 0x105c25883d90832))))))) (q (q (q (q (q (q (w 0x13b407b839d0226 0x88c73a42a58826 0xa942018227044a 0x3dc20984ed0066) (w 0x3dc52a8148844f 0x1a4c4414227844e 0x258445942a58722 0x89e11982268723)) (q (w 0x121a032c065078d 0x2ae45e540ad815a 0x51c4db857f0afa 0x30ac08680f70806) (w 0x31a21cec2270466 0x4fc07b85770a4a 0x8821ecc227073a 0xf645e584cb095a))) (q (q (w 0x89c1ce813f01ee 0x3dc11680da873b 0xda2116c227027e 0x35400c43d986e6) (w 0x1bcc1f38a5905a6 0xa423f84e70e2a 0x4ac2518113083a 0x13ec1b180390446)) (q (w 0x2fdc1ec8209045a 0x23cc09f824b0806 0x3dc113813b171e 0x89c5c78b1f0b5a) (w 0x6419c84e68053 0x121424080a5083a 0xe425181130052 0x82411684fb06c6)))) (q (q (q (w 0x92c2018bf707b2 0x4ec5c788f3027e 0x77a00cc0f7044e 0x89c00c80ab1302) (w 0x661ce8227097e 0x51c0198b17044d 0xa600c823301ee 0xa4019c12d1339)) (q (w 0x4200cc019044e 0xa60868bd717aa 0x2c6206ac68707dd 0x1bc00381490032) (w 0x25ac229897c8033 0x50c0a480130032 0x66086806f000e 0x325c02e8075019d))) (q (q (w 0x434009896b0a1e 0x53c2878c9681ef 0x7041e583cf0022 0x5744b5807501ee) (w 0x50c0a4801302b2 0x43400c806f000e 0x50c0ad85ce81ef 0x170a0a3c06f000e)) (q (w 0x10d40134159821a 0x77e0ac83ee82bb 0x1c0a1815b028e 0xc64156414780de) (w 0x1c0a1814702de 0x51e08680f700de 0x56e08683ad05b9 0x56a06ac05b01a9))))) (q (q (q (q (w 0xa4a0adc0750caa 0x3540ad80690caa 0xbcc08582210cb2 0x55c1f581090022) (w 0x20a034c10d00de 0x9c06540d580de 0xbcc05e806901aa 0xfac56080110b1e)) (q (w 0x55c07b80190292 0x1c0a181470212 0x32a034c10d00de 0x51c0df801901ee) (w 0x5640dd814f00d2 0x50c0a3815500d2 0x5ba034c06f000e 0x5640da82ad0b9e))) (q (q (w 0x32a05ec10d079e 0xfac132816f036e 0x325a065c3930b1e 0x51e00c80f70afe) (w 0x51a0a4c10d1925 0x1a405e80cb0052 0x1c0a1801901ee 0xe4c4e5401980de)) (q (w 0x77c2e482ac8053 0x1c0a180190052 0x57200cc10d00de 0x106a014c4150aa2) (w 0x4344b54069821a 0x32e0868a32817b 0x2aba07bc10d0a95 0x4344bf4147821a)))) (q (q (q (w 0x560868014829f 0x2a008c10d0021 0x4342a6400b821a 0x5660868b5882af) (w 0x313a0adc10d16f9 0x4346a7415d821a 0x6de0868d6682df 0x11420dfc10d17b1)) (q (w 0x43455c41df821a 0x8b60868d46844f 0xa82119c10d1781 0x434648424b821a) (w 0xa8608689e28527 0x1342156c10d1d81 0x43405f42dd821a 0xbce0868406817f))) (q (q (w 0x1cda18cc10d0709 0x4342274339821a 0xe160868bee86c7 0x2e21cec10d08e9) (w 0x43417740b9821a 0x4360868aa485df 0x5720e0c1090381 0x57655f83f304ba)) (q (w 0x235a1eccabb07c5 0x27bc0ae43e78c5a 0x8c61188b1887d7 0xfce1fd83f9085d) (w 0x93e1fd83f9049d 0x16d2203c30111b5 0x18c446b441386be 0x10661da8bf2882f)))))) (q (q (q (q (q (w 0x1f3c20dc8550671 0x1d4429985371186 0xfec1fe83f507f2 0x232c11088bf11b6) (w 0x232c425827b06b2 0x108e372888506b2 0xeec46183390f9d 0x1b6c4e78769049e)) (q (w 0xb4c1f086e90dd6 0x91c05c8d0506e6 0x215444283b70846 0x1bc44f83f50dca) (w 0x22fc46d841710d2 0xc041ac88cb0442 0xb040f98784849f 0x18bc46b43e18fe6))) (q (q (w 0x2b5c20343f59176 0x233c1fe83f91196 0x289c45b43fd849e 0x26c1f0440787ea) (w 0xfe4203807f0156 0x21a4037889f07f6 0x221411088bf082e 0x1ab204dc8b70dca)) (q (w 0x230c3d581330a1e 0xfe416081f703de 0x21a4037889f07f6 0x221411088bf082e) (w 0xf861fa88b70dca 0x1fcc05885470b35 0x105c434807f07c2 0x101c04d83f5116e)))) (q (q (q (w 0x236c138831e8137 0x1bc44f8301147a 0x212c38f86850306 0xfcc38d87071b76) (w 0x1b944428221117e 0x21a41fc83f70136 0x20cc3f9431f882e 0xd641fe431f863e)) (q (w 0xc7c291871b0a9e 0x88445f83fb07f2 0x19ac24c8784863f 0x774688813b0b36) (w 0x148c0bc87cf02e2 0x28941f987f307f6 0xc7c03f847d0e0a 0xfdc12788cf0136))) (q (q (w 0x221411088bf07f2 0xf9c20b88690dca 0x93e1da8ada8137 0x74a0efc1df12f9) (w 0x3562046c08d0302 0x20620c0c09b022a 0xc7e688885d0bc2 0x9ec2b883011169)) (q (w 0x74a1f0c47b0b7a 0x2b4c0e843e792c6 0x1fd403587ac87e7 0x7d600b81f480d7) (w 0xd921f9c18307e5 0xc044a143658272 0xfde21585a487eb 0x143c266826902d5))))) (q (q (q (q (w 0x27c401c4269820e 0xfee0378efc87f3 0x39a1fec9ed0441 0x1a141f283e304aa) (w 0x3ac43d40e78de6 0x962203c85904ab 0x225c4c4820307a2 0x1bc07488af0fbe)) (q (w 0xf3478442599282 0x252c0c582591236 0xff4203817101f6 0x95612a81230012) (w 0x21ea12cc2470c31 0x87a1e8c0eb1a22 0x96449b80391532 0x25044f6838306b2))) (q (q (w 0xe640748353106a 0xf443dd806f115e 0xd62203c09b04aa 0x25b453a893713da) (w 0xdcc11b83e30dd2 0x348c635803900fe 0x7ec2038d2b03c2 0x1bc09a88af01d2)) (q (w 0x1f7c1cc82550f76 0x225a12acefd07a2 0x13c212ac25505b6 0x49c25a82db8a1e) (w 0xbcc2be43d191fa 0xe0c08d8b3485e7 0x250c4a088fd076e 0x5c2be855d045a)))) (q (q (q (w 0x225c03788af03de 0x3bec43d86e508de 0x15fc1fe8255100a 0x5c0df44078f76) (w 0x52447e4407880e 0x101e20380170c66 0xfd220bc7630071 0xff44868005035e)) (q (w 0xf4420387df04aa 0x1bc6f941af93da 0x6be4f683d1035e 0x20143ef8b2307e9) (w 0xd6449b8255080e 0x23ac1fe890d13da 0x44c19483f887a3 0x2f940e8887b012a))) (q (q (w 0xf4438f86af0b8e 0x201472987df121a 0x2dc43dd89ed07fa 0x6bc4758255080e) (w 0x4141808e5087a3 0x4164578e5310f6 0xdfc1bd89a3049d 0x1a9c59a827713aa)) (q (w 0x23f42cf811b0e9a 0x1b942a3889701d2 0xd6449b810506a6 0x2dc41fd88af07a2) (w 0x249c06c81af0f76 0x20142038e530fbe 0x3664f683fd04aa 0x9d2082c1f71d05)))))))) (q (q (q (q (q (q (w 0x26c4ad411b8136 0x9d604d8678835f 0x1bf213bc09b0cf5 0x26c412437f8136) (w 0xfee04d86fe87a3 0x19ca1fec09b0cdd 0x26c5da44078136 0x87e04d821e8847)) (q (w 0x872217c09b1bad 0x26c6ef421d8136 0x14604d8050886b 0x11a20bfc09b02fd) (w 0x26c72b44418136 0x14e04d8052889f 0x1a72228c09b0ff5 0x26c14f44598136))) (q (q (w 0x11a604d8760853f 0x179a04dc09b0545 0x7340ba42a3839a 0x66007801882eb) (w 0x802077c35301dd 0x15b432342018546 0x79e0e681e68547 0xc7a0c9c3870325)) (q (w 0x1bc347431f80de 0x8c42ed8ae8870f 0x115c31985a688df 0xf6a22bc6590442) (w 0xbe454d8abf07d6 0xfae31a803e87b7 0x92423ac4250f45 0xb02124cee11936)))) (q (q (q (w 0xd0c2fe447f8946 0x393440e44818946 0x29f401c44838c12 0x16ec0df87c0895b) (w 0x3412258c1a703de 0xe225bc24705fa 0xd4c46e84b70962 0x202c372806f116a)) (q (w 0x37c3e044b186b2 0x13dc28783730e16 0xb5c05c890307a2 0x123401c84e30982) (w 0x1c6440e82c10926 0x1e6c2e981f3034e 0xd6449e86090962 0x1bc45a83531266))) (q (q (w 0x1b947268913113a 0xe20f9c8f11016 0x195c30a42d78d6a 0x92a015c3590056) (w 0x1236167836f04c6 0x31b4246834106e1 0x1be41b78245000e 0x19021a0c2450056)) (q (w 0xac37c83410282 0x265a015c359048a 0x70417743418896 0x220c0fb87ee8897) (w 0x124e3168624891b 0x8bc195862b0695 0x86c1808359052a 0x8be10b840d0806))))) (q (q (q (q (w 0x44c1c5806b07e5 0x1bc4a78cdf0dce 0x20a44ed83b70c66 0x206414b86550c92) (w 0x18d4435806f0502 0x85c1ff821b04e2 0xd6414b4295902e 0x86c14a822f0502)) (q (w 0x1b92117c21707fe 0x85e10b822f16ee 0x285c341850f0285 0x326c00b82168287) (w 0x18fc5ff422f8e92 0x26e24e809a852b 0xa5e1698bc31849 0xcae45381831105))) (q (q (w 0xfaa1c5c4071d1d 0x49c16243eb80de 0x4c401e863c858b 0xfc0f8811e880f) (w 0x197c01f41f180de 0x1ed20f8c1f100de 0x323c32744b180ce 0x31d4335882c896f)) (q (w 0x131e41183991816 0xfa265c1f10821 0x3ac01f42e585ca 0x3b2268c06f099f) (w 0xfa076c509045a 0x166415e44d78c62 0x50a26cc40b09ba 0x132c0a4800d002e)))) (q (q (q (w 0x39620a1c4d100de 0x7c4258806f03ca 0xd342be41e58286 0x7942bf850d03e3) (w 0x50e26881430402 0x2f5c11a41e58512 0x64111420197aa 0x6ec0cd40198262)) (q (w 0x59c0da816d1462 0x10c1c983c50032 0x50c10083050b1e 0xf2c1e788428033) (w 0xf6c1548d8682cf 0x1c7c342831b06b2 0x2fc40c18a830532 0xfc41e789b0836b))) (q (q (w 0x4c457d41bb8286 0x88e03782e48403 0xbfc0a18ecf07dd 0x9ec39a41438376) (w 0xd2c1ac861d1b0e 0x14cc1f581b50946 0x36641118f010306 0x269c0b38bf11a9a)) (q (w 0xf4c1e58ce70632 0xe40a183af0792 0x640dd82f905fe 0x660f2806f007e) (w 0x50e037811f007d 0x39620b3c1e50821 0x640b381eb00de 0x4c402040198286)))))) (q (q (q (q (q (w 0x18b401340418a22 0x18c417b414392fa 0x6d6213806882cf 0x640378167007d) (w 0x1bc01f80eb03ca 0x3ae28781028033 0x47c01f84b906e1 0xb40e685ab1696)) (q (w 0x2741d2813d0b62 0x9407581038032 0x40a075c13d03ba 0x4f4075863d0a1e) (w 0x176c27a4025804a 0x393c3c740eb89e6 0x4f401281e08207 0x59e086857c804b))) (q (q (w 0x640f0809d0772 0x3ac5648025001a 0x276004813d0862 0x208c546839b0771) (w 0xd0c012813d0032 0x27409e843109ea 0x1e0c0fc87cc804b 0x10fc0ab409d8f8a)) (q (w 0x3400c82ed078e 0x4342bf41bb804a 0x4362be800d0376 0x4340ddc4930441) (w 0x2a086c019004a 0x35c0e382630556 0x2c214844483cb 0x3403d807900d2)))) (q (q (q (w 0xf42c980ce80f3 0xf7401280190786 0xf720f5c0250032 0x1020fcc0250032) (w 0x342c08233037a 0x5a408580788083 0x268401e840702da 0x7ac0fc81310082)) (q (w 0x641a780250032 0x17c0e54041804a 0x2c084877d0402 0x35c09882570612) (w 0x3405e807b007a 0x10428789a1078e 0x343a005c019004a 0x1c19381ad03ca))) (q (q (w 0x27c06b822b0012 0x26841e3807b019e 0x17e246888e800f 0xa4005800709ad) (w 0x4340048b4b0b56 0xf406780a10c4a 0xf1c00680bd00f6 0x10428780191342)) (q (w 0x5240be4007804a 0x6400382ed0017 0xab2003c025001a 0x9616782d104c6) (w 0xa625981950a55 0x76201ec0190375 0x1b43dc81c70212 0x7bc2bc80668083))))) (q (q (q (q (w 0x1c00c88190dce 0x4c0a440798a92 0xe1203cc03d00f2 0x27e00c817d0026) (w 0x1e404f836b0dcd 0x1e601e80070032 0x52400b8019025d 0xf601e8079002e)) (q (w 0x33e40b281670afd 0x1e600c81dd025a 0x1c03c819f05c9 0x82446f85b080f3) (w 0x1c00c882d1032 0x27e01e80791446 0x27c2fc86fb0771 0x27e01e80790032))) (q (q (w 0x76c04b81971059 0x27c18383a5025a 0x1e451180070032 0x65c338409f807a) (w 0x1e404f81a30322 0x1c00c803d1446 0x1d0410187e2807b 0x44203cc0190c5a)) (q (w 0x27e6358d230b46 0x2d4403c84f5099e 0x3ec07c8307025a 0x1e601e80190356) (w 0x2872086c3e11159 0x3ec07c84f5013e 0x3ec03c8b511b5e 0xc1c096803d0356)))) (q (w 0xc1c09681dd0032 0x25c0f040798032 0xc1c1d2812d00f2 0x3e625b80798032) (w 0x82412186350c05 0xea401f80190606 0x88c0f900f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,492781045625923436016862688577876807376910),(2,864778000343646241),(3,14429511713),(5,68010010327078477615005729),(8,98967590600843),(10,98967590600851),(12,14429986849),(15,50180385222982426264936842372453842978),(18,833264898855452814),(19,995415378846400626),(20,8117553798961654112403),(21,129204898619527),(24,7464223873909382364845528995692578),(25,100066229690519),(26,118210050777247),(27,1008920128266493985),(28,1425454),(29,9298212957725321977899),(30,14698602529),(31,12214255649),(32,41875144472762850031015848519343939723),(35,9298240005718076661856),(38,124257096310953),(39,1080988169812959347),(40,2535581007247792759326507889188896),(41,8782530966035846037480816169443342),(42,12281446446),(43,544759510679549846363074363538),(47,8265006138415519318049),(50,554663636010172039685301428257),(51,123709487775768),(52,116561924391106),(53,878307491057958945),(55,1581239),(57,708167596529302768272017711126),(59,8892321548159524642955),(60,8265109721207016751137),(62,8634008573885799587975),(64,16173719607),(65,1491059),(66,86745039536134485736423450),(70,10551947481160811274251),(71,1072111387911702669827462397966),(73,968376736571383955),(77,14315182362938596630619),(78,7084252369418885275673),(79,537329452998013205273308717170),(86,113812742463627),(91,932353986195079307),(92,1085468677548400754),(93,5111746643766496111482519551737903),(94,977399330331181209),(95,1085466478256726191),(96,1139532211961094177),(97,102816082419832),(98,123707273224246),(99,1013423727826935862),(100,121510666289334),(101,1013426478284079302),(102,8302030246898272804978),(104,495229214649005789277230039174),(106,1581171),(108,131956496031856),(109,14362820694),(110,8855446074956612452486),(111,460080703361113733852280054855622233112601),(114,12765583798203610259485),(115,71946777714161043026866710741162213408),(116,8855301948774091194429),(117,8043748798918967836787),(118,4564079491785596557573017956450444),(119,16174759991),(120,1085463729074856075),(121,1139516269310967841),(122,309517351501898090115840081937),(123,1139532216458084546),(124,67707778836127880487632929),(126,7785363769252576936051),(127,37782879876059936313393181),(128,8117553796212875042955),(129,9298167939322576871440),(130,37782510941182860571664415),(134,4746559263381889697719562751402031),(135,544757696220778661555605741707),(136,554662125221805381825149935649),(140,86441553675610017862246425),(141,264949393471234821048244518918),(143,450590),(146,4746564224211610338390597006606470),(148,14362001441),(161,995415378846367865),(162,118761685901506),(163,1013429227600052418),(164,123709488119965),(165,1080987069697179706),(166,7708172398803540427430645098569757),(167,131956563574982),(168,132506252230832),(169,1135030266232520905),(171,995415927595483293),(172,7933018794883762348185),(173,121510599155912),(174,8633945523490546639020),(175,1008911879311917089),(177,8265006138415385100321),(183,842273747646120104),(186,981886983817388059),(187,927843787484307514),(191,14351832620417824284678),(192,15089589791725851959306),(194,8634085138375918829601),(195,87421510361134),(199,8265123215508995792923),(201,7084391982655930638369),(205,544759208005242478348265988236),(207,8080642278820653785222),(211,343043510197258061073494111458073199894560),(212,67706930159792552986853409),(215,68457777383735339923533165590523142173),(216,264943047090355745753244368913),(217,981870488727281691),(218,968390481809039554),(219,995413729243398294),(220,544759209075239204665674637457),(223,123708078530713),(224,6936791009569344266380),(226,9298140911124588765262),(228,581894387533459249810180874374),(231,123159866613912),(235,8633913992795529773222),(236,9298023808194401697969),(239,1058469622054576335),(241,7343088965789655503642497999257626),(243,932345738648887327),(246,596724881225056973188738842653),(248,123708481191966),(249,5111763975229277561708376300159090),(250,1008913531800895521),(254,1925302),(255,702640714760593441),(259,1008911880251170849),(261,554659706595276793534137548833),(263,8043483061248158343201),(264,1008919578711826490),(265,23757471843),(266,873790146729820294),(267,94018043199622),(268,873796743799586950),(269,124804368777350),(270,36573953939340721308172335),(271,18943669318712983088976300106284654626),(272,1794162),(274,873793445264703622),(275,1013431426891710658),(276,14508844018487257410519054),(278,8302030247998388715677),(279,64986515114354248252702858),(280,14497276111),(281,1013431425616593053),(284,8634085111984552419361),(285,11806749441829015871520),(286,1324087979945549830),(287,1085468127255675049),(288,968379483605401633),(292,9298127383285826814066),(293,810744151738220686),(294,1017922379652120710),(295,11584848044704326213661),(296,2312459641489936854962547059843086),(298,131952066846832),(300,824254949747744882),(301,101167352111155),(302,1053944579802652841),(303,118207567044691),(304,309521583996838996413585424416),(307,7158106903557298151558),(308,68010010214469245141696659),(309,927820696128839695),(310,8043645194137707954209),(311,8043428983966091583535),(314,1823976541990764550),(315,1841990940500246534),(316,8265123235304366096417),(320,124258102993071),(322,972895730300936330),(323,1058442131310518414),(324,15101255833),(325,15705055338),(328,14361747489),(329,123709488201922),(330,100617462079638),(331,1000311169082248261738579763234),(333,7932964730244871307328),(334,981871590654828571),(335,47688082829932397421023843468236267546),(336,139103321997465),(337,83569393803297),(338,1135012671697158205),(339,963857191877664907),(344,105565331324985),(346,2312459641490674747247342876098591),(347,7084387480707046834209),(349,1059696320886729280101571313679),(350,14497112150),(351,107212048482320),(352,27506087995559712257204238),(354,8265109703064537874528),(355,1022435326805926002),(356,7600923335263932129311),(363,11585338963452659982386),(365,1013428127752462486),(366,8892375600152152965314),(369,986407080079843475),(371,131955221250145),(372,4746544413541805826861177466486810),(373,8855301933380122583070),(374,1008911880251703329),(375,810745251450986635),(376,1085496714558021798),(377,15101190286),(378,37782326473739374294351901),(384,2072690),(385,7932964730245274017856),(387,1008911880117485601),(389,1008911879848075288),(390,7084382987553988771984),(391,1022430928625516659),(392,67706930236360894014677025),(393,5111761502069282085085691826634816),(394,94905288935630121780789279),(395,1080987070502649946),(398,11289920813158069854226),(399,824246153520488512),(400,86446239720617418101612566),(401,100617462112370),(402,2535585955985303166299219354181646),(404,100617327632498),(405,8043645209524696244251),(406,118211392823435),(409,67706930105748257946779681),(410,309519165923766794971609792538),(412,123708481487005),(413,114859759342597481028821024),(414,8855364976076176875535),(415,8265006138415116664865),(416,13355924648407215857675),(417,120410953375858),(418,37782916774041237999403034),(419,12282290222),(426,118211392954527),(427,8117274542246364078220),(428,1925234),(429,38884462676264130927638662805811617806),(430,123153624744032),(431,15772442738),(432,72541415948638605697663088),(433,8892344067256636088465),(434,986406529787158675),(435,623989486508630527713980334112),(438,594276811015728923018735566962),(442,777458686794466667999950790679),(443,8855491084563197567006),(444,1753281),(447,1824012830304206920),(448,128657223237738),(450,123709756555417),(451,7158160946752088260742),(453,212942008510136900825406062598),(454,64986662602727998372716577),(455,1135030266030391389),(456,708167596012793995236951728150),(458,450647957474902386828214976541),(461,1013429777355882610),(462,139103322169538),(466,1008911880117420065),(467,19647258394225192691089440),(468,968374535870193809),(469,792347518684199853932508037176),(470,15705333875),(476,1008911879848984609),(477,940939013525403961419945697309),(483,1008911880251736097),(486,1013428127752511641),(488,1747451636638908488),(492,8296297847301297351307029624668192),(495,716158662817661048),(496,3894608915651711632163347192307759),(499,19647110820264355939172366),(500,38884462676264131148999594988861120526),(502,87421711728779),(505,27505276271257128777539606),(506,131949717766256),(507,1080988169947242703),(508,100617260548142),(509,1837523629186318408),(510,1751918947952836614),(520,15033966688),(521,8670938102375042629746),(523,453131391495031707205695176730),(524,19647221500734295821754394),(525,9298244509317771837597),(527,896306371543924372040243961903),(528,8634089656273358938264),(529,15089702383366206349318),(530,124808731189362),(534,131956563452070),(535,14942425704640249831496),(537,1017931177355690118),(538,15053106169082507141192),(539,712762),(540,11806208973589243486237),(541,132505044328562),(542,896308694488260742),(544,37480722275694266527842348),(545,1855536378965327904),(549,3813531289156718643737033710862475),(550,36272091640008665855344691),(551,15052993577442286829597),(552,15052993577442018426905),(555,14698537099),(556,1010265462141132823407404638240),(557,113263389532298),(558,1053955576194228362),(559,1053962174002225356),(560,1053962173398212746),(561,27808651491859996669722653),(562,9298212941231439978587),(563,1925207),(564,1072086299564918101250582765585),(565,8265069192108837552161),(567,8043748803866770161779),(569,10469924892),(570,8375790184001348624498),(571,1925334),(575,63774194625391914270318606),(576,343043510136423217708594222858142960844814),(577,41875428490870181241535359303859560462),(580,932356186829086859),(585,1008911880251400225),(589,9298167939323516395550),(591,2072631),(596,118211795902578),(598,8633913987295756763182),(599,118211795427475),(602,118211661160562),(603,8265109706363475468384),(605,1135035763589070963),(606,837770146676269171),(607,123155973857376),(609,1085463728604979342),(610,1558361475654434842),(611,8265109721756772474976),(612,8670902060383414247575),(614,7969961800084342595720),(617,120408805466259),(618,1022435325195247754),(619,12214804513),(620,123709488128120),(621,73752592532275843088703636),(624,29319845736439718850330655),(626,118211392954513),(629,29079742750146929419105613692732178458),(636,788217356501565579),(638,123159664853081),(640,23879015370789649801011222),(642,117657408643151),(650,1597518),(652,1139543211977072834),(653,2535585955985303143781221217329166),(656,972895729294139506),(659,14430101519),(664,6863013045421294633075),(675,968387731620257906),(683,68312204942532236356608115),(688,8043645193034236903457),(690,8265069192108703334433),(695,7600923336368410181665),(697,113259362279521),(701,579424551788798115483334361226),(706,1058442130840871051),(707,1753203),(708,13825368142),(710,13892935819),(712,37783396411922745173434400),(713,118761685377159),(716,1013429227600052344),(718,118211392823431),(722,131956563714246),(727,96721223730091791860858912),(729,932338592024764462),(730,1017931727178743982),(735,1017915782649421939),(742,7932816104309470052406),(744,86444911428943329501315163),(750,96768768483463),(751,11585361481450796834863),(752,87421711687819),(753,86441553765684210439553055),(754,9335061360394082050091),(757,837753097937174585),(758,8043708259925788049435),(759,104576031409769848825667615),(760,1135039063399415980),(761,15704965226),(762,539789007449265794708884676622),(763,8043618172539877081231),(768,927828394523099279),(770,4612203982417885093917),(772,9298212975317508284491),(774,554663635604325655665584472097),(776,534855082268526168386226962446),(777,96217939026059),(779,824254949479309426),(780,824250001945419890),(781,8670933598224585375858),(783,10604142622),(785,968376734893449369),(786,1008911880251441185),(787,1080969473349263407),(788,113261912399969),(796,544759510679549846363074297994),(797,104580348240637964166250555),(800,14362820723),(808,8006576060656281305228),(809,7932919694249000312886),(816,71032767692543465094471831),(820,43221496380180544797007894),(821,87421510361227),(822,2431061650217814913501919617662676736611188767),(824,8265127720761850642528),(827,12550856768),(830,15089887040847405711394),(831,96218408640561),(834,3547451),(836,8117490733720444027025),(837,2535566147130843148933458909454365),(840,3318039),(843,37783101309053012942479389),(844,37782916774043986778521632),(845,3318043),(848,711652308370792478),(849,10588994101595125514272),(850,3383583),(852,7600923335263932358715),(855,3547423),(857,8634004010904221769771),(859,3187043),(861,3186983),(862,1597527),(863,8707854107418469433483),(864,3350823),(865,8043618185727237677083),(866,34154552733070276633559054),(869,3481903),(871,3547439),(875,12885614656),(877,3383611),(878,968374535870103697),(882,1532018),(889,3547457),(890,7932924206095099117702),(891,16980385949),(893,120407194738827),(896,19647221536763092773609498),(897,3383631),(908,264946977058585738679398121486),(917,3514721),(920,80273610948728),(921,1053922586415644778),(922,37783211921946417352228890),(924,8892204438073652748433),(925,7158165463546727719055),(926,2974017),(927,267427390608980068933149515790),(928,12885844032),(931,9298240007368015487118),(935,1135030266030686301),(938,3383667),(940,1053963823471059151),(941,11585118278274758623261),(945,453138950417373309717425946650),(946,11806208973589243494429),(948,3416445),(950,711652312061845537),(954,1859771),(955,309512515282083774287235506198),(968,113810125070475),(976,684627416971264024),(977,118211594346631),(988,8117274542246028517515),(994,702645114417717281),(995,37783211944482009621430304),(1013,37783396411922745173442592),(1030,309512515282083774287235506190),(1031,8634008573885799317550),(1035,837749804301860922),(1036,864771402066083904),(1038,23879015370781403396653070),(1044,981864992377716826),(1046,1008886590141939808),(1047,94907429095759373452927002),(1057,1135006073687965820),(1059,29319808829428677921341469),(1064,14362476560),(1066,138554640253129),(1068,100615985512595),(1070,100615985438855),(1073,8855455075558797426822),(1126,113813010899079),(1135,968361341193633816),(1191,107214665932886),(1192,123159127720049),(1196,44131105699797613446176793),(1199,10551947470165694996502),(1203,8264979067335235330075),(1206,3383599),(1208,100616723611694),(1211,87421711753363),(1212,539769061058762446553242501160),(1214,14430101706),(1217,118211392708743),(1218,123154966970481),(1219,11806425149669892284448),(1225,10551947470165694996494),(1226,86441775180659589822799886),(1229,1491031),(1230,1753270),(1232,1008911880251637793),(1234,968374535870169230),(1242,19647258394216945615552526),(1243,15101141145),(1244,86446239720617418101612558),(1248,113811198828698),(1255,3383643),(1257,2842939),(1258,3416379),(1259,6862891440529069260833),(1262,6862904954082770862138),(1263,118209849516191),(1267,16913186940),(1268,13825917006),(1270,16107069552),(1272,100617260753046),(1275,36269877760486248263516184),(1276,15034138720),(1278,113812004135051),(1281,14362820666),(1282,14362591262),(1283,123709622239385),(1288,7932924192900087103622),(1289,1080988167665213608),(1291,14430003350),(1293,12886392896),(1294,15033876576),(1296,19647258394225192422604814),(1298,3416411),(1299,14430101646),(1310,100617059385486),(1311,113811735830667),(1314,1597606),(1315,132502896615590),(1316,19647110820264355939139598),(1317,124258706972807),(1321,3383659),(1327,1695939),(1328,37783211921949166198521888),(1335,1080988167665156142),(1338,11142315338119445266446),(1341,19647258394225192691040270),(1342,8633913992245169733770),(1347,1053944579064004651),(1348,4612208486017445355549),(1349,8634085138376321482785),(1353,32644945066126123295170586),(1354,96768164479022),(1355,3416427),(1366,864770300876283968),(1369,16174129201),(1370,105565532823704),(1391,113811735699591),(1396,118211594543254),(1397,12765709902292852490266),(1400,716157013214765195),(1402,132506319249577),(1406,1843413),(1407,932332544376094859),(1408,1085463728873529489),(1409,4612172457219889520669),(1416,94904624852840169098043423),(1417,12765561280205473407007),(1418,67707778953249512037597367),(1426,100615985504398),(1429,113810125013137),(1433,940939013525403965817992208413),(1434,19647258430245742634549270),(1441,118761685704839),(1444,118211594076231),(1445,118211594018951),(1446,11806479192865622130720),(1449,132506319511753),(1451,11806479192865622065184),(1456,124259243843719),(1457,309514329630174497402702397472),(1462,113810125045905),(1465,1288112508703596558),(1467,1597555),(1475,118211392790675),(1478,12765561280206010277917),(1482,819734304602726454),(1483,13893165238),(1484,1080977172481187894),(1485,1013428126947156118),(1487,1008919578443644982),(1489,1080987069697146934),(1491,100065759207481),(1499,11806479192865420779552),(1500,11806479223652350337056),(1501,117269494144196338226946082),(1502,37781330205425513064038426),(1505,122105197422654854925770786),(1523,12987070831177367224352),(1529,19647258443765338347929626),(1532,117661569777777),(1533,8633913992245169840270),(1535,101167352111254),(1536,7158124910807975280774),(1537,1008926719497068587),(1538,11806208973588706598929),(1541,118210050646163),(1543,48060409819999336426815512),(1544,124259244040358),(1547,8338896709048270700678),(1552,101167352119471),(1553,1630414672719790122),(1554,101167352119342),(1559,1080977173152276544),(1564,1080987069696950302),(1566,102815008792726),(1573,96217938968711),(1576,837748702038319162),(1582,72844938756707060769087634),(1583,1008919579114733632),(1585,927847086019059776),(1589,100616455315603),(1607,118208171581587),(1610,788217355763310608),(1611,131956429406352),(1613,968374537145409671),(1614,7932924197847889485967),(1616,968383331963191431),(1620,79172891058255),(1630,1080987069696835680),(1636,7969898747490334834833),(1639,131957033476281),(1641,9298140884736309698590),(1642,4787193425973100968219012987330700),(1647,6752183951195412414550),(1648,96768768655499),(1655,129203220455454),(1660,15101288605),(1662,87421443252359),(1665,1135020365459718241),(1666,8892384588107202551974),(1672,100615985537171),(1683,100615985512601),(1684,58639654547857848767987850),(1685,96217938968721),(1698,8892389116999019921579),(1705,981870489063325789),(1706,702640714290946076),(1709,1085463728873414798),(1716,824254950486007947),(1725,86869069873182),(1726,968375087236767903),(1729,19647258430254539801411598),(1738,264946977058585753522872246294),(1739,8633913996085943459883),(1744,225322920576877649162462814222),(1749,1630414672786972714),(1750,12483190842),(1751,15033327712),(1754,14630674522),(1757,12322780866295170981919),(1760,11806425149670160719904),(1761,23878056036510077672480790),(1766,14631485530),(1776,932347937874485393),(1807,10551893420373096783894),(1814,113813010768017),(1817,103916131229862),(1818,824254950418817166),(1822,80273610948723),(1826,13087719598),(1827,23878683284360327426474001),(1829,104576695564622343550132250),(1830,9298140900131283918875),(1831,9298140877039728304144),(1836,12215091228),(1837,309517351944682983435171766286),(1840,8043708243427744768027),(1842,14362574876),(1844,15704342615),(1846,76167713706561583562072155),(1852,9664618512),(1856,8117490716677812420753),(1859,264946673867810079443064709137),(1862,14631223386),(1864,37783396411922195417628704),(1866,166029410197518),(1874,15771877406),(1878,716158662482206859),(1881,9298212975316300472413),(1890,10551803340134145040398),(1892,113812742217867),(1894,1053944575439527979),(1897,777502515631912647754544775215),(1902,8855491099955487432747),(1904,16912924796),(1905,7600896314764337471503),(1911,12483739706),(1916,8892384605702006104240),(1918,16107618416),(1921,83568722436119),(1924,16107880560),(1929,14362984526),(1938,1134992876058189917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6409682a30535 0x4c61518302825f 0x178407c812f0221 0x178409740f980f2) (w 0x99402441119656 0x43a024c0cf01a6 0x54c024410f831a 0x1b408780270182)) (q (w 0x1c096812f012e 0x1e400c81308183 0x4be0c58356821f 0x118423c80810be1) (w 0xea401f83590602 0x1ec097840b044a 0xf431a80071d5a 0x4bc40b83a9007e))) (q (q (w 0x4440038ead00f6 0x20431a80268103 0x3041d4803f021e 0x1e401e80f90222) (w 0x285c0da81588103 0x6464788190546 0x4440608ead000e 0x20403c803d01f2)) (q (w 0xcca040c079096e 0xfb400c8007191e 0x20400c83b9025a 0x814607407980f2) (w 0x22843c38a17079a 0x6426e84030026 0x2740334081800e 0x63403a80ec813b)))) (q (q (q (w 0x256440c40758a1e 0x1604287806700ea 0x1c00c855b191e 0x64287809c80eb) (w 0x27600c809c8183 0xa4a060c0c10afd 0x1e404080c100ea 0x206580803880eb)) (q (w 0x8b43a081fb08e5 0x38f400c80170afa 0x19c003857f0736 0x11c402440c18512) (w 0x1004003850d028e 0x3040528e2d0afe 0x1d403c803d0512 0x51c03880488183))) (q (q (w 0x1c144857f0a1a 0x1d406080970026 0xf54008404980f2 0x42c3dc407187ae) (w 0x1e625484ee80eb 0x22ca04bc0a70071 0x1ac00540c18eda 0x3a02035c2ed0017)) (q (w 0x12bc278806901f6 0x102076c127020e 0x1b406b80cf0bee 0x3e624980268083) (w 0x8cc034846d12fa 0x5c024803d0032 0x1444664410f895e 0xe430b84d68223))))) (q (q (q (q (w 0x112423c85d51526 0x3c1ac8a8b08c2 0x18b4235827902e2 0x2e1c1d7805f0c4a) (w 0x3b40e181cb0a1e 0x444034810f00f6 0x5c024803d0032 0x3e08384af024e)) (q (w 0x9a45cd843d0999 0x6400789a10a1e 0x9040938049000e 0x3e2007c0490032) (w 0x1242bf803d0462 0x6424940ed8032 0x41e2bf804901f3 0xe203cc4db00f1))) (q (q (w 0x446549810f85fa 0x1a423c85d50e8e 0xd441a4816b00f2 0x2a2c03880110892) (w 0xd6402180450556 0x17dc1d780cf01a6 0x70c032805702e2 0x9e402f84dd057a)) (q (w 0x1b4118846b007a 0xf1c003800f0352 0x64024857f1342 0x10202bc10701da) (w 0x4cc0aa803f093e 0x1c00781a9007a 0xf1c02b80ed1342 0x10602480190afe)))) (q (q (q (w 0x10c06b826302d9 0xacc35f80d280f3 0x1e4038801103b2 0x104279842700d2) (w 0x6a403684dd057a 0x3b44d08007001e 0xf1c02b810b0212 0x10602480190afe)) (q (w 0x4403482af19a9 0x33c0698043008a 0x42c020860d0bee 0x1b407680570212) (w 0x15fc1e389a10352 0x1c00c84dd057a 0x1060078049007a 0x18340e585f70ca1))) (q (q (w 0x50a022c9a1078e 0xf4288804502b6 0x3c0d4806d0c4a 0x143c4d083c7000e) (w 0x11600c80490082 0x2a2c2ea82d30e7d 0x9c1ac84790372 0x17dc23580390c5a)) (q (w 0x1fc10580610132 0x1a401e827900be 0x18940fa850b0a22 0x1c00781a900da) (w 0x10428789a1078e 0x17c202bc0190092 0x11e422485d50222 0x1ee40328a8b02e2)))))) (q (q (q (q (q (w 0x1b413c802706b2 0x6423589a1078e 0x58415580710c5a 0x289c06780d30086) (w 0x1b402283af00ae 0x7d40d480690c4a 0x14441e389a100be 0x3c020850f0a16)) (q (w 0x12401e80070032 0x3e00c804900d6 0xa2401ec0f90dca 0x2e01e80190016) (w 0x15f41c68e3d0199 0x1c00c88190512 0xf6007800b1816 0x77409681490139))) (q (q (w 0xf400981a10cd6 0x237a01ec00f0016 0x206461e8de112b2 0x2c605803d13fa) (w 0x1060038019001e 0x206402082890719 0x1c00c803d13fa 0xf6007800b1816)) (q (w 0x4b4263819303b9 0x1c00c8307074a 0x1e01e800f0016 0xee425b82090605) (w 0xf400386230616 0x1e00c800f0016 0x77409185e10e65 0x6340c587328017)))) (q (q (q (w 0x80c3ee8cfd0016 0x22b454581850472 0x1bc1c0400b8ada 0x86a005c0070016) (w 0x4dc278400f824e 0xa0c01c40198966 0x1064b38904807b 0x2ffa021c5bf1425)) (q (w 0xca44f84045804a 0xb540734049824a 0x178c089841680af 0xed429a829f0722) (w 0x244448f889b0fc6 0x1d04041892f107a 0x5d40e683c70c5a 0x91c14a804480bf))) (q (q (w 0x1d8c03f835a808b 0x2cd40898359008a 0x5d402a80b906e6 0x1fac43f40658572) (w 0x19450e8a1b1102 0x7341e3874f054a 0x17c23d830101de 0x246429a829e80cb)) (q (w 0xfa400189230fba 0x2a5c4ea817506b6 0x1aac3658e950d4e 0xd640e683c71372) (w 0xa5c1f240038072 0xdcc198853f06fe 0x123c29d83b5049e 0x21c43eb83ab053e))))) (q (q (q (q (w 0x241c482888d114e 0x1b2c3748e950006 0x1a9c35586a513aa 0x19401c80951372) (w 0x7341e3847b01de 0x9aa001c05f02ea 0x207202fc07f0986 0x24ec1408449083a)) (q (w 0xc944a44065875a 0x17c032806b8c92 0x1c60c1847b048e 0x24ec54381e31621) (w 0x1e601c889b0306 0x27545128a9700d6 0xe404a85e30d4e 0x247c312889b00e2))) (q (q (w 0x18b43a080831222 0xca4117406b839a 0x3384165812519be 0x125c3c082fd0bba) (w 0x91c05c843706b2 0x60c36188871406 0x130a038c0ef0082 0x22543c0871900fe)) (q (w 0x91c2998359092e 0x2764478eef113a 0x3b841db8e911439 0x1c62066ca1b10fe) (w 0x11ec49d838f00be 0xb2c0928b48819f 0x924240848319c2 0x7341f3880d05a6)))) (q (q (q (w 0x365206bc37308f6 0x130c08987930206 0x35c03f8087008a 0x2914067862f01b6) (w 0x91c02a80b906b2 0xc04038809d019a 0x1c6077806b0572 0x2f204ec06b0601)) (q (w 0x125c30887810d12 0x4cc1ac88950892 0x1fac3368027075e 0x221c44d8a030a66) (w 0xcac0c186c31c9a 0x25423d81710082 0x223c7258894804f 0x24ec75985908083))) (q (q (w 0x10415a8919115a 0x1a9c5128359034e 0x25404e802703a6 0x73407780710072) (w 0xe035800308f6 0xc00382070251 0x338410c4003839a 0x27c414a8329017e)) (q (w 0x6c04881d50226 0x38c59a401b848e 0x6c21183fd073e 0x10d435b82130682) (w 0x1b6c529848f07a2 0x242c1f186e90d4a 0x209c05c835906e6 0x22341db88c1120e))))))) (q (q (q (q (q (q (w 0x6e489853d0a72 0x29d4010817f0741 0x1a944b686db00e6 0xf444bc8bb90dd2) (w 0x29ec16c82d5091e 0x2541ac890b04f6 0x14e429e801b0072 0xc0448983b70fd6)) (q (w 0x241c413847b1d1a 0x9e44538911111a 0x7340358003120a 0x91c02f80648007) (w 0x20c316847b0c92 0x2a5c32480788037 0x178c35389d5144a 0x60c316801b0072))) (q (q (w 0x19fc398401b9b5a 0x44c0a08139136a 0x9e123876300be 0x1da40a48b330fc5) (w 0x178c35389d5144a 0x25241db80270072 0x161c3a0808311b2 0x6c0c1847b0c5a)) (q (w 0x161a00dc0031b5a 0x6e00d8041800e 0x1f2a032c8870291 0x2e41b980650d16) (w 0x1f2a032c8951106 0x25472d806b8292 0xc0444e80650072 0x221c44a8a031dde)))) (q (q (q (w 0x196001801b06b2 0x1ddc038c1130ec5 0x2e40f98373076e 0xae40c181cd00aa) (w 0x11240f68e5880e7 0x286c77085f3018a 0xd6423d830100e6 0xe0c144806680e7)) (q (w 0x36c18081a7101a 0xad4456893b0c5e 0x1940398039012a 0xd6423d81cd01de) (w 0x8ca032c0030036 0x15f42ae88550d7a 0x1940038129000a 0xc0e6801b06b2))) (q (q (w 0x7bc0df87b28037 0x229c46081cd04da 0x5d4038832080cb 0x1ba4352814900e7) (w 0x19405c8373169a 0x37341808913076e 0x244431688c11d1a 0x6c453888d0006)) (q (w 0x9ec0a485f480f3 0xedc03c8039012a 0x23046e683011226 0x242c03288a7111a) (w 0xc488862d06b2 0x180429840038036 0xc541b9825a8037 0x257c35389d50eee))))) (q (q (q (q (w 0x1960c183b700e2 0x29141ac8049042d 0x2e467085dd0596 0x161a024c2fd048e) (w 0x14d414f8ec50a4e 0xc2c440718306 0x246608858680f3 0x1ec31c409d848e)) (q (w 0x10ac22f87591d92 0xebc1698bf280f7 0x3a1c73c807b1df2 0x24ec54380710fc6) (w 0x161c497883d123e 0x60c01c81cd0c5a 0x1e404e8dad0e82 0x1462038c649075a))) (q (q (w 0xc03c80710a2a 0x1cac15d40718106 0x13dc01c851b17ce 0x8c40c18065076e) (w 0x1d0448f889b1292 0x1e403dc62d0b0e 0x77c0a2409d80e2 0x27428a8587017b)) (q (w 0x15f203cc0790006 0x1e425d409d8eb2 0x3042038c08300e2 0xd8c7814079842a) (w 0x35e0388300819f 0x39e47881c50fd5 0x19c13d83830e01 0x52414488e90fa6)))) (q (q (q (w 0xe407388e306b2 0x23bc45c80651e26 0x27a445188f1076e 0xc0e688890bda) (w 0x205a076c0d700e2 0x205a07cc07d015a 0x223a081c9831d92 0x11a43978be7013a)) (q (w 0x3e401c81030f02 0x8c4215854709ee 0x227444188151122 0x1c406b80ed06b2) (w 0xb4c3348a7c81f3 0x280a081cd05147e 0x2b410d40f981f2 0x2c5203ec07d0502))) (q (q (w 0x1054223807f08fe 0x117c4be8487081e 0xd6404e40ad8856 0x3b41ac80ad020f) (w 0xa52084c0f900e2 0x291c08188430226 0x1541b9825d00ca 0x40e15c82470172)) (q (w 0x4141f980cf13f1 0x3a1c42889e7076e 0xe473486d704f6 0x3e408480db0206) (w 0x1c406b80ed06b2 0x2c4a067c0ed14be 0x289409382c51cda 0x264c25186a715d2)))))) (q (q (q (q (q (w 0x111c03f80b30582 0x25f424381cf08a6 0xd64215823108be 0xac416983e68167) (w 0x289c2878ef900fe 0x60c11883590166 0x35c0388eef1436 0x2672059c0cf01da)) (q (w 0x3a059c0b3019e 0xb042518ae91696 0x73c223807f0b6a 0x117c4be80b7090e) (w 0x3e2158231039a 0x104c777809d0826 0x33c05980ed00e2 0x36d4038c0cf133a))) (q (q (w 0x151c03e409d8602 0xd646e6807d8856 0x9ba059c8e11b6a 0x1fc4148a7b1306) (w 0x151c01c8487016e 0x373445381cd0856 0x242c059803904f6 0x244c1db8db506b2)) (q (w 0x223400188e1013a 0x1c47468071114e 0x11ac0df82c880e3 0x2760e6856f1172) (w 0x27e2059c04100e1 0x6fc21040cf800e 0x1c0fb8359019e 0x27405981e714be)))) (q (q (q (w 0x4a436b800300e2 0x1c4ce8071000e 0x198451e400380e2 0x12544f64071808a) (w 0x2ce6d7809d8b12 0x2766d780030139 0x1a942f180730071 0x1f8c1da85af0dd2)) (q (w 0x25042c3814911b2 0x36b42c4862d11b2 0x36d4041809d0006 0x1c6053807080e7) (w 0x15d4018852f0881 0x14c24e872f0ea6 0xec42d7403185c2 0x1a9413986e90062))) (q (q (w 0x1fc4c98da107ce 0x1c401c82e1144e 0xeb432e85bd130a 0x13c0c1807b09ee) (w 0x244446c891f0462 0x161c4f6892f107a 0x36b403980030c5a 0x13c18785988063)) (q (w 0x18b42c382310856 0x1cc001803100e3 0xc63a080410106 0xad401c806507e9) (w 0x24dc4a08efd0c62 0x23ac44b890d06b2 0xe2039c0310006 0xedc1ae407b808a))))) (q (q (q (q (w 0x1ba424a88c50b5e 0x276108895f0d4a 0xca423a80990431 0x2ffc4f88045085a) (w 0x32f415a8039048e 0x285c1ac84951232 0x36c1a9809d0226 0x27610889510c5e)) (q (w 0xedc067c30111e1 0x22e437485af01af 0xc7413a86d481db 0x22c588821d01c6) (w 0x23a4022803905c2 0x1fc00e811306b2 0x1a9436d899312be 0x254404e881f01da))) (q (q (w 0x287204ec3530422 0x1cc18b809d0c52 0x5d204ec0030062 0x6bc03540ed8292) (w 0x124407681d10d4a 0x226c40a8891110e 0x2740398301113a 0xb6c1cb406b8062)) (q (w 0x27c4216825d084a 0x3e61238bff052a 0x107427a80ed0989 0x14c384871f1b76) (w 0x3e401c8ee305c2 0x2254224806b0226 0x221c44888151406 0xd640018073039a)))) (q (q (q (w 0xa92035c031013a 0x29144f385af0292 0x1cc12380650602 0x1960358031013a) (w 0xed401d86f70fb9 0x2546e08b571b42 0x19401c82b505c2 0xd6403986a50dd2)) (q (w 0x1ac1a98031013a 0x1fc089804480cb 0x178c4c9895f0072 0xe2032c06b00ca) (w 0x44c13d806b81f2 0x1a9436d895f0742 0x23a406b85af0dd2 0x22e444485ed1e26))) (q (q (w 0x1cc00181cd00ca 0x196018809d06b2 0x175c67082d304c1 0x5044898829076e) (w 0x91c07c83010272 0xd644858911111a 0x5d437b891281af 0x9ec53d8229076e)) (q (w 0x35c01c82e1012a 0x2384446890b1b9a 0xd64001807300ca 0x1f8a032c031013a) (w 0xa840a482b10872 0x1a9404286e91dc2 0x21643f88d9133a 0x4643df8a070b01)))))))) (q (q (q (q (q (q (q (w 0x2160c1887f010a 0x14dc5d382a11dc1 0xed40c18d95166a 0x2c4c26080de81af) (w 0x9dc4e787110bde 0x45c27b86e904fe 0x15dc21c8701022a 0x112415082b10f4a)) (q (w 0x1f24408886b0306 0x1a5c44040df818a 0x3143e480d701be 0x1124042863110d6) (w 0x27a44cd80c91dde 0xd6403285f31d1a 0x1960188073013a 0x10ac2d2835f0159))) (q (q (w 0x1ce44b8f090462 0x2dc3c080a1102d 0xd7c03e84a1090e 0x8c421585470b4a) (w 0xd62042c88f1406 0xfdc118409d8062 0x16422582a68143 0x1141678a7d00c6)) (q (w 0x12843cc80a7147a 0xebc0e6824700fa 0x1ba42d783b50fc6 0x261a02cc8d90d4a) (w 0xe454382e1003e 0x16bc1d983b100b2 0x1aac35286cb0dd2 0x236441e892f06a6)))) (q (q (q (w 0x22c1fe809a803f 0x36c01c84e1023a 0x1fc00e8a27008a 0x7c1c889950226) (w 0x214497883d123e 0xc018806500e6 0x36a00fc09d039a 0x27400f862f015a)) (q (w 0xc0e68073010a 0xe200fc0650062 0x289c03e807f04a2 0xd4c44b8f09126e) (w 0x44c1b6405986b2 0x1b141708a49046e 0x143c03f80390bd6 0x280c1188a2700fa))) (q (q (w 0xc044a4407386b2 0x1145434085876e 0x257c1d0807f0226 0x1ba435286db1326) (w 0x60c46c80850b5e 0xb841c183e6810b 0x143c03f803900ce 0x36c1188a2700fa)) (q (w 0x1cc0c180850c5e 0xc00f835900b2 0x308a00fc0650062 0x1fc029897d0e8a) (w 0xe4170827b144e 0x160c1af890b00fa 0x3734118842b0b4a 0x209c483888d121a))))) (q (q (q (q (w 0x1940188003003e 0x26143188b94803f 0x3a029ca1d1dfa 0x3a344ce805309ca) (w 0x14e1808ee0801f 0x281c03f82b1101a 0x16941af800f144e 0x26747778b970462)) (q (w 0x19401880031d1a 0xd64456400f803e 0x229c1a98055056a 0xc44518a1b1106) (w 0x149c128401f801e 0xd4c050835f115a 0x18bc06d405980aa 0x220c453803100b2))) (q (q (w 0x7c001800f1166 0x302001c00f1436 0x18bc4fc88d9037e 0x73400280070252) (w 0x38cc0e0400f83ee 0xbbc031806d054e 0xb3c53e8a3d008a 0xc4007401f848e)) (q (w 0x29c00f400f8006 0x4a400786d6803f 0x112001c003000e 0x1162007c2470036) (w 0xdec33e801b88a2 0x1164fb80318916 0x192c610823b1291 0x123c217405985fa)))) (q (q (q (w 0x19e32a800280cb 0x35a2039c0430071 0x10c015821b00c6 0x18e5a985868057) (w 0x1cd2042c3ad01ee 0x5cc3038027150e 0x161c4a487e306ce 0xa94045c1cd0c5a)) (q (w 0x19c0018dad010a 0x192c2b540858a5a 0x2ca04dc40d0816 0x20c001809b010a) (w 0x24ec04a8a74810b 0xeb4031409b91de 0x23142c888dc80c7 0x18a04ec88711b2))) (q (q (w 0xa0401c406380ce 0x24ec4a4842700a2 0x161c4f6892f123e 0x20c0a583ad0c5a) (w 0x154c04e815700c6 0x14b40338003010a 0xa031c1cd0926 0x3c9448f40858c96)) (q (w 0x214152862d0116 0x34a042c0671b5a 0x1b603682fd0132 0x387c01880210715) (w 0x1b3c3578b4d0136 0xd143b8817b0de6 0xb542ff85d50cce 0x25453d82d305b2)))))) (q (q (q (q (q (w 0x12c0368039150e 0xb8c5a18e790e62 0xd4c2ba84f7092e 0x24bc31985890b0e) (w 0x18b44a483b7107a 0x308416b40218c96 0x19941b982d30c0e 0x1a143b48b4d16ae)) (q (w 0x8439787250de6 0x18b44a483b71276 0x13b407e40218c96 0x754089800e8097) (w 0x1c2437986af00b2 0x12c295844708fa 0x91c0b8841d00be 0x3e0e680270502))) (q (q (w 0x16c034807501a1 0x664080845500c2 0x11c40cd81ce804f 0xa4171819508ba) (w 0x1945e140298e62 0x1a403b8011065e 0xa401384ab0a52 0x29ec73c82d316c2)) (q (w 0xe454380951c8e 0x25241db8021001e 0x1624497883d123e 0x2bd4325862d0b0e) (w 0x18c0428dad075a 0x21545bb800300ce 0x20c03380030c96 0x1162007c0410166)))) (q (q (q (w 0x122c24783fb09fe 0x3e00787408023 0x292c39883650b0d 0x19c0018457075a) (w 0xd9410a40218106 0x9e52584571822 0x3e007862d0041 0x882010c04f0b0d)) (q (w 0x2ba2007c003001e 0x115c1a1802709aa 0x12602480388053 0xeb45a982270af9) (w 0x12e31688d90b0e 0x29ec1db864b1291 0xe4543809505c2 0x226c02589410086))) (q (q (w 0xc1d6862d0b12 0x8843a08067001e 0x33e423940438006 0x33e415b404b83d2) (w 0x3c00181cd0096 0x33e4002404b8086 0xc00780430096 0x9c2c34005839a)) (q (w 0x19c1d6800314be 0x20c0018221000a 0x118a001c0030442 0xc8c01240058a6a) (w 0x5041228c9b06de 0x147c12f8be6801f 0x1a9c3528a250e46 0x38d412540258a66))))) (q (q (q (q (w 0x3541cd4043850e 0x15f2025c06f133a 0x35411040598192 0xbd2025c04b00b7) (w 0x17e54485370c0e 0x1bc20880ef05cd 0x14cc02940618096 0x1960378d9500c7)) (q (w 0x21cc03283590515 0x1bc432886d10e2 0x9dc07183a280cb 0x1c8c166801104e2) (w 0x1fc00e82f90d0a 0x2343bf871f139e 0x9424b8aeb0e32 0xe418088810a66))) (q (q (w 0xd6443c82b50892 0x194089887f133a 0x21b4438804b10e6 0x204443288750d86) (w 0x16c06a806f00c2 0x122410d80788023 0x9442238039119a 0x1fc25184b50582)) (q (w 0x289c574887110f2 0xde4215822106b2 0x21ac06a80110226 0x15d200ec06f10ca) (w 0x8c427b806f00c6 0x14e1dd80528097 0x31c05e87c910f2 0x1da4391804b0822)))) (q (q (q (w 0x1a9c35289d5144a 0x2674110887112be 0x21ac06a8011003a 0x257a00ec06f10ca) (w 0x1abc342803906ea 0x12c4c2872f09ca 0x18c44a08e8d0ada 0x1bc050835f0be6)) (q (w 0x28943b480528097 0x39642e886a713aa 0x12c20881490a1e 0x2364050835f0be6) (w 0x1bc3188e8d01de 0xde4118801d039a 0x3bbc00880d500b6 0xffc0a7401180de))) (q (q (w 0x246200ec4050812 0x1c148400b8016 0x460378011007e 0x1bc2ce82c7182d) (w 0x4408f404b86aa 0x354025899c80a7 0x4403780530fda 0x16e17d815c8097)) (q (w 0x2e8a030c0d506b1 0x194c5cf406380de 0x19603780110fda 0x17ec2d084f70509) (w 0x16c16580f117ce 0x175401c872305f6 0x2c0c138827b139e 0x1943e480ff01ca))))))) (q (q (q (q (q (q (w 0x443f68865133a 0x21c4145886d0892 0x2204110806f10e6 0x18406a80630602) (w 0x46037804b00a6 0x16e27e84f70461 0x18644d814d1291 0x24f43ee875b1215)) (q (w 0x19610d886280c7 0xe2033c28f0071 0xb4401c4069815e 0x1d6146803880db) (w 0xe203bc0a90071 0x2d401c40798146 0x22e15c830c810b 0xe2046c5850071))) (q (q (w 0xae412640999802 0x27615c8c168137 0xe2050cc5d0071 0x325401c40a384ba) (w 0x2a66708038814f 0xe2056cd290071 0x34ac01c40af9ab6 0x2d66be80388167)) (q (w 0x1bd205bc23f0071 0x177401c40c18572 0x3261178038818f 0x16d2068c9c10071) (w 0x132401c40d38572 0x37e0e4803881af 0xba205fc0bf0071 0x155c01c40e38572)))) (q (q (q (w 0x3b639c803881cb 0xe2077c4c30071 0x184c01c40f18af6 0x30e061803881ef) (w 0xe205cc0b90071 0x13ac01c40f985e2 0xd601a803881fb 0xe207fc4f90071)) (q (w 0x2fec01c41018622 0x4160eb80388207 0xe2084c2590071 0xa5401c410b9896) (w 0x45615c8e448223 0xe2021c0430071 0x1f401c402b8056 0x7e00f803880fb))) (q (q (w 0x4a2007c00f0071 0xfc0084039800e 0xcd2008c06f00a6 0x267208cc1790a6e) (w 0x18b4110804b0736 0x44037805310fe 0x12e302805e8023 0x16ca029c1010131)) (q (w 0x25dc1d2405f84e2 0xe940768306823b 0x4960088c2e8247 0x1e4080811d0771) (w 0x47616380d28203 0x47e0088003023d 0xf82093c10f02a1 0xc75241298672))))) (q (q (q (q (w 0x35c03d412d8022 0x4b4042808301af 0xeb40398082825b 0x1f4502412d825a) (w 0x4b41ac87ed00fb 0x4be08f80110006 0xc0411080cd10e1 0x44096813190ca)) (q (w 0x16342564137823e 0x4da0a2c9710287 0xd640978085101e 0x50c036412d825a) (w 0x40406b406d810a 0x10c1c480de826f 0xdc4d082ed012e 0xde09b8347148a))) (q (q (w 0x1c4d0801f078d 0x4408f803f006e 0x40408180d0803f 0xfc1a38037003e) (w 0xde08f8011025a 0xe52021c08501ad 0x19244388881094e 0x2f406d83590caa)) (q (w 0x3143e4886b10ca 0x1fb2068c11f006e 0x35e08f80110006 0x14dc1a2805f0d31) (w 0x220443885d702f2 0x35c04183010442 0x1f241da80d110f2 0x219c432887b018a)))) (q (q (q (w 0x17e01b811f0022 0x36a068c0031409 0x291401b80bd08ce 0x1ca01bc05f068e) (w 0x25c54a4073875a 0xedc13082d305d6 0x1cc180880b06ee 0xc40487ef100a)) (q (w 0x17c02a83470022 0xd1c01b806d006e 0x10c068403780be 0xdc01f80070022) (w 0x1b4097405f823e 0xdc01f834700be 0x440664037823e 0x7b202fc11f10ca))) (q (q (w 0x31424287c9088e 0xc04438888100be 0x20c06b80850442 0x47c008886710ca) (w 0xc30f405f806e 0x10e02f80430022 0xd1c02183ad0121 0xd6403e404380be)) (q (w 0x17c02180110006 0x1f4042814480fb 0x17c021834706b2 0x7c202fc0410087) (w 0xd64180801f10aa 0x10c02f80110006 0xd641a3806d006e 0x17c08f8043007e)))))) (q (q (q (q (q (w 0x202c6698590803f 0x18b450280290602 0x1fc43fa88090fda 0x47c00880030fde) (w 0x28140148106806f 0x1fb401b87fd0c5a 0xc3fa8809023e 0x1c50240298022)) (q (w 0x440018029006f 0x11bc07d81dc8053 0x1954014813f15d2 0x17e1ef8d268087) (w 0x7f41ac80430b0d 0x20c08e899c8087 0x2162036c029003e 0x9c27a846f01f6))) (q (q (w 0x161c46c842b027e 0x1b402183ad0c5a 0x2c4508407d8052 0x4fc2a3832d144e) (w 0x17e56f805e810b 0x17c76989d30c75 0xa400f84df00b6 0x15c397405b8c5e)) (q (w 0xedc02d8be716c6 0xc0411089e71b9a 0x18bc49788b31d9a 0x21406d89f91406) (w 0x44021806d00fa 0x15e014801f023e 0x2c416380850139 0x18b431780db144e)))) (q (q (q (w 0x11da02dc029003e 0x16c46c8057017a 0x294c6d5848480bf 0x2d5c53d86e900fe) (w 0x2144f383b70bae 0x250403882e10602 0xb4c20c406d9276 0xce477c87e30366)) (q (w 0xeb42c38b53004e 0x2acc5de407191b2 0xedc6a981b3068a 0x88421d89e70672) (w 0x1b40388301010a 0x22cc46c805f1d9a 0x15c02d889b10fe 0xa400f811f0022))) (q (q (w 0x58c4ee8d26803f 0x47c01f8011067e 0x34443c8806480af 0x4ac595405f95be) (w 0xe1a036c3a5060e 0x1b468887910a2a 0xd62036cadf08f6 0x2c943df40718082)) (q (w 0x1f8c0ff81fb014a 0x7402f805b1166 0x7c01f80290022 0x12ec30c401d823e) (w 0xb7411383870b42 0x15f457e80ab0196 0x15fc28c82f310aa 0x1b4021801d0a2a))))) (q (q (q (q (w 0xa400f803f15be 0x7623d811f0022 0x2e3433284a50899 0x7e485806308ca) (w 0x7400880031871 0x10e00e81248053 0x16e00e811f1745 0x95402fc4950b11)) (q (w 0x7409f83470a62 0x16e014805b0b0e 0x18e00e811f1731 0x14c2036c12b0165) (w 0x36ba03ec13f068e 0x7402f405b80b6 0x74359888880bf 0x2143548bf2810b))) (q (q (w 0x7400888891cc2 0x2461d48c96810b 0x29ea02fc05f13d9 0x192c49083b71806) (w 0x223c33889a500fe 0x47c43980111152 0x2fcc2f28920812f 0x1f640c783b50096)) (q (w 0x12f404b8091120a 0x47c439801d111e 0x4445482e10052 0x190402d805f1236) (w 0x10b403b80f080b7 0xd1c08480b500f6 0x3a02fc13f06b2 0x1dc66f400f80d2)))) (q (q (q (w 0x4fc084807b00d2 0xa402d84dd00c6 0x7424a8f1280c7 0x1dc10c406380c6) (w 0x1a603d83f900d2 0x23944748051019d 0x16c1ac801d1112 0x10e24a80630086)) (q (w 0x21ec02d805f1e11 0x146014811f0086 0x325a02fc13f00d1 0x68c5784063803a) (w 0x24602d822080f7 0x143ef885d06c1 0xd6449b8edd0892 0x16c0318091121a))) (q (q (w 0x95444b8011115e 0x10c43d801d11d6 0x10e0288029023e 0x11c5ab873d0b89) (w 0xb4c13883011242 0x2a448c858312e2 0x20b430d843300ee 0xd1c034813b027e)) (q (w 0x22a4462888f0212 0x21cc014801d0022 0xa602d811f0086 0xb845ab873d083d) (w 0xd6448c835d008f 0x223c02d8221120a 0x246c014801d11c6 0xa600880431152))))))))) (q (q (q (q (q (q (q (w 0x8dc36d85df06d1 0x87c1d386e906e6 0x10e13d82e11b82 0x7c2028c01d02ed) (w 0x4ec085405b936e 0x344407b838700c7 0x1bec42e838680ef 0x1bdc4a1409189a6)) (q (w 0x40c015861a812f 0x1e409d8135027e 0xd1c00e80b3030e 0x229c1ac810c8057) (w 0x29618f8091013b 0x1cec59240ab955a 0xddc13040b19a4e 0x2a440582d3076e))) (q (q (w 0x5041a3830100ca 0x18b4677806b0272 0x1fb440287ef0fe2 0xa408f8809140a) (w 0x2202032c0110006 0xed443c88710232 0x1f241ac82210602 0x2194062886d0106)) (q (w 0x7408f801110ce 0xed40d9841680d7 0x226c3f18655027e 0x15431680730b0e) (w 0x2fe2039c06500ee 0x1cc0848069027e 0xa400e806b0056 0x17c784402b80ca)))) (q (q (q (w 0x194015887b01b2 0x87a015c029023e 0x52435087c3076a 0xb846bd87e700b6) (w 0x20143f787f10c5a 0xa408f8809140a 0x17e01580110006 0x21c46cb817917e5)) (q (w 0x1f241108359076a 0x2194062808305c2 0x19608f801110ce 0x220c45187410155) (w 0x17c032801d0022 0x1f8a035c0290056 0x18604883a900c2 0x1da403084991cf1))) (q (q (w 0x1ba437586db139e 0xb84032894916ae 0x226c2c3801d0b12 0x1862c3839d0c5a) (w 0x148425a809f09e9 0x144039c6dd0652 0x1460328a03027e 0x17c035806106b1)) (q (w 0x1ca04fc0290056 0x1bdc7324073827e 0x11c02189e7076a 0x3734317883d1276) (w 0x24403980db1e26 0x144032801d023e 0xac02f806b00c2 0x20ba023c09f0052))))) (q (q (q (q (w 0x1ba451086db046e 0xed460281790112 0x1ce3ee87931216 0xb84021820d074d) (w 0xed46aa404384f6 0x47c04280730086 0x10942d4404385c2 0xb43d18ccf06e2)) (q (w 0x3044ef8593005e 0x4fc0218d1103c2 0x27c0238bf90442 0x194035806100a2) (w 0x17c0158029003a 0x3a41db8096805b 0x189c19e8edd14f6 0x27b478486dd06b2))) (q (q (w 0x21ec457889701b2 0x44015805f005a 0xa6014801d023e 0x23643fa862f129d) (w 0x21ac008802b8006 0xdc014c11f0052 0xc1a016c0110006 0x1b40c3897104ce)) (q (w 0xe1a017c85d0202 0xa2021cd110bc2 0x3cc15240478082 0x1b244ea83a10c5e) (w 0xd64005827b14ea 0xe1c6358237008e 0x2c940b8807f00ba 0x15c01783071a4e)))) (q (q (q (w 0x217402180390022 0x47c014803f005a 0x2b404681028017 0x2cc0c3834700f2) (w 0x1460388028805f 0xb846c1823718d5 0xdcc18982a5070e 0x2c4150807f00ba)) (q (w 0x10c0088d27164a 0x2c017809110ba 0x47c014803f005a 0x228a005c051003a) (w 0x740088883014a 0x354c0714057805e 0x18bc78989e70366 0x275c1078301054a))) (q (q (w 0x144023800b00ae 0x21740218091005e 0xe4003801d0022 0x47c014803f005a) (w 0xb6317815e8017 0x31ac3e2812b00d1 0xbe1a3805500ee 0x2fe2023c0110dad)) (q (w 0x2c014801d000e 0x214410287be8017 0x2c78440518c5e 0xe2005c029000e) (w 0x2e014800b0d7a 0xedc3f582210935 0x1fc43f788091016 0xc0400880030ffa)))))) (q (q (q (q (q (w 0x12631680488053 0x524404862d0051 0xa60088003140a 0xe6a024c0490015) (w 0x281424b87fd0442 0x202402487790c5a 0x743fb811f0fda 0xa72024c0110006)) (q (w 0x19f422740578442 0xf8c321837d0aea 0xb6439586e9091e 0x2fcc37086db05aa) (w 0x16c3fe80570742 0x20243168d7b04f6 0x743fb87ff0fce 0x1fbc3f887c3076a))) (q (q (w 0xe8202dc0110006 0x1b6c6bd827b00ae 0x1a843b286e90c5a 0x1f0c1da804900b6) (w 0x1fc43f788090052 0xc01b80110006 0x15443340038022 0x6a014c11f0022)) (q (w 0x99c0c3401b8916 0x7408f8b9e806f 0x3bc1a380828093 0x15e005800300f2) (w 0xeb40728c6b00f9 0x1241a3865500b7 0x15e001801d00ae 0xed429a817901f9)))) (q (q (q (w 0x21c43d287c90a0e 0xd1c432887310fe 0x43c063803701de 0x47c040807901da) (w 0xde01480030016 0x2dc2dc8d4515e9 0x4441fc8015017e 0x3e40468387026a)) (q (w 0xd1c00184bd0016 0xdc024834700b6 0x56001801d00ae 0xe1a01bc0110e81) (w 0x126095807b09a6 0x73c0db845b0a55 0x1ec1c380190966 0x12400e813f033e))) (q (q (w 0x20c25e85870006 0x4463140198006 0x19547664049803a 0x1e641db80579c8e) (w 0x18b444d88ef1292 0x643258049003a 0x38a00ccdaf002a 0xed429a89490c92)) (q (w 0x24440d987e30096 0x7431685891136 0x10c00c8015006e 0x36bc0018083097a) (w 0x5400e8572802b 0x24400140159b5e 0xe7402589488033 0x10c44d89110fc6))))) (q (q (q (q (w 0x20c42e862d0b0e 0x5404180190006 0x44405183968033 0x161c32a813f016a) (w 0x541c280830022 0xed402b40498006 0x1e640248cf90fc6 0xdc316889b11de)) (q (w 0xde00a8019003a 0xed420b813f0b0d 0x22cc03b81b30fc6 0x20c008862d1136) (w 0x161a024c003006e 0x252200ac0150292 0x391c0258ecd0c92 0x1e6400a87e3076a))) (q (q (w 0x226c45988ef1222 0x7400880490c5a 0x1e8200ac0370032 0x206405381bf040a) (w 0x344407b809900a6 0x47c01f80630022 0x4409140198006 0x6600c80030016)) (q (w 0x317a00ac0410029 0x10a01bc01d0022 0xe1a021c00310ba 0x4fc00a80ff001e) (w 0x44098400f8006 0x882024c015023e 0x541ac404b802a 0x27e42828f1280a7)))) (q (q (q (w 0x5400e8109001e 0x3e02480430006 0xde0248043006d 0x23bc47883b701cd) (w 0x393a02bc01d1112 0x32a202dceb30362 0x340c1db805b0fd6 0x16e00e805718a2)) (q (w 0x24843c780f51231 0xd6402d888f11c6 0x74021800f006e 0x12c02480150602) (w 0x13f44238e64801f 0x4fc1698dcd1406 0x28408284bf0256 0x1541a3835900d2))) (q (q (w 0xc00580150212 0x220c04e88a2806f 0x15600a801d0022 0x16e44d87eb1139) (w 0x244c304803b0009 0x6cc07140058fca 0x143f589110077 0x14c05d805700b6)) (q (w 0xa943a7803700aa 0x124180804b001e 0x1600a801d0022 0x1400e804b00b1) (w 0x229c09488ac801f 0x4444188a30052 0xc0442a8221003a 0x54005800506b2))))))) (q (q (q (q (q (q (w 0xd64180841a8053 0xde002800b002a 0x1da431783bb003d 0x280c73286db139e) (w 0x1bac06d89e71b9a 0x1a41f1813f0dd2 0x47c05c810906e6 0xa94014822106b2)) (q (w 0x2c00a8301006e 0x3e0088003001e 0x14110801d0735 0x14dc0714005802a) (w 0x280c732862f02f2 0x36c78989e71b9a 0xdc152800f000a 0x4418083590442))) (q (q (w 0xb2002c015003a 0xfc01c80110086 0x38a007c005023e 0xa943a785610c5e) (w 0x5c418083590176 0x3c18385651a4e 0xe400e80110032 0xfc00a80030096)) (q (w 0xe2007c11f000a 0x6fc0218051008e 0xfc0078039000e 0xba00cc11f000a) (w 0xfc001800f024e 0xe005811f000a 0xea005c0150601 0x3c4c6e68a030c5e)))) (q (q (q (w 0x2c152857d0a5a 0x3c1ac80190006 0x1400380390096 0xe00a801d0022) (w 0x47c001802b10d5 0x161cc80038022 0xa003c64d0005 0x19c001400b8cae)) (q (w 0x460d28002801f 0xa00ac1a10005 0x140c44019833a 0x7632c8002800b) (w 0xa00fc6e50005 0x1d40014029807a 0xb660580028057 0xa017c16f0005))) (q (q (w 0x19dc00140378126 0xf606180028077 0xa01ac0350005 0x1dd4001403f987a) (w 0x10e041801e8007 0x3092023c5330885 0xd1c537842d009a 0x161a024c0430006)) (q (w 0xeb457a802f0192 0xd1c00780290056 0xf2007c0430092 0x10c00789710c5a) (w 0x46c161400f803e 0x1abc5b9808e8053 0xb6401883d88057 0x1ba4391801b05aa))))) (q (q (q (q (w 0x8f413e82c28063 0xf608b86c10302 0x2eec35d823d0051 0xdec5db402985b2) (w 0x6c39786f30052 0x38408b82d9007a 0xc435281d31c3e 0x6e018896d012a)) (q (w 0xcdc1df82530089 0xc600e89108053 0x13cc20e85010892 0x20f433e845909ee) (w 0x7543528723125e 0x741c7403d812a 0x247c01e833b0087 0x1ba435387691292))) (q (q (w 0x3c04a81d50d4a 0x960128030807b 0x6c3df81330079 0x1d041a982d505b2) (w 0x247c497883d00de 0x18b449d80071292 0x3c04185870016 0x26d40148a48807b)) (q (w 0x1a94391803d1b86 0x3c04a835303aa 0x24bc41e806f0e82 0x1c3168949123e) (w 0x150400240298106 0x13dc02340058a66 0x11246dd86110e06 0x14018c031012a)))) (q (q (q (w 0x1a6c09080010046 0x6c0898bc30d22 0x24ec497883d1292 0x6070800f06a6) (w 0xb0c30785c11b75 0x13cc11b84a3083a 0x1c0c3aa836f09e2 0xdcc19884f70d9e)) (q (w 0x29843e387710ece 0x18841de80430cca 0x247c00780950002 0x6089893b1292) (w 0x254000802503a5 0x44c4a4891f001e 0x13cc20e80308003 0x247c021857509ee))) (q (q (w 0x254015872f1292 0x24ec01481130002 0x18cc2c387410016 0x20c003806f0c5a) (w 0x5243f14001801e 0x252449d89111cb6 0x2c00e862d0b0e 0x1c00780950002)) (q (w 0x82000c61f0b12 0x16000800b075a 0x247c4888be71291 0x14742518b148037) (w 0x25f422f8447082a 0x6c1c78723139e 0xeb45a9842b000e 0x24442c3823109ee)))))) (q (q (q (q (w 0x1424065401b8c5a 0x8c40138b530036 0x2c1d685870856 0x10400080050106) (w 0x1621880ea8003 0x2409e8ca101d5 0x142e64009803a 0x640088015027e)) (q (w 0x34a002c58706a6 0x46007800b075a 0x39e42c4849913d9 0xdbc55a802e802b) (w 0x288411b8af506e2 0x25243f182df0782 0x1c00a862d1cf2 0xb401f807f193a))) (q (q (w 0xeb409f89a50076 0x400580830b0e 0x26740088015801e 0x2ad40458ef88023) (w 0x2bfc5088037009e 0x2db41d6800f027e 0x442c3801d0002 0x161a005c00b002a)) (q (w 0x26000800b0012 0x24693803303b9 0x2606a80410002 0x400480050105) (w 0x1a8c0ea4001803e 0x260068000800b 0x2005c4090001 0xffc000400d8806)))) (q (q (q (w 0x462068000801f 0x2009c0130001 0x10040004015802e 0x2400a8216802f) (w 0x5406e40198026 0x1362009c0090026 0x18cc00088bd0c5a 0x7a009c013003e)) (q (w 0x6e45e80158c66 0x3c0008b150229 0x2e00680110016 0x22f2006c0af057d) (w 0x2e00a80010016 0x237427b81130009 0x1fd400382bd142e 0x230445e8039118a))) (q (q (w 0x32002c001003a 0x4c45c807f010e 0x1e00c80090002 0x2c00380150009) (w 0x7a002c0010fea 0x1445e84d90c5a 0x26a002c0150002 0x240028015129e)) (q (w 0xe000800f0006 0x1400180350035 0x25f445e40038002 0x5400080170006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h59 h80 h95 h115 h124 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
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
  have good : Claims4 f s2577287 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3974,(R u1 Z8 1),(R u1 Z8 1)⟩,Z792,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z302,Z4049,Z302,Z302⟩,Z1048,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3335⟩,⟨⟨Z459,(R Z4122 u124 124),Z459,Z459⟩,Z1223,Z2236,Z3661⟩,⟨Z633,Z1412,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R Z900 u2 2) 18),Z1777,Z2972⟩,⟨⟨Z333,Z4066,Z333,Z333⟩,(R u18 Z1095 18),(R u40 Z2031 40),Z3456⟩,⟨⟨Z536,Z4140,Z536,Z536⟩,Z1264,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z658,(R (R Z1471 u31 31) u61 61),(R u115 Z2630 115),Z3921⟩⟩,⟨⟨⟨Z176,Z4015,Z176,Z176⟩,Z951,(R u98 Z1840 98),(R u59 Z3080 59)⟩,⟨⟨Z352,Z4084,Z352,Z352⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2122 34),Z3506⟩,⟨⟨Z558,(R Z4163 u124 124),Z558,Z558⟩,(R u82 Z1316 82),Z2345,Z3806⟩,⟨(R Z718 u80 80),Z1516,Z2719,Z3939⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4032 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),Z1904,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1191,(R u59 Z2180 59),Z3595⟩,⟨Z606,Z1370,Z2375,Z3861⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2778,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3979 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,(R u98 Z1730 98),Z2922⟩,⟨⟨Z310,Z4053,Z310,Z310⟩,Z1057,(R (R Z2010 u111 111) u119 119),Z3375⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,Z1227,Z2250,Z3688⟩,⟨Z643,Z1423,Z2539,Z3906⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z906 82),Z1781,(R Z3013 u124 124)⟩,⟨⟨Z340,Z4070,Z340,Z340⟩,(R u82 Z1109 82),Z2088,Z3463⟩,⟨⟨Z543,Z4146,Z543,Z543⟩,Z1277,(R u125 Z2319 125),Z3761⟩,⟨Z668,(R u125 Z1492 125),(R (R u115 Z2644 115) u123 123),Z3925⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4019,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u115 Z962 115),Z1866,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z385,Z4090,Z385,Z385⟩,Z1167,(R u34 Z2137 34),Z3538⟩,⟨⟨Z564,(R Z4167 u124 124),Z564,Z564⟩,(R u82 Z1325 82),Z2359,Z3814⟩,⟨Z722,Z1529,(R (R Z2726 u55 55) u61 61),Z3944⟩⟩,⟨⟨⟨Z244,Z4036,Z244,Z244⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R u125 Z3212 125)⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1199,Z2200,Z3614⟩,⟨(R Z613 u80 80),(R (R Z1389 u95 95) u123 123),Z2380,Z3874⟩,⟨Z780,Z1643,Z2783,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R u125 Z2945 125)⟩,⟨⟨Z318,Z4057,Z318,Z318⟩,Z1065,(R u40 Z2017 40),Z3428⟩,⟨⟨(R Z510 u66 66),(R Z4131 u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1231,Z2258,Z3706⟩,⟨Z648,Z1432,(R u34 (R u18 Z2560 18) 34),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z912 82),(R u115 Z1792 115),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z344,Z4076,Z344,Z344⟩,(R u82 Z1119 82),Z2102,Z3488⟩,⟨⟨Z547,(R Z4150 u124 124),Z547,Z547⟩,(R u18 Z1290 18),Z2331,Z3765⟩,⟨Z695,Z1501,Z2665,Z3929⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),Z1881,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z402 u104 104),Z4096,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3553⟩,⟨Z588,(R u82 Z1332 82),Z2364,Z3830⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,(R u125 Z2744 125),Z3948⟩⟩,⟨⟨⟨Z277,Z4040,Z277,Z277⟩,Z1023,(R u98 Z1938 98),Z3318⟩,⟨⟨(R u65 Z440 65),Z4113,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R (R Z2219 u111 111) u123 123),Z3618⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),(R u40 Z2450 40),Z3879⟩,⟨Z784,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2801,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3988,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2958⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,(R u18 Z1077 18),(R u40 Z2021 40),Z3446⟩,⟨⟨Z518,Z4136,Z518,Z518⟩,Z1247,(R Z2273 u124 124),Z3735⟩,⟨Z653,Z1447,(R u98 (R u82 Z2586 82) 98),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z146,Z4011,Z146,Z146⟩,Z922,(R u98 Z1827 98),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z348,Z4080,Z348,Z348⟩,Z1129,Z2114,Z3496⟩,⟨⟨Z554,Z4159,Z554,Z554⟩,(R u18 Z1302 18),Z2341,Z3799⟩,⟨Z706,Z1509,(R u115 Z2680 115),Z3935⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,Z995,Z1894,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z406,(R Z4100 u124 124),Z406,Z406⟩,Z1187,(R u98 Z2161 98),Z3582⟩,⟨Z595,(R u59 Z1351 59),Z2369,Z3854⟩,⟨(R (R Z771 u80 80) u95 95),Z1548,Z2757,Z3952⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,Z1037,(R Z1955 u104 104),Z3325⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z2229,Z3635⟩,⟨Z628,Z1404,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3897⟩,⟨Z788,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3976,(R u1 Z9 1),(R u1 Z9 1)⟩,Z793,(R u98 (R u65 Z1694 65) 98),Z2912⟩,⟨⟨Z305,Z4050,Z305,Z305⟩,Z1051,(R (R Z2006 u104 104) u111 111),Z3337⟩,⟨⟨Z460,Z4123,Z460,Z460⟩,Z1224,Z2240,Z3680⟩,⟨Z634,Z1413,Z2488,Z3903⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z901 82),(R u115 Z1778 115),Z2977⟩,⟨⟨Z334,Z4067,Z334,Z334⟩,(R u82 Z1103 82),Z2064,Z3458⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,Z1265,(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨Z659,(R (R Z1473 u31 31) u61 61),(R u115 Z2636 115),Z3922⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u115 Z952 115),(R u98 Z1841 98),(R u59 Z3081 59)⟩,⟨⟨Z353,Z4085,Z353,Z353⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3508⟩,⟨⟨Z559,Z4164,Z559,Z559⟩,(R u82 Z1319 82),Z2356,Z3808⟩,⟨(R Z719 u80 80),Z1525,(R (R Z2721 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),Z1905,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4105,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1192,(R u59 Z2184 59),Z3596⟩,⟨Z607,Z1375,Z2376,Z3866⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2779,(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,(R u98 Z1731 98),(R u59 Z2928 59)⟩,⟨⟨Z314,Z4054,Z314,Z314⟩,Z1059,(R u40 Z2013 40),Z3422⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,Z1228,Z2253,Z3697⟩,⟨Z645,Z1425,Z2541,Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z907 82),(R u115 Z1789 115),(R Z3017 u124 124)⟩,⟨⟨Z341,Z4072,Z341,Z341⟩,(R u82 Z1113 82),Z2091,Z3464⟩,⟨⟨Z544,Z4147,Z544,Z544⟩,Z1282,(R Z2324 u111 111),Z3762⟩,⟨Z669,(R u125 Z1493 125),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3926⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,(R u115 Z963 115),Z1868,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z391,Z4093,Z391,Z391⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3540⟩,⟨Z565,(R u82 Z1328 82),Z2361,Z3817⟩,⟨(R Z723 u80 80),Z1538,(R u125 Z2731 125),Z3945⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4037,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1011 82),(R u34 Z1924 34),Z3222⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1202,Z2205,Z3615⟩,⟨(R Z614 u80 80),(R (R Z1390 u95 95) u123 123),Z2381,Z3875⟩,⟨Z781,(R (R Z1653 u80 80) u95 95),Z2793,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3984,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),(R u125 Z2955 125)⟩,⟨⟨Z319,Z4058,Z319,Z319⟩,Z1071,(R u40 Z2018 40),Z3432⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1234,Z2262,Z3716⟩,⟨Z650,Z1437,(R u34 (R u18 Z2561 18) 34),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z914 82),Z1794,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z345,(R Z4077 u124 124),Z345,Z345⟩,(R u82 Z1120 82),Z2103,Z3489⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,(R u18 Z1293 18),Z2332,Z3771⟩,⟨Z702,Z1502,(R Z2670 u51 51),Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4024,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z972 18),Z1882,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4097,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1182,(R u98 Z2157 98),Z3559⟩,⟨Z590,Z1341,Z2365,Z3832⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,(R Z2749 u119 119),Z3949⟩⟩,⟨⟨⟨Z281,Z4041,Z281,Z281⟩,Z1025,(R u98 Z1948 98),Z3319⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z621,Z1394,(R u40 Z2453 40),Z3881⟩,⟨Z785,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2804,Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2962 u123 123)⟩,⟨⟨Z330,(R Z4063 u124 124),Z330,Z330⟩,(R u18 Z1081 18),(R u40 Z2026 40),Z3447⟩,⟨⟨Z519,Z4137,Z519,Z519⟩,Z1248,(R Z2275 u124 124),Z3738⟩,⟨Z654,Z1455,(R u98 (R u82 Z2587 82) 98),Z3917⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,Z934,(R u98 Z1828 98),(R u59 Z3073 59)⟩,⟨⟨Z349,Z4081,Z349,Z349⟩,Z1132,Z2115,Z3498⟩,⟨⟨Z555,(R Z4160 u124 124),Z555,Z555⟩,(R u18 Z1303 18),Z2342,Z3800⟩,⟨Z714,Z1510,(R Z2699 u124 124),Z3936⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4029,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),Z1900,(R u125 Z3175 125)⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1188,Z2166,Z3589⟩,⟨Z599,(R u59 Z1356 59),Z2370,Z3855⟩,⟨(R (R Z772 u80 80) u111 111),Z1551,Z2761,Z3954⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,Z1038,Z1958,Z3327⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,Z2230,Z3637⟩,⟨Z630,Z1406,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3899⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3977,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z794,(R u98 (R u65 Z1695 65) 98),(R u59 Z2915 59)⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,Z1052,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3339⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,Z1225,Z2241,Z3682⟩,⟨Z637,Z1418,(R Z2512 u51 51),Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3996,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),Z1779,Z2978⟩,⟨⟨Z335,Z4068,Z335,Z335⟩,(R u82 Z1107 82),Z2065,Z3460⟩,⟨⟨Z541,Z4144,Z541,Z541⟩,Z1273,(R u125 Z2308 125),Z3759⟩,⟨Z660,(R u125 Z1480 125),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3923⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z960,(R Z1850 u104 104),(R Z3097 u64 64)⟩,⟨⟨Z380,Z4086,Z380,Z380⟩,Z1158,(R u34 Z2126 34),Z3517⟩,⟨⟨Z560,(R Z4165 u124 124),Z560,Z560⟩,(R u82 Z1322 82),Z2357,Z3809⟩,⟨(R Z720 u80 80),Z1527,(R (R Z2722 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1196,(R u59 Z2186 59),Z3602⟩,⟨Z611,Z1381,Z2378,Z3868⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),Z2781,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),Z2932⟩,⟨⟨Z315,Z4055,Z315,Z315⟩,Z1063,(R u40 Z2015 40),Z3424⟩,⟨⟨(R Z506 u66 66),Z4129,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1229,Z2254,Z3703⟩,⟨Z646,Z1426,(R u34 (R u18 Z2551 18) 34),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z909 82),Z1790,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z342,Z4074,Z342,Z342⟩,(R u82 Z1114 82),Z2093,Z3465⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,Z1286,Z2329,Z3763⟩,⟨Z670,(R Z1494 u95 95),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3927⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4021,(R u1 Z195 1),(R u1 Z195 1)⟩,Z964,Z1874,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R Z400 u80 80),Z4094,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3542⟩,⟨Z567,(R u82 Z1329 82),Z2362,Z3823⟩,⟨Z724,Z1539,Z2733,Z3946⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,(R u82 Z1012 82),(R u98 Z1936 98),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4111,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1210,Z2211,Z3616⟩,⟨(R Z616 u80 80),(R Z1391 u123 123),Z2435,Z3877⟩,⟨Z782,(R (R Z1654 u95 95) u128 128),Z2794,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R u125 Z2956 125)⟩,⟨⟨Z320,Z4060,Z320,Z320⟩,Z1074,(R u40 Z2019 40),Z3434⟩,⟨⟨Z513,Z4133,Z513,Z513⟩,Z1235,Z2267,Z3724⟩,⟨Z651,(R Z1442 u124 124),(R u98 (R u82 Z2577 82) 98),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1810 34) 40),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z346,Z4078,Z346,Z346⟩,(R u82 Z1121 82),Z2106,Z3493⟩,⟨⟨Z550,Z4152,Z550,Z550⟩,(R u18 Z1297 18),Z2333,Z3773⟩,⟨Z703,Z1503,(R Z2671 u51 51),Z3931⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4025,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z981 18),Z1887,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4098,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1184,(R u98 Z2158 98),Z3560⟩,⟨Z593,(R u59 Z1345 59),Z2367,Z3833⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,Z2753,Z3950⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,Z1027,(R u98 Z1949 98),Z3321⟩,⟨⟨(R u65 Z446 65),Z4115,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z622,Z1400,(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨Z786,Z1659,Z2859,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3992,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z887 18),Z1746,Z2965⟩,⟨⟨Z331,Z4064,Z331,Z331⟩,(R u18 Z1087 18),(R u40 Z2028 40),Z3451⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),(R u115 Z2623 115),Z3918⟩⟩,⟨⟨⟨Z172,(R Z4013 u124 124),Z172,Z172⟩,(R Z941 u51 51),(R u98 Z1829 98),(R u59 Z3074 59)⟩,⟨⟨Z350,Z4082,Z350,Z350⟩,(R (R Z1151 u31 31) u55 55),Z2116,Z3500⟩,⟨⟨Z556,Z4161,Z556,Z556⟩,(R u18 Z1305 18),Z2343,Z3801⟩,⟨Z715,Z1513,Z2700,Z3937⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4030,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),Z1901,Z3177⟩,⟨⟨(R u1 Z414 1),Z4102,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1189,Z2170,Z3591⟩,⟨Z600,(R u59 Z1357 59),Z2371,Z3856⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1606,Z2762,Z3956⟩⟩,⟨⟨⟨Z293,Z4047,Z293,Z293⟩,Z1039,(R (R Z1984 u47 47) u55 55),Z3328⟩,⟨⟨(R u65 Z452 65),Z4120,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,Z2233,Z3639⟩,⟨Z631,Z1407,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3900⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R (R Z2908 u104 104) u119 119),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R u65 Z24 65),(R u65 Z24 65)⟩,Z795,(R u34 (R Z1729 u2 2) 34),(R u59 Z2916 59)⟩,⟨⟨Z309,Z4052,Z309,Z309⟩,Z1053,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3341⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,Z1226,Z2242,Z3684⟩,⟨Z638,Z1421,(R u115 Z2525 115),Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z903 82),(R u115 Z1780 115),Z2989⟩,⟨⟨Z336,Z4069,Z336,Z336⟩,(R u82 Z1108 82),Z2076,Z3462⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,Z1274,Z2309,Z3760⟩,⟨Z667,(R u125 Z1482 125),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3924⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4018,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u115 Z961 115),Z1852,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z382,Z4088,Z382,Z382⟩,Z1161,(R u34 Z2132 34),Z3536⟩,⟨⟨Z562,Z4166,Z562,Z562⟩,(R u82 Z1323 82),Z2358,Z3813⟩,⟨(R Z721 u80 80),Z1528,(R (R Z2724 u55 55) u61 61),Z3943⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4035,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1197,(R Z2192 u47 47),Z3613⟩,⟨(R Z612 u80 80),(R Z1388 u95 95),Z2379,Z3873⟩,⟨Z779,(R (R Z1631 u31 31) u64 64),Z2782,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),(R Z2937 u61 61)⟩,⟨⟨Z317,Z4056,Z317,Z317⟩,Z1064,(R u40 Z2016 40),Z3427⟩,⟨⟨(R Z509 u66 66),Z4130,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1230,Z2256,Z3704⟩,⟨Z647,Z1428,(R u34 (R u18 Z2557 18) 34),Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R u115 Z1791 115),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z343,Z4075,Z343,Z343⟩,(R u82 Z1115 82),Z2094,Z3467⟩,⟨⟨Z546,(R Z4149 u124 124),Z546,Z546⟩,Z1288,Z2330,Z3764⟩,⟨Z694,Z1500,Z2647,Z3928⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4022,(R u1 Z200 1),(R u1 Z200 1)⟩,Z970,Z1880,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4095,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3543⟩,⟨Z575,(R u82 Z1331 82),Z2363,Z3829⟩,⟨Z735,Z1540,(R u125 Z2743 125),Z3947⟩⟩,⟨⟨⟨Z276,Z4039,Z276,Z276⟩,Z1021,(R u98 Z1937 98),Z3317⟩,⟨⟨(R u65 Z437 65),(R Z4112 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨(R Z617 u80 80),(R (R Z1392 u95 95) u123 123),(R u40 Z2446 40),Z3878⟩,⟨Z783,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2795,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),(R u125 Z2957 125)⟩,⟨⟨Z328,Z4061,Z328,Z328⟩,Z1075,(R u40 Z2020 40),Z3439⟩,⟨⟨Z517,Z4134,Z517,Z517⟩,Z1236,(R Z2270 u124 124),Z3733⟩,⟨Z652,(R Z1446 u124 124),(R u98 (R u82 Z2583 82) 98),Z3915⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,Z917,(R u40 (R u34 Z1811 34) 40),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z347,Z4079,Z347,Z347⟩,Z1126,Z2112,Z3495⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,(R u18 Z1299 18),Z2339,Z3774⟩,⟨Z704,Z1504,(R u115 Z2679 115),Z3933⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),Z1893,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4099 u124 124),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1185,(R u98 Z2160 98),Z3561⟩,⟨Z594,(R u59 Z1350 59),Z2368,Z3849⟩,⟨(R (R Z750 u31 31) u47 47),Z1546,Z2755,Z3951⟩⟩,⟨⟨⟨Z283,Z4043,Z283,Z283⟩,Z1032,(R u98 Z1950 98),Z3323⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2223,Z3632⟩,⟨Z625,Z1401,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3896⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3993,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z891 18),Z1753,Z2966⟩,⟨⟨Z332,Z4065,Z332,Z332⟩,(R u18 Z1088 18),(R u40 Z2029 40),Z3452⟩,⟨⟨Z530,(R Z4139 u124 124),Z530,Z530⟩,Z1262,(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨Z657,(R (R Z1470 u31 31) u61 61),(R u115 Z2624 115),Z3919⟩⟩,⟨⟨⟨Z175,(R Z4014 u124 124),Z175,Z175⟩,Z948,(R u98 Z1839 98),(R u59 Z3075 59)⟩,⟨⟨Z351,Z4083,Z351,Z351⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3505⟩,⟨⟨Z557,Z4162,Z557,Z557⟩,(R u18 Z1308 18),Z2344,Z3803⟩,⟨Z716,Z1515,Z2710,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4031,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),Z1903,Z3197⟩,⟨⟨(R u1 Z415 1),Z4103,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1190,(R u59 Z2173 59),Z3594⟩,⟨Z605,Z1369,Z2374,Z3860⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1617,Z2776,Z3957⟩⟩,⟨⟨⟨Z300,(R Z4048 u124 124),Z300,Z300⟩,Z1043,Z1997,Z3331⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,Z1222,Z2235,Z3641⟩,⟨Z632,Z1411,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3901⟩,⟨Z791,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
