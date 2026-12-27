import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128654538260526) (lf 548871) (lf 548871)) (lf 1053944579064430763) (lf 62127843434513) (lf 3547567)) (node (node (lf 29138736029715) (lf 14362083414) (lf 29138736029715) (lf 29138736029715)) (lf 3825639475) (lf 1777753) (lf 3375425)) (node (lf 14698127515) (lf 35738222026805) (lf 128658297356515) (lf 3441003)) (node (lf 417827) (lf 99135754527527676485877768) (lf 130307833233612) (lf 128653061865496))) (node (node (node (lf 1663117) (lf 133053121708086) (lf 1663117) (lf 1663117)) (lf 12684992653) (lf 50033483997203) (lf 3522841)) (node (node (lf 47830836371475) (lf 827488) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 51133398278171) (lf 3293511)) (node (lf 121508719730829) (lf 35738222010417) (lf 7047274535) (lf 3342709)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 7718199347) (lf 15369207836))) (node (node (node (lf 5301739527) (lf 13825065024) (lf 5301739527) (lf 5301739527)) (lf 35737416622121) (lf 5704933397) (lf 3309861)) (node (node (lf 84628054252200188107210772) (lf 1876092) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 120410617757850) (lf 3359063)) (node (lf 10738720918) (lf 696393) (lf 62129453998121) (lf 3383707)) (node (lf 3288670217) (lf 6241755211) (lf 942183) (lf 10604027934))) (node (node (node (lf 792721505079361672) (lf 15435874371) (lf 792721505079361672) (lf 792721505079361672)) (lf 1466419) (lf 9003002018649834406036) (lf 3162419)) (node (lf 1269787) (lf 33539064487963) (lf 121510666338508) (lf 3440993)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 130307900334251) (lf 9664593936)) (node (lf 58827026571307) (lf 1695823) (lf 68726792364093) (lf 15435874339)))) (node (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (lf 4094042157) (lf 62128917192721) (lf 3293453)) (node (node (lf 10182981059645553156114) (lf 128657222615126) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852204085) (lf 53332287332377) (lf 3506497)) (node (lf 120409073901723) (lf 68723570860085) (lf 827491) (lf 3244397)) (node (lf 434217) (lf 13490512009) (lf 62129454063665) (lf 86871887822876))) (node (node (node (lf 111062084173964) (lf 113262180548666) (lf 111062084173964) (lf 111062084173964)) (lf 1433647) (lf 120410953392339) (lf 3490077)) (node (node (lf 118208171548823) (lf 917600) (lf 118208171548823) (lf 118208171548823)) (lf 3691405351) (lf 12765561280206010400794) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1441187618913452080) (lf 128108608643271) (lf 3277175)) (node (lf 100617059377319) (lf 129206509478091) (lf 133605898215603) (lf 133051376877596))) (node (node (node (lf 3154370567) (lf 827456) (lf 3154370567) (lf 3154370567)) (lf 62125695688721) (lf 7852499029) (lf 3309863)) (node (node (lf 101715094462613) (lf 15436054630) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542169) (lf 68725987057755) (lf 3178841)) (node (lf 18144022470673) (lf 1876169) (lf 15638012073) (lf 95667175669776)) (node (lf 11879653543) (lf 5436448781) (lf 843831) (lf 10604118046))) (node (node (node (lf 936845490254913672) (lf 1015875) (lf 936845490254913672) (lf 936845490254913672)) (lf 63225878470707) (lf 5973401623) (lf 3359031)) (node (lf 32437539397651) (lf 1414163272302936090) (lf 53332555735073) (lf 3539297)) (node (lf 53330676293657) (lf 127008023109831) (lf 129758144315562) (lf 86871619387416)) (node (lf 10994736874783114616866) (lf 114363102478534) (lf 1711436585126035516) (lf 1015843)))) (node (node (node (node (lf 9740205152083120300038) (lf 117659958689846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234829) (lf 114912791199944) (lf 3522833)) (node (node (lf 116560313385109) (lf 14630518874) (lf 116560313385109) (lf 116560313385109)) (lf 12685058227) (lf 119311441764505) (lf 3195205)) (node (lf 51131384569883) (lf 35738221912093) (lf 1876195) (lf 3375473)) (node (lf 1876137) (lf 15638143177) (lf 1657386792259289136) (lf 102265050841116))) (node (node (node (lf 11611021453) (lf 12483076154) (lf 11611021453) (lf 11611021453)) (lf 97318524510375) (lf 119861130461395) (lf 3440927)) (node (node (lf 117658348617879) (lf 15436914790) (lf 117658348617879) (lf 117658348617879)) (lf 101717107957911) (lf 121510733439179) (lf 3408207)) (node (lf 2214846491) (lf 581699) (lf 127558852821190) (lf 3187075)) (node (lf 100067236446375) (lf 15772262603) (lf 133605831098546) (lf 100066161770526))) (node (node (node (lf 1216014782356914182) (lf 917568) (lf 1216014782356914182) (lf 1216014782356914182)) (lf 62126769446929) (lf 14832804051) (lf 3326251)) (node (node (lf 119307817394327) (lf 16241279088) (lf 119307817394327) (lf 119307817394327)) (lf 12416639157) (lf 68725718605853) (lf 3391835)) (node (lf 35736342749209) (lf 125358554317000) (lf 59930565173291) (lf 9664225296)) (node (lf 12416589993) (lf 15906480331) (lf 2007257) (lf 12214255651))) (node (node (node (lf 5570207763) (lf 13825253454) (lf 5570207763) (lf 5570207763)) (lf 102816619602099) (lf 119311441748167) (lf 3391803)) (node (lf 50029859659795) (lf 103916399583387) (lf 1585320401054597152) (lf 3342691)) (node (lf 88521357598865) (lf 1646665) (lf 62129722712141) (lf 10201071640)) (node (lf 129204361732267) (lf 13893189830) (lf 3195139) (lf 11677491246)))) (node (node (node (node (lf 109962438246537) (lf 15369420854) (lf 109962438246537) (lf 109962438246537)) (lf 15906218155) (lf 1728595) (lf 3211543)) (node (node (lf 17044108140551) (lf 128657491050586) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 14564368537) (lf 3342661)) (node (lf 121508719730843) (lf 103916399665309) (lf 1892455) (lf 3506545)) (node (lf 125356406571176) (lf 50033081294923) (lf 7852679219) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 12483166266) (lf 95118293082253) (lf 95118293082253)) (lf 11812593830) (lf 1744981) (lf 3178789)) (node (node (lf 48932092846103) (lf 1876080) (lf 48932092846103) (lf 48932092846103)) (lf 101167352135830) (lf 990912328639266970) (lf 3342673)) (node (lf 87971601793174) (lf 598083) (lf 127008761233574) (lf 3416479)) (node (lf 1384489) (lf 15772377291) (lf 13724904574675183108148) (lf 113260301500446))) (node (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 97318457409704) (lf 16443449557) (lf 3457327)) (node (lf 7969822190145161576596) (lf 12416622745) (lf 68725987057693) (lf 3244381)) (node (lf 53330676293663) (lf 43435608825863) (lf 1630362445917470762) (lf 9664462864)) (node (lf 15637881001) (lf 15906611405) (lf 1908921) (lf 13825064995))) (node (node (node (lf 5570256915) (lf 13825343566) (lf 5570256915) (lf 5570256915)) (lf 102266796671155) (lf 118761685926086) (lf 3277117)) (node (lf 10671595675) (lf 103366643826842) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 88521290481808) (lf 5973352521) (lf 68727060930637) (lf 119856968712216)) (node (lf 12550791339) (lf 53331750412361) (lf 3326211) (lf 11677728814))))) (node (node (node (node (node (lf 1161964990027153414) (lf 11677859886) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1417261) (lf 62128917192781) (lf 3383707)) (node (node (lf 46730922074131) (lf 14362124374) (lf 46730922074131) (lf 46730922074131)) (lf 7852171315) (lf 53332287348821) (lf 3408193)) (node (lf 120409073885339) (lf 35738222026797) (lf 133056343867619) (lf 3457387)) (node (lf 811043) (lf 14027399367) (lf 130307833233580) (lf 10201464856))) (node (node (node (lf 1400987) (lf 12214829110) (lf 1400987) (lf 1400987)) (lf 15906349229) (lf 50033618214931) (lf 3244315)) (node (node (lf 47832447049751) (lf 1876064) (lf 47832447049751) (lf 47832447049751)) (lf 3825655859) (lf 51133398212635) (lf 3424585)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 6913024071) (lf 3162487)) (node (lf 56628003266567) (lf 12175328513094859710530) (lf 134706483716307) (lf 126454307012636))) (node (node (node (lf 3154370577) (lf 14362001472) (lf 3154370577) (lf 3154370577)) (lf 62125695688745) (lf 6241853525) (lf 3326245)) (node (node (lf 84628054252200188107210760) (lf 128658296356966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558581) (lf 1810525) (lf 3424599)) (node (lf 10671571094) (lf 11953940565911115726914) (lf 13282128667113555558440) (lf 83572547584016)) (node (lf 7046832169) (lf 7315497035) (lf 942167) (lf 15369224222))) (node (node (node (lf 936836693155217544) (lf 15704342595) (lf 936836693155217544) (lf 936836693155217544)) (lf 32439284441139) (lf 1761367) (lf 3277107)) (node (lf 17044376608787) (lf 33539064422427) (lf 121510666338460) (lf 3473761)) (node (lf 53330676293661) (lf 118211393167559) (lf 129207851638955) (lf 133050571571216)) (node (lf 58827831877675) (lf 5436465227) (lf 1711436585663037532) (lf 15704342563)))) (node (node (node (node (lf 581639) (lf 12214337590) (lf 581639) (lf 581639)) (lf 3288702989) (lf 101553310987325458780586000) (lf 3211535)) (node (node (lf 99516339658901) (lf 14362214486) (lf 99516339658901) (lf 99516339658901)) (lf 4094074901) (lf 53332287234073) (lf 3522881)) (node (lf 14698373275) (lf 68723570860077) (lf 860261) (lf 3309933)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 1657386792527921232) (lf 10469269532))) (node (node (node (lf 1155085) (lf 117660227125306) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 133605092925651) (lf 3522845)) (node (node (lf 118209782161559) (lf 16241279072) (lf 118209782161559) (lf 118209782161559)) (lf 3691405335) (lf 1558296054712647706) (lf 3293515)) (node (lf 8117414155484147122316) (lf 1441187618913452064) (lf 128108608643239) (lf 3309943)) (node (lf 127005338443943) (lf 13893214411) (lf 134156727894226) (lf 10469998620))) (node (node (node (lf 5301854215) (lf 1876032) (lf 5301854215) (lf 5301854215)) (lf 62126769446957) (lf 6241820693) (lf 3162411)) (node (node (lf 119307280507029) (lf 15704391786) (lf 119307280507029) (lf 119307280507029)) (lf 35737953443865) (lf 53332555816989) (lf 3211609)) (node (lf 35736342749213) (lf 1745101) (lf 1049465172316979368) (lf 100065222246416)) (node (lf 12416524455) (lf 7315628109) (lf 712759) (lf 133051511095326))) (node (node (node (lf 7674638256168252833928) (lf 117661569302606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878437907) (lf 5839151175) (lf 3522871)) (node (lf 50029725442067) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3162467)) (node (lf 53330676293649) (lf 117661570236615) (lf 129207784521898) (lf 95667712540696)) (node (lf 10994736881380184383522) (lf 114363102478534) (lf 14020088509751603462204) (lf 100067235512366)))) (node (node (node (node (lf 92919001391241) (lf 119858981978166) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 114912791199888) (lf 3424531)) (node (node (lf 116560313417877) (lf 14630559834) (lf 116560313417877) (lf 116560313417877)) (lf 12148170901) (lf 14564384969) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 1908965) (lf 3408241)) (node (lf 1482925) (lf 15638012041) (lf 1990771) (lf 10469507100))) (node (node (node (lf 13758505101) (lf 15369453626) (lf 13758505101) (lf 13758505101)) (lf 96768768688294) (lf 133055269994707) (lf 3473695)) (node (node (lf 117659959230615) (lf 15704342629) (lf 117659959230615) (lf 117659959230615)) (lf 101717107859607) (lf 121510733439131) (lf 3457359)) (node (lf 2080595991) (lf 614467) (lf 127558852821158) (lf 3219847)) (node (lf 126455515512999) (lf 129207314800843) (lf 2007157) (lf 102265185058846))) (node (node (node (lf 1216014783430656006) (lf 16241279040) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 91882494582086001678942224) (lf 16443416787) (lf 3359023)) (node (node (lf 101715094462601) (lf 1015920) (lf 101715094462601) (lf 101715094462601)) (lf 101717107875993) (lf 68725987057749) (lf 3473755)) (node (lf 53328528793625) (lf 1630279) (lf 59930564976683) (lf 113259361976336)) (node (lf 11879653513) (lf 14832771277) (lf 2007225) (lf 12482723875))) (node (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 119311441748119) (lf 3473723)) (node (lf 50031738740763) (lf 102816351084699) (lf 12986944727638820388896) (lf 3359079)) (node (lf 88521223381137) (lf 5973286983) (lf 62129722712109) (lf 10201096216)) (node (lf 12550774955) (lf 1712209) (lf 3227907) (lf 113261375242286)))) (node (node (node (node (lf 109962438312073) (lf 126456051843126) (lf 109962438312073) (lf 109962438312073)) (lf 12685025453) (lf 50033618231379) (lf 3277079)) (node (node (lf 30238650343447) (lf 14630649946) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 14564270233) (lf 3162439)) (node (lf 121508719763613) (lf 103916399599773) (lf 7047274595) (lf 3539313)) (node (lf 1368103) (lf 58829174317131) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 133053390143546) (lf 112710479126669) (lf 112710479126669)) (lf 11745444006) (lf 5973385299) (lf 3195173)) (node (node (lf 48932092846101) (lf 16241279077) (lf 48932092846101) (lf 48932092846101)) (lf 828762948696850582) (lf 120960977617050) (lf 3162451)) (node (lf 87971601793174) (lf 630851) (lf 1908841) (lf 3473789)) (node (lf 3825541159) (lf 1053962173398221003) (lf 16443662549) (lf 117658348077086))) (node (node (node (lf 97317584773257) (lf 14630469699) (lf 97317584773257) (lf 97317584773257)) (lf 97318457409680) (lf 16443482325) (lf 3506479)) (node (lf 7969822186296669536392) (lf 12416524441) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 35736342732825) (lf 47834057990151) (lf 1630362445917274154) (lf 15369109520)) (node (lf 15637749897) (lf 14832738445) (lf 1777849) (lf 14362001443))) (node (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 133053122248883) (lf 118761685926038) (lf 3309885)) (node (lf 102815008792731) (lf 103366643761306) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 88521156264080) (lf 7047094345) (lf 68727060930605) (lf 10201333784)) (node (lf 129205167055019) (lf 62127843434569) (lf 3350935) (lf 11677769774))))) (node (node (node (node (node (lf 73735) (lf 133052584837166) (lf 73735) (lf 73735)) (lf 3288703019) (lf 62128917192777) (lf 3211529)) (node (node (lf 46732801155093) (lf 15369683030) (lf 46732801155093) (lf 46732801155093)) (lf 4094107701) (lf 53332287348809) (lf 3440961)) (node (lf 12550660251) (lf 35738222026781) (lf 133056612303075) (lf 3506539)) (node (lf 368675) (lf 14564270279) (lf 130307430383788) (lf 133051108442136))) (node (node (node (lf 1663131) (lf 12482773050) (lf 1663131) (lf 1663131)) (lf 15906218125) (lf 63228026183699) (lf 3375389)) (node (node (lf 84023517546404981246148614) (lf 15435874400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825655847) (lf 50033349713947) (lf 3162443)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 6913024039) (lf 3211639)) (node (lf 88858040197222780681601030) (lf 12175328519691929477186) (lf 134706483716275) (lf 128653330300956))) (node (node (node (lf 5301854225) (lf 14630469696) (lf 5301854225) (lf 5301854225)) (lf 35737416622097) (lf 7852466261) (lf 3162407)) (node (node (lf 84628054252200188107194376) (lf 15435956326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558569) (lf 53332555817045) (lf 3473751)) (node (lf 1318945) (lf 1679561) (lf 15638257865) (lf 85771570872336)) (node (lf 7046897705) (lf 6241787981) (lf 942135) (lf 126454441230366))) (node (node (node (lf 936845489248239752) (lf 917571) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225878454323) (lf 5973401683) (lf 3309875)) (node (lf 32437673631771) (lf 1414163272303001642) (lf 121510666272924) (lf 3490145)) (node (lf 35736342700049) (lf 127007486189767) (lf 129758144512202) (lf 9664692240)) (node (lf 58827831894059) (lf 5302214727) (lf 1711436585663037500) (lf 917539)))) (node (node (node (node (lf 40133852209159) (lf 12214362166) (lf 40133852209159) (lf 40133852209159)) (lf 7315267629) (lf 114912858316945) (lf 3244303)) (node (node (lf 117108525703317) (lf 133055269191766) (lf 117108525703317) (lf 117108525703317)) (lf 7852236853) (lf 12691760790363645214744) (lf 3547567)) (node (lf 981886983952629915) (lf 68723570860061) (lf 893029) (lf 3342701)) (node (lf 1417385) (lf 15638077641) (lf 1657386792527921200) (lf 95667980976156))) (node (node (node (lf 1207006484530167821) (lf 119859250413626) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 3288719399) (lf 133605361361107) (lf 3359007)) (node (node (lf 118209782210711) (lf 1015904) (lf 118209782210711) (lf 118209782210711)) (lf 11437233557518980268054) (lf 1558296054712582170) (lf 3342667)) (node (lf 8117414157133615890572) (lf 1441187618913386528) (lf 128108608413863) (lf 3342711)) (node (lf 127005875314855) (lf 129207314784459) (lf 134156727894194) (lf 10603487262))) (node (node (node (lf 5301985287) (lf 15435874368) (lf 5301985287) (lf 5301985287)) (lf 62125695672337) (lf 7852433429) (lf 3244331)) (node (node (lf 88520954929289) (lf 133056611369066) (lf 88520954929289) (lf 88520954929289)) (lf 11511025036863824265240) (lf 68725718605909) (lf 3277145)) (node (lf 53328528793629) (lf 1876173) (lf 1925227) (lf 102264245534736)) (node (lf 11342766217) (lf 14027432139) (lf 1684408939645157430) (lf 10604216350))) (node (node (node (lf 1543675923) (lf 119860592590926) (lf 1543675923) (lf 1543675923)) (lf 92487031301390908245950482) (lf 5839151127) (lf 3211577)) (node (lf 50031738724379) (lf 103916399648939) (lf 1585320401323098144) (lf 3195235)) (node (lf 88521357631641) (lf 126457663258823) (lf 1941613) (lf 100065759117336)) (node (lf 102816082665643) (lf 13960339658) (lf 3162371) (lf 102266258800686)))) (node (node (node (node (lf 110511187435657) (lf 12214599734) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 114912791167120) (lf 3277077)) (node (node (lf 1237015) (lf 15369715802) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 119311441666201) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 1941733) (lf 3457393)) (node (lf 1876141) (lf 8560262142083443769480) (lf 7852679267) (lf 10469531676))) (node (node (node (lf 11611119757) (lf 126456320278586) (lf 11611119757) (lf 11611119757)) (lf 96768768688294) (lf 133055538430163) (lf 3490079)) (node (node (lf 117659959279767) (lf 15705350250) (lf 117659959279767) (lf 117659959279767)) (lf 100617327796375) (lf 121510733373595) (lf 3490127)) (node (lf 1288047087694594070) (lf 680003) (lf 1044962122311188646) (lf 3375485)) (node (lf 126456052383911) (lf 14698537163) (lf 68727329415253) (lf 10603724830))) (node (node (node (lf 1187857) (lf 1015872) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 14295916693) (lf 3408175)) (node (node (lf 119307280507017) (lf 16241361010) (lf 119307280507017) (lf 119307280507017)) (lf 12416639145) (lf 68725987057741) (lf 3490139)) (node (lf 35736342749201) (lf 47834058006599) (lf 58830516477995) (lf 117657408552976)) (node (lf 15637815465) (lf 15906513101) (lf 16443449529) (lf 524323))) (node (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 119311441649815) (lf 3506491)) (node (lf 50031738707987) (lf 846779546229620890) (lf 1859683) (lf 3178857)) (node (lf 88521290514584) (lf 7047028807) (lf 68726792478797) (lf 113259898847256)) (node (lf 129205167038635) (lf 53331750412365) (lf 3260675) (lf 117659421818926)))) (node (node (node (node (lf 1269901) (lf 128655075131446) (lf 1269901) (lf 1269901)) (lf 11879686285) (lf 47834460741651) (lf 3375385)) (node (node (lf 47830836387863) (lf 133055537627226) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 977398781112287384) (lf 3211591)) (node (lf 121506572181645) (lf 103916332548268) (lf 57731273482279) (lf 3277173)) (node (lf 30239724216359) (lf 58829979623499) (lf 7718330451) (lf 10469769244))) (node (node (node (lf 2080514055) (lf 12483264570) (lf 2080514055) (lf 2080514055)) (lf 1450033) (lf 6241820755) (lf 3227941)) (node (node (lf 84626873552489231146975240) (lf 16242221170) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101167352037526) (lf 120960977551514) (lf 3277139)) (node (lf 87971601793174) (lf 696387) (lf 62129454243913) (lf 3506557)) (node (lf 7046766631) (lf 1679437) (lf 16443662517) (lf 119857371365406))) (node (node (node (lf 114910844559497) (lf 786499) (lf 114910844559497) (lf 114910844559497)) (lf 97318457376912) (lf 14832803989) (lf 3522863)) (node (lf 7969822190145161576584) (lf 833265998702641304) (lf 121510733455517) (lf 3375457)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 15638143161) (lf 14630469667))) (node (node (node (lf 82814444134824463330082835) (lf 13825441870) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133053390684339) (lf 118761685827734) (lf 3326269)) (node (lf 120407194837147) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 319523) (lf 7047159881) (lf 110016824868412175078228012) (lf 10201374744)) (node (lf 15772016811) (lf 62128917192783) (lf 3482023) (lf 15369355310))))) (node (node (node (node (node (lf 188423) (lf 11677958190) (lf 188423) (lf 188423)) (lf 4094009387) (lf 62127843385361) (lf 3293449)) (node (node (lf 10182981059645284720658) (lf 126458199326806) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825639445) (lf 53332287348761) (lf 3473729)) (node (lf 14698143899) (lf 68723839311931) (lf 1876069) (lf 3539307)) (node (lf 368681) (lf 15638012103) (lf 62129722499121) (lf 10201563160))) (node (node (node (lf 1663147) (lf 12482797626) (lf 1663147) (lf 1663147)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3391773)) (node (node (lf 100615985504407) (lf 15704342624) (lf 100615985504407) (lf 100615985504407)) (lf 3825655831) (lf 1558296054712647754) (lf 3195211)) (node (lf 8117414157133615939732) (lf 11806208974138999439392) (lf 13208337187768711561254) (lf 3252619)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 134706483585203) (lf 10469900316))) (node (node (node (lf 5301985297) (lf 786496) (lf 5301985297) (lf 5301985297)) (lf 62126769446959) (lf 5973385237) (lf 3211559)) (node (node (lf 84122774184073) (lf 133056342933606) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558553) (lf 53332555817037) (lf 3539287)) (node (lf 18144022470681) (lf 1745097) (lf 15638257833) (lf 86871082516496)) (node (lf 7046766601) (lf 7315529805) (lf 843863) (lf 128653464518686))) (node (node (node (lf 936845490254913676) (lf 16241279043) (lf 936845490254913676) (lf 936845490254913676)) (lf 32439284424723) (lf 5973401671) (lf 3326259)) (node (lf 50029859676187) (lf 1414163272303001626) (lf 121510263619740) (lf 3514795)) (node (lf 53328528744465) (lf 127008023060679) (lf 129758144512170) (lf 85772107743256)) (node (lf 10994520702001000833058) (lf 1504246261309063238) (lf 1711436585662906428) (lf 16241279011)))) (node (node (node (node (lf 40133852274697) (lf 113261912113206) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 114912858284177) (lf 3293455)) (node (node (lf 117110136316053) (lf 14362312790) (lf 117110136316053) (lf 117110136316053)) (lf 12416622771) (lf 14564384981) (lf 3178821)) (node (lf 1286173) (lf 68723839311925) (lf 958565) (lf 3285391)) (node (lf 1482921) (lf 14027399305) (lf 1657386792527724592) (lf 100066027552796))) (node (node (node (lf 10537279629) (lf 12483035194) (lf 10537279629) (lf 10537279629)) (lf 1360113478899417126) (lf 133605361377491) (lf 3408159)) (node (node (lf 100066162573463) (lf 15435874405) (lf 100066162573463) (lf 100066162573463)) (lf 101717107957927) (lf 1558295504352788506) (lf 3359055)) (node (lf 1302559) (lf 1441187618644951072) (lf 127008828350631) (lf 3449251)) (node (lf 127005875364007) (lf 14698520779) (lf 134156727763122) (lf 95668115193886))) (node (node (node (lf 5301985311) (lf 15704342592) (lf 5301985311) (lf 5301985311)) (lf 62126769446953) (lf 14564368595) (lf 3309867)) (node (node (lf 101715631349911) (lf 15704490090) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 68725718605901) (lf 3359067)) (node (lf 18144022437905) (lf 1876181) (lf 59930565173323) (lf 9664200720)) (node (lf 15637749927) (lf 14832738507) (lf 2007273) (lf 11677319203))) (node (node (node (lf 1812111379) (lf 13825212494) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 12617969311018801217558) (lf 3359035)) (node (lf 32437673615379) (lf 103916399648923) (lf 1585320401323032608) (lf 3309923)) (node (lf 88521357631633) (lf 126458200129735) (lf 68727060930667) (lf 102264782405656)) (node (lf 11745468587) (lf 13960339654) (lf 3187075) (lf 11677466670)))) (node (node (node (node (lf 109961364504713) (lf 12214640694) (lf 109961364504713) (lf 109961364504713)) (lf 11611234445) (lf 114912656949392) (lf 3326229)) (node (node (lf 17044108140563) (lf 126458467762266) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 14564384921) (lf 3293509)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 2007269) (lf 3482023)) (node (lf 1876149) (lf 1663051) (lf 7852679251) (lf 113260167282716))) (node (node (node (lf 13758603405) (lf 128655343566906) (lf 13758603405) (lf 13758603405)) (lf 11812593834) (lf 133055538446547) (lf 3522847)) (node (node (lf 1253401) (lf 917605) (lf 1253401) (lf 1253401)) (lf 101167352135846) (lf 120960977617098) (lf 3539279)) (node (lf 88521357615255) (lf 811075) (lf 127558852591782) (lf 3391869)) (node (lf 126456052433063) (lf 15772278987) (lf 68727329415221) (lf 10603749406))) (node (node (node (lf 82209907429036952849055752) (lf 13825065027) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524493969) (lf 14832836821) (lf 3440943)) (node (lf 7969714099905612644488) (lf 12416639129) (lf 53332555702301) (lf 3539291)) (node (lf 53328528793617) (lf 56630151028807) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 12416524425) (lf 14027432077) (lf 1908953) (lf 548899))) (node (node (node (lf 3422773267) (lf 128656685744206) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 118211661586583) (lf 3522875)) (node (lf 10404224882845128286226) (lf 103366643826858) (lf 63229100089443) (lf 3211625)) (node (lf 88521290514576) (lf 4899528713) (lf 68726792478765) (lf 117657945423896)) (node (lf 15772000427) (lf 62127843434573) (lf 3293443) (lf 119858445107246)))) (node (node (node (node (lf 1400973) (lf 12214730806) (lf 1400973) (lf 1400973)) (lf 15906250925) (lf 63228026200147) (lf 3424537)) (node (node (lf 47832447000599) (lf 14630748250) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 1794139) (lf 3260743)) (node (lf 121508719730837) (lf 103915929829532) (lf 7047274567) (lf 3309941)) (node (lf 56628003282983) (lf 58829979639883) (lf 7718330419) (lf 10469810204))) (node (node (node (lf 3154255879) (lf 548928) (lf 3154255879) (lf 3154255879)) (lf 35737416622125) (lf 7852433491) (lf 3260709)) (node (node (lf 84628054144109948558278664) (lf 1015909) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 100617260679318) (lf 990912328639266970) (lf 3342675)) (node (lf 10738720922) (lf 630857) (lf 62129454243881) (lf 3539325)) (node (lf 3825606697) (lf 5436448843) (lf 1103514964915290292) (lf 10603986974))) (node (node (node (lf 114910844690577) (lf 1876035) (lf 114910844690577) (lf 114910844690577)) (lf 97318323159184) (lf 16443416725) (lf 3211569)) (node (lf 7969822190145161560200) (lf 1531963) (lf 121510733389981) (lf 3408225)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 130307900334283) (lf 128652524994576)) (node (lf 1400875) (lf 8707854109071898132620) (lf 134155989614776) (lf 786467))) (node (node (node (lf 15944596496403) (lf 119861129461846) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 118211594469526) (lf 3350935)) (node (lf 12550643867) (lf 1548349) (lf 133606435250403) (lf 3391851)) (node (lf 352291) (lf 7047028745) (lf 130307900154029) (lf 126454038577176)) (node (lf 15772115115) (lf 53331750412305) (lf 3514795) (lf 126455514972206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f246bc42f08f1 0x9443f748d98a1a 0x91c3a748db8492 0xf9a46dc8db0e92) (w 0xe2c1a848dd87fa 0x23861f983ec91bf 0x238e1f8838307d9 0x1bca472c0430eb9)) (q (w 0x1d0431646f38e82 0x4d4474c68111cf 0x23b63a0868091d7 0xfb2477c0f30269) (w 0x180434548f1881a 0x20ba479c32f0d17 0x13fc29848f581e6 0x125624a835091ef))) (q (q (w 0x13c247cc7410ca5 0x3cc41a48fb82b2 0x239c36e48fd912e 0x24063a0866e91ff) (w 0x10243ae49038dba 0x10243a34905918a 0x1b6c32049078f92 0xd0c484c18b0d2e)) (q (w 0x24362e4881e9217 0x194a472c8e50f89 0xecc25b465391da 0x244623b83f0921f) (w 0x12da489c2c10571 0xf3446f4915885e 0xfba48cc3ef122f 0x1d04388491b879a)))) (q (q (q (w 0x10342078350923b 0x18de3008636923f 0x15f434987270e11 0x7ec11d457d8686) (w 0x12dc2d185649243 0x249613b82f69247 0x1e9a493c247065d 0x1e9a494c89b0996)) (q (w 0xd4c1f7492b860a 0x24be04a82b8925b 0xfc2498c91f07d1 0xed41f849199232) (w 0x5640aa87589267 0x21fc1b48896926b 0x18e43988660926f 0x50a330c18b04da))) (q (q (w 0xc1c1944939815a 0xe0c1c5847c9277 0x24fe1478278927b 0xb944a0c9010d01) (w 0x564183832b1287 0x1e5c1d987a4928b 0x1c9c34949478f36 0x136e26d83430db2)) (q (w 0x1b7a36cc1af0a65 0x5024a4c7370e72 0x2a409e494b8152 0x29c0548810929b) (w 0x180c39a494f827a 0x254e37386e492a3 0x255e27789558d12 0x1ad2359c7170d65))))) (q (q (q (q (w 0x23fc27746b58dce 0x1cdc39c868292b3 0x25763a086ce92b7 0x17fc33a495f8dba) (w 0x258e39c867092c3 0x258436a49658c5e 0x259e4ae873492c3 0x18fa4b4c9570659)) (q (w 0x21c0c586150e1e 0xd0c2fd8698810f 0xda41f4496b8c86 0x1256248849492db) (w 0x19a232cc5fd0cb1 0x98417346698e82 0x1b0e39786c292df 0x18b2360c7410d81))) (q (q (w 0x172c4054971923a 0x172c3dd49739086 0x180432e49758f62 0x25de0f782368cbb) (w 0xafa4bcc5cb1045 0x1b0436e497b835e 0x25fe39c873692fb 0x4fa2ffc5ff0c69)) (q (w 0x22140cc4635820a 0x260e34783429303 0x190a4c2c8c10331 0x24222fdc18b0bf6) (w 0x8ea321c343050e 0xed425e490983f2 0x262628b85ac930f 0x8c17b498b8a22)))) (q (q (q (w 0xcb24c7c2f9131b 0x4140a1499192aa 0x26560fd85689327 0x5024cbc5cb1029) (w 0x25443574999815a 0x266e27f856692a3 0x1aba4cec1af0471 0x268636e899f8e82)) (q (w 0xfba4d1c7390da1 0xd8c1f749a586d2 0x117408f8092934f 0xed425b49a98536) (w 0x26b60d785369357 0x9c4d7c1af0475 0xfbc1f6836f1363 0xc1c18287aa9367))) (q (q (w 0x20d418287a2936b 0x1ea4182883a936f 0x1e3418a88069373 0x1e7407388909377) (w 0x144428b85aa937b 0x27060fc8236937f 0x270e2e385c11119 0x14124e2c5fd0e29)) (q (w 0x22424e3c0250ad2 0x27263ce88ad09a2 0x272e10a82230ad1 0x273628a83d50b09) (w 0x273e1a3834b082d 0xba24e8c7410df9 0xcba4e9c30d03ca 0x7c03049d5848a)))))) (q (q (q (q (q (w 0x163448e86fc93af 0x5b409e49d98ab2 0x23b437e49db8152 0x277e4ad832a93bb) (w 0xbe24f0c9d10e69 0x8da4f1c28f052e 0x250417349e583da 0x17b24f4c32b13cf)) (q (w 0xc31c89eb8e62 0x27be0f089ed8316 0x17b62f785ed0005 0x15622f7c38306dd) (w 0x156a4f8c6030dfa 0x25fc38946fd8dfa 0x1bf630186fc93e7 0x27d63398659045d))) (q (q (w 0x17be1f885ef07d9 0x19c44fbc7390ca9 0x27e622884e68ce3 0xbf24a0c94105d1) (w 0x180433b49fb804e 0x140e28885028c03 0xfc233bc9010e69 0x942b549fd876e)) (q (w 0x15b42b349ff8046 0x280e2f281df1403 0x1a1a357c91d0d5d 0x77c11d45fd8bfa) (w 0x28160fd8236923b 0x4fa2fec5fd0e29 0x10c3ac47158046 0x1c5c3814a078f7e)))) (q (q (q (w 0x8da505c6731413 0x283e10a8a0d8436 0x8ea508c1c9046d 0x9a41734a138046) (w 0x28560f2855a84d3 0x282e2ad8a0b05d1 0x8e250bc7390dfd 0x27dc37f4a1984ae)) (q (w 0x1a3c39886ba8dff 0x1a9639886a48d77 0x27de1a183a10d1e 0x1d8250dc3b30981) (w 0x91c50ec803048a 0x236c50e4a1f8452 0x28862b785e8943b 0x1d3a511c36308f9))) (q (q (w 0x10bc2604a25808e 0x28a62b7858e944f 0xd42515c36907e1 0xc343c94a2d86c6) (w 0x1c5638a8236945f 0x11ec518c45706a1 0x8da519c3d3127a 0x64c12f4a358046)) (q (w 0x28e60238840946f 0xd4251dc1e51049 0x63412d4a3d88a2 0x63416e425b84ba) (w 0x28fe01283ec84bb 0x6ca520c1fd0475 0x291615c8a438396 0x1cd42f44a47857e))))) (q (q (q (q (w 0x27ac34746038c06 0x27b24f5c3430006 0x4fa524c26304ce 0x9dc15f4a4b820e) (w 0x293e13b82fc949b 0xdaa280c5110a01 0x26442764a51870a 0x138c1a584e494a7)) (q (w 0x139620484f089c7 0x1c6252ac02507e1 0x10bc23d4a578dce 0x296e22d85aa94b3) (w 0x19252ec42d0976 0x13b252fc3d307b6 0x130c530c13511fe 0x10bc51384b701c2))) (q (q (w 0x13041e784ba94c7 0x299e04e813494cb 0x140a534c2770b61 0x1ce43174a6b8a5e) (w 0xe661cc89ea94db 0x29be1c683830a6d 0x12da538c96505d1 0xcaa539c4bb004a)) (q (w 0x42417c4a75862a 0x129c30186ce94ef 0x11dc23a84608c07 0x29ee2b7855694f3) (w 0x75c53ec3890035 0x202c183882283af 0x1b4653686d094ff 0x29b607984ad11de)))) (q (q (q (w 0x106e211841b13d5 0x2a061cf80e70959 0x129c38187170da5 0x1c5e1cf855d0e07) (w 0x2a0e14a829d05ed 0x4d2542c8ff09e1 0xda423f4a8781ca 0x2a2e26484ac9513)) (q (w 0xfb2508ca110475 0x257c2764a8d872e 0x5c40a04a8f8956 0x295e52b86e49523) (w 0x16b2549c3a711e1 0xb242464a9584ee 0x1cdc39c86830656 0x1b2c0c5830f0bd2))) (q (q (w 0x1a4436d87330c82 0x17a254bc3430d2e 0x162a54cc4ef0646 0x4fa54dc53d080a) (w 0x7141974a9d81f6 0x1a043f7824f0b1a 0x11144b54a9f8e22 0x1fc454f84ed0316)) (q (w 0x100c36e87fb0f9e 0x2a743d7496b880a 0x178a54fc14502b2 0x25ae39a880712d6) (w 0xc3c2f582890655 0x4fa2f5c7350d02 0x25aa550c16f01fa 0x1fbc40384ef0bd6))))))) (q (q (q (q (q (q (w 0x2a454845eb8dba 0x2a8e21787f692d7 0xf9a09cc1710271 0x2a9627889a19342) (w 0x4d2553c2ff05f5 0xff42c54a85950a 0x1ebc07c878c9553 0xa2555c15302ba)) (q (w 0x7fc5274aad805e 0x2ac60e481b2955f 0xd0a559c6df09d9 0x16ec2d546998d32) (w 0x152a55bc4ff156b 0xac42ef8585031a 0x16ec24785af08f6 0x169415b4ab98696))) (q (q (w 0x2ae63fe8ab89577 0x24fc0c7854b0bbd 0x34c0304abd84f2 0x28fc16e8417019e) (w 0x8942a582fb0bbe 0x16140c6821f0446 0x11ec2b08abd04ea 0x16ec24785ab0b5e)) (q (w 0x17243f54abf8696 0x17a2561c7ff1583 0xfcc2774ac592b6 0x1ff455c8abe958f) (w 0x2ae41b783f09573 0x2afe24784789573 0x1ffa54cca990b1d 0x171c3fa4ac98b8e)))) (q (q (q (w 0x2ae41b68abf1597 0x19dc2f44ab98ffe 0x1fb418682e7157f 0x1e3407082610216) (w 0x23fc09a4acd8202 0x11e41db836c959f 0x2ae42af8ab495a3 0x1ba43458a748abf)) (q (w 0x2b4e0a2813e9573 0x1a343354ad58f5e 0x1dac16b85de8cd7 0x2ae655c84ec95af) (w 0x1fd256cc30d05cd 0x295c2754ac99592 0xbdc3f64adb8b16 0x157e55b855e95bb))) (q (q (w 0x2a1255bc36d08f1 0x1dac3d7815301e6 0x120424b8095015a 0x2b7e3f6847908fe) (w 0x2b2c3f983fd06da 0x200c561827707da 0x7340354ae18ffe 0x66416a82b711b6)) (q (w 0x163c0a2823d0b7a 0xfb43f983fd09de 0x1ce436f87131582 0x16bc2d985e30e6e) (w 0xf541e8856d15c2 0x1ffc40183dd0afe 0x157c1a888070992 0xff42c7406b8ffa))))) (q (q (q (q (w 0x1ae03587f895c3 0x1fda571c1b3056d 0xf641e8806b096e 0x1ae3fe855f06a2) (w 0x14cc0d681ff04f1 0x15ac14a81990a8e 0x1ac27f85ab0b62 0x157c1a883d10afe)) (q (w 0x2afc172406b8ffa 0x77c3f7855f860e 0x16a413b856b0fda 0x15fe035856d04c2) (w 0x12ac55fc95f09dd 0x1eba572c0f302b2 0x1b7c05684ef02b2 0xae439b87390862))) (q (q (w 0x127c2d985d30bc6 0x2b72573c7ef0992 0x2b5a56ec2ff060e 0x162c24081690a76) (w 0x1b7c38984eb09de 0x2b742f487370e72 0x1fbc57385ad0ac2 0xfb43f983fd0afe)) (q (w 0xf5440384c91586 0x200c035856d0696 0xd442158aca8aff 0x1ac3fe857f0e6f) (w 0xbec3f6457f8ffe 0x2b5e1ea83ec9587 0x1cda2bfc57f0ff1 0x1ac3fe857f07a2)))) (q (q (q (w 0x10bc565457f8ffe 0x1ffc035857f0fee 0x1bac398868e8aff 0xabc49f468f8686) (w 0x7fc2d985ad0bbe 0x1b9c238873d0bc6 0x14ec37285310a66 0x1fcc1fe8adb09d6)) (q (w 0x15ac403896d0992 0xd443fb83d107aa 0x15b43fe842b085e 0xabe2bf84ff00d6) (w 0x15aa375c4530861 0x1cde3018219072e 0x1fb41a583070b0a 0x1bac2d682770862))) (q (q (w 0x1ff424f84c90fde 0x172c3f584190ada 0x8c25e4ae78fea 0xf441ec8ae98ad6) (w 0x2bae27f842d06a2 0x2bac3fb8ae7100d 0x13fc03587fd055e 0x2a5a157c8030afe)) (q (w 0xdf412581c3088a 0x1cf42c5858f0bc6 0x13bc37286e70e32 0x1ebc4a5876a952f) (w 0x2b9e0a2815902d2 0x1fcc1fe87ef152e 0xef41e883d512da 0x1fc43fa842b06a2)))))) (q (q (q (q (q (w 0x15b43fe87fb0f9e 0x2a5e264857f00d6 0x1fb40cc83070e6d 0x177c13b82730a8e) (w 0xb5c37587ef0b5a 0x172c24387eb0ed6 0x127c2648a9708c6 0x1ac20c856d0ffa)) (q (w 0x1bae240857f09fe 0x2baa39bc5cb0fd5 0x1ae2bf806b0ffa 0x200c15786eb100d) (w 0x1ae3fc806b0fee 0x151c157c1ad0a65 0x16f413985ac8aff 0x1a4e34983428dd7))) (q (q (w 0x2a5e2c589f30bc5 0x162a575c36b0a61 0xa7417c4aed8a76 0x2bc61db83ec95df) (w 0x1eba579c3f31519 0x2b40708aab150a 0x2b7c23f8aaf012a 0x125c3b5848106da)) (q (w 0x1ffc2e487eb156e 0xb9418387ee95bf 0x198403d84aa95eb 0xc2c18482e10372) (w 0x16cc2de85e70332 0x1b3c57a82610b5e 0x1b9c3a086750e7a 0x132427586e50dba)))) (q (q (q (w 0x164c3fe87fb0f9e 0xfb41f988070b92 0x77c0ff81f70fda 0xb863ff83a90ad2) (w 0x1324372c6dd09dd 0x23bc31688070e82 0x1fb41f6815307e6 0x2ac0ff87af0ed6)) (q (w 0x2541d48569015a 0x1d240b587ee8c5b 0x11ec3168ac095eb 0x1ffc03582e10902) (w 0x1fcc1fe8ade85c3 0x200c3fe835105c2 0x1ebc04a8a6285c3 0x12041b6810708fe))) (q (q (w 0x125c3b5815d156e 0xf4c3c683ed156e 0x29941d684b709be 0x1ff41a882e10fee) (w 0x18b61d483ec85c3 0xae2170c2e10ff1 0x3cc17545d58baa 0xb861708ac894c7)) (q (w 0x179a56fc1cf0a95 0x9cc2d74af78b66 0x16cc2f14af98b7a 0x2bf607984ac95f7) (w 0x16aa34bc6970685 0x1aec1a14aff89ea 0x54c3a086e48d77 0x1fe4403866f0992))))) (q (q (q (q (w 0x1ebc3b580f305d6 0xfb405680ab07e6 0x7fc0ef87ed157a 0x11ec55b8ad10ad2) (w 0x19be13087fd091e 0x2b2236ac6e70da9 0x16ec2d7806b0cde 0x42c260466f85c2)) (q (w 0x15a401184c08dcb 0x13ba3a0c48f15a2 0x1d045654abd828a 0x1ffc035866f0fee) (w 0x23b436742e185c2 0x118604684608cdf 0x159c367c0270ac9 0x23b605381408e83))) (q (q (w 0x50a564c19b056d 0xda423c4ad181c2 0x2c0e33b85e69603 0x1b3e4cd84ff0d9d) (w 0xcba170c06b05c2 0x73400d4b05858e 0x16fe28b85be960f 0x16122a5c5130a95)) (q (w 0x14542c045858a2a 0x160e28a85828b03 0xd820f4c17f03d1 0xccc1d243618662) (w 0xe8e19983a2874b 0x7aa1d0c3330741 0x142c2a141eb82fe 0x16e628785b88a87)))) (q (q (q (w 0x9b2137c18104dd 0x5f40d2426d8302 0x109e19a8426834b 0x69a0f3c17f03cd) (w 0xcc41af41a782fa 0xd76198835c86bf 0x13e227dc18309f5 0x60c27e44f98306)) (q (w 0x13f60c086608307 0xe62330c17f13dd 0xcd420d43998666 0x17de2fb80028837) (w 0xa2fcc5f90005 0x17cc00145f18be2 0xe2fa80028be7 0x62a03ec61300f9))) (q (q (w 0x18ec0c545f58c72 0x18e631e818a8c27 0x62a31dc63f0315 0x1a441a1418b8c82) (w 0xd0e34a83428c7b 0x17321c0c6a30701 0x1c942e6463f8e52 0x1a4639585cc8c83)) (q (w 0x173234ac72d0b99 0x1ce431345cd8e46 0x187e397861e8c4f 0xe0203ec72f00f9) (w 0x1b9c31443818e5e 0x184634686108c53 0x18aa310c68d0c41 0x1cc434d462b8d1a)))))))) (q (q (q (q (q (q (q (w 0x191639886448d1b 0x1732325c7310c95 0x1ccc37645cd8e62 0x1a8e39986a68d37) (w 0x184a2f8c7330be1 0x1ccc31e46138e66 0x17ce39385f28c7b 0x1a4a31cc7270c71)) (q (w 0x1c3c34f46938e4e 0xe38780028d3f 0xd0a31dc70f0c75 0x1b6c30343438e1e) (w 0x182636d86088c0f 0x1a82307c6db0c1d 0x1b6c35546a18db6 0x17de36d85f68d4f))) (q (q (w 0x185a34bc6db0d2d 0x19fc32846178cfe 0x199e33f86668ca3 0x17e233ec67f0cf9) (w 0xcdc27d45f98cfe 0x13e619b84f889f7 0x13ea0c1c3370305 0x142427c44fb8a12)) (q (w 0x60e284818289f3 0x271a282c5110a09 0x268c35845098046 0x1aae0768ad88cff) (w 0x179236dc2b1127d 0xfb2373c2e70cee 0xc1419546ed8756 0x1c8e171855a8e1f)))) (q (q (q (w 0x1992392c5fd0b1d 0x66c15e47278bee 0x1cae070813e8e53 0x16c2396c45114b5) (w 0x2b72397c5ad08a6 0xc4c2fd473183be 0x236c4dd832c8e67 0x17a44b384ac8e73)) (q (w 0x271e18684d101da 0xd6e1ad835513d5 0xcb24f7c0f9027d 0x2a0252dc3070bfa) (w 0x106457f4a8189a2 0x2bfe5048a7a95b3 0xfb2584c9c50b1d 0x13d453d4b0b879e))) (q (q (w 0x2c3e27a85b0961b 0x2c4627d85f90de1 0xcb2589c2ff0bd1 0x8f419647258e4a) (w 0x10642d74b1580ce 0x2c3a58cc261162f 0xada587c2610832 0x9844894b1b8a56)) (q (w 0xc1c08187ec9227 0x2c7653a832b0f1a 0x129a1ccc4250731 0xd4c1f34b1f8cfe) (w 0x2c8e4b384aa9643 0xe7c2f1895107cd 0xe7c30149518ade 0x1b442554b258ade))))) (q (q (q (q (w 0x3b459185e6964f 0x12aa594c30d1647 0x1abc1f34b2b92ba 0x4d43d74b2d8b16) (w 0x2c865908478965f 0x15ac598c2190b09 0x24ba59ac5651667 0x1a5c37c492f84c2)) (q (w 0x2ce61d984bc966f 0x29ca59dc1090979 0x13445944b3d8852 0x15ec2bc890a9653) (w 0x2d064bf85e4967f 0x1aaa5a1c56f0b15 0x13442d085971606 0x2d1e07084bc968b))) (q (q (w 0x2cd25a4c397096d 0x106423d4b358766 0xcbc2fe85909697 0x39c26884aa969b) (w 0x2d463fe8198969f 0x109a5a9c16314a5 0xe7c25346bb8d76 0x2c1b04b558832)) (q (w 0x2d664a984ea96af 0x129a5adc0a908f5 0x13fc20c8565072e 0x1a2c35b4b5d85c2) (w 0xf9c34e8b5696bf 0x5a41954b618c7a 0x2d964bf85e296c7 0x11e25b3c56f0bc5)))) (q (q (q (w 0x129c5b4c3530832 0x10d423c4b6b91ba 0x2dbe20c84aa96db 0xd9c2984b7181c2) (w 0x2d5e5ab83e696e7 0x2c425bacae70fdd 0x129c2ab800b00f2 0x25744e883e7095a)) (q (w 0xe7c27586dd133e 0x109c1a08b569623 0xc2f886bd0d3a 0x129c0058b7780f2) (w 0x267c4ae83e7095a 0x15925bcc4eb0dba 0xd9c23e4b7b89fe 0x2dfe055847c96fb))) (q (q (w 0x2e061e283c107cd 0x4045c1c3b90979 0x2e1e08084bc970b 0x155a5c4c3a507cd) (w 0x29ca5c5c3cb0782 0x17ec37d4b8d885e 0x289c08084e6971f 0x2e4e4a484ec9723)) (q (w 0x25542764b958bce 0x23dc1c88478972f 0x2e425ccc2e106ce 0xb841dc8345068e) (w 0x4045134b91885e 0x2e760858b829737 0x1ac10c83450b09 0x2e7e27f8b7b0ad6)))))) (q (q (q (q (q (w 0x2e8629c83870a65 0x2d4a5d1c10305f1 0x25423f4b53860a 0xbec148827a974b) (w 0x256409a4ba785fa 0x2eae07f82fa9753 0x3844b74bad83fe 0x1fba5d7c4bb0b5e)) (q (w 0x1e343f7815f0e72 0x15bc40047398e92 0x2ece2bc858a9763 0x2d2a5dac277131d) (w 0xe5c25e4b4b812a 0x2ee613b82b6976f 0x12aa049c09301bd 0x2c9c09a4b4b9696))) (q (q (w 0x2eee2fd8720964f 0x2ef626f84dd06a1 0x15942b583d91661 0x2efe2e188049663) (w 0x2f0631c864d03d1 0x1fac5e1c1071271 0x1ffa5e2c7af0b8a 0x2f144024bc78b82)) (q (w 0x260a5e2cbbf0fea 0x1fda5e4cb890d4a 0x2cdc2a14bc5978a 0x1abe357858e966f) (w 0x17a25e5c16f027d 0xc345e6c4ef1292 0x2f2c3c64bcf89b2 0x2f4e1fe880297a3)))) (q (q (q (w 0x9f25eac1b10a65 0x2f5e15f82bd051e 0xdc45e78bbd0f19 0x1bec326854303ce) (w 0x16542fd86390ab2 0x17a40e182090b6e 0x15bc2c5858f0bc6 0x27443e787fb0ffa)) (q (w 0x25fc37189c50dba 0x2f6626184ef0dbe 0x2f6e1b3849308f9 0xd4248bc44f122d) (w 0x14c25eec493091e 0x15145b94bdf8a8a 0xd441d68ae896e7 0x2f3a574c7fd16e6))) (q (q (w 0x42c28487ed0ada 0xee425e8b870f1a 0x1fdc3fe8b3d15d2 0x170c3fa87f907fa) (w 0x201440187ef02b2 0x2ba64038bc50ff2 0x2f86269848309d5 0x2f8e298838515d5)) (q (w 0x2f9624d849906a1 0x2ba64028ae9178d 0x237e22b83d311bd 0x2c825f3c1590fdd) (w 0x2b0a590c3970962 0x272c56e8307159a 0xf642b085850bd2 0x2cc426188070ada))))) (q (q (q (q (w 0xb942cc85e68ac3 0x77c0ff87ed060e 0x1fbc59085610ad2 0x267c4bf85c30fea) (w 0x1ba436e86df0c02 0x201c4028be709de 0x158640183fd0986 0x5d439c89bb1629)) (q (w 0x137c3b581530fde 0x1a2c5ee849707b6 0x13ac2e186e90fea 0x1ff42b0848111be) (w 0xff4261812f100a 0x2f1457487f91006 0x10cc25b45618fee 0x272e183832a8e73))) (q (q (w 0x163c1be81c3166d 0xebc5c34ac38b16 0x26ec26c8bcc959b 0xd440ac8acd0f1a) (w 0x1fd459e8b730fde 0x200c1fe856f0b86 0x2b7640388050ffa 0x2a92574c3070659)) (q (w 0x12041a984711692 0x20042828adc962b 0x1fe43fb8805178e 0x200a56ec561178a) (w 0x14645e98be717b2 0x2f1c4038801100a 0x1fdc2b08add100a 0xbda2b0cbc50ff2)))) (q (q (q (w 0x236c574427b84f6 0x192c0f34add8fde 0x14ec2984b378bea 0x11ec5b88142967b) (w 0x6c0324b49815a 0xbfc5d689ba96e3 0x4d25e2c8070bd2 0xd4c46e4b4b9696)) (q (w 0x10642528bcd88f2 0x2f9e0ff856897b3 0x3cc3f68bc50ada 0x2d2c5ec84a7072e) (w 0x17143f58b490f5e 0x18dc4cf895d12fe 0x13bc37486dd0dbe 0x200c3f783fd15ce))) (q (q (w 0x13244028bbf0fea 0x2efe3fc8561100e 0x2d225e2c29d0b7d 0x4c06e4b4992ba) (w 0x296e52d859097b3 0x16545f4c9d114f5 0x15bc2c58a970e22 0x201429d880307fa)) (q (w 0x15842648801073e 0x2fae2ca8556952f 0x254446e86b1142e 0x15bc3ff853106a6) (w 0x2a5c40185c107fa 0x141440288070992 0x15845df8801073e 0x107c1cc49518ff2))))))) (q (q (q (q (q (q (w 0x2fc14280888733 0x1ebc07381310186 0x2cba098c095015a 0x4c254bc095015a) (w 0x179c30a898306ee 0x109400185ed08fe 0x2c20c8597083e 0xf9c54584a706a6)) (q (w 0x18844cf895d12fe 0x13ac37486dd0dbe 0x13243e787f10ff6 0x17143f585c30fea) (w 0xe02098c481100a 0x18e400683590a82 0x7a432685f30d26 0x179c175857b0612))) (q (q (w 0x10942d084a50bc6 0x1fc43fd8597083e 0x294a006c39f0f9e 0x1fbc46d8359860e) (w 0x2b409e8ad502de 0x3b4079878d0f5e 0x1fac00684ab01c2 0x1ff45ee83bd0b8a)) (q (w 0x170c3fa84970ed6 0x1ba430086e1100a 0x1b7c4bf86dd12ba 0x12042b084c909d6) (w 0x14bc2b2400d92a2 0x2a5c2b682bd08fe 0x10642cb84a50bc6 0x17143f585c30fea)))) (q (q (q (w 0x15b45894377872e 0x3840ff856905f6 0x5a43f683770956 0x176c40187ef001a) (w 0x1b744ae86e90c6e 0x120427586df12fe 0x4c41cf8801072e 0x125c3b584c917a6)) (q (w 0x170c3fa8bdd077a 0x15844a887fd100a 0x20145e387f9100e 0x2f8c23882e0801b) (w 0x4c647b84ff070a 0x129a1bbc5d50b59 0x1b741cb838192ba 0xff42d484eb0aca))) (q (q (w 0x13242ed88030572 0x1ac2e487eb0902 0x124c17084730832 0x4c43ff85c70fea) (w 0x2a8c1f0800d0bae 0x171c3fa849305c2 0xf842eb81310ffe 0x1ac3a04131801a)) (q (w 0x1fb2170c4ff0a8a 0x2d2c07080f3155e 0x257420fcb490f5e 0x13bc37486dd0c6e) (w 0x200c3f783fd15ce 0x201c2648131001a 0xb843ff85c90fd6 0xb843ff8acb001a))))) (q (q (q (q (w 0x277c2f342e1801a 0x9dc0fa82f6894b 0xbfc18387ed0a83 0x257420f800c8ac3) (w 0xd9c03586ce883f 0x1fac2e487ff11ee 0x1ba436e8637083e 0x107e0068ae709de)) (q (w 0x25fc37187111531 0x1ac4359899f0ada 0xd4c1cb88dd0e82 0x1ffc47b84ff173e) (w 0xff420f87f50b8e 0x132417088030fde 0x4c64038131001a 0x2e7a170cb911719))) (q (q (w 0x1fd42e387ff0772 0x1fe409887f705c2 0x15bc56d4131801a 0x2f4c5bc441f87fa) (w 0x342c987cf0fe2 0x146c5f486dc8bab 0x200c1fe841f09d6 0x20041cf84630baa)) (q (w 0x2c422eac4c90902 0x200c26483fd0ade 0x201c2ea87f50b8e 0x342c987cf0fe2) (w 0x120409888010ff2 0x237423584a68bab 0x13ac36e899f12ba 0x295c277446b87fa)))) (q (q (q (w 0x267c4ae8b6a8c2b 0x13bc370c6dd0c9b 0x200c3f783fd15ce 0x201c2648801073e) (w 0x119458f88dc92a3 0x1fd4401846b08ce 0xe7c40384c912a2 0x4c43fc85d51002)) (q (w 0x16e41a0854288d7 0x1c7437b85190bab 0x16ac31d86130a02 0x70c2d9828d0412) (w 0x25fc2c785e30bd2 0x13ac37186df138a 0x164c1fe856f083e 0x1f3c3fd880312a3))) (q (q (w 0x3421784811002 0x107c40149df900e 0x9dc5d1441f8a76 0x2a6618389bb0fda) (w 0x25fc2ac87310bd1 0x16a436e86df13a2 0xff42b7895109d6 0x2f8c40187ef09ea)) (q (w 0x1f3c3fd8807083e 0x1204006880107c2 0x277c3fa85c70ffe 0x1fe4098846b0fee) (w 0x2c545d28a84883f 0x2f4c25d80e10902 0x1dac07e87af02a6 0x1cc621784970976)))))) (q (q (q (q (q (w 0xd54347c68f09f5 0xd562b78b2d14f6 0x1c124efc1010249 0x5a42784acb92a6) (w 0x126c4a9876b15b7 0xebc53d83510e0a 0x113c08084bd072e 0x2f8c3f784f514e6)) (q (w 0xf843fe83fd0bae 0x171c3ff84811002 0x13643c687310fea 0x11ac3fb841f0986) (w 0x200c00687f90262 0x4044dd441f900e 0x25fc59085e9144e 0x13bc36e86df133e))) (q (q (w 0xff42b787ef15ce 0x1cc65c684c3100e 0x200a588c3d306a1 0x17a2398c8010e62) (w 0xe5c18384b70986 0x13d413b8a7b0fda 0x173c3f785ab0b5e 0x25fc38889d1001a)) (q (w 0x15bc1fe858b0e26 0x2b6a589c53b1006 0xb5c3b587ef090e 0x2c5658d85ac95b7) (w 0x17a417384c3168d 0x98413b87ed060e 0x2b6c2e787ef162a 0xd441de8355072e)))) (q (q (q (w 0x25fc5f08b13085a 0x1c4c30089d112a6 0x162c38d87110e32 0x151440183fd0ade) (w 0x1fc43fd87fd0a76 0xd563ff800d0b26 0x1fb4589c27705f1 0xcac58e82ff060e)) (q (w 0x1fbc37481690d16 0xb0416b8adb0ed6 0xe6c5614adb801a 0x267c4e288dd1587) (w 0x1cd439d848308ce 0x29cc26185e312a2 0x171c3e787f10ff6 0x20042b783fd0fea))) (q (q (w 0x2f8456149518b66 0x27144a988dd08de 0x1cec39e899f0d82 0x2b0e2b783fd0e6a) (w 0xbfc183898f0fd9 0xd4c04a8ac30bca 0x168c2d385310572 0x16cc3f789510832)) (q (w 0xff42b78adb0bbe 0xd543ff87f10ff6 0x1fd42e385cb0fd6 0x2004403800d0e62) (w 0x11ac3fb841f1006 0x2d0a006c7f90262 0x9d42d7413187fa 0x10c42d543558b7a))))) (q (q (q (q (w 0x11ae13b8ae2883f 0x2462398c4ff16e5 0x2f443d7495186d2 0x2b0e07080f301da) (w 0x152a56dc3b307d9 0x170c3fa4b1583aa 0x2c761b485309637 0x2aae0a98aab15a9)) (q (w 0x254239cc3a70e71 0x184c32f4ad5891e 0xe5c1f8425384a6 0x2c7e1b489fc8cbf) (w 0xe8a590c65f094d 0x243a597c9830d4a 0xfc25a3c45b08a6 0xd2c39c4b498a52))) (q (q (w 0x2c744e28aec8e73 0x200428286e30ade 0x26941f98b1f09de 0x1fcc5738bc70ff2) (w 0x1fbc40187f9001a 0x177a573c805100e 0x2b9c58d4aed8582 0x295c2c74ae7900a)) (q (w 0x2d2e5de84bc9637 0x2dae1a3836316d9 0x17ea5bcc2610571 0x2d725c8c24b049e) (w 0x13f2035c73100d6 0x2eb43f64b5d8502 0x179c17f83071376 0x11cc2ef4ba3900e)))) (q (q (q (w 0xae415b81cf174b 0x2efe13b846b0b5e 0xc1c1738a9716f1 0x2efc3f68add1586) (w 0x1fbc30086370d16 0xcac2b08b50952f 0x2a5c16082d105aa 0x1fbc3f58ba30b66)) (q (w 0x1fdc03587ff0b92 0x1a2c573880705c2 0x25fc36e895d0dd2 0x1ac55145618dbe) (w 0x2dd42b0406b9732 0x2e7a2b0c8030ff2 0x171c3ff8aa3876e 0x1fcc2b087f51587))) (q (q (w 0xaf22b0cae7001a 0x2ac06e80130366 0xfcc5784add85ae 0x1fe42b084eb16a3) (w 0x129a2b0c00d0fe6 0x175256cca7b15b2 0x8242fd86fb0e42 0xa342c5858f0386)) (q (w 0x17541f989a48bab 0x164c3e787fb0a32 0x178c2f486e3138a 0x1bee2b786df12fe) (w 0x38407989390f5d 0x9dc3fb87ed151e 0x16b43f58419085e 0x1ffc28085c90b56))))))))) (q (q (q (q (q (q (q (q (w 0x25fc2f185b30df6 0x2de6400856f0dbe 0x1fba56cca8d15b1 0xfcc56c87f71532) (w 0x171c2e585d50fd6 0x1f3c3fd8b790fea 0x25742c9800d0fe6 0x1b8c4e286dd13a2)) (q (w 0x17a417f85e30b66 0x20042b786df12fe 0x2a7c3f64a99900e 0x17a43f783071376) (w 0x201c2b786df12fe 0x16e23f6c8011532 0x2b7238fc6970e3e 0x2aac3b58497028a))) (q (q (w 0x1fcc4d287ff1582 0x29c54849bb801a 0x5640b487af0ed6 0x1fd439b876b8fde) (w 0xfcc20487491376 0x15843f684ed09d6 0x15864018ae70ff2 0x14da39bc3cf1461)) (q (w 0x1ac40047498a76 0x1ae36e895d0df6 0x175414684030e3d 0x20042b785e90bc6) (w 0x1f3c3f887fb1586 0x200c2c9800d0fe6 0x25fc37189c5100e 0x1fd424284830dbe)))) (q (q (q (w 0x201c28c880300d6 0x13ba035c00d0fe6 0x17564d283f316ea 0x13bc37dc76b15e9) (w 0x2a343818a7a8ed7 0x100c34b86ef09f6 0x1fc43fd876b07e6 0xc4c2f447038b26)) (q (w 0x28244e8873b0bd6 0x29ea2f5c7ef100e 0x1a9427d85eb0742 0x100c34b89830dde) (w 0x1fac38186fb09de 0x1fc43fd85cb08ca 0x120c24285190b26 0x343f985d50fea))) (q (q (w 0x2a8c40088070ade 0x343f9806b1006 0x17565dd85b880d7 0xcbc1878313049e) (w 0x111454b82c10656 0x1fec3f78ba30b66 0x1a2c40385930f9e 0x1fd436f897f0dd2)) (q (w 0x17243f586fb0b8e 0x8242ea45eb8ffe 0x163c14684450a7e 0x15bc2f485e30b16) (w 0x1f3c3fd85eb1002 0x27143ff88070b26 0x17ae36f897f0dc6 0x1c7c160828d0655))))) (q (q (q (q (w 0x1fec2d98445152e 0x1fac34585930fe2 0x1ffc2e387f50b92 0x2e8c5d846a58fde) (w 0x100c3f786a50bc6 0x201c37d85eb06f2 0x1fac36f897f0dd2 0x1c7a2f5c7ff0b92)) (q (w 0x2bea146c28d088a 0x14042d586a58ade 0x1fdc170842f1002 0x200c2e387f50bd6) (w 0x158403587ff100e 0x1b7c4bf87f915ce 0x17ae0858aae85c3 0x13ba1f4c38707d1))) (q (q (w 0x2ad2381c6fb16a2 0xeac516476b8856 0xfcc3e7c3ed07de 0x1bee3fe86fb09de) (w 0xa362f4828d0bc5 0x1c0c280876b0df5 0x17242e387eb0fea 0x1fcc03582e10ffe)) (q (w 0x158457387f9001a 0xb861d488f080d7 0x1ba22b0caf7083d 0x9409f46fb91e6) (w 0x9e23f6c3f10e07 0xf3c51e47fb8522 0x162c52b84f08ffb 0xe861d085568fff)))) (q (q (q (w 0x261a400cacd06a1 0x13643c684c30202 0x1ac40384c90fee 0x3600687f30ff2) (w 0x2f7a035c44f0869 0xf541a8478d86ca 0x200e52b85908ff3 0xba2403c40909ca)) (q (w 0xd8c46b48f392c2 0x28b613082b69377 0x28f62048b1b09c9 0x1562546c80309e1) (w 0x3b42554a9783be 0x2a7e1fe881e9533 0x2a8e17f82fb1011 0x1faa555c4c91045))) (q (q (w 0x2b0611e8247046e 0xbfc561caab14a5 0x13241ac4acd85f6 0x15bc5d6881c86b3) (w 0xbfc18a88090f1e 0x91c1968ae90b1e 0xfb41f9881f1046 0x1b8c4e286e90d16)) (q (w 0x202453f8ac295b3 0x207a561c813159a 0x941da8ac31582 0x2f3c3c74ac3804e) (w 0x202440e8bcb0ade 0x270401181fd0e96 0x2b3611e8ac104a2 0x41456ec1f905f5)))))) (q (q (q (q (q (w 0xcb457482ff1012 0x208c34587eb159a 0x13c43748ad9103e 0x2b0e56183ed07e6) (w 0x41417d81ff1039 0x29fc41188090ade 0x29fe196858f05fe 0x166441184c30bcd)) (q (w 0x3a440984fd097a 0xba417282c901da 0x1e3c3b683050656 0x7e40b781711012) (w 0x9c3f5874b027e 0x92c12781df0046 0x29fc560824704a2 0x1a2c30089c512fe))) (q (q (w 0x13c437486e30dbe 0x2b0c407881707fa 0x21a53fc81f01d3 0x2ec223828700e2) (w 0x44c25581bf0416 0x2574195832d022a 0x1ba436e868b0c56 0x2a7c4074071860a)) (q (w 0x13bc1f98a3f010f 0x204c2658a7f00e2 0x414083878f1012 0x205c3e880e101f2) (w 0xf24223864280e3 0x45408981bf0416 0x1e3c4f787b08177 0x82e0a2816302b2)))) (q (q (q (w 0xa1e1968ae91545 0x2ae2223c249103d 0x1364529464389b2 0xc543c74a7f862a) (w 0x2ae60fd82fc9547 0x202a566c0470fd5 0x94440f4ad995d2 0x13244ab8ae895cf)) (q (w 0x1c257bc82315eb 0x15aa038c80b0416 0x1c440a420b89fe 0x2bee18685e880e3) (w 0x2ba258dc1df046d 0x111c5144ac5958a 0x7fc0fc881d0fd6 0x171c40d444785f6))) (q (q (w 0x2de60ff82fc96eb 0x167420284030d75 0x28a421d846500f2 0x271454584a714f6) (w 0x1a04343895d13a2 0x208c56082870992 0xed45618813103e 0x51440b880d004e)) (q (w 0x20544058071027e 0x2072143c3ed072e 0x2b0a143c28715e2 0x202c038813f028a) (w 0x13644b44ac1902a 0x1d2c3c78ac384a2 0x2e660a2817102da 0x6fc1648b3f0bd1))))) (q (q (q (q (w 0x1a2c4bf832b065a 0x203427786e90dbe 0x1db40a288170fa2 0x4fc40588151732) (w 0x261c4094b3f80e2 0x205403884c30992 0x122c2448b3e973f 0x207c09f8b990eda)) (q (w 0x2cfe4058071102a 0x20240b784470e95 0xbfc18a83070f1e 0x13bc37189c5167e) (w 0x514560881f173e 0x20544058071027e 0xa1e411828707e6 0xcb4223c5fd1451))) (q (q (w 0x1d2c1dc8251103a 0x1e3c409816f097a 0x2cfc26184d90992 0x1c409f814501d2) (w 0x203c40f83fd1016 0x3a64118815050e 0xbec3a581f91599 0xc1c3c7880902de)) (q (w 0x3a417f8823062a 0x4fc4058287101e 0x13c407407180e2 0xa1e07785f881d3) (w 0xc3c19582890bcd 0xc1c4a08ae89583 0x2cfe07885f6959b 0x12a6277895f0951)))) (q (q (q (w 0xcaa5a9c4cb16a5 0x62a5ccc3010592 0xbf25cfc23f0482 0x6625d1c2fb0522) (w 0x132c5474bb19032 0x2cf627a8b3c9777 0x116622c844f0b55 0x2bd25dfc1fb05f5)) (q (w 0x11625e3c16b048a 0x113c218445989fe 0x28440da823a97a3 0x2f7e03887b097a7) (w 0x29aa5f1c07b09f9 0x25242f24a6b8b26 0x257c2534be989e2 0x29f25f7c4ed17db))) (q (q (w 0x29f6031806703a6 0x2cca5f8c1cf0369 0x16b2599cb7b09fe 0xd425f9c2750b7a) (w 0x125c3bd4bf586ca 0xbfc1964bf7858e 0x2fee0b0878897f3 0xc344e986771441)) (q (w 0x2466238891893a7 0xc145fec9410659 0x3006148831e97ff 0x11445884c038436) (w 0xe0c588c4c1097a 0x9e2602c3f107da 0x301e2d885ab052a 0x11f2604c2d70571))))))) (q (q (q (q (q (q (w 0xdb248bc3ef122e 0x302e23f847b070a 0x16c2606c42f0b61 0x303e21785ab052a) (w 0x16c2608c20713d9 0x304e2178c0f04f2 0x288260ac1f9174d 0x111c57449f393e6)) (q (w 0x8f411b444784a2 0xaf260cc32f182f 0xf4c25c4c1b835e 0x307e1da8c04983b) (w 0x72c0138a2b0369 0x2f4a610c239046e 0xfbc1f68369004e 0x14e40e781b09847))) (q (q (w 0x3e409d4c258a62 0x30a60b48778984f 0x30ae182815f0659 0x22a25fbcbf71029) (w 0xf642c24c2d848e 0x19c633882e4985f 0xd42618c3690a71 0xda46124c3386ce)) (q (w 0x30de13e82b8986b 0x2f5c0d9818f0396 0x68c0cf89ec9873 0x28a452b84f28347) (w 0x30ee26c89d289e7 0x30f61cb856d0ad1 0x105a61fc64b0be9 0x2c744584c4187a6)))) (q (q (q (w 0x2c12621c5110a26 0x245c5444b05848e 0x246248bc3691456 0x194c1174919889e) (w 0x31161b485368ca7 0x177a623c0470eb1 0x8940144c498a96 0x88c2c24c4b8432)) (q (w 0x24f649e89a6989b 0x1b9421984510979 0x27ce4f98a28989f 0x28b2628c4091451) (w 0x180411782e50336 0x29c0a14c538cba 0x315e1c3836e98ab 0x1fe075807f0225))) (q (q (w 0x3ae2b383d10ad5 0xf4643c80470ec1 0x3166023804f0e8d 0x31643dc80430ea5) (w 0x164262ec06518b7 0xff43ff4c5f8802 0x318602787be8fff 0x1d3a631c3150f39)) (q (w 0x319642387b502ae 0x1de40a981410f79 0x3ec09e4c67828a 0x1e1c3d581530f9a) (w 0x51463384c90996 0x319e1fe84eb09e2 0x20a43dc80e50f2d 0x31ae26c84ec98d3))))) (q (q (q (q (w 0x31b640985cb10fd 0x2102637cc5b0019 0x313417d4c71848e 0x177a626c0eb0ace) (w 0x1ed2639c38b071a 0x237263ac841009e 0x159c1cb856d0d5e 0x662357c3fd0ad6)) (q (w 0x20cc0cc4c77917a 0x31ee08482fc98f3 0x66263ec10505f5 0x212c0cc4c7f8f86) (w 0x320e0e582389903 0x283c17d4c8583a2 0x32265d0836a990f 0xbda645c4ff0a65))) (q (q (w 0x11442184c8d852e 0x321e0f68c86991f 0x21e2646c28f1919 0x1eaa648c3ff0812) (w 0x20ba649c4c90996 0x284c0a14c95820a 0x17ec37884fa992f 0x326e1cf83e69933)) (q (w 0x1d2a64ec10905f5 0x136444f4c9f808e 0x28f2649cc930f36 0x16cc58b4ca18ade) (w 0x272664989c8962f 0x11ea651c56f0f8d 0x283417b4ca5815e 0x329e5c28788941b)))) (q (q (q (w 0x130c26484d90f7a 0x104c1a284149953 0x10561fe84ee8827 0x12ea655c39f0959) (w 0x6241364cad8206 0x17dc3248665034e 0xb94174800900ee 0x1a0447c8901045e)) (q (w 0x1562657c1e50652 0x13243de4cb183ca 0xe441c288f69967 0xea456b8b7a996b) (w 0x14ca65bc3b71666 0x4ac3c44cb98a8e 0x16144e382250446 0x10c265dc7cd0ada))) (q (q (w 0x19462c4cbd8772 0x1ed412386ae98b3 0xd4c11b87af0f7e 0x1f242b3821f0f72) (w 0x1abe65b84ff03ee 0x77c0ff855f0f65 0x1ed42b680eb1952 0x1abc3a085850f7e)) (q (w 0x157e3e684ff04c2 0x1ebc0e481cd18b1 0x7f400f8c7f139a 0x32f2357c7b90432) (w 0x15ac075835106ce 0x157c39785b10f86 0x32dc35747af89fe 0x151c299802716f6)))))) (q (q (q (q (q (w 0x16f43d781f718fe 0x157e27f855f0b5a 0x7dc61286eb18fd 0x13fc29c81cf03fa) (w 0x25d2357c55f11ee 0x23dc2a283510ed6 0x13fc35780eb0abe 0x9465d47af8f86)) (q (w 0x1ef43d782770f66 0x1cbc2d5842d08aa 0x15141a885bb0e5a 0x159c2af88f70f86) (w 0x1abc2b5839701d6 0x169c13e455f89fe 0xe342a545a7852a 0x1ebe1cf88ce8d5f))) (q (q (w 0x31663ba848710d5 0x32a623c8387156d 0x32de45384870f01 0x32ee3c284871155) (w 0x8ca65ec27d056d 0x7f411b4cbf83be 0x330e2af87ca9983 0x73c11c4cc58f8a)) (q (w 0x41449c41cf83aa 0x130c25d89c8998f 0x18f400081a69993 0x150c37a86f70c8a) (w 0x62000c50b037a 0x5ac3df46f58712 0x2a0a49ac9350e8e 0x77c2b44ccb83f6)))) (q (q (q (w 0x333e04580de999b 0x25a6182816312d1 0x2f12668c47317a1 0x144c56f4cd388b6) (w 0x24d649a8c6495bf 0x1aea284c5110a11 0x143c38f46bb866a 0x2cbe1998b2e8e3f)) (q (w 0x68a53fc16314fd 0x124c5b541a382fa 0x2d161868b4496d7 0x14e2f9860d00a5) (w 0x3012306cb1b0ab1 0x14b45f84b1b8766 0x31961cf89c697e3 0x335611c81a90331))) (q (q (w 0xae266bc4191815 0xdb423e4cd98522 0x33764bf8a2099b7 0x15bc2ac4cdf8dbe) (w 0x338e01385ee99c3 0x140a672c15d0f25 0x29c09e4ce78b52 0x2e3e5c7854299d3)) (q (w 0x33ae3ac840110dd 0xada676c2730a09 0x3ac2c24cef84e6 0x322429c4cf18ace) (w 0x33ce1db85ee9913 0x33d628285a90981 0x157267bc39f095d 0xe4c00d4cf9873e))))) (q (q (q (q (w 0x33f605582b899f7 0x66267fc5110331 0x114c2df4d0184e2 0x341631d86789a07) (w 0xfa62a5838d07d1 0x17e2683c42f0b55 0x337c20a4d0981c6 0x17e2685c4d919bf)) (q (w 0x40c25e4d0d8132 0x34461dc86e49a1f 0xbf417d831b1a01 0xc6413882f49a27) (w 0x345e52b8a289a2b 0x28c268ccb910d31 0x28c623d847f070a 0x346e13b82710b7d))) (q (q (w 0x159a68ac0ff1a29 0x1d1a68eccf1043e 0x9c415b4d1f8492 0x348e0d482389a43) (w 0xfb2692c1af056d 0x6b46804d27804e 0x179a694c2b9057a 0x1f1258bc4ab162e)) (q (w 0x34b63d88d2b8b92 0x34be3e5855f0f8d 0x33fa698c0ad1835 0x2a52699c2d105aa) (w 0x9c5134aef95de 0x269c1a84d358046 0x34de4398198934f 0x282a69cc0e50f35)))) (q (q (q (w 0xe7c4484a0b83ca 0x3cc69c4d3b90de 0x34f61cf8a6c9a73 0x34fe3b1804710f5) (w 0x1dda6a0c5c9118d 0x1e226a1c0a30136 0x1e426a2c0ed01e6 0x2744154d4781ce)) (q (w 0x20426a4c76f0f66 0x350e6a1876d013a 0x6626a5c8a30331 0xe5c2ad4d4d9162) (w 0x299451884ba9a9f 0xe4446b4d51885e 0xe2c46b4391870e 0xed46544d538706))) (q (q (w 0x1cdc39688d70a52 0x2994513839106a2 0x8ba1c8c42f0976 0x339c17e4c119822) (w 0x1b9408581ff0ad6 0x35560fd8a1099cf 0x21ba6abc5d31529 0x77c1174d59988e)) (q (w 0x3576630886e9ab7 0xcaa6afc2470659 0x8da6b0c2c702a2 0x15ec2f24d1d9a3a) (w 0x16b437885b30bf6 0xb926b1c4f50306 0xf742c24d6583d2 0x14840de854287bb)))))))) (q (q (q (q (q (q (q (w 0xb6416880ae9acf 0x48c01d84e09ad3 0x199c3904d6b824e 0x199e141826d0b72) (w 0x35b62e285cb1119 0x35be50f88db10a1 0x9626b8c56f1961 0x74e033806303a6)) (q (w 0x35ce16c82db1a6d 0x12b26bac2770b5d 0x87c0334d7791e6 0x130c0944d79844a) (w 0x35f61f6886a9af7 0xc1c172852513e9 0x27d613082771056 0x15b42a785651111))) (q (q (w 0x35f22a7c39709ea 0x1c442c783f307fa 0xadc0cd822f11f2 0x13d44fa85ad0ba6) (w 0x222c123888f1102 0x153e2a783971086 0x77c2aa856b1111 0x2cd24fac39709ea)) (q (w 0x20426bfc86b0c5a 0x27d42a78d818b92 0xfcc1fe8d7e8a9f 0xecc43549f59116) (w 0x23b43dd4d7f8aca 0x361626986969b07 0x1cca6c3c3b310fd 0x7ec68e4733861e)))) (q (q (q (w 0x362e183882b1b13 0x5140ac8d830eed 0x1eec4f787989b07 0x36360a2815902c6) (w 0x353a5d9c4031765 0x8dc1f68d4f83be 0x36465c887209b1f 0x1e626c9cd8f10d5)) (q (w 0x5640b187bb153a 0x365e1978d95828a 0x20aa6ccc58d0bfa 0x364a6cbc93b1b2e) (w 0x10e42b04d9387e6 0x101443f86970992 0x1bbc2c88bb313ea 0x170444681830a36))) (q (q (w 0x13d44418859060e 0x222c44788431102 0x2714341897f1112 0x7ac11745618d0e) (w 0x163c28e857b03d7 0x29a4408451d8b22 0x132425385c90832 0x194428e89f510fe)) (q (w 0x164c2a781830de2 0x20ac6c487f51386 0x23e44ae89c50ac2 0x220427a86810d0e) (w 0x1476444888b111e 0x223c2a7cd8d15d1 0x27d65458d868ac3 0x634678802719cd))))) (q (q (q (q (w 0x16ec2184d8788d6 0x204454a8a691b0e 0x20ac6c485c91386 0x14746cb82c10ac2) (w 0x210c440851909ea 0x35fa28ec889111e 0x15b42c3887f1712 0x179c2b0c5e50992)) (q (w 0x19445c88d650506 0x2ecc37786f10d4e 0x27140c1851b0a46 0x24044cf85c112fe) (w 0x220c34086830d0e 0x362c12588810fb6 0x91c3fa8d891056 0x2224421888b0a3a))) (q (q (w 0x2b022c3c88f09ea 0x1acc39a8bb30ac2 0x35943398901138a 0x19445c882810512) (w 0x60c37786f10d4e 0xcac2e0851b0a46 0x36246c6882b0b0e 0x91c12587f51b16)) (q (w 0x1f6c44188890a3a 0x223c421888109ea 0x13a451041839116 0x1cd4340830715d2) (w 0x2602274c7111452 0x14766c7825504ae 0x20aa2b0c1691b05 0xcb457482ff176a)))) (q (q (q (w 0x163438d868b0ac2 0x22042e4851b1022 0x222c447856f1086 0x15860c184f7111a) (w 0x135426982890e3d 0x15bc51085e50656 0x135426986988b0f 0x4c46c9858a8d4f)) (q (w 0x1a0434389d1138a 0x36442dc4d7f8ade 0x13bc2f284d30512 0x1c64389895312fe) (w 0x27446c74d838b16 0xff42c3886b0e6a 0xcac6c183f3080a 0x15bc3ed888310b2))) (q (q (w 0x91c3fa8d7f1b1a 0x27044154587847a 0x1fd428d8587060e 0x13dc2b0823d048e) (w 0x223c42188810306 0x77c67841839116 0x13de6b282e50406 0x36122b0c3b90ad5)) (q (w 0x15b43a04d8389aa 0x253a6c3c5e51b0b 0x7c42b3494f81f2 0x6e42b68d8f9302) (w 0x16cc2de8d630bca 0x223432085ad04c6 0x222c27b82610b3e 0x222427a87db1106)))))) (q (q (q (q (q (w 0x13e437886510d36 0x25fc34089010306 0xb9227bc7f50d06 0x13d42cf85951406) (w 0x1a0c4bf86811202 0x77c0c98cf09407 0x16b413082e504f2 0x66c6ad85669ac7)) (q (w 0x173c2f285330ada 0x19041508d630b66 0x25fc27b8a03111a 0x1a0434188f91202) (w 0x1a6c444888709ea 0x280e415818309f2 0x153a338c671045d 0x220441583071406))) (q (q (w 0x66c65c89808a9f 0x15ec2b381eb03ea 0x222444384f50ada 0x60c27c86f10ca2) (w 0x360a0fac88b05be 0x1e62501c58f080a 0xbfc18a8d91975a 0x36766ca832d1b37)) (q (w 0x7ac16882711591 0x20442f2857b03ea 0x1bc432885c50b2a 0x222c16f818309f2) (w 0x13d44448d890fea 0x7d450185e89593 0x1fd4564888d17e6 0x220c42c888b1b12)))) (q (q (q (w 0x13e4377888909ea 0x17646904a038306 0x3664299881103ea 0x6ec0de819b033a) (w 0xc4c3fa85fb03d6 0x280c4458d89061e 0x1a1c47c897f138a 0xb7c6ce86810d06)) (q (w 0x1f6c44188810a9e 0x1944444888709ea 0x6760c184f90de2 0x222c6c482470fe9) (w 0x13dc123888a83eb 0x32f227bc19d060e 0x204432081af0b26 0x363419582c10586))) (q (q (w 0x91c5c887f504fe 0x1f6c44188811116 0x253c3cc454f910e 0x13dc2a7494f8f76) (w 0x6740fa882b060e 0x222427c86f10d36 0x2e3a0cec18309ea 0x28a42c68405038a)) (q (w 0x15bc3ed88831b2e 0x10546c984ee83eb 0x8bc00481a689ef 0x1654202868e834f) (w 0x179451484d509a6 0x1a1c4bf89c51442 0x363427cc32d0d06 0x15bc0c1888310b2))))) (q (q (q (q (w 0xdf43474a03833a 0x13c426a84d30b2a 0x254c2c48a210bca 0x1a0c3448d7f12fe) (w 0x15bc0c1888310b2 0xa2464c468f847a 0xdf42784ac98b2a 0x153a64cc4050b16)) (q (w 0x134c64c86a70c7a 0x27144a984f709aa 0x1cd439d873d13a2 0x1a3c1958ac90bca) (w 0x280c11e824b049e 0x220c42c88811b1a 0x222c2b781830fb6 0x13de4158307033a))) (q (q (w 0xaa403b85f90d29 0xb9417480090b3e 0x13a447c8901045e 0x60c3ed88591102) (w 0x6740f28247060e 0x222c41584f70fea 0x20445f98d6c89ef 0x21ac3aa86d90a3a)) (q (w 0xfcc1fe84090a76 0x27444e28a290b1a 0x221c27a86810d0e 0x1476440856f0306) (w 0x22341628a951021 0x220c2d985951592 0x153e0c184f50fb6 0x40c25e8d4f05f5)))) (q (q (q (w 0x178c26184c910fe 0x1c4c4e8897f0a9e 0x153e6cb81f50e22 0xc5418987990a3a) (w 0x220450182ff061e 0x674445856f0306 0x8f44e0451d89ee 0x147627b851d0b3f)) (q (w 0x2eaa27cc56f09f1 0x2e3c0de822f03be 0x27144a9858d1932 0x1a04343868911f2) (w 0x15bc0c187db1106 0xc5418987990a9e 0x365427c82ff061e 0x60c44188591102))) (q (q (w 0x91c27b819d0ade 0x60e445851d0fea 0x58c0b4894f0eed 0x223a0cec14502b2) (w 0x36142c641838306 0x210a0dec5330a76 0x6bc0de41838306 0xadc0d48980837b)) (q (w 0x9842d685d30b7a 0x34740ef81f105ca 0x27140de88871386 0xcb434086871202) (w 0x223c6c48d8b1056 0x15620dec8811b1a 0x163438889d1123a 0x13de36c81af0a76))))))) (q (q (q (q (q (q (w 0x135426983fd13ed 0x28a454d84f98992 0x25fc4e28a7b1442 0x13a4341868713a2) (w 0x14762b7830715d2 0x26042a7c1f91419 0x9dc6ab82b70352 0x147441589c317e6)) (q (w 0x22242b784f7110e 0x22044478d8d037a 0x210c0c1888310b2 0x15b40d58d8e837b) (w 0x173c2de85e50a66 0x35b44438d630b66 0x1a0c480897f0b92 0x362c415832d0d02))) (q (q (w 0x363444788111b12 0x326427c44f79102 0x27144a98a211452 0x1a2453d84f992fe) (w 0x2ba44e886830d0e 0x220c42c830709d2 0x223c2b788810306 0x1a1c27c86888a3b)) (q (w 0x13e62b7832d0d06 0xc5417d80ff0f31 0x77c347c4f905fe 0x220c42c8a7b0ab2) (w 0x15bc6c687778306 0xc4c5c7491d9056 0x32642c682c50586 0x254c3888d97065a)))) (q (q (q (w 0x1c1c38289d10d16 0x1f6c4418519123a 0x221a48ec56f1b1a 0x222428e891d0b92) (w 0x22044478d8d09ee 0x6f642181bd1022 0x10fc2cb80790d75 0x132454584a70bce)) (q (w 0xff443583b310fe 0x25741cb8883080a 0x13de341897f0d02 0x14ec2908533110d) (w 0x10ec4f5491d8336 0x21fc54584a700f2 0x21ac2f083b309da 0x164420283fd09ee))) (q (q (w 0x254c1178009123a 0x1a2447c895d138a 0x220c42c86810d0e 0x159c0ef85790fb6) (w 0x253e2b68565072e 0x69c0cd8bb91385 0x27de15088f9045e 0x178c21f85970e3d)) (q (w 0x13dc26484a7061e 0x2b6c2b5887f072e 0xff4117886b03be 0x326448e83f30806) (w 0x27144a9858d0b1e 0x1a2447c895d12fe 0x216434086830d0e 0x40c545887e9407))))) (q (q (q (q (w 0x15ac626839701c2 0x19144fb4a0d9102 0x77c11781bb0bea 0x220c47c895d141a) (w 0x13b24fbc2c10fb6 0x360c34b85e3088a 0x163c0e284030316 0x1c4439a8c990b1a)) (q (w 0x20ac3cc89f70dba 0x2ba418783150626 0x36145018d97065a 0x220c42c8881033a) (w 0x210c15087f50fb6 0x365441549f7837a 0xaa46cb82e5129e 0x159c0ef822f054a))) (q (q (w 0x240447c88810ada 0x66c6ad8cf0929f 0x280e5ea8533031a 0xcb46ca8d631055) (w 0x173c2c6871b0d16 0x24044a78a030a76 0x35b444087f511f2 0x253e40885c9110e)) (q (w 0xa4c07c802f0245 0x16cc2d682790522 0x1d543dd87991b0e 0x36540b5815902c6) (w 0x1a0439a832d028a 0x22044088d6d129e 0xc546c8882a8eab 0x22243aa82ff060e)))) (q (q (q (w 0x253e0818b388eab 0x210c44489f70ea9 0x15bc3bb4755837a 0x22040ce851d1056) (w 0x77c49247778542 0x24745c7822f1386 0x71417f830f0626 0x365c196858d1932)) (q (w 0x1a2c32e89530e22 0x1ddc383870513a2 0x22040ce851d1056 0xa842b787db1106) (w 0x1d540de87f51086 0x1a3e6ca868e8eef 0x35c42ac882b03be 0x60c441885914f6))) (q (q (w 0xc4c196491d8ade 0x20ac1618d9503ea 0x1a2c38884e91b2e 0x220448e870713a2) (w 0x1d543bb88110b92 0x6f60de87f51086 0x19162fa8645034d 0x4d20dec1bd111d)) (q (w 0x158c1f64755812a 0x1e623bbc3f3135e 0x132426c887f129e 0x25405e491d8986) (w 0x7140e382bf0112 0x1234130826504d6 0x185c3658d650a86 0x1a9c31e864f0df2)))))) (q (q (q (w 0xdf426c84d31b06 0x13c427785790af6 0x187c1838a5b0b1e 0x254c34389c50d0a) (w 0x21aa044cae90d12 0x20aa05ec3fd0eee 0x363405e80891242 0x270c28181af1102)) (q (w 0x24044418859111a 0x34ca044c7f51112 0x248c2b485df03e2 0x134c5e4886b0766) (w 0x15b42bc84810986 0x21fc29d853d0a3e 0x296c2c784f109de 0x221c441885915ea))) (q (q (w 0x1a244a98687138a 0x13fc4408d8d15d2 0x13dc6be40bd9112 0x71e1f9840307fa) (w 0x36341838ae9017a 0x21aa05ec8891102 0x1324269891d1792 0x13bc29e851f0af2)) (q (w 0x220c42c85910b1e 0x254c0e382659112 0xcb43438689138a 0x20ac0fd892505fe) (w 0x221c4408d8d017a 0x22244cf808909fe 0x898fea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1805979736741134342),(6,1425454),(41,23576488659887274332389382),(53,133055538471123),(56,12215115830),(62,127242468005662085500534803),(63,703177750965524787600633831443),(67,927841585306673206),(68,562184191338659517648325721454605326745646),(73,534854176828936409132123234440),(93,212523165492200682788326650029407069528578917757329434),(116,927841582420713503),(117,129207784546474),(152,111225787599529900205940815),(156,716157013416132753),(193,14362107990),(197,14905419600110310195234),(206,7895643359994905542689),(209,255045873673483133110347685906),(210,10846928735012546469894),(211,747804643539490373091471999016),(222,1017931171113910320),(227,6511235379272793879177448464719932),(231,15637799081),(233,7674629255567074533516),(235,109413823348873),(243,1342104577880981547),(244,1342130966160048171),(245,747805852612901954708832616486),(250,33618106069145009582322096114794204290354862489644),(261,1094503917571096746),(297,2271877479334687806636249575604240),(301,11879694480),(302,833265998702682264),(306,275402449259876445034404332947934740965551454808309792),(308,11585073225236054728730),(310,11289920813158069854226),(311,11289920815357093109778),(317,8929070911221921120426),(323,123615100291544634567647238),(326,63140865383266934065693321275441217602),(343,1044962122311065769),(368,129206509478033),(417,14794739153262386675778),(426,133604757168309),(428,309514329630174497402702397472),(429,2028456387322359838346025126608914),(430,12027664488512367419398),(431,12027736546106405347334),(432,12027736550504451858438),(443,8966135552647921811606),(448,1860037229746470986),(456,8966167083895043580058),(460,2332724719933924086383570313297926),(464,896368328807712184897381187660),(465,1486246156383649867),(466,1486246157188956235),(488,113259362254895),(494,15906209933),(500,1049465170907709608),(521,14027440272),(522,12987016787981905813536),(525,247615514129579597174357114886),(527,9003105606939157643476),(531,12470512451469814947858),(547,309519165923712737481087778833),(556,1094503917571219669),(560,73752592536779443454320793),(565,73450729886136926427529384),(586,1026940026482163865),(594,37783211921949166198521888),(596,240188176272891670371462545434),(621,2028478672963555933725056765018140),(625,14832844956),(626,12987016787981636993041),(628,1020100375472462402827751743536),(633,2535581007247682056356713288040480),(635,436961609539799465611248144405375297880124),(636,170159960976375138586196315947073758691360),(637,194621209362531),(638,282280554095039643588122443794),(640,15705358563),(641,16242229475),(642,16242262243),(644,133056746512539),(654,529872492916537448010896244768),(672,8966176069101918019757),(673,1621353597059530792),(677,128108541313192),(679,102816284008621),(687,1094503917570736158),(688,129207784661162),(702,2515288693821595292415957181939756),(703,127008761110697),(704,15906717900),(705,15906717868),(706,15906472108),(707,291302477584231965642934744574133545697329),(719,12550791217),(723,134704335896755),(732,1675403390463148084),(735,134706416484532),(742,1751962934055714870),(746,289712427268365146958739079202),(757,1094503916765667511),(758,1751936541212688390),(759,126458200187082),(760,1769950939722170374),(761,1787965338231652358),(762,14315123789751604543522),(763,1823994135250616326),(764,1842008533760098310),(765,15089887040847405711394),(766,3023169),(767,3514655),(768,3547451),(769,37782916774058281973399612),(771,3318025),(772,3318029),(774,13356235439114648641634),(775,3318031),(776,3547409),(777,14499591230488700059682),(778,1661881594988331040),(783,3449113),(784,3547417),(787,3416349),(788,3514653),(789,3547421),(790,129206576603341),(794,12550668447),(795,3547423),(796,14647165183078376472610),(797,14794739135668052885538),(798,14499591248083033849922),(799,1801502529956790326),(800,1765473732937826358),(801,37782510927659966457446429),(802,411078048925814595148352666896638757109794),(805,3186987),(806,8377170021389043374715695199281226),(808,3350827),(809,1445681871819456550),(812,3481903),(814,3547439),(815,13893156939),(816,2170465435547780508135207559380998),(819,4317051569788667977746),(820,3383607),(821,3547447),(823,2842945),(824,18136064235226508149735462),(827,3121467),(830,3350845),(831,2842959),(837,3547457),(838,3187015),(839,19549669750389670130087547300618008400319069298736),(840,1819516928466272310),(841,14647165200672710262850),(842,1837531326975754294),(843,14942313105852063088706),(844,15052993570294320398402),(845,3219811),(847,3285319),(848,3318087),(849,3219787),(850,14020628946655025913948),(851,123315045737123898500644930),(853,11585118278274758623261),(855,128108541386920),(857,3481935),(858,3514703),(861,282280555275775397087943393298),(864,3383639),(865,3449175),(871,133606502392039),(872,2842911),(874,3514715),(876,1044962122311065775),(877,102266997989527),(880,7160225445169943149278860122120266),(882,120410617757883),(883,37783211994004011390222362),(885,133605830877365),(886,13960339661),(889,3383655),(890,109412682432649),(893,1589806406348177440),(894,1860046026913169450),(895,2973999),(897,13624410271),(903,11806208973589243494429),(906,96768768606367),(907,32342381650910976496230442),(911,35365286459720864111280180),(913,109411771653769707727052827),(914,34156139261156903793066016),(915,1382641371768307718),(916,101167351906343),(917,10738720795),(918,133605831188693),(919,133605831123122),(920,1094503917571203273),(921,123617277192009961460531234),(923,1026942225639629000),(924,8929215044004330725581),(928,15839617250),(932,127006881923177),(938,1288112508703596570),(949,133605831139541),(966,127008761307337),(983,1053910488633172043),(999,1026938926769242319),(1014,113812742340767),(1020,1067478470241165512),(1021,103916332564659),(1022,1026942225236975816),(1023,34156139369260888915304480),(1024,8412706209940329005213),(1025,1589832797848731696),(1027,34155991763778151360233489),(1131,1094495120471548102),(1132,13429788191944845393964),(1133,95667176218673),(1134,12322934001327489499206),(1135,125359158403281),(1136,13893189713),(1137,13893189833),(1138,1035914785378320431),(1139,3383583),(1140,2629919),(1141,1445673074652561430),(1142,100616052662425),(1143,10551947470165694996502),(1144,113813212446865),(1145,1562782060006162458),(1146,837722313356206107),(1147,1094503917638443206),(1148,3383599),(1149,12986944725439260139551),(1150,8486484160886587252763),(1151,2892063),(1152,3383611),(1153,2892091),(1154,1035907085978312785),(1155,711647912471961630),(1156,12550791334),(1157,2028448957264014187371642338213922),(1158,12214730855),(1159,1058466873409683663),(1160,968389932254576791),(1161,100615380738099),(1162,1094495670428688586),(1163,1040456872678252694),(1164,1026940026482221263),(1165,113813212455110),(1167,1026937277300465809),(1170,1094478076094898346),(1171,11806425149669892284448),(1172,981870488190722141),(1173,702623118883528763),(1174,13960339527),(1175,101167351095319),(1176,8412670174545569169553),(1177,14698537158),(1178,10604380193),(1179,8043712770668483002454),(1180,118209782210714),(1181,11806479192865622130736),(1182,118211393167510),(1183,102266998014131),(1184,1445688469694529562),(1185,1445688469694595114),(1186,309514328670813196232205615135),(1187,7490080713748104462364),(1188,3121505),(1189,118208238706841),(1190,968361891486449817),(1192,8523422702080295076047),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1196,1292586425543950368),(1197,3121473),(1198,3383643),(1199,2892123),(1200,2842939),(1201,3416379),(1202,2580767),(1203,3121499),(1204,29319845686888028321480733),(1205,118208171548817),(1206,1040449725382910154),(1207,1414228693312036890),(1208,3023135),(1209,14362787904),(1210,117659959279646),(1211,11812593837),(1212,12214829143),(1213,1040432131183337622),(1214,2892119),(1215,3416445),(1216,963869287847886934),(1217,14315123807345938333762),(1218,98967590600828),(1219,120960977592474),(1220,133606032556210),(1221,16309330098),(1222,103366643826843),(1223,12617998514),(1224,1589806406616612896),(1225,12550660246),(1226,1062978718233223343),(1227,12214599767),(1228,118209782218911),(1229,1094504467595583658),(1230,127005875372207),(1231,3383631),(1232,1589814654229102662),(1233,3416411),(1234,127008023118031),(1235,8412683688093633077452),(1236,14832607381),(1237,120960977617103),(1238,1044962120432017583),(1239,127005875364010),(1240,127007217606831),(1241,7896143326083057901743),(1242,85766269542459),(1243,8486340029205837258813),(1244,8929061886975671803965),(1245,8966104026902922125513),(1246,981870487116439579),(1247,16309330130),(1248,12550799535),(1249,16242098279),(1250,3481969),(1251,4612172457219889520669),(1252,14631010397),(1253,11806479192865622130720),(1254,15906513068),(1255,14295900304),(1256,3383659),(1257,309519165923766777377276010522),(1258,11806208971939372072977),(1259,792727553399988360),(1260,34156139382775536758947882),(1261,968361341596418201),(1262,2974017),(1263,8117553768722064375948),(1264,3121515),(1265,102816753819802),(1266,102816149790893),(1267,1445688469694595098),(1268,19647258443769736931311642),(1269,247613398103517356855681761286),(1270,247607957051759260403119570950),(1271,10738720925),(1272,1860046026913366058),(1273,37783101309053563100954672),(1274,57493877713855375860888194889378512922),(1276,121510196510876),(1277,111612981035162),(1278,15772278982),(1279,15772434587),(1280,129207784259693),(1282,129205167063215),(1283,86871083057199),(1284,3481963),(1285,32644945066126123295170586),(1287,12685009069),(1288,11745444009),(1289,11745411227),(1290,13355929156954310008879),(1291,3416427),(1292,96218610188433),(1293,1058466323049865370),(1294,95667175825457),(1295,79169199677487),(1296,14020088508102268911676),(1297,972895730905194646),(1298,79170139324463),(1299,1094495120404332698),(1300,13577366650333239574576),(1301,127008023109834),(1302,101167352037427),(1303,702630265642000443),(1304,8412710711340798935190),(1305,8412710711340798976150),(1306,11812593819),(1307,99517681959056),(1308,113253993013265),(1309,837728358858350635),(1310,34156139337730741036646417),(1311,13960339611),(1312,15772016806),(1313,126456253759655),(1314,8486326530506415726742),(1315,1035928531555958934),(1316,2028404386284037923462673126932486),(1317,14698152095),(1318,1094477526070509718),(1319,1094477526070542490),(1320,119311374598343),(1321,29319845722916825407553568),(1322,13893157019),(1323,3023201),(1324,1094495120471548054),(1325,309519165813032273038830600224),(1326,1094498968963555482),(1327,995408229403074696),(1328,29319845722898681519357974),(1329,11584965138294637936671),(1330,120410617782426),(1331,10551929440923711389721),(1332,1094498968359362743),(1333,124807925784691),(1334,27808651491856696322809878),(1335,127007620407462),(1336,1292566082363932698),(1337,14765744338),(1338,11806479192865420607517),(1339,986391685037965471),(1340,73752592532275843088703636),(1341,13356005721448725102666),(1342,7674741838960152158348),(1343,4612122915974116933661),(1344,104576695564619044209549341),(1345,134702725243050),(1346,29319698112917294823981078),(1347,10551803340134145040406),(1348,1040449725517127830),(1349,12765709902292852490266),(1350,34155991763778153507848224),(1351,29319845736440270149648410),(1352,87421443293329),(1353,120410416455825),(1354,1099011914909311159),(1355,1630397080600928354),(1356,12765561280206010277917),(1357,13577312604388663763017),(1358,102815075917981),(1359,819708463931842614),(1360,120407194837137),(1361,6715317473095985897526),(1362,29319698112943136233275424),(1363,102815746965565),(1364,13577312604388730871887),(1365,819708464737247286),(1366,909820593754554513),(1367,1094503914618151066),(1368,126455716888743),(1369,1873550777474809888),(1370,133605831123154),(1371,8486475169637500305608),(1372,1058448728716075162),(1373,9039999095634050605222),(1374,1585355586030764112),(1375,1562802403186180128),(1376,114859759342597481028821024),(1377,2535581004224740196409047903346705),(1378,309517654212968340240143351840),(1379,1585381974309830688),(1381,2974049),(1382,37781330205425513064038426),(1383,1589788262728417302),(1384,10671538203),(1385,10671570977),(1386,1040456872812536015),(1387,130306021105866),(1388,96720780746995556891885600),(1389,129207314809039),(1390,103366643802266),(1391,128108541313191),(1392,13577312604388260962352),(1393,8486331036855090659496),(1394,240188176272891670370858786847),(1395,819690869933613073),(1396,11806479192865622065184),(1397,8560329705974331457736),(1398,134155989614649),(1399,73450582312183786861117594),(1400,15772287183),(1401,13892198475),(1402,309514329630138468605683433504),(1403,3691638735738239548982752413351968),(1404,133604757135541),(1405,14020088505352482938909),(1406,12765561280205473407007),(1407,15680295474736128606282),(1408,1040450275608510671),(1409,1418702609883824188),(1410,96718234826095207838384153),(1411,109962371203209),(1412,1914091971287842864),(1413,121509995208909),(1414,13356465095208189386826),(1415,133597307232307),(1416,8412701700842472407194),(1417,1094478076094898330),(1418,128108541313201),(1419,7708172377343631389729685710012442),(1420,134156726722611),(1421,1058471271456170138),(1422,1044962122311327951),(1423,129208120172751),(1424,12766079252987701321810),(1425,309520072064724675183499501597),(1426,309519165923766794971811274812),(1427,27808651527870649867649046),(1428,4612208486017445355549),(1429,1860037229746470938),(1430,34156139369251542462447686),(1431,32040223946947669793529928),(1432,129207784677578),(1433,1094503917571113162),(1434,1058470171944542412),(1435,247605539200129040543652315170),(1437,990912328102273183),(1438,127006881423459),(1439,122407096840658888262115334),(1440,1878069771875745852),(1441,13577366650333239771216),(1442,4612203982417885093917),(1443,1103511116020621519),(1444,1049465722005741770),(1445,8412701696994047139994),(1446,34155991687204313848217632),(1447,12765709898993713274909),(1448,15772278865),(1449,29319808829428677921341469),(1450,12766097217358431739983),(1451,827042477460455760500823244872),(1452,1932097572630626384),(1453,972895731106177177),(1454,282280554205729115229634494482),(1455,2744641),(1456,454634191891773956306766173656031850725442),(1457,11806353092076122865689),(1458,1878069771875745884),(1459,14020088509751939129436),(1460,118761684885575),(1461,1089990971021189321),(1462,8929206035155875692742),(1463,1558361475721682970),(1464,62871522110316104501043340),(1465,127008761372873),(1466,126456051720246),(1467,3724379633863331451581623626217549261437100038),(1468,129205167079578),(1469,1094504467595583690),(1470,1040450275608436886),(1471,972895730301067417),(1472,1504253408134668358),(1473,129207382007962),(1474,129207382007965),(1475,120960977551517),(1476,827043686533867342118183862342),(1477,1630361895557636173),(1478,133605428519127),(1479,259998239548003133278107533346),(1480,123616834470152191827386402),(1481,1715924790516842528),(1482,37783211944482009621430304),(1483,1445708812874612768),(1484,11806208973589042167833),(1485,1094495120404332701),(1486,129207382007995),(1487,122105197422654854925770786),(1488,127008761258150),(1489,102816485294234),(1490,9003056061295472607383),(1491,1089973926376063130),(1492,29319845686869884500394006),(1493,103366643761309),(1494,129205234262173),(1495,777500098112323837167787278395),(1496,819754099772031030),(1497,13577366650333038387277),(1498,133603280773303),(1499,120960977158219),(1500,1094477526137757862),(1501,29319808829438021958082586),(1502,1026942225773822109),(1503,1058449279075868826),(1504,262473513392659557448776220706),(1505,120410953146527),(1506,134706416484541),(1507,309514329630138468605683425297),(1508,454634856505781752285016908601761049657410),(1509,87421711761553),(1510,827009236169938983353821290570),(1511,37782916796570231252451357),(1512,119861331804371),(1513,126456052441258),(1514,8560329705972183711912),(1515,1089973376687325334),(1516,65288783422205408773849233),(1517,127008023060630),(1518,125358889951436),(1519,12214255646),(1520,12987070831177098764368),(1521,282280555164959807612756787240),(1522,125358889861273),(1523,129758144315579),(1524,309520072655047510439846445088),(1525,13355969693751284949066),(1526,1589821252104241226),(1527,29319845736440270149992480),(1528,128106460790951),(1529,133605830910133),(1530,8523422699330979070151),(1531,8006855301971831169081),(1532,1441255788969852960),(1533,5829873742162616893457),(1534,19647258443765338347929626),(1535,19647221500734295821754394),(1536,103915862720668),(1537,103915862761628),(1538,1026941125456904346),(1539,1094498968359354550),(1540,100617260572822),(1541,1035946125889749142),(1542,1094498968963571890),(1543,1094498968963571893),(1544,3367548648892260790728930442054176270729756678),(1545,8966135553749580988598),(1546,1089973926376104090),(1547,11745443889),(1548,11806704430571753766944),(1549,1040432681274695830),(1550,8080619775119255486618),(1551,125359024103578),(1552,7933032298535013712047),(1553,968388282986971311),(1554,1040455772025569454),(1555,87971601817750),(1556,8043465016613079097377),(1557,11806208973588706598929),(1558,52780920610863),(1559,15906611372),(1560,1040455773166624934),(1561,8523422700980582056135),(1562,8523413693780991590574),(1563,8929061902373466046614),(1564,8929260061856581927062),(1565,309519165923789295375412863002),(1566,129204025663563),(1567,11031603344631304355874),(1568,121510062260368),(1569,125908511481958),(1570,1044962121573064870),(1571,79171280298031),(1572,9003047054645235482792),(1573,130305685299354),(1574,1058470169796755610),(1575,8929210537655118815386),(1576,111225787599529899735777297),(1577,1072111691360620170398830813226),(1578,100615985512601),(1579,128108541427911),(1580,7896134288640320413774),(1581,113260302041135),(1582,62871743471239490652143663),(1583,13577312602188029493265),(1584,86867861692463),(1585,702630267789516861),(1586,37782916841612276182507549),(1587,7139947978865406967813683114868815),(1588,7600896314770914394139),(1589,12987070831177165439005),(1590,119861130215514),(1591,113261375897744),(1592,927803650880184367),(1593,134154445988024),(1594,113260301385775),(1595,1089970077414260850),(1596,837768498281513018),(1597,986391134678106271),(1598,103366643761311),(1599,810742502202261534),(1600,98967590600768),(1601,101716638163113),(1602,12416573609),(1603,102816082665626),(1604,1040455773099507878),(1605,1094503917638443174),(1606,102816753819818),(1607,121510666354899),(1608,113256207884305),(1609,119857237205085),(1610,87421577068602),(1611,96218408804502),(1612,111234162421339913628229664),(1613,12322906976431257542726),(1614,986391685037899935),(1615,819734302320672815),(1616,309519165923789311318398599185),(1617,8633787863964255625246),(1618,7969961829223346978968),(1619,8670960626968637456412),(1620,8597218685024632193230),(1621,12765628834750780792858),(1622,990912328639144093),(1623,1271288134118283426971757827006145081196797986),(1624,13355929156955920621615),(1625,8043492053604476100638),(1626,1094503917571219657),(1627,1053925882802675799),(1628,127008760996006),(1629,1089954680358510679),(1630,8929061902373466046630),(1631,96768768655403),(1632,15772025007),(1633,1058472916629209118),(1634,1058432781501906974),(1635,118210050842783),(1636,115459191160925),(1637,1103511113872875695),(1638,129758144315435),(1639,65288783476248604570755208),(1640,119861331779735),(1641,134706416558269),(1642,8412539555311223431340),(1643,1035946125620854867),(1644,851281496925184150),(1645,8486475169637231820950),(1646,15385147569556775731260),(1647,309519165923789313519502458912),(1648,13356005721448725102634),(1649,126458200187051),(1650,702614872478982169),(1651,1058472370967756987),(1652,824246703410593945),(1653,927820695659610193),(1654,1053967119656853683),(1655,1094475876803190950),(1656,129207784276138),(1657,129208053055695),(1658,8634098664021563957402),(1659,12765628834200420999194),(1660,13355924648408021327914),(1661,128104380170377),(1662,968375087236792473),(1663,124806650757288),(1664,8412557571359201657000),(1665,134706416476340),(1666,11695686131284848214050),(1667,1099011914909573335),(1668,123615100178952994481725446),(1669,309519165923789306371401580573),(1670,123615100178952994213257234),(1671,990912328102273181),(1672,129207314825403),(1673,68915671624569631903293594),(1674,842273747780321437),(1675,13023964328121953026096),(1676,18777373889419200718953653516160606242),(1677,1103498469489172659),(1678,129207784300714),(1679,5829819707764255350814),(1681,100617126535337),(1682,1040432681274720431),(1683,13960339627),(1684,69823878640316744065187990),(1685,126454440845342),(1686,126456052301854),(1687,1040418382992457758),(1688,8523364137141049614495),(1689,124806986391724),(1690,133605361377451),(1691,927840490828922958),(1692,981870484633411611),(1693,981897975645864011),(1694,264946977058585753522872246294),(1695,1089984369185931311),(1696,133056342933559),(1697,963870386016215063),(1698,711654509138894875),(1699,6862891406993494630427),(1700,7896044219949998620695),(1701,98967590600800),(1702,1035926881885814886),(1704,8966144560948835467414),(1705,1094495120404390089),(1706,129205167055017),(1707,1094498966815842487),(1708,113259362123823),(1710,113260301647919),(1711,11806425149670160719904),(1712,11806208974138932191257),(1715,197919140020263),(1716,101716973568151),(1717,539805937133561809179447034001),(1718,16242098231),(1719,95667175694383),(1721,927843239607869518),(1722,1099011913835569335),(1723,27808651491857247890653210),(1724,1067467472507240593),(1725,6936696433977169379421),(1728,117659958829142),(1729,122408351372412926619615298),(1730,15772434541),(1732,129207784399023),(1734,963823652343128097),(1738,7896048690010092216353),(1741,71032287951064867268993085),(1742,6490952969671429659061836726149168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17246b684ff110d 0xecc5ab886a817b 0x1a340ef8569074a 0x1a4c4c1822f0d52) (w 0x15e41be84d30002 0x13c4277887f0ada 0x216457a8a5b0b1e 0x22244cf88f91106)) (q (w 0x1a244a98687138a 0x71c440819d15d2 0x2044044830715d2 0x2f4440819d1386) (w 0x193c0f546179112 0xdf42698d830002 0x13c427785790af6 0x27144a985910b1e))) (q (q (w 0x21646ce86870d12 0x67444488f91106 0x22023bbc82b1102 0x3844fa491d838e) (w 0x158e1cb856305f6 0x2474490c2ff07da 0xff443583f312ba 0x2484196491d9102)) (q (w 0xfcc1fe886b123a 0x67430b882b0eee 0x2244ae89c31102 0x185e44480bd1022) (w 0x77c43583b30ad1 0x15e4269822f1792 0x148429e851f0ada 0x296c2c784ef10fe)))) (q (q (q (w 0x23e4441885915ea 0x1a1c4e28889133e 0x71c574868912a6 0x2044044830715d2) (w 0x13fc440819d110e 0x22644480bd0c2e 0x1a244e2895304c9 0xbfc4c741c78d0e)) (q (w 0x158a132c277065a 0x21ac1f684f705fe 0x71c1f9840307fa 0x674044882b04ca) (w 0x185c27f88871102 0x2f4408895d133e 0x6f4421888f1112 0x71e1da88e28113))) (q (q (w 0x20ac28e8d8d1101 0x77c347888084cb 0x216453d856f0ab2 0xfb227bc1831106) (w 0x223a28eca3f13f6 0x2744044826509ee 0x6bc52040899086 0xcb46cd882a84cb)) (q (w 0x2204447819d15d2 0x6f44218889017a 0x7d205ec0890d02 0x3654196830f0626) (w 0x220444784e91056 0x140428c87110d02 0x6f404480bd0a9a 0xf2c2be40899086))))) (q (q (q (q (w 0x67611e8cc0817b 0x22412387f51112 0x274430641bd9086 0x15bc183832b0d02) (w 0x60c440888f1b1a 0x22412387f5047a 0x2fa20c1c1bd1086 0x1c841a0837d0b72)) (q (w 0x2e445c7858903eb 0x15bc2e282c30b0e 0x6bc440888f1022 0x1f6c44185190472) (w 0x1fd4127824b047a 0xc9419081bd048e 0x26021a0c8430112 0x8e40d486eb12ee))) (q (q (w 0x221c2e489c31022 0x1fd411e81830682 0xd064218089048e 0xb0c5c881f5171d) (w 0x161c2c4899d1022 0x223c19083250ade 0x164c28c81831102 0x220c1a085050a02)) (q (w 0x93c125823d0fb6 0x210c04482470fea 0x1fd20c1c1bd0a9a 0x8f442182471382) (w 0x2260c1882b0112 0x15920c1c4c909dd 0x6f61d98b3515ae 0x1a0a0fac3b919cd)))) (q (q (q (w 0xb0451643259682 0xed41f64341835e 0x226044888a89d3 0x317a27bc1ab1971) (w 0x1cbc218456384a2 0x77c60b457d8b62 0x17a42a984ac8b0f 0x25fc4d18b168b13)) (q (w 0x185e36e84148c1b 0x17b20c1c4090305 0xde44f5468f8096 0xf24226806d000e) (w 0x4d427684ef0bce 0x254c39a81150226 0x19d448086290bfe 0xc3407284d905ce))) (q (q (w 0x3cc2648ba880db 0x1c862018d188793 0xb9a397c4cb1531 0xfb23bbc32b0546) (w 0xb923edc8e31882 0x23e4480822f0552 0xa8c15286708553 0xc1c15486811276)) (q (w 0x19c607785ec8553 0x150a3fac0490bed 0x83c2c7858d06f6 0x350c3dd48118412) (w 0x1324079860c9103 0x247612a82389107 0x3012490c4ff1911 0x220a491c56b0046)))))) (q (q (q (q (q (w 0x2bf2441c0f312de 0xd0c31f494f873e 0x18f4365848c9303 0x84c10f85688d97) (w 0x15bc27c855a93eb 0xcb434089d103ca 0xb9227cc307048e 0x1dc5ae49f783ca)) (q (w 0xf9a4fdc2e905ca 0x1a641d2835707f2 0x24bc17343a58d5a 0x1a04473890111de) (w 0xaba356c0f3065a 0x5cc09441d983b2 0xa4414b82b6855f 0x280e1408be2925f))) (q (q (w 0x32f2506c39f1429 0x146c2c64a158352 0x1c9e393826e945b 0x2ec2564c0451081) (w 0x1f3256bc3190636 0x7e45d54b178086 0x2d0607f8d129673 0xc7a5aec25513c9)) (q (w 0x2f8e17c82fd042a 0x21f25f4c4030e3d 0xf1c2f44c41809e 0x317e1618b9f0d2e) (w 0x3265cc04510dd 0x66c1168ce78472 0x1dc393422d847a 0x11b456740778302)))) (q (q (q (w 0x2c9a393ca8f09da 0x1c9e393846508d2 0x4aa567cd05062d 0x13242f34b27803e) (w 0x346612a82369a0b 0x1efa690c3150f2d 0x10c3b04d4f9972 0x358e02187649ab7)) (q (w 0x626b2c0430e89 0xff43b043938726 0x1d8a648cc910ea6 0x39c5304d71808a) (w 0x35f62a3853694c3 0x2cfa6bfc04510f5 0x116c68d4d878092 0x2dd62e58b749b17))) (q (q (w 0x172c074c0e90f61 0x350c04f87689b1b 0x28e43a7409f88c6 0x363e165818a9473) (w 0x348a6c8c04f0f95 0x10c3b14d2384ae 0x3656021874e9b27 0xb6c06d4d978f6a)) (q (w 0x132c53040db8026 0x366602787c894c3 0x15a2570c24715c1 0x295c20a4d9b8772) (w 0x295c5544d9d95c2 0x91c63a4d9f882a 0xff440184149b43 0x36961cf8a8a9b47))))) (q (q (q (q (w 0x369e3b284c90ead 0x4aa659ccb30f99 0xc544694da98986 0x25544934dab8f4e) (w 0x10c3ab4dad882a 0x1c9e07987269b5f 0x1eca6d8c0470f2d 0x1d326d9c829009e)) (q (w 0x13c4144db58086 0x36e62e187a89b6f 0x32f26d8cdb10e89 0xb0415e4dbb835a) (w 0x8ac1744dbd8336 0x36fe3448675065a 0x1da6e0c1ad1771 0x27142c64dc3861e))) (q (q (w 0x227426587a89b8b 0xcac4938daa9b8f 0x372e07988089b93 0x37a6e6c01500c5) (w 0x941ef4dcf97ca 0x137404681249ba3 0x375626487269ba7 0x2925ecc2d317b1)) (q (w 0x1a043bb46198c32 0x1dde31788e712c6 0x375e167827319f9 0x4a26ecc02f00c5) (w 0x188c07b4dd19ba2 0x1d1207bc0790be6 0x33122f9c16302d6 0x12aa311c5c90b8a)))) (q (q (q (w 0x23221ccc4ad0732 0xc6463f4cc58992 0x15bc43c4ddb8636 0x255420a4ddd90ee) (w 0x1e5c18c8d369bbf 0x378e02387649bc3 0x221a4bcc979111d 0x231a5bacb751b02)) (q (w 0x221e4e188870b86 0x4e26c0cdb90f31 0x23406c4db981f2 0x58c3cb4de58932) (w 0x22dc432890a9bcf 0x7340d94de98fca 0x233c26488989bd7 0xc7411081249bdb))) (q (q (w 0x2f9401980609bdf 0x130c25f40d581aa 0x37c60a68792897f 0x1e4a531c1e514c5) (w 0x259c2f14df38996 0x37de10981989beb 0x1f2c6fcc5c50f61 0x17142e0881a9bf7)) (q (w 0x37f46a088209bfb 0x37fe02787c69a83 0x1d62700c04f0f89 0x55c3a24d4f9a9e) (w 0x366443c4e03829a 0x347e68f87c89c0b 0x381e41c81e51195 0x2fee7018bfb0e8d))))))) (q (q (q (q (q (q (w 0x2a1a701c5c11185 0x188c3d84e09829a 0x383628a87409c17 0x383e3b280450f99) (w 0x66c0ee4e1190fa 0x5260a4879c83bb 0x288258bcb170ec9 0x10c3df4e138e6a)) (q (w 0x356e6ad87c89c2b 0x385e3c1816910a1 0x38660ac81530ee1 0x386e0ac81690ed1) (w 0x38763b685c90efd 0x54e0a9814d0ecd 0x54c3b4815d0f11 0x387e45c819882a7))) (q (q (w 0x662710c8950331 0x8645bd475b8eb6 0x136443e4e238416 0x121c4474e258f2e) (w 0x4405f4e278f0e 0x21fc2e388969c53 0x223c2e388c890ff 0x38b65e88af89c57)) (q (w 0x17a2717cddd10f9 0x2102718c87d1bba 0x11740484e33809e 0x15a271ac1230252) (w 0xf3c0144e37939a 0x38ee297847e9c73 0x38f641e80f3113d 0x10c3ab80f30e99)))) (q (q (q (w 0x10343764e3f826a 0x40425c46ed86a2 0x390e02f83de9c83 0x391641e81e5119d) (w 0x23126ddc18f1b75 0x39264688e478b82 0x392e43a85c110f5 0x2332726c36908f9)) (q (w 0x7fc2b54e4f9c06 0x394e23a8a509ca3 0x1e6a403c249100d 0x14ca72aca8711de) (w 0x66272bc1ad03aa 0x170c3dd4e598f42 0x230c2e388889cb7 0x1e0c243888a9cbb))) (q (q (w 0x1d1420487a69cbf 0x398e510889a9cc3 0x222a732ccb71111 0x1e62733c8c50b8e) (w 0x20aa734c7a30b8e 0x2f3a415c76f090e 0x121c3cc4e6b8ade 0x258454c4e6d8ece)) (q (w 0xf546bc4e6f8d56 0x2226bcc5830b02 0x942f74e718b86 0x41c4df8d509ce7) (w 0xe3c00d49bf885e 0x33ea00dc06100ce 0x8941ee438f83b6 0xf761148d6e844b))))) (q (q (q (q (w 0x25da1c8c5130721 0xa8404f4cfb84aa 0x35be0b789ee813f 0x3362577c27115dd) (w 0x142c5c74cd9852e 0x2cde0bf8b36971f 0x1b205ec50d0179 0x61c408406d829a)) (q (w 0x6060c08a489023 0x2982524c4ff0b55 0x58c3214a61829a 0x35606880d48c87) (w 0x2eea10cc2190331 0x15bc4534bbb81da 0x1d5c0a787789ceb 0x51c543414f8f7a))) (q (q (w 0x39e61118cf09cef 0x2fec3ac81490f7d 0x2fee0a3879c8293 0x39ee46282490eb9) (w 0x242e29f853d1215 0x2a6273ec1df05d1 0x24044ae82e71632 0x28560c78a149533)) (q (w 0xc3458cc0e505cd 0xbd607f82f49cff 0x32aa65cccb90eb1 0x3b4265841512be) (w 0xadc11882f69d03 0x3a160f681989d07 0x38de1db8e3715e1 0x8da743c027046d)))) (q (q (q (w 0x386c3da4e899a6a 0xbc0ba4e8b9c32 0x1d3a034c06900ca 0x36841174e8d82ce) (w 0x20940b4876e9b43 0x9dc5228a4c9d1f 0xfb410f89cc948b 0x7f41db82370ad2)) (q (w 0xabe01782ae939b 0x3242748c1011695 0xad411d4e939522 0xfae20783ea9d2b) (w 0x3a5e08280ff0f11 0x249a329c6530659 0x3a343b84e998bfa 0x37c66f887b49d1b))) (q (q (w 0x3a6e07c80a70ecd 0x12b4255843f165d 0x15860fe85609d3b 0x211274fc1730245) (w 0x5643c44df39be6 0x37c66f88ea182c6 0x3a8e42081590f71 0x3a9642681590f89)) (q (w 0x242a753c2930255 0xcb42c883030602 0x2dbc605490b938a 0x2ea436e809512ba) (w 0x18ca754c3fd082a 0x242e47386811216 0x4aa33fc67f1935 0x5b46744eab88be)))))) (q (q (q (q (q (w 0xd1c2278cda9d5b 0x1704429444f886a 0x113c6054eaf909a 0x34760fe8d1c889f) (w 0x3ac617d8027189d 0x1e4a759c30505d1 0x266275ac85509b2 0x5a43a14eb782de)) (q (w 0x3fc6f84eb982d6 0x3af639684e09d77 0x17cc3c981610e9d 0x1f0c0ac884a8be7) (w 0x258c18388829d7f 0xcac48982e69d83 0x27da489c6890cea 0x25046154ec384c2))) (q (q (w 0x7447424c2b83ca 0x3832762c2390476 0x41c0a14e0d8a22 0x3b260fc82fc9d8f) (w 0x313a765c0910255 0x3fc0144c4f8216 0x261e08389869d9b 0x12f2767c471096d)) (q (w 0x1632768c3b5147e 0x111c4164ed3848e 0x1e5c73f88289dab 0x8c25c4ed78f72) (w 0x2c7e58f85049db3 0x1bf276dc23d197d 0xed462746fd83be 0x27e04f88809dbb)))) (q (q (q (w 0x2d922a8c551045d 0x9444f948818ade 0x2e0e0838b8296cb 0x235a66eccdd0d05) (w 0x15bc2ad4c339866 0x3b860fc8bd29dbf 0x20ea771c38308f1 0x3b963b188cd088e)) (q (w 0xca2773c2c71699 0x3841734ee98bfa 0x3bb611285689dd7 0x32aa777c9af0019) (w 0x274c40f467f8cfe 0x274e411881d0f1e 0x233c43e8cab113d 0x3bce1e783ba9de3))) (q (q (w 0x12ac731ce631131 0x3bd64bf89a31de2 0x143c35e81bf0c75 0x109c5748ac1040a) (w 0x1af619585e7087e 0x210442a856f18c9 0x21443c98845109e 0x3bde03d86bc98cb)) (q (w 0x1b4477cc0f30955 0x17244264efb91de 0x21ba77fc80b1dfb 0x5644274ea39d46) (w 0x5644224f01914e 0x19fe079867e9e07 0xb1c3a9896b0ee9 0x1a2c4a9832b0306))))) (q (q (q (q (w 0xc1c718873f0e7a 0x21e44368841101e 0x5ac3a94f0590de 0x2d92783c86f1082) (w 0x229c3ac830719d6 0x1d7a5b2c8471152 0x1cc27e4f0982d6 0x92c14082a71e17)) (q (w 0xcac47782e7037e 0x1a2c31b860115d2 0x3cc1838e310e7e 0x21c443c886d1082) (w 0x259c5104f0d8f72 0x34ec3df830715fa 0x211c4548891114e 0x3c4636a89129e1f))) (q (q (w 0x3c0c3de4f13812a 0x3c0678087c69e07 0x1ed278acdb30019 0x51e3c98771028e) (w 0x35da78bc1510ecd 0xe7c78cc0ed061a 0x3c760a2894a9e37 0x3c7e70e81691dfd)) (q (w 0x3c1a614cc291089 0x1cf44a984ed1ade 0x21f442083071c62 0x21441fe84f29e0f) (w 0x15dc2ea4f2186b2 0x6fc3f288b7087e 0x272c5108d050bd2 0x1c8a21fc3071582)))) (q (q (q (w 0x10fc4288a210ade 0x32ac1cf84a71e42 0x27444ae86e90d16 0x13b436f897f0dba) (w 0x21141838e62887f 0x2d665ac873c9e43 0x3c8e44d8f2107fa 0x3c3643e8ea31e19)) (q (w 0xc1c17480750d79 0x213c07988ef1df2 0x25fc21f87c70fc6 0x1a2c31b860112ba) (w 0x13b437486dd0dbe 0xff45ac8a208d7b 0x2d6618381590f92 0x2bf4792c95f09d5))) (q (q (w 0x2d6442887b507fa 0x3c8c35e8f01073e 0x226c4a787c88d7b 0xe7c3918caa929f) (w 0x23aa5acc9d112ba 0x1832793cd610136 0xd1c2704f2992de 0x5b44a54f2b868a)) (q (w 0x157458784a69e5b 0x24041cf81e513ee 0x229a587c9d112ba 0x1d62784cd6f1e12) (w 0x3ae675c877b02ca 0x27ea797c5c91191 0x3cc634589cb0c02 0x3af2799cf031121)))))))) (q (q (q (q (q (q (q (w 0x1b3e36784ff07b2 0x116c300896f0b5d 0x17a4270873f08a2 0x25be261856d07b2) (w 0x1a0434189011e51 0x3cc4798ef89d7b 0x3cd62e488129e53 0x3cde42083071c61)) (q (w 0x267c79cc3531935 0x288420c873508f2 0x50279dc3fd164a 0x3cf60568939022e) (w 0x1cd279fc6df0829 0x2e3a7a0ca21161e 0x122c3ba4f4386fa 0x10ec1ce8b5b0d76))) (q (q (w 0x12ac256807b0832 0x21c42c9846305ce 0x24e45698f049e8b 0x18044ae8f4501c2) (w 0x3cdc783873f0e6a 0x1c7a782c86f10ee 0x10fc254844507f2 0x5144f744a9873e)) (q (w 0x16bc20c84a91e0f 0x15d42d988a910ca 0x179c51082610506 0x180439a82e70bd2) (w 0x164c65586d712ba 0xba477b82e68953 0x1ba436f86011dea 0x3bde20a8949082a)))) (q (q (q (w 0x1f8c46588a71e12 0x12a62c98ebd0952 0x13bc784c3f90d75 0x1a244ae8953094e) (w 0x6fc2ea4f458d02 0x3d144e58ae91582 0x15dc1cf843f088a 0x15d62f485e70aea)) (q (w 0x13bc21d83f51e11 0x1cf44ae8953094e 0xe7c21f85750e6a 0x5144a68e168aeb) (w 0x22a43f288b70aea 0x13d4603494d88c6 0x274423d8a7b015a 0x288459287350832))) (q (q (w 0xb7c2c9839f129a 0x9445e5875e929b 0x5a478e87809e13 0x229c1fe8f0915ea) (w 0x38407a894d1196 0x211a254c4630952 0x12a4428884f1e76 0x70c7a144a99e0a)) (q (w 0x1c4451484eb0262 0x15bc5ac83fd0dba 0x2104428884f108e 0xc1c184830b0faa) (w 0x2d6628c84a9129b 0x15d4300807305cd 0x56436b862f11de 0x1f244a780f31d82))))) (q (q (q (q (w 0x21442c987e5116e 0x3bda2bac4631e76 0x1f1c07981591d7a 0x164c3f188cb109e) (w 0x4c41a98b3c8fc7 0x27444e28c9b0aae 0xff439a873b133e 0x2cf61cf8a210ade)) (q (w 0x3c342bac5750fc5 0x1b3c4a68b591e1e 0x130c231851909c6 0x17244074b598b26) (w 0x172440e4ef790ea 0xc1c77f4f059186 0x15bc6fa8caa9e1b 0x2bd4128875c9beb))) (q (q (w 0x12aa78ec14502de 0x3c7409f80e111e6 0x2294462884d07fa 0x1c42b485c903be) (w 0xf6420c84c30952 0x2adc22884e1079e 0x138c7958f3d1dee 0x2d6479e8f0d16b2)) (q (w 0x47403344a989c6 0xfcc3ba817301b2 0x8f404a80b90ea6 0x13b40c184ef0582) (w 0x1b7c4e58ae911de 0x3cc7608ebd0c5e 0x21043dc8ea3060e 0x476261886f10f2)))) (q (q (q (w 0x15d623185751e1d 0x3cc2479c2d719f9 0x105457a86e9049e 0x3a2c57a824b07fa) (w 0x1efc31183fd11e6 0x3ca470587c90f82 0x15a42b281df0b52 0x114427083d9079e)) (q (w 0x130c2ba8ab70832 0x4747958b590b26 0x32aa2bac4e30952 0x3ca2311ca2112ce) (w 0x2adc20c87fd199a 0x3cc4b786230fc6 0x212c42887b5108e 0x2d6426184630aea))) (q (q (w 0x138c254811d1e56 0xd5c1de871e8aeb 0x19fc6fa844509c2 0x140442786bd0e5a) (w 0x213441f85930986 0x3cc423885107fa 0x386420a47e38f6a 0x25742d486dd11e6)) (q (w 0x10643fe8ef91662 0x172440587e3156e 0x21443da884d108e 0x15d418383091096) (w 0x138c79584a9023a 0x476261846316b2 0x1f22254c9631105 0x243446245759946)))))) (q (q (q (q (q (w 0x220e2e4874a8fc7 0x3c0c61480a91b71 0x9444a98757082a 0x3c8444c89f30e7a) (w 0x138c44886cf07fa 0xc1c44d886d0986 0x27ea486c11d108a 0x3c84127824b199a)) (q (w 0x18044bf8ae91396 0x1ba436f85c90d16 0xc1c44d889309de 0x2a466d4967908a) (w 0xf644b38f031852 0x2adc22887fd09c2 0x225c44a85930986 0x22441fe8f2b121a))) (q (q (w 0x47608e889b10da 0x24360ac8abf15f9 0x24e419782c71045 0x1d9437482510d16) (w 0x5b40b78abd0f0e 0x24343e680f9028a 0x21f41fe88cf073e 0x1e1a4b3c89f115a)) (q (w 0x10540b4813b0152 0x3e44b3864d0dba 0x233c1cf890d0f9a 0x138c45686cf07fa) (w 0x215444f887d0986 0x208a09dc11d11a6 0x259e4648f3d0b92 0x10644b38ae50f99)))) (q (q (q (w 0x3cac4568ab707fa 0x21f444f84c309c6 0x4ec08e88d310aa 0x4ee0a58f16823b) (w 0x2e4a35ec6bd1e1d 0x21043ba8f3702d2 0x39d4454496790de 0x22a47a088a692df)) (q (w 0x2c3c7098e1695cb 0x2bd257ec593087e 0xff4427824702d2 0x2b9457e88cb0f02) (w 0x224257ec94d15cb 0x5bc3954b0f9e46 0x22a45b288a70c46 0x10fc59e8e168e57))) (q (q (w 0x213c1638b6296b3 0xff427586e90d16 0x1cac5ac88cb0f02 0x342ed8d3100e2) (w 0x1af4587894d15fa 0x1464367849712ce 0x12042c984c308c6 0x2aca4a6c11d09c6)) (q (w 0x2ace3dc8ea31d82 0x1caa57ec9991e3d 0x2bf2395c847060e 0x45c7844afd828a) (w 0x294c465823d0e2a 0x2b940068afd087e 0x12042c984c3060e 0x2bf421f4117892e))))) (q (q (q (q (w 0x164c3958117109e 0x125c4a6896709c6 0x2c3c261811d0902 0x125c24084c312ce) (w 0x2acc4204117823a 0x45c35e886f10da 0x12042c984c308c6 0x2b45684117823a)) (q (w 0x172457488151d7a 0x10fe18388a5048e 0x3235ec1fd0ad1 0x205221fc6bd087e) (w 0x10fc0a285c91332 0x130c42388a51152 0xb9415189fa887f 0x6fc1068ccd0e57))) (q (q (w 0x18044bf89cb0bd2 0x1ba436f850f0d16 0xc1c2768a53172a 0x12042618afd12cf) (w 0x3cf44054999892e 0x10fc4cc884d0b92 0x253408b84e30b26 0x115c27083d9079e)) (q (w 0x91c44d443f823a 0xc1c52986bd001a 0x1de4422889102d2 0xf6424084c3087e) (w 0x125c22b84e1079e 0x3221fc117023a 0x22a412386bd9982 0x54475e8ae9047a)))) (q (q (q (w 0x1efc3bd830701e6 0x125c2618891108e 0xf3c1ec89669333 0x335a4b3c4c30902) (w 0x23bc77c8ab3812a 0x25744b388450f6a 0x13b437486dd0c6e 0x45c21f89991d16)) (q (w 0x164c261894d092e 0x47422b84e10902 0x10fe2b78a0c822f 0x253643683fd1135) (w 0x29ea4a7c94f1195 0x3cd444b4967873e 0x30422084269333 0x208c04a86bf058e))) (q (q (w 0x2c49c847f0bf2 0x106446988dd06a6 0x3cc07a84a70f9a 0x233c778839f01c2) (w 0x21a43f4859308c6 0x1ba4310889f10fa 0x13b436e895d133e 0x120424b878702d2)) (q (w 0x3cc75444418986 0x227c4698f3d0f9a 0x1724411816909c6 0x130c24b878710fa) (w 0x215422086cf1192 0x45e08b811d115a 0x21043dc81550ea5 0x6442898bd4823b))))))) (q (q (q (q (q (q (w 0xc1448941558a22 0x3b41828d768883 0x21b43978796941b 0x1b86370841495cb) (w 0x211c3ce814b0f7d 0x26740064afd9be2 0x1ee41fe87c8961f 0xca6123832896b3)) (q (w 0x2d9675c8e8d108d 0x185a5c9c5c91029 0x379c420461792ba 0x33364a989129947) (w 0x385a495c92b10a1 0x2d542d54cd787fa 0x2d562808f051dee 0x1e2254cc0ed1531))) (q (q (w 0x51c09d876902b6 0x51e690887c8277 0x267266dc1d318b5 0x3cbc4114d21847a) (w 0x379e0278ef69aef 0x178a6f8c95b1abd 0x9d47424e139bba 0x32ac02080f69ceb)) (q (w 0x13bc36e895d094e 0x1eb43a3839f07fe 0xbe2020c7c70f6e 0x229207bc2fb1cea) (w 0x172440543ff9726 0xffc7528d2d02b2 0xdde66883769727 0x259a73ac0fb13b5)))) (q (q (q (w 0xa2742c6d31412 0xc8c5144e8d85da 0x27444a98711082a 0x79a191c3fd0e0a) (w 0x156c27d86f10ca2 0x15bc189832314f6 0x20e4417839f167a 0x20a441b883d104a)) (q (w 0x2ce2754c2290a32 0x2cda75eca9d0236 0xcb42ac82c30496 0x6e434589d10656) (w 0x38c467f873f0e6a 0xd5459c82ff0636 0x21dc43884f50452 0x2cde43c887d1bba))) (q (q (w 0xbf439a81df13e1 0x2ce417f81191c62 0x203c7518b370b52 0x21f442088771bba) (w 0x164c7548ebd09ea 0x278451049f18986 0x22b445388a912ce 0x11450c876093c3)) (q (w 0x177a370c6e10f92 0x25fc68285b31d8a 0x233c46584150dbe 0x1b8628886e1073e) (w 0x286616d801301bd 0x278437089351d16 0x47c18d811b19fe 0x2ce4297852905fe))))) (q (q (q (q (w 0x13d4261835508f2 0x46476446e19d7a 0x3af62d48b39166f 0x3aa475e86e113e1) (w 0xa2370c4c30b26 0x46401449f181f6 0xf6c2d78b3905da 0x14443708bdd0ba2)) (q (w 0x130c2c98ea91d7a 0x6bc2e98bb88dc3 0x3aa475e86e11aea 0x1562370c4c30b26) (w 0x35d643e88771bba 0x6626bec1ab1af9 0x2ce418d8ebd89ee 0x1cb45f984e1069a))) (q (q (w 0x164c2618ea90dc2 0x1b862718ef3022e 0x91c1fe832313e5 0x20e4417800d12ce) (w 0x20a441b883d104a 0x1a2c0b48b049d53 0x35d416d87070eea 0xbec2d281df0bbe)) (q (w 0x21e427a80ff131e 0x7cc5d54ec199fe 0x21044078ec11de3 0x11e4294835510de) (w 0x1d62760cbb5001a 0x289402387611b5a 0x329471a8d6f028a 0x16942ef82c105b6)))) (q (q (q (w 0x33fc07f898f003e 0x2eac0f9800d06aa 0x11e42948ec1176a 0x138c37084f51d52) (w 0x2c125d5c4c3022e 0x203c3ba8169172e 0x2e5e437884110f2 0x2fdc4b389dd124d)) (q (w 0x22b445388471152 0x232c582878097ef 0x274467c884f103a 0x13b437486dd0d16) (w 0x38d40ef814517ee 0x120427a80ff05f6 0x3b062ba8d9c97ef 0x2ed40068bf7172d))) (q (q (w 0x125c24083550986 0x2eac2888bdd07b6 0x138c37084f51d52 0xbe25d5c4c3022e) (w 0x25fc1464bf781fe 0x3a8c582848b0d06 0x21e44078775172e 0x215c43e88411bba)) (q (w 0x22b2784c86f10e2 0x16a45fb496f92de 0x1b8427a8ea91756 0x2eae261811709c6) (w 0x32446af8d6f1d45 0x91c39f89f30d16 0x21dc43c87f31c62 0x2fde437887d1082)))))) (q (q (q (q (q (w 0x114427083d319b5 0x316a66dc00d194a 0x336c16d80df0026 0xada66dc00d027e) (w 0x3c3613b8d33035a 0x45c27a8ea919b6 0x2e544674cdb8986 0x16bc0ef85b319f2)) (q (w 0x13b436e89d105fa 0x232a746c2ff1d1a 0x2fbc1cf884f1abe 0x1ba43458e8d0832) (w 0x13d409f8e8b09da 0x357c4694e8d85fe 0x3a344f04f0f90aa 0x336c2408497172e))) (q (q (w 0x48408c82ff1de6 0x3c34006811b023e 0x2eac18d831919fe 0x45c27184f51d52) (w 0x1932090c6e10986 0x36743888e8f092e 0x91c1fe856f1452 0x20e4417800d073e)) (q (w 0x20a441b883d104a 0x32444ab8b048c9b 0x4fc0b78775028a 0x278643c80fb1cea) (w 0x177c39a85b31c25 0x6646b989d10a8e 0xbec0ef81f31aea 0x37c45104bab90fa)))) (q (q (q (w 0x6640dc873299b7 0x2eac27d81f30de2 0x14642c980ff05f6 0x336c43e87d910e2) (w 0x203c4f08f091d46 0x21f44378bf30b26 0x1fcc43c88771082 0xbfc5fb47f3976a)) (q (w 0x7723f9c4c30fe6 0x1974197822f0582 0x324455e86e90d16 0x28940cc8547188e) (w 0xf7400b81df03e6 0x5bc17d814504b6 0x3407d8e75027e 0x776630800c802f))) (q (q (w 0x297c49a804f0081 0x151c29981c9039a 0x3fc17d81f30332 0x2fcc1a6810f0986) (w 0x27861238da28083 0x2fcc00b804103b9 0xef4261864d0fe6 0x3292020c00d069a)) (q (w 0x336c20c89351432 0x211c4548d4b164a 0x77600688ad114e 0x1d843af8f3b0ec9) (w 0x77450cc04703a6 0xbfc09f800d17e6 0x15fc0cc41dd8636 0x46c18d8bf303ba))))) (q (q (q (q (w 0x1fcc0208119023e 0xf6c1e983bd069a 0x1912020c4c30c9a 0x142c142820f054a) (w 0x368c6d68d9d1abe 0x213a08fc17d048e 0x66c08f85351e72 0x267c6cc83fd1b42)) (q (w 0x1ba436e868b0cba 0x6e42a38c6109da 0x77c0f981450332 0x146407f82fb1c6a) (w 0x12040068b9717e6 0x2e5c00b8497176a 0x12045f98bb5001a 0xf6c1a684c3092e))) (q (q (w 0x357c510884e802f 0x1a2c4bf8f0f1b32 0x3a2c27686e90dbe 0x1204006813f18c2) (w 0x29a208fcbf7092e 0x47a0eec27706ee 0x5c17f81190236 0x1cb4270864d0082)) (q (w 0x130c79586e10242 0x105200bc4e3022e 0x13d454b404192a6 0x6ac27b89d1046a) (w 0x27cc7108735047a 0xbfc18c831b1cc6 0xff444c856f1672 0x39d461441199136)))) (q (q (q (w 0x4643fb8d9d1e06 0x226444d856f1122 0x21b444f882d108a 0x138c08b84c3002e) (w 0x4662e48808802f 0x274446e852312cd 0x56420a86dd133e 0x209408c8f3d0f66)) (q (w 0x20a441b839f0986 0x20d4417883d1072 0x4860fc89f0823f 0x38439a86fd05f5) (w 0x15bc1cf8df50bc6 0xffc36e8c66846b 0x16ac5aa8cd112ba 0x302a1bbc4810a02))) (q (q (w 0xcb44234535815e 0x2c9420c85348c9b 0xddc2d9823505fe 0x125c7828d770fc6) (w 0x13bc28f8ea4846b 0x1acc36e8c9b0b16 0x25742b783fd138a 0xe7c25387e30da6)) (q (w 0x10641ff8f0506ef 0x48411a8ab71aee 0x3bdc1ed8f2b1de6 0x47c280872d09c2) (w 0x130c2718017022e 0x15bc6ce884c8243 0x1f8c7828f1f0b92 0x8d673a80711aee))))))))) (q (q (q (q (q (q (q (q (w 0x13b43f188810dbd 0x16ac55b85b30902 0x35dc6ff83770832 0x14041ff82351726) (w 0x130c77b8121001a 0x3cac08b84e3023e 0x2cdc5da4121802e 0x28646ae423584ee)) (q (w 0x63417f811b17ee 0x130c6ab846b176a 0x7742808235001a 0x138c08f81211e7a) (w 0x13841ed83d3022e 0x47e00b85010e5a 0x225c27182351e69 0x5c08b811f105a))) (q (q (w 0x3cd479e8f028243 0x130c42288911b3a 0x227c2b7889710da 0x226444d81210fee) (w 0x5e2718017023e 0x47e2288457156d 0x4861a6834f09c1 0x45c08cc1191069)) (q (w 0x4fa0eec0170d9e 0x2f9c0ee42358236 0x47c27083cf07b2 0x77679580170d9e) (w 0x36cc1a6c1fd0019 0x77427181171e7a 0x13841e783d90ad2 0x3cac00b86cf023e)))) (q (q (q (w 0xf641e7856903fe 0x1b3c795811f09c2 0x187c3424017802e 0x7760548e92822f) (w 0x22a21a7cca310dd 0x1ec21bbc7a702c6 0x3b121edc81502b2 0x3fc09144e38396)) (q (w 0x2adc08f84348a6b 0x9844f4411f802e 0x6bc60d82bf0582 0x1b8611b800c8d9f) (w 0x21ec37ec04f1009 0x350c04f87b08fe7 0x1fde2688f18813f 0x20d2440c04f0019))) (q (q (w 0x351a4f8c7a3061a 0x3250cc13511de 0x83c5c74a258086 0x2a5e2c8858f14bf) (w 0x2b5255ec3a712d9 0xa846a08d6d117a 0xbfc56e883a95ab 0x1a2c31b832d11de)) (q (w 0x25460b85910e36 0x3094012802708fa 0x22742828b1d0a76 0xedc1f783f311a2) (w 0x35046b6836915aa 0x4943d44b378542 0x9459b81450296 0x2dac45e87fd0042))))) (q (q (q (q (w 0x2c041b48b6d08aa 0x35b41508d4115aa 0x51411e8ee68ffb 0x2a409f82370f0a) (w 0xfbc1f987fd0f96 0x94013847d11a2 0x2c7429d8369184a 0x350456a83b70a0a)) (q (w 0x214c1da8d6d0542 0xa846a08d6d1456 0x2b5618a85e68ffb 0x4d42fa80e30d1d) (w 0x27a2347c2a70586 0x2a1c4f4c2ab054e 0x1ea44dc80e50eee 0x5cc6b84b379076))) (q (q (w 0x254c27784d90f52 0xff446a81450d12 0x1ff443d88d11156 0x1ea40b9876296ab) (w 0x2d541978a7504a2 0x2354468814510a6 0x13644ac868e96ab 0x92c4c8468f858a)) (q (w 0xc5426c868f09de 0x1143b181730f52 0x1f9c43388bb16aa 0xff446a814510a6) (w 0x1ff443d88d11156 0x1d8c18a8ac292b3 0x1f2c0b681710f52 0x234446a83fd12b2)))) (q (q (q (w 0x1ff443d81451156 0x39d43d4495990a6 0x2ba4196883b062a 0x134c1be8bc89587) (w 0x13bc27881830af2 0x254c2b18a290b1e 0x1a1c344899f138a 0x22ec1288ac30d02)) (q (w 0x11f41a9885310ce 0xff46b684970152 0x1d8a2b1c7fd10f6 0x35b405485631522) (w 0x1d8a2b1c8ab11a2 0x272c128883b16ba 0x2b0e374868b065e 0x1ea444e84291001))) (q (q (w 0x13bc26184d90992 0xb0416d81991586 0x341fe8367117a 0x35046b688d1009e) (w 0xa842b18dfb10a6 0x62400c7fd10f6 0x76c5f88199123a 0x340c40080dd0bbe)) (q (w 0x11f41b38959117a 0x125c23d804f001a 0x158c6fd8d411ada 0x20063fe887b0542) (w 0x22c14d898f166d 0x200416c80d90526 0x25644298d6d092e 0xa6e15085631bf6)))))) (q (q (q (q (q (w 0x21ec1958ddf11a1 0xbd441d48018ffa 0xbfc18a83070f52 0x227401a89de85eb) (w 0x130c26c84c90f52 0x20ec01a8534923b 0xbfc18a83070f52 0x3240cc891d1002)) (q (w 0x22f416082d905b6 0x32614d895910a6 0xc1c3d48b391075 0x2b7229ac2ff062a) (w 0xbc6b8491d8632 0x158c6fd89590246 0x277e15087fd10f6 0x2ef4561c02f0249))) (q (q (w 0xa742ef85450032 0x20ec1e4889d13be 0xa6c04a88bd123a 0x2344027800d07fa) (w 0xa842b18dfb1a82 0x22c0c787fd10f6 0x125c0648959199e 0x132444e40c99ada)) (q (w 0x32407081011752 0xa6c04a85631bf6 0x21ec15088d107fa 0x92c58440c98ffa) (w 0x105434786e30af6 0x219c45d84d91002 0x1ff443d83fd0fce 0x8f466088cc8af7)))) (q (q (q (w 0x1a2c4bf832d1442 0x14d420a86e90dbe 0x37ec468804f001a 0x214c3fe887b0ac6) (w 0x95c0cc468f8542 0x31c030880184aa 0x4046b8802f024a 0x1a3c26184c9113a)) (q (w 0x14d42bd87a90192 0xa6c468804f001a 0x214c3fe887b117a 0xa842b18dfb12b2) (w 0x35b2064c8d51156 0x22aa14dc9591296 0x32414d8dfb02b2 0x1a62064c2a110a6))) (q (q (w 0x2e0414dc4890916 0x358427884150e66 0x14d61fe86810dba 0x1dc5ae827f0331) (w 0x4d415681811076 0x6ac29a88e70cd2 0x92c127822d0472 0x346a088bd047a)) (q (w 0xb1c0228763009e 0x214c745804b0136 0x1e1445588d111aa 0x22ec43387e70192) (w 0xa846fd87fd10f6 0x20ec143829a8a6b 0x15b41e188cd132a 0x219c45d858f1452))))) (q (q (q (q (w 0x13c438d83970fce 0x1a2c4738953026a 0x158e19786810d12 0x272c09a8dc30559) (w 0x1a2c31b866b1ac2 0x158c11685350d6e 0xb1c1fe809b07ca 0x3a2c025804f001a)) (q (w 0x22ac46888d510a6 0x21ec43380c90f0a 0x14d61508dfb0ffa 0xc3c11680770559) (w 0x35844e5832f026a 0x26c34586370cd6 0x13545b04077858e 0x13c420a84890916))) (q (q (w 0x14d403b86b70dd2 0x214c74583fd0096 0x37ec45588d111aa 0x172415088671176) (w 0x1e143fe887b0b96 0x2edc5ab40778192 0x1ea444e869d01fa 0x136426a84c90c7a)) (q (w 0x1054244848b0986 0x219c45d86e909e2 0x3243c285cb0b92 0x1ff443d83fd00ee) (w 0x3ec5e58762845b 0xcbc41d87a904a2 0x1e1416389cb14ea 0x1de42980770192)))) (q (q (q (w 0x2272116c22d0d16 0x136426487a91542 0x22ac11688d48a6b 0x1a2c03b88d4845b) (w 0x22aa03bc22d0d6e 0x1e1403b885302d2 0x255427840778192 0x1de03b88d08193)) (q (w 0x2c3a116c23d161d 0x8b22b1c23d0492 0x26ba116c32d1abe 0x194a2bdc99d0426) (w 0x269443d466b8336 0x91c429468f809e 0x10ec23286ba8ffb 0x256626488d48877))) (q (q (w 0x22aa4cac8ab1752 0x71452f49df92b2 0xcb42c78591050a 0x1b8c34589c5065e) (w 0x214c4ef84ef0dd2 0x10242b181570fce 0x22ac03b882111a2 0x105c1da8c1c82af)) (q (w 0x13a44e7843314de 0x26bc0118d7f110e 0x2274021800d035e 0x1dc410876302ae) (w 0x7f42824157910e 0x10ce0d789af1912 0x208443d804f001a 0x2ea22b1c88700ee))))))) (q (q (q (q (q (q (w 0x23543d48afd09b2 0x22f460280e10202 0x13a41f987cb1156 0xc6c63b4a5f876a) (w 0x37c09180130632 0x1ea40b9802f011a 0x2ea41a880e101ce 0x22f41f9840d081e)) (q (w 0xbfc3014b099156 0xe5c46682fb0ade 0xfb45788a3f1a4e 0x564393883b1612) (w 0x22744ef885311aa 0xb5c468846514be 0x11a40ab80771042 0x171c45584851976))) (q (q (w 0x158c24087cb08c6 0x163a0abc4630f96 0x1b7438884ef0796 0x36c2a543cb8806) (w 0xd4422984550bbe 0x13c3b1887b06c6 0xd0c28c83bd0086 0x11f436486cd0b9a)) (q (w 0xb5c055848d08f6 0x219c45d88bd016e 0x20840ab888d0902 0xaf206dc7cb00ee) (w 0x8bc0cc819b05aa 0x177a1a1c1df03e6 0x123615e8adf1a06 0x88410d817500c1)))) (q (q (q (w 0x12aa2b1c2fb1a26 0x3fc44e87a90996 0x6642b180e10216 0xd0c24682d503ae) (w 0x22ac1148a4704e2 0x1dc41080430ec6 0x22f448b895d11f2 0x11f41b1847b0832)) (q (w 0x75e3e5804f10f6 0x8a445e89171872 0x20843e5804f10f6 0x296c46a434380ee) (w 0x77c11785210ac7 0xbc1da84030052 0x1ea444e89830d2a 0x39dc4778671050e))) (q (q (w 0x1243f388671176 0x13c43d80430ec6 0x56404a813501c2 0x1b26455807710a6) (w 0x15c446385250ab1 0x9c11788cd1456 0x357a366c1df03fe 0x214c38d868b154e)) (q (w 0x163c2bc88d4954f 0x22ac20186cd154e 0x2d2c23b83ea8d9b 0x1ea444e83b50dca) (w 0x1a642f68d0901e2 0x1b2441d86cd1306 0xd0c04a813501c2 0x22f447388f913a2))))) (q (q (q (q (w 0x5643f388671176 0x1243c288ab10a6 0x13c43d80430ec6 0x23521a1c88d0f96) (w 0x357c34c82cb0e66 0x22ec34083cb124e 0x22ac42987e710ce 0x36c3c2834307d7)) (q (w 0x214c0ac81570902 0x36e46888ab0f96 0x1b261fa84c709dd 0xae423d82951a05) (w 0x148c5c546cd8bbe 0x2e4448545239702 0x1b7427785230536 0x18cc4738a170d66))) (q (q (w 0x148e1fe84890c5e 0x1c441f3851f1551 0x156c38289d10d6a 0xa1c34c85710736) (w 0xff429181350096 0x22721cdc4890916 0xfcc46a8b110792 0xe6c43d8d2711c6)) (q (w 0x1f9c43388bb117a 0x234446388531156 0x9fc013802303be 0x3cc588889c8737) (w 0x349c47183f3150a 0xe6c0138023117a 0x7f446681ef18ee 0x6a411b81f91076)))) (q (q (q (w 0x1e144558e8b0472 0x221c05687cb0156 0x1dc410899d012a 0x242e18388d48a47) (w 0xc331826d05ca 0x1ba407786010096 0x21ec1fe88fb150a 0x31dc13f839b0a46)) (q (w 0x7f40f7883b119a 0x6a411b81df03f2 0x3a2c3f388670472 0x2ac3c288ab10a6) (w 0x267444380ad0f96 0x234404a80771042 0xe6e1e6841084db 0x1cd4291c4c31441))) (q (q (w 0xb943d489010256 0x7c011830700da 0x8dc46a88cd03be 0x9f414882931a3a) (w 0x1f9c43388bb1076 0x234428188531156 0x267413682b904c2 0x198e4e080771042)) (q (w 0x198c3e58a350285 0x132c4b4426d84da 0x3e451f87a907e6 0x20ec083889d089e) (w 0x306c4438cc71272 0x1dc41088531156 0x17c09f4663847a 0x13dc64483ed04be)))))) (q (q (q (q (q (w 0x14141098023004e 0x221c0d78a410476 0x1dc4108663015a 0x17c6e7466384da) (w 0x97c4d988f100ba 0x28ac1498ba10162 0x9c6dd827d0a0a 0xadc10981f903fa)) (q (w 0x208445e81af135e 0x2a9e331826d00ee 0x11d4554c3e90bbd 0x285413e83f1052a) (w 0xadc11d81f9004e 0x87402c825e966f 0x20ea02cc02907da 0x235417e82f50d5a))) (q (q (w 0x8f402c83b5113a 0x214c33187cb02b2 0x1dc41081a91156 0x26aa02cc26d0462) (w 0x26545d4889d0986 0x28fc1f883f308ee 0xad402c80e1004a 0x20845538887166e)) (q (w 0x198c3e5815900ee 0x16604a88ab10a6 0x221a10ec3fd0ac5 0xbd603b88210866) (w 0x141436c853b0439 0x26bc0fc81fd1076 0x564136823d11a2 0x21ec45588530f96)))) (q (q (q (w 0x1dc410866300b2 0x1a2c574883a843b 0xa5614a871b1d06 0x16fc46683fd1452) (w 0x34745e288d111aa 0x11dc65483470bbe 0x1dc410847506da 0x1f2c0ac826d047a)) (q (w 0xbd443d88ab10a6 0x874281866300b2 0x28a45e282948867 0x235446684531a06) (w 0x20842ef8d1d08f2 0x564136823d00ee 0x198c17a88530f96 0xff4219821d0a06))) (q (q (w 0xa5602c887b1156 0x181c219c06f1c51 0x83c29e818b0bee 0x164414282cb0096) (w 0xcb419780450b1e 0x1b8c3458621138a 0x56454288fb0dd2 0x158c41d45bf87fa)) (q (w 0x44407087a9123a 0x18dc63b832d026a 0x1d8c38d82550d16 0x75402285911b46) (w 0x16fc24082950a76 0x1f9c43388bb07fa 0x1f2c0ac826d047a 0x1e1443d88ab10a6))))) (q (q (q (q (w 0x25402c82f50156 0x231c03b88210cc6 0x36a202cc8d1043a 0x22740178a210202) (w 0x1a0c35687a912fe 0x2334574830700da 0x97c41d8d1d11aa 0x64c13882910526)) (q (w 0x8f43f388671176 0x198c3e5815904da 0xaf40d488ab10a6 0xae41308c1b0a06) (w 0x234403b882100b2 0x14ec24086cc843b 0x27144a9859109e2 0x1ea2148c6870d12))) (q (q (w 0x9f459c88d5062a 0xa44196821b0572 0x31dc12a87630812 0x234415e81a9043a) (w 0x208402c8c1b110e 0x564136823d00ee 0x214c45586630f96 0x87604b85f880b3)) (q (w 0xb5416881ef18ed 0x9b602c80771042 0x9f60c18d190ec5 0x163c772856d1b35) (w 0x33ec3b182510812 0x27144a9827d113a 0x20ec4e586870d12 0xb541688c770582)))) (q (q (q (w 0x208416b878502d2 0x16442988ab00ee 0xa4613688d511a2 0x21ea149c1031a25) (w 0x10541f988cd15b6 0xc5426c84ef1442 0x9f444e82930f52 0x1a0c344897f12a6)) (q (w 0x235413682911832 0x31dc3c2816911a2 0xb0416882d505ae 0x214c45588bd00b2) (w 0x285202cc0771042 0x16412d426d83a2 0x395c0ff850484fb 0x96416a8dbb0523))) (q (q (w 0x1dc41080ad110e 0x96214ac21300b2 0x1fca17ac21300b2 0x1ea22b1c7cb00b2) (w 0x17c4ca8e3501ce 0x30141f6889d07e6 0x2ac00f80270ac6 0x1dc41088bd110e)) (q (w 0xbcc14887cb012a 0x74465e82b705da 0x208413e82f5031e 0x164213ec29500ee) (w 0x1b7438c83430a7a 0x20143fe85c712a6 0x122c06d429180b2 0x10e4148c29109e2)))))))) (q (q (q (q (q (q (w 0x11d446883510ffa 0x238c1f883f3081a 0x2ac01387851a4e 0x208445e88c7110e) (w 0x10c3b188ab00ee 0x164402804f10f6 0x9c51542958f96 0x277c584883a85eb)) (q (w 0xfcc44e8a8501e6 0xb5c06a8d2714be 0x25445588bd0162 0xbd444681570f96) (w 0x21ec14a80771042 0x1f2c021804f0ec6 0x35613e8059100a 0x6ec16483110c89))) (q (q (w 0x1ff44938d5f045e 0x22ec5e587a911a2 0x201442980770fce 0x3b7444e431180b2) (w 0xc0c2f8883b0846 0xb240d386450c8e 0xfc196822f0376 0xc443b1824513aa)) (q (w 0x1a2c32e86c108de 0xd4c27886e90dba 0x22ec69383f107e6 0x22ac03b87e710ce) (w 0x77c02c880510a6 0x270c44680270046 0x1ea453f88d4807f 0x234400d87fd02de)))) (q (q (q (w 0x7dc0ff8d331b76 0xfc69f8c890a0a 0x16440288531156 0x221c00f827d012a) (w 0x22340538cbb0f0a 0x1dc41080d5015a 0x8bc1228762807f 0x1ba4345865d0622)) (q (w 0x22ac69383f309e2 0x77c02c880510a6 0x1ff446840d58046 0x234213ec059100a) (w 0x196c4a984f107fa 0x35443d827d045e 0x22344e187851976 0x201445580ad014e))) (q (q (w 0xfc0cd81df00b2 0x349a06ac0771042 0x196c4a984f107e6 0x22340ab88ab045e) (w 0x13c43d829505ea 0x201401f819b0f96 0x9f406a81df00b2 0x1f2c0538784807f)) (q (w 0x1dc410815902d2 0x1bf206ac8531156 0x83c322427d80b2 0xfa14ac2850596) (w 0xa54196403f81aa 0xa56345865d065e 0x21ec2748d6f1b8d 0x13b43b183f307fa))))) (q (q (q (q (w 0xbd645584e509e2 0x69c028860f0c91 0x8bc51e8ae10012 0xcbc165865d052a) (w 0x31f44dc41a78d16 0x15a14ac2ff10a6 0x2e3c19f800f005a 0x1d8a007c8070812)) (q (w 0xa54087800f1ade 0x69c103818b0c12 0xcbc19682850596 0x1b8c3458611138a) (w 0x22ec3fe82f50dd2 0x201442988ab0fce 0x270c01f80d500b2 0x2b44468cbb0f0a))) (q (q (w 0x1dc41087cb014e 0x1e4237400f91a2 0x2a5c0c583750fea 0x2a342c781c5041e) (w 0x1074237402d850a 0x1a8434b87f506be 0x106c237410f8092 0xfbc2748353113a)) (q (w 0x12401684050806 0x2714197832d026a 0x1b8c34586370d82 0x219c45d86e90dba) (w 0x21ec3fe88530fce 0x3c0978157009e 0x164402809501aa 0x1e44f541a79156)))) (q (q (q (w 0x24b443d4079887a 0x3c4274889c852b 0xc460dd822e85eb 0x204418b818b05c6) (w 0x1fd433c86f70d4e 0xbd400185f10bf2 0xcbc19682850222 0x1b14345865d138a)) (q (w 0x1e414a846f0d8e 0x219c45d81350092 0x21ec3fe88530fce 0x1644028095009e) (w 0x13c4201840509da 0x3c0978157034e 0xc5a03cc8ab01aa 0x13a40f2889d14c2))) (q (q (w 0x163411785e111b2 0x20440c581c50376 0x43c33d86f90e16 0x21ec3f388671176) (w 0x10142768095009e 0x55c0d384f10806 0x1b0c455800f025e 0x18cc32c89c50c62)) (q (w 0x1a04196832f050a 0x20143fe807911ce 0x1e642980d500b2 0x2714197802d0659) (w 0x1b74371868b0d82 0xfcc2788a850dd2 0x55c46887fd00f2 0x219c45d888d1386)))))) (q (q (q (q (w 0x201442988ab0fce 0x4bc06a809500b2 0x2cfc4ca402d801e 0x28ac1da889d0d22) (w 0x2543f388670a32 0x12403b846301aa 0x2014007804f10f6 0x2f74148407980b2)) (q (w 0x1ff421c8079118e 0x103c20688d106a2 0x35445588bd07e6 0xb40558785025e) (w 0x13c43d80771042 0x1e60078059100a 0x22ac245848901b5 0x2b3a06dc059100a))) (q (q (w 0x304410382e301c6 0xcb41178a29050a 0x1a2c32e89c5065e 0x1ba437185210a7e) (w 0x38e2788a85151a 0x12430384330fe9 0xc0c17d883a821f 0xbfc070810f0316)) (q (w 0xcb409a82850596 0x1a2c31b8621065e 0x214c3f388671176 0x35404a8059100a) (w 0x1e1406d8055007e 0x1dc410802d0156 0x156201fc00f025e 0x69e0f08573145a)))) (q (q (w 0x219c45d8d8311a9 0x112c03789ea8523 0x249c08b80c0852b 0x45c1648d8e822f) (w 0x219c45d8291052a 0x12404a88530fce 0x36c01f86e909da 0x1e1402c88050ffa)) (w 0x1dc410802d0156 0x354455800f025e 0x22f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1805979736741134342),(6,1425454),(7,133051041333278),(11,1094496220117393614),(13,6494010606654292369548),(22,133055269494898),(31,130875148877538549561884720),(32,15827815375333176762400),(41,23576488659887274332389382),(44,16241778802),(52,7674638255069211009160),(53,133055538471123),(54,2535548817783202240660741470543901),(56,12215115830),(59,16241279031),(60,1089986018923389042),(62,127242468005662085500534803),(63,703177750965524787600633831443),(67,927841585306673206),(68,1753174),(73,534854176828936409132123234440),(79,963870386419859479),(93,212523165492200682788326650029407069528578917757329434),(94,307042076882487431396084695084),(100,1445708812606111776),(106,133051041333281),(109,8928935763094683385881),(113,5675155953963935824160680264245797674152630688794724062642182),(116,927841589400092719),(117,129207784546474),(123,73450656103665879947215002),(135,303082556776920120943889637424077810786893665421934608),(139,4908717025803335755065911874519067),(140,126456320933946),(142,927828394321231905),(143,69521389070625237620080840),(144,15369740506),(152,111225787599529900205940815),(156,716157013416132753),(157,86871888822305),(163,927827290380312637),(164,86871888756769),(167,8043492068451037167649),(169,711654513232846881),(170,127008962429102),(171,1089957978893394007),(192,247607957310063223078939590662),(193,106390084321065885076029457),(197,14905419600110310195234),(206,15772016689),(209,255045873673483133110347685906),(210,10846928735012546469894),(211,911233280870161108712624087085),(222,129207784661199),(227,14698537161),(231,15637799081),(233,7674629255567074533516),(235,562186683681795680475415639472487985971247),(236,1040455771153162409),(238,7933027780639788376145),(243,1342104577880981547),(244,1342130966160048171),(245,747805852612901954708832616486),(250,129208053096635),(261,1094503917571096746),(268,1067478468093370536),(270,123615100178952994213257222),(274,1941645),(278,96722588789153246367678496),(282,995399432169300122),(297,2271877479334687806636249575604240),(301,11879694480),(302,833265998702682264),(306,129208119910575),(308,11585073225236054728730),(310,8929061901823307538601),(311,11289920815357093109778),(317,8929070911221921120426),(318,133048558018591),(323,123615100291544634567647238),(326,63140865383266934065693321275441217602),(329,68916852234211894783967389),(333,123314123386405014953541657),(340,37781330205429361757511722),(343,8117414155484147163281),(368,129206509478033),(392,11142090152090762821673),(401,7362824205291480153206371719323709),(402,1445724207648178236),(404,11806425149670160793647),(416,1040432130981044275),(422,15771983918),(423,113260167282721),(426,133604757168309),(428,309514329630174497402702397472),(429,2028456387322359838346025126608914),(430,12027664488512367419398),(432,12027736550504451858438),(443,85769423691809),(448,1860037229746470986),(455,15637610633),(456,1094502817254269082),(457,128104380104841),(460,57491443542417847953778846112267059206),(461,114912791191752),(464,896368328807712184897381187660),(465,1486246156383649867),(466,555396320233986056471815510634630555992130),(484,309514329630138465305336471574),(485,15200626076826045120544),(488,113259362254895),(493,819741997962543137),(494,9664077871),(500,1049465170907709608),(501,68460150408331735369636764738243526681),(511,15436529760),(521,14027440272),(522,12987016787981905813536),(525,247615514129579597174357114886),(527,9003105606939157643476),(531,12470512451469814947858),(541,34458075608697675058839570),(543,896306371543924372040243961903),(544,1059731987518848873124778450970),(547,309519165923712737481087778833),(551,8929260079450915717270),(556,1094503917571219669),(560,73752592536779443454320793),(565,73450729886136926427529384),(582,4908912641791555203531862099525782),(586,1026940026482163865),(594,37783211921949166198521888),(596,1032515439619671655611281924127),(607,986403780672307293),(621,2028478672963555933725056765018140),(625,8412557572458780418217),(626,12987016787981636993041),(628,14698545359),(633,2535581007247682056356713288040480),(635,127008761045161),(636,20771479611373918284407259527203119136),(637,194621209362531),(638,282280554095039643588122443794),(640,15705358563),(641,16242229475),(642,16242262243),(644,133056746512539),(654,114363102355634),(657,14020520860263969022012),(666,73145878804391177803800669),(672,8966176069101918019757),(673,1621353597059530792),(677,128108541313192),(679,102816284008621),(680,91277921253052160548397094),(687,1094503917570736158),(688,129207784661167),(698,1053929182612791326),(701,127005875364013),(702,1094498968896454834),(703,127008761110697),(704,15906717900),(705,15906717868),(706,15906472108),(707,11744452651),(708,7708172341677700124820318760296474),(719,12550791217),(723,134704335896755),(732,1675403390463148084),(742,1751962934055714870),(746,289712427268365146958739079202),(757,1094503916765667511),(758,1751936541212688390),(759,126458200187082),(760,1769950939722170374),(761,85771571437601),(762,14315123789751604543522),(763,1823994135250616326),(764,1842008533760098310),(765,15089887040847405711394),(766,3023169),(767,3514655),(768,3547451),(769,37782916774058281973399612),(771,3318025),(774,1032515441575152628765896966170),(776,3547409),(777,14499591230488700059682),(778,1661881594988331040),(779,12802549347244810297376),(780,118477903405421912725274630),(783,3449113),(784,3547417),(785,309519165923766794971609792538),(787,3416349),(788,3514653),(789,3547421),(790,129206576603341),(794,12550668447),(795,3547423),(796,14647165183078376472610),(797,14794739135668052885538),(798,14499591248083033849922),(799,1801502529956790326),(800,1765473732937826358),(801,4612122915974116999197),(802,411078048925814595148352666896638757109794),(805,3186987),(806,1441204661343617056),(808,3350827),(809,19647258394225192691089440),(812,3481903),(814,3547439),(815,13893156939),(816,2170465435547780508135207559380998),(819,4317051569788667977746),(820,3383607),(821,50475051315882719361450016),(823,2842945),(824,117570471193471488694116358),(827,3121467),(830,3350845),(831,264946977058590268120166260767),(837,3547457),(838,3187015),(839,73148535450835395627311135),(841,14647165200672710262850),(842,1837531326975754294),(843,14942313105852063088706),(844,15052993570294320398402),(845,3219811),(847,3285319),(849,3219787),(850,14020628946655025913948),(851,123315045737123898500644930),(853,11585118278274758623261),(854,3732416480631746550397719739105311),(855,128108541386920),(857,3481935),(858,3514703),(861,282280555275775397087943393298),(862,15772024878),(864,3383639),(865,3449175),(868,12986944727088460570656),(869,247614909629780805311978291224),(870,73148572348830995663216790),(871,4685689757393953241241532473016346),(872,2842911),(874,3514715),(876,1044962122311065775),(877,102266997989527),(880,11812552750),(882,120410617757883),(883,37783211994004011390222362),(885,133605830877365),(886,1026937277166190737),(889,3383655),(890,109412682432649),(893,1589806406348177440),(895,2973999),(897,13624410271),(903,11806208973589243494429),(906,96768768606367),(907,32342381650910976496230442),(911,35365286459720864111280180),(912,153824247165813226898073070772647151149090),(913,109411771653769707727052827),(914,34156139261156903793066016),(915,29319845736439718850330655),(916,101167351906343),(917,6368958896100940945220405467365416),(918,133605831188693),(919,12765583798204147130397),(920,1094503917571203273),(921,123617277192009961460531234),(923,1026942225639629000),(924,8929215044004330725581),(928,15839617250),(932,127006881923177),(938,1288112508703596570),(941,810742502202146832),(949,133605831139541),(955,86742825904327642453377050),(966,127008761307337),(983,1053910488633172043),(999,1026938926769242319),(1005,121509928059024),(1009,15436529776),(1014,113812742340767),(1018,14942159963120948469778),(1019,4612095886679368613917),(1020,1067478470241165512),(1021,103916332564659),(1022,1089933789570146351),(1023,34156139369260888915304480),(1024,1026919682966675601),(1025,1589832797848731696),(1027,34155991763778151293124625),(1032,13578424996245335941165),(1045,7896044216647773003834),(1087,126458468679770),(1088,11677589535),(1089,100065222647824),(1091,16242229462),(1131,1094495120471548102),(1132,13429788191944845393964),(1133,95667176218673),(1134,12322934001327489499206),(1135,125359158403281),(1136,13893189713),(1137,13893189833),(1138,1035914785378320431),(1139,3383583),(1140,2629919),(1141,1445673074652561430),(1142,100616052662425),(1143,10551947470165694996502),(1144,113813212446865),(1145,118209782366361),(1146,837722313356206107),(1147,1094503917638443206),(1148,3383599),(1149,12986944725439260139551),(1150,8486484160886587252763),(1151,2892063),(1152,3383611),(1153,2892091),(1154,1035907085978312785),(1155,711647912471961630),(1156,12550791334),(1157,1089933786349019195),(1158,240188176272882659873069162527),(1159,1058466873409683663),(1160,968389932254576791),(1161,1059731987518848873676346228762),(1162,1094495670428688586),(1163,1040456872678252694),(1164,1026940026482221263),(1165,113813212455110),(1167,1026937277300465809),(1168,8966176092743230144678),(1169,8670996659618042208458),(1170,1094478076094898346),(1171,11806425149669892284448),(1172,981870488190722141),(1173,85769423659067),(1175,103916131229862),(1176,8412670174545569169553),(1177,14698537158),(1178,10604380193),(1179,8043712770668483002454),(1180,118209782210714),(1181,11806479192865622130736),(1182,118211393167510),(1183,102266998014131),(1184,1445688469694529562),(1185,1445688469694595114),(1186,309514328670813196232205615135),(1187,7490080713748104462364),(1188,3121505),(1189,118208238706841),(1190,981897974974726225),(1191,856725237389422652494229135419),(1192,8523422702080295076047),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1196,1089933788496765019),(1197,3121473),(1198,3383643),(1199,2892123),(1200,2842939),(1201,3416379),(1202,2580767),(1203,109412398870107956041179215),(1204,29319845686888028321480733),(1205,118208171548817),(1206,1040449725382910154),(1207,15704367200),(1208,3023135),(1209,14362787904),(1210,117659959279646),(1211,11812593837),(1212,14362787964),(1213,1040432131183337622),(1214,2892119),(1215,3416445),(1216,2312447264810623354596628451835958),(1217,14315123807345938333762),(1218,98967590600828),(1219,120960977592479),(1220,133606032556210),(1221,16309330098),(1222,103366643826843),(1223,12617998514),(1224,1589806406616612896),(1225,12550660246),(1227,12214599767),(1228,126458468417626),(1229,1094504467595583658),(1230,127005875372207),(1231,3383631),(1232,1589814654229102662),(1233,3416411),(1234,127008023118031),(1235,8412683688093633077452),(1236,14832607381),(1238,1044962120432017583),(1239,127005875364010),(1240,127007217606831),(1241,7896143326083057901743),(1242,85766269542459),(1243,8486340029205837258813),(1244,8929061886975671803965),(1245,8966104026902922125513),(1246,981870487116439579),(1247,1094495120403980438),(1248,12550799535),(1250,3481969),(1251,4612172457219889520669),(1252,14631010397),(1253,11806479192865622130720),(1254,15772278959),(1255,14295900304),(1256,3383659),(1257,579410950266148948882554740762),(1259,792727553399988360),(1260,34156139382775536758947882),(1261,968361341596418201),(1262,2974017),(1264,279805884528888647386187292704),(1265,102816753819802),(1266,102816149790893),(1267,1445688469694595098),(1268,19647258443769185967489047),(1270,247607957051759260403119570950),(1271,10738720925),(1272,8486340029207381065789),(1273,37783101309053563100954672),(1274,129206173704365),(1275,11585037196439035723823),(1276,121510196510876),(1277,52174511276858908223245567086349860904),(1278,15772278982),(1279,15772434587),(1280,129207784259693),(1281,282280555164973319511150526504),(1282,129205167063215),(1283,86871083057199),(1284,3481963),(1285,32644945066126123295170586),(1286,27808651491859996669722653),(1287,12685009069),(1288,11745444009),(1289,11745411227),(1290,8929061902373466005673),(1291,3416427),(1292,86445058993852977741291542),(1293,1058466323049865370),(1294,95667175825457),(1295,79169199677487),(1296,14020088508102268911676),(1297,972895730905194646),(1298,11677196305),(1299,1094495120404332698),(1300,13577366650333239574576),(1301,127008023109834),(1303,702630265642000443),(1304,8412710711340798935190),(1305,8412710711340798976150),(1306,11812593819),(1307,99517681959056),(1308,113259361861679),(1309,837728358858350635),(1310,34156139337730741036646417),(1311,13960339611),(1312,15772016806),(1313,126456253759655),(1314,8966153550553756844182),(1315,1035928531555958934),(1316,1099011915513651410),(1317,14698152095),(1318,1094477526070509718),(1319,1094477526070542490),(1320,119311374598343),(1321,29319845722916825407553568),(1322,13893157019),(1323,3023201),(1324,1094495120471548054),(1325,309519165813032273038830600224),(1326,1094498968963555482),(1329,94904624852840169098043423),(1330,120410617782426),(1331,10551929440923711389721),(1332,1094498968359362743),(1333,124807925784691),(1334,27808651491856696322809878),(1335,127007620407462),(1336,1292566082363932698),(1337,14765744338),(1338,11806479192865420607517),(1339,986391685037965471),(1340,73752592532275843088703636),(1341,13356005721448725102666),(1342,7674741838960152158348),(1343,4612122915974116933661),(1344,104576695564619044209549341),(1345,134702725243050),(1346,29319698112917294823981078),(1347,10551803340134145040406),(1348,1040449725517127830),(1349,12765709902292852490266),(1350,34155991763778153507848224),(1351,29319845736440270149648410),(1352,87421443293329),(1353,120410416455825),(1354,1099011914909311159),(1355,61146779970955291979548794257175543842),(1356,1022612225890252600466699935773),(1357,13577312604388663763017),(1358,102815075917981),(1359,819708463931842614),(1360,120407194837137),(1361,6715317473095985897526),(1362,29319698112943136233275424),(1364,73752961471657618573820072),(1365,819708464737247286),(1366,909820593754554513),(1367,1094503914618151066),(1368,126455716888743),(1369,1035946125620305943),(1370,133605831123154),(1371,8486475169637500305608),(1372,1058448728716075162),(1373,9039999095634050605222),(1374,8523382168583667310797),(1375,1562802403186180128),(1376,114859759342597481028821024),(1377,8117288054694580748433),(1378,309517654212968340240143351840),(1379,1585381974309830688),(1380,113253992882193),(1381,2974049),(1382,37781330205425513064038426),(1383,2515266397298923014271456770277404),(1384,10671538203),(1385,10671570977),(1386,14020088509750529499165),(1387,6973711533059362496566),(1388,96720780746995556891885600),(1390,103366643802266),(1391,128108541313191),(1392,111225344855148633803726895),(1393,8486331036855090659496),(1394,856720401243413320762238025787),(1395,819690869933613073),(1396,11806479192865622065184),(1397,8560329705974331457736),(1398,134155989614649),(1399,8966135536155247419546),(1400,15772287183),(1401,13892198475),(1402,309514329630138468605683433504),(1403,3691638735738239548982752413351968),(1404,133604757135541),(1405,14020088505352482938909),(1406,10604478497),(1407,15680295474736128606282),(1408,1040450275608510671),(1409,1418702609883824188),(1410,96718234826095207838384153),(1411,109962371203209),(1413,121509995208909),(1414,13356465095208189386826),(1415,127005875372078),(1416,8412701700842472407194),(1417,1094478076094898330),(1418,128108541313201),(1419,86871083286575),(1420,11584825526706189361181),(1421,1058471271456170138),(1422,1044962122311327951),(1423,1089998118652141775),(1424,12766079252987701321810),(1425,309520072064724675183499501597),(1426,309519165923766794971811274812),(1427,8117414163180929892500),(1428,4612208486017445355549),(1429,1860037229746470938),(1430,34156139369251542462447686),(1431,32040223946947669793529928),(1432,129207784677578),(1433,1094503917571113162),(1434,1058470171944542412),(1436,103366643802269),(1437,990912328102273183),(1438,4685546137609459657245335354990652),(1439,122407096840658888262115334),(1440,8412557571358597644445),(1441,13577366650333239771216),(1442,4612203982417885093917),(1443,1103511116020621519),(1444,1049465722005741770),(1445,8412701696994047139994),(1446,34155991687204313848217632),(1447,12765709898993713274909),(1448,15772278865),(1449,29319808829428677921341469),(1451,827042477460455760500823244872),(1452,927828391167139870),(1453,972895731106177177),(1454,102816082665617),(1455,2744641),(1457,11806353092076122865689),(1458,10201727009),(1459,14020088509751939129436),(1460,118761684885575),(1461,1089990971021189321),(1462,8929206035155875692742),(1463,1558361475721682970),(1464,62871522110316104501043340),(1465,127008761372873),(1466,15436791990),(1467,3724379633863331451581623626217549261437100038),(1468,129205167079578),(1469,1094504467595583690),(1470,1040450275608436886),(1471,972895730301067417),(1473,129207382007967),(1474,129207382007965),(1475,120960977551517),(1476,827043686533867342118183862342),(1478,133605428519127),(1479,31738066224962816010682402),(1480,123616834470152191827386402),(1482,37783211944482009621430304),(1484,11806208973589042167833),(1485,1094495120404332701),(1486,129207382007995),(1487,122105197422654854925770786),(1489,102816485294234),(1490,9003056061295472607383),(1491,1089973926376063130),(1492,29319845686869884500394006),(1494,129205234262173),(1495,777500098112323837167787278395),(1496,819754099772031030),(1497,13577366650333038387277),(1498,133603280773303),(1500,1094477526137757862),(1501,29319808829438023770046493),(1502,1026942225773822109),(1503,1058449279075868826),(1504,262473513392659557448776220706),(1505,120410953146527),(1507,309514329630138468605683425297),(1508,454634856505781752285016908601761049657410),(1509,87421711761553),(1510,827009236169938983353821290570),(1511,37782916796570231252451357),(1512,119861331804371),(1513,126456052441258),(1514,8560329705972183711912),(1515,1089973376687325334),(1516,65288746528717261354746001),(1517,127008023060630),(1518,125358889951436),(1519,12214255646),(1520,12987070831177098764368),(1521,842272098311438490),(1522,125358889861273),(1524,2373324208111935957114982991675444),(1525,13355969693751284949066),(1526,1589821252104241226),(1527,29319845736440270149992480),(1529,133605830910133),(1530,8523422699330979070151),(1532,1441255788969852960),(1533,702614320642777113),(1534,19647258443765338347929626),(1535,19647221500734295821754394),(1536,103915862720668),(1537,103915862761628),(1538,1026941125456904346),(1539,1094498968359354550),(1540,100617260572822),(1541,1035946125889749142),(1542,1094498968963571890),(1543,1094498968963571893),(1544,3367548648892260790728930442054176270729756678),(1545,8966135553749580988598),(1546,1089973926376104090),(1547,11745443889),(1549,1040432681274695830),(1551,125359024103578),(1552,7933032298535013712047),(1553,968388282986971311),(1554,1040455772025569454),(1555,87971601817750),(1557,2170378777931900061016850704842769),(1558,52780920610863),(1559,15906611372),(1560,1040455773166624934),(1561,601708682971479263127449272524),(1562,8523413693780991590574),(1563,8929061902373466046614),(1564,8929260061856581927062),(1565,309519165923789295375412863002),(1566,129204025663563),(1567,11031603344631304355874),(1568,113258019545119),(1569,125908511481958),(1570,1044962121573064870),(1572,9003047054645235482792),(1573,130305685299354),(1574,1058470169796755610),(1575,1089991520709853371),(1576,111225787599529899735777297),(1577,1072111691360620170398830813226),(1578,100615985512601),(1579,128108541427911),(1580,7896134288640320413774),(1581,113260302041135),(1582,62871743471239490652143663),(1583,2329486767356351424437063343924869841002446768916767563810),(1584,86867861692463),(1585,702630267789516861),(1586,8634058124475004092475),(1588,7600896314770914394139),(1589,12987070831177165439005),(1590,119861130215514),(1591,113261375897744),(1592,927803650880184367),(1593,134154445988024),(1594,113260301385775),(1595,1089970077414260850),(1596,837768498281513018),(1597,986391134678106271),(1598,103366643761311),(1599,810742502202261534),(1600,98967590600768),(1601,101716638163113),(1602,12416573609),(1603,102816082665626),(1604,1040455773099507878),(1605,1094503917638443174),(1606,102816753819818),(1607,121510666354899),(1608,113259362132049),(1609,119857237205085),(1610,87421577068602),(1611,96218408804502),(1612,111234162421339913628229664),(1613,12322906976431257542726),(1614,986391685037899935),(1615,819734302320672815),(1616,309519165923789311318398599185),(1618,7969961829223346978968),(1619,8670960626968637456412),(1621,12765628834750780792858),(1622,990912328639144093),(1623,1271288134118283426971757827006145081196797986),(1624,13355929156955920621615),(1625,981871586695684126),(1626,1094503917571219657),(1627,1053925882802675799),(1628,113259362123807),(1629,1089954680358510679),(1631,96768768655403),(1632,15772025007),(1633,1058472916629209118),(1634,1035883995898552411),(1635,118210050842783),(1636,115459191160925),(1637,1103511113872875695),(1638,874040981626041832441477595162),(1639,65288783476248604570755208),(1640,119861331779735),(1641,134706416558269),(1642,8412539555311223431340),(1643,684600475110727713),(1644,103916131229846),(1645,309519165923766780676683456544),(1646,11843372707404541820988),(1647,309519165923789313519502458912),(1648,13356005721448725102634),(1649,126458200187051),(1650,702614872478982169),(1651,11812519982),(1652,824246703410593945),(1653,927820695659610193),(1654,1053967119656853683),(1655,1094475876803190950),(1656,129207784276138),(1657,129208053055695),(1658,8634098664021563957402),(1659,12765628834200420999194),(1660,13355924648408021327914),(1661,11745468561),(1662,968375087236792473),(1663,124806650757288),(1664,8412557571359201657000),(1665,134706416476340),(1666,14020088509750865256508),(1667,1099011914909573335),(1669,309519165923789306371401580573),(1670,123615100178952994213257234),(1671,990912328102273181),(1672,129207314825403),(1673,68915671624569631903293594),(1674,842273747780321437),(1675,13023964328121953026096),(1676,96218878656657),(1677,1103498469489172659),(1678,15772434607),(1679,711647909250457630),(1680,127005875363889),(1681,100617059377297),(1682,1040432681274720431),(1683,13960339627),(1684,69823878640316744065187990),(1685,126454440845342),(1686,126456052301854),(1687,1040418382992457758),(1688,8523364137141049614495),(1689,124806986391724),(1690,133605361377451),(1691,927840490828922958),(1692,981870484633411611),(1693,981897975645864011),(1694,264946977058585753522872246294),(1695,1089984369185931311),(1698,711654509138894875),(1700,7896044219949998620695),(1701,98967590600800),(1702,1035926881885814886),(1703,113260302041184),(1704,8966144560948835467414),(1705,1094495120404390089),(1706,129205167055017),(1707,1094498966815842487),(1708,113259362123823),(1709,86871083188271),(1710,113260301647919),(1711,11806425149670160719904),(1713,79173159084063),(1714,702640709861367836),(1715,197919140020263),(1716,101716973568151),(1717,539805937133561809179447034001),(1719,10671595665),(1722,13356496664934795034666),(1723,15436529788),(1724,130307832676497),(1725,6936696433977169379421),(1726,127006881996969),(1728,133055269535772),(1729,122408351372412926619615298),(1730,15772434541),(1731,122407096840666035289055259),(1732,129207784399023),(1733,1103503417291497651),(1734,927841589400363055),(1736,1089957978893312047),(1737,1089950282311655455),(1738,79169132552223),(1739,86871082795055),(1740,86868935434287),(1741,129758144454826),(1742,279807093454708262015361998880),(1743,34156139369260889183739936),(1744,91281500151093737711550502),(1745,34155991763780352463994912),(1746,104576695564622343550132250),(1747,981863890114289680),(1749,85769423691837),(1750,279803768724178326555694850080),(1751,981863889644150815),(1752,927827294809350172),(1753,927843788423381039),(1754,837748699420811295),(1755,927843781712404511),(1756,716158662683574417),(1758,100615380738087),(1759,129357461045743320324898842),(1760,8966158054153451397289),(1762,1914091971288039472),(1764,11806618804453869215776),(1765,6863008500583537827867),(1766,7674750846159474008204),(1768,584374197137547170308611612812),(1769,66196547657538609962229900),(1770,37782510941182860168790047),(1771,1094492919233421465),(1772,936836693960564872),(1773,6973711525362110013470),(1774,1053955570891857998),(1776,62266653421680964301078556),(1777,79173159346223),(1778,7859141725703172726934),(1779,1035941176207073311),(1780,33853022344527157685223464),(1781,126455515504777),(1782,1053962166686457949),(1783,544750745893543643508466991252),(1785,981870487184056384),(1786,309520072839559989372977274906),(1787,1026919682966642856),(1788,100066162270238),(1790,15436529779),(1792,1035914782559559727),(1793,128658296430698),(1794,113260301778991),(1795,1053944574902657067),(1796,10551974491763392094230),(1797,129204831371294),(1798,1925349),(1799,86871083286607),(1800,113260302041212),(1802,86867861430289),(1803,83570400698401),(1804,83569393541151),(1805,711652310518341665),(1806,126456052252696),(1807,98967590600816),(1809,1094503917571096749),(1810,927827291655610446),(1811,963853891463290969),(1813,15436791932),(1814,8966099523852983263413),(1815,128656685768782),(1816,14020579451587936239676),(1817,113253993013279),(1818,56826155070416369027842188),(1819,129206509207722),(1820,995408229000495244),(1821,8523418197380820164758),(1822,981886981669904411),(1823,708167595791243854139286085654),(1824,990912328639266973),(1825,584374197026853189020225249420),(1826,1053944575707963435),(1827,15435980912),(1828,16242229360),(1829,133056343687246),(1830,1040450275608486038),(1831,133056612319338),(1832,129207784521915),(1833,119310837670039),(1834,86446239585456102966550550),(1835,1040455771018895529),(1836,810742502202245148),(1837,117658348314654),(1838,128658297241706),(1839,963853890657984601),(1840,702640713217220636),(1842,1053959970750283865),(1843,15436791920),(1844,126458199769116),(1845,309519165923789306921090285597),(1846,7895909108658951888924),(1847,37782326473739374294351901),(1848,1753203),(1849,126458200187035),(1850,968376734893449369),(1852,1067482319471222954),(1853,1035907085977919535),(1854,1414224295265525786),(1855,11585118260681968443421),(1856,279806791223248854758038175773),(1858,104878927046553096636031055),(1859,13624541359),(1860,1094495120404119727),(1861,86871619936289),(1863,837753100084658209),(1864,1026941125121343645),(1866,824257149844930711),(1867,102814739316764),(1868,13614206068893428342816),(1869,6752224488540732620824),(1870,57491484122094753617131021208209915930),(1871,56825306493165181198278796),(1872,711654509541597217),(1873,113260301500449),(1874,1035914782559707169),(1875,66497856869826268782346380),(1877,74054823978158554413744268),(1878,824246153520562329),(1879,16242229312),(1880,8929210537654179291290),(1881,11584848044703789326362),(1882,85768417288256),(1883,968374535870193809),(1884,83572547919905),(1885,842260002139545633),(1886,8523422707025748287660),(1887,125904685375521),(1888,318530550226496158115391464065537084227614),(1889,11585361481450796834863),(1890,8412557572458780418214),(1891,14698143894),(1892,102816284008602),(1893,544757697290793402271590973580),(1894,909829940475830412),(1895,8117553800062038524103),(1896,120960977600719),(1897,13577312604388730609711),(1898,36225235722844402671085378305479933969),(1899,777488611213829415970521333810),(1900,990912328639266987),(1901,96218407903275),(1902,1089991520709894331),(1903,13356005721448724906026),(1904,126456388042927),(1905,972895731106586825),(1908,1661864000654606384),(1909,1414215499172503602),(1910,129206173646989),(1911,127005875322926),(1912,103366643785885),(1914,1032512722968162813316231036954),(1915,126457663111246),(1916,12765561280206010277919),(1917,27808651527885493341773846),(1918,15435563063),(1919,15436529728),(1920,128653464518689),(1922,128658296979562),(1923,10671595553),(1925,282280554095039643588122443799),(1928,859185701154617269142688104474),(1929,859185698018648258062359674903),(1930,927843789497942074),(1933,309517351981630540618521722909),(1935,1035927980054683681),(1936,114856586921469712085499963),(1938,1562802403186245712),(1939,19647258425742143007178777),(1940,27808651527886044909617183),(1941,14832845001),(1942,118208171581593),(1945,119857371365409),(1951,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c0088083017d 0xb2c0c586070fea 0x187c340832f0592 0x45c09a863111ce) (w 0xfc383871b034e 0x36c07184050806 0x1f9c43388bb0ffa 0x35404a88531156)) (q (w 0x2ac3c28055025e 0x1e457888cd0092 0x21ec03b8821005a 0x3c02c8805009e) (w 0x1e434788c711a2 0xb40078059100a 0xfe2448980805b 0x2014007802d1b25))) (q (q (w 0x25c166400f80b2 0x17d430985ed0cda 0x1dc3f388671176 0x81c394822e805b) (w 0x16440280771042 0x9f43e54079801e 0x1dc663882081ab 0x2ba446c4117910e)) (q (w 0x1c2419f827d83ca 0x18e45c786451076 0xa140e2820f1a52 0x1974197832d0582) (w 0x201c51e86e90d16 0x1f9c45d88bd09ca 0x214c45580771042 0x201446887fd001e)))) (q (q (q (w 0x2272148c51900b2 0x20ec46a8ec7178e 0x55c65d82d71a52 0x22ac03b8821117a) (w 0x3c02c880510a6 0xb36726888c852b 0x3c1488481052a 0xa4645588d10812)) (q (w 0x1dc410800f186d 0x55c65d82d71326 0xa5600780771042 0xdfc113802b00ad) (w 0xbfc3228a9703be 0xcbc1968285038a 0x1a2c32e8611138a 0x28f437486e30ada))) (q (q (w 0x80c20484e5100e 0x120414a82cc8057 0x22ec14881930056 0x3c45580770fce) (w 0x146440288d10ffa 0x164429825b0ec6 0xae02c88051a7e 0x7ac02bc56f11a9)) (q (w 0x16440287fd05be 0x1c3413e883b0e52 0x17d42fd833f0c96 0x7141078645152e) (w 0xcb42c782c1050a 0x1a2c32e89c5065e 0x2a3427886e90dc6 0x1dc41087e71176))))) (q (q (q (q (w 0x1ff400788531156 0x83e02c880511a2 0x234457880571199 0x9f60e28b8e80af) (w 0xa1403c80570b1a 0x20143fe87e70582 0x21ec20283f300b2 0x22ac28c820f07fa)) (q (w 0x256444e405791a2 0xfcc148c8ab09d2 0x146410783fd10f6 0x249c344895309da) (w 0x214c02c880511a2 0x178446a42959156 0x15e02b8294859b 0x1c644a9829109d9))) (q (q (w 0xff443d83f300ae 0x23444558519041e 0x7141018b8e80af 0xb04142858d1a52) (w 0x1c44276832f059a 0x196c47c89530d02 0x20843f388bd00ae 0x1ff4007885300ee)) (q (w 0x83c2028059100a 0x15e46888ab0a32 0x20ea0e2c3110c89 0x15e42980571216) (w 0x21ec02b829114a5 0x22ac10783f307fa 0x201446887fd10a6 0x2d5a02bc51900b2)))) (q (q (q (w 0x135c4cf8d9d0786 0x122c244803f07d6 0x5bc0b887a90f0a 0x118c31f869f0282) (w 0x3c42988671176 0x1ff406a802b0a32 0xff402b8059100a 0xfe03b88d11156)) (q (w 0x2234107ca911975 0xac00780d5007e 0x83c0ab403f80ae 0xfc43d8e4d111a) (w 0x3c01580570902 0x291c1388c388057 0x30e201fc47b091a 0xb5c3c280db022e))) (q (q (w 0x120423e8363007e 0x1ff400780771042 0x221c02c880511a2 0x45c0eb40578056) (w 0x249c34087fd1872 0x11f41b1803f0582 0x2084007802b110e 0x214c02c880500ee)) (q (w 0x17fc09a40d591a2 0x17d4016865b0ce2 0x22ec0f28303045e 0x1ff442987e710ce) (w 0x36e02c880511a2 0x1014087c10f0269 0x69c278818b005a 0x187c2ff89530e22)))))) (q (q (q (q (q (w 0x195c32d88f9142e 0x1f9c43388bb0caa 0xac46380570086 0x12445588d10ffa) (w 0xb2c1648059100a 0x1a9c567411790a6 0x1ba409a84ed0222 0x2fc30e862111ce)) (q (w 0x101434c80110106 0x62c016860701c6 0x45c03c8c110bf6 0xb2c15e819b01b6) (w 0xcbc19682c10592 0x20843f388671176 0xef4007885300ee 0x1d8c17088cd0092))) (q (q (w 0x231c02b87850086 0x16440288d10ffa 0x22f406a8bdd1156 0x43a03cc02b110e) (w 0xb24165818b005a 0x214c3f388671176 0x201402480570086 0x214062402d80b2)) (q (w 0x62c30286990022 0x1243fa85f10bf2 0x30403781348023 0x15442c6406f812e) (w 0x14fc0cf835d0a4e 0x1bc2f880110d3a 0x69c2788405005a 0x274430f89c512a6)))) (q (q (q (w 0x1a2447388f90de6 0x1e434086850d0e 0x1243b182e1119a 0x1f9c43388bb0086) (w 0x201446887fd1156 0xf8446385c700b2 0x2f741de878500ae 0xac44388bd01aa)) (q (w 0x1f2c6638c388023 0x3c03b88210022 0x46015888700b2 0xb5c23e8363007d) (w 0x1dc4108011092e 0xac443800f00b2 0xe1c56f82bc8023 0xb5c016c47d0d9a))) (q (q (w 0x14d405e403f892e 0x34fc3e585530912 0x23740278ae109e2 0x267c4e28953045e) (w 0x14f4290820311f2 0x31dc34086870d12 0xb544938dad169a 0xd4c01682c105a2)) (q (w 0x1ff4429886708fa 0x21ec1fe88c7100a 0x1e1446888ab0022 0x3c0158887007e) (w 0xb603b882100b2 0x4443d8d911009 0x331c4dc403f80b2 0xcb469f814102de))))) (q (q (q (q (w 0x120427886e90d16 0x21ec1fe803f005a 0x1ff401588870022 0x22ac03b882111a2) (w 0x3c02c880510a6 0x1ea46dc87628023 0x58c0b587cb0f0a 0x3c008815902d2)) (q (w 0x37a007c8ab10a6 0x2de2008c12511be 0x3e4092402b820a 0xff4064402d805e) (w 0x15e163832a807f 0x211a02cc3151abd 0x13242534077890e 0x20e0fc8e9480f3))) (q (q (w 0xa2042ce851501 0xbfc29140bf8442 0x3260d78538818b 0x8da06ac05f082d) (w 0x2b2c4b340db9806 0x43e36884ae81c7 0xfa2088c0e10955 0x349c0144117872e)) (q (w 0x69e1da8a3f02af 0x75e1008027189d 0x80672a8a191059 0x20543bd89bd1e4d) (w 0x544793420f908e 0xa56128858e8523 0x3462166c4d10c19 0x54453341f183e2)))) (q (q (q (w 0xbd6345822c85c7 0x13b2188c46d0269 0x172c40e433f8992 0xa9411743439112) (w 0xa96345865d065e 0x9660c7819304b1 0xbfc09a80e101ed 0x18dc197832d054e)) (q (w 0x6ac11d435d8d16 0xdd6264841486bf 0xfb41f783a717e9 0x1024277437f923e) (w 0x10761fe84f087d7 0x3142211c4cb0959 0x9d44c7443384a2 0x10f62e3884c8873))) (q (q (w 0x112e24184850d31 0x12361fd83f70d31 0x108a256c48709e1 0xa2c4f6442381da) (w 0x3040e080050412 0x16061832f00de 0xfb41f783850e6d 0x3060a5870e80df)) (q (w 0x340470f82970571 0x30e50781a91172 0x6bc72441c195ba 0x8260f680c3124a) (w 0x22e41048d011319 0x30e0e080c30352 0x30c76241c1857a 0xafc45c81c104e2))))))) (q (q (q (q (q (q (w 0x1419540c38186 0x7060828ec8800b 0x702104c8eb0655 0x7e411d80c3056a) (w 0xcb407088ea8383 0x34543d3814b05fa 0x270411e821b1c3e 0x1f240fc809505fe)) (q (w 0x24240d480c3056a 0x7e417b81c110a2 0x30e48480c3056a 0x70644d80f31071) (w 0x8ba145ce19108d 0x259473f4385848e 0x148e2e0800e89af 0x2b8229ac419095d))) (q (q (w 0x7f42b545518bfa 0xecc4914563876e 0x15462a88d5e8b7f 0x31f22f0c953158d) (w 0x91c673460583fe 0x27e42604607847a 0x5441454609897a 0x546745877b0f7e)) (q (w 0xa2e196895b1a09 0x3a307c2471451 0x184e04486118b86 0x170c421461d84ee) (w 0x2f745f280b08c3f 0x362c7558d1a8c73 0x22a44b78ed28c7f 0x397c4544647908e)))) (q (q (q (w 0x1876056861c8c97 0x10d232bc23b0019 0x11cc372466388a6 0xcb2336c10b1d62) (w 0x210233cc8511b56 0x21e43cb887d00b2 0x234c12388548cf7 0x1a3e63888788d0b)) (q (w 0x1ee43df89e10f69 0x1a463df8cb30f92 0x213234ec04f1c95 0x1a74348469f9abe) (w 0x1b1665987be8d43 0x1ef4368c2470515 0x1f243df87b50f9a 0x2104368886c8dfb))) (q (q (w 0x1b4643c887d10de 0x187417f86fd009e 0x9c46818a730b66 0x1bf2384c2771b16) (w 0x1ed43c487cd062a 0x21040a386d08dfb 0x1c2e07f86fd009e 0x51c17d801f0c7d)) (q (w 0x16cc42086d105fe 0x1c2c38482fa8e1b 0x9c46818d8b14e6 0x1c2613b861d0b66) (w 0x7c31f804f0df9 0x1c2c386870905da 0x340c53985b30c3a 0x1bf613b8d8b04e2))))) (q (q (q (q (w 0x2bf449a80ff1585 0x151c6894709828a 0x1a8629d85130d42 0x2340658d1b0bbd) (w 0x123c2ef470b8562 0x1c2c058809108be 0x1c2e30e82b104e2 0x1c362918e011c95)) (q (w 0x228a394cc63108d 0x14dc38647639d7e 0x1c22386c00d1ca6 0x362c68d86fd08be) (w 0x117e30e8083001a 0xbc0ed81d500c1 0x2bf449a80ff1a26 0x221a37ec513028a))) (q (q (w 0xebc65683510852 0x15242a38b4b177a 0x144c0068d130d42 0x33ac45446a18dfa) (w 0xe341cd47859922 0x19406681748737 0xa462d839b00ce 0x1a846018c010442)) (q (w 0x20c006827705f6 0x164433c40cd8c3a 0x184031823d07e6 0x105467585908443) (w 0x5d411083dd0cf2 0x22433d80ab071e 0x18444e286810dba 0x1a4409a863311ce)))) (q (q (q (w 0x42c00e80ff1392 0x14ec37e80cd01c2 0x20c006809504ee 0x1c342ef40cd8c3a) (w 0xad41588277019a 0x33622f80830c3a 0x1ed43e686c51d81 0x1a743e487b90f7e)) (q (w 0x5146b58afc8443 0x123c0488c6f0442 0x14cc33688870156 0x886282800d0bbe) (w 0xe6e0a280611269 0x10441a58b6d110d 0x9c00f80651622 0x76c0ea8c5b06da))) (q (q (w 0x175c0cc85490a8e 0x7fc01382210a26 0x33417682f303e6 0x9dc041800d08be) (w 0x187415a82b104e2 0x13bc1238d16819b 0x229442688c90443 0x117e2918e4f1c92)) (q (w 0x148c49b8cc51149 0x151c62b846308be 0x30140cc83f107e6 0x7cc0ff80271a4e) (w 0x334138827705e6 0x19b62898083001a 0x117c33dcc310111 0x2132348c5050c22)))))) (q (q (q (q (q (w 0xfbc044852306d2 0xfcc66d88530b86 0xe3c58a80688d3b 0x170c04480ab1862) (w 0x10c3b083ef070e 0x2221c7c8d10f92 0x184472786a186d2 0x1a84464470d87de)) (q (w 0x1a741f785230c22 0xbec17f838f0e1a 0x141434883f3147e 0x184433d88c8871f) (w 0x3fc4e4467b8a46 0x15bc72746a18216 0x2714044858d1862 0x91c6af86870c22))) (q (q (w 0xed4687470d8a0a 0x130c75a88450f97 0x226c3e587a68fcf 0x132426c87e70e1a) (w 0x1c3442347cb8986 0xbec17f87cb1152 0x14141c7867b0d42 0x140a1c7c53b001a)) (q (w 0xe3c1db8e511692 0x187415a82770cda 0x184a1c7c083019a 0x3944281853706d2) (w 0x33415a8277076e 0xbc20b466d871e 0x238c1f68029006e 0x1c3405f8c008e1b)))) (q (q (q (w 0x2e9205fc2ef019a 0xbbe3728c4f1a06 0x91c264869d13e5 0x22e445188b51096) (w 0x1a7c724469d912a 0x1a7e39f868b0a46 0x37b4264856f1135 0x1a7c2f385e512de)) (q (w 0x1a7431c85df0b66 0xbfc05f83b50756 0x19ec1c785330562 0x20c006866d0a0a) (w 0x9dc15a861d019a 0x1a841f98690817f 0x272422f467b947e 0xfcc23a85df0c7e))) (q (q (w 0x349c1f885ef05de 0x9c417d801f004e 0xe3c28285330562 0x20c006866d0cf6) (w 0xbbe13b82b5019a 0x2fe17782ed017d 0x334c09088df0bbd 0x74c38583b50e12)) (q (w 0xbb418d86fd0e1a 0x51404182b104ee 0x24d401780cd01fe 0x48630e80bf15fa) (w 0x2ac22e81d709c1 0x48c0f98d2707a6 0xbec5d681291c6a 0x24d407f802f0242))))) (q (q (q (q (w 0x20c05f814515fa 0x33430e827104ee 0x2fe58f8c308107 0x3132066c5231149) (w 0xc400d412193fe 0x75e0fd85668037 0x1a14123856f109d 0x2d3a138c5910b16)) (q (w 0x257447380e70622 0xbbc2af857485df 0x1a04341897f0bd2 0x1e42188c4d10c22) (w 0x357c57482ff176a 0x19aa1c7c7a7048e 0x24bc13f81df173e 0x2f8c52787f505fe))) (q (q (w 0x38407882771626 0x1a044738a670402 0x1e7c3c4809d071e 0x1d9c3c9878b0f2a) (w 0x18442e5813b0f1e 0xc54188413b893e 0x1a0417787b50f8a 0x8b43e4427f8b8e)) (q (w 0x1f42188c46312ea 0x1c7431d87e5045a 0x844226850f0b72 0x44c56a8ac10bd2) (w 0xbbc3128735022a 0x170c2e5831101ce 0xc5419681bf09a2 0x11342ea431194ea)))) (q (q (q (w 0x2b5456085e90422 0x189439a81150226 0x1f1445780e705de 0xcb40df83110fc2) (w 0x171c2e1831514ea 0x1fdc412411389a2 0x13fc0ef8397152a 0x214208ac99b16f6)) (q (w 0x16cc08a884f0ade 0x13442f485e70ada 0xc345da8824822b 0xbbc39a811505fe) (w 0x44c40587b5109a 0x171c30885cb04fe 0x456564874e8227 0x115422880250255))) (q (q (w 0x84627f8a49083e 0x370213fcdd5108d 0xc6464042ef85aa 0xc6c5da4311931e) (w 0x9dc1778311089b 0x1ed4426827f104a 0x18442e587931016 0x184213fc1130b8e)) (q (w 0x239c3aa42ef889a 0xe3c16b86810572 0x3842a7800d0276 0x44c177878917c6) (w 0x184413b819304fe 0xbbe12a800c8277 0x2ea407080f71449 0x2d2188c4c90812)))))))) (q (q (q (q (q (q (q (w 0xc4440f438f88c6 0xe8a188c195031a 0x1a4c253856f0d52 0x10142418465051a) (w 0x13bc27684150806 0x170c36b86e90e7e 0x13242e58817101a 0x247c58584e08747)) (q (w 0x1db40b98de50252 0xb04142818b0596 0x249c6af87f5101e 0x3c407b800d009e) (w 0x1a2c31b813501c2 0x1d2c01c881f0746 0x634308849f0622 0x20343d88203032a))) (q (q (w 0xe3c18d88170fa2 0x205413f81130f1e 0x2a3a01cc5cb0276 0x11a423683118266) (w 0x1ec440a84c90072 0x9f201cc5cb0276 0x2fcc75e413b86f6 0x113617f8b38871f)) (q (w 0x3384383868b065a 0x8ec40e823d03be 0x6ac6aa84f50472 0x207c40c8611071e) (w 0x6ae2e5846316ea 0x198459f80a10269 0xc3c18986450316 0x1a2c32e8637065a)))) (q (q (q (w 0xe3c1d18814871f 0x205c3e8880d0b8e 0x33c21c7c2470b96 0xe3c1a184ff03fe) (w 0x207c0d5800d0092 0x118c5ba86110372 0x2b5c21c41ab8b96 0x1ec43c781ab1762)) (q (w 0x2ee20d5c6110b96 0x14040d7838f9a66 0x10e613b857c8747 0x13fc55c80ff1cd1) (w 0x184413b84630746 0x39a407f8aae8747 0x1176308846309fe 0x66412383190f4d))) (q (q (w 0xbfc0cd81ad0ca6 0xb4c0cc445f83be 0x2ee4526892f0162 0x342318a4f08be) (w 0x11b63088277131e 0x336457c8cd10bbd 0x14ac0cc82971506 0x11b4178838f035a)) (q (w 0xe8c22e898f0a02 0xe3e288861104ee 0xe8e0e589e30331 0xe40d5838f0871) (w 0x44c24f861108c6 0x38b42ef403984fe 0x6b42958cff0b7a 0x334415d41ab9a66))))) (q (q (q (q (w 0xe3e2d185a90bbe 0x4b409188df147d 0x2c401b80d10196 0x394c31c845d9066) (w 0x11b62a388330a6e 0xaf42368abb0bbd 0x33bc18e81990a8e 0x11b60d58d331066)) (q (w 0x11d62e582b71011 0xfc44e8839714f5 0x13c2c688290e22 0x322afc56f048e) (w 0x14ec294855f0af6 0x13d42e588090bbe 0x169441c84ff106e 0x157e2e388350c22))) (q (q (w 0x117437482ff05e9 0x20bc31c84c909da 0x118c2eb85371ca6 0x20e42e588091066) (w 0xaf424085c7106a 0x172c40484750abe 0x188400242f58f66 0x13b4374868b0c6e)) (q (w 0x209c3e984c91056 0xb04417876f1062 0x11b417a82d71a92 0x184424f85cb1012) (w 0x20d408987910f66 0x118c13f80390b8e 0xfbc1f98220800b 0x20dc006882f0992)))) (q (q (q (w 0x171c41a861109fe 0x14bc41c800d1b66 0x202413f8005035e 0xe42e388350b96) (w 0x163c5008836800b 0x13b437189c509e6 0x106c188846e8443 0x77c1108403080a)) (q (w 0x1b0419781c50092 0x1b74187868b0cba 0x13242768a530dd2 0x14c41a988310fa6) (w 0x20e436c800d048e 0x172c40485c7106a 0x1ecc240882f0443 0x1d342dd86ec85eb))) (q (q (w 0x20ac16b80430bbe 0x3417a882f0442 0x202441987b30db2 0x1e3423186110b96) (w 0x2022110c5c7106a 0x171c41a85cb0af6 0xbd43758c7885eb 0x172c404857f0c22)) (q (w 0x31e217ac5c7106a 0x36cc110857f0406 0x171c41a86d9001a 0x18442e588090dd6) (w 0x120c2428be88407 0x132419f84ef0bc6 0x25fc116830f105e 0x1c64389868b12a6)))))) (q (q (q (q (q (w 0x20242e1858d0e36 0x209c2e388350b96 0x842110c839048e 0x85c10a83510b76) (w 0x20dc71185670752 0x846419856d0ade 0x84411082f50019 0x151429d84631072)) (q (w 0x20d4101854718f2 0x172c40486eb0b8e 0x3222101c611093e 0x80c78a8211835e) (w 0x202441a8791000a 0x171c2e584630072 0x2292002c27f0226 0x171c3e285c71baa))) (q (q (w 0x8c4d78e728073 0x28d402f8a3e8227 0x21fc01c88c88407 0x246c1f840398b8e) (w 0x88626b8a86842f 0x341213fc21706a1 0x14b456f42f58b36 0xea604182bc8623)) (q (w 0x34da20dc0271809 0x1e5a22ec21505aa 0x153c0cc446d8636 0x21cc13b8a4305a2) (w 0x29fc23644758396 0x14bc23e8c59176a 0x21bc0cc8a9510fa 0xb442ed85d305ae)))) (q (q (q (w 0x3412381cb10e6 0xacc13b847512f6 0x35d2236c8791082 0x11d643c83850dfe) (w 0x1ee4268814b19b5 0x135e085810510da 0x21f423a81df05fa 0xbfc43b88791bc2)) (q (w 0x21f426b879688eb 0x11d40f9831b05fa 0x13fc43b8bb505fe 0x21e413b8a9509ea) (w 0x340d6819b1082 0x42c3684475835e 0xbfc18d82fd069e 0x16f40cc8bb503e6))) (q (q (w 0x6b400684750b66 0xd3e13b8873035e 0xcb423acc170019 0x239c34084d79abe) (w 0x1e5c3dc814b026a 0xbf407080ff020a 0x13ce04a884104ee 0x5144eb813f0239)) (q (w 0x37ac55882470ca6 0x77c17881f9001a 0x210443c82ff09e6 0x9dc23682b90336) (w 0x47613b898f069e 0xbfc14b845d09e5 0x4745268bb9131e 0x2a5208ec27710f2))))) (q (q (q (q (w 0x2ee410a85d31a66 0xb3442a42f1976a 0x21143c981350c5e 0xb343e6434f8f6a) (w 0x4d474b87bd08bb 0x249c340868311ce 0xbfc07f810b069e 0x41404a80e1176a)) (q (w 0x9dc17e823b001a 0x1f22236cbb90582 0xd3c236832b11d6 0x3fc082810b15fa) (w 0xb0417882fd01c2 0x9dc5da82ff1772 0x24a427742f1812a 0x28d40068c2d1abe))) (q (q (w 0x1a041f9832d047a 0x1174341446d8dba 0x13ce51a800c88bb 0x157e1968d5f047a) (w 0x1f2474b87bd08ba 0x2bf423688e7026a 0x3845da82ff04ee 0x1176085810501fe)) (q (w 0x42c22e8afd069d 0xbfc07080ff020a 0x25413b851d176a 0x140423b8a68869f) (w 0x66222ec3f10bde 0x14bc2d68aef0a2e 0x9c1f8845d035a 0xd3c5278aaf042a)))) (q (q (q (w 0xbc65da827705e2 0x8541d18cff1311 0xa5c0e58277149e 0x33fc2a78a42869f) (w 0x941f88d570a5e 0xae40e58297069e 0x9dc5da82f1057e 0xd3c589411d823a)) (q (w 0xafe13b82b9057e 0xada178c91f07dd 0x2a409c434f8752 0x86628a82188273) (w 0x30342178e3b0a01 0xb60b7802c8747 0x6a1d4c4d11e35 0x5fc5e0401b831a))) (q (q (w 0x11b62878e9c88bb 0x2cf2190c32118bd 0x254c20e451d8992 0xcbc49384748a9f) (w 0x166e0858ec88af7 0x16e647187f907d9 0x35ea2eac0ed0f39 0x184625784a701c2)) (q (w 0x1eea188c3870621 0xeea1c3c7c50b8e 0x240c4fb43bb879a 0x211c4278825067e) (w 0x20d230ec855108a 0x16ba310c5c70072 0x121c55246258db6 0x389c26487788c77))))))) (q (q (q (q (q (q (w 0x118c27884ef090e 0x2b4215847a8c7f 0x19ae747882e8c8b 0x54e0a98bfb0ef5) (w 0x436086801d0259 0x32336cdef024d 0x185c255467b96ba 0x1d9457a87568c2f)) (q (w 0x1ed2348c74d0e9e 0x1ef43d987cd15ea 0x1a7e0798cf68d3b 0x1a0a368c8830eb9) (w 0x1ebc44f46ed9dea 0x5140948afc8dfb 0x2440bc812c8dff 0x1c2615389ca825b))) (q (q (w 0x1a463ac8c910d21 0x1d1a385c3070521 0x1c363da87c904a2 0x132443e469d8d3a) (w 0x1ebe38588468e3b 0x20f23e5c94d12d1 0x1f9e4da8791062a 0x21b2086c10d024d)) (q (w 0xff471741278e3a 0x2b1238ec5910b1a 0x8642b547f3860e 0xed474842198aca) (w 0x1e4c78389348fef 0x586423874f02c2 0x13aa3fcc2470019 0x1d623fec4ed19ae)))) (q (q (q (w 0x17cc3ce884702be 0x21441fe884082bf 0x20161dc8b9a8be7 0x6342c280230ad1) (w 0x182422d85df0a96 0x14445de84ff06a2 0x18b22a5c3b31662 0x1ba2a5c54b07a6)) (q (w 0x125c23d406f91be 0x201e1fe88388c5b 0x1a9a410c3b91229 0x20ee27684f107f2) (w 0x17a4560820d0be9 0x836196832b037e 0x25fc50b8beb0bc9 0x3034410850090a7))) (q (q (w 0x12ec07082e704c2 0xee45134867885e 0x140413082e701c2 0x179c2d985ab0b5e) (w 0x258c21788670986 0x81422e486792fe 0xde405d420585ca 0x95412b8c7e8177)) (q (w 0x220e0ef8cf890f7 0x22362f4867705d1 0xb5c23e852d0579 0x10c3c4452d8156) (w 0x22ae2918896913b 0x35e06e829901ad 0x1e4245dc6810e1d 0x34e441680e71a8a))))) (q (q (q (q (w 0x1e5c182884081cf 0x1de41638844917b 0x23366e58812918f 0x23463e4814b0f4d) (w 0xa5246acee90b1d 0x91c2c742958802 0x220e44182fa8803 0xcac27780bb09d9)) (q (w 0x189c34086dd065a 0x2366182862f11ce 0x155a475ca27002d 0x1ed21dfc3bf078e) (w 0x1f2426c840912d2 0x1540218d1f0f9a 0x3022abce15113a 0x11ea060c3051282))) (q (q (w 0x8b2248c42b0922 0x24ec335490392aa 0x794154466b865e 0x1dec0b187709213) (w 0x130c1f5490b8ece 0x2c0c174491b92a6 0x76e0ed8392923b 0xd421c9c5d70a61)) (q (w 0x12ba22cc459196a 0xb8c3c0492381e6 0x1e8a171c8890f8e 0x184a444c8c9062a) (w 0x129a496c3e1023a 0x13e446449378cde 0x218445788a5106a 0x272c47488ee9277)))) (q (q (q (w 0x1886310808891d3 0x211c3a784e510a1 0x25661238a8c9283 0x26061db8d270ad1) (w 0x28fc1d5803302ad 0x26262e5878e82af 0x1f9c006823d13c9 0x26361958dc9065e)) (q (w 0x1e8a4cac0831325 0x245c3cb49ab86d2 0x306c0068d81009e 0x26543c480830f42) (w 0x148c3d1499584ee 0x2bf24cac277132a 0x117c4dcc145027e 0x64c0fc800d15c6))) (q (q (w 0x1e845f182fd031e 0x26544c7834f0f26 0xff451f879688bf 0x1a845d489bd87e6) (w 0x3840828ebb1d2e 0x2543d3879d08be 0x2bf222fc9950572 0x1a042af81450282)) (q (w 0xae413082e71202 0x1e443c987e70f4e 0x13b24cac0e108be 0x2b40838e6d1392) (w 0x254c09a8789014e 0x157c340868911ce 0x1e4c3f387a70f3a 0x265404a80e108be)))))) (q (q (q (q (q (w 0x2bf40b48e9a9387 0x1e4c3ce89951386 0x5a4674890a932b 0x31524e1c14515fa) (w 0xee410549d5932a 0x39a43d281df1926 0x13e43298a531b02 0x1eac3ca879f048e)) (q (w 0x340d78e6893bf 0x270c3d3819b13be 0x184a4efc79d0f26 0x348c67d819904e6) (w 0x39b44ef82b70f42 0x265449c89d50f3a 0x1e4c22f87e70f22 0x13fc4c38c8893c3))) (q (q (w 0x39a43d284c31926 0x91c27c8a530c26 0x39b44ef89e1001a 0x1e9c3ca879f1272) (w 0x117c3c887e70f56 0x1e743c989951386 0x5ec09f461393aa 0x184e4ca89d50c26)) (q (w 0x272466d84750d59 0x15a430487a50f36 0x1e9c01482250066 0x184c3c487e70f56) (w 0x26543ce87931386 0x148a019c45f0f22 0x8963d185010dd6 0x349411682611285)))) (q (q (q (w 0x33ec0fe8199044a 0x1f9c3d387a11a46 0x26543ce87931386 0x8960ef845f0f22) (w 0x1ab43cb8c050f35 0x8940068247009e 0x1f9c3d387a10066 0x1e4c4e186130f12)) (q (w 0x117c3c889950f3a 0x13c35689468067 0x1e543cf824709f2 0x1e443f387ab0f4e) (w 0x1e4c4ca89c308be 0x89630987890f3a 0x1e6c734842f15f1 0x8f43d186ad0a46))) (q (q (w 0x33ec11b89af0332 0x9c112800d1a46 0x1e243f387a10066 0x1e743c989c30c26) (w 0xce22f8791132a 0x1a241dc891b0979 0x1ab457487a50f36 0x1d147308251088e)) (q (w 0x1f9c3d587a70066 0x26544e1845f0f22 0x184c3c4879d0f26 0x272c15382008067) (w 0x1ea425486830c5e 0x1e3c3ce879b0b8a 0x1eac18382df0066 0x30045df42258f26))))) (q (q (q (q (w 0x26ac044445f9572 0xfcc1f785cb0b92 0x1e8a23ac0330f1e 0x172c04485c91456) (w 0xe02304c0330f1e 0x13bc58086dd0832 0x26e43cd89c917ba 0xe5c01283b50756)) (q (w 0x172404487a30c12 0x1e743d084750b96 0x129a1c0c0330f1e 0x235a23aca8b16ee) (w 0x11d2304c3af17ba 0x2c304879b1392 0x267c4ae83e706a6 0x1eac3ca878b0f42))) (q (q (w 0xe5c3d4879d07fa 0x324c2178cc88017 0x5143818afc88eb 0x1b7423a84150c13) (w 0x1e9c3ce80250016 0x2242e483810f2e 0x1e3c2e287a90b96 0x252c48544758066)) (q (w 0x184e0a28afd02d2 0x8c655820b0f49 0x292c09f879b01c2 0x342cf87908e07) (w 0x2c144e5832f1237 0x1c0c0b88767058e 0x1e8c2e287a90f56 0x1ba434584750b92)))) (q (q (q (w 0x184c20a86dd12ba 0xcc3c785cb0112 0xe043cb87a70f26 0x95c1ae47038f3a) (w 0x289a1aec9c1047a 0x1f9c3c882250abe 0x1e24027800d06ba 0x17143d487a10e06)) (q (w 0x1054374868b08ea 0x1e3c2e580890c26 0x1e5c3d387930066 0x1e92112c79d0702) (w 0xa54219856d16f6 0x1b8c4e282250e8a 0xe043cb87ab082a 0x1e8c2e287a90f4e))) (q (q (w 0x22430984750b92 0x1e4c019878f0b96 0x245464942258f3a 0x1ea423a82250986) (w 0x1e742e585c50112 0x1b82019c0330f1e 0x1e62112c23d048e 0x242c30982d71312)) (q (w 0xcc3c9879d02d2 0x1e9c4de879c86bb 0x37244e5891a8703 0xb043c987ab065e) (w 0x23843cb44758066 0x1a244a9841509de 0x1e9c3ce835d08ea 0x1e842718e588abf))))))))) (q (q (q (q (q (q (q (q (w 0x28843d244e38066 0x5145258afc8c27 0x1c0e2af879d1926 0x22413489150f51) (w 0x186c14d844b014a 0x1c03980030bf2 0x254c09a82e711f6 0x1a0434488e71202)) (q (w 0x1e243f3879108ea 0x1e7c083810b0702 0x13543c987950f16 0x324c25e80e10f56) (w 0x1c0c2af84c30f3a 0x2962b687248007 0x3962134c0250005 0x263411e800d1906))) (q (q (w 0x1e4c345832f1b92 0x3b7a1c0c0330582 0x117c17d87a503be 0x1eac3d38c87063e) (w 0xe043838003072e 0x117e019826913c6 0x3402783b50f2d 0x1b5c545879b08be)) (q (w 0x1e2413489e30702 0xe5c01987ab0f3a 0x2c3cb42698006 0x17142e483b50166) (w 0x20c067878f0b96 0xcc3d3813f0286 0x4245f181090006 0x1a044ae8a8b0f36)))) (q (q (q (w 0xc1cb87ab0f3a 0x2634271800c8017 0xb043c9800b1b92 0x278a005c2690066) (w 0xc019800b004a 0x20c067825c8017 0xbec09f8143063e 0x278c5f18003004e)) (q (w 0xcc1ae800b01c2 0x1e5c62287a28107 0x172c02785c90112 0x1e242ec878f0362) (w 0x321c006818d0106 0x278c01382fb063e 0xc1ae800b01c2 0x5d400d40cf8066))) (q (q (w 0x22743a280cf05ae 0xc7c10d8c87001a 0x278c001802705f6 0xcc1ae800b01c2) (w 0x5c409f400b8106 0x20e2e087a28067 0xed41db89c90c25 0x146c5ab40cf8f56)) (q (w 0x1e943468a7b0262 0xdcc23383b91306 0x107464984d509a6 0x1e5c1fe841511ba) (w 0x25fc4e28953019e 0x1a1c344899f13a2 0x182423a86810d06 0xc1cb800b0fce))))) (q (q (q (q (w 0x1e743d387ab0f26 0x28da001c7950f3e 0x279c4e5400b831e 0xfe01f8926819f) (w 0x1ed2098ce790acd 0x199a12ec7c9088e 0x28842f285990892 0xb9c039881f0ade)) (q (w 0x1a04341890112fe 0x2b9c5744269860e 0x161c574426984d2 0x239c4b1868105d2) (w 0x3413481350c5e 0x4d2134c3070086 0xc1c134877713d2 0x309423b8c0684d3))) (q (q (w 0xe062e88a4886bb 0x117e3af8251109d 0x33a23ac3070eed 0x11d447782ab054e) (w 0x125c5ad40cf860e 0x5340ae87c51c3a 0xa842e580890b92 0x157e43386de89c7)) (q (w 0x10ac55b456793e2 0x2ada2c3c347091e 0xc1c02b46099dc6 0x137c2b384ea80af) (w 0xeb446489150986 0xff4458848117ba 0x14043f185c910ea 0x3c16f842f180e)))) (q (q (q (w 0xa842e580890b8a 0xd1440284e68acf 0x14042b38821156e 0x22421782df180e) (w 0x171400782a10b96 0x28fa2b3c5c9114a 0x243c50d861387a6 0x301c4dd850106a2)) (q (w 0x31aa30dc42f1162 0x1e8c4f884e30abe 0xe9c4648915177a 0x186c240849317ba) (w 0x10bc45882df0ace 0x3c15085cb0112 0x157e2e488a50b8a 0x140436d854b121d))) (q (q (w 0x161c3b58a590b5e 0x157c1a3848f0b76 0x172c044842f05be 0x2c8a2a5c5c5001e) (w 0xb7c3d189f109a2 0x3844ed8f1e8abf 0x25744a984ab082a 0xc1c2f387350e7a)) (q (w 0x172c04485c9109a 0x152c4cc84c90fc6 0x3a9420a45678542 0x1f1477c895d0dba) (w 0x159a30dc8a50992 0x26643f1861b0b66 0x22942a588c910ea 0x21322b3c2a10b92)))))) (q (q (q (q (q (w 0x1ba4345861b80ae 0x1b440b384150ccf 0x2d6c70e8091005a 0x13242c388750fc6) (w 0x5c4648999114a 0x10642de85c90a96 0xa842e580890ace 0xf22016c5c5001e)) (q (w 0x25401687c51d4a 0x26642b3841908f6 0x172c044854b1192 0xa843f188a507fa) (w 0x102016c5c910ea 0x179c20c873d09c6 0xb43d189f10abe 0x21d43f182df0b66))) (q (q (w 0x23244cc88a50992 0xb62e482a10a96 0x1b7420a81631099 0x17243d189f11532) (w 0x1f8c16f85c5001e 0xa842a589990992 0x3c7c0548c268083 0xb402081451d4a)) (q (w 0x172c04488c9114a 0xb62e488750542 0x288412782a30409 0x2bd41958ac11abe) (w 0x172445787e3060e 0xa842a589990992 0x1a2c300897f109a 0x1054020c6e90dbe)))) (q (q (q (w 0x22941fe84c9005a 0x21d44cc87e31192 0xb6150854b0b92 0x1a2c24b861b1c39) (w 0x266426484eb0dd2 0x1f8c1fe84810a96 0x22401688a510ea 0x59e2e482a10b96)) (q (w 0x125c2e48f1f1149 0x138e15085cb0112 0xb427181671aed 0x1c24477402d8542) (w 0x3cc25484750d06 0x171400787c51d4a 0xc1c150854b1332 0x59e2e488c9109a))) (q (q (w 0x177a275c0f90285 0x24fc301818f022e 0x301c2d6841904f2 0x1f8c78285010ade) (w 0xb7c01688a50992 0x1714007854b1332 0x2324150884d060e 0x63c55441178b92)) (q (w 0x24122afc279127e 0x1e8c2c580e11796 0x257454c89c50956 0x1f8c2f487350e76) (w 0x22940b389990992 0xc1c2e2800f0a96 0x172446482a1109a 0x162e23b82168acf))))) (q (q (q (q (w 0x15a42c580230285 0x15241a885670ada 0x22940b3853b07d2 0x106408b85c91162) (w 0xb42af85af0856 0xa842e5808905be 0x22ea2a4c5c5001e 0x13aa2b3c1631532)) (q (w 0xb042b387a31222 0x157c2d785490bbe 0x22940b389990992 0x3c16f854b005a) (w 0xc1c2e580890b8a 0x172446482a1109a 0x45e0168117076e 0x38720b3c09b11dd))) (q (q (w 0x125c27184ed0cce 0x229426481170902 0x152c4cc85cb0112 0x45e2e488c90542) (w 0x2292271c0430da1 0x1f3c04445498992 0xb42e488b10b96 0x171400781170b76)) (q (w 0x257420c8ef88abf 0xfcc02084ee8b17 0x26642af88a50992 0x172446482a10a96) (w 0x1040b5884c8083 0x157c48f88a50da2 0x16ec01685c91162 0x171400782a1022e)))) (q (q (q (w 0xb9c0768766805b 0xcac15188c7058e 0x26d4374868b0c02 0x1064e48c6509da) (w 0x172c04484970902 0xb42e2800f09fe 0x152e2888950822f 0x157e217810714c9)) (q (w 0x180e13c87fb1d4d 0x180c23985d10b5d 0x45c00b803701f2 0x152c2888bdd0abe) (w 0x1714007802d091e 0xa8416f85cb0112 0x157c27581168c37 0x123c2a5851117ba))) (q (q (w 0x3c2e58089005a 0x1d9208bc61b0b8a 0x272c19788d304a2 0x1e0422387428c37) (w 0x186c16387830f0e 0x2a2c391851c8ccf 0x2104422856f073e 0x199c4288855109e)) (q (w 0x1b74345895d13a2 0xb43c284f10dd2 0x1b6e62189508ccf 0xe061c084710725) (w 0xe040208d6f0ccd 0x3c2e48c130db6 0x120401682df0b8a 0x172c044848f092e))))))) (q (q (q (q (q (q (w 0x211a020c1170542 0x45e3c28759088e 0x25bc4e3879d1ade 0x224436d8d3b115a) (w 0x171400785c91826 0x22a4247802d05be 0xa842e58089114e 0x45c45444718082)) (q (w 0x11c4453848f0a96 0x172c044802d115a 0x271c3ce8d6f0082 0x34ec45488ad0ade) (w 0x2244453848f0a96 0x228c5ee84710abe 0x1042e2800f005a 0xe02020c5cb0112))) (q (q (w 0x172c044804109fe 0x10601685c5001e 0x1d6208bc4ff1a39 0x35bc1c0c785088e) (w 0x22a44378b251392 0x85a238c3071122 0x211c1a8847106d2 0x11c645188ad114e)) (q (w 0x9fe1b48c4304fd 0x39ac3cd8d6f0ead 0xb41fe851d088e 0x1cac4e54667860e) (w 0x894345860103be 0x1fcc39f824b049e 0x199c43881271c62 0x3c01681170ade)))) (q (q (q (w 0x1e0a333c3070b8a 0x1b7402b84ef03ba 0x129c36b895d0d16 0x226c43c84c9073e) (w 0x15e2e580890cce 0x13241cf8bed0829 0x15c4288841108a 0x11dc2e7853080af)) (q (w 0x3e430181430b5a 0xd447408003006e 0x21f446988c1113e 0x301c20c847100ae) (w 0x1dac13f8017022e 0xb460985c916e6 0xa842e5808905be 0x1e9202bc5c5001e))) (q (q (w 0x257438a816f0e5e 0x2bd436e823d08be 0x226442783fd082a 0x21dc46588cf1bda) (w 0x1724238827f00ae 0xb46098b73022e 0x3c60384190ed6 0xa842e580890b8a)) (q (w 0x10ac13f405785be 0x18942ef41dd9602 0xf7c12b841288bf 0x16ec2de83510332) (w 0x7c00b858308be 0x8ec69a81ef004e 0xd9c29785290472 0x144423d84791602))))) (q (q (q (q (w 0x14bc23b8c968a63 0x25fc790889e8b9f 0x1c3c34086831532 0x27240018c65060a) (w 0x7c61088eb0256 0x10bc1188023004e 0xa6414b85370582 0x173c23e80a905ba)) (q (w 0x14c42d185df190a 0xb402b82df022e 0x3c15085cb0112 0x1f2a118c0410b8a) (w 0x319423889b50ace 0x17c02d8c23072a 0x8f4160842b0832 0x35bc001842f1392))) (q (q (w 0x64c118823704be 0x173c23e80a905ba 0x14c42d185df190a 0x10402b811705be) (w 0x2242e2800f005a 0xc9a02dc2a10b96 0x38463289b50dda 0x272402d813f0fda)) (q (w 0x8dc11e825f1ade 0x321416e81930462 0x10bc20c85df0582 0x173c23e80a90b46) (w 0x15c16f81170a62 0x17140078041005a 0x16e15085cb0112 0x160c12f8e43027d)))) (q (q (q (w 0x7bc0118027003e 0xd4411c823b002e 0x35f42a2852b03ba 0x10bc21585cf00b6) (w 0x45c02b85110a62 0x10401682df0b92 0x172c04485c5001e 0x16e139857c80af)) (q (w 0x19c208bc80309dd 0xa7a01ec135007a 0x25ea118c08b05b2 0x29c60d428f851e) (w 0xb6601383f08533 0x2a2a10ec21d0535 0x14da193cae90cde 0x1fba1cac1d50392))) (q (q (w 0xf24422447184ca 0x211c0a884c107fa 0x2ac23b87b510aa 0x6bc4208c891272) (w 0x187a298c0950192 0x3c42885311862 0x1fbc0d784710a0a 0x2094011802717ae)) (q (w 0x2b72298c7ef035e 0x1fbc29882ed05e6 0xb446fb823885e7 0x34940ec81af1096) (w 0x1fbc238850505e6 0x32820ecc7ef135e 0x5842ef88550902 0x34942d2874f108e)))))) (q (q (q (q (q (w 0x395c0ea81d110a2 0x764238884f04be 0x8e411e89af0426 0x34920b0c7ef035e) (w 0x95c640827305a2 0x5840ec87ef04aa 0x1e4a0b0c7ef133a 0x31417d41d581da)) (q (w 0x15641cb81df097a 0x260a062c56f14f6 0x129a0ecc4c5098e 0xbce35889a308ca) (w 0x386a298c5cb0ed9 0x3ae43bd890b1ade 0x173e48f89a68b07 0x137c26e8bdd1865))) (q (q (w 0x199e606800e8c4b 0x3a36dc5830ee1 0x16c400744a98952 0x148e08e85228b63) (w 0x21ea376c1471c61 0x1c0e692899d04e6 0x1d1c3d9816504b9 0x5963b487b50f9a)) (q (w 0x53c3ab8ed51135 0xb9a0a7c845113e 0x33fa12ec0f3060e 0x534735470f8632) (w 0xed45de8e40829b 0x1b6c4b587c48e2b 0x1e8c735815d029a 0x23244e688c30e2a)))) (q (q (q (w 0x247c21486e5106a 0x17bc1f688e307e6 0x23141da88b1114a 0x1f14130806c8e2b) (w 0x2d1c08385030b5e 0x30ec4618b1b166a 0x231445788610fc2 0x232437288350696)) (q (w 0x22941da88b10852 0x1c5400683b50bde 0x1c5448f83ec8e2b 0x21d41da88b10f46) (w 0x9ee2c9827a8e47 0x3a395c99b001d 0x9cc007442f885e 0x9d613a800e84e7))) (q (q (w 0x3a2dec5bd001d 0x16ac00745ad8b5a 0x16be2d7800e8b57 0x141227fc4ff001d) (w 0x169400745058b26 0x16a62d4800e8b4b 0x10d22d1c5a3001d 0x10ac00744358b26)) (q (w 0x10b6216800e8857 0x3a21bc593086d 0x16ec007427784ee 0x14262c985088b77) (w 0x140a39dca27001d 0x29a400745038b26 0x1d7e52e800e8e87 0x3a3b3caaf001d))))) (q (q (q (q (w 0x2be40074777949a 0x1e5e2c98b6c8f17 0x3a3ccc8f7001d 0x1dac007472d8e5a) (w 0x1cc6398800e8ed7 0x3a3cfcb7b001d 0x2ebc00747a591ae 0x107e20f800e8f53)) (q (w 0x3a235c46b001d 0x164c5b547cb9376 0x1fbe609800e8f9f 0x3a3fdc5931871) (w 0x164c5eb4803981e 0x219e599800e9097 0x305243dcbf3001d 0x341c007489d8b26))) (q (q (w 0x231e54a800e9177 0x3a46bc925001d 0xd5400748e19772 0x23de603800e86ab) (w 0x3a482cd35001d 0x296400745418a82 0xe461c8800e921f 0x3a48dcd53001d)) (q (w 0x1bac00749259aa2 0x15f62be800e8dd7 0x3a306c60d001d 0x375c007420b8416) (w 0x221e2c98886927f 0x392a4a1ce23001d 0x164c50a49478b26 0x26362c98eae9313)))) (q (q (q (w 0x113a4caca45001d 0x3a24007444f8b26 0x269e2c98edc9337 0x3a00bc017001d) (w 0x2ed40074915922a 0x3de07b800e9357 0x3a4dacc33001d 0x164c13649b9949e)) (q (w 0x1b362c986cc84db 0x3a4ddcc8b001d 0x164c39c49bd9626 0x3362c980cc8e73) (w 0x3a08ec11d001d 0xe3c00741ab8356 0xb36166800e871f 0x2e9a15fc2bf001d))) (q (q (w 0x164c03549c38b26 0xe8e1d1800e80d7 0x2fa322c645001d 0x262c00740bf8b26) (w 0x198e2c986629317 0x3a4eacab5001d 0x23ac00748219042 0x164e2c988aa91d7)) (q (w 0x3a402c805001d 0x159c00748ab971a 0x16e02d800e8acf 0x3a4dfc9bf001d) (w 0xd74007445988b2 0x117e22f800e86bb 0x3a0eec1dd001d 0x124400745eb8bd6)))))))) (q (q (q (q (q (q (w 0x161e2c3800e8923 0x3a2afc55f001d 0x248400744398872 0x1896312800e9243) (w 0xe12007c703001d 0x20b444d889903ca 0x2094531884e8e07 0x23524edc8450f6a)) (q (w 0x22a4456896f060e 0x278624085de93bf 0x35bc4e08a1104bd 0x7e408282fb0636) (w 0x7e417d82fd01b6 0x56c00140db820a 0x27bc054890b02b7 0x242e0a28141028a))) (q (q (w 0x28aa4f1c6011cf9 0x8c59349e59d0e 0x21041d4879293cf 0x170441a49e9909e) (w 0x2114381800c93d7 0x1632381c19b035e 0x1c8209dc58f0276 0x5a42c14721880a)) (q (w 0x27b66408d4b0b07 0x27c600680591015 0x29fa4fcc56d0bc9 0x1e3c24088230b3e) (w 0x207a500c80b102a 0x31ac374868b13e2 0x1db440a815d1046 0x28043c78481092e)))) (q (q (q (w 0x92c510845c82bb 0x18044bf82e5048e 0x1b7c2db8599103e 0x31ac5ca81bf0dd2) (w 0x58c26c864314fe 0x1e3c1828481102e 0x2054411815d1012 0x39c20aece711016)) (q (w 0x52c5ef42e5892e 0xf6a0a5c78f1016 0x52e0a5880b1e0e 0x16ba18ec21b0639) (w 0x10642d543db84c2 0x27c656b8bbe8c87 0x892500c56d0fe5 0x13fc6c44a1583be))) (q (q (w 0x7560ea88449433 0x211a2eac5d51121 0x56e36d815b19ca 0x357c1238dc50d0d) (w 0x299440c8bdc8db7 0x26842774a25885e 0x203c40a814b153e 0x28943d287cb06a6)) (q (w 0x29941a884c3072e 0x10bc3af84bb0e76 0x26d468888190a02 0x1fbc2178a6517ba) (w 0x1cb43f7810b1032 0x1d7c08584ba8ebf 0xf6a3afc42f0fde 0xc345ca82e70b66))))) (q (q (q (q (w 0x42c411814b1012 0x1cdc3c788eb01c2 0x1804261842f177a 0x22ac40a841d0dd2) (w 0x52c240880f1032 0x1ba186c81f0926 0x1be18688ab1032 0x41c1f98ba90f61)) (q (w 0x205450d80e1147e 0x10bc0a58b010a02 0x25445584c30ebe 0x208a186c06f121e) (w 0x15b4317897f15f6 0x1ec43c78569150e 0x41c40289051012 0x130c0a584b51a22))) (q (q (w 0x1bc48780951156 0xee439d43db885e 0x8ec3f543db87b6 0x1c43d88905009e) (w 0x1d7c1ed85010a5e 0xc34407806f0f4a 0xc362e3808880df 0x2221edc2c11395)) (q (w 0x12d640c85c317ba 0x2a3429d81b10a6d 0x52c1fe823d072a 0x2c1c3a48958872b) (w 0x3a40b780611016 0xe541fe83e10296 0xe561eb87eb068a 0x394c074816f184d)))) (q (q (q (w 0x12d40ae8413072a 0x22424b8dfd0fd6 0x207c40a83e10b86 0x2c1c29b43958902) (w 0x3a2209ca7d00c6 0xec2eb841302de 0xe5464f83e1068a 0x125c3f584b502ba)) (q (w 0x5be6fe85c30112 0x12d41a5881912a1 0xe562e180891bfa 0x5be1ca816f101d) (w 0xff440e859f1451 0x207c20e86e3138a 0x27c21cac14b101e 0xe540fd835f01fe))) (q (q (w 0x37f20fdc8231bfa 0x120424e81fb12a2 0xd1440a815d1032 0xb940b784b50696) (w 0xbac10381e883f7 0x3be465585a105ce 0x25742fb864f1556 0x1ba436e80970c02)) (q (w 0x207c1fe841d150a 0x1f444a8880f0096 0xd2c40c814b101a 0x125c3b68dfd01e6) (w 0x1ec40fd88091ce2 0x120440a84b50452 0x2af404341e982de 0x52c56c42e587e6)))))) (q (q (q (w 0x16644fc83de86bf 0x205c40e8205075a 0xe4c1cb8ece840b 0x15342b7850510a6) (w 0x9443a5803b040a 0x202c5cc8307049e 0x1db4114882306be 0x18040ae84df092e)) (q (w 0x1a2c40f86df12fe 0x39c417284f10dd2 0x12040a584b502de 0x7a44098dfd102a) (w 0x2c420b7c1fb1012 0x20640b783cd0202 0x204c25a815d068a 0x6620aec07103d2))) (w 0x144c575416f839e 0x2eec3d341cf8692 0x14440e741e99072 0x39f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1277980),(2,5829734127279257632800),(5,12148154512),(6,1425454),(7,571983915489844507729067917342),(8,37887237359087562859652910133361606792),(11,995415378846400626),(13,792728652911673489),(21,129205167079583),(22,15435522103),(25,87421510426769),(28,69521278372114502424944672),(30,7890565457472423925014783756255249),(31,279803768576604373966018437152),(32,977368534273679392),(41,23576488659887274332389382),(43,788217349924118560),(44,96718677764131256539545629),(45,8338910223695510675570),(52,7674638255069211009160),(53,119861331779699),(54,2535548817783202240660741470543901),(55,986406528108871734),(56,12215115830),(59,48934106431513),(60,12765709902292852555850),(62,127242468005662085500534803),(63,703177750965524787600633831443),(65,126454307119132),(66,309519165923793816569373777949),(67,927841585306673206),(68,1753174),(73,534854176828936409132123234440),(79,963870386419859479),(82,71633024136651145304473632),(93,25942769225122153660669548427196984680334556897306),(94,307042076882487431396084695084),(95,1040449725315465331),(96,19647221536763092773609498),(97,102816619552880),(98,7708211984171665776226566818062434),(100,1040455772025577647),(102,15435980896),(103,309512515282083773737479692314),(106,941364485729689761),(107,7969808679346279465096),(109,12550791327),(113,106692315775975040398090319),(115,8043618172539943247899),(116,927841589400092719),(117,129207784546474),(123,68915708536074926610923634),(134,544759510679549847462653173908),(135,1292583126337929242),(136,1558330689396105298),(137,963884131993116827),(138,113259361861663),(139,34155991763780352531103776),(140,126456320933946),(142,102816619053134),(143,69521389070625237620080840),(144,129207784399018),(147,981897974974750798),(150,4462655056206179555914122150412428),(152,129207784415402),(156,968361341395083409),(157,7464206541237453734074509424951330),(163,927827290380312637),(164,86871888756769),(165,12214255649),(166,309519165923789306921090277405),(167,539798078008893633720239210576),(168,10604445729),(169,711654513232322591),(170,127008962429102),(171,114363102503057),(173,10470228001),(174,119309226369078),(175,10470162465),(176,127005874454574),(178,56220880467833864220966942),(179,86441553675610017862246425),(183,1049464069583921324),(192,247607957310063223078939590662),(193,106390084321065885076029457),(197,14905419600110310195234),(206,15772016689),(209,255045873673483133110347685906),(210,10846928735012546469894),(211,120410483581068),(213,571996912733853104283539791986),(222,129207784661199),(224,981886980864598043),(226,411078048925822023393198867443441444667426),(227,14698537161),(231,127008962691278),(233,7674629255567074533516),(234,981870484969185307),(235,1062978719843836079),(236,117269494288334069109948482),(237,15637545097),(238,69823436044572410126418022),(243,1342104577880981547),(244,460560846853634004508767567904),(245,747805852612901954708832616486),(248,129204361732241),(250,129208053096635),(256,86446239720617418101612566),(257,932341340938920081),(260,19647258430245742634549270),(261,1058472919582457970),(262,64475265903537215234865257122017591328),(263,539796869009287016404792639519),(264,8523413693231168676015),(267,13893214406),(268,1058470170803470504),(270,16617317561419301641822435184342130694),(272,37781108803955435071840278),(274,93466072195121),(278,96722588789153246367678496),(280,9002857884217955819673),(282,995399432169300122),(297,2271877479334687806636249575604240),(300,12148154542),(301,11879694480),(302,94905288935630121780789279),(306,129208119910575),(308,3691708065215589379378009461702673),(310,6863013051470286495859),(311,11289920815357093109778),(312,13577857542692421632047),(313,100617462112370),(314,102816485367922),(315,102816619585650),(317,6936818044912748806259),(318,31738066224965565326655522),(319,8523364152535823220838),(323,123615100291544634567647238),(325,309520072249192106574746091552),(326,63140865383266934065693321275441217602),(327,8523229028602338467990),(328,2398346975798534291481),(329,68916852234211894783967389),(330,13577312604387052888081),(332,8523224525002308313241),(333,123314123386405014953541657),(338,130868618297737561342558240),(340,37781330205429361757511722),(343,8117414155484147163281),(351,842273745968218226),(358,1032495794575179479080858001434),(364,13893157035),(368,129206509478033),(369,708172432527603088907829780506),(375,97318390079534),(376,1026937277166174353),(377,12359732910584870133834),(378,940872213031940002235445379123),(390,1753191),(392,15637995687),(398,103916332548273),(400,284361177655804617240852458975203837999482091549876258),(401,7362824205291480153206371719323709),(402,1445724207648178236),(403,2535541388329872973888874172645402),(404,11806425149670160793647),(415,12987070831177367224352),(416,1040432130981044275),(417,128657223237738),(422,15771983918),(423,102816686727334),(426,115461271756914),(428,309514329630174497402702397472),(429,2028456387322359838346025126608914),(430,571996610391591634844800704626),(432,12027736550504451858438),(442,106390084321065885076414496),(443,85769423691809),(447,8523422703179605336209),(448,4178532942866659605908065830264864),(450,11142342363015744405542),(451,126458199785502),(455,574472792812410354584949932146),(456,1049459124130234482),(457,127008761389254),(460,57491443542417847953778846112267059206),(461,792720405232156705),(464,896368328807712184897381187660),(465,70730241089731879131857010),(466,555396320233986056471815510634630555992130),(468,37782879876059936313393181),(477,1053962173599563979),(479,1630361895557537869),(484,309514329630138465305336471574),(485,15200626076826045120544),(488,113259362254895),(493,11806749441829015871520),(494,9664077871),(500,1049465170907709608),(501,12987016787981905428497),(511,15436529760),(512,13577312604387119996975),(522,12987016787981905813536),(525,1026941125456650394),(526,12987016787981637378080),(527,9003029041347177382002),(529,12765583798203610259485),(531,12470512451469814947858),(533,118211795902578),(534,120410819158130),(535,120410953375858),(537,111225787599529899735916561),(538,119860996235379),(539,119861130453107),(540,8338910223695779127410),(541,34458075608697675058839570),(542,15435751488),(543,896306371543924372040243961903),(544,1059731987518848873124778450970),(547,309519165923712737481087778833),(549,123314123386405015691821122),(550,102816082534461),(551,8486484176836486152307),(556,8671010171516301705330),(558,32040223802814887383883816),(559,73753035258635561605455986),(560,73752592536779443454320793),(565,69520134538887693346340978),(566,7018003432872599576237763172302874),(568,1058472918306521134),(570,86745039536134485736423450),(582,123314603015258981840576578),(584,968391028141899890),(586,1026940026482163865),(594,37783211921949166198521888),(596,1032479775902164654429017956383),(598,12986944724889504055321),(607,986403780672307293),(619,11806681881237535555616),(621,2028478672963555933725056765018140),(625,1035927979517403167),(626,12987016787981636993041),(628,14698545359),(629,10671595670),(633,11812429870),(635,127008761045161),(636,20771479611373918284407259527203119136),(637,194621209362531),(638,282280554095039643588122443794),(639,129208120270962),(640,15705358563),(641,15436898419),(642,15705333875),(644,129757607059571),(654,571966081251154743316013768764),(657,102816618963022),(662,8597223188624259342489),(664,100065759387672),(666,1558361475654434842),(672,8670816494190054449266),(673,1621353597059530792),(676,1035896640617816155),(677,8523418198480667705551),(679,15827815375332908326944),(680,279807093454649707523289243680),(683,711654506991312913),(687,986406529652744306),(688,129207784661167),(689,129207784562863),(691,40543766306322926686809543506871648285),(698,1053929182612791326),(701,11806681881237535522848),(702,1017933376915914866),(703,127008761110697),(704,15906717900),(705,83569393803297),(706,15906472108),(707,1035946126091075698),(708,7708172341677700124820318760296474),(709,15237960914989107077151),(713,126458467868762),(717,120409074057391),(721,134705409843314),(722,134705409581170),(723,134704335896755),(724,124808731189362),(725,134155586912370),(726,134155586650226),(727,134154512908402),(728,124258908258418),(732,1067478470241149130),(733,16443416690),(734,16443154546),(735,1058471271926030543),(742,1751962934055714870),(743,8412683688093565943953),(746,981870487116668955),(752,1932159145617358880),(757,1058466321506164850),(758,1751936541212688390),(759,126458200187082),(760,1769950939722170374),(761,113256207884352),(762,14315123789751604543522),(763,1823994135250616326),(764,1842008533760098310),(765,15089887040847405711394),(766,3023169),(767,3514655),(768,3547451),(769,66497783087353573571510412),(770,129205234262175),(771,91267048939569),(772,8486475169637500330190),(774,1032495794575179479632694444058),(775,111225787599529898595065903),(776,856711332602670283501880361034),(777,121509928083611),(778,1661881594988331040),(779,279803768724232379098615513114),(780,118477903405421912725274630),(781,11806564761258542170144),(782,4746623645329916832304107180384288),(783,14362239040),(784,8486484176285388226592),(785,309519165923766794971609792538),(786,69823878793458374996631666),(787,3416349),(788,3514653),(789,3547421),(790,118211594100886),(794,12550668447),(795,3547423),(796,1026940025743589527),(797,240186664709775268365698596889),(798,14499591248083033849922),(799,106393515591103980252037152),(800,1765473732937826358),(801,134155586125907),(802,7969961830872681537650),(803,1657453312712900655),(805,117657945636953),(806,1441204661343617056),(808,3350827),(809,19647258394225192691089440),(811,11409866798),(812,3481903),(814,3547439),(815,13893156939),(816,2170465435547780508135207559380998),(817,134704805863539),(819,1017933926738837618),(820,3383607),(821,96720928442581621129281584),(822,66497783078335928956305556),(823,2842945),(824,117570471193471488694116358),(827,3121467),(828,1441237650182111264),(829,102815948218414),(830,3350845),(831,264946977058590268120166260767),(834,8321900591),(837,3547457),(838,3187015),(839,113254932553775),(840,65894058065304357106352144),(841,14647165200672710262850),(842,1837531326975754294),(843,14942313105852063088706),(844,15052993570294320398402),(845,3219811),(846,539798078008857579082884579358),(847,104576031409769848825667615),(848,12550627421),(849,3219787),(850,14020628946655025913948),(851,123315045737123898500644930),(853,11585118278274758623261),(854,3732416480631746550397719739105311),(855,128108541386920),(857,3481935),(858,3514703),(861,282280555275775397087943393298),(862,15772024878),(864,3383639),(865,3449175),(866,119857371389982),(868,12986944727088460570656),(869,247614909629780805311978291224),(870,70125667499463421895819379),(871,4685689757393953241241532473016346),(872,126456052187152),(874,3514715),(876,1044962122311065775),(877,34156139369243294849949728),(880,11812552750),(882,120410617757883),(883,37783211994004011390222362),(885,124257096343666),(886,114856586867443558987186241),(889,3383655),(890,109412682432649),(893,1589806406348177440),(894,1053962167894270027),(895,8117414156033902870561),(897,747786514412194790885234630746),(900,96718677547955176427749399),(901,37781330205429360616488985),(902,86871082672158),(903,8375673092609590755485),(906,569518614619144127645485342746),(907,32342381650910976496230442),(910,111229809408576032768532528),(911,35365286459720864111280180),(912,18777373921608059924054163248659177506),(913,69521315004386725637767194),(914,34156139261156903793066016),(915,29319845736439718850330655),(916,85770296361021),(917,1062978720179241074),(918,124259646742642),(919,12765583798204147130397),(920,1058472920455127154),(921,123617277192009961460531234),(923,1026942225639629000),(924,8117553798412234236019),(925,986406529451376754),(928,15839617250),(929,1017928977057505394),(938,1288112508703596570),(941,810742502202146832),(945,15369224225),(947,1058448729051447410),(949,124259244089458),(955,842273746773524594),(962,13825605713),(965,115461003321458),(966,127008761307337),(971,8043753311868605218931),(972,1058473471284658290),(975,1062978720179503218),(978,986407080079966322),(980,777500097263769101223275757627),(983,37782473903561930608689177),(999,981902930159935603),(1005,121509928059024),(1009,15436529776),(1011,102265050898493),(1014,113812742340767),(1015,8338914727845095194738),(1017,37782916774043986778521632),(1018,14942159963120948469778),(1019,1026941125456887965),(1020,95665095450673),(1021,8486340044054076768371),(1022,12987192428367373336655),(1023,34156139369260888915304480),(1024,1026919682966675601),(1025,1017933926738862194),(1026,1058466323385000050),(1027,837722862441324602),(1032,13578424996245335941165),(1040,1058466873409724530),(1045,7896044216647773003834),(1053,8276094665860160089353458796740640),(1061,837770147146154099),(1075,1058472919716937842),(1085,124257364779122),(1087,126458468679770),(1088,11677589535),(1089,896325414855913103338613989455),(1091,15436791923),(1092,1035913683047817277),(1094,37782916774041237999403034),(1102,842273197621723251),(1109,120960977657970),(1117,1099002568590942322),(1118,927827290380279867),(1123,1099002566443196530),(1126,8043618185727237677083),(1128,711654510548230177),(1130,34156139261156903793131568),(1131,846779546565165170),(1132,390660774542806199975480254115423709274138),(1133,95667176218673),(1134,12322934001327489499206),(1135,125359158403281),(1136,842274297670320242),(1137,13893189833),(1138,1035914785378320431),(1139,3383583),(1140,309512515282083774287235506198),(1141,8154429267762761384050),(1142,100616052662425),(1143,10551947470165694996502),(1144,113813212446865),(1145,118209782366361),(1146,837722313356206107),(1147,1017928976990388338),(1148,3383599),(1149,12986944725439260139551),(1150,8486484160886587252763),(1151,2892063),(1152,3383611),(1153,106696226800973937059004448),(1154,120410953048178),(1155,711647912471961630),(1156,37782879758955350617096239),(1157,118208170827809),(1158,240188176272882659873069162527),(1159,986407080079573106),(1160,968389932254576791),(1161,1059731987518848873676346228762),(1162,990912328974811250),(1163,1040456872678252694),(1164,1026940026482221263),(1165,986406529921523826),(1166,37783211921946417352228890),(1167,1026937277300465809),(1168,8671010163818981802098),(1169,12765556771658043711519),(1170,8412701704137785655410),(1171,11806425149669892284448),(1172,981870488190722141),(1173,85769423659067),(1174,117661637238967),(1175,103916131229862),(1176,8412670174545569169553),(1177,14698537158),(1178,10604380193),(1179,1445706064028385354),(1180,118209782210714),(1181,569508637291333108608163766304),(1182,118211393167510),(1183,968374537346556018),(1184,1585346239577718816),(1185,1058472919582482546),(1186,309514328670813196232205615135),(1187,126457662562382),(1188,3121505),(1189,118208238706841),(1190,981897974974726225),(1191,856725237389422652494229135419),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1196,279805884528870633537433624608),(1197,3121473),(1198,3383643),(1199,2892123),(1200,2842939),(1201,3416379),(1202,2580767),(1203,109412398870107956041179215),(1204,29319845686888028321480733),(1205,118208171548817),(1206,1040449725382910154),(1207,15704367200),(1208,3023135),(1209,14362787904),(1210,117659959279646),(1211,11812593837),(1212,14362787964),(1213,1040432131183337622),(1214,2892119),(1215,3416445),(1216,129758144364751),(1217,14315123807345938333762),(1218,98967590600828),(1219,120960977592479),(1220,6863017558368448749683),(1221,15369388146),(1222,15435980864),(1223,12617998514),(1224,1589806406616612896),(1225,12550660246),(1226,8486344547653704138866),(1227,12214599767),(1228,126458468417626),(1229,986406527706718322),(1230,127005875372207),(1231,3383631),(1233,3416411),(1234,127008023118031),(1235,986405980031377523),(1236,14832607381),(1237,103366643867762),(1238,1044962120432017583),(1239,127005875364010),(1240,127007217606831),(1241,7896143326083057901743),(1242,571997215002210520882378014834),(1243,8486340029205837258813),(1244,842273747041992818),(1245,1058473471284396146),(1246,846779546565034098),(1247,986406526565662834),(1248,12550799535),(1249,842273197286178931),(1250,3481969),(1251,4612172457219889520669),(1252,14631010397),(1253,11806479192865622130720),(1254,15772278959),(1255,14295900304),(1256,3383659),(1257,579410950266148948882554740762),(1258,124259109847154),(1259,792727553399988360),(1260,34156139382775536758947882),(1261,777497074875284440977139712047),(1262,2974017),(1263,70725702582641667231645744),(1264,134155989352537),(1265,1950152650922614810),(1266,1040449725315547311),(1267,990895283591422100),(1268,579418203821215273038163435562),(1269,126456320385082),(1270,810742502202212385),(1271,10738720925),(1273,37783101309053563100954672),(1274,129206173704365),(1275,11585037196439035723823),(1277,52174511276858908223245567086349860904),(1278,15772278982),(1279,15772434587),(1280,71633466912552109795049504),(1281,282280555164973319511150526504),(1282,129205167063215),(1283,86871083057199),(1284,3481963),(1285,32644945066126123295170586),(1286,27808651491859996669722653),(1287,12685009069),(1288,11745444009),(1289,11745411227),(1290,62126769446955),(1291,3416427),(1292,1058472918575865970),(1294,95667175825457),(1295,79169199677487),(1296,14020088508102268911676),(1297,972895730905194646),(1300,13577366650333239574576),(1301,127008023109834),(1303,702630265642000443),(1304,8412710711340798935190),(1305,8412710711340798976150),(1306,11812593819),(1308,113259361861679),(1309,837728358858350635),(1310,34156139337730741036646417),(1311,13960339611),(1312,15772016806),(1315,1035928531555958934),(1317,14698152095),(1320,119311374598343),(1321,29319845722916825407553568),(1322,13893157019),(1323,3023201),(1325,309519165813032273038830600224),(1330,120410617782426),(1333,124807925784691),(1334,27808651491856696322809878),(1335,127007620407462),(1336,1292566082363932698),(1337,14765744338),(1338,11806479192865420607517),(1339,986391685037965471),(1340,73752592532275843088703636),(1341,13356005721448725102666),(1343,4612122915974116933661),(1346,29319698112917294823981078),(1347,10551803340134145040406),(1348,1040449725517127830),(1349,12765709902292852490266),(1350,34155991763778153507848224),(1351,29319845736440270149648410),(1353,120410416455825),(1357,13577312604388663763017),(1358,102815075917981),(1360,120407194837137),(1361,6715317473095985897526),(1366,909820593754554513),(1368,126455716888743),(1369,1035946125620305943),(1372,1058448728716075162),(1374,8523382168583667310797),(1375,1562802403186180128),(1376,114859759342597481028821024),(1377,8117288054694580748433),(1381,2974049),(1382,37781330205425513064038426),(1384,10671538203),(1385,10671570977),(1386,14020088509750529499165),(1390,103366643802266),(1391,128108541313191),(1392,111225344855148633803726895),(1393,8486331036855090659496),(1394,856720401243413320762238025787),(1396,11806479192865622065184),(1397,8560329705974331457736),(1398,134155989614649),(1400,15772287183),(1401,13892198475),(1402,309514329630138468605683433504),(1403,3691638735738239548982752413351968),(1405,14020088505352482938909),(1406,10604478497),(1407,15680295474736128606282),(1408,1040450275608510671),(1410,96718234826095207838384153),(1411,109962371203209),(1414,13356465095208189386826),(1415,127005875372078),(1419,86871083286575),(1420,11584825526706189361181),(1421,1058471271456170138),(1422,1044962122311327951),(1424,12766079252987701321810),(1426,309519165923766794971811274812),(1428,4612208486017445355549),(1429,1860037229746470938),(1430,34156139369251542462447686),(1431,32040223946947669793529928),(1432,129207784677578),(1436,103366643802269),(1437,990912328102273183),(1439,122407096840658888262115334),(1440,8412557571358597644445),(1441,13577366650333239771216),(1442,4612203982417885093917),(1444,1049465722005741770),(1445,8412701696994047139994),(1448,15772278865),(1449,29319808829428677921341469),(1452,927828391167139870),(1455,2744641),(1457,11806353092076122865689),(1458,10201727009),(1459,14020088509751939129436),(1460,118761684885575),(1463,1558361475721682970),(1464,62871522110316104501043340),(1465,127008761372873),(1466,15436791990),(1470,1040450275608436886),(1471,972895730301067417),(1473,129207382007967),(1474,129207382007965),(1475,120960977551517),(1476,827043686533867342118183862342),(1480,123616834470152191827386402),(1484,11806208973589042167833),(1486,129207382007995),(1487,122105197422654854925770786),(1489,102816485294234),(1492,29319845686869884500394006),(1494,129205234262173),(1497,13577366650333038387277),(1502,1026942225773822109),(1505,120410953146527),(1507,309514329630138468605683425297),(1508,454634856505781752285016908601761049657410),(1509,87421711761553),(1510,827009236169938983353821290570),(1511,37782916796570231252451357),(1512,119861331804371),(1513,126456052441258),(1514,8560329705972183711912),(1516,65288746528717261354746001),(1517,127008023060630),(1518,125358889951436),(1519,12214255646),(1520,12987070831177098764368),(1521,842272098311438490),(1522,125358889861273),(1526,1589821252104241226),(1527,29319845736440270149992480),(1532,1441255788969852960),(1534,19647258443765338347929626),(1535,19647221500734295821754394),(1536,103915862720668),(1538,1026941125456904346),(1540,100617260572822),(1541,1035946125889749142),(1549,1040432681274695830),(1551,125359024103578),(1555,87971601817750),(1557,2170378777931900061016850704842769),(1558,52780920610863),(1559,15906611372),(1560,1040455773166624934),(1562,8523413693780991590574),(1565,309519165923789295375412863002),(1566,129204025663563),(1567,11031603344631304355874),(1568,113258019545119),(1572,9003047054645235482792),(1573,130305685299354),(1574,1058470169796755610),(1577,1072111691360620170398830813226),(1582,62871743471239490652143663),(1584,86867861692463),(1588,7600896314770914394139),(1589,12987070831177165439005),(1590,119861130215514),(1593,134154445988024),(1594,113260301385775),(1596,837768498281513018),(1597,986391134678106271),(1600,98967590600768),(1603,102816082665626),(1604,1040455773099507878),(1606,102816753819818),(1607,121510666354899),(1608,113259362132049),(1609,119857237205085),(1610,87421577068602),(1612,111234162421339913628229664),(1613,12322906976431257542726),(1614,986391685037899935),(1618,7969961829223346978968),(1619,8670960626968637456412),(1621,12765628834750780792858),(1623,1271288134118283426971757827006145081196797986),(1624,13355929156955920621615),(1625,981871586695684126),(1627,1053925882802675799),(1628,113259362123807),(1631,96768768655403),(1632,15772025007),(1633,1058472916629209118),(1635,118210050842783),(1637,1103511113872875695),(1638,874040981626041832441477595162),(1639,65288783476248604570755208),(1642,8412539555311223431340),(1645,309519165923766780676683456544),(1646,11843372707404541820988),(1647,309519165923789313519502458912),(1649,126458200187051),(1651,11812519982),(1654,1053967119656853683),(1657,129208053055695),(1658,8634098664021563957402),(1661,11745468561),(1662,968375087236792473),(1663,124806650757288),(1664,8412557571359201657000),(1666,14020088509750865256508),(1669,309519165923789306371401580573),(1670,123615100178952994213257234),(1672,129207314825403),(1674,842273747780321437),(1678,15772434607),(1680,127005875363889),(1681,100617059377297),(1682,1040432681274720431),(1683,13960339627),(1685,126454440845342),(1686,126456052301854),(1687,1040418382992457758),(1688,8523364137141049614495),(1689,124806986391724),(1693,981897975645864011),(1694,264946977058585753522872246294),(1701,98967590600800),(1702,1035926881885814886),(1703,113260302041184),(1708,113259362123823),(1709,86871083188271),(1710,113260301647919),(1711,11806425149670160719904),(1713,79173159084063),(1714,702640709861367836),(1715,197919140020263),(1716,101716973568151),(1719,10671595665),(1723,15436529788),(1724,130307832676497),(1726,127006881996969),(1729,122408351372412926619615298),(1730,15772434541),(1731,122407096840666035289055259),(1734,927841589400363055),(1738,79169132552223),(1739,86871082795055),(1740,86868935434287),(1741,129758144454826),(1742,279807093454708262015361998880),(1743,34156139369260889183739936),(1744,91281500151093737711550502),(1745,34155991763780352463994912),(1746,104576695564622343550132250),(1747,981863890114289680),(1749,85769423691837),(1750,279803768724178326555694850080),(1751,981863889644150815),(1752,927827294809350172),(1753,927843788423381039),(1754,837748699420811295),(1755,927843781712404511),(1758,100615380738087),(1759,129357461045743320324898842),(1764,11806618804453869215776),(1766,7674750846159474008204),(1768,584374197137547170308611612812),(1769,66196547657538609962229900),(1770,37782510941182860168790047),(1772,936836693960564872),(1773,6973711525362110013470),(1774,1053955570891857998),(1777,79173159346223),(1778,7859141725703172726934),(1779,1035941176207073311),(1780,33853022344527157685223464),(1781,126455515504777),(1782,1053962166686457949),(1785,981870487184056384),(1786,309520072839559989372977274906),(1787,1026919682966642856),(1788,100066162270238),(1790,15436529779),(1793,128658296430698),(1794,113260301778991),(1795,1053944574902657067),(1796,10551974491763392094230),(1797,129204831371294),(1798,1925349),(1799,86871083286607),(1800,113260302041212),(1803,83570400698401),(1806,126456052252696),(1810,927827291655610446),(1811,963853891463290969),(1813,15436791932),(1815,128656685768782),(1816,14020579451587936239676),(1817,113253993013279),(1819,129206509207722),(1820,995408229000495244),(1822,981886981669904411),(1823,708167595791243854139286085654),(1826,1053944575707963435),(1827,15435980912),(1830,1040450275608486038),(1832,129207784521915),(1837,117658348314654),(1838,128658297241706),(1839,963853890657984601),(1842,1053959970750283865),(1843,15436791920),(1844,126458199769116),(1845,309519165923789306921090285597),(1847,37782326473739374294351901),(1848,1753203),(1849,126458200187035),(1850,968376734893449369),(1853,1035907085977919535),(1855,11585118260681968443421),(1866,824257149844930711),(1868,13614206068893428342816),(1869,6752224488540732620824),(1871,56825306493165181198278796),(1872,711654509541597217),(1873,113260301500449),(1874,1035914782559707169),(1878,824246153520562329),(1881,11584848044703789326362),(1883,968374535870193809),(1885,842260002139545633),(1889,11585361481450796834863),(1891,14698143894),(1893,544757697290793402271590973580),(1894,909829940475830412),(1896,120960977600719),(1897,13577312604388730609711),(1899,777488611213829415970521333810),(1900,990912328639266987),(1901,96218407903275),(1904,126456388042927),(1909,1414215499172503602),(1910,129206173646989),(1911,127005875322926),(1912,103366643785885),(1914,1032512722968162813316231036954),(1915,126457663111246),(1916,12765561280206010277919),(1917,27808651527885493341773846),(1918,15435563063),(1919,15436529728),(1920,128653464518689),(1922,128658296979562),(1925,282280554095039643588122443799),(1928,859185701154617269142688104474),(1929,859185698018648258062359674903),(1930,927843789497942074),(1936,114856586921469712085499963),(1938,1562802403186245712),(1940,27808651527886044909617183),(1941,14832845001),(1942,118208171581593),(1945,119857371365409),(1951,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c16a82d10331 0x1f9c5178854839f 0x13c66387c283f7 0x145428881d7001a) (w 0x6542e08d4c840b 0x206436c81970322 0xb9628985110b8a 0xd260cb82791315)) (q (w 0x1d8c4f6896b0eb5 0x65c0c88c8102d6 0x27821afc8a3032a 0x254c4e584ed0582) (w 0x288439f873d0d16 0x22ec44a84c906be 0x14446a685c7110a 0x22e445185130a2e))) (q (q (w 0x6446408985060e 0x22d44198195032e 0xd221cac2e51c1a 0x144417283950db2) (w 0x35bc3ad43498a26 0x58c0b587630f42 0x22d41a4800d09f2 0x141c41989851c1a)) (q (w 0x65c0c88c8110be 0xd2645c88a3032a 0x2ac16b84970d99 0x249c2fe860e872b) (w 0x145c2ef82c1130a 0x65c0c88c810a26 0x2302209c8b9032a 0x107437189c50c1e)))) (q (q (q (w 0x22d41af84130902 0x2c7443983fd040a 0x170c2e088851162 0x144c28b8511118e) (w 0x64464083491146 0x81645c8195032e 0xd7e264856f1b39 0x20642e481551161)) (q (w 0x1e820aac00d040a 0x147417f83151672 0x2c7444a8873130a 0x172444288b11176) (w 0x22d446388190b96 0x14440aa81d705ca 0x320428a85130a2e 0x228c0ca81970322))) (q (q (w 0x10da0aac3491172 0x6461f0811d134e 0x26cc16b800f139d 0xe1c21b8431068e) (w 0x1634629871a801f 0x14ec2b78307048e 0xb5c2ef87cd0f92 0x34bc3da800d03ca)) (q (w 0x10c421b8453001e 0x6443d9838717a2 0x3c089841a801f 0x2c40aa8387135e) (w 0x2c4499800e832b 0x30140708bfc832f 0x7941da8747048a 0x3a846978195001a))))) (q (q (q (q (w 0x1fdc3c483050f7e 0x396c1c3819706ca 0x6443d987b5001e 0x10b41bf81550162) (w 0x396c0588387001e 0x1b1408b400f82aa 0xacc2ef82250a76 0x1f2451580bf004e)) (q (w 0x17043e289a507e6 0x2ac0a887bf0f6a 0x11cc214842b08a6 0x2fb42774195801e) (w 0x75e0aa82f0832f 0x26e40eb890702c9 0x9c01284350f8e 0x2ac3df83b5076e))) (q (q (w 0xfc40078477032a 0x380a007c00f08ee 0x170441a85bf03ca 0x43a0cac1550a06) (w 0x1d3471f810f81e6 0xed429182058eae 0x10c1cb83e10eba 0x29bc0ee42458832)) (q (w 0x81205fc519017e 0x2fc15a804305fa 0x9141da8027004a 0xfbc49a83970832) (w 0x254007847307e2 0x43e08788ee848b 0x10ac37584e10259 0x1b5c31b82010b82)))) (q (q (q (w 0x5e430842e5926a 0xbc620c84af01ce 0x43c17882e51069 0x53a172c9350832) (w 0x226444b85c1023a 0x53e1f980ab07c2 0x170450786eb0331 0x24d408782e5106a)) (q (w 0x177a172c1550832 0x53c172811d0cc6 0x28443578021042e 0x8ec159850107de) (w 0xed41db8027135e 0x2ac122800d08e6 0x25400783f1072e 0x43c2c9414f87c2))) (q (q (w 0xac404a82fd13d6 0x247c05f842b02a2 0x11cc007841907de 0x53c15983970156) (w 0x5541f88025076a 0x20d2122c3f1004e 0x17041a78897021e 0x11cc20c8095017e)) (q (w 0x2b7c2ef42e58856 0x38f4264882e85e3 0x1c0c09a810f094e 0x1c4432e863712ba) (w 0x43c41c43498e36 0xbf41a482711136 0x26bc58e800d0a76 0x25417282b505e2)))))) (q (q (q (q (q (w 0x114c1f984730832 0x103c0a8842b0a0a 0x2ac00783ef123e 0xed40a78245072e) (w 0xfc40128027076e 0x94092414f82aa 0x2bf41f882458042 0x323c2188455028a)) (q (w 0xad42be42e59266 0x26bc11d850105e3 0x9c1db814f086e 0x1e6c0f28eb28693) (w 0x12bc4228899105a 0x39c31789631346 0x10c102440f8402 0x34207824502e6))) (q (q (w 0x2541cb83b70692 0x3c05882e50832 0x6442188455191e 0x24c20a7c3f1029e) (w 0x24cc0a7420582aa 0x5542598c1e829f 0xd2639188e485cb 0x2c5c5148059109d)) (q (w 0xfcc1ee86791aca 0xd241bf820b1da2 0x239c4e286810b8e 0x3457e81350c66) (w 0x38408980230202 0xf8421682e5097a 0x170c0aa8089076a 0x11dc00780950112)))) (q (q (q (w 0x5cc56142e5829e 0xd2408e82008693 0x103e1f0813501c2 0x234a209c3e10239) (w 0x191c44d88391baa 0xb5c2ef853b04e2 0x28fc006820b07e6 0x104c08980250046)) (q (w 0x9843f382e68837 0x12ac2be8845105a 0xb5c2ef89c90a52 0x104c20d834901ce) (w 0x20ba20dc40f12e2 0x9844ed82e702b2 0x44c294800d0afa 0x177c43382ff01c2))) (q (q (w 0x914086834905ae 0x106420d814515fa 0xd2c044845308aa 0x10c41a3836f0826) (w 0x106e5e88c8f086e 0x984323815913b5 0x14a44d7857d001a 0x177c01188670a76)) (q (w 0x2bf4122834905ae 0x18dc4e2840f028a 0x114c20d86d70da6 0xdbc22a8bd10826) (w 0x10dc218834b068e 0x564428441b991e 0x341388647093b 0x44c433853b07e6))))) (q (q (q (q (w 0xd2416b85df07da 0x103c0a28afd048a 0x19cc33a89c50bfe 0xd2c6478bd10836) (w 0xdbc21b845308aa 0x2fe2138c431068e 0x6bc11c89e7047a 0x8040068161135e)) (q (w 0x19d42ff84131c7e 0x80649a89010d02 0x276c207ca1d0659 0x89c47382ff0d02) (w 0x9842c08e3f006a 0x3412d81770332 0x37c02d857d15e2 0x14a42a389b31a4e))) (q (q (w 0xb5c2ef89cf03b6 0x9c410089350826 0xd2c22a845306de 0x323c2188437068e) (w 0x3c04a82e517a2 0x5540a784770162 0x7ec3f38824801f 0x53e00780b4806b)) (q (w 0x76e3ac8da709dd 0x7ee2778efb105d 0x2052100c5c51045 0x171440942278b8a) (w 0x9c62e2814a84b7 0xb960a7847713f9 0x37f21b7c911029d 0xed41b744139862)))) (q (q (q (w 0x106e0078d2c86df 0x16a449a82fd0d39 0x9c012838d163a 0x14643df8a2b04fe) (w 0x554215891f07e6 0x106c23b83ef06de 0x106e0078df9029e 0x12ce44f810f1079)) (q (w 0x1714409810f1011 0x227461a81b6896b 0x6dc57e84b4836f 0xfc41cb80250692) (w 0x25405783ef139e 0x141420d800f0832 0x1e5c228845505ca 0xdbc0a7847308ee))) (q (q (w 0x5141228afc836f 0x14140db8412896b 0x6de172814f001e 0x104e77084e30019) (w 0xe3458e85a905f9 0x14641f881dd004e 0x75c2098a5507de 0x6dc215841b08e6)) (q (w 0x75e007814f08ee 0x7ec36e895d1641 0x93418485f483f7 0x28a4510803d0386) (w 0x18dc4e2897f1686 0x1ba437186df1c7a 0x20b444d84ef1752 0x224c44c88910eae))))))) (q (q (q (q (q (q (w 0x247c0fd885b0fba 0x10ac20c83ef07e6 0x111c422403d82aa 0xfbc48f889f1b4e) (w 0x2264448882d1136 0x6dc0eb803d0856 0x11dc172836f0836 0x70e0aa8095029e)) (q (w 0x20f20fdc65f021d 0x70c0fd882f0992 0x6dc0eb803d0832 0x11dc172836f0836) (w 0x35da0e1c095029e 0x266401688150992 0x70c1f989a50232 0x106c0db81d7007a))) (q (q (w 0x53c23b82e506de 0xd4201ec095001e 0x8141d580211b9a 0x4620e1c155123e) (w 0x70c49a41d7805a 0x3c057803d028a 0x53c0db842b08ee 0xf62e58070801f)) (q (w 0x10da0a7c5c500e1 0x11dc3f641b7930e 0x3c056808883f7 0x8e40d78ce2840b) (w 0x307c2184237846e 0x3544d9424d82aa 0x8dc12683470696 0x3c0568113027e)))) (q (q (q (w 0xad429785ac846f 0x254c31f864685cb 0xdbe3438689138a 0x30b432581e91135) (w 0x18720f4c32d1abe 0xdbc0f4877100ee 0x14cc2d6853b04c2 0x1de01a815b07e6)) (q (w 0x21444128e6b10a9 0x277a1b7c847109e 0x254c31f882f185a 0xb041b781e90d12) (w 0xb9403b8529071e 0x10641f885ef006a 0x6441f9800d040a 0x29c0ad8453015a))) (q (q (w 0xc48f842d046e 0x1de0aa800f1ade 0x254c253863f1121 0x7a4340868912ba) (w 0xfcc01a89c906de 0xc03b839702b6 0x64400682050832 0x3c0538d6f015a)) (q (w 0x55448f842d046e 0xb961b7879280ef 0x114405681b700ed 0x1de0aa800f123e) (w 0xedc679843710cd 0x103405680771636 0x211203bc155001e 0x1a2c4ae81e90956))))) (q (q (q (q (w 0x6de0ad86e90dba 0x229c61681e517f9 0x6dc31f8847192a 0x10dc10580351392) (w 0x41c73980250046 0x35bc0ad807701c2 0x3410280a70832 0x2b40c883f3046e)) (q (w 0x41c1264077801e 0x2b403b89cf0862 0x25f42374077801e 0x13e43b841b789e2) (w 0x20ac3b9877d0f0e 0x7a632584871cca 0x4ac1ee8bf91281 0x1b7427689c91796))) (q (q (w 0x11bc36386c10d16 0x8422a814503d2 0xd4c2188c8f027e 0xfbc2748a3f07da) (w 0x8140538419012a 0x2bc40568191001a 0x7a611b800f00ee 0x22b42ad89dd15d1)) (q (w 0x4fc1cb814512de 0x211c1238a3f07da 0x64441781e51152 0x229c11b800d015a) (w 0x3c03b8af103d2 0x6461a981b680ef 0x2dca0f4c077132d 0x22941a888ad161a)))) (q (q (q (w 0x27442e285c90856 0x22a40aa857b0d02 0xedc1d58027114e 0x1dec16381e90112) (w 0xe5c03b8815108e 0x8162e5808883d3 0xe344f280d5027d 0x31ca06acb1d186a)) (q (w 0x31ca0d8c1b10396 0x2794508800b05ba 0x10ac0ee85cf0362 0x2fc06a85050b46) (w 0x2fe0aa8519134a 0x3565148a570305 0x247c36888db1aee 0x2f4c1f7815507e6))) (q (q (w 0x26643f18dfd0856 0xeac01380bf1e0a 0x11dc1da83b7004a 0x7a403b800f08e6) (w 0x22205fc0770166 0x2a403b803d807a 0xf205fc00f017e 0xfc403b800f08ee)) (q (w 0x7ec059403d817e 0x3c01e814500ee 0x2cc05482048167 0x1dc01e814b001e) (w 0xf60a28a4a801f 0x35dc03bc40901a9 0x1f8c78289990da2 0x3c23c40b387fe)))))) (q (q (q (q (q (w 0x20241e48822817f 0x1ec40a588151026 0x60e00f8eec81ab 0x4a20d8c435002d) (w 0x6c201bc0371c72 0xd420e5c34b09be 0x55424a41dd82aa 0x7ee0aa8a3283d3)) (q (w 0x2f720ccc1550331 0x55446f423782aa 0xd460aa8bbc849b 0x245a1c6c15517c9) (w 0x554602438f82aa 0x106e0aa89188827 0x340221bc1550e6d 0x554518445382aa))) (q (q (w 0x12560aa892488e7 0x3da26fc1551695 0x5544da40f782aa 0x460aa801089d3) (w 0x37da149c1550525 0x55448f450782aa 0x144e0aa8b408a23 0x18e228ac15519a9)) (q (w 0x5542dc451782aa 0xdfe0aa837e8a47 0x1162299c1551635 0x554312445982aa) (w 0x16060aa88008af7 0x5ba2cfc1550b9d 0x22c091415582aa 0x1a64399832a82df)))) (q (q (q (w 0x90439a86810642 0x1ed4386832c8483 0x2c040078e4c8643 0x16e602787b68b43) (w 0x21622dfc2370b41 0x13c42b45cf8b96 0xcd419989228baf 0xcd419980788bfb)) (q (w 0x18462e4886080f3 0x7ee0fd80951751 0x17f42578ad10f6d 0x217230ec3350666) (w 0x189641f87b702b2 0x4ea31cc1450c6a 0xcb419781e1061e 0x274434582a50e22))) (q (q (w 0xccc53d856f0e0e 0x219412387d7066e 0x20fc31c88690b92 0x7740ff80ea8277) (w 0x172c42c87310ed6 0x1714308886309fe 0x6f209dc7f10276 0x2424434461189fe)) (q (w 0x1fc4123813b104e 0x77c075463990ca 0x21a43b582a903ba 0x18e4431873109fe) (w 0x75c2e2883f048e 0x209c3f888650542 0x8da09dc5cf0276 0x85e2d08369042e))))) (q (q (q (q (w 0xe4a154c4ff1869 0x218c2d0836909fe 0x282446e8a7b10ae 0x21a403c86d30d66) (w 0x219419b83330662 0x21842e588590b8a 0x28643f743938b92 0x2a4c11b45cf89fe)) (q (w 0x10cc42b87510b42 0x274435a871111ba 0x173c4318a7b0e0a 0xe4c42d8869107e) (w 0xa8419b83330662 0x172c42c85c510ca 0x217409d85c910c2 0x50474d813e8277))) (q (q (w 0x5140b181690c4a 0x29ec383868b045a 0x20fc19b8333060e 0x21a4432813b101a) (w 0x474413861110c6 0x217409d880d10ae 0xe4e42c85c710c2 0xcdc2e7ca7b10d1)) (q (w 0x217446e86b1142e 0x2752308c3310666 0xee410c4639885a 0x13fc2bf86eb0c7f) (w 0xe4c30888630c9f 0x203442c85c710c2 0x18fa1c9c8650276 0x10bc3c584ff0afe)))) (q (q (q (w 0x18fe09d880d0c23 0x1edc4138e090f29 0x25405685eb100a 0x2034217885d1816) (w 0x173c43145eb8276 0xe4c19b85eb0b9f 0x285c35b863707c2 0xccc42e88dd0d62)) (q (w 0x173a2f5c33110ca 0xe4c19b85eb0c7e 0x217446e86b1142e 0x17ae19888650666) (w 0x69c26183f303f5 0x7408087b715fa 0x29cc39d80e1020e 0x10bc2f58857076a))) (q (q (w 0x65a0fdc85d0726 0x3c920cbc3350666 0x18ea03cc0790992 0xcc442e83fd0b06) (w 0x1dcc432883f0666 0xbfc07089bc8727 0x160c26481968bd7 0x47442e886907fa)) (q (w 0x7ec42d883f11e6 0x4ec406827710ca 0x13241798078832f 0x217443488dd07fa) (w 0x216c1998331023a 0x4ec406886503f6 0x158a03cc19710b2 0x7bc0cc419789fe)))))))) (q (q (q (q (q (q (q (w 0x20342bf86eb135e 0x5544f042f38276 0x25413985a508de 0x1c0460d8d250d86) (w 0x77c0f7855d1a66 0xcdc1998331135e 0x20342e38861066a 0x65c43182f30276)) (q (w 0x65e42c85c710c2 0x42c6856f10d1 0x274432e8711045e 0xccc0f2855d0e0e) (w 0xcf419c833b066e 0x20fc1238079104e 0x862179c8650276 0x13fc375857f076e))) (q (q (w 0x1fc417988630673 0x21642e38861032e 0x65e42b813b101a 0x21743a88bc710d1) (w 0x20fc1f683f30a22 0x1e441381fb10b6 0x25408742f390ae 0x191423d87b70c4a)) (q (w 0xcd4199842b091e 0x1e4413813b101a 0xbca19dc1fb10b6 0x65c19d8857076e) (w 0x38449c87b685e7 0x1c1436a84af0bfa 0xbcc43181e50aba 0x209c19a83370666)))) (q (q (q (w 0x65c0fd885b00f2 0x1e52179c13b101a 0x3840a286d50882 0x24e40a0861d09d6) (w 0x1e4413883f015a 0x20340cb81fb10b6 0xccc2e741978276 0x28244e68865066e)) (q (w 0x65c3db85fd0da6 0x7ec42d8079104e 0x65e17987f110ae 0x1b4c35988dd10b9) (w 0x216c19983310bfa 0x65c03c882703f6 0x3ab41c942f390ca 0x3843ca893910b2))) (q (q (w 0x1ac44d184af0e5e 0xccc198885d11ba 0x216c03c8827066a 0x1edc432819703f6) (w 0x1e609d880d05e6 0x20340cbc0f91271 0x170c42c41fb8276 0x7ee03c81fb05e7)) (q (w 0x203219dc5c300f1 0x8b219ec13b198e 0xc1443288dd16be 0xcc442b833d104e) (w 0x218419d88590666 0x7ec3ca81630b82 0x217409d880d107e 0x1704430838f00f2))))) (q (q (q (q (w 0xcec42c80ad00f2 0x21820fdc13b101a 0xc1458c433d8b82 0xcf619e8078860b) (w 0x43c04a838f05e5 0x56403c83350666 0x217441f81fb0f6e 0x28ac42c4393867a)) (q (w 0xecc19e80790b86 0x175c413839310b6 0x16e21c9c1fb0f6e 0x9344b6444183f6) (w 0x203425e892d0b42 0x215c08583b30276 0x9361c9833d0882 0x12045f784c910d1))) (q (q (w 0x56419a83330b42 0x217441f81fb0f6e 0x215c179885b067a 0x93603c824d0882) (w 0x14ec1f9895910c9 0xda458e848107de 0x56419d88590b42 0x217441f81fb0f6e)) (q (w 0x1e41268505067a 0x7ee0fd87b70bae 0x1c442ae8edb0b21 0xff4358899f142e) (w 0xda4432885711ba 0xccc19885c310b2 0x3240d7885d066e 0x153428286d90a76)))) (q (q (q (w 0x1fc409d880d00f2 0x203203cc33d03f6 0x7ec3f8813b04ca 0x1e603c8863067a) (w 0x343209dc4e714e5 0x3da0fdc079012e 0x35bc51c424d8e1e 0x7944f4885485e7)) (q (w 0x772198c3e10a9a 0x381400643338852 0x13842288472866b 0xcee5388134866f) (w 0x1ca219ec5471375 0xe4e17f88ad1672 0xfaa1d9c9070d39 0x2df20b5c16b0df6))) (q (q (w 0x11ea214c1dd08b2 0x116421484418856 0x15fc37581988853 0x50c62e445189fe) (w 0x66419e81c9039a 0x38120e4c4ff13fe 0x2bf401a8c750db6 0x16b429d81430c06)) (q (w 0x7240c785bd17aa 0x342b683d508a2 0x7fc1c788eb0aca 0x7c1d881fd03ee) (w 0x13fc21480eb13fe 0x234c07d80048393 0x172c40f89bd1b56 0x20e417f888b0b86)))))) (q (q (q (q (q (w 0x1e46c38134839b 0xd6e03c835a867b 0x1e9a214c51115e1 0x125c2d044519ade) (w 0x13fc0128c4c88b3 0x482237c1ff0416 0x8a4523412183fe 0x160e46888508acb)) (q (w 0xcb419581bf13f5 0x8822dcc68b0c02 0x8863e487a70b06 0xc1670489650609) (w 0x272a2c1c5cb103d 0x1c2a2e7c4c912ae 0x37522ebc8390382 0x1e433045fd82b2))) (q (q (w 0x17de03c85f68c07 0x1a4a2fcc0790bf1 0x1e434b461d80f2 0x18ee03c89828c4b) (w 0x18f231fc0790d31 0x1e42f6463d80f2 0x17c603c85f08bdb 0x1c7a146c0790519)) (q (w 0x1e45e4464580f2 0x136e03c84da8cbf 0xa1a330c079167d 0x1e40d1428780f2) (w 0x198e03c8cae8347 0x1a9a33cc0791b05 0x1e427c469380f2 0x1b603c806c89f3)))) (q (q (q (w 0x1fd21d2c0790749 0x1e40c0469780f2 0x19c603c86708303 0xa6a05ec0790179) (w 0x1e4365429b80f2 0x112e03c844a8d33 0x14a246c0790919 0x1e4390405380f2)) (q (w 0x2ee03c80ba8d3b 0x2362353c0791075 0x1e40ec46af80f2 0x87603c821c83b3) (w 0x6aa03cc0790481 0xbe417e834f042a 0x183419580e10582 0x9dc21c8851039a))) (q (q (w 0x222c73385cb103e 0x1a2c264849f05be 0x234c19f86df0dd2 0x1e0c08281388357) (w 0xa9c19e82c70f92 0x103c1958b9f0b9a 0x22dc196820d1582 0x4e6231800d0fca)) (q (w 0x73628c82ff10a2 0x21e2120c9d11105 0x36ac07f8241042e 0x232c0e688510272) (w 0x13d4264851909fe 0x25407081348273 0x331c4ca87670f92 0x4e609c87e30a02))))) (q (q (q (q (w 0x16cc25585eb1a09 0x13243a188c70832 0xe7c3cf88ca839b 0x1ccc4284241872e) (w 0x66427d81b90de2 0x22dc0ef81f30aba 0x274446582fb0fca 0xbe40ff872a85f3)) (q (w 0x232a120c56d0482 0xbe61cb839f1ca2 0xbfc54580e10481 0x16ac2d985e31a0a) (w 0x21e417c8bef0832 0x207c3f185c9186a 0x132409c887b039a 0x257437486370d16))) (q (q (w 0xcfc36f897f0dba 0x222a09cc1ab11a6 0x30c40f85cb042e 0x4e406187e30272) (w 0x15dc0df82528357 0xbfc2f4832d0656 0x214456e80451582 0x32ac07080db0f92)) (q (w 0x21e43f18a191196 0x4e411480c30356 0x1b7c345895d12fe 0x132419f86e90dba) (w 0x4e63f288b711a6 0x5641bb8a9d0f91 0x6ae09c814510a2 0x36620dfc8810239)))) (q (q (q (w 0x736061800d015a 0x4740e68023057d 0x13bc31580ba839b 0x1b7c36b8a75065a) (w 0x183425587a70d06 0x26e417f80e101fe 0x234c26481cd11ae 0x21443f288b704ee)) (q (w 0x73620c8e5f1c2e 0x79a120c5a10fc5 0xcbc64d820700f2 0x1a2c359871716c6) (w 0x1b5c369895d09f6 0x189425386510dde 0x232c1de839f0536 0xd4c1b381c903ba))) (q (q (w 0x12043f288b708fa 0x1324163848b0912 0x35bc6e440798a32 0x11c36b87610d16) (w 0x34465839f094e 0x1e405780db08de 0x207c163842b0832 0x73446987e30992)) (q (w 0x214470b87831cbe 0x90443c407985be 0x397c24081cd00f2 0x73607f89b880f3) (w 0x79e3f180c30669 0x177a120c10b0929 0x300422d818d05ba 0x46c3f1823709d2))))))) (q (q (q (q (q (q (w 0x4fc63d8c9d1746 0x9041c88a650152 0x24144dc842f0976 0x16044cd42418216) (w 0x1d84027800d1746 0x21e412087c9008a 0x42c2608905076a 0x331c0f34241885e)) (q (w 0x4743f141e78fc6 0x94a16ec3e104a7 0x1f22129c3e10b42 0xddc70b81591cea) (w 0x1e9a17cc8a910a2 0x3456a85e7089a 0x25ac34c8e05088a 0x1cd464d878507f2))) (q (q (w 0x129c369895d0d66 0x1e446980b70992 0x214423188b70272 0xef41a982f91152) (w 0x724465839f03ba 0x10ac129887906da 0x226c23e847b0832 0xd9c0f340798482)) (q (w 0x1e623e825300f2 0x226c03c84810271 0x1e617c88a90482 0x177a05bc21705b9) (w 0x21ec64685bd0a56 0x7e44e0823b0b02 0x21e43f180450ec2 0x79e05b80db0f92)))) (q (q (q (w 0x79c24081ab1151 0x36620d5c2411136 0x21e405781e78152 0x1e405b81ab001a) (w 0x1fc36486ba84a7 0x25743138953094e 0x36ac34086830d12 0x1d846b787a71b92)) (q (w 0x11bc465839f008e 0xb1c244848b04a6 0x132409c81e70f06 0x234c3f188a905f2) (w 0x22dc40f81ab001a 0x1e444d885108c6 0x1fe12080b710f2 0x1fc06180ad0669))) (q (q (w 0x75a03cc079016e 0x4bc0a9407f8542 0x39e09780e6816f 0x3aea09cc12f15f9) (w 0x6c46474153820a 0xe601c80888357 0x2a2205bc0b7041d 0x13020d8c5a100d6)) (q (w 0xed40838ec7001e 0x3042948aec83af 0x381c22d872d08ae 0x1d84105837f07e2) (w 0x4043d380431cce 0x12dc26080e10046 0x47441c8851076a 0x3060eb87c907c2))))) (q (q (q (q (w 0x10c3b08511147d 0x79e089800d0f92 0x26dc3ae8c2b1185 0x1e8c3918cf31cf6) (w 0x3841f08835109a 0x83e089800d0202 0x11a409a8575162d 0x239c4a9896f09e2)) (q (w 0x357c39286810d12 0x365c3f38089001a 0xfb41bf83f307ba 0xed42e3820f0416) (w 0x79c01180e10112 0x75c216810115fa 0x44c00683e1023a 0xed420941e7885e))) (q (q (w 0x20f466d8836841f 0x29ca120c8251072 0x94e10781e70c26 0x38dc3ed89f50035) (w 0x33cc23980ab02ea 0x94c0ee872d0a02 0x29cc0e383b50046 0x75c10781e70202)) (q (w 0x13bc11688468037 0x19d448089530d02 0x384060824105ce 0x82c01a84c315fa) (w 0x8c4d7800d1456 0x116c2d7826107e6 0x6c1f683d303ba 0x40453981c7076a)))) (q (q (q (w 0x79c0eb83e1023a 0x2f3c3a2401b841e 0x28ac0ca40c18e9a 0x1ed43d98bfd1cb6) (w 0x41c070801b076a 0x170c515808882eb 0x10c3a68bfd032a 0x5d4070801b076a)) (q (w 0xf740ba8d9507ba 0x111c4644175806a 0x391c2e08e030eba 0x27341f9898d13d6) (w 0x5d400689af034e 0x5d600e80230036 0x77404185c10e29 0xed447889af11c6))) (q (q (w 0x20e01180e10036 0x20d446482471599 0x2245158e47032a 0x3841da85c30b82) (w 0x5d4041800d0036 0x187c515884c8107 0x6c1da80830b82 0x97a00dc10715fa)) (q (w 0x6c107408384da 0x6c080820e8037 0x6c085820e8037 0x5d62e2880a8037) (w 0xed4515802317a5 0x6561da84130036 0x27c171813502c9 0x17442e988e701ba)))))) (q (q (q (q (q (w 0xd41b7832d0d02 0x16b40bb81490006 0x6439c800b04f2 0x238c0ee851107a6) (w 0x40407083ed07e6 0x6c08380b50216 0x6f451a823d1422 0xfc4011823b0a5e)) (q (w 0x661da81950bde 0x239c04f813512e9 0x35a06ec32d0d02 0xd41b780dd071a) (w 0x80c02e858115fa 0xfcc00c834b139e 0x2d408580e107da 0x404001801b020e))) (q (q (w 0x14bc0de8a35047a 0x17bc1f880230476 0x1d2a00cc3b5032a 0x202c4048823088e) (w 0x205205ac81f103a 0x20243c78823029a 0x6420940d7903a 0x1643c44019876a)) (q (w 0x1d2a06ec7b50f9a 0x52640f881507d6 0x22b43ce8afb105d 0x155c404414d92de) (w 0x1fc03741658e96 0x6c0de8cf30a06 0x1fba0cac20f0216 0x6c1da85ef1bfa)))) (q (q (q (w 0x654280820f0216 0x37f43f78b74832b 0x29cc26189d2834f 0xdfc0b241c7885a) (w 0x342e58809038e 0x42c08080e10032 0x6c5158089020e 0x83c01183b50416)) (q (w 0x28ac04485c3032a 0x12ea00cc3b5032a 0x56442a401b885e 0x6563e68165915a) (w 0x6fa0e3c10109bd 0x9dc01541d7940a 0x79c0eb87cc83cf 0x16c20ebc5410436))) (q (q (w 0x281428086fd0a6a 0x268c340832d047a 0x166c31788e7113e 0xbfc4dc80e1026a) (w 0x26ac692809503f2 0x6fc42a82770572 0x227c37e853483cf 0x25ec44783a31816)) (q (w 0x25404e895d0eee 0x38419582090d02 0x75c17b89b905fe 0xb544c2878703da) (w 0x79c16082d105ae 0x6fc42a827707c2 0x4145f141bf823a 0x261413b89ab0636))))) (q (q (q (q (w 0x6fc3e682d105aa 0x34342865283af 0x41417e81df03f2 0x23844d5819b05fe) (w 0x9dc0df87cd03ae 0x5a445641bf90aa 0x215415f80a70f0e 0x5a60df81650f9a)) (q (w 0x3ec3d581631159 0x6fc0b287cd02d2 0x171c447416390aa 0x5a631286f882cb) (w 0x6fe08280f90069 0x2b415a85c10af9 0x140446481070282 0x1d920ebc023135e))) (q (q (w 0x160445689c907d6 0x17044a988d30dd6 0x75c0a281371226 0x6fc11d80e10a02) (w 0x215401189af1192 0x20f408380f9146a 0xb4415c41d7820a 0x87c67f8273026e)) (q (w 0x140c5088a350ad2 0x8c4d780250ad6 0x5040568164826f 0x4dc01189af1192) (w 0x242c02b413783ae 0x20f442a882312f2 0x190a09bc137020a 0x2ab412f41658b66)))) (q (q (q (w 0x213a0ebc1fd13ea 0x13fc47b41e79476 0x83e24e87c883db 0x94e41281590f65) (w 0x97e16d838d01bd 0x16ba136c2610c19 0x33fc10c42db8b76 0x22c167829e85bb)) (q (w 0xb3e2b78d9e853f 0x30ba171c1fd1b35 0xb8c1dc81071896 0xdf413e42f79706) (w 0xcb4197841d050a 0x1f1213ec6810dba 0xdbe00685c1133a 0x26ba147c28f1835))) (q (q (w 0x2f42c743778a0e 0x2f635b871b1936 0xb2405c88ef062d 0x1a2c31b832d065e) (w 0x25c409a4317817a 0x17e42a180f10b22 0xc5c0c2818703f6 0x1a3433e86f706c2)) (q (w 0x131c0ec829b0c7a 0x122c24484c90996 0xe620c2c04b07fa 0x18c20c3c4ef12be) (w 0x4d203ec08100fa 0x7c4006408183f6 0x21140798824862f 0xe362f8861886c3))))))))) (q (q (q (q (q (q (q (q (w 0x24d21d1cd5d0019 0x325409f425584aa 0xebc26f43b585be 0xfae1d889f4877b) (w 0x1ae23e806b08fd 0x20ba1fccea51149 0x744283425384a6 0x2bf2207c2390476)) (q (w 0x2ac5ed4413970e 0x17042e283f90296 0xd4400c810111d6 0x104e2098afd02a2) (w 0xd24094808b0639 0x12c423c4445805e 0x18c0308383088a 0x374c0f481dd002a))) (q (q (w 0x5440a2802f075e 0x104c080893515fa 0xfb201ec03d15fa 0x252c0ad43af8a22) (w 0x11366b78413828a 0x2d940548145184d 0x2422209c413089a 0x1b14253444d848e)) (q (w 0xe7c35889a30d3e 0xd2c20844579936 0x12760e4843508e7 0x94c1f984571e02) (w 0xd4c751803d1e66 0x544055838306da 0x2ac31684190826 0x542258c41302a2)))) (q (q (q (w 0xf5420844df892e 0x1114063839a8a6b 0x142420883d30692 0xbc0a881450e82) (w 0x11dc0f6893515fa 0xe0c1b684b10a6a 0x127423d43498826 0x137c1c1836d0692)) (q (w 0x6021a4c413007a 0x78c02588d5049e 0x1efc4b788a90546 0x2a2c17382e91142) (w 0x1f220c0c39f060e 0x60407984a11442 0x1ac430089a312fe 0x3c0464d84570d6e))) (q (q (w 0xfcc0ca83070692 0x3a8c01e8f3304a6 0x12c40a583530826 0x83e10788a88303) (w 0x11e21a4c41309bd 0x12862e2849d8856 0x160402e8d69199d 0x6d43958f008963)) (q (w 0x8c2578233073e 0x104409283d501c2 0x1840098015018e 0x3a8c0a881450962) (w 0x8ce49a8afd005e 0x1f243628b251a5d 0x78c12785f48823 0x99c78089df0bda))))) (q (q (q (q (w 0x8c10582a304c6 0x914025825d05d2 0x1b5c0638601024a 0x34258823300c2) (w 0x1f7c45088a9009e 0xc1c208815901e6 0x1e5c0d5807f032a 0xf479983f3028a)) (q (w 0x5445bf814b1d46 0x94c49a8afd005e 0xd2423c841908fa 0x52c25081810826) (w 0x5440c0834916fe 0x2ac0ba41598826 0x5d601e843508f6 0x3c0433f84c90329))) (q (q (w 0xf341ea81750f3e 0xd4c1c1836d03ba 0x3ccc129815107e6 0x1ed401e88471d46) (w 0x5d61a4841302b2 0xbfc3cf8b251e01 0x774122810d07aa 0x12c40308015018e)) (q (w 0x654264804f001a 0x211c7518f33028a 0xbc0ac88510f6a 0x104c0a8893515fa) (w 0x106423e803d002e 0xb40ba834908f2 0x5d45bf814b04a6 0x1e5c20981510692)))) (q (q (q (w 0x56601e834902ea 0x5660ac834708e5 0x1244055802d0295 0x7a42d0851104a6) (w 0x104c49a8151081a 0x16841fc85c102b2 0x54449a840d03d2 0xb6a0acc41302b2)) (q (w 0xc7403341758856 0x964017810d0303 0x11f40da80c70476 0x28fc011836d16fe) (w 0x4c00a8067088a 0x54424b803d1bb2 0x56449a8afd005e 0x3122063c413028a))) (q (q (w 0xcdc009845b01a6 0x47c0ab8dd903ba 0x2bf401e80c71e56 0x5640a88497126a) (w 0x212a063c413028a 0x2dfc16b86cd0622 0x17140a580d38156 0xf42d08017023f)) (q (w 0x14b436641ab818e 0x12720dac0ab05ae 0x35e41ef423394f2 0xa5c06c823303ba) (w 0x5410d8199053a 0x18c033820b0026 0x49425a810d0046 0x31c01e8159028a)))))) (q (q (q (q (q (w 0x104c49a8afd005e 0x60201ec11f0356 0x24d40178159028a 0x104c57e803d0116) (w 0x77410f8dd0818f 0x19c00980150332 0x22c04680c700c6 0x24d401781ab007a)) (q (w 0x564209814515fa 0xf62098151092e 0xd4400a891b1bb1 0x5440a281030036) (w 0x5601e893515fa 0x52c23785c907f1 0xf457e80ff0ece 0xbc766803c818f))) (q (q (w 0x48a06cc93515fa 0x652045c08b0632 0x13c17f86c513e6 0x144475180170dfe) (w 0xfcc17c8011011a 0x275c031823d03a2 0x7e400681990026 0x31c780801503e6)) (q (w 0x3fc49a802f0116 0x51401e815115fa 0x14440468010823f 0x18c03083bb03a2) (w 0xd8c0ee40618026 0x5c04681c3024b 0xc6c0948123006e 0x47c06c80610332)))) (q (q (q (w 0x3fc01780c70116 0x54401e8145002a 0x3bc200ac93515fa 0x18657e803d0636) (w 0x2bf407f89c30029 0x2ac5ec40c7807a 0x1840cc80c701b3 0x137c0a28151126a)) (q (w 0x54457e80ff0116 0x9c2063c145007a 0x5440a2838b01b2 0x9c206cc015126a) (w 0xf4c37f82ed19fa 0x4404680d903ba 0x31c4eb806303a2 0x3fc04581990026))) (q (q (w 0x2bf40a8803d028a 0xbc0308015126a 0x4f2008cafd126a 0x56c05483b502a6) (w 0x4e01e8011028a 0x4c73a8d6f16c9 0x11fa008c03d0022 0xa1a009c47d0836)) (q (w 0x130c53940158096 0x1042af84e8807b 0x29fc44840618b8a 0x18e3cd8845113e) (w 0x32045cc870019 0xc0c19640c79afa 0x93418d80f681b3 0x4bc6ea800481ef))))) (q (q (q (q (w 0x48e108800c823f 0x103a09ec53b12b1 0x5660d78c1b051e 0x22b20c0c8f51121) (w 0xa620d5c181159a 0x8fc2dc41c385ae 0x7ce04a815883a3 0x82e4178da5106d)) (q (w 0x972108c0950d9d 0x18bc4b188e90682 0x3cc183821111de 0x28c0e480888423) (w 0x250c16e40a3812a 0x16e27f83b700b6 0x86e1b482d9135d 0x52c10fc0110409))) (q (q (w 0x7ce0f98a848467 0x13c11dc1590019 0xff413e8590848b 0x2e442258694849b) (w 0x8b41818301049a 0x239c26389c50d02 0x23bc5d48a850c66 0xff407982a10a32)) (q (w 0x99e0e2892684c7 0xe3c138c459015d 0x2c4497816e84fb 0x5642c08023005e) (w 0x5be0d78239135e 0xa3e1fa84d509dd 0xb242fd829b0d4d 0x1c441264297851e)))) (q (q (q (w 0xcca06cc68101b2 0x93608084bb077a 0x12e214cc4771095 0x254543429d9362) (w 0x39426c86cf0d5e 0x11d409a42d9860e 0x3448289ae85bb 0x2ff2176c12f1b66)) (q (w 0x22f443c81e5048e 0x4bc027887718d2 0x5f41c287e485f3 0xcce2658a0c82fb) (w 0x3cc33888930be9 0x5ae128816a866f 0x25fc12e82f51df1 0x1a04341890112ba))) (q (q (w 0xc9419542f5860e 0x109c2fc86be864b 0x105426188208657 0x92c127845c8683) (w 0x9745748d5f0502 0x18bc47389630d02 0xc1c47488ef0676 0x17fc489434981e6)) (q (w 0xe0e11e86bc86d3 0xe2e287850d0bc9 0x4e00984910249 0x4960f48a2303b9) (w 0x6621c7c4a90d05 0xae415e82730352 0xf245798a6c876b 0x30f42f443bb8992))))))) (q (q (q (q (q (q (w 0x99428286d8877b 0x1094135807c879b 0x8742f680811722 0x61426381d90c7e) (w 0x122c244804b030e 0x206108888080fb 0x6161fe88d31072 0x49c18382f50459)) (q (w 0x61e43c882910fa 0x22b20c2c94d030a 0x20bc43788910102 0xf7e690859087ab) (w 0xf7a1fac24f065d 0x271444083cd0a76 0x20e426484ef0dc6 0x234a1e6c82d107a))) (q (q (w 0x1e1a040c89b0102 0x7cc240807d036a 0x146410888bf0fd2 0x1f644080f308c6) (w 0xa6c00a87550d9d 0x224c3ee81b50ef2 0x23ec14788810902 0x1a0434488e712a6)) (q (w 0x1f444f8307045a 0x21b203ec3cd0102 0x1f47384081830e 0x1f61ea81850102) (w 0x2022040c5c5010d 0x25745b741858b8a 0x2540ae86dd08f6 0xf242e2808909de)))) (q (q (q (w 0x96c0798dd50992 0x89c04081850402 0x201c414407d80fa 0x234c10883348103) (w 0xe3c1164185825e 0x6141fe887d060e 0x1b620c3c94d0102 0x13fc6d1800d0a76)) (q (w 0x2b0441b8b911b66 0x1a2c4e8897f12ce 0x1ba436e86df09f6 0x190434a84ef0d36) (w 0x20a441c84c9000a 0x4bc41887d3107a 0x7620dac2a10a32 0x2ea43c388bf0916))) (q (q (w 0x25405583c9150a 0x14642e6824501e6 0x2bd20ecc4630542 0x2202100c2110ff2) (w 0x98c044846903e6 0x21f445f87e903b2 0x6d40c280f30402 0xdf45a18b88830b)) (q (w 0x6d6351863d06e6 0x12c31d86710269 0x6d4320848508d2 0x23ec277828f09a6) (w 0x239c4cf89c512a6 0x8b434086870d12 0x21b444f889b060e 0x61441687dd1126))))) (q (q (q (q (w 0x146415083d5030e 0x19bc4e5418580fa 0x23bc1f182a71516 0x3cc1fe88d308ea) (w 0x38c44ad89ca830f 0x11d447780a3054e 0x49c43e830701e6 0x21c4a68081030e)) (q (w 0x6d616283f4830f 0x1be40c588110419 0x3c456086610bda 0x82c0518ba883b3) (w 0x25fc0da804b03b2 0x1b7c345895d138a 0x13bc37486dd0dc6 0x20a441c88090992))) (q (q (w 0x146441887d3107a 0x2240e4881c83b3 0xc1c6ea84c90c46 0x208c407881f012a) (w 0x356079812f01aa 0x7ce2e782a70791 0x1dac0ee81fd01d5 0xf9a075c4ff0e62)) (q (w 0x3ac37e84b316d2 0x120402786b3001a 0x3cc4778a850c66 0xd4c22b420183e6) (w 0x125c23d847d0832 0x28c04d88cf0f0e 0x7cc0978201012a 0x7cc43e81f312f2)))) (q (q (q (w 0x3560c381d901aa 0x76627789491e41 0x272c161804b066d 0x3264143863e83e7) (w 0x7cc34389c50096 0x1ba434581f28403 0x135426982dd0402 0x1c94127824b03b2)) (q (w 0x3407588990ade 0x226c44987dd009e 0x2512075c82d060e 0x1c9415382ab142a) (w 0x3ac05188990ade 0x20b4183889b1026 0x354436889f18da 0x1f60c2807d030e))) (q (q (w 0x60445680cf1029 0x61403e882f1122 0x28e04a8ccc80fb 0x33e070866d01cd) (w 0x11f434c837106d9 0x170446440d5843a 0x105405183c881d7 0x1324723818587fa)) (q (w 0x27ac07980eb060e 0x2acc34f40eb928e 0x61e473895d11de 0x1f42c9807d01d5) (w 0x89429d8da281d7 0x16f416881fd0bbe 0x1d340f88d2318f2 0x39a0f9c839008a)))))) (q (q (q (q (q (w 0xed2073c0e103ae 0x33041d880e70eaa 0x1143a681f11a46 0x18dc0f982370bb6) (w 0x20f426484150dd2 0x36dc00686211072 0xc9a073c12f1052 0xff446983e3033a)) (q (w 0xf9405e41d781e6 0x12cc24584890c6e 0x1e1c4778a851752 0x24fc18180950832) (w 0x33fc35683b50f16 0x7c469182251a66 0x4bc0fe8d1d1c1e 0x13ba05ec8d301e6))) (q (q (w 0xc1c26484a90dbe 0x89205ec1d7017a 0x12a43418ae903fa 0x2f443c887d060e) (w 0xc1c1c78ae8817b 0x21e4123887d03af 0x2f605e800d009e 0x7ce0448dd51c55)) (q (w 0x3ac03e80e7017a 0x13bc28d80e2817b 0x20dc41e84c9059e 0x20d441488390102) (w 0x160467d851481c7 0x10643598bcc81cf 0x80647784b30c66 0x1204100809501a9)))) (q (q (q (w 0x118c0c386dd083a 0x131c02587e9117e 0x234c1fe890d098a 0x34f20c3c8cf0dfa) (w 0x4bc465894f1e26 0xc1c264818501e6 0x61607180f3030e 0x23bc12e82811e15)) (q (w 0x1a2c31b86011396 0x1fcc39f824f0496 0x49c1838ddd1442 0x21dc43c887110fa) (w 0x7cc07182a1030a 0x3ac03e80bd01c6 0x1a2c0ce8ae8817b 0x296a071c4150dd2))) (q (q (w 0x177c29d81fd044a 0x6620c2c5bd05a2 0x6140c3c1f11a46 0x226c0c2c0450eae) (w 0x267c00a83a4833b 0x674240841d0dba 0x153444d88930fba 0x227c0c2886c802b)) (q (w 0x10740518a84830b 0x225c00a81850902 0x134c26a8307129a 0x227c436889b01c6) (w 0x21b4027800d105a 0x1bcc2aa8526802b 0x2cb438d87110b72 0x14f41ab8a9b034a))))) (q (q (q (q (w 0x19c42fb863b0c92 0x1c94125824f009e 0xa5c3bc40a381de 0x239c1b486dd0156) (w 0x224c3ee81350412 0x120406a40e3860e 0x2544898953083a 0x92c02580a301c6)) (q (w 0x13542698725049e 0x227c18381d90ade 0x226c41682a108c6 0x1f74449894d10da) (w 0x21fc00a8899112e 0x5603e80eb017a 0x348c6a582d10769 0x254630800d03e2))) (q (q (w 0x17044568cb90692 0x20bc097854d1152 0x21bc450807d114a 0x280a051c0151122) (w 0x258c356825d049e 0x43c31782c103c6 0xa8447788e90676 0x1d419540bd860e)) (q (w 0x244c36a804b0d3e 0x188c26680bd012a 0x22843ef88ad060e 0x34ec448886f08c6) (w 0x229c06688a9061a 0x20bc45281810146 0x37f200ac07d002a 0x3cfa051c01500fa)))) (q (q (q (w 0x35dc18384c90952 0x266408c8ef70fc6 0xffc00a807d0146 0x3200ac07d002a) (w 0x4bc6d9807d84ca 0x8c25f82ce8147 0x26bc4d8853b0532 0x340d786d90192)) (q (w 0x20dc282883d1b66 0x20e4414812f0146 0x48a051ce71002a 0xa7a05ec4ff1b6e) (w 0xd46448cf50b7a 0x2c401180e705fe 0x26c4303874d0e4a 0x6bc0228159135e))) (q (q (w 0x20f42b78829025e 0x20417680bd106e 0x4bc0518f151072 0x1b6444040a3802a) (w 0x2cc425e40bd8a0a 0x105401a890281ab 0x1f2071c4c306a2 0xd4414e40e7809e)) (q (w 0x234c16c87a70202 0x3ae2a287e5116e 0x38c4d789b11db1 0x6bc064829901d6) (w 0x14e2064c5450a0a 0x32444040eb8532 0x2f400a80a301ce 0x3b5a05ece7101ce)))))))) (q (q (q (q (q (w 0xd44064c5e70b32 0x2e1463440e78986 0x1a4c2028958821f 0xe3410e85e7001a) (w 0x166413581590bf2 0x4d41738095000e 0x15145d980e7021e 0x21c4150812f0a76)) (q (w 0x240447384630fb2 0x2714341897f0d02 0x21f4183822d0d0e 0x14dc15985de821f) (w 0x124c1b38bdb0b66 0x21f426180e70bce 0x2e1471280c881cf 0x24044bf810f01ce))) (q (q (w 0xc1c11686810d06 0x32643c812f10fa 0x1c7426985b70d39 0x14ec71885e51686) (w 0x1a1c36c897f138a 0x15bc116800d0d06 0x21dc43e830709f2 0x21e443880c90a0a)) (q (w 0x5405e8e710fb2 0xb6400640bd8146 0xbe43f288b711a6 0x18442bd80e30f4e) (w 0xd1c24984e88193 0x26c400640e3868a 0x32448a804f01cf 0x9cc1bb40c981c6)))) (q (q (q (w 0x151c2ec899d1a4a 0x43c1b589ac821f 0x28c05e80c91102 0x33d4692410f802a) (w 0x8e41098101039e 0x6bc27389b1135e 0x25ec16b80b082b3 0x56453985a91a4a)) (q (w 0xd1c1a2812f0db2 0x193c08788810a8a 0x5405180bd0192 0x1aa427d83a08193) (w 0x134c33c861d0dde 0x254c7188c9909aa 0x1a244e8897f138a 0x8b434086830d0e))) (q (q (w 0x21e443e83071bba 0x193c064887710e2 0x127c28c80a3017a 0xb2419240a3802a) (w 0x34c5c8877f0b6e 0x9341b884930d26 0x32616a8988817b 0x1c943d184c30179)) (q (w 0xc1c2b78e6b19be 0x140c2b08e031192 0x1f84457801513d6 0x28c72383fd0b82) (w 0x251c05188871102 0xe2403440bd8146 0x7743d286090b02 0x125453280ab0a2e))))) (q (q (q (w 0x1a6217878b0b0e 0xf6217803d1751 0xf4069c0951815 0x1143a6806901c2) (w 0x2042e38089085e 0x3a52034c12f106a 0x20142808667120a 0x12ec24a8a6509ce)) (q (w 0x302087c42f0b0e 0x1e143b282e30ada 0x1e9a060c187100a 0x404182803d07fa) (w 0x3842178c0b012a 0x304280866704c2 0x10bc3c58045021e 0x5405180bd00d2))) (q (q (w 0xb8c11280a482b3 0x38437340a583fa 0x16ac25d82610b66 0x112c0db41858b62) (w 0x3bc099828706b6 0xa0417340ef8096 0x112c3178b9112c6 0x67654281350412)) (q (w 0x254234854f1225 0x61420c80ef033a 0x1c9426184d309aa 0x1404461856f19be) (w 0x1f847158307014a 0x399c2e383fd115e 0x28c03481590112 0x34c015017a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1277980),(2,5829734127279257632800),(5,12148154512),(6,1425454),(7,14161666199),(8,1761313),(9,7933032308978427805810),(10,8043708259919546548255),(11,995415378846400626),(12,1794255),(13,990912328974418034),(21,129205167079583),(22,15435522103),(25,87421510426769),(26,12483526717),(27,7564011840420088881306),(28,8486484176283508367392),(30,4442380051874573424035450243465238),(31,279803768576604373966018437152),(32,977368534273679392),(41,2877899259774454857734),(43,788217349924118560),(44,96718677764131256539545629),(45,581901641973955774306785230962),(48,571994494771524390181954576416),(49,981870486714253360),(52,4178636947361671313483078251577375),(53,981902929555538035),(54,309515236545769524621889232925),(55,986406528108871734),(56,12215115830),(59,309519165923789312967666040849),(60,118210050277488),(62,129208119910446),(63,15436562487),(64,927843784329928762),(65,56221802917644587175641203),(66,309519165923793816569373777949),(67,927841585306673206),(68,1753174),(69,102815948292142),(73,534854176828936409132123234440),(79,963870386419859479),(81,571990564692568847888331046943),(89,70730646931614497103020064),(90,70729023455985529061294112),(91,65893172486485231494725663),(93,3166841946426044148029137236295895989476368410),(94,510087517988215051780582801439),(95,972895730905170071),(96,2620635683907951984891416753614331280823156752),(97,102816619552880),(98,7708211984171665776226566818062434),(99,127006881947694),(100,837770147750289523),(102,15435980896),(103,544759510605735849569378623515),(105,1035946125889749015),(106,1058470171944501402),(107,579412160151487515409336680479),(108,68457533947777467473525530541443792928),(109,12550791327),(110,96719895442921293625950238),(113,1040451924875878514),(115,127007217606702),(116,927841589400092719),(117,571996610391704227035112325235),(119,9135466937892494219793403373544589505631277539355),(123,68613440133636077340803186),(134,544759510679549847462653173908),(135,569518614692926621236317077618),(136,1558330689396105298),(137,963884131993116827),(138,113259361861663),(139,34155991763780352531103776),(140,126456320933946),(142,102816619053134),(143,4612122917624860639263),(144,15772434619),(145,8523413693231168675886),(146,7933054828629254676630),(147,981897974974750798),(150,4462655056206179555914122150412428),(152,129207784415402),(155,96217939009660),(156,10469253151),(157,986404880721215644),(158,576914214040456032428866527264),(163,927827290380312637),(164,12987327562194717425696),(165,12214255649),(166,14020579440597115076700),(167,12215115891),(168,10604445729),(169,102814739865633),(170,128105185665196),(171,114363102503057),(173,10470228001),(174,119309226369078),(175,10470162465),(176,127005874454574),(177,102816619135090),(178,124252666609747),(179,86441553675610017862246425),(180,1625854446699905096),(181,4169401060404111015953),(183,571992982433491618548262609041),(186,118211795632242),(190,1360122824748253219),(192,981886979790856219),(193,15772237965),(194,4584369330238999902557572564484155),(195,1058446529827037329),(197,14905419600110310195234),(200,492729455333725819393146093590),(202,10604216353),(203,118209782210717),(204,12081004712),(206,692762822216536973845106307817330811382659587145969385494),(209,31133529438104465258635282),(211,1035952173807517878),(213,4422025836307296327102214801981471),(216,8523377664983972364403),(218,11806425149669825126432),(222,129207784661199),(223,10671579197),(224,981886980864598043),(225,1040432130981879961),(226,411078048925822023393198867443441444667426),(227,120410080870557),(228,1058472920454709362),(229,8154429270511809306781),(230,842273747042017394),(231,8523359645636184432812),(232,589388003034407264476092094394349966934048),(233,7674629255567074533516),(234,981870484969185307),(235,2535583480105224595538670629683231),(237,12987489691780497276944),(238,14228750536),(243,1053944571681431595),(244,119311441690777),(245,747805852612901954708832616486),(246,8671010161618616500338),(248,129204361732241),(250,129208053096635),(253,1841990941372784663),(257,932341340938920081),(258,1753143),(260,19647258430245742634549270),(263,10604118049),(267,15503909071),(268,1058470170803470504),(269,1040449725315604655),(271,450593),(272,47758325821940379813298198),(274,93466072195121),(278,96722588789153246367678496),(280,9002857884217955819673),(281,1490977),(282,995399432169300122),(283,14564384972),(285,127005875159086),(288,70729023050615381633130528),(294,990912328974794909),(297,102265185058849),(298,797233352923136033),(300,12148154542),(302,94905288935630121780789279),(303,7527032778381721763976),(306,129208119910575),(307,239480015363830710450425205582242288477217723978629152),(308,3691708065215589379378009461702673),(310,1032479775902142136430881038362),(311,11289920815357093109778),(312,8523364149785366085783),(313,100617462112370),(314,102816485367922),(315,102816619585650),(317,6936818044912748806259),(318,1040449725315596446),(319,8523364152535823220838),(325,309520072249192106574746091552),(326,7707625168855826912316079257256008),(327,12987070831176561827872),(328,2398346975798534291481),(329,8080516178031825715357),(330,13577312604387052888081),(333,15052993577442018426905),(338,130868618297737561342558240),(340,71032915266509249380204658),(343,8117414155484147163281),(351,842273745968218226),(358,1032495794575179479080858001434),(359,309519165923820841466545692704),(365,117112082677874),(368,129206509478033),(369,129758144454831),(370,8633913981794037268512),(375,97318390079534),(376,68312352552513622515048562),(377,927828944949346351),(378,6510963002542203947807878729392159),(379,129207314538655),(390,1753191),(392,15637995687),(395,129204227285038),(398,103916332548273),(400,11806627855084101566494),(401,7362824205291480153206371719323709),(402,37783211994006760236449824),(403,2535541388329872973888874172645402),(404,11806425149670160793647),(408,47152054978073312753049647),(409,29319808766378283138105373),(412,1058472919918108786),(413,18136064199188913963876374),(414,1002817873374779577945752330262),(415,12987070831177367224352),(416,7139990078500473355283763900833824),(417,128657223237738),(422,15771983918),(423,102816686727334),(424,121510733349021),(426,115461271756914),(428,309514329630174497402702397472),(430,571996610391591634844800704626),(431,2535581007247682051848164851703840),(432,981886977643372571),(439,6752301051381249589278),(442,106390084321065885076414496),(447,1040451924674601105),(448,4178532942866659605908065830264864),(449,15770984494),(450,11142342363015744405542),(451,126458199785502),(453,208915598712892),(456,1049459124130234482),(457,102816082034749),(458,1044953323332116595),(460,57491443542417847953778846112267059206),(461,792720405232156705),(465,113261375897696),(468,37782879876059936313393181),(471,116562125734033),(473,65893320069440622446247966),(474,6789226074075735179378),(477,512544958775088601273431482390),(478,114856623598785077390696508),(479,1630361895557537869),(484,309514329630138465305336471574),(485,15200626076826045120544),(488,113259362254895),(493,11806749441829015871520),(494,9664077871),(500,1049465170907709608),(501,129206375030957),(508,126454441230369),(511,15436529760),(512,13577312604387119996975),(519,101716906598566),(522,12987016787981905813536),(526,12987016787981637378080),(527,9003029041347177382002),(529,12765583798203610259485),(532,129206845038737),(533,118211795902578),(534,120410819158130),(535,120410953375858),(537,111225787599529899735916561),(539,121510599155912),(540,8338910223695779127410),(541,34458075608697675058839570),(542,15435751488),(543,896306371543924372040243961903),(544,972895731307430002),(547,309519165923712737481087778833),(550,37783101309038718284652591),(551,8486484176836486152307),(552,87420906111004),(553,842273747646120104),(556,127008023109785),(559,73753035258635561605455986),(560,73752592536779443454320793),(565,69520134538887693346340978),(566,7018003432872599576237763172302874),(567,129208119943282),(568,1058472918306521134),(582,15053052125886106181711),(584,968391028141899890),(586,986406526230118514),(594,37783211921949166198521888),(596,1032479775902164654429017956383),(598,12986944724889504055321),(619,11806681881237535555616),(621,247617025508246573941046968348),(625,1035927979517403167),(626,12987016787981636993041),(628,69823546729544850863652978),(629,10671595670),(633,11812429870),(635,127008761045161),(636,2535581007247792759326507889188896),(638,282280554095039643588122443794),(639,129208120270962),(640,15705358563),(641,15436898419),(642,15705333875),(643,98967926169768),(648,116562259992721),(649,842273747042107549),(650,824257699667894444),(654,571966081251154743316013768764),(657,130306356666570),(664,100065759387672),(665,129207314800794),(673,1621353597059530792),(676,1035896640617816155),(677,8523418198480667705551),(679,15827815375332908326944),(680,279807093454649707523289243680),(688,129207784661167),(689,129207784562863),(690,1035928531555762223),(691,40543766306322926686809543506871648285),(698,1053929182612791326),(701,8523391177982414659698),(702,1017933376915914866),(703,127008761110697),(704,98967926202513),(705,12214730839),(706,15906472108),(707,1035946126091075698),(708,7708172341677700124820318760296474),(709,15237960914989107077151),(717,120409074057391),(719,968390482010407057),(720,127008090284239),(721,134705409843314),(722,134705409581170),(723,134704335896755),(724,124808731189362),(725,134155586912370),(727,134154512908402),(728,124258908258418),(732,71946777714161043026866710741162213408),(733,16443416690),(734,16443154546),(735,127008023109836),(743,309514329630138468605683499040),(746,981870487116668955),(747,539798076791228337436114542617),(752,1932159145617358880),(759,126458200187082),(760,216056316706822),(761,113256207884352),(764,224852409729030),(765,15089887040847405711394),(766,37782510941182860571664415),(767,3514655),(768,3547451),(769,264949393471234821048244518918),(770,129205234262175),(775,111225787599529898595065903),(778,1661881594988331040),(779,279803768724232379098615513114),(781,11806564761258542170144),(783,14362239040),(784,8486484176285388226592),(788,3514653),(794,12550668447),(796,124259512524914),(799,1837523629186318408),(802,4317051569790144544820),(803,1657453312712900655),(805,117657945636953),(806,1441204661343617056),(807,1058472920723415154),(809,19647258394225192691089440),(811,11409866798),(812,3481903),(814,3547439),(815,55497419007053436558229603100800909382),(816,14942272545964605792262),(817,155186539809358292502740654338078587346978),(819,1017933926738837618),(820,3383607),(821,96720928442581621129281584),(827,3121467),(829,102815948218414),(831,264946977058590268120166260767),(837,3547457),(839,113254932553775),(840,65894058065304357106352144),(841,15053106169082507141192),(842,1837531326975754294),(843,1823983689890258962),(848,12550627421),(850,14020628946655025913948),(853,11585118278274758623261),(854,3732416480631746550397719739105311),(866,119857371389982),(874,3514715),(876,1044962122311065775),(877,34156139369243294849949728),(880,11812552750),(882,120410617757883),(885,124257096343666),(886,114856586867443558987186241),(890,109412682432649),(895,8117414156033902870561),(900,96718677547955176427749399),(902,86871082672158),(910,111229809408576032768532528),(914,34156139261156903793066016),(915,29319845736439718850330655),(916,85770296361021),(919,12765583798204147130397),(921,123617277192009961460531234),(925,986406529451376754),(928,15839617250),(929,1017928977057505394),(949,124259244089458),(962,13825605713),(965,115461003321458),(966,127008761307337),(972,1058473471284658290),(978,986407080079966322),(980,777500097263769101223275757627),(983,37782473903561930608689177),(999,981902930159935603),(1005,121509928059024),(1009,15436529776),(1015,8338914727845095194738),(1017,37782916774043986778521632),(1021,8486340044054076768371),(1022,12987192428367373336655),(1023,34156139369260888915304480),(1025,1017933926738862194),(1026,1058466323385000050),(1040,1058466873409724530),(1061,837770147146154099),(1085,124257364779122),(1087,126458468679770),(1088,11677589535),(1091,15436791923),(1092,1035913683047817277),(1094,37782916774041237999403034),(1109,120960977657970),(1117,1099002568590942322),(1126,8043618185727237677083),(1131,846779546565165170),(1136,842274297670320242),(1137,13893189833),(1139,3383583),(1142,100616052662425),(1143,10551947470165694996502),(1145,118209782366361),(1148,3383599),(1150,8486484160886587252763),(1151,2892063),(1152,3383611),(1156,37782879758955350617096239),(1158,240188176272882659873069162527),(1159,986407080079573106),(1161,1059731987518848873676346228762),(1162,990912328974811250),(1166,37783211921946417352228890),(1168,8671010163818981802098),(1171,11806425149669892284448),(1172,981870488190722141),(1173,85769423659067),(1178,10604380193),(1179,1445706064028385354),(1180,118209782210714),(1181,569508637291333108608163766304),(1182,118211393167510),(1187,126457662562382),(1190,981897974974726225),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1198,3383643),(1200,2842939),(1201,3416379),(1203,109412398870107956041179215),(1204,29319845686888028321480733),(1207,15704367200),(1209,14362787904),(1210,117659959279646),(1211,11812593837),(1212,14362787964),(1215,3416445),(1216,129758144364751),(1222,15435980864),(1223,12617998514),(1224,1589806406616612896),(1225,12550660246),(1227,12214599767),(1228,126458468417626),(1229,986406527706718322),(1230,127005875372207),(1231,3383631),(1233,3416411),(1236,14832607381),(1237,103366643867762),(1244,842273747041992818),(1247,986406526565662834),(1248,12550799535),(1250,3481969),(1251,4612172457219889520669),(1252,14631010397),(1253,11806479192865622130720),(1254,15772278959),(1255,14295900304),(1256,3383659),(1260,34156139382775536758947882),(1261,777497074875284440977139712047),(1262,2974017),(1265,1950152650922614810),(1269,126456320385082),(1271,10738720925),(1275,11585037196439035723823),(1279,15772434587),(1280,71633466912552109795049504),(1283,86871083057199),(1285,32644945066126123295170586),(1287,12685009069),(1288,11745444009),(1289,11745411227),(1290,62126769446955),(1291,3416427),(1295,79169199677487),(1296,14020088508102268911676),(1300,13577366650333239574576),(1310,34156139337730741036646417),(1311,13960339611),(1312,15772016806),(1317,14698152095),(1320,119311374598343),(1321,29319845722916825407553568),(1323,3023201),(1325,309519165813032273038830600224),(1330,120410617782426),(1333,124807925784691),(1337,14765744338),(1339,986391685037965471),(1341,13356005721448725102666),(1343,4612122915974116933661),(1346,29319698112917294823981078),(1349,12765709902292852490266),(1350,34155991763778153507848224),(1351,29319845736440270149648410),(1357,13577312604388663763017),(1360,120407194837137),(1361,6715317473095985897526),(1368,126455716888743),(1372,1058448728716075162),(1374,8523382168583667310797),(1375,1562802403186180128),(1381,2974049),(1382,37781330205425513064038426),(1385,10671570977),(1391,128108541313191),(1392,111225344855148633803726895),(1393,8486331036855090659496),(1394,856720401243413320762238025787),(1396,11806479192865622065184),(1397,8560329705974331457736),(1398,134155989614649),(1400,15772287183),(1402,309514329630138468605683433504),(1403,3691638735738239548982752413351968),(1406,10604478497),(1407,15680295474736128606282),(1410,96718234826095207838384153),(1411,109962371203209),(1415,127005875372078),(1426,309519165923766794971811274812),(1428,4612208486017445355549),(1429,1860037229746470938),(1431,32040223946947669793529928),(1436,103366643802269),(1437,990912328102273183),(1441,13577366650333239771216),(1442,4612203982417885093917),(1444,1049465722005741770),(1448,15772278865),(1449,29319808829428677921341469),(1452,927828391167139870),(1459,14020088509751939129436),(1463,1558361475721682970),(1464,62871522110316104501043340),(1465,127008761372873),(1466,15436791990),(1480,123616834470152191827386402),(1484,11806208973589042167833),(1486,129207382007995),(1489,102816485294234),(1492,29319845686869884500394006),(1494,129205234262173),(1505,120410953146527),(1511,37782916796570231252451357),(1512,119861331804371),(1517,127008023060630),(1519,12214255646),(1520,12987070831177098764368),(1534,19647258443765338347929626),(1535,19647221500734295821754394),(1540,100617260572822),(1541,1035946125889749142),(1559,15906611372),(1560,1040455773166624934),(1562,8523413693780991590574),(1565,309519165923789295375412863002),(1567,11031603344631304355874),(1568,113258019545119),(1588,7600896314770914394139),(1589,12987070831177165439005),(1590,119861130215514),(1594,113260301385775),(1597,986391134678106271),(1604,1040455773099507878),(1606,102816753819818),(1608,113259362132049),(1609,119857237205085),(1610,87421577068602),(1612,111234162421339913628229664),(1614,986391685037899935),(1618,7969961829223346978968),(1619,8670960626968637456412),(1621,12765628834750780792858),(1624,13355929156955920621615),(1625,981871586695684126),(1627,1053925882802675799),(1631,96768768655403),(1633,1058472916629209118),(1635,118210050842783),(1637,1103511113872875695),(1645,309519165923766780676683456544),(1646,11843372707404541820988),(1647,309519165923789313519502458912),(1651,11812519982),(1654,1053967119656853683),(1657,129208053055695),(1658,8634098664021563957402),(1663,124806650757288),(1669,309519165923789306371401580573),(1672,129207314825403),(1674,842273747780321437),(1678,15772434607),(1681,100617059377297),(1682,1040432681274720431),(1683,13960339627),(1685,126454440845342),(1686,126456052301854),(1687,1040418382992457758),(1688,8523364137141049614495),(1689,124806986391724),(1693,981897975645864011),(1701,98967590600800),(1702,1035926881885814886),(1703,113260302041184),(1708,113259362123823),(1709,86871083188271),(1710,113260301647919),(1711,11806425149670160719904),(1713,79173159084063),(1715,197919140020263),(1719,10671595665),(1723,15436529788),(1730,15772434541),(1734,927841589400363055),(1742,279807093454708262015361998880),(1744,91281500151093737711550502),(1750,279803768724178326555694850080),(1751,981863889644150815),(1752,927827294809350172),(1754,837748699420811295),(1758,100615380738087),(1759,129357461045743320324898842),(1764,11806618804453869215776),(1773,6973711525362110013470),(1774,1053955570891857998),(1777,79173159346223),(1778,7859141725703172726934),(1779,1035941176207073311),(1780,33853022344527157685223464),(1781,126455515504777),(1782,1053962166686457949),(1785,981870487184056384),(1786,309520072839559989372977274906),(1788,100066162270238),(1790,15436529779),(1793,128658296430698),(1794,113260301778991),(1795,1053944574902657067),(1797,129204831371294),(1800,113260302041212),(1806,126456052252696),(1810,927827291655610446),(1811,963853891463290969),(1813,15436791932),(1815,128656685768782),(1817,113253993013279),(1822,981886981669904411),(1826,1053944575707963435),(1827,15435980912),(1838,128658297241706),(1843,15436791920),(1844,126458199769116),(1847,37782326473739374294351901),(1848,1753203),(1849,126458200187035),(1855,11585118260681968443421),(1868,13614206068893428342816),(1871,56825306493165181198278796),(1873,113260301500449),(1878,824246153520562329),(1883,968374535870193809),(1889,11585361481450796834863),(1891,14698143894),(1893,544757697290793402271590973580),(1897,13577312604388730609711),(1904,126456388042927),(1909,1414215499172503602),(1911,127005875322926),(1914,1032512722968162813316231036954),(1915,126457663111246),(1916,12765561280206010277919),(1917,27808651527885493341773846),(1918,15435563063),(1919,15436529728),(1920,128653464518689),(1922,128658296979562),(1928,859185701154617269142688104474),(1940,27808651527886044909617183),(1942,118208171581593),(1945,119857371365409),(1951,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2202052c3530f49 0x201443b406980d2 0x31a4087800d09f2 0x21f4414887101c2) (w 0x2547128ba882b3 0x61c60588050f0a 0x19dc1734187885e 0x16cc13084c30bce)) (q (w 0x377445d85b1030a 0x69643e842f0a02 0x36fc2ff80d30269 0x5640d28187001a) (w 0x1e2c43c887d060e 0xc34414812f085e 0x28c05e806910ea 0x2e442464069802a))) (q (q (w 0x16d42db8b430b1a 0x25bc36c85e50a76 0x1f7c13288a70a0a 0x1a0c4bf886f1142) (w 0xc1c1168687138a 0x1a4454882f115a 0x334034812f0746 0xa0c73f40a380d2)) (q (w 0xfec1fb864509b6 0x183c00640bd8892 0x2f4514823d133a 0x25fc4e28a210bca) (w 0x1a0434186871202 0x22b44b78307045a 0x127c32788a71152 0x2f643788a1105e)))) (q (q (q (w 0x29cc27383eb185d 0x10bc402899b05c6 0x16e415a8cbe81a7 0x1cfc11e824b1816) (w 0x16cc26185e50fe6 0x25bc45d8667030a 0x228415080d30a02 0xc1c2c3842f1152)) (q (w 0x4bc1d1882f115a 0x2f4452830d017a 0x1a600a80690146 0x141423c8a6b1481) (w 0xb8c0f885848147 0x1ba407289e2817b 0xf6420a878f0ad2 0x34e40784c30396))) (q (q (w 0x1e3c5e7856d05c5 0xeb406984bd0202 0x208c18380a3017a 0x207c04380450e96) (w 0x1414404880f02ba 0x35c1a8824c8147 0x340518b730ac2 0x203c40f8087009e)) (q (w 0x39c42e28069002a 0x28c28181a68147 0xf2051c069002a 0x16ec2748a6501c2) (w 0x1e9404a852908be 0x1fbc01ec42f121e 0x26c0708a84817b 0x8dc3b780d394ca))))) (q (q (q (q (w 0x20405e8481092e 0x882040c06f085e 0x15ec2d984a50546 0x14a4539845f0986) (w 0x10bc48787a5012a 0xa4205ec8d3060e 0x1e0c06bca6501c2 0xc1c05e8497046e)) (q (w 0x2f6097842f11a6 0x125c11b80d30f0d 0x34e217803d0902 0x38434587091509) (w 0x8dc20e8a650dd2 0xff4069803d0902 0x3baa05ec42f017a 0x1cfc1518a650c02))) (q (q (w 0x16ec2f2832509d2 0x1e94294845f0b66 0x34e183842f121e 0x125c11b80d70ee9) (w 0x21f41838ddd01a6 0x1fbc27f8081017a 0x1a400a842f00de 0xf6c2ef40818146)) (q (w 0x1ffc374853b0d16 0x3bc0ce8469083a 0x135453984190b46 0x337c39284c309a6) (w 0x205c27f83430ade 0x207c41183070fa2 0x203c04380891012 0x14ec1b88aea817b)))) (q (q (q (w 0x11a42fc87ff0d26 0x1064077819d0142 0x130c26984d5030a 0xd0c2b78cdf0e4a) (w 0xc1c3e888170ac2 0x12c404881f1046 0x21c04480e9001a 0x16e2025c12f101e)) (q (w 0x1c94374824b142a 0xd0c240856f083a 0x205c02584ff017a 0x207c4118307010e) (w 0x2242e58809101e 0x28c03480150102 0x2060378b748097 0x2ca426885991cdd))) (q (q (w 0x13c419f894c8143 0x132430b881e817b 0x9fa06bc4191046 0x39628c85a1091e) (w 0x574077c5a11ce1 0x2243e780e482b3 0x61e0088e70830b 0x25fc36e828d067d)) (q (w 0x18bc47384050806 0x7a405f8124833b 0x182a05fc1dd06c6 0x2452028c0510be2) (w 0x49655e83a707a6 0x1da0d2c2170111 0x20b43a681b78492 0x7662a787048397)))))) (q (q (q (q (q (w 0x320d4c1a90019 0x6bc00641e383f2 0x7a612b800c835f 0x320f7c1ef0019) (w 0x8a40d941f19382 0x7ce507800c8367 0x320fcca410019 0x8a423541fd9422)) (q (w 0x82e11487fa8403 0x32106c6d90019 0x8a457142119a62 0x74e11481d2843b) (w 0x32110cd230019 0x266c0064227939a 0x91668e800c8473 0x37aa124c2291561))) (q (q (w 0x2ce4006424b8452 0x93e27b800c849b 0x3212bcab90019 0x158c00640c38186) (w 0x966114825884b7 0x32131c59b0019 0x44c00642038406 0x99628a800c8227)) (q (w 0x30d2135cd250019 0x332c006427f8452 0xa0e114835c8503 0x3202bc0570019) (w 0x36c00642879dc2 0x5560aa800c81b7 0x32148c5810019 0x284c006429792ee)))) (q (q (q (w 0x8a611482a88533 0x3207bc0f70019 0x20c006429d8726 0x4de09b800c8107) (w 0x320e1c1c30019 0x103c006429f85ee 0x95612a800c8547 0x32064c0c90019)) (q (w 0x86c00642a9876a 0x306060800c8437 0x32087c10f0019 0x44044400d82de) (w 0xaae67f8c8882df 0x282159cabf1955 0x35bc3ae40a1968a 0x2ee05d84ee8587))) (q (q (w 0x722162cd6f0e9d 0x1eca141c4ff0506 0xb66412882f0146 0xb6216ec52908f1) (w 0xecc3df42e384a6 0x21541dd884485db 0x13fc12d42f7908e 0x2094025882e84b7)) (q (w 0xa0e141820485f3 0x1714182c4ff0489 0x1fc2e2828300fe 0x16143a042838542) (w 0x9e421881930696 0x13fc0de81ed0afa 0xee408380d48327 0xc1c19040d589fe))))) (q (q (q (q (w 0x5fc0be41078f9a 0x22410b82f883db 0x9e615081190b96 0x20b43c880fd0035) (w 0x337c28e84c309b2 0x1c6c345866a85f3 0x1dbc1288295058e 0xd46b78f2d0e9a)) (q (w 0x1ecc10b882905f2 0x20942e2882f04f2 0x20dc41c883d0ade 0x4642e580890506) (w 0x152c13f41198542 0x9e62df85a10696 0x22b208cc21f0231 0x26c17b427f889a))) (q (q (w 0x16fc22c81250ee2 0x1dc404d8a84852b 0x6c240849701c2 0xa843f7857b007a) (w 0xd8426482b2807b 0x17cc172803d108a 0x25cc3da82951082 0x1714150807f00ae)) (q (w 0x2154141884f0232 0x10b4230403d908e 0xdfc2dd84dd0932 0xace0088972852b) (w 0x59a01ec2a1007a 0x1dc4422833f11fe 0x168422c81250902 0x25cc0978c750b7e)))) (q (q (q (w 0x2154423803d00fe 0x4be15085c50232 0x59e02382c505c9 0x1ed413c88410be6) (w 0xa8403f8973025e 0xacc01e88470506 0x85c025403d8542 0xf2159c7cd025f)) (q (w 0x172c044807f025e 0x22413e807e825f 0x46402b82a10b96 0x12040ec8a7a84fb) (w 0x245427a80d3072e 0x337c26186c50fde 0x34bc2ba827d0f72 0xa0c1598307025e))) (q (q (w 0x15c03f803d0b8a 0xa842e580890232 0x1e0c09285d6825f 0x1f2402584590b7e) (w 0x172c044812f11a6 0x4642e2807f00ae 0x6043d7412f807a 0x11642df877b024a)) (q (w 0x49645681190b8a 0x1dec53280e10f5d 0x10bc0698497046e 0x1efc09280150fde) (w 0x265c0448057005a 0xa84097896f115a 0xf414181190b8a 0xe140b48d66805b))))))) (q (q (q (q (q (q (w 0x15c447c837d0886 0x2b8406c841d082a 0x1c6c10b887d0e3a 0x22fc72282a50dd2) (w 0xa0c08c88cf0fd2 0xf4123807f0a32 0x15e2e58089005a 0x197a069c2a104f1)) (q (w 0xdf42698ded014a 0x1054147804115ea 0x1c7469783fd083a 0x254c069804b10ee) (w 0x1a24459899f138a 0x2ba448486810d0e 0x91c2e5808900ae 0xb401e81190b8a))) (q (q (w 0x117a02bc07f0506 0x1e9403085290b76 0x226c3f7842f137e 0x1046b787a70752) (w 0x34c43c804b0f92 0x242450f85cb0112 0x15c46988cb1c0e 0x4642e282a100fe)) (q (w 0x106141802d007a 0x104454827f114d 0xf408c8283005a 0xd940ee402d843e) (w 0x1060168070807b 0x13244468a150fe5 0x15bc00c889711fa 0x213441a88c9060e)))) (q (q (q (w 0x391c2e088a50f8a 0xa02bc2271c06 0x232444b84eb0142 0x221c2e080ad106a) (w 0x15e6fe80570032 0x2e417080130ed9 0x1b7c4e5833f0292 0x132425480950d06)) (q (w 0x2dd403788130776 0xc1c3d8881500ae 0xb440588091046 0x97403d8ef880c3) (w 0x1c300895d00a6 0x9a4510873f0e6a 0x204c46683bb0992 0x184280881d034e))) (q (q (w 0x205440f87d107c2 0x202441183070f62 0x1d32003c02d1016 0x14e11e829100ee) (w 0x20b2030c29704c9 0x20e441e882f00a6 0x25a43d54053906e 0x23405f407f9392)) (q (w 0x130c094812b02f2 0x9401083ab121a 0x169c2ef40a5872e 0x125c15e847b15be) (w 0x2e647982d70156 0x273c20b83d7025a 0x29447183ed0fb6 0x227c3b2840900fe))))) (q (q (q (q (w 0x1dc422407f90aa 0x1d5a052c84f0e9e 0x11b2069c8990866 0x1fcc51083c306f2) (w 0xc9c1ac8af50516 0x271406984c901e6 0x1a0c343895d12fe 0x29457483070d02)) (q (w 0x1fe17683e100fe 0xc9c56685530fe5 0x226c46981c10992 0xbb403f88511196) (w 0x8240fd877a80ff 0xb5c1e284cd0c7e 0x1c943f984070582 0x6043ac83070d5a))) (q (q (w 0x2284448896f115a 0x1fc42388a90fbe 0xc7414882ed00a6 0x643758061047a) (w 0x1c02b82270a02 0x104003c0190c42 0x80c05c817a80a7 0x24e40a084eb127a)) (q (w 0x1384765407f815a 0xad42d7817b0b76 0xa4432b800f014e 0x841d58143063a) (w 0x39cc09f8061004e 0x1404375807f0bde 0x1c0298019044e 0xbd4574400780ae)))) (q (q (q (w 0x14e01681588043 0x1c03e8057800e 0x17c24c80de80c3 0x144416b808f00ba) (w 0x349c05885070106 0x8ec7778ce703de 0x6bc2828c310192 0x176003805700c2)) (q (w 0x4fc693805f0105 0x3bbc14c8ce703de 0x1c02e8057035e 0xe5c57f867280af) (w 0x1e3c1a884b70f52 0x16bc27a826100da 0xd1c2dd842d0c72 0x2d202ec8170fa2))) (q (q (w 0xb440f874b0812 0x204c02e837e80c3 0x18410b8089023e 0x20244058823060e) (w 0x96c40e8815103e 0x2f7c016800700ae 0x14416405d805a 0xd419d4061907a)) (q (w 0x32c06880cf0256 0xbb43ed85a508be 0xa4418e8155049e 0xb5c13582730332) (w 0x7bc089801f0162 0x39c04a800f03be 0x18411d8eef19ce 0x6bc00c821b0112)))))) (q (q (q (q (q (w 0x15e02b800700ba 0x5ec048831d0255 0x17c4e7800b0fb6 0x39c09f8d27003e) (w 0x70c14c865719ce 0x1c02e81af00ae 0x2e0088cf2800f 0x39cc09f4057800e)) (q (w 0xa5a02ec011028a 0x61c375819904aa 0x17428089350442 0xb4003814b00ae) (w 0x24d40068afc80af 0xb40a58011028a 0x3414c813e801b 0x5140a58057035e))) (q (q (w 0x221a003c02d000e 0x2b4105400d8022 0x1764ff814280af 0x71202fc9390111) (w 0x744374406d9732 0x514476815a80ff 0x1bc25488128107 0xc1c5748b750d06)) (q (w 0x52c4048dfd1046 0x202c40f82470f62 0x64a047c007005a 0x23c0ac80918452) (w 0x208a047c02d000e 0x23c40e84f9005a 0x52c40b88091016 0x2054003802d103e)))) (q (q (q (w 0x1324010408f805a 0x170412388971192 0x1c28181bd1c8e 0x2962e087c48043) (w 0x263405280210199 0x148c3a0402193d6 0x117a058c3b70ed6 0x45c23d80b58a76)) (q (w 0x7741f985bb0856 0x32611b88e307da 0xfb4064840d1b69 0x209441c8247076e) (w 0x20f441684c9000e 0x20bc2e380890032 0x33e01088350f66 0x34611b84410b3d))) (q (q (w 0x254021874f05c2 0x215442280390776 0x34e00387b5108e 0x10ac52d80b501a1) (w 0x7741f984170b76 0x91c11b88e307da 0xedc44f80b5800e 0xc0c0dc85fa81bf)) (q (w 0x1ab41f4829b0602 0xac422f8787150a 0x10ac06880b9012a 0x105c26381750b76) (w 0xfb406481dd07e6 0x1c123823711c6 0xedc45f87e901e6 0x37c0eb801901be))))) (q (q (q (q (w 0x2e600382470032 0xedc05c80b51159 0x33c00c80d30072 0x356a05cc021011e) (w 0x226c1dd809501a2 0xe405c88a911a6 0x33c0108019000e 0x1f2405a87cc8173)) (q (w 0x34c01c83b70172 0x2d606780210032 0x2e63e682e11ac5 0xc1c25482e11b5d) (w 0x3261238ae90d06 0x2e406482e10765 0xb8450340b9800e 0x6400380d30172))) (q (q (w 0x8605a8021019e 0x2d401082e11ab5 0x170c0c24021800e 0x8419c80190042) (w 0x2d60c38021811e 0x2d427f857f00b5 0x44047800b0032 0x13e4464400b8042)) (q (w 0x380c2e0893a8043 0x2c003898d1c8e 0x1a5c121818a80b7 0x276a05ac1a3045e) (w 0x1d40398ef912c2 0x276a05cc845104a 0x3bec317807b12c6 0xd8441280b9026a)))) (q (q (q (w 0xe7421d407b908a 0x12ac54584ed1536 0x23e44d189530e22 0x1ec05a86550cb6) (w 0x1324446830b0612 0xd8442288550ade 0x213442781e7108e 0x20943ea884910a2)) (q (w 0x2c02d8019000e 0x148429289d880f7 0x13b205cc247070a 0x254c4bf80c9851a) (w 0x1c6438984050806 0x12aa067c58d022e 0x239c4ae833d00ea 0x1d602486610d2e))) (q (q (w 0x1b7439a83cb0191 0x14f40c580750193 0xc4c18780cf0a7e 0x15bc264824101a3) (w 0x20bc4168247107a 0x20c441b8839106a 0x11b2069c0070fa6 0xa2c202840312ba)) (q (w 0xc1c57a80f30d02 0x233c6f6889915d2 0xeac1d740df914e 0x4e05584910026) (w 0x268c26284211df1 0x4d4202862f0c7e 0x1e1c14d8097151a 0x14840cf85fb0026)))))))) (q (q (q (q (q (q (q (w 0x2e41c280b50ae2 0x91c0f288bf0fd2 0x6ca009c0430eca 0xb0415d84fd0372) (w 0x249c130809500e6 0x17fc34082eb11de 0x195432d88f912c6 0x2ff418083030026)) (q (w 0xb471e88bf113e 0x4e00381e5048e 0xc1c287828b1125 0x1c123801309f2) (w 0x4c45780208027 0x188406f81e50356 0x34c00383e1048e 0x2c02d801900f6))) (q (q (w 0x5947944013811e 0x234c18384c9123a 0x22a4703889b0382 0x6403d80d30026) (w 0x16c0058501000e 0x8627c87cc8027 0x1ed43e487bf0f8e 0x4c02dc7b30f82)) (q (w 0x2152009c0070016 0x211410b8089023e 0x1ce00988470032 0x170c3c680e50111) (w 0x1ee00580130a0a 0x4c00c80610349 0x38f444984f880c3 0x2740c840ab81e6)))) (q (q (q (w 0x389c3c383f107e6 0x4ac0b98025147e 0x10642188455021a 0xf204ec02f0112) (w 0xf628883ef02ae 0x1a0413340b585b6 0xbac33989010cb2 0x130c04e80b504c2)) (q (w 0xc0418187270eca 0x22402182ff006a 0x2ff43f488bf113e 0x6ac0558acd042e) (w 0xf8401680df03ca 0x6400382470a32 0x4c039807b00c2 0x17f404440618016))) (q (q (w 0x20e400c889b042e 0x1cc03088a911a6 0x1c005805b0026 0xfe2030c1870027) (w 0x2d22039c16f0b8e 0x3c74f85ab004a 0x12646f2808d0bbe 0x514017803d0b76)) (q (w 0x4c0a882d7126a 0xdec322400f811e 0xca42f2860f0512 0x13341e088470c8e) (w 0x15bc4468a0b0992 0x1cd43408673138a 0xf60f282e91202 0x3cc00782ff041e))))) (q (q (q (q (w 0x1cc0ca80191e66 0x1c1298f0100c2 0x1ee00981390016 0x142046c011070d) (w 0x3d432e83850012 0xbfc510803d0e7e 0x23400781950d8a 0x15403080191e66)) (q (w 0x4c1f08afd126a 0x7943da87c90f5a 0x1ecc003800b0f8e 0x15c443400980f6) (w 0x2e00480071bfa 0x148a007c0410011 0x8c2b4847b091e 0x50c1db80b10b52))) (q (q (w 0x3c67980ad0aca 0x2e0058009000e 0x207c40e84f91045 0x202c4048817102a) (w 0x2c003800f805a 0x38461d87928027 0x2b43a781431ade 0x171c4228089036e)) (q (w 0x211c42688550032 0x1c4128851109e 0x14600580130012 0x20b40df84c90481) (w 0x171c00c80891272 0x1c41a882f107a 0x15600580130012 0x22dc3d380bb09d9)))) (q (q (q (w 0x37246af832d029a 0x1964340873503da 0x18a44a986731202 0x98448989c905ce) (w 0x159407080f9037e 0x2402880ad1272 0x4c00580550032 0x152466d4013800e)) (q (w 0x38ac43f85c7060e 0x4c0448e671cba 0x2c00380550032 0x14c048400b80a2) (w 0x692009c00b000e 0xce400580518b86 0x3c009c00b0026 0x75401e400f800e))) (q (q (w 0x6dc3a78d6f006a 0x213c4238855108a 0x170c00c882510a2 0x4c00482170112) (w 0x90201ec00b000e 0x72c2648d6f006a 0x1c41e8837105a 0x2ff2029c0190012)) (q (w 0x186a02ac0e1037e 0x15cc345865d00da 0x1d942728a3d0dd2 0x1e1c5a987ab1ade) (w 0x1540a180a71c4e 0x22fc44f8e45119e 0x91c00c802d0fd2 0x1560048053000e)))))) (q (q (q (q (q (w 0x11942418b2f094d 0x2bd41ac84050806 0xe2c27c88991bda 0x1a04341895d12fe) (w 0x14c02a830715d2 0x6400383e1048e 0x119463540538112 0x1e9c36b86e90e5e)) (q (w 0x287c11f8d6f0b72 0x15618388b70b86 0xa241e385771bd1 0xa2c1bc84830376) (w 0xd6432986630fe6 0x1324183805515ea 0x226c4698e071196 0xb402987e51072))) (q (q (w 0x170c00c8009000e 0xdec00040538112 0x1c9436d84cf099a 0x79418386530fe6) (w 0x229c44888ad048e 0x14c41788a912de 0xb400c8217007a 0x1c009800b0a32)) (q (w 0x27bc0414001801e 0x1e016814b028a 0x2052000c0090002 0xb440587b10146) (w 0x11c44c640098002 0x1f43e2400b8012 0x2400080690b82 0x12c040400b8016)))) (q (q (q (w 0x202c3d88815002a 0x302007c001005a 0x224217878b008a 0x442087b50b8e) (w 0x3c238884d108e 0x162c60540138016 0xf2420a80950dba 0x4c01c88450992)) (q (w 0x210442388550be6 0x209423888510f6a 0x4e005800f0002 0x8e4148868b020d) (w 0x10bc1a0878b0dd2 0x43dc87b3070e 0x2bd200accc30f92 0xff400a87bd0706))) (q (q (w 0x1ee43e487bf0f9a 0x3c00080690f66 0x31d4005c0130016 0x136465340138002) (w 0x1ef44a984150986 0x1f345748af50d12 0x1f243df83fd048e 0x2400980690f72)) (q (w 0x56000800b05c6 0x1a243de89530681 0x1f341c38ae915ea 0x1efc66183fd048e) (w 0x1a43d987b90f92 0x2c00a800f0026 0x5844c6400b8002 0x4e000800918ea))))) (q (q (q (q (w 0xc1c392823d06dd 0xff416c87cd0aea 0x1a43e487bf0f72 0x24000800b0026) (w 0x1f243df87c70042 0xb6400980690f82 0x26000800b0012 0x1a40b08101021d)) (q (w 0x147c33f40138002 0x4c42284c9059e 0x215417285c70112 0x213c2f98161109a) (w 0x20944288841108e 0x3c000800b00d2 0x2c3c1c340138012 0x130c362823d1156))) (q (q (w 0x15d41838cdf0e4a 0x1efc3e383fd0f9a 0x1ecc3da87b90f92 0x3c000800b0026) (w 0x1a463a40138012 0x4c004800f0002 0x26005801300b6 0x22005c0ad0475)) (q (w 0x140c122400f8082 0x113a009c00f00fa 0x2405680011786 0x177423d4015801e) (w 0x6bc108820d01d6 0x3c00480ad002a 0x4e73880130a0a 0x209405082f30f25)))) (q (q (q (w 0x2f0c42240158002 0x240098855002a 0x2f0c0044015801e 0x2b944144021801e) (w 0x254c23d84150832 0x1a04344848112ba 0x272401a8d5f14a6 0x65c01cc2470002)) (q (w 0x4c05680150042 0x567388009001e 0x178403240219c8e 0x24a4070801d1226) (w 0x287c75b89391256 0x760568851047a 0x13436a848b0731 0x24a4070891316a6))) (q (q (w 0x3adc49c892b0f4e 0x1e0c583801d07a2 0x226c0358311072a 0x212c0108bdb1786) (w 0x22dc3f28013015a 0x21e4004883910a2 0x39c400780150002 0xb45e18814802b)) (q (w 0x1e7405088ac803b 0x3adc6ac40219122 0x4417801d0042 0x54004802d102a) (w 0x202a009ce710026 0x202a00ac02d032e 0x76004802d1786 0x106436e895d0e5d))))))) (q (q (q (q (q (q (w 0x21146f98c0b082a 0x2b400a8793003a 0x442088250012 0xc34016880b02c2) (w 0xb44058161109a 0x762178c0a802b 0x302c20c81111271 0x1b744ae8021815a)) (q (w 0x20b42648415007b 0x1060008829107a 0x27242b482251401 0x13ac0128023026e) (w 0x21b2011c0ad1272 0x1b544a98021082a 0x6fc07089c91226 0x2b4000893909d6))) (q (q (w 0x54000801d0082 0x24009800f015a 0x2400780ad0476 0x10616882a28043) (w 0xb043ae83170551 0x225c57a85cf04a2 0x20d443a83fd053e 0x22400a85c71c56)) (q (w 0x4c010800f0002 0x2a843ae40458012 0xff45e784471cd2 0x38ac41a88750ade) (w 0x5400085c71cba 0x11400480210112 0xc1c2648cde8097 0x38ac43f883510ea)))) (q (q (q (w 0x11402585c71cba 0x8404480150002 0x111c1618e68808b 0x3972025c56f179e) (w 0x1a2c025832d0706 0xc1c1fe84ad0dd2 0x38ac41a88750efe 0x402280a70b8e)) (q (w 0x8404480150012 0x13fc0914015801e 0x294406340458002 0x1694283815508be) (w 0x34cc13582730b52 0x32246738eef03de 0x3c00a81af0476 0x3e00980010042))) (q (q (w 0x1bc1238af71025 0xb44058809010e 0x2b400e40158002 0x1aaa025c0010043) (w 0x1e4c0ea803504da 0x1804023874f1ade 0x132420a86e90dbe 0x2104025884510aa)) (q (w 0x540008009104a 0x21f2026c013001e 0x4414886d15ea 0x3adc3c28691008e) (w 0x134123804b0072 0x4c0048015015a 0x222025c001001e 0x21d2026c04b087a))))) (q (q (q (q (w 0x197a029c0010b8e 0x10745f0848508ce 0x1544344857912a6 0x3641838ae9133e) (w 0x1f8445784f915ea 0xff42e38e2b106a 0x224026824700a6 0x2112025c00f0096)) (q (w 0x1d3c6b78331137e 0x2b40e4884f008e 0xb441288411016 0x2b44df404d8002) (w 0x156179833080a7 0x560098015001d 0x15e43b84f910f9 0x16e000882910e2))) (q (q (w 0xe475b80470d21 0x2b402981c900b6 0x240268247002a 0x4c0258001001e) (w 0x243278166802b 0x2104025800f0026 0x42f9802d1016 0x210402a88248073)) (q (w 0x108c3c9404d8002 0x1b743a7895d1ade 0x13241cb8415008e 0x15fc37588550432) (w 0x4c026884f09fe 0x2104412804b001e 0x24016880b0002 0x13401c8844809b)))) (q (q (q (w 0x207406a88128073 0x21c41184f915ea 0x40168809102e 0x91c02580130012) (w 0x24da026c00f0072 0xd64574839708ca 0x21b443e81270432 0x13fc327857f0dd6)) (q (w 0x4414887100ae 0x5404480130096 0x1340078039048e 0x13246c28d9c80ab) (w 0x20f427f864f105a 0x3f4756876e80af 0x132401a84ad105a 0x1c646ce855112a6))) (q (q (w 0x15c41b860f0ade 0x36202bc3fd107a 0x1adc4cf865d03da 0x4f43cc405b848e) (w 0xe5c1f3835308ce 0x13fc2bf86eb0432 0x3b1c004406187fa 0x2ba4722838480cb)) (q (w 0xaf4345865d0336 0xfc20e82c10dd2 0x32dc3be84f880d3 0xd2035c4871c4e) (w 0x357c5748de31ade 0x1ac20e86e90d16 0x16c0308247014e 0x15428c800900ae)))))) (q (q (q (q (q (w 0x540448039009a 0xd6009800f0096 0x11c0a081710d21 0x16c030824700d6) (w 0x15428c800900ae 0x540448039009a 0x4c00780010096 0xd4034803500ca)) (q (w 0x15402b805b00c2 0x22401c8247009a 0x3c0258519002a 0x159a007c0130012) (w 0x13243d382b90582 0x91427585a90b46 0x2b400e8c0b1136 0x5673388d3060e))) (q (q (w 0x400a800b0089 0x207c41c88510026 0x2e004802d001e 0x56264803d09dd) (w 0x1e9c0708f110845 0x543c28eb71272 0x226c1cf88d3060e 0x399c43c80ad003a)) (q (w 0x207c004883910a2 0x232c0008013005a 0x9aa00ac00f0016 0xd640e7889b19ea) (w 0x39c14c823d03de 0x234c6448ce71dde 0x8ec0e180ad0c96 0x40058015035e)))) (q (q (q (w 0x207c004883910a2 0xf42005c02d001e 0xe7c19987a71d6e 0x72444d88cb1c0e) (w 0xb440f80ad00a6 0x443c883910a2 0x1e141ee8af4802b 0x3c41c88510002)) (q (w 0x1b545b740358016 0x1e9c07689131816 0x226c26480351d6e 0x244698307015a) (w 0x20e4000802d103e 0x2b400e800f10a2 0x3c40f80130002 0x3c7338009005a))) (q (q (w 0x2c00083d0803b 0x13fc02e4035801e 0xe7c19984508073 0x226c01c88cb1c0e) (w 0x2144009803500ca 0x3c00088791072 0xd600e800b0012 0x13fc32782f11241)) (q (w 0x29fc03f8c6a807b 0x22dc49587a711a6 0x29c325883910a2 0x5401a803d1c0e) (w 0xb440f8009003a 0x2c00780010026 0x3c00583d11ade 0x2292005c0090002))))) (q (q (q (q (w 0xe02007c00b061a 0x34ec4e3879d1d6e 0x22b401188a712de 0x3c01088a91122) (w 0x240008847105e 0x4c016800b102a 0xb9c1308564801f 0x1a04480893901c2)) (q (w 0x20bc456830715d2 0x91c01688150012 0x2c42388a9001e 0x22942e38089015a) (w 0xb400588150012 0x2ba44ee8558801f 0x8f40ef88ad12de 0x339c45384f51dde))) (q (q (w 0x8ec05689211912 0x4423882f035e 0xb400588150012 0x2ffa00ac00f0026) (w 0x356475b879d0baa 0x14c0e488a703ca 0x764548247015a 0x194a010c3071159)) (q (w 0x79401086631b7a 0x20543ef864f114e 0x277421f40238a32 0x229c456824715d2) (w 0x4c01188910072 0xb4000886f105e 0x54123800f0012 0x8e00588471152)))) (q (q (q (w 0x66c4808ec3056d 0x198c32986810582 0x840f282471abe 0x74011803d114e) (w 0x22a40078519002a 0x205441787df108e 0xb400480130016 0x2e0c380098002)) (q (w 0x3e12582490735 0x22009c0730011 0x7e46764015926a 0x322412a81e90556) (w 0x40d78b0f04d6 0xb5c00a80130022 0xb4004814b02a2 0x4c427086fe803b))) (q (q (w 0xc40fb83b11bca 0x66410c803d13fe 0x193c27f81ad0dd6 0x440a280011242) (w 0x54457e800b05ae 0x240a580150026 0x151422f4021805a 0x1bfc4ed80cb06a2)) (q (w 0x38417f83071d3e 0x1c1c30082eb13ee 0x13d42d485a51962 0x7940a88afd032a) (w 0x322413082531e02 0x4415e82b7005e 0x15bc00e82d70002 0x2c0ca80211e02))))))))) (q (q (q (q (q (q (q (q (w 0x54107801315fa 0x24016814b02a2 0x130c35285de8017 0x71c25e85450936) (w 0x156c79983970202 0x195450b897f087e 0x15bc005819b1b42 0x94c0108f0103ca)) (q (w 0x7416b80011d46 0x83c0098afd032a 0x24016814b02a2 0xb7c000c009000e) (w 0x260fa8000800f 0x2005c2750001 0x7fc00040138632 0x760858000802b))) (q (q (w 0x2010c1030001 0x41400040238212 0xc607f8000805b 0x201ac0fb0001) (w 0xbf4000403985f6 0x116003826e807b 0x2025c2770001 0xc6c000404d83c6)) (q (w 0x1560f8800080a7 0x202bc7430001 0x2e74000405b931e 0x1865d6800080bb) (w 0x2032c2010001 0x21ec00040698dca 0x1b664e800080d7 0x2037c0071929)))) (q (q (q (w 0x3234000407b8116 0x1fe229800080fb 0x2041cd110001 0x2384000408791ae) (w 0x23600381ea8117 0x2047c3550001 0x19ec00040919a2a 0x2866ed8000813b)) (q (w 0x2051c9930001 0x26ac00040ab849a 0x2d64dc80008163 0x205dc27b0001) (w 0x95c000402b8056 0x31e14980008183 0x2065cb3b0001 0x1c00240c38186))) (q (q (w 0x1e2898000800b 0x2069c6050001 0x98c00040d5823a 0x37e1a7800081b3) (w 0x2072c2bf0001 0x29dc00040e78d42 0x3b6140800081d7 0x2079c2870001)) (q (w 0x10e400040db81b6 0x3e6663800081eb 0x2062c0c50001 0x31ec00040fb9746) (w 0x3fe0a9800081fb 0x2080c6350001 0x73400040f781ee 0x41614e80008207))))) (q (q (q (q (w 0x2083c46f0001 0x58c00041098242 0x603c80008217 0x1ec03cc1fd0331) (w 0xe2412f407b81f6 0x14c08d87a50332 0x26a409d823703ba 0x125400d8a65015e)) (q (w 0x18e400e842f0072 0x37f400485011006 0x37a086cb75009a 0x2322087c2d50352) (w 0x7401c82ff1a16 0x17044a38e030f46 0x43c06380c30012 0x334086804d0032))) (q (q (w 0x2402580d88013 0xf2004c073021a 0x27403f804d0226 0x33741964073821e) (w 0x154048823d1112 0x15642688c9009a 0x2743ae825100ed 0x213426480551a9a)) (q (w 0x170470188971192 0x30c2818245021e 0x44039893480ab 0x33400480f300aa) (w 0x25742ce84a680ab 0x105419186dd12ce 0x21341cf84c919be 0x251c70188971192)))) (q (q (q (w 0x15400480c30b82 0x3340798503048a 0x135c422400d801a 0x1ba436f868b059a) (w 0x38417f89c9082a 0x21c081810b0006 0x12c06a834d0182 0x3bd479f40558186)) (q (w 0x40c07082ff1392 0x106402680b5010e 0x2402a850100ae 0x3406180d507c2) (w 0x1a0c26b405581e6 0xc07082ff059a 0x30404381030216 0x1ce061804b069a))) (q (q (w 0x41405a80e71649 0x352c085841903de 0x1404453806b00ae 0x154448884700e6) (w 0x30c06a810f0012 0x3da02ac0f3001a 0x4457e80f50062 0x3cc087800d00aa)) (q (w 0x3fc03740098012 0x2202ac13f001b 0x16546fa400981b6 0x1be0188afc80af) (w 0x6c2039c04d00f5 0x1dc3a3407b84e2 0x1c343df87c70f7a 0xc7a03fc7c90f9a)))))) (q (q (q (q (q (w 0x13401880bb03e6 0x1ec738408780e6 0x1ee0398009003a 0x2242ef80d705b9) (w 0x574409880f102a 0x3b403e85c50b86 0x212048c0e1048a 0x1e3c40784d100ae)) (q (w 0x207c40e88231026 0xc404885c51bf2 0x38403d801d010e 0x15e026800900e6) (w 0x1ca03dc09d00f1 0x31b202bc05700de 0x2aa037c979000a 0x41405b405380a6))) (q (q (w 0x174c049809f1752 0x14bc37a841f0ba2 0x1fc1f883f3139e 0x740128a3f01ce) (w 0x14c0bb82170cae 0xc1403d8079031a 0x1cc070800900ae 0xc544c84053809a)) (q (w 0x353c708811509de 0x1e1400e80e700fe 0x1e4370823d05de 0x2418280310006) (w 0x15c029804d00e6 0x1bc04440038466 0xc02680fa80a7 0x18c547864c80df)))) (q (q (q (w 0x177c77a84810d06 0xbfc297852b07e2 0x39c03e8657047a 0x7401284f300b6) (w 0x1ac0048031009a 0x38420c85bd0016 0xc14001806f011e 0x8c2012c00900ae)) (q (w 0x9457e81510026 0x15c001800b0b7a 0x6bc02080de8007 0xe06d80090006) (w 0x30fc046400998ea 0x6d41c28d5f040e 0x5f43ea400b848e 0x3bc074401382fe))) (q (q (w 0x37f400185c502ba 0xee400a8568804b 0x91c18a87248083 0x15e0278002809b) (w 0x10401c8223185d 0x10602e801d002a 0x16e17f8061028d 0x25744bf83bd094d)) (q (w 0xa2c34086830b2e 0x21b4093805b1abe 0x15c43e88410d1e 0x37a02dc0150006) (w 0x357202ec2d5035a 0x3814020800300b6 0x25541ba405b8006 0x10400387bd01ba))))) (q (q (q (q (w 0xc02e87cd002a 0x1ee43df87c9004a 0x140c084405b80b6 0x1a02dc05b00c3) (w 0x130c71284bd004e 0x7406285950bc6 0x12aa031c87710fa 0x2d9c2fc859701e2)) (q (w 0x21b405e81270536 0x100c1ca877500c6 0x1cfc38e84010a76 0x1b5c37487070e36) (w 0x21bc717804900ba 0x2104347887710e2 0x1a024c7d910fa 0x51c18981c503be))) (q (q (w 0x19741168927061e 0x146415080490d16 0x21f43ec887100ba 0x1e001868f1082) (w 0x13c00385c310d5 0x1e02d8003004a 0xc003804f128d 0x712003c0031c0a)) (q (w 0x1974063892703be 0xc3c18987890d16 0x1544026871b0d8a 0x1f342b7860f1b3a) (w 0xa843df8b5900ba 0x1f1c3dc87c10f5a 0x943da824700b6 0x146400180070f92)))) (q (q (q (w 0xf2003c007014a 0x1a012c4c1004e 0x170c0448061042e 0x187c10b884c807b) (w 0x14400340498b82 0xfcc30a8400809b 0x222401880391a4e 0x22942648cdb05fe)) (q (w 0x12446288c90ade 0x6444b803d1c06 0x13400385c10006 0xe67198002800f) (w 0x37a003c187000d 0xc5466d403d85ae 0x53c003404989b2 0x1c2e1805e809b))) (q (q (w 0x1e003802d009a 0x352026c0af0391 0x222028c00700ae 0x134001805b9b1a) (w 0x379c696404d800e 0x3bda026c003009a 0x54098405f80ae 0x18600384ff0162)) (q (w 0x354243803f0f91 0x1b12031c003000e 0x46d684c31042 0x35400180630f76) (w 0x18e3df8769000e 0x91c08181df0ca5 0x66c17f87c9063e 0x22c058818f031a))))))) (q (q (q (q (q (q (w 0x14403182c100ca 0xc00381510012 0x1252026c04d00c2 0xa3405e4063815e) (w 0x3842018063024e 0x254c09a8a291932 0x1a24473897f138a 0x2c1434086830d0e)) (q (w 0xc000868f1c5e 0x21c40048151000e 0x13443b887d10de 0x15c40787750136) (w 0x2b8202dc00300b6 0xc2ba80011d32 0x54402687cd000e 0x1ec416387bf0f72))) (q (q (w 0x25d402d87690012 0x16e028800980b6 0x42a882ff0161 0x1c06a80030aea) (w 0x18e003810b0f7e 0x1f245708a570839 0x18c3dd84870aea 0x16c3b487b50f7e)) (q (w 0x13400181510216 0x26003800901aa 0x3bf4026c007020d 0x1b417f8cde80b7) (w 0x1cec00d80270986 0x28a2031c0110046 0x27444e2855b0456 0xe7c1ba86dd0dc6)))) (q (q (q (w 0x21542b78063108a 0x210400380010be6 0x16c42780110006 0x16e423880b0012) (w 0x18e0a289ef02b5 0x2202dc05b12e5 0x10f2032c05b01f2 0x32a035c05b00c2)) (q (w 0xbfc0138cdf0986 0x8c07e80eb15a6 0x1ff2037c0070096 0x13d426489671596) (w 0x42c03780f5108a 0x1c428806b109e 0x121c02d88410012 0x1dc442380651086))) (q (q (w 0x196217808280b7 0xffc6bb83751331 0xbfc6af868912a6 0x16c001801101a6) (w 0x24032804d0002 0x1ae0268ef7000e 0x1ae035804d16e9 0x10dc2dd8aed1b59)) (q (w 0xe4453281dd0986 0x10bc39d80e30036 0x4400380030046 0x35bc02381da80df) (w 0x36b43448c9312a6 0x1ce1fe8011124e 0x1a542b787330aa1 0x1f4440b881d1046))))) (q (q (q (q (w 0x118c00182c70596 0x1e600380010022 0x1e1c3c0835f0ef1 0xc037807300f2) (w 0x146400380010022 0x2724011801a80df 0x35bc3948cdb0986 0x229c45680470eb2)) (q (w 0x4008800300de 0x2402d806b000e 0x35bc71286ec808f 0x25fc4e28a291922) (w 0x21dc58286830d0e 0x21bc3ba880f10fa 0x440358009008e 0x16c0038001048e))) (q (q (w 0x8d403640118006 0x6c53280270276 0x11e011842f0e76 0x3bdc03982c71c39) (w 0x161c038804707fe 0x16c00480010022 0x208a008c0070006 0xb1c4e2881d1452)) (q (w 0x121c256803f0dc6 0xfe29883fd048e 0x265c01f85cb101d 0x4404480630b06) (w 0x1ac001805b0012 0xfe16188888023 0xf4c0c7825916e1 0x5ec273831f068a)))) (q (q (q (w 0x32c09f842d0236 0x854013801f004a 0xc01180fd01d6 0x1c008804b0012) (w 0x224439482cc803f 0x27243418dad0f3a 0x38401a82c1065e 0x407282b9048e)) (q (w 0x3540258003015a 0x177a012c0070216 0x14ac2de878b17a2 0x34cc02e808b0332) (w 0x2d4280821501ea 0x3d4058802d0056 0x12c02d8009004a 0x18c00f80070022))) (q (q (w 0x35477f40098012 0x1c004801187c2 0x9610b8008803f 0x14c013c0190011) (w 0x241f080d5004a 0x7e00f8025800e 0x8dc2cf842b1949 0x10c3ae802b85c2)) (q (w 0xf8406a80030b92 0xac3a5402d800e 0xf8406a80030086 0x94004802d000e) (w 0x241f080d51c16 0x624022402b800e 0xdec6b38543055a 0x3b4c07886650df2)))))) (q (q (q (q (q (w 0x271409a833d1452 0x1a0434388e70cd2 0x17241638b050fc2 0xc12380070136) (w 0x128c66d402d8ade 0x14fc0c58a7b061e 0x2e476981e10a36 0x27444e28135067a)) (q (w 0x1a0434388e711f2 0x14f406440358ade 0x62c26480cf00ea 0xb2c1648313102a) (w 0x1c01a832f065a 0x1f442b78003048e 0x134c2c44035902e 0x10c099830f0816))) (q (q (w 0xefc30186b90c7e 0x14f428d853f03f6 0x271405c8a291da6 0x23e44ae89d112fe) (w 0xcbc34086830d0e 0x25c04c856f048e 0x156428d8ed2808b 0x195447c8a170e22)) (q (w 0xb2c16486030172 0xd404c8097008a 0xb43e888171036 0x35dc70e89990ade) (w 0x241f080d51e0a 0xac6968003000e 0x35400f8b750002 0x94003800907c2)))) (q (q (q (w 0x81200fc151004e 0x7c038800304f2 0x1c00483e101aa 0x8e0118532804b) (w 0x13bc2b683f31301 0xfc4bf89530bd2 0x2c140b586830d12 0xffc3f184c9058e)) (q (w 0x26646bb8e1d0b92 0xc0388efd0046 0x7c00483e101aa 0x42011c007004a) (w 0x460048025000e 0x1dc264803f19b5 0x8c7828d7707fe 0x1f8c12380271332))) (q (q (w 0x2400f83e101aa 0xc0088025000e 0x2a8c66d402b8b92 0xffc05984c91ade) (w 0x26640118f051aee 0x3543f18247004e 0x1c004801f07c2 0xac0018011004a)) (q (w 0x241f080d50466 0x6745d44009800e 0x162008c4c9026a 0x34b200fc4d912ae) (w 0x3845d4402380be 0x60c578802907e6 0x138a012c015076e 0x9404a84910852))))) (q (q (q (q (w 0xffc4cc80230992 0x240018b751aee 0x382c02680070082 0x634081831e8047) (w 0x2c410e8015031e 0x12c004800305ae 0x8e0118061000e 0x5408140258466)) (q (w 0x8c57e8025000e 0xe422c8972802b 0x15ec00d40238012 0x3bfa00dc021000e) (w 0x336c43e40238046 0x15c43b81471c4a 0x2400384590002 0x9e10280258006))) (q (q (w 0x13c044845910dd 0xc0138029932e 0x6c10240278012 0xf3c2734027804e) (w 0x18e42178a7300d2 0x14045ba802b800e 0x2fc6f3402d804e 0xc004842f14ca)) (q (w 0x2dd400385010c72 0x8c013802d0042 0xa543a54021802a 0x2400380030086) (w 0x1243c7804f101e 0x207440f88230006 0x1c04040239016 0x5401088150046)))) (q (q (q (w 0x2422c8c748043 0x8e01080530006 0x9600a802500a5 0x1ca44538cdb1151) (w 0xc4e48025115a 0x9600a80210046 0x336c3a982ff055d 0xc44368877036e)) (q (w 0x5c620804f024e 0x1c00484590002 0xa400a80530006 0x240018023004a) (w 0x84c01b40178042 0x4407081d300ce 0x5cc00180070002 0x1a02008c03b0012))) (q (q (w 0x249c20c81331656 0x4404a82a708f6 0x336c05f851105fe 0x132477b88af0f46) (w 0x13c2e4856f0092 0xffc4cc80b31aee 0x43b582471e0a 0xc0038009092e)) (q (w 0x5c02985011dfe 0x203a008c0150042 0x15bc6ce805308b2 0x2440f88230992) (w 0x5440e88131016 0x34466d40178006 0x91c41184c90ade 0x205c3e88007103e)))))))) (q (q (q (q (w 0x207440d80031026 0x444058815002e 0x3672008c0150042 0x116400d87b91966) (w 0x15d402489750f12 0xc00487c90f9a 0x443e387bf0f6a 0x443d88d2b002a)) (q (w 0x1f2200ac0510023 0xc0ef8653048e 0x1ef200bc2ff0336 0x5c05a801d000a) (w 0x23cc05887bb0216 0x1c0258009007a 0x1600880150f6a 0x1c05840118466))) (q (q (w 0x174007808a802b 0x44017800905a6 0x24d40038afd0006 0x28400a400f800a) (w 0x4406a800f009e 0x1c001800515fa 0x1c05489be800b 0x1243c7400f8012)) (q (w 0x462e5834312f2 0x244cb8a4b02da 0x25cc2c180030112 0x14026800f0112) (w 0x560b88100801f 0x215442281b70e9e 0xc423884f10a2 0x1200bc0050012)))) (q (q (q (w 0x2a4051401b8202 0x265a00ec0050012 0xc00e80890022 0x2400d816d002e) (w 0x3e0078005009a 0x812008c16d13dd 0x1c007881f0002 0x40a280548003)) (q (w 0x27bc0af4001800a 0x5e0198008801f 0x5600280150011 0x2a00dc0011dfd) (w 0x222414280710342 0x19746e4832d0026 0x45c374850b0d16 0x14796800309de))) (q (q (w 0x1944e483ff0012 0x153400280091e5a 0x400a83dd000e 0x36c2005c01b0006) (w 0xc00f80090022 0x2c008ce2b1ab2 0x1e1400d8003000a 0x541e88001002a)) (w 0x138006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1892534),(1,46),(2,158),(3,115),(4,152),(5,8670938088626516000800),(6,10671579169),(7,87971601711137),(8,38219645824550869103532776434040168480),(9,129206442180640),(10,145),(11,10671571089),(12,1794255),(21,124259512541340),(37,12282388594),(89,70730646931614497103020064),(488,113259362254895),(494,9664077871),(640,15705358563),(962,13825605713),(1009,15436529776),(1448,15772278865),(1466,15436791990),(1540,100617260572822),(1919,15436529728),(1942,118208171581593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568065 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x2dd40098b510015 0x2e00087e30002 0x24796802b0165 0xc3c280110a02) (w 0x40028eff07a2 0xc00a83dd0016 0x2c00080b28023 0x6001801507ba)) (q (w 0x600080190021 0x14000800d002d 0x140008145001e 0x12c0538c088003) (w 0x2400380050002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h7 h59 h69 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4029,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1071 u81 81),Z2021,Z3339⟩,⟨⟨Z462,(R Z4115 u112 112),Z462,Z462⟩,(R u18 Z1290 18),Z2223,Z3614⟩,⟨(R u69 Z653 69),Z1501,(R (R Z2537 u81 81) u97 97),Z3805⟩,⟨(R u18 (R u1 Z838 1) 18),Z1824,(R (R Z2800 u120 120) u126 126),Z3935⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4047,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1119 82),Z2071,Z3439⟩,⟨⟨Z525,(R Z4133 u112 112),Z525,Z525⟩,Z1341,Z2283,Z3649⟩,⟨Z717,Z1617,(R u59 Z2603 59),Z3849⟩,⟨Z935,(R Z1874 u5 5),(R u59 Z2928 59),Z3954⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z4067 u96 96),(R u7 Z307 7),(R u7 Z307 7)⟩,Z1187,(R u34 Z2126 34),Z3495⟩,⟨⟨Z588,(R Z4152 u126 126),Z588,Z588⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1720 34),Z2666,Z3881⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),(R u63 (R u59 Z3029 59) 63),Z3973⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4091,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1235,Z2166,Z3553⟩,⟨Z618,Z1453,(R (R Z2376 u112 112) u126 126),Z3760⟩,⟨Z792,Z1770,Z2733,(R Z3914 u120 120)⟩,⟨Z1027,Z1958,Z3197,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4034,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1087 18),Z2031,Z3378⟩,⟨⟨(R Z484 u2 2),Z4119,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1303 18),Z2236,Z3618⟩,⟨Z660,Z1507,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u18 Z891 18),(R u98 Z1829 98),Z2878,Z3940⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u71 71),Z4053,(R (R u69 Z244 69) u71 71),(R (R u69 Z244 69) u71 71)⟩,Z1129,Z2091,Z3456⟩,⟨⟨Z545,(R (R Z4137 u112 112) u120 120),Z545,Z545⟩,(R u59 Z1356 59),(R Z2298 u47 47),Z3665⟩,⟨Z721,(R (R Z1628 u31 31) u64 64),Z2623,Z3855⟩,⟨Z948,Z1881,Z2958,Z3958⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4071 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1192,(R u34 Z2134 34),Z3505⟩,⟨⟨Z594,(R Z4157 u126 126),Z594,Z594⟩,Z1406,Z2332,Z3725⟩,⟨Z779,(R u98 Z1737 98),(R u124 Z2693 124),Z3900⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),(R u63 (R u59 Z3036 59) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z4101 u126 126),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1248,(R u59 Z2180 59),Z3572⟩,⟨Z624,(R (R Z1471 u31 31) u61 61),Z2450,Z3764⟩,⟨Z796,Z1789,(R (R Z2750 u119 119) u125 125),Z3919⟩,⟨(R Z1046 u5 5),(R (R Z2005 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4039,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1095 18),(R (R Z2058 u112 112) u120 120),Z3399⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4124 u112 112),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1319 82),Z2253,Z3633⟩,⟨Z681,Z1514,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4057,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1156,(R (R Z2112 u73 73) u97 97),Z3463⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4142,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1370,Z2307,Z3682⟩,⟨(R u7 Z726 7),(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1888 69),(R (R Z2964 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R u7 (R Z322 u5 5) 7),(R (R Z4075 u96 96) u120 120),(R u7 (R Z322 u5 5) 7),(R u7 (R Z322 u5 5) 7)⟩,Z1202,(R u98 Z2148 98),Z3525⟩,⟨⟨Z598,(R Z4162 u120 120),Z598,Z598⟩,(R u124 Z1424 124),Z2339,Z3735⟩,⟨Z783,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2707,Z3904⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R u128 (R u124 Z3109 124) 128),Z3983⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4106,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1262,Z2198,Z3591⟩,⟨Z631,Z1481,(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z808,Z1799,Z2756,(R Z3925 u96 96)⟩,⟨Z1053,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3319,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4043,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1109 82),Z2064,Z3424⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,(R u82 Z1328 82),(R u124 Z2265 124),Z3641⟩,⟨Z707,Z1532,Z2594,Z3831⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1854,(R u59 Z2916 59),Z3950⟩⟩,⟨⟨⟨Z287,(R Z4061 u120 120),Z287,Z287⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2117,Z3488⟩,⟨⟨Z575,(R Z4146 u120 120),Z575,Z575⟩,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3696⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1714 34),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z970,(R u69 Z1898 69),(R Z2989 u60 60),Z3969⟩⟩,⟨⟨⟨Z395,Z4081,Z395,Z395⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2157 98),Z3540⟩,⟨Z614,(R u124 Z1436 124),Z2345,Z3745⟩,⟨Z787,Z1753,(R (R Z2722 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R u128 (R u124 Z3115 124) 128),Z3993⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4110 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3602⟩,⟨(R u69 Z646 69),(R (R Z1496 u95 95) u125 125),Z2511,Z3799⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1810 34),Z2767,Z3930⟩,⟨(R u69 Z1063 69),Z2016,Z3327,(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4030 u120 120),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1076,Z2025,Z3341⟩,⟨⟨Z463,Z4116,Z463,Z463⟩,(R u18 Z1297 18),Z2224,Z3615⟩,⟨Z654,Z1502,(R (R Z2538 u81 81) u97 97),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R (R Z2801 u120 120) u126 126),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4049 u126 126),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1120 82),Z2077,Z3445⟩,⟨⟨Z531,(R Z4134 u112 112),Z531,Z531⟩,(R u59 Z1345 59),Z2285,Z3654⟩,⟨Z718,Z1620,(R u59 Z2608 59),Z3850⟩,⟨Z936,(R Z1875 u5 5),Z2946,Z3955⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4068 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1189,(R u34 Z2128 34),Z3496⟩,⟨⟨Z590,Z4153,Z590,Z590⟩,Z1395,Z2329,Z3719⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R Z2671 u60 60),Z3895⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R u63 (R u59 Z3030 59) 63),Z3974⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4093,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1236,Z2170,Z3559⟩,⟨Z619,Z1455,(R (R Z2378 u112 112) u126 126),Z3761⟩,⟨Z793,Z1777,Z2745,Z3915⟩,⟨Z1032,(R u7 Z1962 7),(R (R Z3198 u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4035 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1088 18),Z2033,Z3384⟩,⟨⟨Z497,(R Z4120 u120 120),Z497,Z497⟩,(R u18 Z1305 18),Z2241,Z3619⟩,⟨(R u69 Z664 69),Z1509,(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64),Z3941⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,(R u7 Z1132 7),Z2093,Z3458⟩,⟨⟨Z548,(R Z4138 u112 112),Z548,Z548⟩,(R u59 Z1357 59),(R (R Z2299 u47 47) u61 61),Z3668⟩,⟨Z722,(R (R Z1629 u31 31) u64 64),Z2624,Z3856⟩,⟨Z950,(R u69 Z1882 69),(R (R Z2959 u123 123) u125 125),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4072 u96 96),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1197,(R u34 Z2135 34),Z3517⟩,⟨⟨Z595,(R Z4158 u120 120),Z595,Z595⟩,Z1411,Z2333,Z3726⟩,⟨Z780,(R u98 Z1739 98),(R Z2696 u120 120),Z3901⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u63 (R u59 Z3037 59) 63),Z3978⟩⟩,⟨⟨⟨Z405,Z4103,Z405,Z405⟩,Z1254,(R u59 Z2184 59),Z3579⟩,⟨Z625,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z797,(R (R Z1794 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z3922⟩,⟨(R Z1048 u5 5),(R (R Z2006 u71 71) u111 111),(R Z3203 u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨Z184,Z4040,Z184,Z184⟩,(R u82 Z1103 82),(R (R Z2061 u112 112) u120 120),Z3405⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4125,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1322 82),(R u124 Z2257 124),Z3635⟩,⟨Z694,Z1515,(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z2912,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4058,(R u69 Z277 69),(R u69 Z277 69)⟩,(R (R Z1176 u71 71) u95 95),(R (R Z2114 u73 73) u97 97),Z3464⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4143,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1375,Z2309,Z3684⟩,⟨(R u7 Z735 7),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,Z2965,Z3965⟩⟩,⟨⟨⟨(R u7 (R Z323 u5 5) 7),(R Z4076 u96 96),(R u7 (R Z323 u5 5) 7),(R u7 (R Z323 u5 5) 7)⟩,Z1205,(R u98 Z2151 98),Z3536⟩,⟨⟨Z599,(R (R Z4164 u120 120) u126 126),Z599,Z599⟩,Z1428,Z2341,Z3738⟩,⟨Z784,Z1746,Z2710,Z3906⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),(R u128 (R u124 Z3110 124) 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,Z2200,Z3594⟩,⟨Z634,Z1490,(R Z2461 u64 64),Z3784⟩,⟨Z814,(R u34 Z1801 34),Z2757,Z3926⟩,⟨(R u69 Z1057 69),Z2011,Z3321,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4044,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1113 82),Z2065,Z3427⟩,⟨⟨Z518,(R Z4129 u120 120),Z518,Z518⟩,(R u82 Z1331 82),(R u124 Z2269 124),Z3642⟩,⟨Z713,Z1534,(R u59 Z2596 59),Z3832⟩,⟨Z917,Z1855,Z2922,Z3951⟩⟩,⟨⟨⟨Z288,Z4062,Z288,Z288⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3489⟩,⟨⟨Z581,Z4147,Z581,Z581⟩,(R Z1391 u123 123),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1715 34),Z2647,Z3877⟩,⟨(R u18 Z972 18),(R Z1899 u97 97),(R u124 Z2994 124),Z3970⟩⟩,⟨⟨⟨Z396,Z4083,Z396,Z396⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2160 98),Z3542⟩,⟨Z615,(R u124 Z1440 124),Z2351,Z3756⟩,⟨Z789,Z1764,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R u128 (R u124 Z3116 124) 128),Z3995⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2219 u111 111) u123 123),Z3603⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),Z2512,Z3800⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1811 34),Z2768,(R Z3931 u112 112)⟩,⟨Z1064,Z2017,Z3328,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4031,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1077 18),Z2028,Z3352⟩,⟨⟨Z475,Z4117,Z475,Z475⟩,(R u18 Z1299 18),Z2228,Z3616⟩,⟨(R u69 Z658 69),Z1503,(R (R Z2539 u81 81) u97 97),Z3808⟩,⟨(R u18 Z886 18),(R u98 Z1827 98),(R (R Z2805 u120 120) u126 126),Z3937⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z4050 u96 96),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1121 82),Z2083,Z3451⟩,⟨⟨Z536,(R Z4135 u112 112),Z536,Z536⟩,(R u59 Z1350 59),Z2294,Z3661⟩,⟨Z719,Z1623,(R u59 Z2609 59),Z3852⟩,⟨Z938,(R Z1877 u5 5),Z2947,Z3956⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4069 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1190,(R u34 Z2131 34),Z3498⟩,⟨⟨Z591,(R Z4154 u120 120),Z591,Z591⟩,Z1399,Z2330,Z3721⟩,⟨Z777,(R u98 Z1735 98),(R u124 Z2681 124),Z3896⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R u63 (R u59 Z3031 59) 63),Z3975⟩⟩,⟨⟨⟨(R Z402 u71 71),(R Z4095 u120 120),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1242,(R u59 Z2173 59),Z3560⟩,⟨Z621,(R (R Z1469 u31 31) u61 61),(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨Z794,Z1778,(R (R Z2747 u119 119) u125 125),(R Z3917 u126 126)⟩,⟨Z1038,(R u7 Z1971 7),(R (R Z3199 u61 61) u64 64),(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z150,Z4036,Z150,Z150⟩,(R u18 Z1089 18),Z2041,Z3385⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,(R u18 Z1306 18),(R Z2247 u60 60),Z3620⟩,⟨(R Z667 u73 73),Z1510,(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4055,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u7 Z1135 7),Z2096,Z3460⟩,⟨⟨Z557,(R (R Z4140 u112 112) u126 126),Z557,Z557⟩,(R Z1362 u31 31),(R (R Z2300 u47 47) u61 61),Z3670⟩,⟨Z723,(R (R Z1630 u31 31) u64 64),Z2630,Z3857⟩,⟨Z952,Z1886,(R (R Z2960 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u7 Z319 7),(R Z4073 u96 96),(R u7 Z319 7),(R u7 Z319 7)⟩,Z1198,(R u34 Z2137 34),Z3521⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,(R Z1418 u60 60),Z2335,Z3729⟩,⟨Z781,(R u98 Z1740 98),Z2700,Z3902⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R (R u59 Z3042 59) u60 60),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1259,(R u59 Z2186 59),Z3582⟩,⟨Z628,Z1478,(R (R Z2458 u47 47) u64 64),Z3767⟩,⟨Z804,(R (R Z1795 u67 67) u97 97),Z2753,Z3923⟩,⟨Z1051,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3317,Z4018⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4041 u112 112),Z185,Z185⟩,(R u82 Z1107 82),(R (R Z2062 u112 112) u120 120),Z3417⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,(R u82 Z1323 82),Z2258,Z3637⟩,⟨Z695,Z1516,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u82 Z912 82),Z1850,(R u59 Z2914 59),Z3947⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4059,(R u69 Z281 69),(R u69 Z281 69)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3465⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4144,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1381,Z2311,Z3686⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3873⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1893 69),Z2971,(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z353,(R (R Z4078 u96 96) u126 126),Z353,Z353⟩,Z1211,(R u98 Z2152 98),Z3538⟩,⟨⟨Z600,(R Z4166 u126 126),Z600,Z600⟩,(R u124 Z1429 124),Z2343,Z3739⟩,⟨Z785,Z1751,Z2719,Z3907⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u124 Z3113 124),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,Z2205,Z3595⟩,⟨Z637,(R Z1494 u95 95),Z2488,Z3793⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1802 34),Z2761,Z3928⟩,⟨Z1058,Z2013,Z3323,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4045,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1114 82),Z2068,Z3432⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,(R u82 Z1332 82),(R Z2271 u112 112),Z3644⟩,⟨Z715,(R (R Z1548 u96 96) u126 126),Z2598,Z3847⟩,⟨Z922,Z1860,(R u59 Z2926 59),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4064 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,(R u34 Z2122 34),Z3491⟩,⟨⟨Z586,Z4148,Z586,Z586⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1716 34),Z2653,Z3878⟩,⟨(R u18 Z974 18),Z1905,(R u124 Z2995 124),Z3971⟩⟩,⟨⟨⟨Z398,(R Z4085 u112 112),Z398,Z398⟩,(R (R Z1233 u96 96) u120 120),(R u98 Z2161 98),Z3543⟩,⟨Z616,(R Z1441 u96 96),Z2362,Z3758⟩,⟨Z790,Z1768,(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨Z1021,(R u98 Z1950 98),(R u124 Z3117 124),Z3997⟩⟩,⟨⟨⟨Z429,(R Z4113 u126 126),Z429,Z429⟩,(R (R Z1286 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3604⟩,⟨Z648,(R (R Z1499 u95 95) u125 125),Z2513,Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2778,Z3932⟩,⟨(R u69 Z1065 69),Z2019,Z3335,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4033 u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1081 18),Z2030,Z3357⟩,⟨⟨(R Z483 u2 2),Z4118,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u18 Z1302 18),Z2230,Z3617⟩,⟨(R u69 Z659 69),Z1504,Z2541,Z3809⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2875,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4051,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1126,Z2088,Z3452⟩,⟨⟨Z544,(R Z4136 u112 112),Z544,Z544⟩,(R u59 Z1351 59),(R (R Z2297 u47 47) u61 61),Z3663⟩,⟨Z720,(R Z1627 u31 31),(R Z2617 u55 55),Z3854⟩,⟨Z941,Z1880,Z2948,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4070 u96 96) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1191,(R u34 Z2132 34),Z3500⟩,⟨⟨Z593,Z4155,Z593,Z593⟩,Z1400,Z2331,Z3724⟩,⟨Z778,(R u98 Z1736 98),(R u124 Z2682 124),Z3897⟩,⟨(R u18 Z986 18),(R u34 Z1917 34),(R u63 (R u59 Z3035 59) 63),Z3976⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4097,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1247,(R u59 Z2178 59),Z3561⟩,⟨Z622,(R (R Z1470 u31 31) u61 61),(R (R Z2381 u112 112) u126 126),Z3763⟩,⟨Z795,Z1780,(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨(R Z1044 u5 5),(R (R Z1979 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨Z159,Z4038,Z159,Z159⟩,(R u18 Z1094 18),Z2044,Z3388⟩,⟨⟨Z501,(R Z4123 u126 126),Z501,Z501⟩,(R u82 Z1316 82),(R u124 Z2252 124),Z3632⟩,⟨Z671,Z1513,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z4056 u112 112),(R u69 Z275 69),(R u69 Z275 69)⟩,(R (R Z1151 u31 31) u55 55),Z2102,Z3462⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4141,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1369,(R (R Z2302 u47 47) u61 61),Z3680⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),Z2636,Z3861⟩,⟨Z961,(R u69 Z1887 69),(R (R Z2961 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z4074 u96 96),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1200,(R u98 Z2145 98),Z3524⟩,⟨⟨Z597,(R Z4161 u126 126),Z597,Z597⟩,Z1423,Z2337,Z3733⟩,⟨Z782,(R u98 Z1742 98),Z2706,(R Z3903 u96 96)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R u128 (R u124 Z3108 124) 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4105 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,(R Z2192 u47 47),Z3589⟩,⟨Z630,Z1479,(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z805,(R (R Z1796 u67 67) u97 97),Z2755,Z3924⟩,⟨(R u69 Z1052 69),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3318,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4042,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u82 Z1108 82),(R (R Z2063 u112 112) u120 120),Z3420⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,(R u82 Z1325 82),(R u124 Z2259 124),Z3639⟩,⟨Z701,Z1525,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 Z914 82),Z1852,(R u59 Z2915 59),Z3949⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4060,(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2116 u73 73) u97 97),Z3467⟩,⟨⟨Z565,(R Z4145 u120 120),Z565,Z565⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨(R (R Z969 u67 67) u81 81),(R u69 Z1894 69),Z2972,Z3967⟩⟩,⟨⟨⟨Z379,Z4079,Z379,Z379⟩,Z1214,(R u98 Z2154 98),Z3539⟩,⟨Z613,(R u124 Z1430 124),Z2344,Z3741⟩,⟨Z786,Z1752,(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),(R u128 (R u124 Z3114 124) 128),Z3989⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4109,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,Z2211,Z3596⟩,⟨(R Z639 u5 5),(R (R Z1495 u95 95) u125 125),Z2499,Z3794⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1803 34),Z2762,Z3929⟩,⟨(R u69 Z1059 69),Z2014,Z3325,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4046 u120 120),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1115 82),Z2070,Z3434⟩,⟨⟨Z522,(R Z4132 u126 126),Z522,Z522⟩,Z1337,Z2276,Z3647⟩,⟨Z716,(R (R Z1552 u96 96) u126 126),(R u59 Z2602 59),Z3848⟩,⟨Z924,Z1866,(R u59 Z2927 59),Z3953⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4065 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,(R u34 Z2125 34),Z3493⟩,⟨⟨Z587,(R Z4151 u126 126),Z587,Z587⟩,(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3706⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1719 34),Z2654,Z3879⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R Z3016 u126 126),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z399,Z4088,Z399,Z399⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2163 98),Z3546⟩,⟨Z617,Z1447,Z2364,Z3759⟩,⟨Z791,Z1769,Z2732,Z3913⟩,⟨Z1023,Z1955,(R u124 (R Z3121 u123 123) 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z460,Z4114,Z460,Z460⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨(R u69 Z652 69),Z1500,Z2525,Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2789,Z3934⟩,⟨(R u69 Z1069 69),Z2020,Z3337,Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
