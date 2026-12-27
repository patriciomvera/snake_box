import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3440987) (lf 548875) (lf 548875)) (node (lf 35736342749213) (lf 16242262130) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472885) (lf 123709890928797)) (node (node (lf 112711552966797) (lf 15436218384) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774343) (lf 14564270279) (lf 9150666052578913616040)) (node (node (lf 15944596496403) (lf 12483584058) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 63228026200147) (lf 139104664330421)) (node (node (lf 32437539397651) (lf 117660629778496) (lf 32437539397651) (lf 32437539397651)) (lf 12416639143) (lf 66526963769417) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3228009) (lf 4765048839) (lf 4765048839)) (lf 53330676293657) (lf 1499295) (lf 1585320401323098192)) (node (node (lf 96217938927759) (lf 123155503644696) (lf 96217938927759) (lf 96217938927759)) (lf 11879653513) (lf 129207314768011) (lf 139104127639725)) (node (node (lf 30238650327059) (lf 16241680498) (lf 30238650327059) (lf 30238650327059)) (lf 32439284424723) (lf 981902380739747986) (lf 136905574121688)) (node (node (lf 120407060603019) (lf 1916995) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023577) (lf 136903762026649) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (lf 106113677861009) (lf 614467) (lf 133606435250403)) (node (node (lf 97317584773261) (lf 119857237147676) (lf 97317584773261) (lf 97317584773261)) (lf 3288703019) (lf 13758980237) (lf 1990771)) (node (node (lf 118209782145171) (lf 1966254) (lf 118209782145171) (lf 118209782145171)) (lf 8929061901273685835922) (lf 14832836821) (lf 139104597409980)) (node (node (lf 86322065875085) (lf 15369715802) (lf 86322065875085) (lf 86322065875085)) (lf 9150449853405433594024) (lf 121510733373595) (lf 3350935))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (lf 434221) (lf 127008023060679) (lf 127558852821190)) (node (node (lf 3422740499) (lf 117658348077086) (lf 3422740499) (lf 3422740499)) (lf 15906218125) (lf 6510223437) (lf 66528306159701)) (node (node (lf 101715094462601) (lf 136351656640566) (lf 101715094462601) (lf 101715094462601)) (lf 16443187381) (lf 118761685926086) (lf 3547567)) (node (node (lf 1302559) (lf 1884389) (lf 1302559) (lf 1302559)) (lf 35738222026805) (lf 68725987057741) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 16644964472) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971869) (lf 139103053717661)) (node (node (lf 1171471) (lf 136349106503696) (lf 1171471) (lf 1171471)) (lf 6715398561535624495238) (lf 15638077641) (lf 129207851638955)) (node (node (lf 86321931657363) (lf 14362632278) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 102157552558725185994768402) (lf 9298262528114529304756)) (node (node (lf 32437673615379) (lf 15369502784) (lf 32437673615379) (lf 32437673615379)) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (lf 123705863954589) (lf 35738222010417) (lf 123709890961617)) (node (node (lf 783713206178758790) (lf 16107372568) (lf 783713206178758790) (lf 783713206178758790)) (lf 15637749897) (lf 128657491845258) (lf 132507057627309)) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (lf 92484965266054652776169490) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 120409073901723) (lf 119861129461846) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 136903761928345) (lf 3309875))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 7084274890716363292816) (lf 696397) (lf 827491)) (node (node (lf 114910844690577) (lf 15704752156) (lf 114910844690577) (lf 114910844690577)) (lf 3288702989) (lf 15906611405) (lf 1666395641519685682)) (node (node (lf 6715326495144419672198) (lf 102266795671606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852171315) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 103914654638221) (lf 133055537627226) (lf 103914654638221) (lf 103914654638221)) (lf 1414163272302936090) (lf 120960977551514) (lf 3473729))) (node (node (node (lf 11476787339) (lf 9663963152) (lf 11476787339) (lf 11476787339)) (lf 1482915) (lf 117661167575174) (lf 1908841)) (node (node (lf 5570453523) (lf 15369224222) (lf 5570453523) (lf 5570453523)) (lf 11879702695) (lf 132506252353741) (lf 112434528969722038816768052)) (node (node (lf 119307280490633) (lf 117660227125306) (lf 119307280490633) (lf 119307280490633)) (lf 9002857885867424759956) (lf 118761685827734) (lf 3522833)) (node (node (lf 17044242358287) (lf 1966309) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3277139)))) (node (node (node (node (lf 89070240874630) (lf 3490145) (lf 89070240874630) (lf 89070240874630)) (node (lf 18143888220177) (lf 138555109113976) (lf 18143888220177) (lf 18143888220177)) (lf 1581243) (lf 9298167940976811344028)) (node (node (lf 1140973575) (lf 10939990040) (lf 1140973575) (lf 1140973575)) (lf 3825606697) (lf 15638012041) (lf 1062978719843958954)) (node (node (lf 954862087250813074) (lf 15033720928) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607913) (lf 133605092925651) (lf 1693419988130267224)) (node (node (lf 50031738707979) (lf 133053792796736) (lf 50031738707979) (lf 50031738707979)) (lf 35737953558581) (lf 123709622509769) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (lf 123705863954577) (lf 1441187618913452064) (lf 123709823844560)) (node (node (lf 82209907429036952849072140) (lf 86871887822876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129204361732267) (lf 6241787981) (lf 132507057856689)) (node (node (lf 100615582834835) (lf 1425475) (lf 100615582834835) (lf 100615582834835)) (lf 133603213615283) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 8043618172539944263826) (lf 15436791894) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 106115288703129) (lf 9150593986187708924056) (lf 3506487))) (node (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (lf 417827) (lf 1876169) (lf 1876195)) (node (node (lf 7674638256168252850316) (lf 138548935098396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686315) (lf 663627) (lf 134706483585203)) (node (node (lf 48932092911641) (lf 119858981978166) (lf 48932092911641) (lf 48932092911641)) (lf 4094074901) (lf 1540279456911474758) (lf 3227907)) (node (node (lf 121508719730837) (lf 15369764960) (lf 121508719730837) (lf 121508719730837)) (lf 12685107355) (lf 53332555817045) (lf 3178821))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 1482925) (lf 4899528713) (lf 132506789404841)) (node (node (lf 14161191059) (lf 133051511095326) (lf 14161191059) (lf 14161191059)) (lf 792729753094504590) (lf 123709085524113) (lf 136905641320661)) (node (node (lf 7969822190145161576596) (lf 15369453626) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437233557518980268054) (lf 66526426882133) (lf 3211543)) (node (node (lf 1288046537603203086) (lf 16912449637) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 68723839311901) (lf 139103322218715) (lf 3408215)))) (node (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (lf 53328528777233) (lf 1532087) (lf 1843297)) (node (node (lf 87420906365067) (lf 105563317338136) (lf 87420906365067) (lf 87420906365067)) (lf 11879653543) (lf 6107521035) (lf 139104396091627)) (node (node (lf 17044108140551) (lf 1917091) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497320616) (lf 133605361377491) (lf 13872496542763149099064)) (node (node (lf 120407194837147) (lf 14630469699) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 119311441666201) (lf 3162407))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (lf 123705863938201) (lf 12953526433) (lf 123709555343520)) (node (node (lf 97316511015049) (lf 102265050841116) (lf 97316511015049) (lf 97316511015049)) (lf 129204361715851) (lf 6241755149) (lf 1085497268139327664)) (node (node (lf 118208171548823) (lf 1425509) (lf 118208171548823) (lf 118208171548823)) (lf 133603213598867) (lf 14564368595) (lf 139104664527037)) (node (node (lf 85837127663781805736280084) (lf 136353804124246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184553) (lf 1558296054712582170) (lf 3440955))) (node (node (node (lf 5033287691) (lf 3416479) (lf 5033287691) (lf 5033287691)) (lf 1466531) (lf 125358554317000) (lf 128108608643271)) (node (node (lf 1543675923) (lf 100066161770526) (lf 1543675923) (lf 1543675923)) (lf 11879686285) (lf 614415) (lf 134156727763122)) (node (node (lf 84122774184073) (lf 15436529718) (lf 84122774184073) (lf 84122774184073)) (lf 12148170901) (lf 119311441748167) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 133055940280416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824107) (lf 68725718605909) (lf 3293509))) (node (node (node (lf 9887797121271134789642) (lf 119856431841296) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1368103) (lf 7047159881) (lf 136905372803241)) (node (node (lf 12013756563) (lf 1425571) (lf 12013756563) (lf 12013756563)) (lf 1369121227708629008) (lf 1008921229187940496) (lf 134706483601589)) (node (node (lf 1269787) (lf 133053390143546) (lf 1269787) (lf 1269787)) (lf 1396146124410372118) (lf 66526426882121) (lf 3522841)) (node (node (lf 720663361889681550) (lf 16242229362) (lf 720663361889681550) (lf 720663361889681550)) (lf 103916399599773) (lf 139103053766861) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3490139) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 53328528793629) (lf 16644915320) (lf 53328528793629) (lf 53328528793629)) (lf 106115557073053) (lf 139103322218701)) (node (node (lf 774704907479523466) (lf 15704653840) (lf 774704907479523466) (lf 774704907479523466)) (lf 127005875364007) (lf 15638012103) (lf 130307900334283)) (node (node (lf 46731190542357) (lf 12885426211) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 63228026216531) (lf 9298276040563618513108)) (node (node (lf 50029725442067) (lf 119859653066816) (lf 50029725442067) (lf 50029725442067)) (lf 12416639127) (lf 53332287234073) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (lf 53330676293649) (lf 1433759) (lf 1585320401323098144)) (node (node (lf 711647915559436422) (lf 15369175064) (lf 711647915559436422) (lf 711647915559436422)) (lf 15637815465) (lf 128657491853515) (lf 130307900154029)) (node (node (lf 47830836371475) (lf 16643981347) (lf 47830836371475) (lf 47830836371475)) (lf 63225878470707) (lf 1089988771796639890) (lf 136905574121656)) (node (node (lf 120409073885339) (lf 1966147) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 136904298930377) (lf 3211569))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (lf 123705863905425) (lf 680003) (lf 1053968771944571042)) (node (node (lf 114909770817677) (lf 123155772080156) (lf 114909770817677) (lf 114909770817677)) (lf 3020251149) (lf 14832771277) (lf 64329148424243)) (node (node (lf 118208171532423) (lf 16241770610) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 16443449557) (lf 139104597278908)) (node (node (lf 103914386186389) (lf 15436824666) (lf 103914386186389) (lf 103914386186389)) (lf 1531963) (lf 120960977617098) (lf 3375425))) (node (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (lf 10773348927599370633250) (lf 118210990497927) (lf 127558852821158)) (node (node (lf 5570224147) (lf 119857371365406) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486540) (lf 6510223433) (lf 66528306159669)) (node (node (lf 119307280507017) (lf 138550679928886) (lf 119307280507017) (lf 119307280507017)) (lf 12685058197) (lf 972895731106496662) (lf 3383707)) (node (node (lf 18144022454295) (lf 1917029) (lf 18144022454295) (lf 18144022454295)) (lf 35738222026797) (lf 53332555702301) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 35736342749201) (lf 16913399932) (lf 35736342749201) (lf 35736342749201)) (lf 139100905906333) (lf 139103053652125)) (node (node (lf 17043571204107) (lf 138548129792016) (lf 17043571204107) (lf 17043571204107)) (lf 1384489) (lf 14027399305) (lf 129758144512202)) (node (node (lf 117108257235091) (lf 14630469667) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 102158438002440724053245970) (lf 9298276040562678857908)) (node (node (lf 32437673615371) (lf 15436611648) (lf 32437673615371) (lf 32437673615371)) (lf 12282290327) (lf 123709622509781) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (lf 88521357598865) (lf 35738222010401) (lf 123709890961569)) (node (node (lf 1187857) (lf 133051108442136) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 47832446984199) (lf 12215238710) (lf 47832446984199) (lf 47832446984199)) (lf 92487031301390908245950482) (lf 6241820755) (lf 2072701)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 9150593986187843240136) (lf 3359031))) (node (node (node (lf 900812294115631238) (lf 3473785) (lf 900812294115631238) (lf 900812294115631238)) (lf 8265006124671624773784) (lf 11953940565911115726914) (lf 860261)) (node (node (lf 6493974569610265067656) (lf 16107405340) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 14832738445) (lf 1666395090623021106)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094107701) (lf 16443416725) (lf 3162371)) (node (node (lf 121508719763613) (lf 136354072559706) (lf 121508719763613) (lf 121508719763613)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3506497))) (node (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (lf 1417385) (lf 126457260597382) (lf 1621353596925313064)) (node (node (lf 10134659219) (lf 15436333086) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 123709085556881) (lf 112434676543674628493180980)) (node (node (lf 119309428007049) (lf 119859250413626) (lf 119309428007049) (lf 119309428007049)) (lf 1499191) (lf 118211594469526) (lf 3178773)) (node (node (lf 1288047087694594070) (lf 16242221170) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3293523)))) (node (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 35736342732825) (lf 1581239) (lf 9298167940976811278492)) (node (node (lf 2080514063) (lf 11678187544) (lf 2080514063) (lf 2080514063)) (lf 3288670217) (lf 8560262142083443769480) (lf 129207784521898)) (node (node (lf 954862087519248530) (lf 1884195) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030800529) (lf 118211795902611) (lf 1693419988130267192)) (node (node (lf 85232590957988797898440714) (lf 136352327729216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558569) (lf 136904298930391) (lf 3260709))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (lf 123708011454623) (lf 1441187618913386528) (lf 1013430876934635680)) (node (node (lf 82209907429036952849072136) (lf 10940022812) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129205167038635) (lf 7315529805) (lf 132507057660081)) (node (node (lf 118207768879251) (lf 14362722390) (lf 118207768879251) (lf 118207768879251)) (lf 133602810945683) (lf 5973385237) (lf 1711436585662906428)) (node (node (lf 8043618172539944263818) (lf 15705227350) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 136902151184565) (lf 1794139) (lf 3522871))) (node (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (lf 811043) (lf 1745101) (lf 1908965)) (node (node (lf 7674638256168252850312) (lf 10603487262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12684992683) (lf 663623) (lf 133605898215603)) (node (node (lf 84628054252200188107210772) (lf 123157516910646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7852236853) (lf 1540279456911474710) (lf 3260675)) (node (node (lf 121508719730829) (lf 15436873824) (lf 121508719730829) (lf 121508719730829)) (lf 103916399648939) (lf 53332555817037) (lf 3195205))) (node (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1876141) (lf 5973352521) (lf 136904835915977)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 132505178546321) (lf 136905641320629)) (node (node (lf 7969822186296669536392) (lf 15436562490) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674501828646) (lf 53332287348809) (lf 3375385)) (node (node (lf 10805829787) (lf 16913309820) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 123709890977949) (lf 3424599)))) (node (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (lf 53330676293661) (lf 1532079) (lf 53332555800609)) (node (node (lf 96216999387275) (lf 10201096216) (lf 96216999387275) (lf 96216999387275)) (lf 12416524455) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 30238650343447) (lf 1966115) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 120410953375891) (lf 136905641238745)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 136903762043033) (lf 3309863))) (node (node (node (lf 13745036271623) (lf 3539315) (lf 13745036271623) (lf 13745036271623)) (lf 106113677893777) (lf 12953460897) (lf 1013430876934635680)) (node (node (lf 114908697059465) (lf 105563585773596) (lf 114908697059465) (lf 114908697059465)) (lf 129205167022219) (lf 14027432139) (lf 132506990543024)) (node (node (lf 118207768879239) (lf 1876142) (lf 118207768879239) (lf 118207768879239)) (lf 6863008549520194945170) (lf 14832804051) (lf 139104664395965)) (node (node (lf 85837127663781805736280076) (lf 138552827412566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184537) (lf 1558295504352788506) (lf 3473723))) (node (node (node (lf 2885902347) (lf 3441021) (lf 2885902347) (lf 2885902347)) (lf 1859747) (lf 1630279) (lf 128108608643239)) (node (node (lf 1812111379) (lf 102265185058846) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 581647) (lf 133605831098546)) (node (node (lf 101715094462613) (lf 15704965174) (lf 101715094462613) (lf 101715094462613)) (lf 16443154611) (lf 119311441748119) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 68725718605901) (lf 3342661))) (node (node (node (lf 86321394720907) (lf 123154966773776) (lf 86321394720907) (lf 86321394720907)) (lf 1324080283297005574) (lf 7047028745) (lf 132506789159081)) (node (node (lf 14161240211) (lf 12214255651) (lf 14161240211) (lf 14161240211)) (lf 97318524526737) (lf 1080978823225868432) (lf 139104933028053)) (node (node (lf 17044376608779) (lf 136351925076026) (lf 17044376608779) (lf 17044376608779)) (lf 12416639155) (lf 66526426882073) (lf 3244315)) (node (node (lf 1318945) (lf 16644882552) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 121510733389981) (lf 3293529))))) (node (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 18144022437905) (lf 16913350780) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472877) (lf 123709890863261)) (node (node (lf 918828891648401546) (lf 16107307024) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338427527) (lf 13490512009) (lf 130307900334251)) (node (node (lf 10182981059645284720658) (lf 12886237248) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132504104607919) (lf 63227757748243) (lf 9298276040563618513076)) (node (node (lf 32437539397643) (lf 123158187999296) (lf 32437539397643) (lf 32437539397643)) (lf 12282388647) (lf 66526963769369) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (lf 88521357631641) (lf 864793395251757214) (lf 1585320401323032608)) (node (node (lf 783713206245908618) (lf 15436283928) (lf 783713206245908618) (lf 783713206245908618)) (lf 12416524425) (lf 119860459298954) (lf 139104396091597)) (node (node (lf 30238650327047) (lf 16644333688) (lf 30238650327047) (lf 30238650327047)) (lf 63225610002451) (lf 1089990970819895442) (lf 136905573990584)) (node (node (lf 120407194820755) (lf 16643981379) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 123709622395033) (lf 3162419))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (lf 123708011454617) (lf 811075) (lf 1089997568963535010)) (node (node (lf 114910844559501) (lf 15369207836) (lf 114910844559501) (lf 114910844559501)) (lf 7315234859) (lf 15906513101) (lf 1666395641519816786)) (node (node (lf 118209782210711) (lf 16644423800) (lf 118209782210711) (lf 118209782210711)) (lf 3825639475) (lf 14564368533) (lf 139104060407996)) (node (node (lf 103914386186381) (lf 15705260122) (lf 103914386186381) (lf 103914386186381)) (lf 1414163272303001642) (lf 990912328639266970) (lf 3408193))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 1384611) (lf 127007083520135) (lf 127558852591782)) (node (node (lf 3422773267) (lf 123155906297886) (lf 3422773267) (lf 3422773267)) (lf 97318524510375) (lf 6510223377) (lf 68727329415253)) (node (node (lf 119309428007063) (lf 105565599039546) (lf 119309428007063) (lf 119309428007063)) (lf 16443220149) (lf 118761685926038) (lf 3178765)) (node (node (lf 18144022454287) (lf 1917157) (lf 18144022454287) (lf 18144022454287)) (lf 35738222026781) (lf 68725987057693) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 53328528793617) (lf 136355683172466) (lf 53328528793617) (lf 53328528793617)) (lf 7084401006900703232156) (lf 9298167940976811344076)) (node (node (lf 1140973579) (lf 85772107743256) (lf 1140973579) (lf 1140973579)) (lf 3288670247) (lf 15638143177) (lf 129758144512170)) (node (node (lf 99516339658901) (lf 14631067738) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 50029859659787) (lf 15705047104) (lf 50029859659787) (lf 50029859659787)) (lf 828762948696850582) (lf 136903762043093) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (lf 106113677910169) (lf 11806208974138999439392) (lf 123709890896033)) (node (node (lf 44533509398543) (lf 136349643374616) (lf 44533509398543) (lf 44533509398543)) (lf 1400875) (lf 5436448843) (lf 9298240007367613317292)) (node (node (lf 84023517546404981246148614) (lf 12483674170) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 92487031319405306755432466) (lf 7852433491) (lf 68727329235005)) (node (node (lf 120409073868939) (lf 14362124374) (lf 120409073868939) (lf 120409073868939)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3408183))) (node (node (node (lf 900812294652502150) (lf 3506553) (lf 900812294652502150) (lf 900812294652502150)) (lf 319523) (lf 1679561) (lf 893029)) (node (node (lf 7674566190327676371080) (lf 133051376877596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315365933) (lf 15906480269) (lf 134706483716307)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 3825639445) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 103914386137229) (lf 138553095848026) (lf 103914386137229) (lf 103914386137229)) (lf 12685107379) (lf 120410617757850) (lf 3522881))) (node (node (node (lf 11476885643) (lf 11678122000) (lf 11476885643) (lf 11476885643)) (lf 1482921) (lf 1646665) (lf 136905372803303)) (node (node (lf 10403094675) (lf 15704768542) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 6789122479188201341064) (lf 123157785346106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772796951) (lf 1777753) (lf 3227925)) (node (node (lf 1288047087694594062) (lf 16643981413) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 35738221912093) (lf 123709890978005) (lf 3342675)))) (node (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (lf 53328528777241) (lf 1581231) (lf 9298154428528259072156)) (node (node (lf 2080497675) (lf 100065759117336) (lf 2080497675) (lf 2080497675)) (lf 7046832169) (lf 1663051) (lf 1941613)) (node (node (lf 1237015) (lf 1884323) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 133605361361107) (lf 1693419988130136120)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 123709622509721) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 88521223381137) (lf 1441187618644951072) (lf 123709823844512)) (node (node (lf 79724190736521) (lf 11678220316) (lf 79724190736521) (lf 79724190736521)) (lf 129204227498123) (lf 5436448781) (lf 132506990739664)) (node (node (lf 87421443301511) (lf 14631157850) (lf 87421443301511) (lf 87421443301511)) (lf 133603213631667) (lf 6241820693) (lf 1711436585126035516)) (node (node (lf 8043618172539877081226) (lf 16107880534) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614280857) (lf 1558296054712647754) (lf 3359035))) (node (node (node (lf 1812062219) (lf 3375485) (lf 1812062219) (lf 1812062219)) (lf 1368227) (lf 1876173) (lf 1941733)) (node (node (lf 7674638256168252833928) (lf 10940039198) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218155) (lf 663567) (lf 134156727894226)) (node (node (lf 84628054252196339615170568) (lf 12214640694) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12416622771) (lf 1540279456911376406) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 15705309280) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399648923) (lf 68725987057755) (lf 3227973))) (node (node (node (lf 1155085) (lf 9664225296) (lf 1155085) (lf 1155085)) (lf 1876149) (lf 7047094345) (lf 136904835915945)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 132506252353681) (lf 139104664576213)) (node (node (lf 7969822190145161576584) (lf 15704997946) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396146674501828630) (lf 66526963769431) (lf 3424537)) (node (node (lf 10805829783) (lf 1917158) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 139103053766869) (lf 3473751)))) (node (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (lf 35736342700049) (lf 1532063) (lf 53332555735073)) (node (node (lf 87420906365063) (lf 117657945423896) (lf 87420906365063) (lf 87420906365063)) (lf 15637749927) (lf 120410282221707) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 1966243) (lf 47830836387863) (lf 47830836387863)) (lf 32439284441139) (lf 133605092909203) (lf 136905641238713)) (node (node (lf 120407060603027) (lf 827459) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 136904298930389) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (lf 123705863938193) (lf 869298094524989600) (lf 1859683)) (node (node (lf 114910844559503) (lf 10469531676) (lf 114910844559503) (lf 114910844559503)) (lf 6862972516324592599178) (lf 14832738507) (lf 132506722107568)) (node (node (lf 118209782161559) (lf 1884334) (lf 118209782161559) (lf 118209782161559)) (lf 8929061901273753084066) (lf 16443416787) (lf 139104127525053)) (node (node (lf 88521223397517) (lf 123159932829786) (lf 88521223397517) (lf 88521223397517)) (lf 136901614182553) (lf 121510733439179) (lf 3506491))) (node (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (lf 368675) (lf 5839069255) (lf 128108608413863)) (node (node (lf 3422724115) (lf 105563719991326) (lf 3422724115) (lf 3422724115)) (lf 12684992653) (lf 1504246260973486094) (lf 2007157)) (node (node (lf 88520954929289) (lf 16107618358) (lf 88520954929289) (lf 88520954929289)) (lf 12685090997) (lf 119311441649815) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 102816351084699) (lf 68725718605853) (lf 3457353))) (node (node (node (lf 95118293082253) (lf 9664503824) (lf 95118293082253) (lf 95118293082253)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 8855486620552901755048)) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (lf 132503030849709) (lf 1728595) (lf 139104933028021)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957927) (lf 66526963769429) (lf 3391773)) (node (node (lf 18144022470681) (lf 16913318012) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021021) (lf 139103053766813) (lf 3359067))))) (node (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 16242311282) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 139103322218653)) (node (node (lf 918828892453707914) (lf 133050571571216) (lf 918828892453707914) (lf 918828892453707914)) (lf 127005875298439) (lf 14564335817) (lf 130307900137643)) (node (node (lf 10182981059645553156114) (lf 14362001443) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030849681) (lf 63228026183699) (lf 9150688575524852891828)) (node (node (lf 50031738724379) (lf 12885729344) (lf 50031738724379) (lf 50031738724379)) (lf 12282388631) (lf 66526426767385) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 88521357631633) (lf 1581121) (lf 1585320401054597152)) (node (node (lf 783713206245908614) (lf 15704719384) (lf 783713206245908614) (lf 783713206245908614)) (lf 15637881001) (lf 128656552321162) (lf 139104396091565)) (node (node (lf 47830836371463) (lf 16912449571) (lf 47830836371463) (lf 47830836371463)) (lf 63225878437907) (lf 1744981) (lf 136904768684216)) (node (node (lf 120407194820747) (lf 16912449603) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297269) (lf 136904298930329) (lf 3277107))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 123708011454609) (lf 630857) (lf 1089999767986790562)) (node (node (lf 114910844559497) (lf 15436316700) (lf 114910844559497) (lf 114910844559497)) (lf 4094042157) (lf 14027432077) (lf 1666395641519816754)) (node (node (lf 118209782145159) (lf 16912859260) (lf 118209782145159) (lf 118209782145159)) (lf 4094074931) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 103914654638229) (lf 16107913306) (lf 103914654638229) (lf 103914654638229)) (lf 1414163272303001626) (lf 120960977617050) (lf 3440961))) (node (node (node (lf 10403045515) (lf 86871082516496) (lf 10403045515) (lf 10403045515)) (lf 1417379) (lf 127008023044231) (lf 127008761233574)) (node (node (lf 5570256915) (lf 10604027934) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 53331750363153) (lf 68727597867093)) (node (node (lf 101715094446217) (lf 12482797626) (lf 101715094446217) (lf 101715094446217)) (lf 16443154581) (lf 972895731106496662) (lf 3457297)) (node (node (lf 18144022421519) (lf 1966181) (lf 18144022421519) (lf 18144022421519)) (lf 68723839311931) (lf 68725718491165) (lf 3162451)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 53330676293663) (lf 138554706460786) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697964) (lf 8265136760400524181660)) (node (node (lf 17043571204103) (lf 86871619387416) (lf 17043571204103) (lf 17043571204103)) (lf 7046766631) (lf 14564270217) (lf 129758144315562)) (node (node (lf 117108525703317) (lf 15033172003) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 120410953392339) (lf 66528305946681)) (node (node (lf 50031738740763) (lf 16107700288) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 119311441764505) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 123705863954585) (lf 1441187618913452080) (lf 123709622460577)) (node (node (lf 44533509398537) (lf 138548666662936) (lf 44533509398537) (lf 44533509398537)) (lf 1342096881098178570) (lf 7315497035) (lf 132507057856721)) (node (node (lf 87421443301523) (lf 12886327360) (lf 87421443301523) (lf 87421443301523)) (lf 133602945179827) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 6862900449933387776138) (lf 15369683030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 136901614297241) (lf 9150562459341049888920) (lf 3424567))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (lf 352291) (lf 1745097) (lf 958565)) (node (node (lf 7674638247921714299016) (lf 136349911810076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234829) (lf 8707854109071898132620) (lf 134706483716275)) (node (node (lf 31338296188951) (lf 117659958689846) (lf 31338296188951) (lf 31338296188951)) (lf 7852204085) (lf 1761367) (lf 3195139)) (node (node (lf 121506572181645) (lf 15033213024) (lf 121506572181645) (lf 121506572181645)) (lf 12685107371) (lf 1810525) (lf 3547567))) (node (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (lf 1876137) (lf 5436416071) (lf 132506789404873)) (node (node (lf 12013707411) (lf 16107421726) (lf 12013707411) (lf 12013707411)) (lf 11745452175) (lf 132506252353737) (lf 139104933028083)) (node (node (lf 7969714099905612644488) (lf 12483076154) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 53332287348821) (lf 3277077)) (node (node (lf 1288047087694561294) (lf 16644874360) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 68723839311917) (lf 123709890977997) (lf 3359063)))) (node (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (lf 35736342732817) (lf 1581215) (lf 9298167940976408625308)) (node (node (lf 2080497671) (lf 102264782405656) (lf 2080497671) (lf 2080497671)) (lf 7046897705) (lf 6107537483) (lf 1639370194458083372)) (node (node (lf 17044108140563) (lf 1916963) (lf 17044108140563) (lf 17044108140563)) (lf 7084346957107568115856) (lf 120410819158163) (lf 1693419987324829752)) (node (node (lf 87421711769739) (lf 14362001475) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023607) (lf 136903762043081) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3424627) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106113677893785) (lf 12953559201) (lf 123709823778976)) (node (node (lf 114908697059469) (lf 100066027552796) (lf 114908697059469) (lf 114908697059469)) (lf 129205167055019) (lf 7315628109) (lf 132506990739632)) (node (node (lf 100615985504407) (lf 15033811040) (lf 100615985504407) (lf 100615985504407)) (lf 133602945163411) (lf 7852433429) (lf 139104664527069)) (node (node (lf 1286173) (lf 133055269191766) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 1558296054712647706) (lf 3391803))) (node (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (lf 1400995) (lf 1876181) (lf 2007269)) (node (node (lf 1204243) (lf 11678236702) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 614471) (lf 134156727894194)) (node (node (lf 84628054252200188107210760) (lf 15369420854) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058227) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 16107962464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399583387) (lf 53332555816989) (lf 3260741))) (node (node (node (lf 24740957921293) (lf 117657408552976) (lf 24740957921293) (lf 24740957921293)) (lf 1026919682631073954) (lf 5436416009) (lf 136905372803273)) (node (node (lf 14161207443) (lf 1425443) (lf 14161207443) (lf 14161207443)) (lf 35737416572945) (lf 1080987069898653896) (lf 139104664576181)) (node (node (lf 7969822190145161560200) (lf 16107651130) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396146674501730326) (lf 53332287348761) (lf 3490073)) (node (node (lf 10671579287) (lf 1966310) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 121510733455517) (lf 3490135)))) (node (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (lf 53328528744465) (lf 1499311) (lf 53332287299617)) (node (node (lf 96216999387271) (lf 119856968712216) (lf 96216999387271) (lf 96216999387271)) (lf 12416589993) (lf 129206375243915) (lf 139104127639757)) (node (node (lf 47832447000599) (lf 16241279011) (lf 47832447000599) (lf 47832447000599)) (lf 63225610018867) (lf 133605361344659) (lf 136905641107641)) (node (node (lf 102814874558603) (lf 1884227) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 123709622493337) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 40134926082057) (lf 40134926082057)) (lf 123708011454621) (lf 581699) (lf 1594329250314862626)) (node (node (lf 114908697043081) (lf 117658213859356) (lf 114908697043081) (lf 114908697043081)) (lf 1417261) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 118208171532435) (lf 1917102) (lf 118208171532435) (lf 118208171532435)) (lf 8929061900174174208146) (lf 14295916693) (lf 139104597410012)) (node (node (lf 103914654638235) (lf 14630559834) (lf 103914654638235) (lf 103914654638235)) (lf 7084382990303170461848) (lf 121510733439131) (lf 3522875))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (lf 368681) (lf 4899528711) (lf 127008828350631)) (node (node (lf 1812127763) (lf 10603749406) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 1712209) (lf 68727597867123)) (node (node (lf 101715631349911) (lf 133053121708086) (lf 101715631349911) (lf 101715631349911)) (lf 12416622741) (lf 118211661586583) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 1884261) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1548349) (lf 68725987057749) (lf 3359055))) (node (node (node (lf 112710479126669) (lf 15369109520) (lf 112710479126669) (lf 112710479126669)) (lf 127005875314855) (lf 14027399367) (lf 9150634525732254580904)) (node (node (lf 7748434236364146507923) (lf 12482723875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 63227757764691) (lf 136905641074869)) (node (node (lf 50029859676187) (lf 12885450816) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957911) (lf 53332287332377) (lf 3490077)) (node (node (lf 18144022470673) (lf 1966314) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138589) (lf 139103322218709) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162509c5190ac1 0x21843c04a15890e 0x7ac50bc7c30f03 0x275c2c288a89433) (w 0x63c0f54a1b9412 0x1f363b087cc943b 0x1d7c3e54a1f886a 0x211a510c789086a)) (q (w 0x28963e38a239092 0x121c2d84a278e26 0x28ae32086609453 0x203a516c59908b1) (w 0x189c517c8471092 0x83c3134a318e2a 0x28d63c0880a9467 0x1ed251bc8611085))) (q (q (w 0x289421a4a3990c2 0x28de51b87aa9477 0x285251ec29d0d01 0x1d843c54a3f8976) (w 0x1a2a520c1ed0f17 0x175c4654a438d9a 0x4a450e4a45938e 0x232a524c20f148f)) (q (w 0xadc46d4a4b87ca 0x4ec2b44a4d91ae 0x29460c781ec949f 0x294e107820b10f5) (w 0x295612c83390021 0x1e343d2c8510f49 0xdca52bc2630656 0xf9c2174a59872e)))) (q (q (q (w 0x29761b0870a94b7 0x297e23f84870ad1 0x2986104811b03dd 0x1d02531c3550675) (w 0x1f0a532c2d305aa 0x10c41e28a679472 0x2652534c20f07ce 0x29ae4c189850be2)) (q (w 0x1a3a536c6990d69 0x21043b64a6f8d32 0x29c629c8a3e8edb 0x17242e386350c6e) (w 0x201c42087d494e7 0x198a2f4c5e90896 0x166c3934a758506 0x29e637786d894ef))) (q (q (w 0x18e253dc6990d15 0x19dc3904a7d8b4a 0x105c20a88d694ff 0x2a0e11c88e49503) (w 0x2042542c76310a9 0x2a1e3e588119026 0x2a2e2198a898c4a 0x1ca23f1c8310fc5)) (q (w 0x195c4f783bb0b4e 0x13bc31c47298ca6 0x1f9640987e4951b 0x18923aec75d0f5d) (w 0x21643e247af946a 0x2a462198a8f90ae 0x2a4e0ce81a10021 0x202c54ac8610ff9))))) (q (q (q (q (w 0x2a663af87bc952f 0x1e0c3dbc8590f6d 0x2a6654c88029537 0x2a4e4808a9312d5) (w 0x67c486c90d0021 0x2a4e54981a30336 0x4254eca9510a9 0x24140084a9f9252)) (q (w 0x24464888010920b 0x1f6a480c9010021 0x2a863cb844b0eb6 0x2a8e30185ff08b1) (w 0x10ca516c58f1459 0x10343a04aa5950e 0x9cc13a86550cae 0x6cc00581b0954f))) (q (q (w 0x6ce43087aa8363 0x1c5251bca3706ed 0x6cc3e14aa9944a 0x2ab618d83c69557) (w 0xddc557c75f0f61 0x195c39f4ab18f12 0x21243f94ab38caa 0x155455ac7850fe7)) (q (w 0x1fbe43087ee956f 0x1d743c24ab99086 0x2af6079814a9577 0x26e247ec8fd0021) (w 0x2afe4c0894f072e 0x2582560c5f908b1 0x2b0e4a9894f0aea 0x215a562c7ef1015)))) (q (q (q (w 0xeec0bb4ac790b2 0x1d7e3af87889593 0x276a3c4c59b0e49 0x2b2e4a98985072e) (w 0x1e4c19687550f4d 0x26bc48482768eab 0x24263e8844a8f27 0x2b3632a86570e81)) (q (w 0x24a64f9892904ed 0x1d6e131875b0f2d 0xd36225834d0fb6 0x1c923cbc0f70b8d) (w 0xadc34749f38dde 0x2b3e07c8010856f 0x1b5a568c7b70f59 0x19043464ad38dde))) (q (q (w 0x1f7e43087de95ab 0x1fc456bc8590ffd 0x2b6e377872095b3 0x2b764da866d1361) (w 0x199256fc6a50d75 0x2502570c27d0ce2 0x44a571c93d0cda 0x2b961b1854903a2)) (q (w 0x235c4998ab703dd 0xf9c1f288d095cf 0x22d41f8894695d3 0x23241f88a0495d7) (w 0x2bbe51081ee95db 0x1b52578c8f90021 0x1592579c6510cae 0x1af2289c58f0a26)))))) (q (q (q (q (q (w 0x19fa57ac299053a 0x2bde35d86b70912 0x25cc475817d118d 0x194c32b872295f3) (w 0x121c24686bc95f7 0x1bc347864695fb 0x24cc2ba894495ff 0x27742ee89bc9603)) (q (w 0x19bc2494b039186 0xb4c16f868e960b 0x20de4248836960f 0x21844194b098f72) (w 0x2c3636387c31617 0xf02587c6950d6d 0xc5a588c26b04e2 0x2a3c2184b13853e))) (q (q (w 0x2c5e5478732962b 0x1eb258cc50f08b1 0x2c7641a8b1b90b2 0x124a419ca851065) (w 0x19543554a85854e 0x2c860d98854963f 0x1e34591c8510e95 0x1c4a592c2630006)) (q (w 0x1b8438a4b278cd2 0x2ca62c287148dc3 0x20d2595c6df11e5 0xbcc35d483590b2) (w 0x2cbe247804a965b 0x2cc650183971319 0xa595cb2b11e9 0xdd23a5c74d0e96)))) (q (q (q (w 0x22b23a6c7630f56 0xf223d5c395072e 0xe5c4974b3394ce 0xe544a44b359256) (w 0x1d863b087be966f 0x2ca23dfc6950e69 0x19443224b298732 0x28e442a464584b6)) (q (w 0x1a4a59dc3c71673 0x1cca59ec06d00de 0x122427c4b3b9676 0x10d259fc6b70d76) (w 0x1a643464b41872e 0x1b741ef87429687 0x2b465688372968b 0x23725a3c6990e7d))) (q (q (w 0xc8c3654b49872e 0x2b062fa8ac09697 0xdd25a6c5430e0d 0x4cc2b14b4f9556) (w 0xd9439f4b51945a 0xc8c1e34b538e8a 0x2d5e33786b496ab 0x1d125acc6950d69)) (q (w 0x21443f34b5b8a8e 0x2a7a5aec7d10fcf 0xe644c94b5f834a 0x2d8e28c85cc96c3) (w 0x22ea5b2c5ef08b1 0x28dc3894b6787d2 0xc401a856a946f 0x2dae2a0845896d3))))) (q (q (q (q (w 0x1b7436f87211325 0x2dbe240856496db 0x18c25b8c4bd0b8d 0xa8c33f4b738912) (w 0x116233fc6b50d76 0x123c22c4b758a86 0x164422c4b778a86 0xb5c2064b798b16)) (q (w 0x2df6114863696f7 0x15a425d847f08b1 0x168c22c4b7f8c62 0x2e0e24084589703) (w 0x2cb258dcb1b0ffd 0x14ec22c4b2d8d2a 0x1c9c1b08708970b 0x17b45b24b878e42))) (q (q (w 0x2e2e2bd87149713 0xefa5c6c1f50c69 0xa9c33e4b8f86aa 0x425c8c7210e4a) (w 0x215439a48919122 0x2c8c3e847638ec6 0x1c2a3e8c44b0006 0x18d2591c73b06ca)) (q (w 0x425c9c5650a76 0x13bc22c426584ca 0x1c8432b8b86972b 0x18e42618634972f) (w 0x2a8655082629733 0x2e6e31b84870c69 0x224a5cec5430e7d 0x190a5cfc92b072a)))) (q (q (q (w 0x120423446438ca2 0x2e8e55286229743 0x184630884530c25 0x293a309c5190ac9) (w 0x151c36a4ba5945a 0x2ea628a85c7174f 0x1c925d5c5f10e85 0x15aa5d6c721054e)) (q (w 0x1d541314b6f96de 0x2ebe1e787408eab 0x7ac5d8ca350c45 0x2dc65b885cc9767) (w 0x1b6a5dac11d03d5 0x21643c14bb7866a 0xf1c54d81ec9773 0xdd25ddc3e70416))) (q (q (w 0x140c19185b71636 0x125c24c87d09637 0x122423f86648933 0x2efe32086d4977b) (w 0x15925e0ca9b0791 0x1bc2534bc38b26 0x7ba5e2c5c70b86 0x10c25e3c3751576)) (q (w 0x2aa42184bc987e2 0x18d411e84fa9797 0x2f36229844f0c62 0x1ff2355c4c90d55) (w 0x15323b1c5b50ec6 0x1ada2aec55f0aba 0x19b435e47fd8622 0x15545628626979f))))))) (q (q (q (q (q (q (w 0x1ffe5dc87fe97a3 0x2ee60c785b9143a 0x2f4e2d2859f08b1 0x2f5617986690d79) (w 0x2e525c0c59d1701 0xb6c3554b9589d2 0x189a355c6bd0d6a 0x2f660f68bd7946a)) (q (w 0x7aa5edc09309ca 0x143c2524bdd82fa 0x7fc4464bdf88b2 0x8c0264be190c6) (w 0x16e25f1c0d501a2 0x2a5c3114be58baa 0x204c41c4a978b6e 0x1a2a5f3c8030d8a))) (q (q (w 0x1a743404be98d3e 0x2fae37c86f104ee 0x1fda5f6c1fb0861 0x2fbe1ba8aaf955e) (w 0x7ac55dcabb06e9 0x154c55a81ee97e3 0x31e063816c97e7 0x7aa5ebcbd703d5)) (q (w 0x198a55bc129156e 0x2fde13f8bf58ce2 0x22d25fcc4e30c4d 0x1cc42ee83df03ba) (w 0xff445a4bfb8e5e 0x17542eb894717fb 0x1f6e3ed844a97ff 0x2fd2600c1711125)))) (q (q (q (w 0xa0613b86ad0502 0x2fac33080350cc5 0x1be437a828104d6 0x2fd622986410daa) (w 0x1cd2601c13d1125 0x8842188c05951e 0x2a044974c0787ce 0x302e26f86249813)) (q (w 0x24b2606c6af0e41 0x30464978c0f87ce 0x29523fbc8130fed 0x90c31c4c138576) (w 0xcec00582bc982b 0x30662358560982f 0x306e1e38b390e69 0x2f2260ec41d11ad))) (q (q (w 0x1eca60fc8150f9a 0xcc2b247b38f9e 0xe3c3894c218ac2 0x2a0420e8c109847) (w 0xf9c4974c1191ae 0x309e1f483c6984b 0x1ab413b8bf70675 0x30a632082d51826)) (q (w 0xa22615c3791255 0x19045f586630712 0xe1c13c8c2a985b 0x9ac35686710cc6) (w 0x215c42c87ad185a 0x1a4c032806f17f6 0x45407a80111852 0x2fd422986950aca))))) (q (q (q (q (w 0x1be436e88f91276 0xc6c2a3854b0a86 0x1b5437a89470db6 0x198242bc93d0c82) (w 0x9ac5f58c2988d2 0x19c46144beb8c82 0x215c5f586ad04ee 0x24ec5fa8453126a)) (q (w 0x1b5437a86f911f2 0x2b3a42bc93d0c82 0x215c5d485c300de 0x2fd436a86db0a8e) (w 0x24ec47c893d0c82 0x2b3e6108c1890af 0x2fae3128a3503d9 0x27da1d6c3ad0e4d))) (q (q (w 0x24ec42b84590d36 0x30662c9863097eb 0xd413f8c13182d 0x1c2c33a86610cc6) (w 0x1b6c349835b04ee 0x1a8c5fa86410daa 0x215c22c84bf0d3e 0x7aa42bc93b11f2)) (q (w 0x13143184bf58252 0x12543b14c178992 0x1f64404883c8ec7 0x154a375c44b0dd6) (w 0x30ae4078c298fe6 0x19d4331829b0e4d 0x30be15e8692985b 0x198a618c37b0dad)))) (q (q (q (w 0x1b5a619c67504fe 0x112a61ac6f3065e 0xd423447d58faa 0x30e63308c378cc6) (w 0x30e261dc26b0d02 0x28f43334c3d8cd2 0x15b43184a3d8cc2 0x31063368720987f)) (q (w 0x199a617c4a5185d 0x30bc00284690512 0x19c413b832f0662 0x14f436b86411872) (w 0x1a6c22c85150a22 0x24ec47c89410d3a 0x215e49e864110ae 0x2cd41cc82451125))) (q (q (w 0x63c6084c2f9256 0x31161e283cb1887 0x24ba623c6ef0e7d 0x164c5674c499792) (w 0x313602080cc9897 0x24b2627caeb125d 0x17bc2e14c51883a 0x1b743994c538936)) (q (w 0x315e0c785b898ab 0x1c2a3ecc7d90895 0x316636a86db06b6 0x316e1d082130861) (w 0x188462eca2f0e21 0x1d143a085cf0dba 0x8241108c0898bf 0x1594099889298c3)))))) (q (q (q (q (q (w 0x24b2631c56d0b0a 0x2ff60c7817f17fa 0x21b25aecb5d0895 0x83c106892f062a) (w 0xf64622892c98cb 0x1c92622c31b055a 0x204c4014c678b42 0x31ae0d685cc98d3)) (q (w 0xdd260ecc1d1259 0x61c60e4c6d8252 0x19fc4fb4c1d82fe 0x31c62fa873e98df) (w 0x188a639c58b159d 0x1c42524c1f983e 0x300a63ac68d0d16 0x300e4978b350742))) (q (q (w 0x1c5c63bca250861 0x1bd42ff873e98f3 0x31f639f894698f7 0x24aa63fc5cf0baa) (w 0x150431c4c818252 0x86c63c4c838c6e 0x1ada63cc92f166a 0x321e1798c858cd2)) (q (w 0x30ea644caa30e7d 0xf7400882bd1842 0x1c425285c701f2 0x114c2a185470de2) (w 0xaf261dc6db0daa 0x24ba645c3d305a6 0x235c20980931776 0x7cc19d892d10da)))) (q (q (q (w 0x5e407c83dd09ea 0x12942e386310c6a 0x251c18d807111f2 0x150c37a85471876) (w 0xd6c49d88f908a6 0x30e261dc6d50db6 0x323660c86310e36 0x12f425d874518b2)) (q (w 0x1b5449d8c3b08b2 0x1b6c34580711916 0x215c49e8ad50c82 0xf2c4964c3b91f2) (w 0xab45d4817907ba 0x19a438843dd8636 0x323e4a28c391602 0x211c42487b907b9))) (q (q (w 0x3e40088c21191e 0x1b6c36e88f91752 0x129436a86f10a86 0xf7649b845300e2) (w 0x200c3998c4317c9 0x1ef4430881310aa 0xf64622892d0f6a 0xf7456a47b58baa)) (q (w 0x24f442b86410d16 0x1ed44a343dd9876 0x126c25e89350e8a 0x30ec49b83dd08b2) (w 0x125436a86dd1276 0x1b6c34580711916 0x215c49e8ad50c82 0x19b435a43dd91f2))))) (q (q (q (q (w 0x200e04981ec8f6b 0x211e2db8c1d1169 0xcfa321c25b0c85 0x954144433f84b2) (w 0x1c0e32b87028513 0x1c22383c6570e0d 0x96c32347098cae 0xaf612b82bc8c8f)) (q (w 0x1c121a0c2590681 0x96419e47058cae 0xcee12c833a867b 0x1c2a430c65714b9) (w 0x194c33e470b8cae 0x1a0632986808cfb 0x298a356c6550d59 0x195c5bb48f984b2))) (q (q (w 0x298e32b8b4c94bb 0x322a591c5471645 0x93c1574b4d84b2 0x19ae325866a855f) (w 0x1ba2376c64f0dd9 0x94419646e98c9e 0xcae128832a865b 0x1a5a194c2510651)) (q (w 0x110c28646978c9a 0x142622185088a1b 0x9ea285c4430a15 0x94c31f424d849a) (w 0x144e099851284f7 0x2f3231fc25114ad 0x96c57f4a578c02 0x1266220849895ff)))) (q (q (q (w 0xa140c0090501 0x1d6400147578eae 0x1d3e3a780028eb3 0xa3a8c7510005) (w 0x1e3413140038ea6 0x1e363c782628ea7 0x98a3c7c79104c5 0x1f4c22542638f2a)) (q (w 0x112e3eb844a8f23 0x1df223ec7dd08f9 0x21243ba477d90b2 0x1d9e41887668eeb) (w 0x1dda23ec83108f9 0x204c3bf47779026 0x1da63e787688eff 0x205a3bcc7cf0ef1))) (q (q (w 0x21443cc479590a2 0x1d3e429874e8f33 0x1e423c6c8530f19 0x2104410479190a6) (w 0x1d4642087508f9f 0x1f523c7c8410f1d 0x20bc00147d39082 0x112e417844a8007)) (q (w 0x1fea3eac8090fd5 0x20243ab47d79012 0x1f6640487d88eaf 0x1d623d0c7c10f41) (w 0x95400847598f82 0x9a6134801084ab 0x4212dc25b0021 0x964008425784ae)))))))) (q (q (q (q (q (q (q (w 0x99e133801084b3 0x423e0c8d50021 0x248400847dd922a 0x1fee48e80108fd7) (w 0x42404c8b30021 0x24640084813924a 0x464358010902f 0x9da004c00904ed)) (q (w 0x3c13b400d801a 0x1924222827a801f 0x9ee328864684ef 0x2bfa323c6571645) (w 0x8345ed482180da 0xa0632a8280905f 0x15c62bc85710fb1 0x20c62e78605108d))) (q (q (w 0x1c422c85150949 0x9c4143833a9083 0x148423382bd0cce 0x211e07e825907b2) (w 0x213c0498c1d1481 0x1c4443688d7116a 0x19a4121822f0472 0x7ec2b68c390b5e)) (q (w 0x28ec4974849928a 0x30bc179843b0e26 0x28f433482870d76 0x156412b86610cce) (w 0x32344a288490a3a 0x7ec42386d70dba 0x114c03886310c6e 0x126c49a84bd0976)))) (q (q (q (w 0x24ec1ee8ad51082 0x24f442b86410d16 0x96423385209083 0x1edc1e3484781fa) (w 0x21460c38c269093 0x23e2429c1451255 0x210449f485986fe 0x3400482589083)) (q (w 0x22ce262863690d7 0x1b5a46ac3e50861 0x1aea48ac52101fa 0xe8421a49198992) (w 0x2486208892c923b 0x235a492c7cd0865 0x10844954a3b8842 0x47408f88d71483))) (q (q (w 0x1ffc0f64aff8aa6 0x2dde3ab87a89647 0x154a5e6c3e7078d 0xf1a5edc7151572) (w 0x30ee1f28c2782fa 0x235c621c09303dd 0x21264248782988b 0x19fa645c17f17e9)) (q (w 0x14ec5d34c8d8d4a 0x1b5c29e86da974f 0x324e60e85b89923 0x2c7a64ac4131255) (w 0x325e35a86bd05b6 0x7bc09381230eb1 0x326e1f7875a9933 0x61c39a8a9d0b71))))) (q (q (q (q (w 0x310264ec3e90bba 0x214c46b4c9f8de2 0x3286602843290a7 0x148261ec63d1879) (w 0x1d6440d4ca381ee 0x13ac11e8636994b 0x10646074ca78c0a 0x10d45128716981f)) (q (w 0x1aec35a82f30cd2 0x3c0048af09953 0x13f436c4cab801a 0x2ed2657c31b195b) (w 0x8fc44988b502fe 0x1aaa658c1fb048a 0xbcc6504cb38cda 0x19b435a86bd0d2a))) (q (q (w 0x1e142bd8c289943 0x2a042098c809853 0x32d627489409903 0x32de1f381a31259) (w 0x32e65e48431116a 0x81c45a819911ad 0x32ee1d08cb90426 0x327a65ec6dd0da9)) (q (w 0x2b1c3994cbf8b3a 0x330e34a8c749983 0x16e4662c5070931 0x1f342184cc78b6e) (w 0x332e54e85b69993 0x330a666cb171791 0x2154362872f0c7a 0x16dc4008a95106e)))) (q (q (q (w 0xfa466087829987 0x10440ff892d03d6 0x85c6664cc19502 0x33044978c0315d6) (w 0x140c4998565022a 0x22d460e893f1986 0x33064a386df126a 0x21b25edc11f17b5)) (q (w 0x33062e784f51982 0xfc46088cb1125d 0x2a543c588550e66 0x307428185b7100a) (w 0x1ad432c8c74999b 0x24fc563872f0d2a 0x7d446b81eb0f06 0x24cc2b08565022a))) (q (q (w 0x18e40fd8c1d199a 0x24f44a08cc1126a 0x15042e789450dbe 0x22d42ff89470a76) (w 0x24ec22c85ed0c02 0x24f2660c8411286 0x11642a085471882 0x330666089411276)) (q (w 0x24ec1d983b91955 0x333e3ff85b6999b 0xfa40c38ccb0e65 0xc8c0f888529997) (w 0x2a542dc885109b2 0x217c42a878b0ec2 0x24b41f481870e66 0x16da429c1150dbe)))))) (q (q (q (q (q (w 0x334639988510d86 0x46c669c32317e1 0x224c4958c2f125a 0x91454084130822) (w 0x2a443994cd583f6 0x2a4636f85dd07e2 0x1ab266bc3fd0e85 0x336e3498cd985aa)) (q (w 0xe3c60183a11801 0x330431a4c01925e 0x32c408e8c2899bb 0x224c11988d70a06) (w 0xc8c5f74c29848a 0x24b42a9839917df 0x104c2088c811256 0xe645ed4cb18ada))) (q (q (w 0x31d43578c3897b7 0x33863ec882299bf 0x15ec08e820517e5 0x1b1461e871099c7) (w 0x167c6588892987b 0x11642c589330a06 0x32c642089431276 0x2f6c5e58c0f1255)) (q (w 0x24fa607c3a10dbe 0x339e39f8ce58d32 0x33ae6078ce9928e 0x18dc27a886d043a) (w 0x224c2818cb1125e 0x162c2cf85431266 0x24ec22c8cdd0ada 0x21044a189451982)))) (q (q (q (w 0x48c24c4cb19282 0x16ec26b8557024e 0x1e0c3c28ad70fe6 0x22d4049817f03da) (w 0x8bc11c886d11ae 0x15ec2bc88930486 0x33b60fd88f71272 0x16ec677c4d70aa1)) (q (w 0x1e0c3c28ad70fe6 0x22d4049817f03da 0x8bc11c886d11ae 0x33c667681fb0486) (w 0x210c2188b450e29 0x2bfc3fc87ef0f9a 0x224c1d08c0f128e 0x30a44978ced19e2))) (q (q (w 0x251a57fc1fb0a06 0x2f2415d849514de 0x300c57884dd084a 0x3084289845b027a) (w 0x1f0c49f85610aca 0x7b43c387810fc6 0x235c45a809302fe 0x9141178239125e)) (q (w 0x1f644154a6f83f6 0x33b61668b458d2e 0x16e4399872f092e 0x7b43c18ad7158e) (w 0x235c0bf85dd0126 0x24e411f8233116a 0x3382678c1fb1262 0x1c4c26e866b092e))))) (q (q (q (q (w 0x1e143c38a230fc6 0x24c57781ef05ee 0x116c08a8b8d11ae 0x24c449c85610aca) (w 0x137c49d84590a4e 0x330431884f510da 0x33c449783a119c3 0x29bc44981fb0dbe)) (q (w 0x137c27a886d09fa 0x149c57f89330c62 0x116442089431982 0x5fc66a4cf19276) (w 0x8fc11988b511ae 0x2e340e3824899e7 0x338436e854d0e86 0x24bc1d081fb0aca))) (q (q (w 0x21b4537889319e6 0x24cc31884df09ea 0x250c660852715fe 0x71e49d84591082) (w 0x338627e8cf1128e 0x1dcc5c687811889 0x21b42b2811502ae 0x161c622c63109ea)) (q (w 0x224c1d08ce1007a 0x137c0fd84fd14de 0x13d44368cf3125e 0x149c57f89330c62) (w 0x250c660893b08b2 0x17746744ce19082 0x7b43c18ad70b6e 0x22d429e809302fe)))) (q (q (q (w 0x8bc11c8a6f11ae 0x13d443684df03f6 0x207c3354a6f8c62 0xfac67ac78d19e3) (w 0x10c438982f505ee 0x33de3e18843086a 0x45c0c68ca504ed 0x7bc0f686c50232)) (q (w 0x24c67b87811616 0x2c5a08cc6df0742 0x22d45758bc90bba 0x1b7c08c88d70452) (w 0x23dc49889390e56 0x339a08cc3a103f6 0x4644a381c70a7a 0x24bc6708a6f1126))) (q (q (w 0x18c427a886d19e6 0x11642938aff1266 0x21044a18cc11276 0x106408d892a8233) (w 0x24c496878b03de 0x1c5460883e7109e 0x33a41d086df1796 0xf42c38c450a7a)) (q (w 0x29bc44983a10232 0x21b4679892f19c2 0x2bfc499863109ea 0x330449d84590a4e) (w 0x4660fd88411286 0x140c6148ceb125d 0x167c2a189331126 0x7ec08c856d0b16))))))) (q (q (q (q (q (q (w 0x24ec22c89411962 0x21044a189451982 0x30840798af08233 0x171c03781c78aca) (w 0x2bfe2878a6f8b86 0xe340b9827f0095 0x1c09880ed01f2 0x224c20c8239035e)) (q (w 0x32e465d838f185e 0x5ca58bc1f303f6 0x1c098826b0096 0x10940d7840d071e) (w 0xf442a584310492 0x1cfc1ef8365037e 0x2c5c4a386990e8a 0x7b43c087c3127a))) (q (q (w 0x11640f988d70126 0x21b431a81fb1276 0x5e4660863109ea 0x5e40378cd5125e) (w 0x250c2e185c7178a 0x4c666086351082 0x235c1e8c09319c5 0x2c5e12282331126)) (q (w 0x3116449857b19d5 0x9dc2f385711031 0x288c3628733187a 0x1e0c3c28835158e) (w 0x24aa61ec6df0a9e 0x4a44968ca58832 0x30f440181ef02fa 0x24f404989311272)))) (q (q (q (w 0x2c5c49781fb07e2 0x8e445a88411286 0x13d4436822f11ae 0x2c5c4978c4519d2) (w 0x116409884fd0a7a 0x7ec42089431276 0x18c427a886d0c6a 0x2bfc49941319982)) (q (w 0x24ec22c89410262 0x46449a89451982 0x30f61028bb48263 0x235c19181a91259) (w 0x1e2c3d98c3d06ea 0xe6408f8715109e 0x13d443684131256 0x335431b4c4582f2))) (q (q (w 0x32ea622c179188a 0x311449783a11552 0x2f145a389470dbe 0x224c4a08aa98b8e) (w 0x14e42cf85431266 0x24d4098856d0b16 0x330449d84590232 0x4664208943128a)) (q (w 0x4c65a8813b15e1 0x332a429c5dd10a5 0x6945784b518bba 0x167466e41a7834e) (w 0x311649d84590232 0x22d408e82391125 0x1f343c58bc903de 0x10e4362892f1076))))) (q (q (q (q (w 0x1b74393863d071e 0x24f4620866d19be 0x31140fd89330a06 0x21b404988411286) (w 0x18c449a894109ea 0x24ec22c859d1982 0x1a545fd4cb18232 0x9ac04286b7158e)) (q (w 0x2c0cd82f30f06 0x7bc21283bf0492 0x57c0a4892f15de 0xe3c21c81150706) (w 0x1bfc39385651842 0x19b436e853d0a96 0x24c658893d1882 0x21b462281fb11ae))) (q (q (w 0x18c449a894109ea 0x24ec22c859d1982 0x28e442843838232 0x2e7c21883230f86) (w 0x22d4497892d1256 0x8cc20e84211822 0x7ec0f08229045e 0x311442089430706)) (q (w 0xd746554383926a 0x1c9439f87430d42 0x2fee49d86fb175a 0x33045fd8383128d) (w 0x24ec22c81190b3a 0x5e42e34383927e 0x32e450b88029963 0x5e40f9892f11ae)))) (q (q (q (w 0x1c9c2e3838f0872 0x24f4620866d0a7a 0x251c4a084f510da 0x18c462281fb17f6) (w 0x33041c181190b3a 0x7ce49f893b08b2 0x15921c1c6fb0e7d 0x61c668443989fa)) (q (w 0x143c2b24bfb8bba 0x5fc2ee85b6988b 0x1b7436f8c7c9977 0x332e5cc81f298fb) (w 0xbcc21d8a91125d 0x251c4a081fb0d76 0x181455184c3116a 0x24d40f9893b0992))) (q (q (w 0x1d12668c8411286 0x32d40f94cd586ca 0x21b41e8889299bb 0x1c1a1e8c23d0472) (w 0x33743184cdf86ca 0x332e665894519a2 0x15aa5f3cbe70b69 0x19a435a4cd1805e)) (q (w 0x33764008a230e22 0x132436f89411062 0x7c446b48318986 0x454429878b083a) (w 0x1364388856b109e 0x1a2c2dc86690cb2 0x24fc60e8cdd0d6a 0x140c499893d1282)))))) (q (q (q (q (q (w 0x130c45a883109fa 0x173c26484bd0c0a 0x18da418c6df0ada 0x250c0f98831196a) (w 0x17643ec48319082 0x117413b85b51032 0x2c2c2a886c509ae 0x19a438888430fde)) (q (w 0x12ac34d8cdd0d6a 0x25122ecc5030dbe 0x33742da48319062 0x1cfc66f874490a7) (w 0x7cc30188b2983b 0x180c4208453183a 0x24d4418894703e6 0x12f434548319996))) (q (q (w 0x32d626f86b49167 0x2ffc20582bd0d19 0x31fc3a288b50d9a 0x214a5ffc5cf0bae) (w 0x24f2429c4950976 0x2ffc4294cdf8c82 0x337c63a868b093e 0x24fc42b83dd09fa)) (q (w 0x214e4a18935128a 0x337c5a388b318e9 0x214c36e893f10ae 0x32aa429c943128e) (w 0x2d742854bff9276 0x214e42989408a17 0x2d1c33886f717fd 0x12f4159867f0d6a)))) (q (q (q (w 0x31d4345868d0976 0x13e2655c8571276 0x19c435b86b50626 0x102c5ff893d19c3) (w 0x1d1445a870108a6 0x173c2eb8c7f183a 0x339e49b8ce50d82 0x20342a884d30c41)) (q (w 0x33a64008ad70fe6 0x135c3108ac50aa1 0x33a667485b509a2 0x24cc281894119ce) (w 0x33845ff4ce7926e 0x338638084530816 0x1a645a38c1d0e8a 0x22d44a0893d127e))) (q (q (w 0x1b0449b85cf0bae 0x33e614b866a99ef 0x2ffc38b83631801 0xc5418686690e82) (w 0x1ad443686dd0626 0x137c2728cdd0d76 0x2b5c511880d0c42 0x24aa67dc9411002)) (q (w 0x33f6210892d0646 0x1d045fe88d7175e 0x2c2c36286cb0dba 0x1a3c310863d1016) (w 0x16dc24a84d10d16 0x2ffa67fc93f0b6a 0xb5c6008d018ffa 0x30743a2854b0e02))))) (q (q (q (q (w 0x1a6435b8945168e 0x152418a8c009a07 0x340c261845909f2 0x1c5433486b70d6a) (w 0x1a644a2893b0e22 0x24ac60183749a07 0x15942108a81022a 0x1b0c3a08bfd11ae)) (q (w 0x1ecc5118d030dba 0x25143608815101e 0x224a601c4fd0d32 0x24bc11085650272) (w 0x21b4632831511ae 0x188c26f84e50d76 0x2ebc4964d058c42 0x1b0c34782ad0796))) (q (q (w 0x16e468184950dba 0x203c60187611446 0x33fc27e8d05102a 0x250449f869919f6) (w 0x251c49b8ce719ee 0x33a25d7c9450d82 0x2ebc4294c038a06 0x24ba429c935126e)) (q (w 0xf7c2038c010862 0x31fc60e87450a96 0x175c45a85cf128a 0xa2c3358712975f) (w 0x1f1c5ff8c011446 0x152c38084070816 0x307463e8745175e 0x250449f8699168e)))) (q (q (q (w 0x175c3c888b5103e 0x24e42e785d30c36 0x15f42c08b011262 0x159230dc9450d82) (w 0x182c22c4baf8272 0x339e3a28c7f8c12 0x83c45a892f080e 0x1d0267bc93b0406)) (q (w 0x10d41ef8c0106ce 0xc345ff892f0866 0x21b41798313062a 0x189426f84e50d76) (w 0x1ad405e86b69803 0x5e434581f90cb2 0x2f62da85b7092a 0x18f463e860b18e9))) (q (q (w 0x200441b86cb0d92 0xc8c45a886d017a 0x24bc496821b0446 0x1084540841d1256) (w 0x4e45d7856909fa 0x1a6449a8cf711ae 0x2ff467388b4817b 0x7b25fec93b02fe)) (q (w 0x2ff42dc8c7d89b2 0x1e2c4a0893f0d32 0x33ee4058a95102a 0x1a2c681c63d0d95) (w 0x24ac49684950646 0x13f4210841d0b6a 0x2c2c67d88d7175e 0x24fc34c880b152a))))))))) (q (q (q (q (q (q (q (q (w 0x2ebc46b4d059282 0x16d42dc84fd17fa 0x18943e184d1152a 0x1a6405e8d051802) (w 0x186c49e8941127e 0x16144498b01126a 0x12542da40bd928a 0xf7432084fd0d16)) (q (w 0x1aec16b87448c37 0x127c25d84bd057a 0x31d4655868d0d16 0x250449f864110ae) (w 0x30064a18bfd927a 0x251c49b8853017a 0x214e6728946817b 0xe325cec5411739))) (q (q (w 0xd5c2008c79027a 0x324a63cc3df06ba 0x317c36e84d119ba 0x324e35a86690e82) (w 0x2ffc6498c790b55 0x196c16886690ce2 0x1a2c34786bb0d6a 0x182c25e84c3116a)) (q (w 0x2e7422c8c1d0b62 0x1b04429893d127e 0x251c4a289371276 0xc345ff48538ada) (w 0x3002649c31318f3 0x2f44a0894710a6 0x2e7460e4853926a 0x30043608ce51957)))) (q (q (q (w 0x2f44a088530b9e 0x320449740bd928e 0x158407b852490a7 0x341e2308c018ad2) (w 0x1adc21e86691845 0x308e1078c65125e 0x1cbc39982cd0d2d 0x7b400c8cc69a13)) (q (w 0x342e4148696998f 0x1184686c66f0cc1 0x1cbc3348b589a1f 0x113c6834b598e22) (w 0x16cc30c80bd1a0f 0x1c1a688cb010ada 0x8dc3a0831704e2 0x183c06482990396))) (q (q (w 0x307435b86b50cca 0x113422784610cde 0x34440fd86251a0a 0x15b436085b30c32) (w 0x1614449893d1602 0x24fc4a38699128a 0x5fc59185b88397 0x8d411588b511ae)) (q (w 0x1ad4436866f017a 0x187c26884d509ca 0x251c34c81cb09be 0x24f44a085b30c32) (w 0x25142c28893127e 0x24bc19189208397 0x235c09e820f1256 0x1b1c27e8baf0aca))))) (q (q (q (q (w 0x79426e49218d8a 0x2ebc2b088d708b6 0x125c5f285b509fa 0x248413b88190fb2) (w 0x31a43f289311272 0x1cbc0f2c8551616 0x1b7c0f244978d2a 0xc8c31e86c683cb)) (q (w 0x2c2c496892b18ea 0x210c208841309da 0x308c497886d0d76 0x3044107820d18ca) (w 0x1ccc3f2c3df0dbe 0x24fc2d9849703ca 0x1a543f241e58dbe 0x79442e872f0e66))) (q (q (w 0x79636f893f0b66 0x10d224bc4fd0b6d 0x106459a8713190e 0x1f9649783e7125a) (w 0x24860c78cc71439 0x248449684110fc9 0x1b7c47b89391822 0x2c8e63e8be49243)) (q (w 0x1cbc39986951241 0x1e2c54a8ac71446 0x202c406880f0f9a 0x1b7c0f28625102a) (w 0x7bc08a856483cb 0x235c684885f0f16 0x9dc5f384fd175e 0x1f4c3ec88291032)))) (q (q (q (w 0x187c26884d509c2 0x187e2b689311272 0x2486112822d189d 0x5fc45a82370fc9) (w 0x1a5449088d71646 0x2b1c511872f0e66 0x203c3e6878b152a 0x189440a880b101a)) (q (w 0x1b7c30f81e503f6 0x15b44a081cb0e56 0x224c580857d0b02 0xa220e5c9450b0a) (w 0xa6401881e5827a 0x34142308bbd0ace 0x1a6435b86b518ca 0x24f45d788d7127e))) (q (q (w 0x19bc67b8d048acf 0x1a645d788d70ace 0xc5a2b3c93d127e 0xa8c168822b045a) (w 0x1aec35a868f11ae 0x7ec26184bd19f6 0x28b42c780bd183a 0x186449d85670b32)) (q (w 0x33fc27e86c10b66 0x250434c880b152a 0x8b64a3893f0396 0x15922b3cd071279) (w 0x2f467d88d703ea 0x187e4a385b30ace 0x2e742d88a2916ad 0x8b44498c610c3e)))))) (q (q (q (q (q (w 0x202c54a8cff09fa 0x1a640e586c10c32 0x24f449f8941128e 0x1ad433780bc845b) (w 0x188431184df03f6 0x251c11686990c32 0x24fc49e89410b66 0x2f60e58c031266)) (q (w 0x140414b879119e1 0x288c2da87110e2a 0x8b642a885b152a 0x33743e985010b69) (w 0x1cbc68486951052 0x134427184e1045a 0x3422116c6df09be 0x2094416866b088e))) (q (q (w 0xb3414b834b0eb6 0x1cbc39987110e2a 0x20344078ac71446 0x1b7c11684478c42) (w 0x23dc4988939017a 0x2f60e58941128a 0x1cfc3a2844f19c1 0x24f449f8699183a)) (q (w 0x17542eb8947116a 0x1b044a080bd0b9e 0x118433040bd8c32 0x8b623085688397) (w 0x24f430fc6411a1d 0x24fc4a188571243 0x120c23f86b49453 0x251c4908bfc9647)))) (q (q (q (w 0x2c0449f89410b66 0x1ada5d7c0bd1286 0x5ca5f3c6bb0912 0xcc436b886106ce) (w 0x199c15e8bff004e 0x119c09d82d10ce2 0x147457886bb0d6a 0xf7424f84530976)) (q (w 0x190430f868b18ea 0x2ebc395893d15aa 0x15b42d9893f1452 0x224c05e89431602) (w 0x2ebe4a089450b0a 0x293a611c435125d 0xc5435e4a4f88ce 0xb401380cc989f))) (q (q (w 0x13940fd866710da 0x2bc4310862308ce 0x127c26084bb101a 0x190430d868b15ae) (w 0x144428e8459127a 0x2ebc514893b07ba 0x24844a080bd1286 0x24fc05e89411286)) (q (w 0x24863208c588c37 0x1a6442b844f127a 0x250405e89431276 0x186c4998ce909fa) (w 0x31d2514c93f175e 0x16cc1ee844d19be 0x24fc67484fd1286 0x2f430d89331452))))) (q (q (q (q (w 0x33944a0461b975e 0x1a2a514c5d5128e 0x2ef45fe4baf8c82 0x19c435a86b70532) (w 0x102c2048bff127a 0x16cc51489410e8a 0x251c2eb88b50b9e 0x186c05e89430baa)) (q (w 0x186e28886d4817b 0x186a514c61f127d 0x1184332461b8dea 0xcbc37b86d697fb) (w 0x1adc64984f898fb 0x307422784530d6a 0x1b741b287110cd2 0x321e4a287450e7e))) (q (q (w 0xd0c1f6839f04c5 0x24bc5ff8433086a 0x24e417983150626 0x38c28643ed91ee) (w 0x3022649c5510aaa 0x7e2663c2030436 0x33760f388d70332 0x337e42b866f1455)) (q (w 0x24bc21e8c651821 0x22466e442b8856 0x172266ec11503f6 0x2c8c5154ce18332) (w 0x126c5ff84590ce2 0x2ebc16983650dea 0x1a643a2873f15aa 0x12842e44ce59276)))) (q (q (q (w 0x147c5788ce98342 0x337c227846518b2 0x3394320893b10ae 0x2d746494cf1927e) (w 0xf725aec4d309c6 0x33ee49d84590a2a 0x28ac28f846515e1 0x33ec227866f18b2)) (q (w 0x2b545d780710936 0x251c2f288b519e2 0x173c49d864119ca 0xc341f64cff927e) (w 0x139430e86bb10da 0x331c31343ed89be 0x1f6440385eb07da 0xfb649889390fa6))) (q (q (w 0x2ffc33482d70d6d 0x5c401c82a508fa 0x11742aa811502de 0x189c0fd8c611126) (w 0x6642e3403989c6 0x22d43138cf711ae 0xe41f685e30962 0x21343e687ef1022)) (q (w 0x14f442788431096 0xd942a1854b089e 0x1d1439f8c1d190e 0x18644a289470d32) (w 0x24d458089330b9e 0x1c4467c87148073 0x10d41b6832887db 0xbcc18a892f07ce))))))) (q (q (q (q (q (q (w 0x3094194447d868e 0x212e1a3836d1902 0x212c4298cb90b8d 0x15442aa84fd0a0a) (w 0x212e2e784d30c3a 0xc8c612cc95125d 0x68c46b892d041e 0x189c27e85c70332)) (q (w 0x1cc44258c958d8a 0x2c2c56388110d8e 0x211442687cd0fde 0x9dc1f6884f1086) (w 0x1f6440f88190f52 0x173c49889390f22 0x179445a86df0bc2 0x1a0c2e5484b8d2a))) (q (q (w 0xf9c4968c8f0346 0x288c3988c81125e 0x24cc406880f158e 0x83c4294cb98d2a) (w 0x189c2e3819911ae 0x13f458089331972 0x2c0449985510aaa 0x7ec1c7842a9973)) (q (w 0x1cc4313871507be 0x1fbc563880f1086 0x117465c87f10fe6 0x1a54425846d09c6) (w 0x1b7c58089330b9e 0x179445a89451286 0x24fc49a8cff0072 0x1b1a215c0bd127a)))) (q (q (q (w 0x1f34585843308fa 0x9dc497884f1086 0x20643d483150e22 0x21b433482f30a0a) (w 0x1aec2a885550fb2 0x138c272861d0d6a 0x24c449c84df09a6 0x137223ec6df0bc2)) (q (w 0x1b1a30ec55519ba 0x21345858811192a 0x20641f682771086 0x24e43c887d9103e) (w 0x1ea645a86df1262 0x1b7c4998c810fc9 0x10cc42947e5928a 0x19a435b82f30fca))) (q (q (w 0x203c3e68a230e22 0x2c044998627102a 0x31a3f2c9450dbe 0x1adc44984f9021e) (w 0x19a41c7814f0d6a 0x1f8451187110e2a 0x125424d861d08b2 0x4543f281fb0b86)) (q (w 0x11742a8855509fa 0x24ec23e87a908da 0x2c0449985cf0c32 0x25144a186df0bc2) (w 0x33fc01c85e5116a 0x2f449e893f126a 0x207c1f640c78856 0x107415e414f8f22))))) (q (q (q (q (w 0x1b1431e868d05a2 0x171c2e484fd0942 0x189c63288d70332 0x19a435a86b709be) (w 0x20d440788430e22 0x31c3f887f30fde 0x179436f88b50856 0x251467f89430072)) (q (w 0x24fc49e8b010b9e 0x307201cc0bd126a 0x177c4a3869919ca 0x24f449f80390a4e) (w 0xe62e780bd126a 0x31e3e988070bd5 0x10ae362863d0cc1 0x142201cc0391281))) (q (q (w 0x3a636386c501d2 0x1b7c0a788431616 0xf7223ec9090fce 0x9da2f5c5190c3e) (w 0x11f63ec847d1032 0x128424d8a2d038d 0x71e49d85c30b8e 0x187634d849b0d15)) (q (w 0x143c36284590c7a 0x318444981c709fa 0x213458588110c4e 0x19923c8c93b1086) (w 0x674578846716d2 0x1ea62e185c70942 0xb4443684ed0d71 0x68c46b82bd105e)))) (q (q (q (w 0x172403681790332 0x116434d849b0d1e 0x1c4433487a90a1e 0x11f423684e30f22) (w 0x17942f086df116a 0x173c49889391276 0x24fc2f589430a9e 0x11f649a893d1282)) (q (w 0x2d1c60e854315fd 0x177c23e47918d32 0x24fc2f58791128e 0x24d44a2893d1282) (w 0x11f601c85cf017a 0x172428d81a115e1 0x130406647e18b86 0x2bc42308ba48fcb))) (q (q (w 0x24ec24d84a108b2 0x201c52787e0900f 0x24fc0e38aff0a36 0x24d42f288b5127a) (w 0x1614449856d0b9e 0x25043c8893e8fc3 0x1b043f08947100f 0x2f449a80390b9e)) (q (w 0x29ba3f0c94508fa 0x1f844a1484b8a32 0xe423e856d1096 0xe605e89350b9e) (w 0x20a44228ac71a11 0x11f636f87d3029e 0x34241f687cf1051 0x1fbc56388430f9f)))))) (q (q (q (q (q (w 0x11f427f85510fe2 0x1b7c26984e309c2 0x31e2223c6df088e 0x29b435d886d0ce2) (w 0x204431084df09ca 0x321c60e8701109a 0x111c4a38699168e 0x24c449c893d127e)) (q (w 0x250430c894511ee 0x11f601c89330d82 0x2e8c49784011a01 0x13fe17983df05ae) (w 0x2c4048808d0eb1 0x1d6c21580770a0a 0xfb41a18297104a 0x1d0436e87070e2a))) (q (q (w 0x2c2c51184ff18be 0x202c40782190ed2 0x13cc310886d102a 0x22d453682f309be) (w 0x11b43378b2317ce 0x1a642fa8ac10bfa 0x111c49e893f128e 0x23dc49889391276)) (q (w 0x24cc05e8935128a 0x11f436080391282 0x53c55c8b5c80ef 0x2092046c4e109c6) (w 0xb341a582970eb6 0x1ccc388871507da 0x1fbc56388430e5e 0x248427e85510fe2)))) (q (q (q (w 0x138c269808d0a4e 0xf6418682bc811b 0x2b545d786bb00e2 0x22d41018c108123) (w 0x24434a8cf10e6a 0x24fc67289470072 0x188c05e8935127a 0x1fc43f98ac7101e)) (q (w 0x1b7437386d716ba 0x1384272886d011a 0x24c449c893b09be 0x1904499894511ee) (w 0x250449f8ce5128e 0x24f403b89430072 0x33d2046c0bd126a 0xb341a5829708da))) (q (q (w 0x1ccc3888715191e 0x251447b89390e5e 0x126c67d4091927a 0x28ac66f866f175e) (w 0x24427e8cbc829f 0x1fbc5638a230aa2 0x1884405880d101e 0x24cc672808d128e)) (q (w 0x24fc0a7845b0c82 0x250403b8943127a 0x23605e89350072 0x18c03480cd10d9) (w 0x188c57884e503f6 0x121423f84650c42 0x1a4c3f98857101e 0x147c2de8551175e))))) (q (q (q (q (w 0x18e22d864109fa 0x24841ee86991645 0x53c0468ba700c6 0x24ec49e893f0c82) (w 0x250c01c89411266 0x18e05e893500ee 0x313c6328a3b1669 0x1f3a03bc6690d7a)) (q (w 0x20344078ac71446 0x1dc38a408d8dbe 0x319435d40778e22 0x1ccc3978c110d2a) (w 0x188c03b8845158e 0x1384272886d011a 0x1b7c4a084df09c6 0x342422480e880ef))) (q (q (w 0x1f543ca882904ee 0xd2c13187530f1e 0x1c4438a82cd052e 0x2b1c51187330e5e) (w 0x202c406880f1616 0x24e436f80770c42 0x17ac4a1854f11ee 0x24d44a0893d127e)) (q (w 0x236018828880ef 0x29b414c8a5f0716 0x2f9c230866f0cca 0x251c40386991582) (w 0x24f449f85eb00ee 0x250449a89451276 0x2d8c0d0861680ef 0xa5e39b86b48123)))) (q (q (q (w 0x1da1a5c4610ac1 0x18e05e80630072 0xf7203bccc91029 0x10ae49d8921089e) (w 0x24b41f483231675 0x5e40d081ad116a 0x4f4250892b0b9a 0x318c2b28c2115e2)) (q (w 0x1b7c2c288930ada 0x342441980e8888f 0x206441587e704ee 0x21b2224c7d91212) (w 0x189446b84f3041a 0x12440881390926 0x1b1409e82891072 0x18f45d285690cca))) (q (q (w 0x116468784610cde 0x143c22484ab09c2 0x24e449d844709fa 0x15d42c0856d1262) (w 0x161444989350afa 0x111e4a1893f0dbe 0x11263ec882b1a11 0x242223c4471279)) (q (w 0xf74250844d089e 0x3084578893f0a32 0x111c28c884b18c6 0x15b401c86190e56) (w 0x18c05e89351602 0xa640f24039928a 0x2f9c5d285690cca 0x2b042fc84610cde)))))))) (q (q (q (q (q (q (w 0x24634c893b0f22 0x1d141eb82d30579 0x4c42b141e58b8e 0x24ec0f28ac11646) (w 0x143c2de8c1c8263 0x1a3424d84a10262 0x1a6404886450d16 0x224c580856d127e)) (q (w 0x24d44a280630b0a 0x24601c8947017a 0x2b04098c4611279 0x24428c884b0ac2) (w 0x15b449d8039128e 0x18c05e89351602 0x18e0d08b628073 0xaaa01cc0391281))) (q (q (w 0x2740fc4091808a 0x22d443681350332 0x318410d82231126 0x2a0449788d703f6) (w 0x199c2418662817b 0xf5e615862283cb 0x31d2223c3650e15 0x11f63208baf097a)) (q (w 0x1d1227fc4670ad1 0x2c8c2b043d587aa 0x1b9e3d781ea8bd7 0x1e46243848d14d9) (w 0x1d022f5c6990bd6 0x148a3e7cc750d9a 0x314c3e9c5c901f6 0x1f5622985ef0936)))) (q (q (q (w 0x15b42d28aa91125 0x113c49d8b950c62 0x251449989410fc3 0x201e01c89370232) (w 0x24bc46b82010865 0x18e2412c4130842 0xfb41ba856d185e 0x1e543ab881d0256)) (q (w 0x141413b805b1032 0x1b2436383c5078e 0xbcc412892b0646 0x25043378b950d7a) (w 0x1d845858a23127a 0x215442d87cd0f66 0x22d41f4873310be 0x24c449d85cf0be6))) (q (q (w 0x251436f893311ee 0x11b42278039126e 0x91c58b886c8a0b 0x16944498c0f125e) (w 0x29cc31881fb0ada 0x24cc4a2893b172a 0x20762278039126e 0x13f429180fb1282)) (q (w 0x113c3818505100e 0xe449b87d50232 0x1762282c9471286 0x24e42748ccb0ada) (w 0x7cc49a89451262 0x25042ecc039126e 0xf4446b48079266 0x2e5431b43d18452))))) (q (q (q (q (w 0x251c5cd880690a7 0x24cc49a850307a2 0x22d44a28039126e 0x140c4a386df16a2) (w 0x201e4a28933126a 0x224c46b8bdb1481 0x330c2b685a5031e 0x1b7c49d8b950c72)) (q (w 0x18044a089350a06 0x201c2e786051982 0x140c5a888b507a2 0xe449b8505126a) (w 0x251c4a186df1266 0x3ec40e4505928a 0x24fa403c4fd0a46 0x24f2282c92d0a0a))) (q (q (w 0x2e543188481029e 0x24dc420844f1276 0x5e4556481d8072 0x250242bc5c70db2) (w 0x209240ec93f103a 0x1a541798735151e 0x119435e8af50512 0x53c33781e51646)) (q (w 0x2e5449e83e90c82 0x24fc420844f1276 0x20742f988b50b9e 0x251c01c89370a0a) (w 0x24f240ec941125a 0x120424686b519be 0x24ec5ca8631104b 0x18e251dc841089e)))) (q (q (q (w 0x28ac27e848107a2 0x24cc4a2842b0cde 0x2104227893b172a 0x28ec520c615127a) (w 0x2104227881d089a 0x14162828039126e 0x24fa40ec11d0aa9 0x2c29045058a0a)) (q (w 0x14144a04a3b894a 0x24cc3ea85d88a0b 0xe449b81f31286 0x201c3f045d9927e) (w 0x24cc01c8937128a 0x1f86227844d1286 0x224c1cc83a11849 0x201e2b685a50e2a))) (q (q (w 0x10642088c2f1891 0x288c403863903f6 0x1cbc42f885b0f9a 0x13bc33786b50d2a) (w 0x173c2f988b5127a 0x1b7c01c89370fc2 0x113c38189451286 0x1f8628289470bb2)) (q (w 0x16944978ceb1125 0x18c40fd8c290ada 0x113c4a2893b10a6 0x140c01c893709de) (w 0x224c5ed8ca4900f 0xf4431c856d0b4a 0x24d428188070c2a 0x250c36f89330fc2)))))) (q (q (q (q (q (w 0x24dc277844d128a 0x176422787030072 0xa221e8c9470a0a 0x53c0f2846515ea) (w 0x13bc20c893d0c82 0x24fc01c89371082 0x20920a7c3d10a0a 0x18c2282c84109de)) (q (w 0x113c22685051482 0x24dc1e8884109de 0x250449f814f0072 0x22d45758c5a829f) (w 0x214c2c5863487a3 0x30416880828a0b 0x1aec3458821037a 0x1a6c2e484cf0d1e))) (q (q (w 0x18c2041c4e90936 0x20c08c8b7909de 0x2504041c93b0a0a 0x46601c8937029e) (w 0x18c427784e903e5 0x46608c893e837b 0x15a4249815d0c71 0x25043378461172a)) (q (w 0x1f341e88893127a 0x2de4575873310be 0x17b42f78cc10be6 0x53c49d81190b9e) (w 0x1b7c4978039126e 0x4664a289471286 0xe8449f869b1951 0x18bc5bc85951126)))) (q (q (q (w 0x14140de81fb0ada 0xe449b814f1276 0x11fc600415d928a 0x5744a043d1889e) (w 0x1644546415d925e 0x159c66545d99062 0x24dc0a785d90c56 0x4640ae89410072)) (q (w 0x5760de89408233 0x21042c88a8d1281 0x146409885608acf 0x18be514893c8263) (w 0x1c0e226866f192d 0x210221cc1150871 0x24dc0a781190c5e 0x6f208cc9410072))) (q (q (w 0x18be0f98ccb0bde 0x24dc0a78083127d 0x288c5ac40838072 0x33cc49a47e1958e) (w 0x250c49d85050106 0x24dc0a78119128a 0x18ac2ec40838072 0x7cc31780830bde)) (q (w 0x20e01c8937029e 0x15a42098af50119 0x24f433784610cca 0x53c041859109de) (w 0x250401c89370232 0x24dc0a785670107 0x2b5c65d45678072 0x200c27e85d98f06))))) (q (q (q (q (w 0x24d423f817f0ac2 0x21042c8884b0c62 0x18ac09886148c57 0x91c45a88d710da) (w 0x159c0fd823f0466 0x2104226844f0b22 0x251c0a781190106 0x3072041c039126e)) (q (w 0x18dc0f984c508a6 0x1e4454641199736 0x24dc49f89410263 0x46455180830072) (w 0xe449b80831276 0x307434f893e8233 0x30720a7c4530106 0x53c0f945678d4a))) (q (q (w 0x17220a7c039126e 0x148c00580fb094e 0x1e4449f44a7978a 0xe449b8083037a) (w 0x19120a7c14f1282 0x1a645368c750cde 0x18b449f8941037b 0x53c55186030be2)) (q (w 0x24dc041893b0232 0x19bc53641198072 0x18ae49e893f029f 0x5d40bb80eb0225) (w 0x20c277862a8c5f 0xe449b81191082 0x18ac4a040399282 0x1a0c67088b48107)))) (q (q (q (w 0x328461c86b50bca 0xf9c49e81198cda 0x235c60480390a9e 0x168429e8c408c57) (w 0x171c2e4849b08b2 0x17944088624900f 0x6641e388b50f7a 0x24ac191880702f2)) (q (w 0x24f4608893b0842 0xe446b862b09be 0x24bc60881188c57 0x1da08cc8d71502) (w 0x30442108627173e 0x46454084df125e 0x18ac4498577127a 0x46601c854f11ae))) (q (w 0x1f0c191811f0e99 0x10cc4958b9f1126 0x24bc60884210b52 0x235c49d8a81170e) (w 0xbcc2278943128e 0x18ae01c86770d7a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(28,2031790),(49,8966104026352293486731),(59,1589806406616678432),(65,139102181204142),(70,819750800968704151),(72,70124486732194071539032209),(94,8080457604843490779166),(99,2515266406971510306941989988876316),(116,916177787583101432530488442964),(140,22016489049342427117385354806656893540502266445854),(152,9335137998014946812064),(167,9335137998015349522633),(174,123709823844526),(211,986383986577334406),(216,981886983952629915),(217,3383607),(222,626470808782878213465190269129),(227,71032509456158426205110425),(229,1044962122311327945),(242,127008761258150),(249,123708749971630),(278,1040450275608436886),(294,161630893957126),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(315,2900067),(317,16242262243),(320,623993417178057513059625566343),(324,819750800968704134),(331,9335156015712461103312),(343,163830185680906),(347,1062978718233223343),(350,837765199746654346),(404,11289668611578937106450),(405,11289920813158069854226),(406,11289920815357093109778),(413,837769598330101906),(414,1089973376620331187),(415,1089973376486105234),(416,1089973376620322962),(421,1040450275608510665),(422,16617053857906804222971012032785301525),(449,1139547610761887957),(470,1121523865061089449),(488,8929206035155875668169),(490,9335115471767922434203),(491,29319845722928921511723030),(494,1094503916161794222),(502,13873572905823675023432),(533,76171477315286115515252910),(540,118761684885527),(547,1135043461982617789),(548,7707625169459994638185018553860162),(549,14794739153262386675778),(574,8966180598543021744346),(587,1558361475721682970),(588,247615514018863101733507317766),(595,73148646153823890047664332),(639,1040450275608019079),(642,8892357587952868188320),(644,12470404365078758055954),(645,2312442308819152052944432278290450),(646,12470512453668838203410),(649,118211795427475),(686,73752592532275843088703636),(691,76473708765689470978261197),(696,122408203798455938494070850),(748,10588994098295986184221),(756,2028478672963555933725056765018140),(757,9335137998014275797193),(776,1135030266232520860),(777,1094495120471548054),(781,1139544311555875029),(782,1085496717980950733),(783,8966203116541158547657),(789,41875590807098904195260562651222376478),(791,534854176828936409132123234440),(799,282280554095039643588122443794),(801,15705358563),(802,16242229475),(803,136355885326525),(821,197919140020264),(830,1080992019110232232),(831,74962293209726508034818248),(832,1117024664621220008),(843,200118431744044),(853,76171219020335037466517712),(854,1135039063399170220),(880,13872496542212319518776),(883,29319845686869884500394006),(884,13724918087124272185396),(885,2515308503280075497729613917339700),(886,13724936103172250435636),(897,9298244509318174605513),(898,1135043461982863540),(899,1117027414004367540),(900,1135041812513849524),(901,1135043461982617780),(916,1031448022679232632),(933,14351864145614343323654),(935,14499438098204019736582),(936,14647012050793696149510),(937,14315123789751604543522),(938,2312442300355490579888528234397714),(939,14942159955973048975366),(940,15089733908562725388294),(941,15089887040847405711394),(942,3449143),(943,3514655),(944,3547451),(945,61357597517900201402712124),(947,3481873),(948,3547409),(950,3252501),(954,3449113),(955,3514649),(956,3547417),(958,3416349),(959,3514653),(960,3383583),(964,1121530462063755417),(965,3547423),(966,14499591230488700059682),(967,14647165183078376472610),(968,1139543212648243401),(969,963869287847886934),(970,3187043),(971,990912324880752787),(972,3186983),(976,3350827),(978,3186995),(980,4766940730859954602618954276257949),(981,1116976274834137143),(983,1292586425543950368),(985,3547447),(986,1121528814205984976),(987,3416379),(991,1711498158918041660),(992,711649014735487006),(998,3547457),(999,626471110829865676385589756092),(1000,2028448957264014187361744988487686),(1001,73148129640483477639553226),(1002,8929282601297611768013),(1003,3318105),(1004,14942313105852063088706),(1005,15052993570294320398402),(1006,126453636219014),(1007,3383631),(1008,8539926957975572295963611270709336),(1009,3481935),(1010,62871706699349633019265160),(1011,3187027),(1013,1089951383434608754),(1015,3383639),(1017,3449175),(1019,3514711),(1021,131951194357894),(1022,1085497268139204777),(1023,2842911),(1025,1288047087694594065),(1027,41377110011421628939620850015736643737),(1028,702641815480746012),(1032,3514721),(1033,1116972981198831736),(1035,128652659474566),(1038,12617969311017995591705),(1040,8929287106547042967691),(1047,436897544447148049),(1049,3121523),(1050,3416435),(1051,3449203),(1056,133605763907758),(1059,69823509818040105039192202),(1060,1292566082363998234),(1064,11585118278274758623261),(1065,8892357587952868163744),(1067,777500098112323837167787278395),(1068,837771247530205330),(1072,1135043461982617785),(1077,8412526043962317013138),(1096,684627416971264024),(1113,1062978719844114637),(1130,11806208973589243494429),(1148,837771247731761298),(1150,819735405792378934),(1152,837749804301860922),(1154,864771402066083904),(1156,14315123807345938333762),(1158,981864992377716826),(1160,1008886590141939808),(1162,73753441132045579415355603),(1164,1085489020191482032),(1166,11806461178466374254617),(1168,623996742166823858302160109778),(1170,1950094376806252576),(1172,1135006073687965820),(1273,1139547611231617208),(1289,1094495120471548102),(1290,1026940026280878284),(1291,2629919),(1292,1445673074652561430),(1293,1117024664016846937),(1294,10551947470165694996502),(1295,1950094376537817120),(1296,1292568830941724704),(1297,3449209),(1298,3088705),(1299,1445722008624889912),(1301,1094503917638443206),(1302,1026940026482163865),(1303,3088737),(1304,36574286124865180886564896),(1305,12986944725439260139551),(1306,2892063),(1307,36574286156372784414244886),(1308,3383611),(1309,8043744303020015976651),(1310,74962256293719262832951494),(1311,1026940026280878283),(1313,9039999100585275711690),(1314,1080983767806124125),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,1080949676838461499),(1318,1058439931279917086),(1319,1040450275608043655),(1320,10551947470165694996494),(1321,1008885485730537503),(1322,1094477525801844870),(1323,1080987620124303517),(1324,11437526296992653131814),(1325,11806479192865622130736),(1326,134704738697353),(1327,118211527385238),(1328,10551974489564368805902),(1329,1117027414004408500),(1330,139104596893867),(1331,2629947),(1332,309514328670813196232205615135),(1333,8154325639884241059904),(1334,1139543212648366288),(1336,1026940026213769419),(1337,8412728728488691105946),(1338,1044962122311065775),(1339,1121523864993988761),(1340,1139547611231568050),(1341,1139543212648317130),(1342,1013424278857842841),(1343,1121530463808848073),(1344,1581086),(1345,5940563246797531381790),(1346,65289669010057027776749704),(1347,2892097),(1348,1445708812874547232),(1349,29319845686888028388589600),(1350,1085491219751575712),(1352,309521584070549411513952895005),(1353,707150362641645626),(1354,3383643),(1355,29319845736440270149648410),(1356,2842939),(1357,2580767),(1358,3121499),(1359,1134987379708313724),(1360,2028448957264014187371642338213922),(1361,1139536065151606984),(1362,1589806406616612896),(1363,1139536612692541596),(1365,2629943),(1366,1414228693312036890),(1367,2810167),(1368,1292563883072208918),(1369,16980418780),(1370,2810143),(1371,26599578080272879938953242),(1372,3088727),(1373,1292563883072307222),(1374,7896026205551691227270),(1375,9150548936445525671993),(1376,1139536064883155144),(1377,9150593984536427307062),(1378,2892119),(1379,3416445),(1380,75263602133733207933354120),(1381,9150593972441799458873),(1382,16980418748),(1383,1035946675981140168),(1384,1418664672638681126),(1385,1139547611231699122),(1386,1094504467595583658),(1387,3416411),(1388,2842967),(1389,1139547611231748312),(1390,136904835776598),(1391,1139543210836205744),(1392,1085494517078286505),(1393,16712016046),(1394,121508719665298),(1395,529890930916863476570406436878),(1396,1134992872366907451),(1397,1135002774078496829),(1398,1135035759427330109),(1399,19647110820264355939139598),(1400,95667310641286),(1401,16309330130),(1402,132505111175335),(1403,74962293209726508034556072),(1404,1035930179481075739),(1405,16711983288),(1406,132505715417264),(1407,8117553799512282800302),(1409,9298167939323382202461),(1410,72846304000435343800713352),(1411,129206173802669),(1412,3039547),(1413,3383667),(1414,1445719259778662450),(1415,132506721845357),(1416,1116998273120780461),(1417,7084382987553988771984),(1418,1715907196183052320),(1420,8412701704141611303112),(1421,2332704912893443004169322554933270),(1422,3039543),(1423,1135037413930401964),(1424,3121463),(1425,132506990485703),(1426,2028404384168011861222355525255174),(1427,1693481561117065272),(1428,13872496542762679066649),(1429,9298275992726473170974),(1430,132505110683697),(1431,977373487780929670),(1432,1117021363333701687),(1433,1445688469694529562),(1435,6863008486290155315225),(1436,3121467),(1438,129207784136843),(1439,8892393616199057277072),(1440,11806461178466844147744),(1441,1139543212648317098),(1442,32946918311657541894422572),(1443,1139544862318485724),(1444,7084261359569871495198),(1445,13651108582383788974135),(1446,851278747542053002),(1447,1445686270402904086),(1448,4612208486017445355549),(1449,139104060407989),(1450,11585073225236054728730),(1451,1085497268072218825),(1453,1139545411738575036),(1455,76170407025783484955279484),(1456,9150449786876590481433),(1457,1094495120404332698),(1458,8412728729038447345864),(1459,7084252354570109820987),(1461,1026942225639637192),(1462,70125667395848190443806784),(1463,118211594494102),(1464,120410617782426),(1465,1049462423001170121),(1466,1103507267595632840),(1467,11326598117525976858630),(1468,1026944424662982860),(1469,7084401006900703273116),(1470,1013430876397363357),(1471,564568668109027016408521334934),(1472,1121521666642092236),(1473,1026940026280837319),(1474,1026942225236984008),(1475,76171514204269013838266580),(1476,1026944424931451080),(1477,13872496542762007986201),(1478,1013430876934234263),(1479,7084382990303103352984),(1480,75264635363109006095352008),(1481,8302007728900605739158),(1482,1085492869623087313),(1483,9298280542513307254996),(1484,123709555318944),(1485,123709823721632),(1486,139104060383445),(1487,819750799894126649),(1488,119311374540934),(1489,29319845722916825407553568),(1490,8412683683694915035271),(1491,133605831188693),(1492,1094498968963555482),(1493,1139544861244612796),(1494,136905573990569),(1495,1094504467595583690),(1496,1292586425544015904),(1497,29319845722898681519357974),(1498,10551929440923711389721),(1499,1094498968359362743),(1500,27808651491856696322809878),(1501,309504657042854804172140847118),(1502,127007620407462),(1503,1099011915513651410),(1504,1292566082363932698),(1505,1121520016703504534),(1506,1053963273782313164),(1507,16926990841650492131688462),(1508,11806479192865420607517),(1509,36574286084320138514333728),(1510,11585118263981107462170),(1511,1121528813870252208),(1512,29319698144468883111936022),(1513,1026944424662892697),(1514,132505110650929),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,36574286084332234618626073),(1518,10551803340134145040406),(1519,68916704768357243251392650),(1520,5756068777307792465944),(1521,515043509127709532471063355532),(1522,12765709902292852490266),(1523,132506990485680),(1524,1139539913509281994),(1525,29319845686869884500393998),(1526,1441240395807162424),(1527,12654984380961251581974),(1528,16926990841650492131721238),(1529,26599578134303431016497166),(1530,10551929453568162258970),(1531,1085494518957400233),(1532,1585320401054539808),(1533,7708172398800109287980992238673949),(1534,1044962121573015718),(1535,98967724851368),(1536,8929206035155875692742),(1537,4243188036700694315095),(1538,1445724207111176252),(1539,309517654397557380915957006361),(1541,1585381974309830688),(1542,9187577559523492823249),(1544,95665900724254),(1545,8966176068551625236614),(1546,1013428677374058641),(1547,130307229155533),(1548,1121520017039089872),(1549,37782916774041237999468570),(1550,9335169527061367455956),(1551,309514329667067985549920043037),(1552,118761685926023),(1553,11806780993963838275616),(1555,11584825526706189361181),(1558,1121523315976634537),(1560,1099011914909294775),(1561,1121523315976364201),(1562,1121529913046130869),(1563,8560329705974331408583),(1564,1044962122311319752),(1565,11584848044704326213661),(1566,10551929440373620023313),(1567,123709823778905),(1568,1121530463808970968),(1569,1288047087694561297),(1570,986407080080089238),(1571,1139547611231781084),(1573,9187514500331140169928),(1574,62870046267194771252543623),(1575,1085495067505336465),(1576,11678244922),(1577,1058469622188753101),(1578,1711502556964552764),(1579,12765561280205473407007),(1580,76171477315282266889027794),(1582,1589837196700745816),(1584,95664021446681),(1586,8892127876326069903391),(1587,1121530461929537689),(1588,3514715),(1589,986403780672577675),(1590,11437373169657520209951),(1591,9150648036531136757960),(1592,1139544861982810325),(1593,8486515702034347999432),(1594,1062978719844090060),(1595,1697892797673570336),(1596,8892141388779387945105),(1597,1139544312227045589),(1598,1139544311555612853),(1599,1139536064882999453),(1601,123709354016928),(1602,132506990280809),(1604,9335151509363786260680),(1605,86441553801710807428620317),(1606,626472622171585122908373622984),(1608,133605831123122),(1609,846853145309220565352855535686),(1611,9298244509318241714380),(1612,8296213655892576140887563882840074),(1613,1012672734756945604285477224482),(1614,4612172457219889520669),(1615,9187573055923462799573),(1616,5050916748231341980135400279605280),(1617,981902380739747991),(1619,123708816728209),(1620,596758433233301074223644999712),(1621,9335169527061367455961),(1622,134156727500883),(1623,134156726722611),(1624,120960977616923),(1625,623997044324487282064988283088),(1626,132506990739537),(1627,66195108797988960276586557),(1629,12765709898993713274909),(1631,9187573055923462873301),(1634,2332724719933960997886116241883142),(1638,1121502422503899308),(1639,1292583676697788442),(1640,968389378673074311),(1641,284744042757759830836367278102),(1642,1139545411738632373),(1643,1139544860908806301),(1644,1135039063399170219),(1645,76171182140359338062610634),(1649,36573216146123571549315086),(1651,9335115476166841434269),(1652,1058466873409249419),(1654,32946918311657541894422589),(1655,1540279456911474763),(1658,31737992437986521172475938),(1659,76473265854643675704074271),(1662,837765198873780275),(1665,1666456664415027250),(1667,8929264583050610270409),(1668,14021164875010884206668),(1669,217710617788460),(1670,1085494518957547718),(1671,1085494518957662409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc3158487170d 0x251c49d8119089e 0x235c62880391286 0x2e1a08cc941126e) (w 0x69c40385a9089e 0x19b463080bd1126 0x235c01c893b127a 0x46649b81191282)) (q (w 0x10cc39a82f3161d 0x205440687cd158e 0x18ae65084df0c4a 0x19b4540892f1822) (w 0x25043a6c039127a 0x11642d48b86900f 0x224c45a85fb0bee 0x2a044978c610436))) (q (q (w 0x1162412c93b0cda 0x24f2418c5fb0bee 0x201c412c039104a 0x2e1a425c9470b9e) (w 0x132466c49458ce6 0x2502514c68b0d26 0x46649b81191096 0x126c425c59708b1)) (q (w 0x66428785c9170e 0x1ea6336893b0f52 0x1ea445a85e50c55 0xaba3d4c9470cda) (w 0x24f2520c78f0f3a 0x2a044978c110f52 0x1ea601c894711ae 0x25020a1c14309fd)))) (q (q (q (w 0x120c5c347a98f52 0x15a424d84a117be 0x4e40e385c915fe 0x2f444981a70b36) (w 0x1ea446b893b18c2 0x19b431540bd8072 0x173c4038946834f 0x24dc08c8933017a)) (q (w 0x71c4128940838f 0x24dc08c8933017a 0x172451f8726817b 0x10345ff8199053e) (w 0x1adc37d86fd05ae 0x2d1c33687450d6a 0x250420e893b0d32 0x24f401c88d71502))) (q (q (w 0xbcc5454119926a 0x1a645368be709be 0x86c49683e51282 0x2a04339892f083a) (w 0x29b20e3c03911ae 0x18ae26f89410cee 0x17f445a81c71279 0x2f408c85cf1582)) (q (w 0x2f649a89371276 0x1cfa08cc0350511 0x107467e41c78d4a 0x198c08c86608f53) (w 0x11842cb85688233 0x2f605e893e900f 0xa1c39385591741 0x198408c86630702))))) (q (q (q (q (w 0xa1e2e385c90d06 0x1f0c2198cb715d5 0xa1c0bc81ed0f02 0x319418a8313125e) (w 0x1ad435e886d05e6 0x251c26f84d509ca 0x24f401c89410cda 0x145c5d08b86850f)) (q (w 0x198c01a8af10a36 0x2e1a412c93b0cc2 0x29be3368c410a7a 0x209434186b514e2) (w 0x24ec2e385c90942 0xe0408c48258cda 0xe063318c2d0e4e 0x16342e1849b08b1))) (q (q (w 0xe045d084810ab2 0x29c63308663006a 0x1ad414f8c7909f1 0x170c3418a8b8d6e) (w 0x29bc22784530dfe 0x29c46208b870e4e 0x1c8a537c93b0cda 0x150c21a8a8f871e)) (q (w 0xbcc18a8a3f125e 0x24ec34186b70d6a 0x1a6c27686b49553 0x189c5438aa895e3) (w 0x15b434186b718ca 0x14e442585229553 0x2bc455485c301f6 0x29bc2b6882f10da)))) (q (q (q (w 0xa1c412817914e2 0x24ec49e89410cda 0x1162143c9370072 0x163422c45238cee) (w 0xa1c05e48258b2e 0x19cc0e54287926a 0x212e0a384fe8397 0x29be33084811871)) (q (w 0x29c62d485a108b1 0x2aa627e8cb117e9 0x47426984d515cd 0x15b441288931266) (w 0x17dc4188b870b52 0xc5449781a715d6 0x1af443684c918ca 0x24ec26f84e50d6a))) (q (q (w 0x19b42e7894703c2 0x151c5c34ae78072 0x2bc63368c4115d7 0xbcc1c78ccd1845) (w 0x116436e8afd0e46 0x1a54264869d0e5e 0x2bfe2a085cf1276 0x28562a084c31429)) (q (w 0x1ad435e8c6515fd 0x20343e68ac7142a 0x2bc42b68621102a 0x251c49d866d15ce) (w 0x2e1a573c0390b9e 0x2b3a57fc44f0cee 0x2b9c49e4b01970a 0x2c3e34d86b495cf)))))) (q (q (q (q (q (w 0xa1c49b8ae71281 0x2ffa143c935017a 0x1bf439382d7053e 0x2d1c33687450d6e) (w 0x1f4c2e14ae78d32 0x1a8458387448fa7 0xe45738940962f 0x2cee34f8458966b)) (q (w 0x1ff440a8925125d 0xb5c26f8bff0c4e 0x1bf467b83df05e6 0x1e443a286b70d6a) (w 0x15b434c8b470cda 0xe459a89410ffb 0xa1c05e8937127a 0x2ffc185892e924b))) (q (q (w 0x2f9c179829f086a 0x1cdc4a08b35871e 0x19cc39087270dfa 0x2d6601c893b1582) (w 0x20e49d8a150105 0x1f340418b591279 0x22d41018625102a 0x173c56085fd0c56)) (q (w 0xe449d8287124a 0x20e05e8937126a 0x171a05ec3e70861 0xf9c2194287833a) (w 0x25c1938b248c57 0x10c40f683c7068a 0xc9e3e6878b0ec2 0x2fa2041c083127d)))) (q (q (q (w 0xfdc3a148b58936 0x82408e8bd0924b 0x113c2448b8696b3 0x2da60ae808296bb) (w 0x17bc0f989451279 0x20c49a8b690bda 0x5724a2c93b0072 0x24d404189450be2)) (q (w 0x164c3ea893e82bb 0x24d4041815d1702 0x2ffa041c0391276 0x1bfc54583bd0d3a) (w 0x310457f8b870e4e 0x24ec49e89410cda 0x114c3368b8682bb 0x24ec0ae893d1282))) (q (q (w 0x15dc449803902bb 0x20c4a385d51806 0x1af249ac9371286 0x217414f88111816) (w 0x1a5434e872f17fe 0x1b7437f84531516 0x31046308b870e4e 0x25044498d070cda)) (q (w 0x24dc49d815d127a 0x175449a8933128e 0x20c2d98937128e 0xd94384415d8072) (w 0x25162058744926b 0x2a1c59a4b698d42 0x21b449782230c4a 0x2a2c5ff84f30616))))) (q (q (q (q (w 0x1bf414f84df0986 0x1adc35a85cf0e4e 0x1a64573866d1882 0x5744a08039126e) (w 0x1adc14f872682bb 0x29b2545c6990cf2 0x57449e4ae78cd2 0x2e1c336893c82bb)) (q (w 0x24ec57f81f308a6 0x7ca59ac03902ba 0x25020f9c44f08a6 0x12f460c4b35966a) (w 0x19643454b878976 0x3026571803897d3 0x2504607cb9514d9 0x5740f98b351812))) (q (q (w 0x1d320aec93f1276 0x224c10f89410126 0x15b460189330b36 0xe44a180830baa) (w 0x14c3e8474d82ba 0x1374058803b08e2 0x1404283874d0166 0x24c449c8be50b6a)) (q (w 0x24ec41284ab11ee 0x24cc2cd8893043e 0x1da401c89431806 0x202c54a87df102a) (w 0x15b404185d50c42 0x1404662405382ba 0x24ec51f868a8e9b 0x1b940728498966b)))) (q (q (q (w 0x1b963a686c50d96 0x16dc372863d1669 0x2cc01d803d0e9a 0x2a54585805309b2) (w 0x2054405821f0ed2 0x13b4179862110da 0x1a6c35a86b709be 0x19b447b8939127e)) (q (w 0x163449d88251282 0x300c499859b1126 0x250c04185d50ada 0x2e8a01dc15d0072) (w 0x28543fe403d87ce 0xe449d894114da 0xec4a38c0902ba 0xbcc35b894080a7))) (q (q (w 0x2ce40a87cd086a 0x1b9626f8a6d1281 0x2e7c63080b30c4d 0x20942cd869f1126) (w 0xe40ae856d1276 0x6443e840b38dca 0x16ec06f812b08ba 0x1fdc63485530aa2)) (q (w 0x174c2e886cb1072 0x29bc2818c030c7a 0x24ac49680b31266 0x10843d4841d125e) (w 0x24e402988d71502 0x250c04188f71262 0xec4a3815d0ada 0x33ba095c93f1812))))))) (q (q (q (q (q (q (w 0x18f436588390fee 0x2cc4998a6f0a06 0x2a0421087a9125e 0x4ac49f805311ae) (w 0x5742b689430106 0x24dc604803b128e 0x2e54587403b927a 0x2e040f9894100a7)) (q (w 0x57401c803b1276 0xf7201dc93f1812 0x19042408a6f0ab2 0x2c5439940839456) (w 0x4ae61681188167 0xe020aec51f0db5 0x2b0462341918c82 0xe061f381a683e7))) (q (q (w 0x7aa1eec2df0e85 0x12fc2e146e58236 0x17e4623474d8992 0x14643a688248ed3) (w 0x1ff626184588f53 0x24fc57180831279 0x1da2041c03b0072 0x1aea3b4c8250f52)) (q (w 0x64449f47a98986 0x32a0c8cae3127a 0x64401d486d80fa 0x1d0201cc0830072) (w 0x245436a403b8d4e 0x64632081ca8107 0x116247bc3e917f5 0xb5415e49158d36)))) (q (q (q (w 0x24e61468aa0925b 0xbe617c878d0f45 0x11623d1c53d08b1 0xe0c22c493d8df6) (w 0x20c42e443839582 0x116434f8c1c927f 0x20343f0880e9283 0x1b7c39947e18c46)) (q (w 0x2a065178622928f 0x2b8e202840117fd 0x7ba587c44f0c1d 0xd1431f4b158252) (w 0x1f6441e86e8868b 0x2cd625e8b6a8c7f 0x2e7e1a985310c7d 0x2fee28886f10da9))) (q (q (w 0x2e7e39a8b9f0e5d 0x1162604c51d0ac9 0x304634c8791173a 0x1af250fca1f1029) (w 0x114c2d54c23853e 0xd5c19d4c25889a 0x2e1625e8b849853 0x189a143c51f050d)) (q (w 0x1fdc41c4c2b98ba 0x159e2298566985f 0x312633a83bd0e4d 0x1542628c5030aa5) (w 0x1b7c5e54c5b8a06 0x4742818bf298bb 0x318654c83c898bf 0x2e042c985ef0fa5))))) (q (q (q (q (w 0x3196551894098c7 0x1d0263cc6fd0e49 0x1c6c22c8ae30992 0x150449d848d0cf2) (w 0x1d0c352893c9903 0x19dc33c8ae30e8a 0x2854390493b9276 0x168c5514ae38e7e)) (q (w 0x317a2d1c6390c6e 0x46c5e34c878126 0x325637b8742991f 0x1ad2650c6f70e81) (w 0x2c6a652c4590992 0x6bc2e34cb7823e 0x1cfc38d86b49973 0x320449d4cbd8d4a))) (q (q (w 0x32062a187089277 0x16da660c4c10109 0x190451e4cc3830e 0xc407b8254947b) (w 0x331e1f38948998b 0xd3201ec5d50079 0xa4416484b50a66 0x23f21a6c1bb0372)) (q (w 0x16542b44cc9832a 0x307e2f28c1e9997 0x2582666c6d912bd 0x4e444a4cd98742) (w 0x1754544862a99bb 0x2b0c2c28cdc99bf 0x1a4a66ec61912c2 0x65c6644ce18c82)))) (q (q (q (w 0x3016602862a9993 0x333636e86df1999 0x33960c4818b0eb1 0x33ae1ce83eb0861) (w 0xfac218834f0e65 0x18143008458869f 0xf841cd843099df 0x2b7e2768ade8737)) (q (w 0x255c007800d11f9 0x33ce2ff874499e3 0x120433282e915f9 0x12344ae892b12b2) (w 0x1b7c2ea87e099ef 0x33c60048cf08fc3 0x1c6c32288b3168d 0x29b434c8c110cda))) (q (q (w 0x33ee173892a99f3 0x33f635a866d12b1 0x253c67fc5d51805 0x2e044128d0192a6) (w 0x33e44b18cfd0d36 0x257c4ad856d12ae 0x21bc627894a99f3 0x28b444a821f0442)) (q (w 0x1c443348cff129e 0x1f84397885b1446 0x1b7c2b689570baa 0x316c26b85b48fc3) (w 0x1cbc42a87ef152a 0x321c46c4cfd8a06 0x22dc11e822910de 0x253c0fd8cfd0bba)))))) (q (q (q (q (q (w 0x2f4c5bc8637112a 0x150436f87e112a6 0x1a6c34c845912c6 0x33dc2b689570d2a) (w 0x23623f0c95f12b6 0x6344a988b716fa 0x16ec2e785d50bba 0x206424a87570b6a)) (q (w 0x18f413b80e10d16 0x154c36286c9003e 0x23ec4a6850318b6 0x225448e894a803f) (w 0x18dc2ca823f03f6 0x17542ee8953116e 0x41c0aa491d8b9e 0x45447b83a3007e))) (q (q (w 0x15ac22483290f1e 0x13f42838501068e 0x1db413b86c50d8e 0x209c41487950f4a) (w 0x165425588951a12 0x23ec4a6895716f2 0x1cbc166856d12aa 0x252a01fc6df0e66)) (q (w 0x139c1f3886f062a 0x14041a384490652 0x9dc36286c70a0e 0x342441387950f4a) (w 0xfc4a986210966 0x253c48e872f0e66 0x2c2c5638811003e 0x1de43b087ef152a)))) (q (q (q (w 0x210c422884d0f9a 0x253436f8711109e 0x257c4ad856d12aa 0x1aec17986b50cd2) (w 0x7e67c89610fc2 0x159c25e8cfb0d1d 0x1aec00f89631822 0x255c67c89610fc2)) (q (w 0x82c315401f92b6 0x108c20d88d91292 0xc1c4a5886f007f 0x24ac35d82f3060a) (w 0x106c663894a82ab 0x55434a8731082a 0x213c42287cd158e 0x24ac2b686df0e22))) (q (q (w 0x2b042b341558cd2 0xba433243299822 0x19b4224c6bd0747 0x258c0aa844889cf) (w 0x24ac27389610652 0x257c00f895112b2 0x7e4ad8cf712ae 0xca62a185390da9)) (q (w 0x1126320861d08b2 0x1aec56a82e51255 0x199c19484590d36 0x255c00f89590c82) (w 0x7e4ae895b19ee 0x20bc273c42311b1 0x24ac2b685c902f2 0x139c0c7882e8edb))))) (q (q (q (q (w 0x28542b6876d12a2 0x254c276886f12ae 0xadc4a4895d09d2 0x24ac00f84c50976) (w 0x28ac601895e8edb 0x15b42c6866d129e 0x1db422c895d12b2 0x251a3f0c95719ee)) (q (w 0x25244af882787ce 0x105420d8bbf1296 0x203456387e112c2 0x137c2b685d50c42) (w 0x258c29c892b12b2 0x11642a1895d168e 0x7c50a8cf70eda 0x82c64347e192ae))) (q (q (w 0x2efc4a588d912be 0x24ac4ac84150846 0x13d44a7889510de 0x3402414cb7917a6) (w 0x15b44ab8bd3145a 0x254160832691ef 0x10c40f683c90522 0x1f343c587610c56)) (q (w 0x83c51983e7102a 0x106c4a588d91292 0x171c0bc84150846 0x24ac4aa88fb129a) (w 0x14e426f856d12a6 0x258c4ac844912be 0x11642a1895d168e 0x7c50a8cf70eda)))) (q (q (q (w 0x10544a5432792ae 0x288c38a83a1123b 0x108c46c8c3d0f0a 0x225443781790dbe) (w 0x13d42e38961129e 0xc9c2ce8b7917a6 0x11245a3895f12c6 0x256400f8a150ada)) (q (w 0x14e42a1892b12ba 0x255c67b876d08b2 0x25742b68828864f 0x33dc22c85390a86) (w 0x1f844a9444992ae 0xc9c4a8801f0892 0x1904194401f8eda 0x7e00f895a864f))) (q (q (w 0x28ca224c5390a41 0x207444a476d958a 0x255c5bc8bd3129e 0x1f8600f845b0ada) (w 0x5b240ec54116c9 0x3ec2e1482986ba 0x14c5c04ac58b92 0x1d144b14b658b3a)) (q (w 0x1f34219862b07be 0x25241118627102a 0xc1415b886f1296 0x285425d84ed05e6) (w 0x1a6c3da86b709be 0x2d944a9892b0ada 0x256c4ae89590cda 0x2d642734c0392ae)))))))) (q (q (q (q (q (q (q (w 0x2d6261ec95309be 0x108c43788d909ca 0x253c61e86bd060e 0x300c5388825112a) (w 0x255c3368b6512a6 0x256c00f845b0ada 0x2d66495895d12b2 0x189c40a87cd007d)) (q (w 0x252c43784e50446 0xfe1798305060e 0x15b453689630d7a 0x300e495895d12b6) (w 0x5b411a841b1971 0x1400380330052 0x28b447b846912a2 0x1c541c783a1112a))) (q (q (w 0x15b4193895f0dbe 0x25844ac895b003e 0x14e42a2854116b2 0x24ac4ab8cf708b2) (w 0x258c2b68a33145e 0x11642a08543168e 0x137c4ad895d12ae 0x78430c8cf709f2)) (q (w 0x24ac601891d0a8b 0x247613e866291ef 0x139e49588f709cd 0x105446c85451295) (w 0x257a2a2c92b0846 0x25844ac8bbf02aa 0x258c273853916b2 0x11642a08543168e)))) (q (q (q (w 0x256c4ae895719ee 0xf9c62e41558a8a 0x151634d86ba89cf 0x1a3247bc95b12ba) (w 0x258c536865905ce 0x24ac4ac88f7007e 0x23de4ad895d0d36 0xfc4b18baf1281)) (q (w 0x2fa435b403f92ae 0x255c50a84bb007e 0x114c34d801f11ee 0x25744958b5902aa) (w 0x15b467b895b12b2 0x196417386b6807f 0x1f820aac68b0d1e 0x18ac25d87c30fde))) (q (q (w 0x32ac32c89630d6a 0x21bc56a868d0416 0x7c179830705ce 0x254c5ac895912b6) (w 0x108c46c895d007e 0x106c4a484151296 0x1f8c26e48f79256 0x1f8443787f50126)) (q (w 0x1aec26f84bb09ea 0x116c21188d911ee 0xfc4a9892b003e 0x24ac0aa849512ba) (w 0x7c4ad895912ba 0x33dc4ab8155166a 0x24ac4ac895b003e 0xe84273401f92ba))))) (q (q (q (q (w 0x23644a58949040e 0x257c21184150836 0x2f4c4b18327112a 0x7c34d869908b2) (w 0x2d644b0803f12a6 0x256c4ac895d1256 0x7e2b6895719ee 0x129201fc5391945)) (q (w 0x33c20aac68d097e 0x100c1ff87e192ae 0x76c07681de8feb 0xaa42488be281db) (w 0xb6c3a248f781aa 0x190466d494185ae 0x123422c4b35975e 0x19041938a6f16b3))) (q (q (w 0x23f452a815c97c7 0xcc437986d697d3 0x30f616b86ba9807 0x328e1d883b70fc1) (w 0x22c265cc17f03d9 0x2b042e34cc78432 0x2bae575872099b7 0xdda678c3230d8d)) (q (w 0x1b741c786c5163a 0x2bda67bc7210e4e 0x13e267cc26b05fa 0x15042e34cfb8976) (w 0x2ccc2194cfd88b2 0x340607a82589667 0x17342e4853b0ff9 0x34161ad833a8ffb)))) (q (q (q (w 0x11aa684c6db0daa 0x34462b585650902 0x1b6a689c5190db5 0x345628c86d506b6) (w 0x146468a833b0db5 0x33f65b88cfc9a2f 0x1984333829d0511 0xf9410b84329a33)) (q (w 0x15945b78cfc9a37 0x347e2308d189a3b 0x1a2a568cad1078d 0x1992496c693125a) (w 0x118422c4d21891a 0x1d04264860e9a47 0x2c243644d258e86 0x34a619186c89a4f))) (q (q (w 0xdca57dcafb13dd 0x120c2b44d2b8646 0x1cec49a4d2d891a 0xb401786668e77) (w 0x15942308cfc805b 0x19b433149358ad6 0x34be57e891499fb 0x4060c181010371)) (q (w 0x21aa0c1c6770d69 0x194c1ec868d0d42 0x2eb439088f906aa 0x20940414d318e4a) (w 0x1a4c3a186550b7a 0x1b5c1ec83cd0d1a 0x1c8a699c6ef0daa 0xcec47c827516b2)))))) (q (q (q (q (q (w 0x3f46988d3316b3 0x34c637786d70daa 0xd5c34883d30675 0x1a7c39f8741097a) (w 0x1a841fd874087a7 0x23e41aa865310d6 0x1a463928bad0e42 0xf4c34883291a61)) (q (w 0x1bbc36b86d501fa 0xa7c35e86ac87a7 0x123439183bf04d6 0x19545388459147e) (w 0x300c208868d0d26 0x3f41e98b5907b2 0x1a4619486d70daa 0x2d6634684bf0d25))) (q (q (w 0x263c50580931775 0x34c6442897711de 0xae468c855908d1 0xc6c6984d33800a) (w 0xb41738029019e 0x199c42385c902f2 0xaf42118257050a 0x3f41ec833b04e2)) (q (w 0x19f469982bd082a 0x131425f84cd0d36 0x9c4136844d0992 0x3f45ac83d90676) (w 0x1aec333867c9a63 0xaf42ac82e705da 0x126c24f84bb0106 0x9c43918d310d16)))) (q (q (q (w 0xf6419d88f904da 0xf4c348844d16b2 0xca436b86d501fa 0x1a4609485528cfb) (w 0x261446e820d10e5 0x126c2f785c89a63 0x23bc0be88ca9a67 0x17943114d3592ee)) (q (w 0x34e634e868c9a6f 0x129400284691a31 0x2fec28a841b1a77 0x2d6469c8b9108b2) (w 0x21ac47c82b30d26 0x194c5d6872506aa 0x1b5407e867d0e42 0x294c6984bfb8dae))) (q (q (w 0x2f1a69ec1fb01aa 0x19cc4fb4d3f8252 0x23e41598d3917f6 0x2eb4392835510d6) (w 0x3f433e87210ca6 0x1faa159c6d70daa 0x19f64f5800d0012 0x25c400680091201)) (q (w 0x343e047eb801e 0x23a400788e90012 0x34007890497f7 0x21826a0c9890012) (w 0x2c7a6a1c6d71922 0x1adc35e8d45898a 0x2a0654087149a8f 0xa6c1aa837d0781))))) (q (q (q (q (w 0x352e0f284689a93 0x198a6a6c6410ccd 0x14ec2904d4f8c82 0x2d6e5ad87069aa3) (w 0x1cfa021c04302dd 0x1a8434643dd87ba 0x2d6c3824d538562 0x17542eb88d08e0b)) (q (w 0x355622984f896b7 0x1ada6abcb950d79 0x14746884d598d32 0x23042f289cc9ab7) (w 0x2e6430a4b5b96b6 0x1bbc3a04d5d8c6a 0x34c26380869abf 0x2b1c3df4d618196))) (q (q (w 0x32b636e8cac8f7f 0x358e226844f0c29 0x18d2581cb5b1605 0x2d6e38a85cf0ada) (w 0x35962b28c210291 0x359e04f809b0f81 0x35a627584f108b1 0x131424486af09ed)) (q (w 0x35b616a8bfa9ad7 0x130c5518ac10c1d 0x34e26b7c54718fe 0x6842e44d718562) (w 0x35562278d549ae7 0x35d61948ba70c61 0x35de1b083550dad 0x35e6186831317f5)))) (q (q (q (w 0x1c0a6bdc04702dd 0x2d1a381c44f172a 0x1d1266ac69919aa 0x1ada6b7c7411ade) (w 0x1a9c61e4d7d8cda 0x2f9c17e88d6987b 0x6bc66d4d7f8d4e 0x1ac05184a5000e)) (q (w 0x34e4583865b05e2 0x1adc20583fb05a6 0x14f42748d6f05ae 0x1cfc5ca86fb19f2) (w 0x1a9c46b8d7f1546 0x23b26c0c8ed11d2 0x13e467d84c3162e 0x2c1a6c0cd7f1b02))) (q (q (w 0x2a5447685b9092a 0x175c0c386251016 0x1bc0d74d838436 0x144c2e18cdb1b0b) (w 0x15d42c288e1111e 0x23a435b86691856 0x1cfc29e86dd11e6 0x360c47183830bea)) (q (w 0x13b447284590436 0x22c446e8d8109ea 0x102c16b840511b6 0x137c6bf8d6f07f6) (w 0x1d026bfc6a711d2 0x23b26c0c6fd07ee 0x36066c08d838d32 0x23741108a1f0c45))))))) (q (q (q (q (q (q (w 0x29c41c783b3111e 0x23a439087230ada 0x1ada6c3c5cf0dfa 0x2eb43938737053e) (w 0x19e46114d898cf2 0x1c8a6c5c8e9142a 0x362450a8d8b052e 0x18c214bc67911d2)) (q (w 0x32d43134d89972a 0x1ada65ac7cb1022 0x86c65a843305e6 0x1d141ef83fd1162) (w 0xa5c33c856d1b06 0x360e20888dc996b 0x13a465e4cb5996a 0x23a465a88e51702))) (q (q (w 0x2a2c4764cb5852e 0x36045fd8cb5197b 0x360637d8bac996b 0x1d0a6c5c6fd0e41) (w 0x15dc2854d8d9546 0xc8c25a810308e6 0x6ec0dc86250c46 0x20441e38cc30202)) (q (w 0x1f2c51c8a950efa 0x61c21887c30f8a 0x31fc47188b107ca 0x8843a185cf1582) (w 0x223c46c8d8d11ca 0xecc1da83a711ba 0x237c474838f06ba 0x40633b86fd11ce)))) (q (q (q (w 0x1c92081c6990e81 0x2fec37e8d8b0202 0x40665a88db197a 0x361a473c66d11d5) (w 0x2e0447286bd05e6 0x1ad44748a150d4a 0x2fea65ac8e9142a 0x239c0808cb5052e)) (q (w 0x32d653688ec852f 0x23941118aa50c4d 0x35bc5ce83df172a 0x121c26f856d11d2) (w 0xc44359886711ba 0x1ace65a82f31af2 0x20543e68a8f0861 0x1c8a547c2210c4e))) (q (q (w 0xf7c54788dd0772 0x223c47286fb0e86 0x1a945388b8108b2 0x15b447486b30d6e) (w 0x2fec65a848709be 0x40614b88e70202 0x1c8a359c6fd0e7d 0x40437e874306ba)) (q (w 0x1162080c8e7052e 0x2b1c3f8429789e6 0x3004003846a91cf 0x10243a14a8f8a4a) (w 0x1c944128448954b 0xacc36b80fd06f6 0xaca224c683097e 0x238a618c6411862))))) (q (q (q (q (w 0x12045154cb58baa 0x2c4964cbd891a 0x35e613f827d0676 0x1b6c3798c1317f6) (w 0x198a6c3c6410daa 0x35e43314d8b8cea 0xb546098bfb0ce2 0x19045d78693166a)) (q (w 0xb7c0ee88b09af3 0x1a543568c9d05c2 0x1a0408c4d8d91ea 0x23ba6c7c26b0562) (w 0xaf413e86630ce2 0x3646038864117f6 0x12943a2845318b1 0x120c234893508fa))) (q (q (w 0x9ac16982b10232 0xcdc07c80f51b22 0x23a400380fd0666 0x364603886870c82) (w 0x1d1435d82d717f5 0x107c15e4d938ce2 0x364c3408d9584d6 0x316404186f70676)) (q (w 0x129422984bb108e 0x30e434388e908fa 0x36443e0846508ce 0x235a423c64100e2) (w 0x36546c9cbfb0562 0x145436a86f90676 0x1194423849b08b2 0x19044748d910f82)))) (q (q (q (w 0x1482423c3d900e2 0x1f026c8c469000e 0x36426cac4670a3a 0x1f026cbc4590936) (w 0x11342328c750a3e 0x1b6c6488d951b2e 0x23a43438071108e 0x12843e048478c82)) (q (w 0x28ee51d8d998a3e 0x31646cdc69911dd 0x113c23084651476 0x211c5ac868d11d2) (w 0x24d42344d9d8c82 0x367e00380f901ea 0x30e41358d390d01 0x367c3e084670502))) (q (q (w 0x145436a86f90dea 0x1164648868d0942 0x23a44238b591b3a 0xcd408c4d9f8c82) (w 0x1a046c688db0836 0x2e9c3468bfb1a72 0x23a45ac84591922 0x9f446b4d8d8c82)) (q (w 0x9ac35686710cc6 0x1b5437c854b1b1a 0x1bc23485110c36 0x367c47184a5000a) (w 0x1a345ac8d9d08b2 0x19044748495108e 0x1b5437c8d78908f 0x114c64885110c36)))))) (q (q (q (q (q (w 0xae446b4d798c82 0x363632088470d26 0x36546bc8b3b18b1 0x2ebc32088e908ce) (w 0x1a7c62c4b3b908e 0x35e632084591b22 0x239446e85d5180d 0x223c6ba84150732)) (q (w 0x236c15e88d902e6 0xcc4197835506b2 0x23d459a82810d5e 0x1a4c5d782d50d2a) (w 0x1904648832708a6 0xa40198d791b36 0x363459d8c3908d2 0x23cc32088e911c6))) (q (q (w 0xa02603c847175e 0x145436a86f90dea 0x1874477428188a6 0x23a4234828108b2) (w 0x211c3498baf05aa 0x2cea140cc070c82 0x301c1408b6300da 0xa0632088470d26)) (q (w 0x316407c87370b95 0x2cee28f86d50db6 0x2eba603c57b17b5 0x10644964d799b36) (w 0x15ec5ed88d90506 0x33140788173111e 0x35e462c886109fa 0x1f0459d80830dba)))) (q (q (q (w 0x12140f288e11b1a 0x113c240846108ca 0x23cc4238baf0502 0x2fea140c64111d2) (w 0x1a4c16a8485985a 0x12042328a3b175e 0x1bcc3788641089a 0x19d46b648478502)) (q (w 0x365c61c8b59175e 0x23a46ca884708b2 0xa0437986f10c82 0x198c01a8d86908f) (w 0x2ebc16a8bfb0cea 0x1f0259dc2810c82 0x198c08c8035066e 0x12fc3da88ee97b7))) (q (q (w 0x11645ac8b3b0976 0xa0437986f111d2 0x35c44774b3b8c82 0x1214320826b17b6) (w 0x1b6c59d84810ce6 0xa0432086f3108e 0x1b5c19782b2890b 0x365a59dc641108f)) (q (w 0x107c392892d064e 0x1b5c07e833b06f6 0xaca1bdc6410daa 0x119459d837b066a) (w 0x1b5c6ca80fd0f82 0x190447484850daa 0x112436a43358502 0x1a3434984a111d2))))) (q (q (q (q (w 0x19041408335056a 0x7941be872686f7 0x1bc422c84810ce6 0x2fec15a8b5906f6) (w 0xcd4474832f1866 0x4aa1bdc6410502 0x1204339812b8836 0xcec6098b5908b2)) (q (w 0x190447486f10de6 0xa0419a800b000a 0x19041bd82b306f6 0x118451d437b8502) (w 0x23a43498b5908b2 0x324436d8335000a 0x30b2224c64106f6 0x23bc34d845915fa))) (q (q (w 0x2fec33a86630532 0x112403882b5175e 0xdec36b8c910de6 0x19044748281066a) (w 0x1a6c33784588503 0x1a042268b34866b 0x1bcc1bdc6f7066a 0x2fec19786d71922)) (q (w 0xae415a8baf1a32 0xa74474800500e2 0xa0451586410cce 0x3f414287c08893) (w 0x300c36a86d7057a 0xa1415e44858de6 0x1b5c07e83310f82 0x1be41bd4a3b8daa)))) (q (q (q (w 0x1a1c5fd84851476 0x199c14e88e905aa 0x11241408a2b0c82 0xa0c20c82bc86f7) (w 0x22c454181d89677 0x16d40c385cf0baa 0x91446e45b58b76 0x15d41cb817111ca)) (q (w 0x288c38887130ada 0x301c44785b51002 0x147407d88e311c2 0xa1452687c11b32) (w 0x331459d88d911ae 0x1bdc62c88f509fa 0x1be41b2836106ce 0x121451d88f30dba))) (q (q (w 0x190433388e904e2 0x11241408a2b0cd2 0xdee1bd8baf092a 0x364a224cd7f0d75) (w 0x1904333829d06f6 0x1a321bdc2811456 0x1216320837b1b36 0x1f04032806f03b9)) (q (w 0x32744588d3b050a 0x236c288851511c6 0xcc41ab83590daa 0x2e9c64886f9065e) (w 0x19bc69c833517f6 0x23a424288f511de 0xa045158667053a 0x1a54349849516b2))))))))) (q (q (q (q (q (q (q (q (w 0xcc6320837b0d1a 0xcd45fd83331921 0x199c14e88e91a72 0xdec34682811456) (w 0x28f2242c3310c82 0x11622dac44f0de2 0x1a842da8c590ce6 0x3f419986d517f6)) (q (w 0x28ac333829d11d2 0xdec5ac868d0502 0xcc624283310c82 0x16d65fd86a10e15) (w 0x16d413886f70d59 0x1b5c64884590ce6 0x1a345ac84850662 0x28ac333829d06f6))) (q (q (w 0xa0647486410502 0x225a198c38b0ad1 0x22521bdc97b0af6 0x1a02242c9610af6) (w 0x15ec45045b58912 0x15dc4ed48d78aea 0x227246bc8d7115a 0x223a51dc9ab0b0a)) (q (w 0x3f419f4a4d8b0a 0x13ea19fc35b0da2 0x26e2541c44f08a6 0x1cc246bc8d71476) (w 0x120c5674a3b9066 0x13340424bdb8ac2 0x77c3a280611807 0x2f4c5464c1383b2)))) (q (q (q (w 0xe1c6824c9d889a 0x14442b286d501ea 0x23c2682cc910652 0x150c6974d3b8502) (w 0x34be3938d470e46 0x140c6288c2f0d95 0x1b960fe86e49adb 0x294c433822311c9)) (q (w 0x2a9637b8aa494a7 0x24aa6bcc69f0e89 0xc3c3f04d7f882a 0x17cc5394d878612) (w 0x12ec262868e9b1b 0x36565bc86389b27 0x11626cbc10d02ed 0x151c31a47018e02))) (q (q (w 0x2dd26ccc59d0e4a 0x28546b78743098a 0x7dc0ea4b75890e 0x4346cb816f06ba) (w 0x20762c8881c83ef 0x366e097813511f9 0x367622684530b59 0x1cea01fc55b007d)) (q (w 0x194660455b8a8e 0x33062098d7e8e77 0x34c21d4c3a91945 0x4dc6cd4a5394a6) (w 0x31c637a8c70826f 0x2082435c00f10d5 0x121c1e848218ca2 0x2bfe2288afe87a3))))) (q (q (q (q (w 0x316219ac6550669 0x110c2854c5995e6 0x18fe327863e8a17 0x7da651c1e11a79) (w 0x2cec1c641f7844a 0xe362ce8c62844b 0x2960528005014d 0x6f2053c27319f1)) (q (w 0x80c46841bd889a 0x25c43f54b3b93ba 0x324438586d68fd7 0x33460158cd098c7) (w 0x33e60028007035d 0x2ca698cd690c65 0x173c2e34d3d87e2 0x28ac3208c369b37))) (q (q (w 0x367e272888a986f 0x31d26d0c4e510c9 0x194422a8da38caa 0x194c32a86b69b4b) (w 0x198c0f286809b4f 0x2a7654e89469b53 0x1a3434580710579 0x36b61b287229b57)) (q (w 0x1ab26d7c3e9128d 0x1d0a6d8c68d16b2 0x3c4094db3881a 0x204e4f78009001a) (w 0x26ea4f7cd4b0ccd 0x11226a5c9b70dbe 0x14f42b244498d4e 0x52607981489b6b)))) (q (q (q (w 0x1ada6dbc5170b95 0x1c1401d4db98d0a 0x18145bc4dbb8d4e 0x34007825a9b7b) (w 0x9526dfc6510012 0x14f43844dc1801e 0x282c36f8a068e13 0x233c2ee89ca9b87)) (q (w 0x14fc29e83689b8b 0x372636f89609b8f 0x1b52242c485129d 0x14646104dcb8a32) (w 0x31ae2508c6a9b9b 0x1d026e7cc550e49 0x12045b54dd18e0a 0x223a6e9c5650ad6))) (q (q (w 0x13f46cd413d827a 0x20ce41989469b37 0x32b62db8cad0e65 0x23c46eac28111d9) (w 0x320664087269baf 0x1b1a6ecc32306e9 0x1c45b14a3b9476 0x3c4484b6380da)) (q (w 0x228c00488a3001a 0x13f469383ca9bb7 0x349e2e485c302f2 0x3c0068009102d) (w 0x2412b4ddd93ca 0x1ce435b4ddf801e 0x2dd435e4de18e46 0xc4433c8de38e4e)))))) (q (q (q (q (q (w 0x2bec6f14de584de 0x35bc35d4de38e1a 0x379e37d84590d4a 0x19dc6f3893b0e49) (w 0x10543868afb1bc6 0x1d0435887229277 0x379e0be88c09bc7 0x24ea6f4c1ed14a2)) (q (w 0x19b408c4de39bc6 0x95c5a18ddc9bd7 0x36fc007800d0012 0x378c32b86fd1bdb) (w 0x24ee49d830b1bca 0x37b25ffc41517fd 0x1004202870d15f6 0x20dc3c24afb9276))) (q (q (w 0x379637787229bc7 0x37826f3c18f1bcd 0x24ec57d83110cf2 0x24ee55186348623) (w 0xecc34c86a71bb9 0x2ffa57dc3110772 0xece18883b90766 0xc4435b871d0075)) (q (w 0x2bec1d984050616 0x4a408d889c8623 0x3c00489108767 0x63c45843b9801a) (w 0x4744a7471d830e 0x21ea57dc3b3112a 0x425ffc2050412 0x27441dc4011801a)))) (q (q (q (w 0x3c00487dc8773 0x19f23eec9e1001a 0x146468e467d801e 0x11fc2438a129bc3) (w 0x37be09483769bdb 0x15926f8c17d0dc9 0x81c2184df39a02 0x16c1574df5872a)) (q (w 0x18326fbc3c5078e 0x37e60ec81d500fe 0x34a26fdc4790cd5 0x20b434b4d298a06) (w 0xb1425b82af0f42 0xf1c1e2873300b6 0x20ec585876110aa 0x1e861f386c71476))) (q (q (w 0x20b624580bb0095 0x37f632b86530e41 0xcea18cc29f0631 0x8bc53e4dff8016) (w 0x380663085b894fb 0x1f62701c82b0d2d 0xfac64d4e058bbe 0x1c5c512842e9937)) (q (w 0x17842ef87da9c0f 0x382e25086929c13 0x38125fcc58117f1 0xa341264e058bc2) (w 0x198423f8c389c1b 0x37dc12f824c9c1f 0x37641918d2b003a 0x932708ca390366))))) (q (q (q (q (w 0x1b745134e13803a 0x385603d81d4944f 0x385e4db8d4b19e1 0x1c8a70cc18b0e95) (w 0x19044d84e1b8cda 0x26d270ec6d71366 0x29c451984df0a8a 0x2afc17987250ada)) (q (w 0x26bc1078a690866 0x37d444e87bd1022 0xf9c1e28a390f86 0x251a2a2c94f1302) (w 0x26e455f8d4b16b6 0x1c925adc9b70e56 0x8e45ad8e1f8b4e 0x1ee451185451356))) (q (q (w 0x1f0c6fa889d10aa 0x26dc19183c51472 0x26cc4a7898107ce 0xddc00d81ee9c43) (w 0x28e41e48ce5024a 0x1f0c70487810366 0x2f2c21880b30b02 0x26b44cb89b9157e)) (q (w 0x83c1f3894f120e 0x9f46c54e239302 0x26c4712c6411b17 0x1b7471186f30f26) (w 0x26cc15882ad1c3a 0x1e3e3c78d0a9c47 0x1cc439982cb0bc2 0x21542a284330dba)))) (q (q (q (w 0xe3c1c983910f86 0xc8c1e28a691472 0x26b41078e23136e 0x26041f3894f120e) (w 0x1aea685c9b3055a 0x198c6d48b95066a 0x26c432082ed05ce 0x1bcc37c89b3135e)) (q (w 0x38946314e2384da 0x388c3c989b10c82 0x26ac70e82b10e56 0x38764d988e11a16) (w 0x260455f8bed16b5 0x2d6c1da8e1e96b7 0x2d6c2d38bac97db 0x227442a87b91446))) (q (q (w 0xf1451c87c31bea 0x26041f389b70646 0x2fb43c94e1f929e 0x21543dc8a231c3e) (w 0x28e43e18df5113a 0xf9c4db8323078a 0x198a5f6c94f1302 0x18f41768b5b15ba)) (q (w 0x26c45f686dd0d8e 0x288c41b87c310aa 0xc8c1e287b91472 0x342c4d58e1d136e) (w 0x23844c083e7129e 0x2d6e4d982b1055a 0x2cb639a8b2d0865 0x25a25f6c4f50d75))))))) (q (q (q (q (q (q (w 0x63c5f24b5b96b6 0x1af41798a5a9a17 0x28ac42f847f0f9a 0x1b7422c83350e62) (w 0x1a5434d86d71922 0x26c41f38ad50c82 0x260455f89b5135e 0x1e4c34e89b49c3b)) (q (w 0x190471282b30de6 0x26cc70e89b115aa 0x387e27a86bc9c3b 0x7413b8ce51035) (w 0x29646ec83c71c2e 0x265c0d98a391616 0xc8c1f3872b120e 0x12dc5a24e17936e))) (q (q (w 0x1cc4165852f08f2 0x296c38a8713128e 0x385c3e1884310aa 0x265c4dc8abf1a96) (w 0x26041f3872b135a 0x1b2a6a5c94f136e 0x18f43f685098a12 0x74090866319ca)) (q (w 0xdcc6ec83c704f2 0x1f0c0d98a391616 0x69c21885df0baa 0x19b419183e7041e) (w 0x30e431e87a09c2f 0x2d946208aff0dba 0x265c3368e171356 0x26cc3958907135e)))) (q (q (q (w 0x38423d0c9b70646 0x16c3ab879b0f3e 0x26c43d089b49c23 0x1a6c24d868e8f43) (w 0x175453889a91c2f 0x26bc33681a70e4e 0x388e1f3820f136a 0x26ac2d38add0e4d)) (q (w 0xe5444e8e2315bb 0x26c46a587a1071e 0x1e864a789b31302 0x35a26a5ce1d11c2) (w 0x387631c86350c02 0x22fc711cca717a6 0x2d6c6a54e2790ee 0x389c4d54b5b92d2))) (q (q (w 0x7ec107820b0402 0x352e103889d135e 0xf1406f801d1c21 0x28e46ec8d2b078e) (w 0xc8c21887c30366 0x1b6c648852081bf 0x2d6e2118b5a9c23 0x32b2713ccbf1729)) (q (w 0x18fa656cac715ae 0x1ccc25984730a6e 0x188c39a86250372 0x13645f24e298bca) (w 0x1ef43af8c6914a2 0x2d6a715c18f078e 0xc1c4da4b5b882a 0x26c2716c20b10ee))))) (q (q (q (q (w 0x1cd434a89b315aa 0x30439d4e2f87ce 0xd5c1ac81d903ba 0xa1c2e4833b04e2) (w 0x2b1c1738e2f0b9e 0x63c4d481790f8a 0x28e41e3817d117e 0xbcc71684330f86)) (q (w 0x2d6c18d898107ce 0xab43d040c192d2 0x1f0c51c83c50182 0xc6c1798e2d0866) (w 0x25a44c083e716b6 0x11fc35e40c191c2 0x2ea422c866f1456 0x2eec32081790c3a))) (q (q (w 0x26c404989b3136a 0x26ac43b8e2b1352 0xc6c4d78239046a 0x38b64b4898107ce) (w 0xe5c1c88e2915b9 0x2154218838f157e 0x28e43bf88110f86 0x22fc0be83c70f7a)) (q (w 0xc6c4a789971c5a 0x1b044b4898107ce 0xe545a78df495bb 0x38b64a7889d15f6) (w 0x52a717cd4b1301 0xd540b88d97004a 0x27ba012c33306b2 0xcec3c9800704fa)))) (q (q (q (w 0x18746b88be3004a 0x26c44d989b50c82 0x26a47168add135e 0x38bc4c083e71c56) (w 0x2d6c18d88e10182 0xe5c714402592d2 0x1f0c42a8431069e 0x1ef451c877f1022)) (q (w 0x22fc0be85e5078e 0xf9c4a78997004a 0x238471786c11302 0x964b48b5b0636) (w 0xe4c1c882f51649 0x7ac21884330242 0x23c045875f0f86 0xf1c5dd87bd1472))) (q (q (w 0x36344d4434f87ce 0x21dc1a78179031e 0x26bc4d689971c46 0x35a431c4359920e) (w 0xe3c55f8d990b4e 0x28e443b87c30862 0x22fc0be83c7069e 0x2b7401289ab06b2)) (q (w 0x26bc4d689971c5e 0x38b4060894f120e 0xc6c4c083e711c2 0x26ca012c96916b6) (w 0x169c0b840c18a8a 0x21dc06089ab0486 0x804218834f157e 0x28e445f87c302fa)))))) (q (q (q (q (q (w 0x1e8415683c51c42 0x3d4077835b06aa 0x38b40128341067a 0x253c48389ad132e) (w 0x26041f38b5b0636 0x1d2a012c8e112d2 0xab417840c1824a 0xf140448279069f)) (q (w 0x6cc51c81ef06e2 0x921acc7c30f02 0x11cc3e840258846 0x14429b80d90032) (w 0x188c3128733096a 0x6ec0dc81ed03d6 0x1dfc3af881110aa 0x17941e387bd1472))) (q (q (w 0x9206cc3e902fa 0xc044da4025882a 0x10242058792896b 0x1e863388d588a8b) (w 0x31fa56ec6991365 0x2d6e353874517ce 0x2c9a6ccc9af136a 0x1adc4dc8abf0dba)) (q (w 0x1b62593cc470e7e 0x63c3e18a95092e 0x17f41c789a9086a 0x4343a183690b9e) (w 0xbcc17e87930dee 0x75224bc4b50a8a 0x12b428542d985b2 0x4240a54e218a52)))) (q (q (q (w 0x38ae04988769c53 0x2d1a717cbe71581 0x190c53886990f52 0x1bbc569866d0e4a) (w 0x26bc1c78abf1bca 0x26ec25a85448f53 0x1bbc59489b89c63 0x17f471887430dba)) (q (w 0x1e045118a1d1352 0x26ac21a87c30f8e 0x38c617983951376 0x26d2719c7810dc9) (w 0x944dd8969092e 0x26ca24bc8e11302 0x38d639f86d70d06 0x38d439c8b271369))) (q (q (w 0x5e40c789a90b92 0x2c9e13e89b08e73 0xf241a7c089069d 0x38d651c878103da) (w 0x63c39c85fd1351 0x1f0c3e38a231c6a 0x151459389810862 0x1ce43d489b48e73)) (q (w 0x1b3433189b08e73 0x5e40c789a90b8e 0x1c4c59386691c6a 0x1bbc37b89b90f26) (w 0x388271bc7430dba 0x28742db8c570242 0x18944d4846d031e 0x173c2fe8c7f0c46))))) (q (q (q (q (w 0x2a5451188111c6e 0x1f0c3e387cb0f02 0x1b044d789ad0862 0x16a463f4d999b32) (w 0x2afc37787250e86 0x26bc39c8d99071e 0x26d239cc981129e 0x34a56ec74515ba)) (q (w 0x21dc11a8d99808e 0x1894056808909be 0x1e2c405843503da 0x2b64028a950f9a) (w 0x388639b8be71369 0x2b41c78725157d 0x13f454b85b70ada 0x26a40c78e210db2))) (q (q (w 0x2b742e785fd18fe 0x26044d7873907be 0x167c5ca89b4815b 0x181c11c86350c6e) (w 0x125c4d780ad1356 0x944dd88e112d2 0x151464a8792815b 0x38c43038941096a)) (q (w 0x125e4a788e11376 0x6c3ab879b0499 0x38d453083770316 0x1f0c19087810366) (w 0x37d4716828b164e 0x241c4cb83df0a8a 0x2bec01289bb12d2 0x9364a7889d072a)))) (q (q (q (w 0x26a4539823d1c55 0x38d450e81ef02f2 0x2c9c4d587c30f02 0xf7c2a2824d1bea) (w 0x253c4b489af15ba 0x2bec44e80251376 0x22744708afb092e 0x235a126c969004a)) (q (w 0x16dc31184fd14f2 0x1e0c3c08ad71016 0x26a44d5818f143a 0x9342e785fd0c0e) (w 0x26044b480ad15f6 0x2b601289bb11c2 0x9364da8b471365 0x242408285e30371))) (q (q (w 0xc7402b874b0ed6 0xf1c1e48121024a 0x28e43be8bdd03da 0x15f43e187c50f02) (w 0x2afc5e584310b02 0x93436e86ef1372 0x253c48389ad132e 0x5340be898107ca)) (q (w 0x15b46c489b48643 0x1bd44dc8abf1796 0x26ac12686dd0dde 0x26041f289af0642) (w 0x25a401289bb117e 0xaba126c8e1015a 0xb0c3ab83218f3e 0x6ec090812500ae)))))))) (q (q (q (q (q (q (w 0x1df45ee81ed0792 0x1f0c3e287811472 0xf9448389970866 0x26044a782f302fa) (w 0x188a24bc5cf11c2 0x1dac4d581050a66 0xc744d4874b0be2 0x6e4090812500a2)) (q (w 0x7b41e38cc30376 0x2a543be881117ba 0x1f143e587811472 0x26d43d484310f86) (w 0x241c4cb86d909fa 0x5f44c083e5129e 0xb8a082c5cf029a 0x2c9c0dd879300ea))) (q (q (w 0x1f1471a877d05da 0x1cdc55f84310f86 0x41437786f70c8e 0x173c0be898107ca) (w 0x944dd824d092e 0x25a405688bf11c2 0x18d45ba863680eb 0x6e60be8e32820b)) (q (w 0xf940dc87c31be9 0x260447088bf113a 0x253c4b480ad00ea 0x1e4c66a89b280eb) (w 0x2b64da82fd0602 0x1d4a0dcc52d0dd9 0x2b44dd424d8f32 0x26cc34c8d7c815b)))) (q (q (q (w 0x26c406f8abf136a 0x944dd8907132e 0x25a44db894f1302 0x37c1ef8adc81bf) (w 0x1c9a18ec0251376 0xef4352867914e2 0x94056831c892f 0x1a944da431d80ea)) (q (w 0x26bc39f872514e2 0xb4c34689b2896b 0x14ce31e8745081a 0x26bc24b86a70f25) (w 0x1b1c2998497936a 0x2afc25a86dd0dfa 0x944dd8431071e 0x28e43e187b9106e))) (q (q (w 0x253c4db8323078e 0x260445f83e502fa 0x102419d453392d2 0x63c4d48add050e) (w 0x10c43e18a39078e 0x944dd8969157e 0x125a2a2c31b1302 0x1bbc62387430812)) (q (w 0x944dd80df0a8a 0x2afc37784b481bf 0x28e43e18431071e 0x22fc299817d078e) (w 0x26ec4b480ad01be 0xc6c4708981004a 0xd6c3a140ad863a 0x8d460140df86ae))))) (q (q (q (q (w 0xd6c0ec81dd0e92 0x2c07c80ef04e2 0x300a19ec341067a 0x7640ee823505c2) (w 0x342400580f901de 0x1d0c3a286cf067e 0xf7c1f288bf067a 0x26ec4b4831d015a)) (q (w 0x26da056c981004a 0x25a418d832300ea 0x2d3c2164075929e 0xe544708afb05e6) (w 0x37d2170c94f113a 0x253c57d839506b2 0xb8647082e1113a 0xc760be88491be1))) (q (q (w 0xb841ef8add1375 0x9403a80ad1302 0x12b43e840ad92d2 0x49402c82e18a52) (w 0x16dc31186250242 0x204450e8a5118ae 0xf1c3de875f18d2 0x26a423689ab031e)) (q (w 0x265c2fe8c7f0c0e 0x238448389af135a 0x28e41e3433d8b9e 0x10ca19fc17d0f86) (w 0x1443a5435985e6 0x2f740f68121024a 0x6ec164875302fa 0xf1c3de877f0ebe)))) (q (q (q (w 0x10cc21883930722 0x253c48389ad132e 0x1460be85cf1302 0x142164c6771aad) (w 0x253c19e88bf067e 0x15c170405191c2 0x188c3128121024a 0x7b41e58c570b6e)) (q (w 0x28e454a881103d6 0x63c3e187cb0f02 0xf2c54c8c5685c3 0x4943a5805700b2) (w 0x63c0f581ed0242 0x188c2808588867b 0x1e0456b880b0b6e 0x27cc4db833d0f06))) (q (q (w 0x16a43a982630fae 0xe3c55f83970726 0x253c48389ad132e 0x26040c7846d029a) (w 0x8d42798d98867f 0x1d4c17b8877136a 0x265c0f6833d0112 0xbcc0c78907135a)) (q (w 0x12b43ec8320867b 0x188c312805d0a52 0x202c1e58c570b6e 0x1e0c3c087b715ae) (w 0xb8419f8435067a 0x26a423689ab031e 0x22fc2fe8c7f0c0e 0x1441f183e507c2)))))) (q (q (q (q (q (w 0x241c4d789ad132e 0x173c4708981129e 0xf8c294893880a3 0x12b42db83710c46) (w 0x202c6fa839b086a 0xb843738ad70eba 0x2ee43c187850f02 0x11b44d5818f143a)) (q (w 0x17f463f86071352 0x241c4d789ad132e 0xc7202ec3950b9e 0x2bec02e88bf07ca) (w 0x1d40568051113a 0x944dd894f12d2 0x23846a588e11302 0x167431a40259302))) (q (q (w 0x1b745a3405190a6 0x18dc2cf8d6880bb 0x335420640758c6a 0xb863778742815b) (w 0x2d52012c4230049 0x1aea18ec7c31472 0x1d845aa43219816 0x1e2c401433d902a)) (q (w 0x9219fc625102a 0x132422c4025882a 0x33c21b8c6bb15fa 0x94499439b8dba) (w 0x10b60c48e18804b 0x1882060c1210181 0x2e04546446d8b02 0x18e43028b80892f)))) (q (q (q (w 0x6e436544b58c6e 0x6e641f82770d8e 0x14063a9875b0f2a 0x2d5a1e9c64107a5) (w 0x1b8c3634533977a 0x151640c826304ee 0x1d0a2c4c33b0dad 0x1bd43a1459d9582)) (q (w 0x6e640d81b88b53 0x18da2f1c6990d75 0x8c611886cf89ea 0xdc2376cafb11c1) (w 0x63c65643718a82 0x1ce60c78aad0baa 0x1d2616882db0d1d 0x1aec35e86a90a45))) (q (q (w 0xa5e27682968a47 0x1f406845238a46 0x9420f89328d53 0xd841ae87408eff) (w 0x1e5630e83828f27 0x2d5a3ccc64118f9 0x13cc35e47a989e6 0x4340ec47d78cde)) (q (w 0x21262408664907f 0x1aea43bc7a919cd 0x19ec22c489d922a 0x57619b815c91af) (w 0x1d2483cb810c69 0x2e5425a40758486 0xe946cb49158c02 0x24e669786b6874b))))) (w 0x4a0c397116d 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(15,14564114486),(18,117660227911766),(22,127008760782983),(28,174),(29,1139544862318100653),(30,309514329630174497402702397472),(31,119861331779735),(33,65289410570967669760229511),(40,9187564041576979857568),(41,72846451646456524242059469),(46,1139543212648267893),(49,8966104026352293486731),(58,1026944424863801489),(59,1589806406616678432),(65,9003105606939157643476),(70,819750800968704151),(72,70124486732194071539032209),(82,95668115996815),(83,9150670557827942441133),(86,5132046387855317505098096957554844),(89,37783211921949166198521888),(94,11806479192865622130720),(96,117570471175457090184601610),(99,2515266406971510306941989988876316),(108,20771215915279992755492794126762762269),(111,139102986346675),(116,916177787583101432530488442964),(118,8117414157133615882380),(128,9335174030106943537182),(129,1139544862318485692),(130,9335079445721897205920),(140,8560329705972183711912),(149,75264192600716640590979254),(152,9335137998014946812064),(155,716156463526002742),(158,7932924197298468274200),(161,1040450275608092807),(164,6715326496793754263686),(167,9335137998015349522633),(170,8670987648019666911370),(174,1094498968963309715),(193,1121528814205796553),(200,9187573052624927908041),(211,5050916748228279694518374927663136),(216,981886983952629915),(217,3383607),(220,123324084749819053097779250),(222,76473487400253688167137481),(227,1139544862318362829),(229,1121523315976626377),(242,127008761258150),(249,76473745663678469782593736),(251,65288672696703320975310984),(274,571983915489858026226276548746),(278,1040450275608436886),(280,1085491220019667089),(294,10884029392041627942946),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(315,2900067),(317,16242262243),(320,1094503917570736158),(323,1094495670428213395),(324,819750800968704134),(331,1085492868750647441),(343,163830185680906),(345,9187577560622870315190),(347,1062978718233223343),(350,837765199746654346),(356,75264524628598618456662192),(364,56826044448500371395133588),(368,1139547611231649980),(380,30225064172449968842620944),(392,139104932995265),(396,8855301948225745174700),(398,11843327642267988451354),(400,106394364519677170971017248),(403,1094503917571219669),(404,133605831155925),(405,11289920813158069854226),(406,11289920815357093109778),(408,972895730301067431),(410,8892398125847945208020),(413,837769598330101906),(414,13023919262985399754778),(415,29319845686869884500394001),(416,1089973376620322962),(418,282280554205729115229634494482),(421,1040450275608510665),(422,212523165492200682788326650029407069528578917757329434),(423,792729752825061391),(428,1441249191900184608),(440,8892357585753643548848),(445,9150422813659485626426),(448,5050916748228279694518374927654944),(449,76473745632148873740386504),(454,75264561522086766345658570),(461,13651694059682269716535),(465,1044962120431968431),(466,65288746582760457151651976),(468,869296444452053046),(470,1121523865061089449),(473,963853886832238615),(476,1008905284121591904),(488,1089990971021205705),(489,9335174031210683621558),(490,9335115471767922434203),(491,29319845722928921511723030),(494,139104597278893),(502,13873572905823675023432),(533,76171477315286115515252910),(534,117570471193471488694116358),(540,118761684885527),(547,1135043461982617789),(548,9335137965575863779358),(549,14794739153262386675778),(566,12987052816778924785737),(574,8966180598543021744346),(578,9150548930945954291766),(587,75264524628598617919791264),(588,247615514018863101733507317766),(595,73148646153823890047664332),(602,9187505493131415257245),(627,309521584070535900715809177632),(639,1040450275608019079),(640,61479310120983581664321861974965420066),(642,8892357587952868188320),(644,7505328435577908255056601729613842),(645,282280555275775397087943393298),(646,12470512453668838203410),(649,118211795427475),(657,75264524628591469214933137),(665,1085497268072161446),(674,8195009592078595277545054084071458),(685,134706416558269),(686,73752592532275843088703636),(691,9335169527061703000269),(696,122408203798455938494070850),(708,73753441132027985081565330),(718,9335151504965135564988),(721,9335174022963675136160),(724,1139544311153205436),(730,1117024664621293736),(748,10588994098295986184221),(753,1139543212648169648),(756,2028478672963555933725056765018140),(757,9335137998014275797193),(776,1135030266232520860),(777,1094495120471548054),(781,1139544311555875029),(782,1085496717980950733),(783,8966203116541158547657),(789,11806479192865622065184),(791,534854176828936409132123234440),(799,297140974714950986839901093940),(801,15705358563),(802,16242229475),(803,136355885326525),(821,197919140020264),(830,8929251051358054056050),(831,74962293209726508034818248),(832,1117024664621220008),(840,12617969311018801094687),(843,200118431744044),(852,62870636653085369849487502),(853,76171219020335037466517712),(854,1135039063399170220),(857,1139547610761887925),(871,1085491220019675281),(880,13872496542212319518776),(882,10551785325185745502233),(883,29319845686869884500394006),(884,13724918087124272185396),(885,2515308503280075497729613917339700),(886,7896026205551489368087),(896,9335156008563756302517),(897,76171219020334487710736585),(898,9150688575525389566132),(899,1117027414004367540),(900,1135041812513841332),(901,1135043461982617780),(910,711654509138894875),(916,1031448022679232632),(924,8458542304514273450104985848602655),(925,111611974123661),(932,129206173704365),(933,14351864145614343323654),(934,130306826453197),(935,14499438098204019736582),(936,14647012050793696149510),(937,14315123789751604543522),(938,2312442300355490579888528234397714),(939,14942159955973048975366),(940,15089733908562725388294),(941,15089887040847405711394),(942,3449143),(943,3514655),(944,3547451),(945,61357597517900201402712124),(947,3481873),(948,76473745663674071132086487),(950,12654903332112488210463),(954,3449113),(955,3514649),(956,3547417),(958,3416349),(959,14362820694),(960,3383583),(964,1121530462063755417),(965,3547423),(966,14499591230488700059682),(967,32946918275615548856664098),(968,1139543212648243401),(969,139104060121269),(970,5132066196709925290091024949665992),(971,990912324880752787),(972,9335147005214604058805),(976,9335137998015349260457),(977,1103507267192979656),(978,3186995),(980,1085497268072161425),(981,1116976274834137143),(983,1292586425543950368),(985,3547447),(986,1121528814205984976),(987,3416379),(991,1878131345130750012),(992,711649014735487006),(998,3547457),(999,626471110829865676385589756092),(1000,2028448957264014187361744988487686),(1001,8929215044004330766538),(1002,8929282601297611768013),(1003,1085494517279621265),(1004,14942313105852063088706),(1005,15052993570294320398402),(1006,126455918198952),(1007,3383631),(1008,819754099772031030),(1009,3481935),(1010,62871706699349633019265160),(1011,3187027),(1013,837768498281513018),(1015,3383639),(1017,3449175),(1018,7121294492848293650486),(1019,3514711),(1021,131951194357894),(1022,8412701700842472407194),(1023,2842911),(1025,1288047087694594065),(1027,1121523315238314134),(1028,702641815480746012),(1032,3514721),(1033,1116991675178483832),(1035,128652659474566),(1038,8412728729038447386839),(1040,1090000867430719627),(1042,1121521666105204940),(1043,114852565094406981989965883),(1044,57128423418805974448898184),(1046,941344690694856838),(1047,436897544447148049),(1048,1026942225773822109),(1049,13688047119174080364604),(1050,3416435),(1051,3449203),(1055,66497856869815823421882521),(1056,133605763907758),(1059,9187577560622870315189),(1060,1044962121707233446),(1061,1040450275608289415),(1064,11585118278274758623261),(1065,8892357587952868163744),(1067,777500098112323837167787278395),(1068,837771247530205330),(1072,1135043461982617785),(1077,1026919683100868776),(1078,53199119357155448965939336),(1083,626470506366937860168507170961),(1096,684627416971264024),(1102,72846451628433328498606256),(1113,1062978719844114637),(1114,1139539913509396685),(1130,11806208973589243494429),(1131,8892380107599735521449),(1139,3121495),(1147,70427603630808318149271692),(1148,837771247731761298),(1150,819735405792378934),(1152,837749804301860922),(1154,864771402066083904),(1155,9187505493132220924064),(1156,14315123807345938333762),(1158,981864992377716826),(1160,1008886590141939808),(1162,75264524628598619060306077),(1164,1085489020191482032),(1166,1044962122311000233),(1168,623996742166823858302160109778),(1170,1139544860908806325),(1172,1135006073687965820),(1174,8670987639222433071242),(1178,69823878784448976383066262),(1180,623997044324478273213512941740),(1181,9335079445721628868768),(1182,9335174032309725266120),(1183,8412701696994047139994),(1184,6715317470896962609180),(1186,1139540462862180509),(1187,14020088512500852293692),(1271,1040455773099180166),(1273,1139547611231617208),(1289,1094495120471548102),(1290,125359158403281),(1291,2629919),(1292,1445673074652561430),(1293,1117024664016846937),(1294,10551947470165694996502),(1295,1589806406348177440),(1296,1292568830941724704),(1297,3449209),(1298,3088705),(1299,1445790178681356344),(1300,9298240006267967611082),(1301,1094503917638443206),(1302,1026940026482163865),(1303,3088737),(1304,36574286124865180886564896),(1305,12986944725439260139551),(1306,2892063),(1307,36574286156372784414244886),(1308,3383611),(1309,37783212025555599678210098),(1310,614091710584585833374241325254),(1311,1026940026280878283),(1312,30225064149931420949954570),(1313,9039999100585275711690),(1314,1080983767806124125),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,1080949676838461499),(1318,5829855740962542395422),(1319,1040450275608043655),(1320,10551947470165694996494),(1321,1008911880251637793),(1322,1094477525801844870),(1323,1080987620124303517),(1324,11437526296992653131814),(1325,11806479192865622130736),(1326,134704738697353),(1327,118211527385238),(1328,10551974489564368805902),(1329,1117027414004408500),(1330,139104596893867),(1331,2629947),(1332,309514328670813196232205615135),(1333,8154325639884241059904),(1334,1139543212648366288),(1335,1044962122311344342),(1336,1121521666105114777),(1337,8412728728488691105946),(1338,1044962122311065775),(1339,1121523864993988761),(1340,1139547611231568050),(1341,1139543212648317130),(1342,1013424278857834649),(1343,1121530463808848073),(1344,36574286124867380446691360),(1345,131955691233424),(1346,65289669010057027776749704),(1347,2892097),(1348,1445708812874547232),(1349,9335174030111171870889),(1350,1085491219751575712),(1351,599232500292505206097327055048),(1352,309521584070549411513952895005),(1353,707150362641645626),(1354,3383643),(1355,29319845736440270149648410),(1356,2842939),(1357,2580767),(1358,12802603403636021887036),(1359,1134987379708313724),(1360,2028448957264014187371642338213922),(1361,1139536065151606984),(1362,1139544311152943261),(1363,1139536612692541596),(1364,708168201471382084932696539167),(1365,2629943),(1366,1414228693312036890),(1367,2810167),(1368,1292563883072208918),(1369,16980418780),(1370,2810143),(1371,26599578080272879938953242),(1372,3088727),(1373,1292563883072307222),(1374,7896026205551691227270),(1376,1139536064883155144),(1377,9150593984536427307062),(1378,120960977551507),(1379,3416445),(1380,75263602133733207933354120),(1381,9150593972441799458873),(1382,16980418748),(1383,1035946675981140168),(1384,18136064262251954405949466),(1385,1139547611231699122),(1386,1094504467595583658),(1387,3416411),(1388,2842967),(1389,1139547611231748312),(1391,1139543210634641553),(1392,1085494517078286505),(1393,76473745668182069678473425),(1394,121508719665298),(1395,1139543212648169577),(1396,1134992872366907451),(1397,76171514204269013838307544),(1398,1135035759427330109),(1399,19647110820264355939139598),(1400,623997044361412295409798979800),(1401,16309330130),(1402,132505111175335),(1403,74962293209726508034556072),(1404,1035930179481075739),(1405,963870386016215063),(1406,132505715417264),(1407,9298280542513911234761),(1408,69521647338553068435898568),(1409,1135030266030686301),(1410,72846304000435343800713352),(1411,129206173802669),(1412,3039547),(1413,3383667),(1414,1445719259778662450),(1415,8265136760399987286172),(1416,1116998273120780461),(1417,7084382987553988771984),(1418,10551929453568162258958),(1419,1139539913106604205),(1420,8412701704141611303112),(1421,2332704912893443004169322554933270),(1422,3039543),(1423,1135037413930401964),(1424,3121463),(1425,132506990485703),(1426,2028404384168011861222355525255174),(1428,13872496542762679066649),(1429,9298275992726473170974),(1430,7708108003858232444792497196466208),(1431,977373487780929670),(1432,1117021363333701687),(1433,19647258443765338347929626),(1434,76171292834334579537576138),(1435,6863008486290155315225),(1436,3121467),(1437,9298167905236373741599),(1438,129207784136843),(1439,8892393616199057277072),(1440,11806461178466844147744),(1441,1139543212648317098),(1442,32946918311657541894422572),(1443,1139544862318485724),(1444,7084261359569871495198),(1445,13651108582383788974135),(1446,851278747542053002),(1448,4612208486017445355549),(1449,139104060407989),(1450,11585073225236054728730),(1451,1085497268072218825),(1452,129207784546474),(1453,76473450448192904250106013),(1454,76171514204266814009647305),(1455,76170407025783484955279484),(1456,9150449786876590481433),(1457,1094495120404078731),(1458,75264524660127665212891353),(1459,7084252354570109820987),(1460,1139539913106366621),(1461,1026942225639637192),(1462,70125667395848190443806784),(1463,118211594494102),(1464,120410617782426),(1465,1049462423001170121),(1466,1139536064614637756),(1467,11326598117525976858630),(1468,1026944424662982860),(1469,7084401006900703273116),(1470,1013430876397363357),(1471,564568668109027016408521334934),(1472,1121521666642092236),(1473,1026940026280837319),(1474,1026942225236975816),(1475,1121520016703463627),(1476,1026944424931451080),(1477,13872496542762007986201),(1478,1013430876934234263),(1479,7084382990303103352984),(1480,75264635363109006095352008),(1481,8302007728900605739158),(1482,1085492869623087313),(1483,9298280542513307254996),(1484,123709555318944),(1485,123709823721632),(1486,139104060383445),(1487,517249969341432039186687935647780430217282),(1488,119311374540934),(1489,29319845722916825407553568),(1490,8412683683694915035271),(1491,133605831188693),(1492,1094498968963555482),(1493,1139544861244612796),(1494,136905573990569),(1495,1094504467595583690),(1496,1292586425544015904),(1497,29319845722898681519357974),(1498,10551929440923711389721),(1499,1094498968359362743),(1501,309504657042854804172140847118),(1502,127007620407462),(1503,1099011915513651410),(1504,1292566082363932698),(1505,1121520016703504534),(1506,1053963273782313164),(1507,16926990841650492131688462),(1508,11806479192865420607517),(1509,36574286084320138514333728),(1510,11585118263981107462170),(1511,1121528813870252208),(1512,29319698144468883111936022),(1513,1026944424662892697),(1514,132505110650929),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,1049465171511795922),(1518,10551803340134145040406),(1519,68916704768357243251392650),(1520,5756068777307792465944),(1521,73450914551760238665187532),(1522,12765709902292852490266),(1523,132506990485680),(1524,601707171482019217629267410998),(1525,29319845686869884500393998),(1526,1085497267669303441),(1527,12654984380961251581974),(1528,16926990841650492131721238),(1529,26599578134303431016497166),(1530,10551929453568162258970),(1531,1085494518957400233),(1532,1585333595798052896),(1533,810742502202261534),(1534,1044962121573015718),(1535,1008885483583037465),(1536,8929206035155875692742),(1538,309517654212968340240143351840),(1539,4464634531228745654297),(1540,1094493471136465043),(1542,9187577559523492823249),(1543,76473450479742294387597524),(1544,9335137998015148269772),(1545,626464157735231702525732356240),(1546,1013428677374058641),(1547,130307229155533),(1548,1121520017039089872),(1549,37782916774041237999468570),(1550,9335169527061367455956),(1551,37782510927659966457446429),(1552,118761685926023),(1553,1085495067505270953),(1554,1117015867454570701),(1555,11584825526706189361181),(1556,851282596369686674),(1557,36574286156395326617550880),(1558,1121523315976634537),(1559,3039575),(1560,9187577560622870356153),(1561,1121523315976364201),(1562,1121529913046130869),(1563,8966176093294126874824),(1564,1044962122311319752),(1565,11584848044704326213661),(1566,1139543210836074669),(1567,123709823778905),(1568,1121530463808970968),(1569,1288047087694561297),(1570,986407080080089238),(1571,1139547611231781084),(1572,1121523315305160857),(1573,9187514500331140169928),(1574,62870046267194771252543623),(1575,1085495067505336465),(1576,12618090910408166268950),(1577,1058469622188753101),(1578,1711502556964552764),(1580,9298276039463033012434),(1581,12618090910408166268998),(1582,309521584070535900715876286496),(1583,284753715345052483775252078606),(1584,1562782060006162458),(1585,9298276039463032750258),(1586,626472622208501129055070486728),(1587,1121530461929537689),(1588,3514715),(1589,1058466323049701515),(1590,11437373169657520209951),(1591,9150648036531136757960),(1592,1139544312226996437),(1593,8486515702034347999432),(1594,1062978719844090060),(1595,1697892797673570336),(1596,1139547609419415733),(1597,1139544312227045589),(1598,1139544311555612853),(1599,1139536064882999453),(1600,76171514217785310546690228),(1601,123709354016928),(1602,132506990280809),(1603,284753715345052483775252078609),(1604,9335151509363786260680),(1605,86441553801710807428620317),(1606,626472622171585122908373622984),(1607,16926990841650492131713038),(1608,133605831123122),(1609,846853145309220565352855535686),(1611,9298244509318241714380),(1612,8296213655892576140887563882840074),(1613,123617277192009961460531234),(1614,8892357587951592669337),(1615,9187573055923462799573),(1616,1139544312226742453),(1617,554660008826812758685718421535),(1618,72846340947973834312122568),(1619,123708816728209),(1620,596758433233301074223644999712),(1621,9335169527061367455961),(1622,1032515441575152628765896966170),(1623,134156726722611),(1624,120960977616923),(1625,623997044324487282064988283088),(1626,8043492053604476100638),(1627,2332704912893443004169322554933273),(1628,10551947455322220896270),(1629,12765709898993713274909),(1630,1094503917571219657),(1631,9187573055923462873301),(1632,1581110),(1633,12765561280206010277917),(1634,116009685147786),(1635,5829873742162616893457),(1636,6715331001493094449206),(1637,1013428126947156118),(1638,63475320946320323218677814),(1639,1292583676697788442),(1640,118211594018951),(1641,284744042757759830836367278102),(1642,1139543212648267957),(1643,1139544860908806301),(1644,9150404751430072582169),(1645,9335079442422691332250),(1646,74960116147105199498666038),(1647,309514329630138468605683433504),(1648,1094503917571096746),(1649,36573216146123571549315086),(1650,123615100291544634567647238),(1652,1058466873409249419),(1653,11806479223652350337056),(1654,32946918311657541894422589),(1655,1026944424931295389),(1657,1139540463198052540),(1658,31737992437986521172475938),(1659,5050894460773731803735194545209366),(1660,837756402579759239),(1661,1008921229120831632),(1662,1121528813870399654),(1663,4612203985716957085783),(1664,98416425255046),(1665,1666456664415027250),(1666,1094498968695120058),(1667,8929264583050610270409),(1668,8966135548799832473746),(1669,104576695519583047600529439),(1670,1085494518957547718),(1671,1085494518957662409),(1672,1035946125889290374),(1673,1094498968963571890),(1674,1094498968963571893),(1675,73450582456316567458594962),(1676,8523413684433464967302),(1677,11806208973588706598929),(1678,8412701704141543784598),(1679,69823804979450584575099014),(1680,1040450824424702118),(1681,8523422700980582056135),(1682,76473561110659443088392348),(1683,544759813427198308464242081834),(1684,111829918476942290041921591),(1685,11437499272096421175334),(1686,128107534688406),(1688,68917073743777711762178193),(1689,1058469622188712090),(1690,1080966175754780699),(1691,12987070831177165439005),(1692,1085496717980573866),(1693,1058472916629209118),(1694,37783211921949165929889821),(1695,26296202859679909463449614),(1696,864790096045736000),(1697,9298276039463032791218),(1698,1135037413930442924),(1699,9298244509318241452204),(1700,1116998273120755879),(1701,963817603619627039),(1702,1094503917571063974),(1703,1094503917638443174),(1704,995415378779332754),(1705,1139539913509036205),(1706,123159598211216),(1707,8892375604000980631728),(1708,1139543212648366256),(1709,8966153565944704819334),(1710,76170628652458287555674268),(1711,1139547611231781052),(1712,435806883542358030672054009992),(1713,1135028616763613340),(1714,65289927304997658451706002),(1715,6457072074813548388382),(1716,1026944424327389329),(1717,130307766091985),(1718,34760233285634986286137366),(1719,9335115476167445512380),(1720,1085496717980590253),(1721,990912328102027403),(1722,1094498969366208720),(1723,133605830893749),(1724,1139539913106628796),(1725,65289410570967669760229521),(1726,1121528814205984944),(1727,12953501750),(1728,1139547609419653289),(1729,102814940921886),(1730,7490215850328657715346),(1731,7121262966551994310710),(1732,8892357587952868196564),(1733,1121523315976298665),(1734,8412728727934975844506),(1735,5030631863957386563715866889134251),(1736,8043744303020015943879),(1737,129206643695786),(1738,8412728725739174199456),(1739,65288783476248604570755208),(1741,120406858768467),(1742,1008925627905581208),(1743,1134986279256858705),(1744,702640713217220636),(1745,1058471821681836236),(1746,15772459226),(1747,16175112368),(1748,9150666051479267508390),(1749,8707921672960638042284),(1750,1121523863249158325),(1751,114852565094406981989916701),(1752,9298240006267967209642),(1753,626471412470831097305934168220),(1754,1103500670391722134),(1755,8117553797862142460051),(1756,8892389116999019921579),(1757,76473708765689468830515373),(1758,8412728729038313152669),(1759,124806650757288),(1760,68915413320611904489603206),(1761,1135040163111444597),(1762,9150566931049000927325),(1763,7859263338288086687922),(1764,9150404784419448447030),(1765,1099011914909573335),(1766,1094495120471548039),(1767,114857140314817161924935740),(1768,9335169527061367193780),(1769,8412710711340798935190),(1770,133606166216734),(1771,127004197142558),(1772,11437499272096421175318),(1773,810742502202212376),(1774,128654941454504),(1775,8412526040113959207050),(1776,8966144560948835467414),(1777,3039519),(1778,1139547611231748280),(1779,981870484633411611),(1780,86446239585456102966550542),(1781,75264524642109965081100456),(1782,1094495120404390089),(1783,11437373169657520111647),(1785,7969961829223145488518),(1786,11806208974138932191257),(1787,11585897383967863488556),(1788,41875225666782005104206695762565955729),(1789,197919140159528),(1790,16711983320),(1791,837769598330101899),(1792,27808651491857247890653210),(1793,222108664299564),(1794,122408351372412926619615298),(1795,36573843362462369485094960),(1796,123315045737123898500644930),(1797,1058470171944239243),(1798,161631497936902),(1799,1044962122311319761),(1800,8966135553199758000274),(1801,161630893957143),(1802,56825417187140972093513867),(1803,1085496717511073962),(1805,1121530463808970936),(1806,8412728726285708402833),(1807,1085495068646047889),(1809,8412728695499181465745),(1810,9187573052624927580329),(1811,75264598474125008059506897),(1812,529893348768813499840763961478),(1815,76473450484243694521901232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272a4a7cb770659 0x2c524d5ca110baa 0x1cb438a49ad8126 0x1f82396c8430862) (w 0x64a1fac3f507f2 0x7b20c9c7510ef6 0x110c2ab43f9942e 0x3944a7477b887e)) (q (w 0xbdc21a40e584a2 0x2fd24d7c393129f 0x1a3a4d9c1291576 0xa0447546a38d46) (w 0x1b4c15949b991da 0xb5c6be46d38da2 0x138c5e84abb85be 0x12a22ec45d0ae6))) (q (q (w 0x13944424abf8922 0x2c9e2818cba95bb 0x19925a7c17f1765 0x12342d64b778cea) (w 0x16b639287230a82 0x2ece33c867513ed 0x2ee63d58cd91129 0x1eae3d58b611131)) (q (w 0x153c57d811f111d 0x300e0068dde96c3 0x302e37e83b50e49 0x2ec664585d71761) (w 0x315e186831310d5 0x2d3a645c45b18b5 0x1a644eb4b4f8bae 0x336655a8b14992b)))) (q (q (q (w 0x21ba33ec9eb0cf9 0x1af2673c889072e 0x1284347467b8cf6 0x34be18987a099e3) (w 0x271a65accb511e9 0x31a6ccc8cb02fe 0x192c38840c7937e 0x2b9c4c74ddf8c9e)) (q (w 0x37c6336872695cf 0x26a64d4812912a1 0x1cbc39984b319d9 0x1aa618686a88967) (w 0x3822676c07d03b5 0x3c0084c9b9936 0xd6c43540118012 0x27dc32089fe86b7))) (q (q (w 0x38861ef82e29c33 0x33b2715c07f03ad 0x43c0eb4ced8816 0x4340b64e2d8bee) (w 0x43420481d89c63 0x4b63b8812c9c67 0x1dc60cf819b1221 0x38d610d822310c9)) (q (w 0x1c5a236c4e308d9 0x5ba71bc3970aea 0x233a71cc5410a92 0xe5c40949419282) (w 0x43c0bb4e3b8fc2 0x2400788089c7b 0x3c3fd4e3f801a 0x1b2a720c00d0012))))) (q (q (q (q (w 0x2a82721c3230a06 0x2a8648d89e71346 0x2712722c07d05c5 0x75a723ca050baa) (w 0x23e2724c40f05ba 0x3f636a86d701fa 0x1ed2725c85f0e65 0xef46df4e4d99f6)) (q (w 0x172e27e85ca9c9f 0x322a728c2031175 0x1a943da4c8b8ada 0x31440f185b69ca7) (w 0xb4460141e38a06 0x36ea72bc2a31cab 0x8344324e59880a 0x21ac7084e5b8406))) (q (q (w 0x16ae29c85aa9cbb 0x219a59dcb3b11e9 0x2f72663ce5b198e 0x1efc35d4e5b8406) (w 0x397e0ff88c28f7f 0x263a5d8c2031761 0x2262730c8a90442 0x223a731c20f0412)) (q (w 0x3972732c20f0442 0x243272ec00f1b7e 0x2436007800d0012 0x399e10482031119) (w 0x399c44782151161 0x39064f48e409ccf 0x218a486c9c11219 0x189427288890b0a)))) (q (q (q (w 0x21fc0084e698c46 0x22bc2c28a108023 0xc2418a8e409cd7 0x83410f888e9cdb) (w 0x219c10488629cdf 0x15dc4524e6f9cde 0x8ec184843c9ce3 0x39d64358ad29ce7)) (q (w 0x36aa72cc2711cb1 0x2ad450e4e778d32 0x100c7394e7998a2 0x25f40c789cc9ce7) (w 0x39f6261860c9cf7 0x172273fc4530b61 0x246e044bf897e 0x14f45e24dc1801a))) (q (q (w 0x298c6da87069d03 0x36d60bf896a94c7 0x1f4a71fc8c51c7d 0x3a0e229849b1452) (w 0x3a1645485771369 0x3a1e44b857712d1 0x2d82011c0231059 0xc3c736482d86d6)) (q (w 0x1c0e228870296c3 0x14a72cc3111cb1 0x369c57b405388aa 0x2d762288b5c95ef) (w 0x2d126ddc2711b75 0x19343c74b458c9a 0xb2622782c88f1f 0x31a711c2351c45)))))) (q (q (q (q (q (w 0x80c06c40c79332 0x148e139852281b3 0x24e25adc27316b5 0x114464e49399b4e) (w 0x2d762438b5c993b 0x148a1b8cda706e1 0x80c5a74523861a 0x307e10d8c1e969f)) (q (w 0x3a0a5adc40b16b5 0xb546014e6d8c3a 0x3a2616283c49d07 0x16be31c8c830b5d) (w 0x3a2e4b585dd1171 0x223a746c20510c9 0x7f44684be197c2 0x7f44654e8f91ea))) (q (q (w 0x2f4c31c4e9191de 0x2f840fe8e8c9d27 0x18d42cf88529d1b 0x231c0c389c29d2b) (w 0x3a662f886369d2f 0x25a64b4857512d9 0x3a6e4d8857b1149 0x239274ec0931101)) (q (w 0x331e663887b1cbe 0x26ee4ee85751375 0x230a72fce911151 0x17544e14e9183fa) (w 0x23d4049888a9d3f 0xf1c6578cc29d43 0x170a751ca39152a 0xfa46134ea58a32)))) (q (q (q (w 0x22ac0fe88cc984f 0x35a45bc8b929d4f 0x8b422c44eb89d6 0xd2e1a584589727) (w 0x3aa62b48b991a45 0x219a6d7c5dd1b5d 0x3a345f088b10422 0x26d42ba89d68423)) (q (w 0x25a44bd4be19412 0x1c746f388e29d1b 0x3ab612b8db09d57 0x3abe7318e6511b9) (w 0x33a10fc21f10e5 0x1b620e4c0d30392 0x8d470a4eb18a8e 0x13f42e783d69c2b))) (q (q (w 0x22621ebc5cd0b92 0x8d40b6421f843e 0x394446e45cd8212 0x3ace022800c9ca3) (w 0x1b62705c2b91c15 0x8d40ea4eb58a22 0x86c10788b09d6f 0x17f42e34e519ca2)) (q (w 0x262c10788ea9d73 0x5c4597816c9d77 0x241410787c0965f 0x3afe02380cc9d7b) (w 0x253a760c5fd119d 0x107c01c494f873e 0x323664684589d87 0x39dc5a182d31b75))))) (q (q (q (q (w 0x9645a18c629cef 0x3b1612d825704d2 0x29a763c4bd0949 0x1cf47174ec98d3a) (w 0x3b2e179862a9c5f 0x1032766c4230071 0x3ec36d4ecf86ba 0x15045674ed181f2)) (q (w 0x88c11088629da7 0x3b5e1078d409dab 0x21ca76ccba70c19 0x86671a88bb0432) (w 0x38d6474820f1311 0x3b6e3db83e70e71 0x32226d9c3dd1b65 0x3ad2644c44d0d3e))) (q (q (w 0x147436d4eb58dea 0x12742e14edd866e 0x3b8629f816e9dbf 0x1ad2771cb5d09f5) (w 0x2f12772c6530caa 0x12842e14edf9dbe 0x13146554ee7978a 0x2d52655c59316f2)) (q (w 0x2c243654ee99612 0x20b43764b0996aa 0xba401382888ddb 0x1af4332849315ea) (w 0x2e1451440278cde 0x358a416cba718b2 0x3bae11c815f13e6 0x31945bc851918a5)))) (q (q (q (w 0x18e2629c58b1566 0x14545e24eed83f6 0x4fc6044eef88a6 0x3ab61338eac9813) (w 0xfc4778c6df0165 0x3bd623185629de7 0x284a756c25b1d59 0x2e3c36b4d239a46)) (q (w 0x29ba5c7c725175a 0x165431a4a6f8cda 0x3be611786349def 0x164c64f85111895) (w 0x1bfc1df87269df7 0x3bf66208c2d0cda 0x116277fc47f0ac1 0x2e247774f0193d2))) (q (q (w 0x5d41af81129e07 0x1a6463a411382de 0x1eae3d5894a9e0b 0x15a2251c4bd0945) (w 0x2cb2783c02f0056 0x1f0c3c18ac715d2 0x8044324b2d8f02 0x63c2db48658416)) (q (w 0x3c2e50e87ff1e13 0x33bc786c66f13e9 0x3c3e3168ee50d56 0x3c2a788c9e51729) (w 0x18e2789c11509fa 0x3c3e3008f111e1e 0x200a73ecd551cf9 0x1e2c4768883031e))))))) (q (q (q (q (q (q (w 0x27144ea8e69102a 0x22845ff88e49cd3 0x83c4c64bff9cde 0x83c4c14e6f93aa) (w 0x39bc4764f1591c6 0xe418388789e2f 0x260c6f38b2d1006 0x220a43cc8e3139a)) (q (w 0x2cb44018039060e 0x1c744768a05131a 0x3b941b88cef10f2 0x21e62e786290b22) (w 0x2cb647182011181 0x22ec44c81fd11b9 0x3c6e18380389e33 0x3b941b88cef0422))) (q (q (w 0x275431485950b22 0x3c7e103888c9e3b 0x19042648ba70c29 0x1b747514f2188fa) (w 0xfa405e80b30f86 0x280c4ad8201072e 0x1c7420f88ed1192 0x3c4465989f49e47)) (q (w 0xe47918dfd1df6 0x263476685cf1ac6 0x105401c4efb938a 0x3bee5028efb1e47) (w 0x1c946df83a70849 0x1b34168843b05ce 0x1a2c34786bb0cf2 0x305c25e80530cfe)))) (q (q (q (w 0x357430a862d08aa 0x3bec7908acf0a76 0xb4676683c31ac6 0xe9e6fa811b1431) (w 0x2f450cce9d07f1 0xefa6aec18f1772 0x1c8439383010de6 0x187c6ae86770592)) (q (w 0x8e411e8ee519de 0x368a6aec41f0c5a 0x35744dc4da38ca2 0x2a3430f898b03f6) (w 0x33bc30f89c319de 0x32b26aec6051b46 0x357401c4efb955a 0x368c677861f13fa))) (q (q (w 0xb443028ecd1e1e 0x368c6778a8d047e 0xb4616886051e1e 0x21ea6aec6f31881) (w 0x3b5676a88a1043a 0x159432c81331a11 0xf0c2e78e690ac2 0xb4473e8cb31d9a)) (q (w 0x1f3476586ba9cd3 0x3c2430688050992 0x173c73484fd0a76 0xb4473e8ee50d56) (w 0x26e44fa898d138a 0x3b3401c8a53083e 0x1f1405e4e6985a2 0x327c2918d469d97))))) (q (q (q (q (w 0x3c544de4f0f8cda 0x3b6c1cb8eca9e4b 0x107c4ea895b1406 0x26344dc8e6f0072) (w 0xc1c78789c51d97 0xb4473489f50072 0x132476c4e699d9a 0x203276cc47d0c82)) (q (w 0x337c31282f30f7e 0xf9c472886709ca 0x1d8455686d88f7f 0x183442f853b0a8e) (w 0x173c34a84c90e6a 0x1f1451c8efa955b 0x1aec179862b0f86 0x39f43df818f155a))) (q (q (w 0xcfa3dfc3e70b9e 0xe3c6e7433f89ca 0x2466261891899bf 0x3b6c556880d0641) (w 0xc1c0c785cf07ce 0x262c4e1820f0f7e 0x3b6447589d30072 0xc861688ecd1cd2)) (q (w 0x1efe0c78c611e11 0x203626184c90cfd 0x2ab625e87491231 0xeb2190cf230641) (w 0x3b644fe43ad8cf2 0xc841688dcf940a 0xc86579834a85a3 0x1d8a1a5c2d113fd)))) (q (q (q (w 0x2e9c62c8a2909fa 0x27dc23e86410d2a 0x13c431c47638b9e 0x1d8c1f3898e9cd3) (w 0x27da3b1c34b05a2 0x9ac0464e7d9db2 0x20b40f284151d52 0x11f43208da30d5a)) (q (w 0x3c8411f86050c02 0xd2c168841313ee 0xb441a58e7d0ec6 0x23416889c6811b) (w 0x1d8e04c8816811b 0x3c8476c865519dd 0x2341a5847d0322 0x2162046c2d113ee))) (q (q (w 0x294039419181ea 0xd2e6fe8b90814b 0x23da39cc7b70e71 0x1b52416c4c30996) (w 0x158447bc7210cb2 0x31367838c4c9723 0x236168808d1415 0x27fc30c8f1d10f1)) (q (w 0xb460468f211d9a 0x194c57985590cc1 0x2341688dbd0ca2 0x16442c9867e85a3) (w 0x2bce1008f1e90f3 0x1154264887913ed 0x23431485410c2a 0x368c4f242d185a2)))))) (q (q (q (q (q (w 0x2341688dbd0c0a 0x3b3476542d19e46 0x3b644e282d11db2 0x32cc4ff487985a2) (w 0x130c22a8ed910f2 0xb4404685410c1a 0x130c22a8c6e90f3 0x21e44fa4c6f8992)) (q (w 0x3aa617380389cfb 0x39f44fb868f06e2 0x130c26484bd10f2 0x2342a082d10c1a) (w 0xb446e7408d9e46 0xcc4013408d811a 0x19bc23082d18cca 0x17fc78889f510f3))) (q (q (w 0xf0c3038aa71546 0x13c460a4dcf811a 0x373e6e789fe982b 0x39f66968f1317b5) (w 0x3a8a765c4631749 0x2b7c3e1860f0a8e 0x220c1cb83070862 0x107c1f2833f12b6)) (q (w 0x27544648a031cde 0x1c744c689b90072 0x373c04689c50b9e 0x804472433f9d9a) (w 0x3b6e72889851186 0x31fa19fc33f13fd 0x1b6a77dc8791dca 0x3c3e2b28d0901ea)))) (q (q (q (w 0x4544e88a5f18fd 0x137c2e781eb0c4a 0x2a543c5880b1cde 0x63c27e8f09100a) (w 0x27d44dc83211df6 0x182c7668dcf0b9e 0x2714046833f0c12 0x2ac40f5433f93fe)) (q (w 0x373e18387d69563 0x3bee084813302dd 0x108c22c84211a3d 0x50c32a84c90c36) (w 0x3c2a0a1c47d0c82 0x118427e8569022a 0x26e2140c2810642 0x27dc22c8c0f1cfa))) (q (q (w 0x17fc55384590502 0x2341e185cf0c06 0x274c64a847c8643 0x3b3419f808d0642) (w 0x186c14084588643 0x11f432086550992 0x2f9a140c08d0b9e 0x50c4e94c958d32)) (q (w 0x347e0468607067e 0x181c68f828113a5 0xc8619f808d0642 0x1904264861b0c1d) (w 0x187c4eb4d1f88fa 0x2340a189c29cfb 0x25441cb8ab09e23 0x15a413c8331022a))))) (q (q (q (q (w 0x272c320846103ca 0x3c444718de71386 0x260c4de8aa30c0e 0xcfc04683211382) (w 0x2c3e2268b0e8643 0x2b3c29d8c6f0c1d 0xcfc0468d1f161e 0x1622190c3210c32)) (q (w 0x31fc13a86510cae 0x1a644e345898842 0xa06046847d0502 0x1f3c63a84091b7d) (w 0x17ac64a8ec90602 0x31be4fb80390d32 0x31fa788c39d0ea5 0x23430589e118de))) (q (q (w 0xcfc1908ecd0502 0x203429d860e8503 0x2c3a190caa3159e 0x2a9c23e83210262) (w 0x11fc51543218d32 0x195431c8aa30912 0xc844fb847d1a3e 0x7ec19f808d0786)) (q (w 0x39f44e943218502 0xc8430389d118fe 0x87a637c33f011a 0xa8418981771daa) (w 0x7442058dbf053e 0x17ac64a87cf0812 0x1a6463a8da308b2 0x1824305861903f6)))) (q (q (q (w 0x38d4604858883a3 0x11c6cb421f98fe 0x28ac14e8d4910d6 0x1cdc36b8a531d5e) (w 0x50c23086670d42 0x18640fd847d0c82 0x26c75e414388a2 0x87c0a189f68b13)) (q (w 0x31bc19081d10786 0x50e046833f0502 0x3bac36b837f171d 0x122469686430b46) (w 0x37f44f98aa30ce6 0xefa0e8c6ef0e42 0x34942b4835d0272 0x23e45698eb50cb2))) (q (q (w 0x2eb439089f30842 0x1b5a10fcc090dde 0x87c321842111f2 0x87e4f986ef1812) (w 0x107c41680a504cd 0x132c12583bf1096 0xa0678588ec814b 0xa044718de70dcd)) (q (w 0x5840af80d515ba 0x2b4c32c8569022a 0x299405283af11f2 0x132c1ae840d05ae) (w 0x14ec3078d250986 0x19b45c884fd0a3a 0x27cc4ea84a3175a 0x6c42e786ef0e42)))))))) (q (q (q (q (q (q (q (w 0x2340a181d1043e 0x3b0c47c40a58786 0x190c56786d70a3a 0x2c3c37789f3014a) (w 0xf0c046814303a2 0x7441e1821f1db6 0x2162052c08d0286 0x190c5ed86d70a3a)) (q (w 0x29463f86731a5a 0x1c846fe89f30786 0x29604681430dde 0x23ba0e8c6ef1861) (w 0x7ec0fa89c71e16 0x122469685a3022a 0x37f42e78aa30cee 0x103210fc6ef0e42))) (q (q (w 0x34945c2835d160e 0x1bbc1e1821f161e 0x14ec27e89f31bfa 0x31fc33b89f6843f) (w 0x2940e88bdb043e 0x1bbc3908dfd13e6 0x296791808d0286 0x19fa0a1c2471cd1)) (q (w 0x1c741e341d19ade 0xa062c88aa2843f 0x23b42dc84d91bd1 0x2054405878b152a) (w 0x1c7476d89d50c46 0x25441cb8ca88643 0x11f419089cb1306 0x108c20f8edb191a)))) (q (q (q (w 0x2a9c50a856d0b9e 0x183c2648b0f0786 0x2a9c14080390a82 0xc8604680a50786) (w 0xdc433282e90071 0x12342408a1513ea 0x29404689e518fe 0x368c608433f8642)) (q (w 0x234190860b067e 0x2a9c1404321814a 0xdfe525898e867f 0x27da1d7c32113fd) (w 0xcfc19083af1a3e 0xcfe05283c3011a 0x128e2d88cbd13ed 0xebc25189e91459))) (q (q (w 0x181c19080a50a82 0xc86046833f0c16 0xc8219fcbb90869 0x164c4ea43219e46) (w 0x103416b8370875f 0x1ed43218ad306ae 0x2343778d250786 0x150430784c90986)) (q (w 0x128e05283210b26 0x16da2d8ce610c45 0x1d8438e821f195e 0x108c4058a95102a) (w 0x128c10fc5b10072 0xf7c1d7859b0ada 0x164c37785411a4a 0x173c04680a50642))))) (q (q (q (q (w 0x128e0c38ea2875f 0xdc21d7cf23075d 0x2e8c179860f0986 0x173c2b688c1042a) (w 0x150469283df137a 0x227c2c9808d0dde 0x260c05283210b36 0x271a10ac3af138e)) (q (w 0xc841d782150622 0x279463f4215811a 0xc842cb808d042a 0x164c4e94215814a) (w 0x61c6308cc2875f 0x7e40fd8ba31176 0xc5c15e809900da 0xfc3df810105ce))) (q (q (w 0xab41ab86d909fa 0x1a3c58382f31b7e 0x29b42f186790d16 0xf7c377856d0786) (w 0x1bbc2b683af043e 0x270c79183df0b36 0x349426184c9097a 0x15042e78d1f0c1e)) (q (w 0xc8404686ef0b26 0x31fa01fc215014a 0x85401f860b1b46 0x23405283210b2e) (w 0x25d420d8840807f 0x1b601f8d630c22 0x2bcc44782131161 0x2de4580408d9e32)))) (q (q (q (w 0x31ca052cda5101a 0x2944fb42158a76 0x358c308806d1e42 0x23441008994814b) (w 0xc8620d8974843f 0x24641d7c2e71081 0x37f46258b850d1e 0x3c8410a86150992)) (q (w 0x2942c98d6300da 0x290c1a545b18c22 0x2e1430a84c90b62 0x1b47908c4b042a) (w 0x184405285931bfa 0xfc190406d9ac6 0x85629d8eb0814b 0x25d2052c0a50071))) (q (q (w 0x3b94659434b807e 0xc3418987ea8b63 0x18562ca86388c23 0x199a3e7c27d16ed) (w 0x25ca416c467050a 0x2e546de8cef10f2 0x25ca420c9710c02 0x29403688411db2)) (q (w 0x1b601f8977007e 0x1b2052c53b1da5 0x200a036c0390836 0x106c01c48418416) (w 0x9e408a8ab09097 0x190423081e50ad2 0x236c0bf820112e6 0x25ec1cb896b0846)))))) (q (q (q (q (q (w 0x259445c89490072 0x1c8433b897690b3 0xa0455188590dde 0x1b44ba860712e2) (w 0x25ca140cf23007e 0xa0401f806d1a3e 0x187c4bb42818696 0x1b401f897118fe)) (q (w 0xfc1a5828112e6 0x106c495403f9096 0x22c410b886680db 0x276c10788f28503) (w 0x254c10788d88697 0x2b3434c81d090b3 0x21e66df8e7483a3 0xa0201fcec3007d))) (q (q (w 0x18e427a828190ca 0x294547486583f6 0x214248cc03f159e 0x341a4b8cdaf1672) (w 0x251a4f2ccef1b7a 0x2faa521c3c71672 0x1892268c4d909a2 0x1e2c40581ed09aa)) (q (w 0x13442dc8805152a 0x22413c82f089a3 0x10d40f7837705e6 0x292e3e6878b0f66) (w 0x386c33686a71901 0x2e2448c4a8f9afa 0x2a9e20b88f09233 0x2acc62386a508b1)))) (q (q (q (w 0x2bec37688d895a7 0x2bce18280388ddb 0x397257dc6511729 0x1c8439386f3053e) (w 0xb240c1867705b6 0x2ad42ab42c99bfa 0x2a8c5c082c89603 0x17c4041865115f6)) (q (w 0xb2637785ff0c06 0x37f439086771545 0xb2637782c90b26 0x2ce627486af18e9) (w 0x9254cca991985 0x108c4784b778826 0x37c41b08708971f 0x1ec0eb4b919882))) (q (q (w 0x10e621c85ba97d7 0xefa4f2c5f313c9 0x10544c84c0986c2 0x31be2748e5298c3) (w 0x31ce5288a170179 0xfe60be83f91a35 0x1e8a640c3710c71 0x1e8e39387250cee)) (q (w 0x19f622c86ff0cf9 0x32be27085d30c49 0x7b2659c4bb09ed 0xc1c4434d1f82fa) (w 0x14ac07387d09a4b 0x14d406d87d081cf 0x1f4616f81da8a6b 0x9fc33883ab0121))))) (q (q (q (q (w 0xeae37d8c408123 0xb6e3da82db179d 0x7aa6a4c69d1af9 0x36e08b815301b6) (w 0x250a08bc2970199 0x358e10788f10846 0x45e0ac810f022d 0x182463f82971d7d)) (q (w 0x318663089429b47 0x394e0eb8a1502ed 0x3526b1cd6318c1 0x33ba730c16f142a) (w 0x77a734c6350286 0xdc431b4e75818a 0x39a4503831509ea 0x358c4ec81fb13d6))) (q (q (w 0x221c1028aa69cd3 0x2a9a734c8ab1cd2 0x2a9a734ce691d4e 0xc544438aa783fe) (w 0x18dc67788cd06e2 0x7ec64e89eb0c72 0x39f67348d6313b2 0x18d46778aa71199)) (q (w 0x13d45ca88870b3e 0x7ec4f58c9d1cfa 0x2a9e7348d6313b2 0x281a082c6070209) (w 0x30544434aa7954e 0x2a8c46685a5042e 0x358c4ec89eb0c0e 0x281a734caa71322)))) (q (q (q (w 0x85c4668cef193a 0x358c4ec81fb13d6 0x39f64438aa71322 0xbcc33483971c0d) (w 0x108435d86b512be 0x169c5068bd30992 0x7ec31c856d07e2 0x23c47348a0f09ea)) (q (w 0x281c71188cd0402 0x26444f58d6313b2 0x281a210ce7d154e 0x18d44f58bd309d2) (w 0x358c4ec842103f6 0x358c4ec81fb0c6e 0x81c5c744218842 0x2a9c4c884211156))) (q (q (w 0x65c0eb44219286 0x2f4c31d4aa780f6 0x2e3e10288988c77 0x303a6b1cb0103e1) (w 0x1fdc62d48d791ae 0x39a628185ba9c0f 0x1bf4392835d0e85 0x30be61785569cfb)) (q (w 0x23ca751cee91a51 0x1ffc2dd41018202 0x19b45b28c408fff 0x3ac619189769d4f) (w 0xb3616682c50791 0x159a3d5cbb90f55 0xc8c5684bb98c06 0x181c11e863495a3))))))) (q (q (q (q (q (q (w 0x3b4e761894a9d7f 0x3b5630382290c69 0x3b666208bdb0e41 0x129249dca8d1275) (w 0x18b40de4a8d8016 0xfa774c5f11546 0x19b461c4eeb8be2 0x1e5634c87949873)) (q (w 0x38a24a2c6a71289 0xaac0bb81750062 0xc4c1de804514ee 0x9ea018c679075a) (w 0x19e456d8c2d1516 0x63c3ff8a508557 0x2a2e28185b6875b 0xd8c13485170a99))) (q (q (w 0x25b446a88c284d3 0x1a646b74e29930a 0x1a2c25d8c749e27 0x2ab416987449e33) (w 0xe9a78ec6a71686 0x177465643a7840e 0x1b960bf86e4995b 0x34a470c41d11c1)) (q (w 0x1dfa78fc09f0082 0x2dda470cd4b11c2 0x238647089810822 0x260664e8cef1d29) (w 0xf025bbc5d50c45 0xe238fc71f06c2 0xac0b74d4b9e3e 0x35406981c11e43)))) (q (q (q (w 0x19c435e4f278082 0x1fc27680d49e53 0x3cb608481d69e57 0x36b2797c0330925) (w 0x19643904dad86ba 0x1c8460487269e63 0x3cce53889f29813 0x2a8c60ac5a51829)) (q (w 0x19bc6ab4f3580ea 0x33d279bcaa30bfe 0x8e44c04cf5852a 0x1b441ed85c69303) (w 0x16fc07d852087b7 0x106c49945bf8a76 0x1c3c6944025804a 0x1ecc09486911bb2))) (q (q (w 0x200441b87f3100a 0x15cc3ed46d18a06 0x1b7c5a8470f8ade 0xb1c1a88b249003) (w 0x36c0a98293002a 0xa4e0f78157086a 0x3c42163c4ef1711 0x10cc21882f505ee)) (q (w 0x201620b88ee86a3 0x171a499c59118a5 0x2462592c5c31b0a 0x23525a8cc190b26) (w 0xa4c2184c538402 0x5040a387fa8527 0x51e1f38e008283 0x238a596cb2d1305))))) (q (q (q (q (w 0x316e62d85551352 0x36164bd839712c9 0x257c47884211629 0x271c0c789769c03) (w 0x398e73189849e23 0x2bda79cc4b70f1d 0x1b9257bc26b0d4e 0x2a6c61345d98bb2)) (q (w 0x2fbe5f785548dcb 0x3cf62bd8f3b823e 0x3cfe6ec8aab0179 0x10e650e818f0871) (w 0x15542ab85290a19 0x14a614b889c8a1b 0x23344e4849b127d 0x307c0bc818f1402))) (q (q (w 0x27644558395074e 0x164c2cd8597104a 0x3b34478856d13d6 0x26441f3841f12be) (w 0x155244ec943082a 0x1fbc7008c1f89b6 0x23c44af81290f02 0x137c5e78a069e83)) (q (w 0x22ac2d389d90c4e 0x202c3158df505e6 0x26dc4fc8f410f86 0x26444af83e7113a) (w 0x23c44a18415083e 0x22762b684211d9a 0x26463a282d30d19 0x37c27a0c3e104c5)))) (q (q (q (w 0xe5c4558a0d14e2 0x3d0e4f5838f072a 0x19e46b88b590cf9 0x37c439387250c8a) (w 0xe5c506889d15fe 0x107c4af89eb071e 0x143c5c9467d941e 0x27e468e88ab145a)) (q (w 0x5e408a811b136e 0x385c0f681ef1c02 0x31cc3e189c90f02 0x27ac507867d017a) (w 0x257c76688f10842 0x2e4e1778089083e 0x10c45068a27168d 0x3d0c6be84a50bea))) (q (q (w 0x1914035845907be 0x1a3c33484bb1e26 0x32546ac85e31686 0xbac1778b930d32) (w 0x107c4af842113d6 0x35644018d2485d7 0x1c4c66d866902f2 0x2b045a386dd0a7a)) (q (w 0x3b34478842113d6 0x1f1c51187c30f02 0x291c21c89b6944f 0xeac5068a271392) (w 0x10842298b9d1e86 0x107c4af8ecd11e2 0x1a3c24a8b430c8a 0x1f0c54a87810d32)))))) (q (q (q (q (q (w 0x12f43da8c1c8873 0x27ac21c84590976 0x2d0c32286990d1e 0x325433783a28873) (w 0x10d21d1c6991646 0x29b417984bb1e86 0x2d02513c4211ab2 0x19b41788a0d05e6)) (q (w 0xe8c21c8a270cb6 0x10845a1868f0c8a 0xe8e34c841f12be 0x35f432287951e31) (w 0x178c64a869913d6 0x27245608b468873 0xf24389818f0dba 0x1f0c3e38a391446))) (q (q (w 0x10e450683970862 0x178c3348f1307be 0xab41738c951ab2 0x23c421089eb0746) (w 0xbac20f895f1d9a 0x10e609485568747 0x2f7c33389b708b6 0x171c344849b09fa)) (q (w 0x27244668831127e 0x5e40c7817d13f2 0x27ac51c87ef0792 0x1e561568ecd11e2) (w 0x1cc439982cb1e71 0x283444e87250dba 0xe3c1488391072e 0x1f0c42a862b017a)))) (q (q (q (w 0x22761f38421123e 0x257c15c82ed0f29 0x385c58c4795883e 0x5e44e489b71a3a) (w 0x200c5288e01022a 0x10844f580931886 0x2762466cecd11e2 0x1d44e484951a16)) (q (w 0x197c29d850f0d26 0x22ac51685690aca 0xddc4db81150236 0xbc422982791bde) (w 0x233444383070a52 0x23c44f587950cfa 0xbac20f895f1d9a 0x1e041d18a0f07ce))) (q (q (w 0xbae4fc8a950366 0x22ac2308a2d004d 0x45408d89b714be 0x221c0498c431c02) (w 0x27e4175844d1b9e 0xe8c507889d0f02 0x10844f5841f12be 0xe45038ecd11e2)) (q (w 0x412175c9791402 0x31821d1c407047e 0x17c04342eb85d6 0x1e2c08a81ea8843) (w 0x19f625d87e48a53 0x35ea3cac0f30f2d 0x295c27b47e5846a 0x178c1518a6c910f))))) (q (q (q (q (w 0x22ae2268eca913b 0x23361ca811b15dd 0x247e30382390c6d 0x257e1ca8207191d) (w 0x5b40b8848f16d5 0x25e60cd81d4891f 0x167e2cf85a518c9 0x1c9a064c0c91ce9)) (q (w 0x169639186fb1706 0x2c524dbc24101a9 0xdc24e4c1291602 0x20dc3634371942a) (w 0x27ae1038e6293b3 0x27e675788a111ca 0x33bc653823d120d 0x280674289d6920f))) (q (q (w 0x2392503c53d0a49 0x38d44e84a0d996a 0x297e56e89d6944f 0x294a56ec4891965) (w 0xefa580c1fb0196 0x1bc464f8e1b0b42 0xefe13582710a46 0x148e1398e2705b5)) (q (w 0x15522d0c09310dd 0x155a58cc577023e 0x151c30b4b6b8fde 0x16de63485b69707) (w 0x2262372c6e517b9 0x1f0c21889931716 0x2e2e3c287811446 0x2e4e22c8afd1b11)))) (q (q (q (w 0x16725cec5f90acd 0x188a630c44f0df6 0x143c66d4c9f8aea 0x19e435e4cb3889e) (w 0x347632a8e829a17 0x18d2692c0931111 0x1b626bdc22f0be2 0x3b6a700c6f50a2a)) (q (w 0xedc21e4e279d72 0x7fc4394e63861e 0x39d614088bb11ba 0x27aa029c45300a5) (w 0x90473149eb829a 0x24618980908483 0x2a9a5bec60716f9 0x115c6304227844e))) (q (q (w 0x318622a8c88954f 0xdc2466c2071199 0x115c65943719b4e 0x1aae77286aa9913) (w 0x2baa33fcee50cfd 0x2b346b74aeb9bfa 0x35be45a8e6c9967 0x2032052c44f0149)) (q (w 0x9bc46b480d889a 0x29061278a4091af 0x33d21fcc20107f1 0x8d47934cf58c96) (w 0x39b61cc8f3c9cc7 0xc22cfc5a70b3d 0x1a943a24031846a 0x9a61b282689d07))))))))) (q (q (q (q (q (q (q (q (w 0x316a073c44301cd 0x113c4434c5b8a9e 0x45e11a8116910f 0x10ca6d1c2351b45) (w 0x3b2e0f787810f86 0x2032228c4511155 0x9c4547445588aa 0x22ae2c98932901b)) (q (w 0x32aa443c453110d 0x166c6e646298c52 0xedc1d880089267 0x32ae25d8630951f) (w 0x3512772c45b0aad 0xefe6be8bcf077e 0x2a026a2c5a71af5 0x2d2446c4d7b8aea))) (q (q (w 0x3c9e11f86349693 0x2f1279ec1871185 0x214c27485391822 0x36d274cce991566) (w 0x2a4c45c4db59bce 0x16cc2e785e50b92 0x6460c886d88bcb 0x228247bc6f111ed)) (q (w 0x1342549ce671d22 0x37c4354e9182fe 0x3d0e0c784d090d7 0xc82737c4151cdd) (w 0xe44e284d1031e 0x175c5ad88c88643 0xbf473783211c8e 0x27544e289ff0072)))) (q (q (q (w 0x1aec72b86b48643 0x395e5ac869b1e32 0x6d40d8806103bd 0x6c672481d880c3) (w 0x1b6a6ffcdff0579 0x6d2724c51d0672 0x2c0514e6f80ce 0xd2c4c940a3800e)) (q (w 0x3d165a488f28697 0x28226c2cd851291 0x3d1e4ae898f072e 0x13e27a4ce571e09) (w 0x1af4352829708fe 0x150c3854f4b8d6e 0xb8416f8c468a87 0x3d3e1cb80bc9e9b))) (q (q (w 0x3fa7a8ca2d1df5 0xfc44be40ff8266 0x772574cae91172 0x76202fc05f1cde) (w 0xf343a1406180c2 0x158423f84590dea 0xf9c6024f538c62 0x1a2c68e8692980b)) (q (w 0x19fc2c886308d27 0xf9c1918a0e9a3b 0x18ba507c3c90796 0x285465240498092) (w 0x85c43d462f8a82 0x86610c88c3130a 0x1c9a031c4a100c5 0x166c2b24ca59702))))) (q (q (q (q (w 0x1a845838d5e9eab 0x190461686929eaf 0x342e1808d0a985b 0x1b6a423c6f3108d) (w 0x171c68080f304b6 0x146461084a10aca 0x8ac0b74f599d4a 0x211c349422b8082)) (q (w 0x189c2718e089eb7 0xb045204f5d8c46 0x16e1e383c500b6 0xd3209ec1450279) (w 0x3a0c22c414588e6 0xbfc5fd434d98fe 0x10544fc4e8385f6 0x17a625b85e89ebf))) (q (q (w 0x241e25a84f1120d 0x21b24bcc10912f1 0x221a7b0c09f0082 0x36545bc8d6909ea) (w 0x18bc5784ca7994e 0x387c4774f638cda 0x10c433482f30502 0x25c2217c713085e)) (q (w 0xfc46c149718646 0x2cac2178d829c3f 0x3b0c46c897111b6 0x2e244718cef1162) (w 0x216c511885f0f9a 0x23cc2e788f1128e 0x23d44778dd51ec6 0x3d12217c8e91546)))) (q (q (q (w 0x140c6034d838822 0x360c70f842e9e8b 0x3d8c479897111b6 0x23646ea88f111de) (w 0x23d45c488e31d86 0x23a467788b11546 0x3a740f6442f91d6 0x379c50c843291e3)) (q (w 0xa064b988eb0502 0x7ec3d58e9b1951 0xa0453e8131083e 0x1bdc3a083df07ee) (w 0xc1c1828dbf1316 0x178c4fd8ec905e6 0x2a8c46b82c9007e 0x3c146d2864515f6))) (q (q (w 0x181c4fa80390d32 0x27dc2f886030bfe 0x80420a89888263 0xa0630388e9118a) (w 0x181c20a8f350119 0x105473a42818502 0x2a8a140c6070502 0x9bc1db8bd30092)) (q (w 0x180c2ff860704da 0x9be14080388093 0x9ac244893d0b69 0x2d04501428184e6) (w 0x5ba1fbc98d12b6 0x22e21afc17506be 0x2a8a2dac17f0e3a 0x231455148d79312)))))) (q (q (q (q (q (w 0x16d44b5493d8c0e 0x108406945b59bce 0x286666781ea8843 0x22b253ec6ef1759) (w 0x260a57dc9931bea 0x21ba5a0c89f072a 0x1e82667c94b0416 0x2c5445b4d838602)) (q (w 0x8044654cb99972 0x15b45bb4da591de 0x379e0298b789bab 0x1fcc2aa84d31465) (w 0x28ce3c0880b0f0a 0x10c431281450c45 0x1df43e1880b0866 0x5161f287830f02))) (q (q (w 0x140c6288ad91985 0x330e0038d5a95b3 0x264257fc6c115fd 0x13145e749918d42) (w 0xfe44b64d5b9afa 0x37d646188e5130a 0x29f46fe835d10f1 0x3b4243cc2e113e6)) (q (w 0x163c2b24dfd8c82 0xca46f94e1f8a22 0x16a26f9c5111922 0x187472b45a98c12) (w 0x3f607e87249caf 0x259274dcb9d1821 0x1e2c50e8ec98836 0x137c57389949ecb)))) (q (q (q (w 0x213c3138b770e2e 0x264c2c28f65102a 0x46c30c89eb0f56 0x64a573c8991296) (w 0xddc6ec801b00aa 0x1ecc53081eb01b6 0x1c54427878b0ef2 0x29b44ca86df1a6e)) (q (w 0x240c4bf862709be 0x46c30c89eb0b0a 0x1ecc6ec8ec881b7 0x36c4c749eb8236) (w 0x205442787170cd2 0x264c2c28ae713d6 0x36e44c87ab1296 0xe24f5c4770a69))) (q (q (w 0x4ec48240db81b6 0x33cc6324ae78266 0x34de28c8cd099e7 0x21e2764cc151711) (w 0x22cc78248799e9a 0x2e042d648b38d32 0x3cce3778f3313e6 0x23ba55fc2a9157d)) (q (w 0x3d964c788850416 0x2e3a667cccf11b1 0x2e3e4c488731302 0x82c431887f1301) (w 0x3c2243fcb8f040e 0x34a25c7c5030da2 0x32f422c4d298dbe 0x3c4c5364327864e))))) (q (q (q (q (w 0x33ec26185c29e13 0x3d9e6f6851909f2 0x3da604e813503f1 0x1ec088836303b5) (w 0x14e40b741118016 0x21ae559886a86c7 0x2ace05e8a171439 0x10d421882f31c41)) (q (w 0xb8c26481da9c43 0x14fc1b140818102 0xd8e10088c485c7 0x18d4275842f1312) (w 0x39d40fd8c150c72 0x3dae76d808d0b2a 0xd8e4c4836311d1 0x1fe43f787cd0e59))) (q (q (w 0x30a432386d88e5b 0x37046df8cfc8c8f 0x15940c887249313 0x1c9a0c8c5110de2) (w 0x2b3a611c6791846 0x2e542778f6d8a22 0x16347b64f6f8b26 0x3bfc5674f6d889e)) (q (w 0x3cc679885609dff 0x3dc61ff8403001d 0x209422c88f70ac1 0x158432c8f0e91ef) (w 0x196407a856a9ee7 0x39227bac6d50db2 0x1c6c2b08f730cb2 0x39c44e94f739eea)))) (q (q (q (w 0x7ac047842c9ce3 0x33544d5408f83de 0x8f46534f758b9e 0xbae20d82ea9eef) (w 0x3a5664e8b891d29 0x1442f784971711 0x2be0578156892f 0x3de61fd86a70e89)) (q (w 0x5da640cc810c6d 0xbac4a14f7b839e 0x309c54d8d1e85d7 0x38be7178b469287) (w 0x383a789cc951e25 0x178a7bec2db0cda 0x134c55b4f139e26 0x3e060498c729eff))) (q (q (w 0x3e0e3368e0f179d 0x24ba749c2451d25 0x310a7c2c413083e 0x2aec2074f87840a) (w 0x3e2e0c388ba9f13 0x3e364518b951151 0x225a7c7c053114d 0x22641f38f918836)) (q (w 0x1a5435d8039060a 0x1c444228ac70e5e 0x2de42b68f8f0cd2 0x22a42c58f8d1146) (w 0x115434d8d1c860b 0x2de42c988a9172a 0x2b5222ac58b1146 0x22621d7c69b075e))))))) (q (q (q (q (q (q (w 0xbcc20c843b067e 0x2bcc44c443b83f6 0x10ec44b862b15e7 0x1b7c388884f0f9a) (w 0xebc1758c65115e 0x16442b6850503f6 0x14c3348593115a 0x2de434d86bb05e6)) (q (w 0x1154451858b172a 0x2b1c1828946875f 0xbac36f8711108a 0x2a8c5c488af007e) (w 0x14c33483af0b9e 0x228c5bc85910ada 0x225a182c593115a 0xfc41f488990822))) (q (q (w 0xc1618288a8875f 0xbac36e851910ad 0x115620f87aa8877 0x3bfa182c305114d) (w 0x21163188d890a22 0x310c44c8233111d 0x7ec3e6878b1792 0x215e509803e8467)) (q (w 0x30045c4866f05a1 0x18c42b0853b10ae 0xbcc5488af285a3 0x215a548c6bd10af) (w 0x10543d5485783f6 0xe45118713083e 0x1aec34a872f10b6 0x1b7c548866910ae)))) (q (q (q (w 0xfc1758af1115a 0x33bc5c4888d113e 0x173c0fd82d108c2 0x22bc45186310c72) (w 0x34f2168c305114a 0x1b7c20a889908aa 0x22b417585dd03f6 0x3e0242bc893115e)) (q (w 0xe420d889708aa 0x3c9c1148899111e 0x7ec3168857111a 0xb4427a8863060a) (w 0x85c5ee4455915e 0x22543c58f85027a 0x4546d7897110be 0x22342b280391f22))) (q (q (w 0x115428286010a76 0x228c5ca8305115a 0xbac16884f510c6 0xebc725413d915e) (w 0x225a119c5dd0466 0x22644478f811096 0x8cc4468f270452 0x22bc16884f510c6)) (q (w 0x454182863503f6 0x2e441c786dd1786 0x4f46f88c4115e2 0x4f618288a51146) (w 0x308477387951121 0x227c5c4850f0aca 0x228c5ca8305027a 0x4f616884e909de))))) (q (q (q (q (w 0x2e9c5c68e491ac9 0x229c3208d05176e 0x2e5409e85110aca 0xc1445188a505a2) (w 0x3d41c3833a827b 0x144406f85651ea6 0x18c46c484e91d6a 0x228c09e82339dd6)) (q (w 0x7d453142d1860a 0x7d64538cd5168e 0x33545b48d831bb5 0x7d41248039114e) (w 0x341c5518d890756 0x228c09e893b0b66 0x2ac18288a505a2 0x3084079889083eb))) (q (q (w 0x143c6448ee70aca 0x17c43188d8909d2 0xe1e09e83051146 0x229c34c843719e5) (w 0x2a8c6c483ab1276 0xb4445283871a0e 0x7d4182813d1146 0x18c427a8863113e)) (q (w 0x4f44518d071546 0xb441c388a5060a 0xf9c66f80bc827b 0xb4652083c883eb) (w 0x2f8a09ec13d1151 0x224a182c6410c3a 0x353417543878846 0x51e2ea8146875f)))) (q (q (q (w 0x11562e885d31211 0xe1e45083871cc9 0x646412819108b1 0x3d62274cd1305d5) (w 0x1ce41754505864e 0x24ec2f88e988c5b 0x215e20b88ec8e73 0x4f21adc65706b5)) (q (w 0x17c42e346578236 0x1b6e36d82ea911b 0x224635d8be71965 0xbaa449cb950d75) (w 0x105c46c4a419e06 0x416203810494c7 0x320223ec47d05d5 0x378c0f84a9189ea))) (q (q (w 0x2bce094818f1c86 0x311a53cca7905d5 0x19cc4244b8d807e 0x195e32b83b29093) (w 0x32025dbccc305d5 0x13d44978bc9860e 0x3b6c73a81fb131e 0xb6c6ae89889967)) (q (w 0x337e15381769987 0x263a679c42f00e9 0x32746794d139b4a 0x132478d86ba993b) (w 0xd8c03a886517a6 0x3b6c68984f5011a 0x2c521b1ccb31cea 0x202c3c587ef183e)))))) (q (q (q (q (q (w 0x16e2432c129102a 0x342c01c4c1f89b2 0xe1e1c3889899e7 0xbec17f8ed71d05) (w 0x219c103886285f7 0x874105888e85ff 0x2ce461b42ff85fe 0x63c5e648638c82)) (q (w 0x248437c8bbe90cf 0xc8c1c8805a979b 0x13545e8405b8522 0x2f4651981ef09b6) (w 0x310a685c11d0aee 0xbaa3d7c4e50f5e 0x19044234ad595aa 0x293652688f29a27))) (q (q (w 0xbaa28cc51905d5 0xccc175432f865e 0x1bce37982ea8667 0xbaa37cc6f905d5) (w 0x1b5c17546f78dee 0x1b5636a82ea8daf 0xbaa36cc6d905d5 0x1b0438346418c82)) (q (w 0x295652a82ea8e0f 0xbaa13dc6c104f5 0x1b0429246cd8d9a 0x1bbe37782ea8a4b) (w 0xbaa37ac6f505d5 0x145417545118a22 0x147e28f82ea8a2b 0xd0228ec51d05d5)))) (q (q (q (w 0x1bc417543418d82 0xce619c82ea8de3 0x208219bc33705d5 0x1b0432248218d82) (w 0x2e5e3608b968c8b 0xbaa5d4cba905d5 0x311c1754c5998b2 0x31ee63d82ea988f)) (q (w 0x3072490c92105d5 0x1b046004c1d8d82 0x32fe65f82ea9803 0xbaa30dc61b05d5) (w 0x28ac175461f8c3e 0x10ae21582ea9457 0xbaa5d3cba705d5 0x31c41754c919922))) (q (q (w 0x2bc63608af098e3 0x341a5d7cbaf05d5 0x284c1754d078d82 0x129e36084a69427) (w 0x1f4a3b4c76905d5 0x1b045ae47d38d82 0xf4636083d096bb 0x6f2041c08305d5)) (q (w 0x1b043ea41bd8d82 0x31963608c648fab 0xbaa2b3c6c10acd 0xca41754a3d947a) (w 0xe36360838c8653 0xbaa143c28705d5 0x34541754d179a2e 0xace15982ea9a2b))))) (q (q (q (q (w 0xbaa59acb3505d5 0x1b045754be997d2 0x156e360855a95d7 0x1c125f1cbe305d5) (w 0x30c417547058d82 0x34766ba82ea9863 0xbaa69ecd7705d5 0x350c1754cbd997a)) (q (w 0x318e63182ea9a87 0xbaa61bcc3705d5 0x372c1754d4d9b9a 0x35d63608dba9acb) (w 0xbaa6bbc6c11b85 0x34141754d5f9abe 0x36ee3608dd09a0b 0xbaa6e1cde505d5))) (q (q (w 0x2d8c1754d099a12 0x7ce0f982ea96c7 0xbaa6e5cded05d5 0xb841754dcd9bc2) (w 0x27ce4f982ea85c3 0xbaa3ccc79905d5 0x30d41754c7d98fa 0x374670882ea986b)) (q (w 0xbaa1e9c3d305d5 0x38941754ce199c2 0x26e64dc82ea9bb7 0xbaa6f0ce1905d5) (w 0x1b0472c4bbf977e 0x35be3608d6e9bc7 0xbaa6f2cedd05d5 0x1b04771415d82ba)))) (q (q (q (w 0x38463608e769bdb 0xbaa5cec6c11739 0x1b043144e199d8a 0x389676882ea8c53) (w 0xbaa01fc03f05d5 0x3bbc1754e4b9e1e 0x399675282ea9cb3 0xbaa251c4a305d5)) (q (w 0x348c1754d5d9aba 0x1b4e36982ea9a47 0x20325c8c6c11721 0x1b045dc480d8d82) (w 0x397672e82ea9773 0xbaa56dcadb05d5 0x2b4c17542c98592 0x39de3608ee895a7))) (q (q (w 0xbaa384c6c10e11 0xf6c1754d4f9a9e 0xefe1df82ea87b7 0xbaa291c52305d5) (w 0x1b042cf4cad995a 0x24ce49982ea8b3f 0x281a700ce0105d5 0x3d341754a078d82)) (q (w 0x3a667ab82ea9d07 0xbaa752cf5905d5 0x2a941754c2d985a 0x211e42382ea954b) (w 0xbaa507c6c1141d 0x18c1754a7d94fa 0x392672482ea80c7 0xbaa75acf5b05d5)))))))) (q (q (q (q (q (q (q (w 0x3ccc17545a98b52 0x3b463608f629d8b 0xbaa6fecdfd05d5 0x191c1754327864e) (w 0x23de47b82ea8c8f 0xbaa76bcf6f05d5 0x37cc175487990f2 0x184e30982ea9be7)) (q (w 0xbaa70fce1f05d5 0x3f41754edd9ece 0x3b8e7b682ea81fb 0xbaa74dc6c11d35) (w 0x34dc1754ee99ee6 0x1b0636089e49a6f 0xbaa422c84505d5 0x8cc1754215842a))) (q (q (w 0xc1618282ea8467 0xbaa0c8c19105d5 0x328417545058a0a 0x2e365c682ea93cb) (w 0xbaa650ccc305d5 0x2f34175486390c6 0xbae68982ea979b 0x1d2661cce710e5)) (q (w 0xdfc4bb40759d92 0x115c6e38dc099cf 0xe5c77944578a4a 0x214654c88509a27) (w 0x2a663e181b31bb1 0x1a943804dc792ea 0x1c0613a87450e86 0x6d607681b503b5)))) (q (q (q (w 0x3b26464820311d9 0x3bae46c84171295 0x298a73fc44d1cfd 0x126c3e94eef8406) (w 0x17e43e94ef388a6 0x21ba781c4530936 0x14e43e94f0f9e6a 0x17a439847d38b86)) (q (w 0x252a2f4c6df128e 0x3d361078f339982 0x1d6e39882cb0eb5 0x1fd400f8bb30e4d) (w 0x105c46c8203116e 0x2ece0fd83bb087a 0x3a942c58c1109ed 0x146425d8bc508b2))) (q (q (w 0x3baa6e5ce651b96 0x3baa752c2090442 0x84e45b821303fa 0x225475289530c0e) (w 0x3c3e78789529ea7 0x3d5e4ab821b042e 0x255c10181ff1e1d 0x298e7ab894b14c6)) (q (w 0x108c4954f0f9ea6 0x33403d81369ea7 0x21647994f5783f2 0x22dc3038f531e67) (w 0x3cd47994f0f9e1e 0x3cb447e4f3392ae 0x2dc04c809d1992 0x3d4e14b895c816f))))) (q (q (q (q (w 0x3d6e4ab8f59821e 0x4dc3f0829f02d9 0x77c11384090816 0x3d6e05b80cb1eb6) (w 0x7040e28b750455 0x1ec09b81f91992 0x2de4ab80b71eb6 0x5b43a1829f0e3d)) (q (w 0x7040e281370456 0x3347ab807b1992 0x2de05b841701a6 0x2dc050c0a11255) (w 0x33b471987e0816f 0x2dc02080451992 0x2de78781fb1e66 0x2de05b8a63116d))) (q (q (w 0x84e05b82131129 0x8844a9823112b9 0x225478784171296 0x4144a54221816e) (w 0x2364104820712a6 0x2dc44a82130442 0x333a05bc1fb12ae 0x105c082c0b71982)) (q (w 0x254c00f8ed48427 0x414109894b0446 0x3baa082c0b710de 0x41445b81ff042e) (w 0x254a05bc0b710de 0x2572082c8b71dde 0x88631c821389ea 0x18e40ff821310dd)))) (q (q (q (w 0x236445b81fb020a 0x882082c01f082e 0x85c43781fb003e 0x4144a5821b12a6) (w 0x3dec3194105916e 0xc544ae421397a6 0x5b409b88591296 0x21644a5421783f6)) (q (w 0x4340e08d871eae 0x1fc03d8213042e 0x7ec4ab80cd01a6 0x3da442c4217820a) (w 0x42421e88fd1296 0x1ec0fd81cd0382 0x7c0bb421b820a 0x3140fd821b0443))) (q (q (w 0x2f4c71e8d68818b 0x7ec4ab84c7018a 0xffc6c340c5820a 0x216411381368457) (w 0x2854064822b1296 0x7ec4ab817702da 0x32c7118f59020a 0x7ec4ab8217018a)) (q (w 0x27447e40c9820a 0x3d64082409d8132 0xac47e421792ae 0x8c603380f30457) (w 0x31410b8e5302da 0x32408281fb12ae 0x85e0fd8220818b 0x252c110ce2310b1)))))) (q (q (q (q (q (w 0x1c7e08289571b0e 0x35403f82130435 0x31408281fb12ae 0x43438f40c5842e) (w 0x42404e80c5020a 0x31608280c9042e 0x32c06682970631 0x84e07c86d88193)) (q (w 0x85e14f835d0fc1 0x4240e08f6911f9 0x7c0fd813702de 0x34c20e0c10500f6) (w 0x88210dc10f039e 0x1f41d4894b0382 0x706062810512ae 0xa7c0cf822b0195))) (q (q (w 0x3cc1ae87e1081e 0x180458881d703be 0x2dc0fd8957120e 0xb5c2074221820a) (w 0x10740fb8eb70457 0x4dc04c81970196 0x7ec213822110b2 0x70400f8105016e)) (q (w 0x75204cc0c502b6 0x361c3fa80cb0462 0x4140fd83b1076e 0x85c06a41f782b6) (w 0x241c6b48eb71622 0x4dc47e885901e6 0x56c08281fb12ae 0x7040fb894b0132)))) (q (q (q (w 0x26c4954217818a 0x32210bc02b042e 0x33242118eb705ae 0x3346b48859026a) (w 0x252c04c82170196 0x7ec4ab815b03ee 0x2660e080c5020a 0x7044ab8f530199)) (q (w 0x7ec04c816f021e 0x352064c105003e 0x241c6b483c1053e 0x109c064809d10b2) (w 0xd7c0e080c512ae 0x2640b78109021e 0x276082801f03f6 0x252c6c38f5301a9))) (q (q (w 0x5bc1af810f013a 0x255c00f81c10132 0x20204cc10503f6 0x42422c88fd00d2) (w 0x7ec4ab81d5021e 0x1aec4ae4081820a 0x2162040c08105be 0xffc04ec94b0142)) (q (w 0x2043f0810d1d6e 0x151c3854081820a 0x1fbc54a81e30db2 0x9456187151086) (w 0xec42e78565199a 0x77c4a8838f02d6 0x67407c87f5087a 0x252c08480f301f6))))) (q (q (q (q (w 0x19c46c885911fa 0x7ec4b080811992 0x11c08280b712c6 0x2e405d80450082) (w 0x272040c099016a 0x2e44a980811766 0x4144ab8e230132 0x255c71181048103)) (q (w 0x1fc05f863a813b 0x342050c04719de 0x1f8422c82d70986 0x1b6432383650de2) (w 0x314205acc2912ae 0x258466e894711ce 0x354405a855b0e4a 0x1ec2e7883112a2))) (q (q (w 0x4dc0978025044e 0x58c0b081590272 0x216466481f9022a 0xf7c3fa83f51296) (w 0x2dc4b181fb12ae 0x1140208047020a 0x2744a980810132 0x56470a8136816b)) (q (w 0x4140fd8cc903f2 0x2d404080990082 0x2047a688d88103 0x2572040c09d12a6) (w 0x88c4a980999302 0x4144ab8d7f1296 0x5ba040c08110de 0x27603f8bd30436)))) (q (q (q (w 0x21bc102821d1dd5 0x18d431c8cef09e2 0x225408281fb12ae 0x254a05ac01f0102) (w 0x20444a80b51d4a 0x2d611e8e1c8103 0x2f205cc957003e 0x2ee040894b0f56)) (q (w 0x252205fc3df0861 0x2e544ae40c58836 0x255c31a86390c02 0x21ba064c01f0452) (w 0x2f44b141058172 0x2046f883ab071e 0x258c1ef8f12825f 0x1eac05d82f30862))) (q (q (w 0x2044ab812f067e 0x31144a8412f9296 0x1e046218a51022a 0x36244a4812f0f86) (w 0x204360841b1e4e 0x24ac4ad8959003e 0x236405c85a110de 0x255c4ae89810192)) (q (w 0x362409780c4826b 0x256c4ac801f1e4e 0x255c4ae89811256 0x25442428c5e818b) (w 0x31430385f315e2 0x1bb462187810f86 0x260444a8135004a 0x256400f808112ae))))))) (q (q (q (q (q (q (w 0x257405c85a110de 0x1cc2062c0c911b2 0xd6209ac7c5158e 0x17cc01f41378f86) (w 0x35746ed87e08273 0x25644ad892b0a46 0x56e4ae80c5003e 0x29440b1c0b90b41)) (q (w 0x252406488d90102 0x5e440181048383 0x20401285190b8e 0x3142f980c911b2) (w 0x3240b188d8820b 0x7bc04c86ec82c7 0x2544082854f02c6 0x236404089570382))) (q (q (w 0x255c04c41058192 0x4143c087c30176 0x3c9a04cc94902b6 0x2ee0628139003e) (w 0x18044ad892112b1 0x7c671863509fa 0x944ae8981112a 0x2e443785a10176)) (q (w 0x255c3958099047e 0x258406280c911b2 0x7c31a409982b6 0x2ee04c89630c0e) (w 0x1f0c6c4812f12b5 0x310c3c0895d12b2 0x2ec11c801f0dda 0x21bc4a480810a9e)))) (q (q (q (w 0xe8c06488d90172 0x255c04c89630c0e 0xbcc789895c8177 0x1f0c218833f07be) (w 0x2544528878112b6 0x7c3d586311b96 0x2e42d089490102 0xe8c4a580c911b2)) (q (w 0x2644b180c50c0e 0x2ec012895702b6 0x2e411c8ef68173 0x258c30380bb004a) (w 0x13143a240998132 0x46205cc3fd123e 0x1b404c40bb8836 0x27142eb88c880db))) (q (q (w 0x41617e80388193 0x9cc56086a717ce 0x56e16b8af6825f 0x58e353812f0e8a) (w 0x275450185751855 0x19a410c8e65004a 0x137c14b8b9519f6 0x2b545f38c3d0d6e)) (q (w 0xb5c16986dd02c6 0x1d144a283dd080a 0x31c4139836b025e 0x2b8c35f41638d4e) (w 0x17e416b83830cee 0x58c74186ef1abe 0x172a0b1c6a704e6 0x2d0c4fa41c182f2))))) (q (q (q (q (w 0x1d1455d82d30c8a 0x4be09781630d4e 0x58c097815b1ae9 0x1ce42118eda83c7) (w 0x3a0460e41f783f6 0x2e741398ac107ba 0x35d416b86a717ce 0x2e2a0fcc163025e)) (q (w 0x9458a81730f56 0x2240118cf9157a 0xbc466d85610892 0x9c41e081f70846) (w 0xf7c6f1826b06d6 0x3a6c61e840b07f6 0xb4c346865b0cb2 0x14f42a586dd0d6e))) (q (q (w 0x38bc5f38b9d08b2 0x9cc0fc81e30d4e 0x58c0978d7505ae 0xfec6dd40238072) (w 0xbc401c412f84e2 0x1a9c082889082c7 0x7de766836283c7 0x78e0f1840b080a)) (q (w 0x7e6353830b1121 0x9ac6be82fd1bd5 0x86e5918d0c842f 0x7e210ec10516b5) (w 0x2ec446d41f9880a 0x22e44b5896d12d2 0x5ca110c36b004a 0x34ac46d4173957e)))) (q (q (q (w 0xf9418e42279bde 0x26344ba818711aa 0x1c5a114c9c51192 0x212c4b942318cd2) (w 0xe4c1cb8500853f 0x20dc3e188d50722 0xf945aa87b91472 0x231c4c5891313be)) (q (w 0x78c15f872b1d2e 0xc8c01181f9043a 0x3e2c4c1429f853e 0x1d142778b0e85bf) (w 0x1ed455d827b1e12 0x1a9c13982170cda 0x3cdc312896c842f 0x1c4c36e873f0b9e))) (q (q (w 0x1f1c3e58a231022 0x25ec6c289650862 0x26f2185c6b70cd2 0x20445aa86251e7a) (w 0xc663e187cb1472 0x22ec31281870679 0xc642188e291306 0xe5c0c389ca8633)) (q (w 0x1d845aa82df1282 0xc645658625102a 0xc2c2e78f3706d6 0xf7c16b8c3d09be) (w 0x87410b812f1aea 0x78c0fc829f0046 0xc661b582730d4e 0x1c4a19ecc770e25)))))) (q (q (q (q (w 0x37a44018d251986 0x1ef43dc875f1446 0x108c2248eab16aa 0x1adc3348bed0072) (w 0xb5c61e84df0616 0x85c0978d7507be 0x7e414f8023043a 0xdac13986a703c6)) (q (w 0xcfe18c83dd0dba 0x3c143dc863d13b1 0x1124755832116aa 0xc2c19180390846) (w 0xf7c16b8c3d09be 0x78c0fc812f1aea 0x85c2b386a704e6 0xdac011821d053e))) (q (q (w 0xcfc18c83dd0dba 0x85e1cb833c825f 0x7e40f18a03131a 0xb4c56a86b70cd2) (w 0x4bc3538af71122 0x1a9c61e8d5e853f 0x3a64546833a8617 0x3f43078643042a)) (q (w 0x1bbc1858a150986 0xdac14f8d7d1d06 0x8c353827304e2 0x4141e1812f043a) (w 0xb5c642821681fb 0x1a9c7bc874512f6 0x85c501421583c6 0x183c26186b50cd2)))) (q (q (q (w 0x25d41fd87410a8e 0x8740f180230d4e 0x56a14fc0fd042a 0x1bd429d8103177e) (w 0x85414f8aad0c1e 0x3f4097821d0046 0x183c556898c82b7 0xfec3a287410a8e)) (q (w 0x8c353815b12ca 0x56e07e81f9043a 0x85655d83fb12e5 0x1a9c07e815b1abe) (w 0x137c54440fd825e 0x8546c286bb0862 0xfec353896512da 0x38dc16f415b85ae))) (q (q (w 0x280c3b08a23078e 0x56c3128815101e 0x137c0f181f90b9e 0x19a429d86d90636) (w 0x945328ad50d6e 0x130c3078af7007e 0xec16b821d0d76 0x1b7401186a70e7e)) (q (w 0x27541b5812f01fa 0xb5c5328af715aa 0x3f436e803b0d4e 0xe3c4f94215825e) (w 0xc2c3e18a151c52 0x9cc4de88c30946 0x1a9c39f85cf02b6 0x14fc03b07f6)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(15,14564114486),(17,1139543211574140983),(18,14362787926),(19,72846304000435343800713398),(22,127008760782983),(24,616566985314505793359047762065),(28,174),(29,1139544862318100653),(30,309514329630174497402702397472),(31,121510666362994),(33,65289410570967669760229511),(36,76472860120860096462061721),(40,9187564041576979857568),(41,1085496718383653069),(45,6368961371981203987926392372650033),(46,1139543212648267893),(47,36558191914900458220800452084559372427),(48,4462669911486872350414054800654482),(49,8670956121169920614514),(54,123707273224246),(58,1026944424796692625),(59,1589806406616678432),(64,12214255649),(65,9003029041347177382002),(70,864778000343957537),(71,7890565457472423925014783756255249),(72,8892371075658583056529),(76,1013412182954844214),(78,4624946511013085029141205778276488),(80,564568665895151981096003018889),(81,86871284777103),(82,126458670014677),(83,9150670557827942441133),(86,5132046387855317505098096957554844),(87,5679292590952196048860084468629521),(89,37783211921949166198521888),(90,1026944424595398801),(91,139100435169313),(92,76472860116363095112392857),(93,8560329705972519321768),(94,11806479192865622130720),(95,1441255788969918496),(96,117570471175457090184601610),(98,1013409982253522998),(99,539779337260333621221463228444),(100,1053962170041901149),(108,2535548817783202240660741470543901),(109,5030619471559233034823523358998559),(111,139102986346675),(114,282270278373146871828672757766),(115,2028471242300489109506482273075206),(116,916177787583101432530488442964),(118,8117414157133615882380),(126,76473450430170255375958071),(127,64987511238522682488291475),(128,9335137963375833579550),(129,1139544862318485692),(130,16174686381),(136,4462655047742850250367179798225035),(137,534854175943384603354314457224),(139,4888625262593950509262858871750796),(140,8560329705972183711912),(149,75264192600716640590979254),(150,118477903405421912725274630),(151,1139543208486658103),(152,139103657795805),(154,1445724207648178236),(155,1855580357618270240),(156,1013431426622922866),(158,123709487775768),(160,1080982120351064202),(161,1013428676904624273),(162,390660774542806199975480254115423709274138),(163,309514329630111447007919161370),(164,6715326496793754263686),(167,9335137998015349522633),(170,8670987648019666911370),(173,344405802861097922937126461705761805778976),(174,1017933924591100018),(177,96768433111182),(185,576945347090337350419834077318),(193,1121528814205796553),(200,75264044954694361174982770),(201,1825580289944514897476308764278790),(211,5050916748228279694518374927663136),(216,5111711971772808855189187672096916),(217,3383607),(218,4462669911486872350414054800588938),(220,123324084749819053097779250),(222,76473450479734596463829107),(224,990912328101421083),(227,1139544862318362829),(228,62871116281940435107168392),(229,1121523315976626377),(232,76473708761182573486997692),(241,139104395567137),(242,127008761258150),(249,76473745632148873740353650),(250,7708108006276379231926934898696224),(251,12886179873),(252,139104395731117),(264,711654513233231905),(265,1098993768202395762),(266,76473708761176522346692663),(267,36574286156377732552253472),(268,1008911880117420065),(269,1085497268072366281),(270,139104395567261),(271,9298023790048297885727),(272,4543799557759496850596632258363447),(274,571983915489858026226276548746),(275,767579045237236939775961128998),(276,4746623647146921537925900705128480),(277,9298023808194401697969),(278,1040450275608436886),(280,1693481561116835896),(281,76473450448213247899918450),(288,869298093518168209),(294,10884029392041627942946),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,544759813944144032382082695302),(311,1139534415615213601),(315,2900067),(317,15705333875),(320,76473598076213430681436333),(323,990912325082046578),(324,819750800968704134),(329,239478555724302879372056982676053456799775627191435274),(331,1085492868750647441),(335,189339823433545786234350793977310005886891702945808416),(341,9335174030110903435433),(343,163830185680906),(345,9187577556224219463794),(347,1062978718233223343),(350,837765199746654346),(355,8892357587952935330001),(356,9335174030110500823154),(358,1414190210337841178),(360,6368924221690545833405924639981578),(364,56826044448500371395133588),(365,1121528813870252205),(368,1139547609687883890),(369,7859263322892843270280),(373,1121525515335147634),(380,30225064172449968842620944),(381,475423383278404302773246763041),(383,711652313672458273),(386,596758131850878355145332801650),(392,139104932995265),(398,11843327642267988451354),(400,1053965472738156575),(403,8671010171516301705330),(404,124259378307186),(405,11289920813158069854226),(406,11289920815357093109778),(407,100617462112370),(408,972895730301067431),(409,99517816004722),(410,8892398125847945208020),(411,100617327632498),(412,102816350888050),(416,837769598262722675),(418,282280554205729115229634494482),(421,9150593972440189042721),(422,76473450448206100000374941),(423,792729752825061391),(424,7870367244415686452791706793541649),(429,134702188298408),(431,7969808679346279465096),(433,105563720744993),(440,132505983983792),(445,9150422813659485626426),(447,1080969474154668091),(448,5050916748228279694518374927654944),(449,76473745632148873740386504),(451,1008911879848075288),(454,75264044999738604926877811),(461,13651694059682269716535),(466,65288746582760457151651976),(467,2398346975798534291481),(470,27506087995559712257204238),(471,1058472919313989746),(473,963853886832238615),(476,1008905284121591904),(479,41875732783973988881666786822137716850),(488,981902930294153331),(489,9335174026812368273522),(490,9335115471767922434203),(491,542278793642921171429886263318),(493,9039895508444775866482),(494,139104597278893),(502,13873572905823675023432),(507,96723216208178772049264672),(508,19647221500728248306376718),(528,4219246330294658346999938901188744),(533,76171477279255118063452274),(534,117570471193471488694116358),(535,1013431425616298014),(540,12617964804669589348383),(541,777492843671939859775008243771),(547,1135043461982617789),(549,14794739153262386675778),(552,118210990121095),(554,117269494288334069109948482),(555,36225742939086399965909053313461141619),(558,436896997509955606),(566,1585333595798208585),(574,8707921675711766282354),(583,564567458592767445992035500180),(587,9187564041576979849376),(588,247615514018863101733507317766),(593,1022612221130992629449635618845),(595,70730278001254219290083443),(601,7707625169459994638185018889404482),(602,9187505493131415257245),(607,1067474072664383642),(616,3579082731495297900570),(627,309521584070535900715809177632),(628,1017933926738837618),(629,68917073721255861844885649),(639,1040450275608019079),(640,61479310120983581664321861974965420066),(642,581901642342917683977958031474),(644,7505328435577908255056601729613842),(645,282280555275775397087943393298),(646,846853145309220564801958363154),(648,118211795902578),(649,118211795427475),(650,120410819158130),(652,120410953375858),(654,118211661160562),(655,120410684416114),(657,9187564043226246914162),(658,981901281160478835),(660,1950141653927059482),(665,1085497268072161446),(666,16617236399593237087901235419493253126),(673,1135043461982658740),(674,8195009592078595277545054084071458),(686,73752592532275843088703636),(696,122408203798455938494070850),(708,3894655970672827581642032573849633),(718,9335151504965135564988),(719,76473229087284363451900019),(720,819734300642762767),(721,9335174022963675136160),(722,76473745614134474224230584),(724,1139527816330846322),(725,9150593986187843231944),(726,75264635291046463315312792),(727,74961702814824861019668632),(728,76171514199766513923891408),(730,8043618172539943247899),(731,1932094823784398874),(735,121510397894811),(742,55616380669045303061651592),(748,37782289539703984942719001),(753,1139543212648169648),(754,542278794823679445675146977338),(756,4237311749011185027091816076414821594164592668),(757,9335137998014275797193),(776,8892168412026620747834),(777,986407080079573106),(778,1013428127618302105),(781,1139534964968824946),(782,1085496717980950733),(783,8892389116448459006066),(788,76472970819352134455795827),(789,11806479192865622065184),(790,1032479775902164654429017956383),(791,8892375604000712237256),(799,297140974714950986839901093940),(800,129208120270962),(802,15436898419),(811,1013393482733314071),(821,197919140020264),(829,1085481872895901865),(830,7564079388915934544008),(831,9150670557827942711496),(832,1117024664621220008),(840,12617969311018801094687),(841,1058470170803470504),(843,200118431744044),(849,1058458625931321514),(852,72845455256526777952116878),(853,9298244509318241820880),(854,1135039063399170220),(857,1139547610761887925),(864,69823878811473873017741427),(870,134705409843314),(871,1085491220019675281),(872,859166961513258265664530341919),(873,9187537010630480781426),(874,134155586912370),(875,134155586650226),(876,134154512908402),(877,124258908258418),(880,13872496542212319518776),(882,37781108803955435071840278),(883,29319845686869884500394006),(884,13724918087124272185396),(885,2515308503280075497729613917339700),(886,963870386419859479),(887,139104933027954),(888,136905641074802),(889,136905640812658),(890,139104664330354),(891,139104664068210),(892,134704470073458),(896,9335137989766931775669),(897,9298244509318174744777),(898,9150688572223633391731),(899,1117027411990839411),(900,1135041810433212531),(901,1135043461982617780),(903,123314123386405015691821122),(910,711654509138894875),(916,1031448022679232632),(918,849264650346164774728439889952),(924,9335137994166656262304),(925,111611974123661),(932,129206173704365),(933,14351864145614343323654),(934,130306826453197),(935,14499438098204019736582),(936,14647012050793696149510),(937,14315123789751604543522),(938,2312442300355490579888528234397714),(939,14942159955973048975366),(940,15089733908562725388294),(941,67964488909673283996701188193312374818),(942,3449143),(943,3514655),(944,3547451),(945,8633792379110902849670),(947,3481873),(948,76473745596115128784969842),(950,12654903332112488210463),(952,8264983604474263158880),(954,3449113),(955,3514649),(956,3547417),(957,188022327369750),(958,3416349),(959,14362820694),(960,3383583),(964,1121530462063755417),(965,3547423),(966,14499591230488700059682),(967,4021732510230617849890),(968,1139543212648243401),(969,139104060121269),(970,120960977133715),(971,990912324880752787),(972,9335110974215340597362),(976,9335137998015349260457),(977,75264524628593670587252920),(978,3186995),(980,1085497268072161425),(981,1116998272919207993),(983,3579082699059637698577),(985,3547447),(986,1121528814205984976),(987,3416379),(991,27808651527886044909617183),(992,711649014735487006),(998,3547457),(999,1121523314097250473),(1000,71636972158769917806723212),(1001,8117553800061971415155),(1002,8670983144970533838963),(1003,1085494517279621265),(1004,14942313105852063088706),(1005,15052993570294320398402),(1006,126455918198952),(1007,3383631),(1008,819754099772031030),(1009,3481935),(1010,65289410557456870878118033),(1011,3187027),(1013,837768498281513018),(1015,3383639),(1017,3449175),(1019,3514711),(1021,131951194357894),(1022,8412701700842472407194),(1023,1292583126337929242),(1024,37783396492986989851140125),(1025,1288047087694594065),(1026,16107708446),(1027,1121523315238314134),(1028,702641815480746012),(1030,75264524642086874934255731),(1032,3514721),(1033,1116991675178483832),(1035,128652659474566),(1038,8412728729038447386839),(1040,1062974317032202355),(1042,1121521666105204940),(1043,114852565094406981989965883),(1044,57128423418805974448898184),(1046,1040455773166362759),(1047,436897544447148049),(1048,1026942225773822109),(1049,13688047119174080364604),(1050,3416435),(1051,3449203),(1055,66497856869815823421882521),(1056,1288065229636452369),(1058,596756620582909862167413710962),(1059,1121525514999603314),(1060,1121523315372531878),(1061,187),(1064,37782326473739374294351901),(1065,8892357587952868163744),(1067,15705055262),(1072,1135043461982617785),(1073,4888642616122284800380874824155250),(1074,13023797680638599102495),(1075,94905288935630121780789279),(1077,1139531664017686696),(1078,53199119357155448965939336),(1083,626470506366937860168507170961),(1084,1139547609688113266),(1087,72846082531392026856136735),(1091,1080982672120619165),(1094,1139534415481421978),(1097,8892393618399490113712),(1102,1139543212648169641),(1109,76473229073770815925461207),(1113,9335137998015014084826),(1114,1139539913509396685),(1126,2398324453952106733582),(1130,11806208973589243494429),(1131,9335065932722649694272),(1136,14362001441),(1144,10552573517243143675930),(1147,616563963442885808728456102002),(1148,837771247731761298),(1150,819735405792378934),(1152,837749804301860922),(1154,864771402066083904),(1155,9187505493128194007185),(1156,14315123807345938333762),(1158,981883686357368922),(1160,1008886590141939808),(1162,75264524628598619060306077),(1164,69521647356570215791648968),(1166,1044962122311000233),(1167,1139534414742790297),(1168,623996741871657937073956601970),(1170,1139544860908806325),(1172,1135006073687965820),(1174,8670987639222433071242),(1177,9187464955233519591538),(1178,69823878784448976383066262),(1180,76171514199765411257778348),(1181,9335137994166656237728),(1182,1139534415615557660),(1183,8412701696994047139994),(1184,9150404801458388541468),(1185,37781108803955435071840270),(1186,1139543211641249949),(1187,14020088512500852293692),(1191,11806461178465904492561),(1199,2398324455051618361358),(1208,37783396492986988307603485),(1212,56826413324833400894414988),(1216,1085492869622636697),(1220,75264524642111064458494120),(1224,1139539913509404845),(1236,8043744286519219970071),(1237,9298276025712023183453),(1238,10551929453568162258961),(1239,11806208971389213605905),(1241,26296202859679909463449626),(1243,62871263855890825760309384),(1244,10604134430),(1245,9298167937122211668057),(1252,26297162157928485549760526),(1266,1139540460714762354),(1269,136128400686889749762659555718424179056646),(1271,1040455773099180166),(1273,1139547609419415666),(1276,1008911880251703329),(1280,1080987070233772121),(1283,1103501769634365555),(1286,9298167939323516395550),(1287,777502511240898437642916806682),(1289,986407080079966322),(1290,125359158403281),(1291,2629919),(1292,27808651527870649867649046),(1293,1117024664016846937),(1294,10551947470165694996502),(1295,1589806406348177440),(1296,1292568830941724704),(1297,3449209),(1298,3088705),(1299,1031447472856350753),(1300,9298240006267967611082),(1301,1058473471284658290),(1302,1026940026482163865),(1303,3088737),(1304,36574286124865180886564896),(1305,86744006622064543264923670),(1306,2892063),(1307,36574286156372784414244886),(1308,3383611),(1309,37783212025555599678210098),(1310,614090803705735665615608791154),(1311,1026940026280878283),(1312,70730573176183745253277810),(1313,309521584070553912365539541018),(1314,1080983767806124125),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,8782716688776668839248514517295126),(1318,9150296712870456139806),(1319,1040450275608043655),(1320,10551947470165694996494),(1321,1008911880251637793),(1322,842271545871089778),(1323,1080987620124303517),(1324,11437526296992653131814),(1325,11806479192865622130736),(1326,134704738697353),(1327,131956428898385),(1328,10551974489564368805902),(1331,2629947),(1332,309514328670813196232205615135),(1333,8154325639884241059904),(1334,1139543212648366288),(1335,9187564043226314383574),(1336,1121521666105114777),(1337,8412728728488691105946),(1338,1044962122311065775),(1339,1121523864993988761),(1340,1139547609016713330),(1341,1139543212648317130),(1342,1139547609419292786),(1343,1121530463808848073),(1344,36574286124867380446691360),(1345,131955691233424),(1346,65289669010057027776749704),(1347,2892097),(1348,1445708812874547232),(1349,12765664863547799822362),(1350,119860459298963),(1351,8412584594056007590023),(1352,1085491217066885265),(1353,8264852999535111446559),(1354,3383643),(1355,29319845736440270149648410),(1356,11843327641718031310870),(1357,2580767),(1358,12802603403636021887036),(1359,1134987379708313724),(1360,72538648572195291275821096),(1361,1139536065151606984),(1362,1139531664151781490),(1363,1139547609620979900),(1364,708168201471382084932696539167),(1365,2629943),(1366,1085496717645291693),(1367,2810167),(1368,16926990787607296603275286),(1369,309512515282083774287235506198),(1370,2810143),(1371,26599578080272879938953242),(1372,3088727),(1373,1121528813870096557),(1376,1139536064883155144),(1377,9150593984536427307062),(1378,120960977551507),(1379,3416445),(1380,75263602133733207933354120),(1381,9150593972441799458873),(1382,16980418748),(1383,1035946675981140168),(1384,34758831188952601950732314),(1385,76473745654662473360932978),(1386,1062978720179241074),(1387,3416411),(1388,284754017687192385712879280150),(1389,1139547610493419634),(1390,1080992018707652811),(1391,1139543210634641553),(1392,1085494517078286505),(1393,76473745668182069678473425),(1394,121508719665298),(1395,7932964726946336424000),(1396,1135009371148263485),(1397,9298280537015010918515),(1398,1135035759427330109),(1399,19647110820264355939139598),(1400,623997044324473769616368926835),(1401,284755831075917288663582760974),(1402,132505111175335),(1403,9335169526511208628397),(1404,1035930179481075739),(1405,792356585627693820366824071199),(1406,132505715417264),(1407,9298280541962477576307),(1408,554655172533157426116802183201),(1409,1135030266030686301),(1410,72846304000435343800713352),(1411,129206173802669),(1412,284755830743754298146871984154),(1413,3383667),(1414,1445719259778662450),(1416,1116998273120780461),(1417,7084382987553988771984),(1418,10551929453568162258958),(1419,1139539913106604205),(1420,12618009843414642122777),(1421,2332704912893443004169322554933270),(1422,3039543),(1423,1135037413930401964),(1424,3121463),(1426,66499000698567076326113426),(1427,104576695600647841765384221),(1428,13872496542762679066649),(1429,9298275992726473170974),(1430,8043645194137707954209),(1431,455612715245090992391564951686),(1432,1117021363333701687),(1433,19647258443765338347929626),(1434,76171182131349938308202610),(1435,6863008486290155315225),(1436,72846451650959024357851345),(1437,9298167906338033598497),(1438,129207784136843),(1439,8892393616199057277072),(1440,8043645190834743615543),(1441,1139543212648317098),(1442,4021768552223655608364),(1443,1139544862318485724),(1444,7084369466306188484638),(1445,13651108582383788974135),(1446,851278747542053002),(1447,3579078226246335963158),(1448,75264118800228997047910600),(1449,139104060407989),(1450,11585073225236054728730),(1451,1085497268072218825),(1452,129207784546474),(1454,1135044009322422387),(1455,76170407025783484955279484),(1456,106114953126033),(1457,986406527370879090),(1458,75264524660127665212891353),(1459,7084252354570109820987),(1460,1139539913106366621),(1461,1860034480363323414),(1462,70125667395848190443806784),(1463,118211594494102),(1464,120410617782426),(1465,1049462423001170121),(1467,12987070831177367224352),(1468,1026944424662982860),(1469,7084401006900703273116),(1470,1139534414742806685),(1471,564568668109027016408521334934),(1472,1121521666642092236),(1473,9298262518218454827164),(1474,1026942225236975816),(1475,1121520016703463627),(1476,1026944424931451080),(1478,9335174027361251942514),(1479,299616249518986732075724759071),(1480,76171514199764863649734771),(1481,72846193360509895997751472),(1482,1085492869623087313),(1483,9298280537014675341427),(1484,123709555318944),(1485,123709823721632),(1486,9335169526510470668403),(1487,517249969341432039186687935647780430217282),(1488,119311374540934),(1489,29319845722916825407553568),(1490,8412683683694915035271),(1491,124259646742642),(1492,1017933926604423282),(1493,1139544861244612796),(1494,136905573990569),(1495,1062978720179503218),(1496,29319808829440772280672285),(1498,10551929440923711389721),(1499,1035946121862733938),(1500,9335169526510873321587),(1501,309504657042854804172140847118),(1502,127007620407462),(1503,1099007517198532722),(1504,1292566082363932698),(1505,1121520016703504534),(1506,1053963273782313164),(1507,16926990841650492131688462),(1508,8892344067805116891281),(1509,36574286084320138514333728),(1510,623996741871657937073822146674),(1511,1121528813870252208),(1512,29319698144460634224582678),(1513,1026944424662892697),(1514,132505110650929),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,1049465171511795922),(1518,10551803340134145040406),(1519,68916704768357243251392650),(1520,1117024664017354841),(1521,71032915325061544241889394),(1522,12765709902292852490266),(1523,132506990485680),(1524,559615093345517799776568885302),(1525,66496823744058005491163275),(1526,1085497267669303441),(1527,284752808613717738307371589654),(1528,16926990841650492131721238),(1529,26599578134303431016497166),(1530,10551929453568162258970),(1531,1085494518957400233),(1532,1585333595798052896),(1533,810742502202261534),(1534,1044962121573015718),(1535,1008893188151312417),(1536,8043753311868605218931),(1537,1026919682631098536),(1538,37782916774043986778521632),(1539,4464634531228745654297),(1540,75264192533143952200892568),(1541,1139547609419391129),(1542,9187577559523492823249),(1543,76473450479742294387597524),(1544,9335137998015148269772),(1545,626464157735231702525732356240),(1546,123708548259985),(1547,130307229155533),(1548,1121520017039089872),(1549,37782916774041237999468570),(1550,9335169523761758765171),(1551,1558296054712188943),(1552,118761685926023),(1553,1121528812863619241),(1554,1117015867454570701),(1555,11585118260681968443421),(1556,851282596369686674),(1557,36574286156395326617550880),(1558,75264303281175584350568562),(1559,1670883296013762582),(1560,9187577556224555032690),(1561,1121523315976364201),(1562,1121520564311597170),(1563,8671014676764995158130),(1564,9187564043226314358984),(1565,11584848044704326213661),(1566,1139543210836074669),(1567,123709823778905),(1568,1121530463808970968),(1569,1288047087694561297),(1571,1139547610761887858),(1572,1121523315305160857),(1573,9187514500331140169928),(1574,534855084408654759800486330503),(1575,1085495067505336465),(1576,12618090910408166268950),(1577,11806208973589243486237),(1578,1711502556964552764),(1579,8892357563211104788625),(1580,9298276030116244635762),(1581,846816880043695580120248672326),(1582,309521584070535900715876286496),(1584,1139544861915750605),(1585,9298276030114096889970),(1586,626472621950215185175605215347),(1587,1121530461929537689),(1588,3514715),(1589,1058466323049701515),(1590,11437373169657520209951),(1591,9335174030110903509197),(1592,1139540462795399282),(1593,309512515282083774287235506190),(1594,1062978719844090060),(1596,1139547609419415733),(1597,1139540463198052466),(1598,1139534962821079154),(1599,1139536064882999453),(1600,1085491219214500000),(1601,123709354016928),(1603,284753715345052483775252078609),(1604,1139531116678127770),(1605,12618550336945597931607),(1606,626472622171585122908642083016),(1607,16926990841650492131713038),(1608,124259109585010),(1609,846853145309220565352855535686),(1610,1139543212648112304),(1611,9298244509318241714380),(1612,8296213655892576140887563882840074),(1613,20771215915288153484462613428554760226),(1614,596756016009026822345701072926),(1615,12987052816778924843040),(1616,616566985868173859837609050226),(1617,554660008826812758685718421535),(1618,9187523509180333392056),(1619,8412728725735952588945),(1620,596758433233301074223644999712),(1621,1013430876934611147),(1622,1032495794575179479080858001434),(1623,1585320401255899168),(1624,120960977616923),(1625,864778000343236641),(1626,9298140884736309698590),(1627,2332704912893443004169322554933273),(1628,708156714351824009264122552334),(1629,12765709898993713274909),(1630,1058472920589344882),(1631,9187564043226247241842),(1634,116009685147786),(1635,1008893188419747873),(1637,1013428126947156118),(1640,118211594018951),(1641,284744042757759830836367278102),(1642,1139543212648267957),(1643,1139544860908806301),(1644,12654858277971051143182),(1645,9335079442422691332250),(1647,70427898747188300177637512),(1648,1058472919582457970),(1650,123615100291544634567647238),(1651,1080969476168712253),(1652,1058466873409249419),(1653,11806479223652350337056),(1655,1026944424931295389),(1656,1062978719373934731),(1657,136905372598441),(1658,3874140543242767532066),(1659,5050894460773731803735194545209366),(1660,837756402579759239),(1661,1008921229120831632),(1662,1121528813870399654),(1663,4612203985716957085783),(1664,98416425255046),(1665,1666456664415027250),(1666,1017931727581429874),(1667,8523377665534265466995),(1668,8338874179505261527154),(1669,3579060199203509887001),(1671,1085494518957662409),(1672,1035946125889290374),(1673,309521584070553915114050027549),(1674,1017933926738862194),(1675,68312389450507019835555954),(1676,8523413684433464967302),(1677,11806208973588706598929),(1678,1017937225139748978),(1679,10551803340134145040398),(1680,1040450824424702118),(1681,571997215002210520882378014834),(1682,1116971880478400527),(1683,544759813427198308464242081834),(1684,916113412467674390415538610231),(1685,11437499272096421175334),(1686,128107534688406),(1687,9335137998015349203089),(1689,1058469622188712090),(1690,1080966175754780699),(1691,986406525491798130),(1692,1085496717980573866),(1693,1058472916629209118),(1694,124257230561394),(1695,26296202859679909463449614),(1696,864790096045736000),(1697,9298276030114432434290),(1698,9335174021314004639897),(1699,9298244509318241452204),(1700,9187564045425672847533),(1701,7674638256168789745799),(1702,986407080079450226),(1703,1058473471284396146),(1704,995415378779332754),(1705,1139539913509036205),(1706,123159598211216),(1707,8892375604000980631728),(1708,1139543212648366256),(1709,1121528813870227632),(1710,9187564043225642999922),(1711,1139547610761625714),(1712,435806883542358030672054009992),(1713,26297162157915291007500302),(1714,1099002568590942322),(1715,6457072074813548388382),(1716,1026944424327389329),(1717,130307766091985),(1718,34760233285634986286137366),(1719,8670987648570161209459),(1720,1085496717980590253),(1721,990912328102027403),(1722,9335169526508390031475),(1723,1135039055613829235),(1724,1139539913106628796),(1725,36574286124867380379582496),(1726,1121528814205984944),(1728,1139547609419653289),(1729,9335137998015349252265),(1730,9150449853955188408377),(1731,7121262966551994310710),(1732,8892357587952868196564),(1733,1121523315976298665),(1734,8412728727934975844506),(1735,5030631863957386563715866889134251),(1736,8043744303020015943879),(1737,129206643695786),(1738,8412728725739174199456),(1739,65288783476248604570755208),(1740,1080983767805583387),(1741,120406858768467),(1742,1008925627905581208),(1743,1134986279256858705),(1744,702640713217220636),(1745,5132046385739734056614862401945740),(1746,1080950782457028641),(1747,16175112368),(1748,9150666051479267508390),(1749,8707921672960638042284),(1750,136904768463029),(1751,114852565094406981922807837),(1752,9298240006267967209642),(1753,76473561092630749182853276),(1754,8043618171432042995739),(1755,8117553797862142460051),(1756,8892389116999019921579),(1758,8412728729038313152669),(1759,124806650757288),(1760,1026919682631073959),(1761,1139547610493157490),(1762,9150566931049000927325),(1763,97024930938033243708383254),(1764,9150404784419448447030),(1766,8412701704137785655410),(1767,1085494517279613073),(1768,8338910223695174844530),(1769,8412710711340798935190),(1770,12987485177736650776608),(1771,127004197142558),(1772,11437499272096421175318),(1773,9187537021625127215218),(1774,128654941454504),(1775,206716307021912),(1776,16107987058),(1778,1017931725567844466),(1779,72846451646456524242100439),(1782,76171514195249168588603507),(1783,11437373169657520111647),(1784,1121528813870317752),(1785,8338896712343852466290),(1786,4543735176413940246811616043212814),(1787,11585897383967863488556),(1788,41875225666782005104206695762565955729),(1789,197919140159528),(1790,1058472916428152946),(1791,56221766037669437796352171),(1792,1139531116543623282),(1793,222108664299564),(1794,122408351372412926619615298),(1795,15827824379233628250182),(1796,123315045737123898500644930),(1797,1058470171944280203),(1798,161631497936902),(1799,1044962122311319761),(1800,626472622171607639805522198643),(1801,161630893957143),(1803,1085496717511073962),(1804,74962293205176722878677106),(1805,1121530463808970936),(1807,968391028141899890),(1808,792352958149339777467081490464),(1809,1026944420635943057),(1810,124255217016946),(1811,626465367804920604102992543777),(1813,66498483964537087903039633),(1814,66196547657538609962229900),(1815,626471413245788026278073835696),(1816,55617266144289887205113992),(1818,1031429878388105249),(1820,8154420235271450837128),(1821,74960116241692341310070841),(1823,810742502202245148),(1824,131953476337832),(1825,111829881506892948957519927),(1826,71333560125763489681875089),(1827,1135035763588341853),(1828,1017931725836279922),(1829,68312278770055771986509938),(1830,616566986052654815771297906832),(1831,9187500967539676381337),(1832,864778000343506977),(1833,37887237359087562859652910133361606792),(1834,1026919682966642856),(1835,8892389114799929794740),(1836,1053963273782337650),(1837,10551974491763392094230),(1838,68916815462319288170643570),(1839,1080950782457741345),(1840,37887480728195765903539943364824760456),(1841,534852967607865303783185719431),(1842,990912328974811250),(1843,711654513232846881),(1844,12765664862997775466522),(1845,9298275989428407902297),(1846,36574249186331140179812377),(1847,8043618172539877081231),(1848,1035951069798801495),(1849,869295894763380881),(1850,864778000343892001),(1851,626470506330030859575153139827),(1852,284753715345052498618726211606),(1853,9298140900131283918875),(1854,1139547609688113333),(1855,1117015867454496920),(1857,1139547609687761010),(1858,1080981568514433113),(1859,7896044216647773003834),(1860,11585046203638290464813),(1861,8043618171438351753274),(1862,9150593984536695742522),(1863,9297870667660967288857),(1864,3579082731495297900573),(1865,8412728721890614976665),(1866,8892357587952800628889),(1869,626472622171607640907248771187),(1870,126453501124623),(1871,1035947769452044381),(1872,1134993977180651535),(1873,287236849089221411937397956634),(1875,75264635367615354703216865),(1876,1450155),(1877,981871590654828571),(1878,9298240006262598221958),(1879,864778000075071521),(1880,1080966172868272179),(1881,68915413320603656676008073),(1882,9187537018878160076914),(1883,56825306493165181198278796),(1884,1139531116342124698),(1885,1035933478015475745),(1886,58034269170230913495998497),(1887,1139534415279661201),(1888,9335169515515353694236),(1889,183),(1890,626472923923384140555722621042),(1891,121510666264714),(1892,1053929184693067809),(1893,19647258394216945615552526),(1894,159),(1895,7084401006901038776476),(1896,623997044324473769616368795763),(1897,12885426230),(1898,1139534415279677597),(1899,616566985831280376638462369906),(1900,9187577559522083528914),(1901,1008911880251736097),(1902,8265127751551800180850),(1903,1053963273782313099),(1904,65289853522512868277403784),(1905,1121522765482598514),(1906,1540340479806816278),(1907,990912328639283339),(1908,616564568016476080483823935602),(1910,123709555343393),(1912,309521584070553915114385768480),(1913,8670960626972396986483),(1914,7969961829224621981831),(1915,1013430876867133593),(1916,1013430876934234265),(1917,65289927079803932852248712),(1918,5050916748232006472816148891484312),(1919,1035946675981140177),(1920,131955624083656),(1921,9335110967620351402099),(1922,9335137998015014060236),(1923,118761685377159),(1925,27808651527885493341773846),(1926,132506856530121),(1928,1080983769818849307),(1929,9335137998015148032176),(1930,8043645194133748531233),(1931,1053965470993203233),(1932,1062978719844090065),(1933,16174686353),(1934,9335137998015013953709),(1935,62870636662092568835793031),(1936,65287897906425678936473735),(1937,193),(1938,8265123235304366096417),(1939,1013430876934512797),(1940,1085494517749383337),(1941,72845344589573134576918664),(1942,66496823744058005826723980),(1943,70125667467947568205463687),(1944,75264635322574959376261330),(1946,1139536065151049873),(1947,76473450461725696653500592),(1948,4021809071424283148322),(1949,284752808613717738307371589657),(1951,309519768837001462063827255318),(1952,1000285777286429109445917474850),(1953,3579082731497109848095),(1954,36574286205931623916429337),(1955,1117024661869609017),(1956,76473450479740095230066868),(1957,626470506219350394582536347824),(1959,96718677800160054364004384),(1960,564565645203929936007949082760),(1962,1121514518809354390),(1966,1010265462141132823407404531744),(1967,1008902534402867233),(1968,435807790716356108556700885127),(1970,1080969474289565729),(1973,7932964729695451136033),(1976,8412584596254762442899),(1978,614091105937131996633853861981),(1979,1026944424528289937),(1982,9187564043226314358957),(1983,26599578129812475840028698),(1985,9187564043226314358960),(1986,1499200),(1987,1288046537536094225),(1988,623997044324473749823011897524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c26f880b0c49 0xa7c46389c3187a 0x173c0ad82151576 0x3f436e873f0076) (w 0x78c01186a706d6 0xee09781f9043a 0x2bda07ec2c91d05 0xec07e82731e6e)) (q (w 0x224a07ec105025e 0x9cc07e874505ae 0x4bc01d86a718f6 0x2e545ab81308077) (w 0x1d042a382731546 0x1a9c01d83df0e8a 0x2ab40fc8b3081fb 0x3f43a085470c1e))) (q (q (w 0x357c10e87450046 0x4bc353803b07be 0x24dc6bd8a0282b7 0x173c1b5803f004a) (w 0x130c35d82fd02b6 0x151c07e860f155a 0x1d143a08d5f0dba 0x874097803b07be)) (q (w 0xee353802303c6 0x3f61ba8e1306e5 0x10244f281bd13e9 0x56e34c8f16825f) (w 0x182414b85fd025e 0x4be5298a2718fe 0x1024097815b10ed 0x352097ca2714a6)))) (q (q (q (w 0x19ea0adc30d00fa 0x4bc0ad800f0626 0x27e463f8297008e 0x18240fd8a53144e) (w 0x124405480d2825f 0x369c1a68297189e 0x2c0038315082a 0xedc00741bd880e)) (q (w 0x2b340fcc48f0762 0x21408481d501e6 0x101c0f181bd17fe 0x7ec304860b025e) (w 0x80c46240858016 0x26da097c9d111d2 0xc5414b8459008e 0x8565c786d8837b))) (q (q (w 0x3dc45f84111172 0x2c0038d010266 0x7e210ec311119e 0x17d4460821d0216) (w 0x173c04381bd0a8e 0xc5456f421d8016 0x104410a8220853f 0x7e4680813311c2)) (q (w 0x151c2fa89bd13b6 0x6f4101810b0a76 0x1c2e78a93043a 0x331c14f8087025e) (w 0xc440f1800b03f6 0x21476d8413016e 0x15d456c86d8842b 0x4cc47084110442))))) (q (q (q (q (w 0x7e447181151a02 0x42c29d85470bea 0x23944588e67037a 0xa7c04382150202) (w 0x104c05b81e3025e 0x2c0428edb198e 0x2162e781fb000e 0x42e547804102ed)) (q (w 0x7e61d883b70019 0x10f40bb84011d65 0x152408587c103f2 0x11c210410b8a82) (w 0x42c14b8459037a 0x4bc04288e51cce 0x7ec663829f062a 0x5da085cedb03c6))) (q (q (w 0xdc435b800d0552 0x10f439e8ae50802 0x80c40441f983f2 0xac6b042159222) (w 0x85402081bd1c72 0x42c54981f9010e 0x4bc18a829f03c6 0x2140fd8edb198e)) (q (w 0x294c3eb898a810f 0x42e5298f1b041e 0x1ec0b7813b1221 0x1dc4737412f839e) (w 0x4341af81d50276 0x368c18983b90812 0x56c2fe812f1946 0x42c0fd89f9008e)))) (q (q (q (w 0x21422c8a53052e 0x3c8c04386090c16 0x52c3588f2e825f 0xe941af8d970f26) (w 0x56c04283130772 0x56e0fd8087008e 0x1ec0b7802b1221 0x56c65180d3039e)) (q (w 0x27e402381fb025e 0x116452982970216 0x21c304860b010a 0xc1c49b412f9e46) (w 0x1164085812f15fa 0x182c3048f2314a6 0x1e44476410b810e 0x21c304860b08b2))) (q (q (w 0x3c84054412f8216 0x34c0e7807b1ace 0x11c0978f1b01aa 0x7ec52989f9052e) (w 0x182c0858459010a 0x21679180870c12 0x274471a84071599 0x3482042c087010a)) (q (w 0x2e3c46740878902 0x227a054c8c11172 0x2a40fe889715b2 0x13c40a185a30ada) (w 0x2dc32b821103f6 0x10444708a930826 0x173c55181e1011a 0x2a60f08a930be2)))))) (q (q (q (q (q (w 0x42e45181fd1189 0x42c0548d691b29 0x84454985ff0c06 0x27e2054c1e103f6) (w 0x78405486071e46 0x181c20b80848153 0x27e2085c0a9100a 0x181c085812f9d9a)) (q (w 0x42c766808c8217 0x32dc0a88ad88287 0x50a0a8c187023e 0x54446d415b882e) (w 0x13c46ca88e10822 0x223c47182111162 0x180c0ad842f11d2 0x2a42e781fb0be2))) (q (q (w 0x50c20980b70216 0x105c73388e482a3 0x50c054810b02a2 0x86420b8cc68153) (w 0x3c02085cecd04de 0x23842ca863909ea 0x270420887eb171e 0x3cd413a82730e52)) (q (w 0x180c2ff85cf0092 0x104c05b81fb0be2 0x305449e820111ae 0x2a460a842f0152) (w 0x80c4eb40498216 0x12404288ef1196 0x2a64468e268093 0x2b0428c85eb12b9)))) (q (q (q (w 0x3d46e640b792ae 0x42e68b84e91c4a 0x17bc3a683d516e1 0x14642c98b7918b2) (w 0x35920a1c32909d2 0x255c08584e907b6 0x23f4635895a82a3 0x14645b888251a9a)) (q (w 0x255c08584e90672 0x33c6c3824a82b7 0x15ac01485a1019a 0x7ac0f681150112) (w 0x6a43c088d90102 0x24cc2b686231016 0x2fa426184cb1a9a 0x5e40d181ad0c2e))) (q (q (w 0x14640408c5902b6 0x18644ab810b1a2a 0x374a0c3cba70b9e 0x188c2fc88150a52) (w 0x15b40a18953030e 0x6a45f488d91a9a 0x42c28c8081035a 0x256a0a1c5cf12ae)) (q (w 0x2e9c0ad8c59016e 0x5e40a140b78a32 0x256205bc151016e 0x2de4ad80b70c82) (w 0x3df46f8829b0fc1 0x7b20a1cd5d19fa 0x1f9c04a8c93156a 0x1f6c4848ce50eb2))))) (q (q (q (q (w 0x258a0a8c123024e 0x149c2ef8459029e 0x189c25884df02a2 0x23ec4aa8c9f17f2) (w 0x16cc4ab8081129a 0x190430e80b7004a 0x31c410d8458829f 0x546320861d0d32)) (q (w 0x3164334844f186d 0x2efc36e81510e22 0x1fbc511855109fa 0x2b0c0a7880b101e) (w 0x1904182814312c2 0x186405b802512ae 0x53e1c780bc8287 0x7cc377879114fd))) (q (q (w 0x50c4ac415b8d32 0x2b20a1c94912ba 0x1d140a8815b15ee 0x309a056c6990be2) (w 0x314c0568963068a 0xbd417b87b70f86 0xfe43c1878105e6 0x21bc2d0894b1006)) (q (w 0x255474a8075048a 0x78437689570102 0x5f405b80250246 0x25744a4806d116e) (w 0x3462056c14312a6 0x34241ad80071ae2 0x116428a8c91177e 0xa744ae861d0cde)))) (q (q (q (w 0x256432083af1456 0x2b64ab80ad08b6 0x1c94312838f00ed 0x173c35d837109be) (w 0x372441183ec80ef 0x25844a689551c0a 0x61e1838d5a8287 0x36144b98df112ed)) (q (w 0xde41bb8323071e 0x6b636f8c068353 0x22bc5088e6d12f9 0x20cc69441bd92c6) (w 0x27542ba8a0283c7 0x31041b0898883e7 0x7e618082fd1be2 0x276a0fec2ab1811))) (q (q (w 0xc046ee42119356 0xe5c218421593fe 0x30e45378afe8433 0x2ba45b389948437) (w 0x8645438c9e843b 0x92e53a80388443 0x194c328866313c1 0xb94346821484df)) (q (w 0x9bc01c89e91b4e 0x1954139865104ea 0x9ce75e891084df 0x9d62a98ab90e2d) (w 0xa7e50e818f0ffd 0x196032806f03ad 0x263a037c23517d5 0x125414f42d7841e))))))) (q (q (q (q (q (q (w 0xb7e4dd8a10853f 0x87610e8ae912c9 0x75a185c76d0aa5 0x19476d4311846e) (w 0x16f46a8406583f6 0xca6292803e8633 0x3dda19cc09b0071 0x1b7c16f433b84de)) (q (w 0x395a16fc7130e2e 0x9bc22c433d84de 0xd161378a3e867f 0x28b21a6c26f1545) (w 0x9bc539435984de 0xdce1378ac086cb 0x2de21bcc26f1749 0x9bc5bf43a384de))) (q (q (w 0xeae1378bde8753 0x2e021e0c26f1729 0x9bc5e943c384de 0xf6e137892087ab) (w 0x32007c26f001d 0x9bc004400d84de 0xfb61378af08013 0x20921c1c26f0705)) (q (w 0x9bc60843f584de 0xff6137876887f7 0x214a200c26f181d 0x9bc50a440584de) (w 0x10861378830883b 0x2b8a217c26f18c9 0x9bc538444984de 0x12161378b6488b3)))) (q (q (q (w 0xe32248c26f1479 0x9bc63f438d84de 0x132e13787fc8947 0x24d2277c26f19b5) (w 0x9bc5f144f184de 0x14a61378d888a4f 0x355a2a0c26f1709 0x9bc6e9454984de)) (q (w 0x156e1378dcc8aa3 0x12d22b3c26f10ed 0x9bc71144b584de 0x172e1378c028b47) (w 0x24fa275c26f09d5 0x9bc64645ef84de 0x17fe13786288beb 0x348a304c26f18ad))) (q (q (w 0x9bc5c4460b84de 0x18a61378dbc8c1f 0x3a9a31dc26f19dd 0x9bc14b464384de) (w 0x1676137859c852f 0x3972323c26f1cc1 0x9bc08b465184de 0x194e1378e52822f)) (q (w 0x24ea32ac26f1231 0x9bc73b468d84de 0x1c7e13787a28d63 0x3652394c26f1301) (w 0x9bc79a473d84de 0x1db61378e548ed3 0x123a3b8c26f16a1 0x9bc163448f84de))))) (q (q (q (q (w 0x1e4e1378dc0858f 0x36322d2c26f0b49 0x9bc2cf47a384de 0x1fd61378a8e8b3f) (w 0x3d2a317c26f0c5d 0x9bc65247fd84de 0x20161378de68fff 0x329a404c26f120d)) (q (w 0x9bc7a4482584de 0x20ce1378ec49063 0xc9a429c26f1da1 0x9bc47b432784de) (w 0x21de137898890b3 0x3b5a448c26f1ee1 0x9bc74a489384de 0x228e1378e2e912b))) (q (q (w 0x3a6a24bc26f092d 0x9bc02848bf84de 0x1d6137807480a3 0x2112462c26f1481) (w 0x9bc5c9484584de 0x8ce137823291af 0x642282c26f0a09 0x9bc360419184de)) (q (w 0x239e1378c9c8d83 0x2f3239cc26f0e71 0x9bc78948e984de 0x241e1378ca091ef) (w 0xc1248ac26f1229 0x9bc749430584de 0x28613780a09233 0x2d204ec26f0139)))) (q (q (q (w 0x9bc7a840b584de 0x42e137810a9243 0x54240ec26f1039 0x9bc0ad415184de) (w 0x7e613781f882b7 0x1aaa137c3551a85 0x18ec20246ab8986 0x2f72202c453089a)) (q (w 0x8040948c53142e 0x24d627e8a789257 0x12c40a989eb02ad 0x10840ce81d8926f) (w 0x2f7420d89669277 0x4a43bd87f90f16 0x13d411e8bc8927b 0xe542b680ae927f))) (q (q (w 0x17cc4bf8631119a 0x137c1d68999082a 0x1f8c20d84dd12ce 0x3e1c3c287870eea) (w 0x24fc43a8093040a 0x10fc394889b0cae 0xb42057c4430882 0x314c1f282f50722)) (q (w 0x1f0c4bf8d1b135e 0x1e0c3c084150f6e 0x106c4b3817d1a3e 0x44ce809303fe) (w 0xb4628785c68003 0x26644cb81790c1e 0xfc42ec893d074e 0xcd44d3897f1136)))))) (q (q (q (q (q (w 0x178c0fd82470486 0x373c6408bed0d7a 0x443a84f5060e 0x268422180af117a) (w 0x1b7436f8bbe815f 0xcd44d382170a1e 0x1aec2f189a50cd2 0x11064d08bcf0d7a)) (q (w 0x2c9408a85cf0dcd 0x163c28785130aca 0x226c22084df052e 0x10544bf83e5074e) (w 0x5f4183820303c2 0x110645e841b12ce 0x11044cc85d71d21 0x21d4057899b0406))) (q (q (w 0x24f44cb88bd0002 0x2bc4cd88bd0406 0x175415687be8003 0xcfc4cc83e716b2) (w 0x1054682810b12fe 0x259c22186410c3e 0x10544bf44418836 0x2f402d862a8bb3)) (q (w 0x1d8420a897f07ce 0xc8c365883b0f9a 0x110c4ce84450882 0x266c20d896706d6) (w 0x13e2220c9a1015e 0xba40fc8d93010e 0x35f43da830705ce 0xf7c47b47878d32)))) (q (q (q (w 0xe5c21a821905e6 0x128c02e82168f7f 0x23dc64a866907be 0x2b5202ec6990d6e) (w 0x2c2c02e82e71696 0x1e1c4d287bf0f86 0x269c34c841512fe 0x111420d89670882)) (q (w 0x405789a10886 0x110610785d88003 0x259c22184451695 0x3d3c5e789a4888b) (w 0x2ea44d3897f052e 0x11143208151082a 0x106c4b38a471332 0x21d45fa830702f2))) (q (q (w 0x24c3e6878b106a 0x1dec4e487f90fe2 0x110400089970252 0x110c21f80af1336) (w 0x151c28240019342 0x187c30e8d65067e 0x449840af8c82 0x237c21189308003)) (q (w 0x64d1899f0002 0x10fe320841b0215 0x113c2f887910a51 0x2d0c3b685e28883) (w 0x110e3208bf70f32 0x9c41978d430449 0x11162e78620844b 0x1bbc43c81c707e9))))) (q (q (q (q (w 0x37540fa4505807e 0x253420f893083eb 0xeac2e340018002 0x108425085d98936) (w 0x1ca427d461f8bde 0x2e6c3b480b90c6e 0x2ce424840b98c0e 0x113c6488d1d0da6)) (q (w 0xe2248ca2b0c82 0x1dee1d786d3850a 0xc9c19f803f16e5 0x106c1768d0516b2) (w 0x190468c8a2b075e 0x124429047878ef6 0x2d64252800b1a12 0xebc20d82ed19c2))) (q (q (w 0x1e1c3bd86411a32 0x19041c286da8923 0xe146484787875e 0x1e4624883af0c82) (w 0x1e1c3c883310a41 0xebc3208b59064e 0x2cd2198c00b0922 0x324419a8681089a)) (q (w 0x1a4c1978c3518fa 0x19041988071175e 0x12441d78a2b053a 0x1064252892c865f) (w 0xa743208681089a 0xebc24882831456 0x15046554283865e 0x1b5c36d833f0e36)))) (q (q (q (w 0x19043398eb5070a 0x894631429d853a 0x2ce41c583850886 0xebc320829d0506) (w 0x89619784911456 0xa0e648833704a9 0xa0c112815519c1 0xebc3bd8491065e)) (q (w 0x1a841ed41558c82 0x9fc1be835b0ffe 0x2d6419f81e515aa 0x1cdc31842258c82) (w 0x9fc09583da84ff 0x374429082251a12 0x118425280830016 0x2b5419f847f0906))) (q (q (w 0x19045ac832719c2 0x30c4392412b82aa 0x4ac5ac83270de2 0x1a0461b42258c82) (w 0x11a2141c6ad04d6 0x338428884a5000a 0x4ac227815516b2 0x247421540058c82)) (q (w 0x324469c835b0ce2 0x1432086d50256 0x2ec684429d844a 0x15946d486810712) (w 0xa74356828304d6 0x113c5ac832715aa 0x894320812b1922 0x2d646708a8d000a)))))))) (q (q (q (q (q (q (q (w 0x295c20640058c82 0x37c31a8437079a 0x2d0c35086f50e86 0x4ac6488ba7000a) (w 0x190456a8b59064e 0x91c37a8db2800b 0x11fc27d833f1d7e 0x2ee318863501be)) (q (w 0x2e9c39b803f0105 0x1432083d90176 0x55434f83270d32 0x9fc23f833e8177) (w 0xc9c05d86d71922 0x2ee0aa86410d3e 0x18c406fc5591b21 0x3c6463a847d089a))) (q (q (w 0x19040aa80bb18f6 0x89678881ea8257 0x288c3e1871915f5 0x195c11287850f02) (w 0x247c3d586691a76 0x107c48e84230132 0x15b441881fb081a 0xf7c1e78437169a)) (q (w 0x18dc36d86dd06b6 0x311c318899116a6 0x11f40958c610e8a 0x2ebc0388f1918ea) (w 0x1c600286410176 0xf6c60c871b186d 0x55432080df0daa 0x113404cc63100e2)))) (q (q (q (w 0x190478c8c7508fa 0x2ec2298c748177 0x190468e40bb8c82 0x218c1ec8d0481bf) (w 0x114c6488b3501be 0x1a1c0388641089e 0x26206fc0050176 0x2ec19f84c9098a)) (q (w 0x2c15e409981be 0xd6c08c8dd10832 0x1524041829905ca 0x7942418461166a) (w 0x1c40aa8641089a 0x1405d82d50d0e 0x3022002c09901be 0x6340f640718ce6))) (q (q (w 0xa5c35d4083812a 0x7ac50b84308133 0x37e42088808177 0x33d208cca2103d9) (w 0x4ae38b87150dc6 0x19920aac6ff067d 0x13fc66283ab0cde 0xcfa112cc2108ce)) (q (w 0x2b140d742478a1e 0x114419f427f8b92 0xa6628e82568507 0xa76306853b0aa1) (w 0x7aa15ec2470aa1 0x81446e42d59782 0xb9617f889910e6 0xb52197ccf313ed))))) (q (q (q (q (w 0x2cdc44b4331831e 0x20543e6803d086a 0x1744375403d96ee 0x318a19bc0010ba6) (w 0xcec445435b8c82 0x3a3c104820513ba 0x22d4193437d91ea 0x8b21c2c6410c26)) (q (w 0xa62116c33f064e 0xe214cc56509fe 0xe2e3208389905a 0x363c6d5827d0b95) (w 0x1c621d5c65d14da 0x288c1e28a091b0a 0xf3640a880f0ec2 0xf7c1e6862713ad))) (q (q (w 0xab40678d7914be 0x3c746c740cf96b2 0xbbc06743cd889a 0xa8c153816d03f6) (w 0x172c20a86710552 0x353c33483cd1b56 0xccc07786dd0756 0x1b6c2b58bbf0636)) (q (w 0x15b428e8e491bca 0x2e3414c82571cfe 0x12ec260849f097a 0x11345ac869f175e) (w 0x186c1c2822d000a 0xf6a067c38b0c82 0x1904005851d1be6 0x28247a7897681df)))) (q (q (q (w 0xa66505898f12ba 0xc9c11685110ac9 0x95c15c8038845b 0x8b45ac838b01de) (w 0x30d400642a38c82 0x30b2153c6411866 0x34646848559108e 0xae415a82bb054e)) (q (w 0x2d641c5800b093e 0x33c1518641045a 0xa241358dfe854f 0x1b6c6a7833305da) (w 0x14747248de51dd2 0xe2c15182a704ae 0x33c320822d16b2 0x15bc37484b2819f))) (q (q (w 0x202c3128b7708e6 0x17543c18781158e 0x22cc66a422d8002 0x23a437b8bbe8513) (w 0xa9e2058e448547 0x189a154ce711361 0x35545cb42b58aea 0x134c58c42bb979e)) (q (w 0x23ba177c7850fe6 0x11521c2c62710ca 0x20c21d5c0830182 0x34b45fe42898512) (w 0x3bec1528170879b 0xa9608485950472 0x16416787571c05 0x1cd40718019095e)))))) (q (q (q (q (q (w 0x7ac65d85b90376 0x1e0454a877d158e 0x42ee87c30f8a 0x38e761895c80b3) (w 0x10544c78ce7074d 0x3d547a341bb91de 0x1f0c5fa8c53136a 0x30ec3de8a390ebe)) (q (w 0x22a420a898f1b4a 0x3ec07981790376 0x67446581a511de 0x25740d589770646) (w 0x275c03a8884834b 0x23bc72f820303fe 0x37f44ff41ab9196 0x107c0d242cf93ee))) (q (q (w 0x2a020d2c2cf0072 0x28244eb83990412 0x173c2b68597103a 0x8242f989d6859f) (w 0x27da1e7c8ef0356 0x151c19f82cf0c16 0x23bc45486d90dba 0x156c09f813301ea)) (q (w 0x147c0d285c716e2 0xf6676688ee827f 0x173c742862310ca 0x26d428f81a50b8e) (w 0x2c52205c95d027e 0x1c9220cc8ef09aa 0x263c1dd88331706 0x246c4658d35028a)))) (q (q (q (w 0x275c4bb85cf13ce 0x263a0a2c00108b2 0x10ae1c783bb017a 0x8d4505804702ee) (w 0x51475c84210212 0x25dc2e387810f86 0x147c0d28b7108b2 0x5dc3e6842a828b)) (q (w 0x8d440a8a0b008e 0x189475c84210212 0x5145fa84191a6a 0x23bc22c89770b9e) (w 0x171c09f89b513ae 0x51628f81a516e2 0x4a40a287af1109 0x275c2058ecd11de))) (q (q (w 0x147c0d285c70b9e 0x5164ae813f136a 0xc6c5638c550db1 0x4a45ee86e50f06) (w 0x282c1ec83e987d2 0x5142f9888d1196 0x147c0d285c70b9e 0x257409f89b512ee)) (q (w 0x263c0238ac8828b 0x424106820f110a 0x17cc45489d708b2 0x23bc0d583cf0842) (w 0x2dc40a281fb1d9a 0x51628f81a50b8e 0x5dc07a88610db1 0x11c084823b0fca))))) (q (q (q (q (w 0x390403e86468817 0xec41db816516c2 0x150c36c41658476 0x10f418180388833) (w 0x3d420c83ff0607 0x11c2058165091e 0x327a0b2c23b0212 0x23bc2e783cf10ca)) (q (w 0xf3e10687ae8477 0x8ec4548165110a 0x2dc475c85f70842 0x147c0d285c70b9e) (w 0x26d447781291412 0x59609f8be113ae 0x6ac5ee8a35193d 0x173c4eb81651196))) (q (q (w 0x25dc28f81a50b8e 0x26d447781291412 0xfa45054165827e 0x17cc44688cb0356) (w 0x8ee47789770b9e 0x339c1f38eb91415 0x5944c7820f0442 0x173c477823b13ae)) (q (w 0x25dc28f81a50b8e 0x3b34504813f136a 0x5766f0815c827f 0x5744ae8145027d) (w 0x342c454413f9096 0x5164eb820f136a 0x23bc46581ab0dc9 0x5966bb8a0882bb)))) (q (q (q (w 0xe5408d82071e7d 0xfa609985508477 0x172204ec0a10139 0x75c16e809d0e76) (w 0x42411c85f303b2 0x30ec122898e813b 0x1e0c2f887b706ca 0x6ac0ae8bdd1416)) (q (w 0x272050c8ef1196 0x69405085f30f2e 0x257a04ec84b12ee 0x8f44c788850126) (w 0x257419187a3047e 0x34d40dd80388143 0x4a404e88a90142 0x694761895d0646))) (q (q (w 0x23bc09f884b12ee 0x1354530409d936a 0x104c4ae838505de 0x5145008209131e) (w 0x275c4da88ef1152 0x3bcc28b833e8143 0x39020a2c4210b8e 0x1c841b085fd16d2)) (q (w 0x113c3398727172e 0x27fc09f81a5028a 0x2a6c61d41ab93ee 0x31240d542459cb6) (w 0x263c12288cb13ee 0x275c2b68be1082a 0x4fc42589770646 0x6ae01c89b50252))))))) (q (q (q (q (q (q (w 0x83c0f784d50709 0x1552122c1291466 0xb7626984d519b2 0xbbe1db83b11c81) (w 0x6ac1228415131d 0x2844eb89b511de 0x171a04ec039013a 0x155427e84d3088a)) (q (w 0x27407141ab8aa6 0x6ee69a81ba813b 0x15842cb8165059d 0x6ec75c842108c2) (w 0xfa40a088a912ba 0xe42e38b7109e2 0x2c04e851b13ee 0x23bc425813f034a))) (q (q (w 0x4fe54c88d4813b 0x27fa04ececd0139 0xcec4da4141800a 0x6962088f1082cb) (w 0x6ee10c8a171629 0x2740a0c14113ed 0x3c4404981f0848b 0x3d1c38a42cf8252)) (q (w 0x2e40ec8d7707e6 0x1e2c42182cf0336 0x140c34887f90fde 0xf544da8a090c0a) (w 0x271c2b685950b4e 0x257476688ef013a 0x8e408482451d86 0x3d9205cc5a3110a)))) (q (q (q (w 0x168c2e78f0b1e46 0x4a44e382450a06 0x212c4bb8ec312ba 0x18d404e8ecd11de) (w 0x1cf20cdc0b90472 0xa94025844d0916 0x26d4099804b9df6 0x8e42d180b90336)) (q (w 0xadc4bb40b9800e 0x323c01c89ff0646 0xe641a284c50126 0x162c3148a090c6e) (w 0x66e10285930746 0x66c31a86c113ed 0x2214761895d048a 0x3b3447780b91152))) (q (q (w 0x3c2c42589768337 0x3b0c4ae86570b9e 0x2e44548885040a 0x26d42818ecd11de) (w 0x2744e382450336 0x18d42b68c86854b 0x8140cd89b5054a 0x91404e89c7110a)) (q (w 0x3b3447780b91152 0x2ed44258f108337 0x2740d2420591de 0x39a20d2cecd11de) (w 0x263c0d281f109b2 0x1e2c56b8205040e 0x15b462887f90fe2 0x257476688ef0cae))))) (q (q (q (q (w 0x91405c88a91d86 0x66c05a809d138e 0x334a0b2c19b02ca 0x212c0cdc9771e22) (w 0x22a411f898f072a 0x2e432b816503f6 0x23bc1228ec312ba 0x2d5205cc09d1d9a)) (q (w 0x106c4bb841506fe 0x3b3447780b91b32 0x5963c187b7013a 0x27405c8d9903d6) (w 0x69601c8ecd11de 0x36940f8cf23131d 0x69676680b9034a 0x90c2ca84eb0c71))) (q (q (w 0x4a44da8657022a 0x69676688ef034a 0x7fc40181650071 0x366446581a5110a) (w 0x3b34477809d0172 0x2ea05cc24501c6 0x263c4ae8f470252 0x1a4418d893481c7)) (q (w 0xf7c2b68977078e 0x1bbc170887919ae 0x173c52285d51416 0x1fcc3c187b7138e) (w 0x3c2c3aa41658f0a 0x29e41a3828d09fa 0xafc18d8431086a 0x39046f789b3131e)))) (q (q (q (w 0x27cc605838f0776 0x4a44f3891b14fa 0x1e043e187850eba 0x98411641a597ea) (w 0x1f64415883d0d2e 0x282c5f284ad173e 0x28042b9856f034a 0x59431186e70ada)) (q (w 0x1e0456b8ac71016 0x271c4f38bf50f06 0x1c344da812913ae 0x83c0f841658002) (w 0x275c04e80d702ca 0x23bc761895d0172 0x3d420c41659d9a 0x101c2e6817701ee))) (q (q (w 0x8dc0848241008a 0x101c60941a584da 0x188c5bb85cf1416 0x8345fa87811016) (w 0x8165d888cb110a 0x17340b88c2514b9 0x1bdc37c8df901e6 0x2244720833306d2)) (q (w 0x8dc0848205034a 0x5945f08bb11196 0x2744e380b913ae 0x23bc4da8ec312ba) (w 0x3cc16c42059d9a 0x39cc2018b2f087a 0x424003820504d6 0x2f845d888cb046e)))))) (q (q (q (q (q (w 0x271c05c89d702ca 0x26d4761895d013a 0xcda102cecd11de 0x1c543118b770692) (w 0x1e042378a231016 0x2adc5eb89b30f0a 0x1c2a116c12917ea 0x11c11fc5470946)) (q (w 0x3e407d86470db2 0x1f40ef81d501e6 0x8b410688850612 0xedc1d882ef1122) (w 0x279c11b8205071e 0x2ec446581091412 0x2e44eb816517c2 0x3b0c4ae809d138e))) (q (q (w 0x81676688ef136a 0x263c7a3820f0459 0x916504895d13ce 0x22a410483990459) (w 0x28245f08245040a 0x271c4f389b502ca 0x275c76688ef013a 0x596761895d0172)) (q (w 0x2ddc1a48475066d 0x202c38a87170c46 0x2fc43c287811446 0x25da102c1eb17ae) (w 0xc6c52a8353078e 0x1b7423a86d9066e 0x202c38a87170c4e 0x1e143c087b71446)))) (q (q (q (w 0x279c00580070f06 0x175450481650a3a 0x2744e380b913ae 0x2fe400083aa845b) (w 0x271c4f3891b048b 0x1b746f086d4854b 0xa944078a230e2a 0x2824102851d045a)) (q (w 0x2744e380b913ae 0x257476688ef13ce 0x271a116c1651d86 0x275c76688ef09a2) (w 0xd62152c09d0172 0x8dc2b281b5099a 0x1d1445484110266 0x282c7a38399080e))) (q (q (w 0x173c52285d5045a 0x2744e3800b054a 0x257405c89d71d9a 0x3b0c50481650a3a) (w 0x27401f80ec836b 0xd64106888500fe 0x59428e81330aca 0x80c46582091152)) (q (w 0x2e44eb8ecd11de 0x692116c1b503f6 0x8b4201889105de 0x263c45488851196) (w 0x83c104820d0406 0x275c76688ef036a 0x4cc2b241a58172 0x6942b68a1b036b))))) (q (q (q (q (w 0x6960b2851d0172 0x142c56b84ad0b71 0x7ac50c86e70f06 0x8242bf85830baa) (w 0x4cc53c88a91416 0x15b42b2811501ea 0x23bc4e389e701ae 0x153c05c89d71d9a)) (q (w 0x69404e81650a3a 0x101c1d3898e81af 0x173c50582e107be 0x232c405862316ee) (w 0x46c0f58b4f0f02 0x166c0da422d8412 0x69406b822d1152 0x3b0c4ae81650a3a))) (q (q (w 0x3b34477809d138e 0x15c206bc0b913ae 0x43a841658002 0xe0008002834b) (w 0x1d62116c0010ead 0x464c42378002 0xade000844a854b 0x2422167c0010fb1)) (q (w 0x43ed42d98002 0xbbe000874a85c3 0x18fa199c0010e9d 0x467243378002) (w 0xd4e0008b44868f 0x38221b2c0011c09 0x406c43698002 0x30600080c081b3)))) (q (q (q (w 0x64a1c2c0010859 0x407241938002 0xeae000853481cb 0x1c3a149c0010525) (w 0x47ae43d58002 0x23e000808e87d3 0x1152205c0011935 0x42f444118002)) (q (w 0x60008936882b 0x16d220cc1b71b69 0xca46a8442b83c2 0x10b640e88aa8653) (w 0x142101c2031d21 0x8246854437922a 0x17e005805e8887 0x1116529887f1ce9))) (q (q (w 0x26344ba8f4f1405 0x252a225ca0512b6 0x1f343d9843106ea 0x8da22ac5570ff2) (w 0x14642e34473812a 0xc9417782d888fb 0x2cea192c3750dc2 0x159454f8595033a)) (q (w 0xdf4457806719a2 0x14642ad806716be 0x3c8c4ca44839a6e 0x124647a848f841e) (w 0x399454f80410cf9 0x834210819d1116 0xd642ca89dd1676 0x120c2ad861316de))))))))) (q (q (q (q (q (q (q (q (w 0x22bc47a81fb0a32 0x1fd4718448386fa 0x32c18783091252 0x222c4ca804100fe) (w 0x277459d820d041e 0x2e6224fc8f503f6 0xcfc24f84ad8b2a 0x387c0fd8a9f08a2)) (q (w 0x84a228c37d115e 0x4240ef8311088e 0x222c4ca807f007e 0x277459d820d041e) (w 0x159419f85950b36 0x1144109c51d16de 0x22bc70f88f503f6 0x84a188c48306fa))) (q (q (w 0x22bc70f88f503f6 0x27c01c421386fa 0x2774106888b088f 0x84c54f8f070b2a) (w 0xdf445784830622 0x12b4457421391ea 0x2772188c1fb06fa 0xc4618888f5091e)) (q (w 0x3c419f8463153d 0x144c54f40f1821e 0x1f940b7833f0052 0x2cec2b4856501e2) (w 0xa6188835903f6 0x7ec01484eb1231 0x2d44ee40298622 0xa44ca821f041e)))) (q (q (q (w 0xdf4457835911ea 0x14942b140298622 0x1804245847f1df6 0x3c9c48c85f30c76) (w 0x834468899513ba 0xa444581ff0416 0xc441be88af06b2 0xa647a81fb0426)) (q (w 0xdd205ac1a10bdd 0x3c61cb87150d86 0x367c1118a1f0c4d 0x8bc44a41ff8156) (w 0x19b40fc82ba8417 0x25cc60289fc8427 0x25cc57c8b32843f 0x87c4c542239316))) (q (q (w 0x275c2d188a8843f 0x36947b2820f040e 0x1fea117c98f11de 0x5c40ba81090082) (w 0xc7421942bb846a 0x339c69a8da50623 0x66a18ec977131e 0x275a1bec3950236)) (q (w 0x6e427e81471786 0x20c26c82370b76 0x4540f680190646 0x246c16081eb0242) (w 0x1ee441b8c69138e 0x3d1c5fa877f0432 0x10c41c8842706d6 0x1ef43af8a390f86))))) (q (q (q (q (w 0x3c444bb831116aa 0xbe404580c0828f 0xe4c1c881470ea6 0x1f0c0f681eb0862) (w 0xc443de8a390ebe 0x25dc48d89e716aa 0xaec44241479e22 0x3042cd804f0116)) (q (w 0x2fd40f5877f022a 0x14020dcc91b03da 0x1d4c0dc8783106a 0xe3c1c98f47072e) (w 0xc8c1b5891b13ce 0xf841be88a91e22 0xf9c2138ce707c6 0x188a0dcc977028e))) (q (q (w 0x1fbc40885531b36 0xeaa15dc7c30f96 0x189c23b80150ba6 0x20440ab81530c46) (w 0x2fc402a87b10eee 0x46c1048c8f06ea 0x540c6800080ab 0x7ac53086230c4e)) (q (w 0x1ddc3af881102ae 0x2a5a000c11b0412 0xcb40c685d30d86 0x1dbc3d282ef056e) (w 0x37429b81070ed6 0x55c0a9847b002e 0x39200ac3490412 0x6c2e98475064a)))) (q (q (q (w 0x29843118627031a 0x1de43c0881503d6 0xddc1a480150ee6 0x21343d88b290e2e) (w 0x82408d80550002 0x108c7af40018b0a 0x5601c814d0c32 0x30ba00bc42314a5)) (q (w 0x18f43208e430a06 0x5e00b80388037 0x342202ac6191e46 0xb5c47740dd8c82) (w 0x27e04f858881cb 0x4a400d84db15e5 0x28ea083c6410c7a 0x2db40b0845707be))) (q (q (w 0x942c785690ac2 0x25944ca8323020e 0x32c00a8387041e 0x18f414b827d0102) (w 0x107c20d86410682 0x3c5434e86951ab2 0x196c35b8683016a 0x34427982b905e2)) (q (w 0x394404f81fb00f6 0x186401c80e5060e 0x306a0a9cecd00aa 0x23d465a832307ce) (w 0x5e40a988dd11b6 0x1a5434180b500e6 0x190432d86b71ab2 0x107c04082f10836)))))) (q (q (q (q (q (w 0x1ec06884f30572 0xc1c04f81fb1ca2 0x3b3407280550072 0x3c646b5866080e7) (w 0x1ec06880731c16 0xc1c04f81fb1ca2 0x3b3430c803901ca 0x2c840d4407380aa)) (q (w 0xf7c08a84910e6a 0x75434a85cf053a 0x2cf478c8f0500de 0x197c2c78d051c16) (w 0xa5c087807308d2 0x20413c84ed09e6 0x1ec20f82f101a2 0xe1c0fd8ebd0572))) (q (q (w 0x27c20d8e51002a 0xe402a80e5060e 0x236a039cecd0c32 0x15541b781e70796) (w 0x1f7c3f7822709ba 0x213c42187b30ec2 0x171c38b849502f2 0x3c64345838f1a7a)) (q (w 0x38e417185750012 0x19a433886af02da 0x238422d80330696 0x20b43338cfd0cc6) (w 0x137c7b080410836 0x7ec78f8297021e 0xab47288015070e 0x20404f828505e2)))) (q (q (q (w 0x3941838073083e 0x3b3430c803900aa 0x13f41c782748067 0x10843e985c31b2e) (w 0x9d41918d84816b 0x2d478a85031ada 0xdc47081150aea 0x19641a5800906f2)) (q (w 0x1adc6be86690ce2 0x18f432086890d0a 0xbc420f80810066 0xa147b08f2b09e6) (w 0x106c03980411e3e 0xe40728307013e 0x541c3805503f6 0x567668e510c32))) (q (q (w 0xce4b2820f11b5 0xde47a820f1329 0x5da02ac3071ab1 0x3af2039c3bd08b2) (w 0x34478f80b580f6 0x27c7288eaf03f6 0x21da0a9c61914a6 0xc662080310dfe)) (q (w 0x520b0cdbf0d25 0x383a0f3ceaf0a26 0xc0406982f11b72 0x36da069c67104fa) (w 0x33fc78a819d0842 0xdc6a78575002a 0x9f43d0867111c2 0x1cc1a5844f03ce))))) (q (q (q (q (w 0x39440228f2b021e 0x7ec7578a530602 0x35620f3cebb0c32 0x103a13ac3fb19be) (w 0x9ac136893b0836 0x12940f3427d889e 0x9d404d809f04fa 0x39440228f2b021e)) (q (w 0x7ec7578a530602 0x34c75d41e78c32 0x294c02281fb03ce 0x32a069ceaf0c32) (w 0x5bc04f813b016a 0x43c069858f1242 0x394475780451e56 0x7ec30c8a530602))) (q (q (w 0x294c14b8152813f 0x19ec19f40b58c32 0x114795809f052e 0xc045298eaf1ca2) (w 0x33c204fc61903f6 0x3ac44ae40d38572 0x356c1fa8c4082a7 0x19b4406893883cf)) (q (w 0x356c1fa8df084eb 0xa7608d8bf084fb 0x79a16bce9f13f9 0x282a13ec27d06c2) (w 0xa72171c9c70baa 0x1342192c3230732 0x270c144832d85ae 0x8621a0c64513ee)))) (q (q (q (w 0x9121a4cb5514ce 0x249c4f8875f1022 0x3040f742458baa 0x32bc31282d909aa) (w 0x1c4a1b7c75f1022 0x1f2c426843519ea 0x33544be438786de 0x1c021ccc5cf0baa)) (q (w 0x3ca21d5c4090946 0x63c4b243138626 0xccc09643cb9306 0x20c5288a1d012e) (w 0x4ec020835e825b 0x2d618380b48667 0xd561b083550db1 0xeba207c13d1141))) (q (q (w 0x108e067841b8abe 0x4e631d83d10271 0x15921e8c2c50f1d 0x2c92089c1131dc2) (w 0x184c230813306e6 0x302a213c5191426 0x4ec02144518b36 0x118419f40438b32)) (q (w 0x242318a8488af 0x118e03f807d067e 0x294a234c1fb1899 0x3c8c0fd84690c72) (w 0x18e44fc44699d9a 0x3c8c0fd846908ef 0x7ec23b44699d9a 0x10a23bcecd1e46))))))) (q (q (q (q (q (q (w 0x10e319863b039e 0x5d40b7810f08c5 0x10c52980410666 0x7ec23484770276) (w 0x3b6a021cecd1e46 0x3c8c0fd80430c72 0x3aec4e940439d9a 0xce019896c82eb)) (q (w 0x7ec02084470199 0x294c76d835900fe 0x3b3402185951e46 0x73e19d82e48087) (w 0x10c199c08d13f2 0x18d2021cecd1e46 0x294c73a85950c76 0x3b3479181fb05ca))) (q (q (w 0x232223c0430916 0x111c02089f90676 0x232223cecd1e46 0x118e7668f23039e) (w 0x17cc31d83291de9 0x5bc003810f0c6a 0x7ec23185950276 0x4ec2ca8113088e)) (q (w 0x111c00381fb08c6 0x44e3478f16800f 0x43c194c297045d 0x27e4223813b02de) (w 0x3c8c52980431db6 0x4ee766800703f6 0x4ec0b7c58f0651 0x10c00389f914a6)))) (q (q (q (w 0x1712003cf231d9a 0x9ca021c51b033a 0x3b6c00380431ae6 0xa5c249413b9e46) (w 0x274c4eb866f08c2 0x3c8c52989f9008e 0x39405a80388653 0x17dc7918a530652)) (q (w 0x27e421085fb06b2 0x2d67918edb0276 0x42421083590fc9 0x4ec2fd80b50266) (w 0x3c8c5298edb13f2 0x6740548028816b 0x27e400581330a36 0x2772014cf231db6))) (q (q (w 0x128478b4037806e 0x3c8c003802904e6 0x4341154029816a 0x2a603d806f03b6) (w 0x11fc05485bd0ac1 0xcfc02380cd0196 0x1ac24e8e2d06b2 0x3b6c4fc81fb00f6)) (q (w 0x4ee3958f2314a6 0x17ec21080471241 0x7641ab81b083b7 0x42428d80ff03b6) (w 0x1c0fd813b04e6 0x3c8c5298edb13f2 0x67413940ff8e56 0x2d401480ff0342))))) (q (q (q (q (w 0xa60038f231db6 0xa42f981fb1ded 0x2d60148f23039e 0x1d604680751ce9) (w 0x3b3401480b51e46 0x344150804c8053 0x4e431a404d819a 0x3fe29d833e816b)) (q (w 0x4e67668f2306c5 0x4e609c81fb1049 0x165401481fb0169 0x3b3409c82e51cea) (w 0x3cb429240b59e46 0x4e622984c3098e 0x281c2298b4709ed 0x5bc4fc413b8a4a))) (q (q (w 0x686791816f94a6 0x21544338a0d128d 0x1b2441d8b0b0ec2 0x33c27e83230dbe) (w 0x219a0e7c3e70aca 0x543d688e50f6e 0x3741cb83231bb2 0x73c08a81330abe)) (q (w 0xa4792803313f2 0x3c8c76680370102 0x13dc34e8030839f 0x1ba0edc4c5067e) (w 0x8ae14b8853021e 0x2a403481591601 0x13dc2618d9300de 0x7ec78c88210456)))) (q (q (q (w 0x294c76d807b13f2 0x4cc2af827301ba 0x6840e7834b03b6 0x1c23580291d86) (w 0x27e476d8a5308fe 0x1a676680b51e46 0x2a609c80fb0a49 0x33c5c884f708a6)) (q (w 0x73c1a580690aca 0x11ac76d89f903f6 0x3b0c0d0847f000e 0x3b3405a8f230052) (w 0x3b3479180b51e2e 0x31246df8f1880d3 0x128c60581db16d2 0x109402a88868273))) (q (q (w 0x3944eb4055983a 0x190432c805482b3 0x128c78b81391e32 0x294c23f800708d6) (w 0x2d479189f91db6 0x13da02ac0291d9a 0x3c5c02a84c50d32 0x1a47918ecd1d86)) (q (w 0x56202ac0b508fe 0x163c14b80699e46 0x2d452989f900aa 0x5ba02acecd1e46) (w 0x4e67918ecd016a 0x9e456583df15a1 0xbc409d8b9100c2 0xc1c04085110a76)))))) (q (q (q (q (q (w 0x45c0c7829709e6 0x158447289d7083e 0x5415c809b0ad2 0x7ec0ba8f170072) (w 0xa4792803313f2 0x9cc03d813900aa 0x2d45298edb000e 0x15a209dcf231d9a)) (q (w 0x15409c813b0266 0x3c8c76680b513f2 0x294c14b898e80ab 0x3b3479180b500aa) (w 0x4ee791898a8273 0x3c8c4c280151e2d 0x544c641599d9a 0x4ec289815882df))) (q (q (w 0x4e47668f2313f2 0x75a02ac0b500aa 0x3c8c19940b58222 0x7ec30a41119d9a) (w 0x202088c11100aa 0xc8c09cc039083e 0x3c8c088817482b3 0x4cc5db41119d9a)) (q (w 0xcfc07d8e2a8343 0x4cc08485130aca 0x3c1698112839f 0x11407d81d506ba) (w 0x7ec77d856502e2 0x3b3479181090266 0x8bc1838370801f 0x3c07dc0391e46)))) (q (q (q (w 0xcfc03f84c9097a 0x3e2898ecd0c76 0x3c5a089c5990fc9 0x1a6c78b41d59bfa) (w 0x1c420edcf2300d2 0x1afc01b86690dbe 0x1a451183070bc6 0x107c0408b550f72)) (q (w 0x76c26784a90072 0xf7c019834b03aa 0x15b42ca859b02f2 0x1fc0e781d703be) (w 0x7ec089833f001e 0x15476680291e46 0x44428981330016 0x1654025400f8212))) (q (q (w 0x3c8c0fd800f14a6 0x3dac0998ecd000e 0x3e7668f230266 0x275a025c0551dd9) (w 0x564521411390a6 0x83c0c781130696 0xcc1f385cf1e4a 0xfc68384a3006e)) (q (w 0x12c76d81110052 0x23b2089cf231d9a 0x3c08988e5002a 0x3c8c766804b0222) (w 0x44c0b789848227 0x444791804b001e 0x56617d80388227 0x3b340eacf23045d))))) (q (q (q (q (w 0x1aec73787d08457 0x342150c30d0d52 0x75e0eb8e6f1e36 0x75c08683130019) (w 0x1540fd822b0542 0x1c007827300f6 0x3b340258a531db6 0x44401481131e46)) (q (w 0x3c19c82728053 0xa42ca8a53000e 0x133a088cf231d9a 0x294c76d807b00ca) (w 0x3340b481db01f6 0x9cc19f807b0222 0x163c2cc8edb14a6 0x7ec00780290b2a))) (q (q (w 0x15476680071e46 0xa603380b4801f 0x13401480b90ff5 0x1644314807f080a) (w 0xb9402583a30b16 0x15400789f9011a 0x1c79181fb1d9a 0x3b3478b40079096)) (q (w 0x3cc329400f8c32 0x52a014c1090b9a 0x27fa015c02b0ec6 0x5b4087804b852e) (w 0x32c06a80290056 0xc3c02280070826 0x100c1ff8ddd076e 0x78a014c1fb001e)))) (q (q (q (w 0x171c36c89c51c8e 0x121c19f8539009b 0x2384614802b0392 0xf7c209895b000e) (w 0x101c50283f312ea 0x100c1ff8ddd061e 0x3dc026402b801e 0x280c2a1802b01ea)) (q (w 0x1fc0bb816d00e6 0xa40e981cd038a 0x28146ee83b7008a 0x101c1ff840312ea) (w 0x23840fd83df07e6 0x3c209895b000e 0x37741d883028053 0xa412081fb00fa))) (q (q (w 0xc544ff402b801e 0xa40fd8045887a 0x5ac4db404d801e 0x19c40b4055883a) (w 0x1b62032c0d11cc6 0x25d447c81291bb2 0x256c0cb819f11da 0x3c844364067871e)) (q (w 0x1b7403388170082 0x203c3d98a230e2a 0x19426f8621102a 0x77c2e785bf00aa) (w 0xac20981fb1d6e 0xeec5018575071e 0x3774184800711c2 0xa4120804d0762)))))))) (q (q (q (q (q (q (w 0x12c06a4065801e 0xc24032810f02ce 0x7ec02683b11bba 0xac00780290482) (w 0x1b643f2823e8097 0x2c6c6ee830900aa 0x256c1c783bb0762 0x16fc2e782410826)) (q (w 0x4a40228eb702f2 0x3e407988ed138a 0x3adc4ba8195033a 0x12c084897901da) (w 0x23840fd80290056 0x3c209895b000e 0x229c10488568053 0x215a014c00f0052))) (q (q (w 0x3c0148883041a 0xa420b8ec88053 0xf7c10c4029801e 0x205436e87cd0e86) (w 0xe2015c6271462 0xa3c33540458602 0x377449289751a56 0xec41186bd008a)) (q (w 0x137c2588a05059e 0x1b7436f866908ea 0x1c5438b86e10c4e 0x1f2c0d98a231022) (w 0x173c4f187c30f8e 0x1af2025c02913fe 0xac38084df1e1a 0x3c8c4c6802913fe)))) (q (q (q (w 0x12fc58f404d85e6 0x68c51884df1952 0x391c576844b0dbe 0x173c138804d140a) (w 0x263410c83df13fe 0x1c341b5804b07ee 0x112a026cf230052 0x12c6ee803b1096)) (q (w 0x3c8c01489ff0e1a 0x27d2026c04d06d6 0xdac1fb82f31e52 0x15679180290e1a) (w 0x28c436f802b1409 0x173c026805509be 0x2634014804b13fe 0x19cc1b9404b9e46))) (q (q (w 0x15643c8adb009b 0x2372032c7cf0071 0x32a2033c98501b6 0x136c5e3407389be) (w 0xa22046cf3b0646 0x2a9406440b58c82 0x288c6ef40b98b9e 0x28740c78785040a)) (q (w 0x33626a86268197 0x346519886503de 0x1d743f980f10aa5 0x63414940d59446) (w 0x1e2c3bc8395176a 0x259447f896f0f9a 0x314473c87f91292 0x1f0c14940db823a))))) (q (q (q (q (w 0x6cc0c587770ebe 0xc8c6ec8bf10f62 0x260c4a8896b072a 0x47406d890b137e) (w 0x3b627e8bf281b7 0x25aa078c8771c81 0x1b1c36283230a06 0x16e214805a81eb)) (q (w 0xbbc13183e306a1 0x253c0f78127045a 0x62c40a87cd0f16 0x139441786270312) (w 0x23ec4aa85a110de 0x3a34068896481f3 0x4a406840fb8252 0xad2088c025021f))) (q (q (w 0xc2a089c86505ba 0x286208ecbd70382 0x33545fd416782fe 0x25644d6888082d3) (w 0x5b60948e7882d7 0x1b44a88b27116d 0x3714094816682ff 0x10e20b3c961119e)) (q (w 0x31a465c817f09b6 0x20ec41c878b0fee 0x140c0b386df0d8a 0x5940b688b682ff) (w 0x6562ed85dd1d16 0x20640ca8a9d1515 0x10ac10e864904ee 0x59e281816702fe)))) (q (q (q (w 0x20041a4806d116d 0x15b462d417f87ce 0x2600489ee832b 0x65e1f3862d0f05) (w 0x189c237802101cd 0x20442aa869106ee 0x1cb42f0818b0366 0x88405d87c30f96)) (q (w 0x861cb83e71e9e 0x256a04cc3070131 0x3e44b0410f821e 0x1dfc4a589491586) (w 0x23cc5dd888881f3 0x4a4056419f92f6 0x862ba8020815b 0xc5a0d1c24d01f9))) (q (q (w 0x40c2b3870504da 0x70634c8d7511ee 0x7164a28b531b7d 0x258450883e716a9) (w 0x1ca432b41c99326 0x1dfc2ca8232839b 0x227a0e9ca470cae 0x78459682070e52)) (q (w 0x84426841d79306 0x391c26841db93b6 0x15f41b7420993aa 0x2044311846d0106) (w 0x1f0c3e583990f02 0xec6c187bf0fd6 0x25d447f896f0072 0x16042be83868107)))))) (q (q (w 0x2a041f583ef031a 0x1b7c2ea80b309a2 0x25246c2808312fa 0x25bc47f896512f6) (w 0x3dd4409408392da 0x25842688d830076 0x63601c89db1406 0x71471f803b116d)) (q (w 0x13442e785d719aa 0x166468341c58d32 0x36fc3bf88c30756 0xec08383e51142) (w 0x7144a98349064a 0x63c01c82891b06 0x20f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,164713282907300581937537245383196120678425),(1,1805962143481282566),(2,1058472921126355058),(3,1761313),(4,69823804974935439404499110),(6,98967590600843),(7,128655746146337),(8,810742502202146832),(10,8671010151720326799393),(11,123158188392481),(13,4766938253766190357717882698653718),(15,14564114486),(16,1393961288191071237026515345867653634431639574),(17,1139543211574140983),(18,14362787926),(19,72846304000435343800713398),(20,15704268833),(21,42041297796421577053251128640680681504),(22,127008760782983),(24,41377110001513574599895724425747832977),(25,8265006138415519318049),(27,9298167925029865488417),(28,174),(29,139104395567159),(30,30908242676918713102727459530913218592),(31,121510666362994),(33,8117553798961654112403),(34,16174686377),(36,9335047883686570516513),(37,579392512634789348435573538871),(38,9335174025712856965339),(40,1121528813467697312),(41,1085496718383653069),(42,9335174024612539990130),(44,53337808857393428150824410414122745871),(45,777461104978174314382530895921),(46,5132046387853694033956232042569760),(47,4462669911486872341406305186078859),(48,4462669911486872350414054800654482),(49,8670956121169920614514),(50,136904701427881),(51,5030619481231008661753662960197696),(52,131956429013025),(54,123707273224246),(55,66496713050082214595928203),(56,616563963000100890667562369176),(57,596758430023418982762189094944),(58,8302021227051413110817),(59,41377170873507231264878560947940589600),(64,12214255649),(65,2765620475205511167695068414533266738164006943),(66,9335137991967364071457),(67,127008157278374),(70,19109437506872687577768069291659436054),(71,963203790936997240536834424849),(72,8892371075658583056529),(76,1085497266796880017),(78,16107921555),(79,596758130411793599123986063393),(80,1080987070233821336),(81,86871284777103),(82,126458670014677),(83,9150670557827942441133),(84,4422090243951269800677452645867635),(86,581898014015761143380039688215),(87,8892389116448727556210),(89,37783211921949166198521888),(90,9335137998015349604466),(91,986406528108871734),(92,76473192148736023590608989),(93,19647258430245742634549270),(94,11806479192865622130720),(95,1441255788969918496),(96,14351814606019314769930),(98,1013409982253522998),(99,539779337260333621221463228444),(100,1053962170041901149),(101,164715609056293214607369159134857245483030),(102,1585320401054203919),(103,1058472920454709362),(104,240186967199421528212232200214),(105,1062978719373975691),(106,1042382087327481035551121268758),(107,131951261270042),(108,309515236545769524621889232925),(109,36225357568351563639451569706118668313),(110,71032915243979706371031154),(111,10552573517245358268442),(113,5030631850959625595862055639048218),(114,1080969474289180705),(115,2028471242300489109506482273075206),(116,916177787583101432530488442964),(118,63774084003459423694667790),(119,623996741871657929922768322674),(120,1121523312889266344),(122,916141522391061676920597569591),(124,2765597333179302000872799022407992398238187551),(125,337597330710364013775281646195888340860959),(126,11438305414780385902632),(127,121510196510920),(128,9335137963375833579550),(129,1139544862318485692),(130,16174686381),(131,1551065846434694398728823075669295025877481731727485567007),(133,8338914727845095194738),(135,579410948089415149180219031583),(136,529893346517999926088955068447),(137,299610809205206481662254506006),(139,596734554919356978718689050764),(140,19647110820264355939172366),(142,299484874604097386824627310983280161185814),(149,7626485627222399406598216510439458),(150,47521746761528195163645904610094415890),(151,123158188458017),(152,139103657795805),(154,1445724207648178236),(155,1855580357618270240),(156,442401),(157,1884224),(158,123709487775768),(159,284745856257174233466464870422),(160,131956496613490),(161,62478746290120709115673485226734583862),(162,581898015048859899945064489075),(163,4868318102952822983531370966679583),(164,6715326496793754263686),(167,11806749441829015871520),(168,9335137998015349612658),(169,1080966177365057587),(170,1121531011081502901),(172,58035080966592741019230241),(173,9335174030111171895410),(174,594277413375480190456419467286),(176,1058456975187476648),(177,96768433111182),(178,14942407690241203429452),(179,188591443039491640077439428415788350483109533398073375),(180,626470506329994801637519245342),(181,86446682424454195242598431),(182,284753715345052498620269723679),(183,8523260533453126893601),(185,576945347090337350419834077318),(186,1035951072483721249),(191,306284372701349540659086563992056210128922),(193,1121528814205796553),(195,9187564043224904753297),(198,2821381867769788562662089008370394810881925146),(200,9187446934790850691186),(201,222846737750257574251306500102),(202,846816881335075775312286113862),(203,710615365687965782955581202463),(205,4868318102952822942996223997763606),(207,41209840788751249626629652695998480398),(208,1035946122064060530),(209,6287794582066865758146215587151906),(210,1787947744971800582),(211,5050916748228279694518374927663136),(212,6288081825264291465718382450753558),(213,871613158894852276283039735830),(214,37783396492984790827851801),(216,5111711971772808855189187672096916),(217,3383607),(218,972895731106128019),(220,4868318102952822983529721699237919),(221,299607786041985620508739362830),(222,5111781294601472406989464989786182),(224,42041866001037801945564245713115914355),(227,1139544862318362829),(228,6369300612286909530330409959120922),(229,1121523315976626377),(230,8892344039759516262423),(231,4462664967887481000125215976611985),(232,76473708761182573486997692),(233,3189350969192760474694197302757655693094019095),(234,16107421729),(235,72846082648504854997377055),(237,5111781306087595714768413649002522),(241,2535600816705977789725482202652727),(242,127008761258150),(243,9187577559523090161840),(248,1966144),(249,1117021365481447511),(250,517287690242628605853346771535619414253600),(251,12886179873),(252,9187564043225642967215),(254,5132066196709777698117437411999896),(255,623959260079304414858322509841),(257,436899747496976413),(258,1349350269887736214376938461898709597021224982),(260,623992510225402294126451613722),(261,1085491219952558233),(265,5111783787106089102680144208855155),(266,1053941280730898604),(267,36574286156377732552253472),(268,11806461178467179749408),(269,76171514199764864320847987),(270,1135012671697158205),(271,623991300118846952941665255456),(273,4665429634035850269335508341833760),(274,596756922371597863262438375559),(275,767579045237236939775961128998),(276,4746623647146921537925900705128480),(278,1823976541990764550),(279,131954281529377),(280,1693481561116835896),(283,1841990940500246534),(285,37783174906860529969782809),(290,71284962740797043295105425112717058071),(291,986406530055766216),(293,127558852821175),(298,91819019944070),(299,94018043199622),(300,98416089710726),(301,124804368777350),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,544759813944144032382082695302),(311,9298276030114432458866),(313,67706930159792552986853409),(314,76171514199764861501964403),(315,2900067),(317,15705333875),(318,9187564043225575891120),(319,66499000662538279307149450),(320,76473598076213430681436333),(321,968390481808662663),(323,990912325082046578),(324,1139543212648317146),(331,132505379938449),(332,792357796619945127609552519200),(334,16926990841650492131721241),(335,61356343022191452939870230),(337,9150643533480057020530),(338,1012721393541430119660534218762),(339,76473265746556739791331473),(340,1035951073960067161),(341,9335174030110903435433),(343,163830185680906),(345,9187577556224219463794),(346,12987052816778589241376),(347,1805998431794724936),(349,794823699591872109683300106262),(350,8154447287109207785622),(355,1085491220087267537),(356,9335174030110500823154),(358,1414190210337841178),(359,1824012830304206920),(360,990912328974901402),(362,18136064199188913963876374),(363,1135033564565086301),(364,1747451636638908488),(365,1121528813870252205),(367,7626810007714493832351594782195768),(368,1837523629186318408),(369,1135039062123225181),(373,1121525515335147634),(375,1751918947952836614),(380,30225064172449968842620944),(383,711652313672458273),(386,72846451641947976275509362),(392,284745856294081232413839851546),(396,995413179554685074),(398,594269254159224484082668199984),(400,1053965472738156575),(402,299616248301339463385859964953),(403,1058472920589369458),(405,11289920813158069854226),(406,623991301077676815057850458138),(407,136904634400937),(408,27505276271257128777539606),(410,8892398125847945208020),(411,36272091640008665385730100),(413,123709487816849),(414,1085496717980836020),(415,14228750536),(416,581901339742054953803107786778),(418,119311240405195),(419,15089702383366206349318),(420,299616248522722925113529073690),(421,9150593972440189042721),(422,139103322218696),(423,792729752825061391),(424,7870367244415686452791706793541649),(425,490938543972614188),(426,115461137539186),(428,119311441690777),(429,76171477279255116050219122),(431,7969808679346279465096),(433,105563720744993),(434,14942425704640249831496),(436,15053106169082507141192),(441,139103053766856),(444,968386083359498375),(445,9150422813659485626426),(446,4868318102952822983528620644098073),(447,1080969474154668091),(448,5050916748228279694518374927654944),(449,9335174027361318961352),(450,14351832620417824284678),(452,127008761372807),(453,1058472920454586482),(454,9187491979034602586227),(461,13651694059682269716535),(465,123709622509772),(466,65288746582760457151651976),(467,2398346975798534291481),(468,68010194893611054520688790),(469,1139543210299138205),(470,27506087995559712257204238),(471,1058472919313989746),(473,963853886832238615),(476,1008905284121591904),(479,41875732783973988881666786822137716850),(480,132506252378321),(481,136904298930380),(485,8043645209524696244251),(486,1040449724912812182),(487,436899743470370833),(488,4021732510230550741026),(489,9335174026812368273522),(490,15052993577442018517068),(491,542278793642921171429886263318),(492,1966110),(493,76171477279255118197964914),(494,139104597278893),(500,123323420671525002857349152),(502,76171514199764863985320051),(506,136903762043084),(508,19647221500728248306376718),(509,1139543212648243404),(510,9335174018015335997554),(512,9335137998015416770772),(514,1085491219013042333),(517,2535548817784198423395765091368994),(519,118207701319704),(520,14315123814493904920648),(522,517249969361716922252418954640481151582236),(524,981886975428763675),(525,71032915266511447329529970),(526,14832836817),(528,121510733349021),(529,8671010164369073160306),(531,42041521145599435150644288575350448242),(533,981886983817388059),(534,9335110970919221928151),(535,76473708734155476956676211),(539,1121528813467205789),(541,777492843671939859775008243771),(543,71032915284528045936205938),(544,9335137998014946959561),(545,436896996973076505),(546,8892195421527541555231),(548,9335174031760506552529),(549,792357796619918106011788296224),(552,1139547609352282265),(554,31905163512812197951481212663652155414),(555,1040449725651321031),(556,136903761952921),(558,436896997509955606),(569,15089589791725382131718),(574,990912328974418034),(578,9187564045425740357849),(587,1121528813467689120),(588,247615514018863101733507317766),(593,139103053611165),(595,70730278001254219290083443),(602,1121520016233332893),(613,986403230916870298),(616,3579082731495297900570),(627,309521584070535900715809177632),(628,1017933926738837618),(631,1139531116342476954),(632,8523382168583801094294),(639,1040450275608019079),(642,9335174030110031011954),(644,7505328435577908255056601729613842),(646,846853145309220564801958363154),(650,120410819158130),(652,120410953375858),(655,120410684416114),(657,9187564043226246914162),(658,981901281160478835),(659,8671010165468786425970),(660,1085491220020134100),(665,1085497268072161446),(674,8195009592078595277545054084071458),(676,1085495068646342832),(685,986406526230118514),(686,73752592532275843088703636),(718,1139544860841803964),(719,9335110970919087186035),(720,819734300642762767),(722,9335174025161289031864),(724,1139527816330846322),(725,9150593986187843231944),(726,75264635291046463315312792),(727,74961702814824861019668632),(728,76171514199766513923891408),(731,1932094823784398874),(741,98967590625448),(748,581898317464849823625718743178),(753,1139543212648169648),(754,542278794823679445675146977338),(757,9335137998014275797193),(759,986399382491603098),(762,76473708761179823500034248),(767,9335065930524633210995),(772,1085466478256726161),(773,69823546729544850863652978),(775,123709890977992),(776,8892168412026620747834),(777,986407080079573106),(782,1085496717980950733),(783,8670956121172806443162),(789,11806479192865622065184),(790,1032479775902164654429017956383),(791,1085495068377948360),(800,129208120270962),(801,9187577559523358728417),(802,15436898419),(808,8043744285425212391538),(810,8486515705333084250312),(811,1013393482733314071),(821,197919140020264),(831,9150670557827942711496),(838,1139543211977146528),(840,12617969311018801094687),(841,1058470170803470504),(849,1058458625931321514),(852,72845455256526777952116878),(853,9298244509318241820877),(854,1135039063399170220),(856,76473450479738445626613875),(857,1139547610761887925),(870,134705409843314),(871,1085491220019675281),(872,859166961513258265664530341919),(873,15503515783),(876,134154512908402),(882,37781108803955435071840278),(886,963870386419859479),(887,139104933027954),(888,136905641074802),(889,136905640812658),(891,139104664068210),(897,9298244509318174744777),(899,1117027411990839411),(900,1135041810433212531),(910,711654509138894875),(911,9187564034978970435768),(916,132506251927705),(924,1139543211977171104),(932,129206173704365),(934,130306826453197),(937,14315123789751604543522),(941,67964488909673283996701188193312374818),(943,3514655),(944,3547451),(947,3481873),(948,139103321661585),(950,98967926169768),(952,9187514500331140153544),(954,3449113),(959,14362820694),(960,3383583),(964,1121530462063755417),(965,3547423),(966,14499591230488700059682),(967,4021732510230617849890),(969,98967590600871),(970,120960977133715),(976,9335137998015349260457),(977,1013430323420307610),(980,1085497268072161425),(981,1116998272919207993),(985,3547447),(986,1121528814205984976),(987,3416379),(991,792358098593123057195991621664),(992,711649014735487006),(998,3547457),(1001,8117553800061971415155),(1002,8670983144970533838963),(1003,1085494517279621265),(1006,126455918198952),(1007,3383631),(1008,819754099772031030),(1009,3481935),(1011,3187027),(1013,837768498281513018),(1015,3383639),(1019,3514711),(1021,131951194357894),(1022,76473450466227096385020080),(1023,1121523865665241272),(1026,8892389116998886039767),(1027,1121523315238314134),(1028,1121520013012082833),(1032,3514721),(1033,1116991675178483832),(1038,1013431426891849943),(1043,114852565094406981989965883),(1044,57128423418805974448898184),(1047,436897544447148049),(1050,3416435),(1051,3449203),(1055,66497856869815823421882521),(1058,72846267147486191104483442),(1060,1121523315372531878),(1061,187),(1064,37782326473739374294351901),(1065,76171514199764863985188979),(1068,75264155635162102235725938),(1074,13023797680638599102495),(1075,94905288935630121780789279),(1077,1139531664017686696),(1078,53199119357155448965939336),(1083,9187564043223227007144),(1097,75264524637605817912795250),(1102,1139543212648169641),(1105,76473561187229983072297136),(1114,1139539913509396685),(1119,76473708761182572748939379),(1122,8634089656823047585906),(1130,11806208973589243494429),(1131,8892344074404670046384),(1136,14362001441),(1139,72846082387277389140992030),(1144,10552573517243143675930),(1147,1139543212648005808),(1150,819735405792378934),(1152,837749804301860922),(1154,864771402066083904),(1155,75264524642104469267742834),(1158,981883686357368922),(1160,1008886590141939808),(1166,1044962122311000233),(1167,1139534414742790297),(1172,1135006073687965820),(1173,26296534919090934823247901),(1177,9187464955233519591538),(1184,9150404801458388541468),(1185,37781108803955435071840270),(1186,1139543211641249949),(1187,14020088512500852293692),(1191,11806461178465904492561),(1199,2398324455051618361358),(1208,37783396492986988307603485),(1224,1139539913509404845),(1236,8043744286519219970071),(1241,26296202859679909463449626),(1244,10604134430),(1245,9298167937122211668057),(1271,1040455773099180166),(1276,1008911880251703329),(1286,9298167939323516395550),(1287,777502511240898437642916806682),(1294,10551947470165694996502),(1297,3449209),(1298,3088705),(1300,9298240006267967611082),(1301,1058473471284658290),(1303,3088737),(1304,36574286124865180886564896),(1307,36574286156372784414244886),(1308,3383611),(1315,86441553801713007995387935),(1316,708131022280062442320593084447),(1317,8782716688776668839248514517295126),(1318,9150296712870456139806),(1319,1040450275608043655),(1320,10551947470165694996494),(1321,1008911880251637793),(1324,11437526296992653131814),(1325,11806479192865622130736),(1332,309514328670813196232205615135),(1333,8154325639884241059904),(1334,1139543212648366288),(1335,9187564043226314383574),(1339,1121523864993988761),(1340,1139547609016713330),(1341,1139543212648317130),(1345,131955691233424),(1347,2892097),(1348,1445708812874547232),(1352,1085491217066885265),(1357,2580767),(1359,1134987379708313724),(1360,72538648572195291275821096),(1362,1139531664151781490),(1363,1139547609620979900),(1364,708168201471382084932696539167),(1365,2629943),(1367,2810167),(1368,16926990787607296603275286),(1369,309512515282083774287235506198),(1371,26599578080272879938953242),(1373,1121528813870096557),(1377,9150593984536427307062),(1378,120960977551507),(1379,3416445),(1381,9150593972441799458873),(1383,1035946675981140168),(1385,76473745654662473360932978),(1386,1062978720179241074),(1389,1139547610493419634),(1390,1080992018707652811),(1392,1085494517078286505),(1395,7932964726946336424000),(1397,9298280537015010918515),(1399,19647110820264355939139598),(1402,132505111175335),(1404,1035930179481075739),(1407,9298280541962477576307),(1409,1135030266030686301),(1410,72846304000435343800713352),(1411,129206173802669),(1412,284755830743754298146871984154),(1413,3383667),(1414,1445719259778662450),(1416,1116998273120780461),(1417,7084382987553988771984),(1418,10551929453568162258958),(1419,1139539913106604205),(1420,12618009843414642122777),(1422,3039543),(1426,66499000698567076326113426),(1429,9298275992726473170974),(1432,1117021363333701687),(1438,129207784136843),(1439,8892393616199057277072),(1440,8043645190834743615543),(1441,1139543212648317098),(1443,1139544862318485724),(1444,7084369466306188484638),(1449,139104060407989),(1451,1085497268072218825),(1452,129207784546474),(1454,1135044009322422387),(1457,986406527370879090),(1460,1139539913106366621),(1461,1860034480363323414),(1463,118211594494102),(1469,7084401006900703273116),(1470,1139534414742806685),(1475,1121520016703463627),(1480,76171514199764863649734771),(1483,9298280537014675341427),(1485,123709823721632),(1486,9335169526510470668403),(1488,119311374540934),(1489,29319845722916825407553568),(1492,1017933926604423282),(1493,1139544861244612796),(1494,136905573990569),(1495,1062978720179503218),(1500,9335169526510873321587),(1502,127007620407462),(1506,1053963273782313164),(1507,16926990841650492131688462),(1508,8892344067805116891281),(1509,36574286084320138514333728),(1511,1121528813870252208),(1512,29319698144460634224582678),(1514,132505110650929),(1515,29319698112917294823981078),(1516,29319698112917294823981070),(1517,1049465171511795922),(1520,1117024664017354841),(1523,132506990485680),(1527,284752808613717738307371589654),(1528,16926990841650492131721238),(1530,10551929453568162258970),(1532,1585333595798052896),(1533,810742502202261534),(1536,8043753311868605218931),(1538,37782916774043986778521632),(1540,75264192533143952200892568),(1541,1139547609419391129),(1542,9187577559523492823249),(1547,130307229155533),(1550,9335169523761758765171),(1551,1558296054712188943),(1552,118761685926023),(1553,1121528812863619241),(1557,36574286156395326617550880),(1563,8671014676764995158130),(1565,11584848044704326213661),(1566,1139543210836074669),(1567,123709823778905),(1568,1121530463808970968),(1569,1288047087694561297),(1571,1139547610761887858),(1572,1121523315305160857),(1573,9187514500331140169928),(1577,11806208973589243486237),(1578,1711502556964552764),(1582,309521584070535900715876286496),(1587,1121530461929537689),(1588,3514715),(1590,11437373169657520209951),(1591,9335174030110903509197),(1592,1139540462795399282),(1593,309512515282083774287235506190),(1596,1139547609419415733),(1597,1139540463198052466),(1601,123709354016928),(1604,1139531116678127770),(1605,12618550336945597931607),(1610,1139543212648112304),(1611,9298244509318241714380),(1615,12987052816778924843040),(1620,596758433233301074223644999712),(1622,1032495794575179479080858001434),(1624,120960977616923),(1625,864778000343236641),(1630,1058472920589344882),(1631,9187564043226247241842),(1634,116009685147786),(1637,1013428126947156118),(1642,1139543212648267957),(1652,1058466873409249419),(1653,11806479223652350337056),(1657,136905372598441),(1658,3874140543242767532066),(1659,5050894460773731803735194545209366),(1660,837756402579759239),(1661,1008921229120831632),(1662,1121528813870399654),(1665,1666456664415027250),(1667,8523377665534265466995),(1671,1085494518957662409),(1672,1035946125889290374),(1673,309521584070553915114050027549),(1679,10551803340134145040398),(1682,1116971880478400527),(1683,544759813427198308464242081834),(1685,11437499272096421175334),(1687,9335137998015349203089),(1689,1058469622188712090),(1690,1080966175754780699),(1693,1058472916629209118),(1695,26296202859679909463449614),(1696,864790096045736000),(1698,9335174021314004639897),(1699,9298244509318241452204),(1700,9187564045425672847533),(1701,7674638256168789745799),(1705,1139539913509036205),(1708,1139543212648366256),(1709,1121528813870227632),(1711,1139547610761625714),(1713,26297162157915291007500302),(1719,8670987648570161209459),(1720,1085496717980590253),(1724,1139539913106628796),(1726,1121528814205984944),(1728,1139547609419653289),(1729,9335137998015349252265),(1730,9150449853955188408377),(1733,1121523315976298665),(1742,1008925627905581208),(1743,1134986279256858705),(1744,702640713217220636),(1750,136904768463029),(1751,114852565094406981922807837),(1752,9298240006267967209642),(1759,124806650757288),(1761,1139547610493157490),(1762,9150566931049000927325),(1763,97024930938033243708383254),(1767,1085494517279613073),(1771,127004197142558),(1772,11437499272096421175318),(1773,9187537021625127215218),(1774,128654941454504),(1782,76171514195249168588603507),(1783,11437373169657520111647),(1784,1121528813870317752),(1786,4543735176413940246811616043212814),(1787,11585897383967863488556),(1789,197919140159528),(1790,1058472916428152946),(1792,1139531116543623282),(1795,15827824379233628250182),(1797,1058470171944280203),(1798,161631497936902),(1799,1044962122311319761),(1800,626472622171607639805522198643),(1803,1085496717511073962),(1804,74962293205176722878677106),(1805,1121530463808970936),(1807,968391028141899890),(1808,792352958149339777467081490464),(1814,66196547657538609962229900),(1821,74960116241692341310070841),(1825,111829881506892948957519927),(1829,68312278770055771986509938),(1830,616566986052654815771297906832),(1831,9187500967539676381337),(1836,1053963273782337650),(1842,990912328974811250),(1845,9298275989428407902297),(1850,864778000343892001),(1853,9298140900131283918875),(1854,1139547609688113333),(1859,7896044216647773003834),(1860,11585046203638290464813),(1861,8043618171438351753274),(1870,126453501124623),(1872,1134993977180651535),(1873,287236849089221411937397956634),(1876,1450155),(1877,981871590654828571),(1878,9298240006262598221958),(1880,1080966172868272179),(1882,9187537018878160076914),(1884,1139531116342124698),(1888,9335169515515353694236),(1889,183),(1891,121510666264714),(1893,19647258394216945615552526),(1894,159),(1895,7084401006901038776476),(1897,12885426230),(1898,1139534415279677597),(1900,9187577559522083528914),(1901,1008911880251736097),(1902,8265127751551800180850),(1903,1053963273782313099),(1905,1121522765482598514),(1906,1540340479806816278),(1907,990912328639283339),(1912,309521584070553915114385768480),(1913,8670960626972396986483),(1916,1013430876934234265),(1918,5050916748232006472816148891484312),(1919,1035946675981140177),(1921,9335110967620351402099),(1928,1080983769818849307),(1931,1053965470993203233),(1932,1062978719844090065),(1933,16174686353),(1935,62870636662092568835793031),(1937,193),(1938,8265123235304366096417),(1940,1085494517749383337),(1944,75264635322574959376261330),(1948,4021809071424283148322),(1949,284752808613717738307371589657),(1951,309519768837001462063827255318),(1952,1000285777286429109445917474850),(1953,3579082731497109848095),(1954,36574286205931623916429337),(1955,1117024661869609017),(1959,96718677800160054364004384),(1982,9187564043226314358957),(1983,26599578129812475840028698),(1985,9187564043226314358960),(1986,1499200),(1988,623997044324473749823011897524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30427e80950759 0x160424c84110aca 0x484092877f0ada 0x2fc44d9804b022a) (w 0x134419183970ba2 0x275448b89e312b6 0x2d4a025c18f020e 0x1a646c18d410b9e)) (q (w 0x26144c6803b09a2 0xe40c6804b1296 0x12e7618083031e 0x10d4695828d0345) (w 0xf8412287cb0f62 0xe5c1a48bf107c6 0x249c4f889630646 0x41e0c784d10baa))) (q (q (w 0x254c0d1c3e70691 0x41e0c7810713ba 0x26540e2c5d509a1 0x76c083820d930a) (w 0x3b0c041818f0096 0x136426b8d628097 0x20409486d10b76 0xd2c281818f083e)) (q (w 0x12c00388e10066 0x310a025c03903c2 0x20e3e188710f02 0xfec66a86b10d19) (w 0x360c01d8bb91b7e 0x207c6fd42118512 0x288c3c687130e2a 0x1e1418f82f505ee)))) (q (q (q (w 0x24c621895f15de 0x3d143bf833b10e2 0x25bc39488970cae 0x3a2c689422191fe) (w 0x25f436f82211172 0x25d44a48d850422 0x12c01c896512f6 0x8444b042219d86)) (q (w 0x196c178422b9406 0x2c1c6ac84a500d6 0x1d143f08b7b05a6 0x1a3403686b119aa) (w 0x360c5dc83fb0422 0x229a035c6990512 0x2cc419282290e52 0xe4115806b12b6))) (q (q (w 0x29446e28c1e80d7 0x22b43af8c690e52 0x28440e4823b0f7a 0x8460c7899312c2) (w 0x141c42f878b0259 0x22dc0b3817f1b5e 0xe5c03688fb12c6 0x31ca096c18f0742)) (q (w 0x23ec4b188b700b2 0x63c10e83490862 0xc8c0e68bf082cf 0x63c096816700da) (w 0x1ca445d406d8422 0x265419289711132 0x1ac108806d1296 0x12c7618221031e))))) (q (q (q (q (w 0x111427a8bc880d7 0x784025806b03f6 0x3ec3bf404b8072 0x1ec08b406b92da) (w 0x3864438809b00de 0xe2c08a8133079e 0x225c035803f019e 0x80c0bc842b0002)) (q (w 0x2d44be85d509a2 0x25ec4ba89491b0a 0xe44b6896f11fe 0x387a000c04b1d86) (w 0x2ec3bf88a7022a 0xac1ef81f30b0a 0x3ca43fe84df0b52 0x377410a867115c2))) (q (q (w 0x2cc42e780c90172 0x27544c6895b09a2 0xe405a818d0642 0x40c7804b1d86) (w 0x254c0e289628057 0x33c20d8e4a80db 0x2ac42b689bb04f2 0x27c44ee8641040a)) (q (w 0x4a4067877e80df 0x2acc037407b822a 0x8341cb818f00f6 0xac0ed806d0412) (w 0x12c7618001031e 0x1f0c3c081d28003 0x63c1f28c530176 0xf7c2d485488057)))) (q (q (q (w 0x377410a83a70ce2 0x181c3948aa5114e 0x63c01d802b1192 0x1ca4464402b92ea) (w 0x2acc639865700b2 0xac502844b07ce 0x245c4ad8b31031e 0x4002898d12ea)) (q (w 0x602580391d86 0x2d40078a9113a9 0x3dc1af400f83f6 0xf6c290891d0f26) (w 0x32f433781e5008e 0xae3208d71089e 0x5c402080f70295 0x43413785ab02ee))) (q (q (w 0x30dc33886510546 0x3c5c3208d710056 0xd8c00381fb13f2 0x1c0c641833e8057) (w 0xac002840509ea 0xd8c183841f001e 0x12c00081fb088a 0xeaa000c03903c2)) (q (w 0x26a413c88c1079a 0x37646958c3b022a 0x36fc3e181b31472 0xa2401d8d830f7e) (w 0x3e4a883970646 0x10641a383690829 0xd2423c852f158e 0x2f2c05987c5024a)))))) (q (q (q (q (q (w 0x3d3c79f83e7042e 0xe5c00789cd0dbe 0x26fc485841f12a2 0x3c92007c9cb12d6) (w 0x372015c1e103ae 0xe2c07782790836 0x6cc3bf8377019e 0xe5c03d87c30042)) (q (w 0x107c1f389510432 0x1405a89bd139a 0x27144e5802b001e 0x242c4df896b1306) (w 0x128a000c0390002 0x7043a282e90a66 0x3d02007c69900ba 0x8b41a8894f07c6))) (q (q (w 0x2a946df402185de 0x1184013402b928a 0x12e1808f28804f 0x19a43158a250e21) (w 0x1b7c35d86b505e6 0x18ac5ea871080db 0x217c42d87cd1446 0xf9c03686950e62)) (q (w 0xbdc550406d8dbe 0x24c41781190b02 0x149429f806080df 0x8d42b28d07039e) (w 0x77c1b3870680c3 0x163c34f807f0e8e 0x221411a806106b2 0x173c2e885d300de)))) (q (q (q (w 0xf8408a877f09a2 0x22a41ef837f07c6 0xd244ff819b1366 0x25747a3815306fa) (w 0x4504818f03c2 0x25dc0008a09020e 0x44eb80011d86 0x2a2030c001138e)) (q (w 0x341c2b284fb1506 0x247c2cf82390ed2 0xdfc50581150efe 0x27fc0cd89b31152) (w 0x54c1be83490346 0x25dc0c7895d1e8e 0x282400080611d86 0x18600089c70002))) (q (q (w 0x18400081e1045d 0x108a030c001131e 0x32c5588be104f2 0x3d1c4ff807b01ba) (w 0x25dc4eb8ec312ba 0x3c4406b8a09138e 0x40a080610002 0x144eb406f80c2)) (q (w 0x83c4ff80610002 0x263a030c00100de 0x1892000c0610002 0xa5a030c4e10bc2) (w 0x8d403e86a91c5a 0x1fe6448c1c80df 0xcfc451853d09dd 0x26e5ce88f7192a))))) (q (q (q (q (w 0x7ac5fc834706d1 0x2044312886910fa 0x135404b80930f02 0x18ac76587c30f96) (w 0x9dc07440a987ce 0x1ccc6758f38816b 0x1e0456387c30e62 0x173c31240b98f06)) (q (w 0x1f2c3f5881119aa 0x3263df8d830046 0x189426e84950bc9 0x15a43ef881108b6) (w 0x4543e187cb09fe 0x1c4a065caef086a 0x102c67a8625145e 0x33e518858107d6))) (q (q (w 0x35e33583651045 0xbdc06782170166 0x15b42c080cb05ea 0x25f436f8a3100d6) (w 0x25ec47f896f0002 0x13940498d851292 0x32401c40cb92da 0x25b443884e50196)) (q (w 0x3b0c000897b1292 0xfe47608cd48193 0x32e4448d251026 0x22dc6d08a890f7d) (w 0xf943a285cf0bfa 0x42067c69907be 0x13946d08b570756 0x1fc3bf401189be)))) (q (q (q (w 0x4431282b50b9e 0x460f68d1f02f2 0xe5c1a481e906e9 0x204400885a10646) (w 0x1f0c3e587810366 0x32c34c80cf0866 0x37d42fe8cd48023 0x4443d83b90126)) (q (w 0x3b0c0f08d8305fa 0x1a6459f82f30192 0x4601c8001173a 0x1843b282c300f1) (w 0x204406083c50162 0x1f2c0c58a390ece 0x67c76587c30f92 0x13941fc83e70c56))) (q (q (w 0x22246928a110646 0x1e60f0892312c2 0xb8405884b90c49 0x15f41a387671022) (w 0x4943e487cb0b02 0x464577843503fe 0x27c44458d9f072e 0x2d203fc963124e)) (q (w 0x9743f482a51032 0xd4c15b82e1059e 0x2fe40c585df0c9a 0x7b44a3873100c2) (w 0x1e045858ac71022 0x18ac3e187c50f96 0x1fe03f83e70dbe 0x3a840d181e90151))))))) (q (q (q (q (q (q (w 0x78403c807f0b42 0x23a03cc0010b66 0x1ef43a9875f0182 0xbdc17a805b0722) (w 0xabc116879e80ff 0x29a4054c125011f 0x62c0c4807f1e7e 0x284419182f5033e)) (q (w 0x248c4b088891a4a 0x3f203fc1e113da 0x2c63cd8545163a 0x13fc2b2851b153d) (w 0x13c0c5882f0ada 0x48409280b1045a 0x34fc5e3877f022a 0xc8c1cb82f505ee))) (q (q (w 0x258c49389f11116 0x108467488fc8183 0x13fc2b284610a36 0xe7462e40e98ad2) (w 0x22dc07480f91586 0x2e46218d1f022a 0x7c43782f505ee 0xf9c761800111f6)) (q (w 0x2c2077c6df0192 0x11e412782c106ca 0x3174059864b052a 0xc8c1cb821714d2) (w 0x3041f386df01de 0x4403c807f0002 0x3cfa060cec30192 0x3a841cb81a303d2)))) (q (q (q (w 0x1fc0f080c10b42 0x3b0c064801100f2 0x11e4563841480f3 0x85c03fc7c50a5e) (w 0x3d3c4a18c5d0166 0x24c1f386df0646 0x21ec4ee89531596 0x4403c89cf13b6)) (q (w 0x3b0c00085b30192 0x18443d087ea8023 0x8c3d4837319aa 0x1f9c05a40798d32) (w 0x15f416782d91032 0x204438a806117f2 0x1f2c2a78b0b1446 0x10d403587c30f8e))) (q (q (w 0x25b44b780010b66 0x3c7a049c97b0dbe 0x146c2878901052e 0x8d40c9804f09e2) (w 0x23fc2d9821d07e2 0x35a027c17912fa 0x2cc10b8581052a 0x1892060c6df18ba)) (q (w 0x135411b80c986d2 0x225c02781ed012a 0x484092811b17f2 0x28dc3c2880f022a) (w 0xa5414687131446 0x25bc055803905f2 0xfbc1f582f311fe 0x24c03580c112fa))))) (q (q (q (q (w 0x25b403c897d0dbe 0x25bc4bd89491b0a 0x13e0088ec30002 0xe4049cd831025) (w 0x30aa06bc9610046 0x19642b089531586 0x1f8426f86691aa6 0xc1c6c185e31ab2)) (q (w 0x5e406b83490072 0x1b7429e83df0b8e 0xcfc5a38cd50e8a 0x1a6445f87a906e6) (w 0x117c26e40d7973a 0x8b41b2809709c6 0x125436582771032 0x173c2e385c909fa))) (q (q (w 0xb14271835281df 0x1ccc60286250a62 0xf1403080ef1746 0x1f7c5858ac71022) (w 0x5e40c581891472 0xc443e187c50f96 0x3e61f383230c56 0x215416580ef0e69)) (q (w 0x28e417c87e3106e 0x16c1c887bb0f72 0x5e41f383230522 0x2a202dc1890316) (w 0x16c5348f3f0582 0x3e4191818b0312 0x177c13b850880b7 0x8dc312881b0fda)))) (q (q (q (w 0x25404b84d50242 0x20dc0f681eb17ea 0x1ef43dc875f1022 0x27b42d9805b0392) (w 0x25841918a111246 0x20643f480b480b7 0x50c1b282b70aea 0x251c0308bf90bbe)) (q (w 0x2c2c5638a231022 0x1f0c3e287c70f96 0x322054c6df12aa 0x2d604b84d5068e) (w 0x1dfc5618143193d 0x2d40f7811501d2 0xf245fc817d116e 0x1e2c3b088111446))) (q (q (w 0x1cc442f885d10b6 0xa4417c82cb0582 0x2a4675862b017a 0x7c4b183e70dbe) (w 0x2a62d9895511f6 0x32667485d90bdd 0x5e408c834f141d 0x23441e684210192)) (q (w 0x30ec13c81150efe 0x28e452c8dd918da 0xc8c21a87c30366 0x173c41f40c9872e) (w 0x135403786251252 0x187a037c2350112 0x2f1c08a856908c2 0xb7c2b68e6b00de)))))) (q (q (q (q (q (w 0x20444218bf90256 0xa3469587b10366 0xf8417c828b052a 0xc8c05583df07c6) (w 0x5e44f88927072e 0x2c2037c17d11a2 0x7414682c1045a 0x28e452c8dd9078a)) (q (w 0x1bc10c87c30366 0xe5c191818b0312 0x23a037c9f1124e 0x1edc0f68a0f012a) (w 0x34ac3d887ad0ebe 0x48409282f9051a 0xd245f883e307c2 0x249c4f880c900de))) (q (q (w 0xc8c01c83070156 0x8dc1b4406f872e 0x93c09285810c96 0x85c059818b0312) (w 0x68c5348f3f18ba 0x1bc044c3e70dbe 0x16c0548323072e 0x44055804f01ae)) (q (w 0x1fa02dc0011d86 0x317410b80b302fa 0xf9c36f81a31e9e 0x276c4ee89531596) (w 0x13c06b805b139e 0x42d98ec30022 0x1992027c9770023 0x13fc233856d0462)))) (q (q (q (w 0x376463681150efe 0xe40d98a23050a 0x33a43e187c70ff6 0x78418e84350bfa) (w 0x383452c405b813a 0x9dc365883b0f66 0xd1c116881b0f36 0x33a427e87fb0026)) (q (w 0x62469a8eb90bfa 0x246c0f081790316 0x35e41bc4013813a 0x17f467487fb08ce) (w 0xf7c1bf88a90efe 0x4c1a483251366 0x54c4ae8f4700b6 0x3b0c5048001013a))) (q (q (w 0x302037c04f0022 0x3d1c50580f907ce 0x282448d89e712ba 0x13c00880011d86) (w 0x4600889d700de 0x2bc761806b1291 0x13e4bb80110002 0x2ea409380ed07b5)) (q (w 0x1ae3208179070a 0x1e0440880b517e9 0x18ac76587c30f96 0x1d6a037c3e708ba) (w 0xa441c883d5066e 0x1f0c405843100c2 0x15bc3c18781158e 0x1fb43f7850c80ff))))) (q (q (q (q (w 0x2d41a3880b011f 0x2fd404b84db0312 0x1bc5e8807f03de 0x248c4b08a1107ce) (w 0x2f42037c45d13da 0x2b4037807f8aea 0x544057877f1d86 0x13c00880010b66)) (q (w 0x2b403f8a0880df 0x1bc761810b0efe 0x1be00886410002 0x136c0c48347011d) (w 0x6ec05d87c3012e 0x254c56580ad1e9e 0x1dfc1f38039083e 0x16cc0a880af13ba))) (q (q (w 0x243c02780110002 0x1bc4eb806f13b6 0x13e0948f3e8023 0x2f9a037c12901a9) (w 0x1a641b9868f05ce 0x20ec3d981a880ff 0x1994363811504f2 0x343c230863d0ad2)) (q (w 0x22ec210866f0b32 0x1fc4ca86df01b2 0x252c19189871206 0x1a6460e407f92ca) (w 0x385c1418904811f 0x349c45d82ad19d2 0x23c4ca86df01b2 0x1fc56285c30a1e)))) (q (q (q (w 0x264c4c389030002 0x1fe4b2894b0646 0xf5c0bc8f7f17ad 0x1fc3bf85750252) (w 0xe47c2894b00ce 0x26144c9800103c2 0x146c482407f8022 0xd6457382250aca)) (q (w 0x15d40948112812b 0x252c03380950efe 0x1fc24d84a11f0a 0x26144c9800103c2) (w 0x1ac55b40678022 0x177c26984d505b2 0x219464f82b500c2 0x3e144a580ad08ba))) (q (q (w 0x2bc4ca877f0aea 0x240c000806702a2 0x26144c98965130e 0x46008898f0022) (w 0xb1c307881d004d 0x385c17386ba804f 0xf0440283a3066a 0x1ca40d740678a52)) (q (w 0x159477387950292 0x162c28785c71842 0x1094013806708a6 0x28446928942804f) (w 0x17cc2f88dcf119e 0x5f41a440678c1e 0x251c4be896311a2 0xbcc21987c5158e)))))))) (q (q (q (q (q (q (q (w 0x17c4337821d0a92 0x173c30785ed0be6 0x8c66a809280d7 0x22b439488ce8047) (w 0x8c508823b0dca 0x4a4191803900ce 0x8e3bf897b12c2 0x15e42f380e716d5)) (q (w 0x5ec04b84db0f86 0x86405d8c5d0166 0x25bc10e88b90376 0x25f436f812911fe) (w 0x6b43c28aa880cf 0x1ca41bd889700de 0x20a033c97d00ce 0x4a403387bf00f2))) (q (q (w 0x1ac3bf89491b0a 0x78476180270046 0x5ca033c0010022 0x33e435b8b1101e6) (w 0x2dec124840d164a 0x152c27a85c7037e 0x33543a286310a7a 0x1a6445f808f168e)) (q (w 0x13c468406f8e72 0x2e2027c8b71282 0x7b41fc82f505ee 0x1b7c27a85a110de) (w 0x23ec00f89630c62 0x874027817d0692 0x34fc26d81bc809f 0x1eac1d983231e7e)))) (q (q (q (w 0x1bc0278729018a 0x1dfc011806b00ce 0x7840008011004e 0x33145de40239d86) (w 0x171c1d4842f0942 0x10b43188c890b92 0x19e0118976809f 0x8740be834912b9)) (q (w 0x17cc2f8806b9196 0xdfc1a440798002 0xc9409e407f92ba 0x5e403f80c50472) (w 0x13e216804f0c6a 0x3ab203fcf3f1415 0x165423385650a36 0x1fc08a86571996))) (q (q (w 0x1ac0628ce9072e 0x1e402780010022 0x2824000801100ce 0x16a027cec30046) (w 0xe5c19189b30026 0x13c3bf897712ba 0x476180231412 0x4a41cb807e8027)) (q (w 0x25dc009806b018a 0x8c504804f0efe 0xf6a009c0111d86 0x19042f68a290632) (w 0x79417485488047 0x13e30785ed0cde 0x2ea428a8dfd01b9 0x13c212405b8c82))))) (q (q (q (q (w 0x190408583050a52 0x1224707404f80b6 0x22d4193833f0c62 0x38a033c6410be2) (w 0x1ae0f0821d1a6a 0x1f0c1d787ef1dc9 0x3ab401c8299050a 0x147c011806b19d2)) (q (w 0x13c03383db09fa 0x42c3bf80ad00b6 0x40098ec30c82 0x263a009c01103c2) (w 0x7840008011004e 0x1b9445d40238026 0x16cc2f98a6b004f 0x15ec04640678c32))) (q (q (w 0x4a44c988990f56 0x9c4ca406b9296 0x19c0f0806f0e52 0x263c4b2894b0646) (w 0x8c3bf812900d6 0x440008f851296 0x3e12011c01312ca 0x13c4c740278026)) (q (w 0x40088023004e 0xda008c01303c2 0x4e2e78085104e 0x33544a28d830771) (w 0x2c425b81648047 0xf1439887150582 0x1b7c52d8295128e 0x8c01b82df07ce)))) (q (q (q (w 0x2b1c3e188430026 0x6cc4eb80390f6e 0x2b2c1918c6d0f5a 0xcc4708ec30102) (w 0x243c0038edb0696 0x440f0820f139e 0xe470582728027 0x28a419a8a2b08ca)) (q (w 0xf6c28f85bd175e 0x3b6c21085f70bfa 0x182443640238c82 0x2441d2835b0772) (w 0x9e320802d0082 0xcfc14b84651609 0xc1430e802700b6 0x275c020864102a2))) (q (q (w 0x8c67482871222 0x3b6c4fc81fb0002 0x1c10781e114a6 0x1112009c0130022) (w 0x8e0fd81e10d9e 0x78403a85f3045e 0x4e00080110026 0x21743f788110355)) (q (w 0x1ae434a872f10aa 0x5bc497819d060e 0x13cc7c280810252 0x265407286df0cde) (w 0x294c2e784210bfa 0x23844c2857503c2 0x34bc6a04027800e 0x20a2016ccd5128a)))))) (q (q (q (q (q (w 0x6c40ec80f7008e 0x67408485c7028a 0x1c0fd802d02de 0x9c4c28a5313f2) (w 0x4c4c981e11966 0x4c4c780010022 0xf6c28f816e804f 0x5ba016c5f70bfa)) (q (w 0x32cc000802d050e 0x4c008898503c2 0x8c4c74027804e 0x7840098cb30be6) (w 0x4601380010022 0x256c4ea81f30221 0xe5c77840138efe 0x8744ad8a03140a))) (q (q (w 0x9ec0098d0f06e6 0x3b0c00085cf0022 0x92a013c01113fe 0x343c009827b0cde) (w 0x10844ff801104f6 0x3c5c0088001004e 0x2f12009c01103c2 0x9ec6878b9d048e)) (q (w 0x1dfc2ba8110804f 0x9c0448a04805b 0x256c1918397005a 0x280c4ea89751d86) (w 0x4c008800113fe 0x4e00881e11e2e 0x2fe4170857d07d1 0x4c4c6402d80c2)))) (q (q (q (w 0x4450140138022 0x1094570802a806f 0x444ba402b8bfa 0x96412d84e88083) (w 0x14642fe82871dbe 0x347c2b680cc808f 0x229c3c08811084e 0x23541d387c30f96)) (q (w 0x784464817d07ca 0x119c015404f872e 0x784027810b008e 0x4940f7402b816e) (w 0x11ca023c0b5068e 0x2ec0f681250242 0x278c48b802d008e 0x1e041f3839717f2))) (q (q (w 0x3d3c3e588110f86 0xae05b802b140a 0xac3bf8575021d 0x440098ec30082) (w 0x444ea80370002 0x78478b801113fe 0x1bdc71d40138022 0xae3a287430d4e)) (q (w 0x380437b81c7067d 0xac61e886b1c76 0x2632015c3730096 0x183a009c0110026) (w 0x4c00085f10e06 0x136c22a402d8022 0xc8c1cb81bb0252 0xf7c501897512b6))))) (q (q (q (q (w 0x1dfc27e853d1756 0x2e740138bc5094e 0x4c76180110002 0x5f44644037805a) (w 0x280c4ba895b0692 0x3b0c0088037043a 0x1066e38430806f 0x2eac5e2853d094d)) (q (w 0x2812013cb9d004e 0xf7c01389751e7e 0x1ca43d586570082 0x4c0008037018a) (w 0x27fc0168ec30022 0xba404340278022 0xb629488d7067e 0x1d146548c3d1025))) (q (q (w 0x1134352802b16a6 0xf042b6804b005a 0xae2f88e590a52 0x14643f786910efd) (w 0x3d3c3a687c309fa 0x256c50283971952 0xf042b68a0312ea 0x2314307833f0a52)) (q (w 0x44212802b0e06 0x40138ec30026 0x263400889ff03c2 0x8c4ff40278022) (w 0x9c0f083630be6 0x600880010026 0x4322841f1c21 0x44fa800112b2)))) (q (q (q (w 0x33e4134840c8027 0x23dc59f82970b82 0x22fc34c85e30136 0x9e00089728047) (w 0x32c4e980cf0445 0x8c1798301060e 0xec45a836b03c2 0xa2470880d30026)) (q (w 0x2d0c15686990d16 0x8e01380010c8a 0x172c180805d13f5 0xa2401185fd19aa) (w 0x43228e111686 0x44fa80130076 0x4c00089f68027 0xe5c20f89588027))) (q (q (w 0x27ec36f80390166 0x8e4b989fd07ce 0x256407c83970181 0x3b0c1f389df1226) (w 0x27ec4e9802305ae 0x4c000897313fa 0x8e00089fa8027 0x2292015c00113e9)) (q (w 0xde463802d8e52 0x7443a284411d8d 0x3ae2020c2b90d32 0x103429e8f19037e) (w 0x2d1c66a808f0c62 0xfec34680410262 0x2d0c53d8bb91ae2 0x432286991c22))))))) (q (q (q (q (q (q (w 0xac00089fd0026 0x10c2015c00113ee 0x11e34a8041826a 0x1052025c3a11149) (w 0xd4c0db82cd031e 0x1c4c27a84790492 0x28e45638a230c62 0x14bc32684b70c6a)) (q (w 0x1f0c3e287c70b9e 0x2f405980410ada 0x18640f0804b09ce 0x1b2025c3e70dbe) (w 0x93c1e8404f987e 0x1cc439984b70446 0x1b7c31587c5158e 0x1861cf839d07ce))) (q (q (w 0x1e2c0f08af911e1 0x1cc4121885f00cf 0x1aec2b686950c72 0xbcc1f386df00da) (w 0x94412986c680d7 0x1ccc25b82cb0f1e 0x19c41d885f0e62 0x784030806b09ea)) (q (w 0x9c02583e70dbe 0xe7400080130056 0xb2030c023073e 0x13d406f402d829a) (w 0x173c3c0804f15f2 0x18405e80b30f86 0x9c1f3804b005a 0x40f080230dbe)))) (q (q (q (w 0x44fb802b0026 0x82009c0011316 0x17ac33f40218116 0x1cc2011cedd0d32) (w 0x14a2015c64f0c9a 0x3bfa016c13118f6 0xc0444e805d003e 0x1d146df86cd081a)) (q (w 0x1a6401f8cd5168e 0xfe4fa82890072 0x40a025c39712b1 0x205436e87cd017e) (w 0x32a426f82b51462 0xfc3bf85750096 0x274c34c8039014e 0x40098ec313ea))) (q (q (w 0x23ec010886e807f 0x4a409181270f9a 0x2f5c5ec88150c9e 0x32a426f82b51462) (w 0x12342fa40218aea 0x31ec01683c10802 0xfc4fa802d8d32 0x27ec4fb80130002)) (q (w 0xfe00089fd0002 0xaea011c5190045 0x15d4010804f82f2 0x10c4011877f015a) (w 0x31c44e98099019e 0x12c34c802d0072 0x9c4fd89f51d86 0x27dc009803f0002))))) (q (q (q (q (w 0x8600089fd0002 0x63c010872b0659 0x8e01380011386 0x98419583a7006d) (w 0xc3ce87a7055e 0x38402b8059034a 0x28e443383c904a2 0x31cc55987c30032)) (q (w 0x274c20f804b017a 0xe44e1818f0046 0xf9c009800113f6 0x44fb80270042) (w 0x385c05286168007 0x2c5b18063164a 0x173c62a400b8a32 0x5e418d847d0db2))) (q (q (w 0x6628c80bb06ea 0x15b4210843b1795 0x184c5b78d1119f2 0x2dc00c81150ab6) (w 0x6cc1f381e10a32 0x1f1456387c31472 0x13c05d4019817a 0x643bf80ad0aea)) (q (w 0x274c761804b017a 0x8400189fb07ce 0x27d40008013004e 0x8f474e40238002) (w 0x7bc0bc8af90f46 0x1dfc3c080ad0176 0x12c05e80190f86 0x44fd8039083e)))) (q (q (q (w 0xc013802107ce 0x27d401181e10026 0xe000898b0002 0x81c100803713ed) (w 0xc000820f13a6 0x20ba000c0011316 0xe4ee888b1cf6 0x29b422486fb052d)) (q (w 0x7e458940138d32 0x3df45378bcf1be2 0xc5a00cc66d1c1e 0xb6c5e78af505d2) (w 0x8e61189068043 0x9e37983b50e45 0x642016c6fb067d 0x1aec35e869b0cee))) (q (q (w 0x12e1838297007f 0xfb2027c699188d 0xfd202bc8530b2e 0x171c2e48b910936) (w 0x1c242b2405980ae 0x1766ad81e707ea 0x152030ca290b91 0x165c305405587fa)) (q (w 0x2b3a031c44d089e 0x2bfa033c50f0b1a 0xff476c406b8b2e 0x1f82036c5190dde) (w 0x30241da8d7d0d4e 0x7c1558df103f2 0x11c6be406f8cda 0x7e41f3838f0dba)))))) (q (q (q (q (q (w 0x7c4b18df11882 0x1c9c38f8bda803f 0x9e427e8cf6808f 0x201c3328561022a) (w 0x3b3a03ac67308c2 0x153435087250386 0x1bec5538c890a1e 0x1e61b9833f0706)) (q (w 0x22d41fa88b50396 0x1e54773825a8103 0x3cc42b28c210a8e 0x19cc19f40838a1e) (w 0x3932041c083172e 0x10943a68e65030e 0x146433688590d56 0x42c320806300aa))) (q (q (w 0x18e499825a80ab 0xc1c6e78c37077d 0x143c22b40898cda 0x319a045c5650ad2) (w 0x5044eb408d8de2 0x2462ee8850811f 0x13ea024c5fd0091 0x2752049c6371736)) (q (w 0xfd402340298052 0x25628d81b4808f 0x172427e8d031679 0x2543e084a10b86) (w 0x146c3ca8564812f 0x25e52780968133 0xe204dc2b10071 0x35c401c409d85da)))) (q (q (q (w 0x29e6ed8038814b 0xe2054ce0b0071 0x362c01c40ab9496 0x2be6e78038815b) (w 0xe2058cd530071 0x7e401c40b7923a 0x2fe0c380388173 0xe2060c2150071)) (q (w 0x84c01c40c5887e 0x32e06980388193 0xe204fc09f0071 0x22401c40cd9b06) (w 0x1be03780388113 0xe200fc01f0071 0x1c47040398096 0x33e33b833e8097))) (q (q (w 0xb6339802d0e49 0x1902004cdbf0011 0x12a069c63d1c86 0x238c50680b303c6) (w 0x23aa06ac8f507ce 0x35e7668f230002 0x1ce2ba80730569 0x3a2206ec3950539)) (q (w 0x219a06fc3531472 0x7d2070ca471536 0x28e440887c310aa 0x33c39340e38f7a) (w 0x40a046c459011a 0x1db4067c3df0dfa 0xab464a83c5008a 0x187434c8b430706))))) (q (q (q (q (w 0x2bfc033833e81cb 0x3aa464a40e787ea 0x187434c8b430706 0x19e437f87dc81d3) (w 0x1c9457f8727067e 0x3cfc1c780d10ada 0x39c4fe80250252 0x274c4c588eb01d2)) (q (w 0x29406b8f2312e6 0x27dc322861d06d6 0xd02052cf2302ea 0x274c47589c3031e) (w 0x3c8c0ba80a512e6 0x1db40678432814b 0x32543e182f3008a 0x2d0c07283831472))) (q (q (w 0x3cfa022c61d0d32 0x292067c395023e 0x68403140a59d9a 0x2e0ad810b0016) (w 0x18e2188aab18d9 0xb5435d81790995 0x1a6c24d82ad1d52 0x2d2072c44d1c2e)) (q (w 0xaec58a802b0ae6 0x9443c08ac71022 0x1f0c3e287cb02f2 0xe3c21880bb00c6) (w 0x9409480e5011a 0x3b3447589d30016 0x27dc0ad89fd07ce 0x262c06b80a506d6)))) (q (q (q (w 0x11a005c9731e46 0x3aa46df8e1706aa 0x3b74197803f020a 0x3b8c08585190072) (w 0xaa43768bd08057 0xdac005802b004a 0x23ac791898b13a6 0x35c4fb80a51d9a)) (q (w 0x1e0409b80768017 0x311c6af8a4907be 0x141434c86ef004a 0xdb40f5402b86d6) (w 0xf1c3e28783017a 0xb5c1f380e30c5a 0x270c0c7802b13fa 0x262c4b988eb0016))) (q (q (w 0x2947668f2313a6 0x3b340ba80d713ee 0x114144400b9e46 0x14f46068f188057) (w 0x1dc4625852900ce 0xac2c9806b0caa 0x1b9201cc6450646 0xdc10588eb0252)) (q (w 0x24401b4045914a 0x33c02289c30a06 0xac4fe8039004a 0xdac09d89730646) (w 0x191400589f701ae 0xe6164804e8057 0x60c1798695043d 0x21143b8803f0b9e))))))))) (q (q (q (q (q (q (q (w 0xe479185931126 0x1e0411e816a807f 0x10c449587c3118e 0x234452404586d6) (w 0x394022838f072a 0xe44fe83e7092e 0x11676689b90252 0x1e0c1d38cad006d)) (q (w 0x384523818f0636 0xfc01280451386 0x262c4dc89fd07ce 0xe41b58f231d9a) (w 0x35c4fb800b0056 0x10dc0fb402b92e6 0x27dc005802b03f6 0x23ba005cf2301ae))) (q (q (w 0x3b34791800b0022 0x23cc59580d48057 0xe65438072806f 0x334007840917f5) (w 0x3e46e88f30076 0x293458585cf012d 0x139c3e180b30ada 0x2cac01b8f4f07ce)) (q (w 0x23cc5a4800f11ea 0x239419188dd06d6 0x1a6401c87be801f 0xe62ba84e711ea) (w 0x385c15e82d1067d 0xf1413c82ad079a 0x3aac0d98a3914b2 0xd243e1811502f2)))) (q (q (q (w 0x22c41f288d5027e 0x2d2401c8025001e 0xc8c46e836b11e6 0x2140b4400f91ca) (w 0x1f5c0a240398076 0x5401c8037033a 0x294c76d809f1e36 0x2d24472800f000e)) (q (w 0x3e46e836b11e6 0xec30380cd02d1 0x161c25b80de802b 0x10405987c30a5e) (w 0x2cac7a783e709ce 0x1ca4447801511ea 0x37da00ac32311e6 0x1e6c3cf80fd04be))) (q (q (w 0x28e452c801d045a 0x1f0c0c281810366 0xf9446a813f0692 0x234c47980151162) (w 0x2bc2d740158646 0x1c0fd82ff09ea 0x1ca44738e74803b 0x3c00a81fb003a)) (q (w 0x23cc5a488db11ba 0x3c8c005801106d6 0x2df2007cecd0056 0x34ea00aced50bfe) (w 0x2c79180111d9a 0x2abc1bb400f801e 0x1bec32c8c008023 0x762cd878914ee))))) (q (q (q (q (w 0x3022015c4591815 0x2f4201bce7d009a 0xac01b80398ada 0x2b40f8812901e2) (w 0x20401288b50162 0xdac791800f0016 0x374454403f91de 0x25dc228818f0646)) (q (w 0x2c00780f1138e 0x271c0b68976808b 0x11e0078c0b0ada 0x3c8c74380db112d) (w 0x4a40cd404d804a 0xdac022804f804a 0x2c4005800f015a 0xfe0f8803f11de))) (q (q (w 0x4a4078803918f1 0x223a01cc00b001e 0x9401c8bfb0056 0x2c40568081116a) (w 0xdac791800f0016 0x584281829e80cf 0x132039c7eb121a 0x11c2b68b4102da)) (q (w 0x94094807318f2 0x2b41b58f23008a 0xe3c058800b001e 0xe3c1ca806711de) (w 0x1e201fc1f1007e 0x3c79183f500ea 0x119c03240458016 0x10c58b825b1b7e)))) (q (q (q (w 0x126c0658b5304fe 0x2c022869f0bf2 0x25da021c63d001e 0x19cc41d87210736) (w 0x1a8404d83830156 0x3c015845901e2 0x15b406840478016 0xdac0128129009b)) (q (w 0x19cc350838280cf 0x19c01b8c0901e2 0x4a4781863d008e 0x7c401f8043004a) (w 0xdac791800f0016 0x16941de80a0806f 0x3c0c01b867500ca 0x3c005803f0086))) (q (q (w 0x19cc0268726806f 0x11e09486a10706 0xe433a85a500c9 0x2c01b838f008e) (w 0xdac01281f1001e 0x23bc01f80431e06 0x39f407f8f30806f 0xe637e83f51a0e)) (q (w 0x1a7c3a083df028d 0x2c00786fd0072 0xf7429d8f308073 0xfd4683833f0df6) (w 0xc8c36e8b0c808f 0x13044bb83dd1c42 0x26c3478047097a 0x18f4005800f0d42)))))) (q (q (q (q (q (w 0xfd46c0833e809b 0x22a42cd8c4880cf 0x25dc0c7832301ba 0x1ce007800b138e) (w 0xe3c1ca801d1151 0xe40398dbf009a 0xfc027800b001e 0x761b581f1006e)) (q (w 0xb622c802d0e4d 0x7c401b81b90039 0xac34f8740803b 0x312201bc6fd0812) (w 0x23ba01cc0651916 0x112200ec9d7003a 0x33453688770dfa 0x74336803b0d32))) (q (q (w 0x11200ec00b001e 0x3c79180810c7a 0xa6c2d2403f8016 0x11633a86630cc2) (w 0x1361fa8d0700cd 0x2fea00ececd0039 0x3b6c01b8d41041e 0x3b3405680b113f2)) (q (w 0x74005800f1e46 0xb45b48e4e809f 0xdc0038f030092 0x1a8404d82a6805b) (w 0x20e43fb80391b7e 0x5640168f2501a6 0x294c4fc8edb006e 0x3c7918ecd0066)))) (q (q (q (w 0x13c00e804b0016 0x4c00b402d93ae 0x3c8c00e802d0cda 0x22009c00b001e) (w 0xf0c0228e7d0f26 0x17c445a80811322 0x129434940099e46 0x19cc1a6400d801a)) (q (w 0x3437e8e7d0e42 0x172a006c3c3008a 0x180c5ac8b53015a 0x2c4004800d0d3e) (w 0x2d4c34f83c28013 0x2ef419f400d9cfa 0x2eb4318829b0df6 0x5e33a83c30ffe))) (q (q (w 0x35e402181990819 0x36fc00b87d51a66 0x17c400680091e46 0x5e007800b0026) (w 0x1eb441a8eb10d8d 0x35141c78279044e 0x30243938025177a 0xf0c01f86730c62)) (q (w 0x1b7437d849b067e 0x9ac01d83dd162e 0x18f479185f1002e 0x2c00780130012) (w 0xac038401786d6 0x34301834d0786 0x47c00d400d9b7e 0x116c4e389771152))))) (q (q (q (q (w 0x3124012829b0cca 0xf0c02687ff0556 0x5c1b580130012 0x76005800f0cea) (w 0x25dc47786570661 0x312434782ad138e 0x5c2c98b87002a 0xf7c34f867500a6)) (q (w 0x9b43018d79081a 0x4c004800d003a 0x3c8c1b5800b001e 0x271c00d8976802b) (w 0x3c0058c490dda 0x116c0ca836b004a 0x1fdc33a805300ca 0x1b7401280f51072))) (q (q (w 0x74301869f0e7e 0x4c004863d002e 0x3b34007836b0016 0x2c0078009001a) (w 0x360098f2306d6 0x3600680070029 0x3be400ac71d1d45 0xa0460489c712ee)) (q (w 0x1d1431886dd07be 0x9ac7918b6907ba 0x941e186a10076 0x2400b800d008e) (w 0xdac005800f0026 0x140c38e85b68037 0x271c4bb88391d9a 0x19cc39086dd01ea)))) (q (q (q (w 0x6c2e78607069a 0x18f41e18047004a 0x2c00780130012 0x3401d801706d6) (w 0x25dc76680148013 0x1b745c38025138e 0x2da41ee8b1707be 0xec00486031af2)) (q (w 0xdac0098017001a 0x352c4f74009801e 0x7ec0038a5313f2 0x108453488ba801b) (w 0x3ac2ae838f0dca 0x22c3928ead022a 0xcfc05483f50712 0x2fbc2bb88a88027))) (q (q (w 0x32c200ac38f076a 0x116429c8ab70b5a 0x4a400a87250ada 0x23bc1918013004a) (w 0x344eb8a0b12ee 0x2b7422d833f0dfe 0x172c331866703ca 0x3b34056809d1d52)) (q (w 0x36c435682ad0d16 0x24007836b1e46 0x2cf412a400d8016 0x15c1fa80590132) (w 0x33f4330821b006a 0x24007800d0cda 0xe2412b400d8016 0x1845148ac5167a))))))) (q (q (q (q (q (q (w 0x187424d8b591ade 0x36004800b001a 0x4e04a8a4f04b5 0x55200ac3f50105) (w 0x1c9c3928dbf0ce6 0x22a41c784591892 0xf9c107823b00c6 0x25dc4c788ef0646)) (q (w 0x3c8c76689d71416 0x240068015004a 0x5e1b5800b001e 0x35f45ae8f1b09f1) (w 0xd846df401b8f6a 0x15b46248df11882 0x110c09480d1112e 0x25944b688db0066))) (q (q (w 0x76007800b1e46 0xae5c883ed0b85 0x107405780211091 0x1a0c01587d30c5e) (w 0x5c00a866d0036 0x2c004800f1e46 0x166c0094017801a 0x263c477823b1152)) (q (w 0x3c8c7668a0b12ee 0x4e004800b001e 0xc8c00dc12902b9 0x3b34505897711de) (w 0x4c0128ef30bf6 0x34004836b0196 0xf9c5844013802e 0x282c4bb898f0646)))) (q (q (q (w 0x132427e85c902f2 0x2479180130e9a 0x5c24d800d0c7a 0x385c7548d5a801b) (w 0x2c0078017001a 0x23bc1718f42801b 0x244bb89c713ae 0x5e00680139d9a)) (q (w 0x275c4c7820f07b1 0x1a200bcf23002e 0x30c0ec40219d9a 0x3245e7854b03ba) (w 0xfd419f80b91882 0xf2015c06b00ae 0x2e5c179856d0b36 0x19b401584531ab6))) (q (q (w 0x17540d3821d07be 0x7410d402b9e46 0x13440bc802b004a 0x3c005836b11b6) (w 0x17547918965002e 0x25ac004897d12da 0x71200ececd001a 0x26144ca89830796)) (q (w 0x2e5a015cf2311ba 0xb633680c90062 0x15b422c80bf0005 0x37458188af005a) (w 0x27744e68e7b09a2 0xc8c005801711ea 0x24006802b003a 0x26a40684003801e))))) (q (q (q (q (w 0xb42b6859b004a 0x36411d88c1113e 0x26fc47189bd1216 0xe02018c32306d6) (w 0x53c53b40338baa 0x28e445080250f86 0x2394433823b01c2 0xac00180310066)) (q (w 0x19b4006800906d6 0xc8c007800b002e 0xb2001cecd003a 0x27e476d80bf08b2) (w 0x3c8c0018ecd14a6 0x3c00580170012 0x31241da88768007 0x2e5a006c4591be2))) (q (q (w 0x19b4006859b08a6 0x12843518014802f 0x25452782670152 0x23bc11d88a90b36) (w 0x282c4c7809b1d9a 0x3c004800312ee 0xf3a00acf230016 0x98c22e82f906ca)) (q (w 0xe4c48d89e701f2 0xc8c09480630722 0x9415f83d907ce 0x275c505836b002a) (w 0x240018977131e 0x3522009c0131e46 0x2c0078013020a 0x1d22009c0210006)))) (q (q (q (w 0x35245ae830d19f6 0x2c007801305b6 0xe32001c0030012 0x12d431a8a83068a) (w 0x1fa009c5f31012 0x3ab41ca84ff022a 0x33a42c98099027a 0x5600982390be6)) (q (w 0x1f541e18ded0c61 0x17cc009823d002a 0x32c60b80828027 0x25452787fb0152) (w 0x5630c8593081e 0x8ec00a801b0049 0xc8c0098a0b11de 0x3c005836b12ee))) (q (q (w 0x4e0f880030012 0x282c47783e7028d 0x4c0f8800912ee 0x28c13240139d9a) (w 0x170c0b1802f00be 0x19412486850d06 0x3c400680ad0536 0x3e2405c8d491afa)) (q (w 0x152c31884f51e46 0x190c6f88361172e 0x245758b9100a2 0x19b4001848500a6) (w 0x3b34005800f0026 0x5676681d50027 0x19b42428aeb00a1 0xc00981fb002a)))))) (q (q (q (q (q (w 0xe005800f0012 0x1a54393838f0081 0x149c19f8ad50ce6 0x3c436e849b0136) (w 0x190417582b31d6a 0x31450583e7014e 0xf4c4bb898f00b6 0xdac0058003001e)) (q (w 0x65c50e40099e46 0x2404789c71416 0x3c1e98f23131e 0x375c4bb807b06d6) (w 0x26766800b0006 0x375c0f8820f13ad 0x3b34004800b0006 0x17cc40480928027))) (q (q (w 0x3b3475a83630936 0x3c8c0538013000a 0xc00481fb0c82 0x8a002c00b001e) (w 0x1bc4193833f08fe 0xbac1598a2b067a 0xc32080050cda 0xe1b5800b001e)) (q (w 0x27fa002c59b0129 0xc4fa40098006 0x3c8c001898c8017 0x3c8c00088ec801f) (w 0x1412009cecd0006 0xe3c70d401580da 0x21dc13c86fd1a56 0xec13d80ad0cc6)))) (q (q (q (w 0x4458c401b8cda 0x464b68897023e 0x3cec3d88e07113d 0xfd401280110036) (w 0x167431786b30d4a 0x15b4240838f076a 0x1bf46d68c411c36 0x2dc13c845b10ee)) (q (w 0xdac13d86630cc2 0x4c336803b0006 0xc4ba40118012 0x14e43178ad28037) (w 0xc6c13c8a79010e 0xe3c56d8c6d1bde 0x54012866d1b86 0x171c063401d86d6))) (q (q (w 0x14ac23785cf0962 0x188c313817909fa 0x291c5fa86910aaa 0x1ec43af87f71022) (w 0x3c094892b003a 0xec3958ecd0202 0xe3c56d856d0e1a 0xdac00a802513aa)) (q (w 0x446e180030036 0x4c004800b0cda 0xf0c00681fc801f 0x3c005866d18de) (w 0x2401d836b1e46 0xc014400f8026 0x4c40284015801e 0x7ec0098009002a))))) (q (q (q (q (w 0x1b4c5d04015801e 0x4433186610d1a 0x1c0fd800304f6 0x4c00a866d001e) (w 0x18bc0e340078012 0xf0c0974011889a 0x1bbc56d8011001a 0x3c00a866d000e)) (q (w 0x24791803b0026 0x3bf40af805c800f 0x9d42a4859304fa 0x3672006c66d1f06) (w 0x33cc64b8877004e 0x3e33682db0046 0x1f42a5823503bd 0x31040648b971576))) (q (q (w 0x46336859b002e 0x140088b911649 0x8ec10d88a70b36 0x24005801304f6) (w 0x26344768007140a 0x1600189751e46 0x2e43668d5b1789 0xd1408e40119882)) (q (w 0x6426f80110ada 0x94044800f0252 0x173c00280551cb2 0x25d40198381138a) (w 0x2814476898d13aa 0x24001836b1e46 0x3b34009800b000e 0x32002c0030052)))) (q (q (q (w 0x86c02885930172 0x36381827b10a6 0x15542968471066d 0x1dd42a9873102ae) (w 0x1f143e387ef158e 0x7ec1f3862b0f86 0x944538395023e 0x164c2d383430d2a)) (q (w 0x16c431b84ab0ada 0xbcc05c80c10f6a 0x32fc6a383c1067e 0x26344ba800d0a46) (w 0x19b40028703140a 0x1c00580130e1a 0x3c8c1b580030012 0x476188d88007))) (q (q (w 0x2572000c0031e46 0x2562002cec30006 0x4e2003c0031d86 0x3c8c76940098006) (w 0x3b0c4a4400b8006 0x3b0c037400d8006 0x3e00280031e46 0x2c0078ec3003d)) (w 0x40028003001a 0x212c7668009000e 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h39 h55 h59 h95 h97
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z780,(R Z4159 u53 53),Z780,Z780⟩,Z1539,Z2368⟩,⟨⟨Z293,(R Z3912 u51 51),Z293,Z293⟩,Z953,(R u98 Z1827 98),Z2699⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,Z1215,Z2070,Z3010⟩,⟨⟨Z624,Z4068,Z624,Z624⟩,(R u95 Z1372 95),Z2240,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R u1 Z104 1),(R u1 Z104 1)⟩,Z796,(R u127 (R u95 Z1598 95) 127),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,(R u82 Z1008 82),Z1898,Z2788⟩,⟨⟨Z524,Z4012,Z524,Z524⟩,Z1247,(R Z2112 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z653,(R Z4093 u53 53),Z653,Z653⟩,Z1413,Z2265,Z3525⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,Z820,(R u34 (R u1 Z1666 1) 34),Z2525⟩,⟨⟨Z393,Z3951,Z393,Z393⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2912⟩,⟨⟨Z554,(R (R Z4030 u23 23) u56 56),Z554,Z554⟩,Z1287,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z702,Z4126,Z702,Z702⟩,Z1442,Z2311,Z3613⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z894 18),Z1780,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u1 Z420 1),Z3970,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1121 82),(R u39 Z2013 39),Z2968⟩,⟨⟨Z599,Z4048,Z599,Z599⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨⟨Z724,(R Z4142 u51 51),Z724,Z724⟩,Z1501,Z2343,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,(R Z4163 u56 56),Z784,Z784⟩,Z1545,Z2374⟩,⟨⟨Z300,Z3916,Z300,Z300⟩,Z964,(R u98 Z1837 98),Z2745⟩,⟨⟨Z486,Z3996,Z486,Z486⟩,Z1222,Z2086,Z3016⟩,⟨⟨Z630,Z4072,Z630,Z630⟩,Z1381,Z2247,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,Z807,Z1617,Z2472⟩,⟨⟨(R Z352 u103 103),(R Z3936 u56 56),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1012 82),(R (R Z1904 u97 97) u103 103),Z2795⟩,⟨⟨Z531,Z4016,Z531,Z531⟩,Z1256,(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨Z660,Z4114,Z660,Z660⟩,Z1426,Z2269,Z3560⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,Z824,(R u34 Z1723 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z399,(R Z3956 u53 53),Z399,Z399⟩,(R u18 Z1088 18),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,(R u18 Z1297 18),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨⟨Z711,Z4130,Z711,Z711⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3617⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3898,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z903 82),(R (R Z1794 u97 97) u103 103),Z2647⟩,⟨⟨(R u1 Z426 1),Z3974,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1160 95),Z2051,Z2989⟩,⟨⟨Z606,Z4054,Z606,Z606⟩,Z1337,(R (R Z2221 u111 111) u123 123),Z3399⟩,⟨⟨Z735,(R Z4146 u56 56),Z735,Z735⟩,Z1510,Z2351,Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3762,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z788,Z4167,Z788,Z788⟩,(R u127 (R u95 Z1583 95) 127),Z2378⟩,⟨⟨(R u39 Z307 39),Z3921,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u18 Z981 18),(R u98 Z1841 98),(R Z2751 u125 125)⟩,⟨⟨(R Z509 u66 66),Z4000,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1226,Z2093,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z638,Z4076,Z638,Z638⟩,Z1395,Z2254,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,Z812,(R (R Z1629 u31 31) u64 64),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z377,Z3940,Z377,Z377⟩,Z1053,(R u34 Z1916 34),Z2898⟩,⟨⟨Z541,(R Z4020 u23 23),Z541,Z541⟩,Z1268,(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z667,(R Z4118 u51 51),Z667,Z667⟩,Z1432,Z2275,Z3578⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z403,Z3960,Z403,Z403⟩,(R u82 Z1103 82),(R u55 (R u39 Z1961 39) 55),Z2948⟩,⟨⟨Z584,Z4040,Z584,Z584⟩,(R u18 Z1305 18),(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨⟨Z716,Z4134,Z716,Z716⟩,(R u95 Z1476 95),Z2330,Z3632⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z910 82),(R u34 Z1803 34),Z2680⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1178 u119 119),Z2055,Z2994⟩,⟨⟨Z614,Z4058,Z614,Z614⟩,(R Z1362 u31 31),Z2226,Z3424⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4151,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1516,Z2358,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,Z792,(R u127 (R u95 Z1592 95) 127),Z2435⟩,⟨⟨Z328,Z3925,Z328,Z328⟩,(R u82 Z997 82),(R u39 Z1867 39),Z2781⟩,⟨⟨Z517,(R Z4008 u53 53),Z517,Z517⟩,Z1230,Z2102,(R Z3097 u64 64)⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,Z1404,Z2258,Z3498⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,Z816,(R u95 Z1638 95),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z385,Z3945,Z385,Z385⟩,Z1065,(R u34 Z1923 34),(R Z2908 u119 119)⟩,⟨⟨Z545,(R Z4026 u23 23),Z545,Z545⟩,Z1280,(R u98 Z2145 98),Z3221⟩,⟨⟨Z694,Z4122,Z694,Z694⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3593⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3875,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2623⟩,⟨⟨(R u1 Z408 1),Z3964,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1114 82),(R u55 (R u39 Z1974 39) 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z593,(R Z4044 u51 51),Z593,Z593⟩,(R u82 Z1322 82),Z2198,Z3327⟩,⟨⟨Z720,Z4138,Z720,Z720⟩,(R u95 Z1484 95),Z2335,Z3639⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3908,(R Z272 u2 2),(R Z272 u2 2)⟩,Z917,(R u34 Z1813 34),Z2691⟩,⟨⟨(R u65 Z449 65),(R Z3982 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1205 u23 23) u56 56),(R Z2059 u103 103),Z3001⟩,⟨⟨Z618,Z4062,Z618,Z618⟩,(R (R Z1367 u31 31) u59 59),Z2231,Z3439⟩,⟨⟨(R Z772 u111 111),(R Z4155 u51 51),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1534,Z2363,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3739,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z781,(R Z4160 u53 53),Z781,Z781⟩,Z1540,Z2369⟩,⟨⟨(R Z294 u66 66),(R Z3913 u53 53),(R Z294 u66 66),(R Z294 u66 66)⟩,Z961,(R u98 Z1828 98),Z2732⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,Z1216,Z2076,Z3012⟩,⟨⟨Z625,Z4069,Z625,Z625⟩,(R u95 Z1373 95),Z2241,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,Z797,(R u127 (R u95 Z1599 95) 127),(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R Z348 u103 103),Z3933,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1009 82),(R (R Z1899 u97 97) u103 103),Z2789⟩,⟨⟨Z525,Z4013,Z525,Z525⟩,Z1248,(R Z2114 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z654,(R Z4095 u56 56),Z654,Z654⟩,Z1414,Z2266,Z3546⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,Z821,(R u34 (R u1 Z1668 1) 34),(R Z2537 u97 97)⟩,⟨⟨Z394,Z3952,Z394,Z394⟩,(R u18 Z1082 18),(R u98 Z1942 98),Z2922⟩,⟨⟨Z556,(R Z4031 u23 23),Z556,Z556⟩,Z1288,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z703,(R Z4127 u51 51),Z703,Z703⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3614⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 (R Z900 u2 2) 18),Z1781,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u1 Z421 1),Z3971,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1126,(R u39 Z2016 39),Z2969⟩,⟨⟨Z600,Z4049,Z600,Z600⟩,(R u82 Z1331 82),(R Z2218 u111 111),Z3341⟩,⟨⟨Z725,(R Z4143 u53 53),Z725,Z725⟩,Z1502,Z2344,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R Z4164 u56 56),Z785,Z785⟩,Z1546,Z2375⟩,⟨⟨Z302,Z3917,Z302,Z302⟩,Z970,(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z489,Z3997,Z489,Z489⟩,Z1223,Z2088,Z3017⟩,⟨⟨Z632,(R Z4073 u51 51),Z632,Z632⟩,(R u95 Z1384 95),Z2250,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,Z808,Z1618,Z2474⟩,⟨⟨Z353,Z3937,Z353,Z353⟩,Z1021,Z1905,Z2804⟩,⟨⟨Z532,(R Z4017 u23 23),Z532,Z532⟩,Z1259,(R u34 Z2122 34),Z3177⟩,⟨⟨Z663,Z4115,Z663,Z663⟩,Z1428,Z2270,Z3572⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3862,(R Z190 u66 66),(R Z190 u66 66)⟩,Z826,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z400,(R Z3957 u56 56),Z400,Z400⟩,(R u18 Z1089 18),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z564,Z4035,Z564,Z564⟩,(R u18 Z1299 18),(R u98 Z2163 98),Z3317⟩,⟨⟨Z713,Z4131,Z713,Z713⟩,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3618⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3899,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z906 82),(R (R Z1795 u97 97) u103 103),(R (R Z2670 u51 51) u56 56)⟩,⟨⟨(R u65 Z434 65),(R Z3975 u51 51),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u95 Z1163 95),Z2052,Z2990⟩,⟨⟨Z611,Z4055,Z611,Z611⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3412⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4148,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1513,Z2354,Z3704⟩⟩⟩,⟨⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z789,(R u127 (R u95 Z1586 95) 127),Z2379⟩,⟨⟨(R u39 Z309 39),(R Z3922 u23 23),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z982 18),Z1850,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z510 u66 66),(R Z4005 u51 51),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1227,Z2094,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z643,Z4077,Z643,Z643⟩,Z1399,Z2255,Z3493⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,Z813,(R (R Z1630 u31 31) u64 64),(R Z2483 u111 111)⟩,⟨⟨Z378,Z3942,Z378,Z378⟩,Z1058,(R u34 Z1917 34),Z2901⟩,⟨⟨Z542,(R Z4023 u23 23),Z542,Z542⟩,Z1271,(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z668,(R Z4119 u53 53),Z668,Z668⟩,Z1433,Z2276,Z3579⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3868,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z404,Z3961,Z404,Z404⟩,(R u82 Z1107 82),(R u55 (R u39 Z1964 39) 55),Z2958⟩,⟨⟨Z588,Z4041,Z588,Z588⟩,(R u18 Z1306 18),(R (R Z2193 u47 47) u59 59),Z3323⟩,⟨⟨Z717,(R Z4135 u51 51),Z717,Z717⟩,Z1478,Z2331,Z3633⟩⟩,⟨⟨⟨Z244,Z3903,Z244,Z244⟩,(R u82 Z912 82),(R u34 Z1810 34),Z2681⟩,⟨⟨(R u65 Z443 65),Z3979,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,Z2056,Z2995⟩,⟨⟨Z615,(R Z4059 u51 51),Z615,Z615⟩,(R (R Z1363 u31 31) u59 59),Z2228,Z3432⟩,⟨⟨(R u95 Z753 95),Z4152,(R u95 Z753 95),(R u95 Z753 95)⟩,Z1529,Z2359,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,Z793,(R u127 (R u95 Z1594 95) 127),Z2448⟩,⟨⟨Z329,Z3926,Z329,Z329⟩,(R u82 Z998 82),Z1886,Z2782⟩,⟨⟨Z518,(R Z4009 u56 56),Z518,Z518⟩,Z1235,Z2103,Z3111⟩,⟨⟨Z650,Z4085,Z650,Z650⟩,Z1406,Z2259,Z3505⟩⟩,⟨⟨⟨Z146,Z3841,Z146,Z146⟩,Z817,(R u95 Z1640 95),(R Z2487 u128 128)⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,Z1069,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z547,(R Z4027 u23 23),Z547,Z547⟩,Z1282,(R u98 Z2148 98),Z3222⟩,⟨⟨Z695,Z4123,Z695,Z695⟩,Z1439,(R (R Z2302 u47 47) u61 61),Z3594⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3876,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R u65 Z866 65) 82),Z1746,Z2624⟩,⟨⟨(R u1 Z411 1),Z3965,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1115 82),(R u55 (R u39 Z1977 39) 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z594,(R Z4045 u53 53),Z594,Z594⟩,(R u82 Z1323 82),Z2200,Z3328⟩,⟨⟨Z721,Z4139,Z721,Z721⟩,(R u95 Z1485 95),Z2337,Z3641⟩⟩,⟨⟨⟨Z275,Z3909,Z275,Z275⟩,(R (R Z940 u23 23) u51 51),(R u34 Z1815 34),Z2692⟩,⟨⟨(R u65 Z450 65),Z3983,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1211,(R Z2060 u103 103),Z3003⟩,⟨⟨Z620,Z4063,Z620,Z620⟩,(R u95 Z1368 95),Z2233,Z3445⟩,⟨⟨Z777,(R Z4156 u51 51),Z777,Z777⟩,Z1535,Z2364,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z782,(R Z4161 u53 53),Z782,Z782⟩,Z1541,Z2370⟩,⟨⟨(R Z296 u66 66),(R Z3914 u56 56),(R Z296 u66 66),(R Z296 u66 66)⟩,Z962,(R u98 Z1829 98),Z2733⟩,⟨⟨(R Z483 u2 2),Z3988,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1217,Z2080,Z3013⟩,⟨⟨Z626,Z4070,Z626,Z626⟩,(R u95 Z1378 95),Z2242,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,Z804,(R u95 Z1600 95),(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R Z350 u103 103),(R Z3934 u51 51),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u82 Z1010 82),(R (R Z1900 u97 97) u103 103),Z2793⟩,⟨⟨Z529,Z4014,Z529,Z529⟩,Z1251,(R Z2115 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z657,Z4099,Z657,Z657⟩,Z1423,Z2267,Z3553⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,Z822,(R u34 (R u1 Z1669 1) 34),(R Z2538 u97 97)⟩,⟨⟨Z395,Z3954,Z395,Z395⟩,(R u18 Z1083 18),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z557,(R Z4032 u23 23),Z557,Z557⟩,(R u18 Z1290 18),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z705,(R Z4128 u53 53),Z705,Z705⟩,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3615⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z901 82),Z1782,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u1 Z423 1),Z3972,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1156,(R u39 Z2020 39),Z2971⟩,⟨⟨Z601,Z4050,Z601,Z601⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3372⟩,⟨⟨Z726,(R Z4144 u53 53),Z726,Z726⟩,Z1503,Z2345,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z786,Z4165,Z786,Z786⟩,Z1547,Z2376⟩,⟨⟨(R u39 Z304 39),Z3918,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z971 18),(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,Z1224,Z2089,Z3071⟩,⟨⟨Z633,(R Z4074 u53 53),Z633,Z633⟩,(R Z1391 u123 123),Z2252,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,Z809,(R Z1627 u31 31),Z2476⟩,⟨⟨Z363,Z3938,Z363,Z363⟩,Z1023,(R u34 Z1906 34),Z2805⟩,⟨⟨Z536,(R Z4018 u23 23),Z536,Z536⟩,Z1260,(R u34 Z2125 34),Z3196⟩,⟨⟨Z664,Z4116,Z664,Z664⟩,Z1429,Z2271,Z3574⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3863,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,(R u18 Z1094 18),(R u98 Z1950 98),Z2946⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,(R u18 Z1302 18),Z2166,Z3318⟩,⟨⟨Z714,Z4132,Z714,Z714⟩,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3619⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3900 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z907 82),Z1799,Z2678⟩,⟨⟨(R u65 Z437 65),(R Z3976 u53 53),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1166 95),Z2053,Z2991⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1344,Z2223,Z3415⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4149,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1514,Z2356,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,Z790,(R u127 (R u95 Z1588 95) 127),Z2380⟩,⟨⟨(R u39 Z315 39),Z3923,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z983 18),Z1852,Z2753⟩,⟨⟨Z512,(R Z4006 u51 51),Z512,Z512⟩,Z1228,Z2096,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,Z1400,Z2256,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,Z814,(R (R Z1631 u31 31) u64 64),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z380,(R Z3943 u23 23),Z380,Z380⟩,Z1059,(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z543,(R Z4024 u23 23),Z543,Z543⟩,Z1274,(R u34 Z2135 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z670,(R Z4120 u56 56),Z670,Z670⟩,Z1436,(R (R Z2297 u47 47) u61 61),Z3589⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3873,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z405,Z3962,Z405,Z405⟩,(R u82 Z1109 82),(R u55 (R u39 Z1968 39) 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z589,Z4042,Z589,Z589⟩,(R u82 Z1316 82),(R (R Z2195 u47 47) u59 59),Z3324⟩,⟨⟨Z718,(R Z4136 u53 53),Z718,Z718⟩,Z1479,Z2332,Z3635⟩⟩,⟨⟨⟨Z247,Z3904,Z247,Z247⟩,(R u82 Z914 82),(R u34 Z1811 34),Z2682⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1196,Z2057,Z2997⟩,⟨⟨Z616,(R Z4060 u53 53),Z616,Z616⟩,(R (R Z1364 u31 31) u59 59),Z2229,Z3434⟩,⟨⟨(R u95 Z756 95),(R (R Z4153 u51 51) u53 53),(R u95 Z756 95),(R u95 Z756 95)⟩,Z1532,Z2361,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,Z794,(R u127 (R u95 Z1595 95) 127),Z2450⟩,⟨⟨Z331,Z3929,Z331,Z331⟩,(R u82 Z1000 82),Z1887,Z2783⟩,⟨⟨Z519,(R Z4010 u56 56),Z519,Z519⟩,Z1236,Z2106,Z3112⟩,⟨⟨Z651,Z4087,Z651,Z651⟩,Z1407,Z2261,Z3521⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,Z818,(R Z1658 u128 128),Z2488⟩,⟨⟨Z389,Z3947,Z389,Z389⟩,Z1070,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z548,(R (R Z4028 u23 23) u51 51),Z548,Z548⟩,Z1283,(R u98 Z2151 98),Z3223⟩,⟨⟨Z699,Z4124,Z699,Z699⟩,Z1440,Z2307,Z3595⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z886 18),(R u39 Z1751 39),Z2630⟩,⟨⟨(R u1 Z414 1),Z3966,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1119 82),(R (R u39 Z1980 39) u47 47),Z2965⟩,⟨⟨Z596,(R Z4046 u56 56),Z596,Z596⟩,(R u82 Z1325 82),Z2205,Z3333⟩,⟨⟨Z722,Z4140,Z722,Z722⟩,Z1490,Z2339,Z3656⟩⟩,⟨⟨⟨Z287,Z3910,Z287,Z287⟩,Z950,Z1824,Z2696⟩,⟨⟨(R u65 Z452 65),Z3984,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1212,Z2064,Z3004⟩,⟨⟨Z621,Z4064,Z621,Z621⟩,Z1369,Z2235,Z3452⟩,⟨⟨Z778,(R Z4157 u51 51),Z778,Z778⟩,Z1536,Z2365,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R Z4162 u56 56),Z783,Z783⟩,Z1542,Z2371⟩,⟨⟨(R Z298 u66 66),Z3915,(R Z298 u66 66),(R Z298 u66 66)⟩,Z963,(R u98 Z1836 98),Z2736⟩,⟨⟨(R Z484 u2 2),Z3995,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1218,Z2083,Z3015⟩,⟨⟨Z628,Z4071,Z628,Z628⟩,(R u95 Z1379 95),Z2243,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,Z805,Z1606,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R Z351 u103 103),(R Z3935 u53 53),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1011 82),(R (R Z1901 u97 97) u103 103),Z2794⟩,⟨⟨Z530,Z4015,Z530,Z530⟩,Z1254,Z2117,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z659,Z4101,Z659,Z659⟩,Z1424,Z2268,Z3559⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,Z823,(R u34 Z1719 34),(R Z2539 u97 97)⟩,⟨⟨Z398,(R Z3955 u51 51),Z398,Z398⟩,(R u18 Z1087 18),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z558,(R Z4033 u23 23),Z558,Z558⟩,(R u18 Z1293 18),(R u98 Z2160 98),(R Z3228 u125 125)⟩,⟨⟨Z709,(R Z4129 u56 56),Z709,Z709⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3616⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3897,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z902 82),Z1792,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z424 1),Z3973,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1157 95),Z2029,Z2977⟩,⟨⟨Z605,Z4051,Z605,Z605⟩,(R u82 Z1334 82),(R Z2220 u123 123),Z3395⟩,⟨⟨Z729,(R Z4145 u56 56),Z729,Z729⟩,Z1504,Z2349,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,Z4166,Z787,Z787⟩,Z1548,Z2377⟩,⟨⟨Z305,Z3919,Z305,Z305⟩,(R u18 Z974 18),(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z498,Z3999,Z498,Z498⟩,Z1225,Z2091,Z3087⟩,⟨⟨Z634,(R Z4075 u56 56),Z634,Z634⟩,Z1394,Z2253,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,Z810,(R (R Z1628 u31 31) u64 64),Z2479⟩,⟨⟨Z372,Z3939,Z372,Z372⟩,(R (R Z1046 u23 23) u53 53),(R u34 Z1911 34),Z2897⟩,⟨⟨Z539,(R Z4019 u23 23),Z539,Z539⟩,Z1265,(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z665,Z4117,Z665,Z665⟩,Z1430,Z2273,Z3575⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,(R u18 Z1095 18),Z1955,Z2947⟩,⟨⟨Z571,Z4039,Z571,Z571⟩,(R u18 Z1303 18),Z2170,Z3319⟩,⟨⟨Z715,Z4133,Z715,Z715⟩,(R u95 Z1475 95),Z2329,Z3620⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3901,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z909 82),(R u34 Z1800 34),Z2679⟩,⟨⟨(R u65 Z440 65),(R Z3977 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1169 95),Z2054,Z2992⟩,⟨⟨Z613,Z4057,Z613,Z613⟩,Z1355,Z2224,Z3417⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4150,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1515,Z2357,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,Z791,(R u127 (R u95 Z1589 95) 127),Z2381⟩,⟨⟨(R u39 Z318 39),Z3924,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z985 18),(R u39 Z1854 39),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z513,(R Z4007 u53 53),Z513,Z513⟩,Z1229,Z2097,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z646,Z4081,Z646,Z646⟩,Z1401,Z2257,Z3496⟩⟩,⟨⟨⟨Z139,Z3837,Z139,Z139⟩,Z815,(R u95 Z1635 95),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z383,Z3944,Z383,Z383⟩,Z1064,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z544,(R Z4025 u23 23),Z544,Z544⟩,Z1277,(R u34 Z2137 34),Z3220⟩,⟨⟨Z671,Z4121,Z671,Z671⟩,Z1437,(R (R Z2299 u47 47) u61 61),Z3591⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z406,(R Z3963 u23 23),Z406,Z406⟩,(R u82 Z1113 82),(R u55 (R u39 Z1970 39) 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z590,Z4043,Z590,Z590⟩,(R u82 Z1319 82),(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨⟨Z719,(R Z4137 u56 56),Z719,Z719⟩,Z1481,Z2333,Z3637⟩⟩,⟨⟨⟨Z261,Z3907,Z261,Z261⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1812 34),Z2690⟩,⟨⟨(R u65 Z447 65),(R Z3981 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1199,(R Z2058 u103 103),Z2998⟩,⟨⟨Z617,(R Z4061 u56 56),Z617,Z617⟩,(R (R Z1366 u31 31) u59 59),Z2230,Z3437⟩,⟨⟨(R u95 Z762 95),(R (R Z4154 u51 51) u56 56),(R u95 Z762 95),(R u95 Z762 95)⟩,Z1533,Z2362,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,Z795,(R u127 (R u95 Z1597 95) 127),Z2453⟩,⟨⟨Z332,Z3930,Z332,Z332⟩,(R u82 Z1007 82),Z1888,Z2787⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,Z1239,Z2109,Z3113⟩,⟨⟨Z652,(R Z4091 u51 51),Z652,Z652⟩,Z1412,Z2262,Z3524⟩⟩,⟨⟨⟨Z161,Z3849,Z161,Z161⟩,Z819,(R u34 (R u1 Z1663 1) 34),(R (R Z2511 u51 51) u53 53)⟩,⟨⟨Z392,Z3950,Z392,Z392⟩,Z1076,(R u98 Z1937 98),(R Z2911 u128 128)⟩,⟨⟨Z551,(R (R Z4029 u23 23) u53 53),Z551,Z551⟩,Z1286,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z700,Z4125,Z700,Z700⟩,Z1441,Z2309,Z3596⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z890 18),(R u39 Z1753 39),Z2636⟩,⟨⟨(R u1 Z417 1),Z3967,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1120 82),Z2011,Z2966⟩,⟨⟨Z597,Z4047,Z597,Z597⟩,(R u82 Z1328 82),Z2211,Z3337⟩,⟨⟨Z723,(R Z4141 u51 51),Z723,Z723⟩,Z1500,Z2341,Z3680⟩⟩,⟨⟨⟨Z288,Z3911,Z288,Z288⟩,Z952,(R u98 Z1826 98),Z2697⟩,⟨⟨Z455,Z3985,Z455,Z455⟩,Z1214,Z2067,Z3007⟩,⟨⟨Z622,Z4065,Z622,Z622⟩,Z1370,Z2236,Z3456⟩,⟨⟨Z779,(R (R Z4158 u53 53) u56 56),Z779,Z779⟩,Z1538,Z2367,Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
