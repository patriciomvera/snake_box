import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279006) (lf 90119) (lf 90119)) (lf 12416524425) (lf 7852433491) (lf 8121131065)) (node (node (lf 95117487743115) (lf 16241279040) (lf 95117487743115) (lf 95117487743115)) (lf 7852171315) (lf 53332555702301) (lf 3490079)) (node (node (lf 14429659287) (lf 138554706460786) (lf 14429659287) (lf 14429659287)) (lf 1441187618913452080) (lf 128108608413863) (lf 3178841)) (node (lf 35736342749201) (lf 7315497035) (lf 139104127393965) (lf 9664053264))) (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 5973401671) (lf 1711436585663037500)) (node (node (lf 9664848006) (lf 126458199326806) (lf 9664848006) (lf 9664848006)) (lf 12416606375) (lf 123709890863261) (lf 3457327)) (node (lf 828750302635278472) (lf 1876181) (lf 132506789404873) (lf 3539297)) (node (lf 123156108116120) (lf 8707854109071898132620) (lf 1990771) (lf 10939990040))) (node (node (node (lf 40133852274697) (lf 14630469678) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 66526963769431) (lf 3227907)) (node (node (lf 5570207763) (lf 15369764960) (lf 5570207763) (lf 5570207763)) (lf 11511308765289616048152) (lf 1585320401323098144) (lf 3375425)) (node (lf 120407060603027) (lf 5436416071) (lf 1630362445917470762) (lf 3342701)) (node (lf 1482915) (lf 62128917192777) (lf 1099011914909499570) (lf 10469228572))) (node (node (node (lf 2885902347) (lf 1876026) (lf 2885902347) (lf 2885902347)) (lf 62126769446953) (lf 120960977617098) (lf 3162391)) (node (node (lf 15944596496403) (lf 16644874360) (lf 15944596496403) (lf 15944596496403)) (lf 68723839311931) (lf 1089999767986790562) (lf 3408201)) (node (lf 8117414157133615939732) (lf 1044949476249747592) (lf 68726792478765) (lf 3309943)) (node (lf 1384489) (lf 102158438002440724053245970) (lf 136905641074869) (lf 136349911810076)))) (node (node (node (node (lf 155659) (lf 1335342) (lf 155659) (lf 155659)) (lf 1400875) (lf 5973385237) (lf 66528306077785)) (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 4094074901) (lf 123709890978005) (lf 3227941)) (node (lf 31337759301653) (lf 581699) (lf 1044962122311188646) (lf 3391835)) (node (lf 35736342732825) (lf 7315628109) (lf 1974385) (lf 119856431841296))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 5839052823) (lf 139104664527069)) (node (node (lf 82209907429036952849072140) (lf 136353804124246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416508055) (lf 9298167940976811344076) (lf 3195187)) (node (lf 17044376608779) (lf 6912811079) (lf 128108608430249) (lf 3342691)) (node (lf 417827) (lf 183623811121166) (lf 64329148424243) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 15435874350) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417102) (lf 53332287332377) (lf 3350935)) (node (node (lf 3422773267) (lf 133055940280416) (lf 3422773267) (lf 3422773267)) (lf 16711622825) (lf 123709890896033) (lf 3506497)) (node (lf 119857237680266) (lf 5973352521) (lf 130307900334251) (lf 3457393)) (node (lf 1876141) (lf 132505178579089) (lf 68727329415221) (lf 10469457948))) (node (node (node (lf 10403029131) (lf 16241279034) (lf 10403029131) (lf 10403029131)) (lf 97318323159184) (lf 120410617757850) (lf 3424537)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860061) (lf 958565) (lf 3342667)) (node (lf 1288047087694594070) (lf 7181262859) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 7046766631) (lf 133605361361107) (lf 9298262528114529304756) (lf 376862)))) (node (node (node (node (lf 1335431) (lf 1335360) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 14832804051) (lf 16712106216)) (node (node (lf 2080514063) (lf 16107044931) (lf 2080514063) (lf 2080514063)) (lf 12148170901) (lf 139103053766869) (lf 3162407)) (node (lf 84628054252200188107210772) (lf 630857) (lf 66528037642343) (lf 3244381)) (node (lf 35736342700049) (lf 15906480331) (lf 1657386792259289136) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 16643981347) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 118211594469526) (lf 139104597410012)) (node (node (lf 6493974569610265067656) (lf 15369715802) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1368215) (lf 9298154428528259072156) (lf 3359035)) (node (lf 50029725442067) (lf 98531217821732469624815622) (lf 136904835670185) (lf 3342697)) (node (lf 1466531) (lf 7583965261) (lf 63228563054643) (lf 10201374744))) (node (node (node (lf 900812294115631238) (lf 16643981358) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622125) (lf 103972048106303450790821912) (lf 3383707)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 1414163272303001642) (lf 123709823778976) (lf 3195205)) (node (lf 103914654638235) (lf 5973286921) (lf 129758144315562) (lf 3539315)) (node (lf 56628003282983) (lf 132506252353681) (lf 139104933028083) (lf 119857237147676))) (node (node (node (lf 11476787339) (lf 14362001472) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 68725987057755) (lf 3375389)) (node (node (lf 17044108140551) (lf 131957099724906) (lf 17044108140551) (lf 17044108140551)) (lf 68723839311917) (lf 2007269) (lf 3490127)) (node (lf 1318945) (lf 129206375243915) (lf 132507057873101) (lf 3416479)) (node (lf 3825541129) (lf 133605092909203) (lf 991319) (lf 14362001438)))) (node (node (node (node (lf 89070240874630) (lf 14630469667) (lf 89070240874630) (lf 89070240874630)) (lf 129204227498123) (lf 16443416725) (lf 16712007864)) (node (node (lf 25840603750407) (lf 119861129461846) (lf 25840603750407) (lf 25840603750407)) (lf 16443187381) (lf 139103053766813) (lf 3195179)) (node (lf 6789122479188201341064) (lf 1745097) (lf 66528037642281) (lf 3440993)) (node (lf 123705863938201) (lf 14027432077) (lf 1085497268139327664) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 475182) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 118211594469526) (lf 1139544861982818492)) (node (node (lf 7674638256168252850312) (lf 133055537627226) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524816023605) (lf 53332555800609) (lf 3522875)) (node (lf 32437673615371) (lf 127008023044231) (lf 1925227) (lf 3506539)) (node (lf 434221) (lf 6510223377) (lf 134706483585203) (lf 131951596797976))) (node (node (node (lf 1812045835) (lf 14362001466) (lf 1812045835) (lf 1812045835)) (lf 35737416622097) (lf 1558296054712647706) (lf 3457297)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 121506840682637) (lf 13490512009) (lf 68727060930667) (lf 3162487)) (node (lf 15503532199) (lf 1728595) (lf 139104664576181) (lf 126454307012636))) (node (node (node (lf 13624500363) (lf 1876032) (lf 13624500363) (lf 13624500363)) (lf 1089970077883973778) (lf 68725718605853) (lf 3359007)) (node (node (lf 10256777027746147745798) (lf 133057014022256) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139100905906333) (lf 6913024071) (lf 3293523)) (node (lf 53328528793629) (lf 128656552321162) (lf 130307900154029) (lf 3383707)) (node (lf 15637749927) (lf 1089988771796639890) (lf 1684412238985478230) (lf 1875998))))) (node (node (node (node (node (lf 155655) (lf 16643981342) (lf 155655) (lf 155655)) (lf 15637881001) (lf 5704933397) (lf 8121032793)) (node (node (lf 112709673787531) (lf 16643981376) (lf 112709673787531) (lf 112709673787531)) (lf 4094107701) (lf 68725987057693) (lf 3522847)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 1441187618913452064) (lf 127008828350631) (lf 3211609)) (node (lf 53328528793617) (lf 6241787981) (lf 8855504637150434525356) (lf 9664151568))) (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 5973401623) (lf 1711436585662906428)) (node (node (lf 9597698182) (lf 128657222615126) (lf 9597698182) (lf 9597698182)) (lf 12416606359) (lf 139103322218653) (lf 3506479)) (node (lf 828750302635262088) (lf 125358554317000) (lf 132506789404841) (lf 3162467)) (node (lf 123156108083344) (lf 5436432399) (lf 7852679267) (lf 10200924184))) (node (node (node (lf 9740205152083120300038) (lf 15033172014) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 8707709976289488486540) (lf 53332287348761) (lf 3260675)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 12416622745) (lf 1585320401323032608) (lf 3408193)) (node (lf 120407060603019) (lf 5973286983) (lf 1630362445917274154) (lf 3285391)) (node (lf 1417385) (lf 62128917192721) (lf 133605831098546) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 15435874362) (lf 5033385995) (lf 5033385995)) (lf 62126769446929) (lf 990912328639266970) (lf 3211543)) (node (node (lf 10182981059645284720658) (lf 16912449637) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 33539064504349) (lf 827491) (lf 3162443)) (node (lf 8117414157133615939724) (lf 1663051) (lf 68727060930637) (lf 3342711)) (node (lf 3288670247) (lf 120410953392339) (lf 139104664330421) (lf 138548935098396)))) (node (node (node (node (lf 9518817198302440800262) (lf 475171) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747504683) (lf 7852499029) (lf 66527500640313)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 123709890977997) (lf 3260709)) (node (lf 48929945346057) (lf 614467) (lf 127558852591782) (lf 3473755)) (node (lf 35736342732817) (lf 7315496973) (lf 1657386792527921232) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 16107462768) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 12617969311018801217558) (lf 139104664527037)) (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1466535) (lf 8265136760400524181660) (lf 3309875)) (node (lf 32437673631771) (lf 4899528711) (lf 136905372803273) (lf 3178857)) (node (lf 811043) (lf 183623408467982) (lf 7718330451) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 15704342574) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899384334) (lf 66526963769417) (lf 3482023)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 16711622809) (lf 15101296848) (lf 3522881)) (node (lf 119857170497674) (lf 7047094345) (lf 130307900137643) (lf 3482023)) (node (lf 1876149) (lf 132506252353737) (lf 68727597867093) (lf 10469507100))) (node (node (node (lf 11476770955) (lf 16643981370) (lf 11476770955) (lf 11476770955)) (lf 131953275011240) (lf 1810525) (lf 3522841)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 35738221977629) (lf 1876195) (lf 3359055)) (node (lf 1288047087694594062) (lf 99740291233316286277107722) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 3825606697) (lf 133604958691475) (lf 9298276040562678857908) (lf 475166)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 16443416787) (lf 136905574121656)) (node (node (lf 3154255887) (lf 16241279043) (lf 3154255887) (lf 3154255887)) (lf 16443154611) (lf 121510733455517) (lf 3211559)) (node (lf 84628054252200188107210760) (lf 696393) (lf 62129454243913) (lf 3318163)) (node (lf 53330676293657) (lf 13758980237) (lf 132507057856721) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 14430126230) (lf 139104597409980)) (node (node (lf 7674566190327676371080) (lf 126458467762266) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101167016493206) (lf 9298167940976408625308) (lf 3391803)) (node (lf 50031738724379) (lf 127008023060679) (lf 8855486620552901755048) (lf 3359083)) (node (lf 1859747) (lf 6510223433) (lf 13651113095330339110962) (lf 15369175064))) (node (node (node (lf 900812294652502150) (lf 16912449582) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 1794139) (lf 3178761)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 1414163272303001626) (lf 15101198496) (lf 3227973)) (node (lf 121506840682651) (lf 99135754527527676485877768) (lf 1062978719843958954) (lf 3277173)) (node (lf 56628003266567) (lf 1080987069898653896) (lf 136905641320661) (lf 123155772080156))) (node (node (node (lf 13624270987) (lf 14630469696) (lf 13624270987) (lf 13624270987)) (lf 11289920812058490978322) (lf 53332555816989) (lf 3391773)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311901) (lf 1892455) (lf 3539279)) (node (lf 18144022470681) (lf 129207314768011) (lf 132507057873069) (lf 3473789)) (node (lf 7046897705) (lf 133605361344659) (lf 942183) (lf 14630469662)))) (node (node (node (node (lf 1006706695) (lf 14631067738) (lf 1006706695) (lf 1006706695)) (lf 94569476931722) (lf 1098999269653364884) (lf 2072701)) (node (node (lf 2080497671) (lf 123159664394326) (lf 2080497671) (lf 2080497671)) (lf 16443220149) (lf 139103322218709) (lf 3244331)) (node (lf 720660063086346376) (lf 1876169) (lf 108807456308923179341512744) (lf 3473761)) (node (lf 123705863938193) (lf 15906611405) (lf 132506990543024) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 524334) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 53332287348821) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737953443865) (lf 53332555735073) (lf 3277117)) (node (lf 50029859659787) (lf 117661167575174) (lf 59930565173323) (lf 3539307)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 134156727894226) (lf 133051108442136))) (node (node (node (lf 1812062219) (lf 14630469690) (lf 1812062219) (lf 1812062219)) (lf 62126769446959) (lf 1558296054712582170) (lf 3490065)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 35738222026805) (lf 133606435250403) (lf 3162439)) (node (lf 121506572181645) (lf 15638077641) (lf 62129722712141) (lf 3211639)) (node (lf 127004935774343) (lf 50033618231379) (lf 134706483601589) (lf 128653330300956))) (node (node (node (lf 7453250302387237781643) (lf 15435874368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 68725987057749) (lf 3408159)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 103915929829532) (lf 6913024039) (lf 3342675)) (node (lf 18144022437905) (lf 1679437) (lf 139104396091597) (lf 83572547584016)) (node (lf 12416589993) (lf 1089990970819895442) (lf 2039929) (lf 15435874334))))) (node (node (node (node (node (lf 286727) (lf 16912449566) (lf 286727) (lf 286727)) (lf 15637749897) (lf 6241853525) (lf 8121032761)) (node (node (lf 95118293049483) (lf 16912449600) (lf 95118293049483) (lf 95118293049483)) (lf 3825639445) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 14429642887) (lf 1441187618913386528) (lf 127558852821190) (lf 3277145)) (node (lf 53330676293663) (lf 7315529805) (lf 9298226494919463764140) (lf 9664200720))) (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 5839151175) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 1515687) (lf 139103053717661) (lf 3522863)) (node (lf 1269787) (lf 1630279) (lf 136904835915977) (lf 3195235)) (node (lf 319523) (lf 183623811153990) (lf 7852679251) (lf 10201022488))) (node (node (node (lf 9740205152083657170950) (lf 827438) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189349391) (lf 48934106505241) (lf 3293443)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 16711622837) (lf 1585320401054597152) (lf 3440961)) (node (lf 85772310036618) (lf 7047028807) (lf 1630361895557480490) (lf 3375473)) (node (lf 1482921) (lf 132506252353741) (lf 2007157) (lf 10940022812))) (node (node (node (lf 5033517067) (lf 15704342586) (lf 5033517067) (lf 5033517067)) (lf 132503030833297) (lf 120960977617050) (lf 3277079)) (node (node (lf 86321931657363) (lf 16913309820) (lf 86321931657363) (lf 86321931657363)) (lf 68723570860085) (lf 860261) (lf 3195211)) (node (lf 8117414155484147122316) (lf 6107537483) (lf 68727060930605) (lf 3424633)) (node (lf 3825541159) (lf 133605092925651) (lf 9298276040563618513076) (lf 286750)))) (node (node (node (node (lf 1138823) (lf 1335354) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 6241820693) (lf 13872496542763149099064)) (node (node (lf 1140973575) (lf 15435874371) (lf 1140973575) (lf 1140973575)) (lf 12416622771) (lf 139103322218715) (lf 3309861)) (node (lf 48932092846103) (lf 680003) (lf 127008761233574) (lf 3490139)) (node (lf 53328528777233) (lf 14027432139) (lf 1657386792527921200) (lf 15369109520))) (node (node (node (lf 11208302727) (lf 16241279011) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 118211661586583) (lf 139104664395965)) (node (node (lf 114910844559501) (lf 123159932829786) (lf 114910844559501) (lf 114910844559501)) (lf 1466519) (lf 9298167940976811344028) (lf 3326259)) (node (lf 50029859676187) (lf 5839052807) (lf 136905372803241) (lf 3211625)) (node (lf 1368227) (lf 1712209) (lf 7718330419) (lf 119856968712216))) (node (node (node (lf 92919001391241) (lf 16107044910) (lf 92919001391241) (lf 92919001391241)) (lf 1360112928808026126) (lf 53332287234073) (lf 3514795)) (node (node (lf 5570453523) (lf 138553498501216) (lf 5570453523) (lf 5570453523)) (lf 136901614280857) (lf 123709823778976) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 5436416009) (lf 129758144512202) (lf 3506545)) (node (lf 1026919682631073954) (lf 123709085524113) (lf 68727597867061) (lf 10469531676))) (node (node (node (lf 13624254603) (lf 16912449594) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 53332555817045) (lf 3244315)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 68723839311925) (lf 1908965) (lf 3408207)) (node (lf 1288047087694561294) (lf 129207314784459) (lf 110016824881924623227781164) (lf 3375485)) (node (lf 3288670217) (lf 133605361377491) (lf 991347) (lf 524318)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 14295916693) (lf 16712106168)) (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (lf 12685090997) (lf 139103053766861) (lf 3309863)) (node (lf 84628054252200188107194376) (lf 11953940565911115726914) (lf 62129454243881) (lf 3375457)) (node (lf 53330676293649) (lf 14832771277) (lf 132506990739664) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 118211594469526) (lf 139104597278908)) (node (node (lf 7674638247921714299016) (lf 128657491050586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515577) (lf 1843297) (lf 3473723)) (node (lf 32437673615379) (lf 118210990497927) (lf 9150634525732254580904) (lf 3391851)) (node (lf 434211) (lf 7583965257) (lf 134706483716307) (lf 126454038577176))) (node (node (node (lf 1138699) (lf 524346) (lf 1138699) (lf 1138699)) (lf 35737416622121) (lf 51133398212635) (lf 3178765)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 1414163272302936090) (lf 123709823778976) (lf 3260741)) (node (lf 103914386186389) (lf 14027399367) (lf 129207784521898) (lf 3309941)) (node (lf 10847144904496058220550) (lf 1008921229187940496) (lf 136905641320629) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 15033172032) (lf 11476885643) (lf 11476885643)) (lf 16308936883) (lf 68725718605909) (lf 3490077)) (node (node (lf 47830836371475) (lf 136355146301546) (lf 47830836371475) (lf 47830836371475)) (lf 95509714816837451367415836) (lf 7047274567) (lf 3162451)) (node (lf 18144022470673) (lf 128657491853515) (lf 139104127639757) (lf 3506557)) (node (lf 11879653543) (lf 1089990970954121427) (lf 942167) (lf 15033171998)))) (node (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 1761367) (lf 68726792364093)) (node (node (lf 3154370575) (lf 14362124374) (lf 3154370575) (lf 3154370575)) (lf 16443154581) (lf 123709890928797) (lf 3359023)) (node (lf 828750302635278484) (lf 1745101) (lf 108807751456828358694338600) (lf 3490145)) (node (lf 123705863905425) (lf 14832738445) (lf 132506722107568) (lf 10200793112))) (node (node (node (lf 13745036271623) (lf 548910) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 48934106603545) (lf 3187075)) (node (node (lf 1543675923) (lf 138553095848026) (lf 1543675923) (lf 1543675923)) (lf 66524816023593) (lf 53332287299617) (lf 3326269)) (node (lf 50031738740763) (lf 126457260597382) (lf 59930564976683) (lf 3244397)) (node (lf 1384611) (lf 62128917192781) (lf 134156727894194) (lf 136349643374616))) (node (node (node (lf 2885804043) (lf 15033172026) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 1558295504352788506) (lf 3522833)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 35738222026797) (lf 1053968771944571042) (lf 3211591)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 62129722712109) (lf 3252619)) (node (lf 15503515783) (lf 50033618214931) (lf 139104933028053) (lf 131951865233436))) (node (node (node (lf 9887797121271134789642) (lf 15704342592) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3825639475) (lf 53332555767837) (lf 3440927)) (node (node (lf 10268893319) (lf 138554572243056) (lf 10268893319) (lf 10268893319)) (lf 138551150149804) (lf 6912794663) (lf 3424599)) (node (lf 35736342749209) (lf 5436448843) (lf 139104396091565) (lf 85771570872336)) (node (lf 11879653513) (lf 1744981) (lf 8121131113) (lf 15704342558))))) (node (node (node (node (node (lf 548871) (lf 376867) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 7852466261) (lf 8120901689)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 7852204085) (lf 105181121517887267174711324) (lf 3195173)) (node (lf 1253401) (lf 1441187618644951072) (lf 127558852821158) (lf 3359067)) (node (lf 18143888220177) (lf 5436448781) (lf 9298240007367613317292) (lf 117657408552976))) (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 5839151127) (lf 14020088509751603462204)) (node (node (lf 26940249612303) (lf 133055269191766) (lf 26940249612303) (lf 26940249612303)) (lf 1515671) (lf 139103053652125) (lf 3162419)) (node (lf 17044376608787) (lf 5839069255) (lf 136904835915945) (lf 3309923)) (node (lf 352291) (lf 183623811153934) (lf 7852679219) (lf 10201071640))) (node (node (node (lf 84122371432583) (lf 1876014) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 66526963769429) (lf 3326211)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 12416524441) (lf 12986944727638820388896) (lf 3473729)) (node (lf 119857237680274) (lf 4899528713) (lf 130307900334283) (lf 3408241)) (node (lf 1482925) (lf 123709085556881) (lf 68727597867123) (lf 10469359644))) (node (node (node (lf 9597722763) (lf 16107044922) (lf 9597722763) (lf 9597722763)) (lf 132503030800529) (lf 120960977551514) (lf 3375385)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 68723570860077) (lf 893029) (lf 3293515)) (node (lf 8117414157133615890572) (lf 7181393995) (lf 68726792233005) (lf 3449251)) (node (lf 2751782921) (lf 118211795902611) (lf 9150688575524852891828) (lf 1335326)))) (node (node (node (node (lf 1204359) (lf 524323) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 7852433429) (lf 136905641238713)) (node (node (lf 25840603766799) (lf 15704342595) (lf 25840603766799) (lf 25840603766799)) (lf 12685058227) (lf 123709890977949) (lf 3326245)) (node (lf 48932092846101) (lf 811075) (lf 1908841) (lf 3539291)) (node (lf 53330676293661) (lf 14832738507) (lf 1657386792527724592) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 16241680498) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 14430126278) (lf 139104127525053)) (node (node (lf 114910844690577) (lf 14630559834) (lf 114910844690577) (lf 114910844690577)) (lf 12013854871) (lf 9298167940976811278492) (lf 3211577)) (node (lf 32437539397651) (lf 6912794631) (lf 132506789159081) (lf 3309929)) (node (lf 1400995) (lf 6510223437) (lf 7718199347) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 16241279022) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 66526963769369) (lf 3547567)) (node (node (lf 10403094675) (lf 15435874405) (lf 10403094675) (lf 10403094675)) (lf 33539064422427) (lf 15101296800) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 129758144512170) (lf 3539313)) (node (lf 1368103) (lf 132505178546321) (lf 112434528969722038816768052) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 548928) (lf 10403045515) (lf 10403045515)) (lf 63225878454323) (lf 53332555817037) (lf 3277083)) (node (node (lf 17044108140563) (lf 138553901154406) (lf 17044108140563) (lf 17044108140563)) (lf 35738221912093) (lf 1941733) (lf 3457359)) (node (lf 1288046537603203086) (lf 120410282221707) (lf 139104396091627) (lf 3391869)) (node (lf 7046832169) (lf 120410953375891) (lf 991335) (lf 548894)))) (node (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 16443482325) (lf 136905574121656)) (node (node (lf 2080497675) (lf 16912449603) (lf 2080497675) (lf 2080497675)) (lf 12416622741) (lf 121510733389981) (lf 3326247)) (node (lf 101715631349911) (lf 1679561) (lf 66528037642313) (lf 3408225)) (node (lf 88521223381137) (lf 15906513101) (lf 132506990739632) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 14430027926) (lf 139104060407996)) (node (node (lf 7674638256168252850316) (lf 131956025983066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737953542169) (lf 53332555800657) (lf 3506491)) (node (lf 50029859659795) (lf 127007083520135) (lf 9150666052578913616040) (lf 3457387)) (node (lf 434217) (lf 7584096337) (lf 134706483716275) (lf 128653061865496))) (node (node (node (lf 1006739467) (lf 548922) (lf 1006739467) (lf 1006739467)) (lf 62125695688745) (lf 1558296054712647754) (lf 3375377)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 1414162721943142426) (lf 1859683) (lf 3293509)) (node (lf 121506572230805) (lf 15638012103) (lf 1941613) (lf 3342709)) (node (lf 11342766215) (lf 1080978823225868432) (lf 139104664576213) (lf 15369207836))) (node (node (node (lf 13624369291) (lf 827456) (lf 13624369291) (lf 13624369291)) (lf 16308920467) (lf 68725718605901) (lf 3522845)) (node (node (lf 47830836371463) (lf 138554169589866) (lf 47830836371463) (lf 47830836371463)) (lf 139100905971869) (lf 7047274535) (lf 3277139)) (node (lf 35736342749213) (lf 119860459298954) (lf 139104127639725) (lf 3539325)) (node (lf 11342766217) (lf 981902380739747986) (lf 843863) (lf 827422)))) (node (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (lf 3288703019) (lf 5973401683) (lf 1711436585663037532)) (node (node (lf 9664848010) (lf 15369683030) (lf 9664848010) (lf 9664848010)) (lf 1515699) (lf 139103322218701) (lf 3408175)) (node (lf 828746454143238280) (lf 1876173) (lf 136905372803303) (lf 3514795)) (node (lf 88521156264080) (lf 15906480269) (lf 1085497268139327664) (lf 10200834072))) (node (node (node (lf 22541666230281) (lf 14362001454) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 53332287348809) (lf 3195139)) (node (node (lf 1812111379) (lf 15033213024) (lf 1812111379) (lf 1812111379)) (lf 66524816023577) (lf 1585320401323098192) (lf 3350935)) (node (lf 85232590957988797898440714) (lf 1646665) (lf 1630362445917470794) (lf 3309933)) (node (lf 1417379) (lf 53331750395921) (lf 134156727763122) (lf 138548666662936))) (node (node (node (lf 5033287691) (lf 827450) (lf 5033287691) (lf 5033287691)) (lf 62126769446957) (lf 121510733439179) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026781) (lf 1089997568963535010) (lf 3342663)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 68726792478797) (lf 3277175)) (node (lf 1035920284480454790) (lf 63228026183699) (lf 139104933028021) (lf 133051376877596))) (node (node (node (lf 86321394720907) (lf 16107044928) (lf 86321394720907) (lf 86321394720907)) (lf 4094074931) (lf 68725987057741) (lf 3473695)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 35738222010417) (lf 128108608643271) (lf 3539287)) (node (lf 53328528793625) (lf 6241755211) (lf 132507057627309) (lf 9663922192)) (node (lf 15637815465) (lf 5973385299) (lf 8121131097) (lf 16107044894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa482c3ed085d 0x98c41d490789ce 0x96c3c2490984ba 0xe92485c9090f02) (w 0x23ec465890d876e 0x24464858590921f 0x1b04489c7790cf1 0x245e22787b4922b)) (q (w 0xc1248cc7790d81 0x113c3dc491b922a 0x5a248ec8fb118e 0x193c365491f827a) (w 0x230a490c3070d97 0x1b2248bc8ed122e 0x248e34083070c9a 0x21723b2c7670ec9))) (q (q (w 0x136c2824925827a 0x24a63bc869c924f 0x218a495c1850989 0x1c52496c8b3027a) (w 0x24c60b6892f9226 0x1312358c7790d61 0x246434e4933832a 0x24d60fc85368d3b)) (q (w 0x1a0a49bc7790e89 0x1d7439e46838c9e 0x24ee2b586891273 0xc542b589390da5) (w 0x196e38f865a8ad7 0x1d1249cc5b50a99 0x96c183493d9252 0x1a843a5867e927f)))) (q (q (q (w 0x250e16f87dc9283 0x251618182df0fa1 0x22824a3c0ff086d 0x22a24a4c5ef0be2) (w 0x252e4a488ed0bee 0x6144a6c13d02d5 0x21442f8883e929f 0x254e037846692a3)) (q (w 0x9224aac5111221 0x1fa43f58957841e 0x6140c0878a92b3 0x1314305859092b7) (w 0x1b0438a8745060e 0x22e426d88b28c17 0x1a9a4aec5ed0bde 0x6ec13986850ed2))) (q (q (w 0x257e17083008d4f 0x10da4b0c2990bd5 0xd5419e496386aa 0x259e4a0816a92cb) (w 0x25a611882350c65 0xb444b5c6b10d81 0x614170896d8606 0x21d4246888492df)) (q (w 0x15bc2ca497190e6 0x1c443ae86d292e7 0x5b2242c485062a 0x1c5a4bac305122a) (w 0x18424bbc76f0ee2 0x205c00c49798a56 0x25f6328876c92f7 0x1b244bfc71f0e39))))) (q (q (q (q (w 0xc144c1c4c31303 0x1bbe3a586ee930b 0x1bc24c3c3cb09a5 0x262635186f18e3e) (w 0x25f433c498b8752 0x263e49784c2931b 0x26463b787710d85 0x264e0a081430031)) (q (w 0x1c544cac7790e0d 0x266632686b6932f 0x19ec4cdc7710d65 0x26664cc870c933b) (w 0x267e406899310b5 0x1db240dc81b0031 0x20dc00c49a1932a 0x204640880189347))) (q (q (w 0x6240fc81f0031 0x1d0c345480d901a 0x38e07181bb0cbe 0x1a3c18a86490db1) (w 0x127c24d83228cbf 0x269e4c08304934b 0x92c350c64b0d41 0xbec31949a98d8e)) (q (w 0x7240e584ef09e2 0x52400981469357 0x52613682d2828f 0x26b627784f10c61) (w 0x240a37ec7670df9 0x19e24d7c8ab0be2 0x193c3a74679926e 0x193c35249b18b22)))) (q (q (q (w 0x26d624a83229367 0x1a024dbc7710edd 0x26143fa464d8c9a 0x1dac34346818fda) (w 0x232a4dcc1bb0d5e 0x7324ddc89b0be2 0xc5240bc89f102e 0x20dc0e649bd8d9e)) (q (w 0x17c4435483791ca 0x17c440149bf90b2 0x192434749c18fe2 0xa1436c86498376) (w 0x35c232468f862a 0x27162e886149387 0x10ca4e3c9290e29 0x17b444049c987de))) (q (q (w 0x17d444049cb9106 0x24ec0dd49cd90e2 0x273e2e885bc9277 0x153a4bec97d0dd5) (w 0x26a418249d189b6 0x27563bc86ea93a7 0x1dc438449d78e2a 0xc8c1e284ca93b3)) (q (w 0x18642ee852b134a 0x174430849db8c2a 0x277e377867e93bb 0x147c45049e18752) (w 0x15ec2cd49e3914a 0x1fa44f0816c93cb 0x23842f8889e93cf 0xb8416f87e293d3)))))) (q (q (q (q (q (w 0x218c16f87d893d7 0x1f7c16f886893db 0x1f1c179885293df 0x27ce491816c93e3) (w 0x237c4dcc9b90581 0x27de404801893eb 0x16ea148c29101d5 0x5b24fcc4eb09e2)) (q (w 0x16724fdc24b1282 0xf9c21949fd92ca 0x77e0d681de93ff 0x28060fa81f90b39) (w 0x280e2fb85f3114d 0x218c3fd812b0fb1 0x13b42788612940b 0x28263258748940f))) (q (q (w 0x15442704a0b8b22 0x11044284a0d80ee 0x11e44564a0f907e 0x1542508c7d3119a) (w 0x1cca509c231047e 0x83c16a47338ef2 0x9641834a1585d2 0x286649e858c942f)) (q (w 0x286e03580710161 0x9a250ec5570b2d 0x26441814a1f83f6 0x288e399876c9443) (w 0x16121b0c20306c1 0x1da431d4a2589de 0x6ec0058685144f 0x28ae127859a9453)))) (q (q (q (w 0xc12516c20f0499 0xb84517c2490d3a 0x18ec0054a3184b2 0x26dc3a3463b8c7a) (w 0x28ce3b8869e8c7b 0xb5251ac4110965 0x83c428496b92d6 0x193c35c4a3790d6)) (q (w 0x1ae62ab86248c9f 0x137e0d984eb09bd 0x155251cc6b10ed9 0x188251dc07500ee) (w 0x1cc2aa4a3d8aae 0x15bc2a74a3f80e2 0x1bae49b86ea9483 0x192e3a4864b0d8d))) (q (q (w 0x18c23a4c58f060e 0x12444da49378ade 0x290e50c8248936b 0x1ad439bc74b0e6d) (w 0x18dc14d8630948b 0x29261078542948f 0x29162a18a4505a9 0x18da525c7710e69)) (q (w 0x14842ca4a4d8aae 0x24f649e8248949f 0x165239aca330e69 0x105c31b4a338aae) (w 0x1b3c3b486f494a3 0x1b8e3b486e28deb 0x1e4a529c5dd0c69 0x96c52ac84d04b2))))) (q (q (q (q (w 0x29564858a5494af 0x11a252cc5590c49 0x15642c74a5b87da 0x286650c824a94bb) (w 0x1f2a52fc48b0645 0xe3c2324a6185d2 0x299624484ca94c7 0x14d2533c35b0995)) (q (w 0x14d62ca859b03fe 0xc8a534c23705f5 0x132c21b838d06aa 0x29b62ab8a2a94d7) (w 0xc8a537c20f10a9 0xa642f44a718822 0x297a539c6110c32 0x1dc43764a5f8912))) (q (q (w 0x171430846b38d66 0x143c30c4a758a1e 0x14ca53cc2b514ef 0x29ee30886150406) (w 0x1a9253ec93d0b1d 0x1e8400c46a59362 0x19443b686248f43 0x2c51386ce8ca3)) (q (w 0x104426746cf862a 0x6f400c49b18866 0x289e1e58322837b 0x29fe30884f114e5) (w 0x2a062698395099d 0x6ea541c50f0c25 0x4cc3e7465f8cbe 0x13ac26e4a859132)))) (q (q (q (w 0x269e4d384c089bb 0x12b6256831d095d 0x1d32257c3c30989 0xfb42194a878e3e) (w 0x12541b684669513 0x2a3620b85ba9517 0x18d2547c3e908ca 0x14c43084a91891a)) (q (w 0x184410186148a63 0xe541ce80b48407 0x298e53184689527 0x19ea54ac0f302d1) (w 0x26740b54a978ee2 0x2a66170818105a6 0x2a6e1ad83550a15 0xb5254ec4db0b75))) (q (q (w 0x4ac54a8a9f933a 0x118403b83789543 0xbcc1814aa388ca 0x133c0cd83d6954b) (w 0x2a9e18e83190996 0x1c1a2c2c39b0b09 0x2aa622b86518ca2 0x12fa555c42d0835)) (q (w 0x2ab61db83a713ae 0x14a557c5590a7d 0x804558c02f06b2 0x2ad628f859c9567) (w 0x247c384ca970e11 0x289a54bc13d08b6 0x4b422d4a27878a 0x8ec2c24ab786ce))))))) (q (q (q (q (q (q (w 0x13122c2c59d0b2a 0x2aee0b58ab9925e 0x141a55ec12b02d1 0xdda55fc60f054a) (w 0x1e6a560c32307c6 0x14a561c77b02ea 0xae05d80b70056 0x1302562c47108b5)) (q (w 0xc1a563c459132e 0x15d42a64ac99216 0x1c76543871c9597 0x163a543c2610b19) (w 0x14645434acd876e 0x2b3e1db84c2950f 0x174c0e685730a6d 0x275c1d24ad18bb6))) (q (q (w 0x277c0b64ad3898a 0x2ae40b44ad5874e 0x2b661db858a95af 0x76456dc5230a0d) (w 0x2b7e1d984c495bb 0x1e8a570c3d10f01 0x1b6418a4ae382fe 0x2b9608e87a28db3)) (q (w 0x7342c381db15b5 0x141401c850683b7 0x175c0ed81c315a2 0xc7426d85bb0bb6) (w 0x2b9e08087a295b7 0xc0c574c9910c49 0x1842575c2e10326 0xb8441c4aed8b26)))) (q (q (q (w 0x2bc62f7885095df 0x20fa579c5f71091 0x6742694af58bee 0xcf42178af495ef) (w 0xcf42174af99092 0xb4c51c862495f7 0x494136883905d2 0x264e40489930f8e)) (q (w 0x1f1a497c92f02d1 0x4142194afd85d2 0x2be44248af515ff 0x2c0617482d295f3) (w 0x12fa579caf3107d 0x162a581c58b0e3a 0xedc4868b058dd6 0x2c261568432960f))) (q (q (w 0x2c2e57c84db0b86 0x2b44586c33b0a09 0x2c32568c4db0386 0x2b442c381cd0a46) (w 0x211c56d831d1616 0x16ec2eb85db1012 0x2bea568caf909b6 0x2dc3c04adb95fe)) (q (w 0x22c0538171049e 0x2bee1648618814f 0x2c2e1cb839b0995 0x7642834b0d8646) (w 0x7342f58b0f8a4e 0x136c2dd85c30526 0xc8c2ba857915f2 0x2b46423880915a2))))) (q (q (q (q (w 0x1164588c9970985 0x20ec589c13d030a 0x1e8a58ac8390fd2 0xedc58a4b178596) (w 0x2c662ba885308e2 0x2c6e4268ad107b2 0x2c6c191841314f5 0x21245788ad1108e)) (q (w 0xf9457a4b1b9086 0x15c458fc323163b 0x212456888471636 0x2c861f68af49637) (w 0x21245688b1b1082 0x2c8e1cb84ca9637 0x2bd4586c3e51619 0x21244238ad11636))) (q (q (w 0x2c960ce87a29637 0x1852593c3631551 0x15e40e64b29853e 0x2cae20985d50646) (w 0x2cb626d8b0f0c2a 0x16f2597c29f0b79 0x2c5a598c5d504ea 0xedc25f4b178886)) (q (w 0x1b4e36983149667 0x2c3c5968b2b165d 0x211c5688b1b09b6 0x1c5c5994b2b9012) (w 0x187a3b7c76f0ee2 0x17fc596c58b0c7a 0x9d40e64b338c06 0x211c58c8322966b)))) (q (q (q (w 0x2c664268ad107b2 0x2cde28380390675 0x70c29b8b398a0a 0x2c641f289509677) (w 0x143258ccb2b15a2 0x162a49ac505126a 0xfb44a84b3d8a1e 0x2b4458c8841167f)) (q (w 0x211c5864b199656 0x2c64421895115a2 0x147c3084b0d9656 0x2ce42918b349633) (w 0xf9420985bd09b6 0x2c342b985710646 0x136c56888471012 0x4f43f44ad19636))) (q (q (w 0x18c258dc2d7161b 0x2b8c3f44b2b8ba2 0x202400c80fb15c7 0x8241b18550966b) (w 0x2d0e50982fa9683 0xb5a5a2caa51075 0x6543c04b47827a 0x2d2e02380b29693)) (q (w 0x2d361b6848b08c1 0x1e025a7c1f90a65 0x2443f44b518336 0x175413a85be96a7) (w 0x2d5e09e845a96ab 0xeb41dd8b5109a9 0x1b5e36b831496a3 0x21445acc5ef1091)))))) (q (q (q (q (q (w 0x170c14985ea96b7 0x6241814b5d8b76 0x192c1824b5f857e 0x2d8e0c9883a96c3) (w 0xe9c5b2c9d70985 0x2da609e883896cf 0x20ea37ac6f50629 0x2c6c41c4b6b830a)) (q (w 0x1c3258dc26d0412 0x24643834b6d8e3e 0x20e25b7c3031233 0x3a420d4b718266) (w 0x2dd6248863096e7 0x153c2a6807906ed 0x20ec15f8ae696ef 0x2dee24d863096f3))) (q (q (w 0x11ac238863110a5 0x2dfe13682d096fb 0x2cea5c0c9a50c61 0x36400c821b15fe) (w 0x174c03c837708ca 0x170c2dd831d082e 0x2e0e118821a9677 0x1fa40488a991075)) (q (w 0x4941e888390f02 0x1e41bb84650996 0x105c59d885304da 0x211c404831d0bae) (w 0x132a54cc5bb0b86 0x2e161c78b3b871a 0x15344238a990646 0x2b4457c89d109b6)))) (q (q (q (w 0x6457f89509533 0x170c4048a8f01b2 0x1e41bb85bb0ba6 0x2c345624b87863a) (w 0x20e435b871f0e1a 0x2e1c4e8470d9636 0x2be456884db0a9a 0x1c363868852961b)) (q (w 0x1c3258dca390c45 0xdb41c788410c6e 0x2a644218b0d0646 0x1e45c18363108e) (w 0x274426d85c30a9a 0x1c364048ad115f2 0x20ea404c51f0b29 0x1de43b6862313e2))) (q (q (w 0x1f1c09684590e0e 0x2440b5470790a6 0x2a6619283a88ef3 0x278604889e102d5) (w 0xa42586c0910f01 0x6cc26e40d181a2 0x9e60d882788523 0x17a226ec4f10bcd)) (q (w 0x6cc27045e789e2 0x86e0d7821a89c3 0x25822f2c4f10bc9 0x13c42f545e989e2) (w 0x160e27785828bd7 0x14da299c4ed0a65 0x13bc2c3453789da 0x8560d382148b0f))))) (q (q (q (q (w 0xcc228dc4e50a35 0xc2c1b543318612 0x85e0d3821686d7 0x173a28ec4e50a39) (w 0x6a413945cf89d2 0x15b6273856c84e7 0xf822b4c4e70ad1 0x69c10943e1861a)) (q (w 0x7560d281d48427 0x27fa26cc1ab09b1 0x6a4353496181f6 0x27d641889f48d4f) (w 0x2832553c49d154d 0x281c4ed4a0d8366 0x76e00881da93b7 0x2a322c6450015))) (q (q (w 0x18fc00546478c8e 0x1906320800a8c7f 0x6ea005c6430015 0x1a1c0dd46438d0a) (w 0x1a1e34481ba8d0b 0x6ea344c68b0375 0x1b4418a41bb8d1a 0xc5636a83148d17)) (q (w 0x17e21a9c6e106a5 0x1d6c2fc468d8ebe 0x1b563b085f88da3 0x17e2370c7630bf1) (w 0x1dc433945f98eb2 0x19a63b386688ce7 0x19d232cc74b0cb1 0x1b3432e46758e3e)))) (q (q (q (w 0x19ae366866a8cbb 0x1c8a33bc6cd0ced 0x1da436d46cd8ed2 0x19863b486608db7) (w 0x17e2348c7690d21 0x1dac39245f98ed2 0x1aa63b586a88e3f 0x1b9234cc76b0d31)) (q (w 0x1dac31f46e58ed6 0x1a163b586848c7f 0x1902345c76b0d15 0x1d7434346418eba) (w 0x1b4e3ae86d28d0f 0x1a22005c7430015 0x1d0c18a46898e86 0x1b9e38986e6862b))) (q (q (w 0x191237cc7130df1 0x1c4c36b46458e26 0x1a5e35f86968daf 0x1af2356c6bf0d59) (w 0x1afc32346bd8d7e 0x6b60d680188c8f 0x620e0c1c10031 0x6bc00c41b38366)) (q (w 0x6c60d88018835f 0x620dfc1bf0031 0x1f9c00c46bf9026 0x1c8e41180188e27) (w 0x62392c82f0031 0x1f1400c47439056 0x1d6641980188e97 0x73200cc8270031)))))))) (q (q (q (q (q (q (q (w 0x540e640118022 0x5e00b81cc802b 0x736271830f09b1 0x283226cc4eb09c1) (w 0x5cc55044e180ea 0x76e27781da8eb7 0x1c341918b1d1091 0xad45a2475d908e)) (q (w 0x1b2c2f788510c2a 0x2dc40b884590e1e 0x12841ca87c709a6 0x29ec578475f88d6) (w 0x211c3af84cb078a 0x211c5c088531092 0x1c343ae83d915a2 0x16d45c2854c8ebf))) (q (q (w 0x1d7c386875d15a2 0xfb4579475d9082 0xdda3aec70d0eba 0x1d7e03c832307d2) (w 0x1d8619c81dd0a19 0x1c344e88b850ebd 0x2b4426d854d108e 0x2764376475d8eba)) (q (w 0x1d8e0998b008ebf 0x1d9e3ae82910b75 0xc8c3b385d316b5 0x211c58f4769908e) (w 0x77a3b4c7691092 0x440d8402d805a 0xd9c22e476b802a 0x1f1616f83028ee3)))) (q (q (q (w 0x128422c81330f8d 0x1b2c5a247e788d6 0x5c41b384570e1e 0x11ac30a82b51502) (w 0xf1426584a10f8e 0x132c4d2885307b2 0x1da44238a7b078a 0x16f2409c75d1096)) (q (w 0x1d9a411c3f701ba 0x1d9e4208b5b1026 0x2a5a409c39b0b35 0xafc183482786ce) (w 0x128457e86229057 0x1b2c182482f88d6 0x1db44ca87e69067 0xf644208839105e))) (q (q (w 0xb3c2a147e790a6 0xc14325858e905f 0x20ec48582e1141b 0xf1442685591072) (w 0x1f9c26583ad078e 0x5c45ad85d110a6 0x1d7442587691502 0x1d9e3b38af90b8a)) (q (w 0xb4a3f3c70902d5 0x2cec2304aa185c2 0x1d9c3b48b210916 0x4ac16947679092) (w 0x2c32578c2df0ed3 0x14d257cc7c70336 0x10445464afd8af6 0x16f420985c2951b))))) (q (q (q (q (w 0x2c764ef816a9603 0x2ca44a84b1f8756 0x2c2441f4b21883a 0x105c590c5bf1642) (w 0x2b844264b458822 0x1fa44f38aaf0122 0x3b41d286ed1496 0x20fc2178433064a)) (q (w 0x21441d681710be2 0x174c26584cf10a6 0x21041b38b210bae 0xc8c5a2884b1546) (w 0x279e26b875d108e 0x16542ce823b1449 0x20e448f87e895c3 0x3b41d286f30d06))) (q (q (w 0x20fc2178433064a 0x2a8c42083670be2 0x132c1d685d310a2 0x16ec5a284cf02e2) (w 0x212c423832313ce 0x1c2422e49e78eba 0x20e40798abd1643 0x1f1c3d187e916e2)) (q (w 0x2c6430a8aa70596 0x104c1ec836712a2 0xfa442083e5107e 0x279c26781711096) (w 0x1d9c4238323168a 0x8fc2c147678eba 0x2dec5a2c63513cf 0x3dc07a864696b7)))) (q (q (q (w 0xbc43244b7b82da 0x2e1e4f883049707 0x268422d4b899216 0xba423c81330c4a) (w 0x2e362e98b189717 0xe9a5b0c2e116c1 0x2c361d683d1161a 0x163a5c7c479156d)) (q (w 0xbcc41d4b919412 0x2adc4ca876d0c4a 0x1f1c23585590fd2 0x20cc3874b938942) (w 0x2dc441d845b13e2 0x2e4c426859b049e 0xe6c25083950f8e 0x5c41b3861b08d6))) (q (q (w 0x24242c748339502 0x2441d389d50e8a 0x1e0442685590fd2 0x132c1d683c7078a) (w 0x2ada419c3671066 0x1f1c4f884790ca2 0xeec3a446518c36 0x1e8c3c0890b057e)) (q (w 0x5c441d81990336 0x212c41987668e93 0x2ba418248338eba 0x2d465a887c69213) (w 0x170a5b8c5eb0b7d 0x191c3944b9589ae 0x194441d4b97839a 0x2d4c1d346518fd2)))))) (q (q (q (q (q (w 0x2e6632386fa96a7 0x5400b801113ed 0x2e761ec85be9737 0xc9428781cf0a15) (w 0x2e861dd858e973f 0xe9a591cb231655 0x2e8e0488b1d963a 0x2a040b887e916d2)) (q (w 0xeb41e383670f02 0x2e963b3875d1096 0x2e9e04883bb1639 0x2e5613683d91729) (w 0x214c24f8ba50995 0x1612419c7671066 0xd9c5c54ba58a3e 0x93c4844ba98ab2))) (q (q (w 0x147c2ca859d0aae 0x2eae525853e9213 0x122c1c68b3f08c1 0x2cfe3b388331082) (w 0x18dc291823704d1 0x2eb62bd85950b36 0x2ebe081810513ed 0x132a5d8c33913ed)) (q (w 0x1d9c41988410916 0x2bbc1814b3f967e 0x64454a87e89767 0x6645c34bb5824a) (w 0x2ed43d18a8102e2 0x163c3a786cb0d06 0x119c4268a550ab2 0xf1c1c683c50f02)))) (q (q (q (w 0x214c245884b075a 0x2e1e245883b0996 0x132c1f6838d08c1 0x2c8c5c34bb58916) (w 0x122c59f8bb5107e 0x1d9c3ae88331082 0x1d9e19c84388ebb 0xe92419c9b70c45)) (q (w 0x155c30f4b23864a 0x1b2c1814b3f8eda 0x2ede4d08458970f 0xd9c30f897d0749) (w 0x2644311497d8ab2 0x2eee2f688509773 0x2efe3ae8bbd909e 0x2aa25d5cbab0dd9))) (q (q (w 0x10ca554c55906ce 0x17d441f8bc1854e 0xc8c20b84110c2a 0x2efc3ae884f108e) (w 0x2f1638484589787 0x4cc5dbcbb70c45 0x1bbc1d54bc785d2 0x1d8c2d484589793)) (q (w 0x24541814bcb8c46 0x162c37583a4979b 0x2f3e591842e8dd7 0x15545e8c2350b0d) (w 0x2de415f8ae497a7 0x242a572c83b056a 0x2f0c2674bd58336 0x2f66076843697af))))) (q (q (q (q (w 0x2f6e2b486d70e7d 0x34c4fb4bdd8456 0x1dc5efc43315fe 0xf8c5f0c46108ca) (w 0x2c344ef877897c7 0x2f1a586c3d10f02 0x158c32f4bc788f2 0x26dc3104be58aca)) (q (w 0x2fa62ac858a97cf 0x16bc2d28b1b0ec5 0x193c3b145a588f2 0x1c1c22c85a70e1e) (w 0x11e409688390b4a 0x1f1c3f4883b05e6 0xc8c3ae884f154e 0x1862383c61b108e))) (q (q (w 0x2c6428f84131782 0x17d42f9883f1092 0x2efc3ae884f0e0e 0x1c1e42088470646) (w 0x18d42bb82951735 0x177410186150c62 0x1c1c4294beb908e 0xc8c5df8bc317d6)) (q (w 0x15643284707908e 0x211c191884d154e 0x1fa45b48b0c8ca3 0xd9c5eb81710ca2) (w 0x279a328cbc30996 0x1774318863515da 0x2f0c265865110a6 0x212c4238323177e)))) (q (q (q (w 0x18c2328c8410e0e 0x119a383c5dd168a 0x20fa586c363024a 0x19445f18b458bea) (w 0x213c42383231786 0x177431846518eba 0x2f0e1ec8432977f 0x2f5e15a85c50c29)) (q (w 0x2cb25f6c2a90865 0x4cc5e54bef8b8a 0x192c2c84bcb88f2 0x11e422c4bf1860e) (w 0x20ac3d14bf3825a 0x5c40cc883b1216 0x2fd614d86369057 0x20aa5fbc29b09b9))) (q (q (w 0x2fdc31b482b8336 0x2b444f34bf78c62 0x175c2358b7d0c6a 0x2e624f3c8470646) (w 0x84406583e1004a 0x20e422b845b074e 0x135c1b38545074a 0xf9438685bb1096)) (q (w 0x265439989510be2 0x279c25f871513aa 0x211c19183fd0bae 0x213c4288807107a) (w 0x2b4a5ccc84d076e 0x10cc192810115c6 0x11725fcc3b7085e 0x1fa409e892b132e))))))) (q (q (q (q (q (q (w 0x2fe41ec88391076 0x21041b3884d076e 0xcc418983e097f3 0x32c32386df0df6) (w 0x115c22d802500b6 0xdc45d846fb921a 0x136c1f8854d126a 0x2fe44258ad10e1a)) (q (w 0x21444238b5912a2 0x24d64208b99109e 0x115c19283d9085d 0x26545d8c90d1733) (w 0x15325fdc9d517f3 0x2d241824bfd871e 0x165c2ca824f0792 0x2ffe16c883b1693))) (q (q (w 0x16d417c821b0a9d 0x11cc5be86370f8e 0x88c2b64c0188d6 0x30162a28c038a7e) (w 0x11ac2bd8bff0c6d 0x1e044bf893297ff 0x16545a483c90d92 0x2d264238b9a9267)) (q (w 0x148c2ca83ad1265 0xb6417c883b1692 0x15ec5be86370bb2 0x24ce23987c708d6) (w 0x1cec0c982bf170d 0x3a429f883b0f46 0x106c2ab82d909ae 0xf945be86350b76)))) (q (q (q (w 0x1f1c49983230bae 0x2e6e423846b08e6 0x93c41d818f134d 0x129c16c859b0f8e) (w 0x15ec3188633072a 0x26545cc83a4980f 0x2e6625f871513aa 0x166c29182371691)) (q (w 0x2e665cc83ad0b2a 0x63c4d382df1071 0x166c3e3824f1076 0x2e6431b8395094e) (w 0xd9c2bd8c070bb2 0x302e5cc86329813 0xebc37ac6f507c1 0x116c25f80cb0766))) (q (q (w 0x1ce45b6897f08ae 0x9d460585570a7e 0xf942dd85bf09ae 0x302419183fd0bae) (w 0xd9c2f788491736 0x213c41e8845108e 0xdc42a64c09883a 0x30065be8c010b6a)) (q (w 0x16d429a8395126d 0x17645cc4c0b89b6 0xe3c29a89370c6e 0x302c2a68363071a) (w 0x1c341f283231802 0x211c604884b15a2 0x24d44a8884f10a2 0xcc249ac8531082))))) (q (q (q (q (w 0xe9c4868b99804a 0x25fc25f4c09876e 0x210c5dd89349817 0x9432386de926b) (w 0xe9c60483df00b6 0xedc22b845b121a 0x1294253832287bf 0x18ca607c637181b)) (q (w 0xc1c16c8ae5053a 0x9945a4883b060a 0x166c3c0824f04ce 0x2b9626183ad0772) (w 0x304622d8b690fd1 0x10d4609c3d908ad 0x4043a28325132a 0xd9c301858b0dd6))) (q (q (w 0x1e8c2ab8ad11096 0x115a21ac3b7089e 0x136c1ec854d06c6 0xd9c6084c158e1a) (w 0x1fa2608cc151096 0x30662618c1796d6 0x212460889d90e2e 0x21041db84350bde)) (q (w 0x2db45b4845a9837 0x135c3f4853f0e72 0xd9c2eb83e50b76 0x2b442bd884b0646) (w 0x2b925b4c8470aae 0x27643658717182e 0x17bc4248c110e1e 0x210460d884d16d2)))) (q (q (q (w 0x2eec4278851141e 0x2c146044ae590a6 0x212c1b385ef0c06 0x1104225855715a2) (w 0x2da6600870c960b 0x1bca4f3c84f13ce 0x181c60483030d96 0x279c42583670bde)) (q (w 0x2c1431b82d91076 0x11ac4278441109a 0x1a2c36e84b70972 0x111c41e884508de) (w 0xf945b949e78896 0x15ec5b44b058bae 0x2de4102812096d3 0xb6418182b517fe))) (q (q (w 0xbe45be85d91692 0x11ac2bd86371076 0x2e625b9c4730f8e 0x27541d383a50bde) (w 0x212c1b38b730d82 0x279c582832316d2 0x11cc34587c70dba 0x11ac23784b9096e)) (q (w 0x1e8c5dd884f15ca 0x112c2208447089e 0x21144238935141e 0x21044288843107a) (w 0x32c32344b990a6 0x24d603080250dbe 0x3024486845708b6 0x145c1b38543155a)))))) (q (q (q (q (q (w 0x155c5688b031096 0x2b961db8807107a 0x1c9c60481cd1755 0x2da634586d70dba) (w 0x2e625b9c2651691 0x1a2c1d383a50dba 0xc0a5d5c44b096e 0xf6458a4bff8326)) (q (w 0x17b4427870d1803 0xedc23888511096 0x156430f4c09909a 0x10bc06b83fa9837) (w 0x307619980d7886e 0x141260fc73d0ad1 0x308e1998c218a42 0x116260ec3191839))) (q (q (w 0xccc2824c2587b2 0x30a60808436984f 0x17bc4248c2b8666 0x10d622787a3086a) (w 0x12e460881711621 0x2eec4278453096a 0x30be1998436985b 0x17bc4248101185a)) (q (w 0x2eec4278a0f086a 0xedc428844f0f46 0xc5c5bb4435909a 0x212c26d8c091863) (w 0x2ccc42485570ab2 0x114c42884350bde 0x21341db8bbb109e 0x302626d8c22886b)))) (q (q (q (w 0x1652619c0cb07c1 0x165a61ac35706aa 0x2b4261bc59b06b6 0xf942194c399812) (w 0x211c2bd83231877 0x1be43934c3d8202 0x14fc06581cd07c2 0x26543998ac508ae)) (q (w 0x30f237cc61f0eda 0xd9c37c8853185e 0x213c2ab8c391096 0x27da61ec1011092) (w 0x1c341b883f10ec2 0x136c604854d16ee 0x93c183883a987f 0x1c3c2cd86cb1883))) (q (q (w 0x30b460883ad097a 0x30f44248607109e 0x1e8c21a85ef0bfe 0x21442208447089e) (w 0x115a608cbbb141e 0xe92616cac51866 0x166a5ccc3a71732 0x2e641d684bd1882)) (q (w 0x1c3c38586cb0dde 0xc5436e86f7185a 0x211437c855f0d16 0x10da37cc367107a) (w 0x212c37c8c11186a 0x21240808c3d187e 0x114c2f786070bfe 0x283c22384410896))))) (q (q (q (q (w 0x113c3d18bbb109e 0x2e6221ac43510a2 0x115c22d890d126a 0x212c1b38543155a) (w 0xcfc199850f124e 0x20f42ab8ae51606 0x1be642483b7100e 0x114c26d8c311829)) (q (w 0xd9c37d8aac926b 0x1ccc37c89351096 0x1c5442489d5132a 0x12fc2f789510be2) (w 0x2144403883d076e 0x1be621a8bbb109e 0xc8c30f857b10a5 0x155c42383fd0802))) (q (q (w 0x24d626d8b5c8df7 0x2e5a556cc39187d 0x14fc02d80250196 0x2b961d3845b08ae) (w 0x27544ca8733074a 0x2e5e1b384bf0e2a 0x1ccc29f84d716b9 0x1bec191876d0af6)) (q (w 0x32c1ec86f507fa 0x2114423845b08ae 0x1bee2ab884f107a 0x12e436b85cb0c3d) (w 0x13040e681710e4e 0x1cdc38b876d0a7e 0x1bec38589d9132a 0x12d4428883d108a)))) (q (q (q (w 0x213c4248aad1096 0x130237dc55708a6 0x1ce44bf8c11982e 0x1bec61184d70a7e) (w 0x155c5cb83b3075e 0x17c421a8807107a 0x2124556884b06ce 0x21344a888510bde)) (q (w 0x114c5dd884f0df2 0xf841898b988df7 0x2c31f86f70dba 0x115c02d80250196) (w 0x26541d283a708b6 0x9625f871513aa 0x9d41598501085d 0x18345a482b516f2))) (q (q (w 0x166c287852304ca 0x1d94189c8510b2a 0x1bd42008c110e32 0x116c22b80cb07b2) (w 0x212c1b3883d108a 0x2654229884f155a 0x1e0460b84c10e2a 0xeb41d983af0772)) (q (w 0x212c1b386fb004a 0x25442f88849155a 0x10d437c884d0bde 0x114c4288807107a) (w 0x1532012cbbb109e 0x279c42940cb89b6 0x10d64248c2f08e2 0x2eac3768a4b1809))))))))) (q (q (q (q (q (q (q (q (w 0x1624556884b06ce 0x21240e68101086a 0x1e8c39e87270bde 0x110422786d30dae) (w 0x20f44228a0f0896 0x2eec427845310a2 0x94236847108de 0x1be61f285ba886b)) (q (w 0x14fc26b8c231735 0x155c61c884b06ce 0x142a37dc47110a6 0x2e5e19989e783b2) (w 0x48237cc5d70df1 0xafc3d18197009e 0xc1c15a883b16f2 0x14842ce824f1076))) (q (q (w 0xee425d87811736 0x214c23987c7075a 0x2ab4425836708e2 0x1bec39d86cb08a6) (w 0x10d44a885ef1092 0x21445dd884f004a 0xc9461487a28977 0x12ec26283a516c6)) (q (w 0x1bec39c86f112fe 0x212c1b38025086a 0x25442f78849155a 0x114c5dd884f10a2) (w 0x1bee199850a8977 0x2d241918523172d 0x2df417c82f70bae 0x211c49984bb0c6e)))) (q (q (q (w 0x214c23987c708d6 0x2eec427802508e2 0x17bc4248951086a 0x1d1459e44bb90a2) (w 0x2e6442589d5124e 0xedc424884f16d2 0x20f4422868b0dba 0x9d42ec85bc9267)) (q (w 0x15dc2948b49155b 0xd9c42584db124e 0x213c19f83331266 0x12e2499c5571092) (w 0x1d344bf84c502e2 0xd9c5b485170b16 0x155c4998ad11096 0x114c25a883d108a))) (q (q (w 0x11b42378bbb109e 0x10d4012847110a6 0x21442f889510bde 0x24ce25d884d076e) (w 0x2d240ec85290a15 0x212419982f905ee 0x65c3d145298c6e 0xc14181890b057e)) (q (w 0x131441d87210d96 0x12e431b817105b2 0x11ac22984b510a2 0x11cc3e3847110a6) (w 0x21341db89330a52 0x10d42f789510976 0x11c423988530f8e 0x96428802508d6))))) (q (q (q (q (w 0xe9402f80210c8d 0xc9428244358752 0x12ee0c7883a8973 0x119a294c3b30dad) (w 0x1c32499c14306e6 0x2cf6423832307d2 0x121a5b4c2f71691 0x1c32243c6d30e22)) (q (w 0x1532388c3ed1812 0x27da5bec57106da 0x118423383ef0286 0xe9402f836a972f) (w 0x3fc5714b9b8752 0x4143b34ae3966a 0x2cd61f68be08ecf 0x11ac42885ed109e))) (q (q (w 0x2eae012884112a2 0x1cc25ddc3ef13ed 0xdb459e4be18c92 0x296c0a184b2967b) (w 0x3046199842e980b 0x61431189770981 0x20ec41c87e905c2 0xc0c4c084c0982f)) (q (w 0x1fa41708185185b 0x2e1c3904c339076 0x180461988389873 0xc643864c17982e) (w 0x305a619c847126a 0xc4a60bc8511756 0xac428543138af6 0x30f619985210866)))) (q (q (q (w 0xe345d685c50625 0x26d45518461180e 0x130438c8765187a 0x1c4441d87e9030a) (w 0x2f3a189c3ed108e 0x26d2388c46106c6 0x1c544ea87111822 0xc4c42683b7097e)) (q (w 0x213c1f68c1710a6 0x25442f785ed1092 0x944208851108e 0xc6460243139756) (w 0xfb43868373062e 0x1c66118821a8e23 0x162c191850f184d 0x2eae2a685570aea))) (q (q (w 0x2a225d6c14314b5 0x1e8c2f6884f0202 0x21041898a0f089e 0x81a012c851004a) (w 0xc5c2c34313809a 0x32c2aa8ad1046a 0xcdc2864a0f89b6 0x301e2e285bc980b)) (q (w 0xdcc23380750aa9 0x30160ee8c04982f 0x30fe28683570a0d 0x2dda621c29b0bd5) (w 0x311626d80cb071e 0x10da623c339086d 0x30d42174c49866a 0x31364c781689897)))))) (q (q (q (q (q (w 0x2dda625c56f1895 0x16d43194c4f8b6a 0x36c1fc4c5196ee 0xdb45a68c5388ce) (w 0x134262ac31d0916 0xd8c6094c57944e 0xfda609ca0f1866 0x20ea619c3770026)) (q (w 0x27c45af4b899712 0x62c5c44b5f8f8e 0x2e263c087c71076 0x20ec5c48b5f1649) (w 0x249c2ac884a964b 0x255448588490b1e 0xeb41e6835b06aa 0x98418049558eba))) (q (q (w 0x17342e58be5057a 0x2c925afc6250c46 0xf14328482b9056 0x35a592c4cb0796) (w 0x2b9a5c4c31906aa 0x2de436583070322 0x258c3a787811216 0x1d7441d8955079a)) (q (w 0x2fcc57c816c92ab 0x10dc1ec80ed0fd2 0x17bc4248333085e 0x20ac3608913132a) (w 0x21344aa84cd02e2 0x214459a8b251082 0x25445de875d10a6 0x134a573c0251086)))) (q (q (q (w 0x21444c3884d12aa 0x25445de875d10a6 0x2d624aac0251086 0x21441f6842f0666) (w 0x2de66048b5895f3 0x2f9618b852115c1 0x2d6262cc0ed1785 0x1d744288b7917ca)) (q (w 0x25542648951177a 0x2d66012884315ce 0x17bc4258c131091 0x210425887490ab2) (w 0x20ac360899515f2 0x11ac4aa8b59109a 0x1d7418b831915ce 0x25444298851177a))) (q (q (w 0x119a3a4c0251086 0x1bbc5a9482b86c6 0x212c1b384570e16 0x21042f78849124e) (w 0x1e0421783d907da 0xeb41ad83cd06aa 0x214426784d308d6 0x210c4a88bbd0eba)) (q (w 0x15ec5fb4955804a 0x36c1bc846695cf 0xfe655183f90026 0x25cc5bb852109bd) (w 0x135c6034af98ade 0x2ef459a895096a7 0x2441b38ad496b3 0x249c3c087e91096))))) (q (q (q (q (w 0xeb41ad83cd01da 0x212419984cb086e 0x1d7442885ef12a2 0x5c40128843177a) (w 0x25465ac884112aa 0x116256ac5f110a1 0x2f140b44b5998b2 0x3b43f4812d16f3)) (q (w 0xccc217843707b2 0x2b5441f85ef1092 0x5c45de875d10a2 0x128c3e3895508d6) (w 0x210c4a8848d1082 0x1d5a012c749004a 0x25c51447498c92 0xbac13080ef01e2))) (q (q (w 0xc1c0b4816b044a 0xbae36586830606 0xc0a4a8c24f1439 0x124c1914955856a) (w 0x14945394a1d892e 0x1f1c2498a1d15ab 0x15541cd8bd0977b 0x17d44274bc58a9a)) (q (w 0xad42e2861297a3 0x1b2c4db83030c46 0xeb426187210e2e 0x1a6c10a49099212) (w 0x17cc42442158d0e 0x242628f8908980f 0xba426189770c49 0x2e944264c138906)))) (q (q (q (w 0x316642383ad076e 0xcfc6098a1d0f8d 0x1a6c1b4851d0426 0x1a1c55785410e62) (w 0x8942e485a30c92 0x163c30f862503de 0x211442385590b16 0x282438a8733100e)) (q (w 0x130c38b89b70e36 0xa9430c421388d6 0x2dcc1ea45a38a0e 0x2dce2cb859503f6) (w 0x86a609c52b0645 0x15342aa857900ea 0x13844db8a3c98b7 0x18544fb867b0b8a))) (q (q (w 0x3b4153810502d2 0x49462d84ff086e 0xdb4230846707de 0x2f8c53985250646) (w 0x214c41c82e1108e 0x20ec0c28a3d9076 0x17d42f9883f1092 0x1fa4421884f004a)) (q (w 0x14946134c5b9082 0x31760828c46984f 0x15541f7807513ed 0xc8c1b6846108ce) (w 0x10ba62fc847184e 0xc8c4fb833307de 0x3186423836d06e6 0x2c64631c41714e5))))))) (q (q (q (q (q (q (w 0x14ac5394c658a3e 0x15c42ca4c678632 0x17cc632884898d3 0x31ae4278025108e) (w 0x2ef642381791779 0xb843118bd70605 0x31b641d883917af 0x2f3e1b1845f179d)) (q (w 0x1c5c36589b718d9 0x2ef4636c4c30e42 0x21341db846b10a6 0x301c421802518d6) (w 0x21043f48c5b109e 0x31ae0fd8b4898b7 0x165c2ef8619046e 0x15bc49b851f0c6e))) (q (q (w 0x314e629846098df 0xce429280370a15 0xdb46308323188e 0x284c31b4037908e) (w 0x10da638c57718c3 0xccc30c8c73854e 0x13842ba83230a4a 0x317c5cb83ef028a)) (q (w 0xdc62e846108ce 0x211c5f585f5107e 0xc8a01bc025109e 0xdc6034beb8aea) (w 0xde62d8841109e 0x310615a8c41186d 0x17d441f833318e5 0x211c4da85250c32)))) (q (q (q (w 0x316c01b8c07004a 0x2fb201bc841109e 0x2ce430c850707c6 0x316e28f8c6714e6) (w 0xc941b78bbb085d 0x143c2928b070646 0x2f8c5cb8a7306c6 0x42c0b64bbb908e)) (q (w 0xb84181410b8156 0x120c5dd87c698bf 0x17d441f8c5d0986 0x213c0128853076e) (w 0x143c5f18a729777 0x2eec38d8a090b16 0xedc2fa883f16d6 0x944238c5b109a))) (q (q (w 0x5042324bbb909e 0xdbc4fb83ef18eb 0x15645dd4b97972e 0x214c4238c5b109a) (w 0xb841824bbb804a 0x212c26c8bba98ef 0x210c420884f180e 0x168a5ddc0370fd2)) (q (w 0xaa42844c798a3e 0xdbc5ef4c7b886e 0x28a25efc46108ca 0x9f404d8c7d84e2) (w 0x193c181816b05a6 0x31f263fc6cb0d06 0x14ec04d85b304de 0x15741db890d0752))))) (q (q (q (q (w 0x68402980b08a77 0x14ec19284370202 0x4ac63f86f30ea2 0x20ec485883904c2) (w 0x177c16c8b49047a 0x93c31886370b8a 0x162c2c885570aba 0x94403883d108a)) (q (w 0x14ee3e38843076e 0xb4c15a826d0565 0x140441d82df0606 0x193c55e80ed086e) (w 0x1d3c41c86cb0d06 0x119c037853b024a 0xfbc4fb805506de 0x2e5c3e38bdf07b2))) (q (q (w 0x143c29285270646 0x2dac62e8be3108e 0x21342d180251086 0x17cc41f884918f2) (w 0x212c3f4884f0bea 0x2eec012803709b2 0xb14309453b9082 0x84c42645b38bbe)) (q (w 0x13cc62c8c5b177a 0x213c01285fb108e 0x301c429884b09b2 0x31ec30c4213909e) (w 0x20fc61388488ea3 0x84c4da85f50be6 0x211c01b84d90a76 0x210c420884f004a)))) (q (q (q (w 0xdb456540378fd2 0xc641ad8a728427 0x194451e8c548a77 0x132c0b888470a76) (w 0xdc42084cf0fd2 0x28f64278c07004a 0x1d3c34187790fd1 0x119c28781250b16)) (q (w 0xf1c1c68a730f02 0x211c29d8651063a 0x132c1d684cf02e2 0x28f44258559004a) (w 0x2104592884d10a6 0x17cc4274a3d806e 0x122c3288ad51092 0xdc4208a3d0912))) (q (q (w 0x27da51ec847004a 0x21245d58c5d09c2 0x1de433f85f31412 0x36c3c081250fd2) (w 0x2d342ba83c71516 0x211c18e8c5506da 0xeb42678171109e 0x1234592884d0996)) (q (w 0x2b2e01b8841147a 0x2a6a5a2cb45109d 0x18642f988490552 0x19441ad8b4512c6) (w 0x94265884f1596 0xdc4208a3d091a 0x10dc080819e9597 0x5443f489e1064a)))))) (q (q (q (q (q (w 0x18dc2338c53024a 0xf1c1cb838d0f02 0xeb42678171063a 0x210451e848d0996) (w 0x31ec6034151806e 0xd6c1aa83f90c32 0x13640a886510632 0x28f424684cb1596)) (q (w 0x210401b8025109e 0x242c04889f2806f 0x21341db8c6c82a3 0x20e441d82e11212) (w 0x1fa42f9884916d6 0x214c238884f004a 0x5a251ec843006e 0x29d42c54acb96b2))) (q (q (w 0x26dc38d8a090c3e 0xb1430a4a758e2e 0x179a5acc5e1168b 0x26545654b978536) (w 0x130c39087150d06 0x2eae17c86369597 0x26046204bbb8aee 0x1e0441d81950986)) (q (w 0xeb41ca8b73079e 0x165423586190bbe 0x15bc637851f1632 0x2da25b9c0251086) (w 0x2bea5b4c6350406 0x177c5a48bbd8a4e 0x11cc3e38bbb16d2 0x4f45654b6988d6)))) (q (q (q (w 0x2da43f4883916d6 0x20fc5b9884d076e 0x94421803717a2 0x1340904acb947a) (w 0x213c5658c0696d3 0xc6418e86509597 0xe3c26f854c96d7 0x1944592851f0ae2)) (q (w 0x2d842c84b7386ae 0x2f7e27f854c96c3 0xd5c3288b0b170a 0x29cc01b845301ae) (w 0x2f4441f8b6b108e 0x179a5f1cacb004a 0x310653d8533038a 0x35c1ab8b7317c6))) (q (q (w 0x211c5e8883f14e6 0x2dac012803708a6 0x2f7c4244b739596 0x19442ba8b850be6) (w 0x35c5b9884f06ae 0x2b2c5b5803708a6 0x25ca5c2cbd1107e 0x2b2441d4bdf944e)) (q (w 0x29ac2ba8c609593 0xa9c32889a51692 0x17cc4248c1d177a 0x2e1430886190bbe) (w 0x2dac5b98bd1107e 0x213c01288471596 0x130a565c03708a6 0xbe45a44b7394ea))))) (q (q (q (q (w 0x2142c14b8585ee 0xf9c18e89f702ca 0x10bc06b8c5d082a 0x14fc2d5845d024a) (w 0xc943a289950e66 0x114c2ab8b070b16 0x17d441f884b06ce 0xedc42785f31092)) (q (w 0x1f1c5c28637109a 0x147c287846b08e6 0x213c2f988490a4e 0x27544ca83de810b) (w 0x162c58187450686 0xf7e1db8367160e 0xf9e377871b1831 0x1b7434583fd01ad))) (q (q (w 0x1c5c25f83431732 0x24341928bb113b2 0x2141ef855b07ce 0x212428f884d076e) (w 0x143c2fa85f3107e 0x114c403883d108a 0x2b2c4258367109e 0x9451e8843006e)) (q (w 0x14141d68b22810b 0x160431b43df8b2a 0x2e145a48c1d0646 0x21242ee85df177a) (w 0x17d42f98611107e 0x211c23584730f8e 0x210c01b8453109e 0x160e0428025147a)))) (q (q (q (w 0x16541ef83ad07cd 0x177c5de8b490b02 0x211c30885dd0646 0xf9c5fc871487bf) (w 0xf7c42683b70986 0xb2c3d1883b0326 0x18642fa883f183a 0xd9c26c884f08a6)) (q (w 0x210c01b8acb1096 0x160c0428025147a 0x2d42042c84f180e 0x1baa1efc46b08f2) (w 0x35c2658325075a 0x15642fa883f1726 0x1944287851f109a 0x213c4238ad514e6))) (q (q (w 0x2b2c425836708a6 0x2145b58025006e 0xf9e4278c0710a6 0x24422c1c3ad0995) (w 0xc941d289d50e8a 0x132c06b83ad078e 0x19444d285f5107e 0x143c28f8525109a)) (q (w 0xd9c229884f108e 0x2dac01b8acb1096 0x168c01283e7010a 0x301c0128acb09b2) (w 0xb844d34037909e 0x1f1c5c28634810b 0x11721f3c46b08e6 0x2eec3e3465187b2)))))))) (q (q (q (q (q (q (q (w 0x31a236ec46b08e6 0x29c2614911944e 0x282438b83a70b22 0x27641c9838d0dde) (w 0xedc1b18b770e16 0x21345078ad1182a 0x114c26d851f0a4a 0x29e287885308e2)) (q (w 0x1c341c9c357085d 0x27de58a83d90e1b 0x17545a24a3d876e 0x166c13287809597) (w 0x27dc56ac3ad0772 0x28f4426852d1692 0x28f442649f79596 0x11c44fb8ad10a56))) (q (q (w 0x2bd4012803710a6 0xdc01280a71092 0x28865108622814f 0x20ec3d1819315de) (w 0x18642e282b50596 0x11c40538a3d8c22 0x1c32053c853004a 0x2cf45074aef87da)) (q (w 0x17dc424851f0a4a 0x10ca507caef107e 0x2cd41f68711175e 0x2c0e1f985c28e23) (w 0x2124583c4db0b45 0x2c8e41f8b158bee 0x29c4208a0f0e22 0x29e01b8843004a)))) (q (q (q (w 0x2d242bb86dd13ed 0x210c10186111596 0x311459546dd8ba2 0x20fa388c52515a2) (w 0x1c4442485f70dba 0x1b762e884530c22 0x2b44388c9b51655 0x149457949f7908e)) (q (w 0x21044fb861115de 0xdc05385d10dba 0xb845b740a7804a 0x20ec22b88390326) (w 0x27de132859e8dbb 0xb844844a0f8afe 0x2434212845695a3 0x12fc38a89d5132a))) (q (q (w 0x21341f38aef876e 0x17dc424851f0a4e 0x2cf611f863495e7 0xb2c1ec86dd0f45) (w 0xdc30a85bb056a 0x1d1236ec471004a 0x15642c58b5197f6 0x2dbe2388367076e)) (q (w 0x11c456a8c0115b5 0x1b742e983230afe 0x14ac1488acb1692 0x2dbc426851f0a5a) (w 0xd9c0128037108e 0x130a36ec50f1096 0x254429f4ad58e3a 0x2b84507878092a3))))) (q (q (q (q (w 0x92507c3ad0772 0x1b7451ec471147a 0x108437546dd90a6 0x21341db855915de) (w 0x11c41b3850f0a3e 0x20fc51e85f71092 0x212c01288530dba 0xb642ab86328dbb)) (q (w 0x1b2c50483030b16 0x64c26187210e36 0xad416587a31076 0x18442878615076e) (w 0x1bae01280370ba2 0x1c3c5b182d9170d 0x115c3d1883b0c66 0xc8c1ec82cb0af6))) (q (q (w 0x14ac14886f90b76 0x211c375884d0a3e 0xad4308884b06ce 0xdc36e85d10c2a) (w 0x2c5c57946eb804a 0x80c1f386eb107e 0x1b742e886110c2a 0x210c012803706ce)) (q (w 0x11821f3c0a71096 0x131236ec39b0722 0x15645f746eb8326 0x147c27f884d0b76) (w 0x143c1ab8adb18b2 0x10bc23588531096 0x50c25d87c6947b 0x1db44ea8bcf14b6)))) (q (q (q (w 0x1714261861f15c6 0x2cd4235861114ea 0x15641db83ed0866 0xe5419144bb90a6) (w 0x2b8e1998ba514eb 0xa44577c2a30b85 0x184430c85d315c6 0x10bc51e84bb109a)) (q (w 0x211c59a83ed0866 0x110c37544bb9096 0x1bae16587a31076 0x188441c82e11075) (w 0x1d1c4db86150b8a 0x162c3a6897f0dd6 0x21341db850f0ab2 0x1d1e42480250a3e))) (q (q (w 0x1c840c986cb1765 0xb2c37587a31076 0x1864375c025056a 0x20fc2fb8747076e) (w 0x214c01280370976 0x283c5a4474d9096 0x18645de8acb0dd6 0x21243a3874d109a)) (q (w 0x214c25d883f0bee 0x12ee4258025006e 0x2cd41f683931369 0x2cf45954393908e) (w 0x2b2c2928b49136a 0xe4c41f85f71092 0x12ec2e886110406 0x211c05383e71082)))))) (q (q (q (q (q (w 0x29e4218025006e 0x28ca1c9c3b717d1 0x21c05843e7875a 0x16742b98c6a8977) (w 0x15f431946eb8b2a 0xc8c2bd8b2a8e8f 0x1fa40a887808e9b 0x3b441d81710336)) (q (w 0x132c21b84d30962 0xad45b585f7107e 0x134c5ea84b082a3 0x208c2dd48398996) (w 0xc5c22981509047 0x1494424835b06ae 0xdc053875d0c2a 0x241457a4151804a))) (q (q (w 0xd5c0a888439082 0x29c3ae85251092 0x12c20a8c025006e 0x283e26584d30336) (w 0xd5c18b8c4f085d 0x29c3ae845302a2 0x15644258af5006e 0x143c4298b2d0aae)) (q (w 0x29c3ae85251092 0x5442e28025006e 0xeec507878082a3 0xc5c5b5845302a2) (w 0xdc053875d06b6 0x149442483571086 0x9401b80a70eba 0x210e26d8c2682a3)))) (q (q (q (w 0x1b2c04886f30751 0x1e040b883070fd2 0xd5441c8a0f09a6 0x2dac41d8c73064a) (w 0x29c01b875d062e 0xdc30c8b23056a 0x1ccc5724839804a 0x13d43b689d5132a)) (q (w 0xd9c4be8b2d0c3e 0x20f441c884b0ab2 0x171442985a1100e 0x9401b81510c22) (w 0x27c4510497d9082 0x134c0b889f19076 0x2cd4482848f06aa 0xad430885c510a6))) (q (q (w 0x2afa507c75d0c32 0x20fc2fb884909b6 0x283e30c8611141e 0x11a414889930b85) (w 0x24145e78aff0666 0x28824c9c3ed166a 0x134c1768a3382e2 0x242c10e83cd0d0a)) (q (w 0x1cb45de8b491076 0x20fc2fb88490a3a 0x28242c781ef1326 0x187c3b6877313aa) (w 0x283c4258559165a 0xcfc2fd8807108a 0x18442ea85c510a6 0x1d740a88619056a))))) (q (q (q (q (w 0x29c4be8025006e 0x5c40cd89f092fb 0xeb41dd878109a6 0x18442e2885312fa) (w 0x29c0a88619056a 0x5c45644151804a 0x17543758ae08f03 0x289c29586110c32)) (q (w 0x2dac4238151109a 0x29c01b875d062e 0x299c3ae4151804a 0x1e02375c0a7006e) (w 0x1e0626584cf079a 0x210437583df1071 0x29c0a8846b10a6 0x1b1c4858b909073))) (q (q (w 0x15642658781079a 0xad441c87819096 0x941ef86eb0c32 0xdc053875d08d6) (w 0xf7e0a888531082 0x20fc265835b1629 0x2c9442683df166a 0xdc3ae815108d6)) (q (w 0xad43c08025014e 0x132c1d6835b0c32 0x5442358b25109a 0x29c01b875d10a6) (w 0xbac3874151804a 0x20ec3f4812d08b2 0xad4403883d108a 0x1f1c0b8852b109a)))) (q (q (q (w 0x132c24688410946 0xd5c21b81170f46 0x1854308835b09a6 0x29c3ae81510ba2) (w 0x1c341ec8025006e 0x9401b85d10c22 0x14944248af502a2 0xdc3ae85d10c22)) (q (w 0x45e0a880a7004a 0x185408b8291165d 0x5442e886110a4a 0x9401b80a70eba) (w 0x18441ad84cb08d6 0x29c3ae81510ba2 0x2f2a012c025006e 0x15c4191403785d2))) (q (q (w 0x45e11a821a814f 0x54618c85dd14f5 0xc8a175c4130645 0x2efc19143df8e0e) (w 0x1c742c746eb936a 0x1c3650e84668e0f 0x19223aec3190955 0x1a9a3c0c25f04c2)) (q (w 0x1d542e747c784fa 0x1d242e747558dae 0xa2c20387548e93 0xfc408184328517) (w 0x20e62e985ba900f 0xa2e312828b0c3d 0x1c82420c51f160d 0x7ec2ce48459242))))))) (q (q (q (q (q (w 0x21261c78a70908f 0x1312425c26d0b79 0x214e2c5884d8e3a 0x31d2490c1dd0a15) (w 0xc74573497d87e6 0x149c16486129327 0x283e4cc82d493e3 0x1c1e1e18707095d)) (q (w 0x282451ec3b70b21 0x28f62878a3c94cf 0x21255fc13308b1 0x304071408588e2) (w 0x89c0878409050a 0x53c0a6845903d6 0x19dc4ca8303060a 0xb7c39087150d96))) (q (q (w 0xe1c204868e81c7 0x53c0a681eb044e 0xbcc24189a6844f 0x1a3e4ea83a88813) (w 0x2b26238898318ed 0x1892571c4db0aa9 0xd9c22d4ae585d2 0x2bce5748c7695cf)) (q (w 0x183257ac64b14b9 0xafc616451b8a36 0x1a741244b07889e 0x4d409c8646962b) (w 0xae41768302962f 0xc0c14386229647 0x9543214b2585da 0x25ac63b4b3584a2)))) (q (q (q (w 0x4ec3224b4985c2 0x12741914137826e 0x2dae2658b638942 0x2dbe16d82b70605) (w 0x27925c2c4a514a5 0x9540dd49e58792 0x81430c4b9384a2 0x1922559cab11566)) (q (w 0x3343534b99857a 0x2ec623584c0975f 0xdda5d9c3670a89 0xe9a5dfc54f0722) (w 0x33c0b34bcb93ae 0xd7c01540cf82c6 0x18da5e7c0bb040a 0x2f4a5e8c2370476))) (q (q (w 0x187a5e9c0cb09b6 0x8dc2cd46098c12 0x2f8e096816a97ab 0x29620c6c18d0f81) (w 0x28e61748a151472 0x18425f7c9b508c9 0x31045394bf998c6 0x1a96352824a9803)) (q (w 0x24f652e820f1279 0xc12603c38d07a9 0x3540d8496b92d6 0x119c2088a74982b) (w 0xfb42e14a7588d2 0x31061108a289833 0x2bd61318af518ed 0x316616f818b0609))))) (q (q (q (q (w 0x316e2aa81170a99 0xc8a39ac7350a85 0x7445144c618666 0x1c7426341d183a6) (w 0xe6c25544c794ba 0x1e0a631c6350c66 0x281c4704c6984ba 0x31ae31e8590940f)) (q (w 0x2e5a636c357086d 0xd42864b978c5a 0x143c2c640338066 0x31ce12c8c7698df) (w 0x31d619183e917dd 0x53263dc51f0a0d 0x1652070c13101c2 0xe442aa41318a56))) (q (q (w 0x96c5214c7d8a9e 0x24c04e877e9487 0x32061dd859098ff 0x1e2a429c3b710a5) (w 0x2f2c2624c838776 0x96c4f94bcb876e 0x1fb40c18784990b 0x4ac3ee4c8790ea)) (q (w 0x1302644c8670ffe 0x15cc2a74c8b8906 0x22942fb88e8991b 0x134c0a984b0991f) (w 0xedc1d341538996 0x324e04e87ec9923 0x237400a80110e49 0x54008880c992b)))) (q (q (w 0x1d7c1d34c9790c2 0x325e00b8c969933 0x1fe400880150e25 0x204264dc7f9002e) (w 0x21e40088015002e 0x16741cb8a24993b 0xd9c5b34a258b2e 0x30fc19d4c9f8772)) (w 0x328e26d850c9943 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,1053922586415644778),(18,46),(21,515043509127709532471063355532),(22,126455112851593),(25,127008760782983),(27,940939013525403965817992208413),(66,309514329630174497402702397472),(83,8892398125847609508040),(101,1094504467595583690),(103,8117414157133615882380),(104,116560246309013),(107,1089990971021230278),(112,703177750965524787600633831443),(113,480495319308519437382797690381242216980506),(133,47525417885100442990887960881211252750),(139,15906201738),(152,1121528814205796553),(155,122407096840658888262115334),(163,14631010459),(164,1414228693312036890),(168,9335174029561080611029),(169,76170628652456088264343707),(198,702614870398582801),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,99515601338502),(230,194621209362531),(232,17115838850114959986196219847254360074),(234,1324114368224616454),(237,623993417178057513059625566343),(239,126455112851590),(257,16712106153),(265,1139539913509396685),(266,2150183021712667094620374800023562),(267,10994736881380184383498),(269,11544125578),(275,212523165492200682788326650029407069528578917757329434),(313,1378164161628233746),(316,133052988022930),(325,517249969341432039186687935647780430217282),(328,15705358563),(373,1103507267192979656),(393,70124486732194071539032209),(394,14794739153262386675778),(408,12027736550504451858438),(425,125732122559049518329413640),(432,7674750867052342616200),(437,12175328519691929477130),(457,13577366650333239771233),(495,626472924366164552817562976456),(496,12470512451469814947858),(499,132506721296465),(508,73148646153823890047664332),(516,37782510927659965920575517),(538,1012735900393173226457181380626),(578,2028478672963555933725056765018140),(579,2515266406971510306941989988876316),(598,1135030266232520860),(599,12987016787981636993041),(604,127558852821063),(605,53199119357155448965939336),(611,2535581007247682056356713288040480),(620,16242262243),(622,1117027414004367540),(623,16242229475),(624,8929287106547042967691),(653,62481017768964913116192491671568973864),(654,13282196222757367775272),(660,122407429021691294629068866),(664,136905573867689),(665,1080992019110232232),(666,74962293209726508034818248),(667,1117024664621220008),(669,9298280542513038762185),(692,13429734148749316948012),(693,2515288693821595292415957181939756),(694,13429788193594314162220),(705,15101296721),(706,76171219020335037466517712),(707,1135039063399170220),(721,136904768807138),(722,37783175023967314756722717),(729,139104932921525),(743,13724918087124272185396),(754,1135043461982863540),(755,1135041812513849524),(756,1135043461982617785),(757,1135043461982617780),(764,1751966233396035670),(772,114852565094403134571905113),(773,1020099166546597742856454406176),(797,14351864145614343323654),(798,3121521),(799,14499438098204019736582),(800,14647012050793696149510),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3023169),(806,3514655),(807,3547451),(808,1558361475654434842),(812,3481873),(813,3514641),(814,3547409),(815,2028448957264014187371642338213922),(816,3186967),(820,3449113),(821,3547417),(825,3416349),(826,3514653),(827,3547421),(828,3023135),(832,67703240459649755101003806),(833,3547423),(834,14499591230488700059682),(835,14647165183078376472610),(836,14794739135668052885538),(837,14499591248083033849922),(838,1801505829297111126),(839,227054520418318),(840,3186983),(843,3350823),(844,3219755),(846,2629935),(848,3481903),(850,34155991687194967395319822),(851,34458075442046894512341010),(852,3219763),(854,3350835),(856,3383611),(857,2744635),(860,1711498158918041660),(862,3350845),(863,80273610948675),(869,3547457),(870,3187043),(871,2028448957264014187361744988487686),(872,1765477032278147158),(873,14647165200672710262850),(874,1819520227806593110),(875,14942313105852063088706),(876,15052993570294320398402),(877,3187015),(878,130306826453197),(880,1837534626316075094),(881,3187019),(882,3219787),(883,3318091),(885,76473745632148873740386504),(887,3481935),(888,3514703),(890,2312442308819152052944432278290450),(892,1139544311555875029),(893,1044962121573015718),(894,3449175),(899,34156139337730741036646417),(900,2842911),(902,8412701696994047139994),(904,76473745663678469782593736),(905,80273610948638),(908,12684976266),(910,3023201),(911,3219811),(913,1035908187906162790),(914,1089951383434608754),(921,3383659),(922,1364650067902414890),(923,3481963),(929,1080944184179867760),(931,1139544862318100653),(932,2434178864865468816020628893401122),(933,702641815480746012),(934,626472924476876542457211945160),(936,9187523510829668032710),(938,2434178864865468816033824912195636),(940,1116972981198831736),(941,26296350451642499535708185),(942,8265136760399987286172),(943,2842959),(944,127008761372807),(945,11585118278274758623261),(946,3449209),(947,127008023134343),(948,11584825526706189361181),(949,8412526043962317013138),(951,1715933586945441880),(952,1558304301049856026),(956,1288047087694594065),(960,123616834470152191827386402),(976,684627416971264024),(994,11806208973589243494429),(995,34458075464564892649193490),(1011,1562766664964194318),(1027,16309215379),(1028,1121528814205984976),(1030,80273610948666),(1032,80273610948672),(1033,1085489020191482032),(1035,963869287847886934),(1037,981864992377716826),(1039,1008886590141939808),(1041,9003105606939157643476),(1043,32342160285460896812359702),(1045,120960977158219),(1047,109411771653769707727052827),(1049,1878069771875614780),(1051,1135006073687965820),(1052,1121529913046376658),(1056,1121529914053189863),(1057,9187573052624927908041),(1058,1589806406348177440),(1059,1085495067505270953),(1060,1026942225236975816),(1061,134156727894067),(1062,1661881594719895584),(1065,4169450606599229603872),(1154,133605361377478),(1155,13429788191944845393964),(1156,5050916748228279694518374927663136),(1157,9664602161),(1158,1504264404458881094),(1159,100954456603869159950467142),(1160,72846451646456524242059469),(1161,3383583),(1162,2629919),(1163,9150621011629736509529),(1164,2842945),(1165,1292568831210160160),(1166,9150666047626010296409),(1167,10551947470165694996502),(1168,127558852591751),(1169,1292568830941724704),(1170,1008859099196284955),(1171,1094503917638443206),(1172,3383599),(1173,12986944725439260139551),(1174,1035947767907999771),(1175,1589788262728417302),(1176,1589788262728384526),(1177,1058466873409249419),(1178,623996742166823858302160109778),(1179,1139544862318485724),(1180,9039999100585275711690),(1181,2515288693821595256373964144181282),(1182,309519165923712734181814820878),(1183,11806425149669892284448),(1184,2482463),(1185,8855139778499468304443),(1186,792347517355601883927392223264),(1187,118210788794503),(1188,15436791929),(1189,16644882646),(1190,10551947470165694996494),(1191,86441775180659589822799886),(1192,109416679050661412314103857),(1193,990912328101912715),(1194,1441253589946695712),(1195,11142315338119512449038),(1196,1360145914559447054),(1197,1008885485730537503),(1198,1058470721632542810),(1199,11806479192865622130736),(1200,118211795427475),(1201,118211527385238),(1202,126457864577158),(1203,1364608281359892494),(1204,139104596893867),(1205,19647258443765338347929626),(1206,19647258443769736931393568),(1207,309514328670813196232205615135),(1208,995363693812990016),(1209,1139543212648366288),(1210,19647258394216945615552526),(1211,3121505),(1212,136905574195401),(1213,963850593868234838),(1214,1094495670428213395),(1215,3514721),(1216,2892097),(1217,1445708812874547232),(1218,29319845686888028388589600),(1219,132506252288160),(1220,2744623),(1221,166581380890638),(1222,3121439),(1223,1292586425543950368),(1224,3121473),(1225,9335169527061703000269),(1226,3383643),(1227,2892123),(1228,2842939),(1229,3416379),(1230,2580767),(1231,707150362641645626),(1232,3121499),(1233,1134987379708313724),(1234,1139536065151606984),(1235,29319845722916825407553568),(1236,1445681871819423758),(1237,16980418716),(1238,16980418780),(1239,138555109851260),(1240,1013428127953846422),(1241,3547439),(1242,1139536064883155144),(1243,3416445),(1244,297135834677144667480610062360),(1245,136354475982944),(1246,14315123807345938333762),(1247,16644751418),(1248,16644751390),(1249,990912324880752787),(1250,139104933011640),(1251,2892079),(1252,120410952876179),(1253,16644980800),(1254,16242098240),(1255,1139547611231699122),(1256,1094504467595583658),(1257,19647258394225192422604814),(1258,3383631),(1259,2892111),(1260,3416411),(1261,1139547611097473208),(1262,139104933011688),(1263,2744607),(1264,2951794321361710825489),(1265,9187528005075795230806),(1266,1139543210634641553),(1267,127558852591785),(1268,16644874454),(1269,1134992872366907451),(1270,1035913683047817277),(1271,1089956879381569597),(1272,136905574113449),(1273,19647110820264355939139598),(1274,74957828291418468139728920),(1275,8892393620597372199057),(1276,16309330130),(1277,14508844000472858901004302),(1278,8892375605098747134086),(1279,118211795402899),(1280,132505111175335),(1281,16242098279),(1282,126454307012635),(1283,15369437304),(1284,3481969),(1285,1914091971019407408),(1286,34156139261156903793066016),(1287,1562782060006162458),(1288,9298167939323382202461),(1289,129206173802669),(1290,94905289007684416478355482),(1291,11806208971939372072977),(1292,34156139369233948128624654),(1293,6494024117452704669832),(1294,1026942225773822109),(1295,101716705247376),(1296,37783211921949166198521888),(1297,3121515),(1298,9298244509318241452204),(1299,1085492869623087313),(1300,2028404384168011861222355525255174),(1301,132506990542897),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1304,309504657042841299420975341582),(1305,48663876447975390342250552),(1306,9298167940976341516444),(1307,136347495784491),(1308,309519165923766777377276010522),(1309,129207784136843),(1310,1657452763561074736),(1311,129207784038539),(1312,1139543212648317098),(1313,34156139369243293977493518),(1314,32644945066126123295129626),(1315,139104060407989),(1316,13355929156954310008879),(1317,3416427),(1318,139102986403949),(1319,1085497268072218825),(1320,1139545411738575036),(1321,1139547609688088764),(1322,131951059542065),(1323,1080943079768596527),(1324,14020088508102268911676),(1325,1094495120404332698),(1326,13577366650333239574576),(1327,1026944424931451080),(1328,702630265642000443),(1329,120410617782426),(1330,123709756711120),(1331,1914091971019546672),(1332,103915929870492),(1333,68917073743777162006716566),(1334,132505110683697),(1335,58828167438379),(1336,1026942225236984008),(1337,9298280542513307353300),(1338,8412701700842472407194),(1339,16711614569),(1340,16710967353),(1341,9187577558973267345608),(1342,34156139261147557071765518),(1343,1135044011537268948),(1344,15101173920),(1345,136905573728361),(1346,8043744272225300602907),(1347,13577348635934797078569),(1348,133605361377430),(1349,1139539913039519898),(1350,133605831188693),(1351,1094498968963555482),(1352,1139544861244612796),(1353,8154384215269987958920),(1354,10551929440923711389721),(1355,27808651491856696322809878),(1356,183631797157902),(1357,127007620407462),(1358,1099011915513651410),(1359,1292566082363932698),(1360,11585118263981107462170),(1361,1053963273782313164),(1362,11806479192865420607517),(1363,131956496572573),(1364,37783101309053563839332412),(1365,73752592532275843088703636),(1366,139104530219189),(1367,13356005721448725102666),(1368,109412682498185),(1369,136902553567369),(1370,1121528813870252208),(1371,12765628834750780399645),(1372,1292586425275514912),(1373,29319698112917294823981070),(1374,10551803340134145040406),(1375,12765561280206010277917),(1376,68916704768357243251392650),(1377,5756068777307792465944),(1378,12765709902292852490266),(1379,29319845736440270149648410),(1380,309514329630138468605683433504),(1381,16712097973),(1382,1657386792527863856),(1383,1585329197751697440),(1384,5050916748228279694518374927654944),(1385,3579064711052293357600),(1386,1661881594988331040),(1387,29319698112917294823981078),(1388,1657386792527921249),(1389,126458267320520),(1390,132506655146153),(1391,1585320401054539808),(1392,9298244509318241714380),(1393,1094503917571096746),(1394,14020088505352482938909),(1395,1558304301117038618),(1396,1445724207111176252),(1397,309517654397557380915957006361),(1398,1121530463809020113),(1399,1094498968359346327),(1400,11584848044704326213661),(1401,309517654212968340240143351840),(1402,309519165923712737481087778833),(1403,123709018022033),(1404,626470808782878213465190269129),(1405,16712007849),(1406,626472622171585122908373622984),(1407,14430126215),(1408,133605831123122),(1409,1094498968963268755),(1410,76473524199155247959220377),(1411,36573585126059736060657689),(1412,14430126259),(1413,15906644173),(1414,120960976511003),(1415,136904701657257),(1416,1562802403186180128),(1417,240188176272891670370858786847),(1418,1445681871819456526),(1419,123615100291544634567647238),(1420,136905574195431),(1421,1418702609883824188),(1422,2951812335760220307470),(1423,2730433392477196206094),(1424,1292583126337929242),(1425,11806479223652350337056),(1426,114859759342597481028821024),(1427,61357597517900201402712124),(1428,16712106163),(1429,1139547611231781084),(1430,37783212016548400826384464),(1431,134156727894201),(1432,136905506963637),(1433,37783396483989137116569680),(1434,117269494144196338226946082),(1435,8560329705974331408583),(1436,1044962122311319752),(1437,123709823754443),(1438,1139544862049927341),(1439,1855613346994094172),(1440,129758143275051),(1441,1058456975791521948),(1442,16712106165),(1443,11584965138294637936671),(1444,37781330205425513064038426),(1445,62870046267194771252543623),(1446,1058469622188753101),(1447,8855486620552901755047),(1448,111531339468361326855413834),(1449,133602609111139),(1450,136905506832565),(1451,12765561280205473407007),(1452,16711852213),(1453,626471413208890032881827225804),(1454,76171477315282266889027794),(1455,4237577169922119083631047376055497164277121058),(1456,309519165813032273038830600224),(1457,1026944424931295389),(1458,1508759207657734176),(1459,3579082725450802528270),(1460,6789163015433339715729),(1461,1026944424058880157),(1462,3514715),(1463,11806208973589042167833),(1464,76171477315273469722001586),(1465,616531922665432936812076728352),(1466,1139544861982810325),(1467,1062978719844090060),(1468,27808651527870649867649046),(1469,8296213655892576140887563882840074),(1470,1085496717980950733),(1471,1414228693312036906),(1472,9335151509363786260680),(1473,1012672734756945604285477224482),(1474,1139547609218121885),(1475,1950094376806318112),(1476,1089990971021205705),(1477,4612172457219889520669),(1478,1121529914053157077),(1479,12765709907790410276893),(1480,1914091971287842864),(1481,122105197422654854925770786),(1482,133597307232307),(1483,1103514964445528253),(1484,1012671525831125987457279295522),(1485,100957481266341228285886534),(1486,134156727500883),(1487,127000640020519),(1488,1657386792527462417),(1489,2951812335760220307473),(1490,623997044324487282064988283088),(1491,4169297444625050714129),(1492,4612194984015260246045),(1493,1139540462862180509),(1494,8966104026352293486731),(1495,34458075581659033186435112),(1496,1585388571379564576),(1497,1630361895557619754),(1498,1094498419207758029),(1499,37783211921963461326110746),(1500,1445724207648047164),(1501,1139539913106366621),(1502,16711999657),(1503,8670987648019666911370),(1504,14430126265),(1505,14429634643),(1506,9298240006267967611082),(1507,4612208486017445355549),(1508,233651187531790),(1509,4169401058205691543566),(1510,1292568831210225696),(1511,70427603630808318149271692),(1512,139102986313901),(1513,76171292834334579537576138),(1514,1085497266528559277),(1515,940931153109499728499986358304),(1516,14430027799),(1517,2271899778577775247328590166507564),(1518,2271899778577775247328590166507581),(1519,76473450479742294387597524),(1520,13318999609771288756258),(1521,10551947455322220896270),(1522,9298244509318174605513),(1523,1878069771875745852),(1524,13577366650333239771216),(1525,9335119983616638746824),(1526,118211594363047),(1527,9335079442422691332250),(1528,34155991687204313848217632),(1529,12765709898993713274909),(1530,1139545411738632373),(1531,9335169527061367455956),(1532,9298280542513307353309),(1533,124829523484122247777181770),(1534,1062978719844114637),(1535,11806353092076122865689),(1536,623997044361407791260415721672),(1537,7383693401798483610300883088785451),(1538,127008761258119),(1539,1008921229120831632),(1540,8966203116541158547657),(1541,1932097572630626384),(1542,1139536064882999453),(1543,9335115476166841434269),(1544,127008023134409),(1545,9187564044325960188108),(1546,98416425255046),(1547,1058470172011749515),(1548,1094498968963571890),(1549,14020088509751939129436),(1550,1089998118048161993),(1551,14610325769466728251436),(1552,1085494518957547718),(1553,1085494518957662409),(1554,1558361475721682970),(1555,1121523315976626377),(1556,14430027929),(1557,127008023060633),(1558,29319845722916825407619104),(1559,127008023060630),(1560,1062978719844090057),(1561,8043744303020015976651),(1562,132506990485703),(1563,132506990485680),(1564,1589806406616678432),(1565,133605092925590),(1566,1085494518219423945),(1567,127008761258150),(1568,16616688737389691836617105506075492358),(1569,1135043461982617789),(1570,8966180598543021744346),(1571,127008022642823),(1572,118210990096519),(1573,9335137998014275797193),(1574,29319845686869884500394006),(1575,74055672631994579100000460),(1576,626471110829865676385589756092),(1577,8929215044004330766538),(1578,8929282601297611768013),(1579,8892357587952868163744),(1580,11806208973588706598929),(1581,129207784521866),(1582,15503908999),(1583,11806479192865622130720),(1584,8523422700980582056135),(1585,76473561110659443088392348),(1586,76171514204273961842016477),(1587,9298280542513911333065),(1588,648580472641036335),(1589,1715933587415105584),(1590,128107534688406),(1591,1657452763561164848),(1592,1139539913106604205),(1593,96718677547955175890878481),(1594,76473524235186243397812378),(1595,11806479192865622065184),(1596,136905372786914),(1597,1121528813870399654),(1598,129207784546474),(1599,9664061455),(1600,1657386792259026961),(1601,1008885488952279121),(1602,279794095989311702883513843726),(1603,123154966511649),(1604,131951865233435),(1605,12987070831177165439005),(1606,1085496717980573866),(1607,131956832125040),(1608,1504264404458881038),(1609,4295352335),(1610,8929034874177625145458),(1611,1026919682631073850),(1612,190770636734478),(1613,98967590600734),(1614,98967590600768),(1615,32342344757422825721176078),(1616,8523413693230698774662),(1617,1094503917571063974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda652c4db0a0d 0x294426e4ca78822 0x12e025811a94a3 0x179259ecb3d0c61) (w 0x11cc3f145e594a2 0xedc2624a5188e2 0x32ae18e83d49953 0x32b63f0844f0f35)) (q (w 0x1f22657ca270b39 0xe9a658c85d08e6 0x15bc2cb4cb393aa 0x192439481cc996b) (w 0xe961b383a4996f 0x10ca65cc367074d 0x2f243854cbb87e2 0x22f25e4c457064a))) (q (q (w 0x294652887d10906 0x32f62678a810961 0x1ae265fc5d10c65 0x17145ce4cc1936e) (w 0xc5c18c84b0973b 0x28465288a109987 0x1ff2528ccc3099d 0x133c3fa4cc58ab2)) (q (w 0x2cac4004cc7832a 0x33263f889c10bea 0x332e1e383cd0645 0x12aa666c2351935) (w 0x30341ca89a5136a 0x15cc2a84ccf882e 0x334e0a1846699a3 0x16440b883ad09a5)))) (q (q (q (w 0x1dcc3658a09060a 0x1fb412d86230eee 0x740224cd58fd2 0xc64655404586a2) (w 0x32ae16589c086a3 0x17bc4008cbf1005 0x2a342654cd78be6 0x336e288858c99b3)) (q (w 0x337613282671935 0x2f9266fc04f0235 0x326a5f2c319144e 0x16542ce857d03ea) (w 0x338e0ca87ec99c3 0x2002672c5f10fe1 0x200c2e88ce78bea 0x190a672c7f119ca))) (q (q (w 0x7c19882830db6 0xea4183830503e2 0x196c37886c10156 0x31fc12586a31252) (w 0x3394670841d075a 0x1fdc3f2833f0a42 0x7e279877f039e 0x7c62b78bf5126d)) (q (w 0x200c11b852b0b3d 0x293c3fd85ef19ae 0x2774400465b8afa 0x2fd62f785f31006) (w 0x1fa4319801f0fd9 0x30dc671824f046e 0x1dfc5fa87fb0a16 0x196c1ad8355079e))))) (q (q (q (q (w 0x7e2be821d038e 0x2fd63198ccf0c6d 0xa1406085af0d4d 0xc0c0a682d303d6) (w 0x1b2c33b864f158e 0x130c340872101c6 0x1fdc3f284730266 0x3063f687f5031e)) (q (w 0x175c230838d0645 0x147c2cb40e387da 0x17cc40187fb050b 0x3043f94ccf8bda) (w 0x175c0718a270183 0xb641d6862d1992 0x302071c7f917ea 0x38c3188b81136a))) (q (q (w 0x1fac3e08ccf1002 0x2fd416c82f9046e 0x15f410e87f9075a 0x3042be8bd48183) (w 0x1ff463f8c9e81c7 0x1fa43f685510316 0x166c66e822f0efe 0x1fd43f987c1071e)) (q (w 0x26944da8c0d0646 0x18cc31b846b082e 0x71c3fc80c101c6 0x289c3fa40c18afa) (w 0x30418c865b003e 0x1dc0a2401f8ff2 0x38e51384ca8183 0x18ca316c52d15f5)))) (q (q (q (w 0x177c5a2465b8ade 0x18b45c0cc9b168b 0x327e2fb87f097ab 0xc8a664c3670fe5) (w 0x3c19e4ccf879e 0x18d266bc3fb01ae 0x2ca42de4ce185ee 0x2cba672c54719c7)) (q (w 0x6dc1394b2f89b6 0x191434a86ab03aa 0xb4416a80230192 0x24a435882470492) (w 0x6de10783010d82 0x1ac4124805b05a9 0x6dc360805b9252 0x16a0dbc20f0602))) (q (q (w 0x83c2a0405b841e 0x16f426d8a7a8d2b 0x1c4549877e99d3 0x86c4bf84c1032a) (w 0x33542a887750fea 0xb84235838f0c46 0x1dfa549c7eb0fda 0x2d840b88a1b198e)) (q (w 0x86c03583a1075a 0x14cc0e1820503fe 0x96c3f580cb0aa2 0x143c3ff87ed0fd2) (w 0xedc63586229437 0x1fcc26587f508e2 0x96c50d836d071a 0xb8428787ff0fd2)))))) (q (q (q (q (q (w 0x31da50dc7eb0fda 0x7fc2c88a93097a 0x1b2c50481c3040a 0x1ddc3b987f50a66) (w 0xe3c3118cd50196 0xc8c1708a1b08d6 0x17142e885d3100a 0x1fac3fc850f19d2)) (q (w 0x1ffc3f687e904b6 0x14ce23887f2897b 0x1754549c1d91935 0x326a635c4db0b76) (w 0x15545e9823515ba 0x1f02663c4db0196 0x2e2c120823f02ca 0x335640285570b0e))) (q (q (w 0x9dc38983391381 0x3c1fb4ce980f2 0xfc43894ceb8676 0xdb46754ced8672) (w 0xfcc3894ceb8646 0x33ac18b833716ee 0x33a42e18b0119da 0x136c3fc854b00f2)) (q (w 0xfcc1b9871299d3 0x15dc5494c339866 0x16ec2e18b5d0526 0xccc19b8c3f1866) (w 0x31f42a787f90632 0xcea549c4db19d2 0x35600780d50866 0x2ce40e18c8d0a6d)))) (q (q (q (w 0x354389833903b6 0xfa42dd85db0bae 0xc8c580854f06e6 0x1fe46748c7d1526) (w 0x33543f540d589b6 0x2a342a78c9b191a 0x136c3fc8c7d0646 0x70c56e858683b7)) (q (w 0x16ec2ed841903b6 0x1dc19d83e50df2 0x3543f98377001a 0x153c63e8a930646) (w 0x136c3fc836319d2 0x16ec2ed8cc681ab 0x136c18e83e50df2 0x96c0c7868083b7))) (q (q (w 0x28443f682e9076e 0x59458587c10fea 0x9d42de829b053a 0x1ffc402839b0fd2) (w 0x31fc52187ec8d03 0x143c0ff8205016a 0x1a0464d81d90a0e 0x15c41cb85750ffe)) (q (w 0x1fa43f581db0646 0x28fc03a806b0676 0x8d42ab87f9001a 0x3542aa82090196) (w 0x2fac5ae468189b6 0x136c3fc8ced03b6 0x27040edc0d50196 0x1d40ed46818d02))))) (q (q (q (q (w 0x155434089c114b6 0x270206ac4db01aa 0x326a06ac0d50666 0x155411a81db961e) (w 0xc5c19b8c330196 0x3542ea85d309b6 0x32c2938ccc8d03 0xc8c6758b3918fa)) (q (w 0x136c3fc8ced0d02 0x1a0606a85d50ba6 0x326c2938c6b0a0d 0x35426d80cb046a) (w 0x2a4e13b87129487 0x202450d85070072 0x290c1c6838f0722 0x17143fc832318fa))) (q (q (w 0x170c06a85d50ba6 0xcdc5494a1b89b6 0x136c34085c31436 0x136c6714337900a) (w 0x274219bc0d5066e 0x2c3c64d857712d2 0x136c2e885bd04ea 0x153c67285548d03)) (q (w 0x35434083370432 0xa8430c4a1b89b6 0x174c1918525187e 0x326c10c8c7d1436) (w 0xcdc3fc8275161e 0x286e26d80d50d02 0x31f419183331865 0xcdc00687f90aaa)))) (q (q (q (w 0x2c042e180d50d02 0x76a521c4db1436 0x16f42ea8a430432 0x35434083371436) (w 0x148419140d589b6 0xc5c5e941db8ae2 0x17542ec81db0a6e 0x326c13a85bd1602)) (q (w 0x1fe403c82190196 0x249c26d850d03f2 0x45e08b833781aa 0xcdc340c1c70435) (w 0x149428f84bc9437 0x45c20985b90bd6 0x12f606a89271436 0x374521c1dd0e25))) (q (q (w 0x2a4c25e85bc9527 0x136c286861b066e 0x9dc52144bd81aa 0x11ac31b4a438a1a) (w 0x45c61885369527 0x16f425e88050ba2 0xcdc52185c307e6 0x249c26d850d03f2)) (q (w 0x1d14640411781aa 0x1dfc12e82471252 0xd7c3898033016a 0x1ffc29b811706b6) (w 0x12f440285d1003e 0x1fa452185bd0b86 0x286c64d822f0466 0x73c2878209066e))))))) (q (q (q (q (q (q (w 0x249c26d850d03f2 0x2ab464d403381aa 0x249c28681f90aee 0x136c019854f01aa) (w 0x31fc12e8a18822f 0x290c51f80b50efe 0x14340e789270a1e 0xcc2a7855701aa)) (q (w 0x17ac2de87e909b6 0x14dc18c835b06be 0x354493850d03f2 0x90411d81c70ffe) (w 0x153c08b8c7d0b0e 0x3352119c4db0066 0x1fcc3f58a4300ee 0x2c042dd83e9082a))) (q (q (w 0x149419185d3151a 0x35449387f90466 0x15541b18c7d0a9e 0x45e08b84db0066) (w 0x76c64d82751601 0x7e43fc8117191a 0x153c06a89270a1a 0xc8a019c4db0066)) (q (w 0x1dc0a540d58a4a 0x8ce1588436822f 0xcde60682f90c71 0x1e7225ec35b0a6d) (w 0x37413c4639889e 0x16e614985b901bb 0x286618c831d07ad 0x286e5fc8a730996)))) (q (q (q (w 0x290e217835715b5 0x29ce3dd84431191 0x1ff25f5c33d086d 0x256412483a71682) (w 0x1fa43bf8c7f0772 0x30c61e88c7e8fd3 0x2c04619c3e51611 0x331e019880098d7)) (q (w 0x33362f785ed0ff6 0x2892518c1951461 0xd5c30c4a258a5a 0x1c0ea4cd5885e) (w 0x1cac39686910d16 0x1e27281e90a3a 0x1fd2671c35900a1 0x6564ad877f032a))) (q (q (w 0x33824adca4d0b1d 0x15d431b4a4d8bb2 0x3396104855099c3 0xc8a56acad50b21) (w 0x123c26745e18bc2 0xe341cb855099d3 0x48e073812299d7 0x2f2a676c09d02d9)) (q (w 0x178c1914bcb813a 0xb7c0c789848bc7 0x2e5e20b8b96930b 0x321a5a7c4ed169d) (w 0x79c0224195832a 0x79e2eb8b74808b 0x13823b5c0170ed5 0xc6c63344e189d6))))) (q (q (q (q (w 0x76e27781da96eb 0x1bd25aec9f916b9 0xc840a846f5861a 0x1d56274875482a3) (w 0xcda204c18f0811 0x70c51243378392 0x7460d281d0944b 0x27e04f800d0141)) (q (w 0x1692050c4a51609 0xc5c57c45a585d2 0x2c160c98b0695f3 0x16f2583c861192d) (w 0x5122f5cb010bd6 0x2882633c00d001e 0x17144368c8785e6 0x1844235848d056a))) (q (q (w 0x17bc43584cb0c32 0x325e1ab835510c6 0x1b042468aa510d9 0x186448984cb056a) (w 0xccc42c89bf152a 0x4941ab8355192e 0x6743d287c902e2 0x21540cd81470fd6)) (q (w 0x249c26d8b36992f 0x33be4bf84c0966f 0x2dda678c3b90f31 0x13bc2cb4cf389de) (w 0x30fc29b4cf589da 0xd8c6484cf78a0e 0x33ee1b387fc99f3 0x153c2a680790435)))) (q (q (q (w 0x1e4117821a99fb 0x2aa67fc9d10196 0x147201ec03d011a 0x31f42c3408d97c2) (w 0xbec31a4be18a9e 0x5400b87589a03 0x1432681c8e10022 0x176c2e04ca19942)) (q (w 0x341620984328b83 0x2fcc683c9a10c45 0x1db44ca8b8e9a13 0x15f42f287469a17) (w 0x5400b81b29a1b 0x6b2687c4eb0022 0x104c2f34d11802e 0x34561dd87949a27))) (q (q (w 0x300235dc6890d75 0xfb42dd4d17882e 0x346e1f68afe9a33 0x49e09481270c8d) (w 0x297268ec0f10c8d 0x186231eca590c7a 0x4043ce4d1f86b6 0x348e12e877e9a43)) (q (w 0x188a692c1d91941 0x1ff25cec459173a 0x34a64008d278066 0x34ae16282c91a1d) (w 0x34b603a807914b5 0x1e82697c9a90601 0x443d98015002e 0x10a40b64d318f66)))))) (q (q (q (q (q (w 0x5400880189a67 0x320269ac8d5002e 0x19fc4f08a0909ea 0x2441dd894d027a) (w 0x92434e83009a6f 0x5c00881ae8d3b 0x34ee09587d09a73 0x255a69ec16b129a)) (q (w 0x1f6a39ac20f0e6a 0xb44169820f0256 0x34fe69e867b1336 0x29126a0c5d10c25) (w 0xd9c4564a45841e 0x34ee09e8d3a9a87 0xf526a2c9a5099d 0x4440f4d47872a))) (q (q (w 0x1f026a4c015002e 0x21626a5c133027a 0x35363d287eb01e6 0x353e12489411299) (w 0x1c8a6a4c8c11a91 0x234400a80170022 0x325600b8c949aa3 0x26261248989074d)) (q (w 0x24126a9c3630a85 0xd544824d5586ae 0x241427f8a429aaf 0x298c6aa8323151a) (w 0x24c26acc3ed08ca 0x356e5678931813a 0x1fd26aecc150865 0x96c1824d5f813a)))) (q (q (q (w 0xe7e1cf85869ac3 0x358e27b81e90a39 0x27ca6b2c09d13f5 0x1d5a6b3c259011e) (w 0xa0413985cf0d5a 0x13c427686108d5b 0x295c485887e9ad3 0x295e574895e9217)) (q (w 0x1fea574c5590d29 0x34226b5c7b502fa 0x116a684c2f308f2 0xae40db4a0f941e) (w 0x35b62f685ef05b6 0x91c0e181cf19ed 0x274403c82090436 0x58a6b7c4db0196))) (q (q (w 0x23c0b54d7188d6 0x11ec36b4d73827a 0x2ffe15f8bfe9aeb 0x1d5a5c1c2ed1705) (w 0xedc52e47578f02 0x11fc23d86d89aef 0xa1c3ab85ce9af3 0x212e2e2884a8eaf)) (q (w 0x35d256fc44b15bd 0x173465b4d7588fe 0x32de31085c78b8e 0x2ce26bdc1f30119) (w 0x7526bec50506aa 0x35fe12382490046 0xf042c5834f0989 0x1b1c5048d768b17))))) (q (q (q (q (w 0x360611189069aef 0x24fc16e82db1731 0x12fa5ccc25b060a 0x35dc18246098c12) (w 0x360e61f83229aef 0x361632186911afd 0x1a5c39f8d811afd 0x111c1c486d90dae)) (q (w 0x131426185190a2e 0x28244bf85910b1e 0x229a28bc6c70d92 0x22a44a585ed09b6) (w 0x15ae1c4856a8a33 0x120c44c897d0f9d 0x130a6c0c46b08e2 0x1b7c1984d8788e2))) (q (q (w 0x33ba6c4c6470dbf 0x188c51087750c0e 0x18042ff8c2c99df 0x2c342a245ff99de) (w 0x30b6358873305aa 0x184a677c1390c75 0x1a1c60f4d8b8a3e 0x36362878506983f)) (q (w 0x29b63128a6d0609 0x363e3c383d10b35 0x1b2c2ce824f12bd 0x1884493877706aa) (w 0x2c042e2832303b6 0x136c2ab85710b7a 0x15420edc2e113a2 0x332a4afc57106da)))) (q (q (q (w 0x364626984cf093a 0x5dc44d87870f9e 0x227c0b881850302 0x36561318c809b27) (w 0x365e2e18b0107ed 0x2ede1ec85c5176d 0x2e726cccb8d144d 0x5ba5cec9b713b2)) (q (w 0x134a6cdc2d5133a 0xd243674d9d9996 0x15c20780bd0042 0x13042618623070e) (w 0x53c0a6816b02d2 0x19d4326897f0eda 0x120c16986b70d62 0x313202bc2e90256))) (q (q (w 0x205a05ec13d08e2 0x32d21c3c2f705f2 0x30dc60646758a46 0x2a4a367c57d0c6e) (w 0x25fc2c784c30aae 0x2a4e36386c91412 0x1bd26cfc4470db1 0x1c2455b44038806)) (q (w 0x26d26d1c7791b43 0x119c44c4da5986e 0x18d26d3c125027a 0x32ba6d4c28f0526) (w 0x174431a4dab8a56 0x1c8434187789b5b 0xeb44044daf8986 0x36ce4f186189b63)))))))) (q (q (q (q (q (q (q (w 0x155c31085c51631 0x36d645088a5050a 0x32ba6dbc09d145d 0x227c45289e3171a) (w 0x2d4c3104db99142 0x4d46774b538d2a 0x36ee22584be99df 0x18426dec57b0645)) (q (w 0x17446d68c0d0a4a 0x293a6dfc8a1113e 0x93c1254dc19536 0x371604e883e9b87) (w 0xc6418e8a8d07bd 0x37264da86349b8f 0x1912637c55718dd 0x18d204ac099012a))) (q (q (w 0x15bc2cd40998bae 0x22943c383d11b97 0x3736127825b04b2 0x22943c3819b18ad) (w 0x315e44f825b04b2 0x360a6e7c3d109a1 0x1f3a6c1c4db0bae 0xb6416f8dad0946)) (q (w 0x374e4a082489ba3 0x3756238813d1739 0xdcc1918c0512f5 0x4946d38a8f06da) (w 0x227c28c8dc502d6 0xdaa4bdc94b10b2 0xa412683ab041e 0x4e458b86e3004e)))) (q (q (q (w 0x5ac0b68d79137a 0x11fc23d809d15be 0x27544bf85ff08e2 0x1b0436489131252) (w 0x227444381850606 0x2164170889b102a 0x3016455883f1152 0x1fc26ebc367141d)) (q (w 0x35d45c94c05980a 0x1c5463b8adf1bb3 0x9443534ddb8d82 0x30c107895705a2) (w 0x25ec0b6816b1146 0x376c48989290d62 0x22744438d81013a 0x168415c82bd102a))) (q (q (w 0x11c444c846b107e 0x1fc40c28c050bfe 0x226c42c82e11152 0x17b44544c059156) (w 0x30166028d81914e 0x375609e81491ba9 0x205a6edc36716ad 0x1a326eec2c50592)) (q (w 0xfa45aa4ddf862a 0x14b42958323102e 0x166c2ce85730ae2 0x174c30a4de1913e) (w 0x1a2c38184509bc7 0x8bc11d85508e07 0xb8412d8d769bcb 0x11ac2ab8a569aef))))) (q (q (q (q (w 0x5ac1048da70aa2 0xc1436089130d3a 0x1a7644d818505c2 0x188c20080cd0d59) (w 0x27644db82d308b2 0x4f44a6867b1336 0xd8c34e4a5788e2 0x74427e82b70756)) (q (w 0x2c332868d01f2 0x5ac1258135004e 0x82c489892913aa 0x28bc4ba86c1041a) (w 0x205444e8887060a 0x1fc40c2883f013a 0xb8460285fb0b42 0x1a7642c889b1156))) (q (q (w 0x174c1f48b290b7d 0x1e1c1e483cf0646 0x1a7412782591bc2 0x27452b8899113e) (w 0x16843f88185107e 0x22ac1708c050bf6 0x30b234ec8591136 0x13ec3e78c37143a)) (q (w 0x2d4c6da812b0aae 0x1ccc4db816b049a 0x1b0436189131252 0x227c15a829f0606) (w 0x83c517824f0b12 0x295c44c869d1146 0x1fc40c2883f013a 0xb8460285fb0b42)))) (q (q (q (w 0xa7e42c889b1156 0x166c2ce857f1825 0x2ca61e48cce94af 0x205c6f18a5794ae) (w 0x36cc27982911662 0x301444f8a25053e 0xb84517824f0b12 0x83c5188787030a)) (q (w 0x226c455869d1146 0x20fc3f8809d10b2 0x1a762358da6853f 0x25fc0b58cf9159e) (w 0x1b04364891313aa 0xa7c452825b060a 0x1fc40c2883f013a 0x216444d88ab05c2))) (q (q (w 0x28c610782d0853f 0x1d540dc828117b6 0x18943118385080e 0x1b0c1a486b1136e) (w 0xc1456480850d82 0x1f1a5a9c47105c2 0x304e16a82d10192 0x1b0c4db85f31b69)) (q (w 0x3b448f4ccf85c2 0x378604380b69b6b 0x58c26f846b15a1 0x49409587cf191a) (w 0x1e1c0d1808f02d6 0x99411782370472 0xa7c60282cb1bba 0x1b0448987f1107e)))))) (q (q (q (q (q (w 0x22ac170824f060a 0x68e438889b10b2 0x30140d185f31b65 0x2294438829f114e) (w 0xa142f988a08347 0x229c6028ddd0ae6 0x280c6d94239853e 0x22940d182391b67)) (q (w 0x68e438829f180a 0x5aa11cc09d19f1 0x8e404e8acf0d3a 0x1b2448989d512fe) (w 0x68c12d83050d82 0x216445582e11136 0x68e3f88871107e 0x9944ab808f0f0d))) (q (q (w 0x1b046678929049e 0xb8415a8ddd0606 0x229c60288591156 0x369a34ec8a5053e) (w 0x1a746d94ccf86c6 0x20fc451829f180a 0x1fc40d188a31aee 0x20fc455889b10b2)) (q (w 0x6143f841a390e2 0x226c43881a3053f 0x1a762f688a68347 0xaca549c3b71525) (w 0x136c5564c05839e 0xb545a0845a99f3 0x1b043588b41932a 0x2a143e782df060a)))) (q (q (q (w 0x227c4da8c0d1132 0xf3c5274de788d6 0x68c67c869c9bd3 0x205c1188bf49bd7) (w 0x27446e58675186e 0x1a742b7889f19fe 0x68c454894b1bd6 0x37ae235863499ff)) (q (w 0x1b0449483b70a2d 0x13cc29c889d110e 0x18d42ba8d828a2f 0xb7c3e78c0d0c6e) (w 0x30fc28b830505b2 0x216444f881703b2 0x33e426d825b0c36 0xef41e08d9e8a2f))) (q (q (w 0x1b0430584c11732 0x1a8c494846b12fe 0x82411882470c6e 0x15dc67b89d1039e) (w 0x221c26d85170386 0x22a442c8815113a 0x252c34e88a504b6 0x68c438889b19fe)) (q (w 0x15121e0c8a9107e 0x1ccc4bf84c50746 0x6dc36086c90c0e 0x221c16c8305145e) (w 0xe8e42c820f102a 0x25fc18386070981 0x1a5439d87390d96 0x18cc31a855708d6))))) (q (q (q (q (w 0x176455684d70746 0x1a521d1c5a110b2 0x1ccc4bf84c507ce 0x6dc36086c90c0e) (w 0xe042b643e7860a 0x292c1c0c6950a8a 0x1d043498d7f0d3e 0xf9c16e86490d0a)) (q (w 0x148c0ec850709ae 0x35b41d1881703c2 0x226c40a889d110e 0x216410788a90c36) (w 0xe8e2d0858909e6 0x1b0415e86b11825 0xf9e1078305036e 0x1e1c04983671311))) (q (q (w 0x293c44c8265075a 0x1f3c60684990d9e 0xf9c16c82df0c6e 0x16841d1821d0afa) (w 0x205444f889d110e 0x13cc42c820f1152 0x1a9a1d1c8a90d3a 0x4be16882d5025e)) (q (w 0x4bc35a87370701 0x192426b87cf0e82 0x227413d8aad05ee 0x2164107861b102a) (w 0x1b2c4aa412f8b42 0x1a54024873b040e 0x155c54d833b09ae 0x165c2ce85070a16)))) (q (q (q (w 0x1672024c52303b2 0x29c2103c521079e 0x16fc31986350af6 0x205c13a85d9025e) (w 0x162442c889f0092 0x175c191412f840e 0x303431b86350af6 0x227c16c82df0f9e)) (q (w 0x2a142358dd68703 0x175c0f386311132 0x2fd41e482f90646 0xe04097857d0b36) (w 0x81c42c820f113e 0x1f3c09587f0825f 0x4bc34e438190b2 0x96412a82510f0e))) (q (q (w 0x228c45483a3049e 0x18142c643a39296 0x28241f381b70aba 0x96c18286c70bda) (w 0x181c5d886368a2f 0x1b0434a83070aae 0x1a8c4948a4b12fe 0x1a4c0e68d7f0d3e)) (q (w 0x83c32486850e52 0x2a4c183455d8b42 0x96c2ae82bd0adb 0x145c16d82dd05b2) (w 0x216445488a509e6 0x1a74443889d102a 0xf04451894b0746 0x68c44d88711152))))))) (q (q (q (q (q (q (w 0x8dc6e543a3907e 0x27142618ddd075a 0x11ac18286c912fe 0x15bc65f8b2b05b2) (w 0x30e21e0c8a11406 0x11cc30a84c3056a 0xb6444c85dd0f9e 0x2fd43758323070e)) (q (w 0x1e1c1d683c90a5a 0x9646e58cb5186e 0x227c2b783c1049e 0x1ac45bf89ce870f) (w 0xf0618286c11406 0x17444e287471bb9 0x25b22aec2d91406 0x273c4e2826d056a))) (q (q (w 0x21641078a0310b2 0x228c148855d0c17 0x18621c3c8a1070e 0x1a7e11b855d9bba) (w 0x347c26182b51089 0x1a7c31b8bf508d6 0x25cc65a83ad049e 0xe1c28f889f0ade)) (q (w 0x13642d086e08d3f 0x8c06485070c8e 0x91c16a82d1039e 0x1b0449486b100b6) (w 0x83c2798305145e 0x15f402488168047 0x93c12c82850f0e 0x216440a88870046)))) (q (q (q (w 0x228c28f85b30bf6 0x15f461a8b388093 0x13645878505102e 0xb6416f87cf1b7e) (w 0x147c2d9869f0092 0x226c42c838709e6 0xe1e2358ace80b7 0x27146ee85771656)) (q (w 0x229445085f3114e 0xb6418286c912fe 0x379c318469f9136 0x205c2d985df0a4a) (w 0x229412d869f177a 0x21c40d1883f00b6 0x163234fc3a310b2 0x1a7c2ab862b1506))) (q (q (w 0xc143638a091bba 0x16c452825b05b2 0x21c441f81a30746 0x284c11c87f08c57) (w 0xc1436089d50c56 0x229412d889b05b2 0x20fc43883a300b6 0x271445342398346)) (q (w 0x18ae4508ddd0be6 0x18ac2bb8cbf1405 0x2ef440b462b9142 0x226a319c6330bbe) (w 0x3034529469f9526 0x157429286cf8646 0xb7c3e786330aea 0x216444f869f060a))))) (q (q (q (q (w 0x96c15a856c8abb 0x18dc6f385250c32 0x8e4315855d0aee 0x229412d889b10b2) (w 0x21c40d183a300b6 0xa441e04239907e 0x28f401143c19142 0xc143638a090782)) (q (w 0x17ec40a888705b2 0x2164451820f04b6 0x36b424c88228abb 0x1f3c50185d11b8e) (w 0x228414883c105be 0x83c452825b113e 0x155c31943c19146 0x1b1c2878a090b1a))) (q (q (w 0x205444383050046 0x2164451825b0bf6 0x177c30a456d8aba 0x36fc26c8b0f102e) (w 0x37742b682df0f9e 0x22942ae83c109e6 0x15b642c889b00b6 0x8c363850f14cd)) (q (w 0x1862315c25b060a 0x1b041838633856a 0x141c0e782471252 0x1a7e02d88a504b6) (w 0x227c34f8525181d 0x16342c58d7a8d3f 0x25fc3608745060e 0x1b3a2c5c6a31252)))) (q (q (q (w 0x162c12381cf187e 0x136434f85570b02 0xb7c16d87cf1b7e 0x13cc2b6821d0c56) (w 0x228c107855d0782 0x16c452825b0472 0x221c41f83a30bf6 0x216440a889f113a)) (q (w 0x16e0d188711136 0x18620d1cde9181d 0x16a11cc2cb0a4a 0x16e438889b053e) (w 0x9ca14fc02719dd 0x9b435581db0572 0xb4c06280950412 0x4f448f894d05aa))) (q (q (w 0x1ac448985a105c2 0x289c24784ca812b 0x4940958a8f0f9e 0x25444c8dc502d6) (w 0x205444f88871226 0x136c02d887110b2 0x29c2cd40958fe2 0x1e1c1e8820719b2)) (q (w 0x1b0463b8c73049e 0x21c442c889f012a 0x163204ac4db00b6 0x35bc2ab86210bfa) (w 0x1b1c49489b71412 0x96c63b86c10d86 0x21641708095114a 0x2564a588a910e2)))))) (q (q (q (q (q (w 0xf9c12782591b1d 0x227444385570ac2 0x2164170805b102a 0x32dc34a40a790e2) (w 0x95412887370eda 0xb545a486b50d62 0x38a0edc20f05c2 0x1f3c50e846507d2)) (q (w 0x1fc409e812b1132 0x2f9405381db024a 0x2544518517114a 0x227c44e88870b42) (w 0x2164170805b102a 0x252c27988a910e2 0x22a434e88ab107e 0x29e04e894c812b))) (q (q (w 0x2e741e8846b0995 0x31cc501826d0f0e 0x244c4cd86c105a6 0xb8409e894d0cf6) (w 0xeaa0edc09d1142 0xe0427e848f199e 0x24a44ea816b0496 0x216463b86c11226)) (q (w 0x274455805b10e2 0xc8a1d1c83f0fe2 0x166c295857114ca 0x9643c383d10b3a) (w 0x76c44c83a3049e 0x21c442c889f1142 0x20fc04a88ab00b6 0x30c434741db8fe2)))) (q (q (q (w 0x132c3608325075a 0xa9463283030a16 0x147c30c8841056a 0xb8402d889f03b6) (w 0x25443888591156 0xe8c44c41db907e 0x244c3f888a1014e 0x229412d8c770d82)) (q (w 0x2164455883f03b6 0x9c58b43a390e2 0x1b844ba816b0496 0x205444385a11b8a) (w 0xf06279883f10b2 0x2a9c265853b0645 0x2740b58381091e 0x29c44c83c118aa))) (q (q (w 0x1b0448989290746 0x76c452825b18ee 0xb8402d889f0fe2 0x17ec43888591156) (w 0x369a0edc83f012a 0xe0642c8381091e 0xb5435b864d014d 0x83c3f882e1027a)) (q (w 0x21c442c8899107e 0xe8e0ed88a31156 0x1e1c62b808f12ad 0x133c232819b07d2) (w 0x49409587cf091e 0x83c49486b105aa 0x336452b88168783 0x13cc51282911662))))) (q (q (q (q (w 0x1e1c6dc88a507a2 0x31dc639824f04b6 0x16c44f83c10d82 0x21c442c88ab05c2) (w 0xf9e0ed88a3012a 0x278c142824f0045 0x18845748557114a 0xb4445085a70b5a)) (q (w 0x1ac439985f3136e 0x205444386c10d86 0x216410785fb05c2 0xad46d940239146) (w 0x8c63b830304b6 0x216445582e1114e 0x8e0ed809510e2 0x20fc01183e70fe1))) (q (q (w 0x66426740238746 0x1f3c3d584a3012b 0xc1418382df057e 0xe8e48980a683b7) (w 0x37340ed86c10fe2 0x21c4454802300b6 0x353a0edc859107e 0x14bc19143e7813a)) (q (w 0xa445568cd9102e 0x16744f2812f0afa 0x22943c383d10b36 0x96c12c825504a2) (w 0x17b445383e7049e 0x2164107805b113e 0x22a441f81db1146 0x4be3f888710046)))) (q (q (q (w 0x25ec0edc2771605 0x22a42f68519114e 0x1b04489805b091a 0xf9e011812f1132) (w 0x315c28bc09d12ad 0xb7c54887cf0bae 0x17b445383c105b2 0x22a442c83e71146)) (q (w 0x2264246883f10e2 0x24a4011805b025e 0x1eaa1e0c7f10d82 0xb7c15f87cf012a) (w 0x132a04ac305060e 0x22943c383e787a2 0xf0404a825b04b2 0x20fc0978899091a))) (q (q (w 0x16c43888591152 0x29c3f840958046 0x226442c8913107e 0x5ac1b18380825f) (w 0x132c1d6809d074e 0xe0641f87f1091a 0x17742ab8d5318a5 0xf062468a910c6e)) (q (w 0x244c4ea8381025d 0x132a097c02300b6 0x2e1467083231a3e 0xb7c15a87cf0946) (w 0x227c182830705b2 0x21c442c883f1b9a 0x22821c0c02300b6 0x96c452860b0092))))))))) (q (q (q (q (q (q (q (q (w 0x1dc2024c8a3060a 0x266c4ec82d70b5e 0x1fc4053813d0cf6 0x20fc1078899114e) (w 0x1b041c088a310b2 0x229228cc095025e 0x96c15a82911b16 0x374418283030092)) (q (w 0x21c442c85190ba2 0x1b041c0802300b6 0x146641f8095025e 0x14be2be8ddd13b5) (w 0x136414884f31b71 0xc14024824f04b6 0x1b041c0805b10e2 0x254011883f025e))) (q (q (w 0x7941a5808c8093 0x280c123858d0b1e 0x315c4d988a5060e 0x177439d85570a5e) (w 0x2a441e086370f9e 0xb7416f82db1ba2 0x205444e804905b2 0x12343a285fb10e2)) (q (w 0x146441f820f00b6 0xe0445188590046 0x8e04a812f0d82 0x92a024c3671491) (w 0x674267405b89ee 0x21c46c987f0812b 0x289c26940238046 0x24c124412f893a)))) (q (q (q (w 0x17c42fa88fe8703 0x1466192850a8783 0x4fa297cacf11f5 0x9322aec6410cda) (w 0x19ea2b6c16d1282 0x109c4974581973a 0x2de22c5cac70982 0x107e2c5841f0846)) (q (w 0x5922c5c6bb05e9 0x11c431145fd80d6 0x18ae04789748c17 0x20ca320c37b0645) (w 0x8dc142466d8b8a 0x964315469d847e 0xee41db87928c57 0x1aae5cb86148d3f))) (q (q (w 0x146235dc09d1909 0x3cc6764519839e 0x1ca600a8d388d9f 0xb362ef82cd0c29) (w 0x198a3a3c57d0b35 0x23d23d5c0f90c7e 0x2e4a40ac8fb0ade 0x237464a483f826e)) (q (w 0x226e0498794908b 0x227612c8093145d 0x2b3244fcb910cfd 0xedc43f48a384b6) (w 0x228c38e8ace9153 0x2b3c38e8ad8925f 0x255612d8c928e3b 0x2b124b6c3b715a9))))) (q (q (q (q (w 0x11c43c4497b86ce 0x14cc40249e38f32 0x1f7417988fc8a67 0x28966d08be29427) (w 0x28f6240847d0db1 0x107a524c68317c5 0x2454552441f827a 0x294e13e89b8949f)) (q (w 0xc14122c24505a9 0x1862532c6c90d6e 0xe145ee4a678a3e 0x3782538c61f0c46) (w 0x21c0b14a8384ca 0x2a461d680ba950b 0x1852149c2930ed5 0x2240af45e18bc2))) (q (q (w 0x2b362ee86149527 0x45a542c2f91509 0x57a56ac3a1019e 0x462581c49301d2) (w 0x28dc47a411981ce 0x2da61638b68946f 0x32fa331c66301f1 0x2e4a5bcc57705f2)) (q (w 0xa1c3104b7f84f6 0x2e460768974850f 0x115a56acad502c5 0xf046c049199232) (w 0x2e661d98dba972f 0x1d2a5d8c47111dd 0x1d2e00a8011002e 0x2f7617c82f7160d)))) (q (q (q (w 0x280c45085f511d5 0x30e62f787fa981f 0x5c3a14c539006 0x197a62ac0150022) (w 0x315e45788191112 0x20a446b88910cbd 0xb60fb802c990b 0x7de47b84711169)) (q (w 0x8f617e823d02bd 0x2d1a64ac1790f95 0x11cc3e54b47841e 0x333e33089bc996f) (w 0x187a670c473156d 0x8bc3944cff9342 0x1c3a6a9c1ff1a73 0x33840bc8a499492))) (q (q (w 0xd9c0968ba69adb 0x1dac00b8d96974f 0x11cc4c78be29adf 0x5e40c1877c9af7) (w 0x348e69187fe8307 0x28526c0c76b1b2d 0x240c3f088030256 0x83c4784d8390d6)) (q (w 0x24f43c94d8f90ce 0x364e3c187910f32 0x1dfa524ca49171d 0x1faa0c1c183031a) (w 0x31a4433418d813a 0x31a62f988e6971f 0x166a6cfc1791579 0x155c53e4cc19982)))))) (q (q (q (q (q (w 0x5d43e94a7d8412 0x6140bf87a69b43 0x6140c9879c9b4f 0x1e94053879c9b67) (w 0x343c6c04db98f5a 0x4440d4d81802e 0x1ef240dc017002a 0x31526ddc5f101e6)) (q (w 0x22c440d4c5591b2 0x36fe227886a9037 0x42e341865d0215 0x371657182350195) (w 0x371e3df844f1205 0x1f826dfcdbf0f49 0x120c3ee4dcd8906 0x110c4554dd191fa))) (q (q (w 0x37344814dd78f7e 0x205e2f888169b9b 0x130426183b71239 0x17dc4594ddd896a) (w 0x17dc4774de19132 0x17c444c48ab9156 0x17c43e748999176 0x24c3c44de78fc2)) (q (w 0x37a412e824a9bd3 0x23ea6f4c8b70f12 0x273a6f6c8a50be2 0x15bc67e4def8ed6) (w 0x140e28184389be3 0x37ce436813d1179 0x12a26fac3910b35 0x17bc4354df7872a)))) (q (q (q (w 0x4140d94df990c6 0x17bc4754dfb8206 0x360c47a4dfd8bda 0x37fe2f988fe9b07) (w 0x1e54700c5ed0f2d 0x38161dc87949c07 0x237c48180570fc1 0x15e43588951062)) (q (w 0x381e433894d116d 0x3826436820f11ed 0x37fe6fe8dff11d9 0x23a2705c5ed11f5) (w 0xee46594e0d8be6 0x446884cb38e2a 0xccc5ec4d11802a 0x32c6658885a9c1f))) (q (q (w 0x1d6226ecd0509b9 0xc942174d0598ba 0x164427a83a89c23 0x1f24096885a9c27) (w 0x385e0a087589c2b 0x92c70cc4fd0751 0x1d3c3a289b313aa 0x387612e8c811c37)) (q (w 0x92201cc03903bd 0x247c3e841df98fe 0x7fc2834e1f957a 0x259c12441ff83b2) (w 0x1d2e3eb874a92cf 0x2342710c5f50fe1 0xf0c3ee4e238bde 0x296445b4e258efa))))) (q (q (q (q (w 0x1f642fb87ce9c4f 0x1e9422188588f9f 0x22cc2f788ba90b3 0x38ae2f788f49c53) (w 0x2c405b835d00a5 0xe7e120839e9c5b 0x2f926acc4ed1ab1 0xc7c4884be58636)) (q (w 0x2d6e24d8b5a9223 0x23229dc31b0a75 0x71c686408d89ca 0x2f6e2738bda9a1b) (w 0x307a0d5c1ab0b8d 0xc646d545c789ce 0x15ae273856a983f 0x18aa6d5c1971b21))) (q (q (w 0x6046b3462b8302 0x2e9e0ba8ba69acf 0x42a52bc1c914ad 0x175c5ad410b82f6) (w 0x6ae27481aa96b7 0x35ea52bc26514ad 0xee41d3417982f2 0x38be11a87289af7)) (q (w 0x1e1e3c385f10f2d 0x231240bc8171a05 0x3cc55e4e318ab2 0x339e67387f09c67) (w 0x1df271ac1330fc5 0x5d45f14e3782f6 0x1e5445c87df011e 0x2b0c3ce4e399002)))) (q (q (q (w 0x2b0c0b98e369587 0x38ee1dd893c9c6f 0x1fd271ec1331471 0x60e0c1878b1b42) (w 0x1ed43ec8e330ff5 0x2f62450c8a110c6 0x144c32f4bd9864a 0x15c46545138a2a)) (q (w 0x2b6c1f2832280af 0x197e1b1807a8a2b 0x36864f084fd0495 0x1182719c25d1c75) (w 0xba43b44e3b87da 0x1fcc23c8e3c8ed3 0x38f63f587fd0f82 0x1ffa4d8c9b11995))) (q (q (w 0x30441914e3d9c7a 0x10dc5408c609823 0x3b44d884d09c7f 0x36d63418db49c83) (w 0x752721ca8d16b9 0x1a1435386930006 0x139c34a40038352 0x9fc0f1800309c6)) (q (w 0x2d1c16a824d044a 0x1a84001c20f12ae 0x19ec33f899b1496 0x25643fe41a9827a) (w 0x1f040c3877e83c7 0x232a0c3ce371586 0x2b9a271c8c30bde 0x4cc2398acf132e))))))) (q (q (q (q (q (q (w 0x352c69d87f289cf 0x239c00188b292b3 0x6a60d480a69587 0x29c3fa4e37813a) (w 0x2f860d78be09c8b 0x1fb24e4c1031391 0x9326d9cda71b66 0x1e924aac24712aa)) (q (w 0x245a0c9c8550326 0xb844344e478bde 0x392e2f7887a9c93 0x23a261cc1851871) (w 0x17bc4774e4d8bde 0x3946365893e9c9f 0xedc426c84d0b21 0x1c843028e509ca7))) (q (q (w 0x394612d84c5109a 0x395e0128e55876e 0x181c2c8864b127d 0xedc72cc25b0c06) (w 0x947258e571cb7 0x30e661c8e4a9caf 0xbdc00b4e579cae 0x13c6068a8502c2)) (q (w 0x8a00bc0e5009a 0x1fb272ec4410866 0x395c7264c95992a 0x4f45e18ac69caf) (w 0x1ed44f68b049787 0x1194080846b0932 0x164272fc3ed1512 0x16fa730c3070c0a)))) (q (q (q (w 0x32dc4394e6387ca 0x63c0c287c0996f 0x12642324c95992a 0x21ec0c287fa9ccb) (w 0x21f43b888729ccf 0x20440c287129cd3 0x2c1616f8b049cd7 0x384a736ca3705a9)) (q (w 0x27433f8a090dde 0x22ec40183b7014e 0x23ec428886b04b6 0x384e72b88ed1106) (w 0x200c1db809d1311 0x296c1b18373146e 0x96c4a58dff1c26 0x395c44188fb10a2))) (q (q (w 0x252c4038dfe9c27 0x395c70987591cdf 0xa1e14383029c27 0x164416e82db0a25) (w 0x30942194513860a 0x313438a80ed132a 0x144a612c3b7159e 0x244c360867f1412)) (q (w 0x39c612d88508a27 0x252c0928c251005 0x395c45d88fb1c26 0x1d7e3af83a4984b) (w 0x96c1db8513014d 0x21ac46f88951062 0x11bc42888031176 0x23b445d8c2508da))))) (q (q (q (q (w 0x144e72b88fb1106 0x244c6cf80ed0865 0xc146ff86c107da 0x1f8416f88fb04b6) (w 0x144c0a1880310a2 0x395c441886b1296 0x10cc4a545139c26 0x1d64612c0db01a6)) (q (w 0x144e72b8e130a26 0x144c709c1851005 0x2faa289ce571106 0x2fae21983fb0632) (w 0xc8a72bc25912ad 0x38dc6294afd95fa 0x39d617085fe9ce7 0x39cc4734e7788e2))) (q (q (w 0x16840128df90bde 0x1c8273ccdff1ce7 0x2f0e2608bc31b6a 0x10bc6dac96515f9) (w 0x2eec6f885b51896 0x11cc49b87d90bae 0x36d273dc8d108d6 0x397421b83e5186a)) (q (w 0x39ec5e189170202 0x39dc477856f18a6 0x25242f7887b11a2 0x39e46ff84b51bf2) (w 0x395c3bd49178a26 0x29042f54bc38f6e 0x6cc0d781c10362 0x36d62f788b28383)))) (q (q (q (w 0x8c46f84917922e 0x18bc6d24e579482 0x37665918dd89b4b 0x252a72ec3b90f05) (w 0x245c6ff846507da 0x21ec73a88ee9cf3 0x11ac73dcdf90bde 0x93c63b4e799cf2)) (q (w 0x17bc72f887a9cfb 0x245c6ff8e791292 0x221424187ca9cbf 0x39fe14a82fa9cf3) (w 0x3a0606c80db0b85 0x39ce6ff8e731b69 0x17bc73d8bb11165 0x1a0c0b48c529763))) (q (q (w 0x40472384c10e42 0x1184235843301da 0xfb460c81b100ee 0x3a0409284b51296) (w 0x397c6ff82911ce6 0x12cc18c8ada9c8f 0x15c44a583ed08c2 0x1d40a185510ade)) (q (w 0x397c25a81c100ee 0x245c6ff8e470a26 0x327248bce5f184a 0x12d40ca8cdd030a) (w 0x245e61c8916984b 0x12641b9829116b9 0x12a261cc46508d2 0x61443c4e47951a)))))) (q (q (q (q (q (w 0xee46d04e5f8ff2 0x368604e818504b2 0x89412a827f175d 0x255c16a8b4708ba) (w 0x237c47a8a3706ce 0x214404e886b027a 0x266c1708dd484ff 0x15441b18b1e975f)) (q (w 0x924125820909fa 0x30dc28a4e73813a 0x2054739824f13ca 0x9fc29c8baf1206) (w 0x27643508da10f2e 0x29c33d867f1336 0x22ec4a5886b027a 0x23b447085130b12))) (q (q (w 0x21444418803030a 0x9fe6ff85a1122e 0x1f8427e812b163d 0x2a3c04e8c390ada) (w 0xdcc0768291146e 0xfb452d8a8906c6 0x21ac47688511296 0x200c0c28dff04fe)) (q (w 0x39bc48b87591106 0x14560818a8884ff 0x398a40acb3d1a01 0x9d42e048518bae) (w 0x2cf62e98a7a8b83 0x30e613b83f10b85 0x46a680c36f08c1 0x14ec1eb4da1882a)))) (q (q (q (w 0x13b427785948a77 0x34606882b29cc7 0x26a649f825b1351 0x1632680cd011545) (w 0x8cc2854e6f84b6 0x39ee29083331ce7 0x3a0e551837308c1 0x3a16199835b1ce5)) (q (w 0x2a345ae88491789 0x345e68b8a7a9d0f 0x38ca744c3bb15e9 0x28e442d4e338126) (w 0x5c42694a39916a 0xc741f48aa29d17 0x2f860df8be09d1b 0x2f82218c3350861))) (q (q (w 0x98c5d04be18366 0x3a3e1798a589743 0x219a630cc611209 0x21b2748c7831b2a) (w 0x1f2443288671d1e 0x3a4e1f28ada9d1f 0xd542174e95971a 0x3a6646c83229d2f)) (q (w 0x3aa74dca5f1d19 0x3ae08d8121052e 0x1f2274ec56f16ed 0x2b9a74fc7a50312) (w 0x2b9c45e475f8ebe 0x38d445e4ea191ee 0xdd61c783749c6b 0x1164713ce271169))))) (q (q (q (q (w 0x3a8e4db89d91d42 0x13a437b81eb0d11 0xf8463b8b25043e 0xf8618186230802) (w 0xc601a8031086d 0x244c37bc0a71169 0xc145a486c1041e 0x21f45d488849d4b)) (q (w 0x3a9e43f87cb10e6 0x1ff43e08ba90ffd 0x3341f04ba98fe6 0x6040bb877c819b) (w 0x3aae09e84589d53 0x38a4756c91f0e12 0x10bc07683d918a6 0xd5c636852b0a42))) (q (q (w 0x1324731858516c6 0x2b9a2c2c46b02e2 0x4f41b380911932 0x22c43fc88d50f1a) (w 0x23561d68a2707a2 0x11ac46a858509a5 0xd446fb4585893a 0x23140c2887c91ab)) (q (w 0x3abe0c288729933 0x1a9a3afc13d0ebd 0x268452c4eb1818a 0x350c3fa82e116ae) (w 0x21d446388ad118a 0x3abe75787f29343 0x2d8a759cc990ff9 0x283a753cea710f2)))) (q (q (q (w 0x1f4275ac3671a96 0x1fb275bc7f302ee 0x5ce3e587a702e6 0x283c75cc20f0049) (w 0x3af60be879a9d77 0x3afe09982e9141d 0xedc2634ec186ce 0x1d22042c08510fe)) (q (w 0x20a446b84010ac2 0x2964305862503d6 0x10061708b2518be 0x21fc52c8559105d) (w 0xd9c22b80850802 0x265439086cb15ce 0x1c5c4db87150e66 0xb8471340858982))) (q (q (w 0x302c3ba440190e6 0x22dc3b78400898f 0x2d5c73b87ec8edf 0x1c544ca8367010a) (w 0x31c1f04c0b8982 0x247c75582e105aa 0x1ff4412887d027a 0x193c4ca89b71816)) (q (w 0x1c5438b86cb0d06 0x2962063c4c10e42 0x6143ff83b7098e 0x265c25f43e185c2) (w 0x21fc3f683b716ae 0x31c759836707c2 0x1ffa063c4b50ede 0x2b9a1f0c8b71bb6)))))))) (q (q (q (q (q (q (q (w 0x1ccc4ca8367105e 0x1f246858e8e898f 0x12c2417c86d10ca 0x311426d839b151a) (w 0x83c170889c932f 0x302e45a88730f12 0x1602685c20f1d69 0x5dc69f80a704da)) (q (w 0x342c3fe87db013a 0x160601282e11a96 0x342c0124ddb88d6 0x21f43e582e91c4f) (w 0x34f2747c46b1bb6 0x34ec04e8a15133a 0x21cc3e88177004a 0x3a3e74787f3116a))) (q (q (w 0x11ac47b89eb1c4d 0x389e74788bd110a 0x8bc30a82c51a1d 0x15442cd852d0b6a) (w 0xe3c48885350a9a 0x12c4264831f1616 0x265c56d8411197a 0x1dfa18fccc31c4e)) (q (w 0xb84507889d027a 0x2d5a488c20f06ce 0x24443f6894d0e12 0x964752491186ce) (w 0x21f43c8813d05c2 0x302c63f89110ffa 0x302e2758cf29223 0x314c4db86b90261)))) (q (q (q (w 0xb843bf8c730d86 0x2e760a48b9c99e7 0x4f4053867b1336 0x1ea679c2e119e6) (w 0x30d440885c30a92 0x10cc2178aff055a 0x2d5c755836307b2 0x1fb4053867b13b2)) (q (w 0x15264038c0919e6 0x10dc4db86b91869 0x18ac63980ed0d86 0x1fcc439878905c2) (w 0x11ac012809f0a92 0x66c0b8849d144e 0x302c5b1898702b2 0x2bec5b845498942))) (q (q (w 0x15cc13482ad038a 0x2bfc5218c3513fa 0x3aac1ec8433085e 0x4f43bc867b13b2) (w 0x152445e88050f32 0x289c0a98c0908d6 0x261c0cd8171093a 0x12842c28c0b16c6)) (q (w 0x39dc5a9431f863e 0xc5c18c84a88a93 0x15145ca84568b0b 0x1ac41b3820f1462) (w 0x15224fec733132a 0x13a44fe88c5111e 0x1b0436189b70c46 0x152617085a118ee))))) (q (q (q (q (w 0xee40498cb30985 0x17562ea8b1896a7 0xc7c01281951221 0x1c24573491188d6) (w 0x1b2c4db8a6c96e3 0xee426187210e2e 0x22b4439878905c2 0x1fd473b880294db)) (q (w 0x23145d7867a972b 0x16845ca8e37014e 0x398c5d28cb3804a 0x2e346594cf389e6) (w 0x13cc67983950952 0x15240124cb3863e 0xe541cd859b049e 0x32cc1488a8d0952))) (q (q (w 0x152618f858908d6 0x2db43418a651299 0x299609e8eab0e1e 0x93c012820f1b6d) (w 0xe541cd859b1967 0x2b441488a8d0952 0x1fcc45a85ff1176 0x11ac1708549115a)) (q (w 0x29c0124549863e 0x36de387868319e7 0x39de09e8e2795ce 0x152443987ed10fa) (w 0x2e4c0db454988d6 0x18042e585cd0dae 0x157c58c88031732 0x1db431186250b8a)))) (q (q (q (w 0x1ff401289fd0e2a 0x1fd43fb87ef0fca 0xb8418f85a108d6 0xd9c75d45cb89e6) (w 0x27f62358c99027a 0x166c29a8b3119b9 0x2a3425483950736 0x27f43fc85cb0522)) (q (w 0xc7c2a489110b0a 0xbc19e45cb85c2 0xa017c4370242 0x168427980251926) (w 0x27f63f6813d10fa 0x2da45658c250b35 0xe541cd8a570202 0x2a342f784a91106))) (q (q (w 0x5c44fe829110f6 0x193c4d988751b66 0x2b9c38587370e1e 0x11ac43e87ed027a) (w 0x152448885cb063e 0x244675788ac8b97 0x152618f85490b96 0x311426d839b1c8d)) (q (w 0x93c66087168b97 0x1dfc1dc8ac90986 0x16fa4fec2e10fea 0x104420b864f0292) (w 0xe6c31284a90eee 0x2e720a4c46b0aae 0x2e6636086c30d62 0x5242cd824f18ee)))))) (q (q (q (q (q (w 0x11ac46a89fd027a 0x15cc64d49fd85c2 0x2e762ce859b0a5a 0x1b2c30a82b518bd) (w 0x130c2548721082e 0x33745ce83ad072a 0x11ac3fa8b951596 0xe8c36049fd93fa)) (q (w 0x93c63b83a3804a 0x30962088ada972b 0x166c1ca8c998952 0x52418f8585172a) (w 0x15242e589fd027a 0x33720a4c2e1063e 0xe545ce49fd9596 0x2b6c2088acb0952))) (q (q (w 0x172c2c28c5313fa 0xc7c0a481950a92 0xb2c080802e93fb 0x1ebc2f788cb005f) (w 0x27f40c2817d1186 0x172c2c2814902e2 0x36ba0a4c31f0a92 0x276475549fd8772)) (q (w 0x29c56d867b07b2 0x16142358b95804a 0x1fb418f85490b96 0xbc4414b9d8292) (w 0x2e740b88db30bde 0x16140a4887510f6 0xbe18f85490b96 0x3abc23588d514d9)))) (q (q (q (w 0x526017831f115a 0x235613382651035 0x3264409c3951025 0x22ec0a48acb11aa) (w 0x21cc75782e10bfe 0x1614235802f115a 0xbe18f85490b96 0x37da0a4c4d71c85)) (q (w 0x29a2a4cba5171a 0x14d2384cae70e12 0x3a82536c3950736 0x4f444281851b6e) (w 0x11ac4668805117a 0x2e742e58b94973b 0x16142358885030a 0x22f4402831f119a))) (q (q (w 0x27e4608402f805e 0xb8455483d9063f 0x1fb43fe849d0942 0xbc2358ba90ffe) (w 0x2e5604e802493f3 0xccc21b80ed02de 0x17142de84eb16c6 0x1db4169862304da)) (q (w 0x1c3c4ca867b0c9e 0xc7c1ec8eab1d46 0xb846ed849d0942 0x5be09e802f08d6) (w 0x1c2c39b80490049 0x21fc43e855915ce 0x11ac4fc813d02de 0x212c311416f805e))))) (q (q (q (q (w 0x392c441484b85a6 0x1db442582e113f3 0x3aac38789950c9e 0x2d741ec8c53027a) (w 0x11ac0b78291151a 0x1f4451c802482df 0xafc62f4a399a76 0x10dc08087ad02fa)) (q (w 0x1fcc51c8b630666 0x1ddc36585ef1166 0x22dc43984011176 0xbc235816f1162) (w 0x275419283a482df 0x29641ec876d085e 0x2cca51cc3b71552 0x1ffc4018559076e))) (q (q (w 0x1c5c2974b9d8ffa 0x2e745d781850bfe 0x107417089a1018e 0x31a297c46b0b42) (w 0x21f41db85591666 0x14bc43a887f1106 0x14be2d0846b083a 0x1dcc50486030725)) (q (w 0x100445d88b50ede 0x5bc29788ad116e 0x2c9a0b7c02f08d6 0xf34269452f87b2) (w 0x34243008c5e8edf 0x1c3c66686cb02ee 0x1f6443d83d9157e 0x11ac661899715b6)))) (q (q (q (w 0x14ba3b9c16f0bde 0x24d4297cbd30aae 0x21fc47482e1188a 0xc7a46cc46b11b2) (w 0x14be2358c450a5e 0x3b40808d6b123d 0x265422c83d90866 0x2d7c3bb876d0d06)) (q (w 0x4f4410888d119e 0x333409e8b9910f6 0x14bc4688b63067e 0x127425088d908d6) (w 0xbc0b785ef0ee6 0x71c15785ea8a5f 0xccc2c38c3f086e 0x2d8c46ccc4509b6))) (q (q (w 0x14bc170887910f6 0x5bc2f787730942 0x4244fa452f805e 0x31dc592856503d6) (w 0x2b9470f8c5f029a 0x1a0c33b876d02ee 0x2afc38789951006 0x2b6c09983d91732)) (q (w 0x11ac66189970fc2 0xb8401788fb02de 0x247a084c52f1106 0xb4c0be86b70c9a) (w 0x3b4080826d0f7a 0x1dce09e84330b7e 0x31dc48f81eb1d61 0x36ac3de4b2798be))))))) (q (q (q (w 0x2c9c0c0817d0f2e 0x1a0c32782d30502 0x1dcc1ec8eab0e1e 0x238446f85a10b8a) (w 0x11ac170813d1732 0x1db43278b408ee7 0x15943b986230eee 0x4f4170846b0aae)) (q (w 0x247c0be87bc8ee7 0xf6421980ed0202 0x1db4341899508b2 0x4f43b986250eee) (w 0x220c17081091006 0xbc235852f11f6 0x399c5d8410982de 0x2b3a297c5ef1186))) (w 0x200c5d781850e2e 0x14bc46588fb1106 0xbc23581090b96 0x10982de)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4036862325767564787853464871448045751810342926),(3,36271648864107700828045351),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,5132014178744612506526785484234889),(12,1053922586415644778),(15,139104395567134),(17,1753174),(18,46),(21,515043509127709532471063355532),(22,15436406921),(23,76171292838830481711226939),(24,14429577351),(25,133606435250206),(27,940939013525403965817992208413),(28,126457193234599),(30,82209907429036953385967623),(34,1188999232510689289),(36,13355929156955450859567),(37,7416311777694326096007),(43,623996741465491738095792685087),(45,11142306355109513519118),(66,326691843865706499344856020118990997643296),(70,297137347494716228791800496162),(74,123709823328401),(76,1139544311153205436),(79,1179791),(80,9335146994218279608473),(83,10551947470166701637663),(94,309514329630138465305336471574),(96,111610900471954),(99,39881586497174370944576721036012863547),(101,1094504467595583690),(102,284378989985798848779419333305396402693296112412147744),(103,8117414157133615882380),(104,7822248240854221373589),(106,9187528014429429596364),(107,1089990971021230278),(110,133055068405939),(112,703177750965524787600633831443),(113,1085492869623152852),(117,64078972100324597892792456),(132,5111781311830104479823283931013179),(133,1072082975572320985181528924174),(139,119860391796882),(140,55617266144289887205113992),(145,6789217058629136621704),(147,123615100178952994481725446),(151,8892357587952934846621),(152,1121528814205796553),(155,122407096840658888262115334),(163,14631010459),(164,9298276039462697451619),(168,1139547611030405333),(169,76170628652456088264343707),(183,5111781311830584108681654568984635),(185,85772108038177),(188,3579078221848289452046),(193,123155772473377),(195,85772108693537),(198,3892699151),(201,83569393745953),(202,15033565217),(209,626470506366937860168507170961),(212,2312459644815663473041492838440974),(213,37783396502000237560561704),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,155186539809360769894013406616960666820642),(221,14905419600110310195234),(222,92918531571846),(223,95117554827398),(224,74962367019223544285446278),(230,194621209362531),(232,2089335797133173826439968242941962),(234,1324114368224616454),(237,133605831172243),(239,1360166255524700202),(241,1360215733547810830),(243,1139544312226996437),(248,1139543212648267957),(251,9298212975316300472413),(255,127008761061545),(257,16712106153),(259,1085494517279621265),(265,1139539913509396685),(266,2150183021712667094620374800023562),(267,10994736881380184383498),(269,11544125578),(275,212523165492200682788326650029407069528578917757329434),(281,14430027943),(284,136904701452441),(286,623988277693590458920372224148),(290,94902890714776554564698127),(313,1378164161628233746),(316,133052988022930),(319,1117019161760940129),(322,1121528814205984944),(323,940931148534630622182609690656),(325,517249969341432039186687935647780430217282),(328,15705358563),(329,1103507265045233832),(335,963137300016940955029874106391),(358,139104932503705),(373,1103507267192979656),(393,70124486732194071539032209),(394,14794739153262386675778),(399,8966158069548493455564),(408,12027736550504451858438),(411,9335151509361906786461),(424,123159598211216),(425,125732122559049518329413640),(432,7674750867052342616200),(437,12175328519691929477130),(442,128657693294795),(448,1360113478899417105),(451,1585388572453380128),(457,13577366650333239771233),(463,138554573168781),(465,1445705512124678175),(466,1504261105521393734),(480,16644980823),(495,626472924366164552817562976456),(496,104580938815667102796185659),(499,132506252443793),(508,73148646153823890047664332),(512,940906974040123966614305194043),(513,282280555275770889639756472338),(516,4612122915974116933661),(527,29319845736439718850330655),(536,968389382095683719),(538,1012735900393173226457181380626),(578,2028478672963555933725056765018140),(579,2515266406971510306941989988876316),(598,1135030266232520860),(599,12987016787981636993041),(604,127558852821063),(605,53199119357155448965939336),(606,1117024664621293736),(611,124825575853866127322488891),(620,16242262243),(622,9150688575523980214422),(623,16242229475),(624,1090000867430719627),(625,136354878718048),(627,34156102444244243623182365),(641,8523418197380820164758),(649,1117024664419352673),(650,133605361377427),(651,11142315338119512449055),(652,127558851551271),(653,62481017768964913116192491671568973864),(654,13282196222757367775272),(660,122407429021691294629068866),(664,136905573867689),(665,1135026959375114270),(666,74962293209726508034818248),(667,1117024664621220008),(669,76171514204273410609610896),(676,41875732788927864769848763642503995610),(686,1825580289944514897476308764278790),(692,13429734148749316948012),(693,307042076882487431396084695084),(694,14206428078128464511811598),(704,4929204955517954587136659317858363),(705,15101296721),(706,1135030266232520905),(707,1135039063399170220),(709,2515266397298923014271456770277404),(721,136904768807138),(722,4612203982417885093917),(729,139104932921525),(732,16443400371),(736,1094498968560877749),(739,277331515939561726010775109666),(741,76171292811814381907845338),(743,13724918087124272185396),(746,1121529914053157045),(752,9187505481586006491317),(753,9335156008563756302517),(754,9150688575525389566132),(755,1135041812513849524),(756,1135043461982617785),(757,9298276039463032750258),(764,1751966233396035670),(766,66497856824778177679360139),(767,37783396411922745173442592),(772,7708187196958688130282974519984208),(773,14020088509750865256508),(789,2398346971400487747601),(790,16712081577),(793,16712007737),(796,684613670324084766),(797,14351864145614343323654),(798,37783101309053563100954672),(799,14499438098204019736582),(800,125358554284109),(801,14315123789751604543522),(802,14942159955973048975366),(803,15089733908562725388294),(804,15089887040847405711394),(805,3023169),(806,3514655),(807,3547451),(808,1558361475654434842),(812,3481873),(813,1139544862318485692),(814,3547409),(815,6272586617478584557643),(816,3186967),(817,14462634676551925514246),(820,3449113),(821,3547417),(822,1878135743177261116),(825,3416349),(826,9335137998015349260457),(827,3547421),(828,3023135),(832,12148105354),(833,3547423),(834,14499591230488700059682),(835,14647165183078376472610),(836,14794739135668052885538),(837,14499591248083033849922),(838,1801505829297111126),(839,227054520418318),(840,3186983),(842,13355929156955920621615),(843,3350823),(844,3219755),(846,1121528813870096557),(847,131951059804241),(848,3481903),(850,34155991687194967395319822),(851,34458075442046894512341010),(852,3219763),(853,1121529362954821816),(854,4427745561524495081490),(856,3383611),(857,2744635),(860,1711498158918041660),(861,34154552733070276230897686),(862,3350845),(863,80273610948675),(869,3547457),(870,3187043),(871,10551929449170115747865),(872,1765477032278147158),(873,14647165200672710262850),(874,1819520227806593110),(875,14942313105852063088706),(876,15052993570294320398402),(877,3187015),(878,130306826453197),(879,15053002578592818323462),(880,1837534626316075094),(881,3187019),(882,3219787),(883,3318091),(885,76473745632148873740386504),(887,3481935),(888,3514703),(890,282280555275775397087943393298),(891,708172432674942803185632542751),(892,1139544311555875029),(893,1044962121573015718),(894,3449175),(897,2434136767347830231678982132613144),(899,34156139337730741036646417),(900,264946977058495674933255069722),(902,8412701696994047139994),(904,76473745663678469782593736),(905,80273610948638),(908,12684976266),(910,4169450606599229636640),(911,3219811),(913,1035908187906162790),(914,1089951383434608754),(916,1026919682631098536),(921,3383659),(922,32644945066125572801159182),(923,3481963),(929,1080944184179867760),(931,1139543210835968173),(932,2434178864865468816020628893401122),(933,810742502202245148),(934,626472924476876542457211945160),(936,9187523510829668032710),(938,297140974714950986839901093940),(939,19940793260981850140194676532354359330),(940,1116972981198831736),(941,26296350451642499535708185),(942,8265136760399987286172),(943,32342160285472444234817567),(944,127008761372807),(945,11585118278274758623261),(946,3449209),(947,127008023134343),(948,11585118260681968443421),(949,1026919683100868776),(951,123708548317329),(952,1558304301049856026),(956,1288047087694594065),(960,123616834470152191827386402),(963,136353804320784),(976,684627416971264024),(981,212945635287595744712930181126),(994,11806208973589243494429),(995,34458075464564892649193490),(999,126458199769116),(1011,1562766664964194318),(1012,100956448834170740063731742),(1027,16309215379),(1028,1121528814205984976),(1030,80273610948666),(1032,80273610948672),(1033,132505983885488),(1034,1139544860908748956),(1035,1117010367413059752),(1037,981883686357368922),(1039,1008886590141939808),(1041,9003105606939157643476),(1043,32342160285460896812359702),(1045,120960977158219),(1047,5111761502066994175354660863819807),(1049,1878069771875614780),(1051,1135006073687965820),(1052,1121529913046376658),(1055,136128068075627420567365118791552516448262),(1056,1121529914053189863),(1057,9187573052624927908041),(1058,1089970077414260850),(1059,1085495067505270953),(1060,1026942225236975816),(1061,7708093149182888012823166202634266),(1062,34155991763778153507848224),(1064,1139544310817661106),(1065,4169450606599229603872),(1068,963853889651286074),(1100,136354073329754),(1101,1089950282311655439),(1102,2398346971401226027025),(1103,1292595222710714416),(1104,86446682568575984750870560),(1105,13577312604388260847663),(1108,131947905556544),(1109,138553901891708),(1130,8892312527214696603738),(1132,343045836853395119502269811398121363177673),(1154,133605361377478),(1155,13429788191944845393964),(1156,5050916748228279694518374927663136),(1157,131951059410991),(1158,1504264404458881094),(1159,100954456603869159950467142),(1160,123159932780577),(1161,3383583),(1162,2629919),(1163,1117019160418656353),(1164,1445706064028385354),(1165,1292568831210160160),(1166,9150666047626010296409),(1167,10551947470165694996502),(1168,127558852591751),(1169,1292568830941724704),(1170,1008859099196284955),(1171,1094503917638443206),(1172,3383599),(1173,12986944725439260139551),(1174,1035947767907999771),(1175,34156139337732941200875552),(1176,1589796509132775446),(1177,1058466873409249419),(1178,623996742166823858302160109778),(1179,1139544862318485724),(1180,9039999100585275711690),(1181,2515288693821595256373964144181282),(1182,309519165923712734181814820878),(1183,11806425149669892284448),(1184,2482463),(1185,8855139778499468304443),(1186,792347517355601883927392223264),(1187,118210788794503),(1188,15436791929),(1189,16644882646),(1190,10551947470165694996494),(1191,86441775180659589822799886),(1192,109416679050661412314103857),(1193,990912328101912715),(1194,1360149213027319846),(1195,11142315338119512449038),(1196,119857236893723),(1197,111230510447942460804562992),(1198,1058470721632542810),(1199,1085496717511073962),(1200,118211795427475),(1201,118211527385238),(1202,126457864577158),(1203,14508844018487257410519054),(1204,139104596893867),(1205,19647258443765338347929626),(1206,4169432588352093552672),(1207,309514328670813196232205615135),(1208,995363693812990016),(1209,1139543212648366288),(1210,19647258394216945615552526),(1211,3121505),(1212,136905574195401),(1213,12765709907790813421594),(1214,1094495670428213395),(1215,3514721),(1216,2892097),(1217,1445708812874547232),(1218,29319845686888028321480733),(1219,132506252288160),(1220,2951812344557387202574),(1221,166581380890638),(1222,3121439),(1223,1292586425543950368),(1224,3121473),(1225,9335169527061703000269),(1226,3383643),(1227,76171292811814381706494108),(1228,2842939),(1229,3416379),(1230,2580767),(1231,707150362641645626),(1232,594281949282553186224865771579),(1233,1134987379708313724),(1234,1139536065151606984),(1235,29319845722916825407553568),(1236,34154552733070276633559054),(1237,16980418716),(1238,16980418780),(1239,138555109851260),(1240,68917073721255861844885649),(1241,3547439),(1242,1139536064883155144),(1243,3416445),(1244,297135834677144667480610062360),(1245,136354475982944),(1246,14315123807345938333762),(1247,16644751418),(1248,16644751390),(1249,990912324880752787),(1250,139104933011640),(1251,2892079),(1252,14698602643),(1253,16644980800),(1254,16242098240),(1255,1139547611231699122),(1256,1094504467595583658),(1257,19647258394225192422604814),(1258,3383631),(1259,2892111),(1260,3416411),(1261,1139547611097473208),(1262,139104933011688),(1263,2744607),(1264,2951794321361710825489),(1265,9298140877039728304144),(1266,1139543210634641553),(1267,127558852591785),(1268,16644874454),(1269,1134992872366907451),(1270,1035913683047817277),(1271,1089956879381569597),(1272,136905574113449),(1273,19647110820264355939139598),(1274,74957828291418468139728920),(1275,8892393620597372199057),(1276,16644882496),(1277,14508844000472858901004302),(1278,3579082699059637731345),(1279,118211795402899),(1280,132505111175335),(1281,16242098279),(1282,126454307012635),(1283,15369437304),(1284,3481969),(1285,1914091971019407408),(1286,34156139261156903793066016),(1287,27808651491857247890653210),(1288,1135030266030686301),(1289,9298239962829606625341),(1290,94905289007684416478355482),(1291,11806208971939372072977),(1292,131955691233424),(1293,623997044361407792359927455888),(1294,1026942225773822109),(1295,101716705247376),(1296,37783211921949166198521888),(1297,3121515),(1298,32342160285446053338259470),(1299,1085492869623087313),(1300,2028404384168011861222355525255174),(1301,132506990542897),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1304,11585037196439035723823),(1305,48663876447975390342250552),(1306,9298167940976341516444),(1307,136355146301483),(1308,532351999994022574519309000764),(1309,129207784136843),(1310,123314123386407213708361757),(1311,129207784038539),(1312,1139543212648317098),(1313,128108541436114),(1314,32644945066126123295170586),(1315,139104060407989),(1316,37782879876034095910985742),(1317,3416427),(1318,1139544311152943261),(1319,10588994084000590200861),(1320,9298172442926029996188),(1321,297135834677140163880982691864),(1322,131951059542065),(1323,1121528812594897041),(1324,14020088508102268911676),(1325,1094495120404332698),(1326,13577366650333239574576),(1327,1026944424931451080),(1328,702630265642000443),(1329,120410617782426),(1330,1866207013408481267291075471736863),(1331,136905372786872),(1332,103915929870492),(1333,68917073743777162006716566),(1334,74962293182703810289180872),(1335,58828167438379),(1336,517249969260297448407461202620828797698114),(1337,8929233021562488823895),(1338,8412701700842472407194),(1339,16711614569),(1340,16710967353),(1341,9187577558973267345608),(1342,71635164107590728847581198),(1343,1135044011537268948),(1344,15101173920),(1345,72845455256526777952116878),(1346,76472675437228434505547921),(1347,13577348635934797078569),(1348,133605361377430),(1349,1139539913039519898),(1350,133605831188693),(1351,1094498968963555482),(1352,6493974569610130817105),(1353,66498483964537087903039633),(1354,10551929440923711389721),(1355,27808651491856696322809878),(1356,183631797157902),(1357,127007620407462),(1358,1099011915513651410),(1359,1292566082363932698),(1360,11585118263981107462170),(1361,1053963273782313164),(1362,11806479192865420607517),(1363,131956496572573),(1364,37783101309053563839332412),(1365,73752592532275843088703636),(1366,139104530219189),(1367,13356005721448725102666),(1368,109412682498185),(1369,136902553567369),(1370,1121528813870252208),(1371,12765628834750780399645),(1372,1292586425275514912),(1373,29319698112917294823981070),(1374,10551803340134145040406),(1375,12765561280206010277917),(1376,68916704768357243251392650),(1377,33069976172707831657055948256175555100471772528654),(1378,12765709902292852490266),(1379,29319845736440270149648410),(1380,309514329630138468605683433504),(1381,16712097973),(1382,139104932765880),(1383,1585329197751697440),(1384,5050916748228279694518374927654944),(1385,3579064711052293357600),(1386,4787193425973211725245748555784332),(1387,29319698112917294823981078),(1388,1657386792527921249),(1389,126458267320520),(1390,132506655146153),(1391,1585333595798052896),(1392,9298244509318241714380),(1393,1094503917571096746),(1394,14020088505352482938909),(1395,1558304301117038618),(1396,109412398870107956040917039),(1397,309517654397557380915957006361),(1398,1121530463809020113),(1399,1094498968359346327),(1400,11584848044704326213661),(1401,309517654212968340240143351840),(1402,309519165923712737481087778833),(1403,123709018022033),(1404,76473487400253688167137481),(1405,16712007849),(1406,626472622171585122908642083016),(1407,14430126215),(1408,133605831123122),(1409,66196547657538609962229900),(1410,36573585126059735993524249),(1411,98967590600762),(1412,14430126259),(1413,15906644173),(1414,120960976511003),(1415,136904701657257),(1416,1562802403186180128),(1417,240188176272891670370858786847),(1418,1445681871819456526),(1419,123615100291544634567647238),(1420,136905574195431),(1421,1418702609883824188),(1422,2951812335760220307470),(1423,2730433392477196206094),(1424,1292583126337929242),(1425,11806479223652350337056),(1426,114859759342597481028821024),(1428,1085492868750647441),(1429,1139547611231781084),(1430,37783212016548400826384464),(1431,1099011915513651385),(1432,136905506963637),(1434,117269494144196338226946082),(1435,8966176093294126874824),(1436,1044962122311319752),(1437,123709823754443),(1438,75264598469620858676224200),(1439,1855613346994094172),(1441,1058456975791521948),(1442,16980582581),(1443,94904624852840169098043423),(1444,37781330205425513064038426),(1445,62870046267194771252543623),(1446,1058469622188753101),(1447,1080992019110232231),(1448,111531339468361326855413834),(1449,3579082722150455705617),(1450,136905506832565),(1451,12765561280205473407007),(1452,16711852213),(1453,76473524289237686672859340),(1454,9298276039463033012434),(1455,4237577169922119083631047376055497164277121058),(1456,309519165813032273038830600224),(1457,1026944424931295389),(1458,1508759207657734176),(1459,3579082725450802528270),(1460,761196308224721041),(1461,1026944424058880157),(1462,3514715),(1463,11806208973589042167833),(1464,1292591923102179354),(1465,616531922665432936812076728352),(1466,1135044011537342665),(1467,1062978719844090060),(1468,9335174031210683146397),(1469,8296213655892576140887563882840074),(1470,1085496717980950733),(1471,122108185952827929656680482),(1472,1139547606466494494),(1473,123617277192009961460531234),(1474,1139547609218121885),(1475,1950094376806318112),(1476,1089990971021205705),(1477,4612172457219889520669),(1478,1121529914053157077),(1479,1080943079298834479),(1480,45639348037424201655902222),(1481,122105197422654854925770786),(1482,253967),(1483,16644980950),(1484,794830952076856124832513220634),(1485,100957481266341228285886534),(1487,127000640020519),(1488,1657386792527601681),(1489,2951812335760220307473),(1490,623997044324487282064988283088),(1491,4169446095848346984465),(1492,72544183234974735615352862),(1493,1139540462862180509),(1494,8966104026352293486731),(1495,1032515439619671655611617468447),(1497,1630361895557619754),(1498,1094498419207758029),(1499,74054491540395679445123098),(1500,1445724207648047164),(1501,1139539913106366621),(1502,16711999657),(1503,8670987648019666911370),(1504,14430126265),(1505,6125867102185684126416274194628622),(1506,9298240006267967611082),(1507,4612208486017445355549),(1508,7342218522535402225678),(1509,34155733468821026131673119),(1510,1292568831210225696),(1511,70427603630808318149271692),(1512,139102986313901),(1513,76171292834334579537576138),(1514,1139547611097038878),(1515,940931153109499728499986358304),(1516,14428987415),(1517,277331515939597768003812868140),(1518,1139514620849135674),(1519,76473450479742294387597524),(1520,9298240006262598221958),(1521,10551947455322220896270),(1522,9298244509318174744777),(1523,1878069771875745852),(1524,13577366650333239771216),(1525,73148498570861897797746822),(1526,118211594363047),(1527,9335079442422691332250),(1528,34155991687204313848217632),(1529,12765709898993713274909),(1530,9335115476167445512380),(1531,9335169527061367455956),(1532,9298280542513307353309),(1533,124829523484122247777181770),(1534,1062978719844114637),(1535,11806461196059701379097),(1536,623997044361407791260415721672),(1537,7383693401798483610300883088785451),(1538,101167016362023),(1539,1008921229120831632),(1540,8966203116541158547657),(1541,129207985979596),(1542,1139536064882999453),(1543,16242229462),(1545,6368958896100940945220405467365416),(1546,98416425255046),(1547,1058470172011749515),(1548,1094498968963571890),(1549,14020088509751939129436),(1550,1089998118048161993),(1551,9187564041576979701936),(1552,1085494518957547718),(1553,1085494518957662409),(1554,1035949424760234184),(1555,1121523315976626377),(1556,14430027929),(1557,127008023060633),(1558,1022604971449958754996294475818),(1559,127008023060630),(1560,1085491219280551951),(1561,133605092925619),(1562,132506990485703),(1563,132506990485680),(1564,133605831139475),(1565,133605092925590),(1566,1085494518219423945),(1567,127008761258150),(1568,16616688737389691836617105506075492358),(1569,1135043461982617789),(1570,8966180598543021744346),(1571,127008022642823),(1572,118210990096519),(1573,9335137998014275797193),(1574,29319845686869884500394006),(1575,74055672631994579100000460),(1576,626471110829865676385589756092),(1577,16644882462),(1578,1080962878159519856),(1579,539769061058762446553242501160),(1580,11806208973588706598929),(1581,129207784521866),(1582,15503908999),(1583,11806479192865622130720),(1584,73450766964291902170104012),(1585,76473561110659443088392348),(1586,76171514204273961842016477),(1587,10470252679),(1588,128658296430698),(1589,133605831139541),(1590,128107534688406),(1591,1657454970637525040),(1592,1139539913106604205),(1593,96718677547955175890878481),(1594,76473524235186243397812378),(1595,11806479192865622065184),(1596,136905372786914),(1597,1121528813870399654),(1598,129207784546474),(1599,9664061455),(1600,1657386792259026961),(1601,1008885488952279121),(1602,594245071879327059109264850984),(1603,37783211921949165929889821),(1604,131951865233435),(1605,12987070831177165439005),(1606,1085496717980573866),(1607,131956832125040),(1608,1504264404458881038),(1609,4295352335),(1610,10469777441),(1611,68009493840745369252798522),(1613,98967590600734),(1614,98967590600768),(1615,14362140702),(1616,1040455773099180166),(1617,1094503917571063974),(1618,1094503917638443174),(1619,995415378779332754),(1620,1585329197751664672),(1621,117660160565278),(1622,9150287705671201398812),(1623,8892375604000980631728),(1624,1008926173768163386),(1625,53498915413946079912394783),(1626,1139543212648366256),(1627,981870487184056384),(1628,1504261105521393678),(1629,133605092409491),(1630,9298172442926768193692),(1631,1139547611231781052),(1633,1135028616763613340),(1634,1053911039865626654),(1635,129208119345182),(1636,119853948690462),(1637,1026944424327389329),(1638,15771574302),(1639,10293733599277256081474),(1640,1085496716369961130),(1641,990912328102027403),(1642,1121514518809747640),(1643,73148498570861901959028936),(1644,1094498969366208720),(1645,13577348635934797389872),(1646,1085466478122246174),(1647,7416311777694326096017),(1648,12765628837499559469085),(1649,896308694488260742),(1650,129758144315435),(1651,16242098206),(1652,123709756276893),(1653,129206643695786),(1654,1288055334098952214),(1655,117570471193471488694116358),(1656,1134986279256858705),(1657,1288079525166710815),(1658,16175112368),(1659,9150666051479267508390),(1660,1139544312159985845),(1661,128648967970846),(1662,129758144512172),(1663,1562817797959811164),(1664,1053963273782313099),(1665,1116991675178483832),(1666,9150625510281159196792),(1667,1562817797959680060),(1669,47152054982583509181751343),(1670,9335169527061702738093),(1671,124806650757288),(1672,1026919682631073959),(1673,1135041812513841332),(1674,1089950282312196177),(1675,623997044361407791260415795400),(1676,1099011914909573335),(1677,133605361377415),(1678,1012654900665982928595003260938),(1679,136903225057464),(1680,118207633670168),(1681,1080943078694838302),(1682,1040455773099204742),(1683,133606165790750),(1684,127001244287006),(1685,136904432885932),(1686,1094495120404078731),(1687,19647258430254539801411598),(1688,810742502202212376),(1689,10551929462364255281166),(1690,1053941280395296874),(1691,279805582075924179012030816273),(1692,1026919682966642856),(1693,981870484633411611),(1694,86446239585456102966550542),(1695,38884340828257813667862648739894386702),(1696,1139547611231748280),(1697,1008926170479853643),(1698,1139536065151434912),(1699,1008927826593251472),(1700,1008905284121591904),(1701,85768014356507),(1702,117657945194519),(1703,225322920576877649162462814222),(1704,1035926881885814886),(1705,1049464069583937707),(1706,1094502817254269129),(1707,1094495120404390089),(1708,1094502817254269082),(1709,34155733486820580227538966),(1710,968389380619190406),(1711,123151745146895),(1712,11806425149670160719904),(1713,1621361843598065703),(1714,1771099121151472033814),(1715,2398328957001978265617),(1716,2040037),(1718,3948040130967558660110),(1719,601707776203323071159241900200),(1720,6936696433977169379421),(1721,86441553675605619815735313),(1722,122408351372412926619615298),(1723,309519165923789298674753200160),(1724,123315045737123898500644930),(1725,1504255606821888014),(1726,1044962122311319761),(1727,91284746525813397331984424),(1728,73450656238788712510881960),(1729,94909975115782900746747951),(1730,50180425894263872336332128754988285986),(1731,12987070831177367158816),(1732,2069018727022511956627962493747206),(1733,1121530463808970936),(1734,127008760971369),(1735,1080992560945946667),(1736,1026944420837302417),(1737,5111761502066551399430055597834254),(1738,1657386792259166225),(1739,8966135553199758000274),(1740,75264598474125008059506897),(1741,18136064199188363872485390),(1742,1026944424326987921),(1743,10551974491763392094230),(1744,7859263322892843270280),(1745,264946977058374068947021676561),(1746,76473450448211049077776560),(1747,83569393541151),(1748,139102986346675),(1749,1026944420635943057),(1750,1139547611231649980),(1752,1121528814205984849),(1753,10201341985),(1754,126458467917914),(1756,10552519478446668382232),(1757,1116976276310319127),(1758,9335137999114659856584),(1759,1116976276981882938),(1760,1085497268072161446),(1761,1360184397399375886),(1762,1094503917571096749),(1763,9298275989428407902297),(1764,9335151504965135564988),(1765,1139543212648169648),(1766,9298275991627162722397),(1767,1085491220019675281),(1768,9298239962829606887517),(1769,1292559484488859662),(1770,8458542304514273450104985848602655),(1771,9298122867041077305433),(1772,29231426707906249435325580566021436396928479019040),(1774,106394622792095407274688544),(1775,2434171433598455653919885563068482),(1776,126458468679770),(1777,136905506857144),(1778,129206173704365),(1779,136353804419100),(1780,91282754799923772919242790),(1781,139104597016669),(1782,136355549724784),(1783,626472924476817994559859818664),(1784,1139543212648317100),(1785,1135026961186545691),(1786,1085481873164558512),(1788,16644882490),(1789,124808999395466),(1790,16242229369),(1791,16644980966),(1792,136349106462736),(1793,136355683368976),(1794,1089950282312065105),(1795,86447051521447660141928462),(1796,1135035757279698987),(1797,136355548913776),(1798,131956831314032),(1799,127008023060503),(1800,14430126151),(1801,1116958684795641889),(1802,981870484566302747),(1803,74961481197161656525832312),(1804,1504258905759604750),(1805,13614161041142954975246),(1806,34155991790795351010713614),(1807,86446239585456102966550550),(1808,14362239006),(1809,15436914809),(1810,8855139796093801996316),(1811,32342160285460896812359706),(1812,136354878668890),(1813,136355146186855),(1814,435805674616520401644369838214),(1815,1067478468093370536),(1816,8634085101539662078048),(1817,4612194984013112664081),(1818,9298140883638609731611),(1819,282282671486287045049010356255),(1820,86447125308448151752818735),(1821,1094495670428688586),(1822,72544183234974735615254558),(1823,69823878811470574281556118),(1824,68917073743777158516580375),(1826,86446460676186603837055008),(1828,1089939836951339069),(1830,131956831363184),(1831,138553901154425),(1832,299615645240530850851462701088),(1833,4169432588351825117216),(1834,36574175444400737622548512),(1835,1139543212648317117),(1836,36574175408367542557073440),(1837,36574175444401287378362400),(1838,79171347423290),(1839,15368724513),(1840,911220587444230069240163860512),(1841,16175112400),(1842,1139531116342124698),(1843,126450683093025),(1844,12766200861172085293082),(1845,657601420891791393),(1846,94909827478717237681414170),(1847,13577312604388730609711),(1848,1116958685869383729),(1849,127558852731078),(1850,37783396411922745173434400),(1851,3948017612971300880415),(1852,1134992874514653248),(1853,132506655056073),(1854,11806713413031996907552),(1855,103916265373852),(1856,133605830647955),(1857,990912328639283339),(1858,127008023126217),(1859,5111781311830805532666432163913928),(1860,37783101309038718284464145),(1861,15101198369),(1862,1094503367077224661),(1864,13577884581332615962682),(1865,1094501167718375624),(1866,9187573055922389033160),(1867,118211594559689),(1868,1080980472493310064),(1869,73450877644759643230740680),(1870,9335137998015014060236),(1871,702645109116059681),(1873,8458388799046729633384101302468634),(1875,5111761502069540407071012760846395),(1876,702640711069343775),(1877,12765561280206010277919),(1878,27808651527885493341773846),(1879,119853277724705),(1881,128657893703713),(1883,981870486714064929),(1884,7181131819),(1886,5756068733877083168796),(1887,37782326473734976247775261),(1888,37782879880570133010530333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9411d80b51bd1 0xd6c4d9837700e6 0x161c493877706be 0xe7c19981cf0c4a) (w 0x2f1461f85570736 0x17bc4598c451d0e 0x22c423582e112ba 0x5bc08488731176)) (q (w 0x3543084109805e 0x35624e84a11ad2 0xad41ad8e8b18bd 0xd7e2da8bc482df) (w 0x330c4cb85811d4d 0x14121cfc02f08d6 0xc7c29283330b6a 0x141625080d516c6))) (q (q (w 0x4246b4839f093a 0x14be1a7808c873f 0x3a8c16a80cd05a5 0x2b3c39087170c9e) (w 0x1bd2066cacf12ee 0x115c26185818766 0x1b04364899512fe 0x2c940f587488deb)) (q (w 0x101c37a8c5f18ee 0x157c2b08367010a 0x16022afc6250c46 0x115c26183ff075e) (w 0x1db43ba899512fe 0x2161b380850abe 0x12fc1c981ef0a5d 0xedc38a874514ba)))) (q (q (q (w 0x21f443a8559098e 0xb94173880f10fe 0x31416941ef85c2 0x19ec48f80850c9e) (w 0x4f45d781850e1e 0x20a446b87ff07c2 0x107451c887f0b42 0x6145cc80cc810b)) (q (w 0x23c443e87fd027a 0x268404285a1104a 0xe7c2e581ef010b 0xbc235841d09e6) (w 0xd7a066c1090bf6 0x3aaa0f7c45706c6 0x29ec1ec85c51a0e 0x11ac6618ba915b6))) (q (q (w 0x1db4425439f9ad2 0xffe38789950c9e 0xf863ff83e1027a 0x12fe2198aef19a9) (w 0x3aaa1f0caa907c1 0xf843fe813d07fe 0xe7c5b184bf07b2 0x334017846b0522)) (q (w 0x18421cfc1091ad2 0x247a0b7c61502de 0x10bc07683551d16 0x265475583d90866) (w 0x188c3bb876d0d06 0x2edc53d43e18b8a 0x11ac6618d4b15b6 0x36543bf43ff9ad2))))) (q (q (q (q (w 0x282409e819b0ffe 0xd6c3638b9909a6 0x5be308816f0a1e 0xd5415a8a3309a5) (w 0x7ba263c42f19aa 0x1db44ca84c707b2 0x11ac0b785c50c46 0x3ab20b7cd6916c6)) (q (w 0xf640f7c4d302e2 0x31b4521835b01da 0x131c1f08610898f 0xffc5b1816f0fda) (w 0x334017846b073e 0x2b9a0b7c1091ad2 0x7ba1cfc55919fe 0x10cc21780ed06aa))) (q (q (w 0x1ea0f7c7ed189e 0x265459f407b813e 0x2f041ec845903de 0x18642e2839f10fa) (w 0x12845b184c70c22 0x21fc3f687cb027a 0x35a40b782e105d2 0x334084802f08d6)) (q (w 0x17ec20e808482df 0xe3c1af8ada810b 0x7be2c284170952 0x424066816f010a) (w 0x29ea042c46b005e 0x424042835f9ad2 0xbc0b78585019a 0xf8667282d4810b)))) (q (q (q (w 0x12a4194837b0ea9 0x2a343af839f080e 0x11ac148887d018e 0xedc43d886f0b42) (w 0x1fb409e887510fe 0xd7c01781ee818f 0x21417082e5018e 0x1074066816f0b0a)) (q (w 0x21608485fb005e 0x31e33d899b1ba9 0x3361ca839d179d 0x5be30884ff0b75) (w 0x1ffa0f7ccfb08ad 0x96c012439f998a 0x131e0b88c7707ff 0x105c297c16f085d))) (q (q (w 0x1b2c263455f8822 0x32f420084c78eee 0x21cc45b846b132e 0x424017855f0a0a) (w 0x18f2282c0851162 0x172c1db88b507fe 0x22dc2358505115a 0x21443982e1005e)) (q (w 0x32f426386228a0b 0x330c1af8b3d0b8a 0xbc45b88b108d6 0x214282887305c2) (w 0x13d434744c78212 0x31dc5b0855f8d82 0x1e2404882630776 0x15860b8819b0fe6)))))) (q (q (q (q (q (w 0x98c2e28bb90601 0x347c3c48611056a 0x15842698ccb06b6 0x11ac263849d16c6) (w 0xbc45b88b10212 0x1414459887305c2 0x33946094109810a 0x317c200826104be)) (q (w 0x1b2c32789b718ee 0x22bc26187210e2e 0x100643982e1116e 0x1002263c0311695) (w 0x2124254839b1d5e 0x16842358adb0822 0xedc2c285051162 0x21445b8109115a))) (q (q (w 0x38240124085805e 0x27ac47b8367141e 0x22f423589971c6a 0x5f47564109810a) (w 0x3b408087bf100a 0xc7c19983d9086e 0x42424e84a116c6 0x21445e88e508d6)) (q (w 0x6145888b568213 0xedc47b8367100a 0x11ac08488cd0b96 0x21447e8885117a) (w 0x29940124109805e 0x32f440281710803 0x27ac56d83d90822 0x221445e846b1986)))) (q (q (q (w 0x240a282c0850212 0x34da2b0c8ef0bde 0x5c40cd879904c6 0x98c0c08d368b03) (w 0x16042698ccb0f32 0x2394282849d100a 0xbc47e8885117a 0x1416042810911de)) (q (w 0xedc1ec8b131009 0x14142c288cd15b6 0x23f444288bd08d6 0xbe084802f010a) (w 0x2382042c1771d79 0x38c446341099c46 0x16062f788c28a0b 0x22da31ec5590091))) (q (q (w 0xd9c55746f5876e 0x1dce72288ac8ebf 0x27b416f85ef0fc1 0x22ec57388f4904b) (w 0x292c3508ac30bde 0x19ec33f899b13b2 0x34ec012809d1a7a 0x261c0b88e7b18a6)) (q (w 0x26ac4d285a108d6 0x3582425c02f0946 0x1fb43ff86cb05be 0x1164756870f0f82) (w 0xafc35d48e19a96 0x1eb443987f3116e 0x3b401288e11176 0xc7c19983d9086e))))) (q (q (q (q (w 0x238671588e68d77 0x34ec4708e271c51 0x1aee35d88e598a6 0x1aec0b8876f030d) (w 0x1dbe1e68af68d77 0x258a472cc2b11c9 0x23940b884d30202 0x127c235884b0d76)) (q (w 0x128c4d589a50936 0xb7c50746bb805e 0x1f4c6a1820f0266 0x139c43f4133918a) (w 0x92273c87d0f96 0x532099c8750266 0xb7c1818db9021e 0x32b436586830cee))) (q (q (w 0x352c22c8ac70e1e 0x18a41ca8594821f 0x170c2df84ab09fe 0x10cc21782ad10a2) (w 0x1fb471b887c855b 0x9415683d9021e 0x11ac09984f30b42 0x1fa45568cdc821f)) (q (w 0x165412780a709fe 0x204c4d986830dde 0x1c3c38583950736 0xf6420884590956) (w 0x4041568025086e 0x11ac0998d4b021e 0x43e2358133192a 0x279425584110559)))) (q (q (q (w 0x34ec4fe87891966 0x22d43f9818f05be 0x43c43987d1115a 0xe5457e410f88d6) (w 0xa4437c84ab062e 0x1aec01789ab021e 0x23d458287b6821f 0x1c544ca8ae70fb6)) (q (w 0x181c18142ad9bba 0x2b3c3ee88fb05be 0x1c3c4ca86cb0e2a 0x10cc1ec8459158e) (w 0x4cc27382ad0202 0x5dc3fa41339a96 0xab664a88750fa6 0xffc4c241338266))) (q (q (w 0x1f4445688b7076e 0x11ac087813310e6 0x398c606410f8d76 0x38dc01241339cf6) (w 0x23143fa85ef09cf 0x29c0f746779196 0x1c8438a8683132a 0x4cc1ec83ad0986)) (q (w 0x1294253846b063e 0x238409e87088fd3 0x19dc01287e918a6 0x1aec08785a108d6) (w 0x4cc4614677805e 0x232c60685ef079e 0x55c13f47099182 0x13c19983350236))))))) (q (q (q (q (q (q (w 0x397c0808c0d086e 0x5c40ca87091b66 0x43c35d802f0cee 0x22cc742813282af) (w 0x22c445d8c0d0bde 0x4ce087802f02ae 0x1fd46068e0f104d 0x55e23588c1118a)) (q (w 0x3a620f7ceab03dd 0x37745678101185e 0x55c0f789950e2a 0x129c252831f07b2) (w 0x23a20abc46b005e 0x243c2f788c3121a 0x1c2c21b86ef064a 0xd9c4138ae701da))) (q (q (w 0x55c62988e1027a 0x30a43d7415788d6 0x1fd4606817d0666 0x30320f7c8c110ea) (w 0x7bc72f8db31856 0x27e40c284e283df 0x55c0f7827f98a6 0x4cc08786bb005e)) (q (w 0x28241ff8e60821f 0x2b3c390871b0d96 0x22b445b8eaf076e 0x4cc08788bb10e6) (w 0x23ea087c46b0d76 0x3ec08d41339c9a 0x3b4756415781ca 0xccc0f7c3d9086e)))) (q (q (q (w 0x1be41918033063e 0x311426d84ef0736 0x100a253c02f08d6 0x116c0a680e106ca) (w 0x1b0c4ca867308b2 0x1ed415f83030d82 0x17bc46787d913da 0x53407084028cef)) (q (w 0x2a5c33d83650ce6 0xf6421980ed1c3e 0x1ef43f082df0802 0x168420e867711be) (w 0x10cc56d8101067e 0x27e4412840107b2 0x11ac6a584a718a6 0x15bc61b40e1821e))) (q (q (w 0x232c25385808807 0x43c01780e10946 0xe6c37c84aa81c3 0x3522253cc4509b6) (w 0x30fc49381f9155a 0x311426d83330aee 0x8cc61f4677805e 0x1c2626d86bb8666)) (q (w 0x22ec45689a51b6a 0x43c01780e11162 0x1d7618b875c81c3 0x27e462988250801) (w 0x1d7456d83d91c52 0x43c017846b094e 0x3032200c0e1096a 0x311426d84ef0d76))))) (q (q (q (q (w 0x30d40f746bb805e 0x31220f7c56f1896 0x7bc45d47e9820a 0x30343f48513122e) (w 0x100435d8c530212 0x384087802f08d6 0xd6c1aa892681c3 0x129c27784d3134a)) (q (w 0x26ac4d241ef988a 0x4040c3440189c6 0x1d742698ccb12c6 0x7bc20083190636) (w 0x3840b8810f005e 0x303433b8580830f 0x61c25188c11196 0x3820c3c10f005e))) (q (q (w 0x30320f7c187192a 0x13c09144019cbe 0x249c0fc82a10ed6 0x18a42de81951b66) (w 0x136c199850d0aee 0xc6c25a8171188a 0x27e40c28c528247 0x61c0f784010246)) (q (w 0x386017810f01c2 0x31b414882a30b79 0x27144d2810f8a4a 0x61e2e886111ad2) (w 0x3174066807b037d 0x25a4165839d0342 0x318c14a82fb046e 0x14bc1f884110956)))) (q (q (q (w 0x174430889c506ea 0xbc0708187028e 0x1fcc68587fc80f7 0x8dc0158c7f1a7e) (w 0xb2c17d81a1004a 0xa341ca839d05b2 0x16f42558c6304da 0x11ac03d82910df2)) (q (w 0x1d742e88203138a 0xab401780e1030e 0xae01780e1030e 0x2714015810f1819) (w 0x3842e886111ad2 0x1744597402b805e 0x1c3c16f8b8680f7 0x3ab422c87c10fda))) (q (q (w 0x2f3455e40cd9a96 0x21cc3e887f305be 0x134c0768171019a 0x11ac4d2835b18da) (w 0xad42e886111ad2 0xa545a140cd938a 0x3343ae8c631092 0xf644e28d690ba2)) (q (w 0xa9c63640cd8822 0x290c0668c0d021f 0x35a44e2802b00f6 0xbc07085d10c22) (w 0x314462583228057 0x29b2017c56f1816 0x21fa03dc75d094e 0x2adc3f540cd9286)))))) (q (q (q (q (q (w 0x11ac55286c1132a 0x21ac42a87a5057e 0xac432886d0f92 0x3862568cbd02e2) (w 0x1fac3c1812d1b45 0x3840ce88650f92 0xac2358cbd02e2 0x2c242df40e1895a)) (q (w 0x3860708411082e 0x2143ce81890f81 0xac6fc408582e6 0x2212070c0e1132e) (w 0x216a0b9c7e302ee 0x38607081bf8056 0x171430a82b51549 0x2654365876d0c46))) (q (q (w 0xd9c17984570e1e 0x219443687c910aa 0x2e9456d83d910b6 0x32f40b88d69144e) (w 0x384235802b1d2a 0x1faa0f7ccc3095a 0x24fa146c855105e 0x19b4361431b9232)) (q (w 0xac235828c86eb 0x7be015885b03de 0x219c3f58ba70f05 0x1852146c8650f92) (w 0x204c2da8de51a56 0x35a456d88490a9a 0x265c61284b10736 0xe760708cc303de)))) (q (q (q (w 0xe6c1ce893906bd 0x2b6c61288490962 0x3846b481ef132e 0x398c19140e19986) (w 0x12742508be50992 0x21741b38b5283df 0xe7643280250f06 0xe72200cd690a91)) (q (w 0x7bc0b8802b08d6 0x3c409b44ad81c2 0xc1c676816b1726 0x130439086cb0d06) (w 0x17fc6df82bf05da 0x63442e87a510d6 0x217c42b88550fd6 0x12b40cb84b19016))) (q (q (w 0x10040b8802b08d6 0x216c01280e103de 0x7be015886d0056 0xe74256cbe516c5) (w 0x384015846b10c2 0x144e5b8816a89c7 0x14be1328267160d 0x152616180e70239)) (q (w 0xc8c336c4110865 0x4042a4852f1026 0x138c0f7846b0962 0x12b42c2886d004a) (w 0x100401580e110c2 0x3840158861095a 0x10dc1ec8bc883df 0x7bc42d44018866))))) (q (q (q (q (w 0x218425641ef8056 0x21740c287ea895b 0x12b40f784b190aa 0x37e40f7c02b01c2) (w 0x3b46b344ad8056 0x18643c18401056a 0x14ac0cd87eb031a 0x11ac5b18a2709a6)) (q (w 0x14bc40944e390c2 0x1fac0c2839d1662 0xd9c27184a910ba 0x11ac4328855004a) (w 0xa4454680e10056 0xac42d84ad03de 0x187c54381aa83df 0x282439b876d0ebe))) (q (q (w 0x115c178870b132a 0x6ae2ac83671552 0xe7624e84a1063d 0x1d143b686090725) (w 0x156439c873312fe 0x5243af44ad876e 0xf641ce885d095a 0x2154433886b0356)) (q (w 0x13cc235886510da 0x52601580e103de 0x35a42da8c2716c5 0x127425080d5063e) (w 0x6ae5118a5881ab 0x29721cec5051199 0xd9c12d83b716a2 0x2154433885d004a)))) (q (q (q (w 0x25b2256c86510da 0x35425644e384b6 0x384015846b0292 0x526015885b03de) (w 0x31b2282c02b1bf2 0x16f430a86110546 0x26543b6861f0b8a 0x2d8c25f83d908ae)) (q (w 0x11ac25644bf88d6 0x219c1b38559097e 0xa44430886510da 0x5240f780e10056) (w 0x37e20a4c1bf0a0a 0x30246fc41ef8b96 0x37e446c8148895b 0x3842508b63095a))) (q (q (w 0x7bc01588610292 0x27ca0f7c02b0292 0x15cc50f44ad8302 0x4c460f86190336) (w 0x35a4513852b130e 0xad407684ac897f 0x332c68f89630f06 0x86432f44ad9ad2)) (q (w 0x2bec1538b070802 0xeec70e850f0c32 0x5640cd8783013e 0x96c25684d302a6) (w 0x11ac42a84bf10ce 0x218c56584a1093a 0x1fac5b187e9101a 0x35a40a48025031a)))))))) (q (q (q (q (q (q (q (w 0x7bc40380e101aa 0x16d41af409f8056 0x105c1af40d595b6 0x54e2c284a901c3) (w 0x14b40accacb160d 0xe3c40985951bca 0x309425483950736 0x172c2c281ef0056)) (q (w 0x2b3a24ec149013e 0x8240c28249138e 0x3542a987eb031a 0x219c012825b08d6) (w 0x63412440d590aa 0xe3c06a44a184b6 0x217424e81530736 0x172c2c281ef0056))) (q (q (w 0x27e0df809f0292 0x3563f5818d1ad9 0x249c433850f0e39 0xccc60485570246) (w 0x2184606846b188a 0x21f2091c09f0056 0x27ca0a4c7cb144a 0x1dfa0a9c09104c6)) (q (w 0x138a0dfc7c10316 0x384c46541ef8a22 0x10061b38400893b 0x37ba256ccc90ff9) (w 0x39ec6fc44bf9a1e 0x941ec831a89c7 0x1e9415f8df9063e 0x21ac42a83671d3e)))) (q (q (q (w 0xc6e271886710ca 0x138c18d876f0519 0x11ac24f849b134a 0x354012428d90c2) (w 0x1f24146885d01ab 0xac432885b013e 0x1fa473d8916851b 0x64a18dc85d10d6)) (q (w 0x245c26183331852 0x21ac5fd87e90e2a 0x217418d8867076e 0x128c606886506ce) (w 0x11ac430885b051a 0x2e420c9c09f0056 0x31b40c6817105b2 0x261c017824f0fd6))) (q (q (w 0x94430840317be 0x1dbc15f87a4805f 0x28243608e91060e 0x4b40b5867f1226) (w 0x14443f5818d02ee 0x218c017886704b6 0x127c24d89a50e12 0x215442d8861013e)) (q (w 0x64c01287c910d6 0x7bc433402f8056 0x218c61284ab00f6 0x21743ae84a7031e) (w 0x27c2358025005e 0x215443588610326 0x37e2017c02b0f92 0xbc251885d0246))))) (q (q (q (q (w 0xbe0158193013e 0x21743e480d510b5 0xbc0c388650056 0x273a03dc02b013e) (w 0x149463682910546 0x1ec60689c50c22 0x218404f802f0ba2 0x6344f9407b8056)) (q (w 0x219c076825b0fd6 0xb2c2958c6d1d3e 0x26944e28611056a 0x35642a88610ba2) (w 0x93c0c68209145d 0xd7c1c788130aa2 0x318c25582d90c5e 0x1d74253818f184a))) (q (q (w 0x17443e480d510ba 0x1ec012802b10aa 0x56206ac09f005e 0x17445bc8c0d0a62) (w 0xac03d80d510c2 0x6fa015c09f005e 0x309466b402f9d52 0x2d8a03dc02b15b6)) (q (w 0x15c401409f983a 0x132c5c48ada80af 0x117423588c907b2 0xd9c0968ab719c2) (w 0x3564758a031172 0x1c3c3418b9517c5 0x35645c817701aa 0x185431a82951089)))) (q (q (q (w 0x15f419185dd0406 0x1ea091c8dd0af6 0x2dd4632815994be 0x61e46e88a70996) (w 0xc642ee81230c61 0x64e4d6874c8247 0x26920dfc4791d7d 0x17446b486110a56)) (q (w 0x219451287c883df 0x164c5bb428d90b6 0x266455f431b878a 0xd7e35584ca863f) (w 0x2321c7c09102d9 0x126e2c8858f0456 0xea2253c2f30c45 0x104471f44ab97b2))) (q (q (w 0x299c14c8d1289c7 0x1fc0af45059632 0x154e2468b888a63 0x237426784d3134a) (w 0x164e6d587de8b0b 0x237404fc48f013d 0x112422686d88b97 0xd9c10789888c13)) (q (w 0x93c0348e2c8c5f 0x141c5f68b388cbf 0x92c28c83a88cef 0x1b0449489d50a33) (w 0x1e5444d8191060e 0x93c13283ad109e 0x13642b982851012 0xb2c42287bb0cee)))))) (q (q (q (q (q (w 0x2dd444082b50532 0x186458c862d0a0a 0x15f440446778a3e 0x18b42ee8845144e) (w 0x147c33b85b31632 0x4c44d2467791ba 0x21142be88dd0996 0x1aae31689db058a)) (q (w 0x1aac51384c90245 0x19dc60788dd0b0a 0x253448a8c5e8247 0x200404888690d57) (w 0x18540b88881056a 0xf8c20984cf1172 0x289c56d8795184a 0x2dd448088dd07a2))) (q (q (w 0x61c33b8c0f0246 0x19dc47585f70246 0x23744d28d168247 0x244c3608c76830f) (w 0x1aee6b080248cef 0x126c05583470751 0xaec50486590dde 0x54c315867f0506)) (q (w 0x96c04e80f30d9e 0x1c7669983a88e13 0x1d3c3a2868313aa 0xb2c30c850f1b2a) (w 0x1e5468a87090f76 0x48c47c85fb105a 0x25d2384c801013a 0x66c3dd80f313de)))) (q (q (q (w 0x2740b88709033a 0x48c47c825b1002 0xf6c1b5474d914e 0x163421e853d0856) (w 0xed41d8851d0db2 0x419683a90756 0x1ba4398869103aa 0x92411086490c86)) (q (w 0x1bf450486a10dde 0x19f433f81e50506 0x1b3c6b2897513e6 0x10f612d809d01e6) (w 0x8ac0f282831371 0x16341258305060e 0x244c50486a10d82 0x1352398c25b0cfe))) (q (q (w 0x332c19185e7093e 0x3b408e8419053a 0x1864287873119da 0x1eec11c82cb0c2a) (w 0x224c46d88dd087a 0x48c47c85fb105a 0x1d344538801013a 0x164c3dd449f89e6)) (q (w 0x237424f817d02ee 0x604384449f9002 0x2004453849f0f2a 0x172c3ef449f89e6) (w 0x164e0b88177099e 0x3b43ef82f312e9 0x240429d89b10b96 0x161426984cf1502))))) (q (q (q (q (w 0x23e412d809d11ba 0x200424f85930246 0xbbc15d86488b0b 0x179e4ba89f30506) (w 0xc9458f806512cd 0x3bc21b81270c8e 0x2742f380ed01e2 0x143c3988e3880cb)) (q (w 0xb2c0ce861914be 0x1f7c03287bb0472 0x224c46d88dd0b96 0x23e412d809d105a) (w 0x17ec20e86e10246 0x200424f859309e6 0x34408f41278b0a 0x10dc0288a190a02))) (q (q (w 0x404165819d0c32 0x1f7c03287bb0472 0x96c416889311b6 0x1074370812311f2) (w 0x2ef462e84f30bf6 0x132c2c288010b26 0xc12028c49f024e 0x26cc3248d7f0442)) (q (w 0x1d3c15b82bb0d96 0x1a5c12d8d9517e2 0x10dc192843481a3 0x1b0407680ef13aa) (w 0x186415a83071ace 0x1eec3ca80d10a1e 0xeb402881990336 0x164c2c281270996)))) (q (q (q (w 0x96c24f841d0dc2 0x17ec416889311b6 0x13cc400812311f2 0x1e52028c881004a) (w 0xeb42098e1d1996 0x18641af850f1486 0x48c47c88dd0c2a 0x2740288c0f11d6)) (q (w 0x154447940d19002 0xeac2c6853d06c6 0x5f44ea8a09145e 0x1b043638231047e) (w 0x21143dd84f709fa 0xb241658d2f0602 0x96c06882b5058a 0x200409188f9013a))) (q (q (w 0xb64440805111d6 0xe5c5fa40d1804a 0x237468f8c010646 0x1ddc36586ba823f) (w 0x24043ef82f30c46 0xd5c06b848d091e 0x134c235818702e2 0x290c209811f0996)) (q (w 0x23e430a86190b8a 0x22040288c0f0246 0x61c08780d181a2 0x43e0918051181e) (w 0x1f7c06a8b7711e5 0x2fe4314848d0946 0x61c18b810f0c22 0x14426f812311ba))))))) (q (q (q (q (q (q (w 0x54a06ac8811002 0xf344b1879501da 0xc1c2af8bf0821f 0x332c3ca809104c6) (w 0x43c56d8a7b0826 0x5f406a84cb075a 0x34415a82cb0f76 0x1444758c0f1102)) (q (w 0x48c47c88dd1002 0x34634786c080a3 0x10cc23383e314d5 0x35cc0b588b9024a) (w 0x359c36080ed1226 0x67c15f85cb142e 0x23fc6ff88dd0f76 0x200404788690302))) (q (q (w 0x2e5c4408e03109e 0x24540b540d580a2 0x47e0958c59021f 0x96406a81990fbe) (w 0x604434884f011e 0x200402888811c06 0x133c271843281ab 0xf8c71f41238202)) (q (w 0x244c6b988b90866 0x285c6b386c101da 0x213c09187bb057e 0x23fc6ff88dd10d2) (w 0x2e5c4408e030302 0x35606a880100a2 0x2754093c4ab02d9 0x67409141539226)))) (q (q (q (w 0x66c2e58e408247 0x244c0b5812b0fbe 0x21a418389f30d82 0x20040be884f013a) (w 0x35409187bb057e 0x2e5c44088dd1bfe 0xc0a0c3c05111fe 0x1f7c4f7812b021e)) (q (w 0x23e41e884d30336 0x5f415f818704b6 0x213c04e81230f76 0x220440080d510d2) (w 0x1446ff8b9711fe 0x9140b5405191ba 0xc0c36089130d62 0x22043ef89ef0256))) (q (q (w 0x356400884f10d2 0x171416c8deb1201 0x18341818c5f0982 0x244c3b286c10e2a) (w 0x61e02888c90cfa 0x1c341f183910645 0x49407688b90866 0x9160b5816d129a)) (q (w 0x65c3dd844f030e 0x14446488dd01aa 0x2004434888102e2 0x23cc6e58900830f) (w 0x292c4db86950c42 0x734095816b0cf6 0x2cd40cb86cd0fbe 0xbfc15c86010f76))))) (q (q (q (q (w 0x81c04e8187057e 0x236c6ff88ff09e6 0x20044348171105a 0x1674287859b0aae) (w 0x2204427825b11f2 0x15c42f08844830f 0x82410788f3191a 0x9ec06e430191ba)) (q (w 0x3b40e882b30866 0x5b40e780c30272 0x1a84326824d02d6 0xc0460986b50d6e) (w 0x224c46d82b505fe 0x94412a880110d2 0x2204427825b11f2 0x74646e824481bb))) (q (q (w 0xb644808b851b79 0x244c360830318be 0x237406e80d503a2 0x96c47c880110d2) (w 0x27406ec881109e 0x14ac29684df11d6 0x166c2ce81870a3e 0x213c400825b11f2)) (q (w 0x27fa0c3c1711102 0x96c44041d18206 0x2d404381a0848b 0x23240c288808603) (w 0xef424d435f80a2 0x24fc0f480070506 0x213c12289fb0e62 0x244c50486c10d76)))) (q (q (q (w 0x20b446d816d0cfe 0xd7c1658a6711f2 0x2e5402888c91102 0x10fc2f885f71002) (w 0x108c464843b0886 0x144539841d181e 0xe242c741e98782 0xef438a87450986)) (q (w 0x9c06180f886bf 0xf060b6824b02d6 0xd7c4898929013a 0x1c043828661062a) (w 0x224c46d810708a2 0x2004440818503d2 0xf362fd80511192 0x163221ac09d1001))) (q (q (w 0xaec0dd822b14ee 0x358436b82b5056e 0x1b043a2835f127e 0x2204416889311b6) (w 0x282a1afc0511192 0x26f43638d63077a 0x18431d83070e56 0x92407780f1021a)) (q (w 0x10d40b6824b02d6 0x1eec1af89131252 0x224c46d85fb079a 0x20044408185105a) (w 0x23fa1afc0511192 0x22040c2835f1cb6 0xd7e02888c91002 0xf040a9837d199d)))))) (q (q (q (q (q (w 0x2754192809d0756 0x1b0421b89131252 0x181c3dd83070202 0x224c46d88ff089e) (w 0x22040c281e9114e 0xdf602888c91002 0x1c1420986410629 0x114430a84330a56)) (q (w 0x41c16581010c32 0x14ac17543bd8bf6 0x54a175c6190c2a 0xc1c360809d075e) (w 0x23741bd82eb056a 0x1444648881030a 0x2741d443c18866 0x10dc19289d5079b))) (q (q (w 0x11460f48801114e 0x24042ef821d1089 0xaec5c186150c92 0xc1c18282b5056e) (w 0xaca24fc82d11b6 0x3812271c6150b72 0x344c2be859f04ca 0x1f7a2afc3ad0c1e)) (q (w 0x236c2be833700ca 0x20040c2882d1126 0x14ac02888c91102 0x922032c8f90c22) (w 0x15a404e83ab0a7a 0x157c03289010516 0x138c1628845043a 0x11444db84b70072)))) (q (q (q (w 0x1b04361892913aa 0x1cfc36a84f3093e 0xc941e086d70db2 0x22040c28433086e) (w 0x18b42fd88c91002 0x23e41be83bd0f76 0x1440f488a706be 0x19646e88db1126)) (q (w 0x61415a809d13e5 0x3b402888c91102 0xdec1758a428783 0x244c360849f0db2) (w 0x236c46e843502da 0x200444081851126 0x1eec31680511192 0x3b41e0861914ce))) (q (q (w 0xdf41de880100ca 0x7a4453835f11f2 0x19646e88db1126 0xd7e1d7846f0985) (w 0x1c921bec3c30155 0x11cc4c243bd8206 0xef608283bc8783 0x5aa21ace050989)) (q (w 0x3bc32344518256 0x20046d989f2893f 0x14446480ed0202 0x374c0b6455f9102) (w 0x113c15f81128ad3 0x299c47c401d803a 0x2e5c607884f048a 0x23e42878e528b0b))))) (q (q (q (q (w 0x1444648a670c32 0x2e5c60782a70b0a 0x61a2c2c8a703d2 0x18b41e68e2d075a) (w 0x20044758dff09fa 0x220412c8795049e 0x164e427824511f2 0x13cc2fc801d03a9)) (q (w 0x95459a86910b26 0x1bbc360824916de 0x19fc48986690d42 0x274676856d0cfa) (w 0x404038806b0f76 0x161420e83bd020a 0x20b446d88691002 0x213c44080511192))) (q (q (w 0x200200ec20901da 0x1444648585830a 0x7600e85939102 0x16741d689310989) (w 0x3b442780511192 0x299a2cfc8010b26 0x99c42285b9858a 0x303c28f859f04ca)) (q (w 0x167e45381e9172e 0x172e67683b71571 0x3b42c9880103d2 0x178602888c9109e) (w 0x23e22f3c1e5048d 0x167e453859f0bc2 0x2324226844900c9 0x20022f0c84f00a2)))) (q (q (q (w 0x11246ef4601972a 0xdfc227844d0c1b 0x183e1d384c50986 0x2e4a306c44f0c19) (w 0x157c320c1110512 0x20b436a82bf17fe 0x19f4334884f1102 0xecc1d7860d0d82)) (q (w 0x1bbc48987150c1e 0x2004076816d0cfe 0x1eec27985930c02 0x23242cf841d0202) (w 0x198646d889300a2 0xad415f8a6711fd 0x198436b840d0222 0xebc47c860d0982))) (q (q (w 0x13cc30783b70766 0x144464889311b6 0x4043dd841d1102 0x1bbc33e86690b3e) (w 0x5b448987150cfe 0x20042c980ed0c02 0x172c17588f88c1b 0x399415a846706de)) (q (w 0x1f7c08889010286 0x11f4206847b1172 0xef442788dd08da 0x19a42cf81010f76) (w 0x11ac3068dff0cfa 0x5b448987150982 0x232440080ed0c02 0x15a2175c59300a2))))))))) (q (q (q (q (q (q (q (q (w 0x2e4c0dd89750442 0xc0a307c2b70576 0x236c307855f0c82 0x1eec4278881105a) (w 0x19f4334859f0202 0x18040b689130d82 0x14a4400859301da 0x1314260838305d6)) (q (w 0x144464889311b6 0x18040b689130e2a 0xbae400859301da 0x17744808d790c45) (w 0x14ac2e2837b0646 0x186430a86490dae 0xad415b860f05fe 0x20b444988db11ba))) (q (q (w 0x18040b6867b136e 0x1124226859301da 0x94412a80511192 0x178412288f91102) (w 0x167c08087bb05d6 0x18346ff884f1002 0x1441d788c88707 0x130c1bf83a68a53)) (q (w 0x1bbc02888c90a52 0x5b448987150cfe 0x20042c980ed0c02 0x15f404082428a53) (w 0x2e0c13d8901108a 0xb6429486090c92 0x23e431683830606 0x93c122825504a2)))) (q (q (q (w 0x18346ff82eb0bc2 0x18040b689130d82 0x167c1de81010f76 0x2324416889311b6) (w 0x3b4427888100a2 0x76400801d0b26 0x4043dd85e10869 0x220412c80511192)) (q (w 0x23c0b689130e2a 0x3b4427801d0f2a 0x10d2121c8010b26 0x232412188a703d2) (w 0x5b4489871500a2 0x743ca8593011e 0x7642780ed1002 0x18401381e51881))) (q (q (w 0x5ac12582490186 0xa0c34189b302da 0xc1c182809d0487 0x2204416889311b6) (w 0x131439086cb109e 0x10a175c0511192 0xc0c1448115068e 0x2cd433280f9056e)) (q (w 0x18c31d800b0ca6 0x5ac0618d330052 0x27467683cd074e 0x2754175825904aa) (w 0x1c5436586830cd6 0x224c46d84c50e42 0x220402888c9105a 0xb6c4344043909e))))) (q (q (q (q (w 0x275c1d540f99102 0x7546bc84fd0982 0x4a4031824d0b16 0x274677864500c2) (w 0x1a0c67680c31366 0x21a208ac6910c92 0x454013824d059e 0xc0c07c8b93166a)) (q (w 0x274416889311b6 0x14446480430766 0x26cc440825104aa 0x3e6427868319da) (w 0x36f208acd790bfd 0x454480859b040e 0x224c46d88dd1bfa 0x4a644080511192))) (q (q (w 0xb040788cef10d1 0x1b5c35783fd0252 0x2e4c59a86490d0a 0x93c416889311b6) (w 0xbfc427825104aa 0xe427141299102 0x14b4521843705d7 0x2ad460783478c32)) (q (w 0xad409482b911fe 0x22043418ced01f2 0x213c70283ad003a 0x232402183af0766) (w 0x166a07cc24f00a2 0x303c47584df01ba 0x14b4295824f156a 0x93c2ce884f013a)))) (q (q (q (w 0x211436b8b7e81bb 0x15ec191852307fa 0x166c103859d0afa 0x23fc6ec89010253) (w 0x1c8426080dd1bfe 0x224c46d88dd01f2 0xeb44278881105a 0x10c1d783b31c0a)) (q (w 0x37612780511192 0x224c46d88dd0251 0x93c4278881105a 0xae42e6851a81f3) (w 0x35e46ba86490e5e 0x23fc27980f91202 0x20b444988db1bfe 0x9542c480511192))) (q (q (w 0x3e6440884f04a2 0x61c120823f02c5 0x2ad4607852d108a 0x9ec515859d049e) (w 0x35e464586490fbe 0x954416889311b6 0x11ac440884f04a2 0x93c02888c90982)) (q (w 0x21145ac83228253 0x166c0c3c57d0af6 0x24042ce852b0a5a 0x25fc26080f90252) (w 0x37436286c90eca 0x38141d688dd024a 0x232402183af0766 0x61a06ec24f00a2)))))) (q (q (q (q (q (w 0x4a6296852b11ba 0x35e43248b83050d 0x236c2ab81291202 0x144464882d1126) (w 0x94412a859b1102 0x23242608881109e 0x3e42ce824f00a2 0x1d9436087150982)) (q (w 0x19ec33e8913136e 0xeb412780dd02d6 0xecc427809d1c0a 0x1444648043075e) (w 0x1cd4586896681bb 0x11b42c588b9041e 0x232432486d9147a 0xa0c30d846b00a2))) (q (q (w 0x213c4408307060a 0x3e646d8893105a 0x21143dd82cd11fd 0x22040f082bb057a) (w 0xd9c23388b88253 0x259c2a1812506c6 0x1cec09480f90442 0x236c18383050486)) (q (w 0x274440882d1126 0x4fa07cc46b109e 0x19bc36c8a3d08da 0x9c030800b0c8e) (w 0x92c12489570186 0x244c4948ced02d6 0x15f447980f90d82 0x20b444988db0ade)))) (q (q (q (w 0x213c04e80511192 0x184323400b8aae 0x92c12480c3004e 0x244c4948ced02d6) (w 0x31dc43440f9813a 0x35e407c86c10253 0x224c46d800b1202 0xecc4278881105a)) (q (w 0x1444648043075e 0x4a4440400b81ba 0xc1416c86371202 0x137a094c46b1102) (w 0x23cc5fb8a411012 0x11b4480855d12ae 0x9c104806107fa 0x1b6451e8d790186))) (q (q (w 0x33b40b5824b0492 0x1b04489892901f2 0x236c235800b0252 0x2741d6882d1126) (w 0x10c1d783b3109e 0x2e06e80511192 0x1c843658243060d 0x37400584c1134e)) (q (w 0x20b444988db013a 0x213c44080511192 0x136458788448017 0x147c2b7857d0b66) (w 0x2c40040439012 0x18618080b88017 0xc419e852b0b39 0xb2c4228ab300c2))))) (q (q (q (q (w 0x10cc01c84e3058a 0x18b400e8051086e 0x9643ca824f1bfe 0x7a44538881109e) (w 0xbac21940318016 0x1eec1658039886e 0x37fc31680310bc2 0x2c0f488a7003a)) (q (w 0x10e02185048063 0x23fc225844700c9 0x14446484330086 0x7a4453801d109e) (w 0x22e423884008087 0x15cc19188f307c6 0x14446488dd0afe 0x452030c01d0866))) (q (q (w 0x211413d86491c92 0x2324416889311b6 0x166a05cc88100a2 0x213c400809d00c2) (w 0x10c12784370666 0x7a44538031003a 0xb1c18940618016 0x22e206ec1d90a46)) (q (w 0xc8c43483e31c6e 0x372c2cd857b11e6 0x200446e80b91202 0x112c128825509e6) (w 0x7421b83330866 0x1eec06e81e9114e 0x232455a88ff089e 0x213c12c879500a2)))) (q (q (q (w 0x2c021824f1102 0x1d1c48040b98062 0x10c12780b900c2 0x352018c00b0062) (w 0x111c03284dd066e 0x30dc47f86070896 0x7402888c9050a 0x213c00581e9114e)) (q (w 0x1bca021c57d038e 0xf3418383050486 0x10dc0a983250d82 0x2204416889311b6) (w 0x2740f488a7003a 0x22e2030c801109e 0x54c1f187151b0e 0x7402888c90866))) (q (q (w 0x2004032c84f013a 0x1e5459481e9114e 0x2c1d6806104b2 0x23740188881109e) (w 0x3562ee8b188173 0x22e45c9835f0dad 0x21141f1871504f6 0x1eec06e843302a6)) (q (w 0x35447f844f0896 0x236c05c89010086 0x144464882d1126 0x2740f488a7003a) (w 0x2ca41fe824f1002 0xeb403082590f2a 0xc4440884f0016 0x5e43ef404391ba))))))) (q (q (q (q (q (q (w 0x1bac42288b9066e 0x177430a8aed058a 0xeb402888c911ba 0x19448040b98c5a) (w 0x2ca40218dff0172 0x9643ca83cf0792 0x27401883ad00c2 0x200400581e9114e)) (q (w 0x2e427888111ba 0xc6404823b1569 0x241a021c5730509 0x3942032c20f18ee) (w 0x19443440b99cb2 0x126c32483110e82 0xa0c0f9822b1b0a 0x282418383050b1e))) (q (q (w 0x1c8438d86cb1366 0x20b446d884d098a 0x91444080511192 0x456427800b11f2) (w 0x3612046c1f30119 0xedc08a41298bce 0x2c47c80511192 0x1444648e5509e6)) (q (w 0x213c00588f91102 0x23241db8060822b 0x2c47c824500a2 0xc12030c115109e) (w 0x45636583070486 0x3bc08880bf02d1 0xd5c5a784e2817f 0xb2c21b84330c32)))) (q (q (q (w 0x45439084c4827f 0x236c40085e1013a 0x914440882d1126 0x23e446483b7109e) (w 0x303c6ff813f0f76 0x14400e800b00c2 0x14446488810b0a 0x7605681668017)) (q (w 0x2c7a028c4a3099d 0x275c1d44061813a 0x54e1db80ad898a 0x13020c3c2f31ac1) (w 0x5ec3d341e1889e 0x8862878a1a83d3 0x177c30a82950c69 0x83c13682d68487))) (q (q (w 0x8ac11182d4848b 0xb1e0be86ce850f 0x128c166c19b099d 0xc06521861085d7) (w 0x261c6a243119632 0xcde66b83f48627 0xe0e40484f1144d 0x12344d284c915f1)) (q (w 0xf26246802a877b 0x2fbc1b181251639 0x49458f43f588c2 0xff62308bef06c6) (w 0x253221ac57d1755 0xe0a223c13d1642 0xe9a1c1cb1901aa 0x11ac37784cb075a))))) (q (q (q (q (w 0xd9c0b585130cfe 0x126e2b78bf48897 0x13262a6838d16ed 0x2fc226ec46b0985) (w 0x109c0b4451384b6 0x261c5b184ce8a37 0x150e23884c08a53 0x57a2aec5230b39)) (q (w 0x244c676455f81ca 0x32c4146457f8d82 0x161627f8610851b 0x96c49f809d1629) (w 0x167e1e184c28b27 0x173604a876f1349 0x133a294c1990a51 0x251443945e194be))) (q (q (w 0x10ec21f86d88bcf 0x8941448a288c03 0x2fc08881ed0036 0x6e0b68113060e) (w 0x1c6a05fc3cb14bd 0x2a605484c50cb2 0x30623080c108c9 0xc0a306c1590995)) (q (w 0x4143a1401b8036 0x3adc439460f8206 0x196671e88048c83 0x179e42d86410bcd) (w 0x198644181770fc1 0x199645b813d10cd 0x91a334cda710e9 0x14fc447424784b6)))) (q (q (q (w 0x2a337c30b061e 0x192c45146918be6 0x18dc118854e8c97 0x1b161f18aa28d6b) (w 0x5aa087c10f0609 0x1b3604783c3113e 0x3582380c0d31385 0x65c66f464b8c96)) (q (w 0x1c261d886d68e0b 0x1c96251819909a1 0x7233ac24f0ce9 0x2741d5401d815e) (w 0x1cc66768024815f 0x1cfe2338a3508d1 0x1d06131891b0ef1 0x19a20efc90b03bd))) (q (q (w 0x36cc3d787f502fa 0xc144c8860a8cd3 0x1d3612d8a5c8e8f 0xb323aec5f50015) (w 0xe7473742cd96c6 0xe4e1c98875118e 0xc123b2c41307f5 0x1fd23bcc87f1426)) (q (w 0x277c05747958a66 0x320c46347bb99da 0x18ac3c7469f8d3e 0x38b2315c87b0ff6) (w 0xea2040c00d0102 0xd9c58e44218842 0x3672406c8c50fbf 0x209e0cd88139ad2)))))) (q (q (q (q (q (w 0x209c18c83210599 0x4b428d8bf2859b 0xe7a28dc9951226 0x26dc312851b0066) (w 0x11e43ae86c10d86 0x129c17985c51632 0x26dc40187ed0ff6 0x17dc36086c30a36)) (q (w 0x1ffa019c4790be2 0x20a2413c6bb14ce 0x362c3a986890d76 0x103c27485c50b9e) (w 0x129c5928625045a 0x19c43b6814f029a 0x17d4413812d0a36 0x7ac15a84790be2))) (q (q (w 0x13a655282f3060a 0x9442e7c40f0e91 0x940a684a7164a 0x4b428d86710eda) (w 0x13a440188df1062 0x7ac23c85f10bea 0x13a655282f3060a 0x2c94312822d0b9d)) (q (w 0x1db40a7814d094e 0x233c096851b0ce2 0x7ac27488210ff6 0x17d41798aa5060a) (w 0x4b623c85f10bee 0x8241b181bf10a9 0x21fa0dfc9d10196 0x6fc43e85591632)))) (q (q (q (w 0x189431185570b8a 0x21520dfc88308f2 0x146c3b681bf05d2 0xcc09687ed10f6) (w 0xce2f885f70eba 0xfac208811702c9 0x136c54e8823082a 0xf646498446822f)) (q (w 0x1172096c3630fda 0x19345b68169084e 0x170c13682d70d6e 0x9442a813d025a) (w 0x37141b187ed0412 0x2c3c43c841d1ade 0x17c444184db1662 0x1d742fb887b08a6))) (q (q (w 0xc940308024825b 0x4f41918525124e 0x8fc08b88550ba6 0x4b42a78c7d0482) (w 0x2cc46b78dc506c6 0x1d7420e84db161e 0x21e42f8888308a6 0x1862fb887b0fda)) (q (w 0x38da08bc471083d 0x21f441d85f50bee 0x1f2c3f6806110aa 0x366401840618066) (w 0xeec1d4412d8392 0x16341a5808c82cb 0x85c2ac874d037f 0x1a4c34d81d50002))))) (q (q (q (q (w 0xbb40f286850d0e 0x24fc6b0856913f6 0x1b0433f8a0904b6 0x1d7a000c16d1226) (w 0x184a0f2c1150e76 0x3602116c2b30b6e 0x9064308acb177a 0x219c1a5c18d0001)) (q (w 0xacc076802514ce 0x202c3f585f710c6 0xfae42f85f110d6 0x1fac2fb834b0049) (w 0x87442f85f11016 0x21ac6c5886701da 0xd2e2fb88630be2 0x16343a7818d0229))) (q (q (w 0x94287841584b6 0x219c2ac834b045a 0x1fac1f585b71b16 0x215c2f8886b1016) (w 0x1d7426d886510be 0x8b610e85f710c6 0x5b400d805d0a81 0x1b2c341866b0e66)) (q (w 0x216426087210e2a 0x217c42b880b08e2 0x359c3c1434b8f4a 0x217415a8025059a) (w 0x353415a85590696 0x114c120822d0596 0x135c3ae84db10ca 0x1f243f585f110d6)))) (q (q (q (w 0x1842fb88630066 0x19ac00d42cd883a 0x1c8409d86cb0d06 0x11c442c84c3189a) (w 0xc409683ad10ba 0x217c42b880b083a 0xb34433401b8f4a 0xad41658d4d0036)) (q (w 0x9043f58061045a 0x17dc43185f110d6 0x8b620e875d08a6 0x6c433818d1351) (w 0x18415a82cb1a9a 0x17c443582410fd6 0x73c20e875d08a6 0x17dc431822d004a))) (q (q (w 0x1fac0c681e48037 0x96c42f88571016 0x1d7426d886509ae 0x79601285f710c6) (w 0x6c0f28a6710cd 0x21ac2fb886300c2 0xc4583401b8be2 0x2b7428f8d7d1596)) (q (w 0x8b6165861883cb 0x202c3f5843d0f4a 0x9442f885710d6 0x17dc43181e510ce) (w 0x1d742f8886b083a 0x202c20a87ea8483 0x3712166c85f10ae 0x10a443280af06c6)))))))) (q (q (q (q (w 0x45400085590de6 0x9412d818d059a 0x143c2938b07043a 0x7944338b310482) (w 0x21ac42b885f0036 0x107443187eb1016 0x1842f885f70eba 0x1114193842a8003)) (q (w 0x3aac23a84770db2 0x87c32486a707ba 0x317c63b8b6f03d6 0x244c4ec86fd0d82) (w 0x3cc54a867b0cfa 0x294a00dc13d0bea 0x317c63b828703d6 0x244c4db86c10c42))) (q (q (w 0x233c41085f10cf6 0x482030c2e10bee 0x247c07682b3005a 0xb2c30a85c500c2) (w 0x252c16a801b0f6a 0x233c4468821083a 0x17dc43d82e1027a 0x1aa4357402d84da)) (q (w 0x7ac13e82c104e6 0x2a5462f8c7701ea 0x1ac432686c1123e 0x17c42fa802d0d6e) (w 0xb62fb887b027a 0xec1d683530db1 0x143c09084d50c8e 0x11ac23a847700be)))) (q (q (w 0xad4755845d045a 0x108c07b84270f6a 0x317c076842901ea 0x1b044a6891f152a) (w 0x1ac44cd864d16da 0x208401682d30d6e 0x230c09e88cf111a 0xb8420e894b022e)) (w 0x16c5f710f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,562999987039322144),(1,4036862325767564787853464871448045751810342926),(3,36271648864107700828045351),(5,1982578),(8,1026919682631073927),(10,1026919682631073931),(11,5132014178744612506526785484234889),(12,1053922586415644778),(13,11419096702784843832099110081950727817113444278297),(14,66498631664601462463430801),(15,139104395567134),(17,1753174),(18,46),(21,133605495619799),(22,569500779716155405446779502623),(23,85771571175457),(24,1121528813870252205),(25,562999987039109149),(27,940939013525403965817992208413),(28,9187514494831501312150),(30,82209907429036953385967623),(33,9187564045425672847533),(34,1188999232510689289),(36,13355929156955450859567),(37,7416311777694326096007),(40,139103321718941),(43,76171477229674284435521568),(45,11142306355109513519118),(50,495504297567688632768814535452146192965664),(61,1035949424961577160),(64,435807186068978857755702050955),(66,10470228001),(70,297137347494716231541116469282),(74,123709823328401),(76,1139544311153205436),(79,73148535509391543813988509),(80,9335146994218279608473),(83,10551947470166701637663),(84,240186966941090537341242687500),(86,3579064711052024610830),(87,1504242962169978911),(92,36574175444396339576037408),(94,309514329630138465305336471574),(95,8892357587952935330001),(96,990912328638890130),(99,710651029405472784137509625887),(101,1094504467595583690),(102,1080949679992578107),(103,8117414157133615882380),(104,176476985540622),(106,1139547611097522389),(107,1089990971021230278),(110,8892371071810292359313),(112,9187559539076595622088),(113,1085492869623152852),(117,64078972100324597892792456),(124,1022662087549966119252370128927),(132,16644882661),(133,1072082975572320985181528924174),(135,19647258394216945615585294),(138,71946493676246668789299004826024402958),(139,37782510941182860168790047),(140,55617266144289887205113992),(143,160950038533970314825782403086),(145,8523422706478341103761),(147,100955858443749600448995342),(148,50180425894265383641185104880162127906),(150,9187573055923462873261),(151,8892357587952934846621),(152,1121528814205796553),(153,136355549855856),(155,122407096840658888262115334),(159,9187559539076192477334),(163,14631010459),(164,579403089887133711505771716622),(168,1139547611030405333),(169,4169401058205423108110),(171,7932820613957418115208),(172,8486529218331325161672),(178,1504264402646474766),(183,9187577560622601748679),(185,1134992876326101023),(188,3579078221848289452046),(193,123155772473377),(195,96718677764131256539545629),(198,3892699151),(201,76473745663681218024734920),(202,15033565217),(209,626470506366937860168507170961),(212,2312459644815663473041492838440974),(213,13392899209596144156732),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(219,155186539809360769894013406616960666820642),(221,14905419600110310195234),(222,92918531571846),(223,500915584819737903047902408737638804979746),(224,74962367019223544285446278),(230,194621209362531),(232,14430150803),(234,1324114368224616454),(237,133605831172243),(239,1360219038525284394),(240,12987052816778924392473),(241,1360215733547810830),(243,1139544312226996437),(244,684582329947250705),(247,9335174031211086225629),(248,1139543212648267957),(251,9298212975316300472413),(255,127008761061545),(257,16712106153),(259,1085494517279621265),(265,1139539913509396685),(266,2150183021712667094620374800023562),(267,10994736881380184383498),(269,11544125578),(272,623997044361407790160702210153),(275,212523165492200682788326650029407069528578917757329434),(278,16712007833),(281,14430027943),(284,136904701452441),(286,623988277693590458920372224148),(289,139104932823221),(290,11585361481450729627674),(291,11142342363015744405542),(316,133052988022930),(319,136354878717985),(322,1121528814205984944),(323,1414190210337841178),(325,517249969341432039186687935647780430217282),(326,579423646274939397453792927758),(328,15705358563),(329,1103507265045233832),(335,963137300016940955029874106391),(342,15033663521),(355,10551929459066727030809),(373,139103321694353),(384,1121530463070642386),(392,1121530463808839890),(393,1139543212178546848),(394,14794739153262386675778),(397,72846451650959024357851345),(399,11621863147636018077725),(408,12027736550504451858438),(411,8929260079450714431688),(419,9187564042675820101782),(424,123159598211216),(431,1585320401255899168),(432,7674750867052342616200),(437,12175328519691929477130),(442,1445790178949693500),(446,673473537104535523494402834440),(448,1360113478899417105),(449,9335174030111239102689),(451,1585388572453380128),(455,1288047087694561297),(457,61149599567608199656656304343408771119),(462,9298240005718076661856),(463,1080992561818869790),(465,1445705512124678175),(466,1504261105521393734),(478,626470808782878218963889397921),(480,29319808793399880902377501),(484,1139544311488815319),(486,1504246260704862239),(495,626472924366164552817562976456),(496,94909384761408148256284698),(499,132506252443793),(506,42041460300847410784164055023687557134),(508,73148646153823890047664332),(510,42041460300847410784164049526129418254),(511,7583834161),(512,7932775550469259616270),(513,1139543212648112304),(516,4612122915974116933661),(527,29319845736439718850330655),(528,1504251209648308238),(536,968389382095683719),(538,1139543211641249949),(547,27506087995559712257204238),(549,68006025366399825278615566),(552,10551803340134145040398),(578,2028478672963555933725056765018140),(579,2515266406971510306941989988876316),(589,76473450479740094089068732),(590,1117015860943790113),(591,1012654900665982928595003195398),(592,11142342363016482644010),(597,1504320478410629134),(598,128657490796574),(599,12987016787981636993041),(600,15032860705),(604,127558852821063),(605,53199119357155448965939336),(606,1117024664621293736),(607,76473745663674068514472104),(611,64987437370481044064665735),(612,1062978719844090065),(620,16242262243),(622,1585388571379499040),(623,16242229475),(624,1090000867430719627),(625,1121512318041374870),(627,34458333921665899053711391),(641,8523418197380820164758),(642,9298280542513911357651),(649,34155991687204313848209440),(650,133605361377427),(651,11142315338119512449055),(652,827035228702344553834146553870),(654,13282196222757367775272),(660,1085492869622636697),(663,1085466478122246202),(664,66496823744058005491163275),(665,1135026959375114270),(666,74962293209726508034818248),(667,1117024664621220008),(669,76171514204273410609610896),(673,12987070831177367224352),(676,815239504021627030),(681,76473487328188397346496713),(686,1085494517749383337),(687,66496823744058005826723980),(688,138555109982332),(692,14508844018487257410486286),(693,307042076882487431396084695084),(694,14206428078128464511811598),(703,1445681321056919574),(704,126458870571104),(705,15101296721),(706,1121530463137849543),(707,1135039063399170220),(709,2515266397298923014271456770277404),(713,34154552733070276901994527),(719,12987016787981905428497),(721,136904768807138),(722,4612203982417885093917),(729,139104932921525),(732,136905372786869),(736,1094498968560877749),(739,277331515939561726010775109666),(741,34155733468806181718056982),(742,1139536065151049873),(746,1121529914053157045),(752,1026944424797077664),(753,9335156008563756302517),(754,9150688575525389566132),(755,1441271737995706424),(756,1135043461982617785),(757,9298276039463032750258),(764,1751966233396035670),(766,66497856824778177679360139),(767,37783396411922745173442592),(768,123314123386405015691821122),(772,123314123386405014953541657),(773,14020088509750865256508),(774,8486529218330922451144),(775,1080982118203474032),(789,8486150848331855028246),(790,16712081577),(791,32342123342433154566053902),(793,16712007737),(796,684613670324084766),(797,14351864145614343323654),(798,109412398870107955571154991),(799,14499438098204019736582),(800,119857237147681),(801,14315123789751604543522),(802,14942159955973048975366),(804,15089887040847405711394),(805,34156139337718097458356256),(806,3514655),(807,3547451),(808,1558361475654434842),(812,76171182126839188632756254),(813,1139544862318485692),(814,3547409),(815,3407841001077535926276414782881841),(816,1116978477548183583),(817,14462634676551925514246),(818,1080983764852793371),(820,15033630753),(822,121510465020054),(823,199027308986435),(825,3416349),(826,9335137998015349202993),(827,10588994084000791658528),(828,3023135),(832,12148105354),(833,3547423),(835,14647165183078376472610),(837,14499591248083033849922),(838,1801505829297111126),(839,227054520418318),(840,1982567),(842,13355929156955920621615),(843,3350823),(844,3219755),(846,1121528813870096557),(847,131956428898385),(848,3481903),(850,34155991687194967395319822),(851,34458075442046894512341010),(853,309512515282083774287235506190),(854,4427745561524495081490),(856,3383611),(857,2744635),(858,9335115480016877224109),(860,1711498158918041660),(861,1441214007528095776),(862,3350845),(863,80273610948675),(866,8634067138825045057740),(869,3547457),(870,2292179709579346624818027962777617),(871,10551929449170115747865),(872,1765477032278147158),(873,14647165200672710262850),(874,1819520227806593110),(875,14942313105852063088706),(877,3187015),(878,130306826453197),(879,15053002578592818323462),(880,1837534626316075094),(881,3187019),(882,3219787),(883,3318091),(885,76473745632148873740386504),(887,3481935),(888,3514703),(890,1080983763846643793),(891,708172432674942803185632542751),(892,1139544311555875029),(893,1044962121573015718),(896,120960977133715),(897,2434136767347830231678982132613144),(898,7416298266895443984529),(899,34156139337730741036646417),(900,122407908650548009959489602),(902,8412701696994047139994),(904,76473745663678469782593736),(905,80273610948638),(908,12684976266),(910,100955857867288848145571854),(911,3219811),(913,1035908187906162790),(914,1139534414742790297),(916,1026919682631098536),(920,157232310509590),(921,3383659),(922,32644945066125572801159182),(923,3481963),(927,76170591763467142023053466),(928,34154552751076428336021521),(929,1080944184179867760),(931,309520072249192106574746091552),(933,810742502202245148),(934,111225787599529898595065903),(936,9187523510829668032710),(938,297140974714950986839901093940),(939,19940793260981850140194676532354359330),(940,1116972981198831736),(941,26296350451642499535708185),(943,13356005721448725102683),(944,127008761372807),(945,11585118278274758623261),(946,1103514964244193426),(947,127008023134343),(948,11585118260681968443421),(949,1026919683100868776),(951,123708548259985),(952,1558304301049856026),(953,86446461225628507155324960),(956,96723363809133163582980128),(960,123616834470152191827386402),(963,136353804320784),(970,1135030266030170142),(976,684627416971264024),(981,212945635287595744712930181126),(989,2730433400723600564246),(994,11806208973589243494429),(995,34458075464564892649193490),(999,126458199769116),(1007,32342123342418310018056206),(1011,1562766664964194318),(1012,14430052487),(1027,16309215379),(1028,1121528814205984976),(1030,4746638473409668068044891396194318),(1032,80273610948672),(1033,1121520016501768337),(1034,1139544860908748956),(1035,1117010367413059752),(1037,981883686357368922),(1039,1008886590141939808),(1041,9003105606939157643476),(1042,9150620974240502358075),(1045,120960977158219),(1049,1878069771875614780),(1051,1135006073687965820),(1052,1121529913046376658),(1055,136128068075627420567365118791552516448262),(1056,1121529914053189863),(1057,9187573052624927908041),(1059,1085495067505270953),(1060,1026942225236975816),(1062,34155991763778153507848224),(1064,1139544310817661106),(1065,4169450606599229603872),(1100,136354073329754),(1102,2398346971401226027025),(1104,86446682568575984750870560),(1105,13577312604388260847663),(1108,131947905556544),(1109,138553901891708),(1130,8892312527214696603738),(1136,136355147202666),(1154,133605361377478),(1156,5050916748228279694518374927663136),(1157,131951059410991),(1158,1504264404458881094),(1160,123159932780577),(1161,3383583),(1162,2629919),(1163,1117019160418656353),(1166,9150666047626010296409),(1167,10551947470165694996502),(1168,127558852591751),(1169,1292568830941724704),(1170,1008859099196284955),(1171,1094503917638443206),(1172,3383599),(1173,12986944725439260139551),(1174,1035947767907999771),(1175,34156139337732941200875552),(1176,1589796509132775446),(1177,1058466873409249419),(1178,623996742166823858302160109778),(1179,1139544862318485724),(1181,2515288693821595256373964144181282),(1182,309519165923712734181814820878),(1183,11806425149669892284448),(1184,2482463),(1187,118210788794503),(1188,15436791929),(1189,16644882646),(1190,10551947470165694996494),(1191,86441775180659589822799886),(1192,109416679050661412314103857),(1193,990912328101912715),(1194,1360149213027319846),(1195,11142315338119512449038),(1196,119857236893723),(1197,111230510447942460804562992),(1199,1085496717511073962),(1200,118211795427475),(1202,126457864577158),(1203,14508844018487257410519054),(1205,19647258443765338347929626),(1207,309514328670813196232205615135),(1208,995363693812990016),(1209,1139543212648366288),(1210,19647258394216945615552526),(1212,136905574195401),(1213,12765709907790813421594),(1214,1094495670428213395),(1215,3514721),(1216,2892097),(1217,1445708812874547232),(1218,29319845686888028321480733),(1219,132506252288160),(1220,2951812344557387202574),(1221,166581380890638),(1222,3121439),(1223,1292586425543950368),(1225,9335169527061703000269),(1226,3383643),(1229,3416379),(1230,2580767),(1231,707150362641645626),(1233,1134987379708313724),(1234,1139536065151606984),(1235,29319845722916825407553568),(1239,138555109851260),(1240,68917073721255861844885649),(1241,3547439),(1242,1139536064883155144),(1243,3416445),(1245,136354475982944),(1246,14315123807345938333762),(1247,16644751418),(1248,16644751390),(1250,139104933011640),(1252,14698602643),(1253,16644980800),(1254,16242098240),(1255,1139547611231699122),(1256,1094504467595583658),(1257,19647258394225192422604814),(1258,3383631),(1260,3416411),(1261,1139547611097473208),(1262,139104933011688),(1264,2951794321361710825489),(1265,9298140877039728304144),(1267,127558852591785),(1268,16644874454),(1269,1134992872366907451),(1270,1035913683047817277),(1272,136905574113449),(1273,19647110820264355939139598),(1274,74957828291418468139728920),(1275,8892393620597372199057),(1276,16644882496),(1280,132505111175335),(1282,126454307012635),(1283,15369437304),(1284,3481969),(1286,34156139261156903793066016),(1287,27808651491857247890653210),(1288,1135030266030686301),(1289,9298239962829606625341),(1290,94905289007684416478355482),(1291,11806208971939372072977),(1292,131955691233424),(1294,1026942225773822109),(1295,101716705247376),(1296,37783211921949166198521888),(1299,1085492869623087313),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1304,11585037196439035723823),(1307,136355146301483),(1309,129207784136843),(1310,123314123386407213708361757),(1311,129207784038539),(1312,1139543212648317098),(1313,128108541436114),(1314,32644945066126123295170586),(1315,139104060407989),(1316,37782879876034095910985742),(1317,3416427),(1318,1139544311152943261),(1319,10588994084000590200861),(1320,9298172442926029996188),(1322,131951059542065),(1323,1121528812594897041),(1324,14020088508102268911676),(1325,1094495120404332698),(1326,13577366650333239574576),(1327,1026944424931451080),(1328,702630265642000443),(1329,120410617782426),(1331,136905372786872),(1332,103915929870492),(1333,68917073743777162006716566),(1335,58828167438379),(1336,517249969260297448407461202620828797698114),(1338,8412701700842472407194),(1339,16711614569),(1340,16710967353),(1342,71635164107590728847581198),(1343,1135044011537268948),(1344,15101173920),(1345,72845455256526777952116878),(1346,76472675437228434505547921),(1348,133605361377430),(1349,1139539913039519898),(1350,133605831188693),(1351,1094498968963555482),(1352,6493974569610130817105),(1353,66498483964537087903039633),(1354,10551929440923711389721),(1356,183631797157902),(1357,127007620407462),(1358,1099011915513651410),(1359,1292566082363932698),(1360,11585118263981107462170),(1361,1053963273782313164),(1362,11806479192865420607517),(1363,131956496572573),(1365,73752592532275843088703636),(1366,139104530219189),(1367,13356005721448725102666),(1368,109412682498185),(1370,1121528813870252208),(1373,29319698112917294823981070),(1374,10551803340134145040406),(1376,68916704768357243251392650),(1378,12765709902292852490266),(1380,309514329630138468605683433504),(1381,16712097973),(1382,139104932765880),(1383,1585329197751697440),(1384,5050916748228279694518374927654944),(1385,3579064711052293357600),(1386,4787193425973211725245748555784332),(1387,29319698112917294823981078),(1388,1657386792527921249),(1389,126458267320520),(1390,132506655146153),(1391,1585333595798052896),(1392,9298244509318241714380),(1393,1094503917571096746),(1394,14020088505352482938909),(1396,109412398870107956040917039),(1397,309517654397557380915957006361),(1400,11584848044704326213661),(1401,309517654212968340240143351840),(1402,309519165923712737481087778833),(1405,16712007849),(1407,14430126215),(1408,133605831123122),(1409,66196547657538609962229900),(1411,98967590600762),(1413,15906644173),(1415,136904701657257),(1419,123615100291544634567647238),(1420,136905574195431),(1421,1418702609883824188),(1422,2951812335760220307470),(1423,2730433392477196206094),(1425,11806479223652350337056),(1426,114859759342597481028821024),(1428,1085492868750647441),(1429,1139547611231781084),(1430,37783212016548400826384464),(1431,1099011915513651385),(1432,136905506963637),(1435,8966176093294126874824),(1437,123709823754443),(1438,75264598469620858676224200),(1442,16980582581),(1443,94904624852840169098043423),(1444,37781330205425513064038426),(1446,1058469622188753101),(1450,136905506832565),(1453,76473524289237686672859340),(1454,9298276039463033012434),(1455,4237577169922119083631047376055497164277121058),(1456,309519165813032273038830600224),(1457,1026944424931295389),(1458,1508759207657734176),(1459,3579082725450802528270),(1460,761196308224721041),(1461,1026944424058880157),(1463,11806208973589042167833),(1465,616531922665432936812076728352),(1466,1135044011537342665),(1467,1062978719844090060),(1469,8296213655892576140887563882840074),(1470,1085496717980950733),(1472,1139547606466494494),(1473,123617277192009961460531234),(1476,1089990971021205705),(1477,4612172457219889520669),(1478,1121529914053157077),(1479,1080943079298834479),(1481,122105197422654854925770786),(1482,253967),(1483,16644980950),(1485,100957481266341228285886534),(1487,127000640020519),(1488,1657386792527601681),(1489,2951812335760220307473),(1494,8966104026352293486731),(1497,1630361895557619754),(1498,1094498419207758029),(1501,1139539913106366621),(1502,16711999657),(1503,8670987648019666911370),(1505,6125867102185684126416274194628622),(1506,9298240006267967611082),(1507,4612208486017445355549),(1509,34155733468821026131673119),(1510,1292568831210225696),(1511,70427603630808318149271692),(1512,139102986313901),(1513,76171292834334579537576138),(1514,1139547611097038878),(1515,940931153109499728499986358304),(1517,277331515939597768003812868140),(1518,1139514620849135674),(1520,9298240006262598221958),(1522,9298244509318174744777),(1523,1878069771875745852),(1524,13577366650333239771216),(1525,73148498570861897797746822),(1527,9335079442422691332250),(1531,9335169527061367455956),(1532,9298280542513307353309),(1534,1062978719844114637),(1535,11806461196059701379097),(1537,7383693401798483610300883088785451),(1538,101167016362023),(1539,1008921229120831632),(1540,8966203116541158547657),(1542,1139536064882999453),(1543,16242229462),(1545,6368958896100940945220405467365416),(1546,98416425255046),(1547,1058470172011749515),(1548,1094498968963571890),(1549,14020088509751939129436),(1550,1089998118048161993),(1552,1085494518957547718),(1553,1085494518957662409),(1554,1035949424760234184),(1555,1121523315976626377),(1556,14430027929),(1557,127008023060633),(1558,1022604971449958754996294475818),(1559,127008023060630),(1560,1085491219280551951),(1561,133605092925619),(1562,132506990485703),(1564,133605831139475),(1565,133605092925590),(1566,1085494518219423945),(1567,127008761258150),(1569,1135043461982617789),(1570,8966180598543021744346),(1571,127008022642823),(1573,9335137998014275797193),(1574,29319845686869884500394006),(1577,16644882462),(1578,1080962878159519856),(1579,539769061058762446553242501160),(1581,129207784521866),(1582,15503908999),(1583,11806479192865622130720),(1584,73450766964291902170104012),(1586,76171514204273961842016477),(1587,10470252679),(1588,128658296430698),(1589,133605831139541),(1590,128107534688406),(1591,1657454970637525040),(1592,1139539913106604205),(1593,96718677547955175890878481),(1594,76473524235186243397812378),(1595,11806479192865622065184),(1596,136905372786914),(1597,1121528813870399654),(1598,129207784546474),(1599,9664061455),(1600,1657386792259026961),(1602,594245071879327059109264850984),(1603,37783211921949165929889821),(1604,131951865233435),(1605,12987070831177165439005),(1606,1085496717980573866),(1607,131956832125040),(1608,1504264404458881038),(1609,4295352335),(1611,68009493840745369252798522),(1613,98967590600734),(1614,98967590600768),(1615,14362140702),(1616,1040455773099180166),(1617,1094503917571063974),(1618,1094503917638443174),(1619,995415378779332754),(1620,1585329197751664672),(1621,117660160565278),(1623,8892375604000980631728),(1626,1139543212648366256),(1627,981870487184056384),(1628,1504261105521393678),(1629,133605092409491),(1630,9298172442926768193692),(1631,1139547611231781052),(1635,129208119345182),(1637,1026944424327389329),(1638,15771574302),(1640,1085496716369961130),(1641,990912328102027403),(1642,1121514518809747640),(1644,1094498969366208720),(1645,13577348635934797389872),(1646,1085466478122246174),(1649,896308694488260742),(1650,129758144315435),(1651,16242098206),(1652,123709756276893),(1653,129206643695786),(1654,1288055334098952214),(1655,117570471193471488694116358),(1656,1134986279256858705),(1657,1288079525166710815),(1658,16175112368),(1659,9150666051479267508390),(1660,1139544312159985845),(1662,129758144512172),(1664,1053963273782313099),(1665,1116991675178483832),(1666,9150625510281159196792),(1670,9335169527061702738093),(1671,124806650757288),(1672,1026919682631073959),(1673,1135041812513841332),(1676,1099011914909573335),(1677,133605361377415),(1678,1012654900665982928595003260938),(1679,136903225057464),(1680,118207633670168),(1681,1080943078694838302),(1682,1040455773099204742),(1683,133606165790750),(1684,127001244287006),(1685,136904432885932),(1686,1094495120404078731),(1688,810742502202212376),(1690,1053941280395296874),(1691,279805582075924179012030816273),(1692,1026919682966642856),(1693,981870484633411611),(1694,86446239585456102966550542),(1696,1139547611231748280),(1697,1008926170479853643),(1699,1008927826593251472),(1700,1008905284121591904),(1703,225322920576877649162462814222),(1704,1035926881885814886),(1705,1049464069583937707),(1706,1094502817254269129),(1707,1094495120404390089),(1708,1094502817254269082),(1709,34155733486820580227538966),(1710,968389380619190406),(1711,123151745146895),(1712,11806425149670160719904),(1713,1621361843598065703),(1715,2398328957001978265617),(1716,2040037),(1720,6936696433977169379421),(1722,122408351372412926619615298),(1723,309519165923789298674753200160),(1724,123315045737123898500644930),(1725,1504255606821888014),(1726,1044962122311319761),(1727,91284746525813397331984424),(1729,94909975115782900746747951),(1732,2069018727022511956627962493747206),(1734,127008760971369),(1735,1080992560945946667),(1736,1026944420837302417),(1737,5111761502066551399430055597834254),(1738,1657386792259166225),(1739,8966135553199758000274),(1741,18136064199188363872485390),(1742,1026944424326987921),(1743,10551974491763392094230),(1744,7859263322892843270280),(1746,76473450448211049077776560),(1748,139102986346675),(1749,1026944420635943057),(1750,1139547611231649980),(1752,1121528814205984849),(1754,126458467917914),(1757,1116976276310319127),(1759,1116976276981882938),(1760,1085497268072161446),(1761,1360184397399375886),(1763,9298275989428407902297),(1764,9335151504965135564988),(1765,1139543212648169648),(1766,9298275991627162722397),(1767,1085491220019675281),(1768,9298239962829606887517),(1771,9298122867041077305433),(1774,106394622792095407274688544),(1776,126458468679770),(1777,136905506857144),(1779,136353804419100),(1782,136355549724784),(1784,1139543212648317100),(1785,1135026961186545691),(1786,1085481873164558512),(1788,16644882490),(1789,124808999395466),(1791,16644980966),(1792,136349106462736),(1795,86447051521447660141928462),(1796,1135035757279698987),(1797,136355548913776),(1798,131956831314032),(1800,14430126151),(1802,981870484566302747),(1803,74961481197161656525832312),(1804,1504258905759604750),(1805,13614161041142954975246),(1806,34155991790795351010713614),(1808,14362239006),(1810,8855139796093801996316),(1812,136354878668890),(1814,435805674616520401644369838214),(1815,1067478468093370536),(1817,4612194984013112664081),(1819,282282671486287045049010356255),(1821,1094495670428688586),(1831,138553901154425),(1835,1139543212648317117),(1838,79171347423290),(1840,911220587444230069240163860512),(1841,16175112400),(1842,1139531116342124698),(1843,126450683093025),(1844,12766200861172085293082),(1845,657601420891791393),(1846,94909827478717237681414170),(1848,1116958685869383729),(1849,127558852731078),(1850,37783396411922745173434400),(1851,3948017612971300880415),(1852,1134992874514653248),(1853,132506655056073),(1854,11806713413031996907552),(1855,103916265373852),(1856,133605830647955),(1857,990912328639283339),(1860,37783101309038718284464145),(1861,15101198369),(1862,1094503367077224661),(1865,1094501167718375624),(1867,118211594559689),(1868,1080980472493310064),(1869,73450877644759643230740680),(1870,9335137998015014060236),(1877,12765561280206010277919),(1881,128657893703713),(1884,7181131819),(1888,37782879880570133010530333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266c16a801b05a5 0x6643da8a950cf6 0xcc17087cf005a 0x4f408b88c310f6) (w 0x1fec4468821083a 0x378447785f7119e 0x16a4305401b8bee 0x27644db82d31d56)) (q (w 0x253409e867b1336 0x17c4441402d88e2 0xee24a89928067 0x17e18c85dd1b91) (w 0x18618c83e317dd 0xc8a07ac3c70d89 0x13bc71741e58fd2 0x9ce04887968483))) (q (q (w 0x30641f685030521 0xb3673282ac8583 0x1f2c3f681750f09 0x17442dd4175805e) (w 0xd2e18e8b5a864f 0x17a06ec26701b9 0x11e4760405f8642 0x2060e1808086a7)) (q (w 0x14d2030c32100c1 0x35a45fc43dd9cc6 0x105618c8b3c87d7 0x852213c3191849) (w 0x5dc08f4215834e 0x10f62bd8636823f 0x192222c3bb1c39 0x97436640658446)))) (q (q (q (w 0xfd64da83f488eb 0x105223bc5fb122d 0x24c22243218642 0x4fe080813e882b) (w 0x43a001c13d0005 0x259a087c08f04b2 0x2744ba4445813a 0x129e2da842e892b)) (q (w 0x13a62918a010a15 0x13be228812b153d 0x140e22e85b11765 0x1eb228dc7350fd5) (w 0x4946b8453581e6 0x2e8a2a7c45d08ae 0x16a64568d43027a 0x120c233899f0f91))) (q (q (w 0x1fea2d8c45308d6 0x3cc31545b7993e 0x16a43c545cf8f6a 0x17dc00d88628b53) (w 0x184e15185be8c17 0x110c6eb84710f59 0x110e20e84c50986 0x5220b7c5d302dd)) (q (w 0x5264398875196e 0x7863fa81e11005 0x253a323c7e708b1 0x1652063c2e1018e) (w 0x15c4264859b1aa6 0x1a40b3459598fa 0x5820a3c14b028e 0x38dc4364167847a))))) (q (q (q (q (w 0x8f640288f7117a 0x19ae3d282bf10d5 0x34f233ec13d0ee1 0x5aa342cd3b153e) (w 0x52a344cd3d1c2a 0x1bc0a5469b9476 0x23142d4885c8d53 0xafc3d745a98fea)) (q (w 0x2cac11f876a8d5f 0xab2362c9cf1b5a 0x220a366c17102c6 0x165474e46d9893a) (w 0x29c33c88a28dfb 0x1fd440688ac8cf3 0x2ca41aa83d48e6b 0x1d262cb859d0af6))) (q (q (w 0x1d4e3fa8593118d 0x1d7663f890b12cd 0x2caa3b8c20f1765 0x349a3f3cdad047e) (w 0x1dc63f987eb0ee2 0x3c40b5883f0229 0xbb43418ced013a 0x11c42a185ff0e42)) (q (w 0x215c42f87a51b7e 0xbb62fd885b1016 0x1ffa3f4c20912cd 0x3ec06f480d813a) (w 0x209e22787a681bf 0x27ac3e482f310d9 0x51e0a38160905b 0x1552417c2e115e5)))) (q (q (q (w 0x2ac241fc54d0482 0x211605b80b5032e 0x2eb238cc7190aa1 0x26c0b6484b86e6) (w 0x21661db8866909f 0x170a430c27d0c91 0x119460a80d30366 0xfb457f83730866)) (q (w 0x2cc441f48699c76 0x13141d98d789103 0x2410a48938982 0xafc40140098d4e) (w 0xd2411342158f3a 0x303421e8322844f 0x5c464387ec887b 0x184426982b50b8a))) (q (q (w 0x31843e08c530c32 0x123c4028d571aaa 0x123452f848b0912 0x1a9e23587f90056) (w 0x1fb43e080851549 0x1c9c38483a49137 0x115c0e6842507b6 0x123c3f983670ebe)) (q (w 0x27544ca87331136 0x306c3bb876d0d96 0x184440282b50b8a 0x8e429289dd0c32) (w 0x16843fb87ef067e 0xf6e69385f708d6 0xd9c2ac8b8b0fd5 0x2d8c3f988050f82)))))) (q (q (q (q (q (w 0xf6c3fc8a5f134a 0x1fc42db89c11a4e 0x326a1edc7ff0d4e 0x175428f812d15f6) (w 0x1404271412d87b6 0x40416584370866 0x26dc01b87ea884b 0x1b0436186b1132a)) (q (w 0x339c21280850d76 0x200463287ff07d6 0xbcc52f87f3025a 0x20145b187c10fda) (w 0x200a096c7f9134a 0xac4e045018bda 0x297c09685011002 0xb2c30a412d8ff2))) (q (q (w 0x4b40ac85b68d4f 0xa5c08d412d8ff2 0x21e44d242978242 0x128c3eb89a48e13) (w 0x200669d8e148fe3 0x80a44dc5251349 0xc941e642038ba2 0x1cc1d0489f8a16)) (q (w 0x1d060c08740914f 0x242c3c981810229 0x21fc41488d71122 0x22e656e894a9163) (w 0x23063ff81770fb9 0x1302464c25b0b1d 0xc1418184c3044e 0x244c33986c10e2a)))) (q (q (q (w 0xaa113c2df0cf6 0x16845ba48d994b6 0x237675c835291b7 0x2ad235ac5770d69) (w 0x21d2472c285072e 0x1fd412e808f023e 0x23f2475c8c70fa6 0x244c1e187151916)) (q (w 0x23c09584511576 0x201420487ec91e7 0x102605288f31a46 0x92c0b6829f0ca9) (w 0x26cc341805900fa 0x15942b180a91576 0x974383808f0e42 0x1f8c3e687c3095e))) (q (q (w 0x10243ee8e250f82 0x166052818311d6 0x101c1df834917b5 0x188c261820b1122) (w 0x285416a859f15ca 0x266c09582e90906 0x244c38a867b136e 0x15aa03ec08f08a2)) (q (w 0x255c143847d069e 0x97423a859f0b22 0x1f444b88fd0786 0x266c50486a10e2a) (w 0x114433d867f1226 0x1fb203ec08f0256 0x1ffc24183c3130a 0x29403e8d23100a))))) (q (q (q (q (w 0x9c677865280fb 0x5b40b5837d008a 0x1a0c32e810b0496 0x116047825d1366) (w 0x1cbc6b189d30f95 0x180c1a7861d1aea 0x1d3c2cf85910b1e 0x97404780450e42)) (q (w 0x1f8c3e687d50f86 0x1f43ee8e250f82 0x2940c188eb00b2 0x21d408f885c808b) (w 0x12fa02cc7d30fea 0x27141018d69052a 0x39c4441407d9b5a 0x27446378ca48153))) (q (q (w 0x259c3a78209146e 0x252c012809d022a 0x220c44a88df172e 0x42e01185f11062) (w 0x12720c1c4db1d01 0x2a40858171099e 0x2704441812511f6 0x27a461f8145143a)) (q (w 0x28ec3ac81dd0d36 0x252c5cb818309b6 0x2bc35982d68153 0x32341b180250412) (w 0x1704136876b107e 0x2df419183e91602 0x270434d80a91172 0x30fc2868325137e)))) (q (q (q (w 0x28ec0c1875903ba 0x27a45cb894b09b6 0x60408740a9824a 0xf946ae8b008217) (w 0x26625280988407 0x36b214fcb7d0b29 0xba655687e705f6 0x21ea1a4cb1b05a9)) (q (w 0xefe438837d8bee 0x1f21e1c76f14bd 0x2ff474e407d8fce 0x38466544098ade) (w 0x62c3da878f0ede 0x3862c488d10312 0x5aa0c4c09d0ff5 0x1b0448987fb140a))) (q (q (w 0x23bc2698171030e 0x18420c4c1890fb2 0x3841ad818706ea 0x23bc179846b0312) (w 0x297c24787d9091a 0x155c09840e191a2 0xc0c36189b70c4e 0x186430882b50b8a)) (q (w 0x2fc4c3852b02e2 0x1f6417980e111d2 0x12342478a5f11de 0x155205fc46b11a2) (w 0x1ffa070c54d14fa 0x61e43f87930302 0x21e43c2852903d1 0x1dec3c685288313))))))) (q (q (q (q (q (q (w 0x6260c4817d0302 0x4520c5c13d08b9 0x200a047c259011e 0x247a0f4c7bd02fa) (w 0x8a179cc5f122a 0xb0c08c43758c16 0xb0e28d87fc8233 0x1f5a23ac25b1099)) (q (w 0x4b443c849d82ee 0x1dbc26984cf1362 0xab4042817502e2 0x21e424e87f8894b) (w 0x21408084a4893b 0x12fe3b785e0895f 0x105c353841d1bcd 0x17340b88095197a))) (q (q (w 0xab40178085093a 0x146e2f687e0805f 0x1a7a2aac98118bd 0x308a2b1c3ad0996) (w 0x2b841918355094e 0x2c644ee83231086 0x147c67a88e5171a 0x34446878c7a894f)) (q (w 0x10cc30986148acb 0x18622cac3e50ba6 0x3a4a296c52d108e 0x3a4a2cfca270796) (w 0x3a5c56d45c18632 0x180e57a877a8bc3 0x1d0c00c8d771021 0x23743be40199346)))) (q (q (q (w 0x1614217460b8f12 0xc8c0b7842e8b0b 0x18760cd8d908c27 0x189e267898714bd) (w 0x11941b1846b16cd 0x1374230465388d2 0x2c7448983630e2a 0x1376329812502d6)) (q (w 0x11421c2c3851275 0x19563b48653933a 0x1822201c4030935 0x100c6e5449f893e) (w 0x197604886aa8807 0x40e08281031021 0x1ef234dc69d05f9 0x1ace3da869d8bde))) (q (q (w 0x1c1e3de85ed0015 0x132c07183e50bc1 0x1ed43d986910e5f 0x1e9c5278cec8ed7) (w 0x2a2407681710f46 0x1e74015848f0f36 0x2dd44c38619056a 0x1ecc3b581590a56)) (q (w 0xaa3b5c6b30f7e 0x1484739477d920a 0x10443be80d714be 0x1ef2208c4cb085e) (w 0x2c632877d8bda 0x10441998a5f0056 0x10463b587b30996 0x1e9c3ce865d0f49))))) (q (q (q (q (w 0x1efc20883d10ef6 0x319415a84cf02e2 0x1dac3d9870714ce 0x3a0c38087a08cbb) (w 0x297c1f1843315fe 0x1ecc513865d0f5a 0x197620883c50796 0x5c4341838f1a41)) (q (w 0xac1d284cf0de6 0x1ecc3db8e9b0f5a 0x136c635470781da 0x10cc21783250e0e) (w 0xf2c3bd865d07ca 0x10441d683d1144e 0x21421e5c7b30ed6 0x10461e480e31866))) (q (q (w 0x1ed232ec7b30796 0x1e82348c65d0d22 0x3a0c2198aff01a6 0x38c1e283e300c2) (w 0xf2c3d9848d0996 0x38c06a877c878b 0xf2c3d98c1d134a 0x19741e2800b0d22)) (q (w 0x1f444d89dc878b 0x197604780248797 0x5c4042809f099d 0x9c43d546918f66) (w 0x8616a802100ba 0x4ac55e84510ed2 0xeb41108b6080bb 0x27c3bd84cb04c6)))) (q (q (q (w 0x1ac402e879b0c3a 0xb8435d86c11226 0x1ecc3d4879f0f7e 0x1e9c1e287b9083a) (w 0x1a442f687bd0f3a 0x17600585f30f6a 0xf143dc826312b5 0x19743a742218f4e)) (q (w 0x1dec26583ad0442 0x1e7c30e84a305f2 0x1e9c3d987b10f52 0x2d1469886910f3a) (w 0x841694221977a 0x244c3588abd08a2 0xb7c09586bb0d82 0x1a4402e82210f36))) (q (q (w 0x17cc2f687b50f7a 0x1ee420e87a90f3e 0x2c3ce87a7078a 0x1ecc30e40218f4a) (w 0x2143ce81810ef6 0x136c37c405d8f4e 0x24a45e142218696 0xd8c36085570196)) (q (w 0x1d3c1d38e611192 0x1dec63f808f0de6 0xf2426583ad1996 0x1e7c1e582210f7a) (w 0x1743d987b10f52 0x96c3ce87a50042 0xf143dc87a70f46 0x1eb40768a888443)))))) (q (q (q (q (q (w 0x244c1a5c0a719da 0x8843df8c770d82 0x1e743d387a304b6 0x1ee4010805d0f4a) (w 0xf263598221878a 0x180a151c2a30c31 0x180e3df83ad1996 0x1e74489834b0049)) (q (w 0xd2e010805d0f4a 0xc8403e86030995 0x1e9c1e287b90f66 0x88402e80210f4a) (w 0x180e11087b50d3a 0x332c17087410ef5 0xc8403e84cb0f7e 0x21a43d6813d0792))) (q (q (w 0x1ee43d986030f6e 0x1e943ce87a7078a 0x1d5a1e4c2210042 0x4ac0a68b5f081e) (w 0x20b463b8c5f0c46 0x123424787bf0f36 0x11ac0ac802b067e 0x1b04338876d0792)) (q (w 0x168402e82210696 0x1ea43cf87a50042 0xf143dc87b30f62 0xe3a010c79d0f4e) (w 0xf5a02ec0910956 0x2461ca853b0aa6 0x26f20a6cca30015 0xc8a0acc46d08de)))) (q (q (q (w 0x124c63042218b2a 0x3064005434b892e 0x19fc37783cc871f 0xa4e2788292878b) (w 0x2a1e4c48d08c9 0x3a6c005440f8b86 0xb8c13782d28957 0xac6aa8a5e85c7)) (q (w 0x154e622800a8a77 0x84610883690a89 0x27321b4ccbb0015 0x36722cac5a1095e) (w 0x17c433086a70ba6 0x1fb40b884af0046 0xab40428175093a 0x12fc01580948b87))) (q (q (w 0x16542e1800a8c07 0x170e25789c08b2b 0x13546558de31995 0x5c41ed85c30c06) (w 0x180c017802289ab 0x5d40bb849d010a 0x135425f8171055a 0x2140ba849d02e2)) (q (w 0x17542b2402f855a 0xf44745449d8062 0x165225fc175055a 0x252017c4bf005e) (w 0x13564c384bf825a 0x170e3bf817d0ef5 0x170c0c881810f39 0x136c18d8b368b87))))) (q (q (q (q (w 0x197609e8aa08c07 0x19864a584db172d 0x176e49a85db1539 0x2a338c2e10059) (w 0x136c598469193a2 0x18e631c88028d3b 0x9e21f6c3ed0015 0x9d400542798b42)) (q (w 0x17662ec800a84eb 0x2a2dec5bd0015 0x16fc00545bb8b76 0x136e26d800a8b7f) (w 0x2a26cc5a109b1 0x16841fd45b58b6a 0x17462e8800a87f7 0x2a2ebc5d70015))) (q (q (w 0xfa400543e587ca 0xfce1f9800a87d3 0x2a1f8c3f10015 0x9dc00545d38ba6) (w 0x1ace2d089cc84ef 0x1382383c5a11395 0x296c00544e18b42 0x137e2d084de8eaf)) (q (w 0x2a3b5c5a114fd 0x2d74005477b951e 0x1e36595800a8efb 0x2a3d0cb550015) (w 0x24d400547a3976a 0x1eae2d08bf68f53 0x2a06bc5a101ad 0x1be400547b3971a)))) (q (q (q (w 0x1f0e604800a8df3 0x2a3eac9270015 0x2a3400540a18142 0x1f8e580800a8faf) (w 0x31920f3c1e70015 0x210c00547f98b42 0x2106420800a9087 0x3072065c0cb0015)) (q (w 0x241400548478b42 0xfe62d083f8909b 0x2a428c5a11711 0x201c00548239046) (w 0x21c6565800a900f 0x2a43cc97d0015 0x31d4005489b97a6 0xfae2d083ea9173))) (q (q (w 0x2a2f2c5a10bc9 0x336400548c9965e 0x17ae2f5800a91a3 0x2a46ecb370015) (w 0x346400548eb9a36 0x23e62d08d0c91e7 0x2a47fccbf0015 0x3504005490198d6)) (q (w 0x241e696800a920b 0x2a388c7110015 0x2a24005490f9ab2 0x24666d6800a922f) (w 0x2a48dc9c50015 0x2ab4005492799f2 0x24e6598800a926b 0x2a49dcd970015)))))))) (q (q (q (q (q (q (q (w 0x16845cb494395c6 0x253e2d08c0e928b 0x2a4adc5a11bfd 0xc84005495d953a) (w 0x258e61c800a8643 0xea0edc1db0015 0x704005403b8b42 0x25a62d08bea8383)) (q (w 0x2a28ac5150015 0x3a34005402b8056 0x25de71d800a92db 0x14124becc610015) (w 0x168419b45058b42 0xc9e193800a866f 0x2a4c3c9dd0015 0x64c00541ef83de))) (q (q (w 0xef62d083bc8327 0x2a4c8c5a11a25 0x17540054993994a 0xb06160800a8bab) (w 0x2a3b2c5a10ec9 0x20e4005416f82de 0xf6e1ed800a9073 0x2a3f3c7e70015)) (q (w 0x21a400547718ee2 0x236646c800a90d3 0x2a4cbca4d0015 0x212c00546c58d8a) (w 0x31e063800a9097 0x2a440c8810015 0x60c00540998132 0x184e309800a8307)))) (q (q (q (w 0x2a2cfc59f0015 0x80c005407d80fa 0x266661d800a8407 0x2a253c4a70015) (w 0x170400542e985d2 0x27e2d0809e8b83 0x2a397c72f0015 0xf2c00544118822)) (q (w 0x2462d080908797 0x2a110c2210015 0x14ec005434b8696 0x127624e800a8a77) (w 0x2a017c02f0015 0x176c00545a18c06 0x2e34e800a8bb7 0x219a1e1c3c30129))) (q (q (w 0x109430c40cd819a 0x4fe165813f0c07 0x1d8a281c3670a05 0x1d42fe431f863e) (w 0x18d42bd85e28bfb 0x18820e5c1cb0c6e 0xd4c3e545e38b4e 0x52c0b1435390fa)) (q (w 0x6fc2c740cf819e 0xe344348aa28297 0x16fa0dfc97707da 0x8dc17e40d981b2) (w 0x93c2ab882e8d3b 0x244c4ea805c8ec7 0x268e5f386c29343 0x1cba4d4c48f0055))))) (q (q (q (q (w 0x26ae4d480e30f66 0x1f9c47f82371b49 0x27da3f3c57d0392 0x26b629583cf879e) (w 0x7244d68c0d0869 0x30d461041c98afa 0x26e62f886d89363 0x99613280870175)) (q (w 0x19a24e1c5f10045 0x1c224e2c0850946 0x27143b787f102ee 0x5d44e2876f025a) (w 0xf241664709855a 0x2b3c2248a70859b 0x1c543b684c30982 0x79c4d883228fe3))) (q (q (w 0x79e26d8b7d0ade 0x15bc38885d112f1 0x7cc141858a8e23 0x24fc6b084750456) (w 0x1c8436583b71146 0x7ce654871b1412 0x162e4168a611109 0x16f2084cd690211)) (q (w 0xa941558a070bda 0x13c427581090a0e 0x39ac40f410989da 0x21d40bc87ca89d7) (w 0x1dc0af44ed90e6 0x65c298406d80da 0x13c673689be80ef 0x2152283ca550609)))) (q (q (q (w 0x130a298c58b105a 0x11622c5c78b13c6 0xab222cca111002 0x329a036c17100da) (w 0x4245b5471b88be 0x27161fd802a92f3 0xa7a30ec1090c39 0x424191429f8212)) (q (w 0x269608489a48647 0x29aa4dac1091369 0x42456049c78212 0x27360848a269397) (w 0x523d4c1090f51 0x42400840158212 0x1fe608487f88023 0xf7a375c1090dd5))) (q (q (w 0x42450e43df8212 0x27460848c0c939f 0x22e24ebc10914e9 0x42466548b98212) (w 0x38e08480e293bb 0x32ba424c1091091 0x4240d149df8212 0x278e0848daa8347)) (q (w 0x1c32394c1090e51 0x4244be470d8212 0x27960848a5e92fb 0x2ca24f4c10916c5) (w 0x4246e449eb8212 0x48e084812293df 0x126a1fec10907f9 0x4241fa449b8212)))))) (q (q (q (q (q (w 0xef608483bc87eb 0x1732294c1090a51 0x42469c45cd8212 0x1836084860c93ef) (w 0x7924fdc1091a21 0x42436241e58212 0x10f6084843c8d8b 0x36423a4c1090e91)) (q (w 0x42437e49fd8212 0x184e08486128dfb 0x167a2b2c1090ac9 0x424313459f8212) (w 0xc4e08483128c4f 0xf0a1e5c1090795 0x42425543c38212 0x1cbe084872e8957))) (q (q (w 0x104229dc1090a75 0x42411044118212 0xd2e084834a8443 0x176a04fc109013d) (w 0x42420145db8212 0x1276084849c8807 0x5a097c109025d 0x4244d540178212)) (q (w 0x79e08481e69357 0x2ba084c1090e21 0xc2435186f18de2 0x255c42b47118616) (w 0x1bc439c47118e22 0xc34185818a8de3 0xc8c20b88688317 0x136c3e18b7d11e6)))) (q (q (q (w 0xedc0c78b648e73 0x126444587cd121a 0xc2c184846b091a 0x27944348d00831f) (w 0x21344e483330d7e 0x22523e1c3ed0ece 0xc8c2e989ff8be2 0x3a0c35f81dd187e)) (q (w 0x1f0c443895d169a 0x316a500c4db03b6 0x77461f832306da 0x280e26d81db0d7e) (w 0x136c50083e9182e 0x20fc49c89fe9403 0x30fc50181d906e6 0x136c50089e50912))) (q (q (w 0x2aba4ffc7c3110e 0x225c41688910356 0x2794246848f17ca 0x21bc187830b08d6) (w 0x5c463b41ab911e 0x1b2c1e584cf112e 0x15142f8873b112a 0x21bc187830b041e)) (q (w 0x21bc12d8857107a 0x223c41e87c3110e 0xc6425547c393fe 0x1f0c448882d81c6) (w 0x6ae4ff81ab13fe 0x10cc11082a719a9 0x221a3e1c3ed0f46 0x6ac44687c30bee))))) (q (q (q (q (w 0x1f0c2f788948f87 0xf7a0d5c1ab111a 0x63c3c644918922 0x2abc29f88970aae) (w 0x292c437830f0a7f 0x6ac445890d0dda 0x20e23e1c3090616 0x77461f832307d2)) (q (w 0x20fc1b683730d7e 0x136c0ed8b0f1272 0x225444687c3111e 0x224444385f10bee) (w 0x1afc1b9883e8f87 0x1d9c26d81db161e 0x1f3241cc3ed0f42 0x212c3f788571b3e))) (q (q (w 0x222c21986bf01da 0x27fe4e483ed0356 0x225a500c8eb0f85 0x223c1488aaf064e) (w 0x1f0c1f6830f13fe 0x1bb452586f30d06 0xc2c0d5888b121a 0x27fe50083091122)) (q (w 0x27fc41c853f111d 0x292c3e1886f061e 0x6ac445890d0dda 0x14fe18488910616) (w 0x63c68088070d7d 0x21bc4478aaf112e 0x22343b386ed1496 0x243429f88950bde)))) (q (q (q (w 0xc2418581ab1116 0x1f0c1f6830f1122 0x241c1b98942831f 0x63c26d81db0d7e) (w 0x22542f7888d0ece 0x63e3e183ed0a7e 0x245c07687bb1079 0xc2c18487ef030a)) (q (w 0x6ae0d5888b10de 0x14fe0d585f1110d 0x223c10786f10a89 0x215c2fb888d1082) (w 0x1fbc29f8895107a 0xc240c781ab110e 0x17fa0c7c30f0616 0x27dc6e541ab88e2))) (q (q (w 0x136c56e89271482 0x14fe015807c861f 0x1c2c37780af1079 0x215c0c788890316) (w 0x62e3f7830b0612 0x63e0c585f31119 0xdcc1b689cb08c9 0x1afe617870d139e)) (q (w 0x49409588890f9a 0x3b458f8447110e 0x215c3dd809d0bea 0x62c186830b0612) (w 0x222c43787ef030a 0x96c388430d831e 0xa12378c86f0fde 0x31ec2ab81cf1b86))))))) (q (q (q (q (q (q (w 0x26cc52588910cde 0x1bcc37686f1112a 0x1364057809d0bda 0xc2c184830d111e) (w 0x20f40c787ef0316 0x119c1f189c6850b 0x17d42478465110e 0x29c22888890f9a)) (q (w 0x2c7c076812510ae 0x1a0c142818b0f76 0xc2c18483ab0de6 0x2743f743098fde) (w 0x27c25743098612 0xa140b8818b099e 0x17d444342858612 0x63c0c5883d050a))) (q (q (w 0x1ebc07989f28317 0x1fd415a82cb0cd2 0xa160ee814c831f 0x53426d82ab081d) (w 0x136c15587e28613 0x8cc1fb430b829a 0x4c0a683090616 0xc5c1bb8c5a8467)) (q (w 0x1f540fc84db0a6e 0x2cea184c233029a 0xaac20783231092 0x7e426d85251102) (w 0xc3c34085ea83f3 0x7e4184831b0556 0x8cc3ea814d09b6 0x1f8c13b81ac83f3)))) (q (q (q (w 0x7e45df89428557 0x53414282330556 0x15dc3d441f989b6 0x76415082930c32) (w 0x31f41918c3f0d22 0x18a4265423389b6 0x24ec1fb82328543 0xccc1bb88230026)) (q (w 0x31f44a1832306ae 0x1852119c1f909b6 0xaae11985d31192 0x161c0e1853711b9) (w 0xddc006833a8613 0x7e463e894307ca 0xc2e26d82330632 0x1f8c6468add0525))) (q (q (w 0xc2c26d85bb0466 0x10cc1578cf6861b 0xc342c383090386 0x1f8c18c8c7d0d22) (w 0xc2c15584db0466 0x36a455382fa8557 0x29042bb85d70c6a 0x8cc3f187d70556)) (q (w 0x2052119c4db0d22 0xf5c19182eb0bae 0xaae2658da906aa 0x1f5c314802b1045) (w 0x15d42b784db0556 0xd5419142ab83f2 0xaac2de87e30542 0xa860fc84db0aea))))) (q (q (q (q (w 0xaae26485530995 0xaaa150c4db0542 0x136c46842ab89b6 0xc2c48085a08617) (w 0x136c18c831d1136 0x8cc155854b0542 0x9d40ec883e8617 0xc8a0ecc4db1326)) (q (w 0xc3618582ab1616 0xa4c49d80130435 0x226c4ef882303ea 0xc5c61f83570666) (w 0x152c15081f909b6 0xc2c11982ab046a 0x4ec0b541f5861a 0x3bc68e4097812e))) (q (q (w 0x13e45d9413b8316 0x1c2c3778737015e 0x26ac4fc41f986ce 0x4f41a98ac510ea) (w 0xc9c4fc421b8fda 0xa44107821b110a 0x114c29c8e6907b2 0x21ea10dc7ed027a)) (q (w 0x277426542338be6 0x38cc43a8785046b 0xc9c2e08885158a 0x86c1ec887f13f2) (w 0x7e41df8e690056 0x21ec22987ed027a 0x83c11985390522 0x27ac2cd41f986ce)))) (q (q (q (w 0x2d145de8c9c8437 0x210c11042338aee 0x11e42d286468527 0x1fb409e87cb0b2a) (w 0x22a45b942a190aa 0x21d409f866908e2 0x211c19182a1154e 0x8cc442855708a6)) (q (w 0x324c149857310fe 0xfaa150c5791076 0xaae49989cf0a4a 0x5ac33d89b70bc5) (w 0x1654298812b0caa 0x272440882ab0f96 0x1fb464982a110e6 0x215411988850aae))) (q (q (w 0x20ec2bc829318ba 0x2042149cbbd193a 0x39e443989331392 0x21d44548b2d08e2) (w 0x143c2e2839b1616 0x186430a887f0b0e 0x22142ab8c5d14ce 0xa4c16281c70466)) (q (w 0xd140318d88838f 0x54c55d80c30052 0xedc04e8bcb0b96 0x2f340b440298316) (w 0x30e491816a80c7 0xb646e089b50c6d 0x54e1258305039e 0x2772119c3e30645)))))) (q (q (q (q (q (w 0xa4e26580c107c6 0x1e72150c013091a 0x19b425441e183c2 0xc2e54f81688557) (w 0x1e9c3c2817b0fd9 0x4f4185417b8b86 0x6460c88a16861b 0xa12187cc2f0645)) (q (w 0x258c0d742858672 0x15d406583710637 0x136c37c830f18fa 0x80c3d44353850a) (w 0x80e26d801307e2 0x1992187c999061d 0x242c3ae8c7f01c2 0x81436680b50d3e))) (q (q (w 0x5417e81d903fe 0x136c51f81f50bd6 0x1a2205accc7004a 0x17f404e824d1282) (w 0x73c621829d0d9a 0x71413a8cf70b7a 0x942b88cc7016a 0x32c1cb806b11b2)) (q (w 0x6bc03a80790432 0x82418e82850406 0x7d426d830f18fa 0x2c3c49c801480f3) (w 0xc3c63e821909b6 0xc6c1a9807909b6 0x136c1878c7d050a 0x10240f84079922e)))) (q (q (q (w 0x32e1928ad2816b 0x6be2ed85d912b9 0x13120ecc4410989 0x1bf20f8c6f30842) (w 0x31b437d40b5816a 0x55c100811c83ff 0x1892100c0e50332 0x2304509816b131a)) (q (w 0x171a101c8fd0ffe 0x80c0a78b250716 0x26dc3398a131052 0x23f455281eb0cf6) (w 0x244c36087790fba 0x80c11487ff02d6 0x5ac48986c10ef2 0x34c219414f8ffe))) (q (q (w 0x17d40c1420381b6 0x80e10188a5191e 0x1adc326880d08a1 0x4940c18d8f05aa) (w 0x3343ee88670ffe 0x940a0887f1182 0x17d421988a48307 0x34e0c180db01a6)) (q (w 0x17cc0ed82030521 0xde2069c0d311d2 0x76c531846909b6 0x34e069801307e6) (w 0x22941f7860f0865 0x34e00980d30bea 0x60e6478e0d0a29 0xc1418181eb1825))))) (q (q (q (q (w 0x28ba101c6cb0c9e 0x34c0c14205849e 0x60e644814e81a7 0xa76238898318bd) (w 0x9217ec0fb06d1 0x300c5d9430f821e 0x62c322431b86ce 0xdc60c58b7a86d3)) (q (w 0x1b4a1bbc18b090d 0x62c18a43798316 0xe2e0c586d6862b 0x1a2a1cdc18b1379) (w 0x62c31d43ab8316 0xfce0c5863e877f 0x1d52145c18b0515 0x62c24243f78316))) (q (q (w 0x4de0c581368813 0x6da220c18b162d 0x62c5ed41b78316 0x121e0c58d74890b) (w 0x33ba254c18b1af1 0x62c2b544c58316 0x13e60c58a3c8993 0x182208ac18b0229)) (q (w 0x62c07c45378316 0x152e0c5870281f3 0x224a2b5c18b0c01 0x62c11345758316) (w 0x23e0c5808e844f 0x127a0acc18b02b1 0x62c3f8449f8316 0x494489816a8317)))) (q (q (q (w 0x271465345798d82 0x4be09784ce8b0f 0x1e3a00dc01b0045 0x4ac16f810f0bee) (w 0x16ee2fb88628b43 0x16dc01187cf0b42 0xdf6011802f06fa 0xb3e18282cf0491)) (q (w 0x1ff43c8810f10f9 0x1dfc12c81e28b43 0x5d22dec0250fda 0x1fd20c4c1950312) (w 0x170e43a878b021e 0x219c3ee811f0f25 0xfb4232411f90fe 0x23340c288848b8f))) (q (q (w 0x187446645d9900a 0x20144428173030a 0x1e640c0888482e7 0x24820b9c80502e6) (w 0x9641c043398672 0x13d44c5824a8703 0x13d670d859109ee 0x1f1a27bc1430e19)) (q (w 0x1e9210fc1eb043e 0xb0a2edc7eb058e 0x1ee2161c4ad073e 0x6140be88c713c6) (w 0x21fc3ff88c1030e 0xb9c1438624830f 0x244c332816885cf 0xe7e229817f0cce))))))))) (q (q (q (q (q (q (q (q (w 0x178e22986650ffd 0x7b4237846d1909 0x1c5418384c1044a 0xd3448982890d82) (w 0x178c56b816900c6 0x5fc1cf81130222 0x44e43f844f0ffe 0x190a0bfca6f10f9)) (q (w 0x343c41f41ed877e 0xa261db84dc844b 0xd36238898f1299 0x32a4141834f0119) (w 0x1b0438a8305060e 0xe7e48981688507 0x72e17b89d10395 0x15721dfc2b5127d))) (q (q (w 0x6d417a45e384ce 0x11bc29b849f0d7a 0xe6a0dac0f108e2 0xe9c19883650db6) (w 0x130c38a89d50752 0xc1c181825f036a 0x25340b680f1021a 0x11243658683012e)) (q (w 0x6d61db8179089a 0x97c28e84c915b1 0x8ac14142f584c2 0xbd418285910b1e) (w 0xcc448980050d82 0x115436d872d02d6 0x130c1cd83ab08e2 0xea41d38cb906be)))) (q (q (q (w 0x6d437987210e9e 0x161db844d0892 0x6ec4ba82290c49 0x244c3608b251706) (w 0x6d60b6867b136e 0x13220ddcb930049 0x130c4518449089a 0x454390874f1952)) (q (w 0x8a61db809d04b6 0xb1616282c91035 0xbd6439813d10a9 0xa5a1b2c3f30cc5) (w 0x1eba14bc0ff008e 0x21444d444558042 0x3684219458f93d2 0x3fc02540eb81d6))) (q (q (w 0x17ae19983228097 0x3622fec36f0e19 0xeec31740d987e2 0x1806148877c87e3) (w 0xd82304c5ed0db1 0x21c1918011066a 0x5c426343358112 0xd84269819486c3)) (q (w 0x134c334436182e2 0xd860b88361098f 0x12a263c171098d 0x12e26689e902b6) (w 0x48408d80e90669 0x12c0ca8047052e 0x5c41b084c701fe 0x12c26982ac8097))))) (q (q (q (q (w 0x399c461404b82e2 0xa5e30e817a82b7 0x5d419ac9e9099d 0x12c1ae8171032a) (w 0x19a430e80848097 0x212025c04b008e 0x161c2184297852e 0x3a4267848f13d2)) (q (w 0xa5c07f811b001e 0x3fc075804b02e2 0x12c0078171052e 0x17bc16586d8801f) (w 0x484623815b0cd2 0x5c4334804b01fe 0x504231400f801e 0x334c275404b87de))) (q (q (w 0x12e156800f0096 0x23642f98c2b02b5 0x3c27589cf0286 0x3ae02582ad0cd2) (w 0x3ec0728705139d 0xab4334804b01d6 0xb340b9404b832a 0x3ae15683ef0282)) (q (w 0x2c40fd81010241 0x2a141918015009e 0x1cc1b780e701d2 0x126403f806d0286) (w 0x5c407585d909d6 0x6541568669001e 0x39c34e40eb8096 0x3fe03f807702c6)))) (q (q (q (w 0xd5407f845f085d 0xc8c02780b30162 0x1fc039836f1606 0x654156866902e2) (w 0x13c0ab40738c36 0xa3c0b340b1939e 0xfbc06f80b102c2 0x5c403984eb01ca)) (q (w 0x6541568669001e 0x50427540738c36 0x12c07580730286 0x133a025c00f055a) (w 0x1ce025848f02e2 0x2c604283c302e9 0x14a025c04b00e6 0x14e05980b703fa))) (q (q (w 0x27f2039c58f099d 0x1ca06fc4af02e2 0x37c0ba804b02e2 0x19f43ca845680e7) (w 0xe941b386ed13b2 0xe642af83fa81bf 0x13aa075c31d072a 0xaac0e880e900ee)) (q (w 0x3c0b880eb0646 0x19a40808195055a 0xf4c282860880ef 0x1dc06d83fb063a) (w 0x186c06f8eb300f2 0x12c48884b1075a 0xd54007833d064a 0xf6403986690202)))))) (q (q (q (q (q (w 0xc7449b83d280ef 0x5a06fc3fb0eca 0x1e200bc15701b6 0xbdc00a40df81be) (w 0x27642a780eb85f2 0x3acc1d283670dda 0x5c275807f01be 0x2da403b85d913a2)) (q (w 0xab41d6817107b2 0xc940258911032a 0x4041aa800f067a 0x40421980730cd2) (w 0x9200bc0730cd2 0xf942174077948a 0x19a400b8c2881bf 0x7a4441401780e6))) (q (q (w 0xac266827e80e7 0x5c025817112b6 0x50608089688237 0xac03d804f02ae) (w 0x19a40ca82ad001e 0x50203dc17109a6 0x1c1419b4141801e 0x3ec07289610866)) (q (w 0x19a40ca82ad0282 0xc8c06d8a928283 0x3ec07289610866 0x5c4269814082c3) (w 0x3fa0a0c04b002e 0xd6405d80b30d52 0x1fc0808437067a 0x50403e82fd09d6)))) (q (q (q (w 0xab4025800f00f6 0x5c2698669032a 0x2da03dc11b02e2 0x57414a869d0146) (w 0x5c4219811d01b6 0x3ec0098017001e 0x2744191808901ca 0x155c03b40db92c2)) (q (w 0x36c0b040778742 0x39407d81710e0a 0x10dc671815681b7 0x5c406d81950402) (w 0x3ec25280fb001e 0x39600b8e8a81b7 0x2744304842507d5 0x1ec025802b108e))) (q (q (w 0x180a07dc0e5055a 0x182403d80ff8596 0x2aac06f411b81ca 0x37c03b832281bf) (w 0xd9c14d8295023a 0x13c11b8eb3002a 0x2cc05b8943009a 0x494354807505b2)) (q (w 0x5c40af806d028e 0x12c48884b1002e 0x36c275807f00f6 0x3940ca82ad001e) (w 0x482036c11b01f6 0x1de02680bb03f6 0x1a7411f88a7016d 0xc8c03b80eb002a))))) (q (q (q (q (w 0x5c408084370666 0x13ac03f807b002e 0x3ec0ca800f01b6 0xab403680e901ce) (w 0x8ec56a407781ca 0x13402780150646 0x1b3435480b3016e 0x1b407380e900ee)) (q (w 0x654275807f01f6 0x3c0b880e5055a 0x3e06d80170096 0x3e00780e50cd1) (w 0x25f200bcd5f0e69 0x2e4a025c6130632 0x14944da404d826e 0x1cc2036c07d130e))) (q (q (w 0xb7418240778d06 0x6ec206838a80f7 0xc1c08884c106be 0x1b04333871516de) (w 0x36e2aa85428167 0x1c545b786490ae9 0x244c12882550d82 0x3cc04e86cf12ea)) (q (w 0x260435d40df85c2 0x39e24c87d281cb 0x37a074c4db0169 0x172c433882911ae) (w 0x143c23a40eb81e6 0x4463d98a5681f7 0x1d0a08dc9251159 0x694126411d81a6)))) (q (q (q (w 0x446504137834e 0x1b04076839e8023 0x130c0278a908283 0x13e0cb846b139e) (w 0x244c341871503e1 0x108c21480ac828f 0x55e0538872815b 0x1f84239822719e5)) (q (w 0x20c445d88cb10d6 0xab42f6870711be 0x11cc113415d9002 0xc46987db118a) (w 0x266c400828d0292 0x1a8409b867b1496 0xe15686890cfe 0x2b741b181af107d))) (q (q (w 0x284422c845b07b2 0x13cc00184db01d2 0x19ec4ec80251002 0xc12001c2ad0d12) (w 0x9f4240838b0376 0x2b7c23e82df15e2 0x22ec3e885e7044e 0x22bc456885b10e6)) (q (w 0x1b0438a81370006 0x19fc489899b0d42 0x9404e86890cf6 0xe0ae8801055a) (w 0x240a0a4c325163d 0x714134415d8ce2 0x100c32d81a30bca 0x340a0afc56f11f2))))))) (q (q (q (q (q (q (w 0xbdc17c83050cea 0x2d1a0afc15f05b2 0x4f447a8a370a06 0x5720b0c02510d6) (w 0x292c360816102be 0x19ec489899b13b2 0x21ac012809d014e 0x1c1c45d88cb0db2)) (q (w 0x343a0aec0030bda 0x25420b1c435148e 0x1bcc37681151496 0x135c4f38325015e) (w 0x10d45838add0a46 0x21940158367132e 0x4f442f880b137e 0x9404e800305ea))) (q (q (w 0x13a20b3c15d01d2 0x2c7c1d68b07064a 0xd9c65c8997086a 0x3a44df88650056) (w 0x5ce0b5867f0dde 0xee42ae82670f21 0x279c19283cd075a 0x265c21a8d350a46)) (q (w 0x23d42f880230056 0x1bbc0b98e37118a 0x3a40b3816b0cfe 0x2740ae800309e6) (w 0x10044324167804a 0x11c4176810100f2 0x4f46f9886b137e 0x5ce04e811b05ea)))) (q (q (q (w 0x21b403c810105d9 0x217442a886b137e 0x220c063890282eb 0x1efc15f80b28347) (w 0x2b7c06388e31b8e 0x113c2a140b38e2a 0x40405987a7110a 0x17c4011807901da)) (q (w 0x1152059c7150346 0x1e43558101057e 0x21d44dd88cb119a 0x2ce04e81750166) (w 0x5d642e897b10c9 0x21f447a81f71ce9 0x8f40ba8e37118a 0x276435081370166))) (q (q (w 0x5ac33d867f1226 0x9404e816702e6 0x8a059c15d09e6 0x2ce059800f1372) (w 0x18dc2cb82d90409 0xb645ff87ac82cf 0x1cec04c80a10d96 0x155c2bd86950646)) (q (w 0x279c26b833302ce 0x83c2918add013a 0x10d445a881b004a 0x26601580e9132e) (w 0x1eb448986c117fd 0x286076810119da 0x28b401384c505a9 0x244c49486b119da))))) (q (q (q (q (w 0xe6c62b8b230d82 0x944101872115be 0x22d41078a2f04aa 0x9404e80a100f2) (w 0xb842ff847b08fe 0x206444c8099117a 0x21cc45d885b115e 0x57405988ad1222)) (q (w 0x17b443540038006 0x10bc27f8cb48133 0x1eac3188a690826 0x2d41de8637148e) (w 0x1b040b0815f0ade 0x244c4cd89d91496 0xc4c01280a70cf6 0xc2f689450e0e))) (q (q (w 0xdc3f040a18132 0x266c4ec89b70c3a 0x29c085867b1c02 0x1c1c48182e1004a) (w 0x264050813d0bda 0x3c4a240a18006 0x1b7a050c0a10167 0x2bc65c80f90682)) (q (w 0x359c37986c101e2 0x1e0c047819104b2 0x14a430e87a50cd6 0x9404e8a490f92) (w 0x17c41b3841110da 0x21544358865137e 0x7d4279885f1016 0x82074c0030142)))) (q (q (q (w 0x1aac2d082bf0246 0x8c208823d05c2 0x38dc43e88f50be2 0x3a409e8025013a) (w 0xc05081f509e6 0x6241e884d28143 0x28600180a102e2 0x19040be85290f59)) (q (w 0x18743c440e990e6 0x2741078685113a 0x104445e82e1004a 0x3a4439885b1132) (w 0x22ec2f681f5116a 0x33a001c0a10006 0x265c68740a18462 0x148c4f340cf886a))) (q (q (w 0x2004298806281d3 0x48e05c80248217 0x2174433815d876e 0x88c141416190d6) (w 0x282435085910492 0x20c41db825b0cf2 0x17b4705867f1226 0x13cc012809d014e)) (q (w 0x5d62f688ca82e7 0x574456417382e6 0x5840b988bb116e 0xd1404641618006) (w 0xb7416d8a091b2a 0x27843a0867f0186 0x1e5c4a682630776 0x236418813d04e6)))))) (q (q (q (q (q (w 0xb7c0b9c3a30d75 0x23ec046861d0fc2 0xc04c85ed09e6 0x17b445d408d82c2) (w 0x3b4602408d811a 0x236059808c82c3 0x1c1a039c9e300e5 0x139c478408d811a)) (q (w 0x3b447e835302fb 0x1ee415f811301b6 0x219c04684f3123a 0x23ec6f688c7116e) (w 0x1e40be41138006 0x13cc6f681130202 0x23400188b710ce 0x5f627984e68227))) (q (q (w 0x22dc08981f511e2 0x44e046800310ce 0x646435815d10b9 0x6be1db82830b21) (w 0x6bc3c0856b0dc1 0x1b0435d82dd05b6 0x19fc489846f1412 0x13cc48f8c4d15ae)) (q (w 0x2b20ddc3b7027a 0x1e40e2c023172a 0x6ec076817d11ea 0x237c41888cb076e) (w 0x1e4080845483a3 0x38dc49f88c5057e 0x244c360815d004a 0x17c401184f3123e)))) (q (q (q (w 0x23120f4c19103a2 0x3b403c815d09ce 0x17c401184f303d2 0x48a0aec19103a2) (w 0x57445d88ad0dea 0x48e089808d0006 0x19aa0aec61d1001 0x1eec4f983251852)) (q (w 0x44c012818d04b6 0x48c0fa886506ce 0x5743284191811a 0xeec19287830872) (w 0x1bcc38783a7015e 0x940c6825b022a 0x21941b3819101da 0x44c42f880b137e))) (q (q (w 0x576046812303ea 0xeb43db87250fb5 0x398415f82df1c12 0x358447a8c771a9e) (w 0x38dc12d809d127e 0x244c50486c1004a 0x7d408984f30cfe 0x33cc0ae808d0246)) (q (w 0xbac3c4415d82ba 0x200430288bd1902 0x259c2c9874f05c2 0x2741078115145e) (w 0x22ec45a802504b6 0x57440c88af10b6 0x23409181f50226 0x8242ab86908227))))) (q (q (q (q (w 0xb7416d81290296 0x1a8436086bb127e 0x13cc33f89131412 0x404413412384b6) (w 0x1c5403c88751952 0x21f4489802303ea 0x20ec71b80a70be2 0x23442a887309e6)) (q (w 0xc089887f1106 0x26ec03987868007 0xbc00780230be2 0xc0468181030a) (w 0x9412d851680e7 0x8c0398032811b 0xc3a001c003001e 0x92039c12b05be))) (q (q (w 0x11ac2618721011e 0x23c4998d04811f 0x13741f780730fc2 0x21ac46582730772) (w 0x251470088df1062 0x1542039c0030bda 0x24cc1b9846b0d72 0x130a047c0a300e2)) (q (w 0x15d2089c3af08fe 0xadc32481298a6e 0x2c0c4f5415d8226 0x21e0cb80871506) (w 0x27d406e827b1a06 0x317c047815d0f7a 0x954128890305c2 0x1b0438a82cf02be)))) (q (q (q (w 0x19fc48989b70d42 0x9441888df0cf6 0x1843d54191824a 0x7464a284990ade) (w 0xadc0ea8b9313a5 0x127c2ba41d58576 0x1b244bf811303d3 0xda434981d518be)) (q (w 0xb84078813b07e6 0x1dd44bf804e83ab 0x28c033808f1266 0x21c2a48d02809f) (w 0x9c4e9824f009e 0x1ef41b280dd032e 0x74448182e103aa 0x31740c8816d01da))) (q (q (w 0x4ac09c81350fc2 0x237c2fa84f3024a 0x17b44a280251062 0xdac1958b1e804f) (w 0x83437383690716 0x2e4c138847d0902 0x2bc411382d5060a 0x19ec4cd82df05c6)) (q (w 0x13e0b589130d82 0x944137815d13e9 0x31dc62f82d304aa 0x1f840af890305c2) (w 0x266c3608715009e 0x9c0b5867b1226 0x20c446f853908a6 0x9404e85ed004a)))))))) (q (q (q (q (q (q (q (w 0xc2f6886b1196 0x1d140d7402780e6 0x19e1f78758809f 0x1ce499846518ba) (w 0x494043cb9502d5 0x13c489894500e6 0xb7416f87e10932 0x1ce47d883109e6)) (q (w 0x13241bb812b050d 0x32a41a784050712 0x28244bf8591159e 0x1b0436386c90d62) (w 0x114c03986bb141a 0xedc46f861b0a72 0x17b447d83ff11f6 0x1ce04c80270006))) (q (q (w 0x143c37981cf113d 0xb845b0811513a6 0x23ec48183b704b6 0x17b404e88df1062) (w 0x1cc04c8027004a 0x1ce44df402782ea 0x3242039c0270006 0x38408a83630de6)) (q (w 0x217c0c6808f84b6 0x94070c3b71016 0x2174039886702bf 0x2112039c02709b6) (w 0x28fc3cb873f00fe 0x704127825906e6 0x35f40e781dd13a6 0xc8c2908c3f0faa)))) (q (q (q (w 0x2b740ed8b7d0ef6 0x2a40f3873909b6 0x240c01282e1013a 0x1cc2f8873903ce) (w 0x9c00187390046 0x23ec1db808e80e7 0x1fe04e88df1062 0x84c4e186f912f9)) (q (w 0x1ea2047c00309b6 0x270c26d83ed1202 0xc012807f011e 0x1fe039802709b6) (w 0x13e360807b009d 0x3b408086af13e5 0x27412d89bb00f2 0x1cc46388cb004a))) (q (q (w 0x243a013c02700fe 0xabc60a89931476 0x136c03c8285071e 0x1ee013870680e7) (w 0xc03980330045 0x9e03d802700ff 0x279407183e308c1 0x2724682407b9cf6)) (q (w 0x50435d408f86e6 0x1f8429884370256 0x2794247848d0666 0x1142054c86b0006) (w 0x1aec04e86c11226 0x24cc3f082df004a 0x272462e87590152 0x23ec001802710d6))))) (q (q (q (q (w 0xc013808f00f6 0xb84087407b8bda 0x1ee03d8944811f 0x277c0e7824f13a5) (w 0x123c2908c3f0a62 0x2c72054c9e50912 0xeb4092846106c6 0x38c265877b07d2)) (q (w 0x79c26d809d0152 0xc013807b004a 0x34941758c668153 0xd6c25e88b907ae) (w 0x123410984cb1afa 0x1ea20a0c07309b6 0x136c2448bc50e36 0xc240e18cfc82eb))) (q (q (w 0xdb40ee8c3f19ee 0x76c0398c5b17c2 0x5d460b819189b6 0x1cc0ed80a90282) (w 0x1ec26d8003004e 0x1fa03dc707004f 0x26ea013c07b004e 0x9c03dc185001e)) (q (w 0x5c46e7818880ff 0x5d605980268153 0x24cc05481410321 0x9c03f80b1091e) (w 0x270a03fc1750006 0x1fc44180b1801e 0x308c4a24027804e 0x169c51b834880ff)))) (q (q (q (w 0x240c3f080570256 0x2e5422840578bda 0x232c3f0812b044e 0x2642f688df1062) (w 0x274516414188d6 0x136403f417591ea 0x35dc012407f804e 0x382c46588f51206)) (q (w 0x273c03f80990bda 0x9c00181410932 0xf8c4a2407f8c12 0x308c19141418006) (w 0xec551814107f2 0x50601384d90006 0x17b402b8dcd1195 0x9c04c81410a62))) (q (q (w 0x308c1fc405780fe 0x17f411940998632 0x11920a0c14308ca 0x50403387671c2e) (w 0x6160ae8c5e80cf 0x19a0c8c6c10e2a 0x13642f689450ec2 0x6be2b5857480cf)) (q (w 0x9c03f806700ad 0xc5c04c40578006 0x9c26c800300ae 0x8cc551405780fe) (w 0x1ac4736403b8076 0x4ac16f86bb0d82 0x24a4124406790d6 0x28dc04e825b009e)))))) (q (q (q (q (q (w 0x20c443588cb11f6 0x13cc2f6807f804a 0x1c1c0598057004e 0x27470883fc80af) (w 0xfb461e8025136a 0xc5420384c08133 0x1a3436a84870c46 0x94410187210eee)) (q (w 0x137451783b3075e 0xb840128a37013a 0x8c1f680991206 0x232c43588df09e6) (w 0x11444ce84f08167 0x706435812b05be 0x93c2a081150e75 0x3a40b387490aae))) (q (q (w 0x12644b680cf0a46 0x28dc04e81c10fc2 0x23d441888df004a 0x33e26b80b3083a) (w 0x25b419180890741 0xd8c2cc8521139e 0x1a542a283ad0aae 0x80c390873b03e2)) (q (w 0x1e1c3f0824f04a2 0x27444e81c1145e 0x240c1708025146e 0x232c43588df019e) (w 0x135c059841d11ea 0xc01380570db2 0x26d421a87e0819f 0x15f404e89b10382)))) (q (q (q (w 0x2b7449a8817004a 0x15ac1c581b482cf 0x6d6211843b096e 0xd8c02389530145) (w 0x205c2a282651506 0x65c393827b039a 0x1ef423584870c92 0x6d406f84c10aea)) (q (w 0x7c408983ad0766 0x95410187210e76 0x70451787e104a2 0x28dc44e809d0f0e) (w 0x59c48182e1004a 0x21ac41888df09e6 0x33c56e841d11ea 0x1b6400180570166))) (q (q (w 0x13cc03f80271196 0x17fa03fc0270db2 0x26443685310906 0x1fc02b8003137e) (w 0x1c82059c7c910ba 0x11ac6df84c100ee 0x245c2e380ed0202 0x114c1f68767133e)) (q (w 0xc02b80b3137e 0x634012407790ba 0x33e1f684dd0167 0x9404e825b0229) (w 0x8c0ec80df8e42 0x1dc43383b7019e 0x15c42f880b10ba 0x2a8a03bc07f0006))))) (q (q (q (q (w 0x130423589771bea 0x1b0438a83030c0e 0x25d448983ad049e 0x9404e8ced09ba) (w 0x1fc01380990a62 0x59e001805707da 0x59c0e1c0ed122d 0x1df20b3c0570006)) (q (w 0x25b443c8d010366 0x1d9c04c834b03a3 0x9c0b381d987da 0x28520b3c0570006) (w 0x4ac0128d5f0ca6 0x73c2b641e78fa6 0xccc219850b01da 0x273c6af820f0a42))) (q (q (w 0x23340f381d1004a 0x1d9c0b388c50132 0x15c001802707da 0x59e03f89c300ee) (w 0x304228846b044d 0x235c06987dd1912 0x27426e83b71052 0x6c40d9838e83ef)) (q (w 0xfb424c88791a02 0xfb43b381f703f7 0x9c00180251386 0x4044988ddc83fb) (w 0x744235843301da 0x8c1f6876703ee 0x9c0fe80250be2 0x1dc03f80570006)))) (q (q (q (w 0x70c4dd407f82ce 0x357c107825b0ad2 0x1fc46288c7004a 0x9c001807702ce) (w 0x20a203bc07b00ae 0x1f2a03dc1a5048e 0x2640ec853109de 0x2154107800300ae)) (q (w 0x20ec649802710fa 0x1dc44189c300ee 0x13741f6802280ff 0x15c03f88a90066) (w 0x20ec64988750006 0x1dc44180b100ee 0x1f843298d8280af 0x27444e8e010336))) (q (q (w 0x240c1708025146e 0x308c4f2803b099e 0x17b4435894509b2 0x1842ab87aa8077) (w 0xb6c092814b1206 0x259c3a782dd05c2 0x164c04f8115145e 0x28dc3f0809d04b6)) (q (w 0xec47d8067004a 0x251446f883110d6 0x15c00184f30bda 0x20b201dc707004e) (w 0xec02b8027091a 0x279407140678006 0x9c0338be50956 0x19e001803b00ae))))))) (q (q (w 0x1de24681bf0995 0x1f846dd819919d1 0x96c51b81c10ad2 0x8c6f685f1013a) (w 0x15c013802500ee 0x1fe03380030076 0x266244848b12f9 0x36416085e90565)) (w 0x1df40608dfb04ee 0x25b42e38d0103a2 0x2661f687670132 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,562999987039322144),(1,136354945777695),(2,10962522410937311888044401098057254190921757696014),(3,36271648864107700828045351),(4,2312457168329683110406533138440232),(5,1121525515335147634),(7,1761313),(8,69823804974935439404499110),(10,98967590600843),(11,579423646274669193571785244698),(12,41875550224929795667250472380984057888),(13,9298194960925038436384),(14,66498631664601462463430801),(15,139104395567134),(16,123709487775768),(17,1753174),(18,46),(19,136355214319647),(20,18777475346039407842518312406393028639),(21,121510666362994),(22,2535585955985303143781221217329166),(23,10469916705),(24,1121528813870252205),(25,16643711040),(27,940939013525403965817992208413),(28,9187514494831501312150),(29,1117019708898672671),(30,82209907429036953385967623),(33,9187564045425672847533),(34,76171182081769100989030417),(36,13355929156955450859567),(37,75264155653179249926963314),(38,16617195807533303664053200469329403910),(39,68457675951880885720854169159995768864),(40,139103321718941),(41,515043508537341656271311437958),(43,136354945826847),(44,8264843959343528419342),(45,11142306355109513519118),(46,100955858443749600448995345),(47,1139547609620979900),(48,1139531116678127770),(49,19647258430245742634549270),(50,60486364449180741304786930597185806368),(51,1117025214241439775),(54,1139547610426335346),(57,1058472920723677298),(59,1139534415481462898),(60,1058472920454709362),(61,11142914320168420458531),(62,139104932823154),(63,9335169521002576347167),(64,53199119357152700186869899),(66,10470228001),(67,157232310509594),(70,11142342386106696687647),(71,309504657042841293923350167569),(72,616566683415326501548720259187),(74,123709823328401),(75,1288079523354763275),(76,623996741834764447277739860082),(79,8523409193480435769459),(80,544759510126079971256888819850),(83,10551947470166701637663),(84,1085491220018634783),(86,3579060207449847029774),(87,1504242962169978911),(89,475151),(90,1139543212648317146),(92,36574175444396339576037408),(94,309514329630138465305336471574),(95,616563661100777467167625453615),(96,990912328638890130),(97,19647110820264355939172366),(99,309519467786282299260091490318),(101,7342241038884137418784),(102,131951865233469),(103,542282721176095388677947260959),(104,176476985540622),(105,131956093378672),(106,1139547611097522389),(107,981902930495455347),(109,309514329630174497402702463008),(110,1085494515131949201),(111,106691872995547382173401119),(112,4766925839911632906741297065492511),(113,132506252443860),(114,1589832795231322144),(115,9335061429124296605724),(116,132506654916777),(117,39879375414934899845338729029006778393),(122,579423948580465090506260095121),(124,124836680528061379620634655),(125,576914214040456032428866527264),(127,136904701567129),(129,118207634554944),(132,9335174030111171895410),(133,623987672012677571600812597270),(135,19647258389713345988214801),(136,9187564043222757023858),(137,1585335794821341216),(138,8782530966035846037480816169443342),(139,37782510941182860168790047),(140,6678442016945168629896),(141,1008926169741123611),(142,1080984316354281584),(143,72541305209608670076461070),(145,3200476839797942652692399975916725381598822432),(147,100955858443749600448995342),(148,1010265462141132823406598946841),(150,123709890822174),(151,132506251952285),(152,1121528814205796553),(153,136355549855856),(155,166029410197518),(157,15089589791725851959306),(159,136905305546905),(160,8117553798961519894667),(163,10588867995307262345230),(164,7342137425303093592078),(165,61146921975065661993044060364001869858),(166,1058472919313989746),(167,41875550031800872488483635652976656398),(168,1139547611030405333),(169,3568530334905864208099545302053484225104183310),(171,86446239171124938255106079),(172,14315123814493904920648),(173,126458870415393),(174,479138343840596636246881671159805177495577),(175,581900126942338001311193366559),(176,101167015452695),(177,76473450484243144698560669),(178,1504264402646474766),(183,9187518997333362139250),(185,34155512004301654411444255),(186,747790745762802483938004877343),(188,3579078221848289452046),(189,10201727009),(190,69819672422328832484442143),(191,128647155802155),(193,5111761478491317442441850055294990),(194,3925366737142264389423210059494496458737188889),(195,16107044897),(196,132500815093791),(197,68457777371357753251562782948707270681),(198,3892699151),(199,616561846235745496803427352590),(200,560806111901621867478165363919724386451481),(201,76473745654662473360932978),(202,15033565217),(209,5111781274651687378437933902323726),(212,2312459644815663473041492838440974),(213,37783396411922195417628704),(214,91819019944070),(215,1010265462141132823407337504800),(216,98416089710726),(217,124804368777350),(218,93545240256118402016631196309026825131542653748633614),(219,18943669410322057190275958781101072418),(221,21101768088864359408823741429690427123109034450966),(222,92918531571846),(226,7895643356694155878423),(227,9187546031027163684928),(228,9335174030107010637969),(229,1139543210299138205),(230,194621209362531),(232,5111781309109984496703073864958066),(234,766324105029919306196665166077608275677127336678463225866),(237,124259511984242),(239,1360219038525284394),(240,106394622720037812900724766),(241,1360215733547810830),(242,118211728736391),(243,554644290318983290060655558687),(244,37272216853250766581865325418013411312056267784198),(246,247603725516224686323537100806),(247,9335174030110500823154),(248,130576975463104840372322318),(249,168798831366707087146093347214982329401372),(250,1058472921126355058),(251,39881282241232644088722858966067183647),(252,8485984209098596900911),(253,76473192153258317801635954),(255,1040449724912812182),(257,8782565638935674197615564604915744),(259,1085494517279621265),(264,1630361895557357579),(265,1139539913509396685),(266,1116976274834137118),(267,10994736881380184383498),(269,1085497266796888209),(271,34458075464564892984762386),(272,1121514518407086194),(274,1058456975187476648),(275,47688082829932397421023843468236267546),(276,1382800027553046324251214861369226907112169497),(278,16712007833),(282,123709823811729),(284,136904701452441),(286,623992510003618039526045638688),(288,130304208887976),(289,139104932823221),(290,11585361481450729627674),(314,12148170866),(316,98968060182643),(324,66196436765371991681392654),(325,63140865398124028221031242144504447048),(328,15705358563),(329,68010194907121849644236945),(334,309514329630138468605683499040),(335,1085496717980836020),(336,76472860111864990962688139),(337,136904768381079),(342,15033663521),(353,594281949060773380240519184398),(354,1121516166399230042),(355,10551929459066727030809),(359,6491118808599484406086204083363854),(371,114859537981668596111482906),(372,9335174021863827538034),(377,309512515282083774287235506198),(378,119851062648859),(384,1121530463070642386),(389,18136064199188913963876374),(390,27505276271257128777539606),(392,1121530463808839890),(397,901329760961728956335557140556),(399,37782326473739374294351901),(400,1121528264047370354),(401,14228750536),(403,1139547610090717298),(408,12027736550504451858438),(410,123708481208477),(411,8486484175187554664563),(412,127558852731015),(419,9187564042675820101782),(421,8523391177982414659698),(422,309514329630138465305336471566),(424,123159598211216),(431,1585320401255899168),(434,25993159608410576154345478),(437,12175328519691929477130),(440,1012721393541430119660534218762),(442,1135033564566044704),(444,1787984033285242952),(446,8486466129998222606383),(448,1360122824748253201),(449,9335174030111239102689),(450,2515288693821595278891962281033762),(451,1585388572453380128),(453,1824012830304206920),(455,1017933926738837618),(457,61149599567608199656656304343408771119),(461,1747451636638908488),(462,9298240005718076661856),(466,1504261105521393734),(469,1769969634775760968),(479,11806749435231946006560),(480,29319808793399880902377501),(481,123709756219537),(482,1292577078218448927),(484,1139534415481421978),(485,1139547610426384498),(486,1504246260704862239),(487,8892393620596902437009),(493,1080987620459036702),(494,9150670557827942711496),(495,76473745650166570851860680),(496,94909384761408148256284698),(499,132506252443793),(500,120410819158130),(501,1135044010866090099),(502,120410953375858),(504,279806791001743793642212040718),(506,626463856315559594912370647054),(507,36272091640008665385730100),(511,7583834161),(513,1139543212648005808),(516,247617025508246573941046968348),(519,124258908258418),(522,508963939410108433),(527,29319845736439718850330655),(528,1504251209648308238),(531,126458670014677),(538,1139543211641249949),(542,9335137985368885264541),(544,15089702383366206349318),(545,871585958027008451779867836448),(546,1771099123350495289370),(547,27506087995559712257204238),(549,68006025366399825278615566),(552,10551803340134145040398),(554,118207701319704),(570,279805884528870633537433624608),(571,126452830773345),(578,33853944816845430664527916),(579,14942425704640249831496),(584,626472924366164547869290889416),(586,19647258394225192019943446),(589,9335137998013873062076),(590,9187564043225106022514),(592,11142342363016482644010),(595,9187564043225575850098),(596,15053106169082507141192),(598,128657490796574),(600,15032860705),(604,127558852821063),(605,53199119357155448965939336),(607,1013419877589983262),(610,14351832620417824284678),(618,8892344041415361306654),(620,15705333875),(621,129208120270962),(622,66196436693305051794628622),(623,15436898419),(624,1062974317032202355),(625,1121512318041374870),(629,1008886590141939745),(630,67707889381440897778180110),(634,4169428075403664547854),(635,986399382491603083),(636,15052993577442286829597),(640,16643940382),(642,9298280541963484291187),(643,11806997150253881720864),(649,34155991687204313848209440),(650,120410952851570),(652,827035228702344553834146553870),(653,136349911769116),(654,13282196222757367775272),(660,132506251927705),(662,136905372598441),(663,1085466478122246202),(664,16912711741),(665,1135026959375114270),(666,8043465012764586795031),(667,15052993577442018426905),(669,1049462423068270706),(671,1139547609553887346),(677,297135835857889432578000748568),(681,8707921675711766282354),(688,138555109982332),(689,131956160462929),(690,9187564043223227007144),(692,14508844018487257410486286),(694,14206428078128464511811598),(700,1445740694684819470),(703,1445681321056919574),(704,126458870571104),(705,15101296721),(706,9187577554025263587538),(709,871585958248666644077842006032),(714,10469507105),(719,8892366595151787335794),(720,70727473587163584075661338),(721,136904768807138),(722,4612203982417885093917),(724,70730425570664718646509600),(728,66196141712057802028720186),(729,139104932921525),(730,134705409843314),(731,15436791838),(732,136905372786869),(733,15435751482),(734,1360215739990261774),(735,134154512908402),(736,126458267345010),(737,67705158993091014865190938),(739,990912328974418034),(742,139103321661585),(743,569498362565541990585361358879),(744,139104933027954),(745,136905641074802),(746,1121528813870030962),(747,139104664330354),(748,138553498501153),(749,10552222205138342199343),(752,126458267320529),(753,1085494517749325969),(757,1040449725651321031),(764,1751966233396035670),(766,8080597252170094690443),(767,37783396411922745173442592),(768,76171477274750968814780530),(773,65892213201735360400810000),(774,1035951623783448776),(775,1080982118203474032),(782,15100780689),(787,132506252435616),(789,8486150848331855028246),(790,16712081577),(791,32342123342433154566053902),(793,16712007737),(796,1116976276981882910),(798,109412398870107955571154991),(803,27808651527870649867649038),(804,15089887040847405711394),(805,34156139337718097458356256),(806,3514655),(812,76171182126839188632756254),(814,94905288935630121780789279),(815,3407841001077535926276414782881841),(816,136355214287062),(818,1080983764852793371),(820,15033630753),(827,10588994084000791658528),(830,12765628834200420835359),(833,3547423),(835,14647165183078376472610),(836,10552519480644684996622),(839,227054520418318),(842,13355929156955920621615),(843,3350823),(844,3219755),(845,9298280541963484111028),(847,131956428898385),(848,3481903),(850,34155991687194967395319822),(851,16712106137),(854,4427745561524495081490),(856,3383611),(857,14362239040),(858,1139539913509404845),(861,1441214007528095776),(863,71032915284528044258312342),(866,76473745587108476802629746),(869,3547457),(871,10551929449170115747865),(872,1765477032278147158),(877,3187015),(878,130306826453197),(880,1837534626316075094),(881,3187019),(882,3219787),(885,9335174027361318961352),(887,3481935),(890,1080983763846643793),(891,708172432674942803185632542751),(896,120960977133715),(900,139103053250593),(902,986399382491603098),(905,80273610948638),(908,1062978718233239690),(910,100955857867288848145571854),(911,3219811),(913,1035908187906162790),(914,1139534414742790297),(916,98967590625448),(919,8892366595152122929266),(921,3383659),(928,4169256927621567168529),(929,1080944184179867760),(931,309520072249192106574746091552),(933,810742502202245148),(934,111225787599529898595065903),(936,9187523510829668032710),(937,594278922244948578102856204320),(939,986406529451376754),(940,1116972981198831736),(941,26296350451642499535708185),(942,72540862050863253211570202),(943,13356005721448725102683),(944,127008761372807),(945,71635385522569407101362208),(947,127008023134343),(948,11585118260681968443421),(949,1135044010866016371),(951,123708548259985),(952,109416310052733391630360606),(953,86446461225628507155324960),(966,1139547610761887858),(970,1135030266030170142),(976,136903292002418),(977,1013430327111688306),(985,1121528813870293106),(989,2730433400723600564246),(994,11806208973589243494429),(999,126458199769116),(1007,32342123342418310018056206),(1011,9335174030110097776754),(1012,51683349887643250088689678),(1020,9298280541963484373107),(1024,119857236664347),(1027,14429610098),(1028,1121528814205984976),(1030,131948911910927),(1032,80273610948672),(1033,1121520016501768337),(1034,1139544860908748956),(1037,981883686357368922),(1039,1008886590141939808),(1042,9150620974240502358075),(1045,120960977158219),(1047,37782916774043986778521632),(1049,1878069771875614780),(1051,1135006073687965820),(1055,1058470170803470504),(1056,1121528814138876018),(1059,1040451375120064627),(1061,8670956121169920614514),(1062,120410953269362),(1063,1288047087694561287),(1064,981902930294153331),(1065,4169450606599229603872),(1068,131947905556538),(1072,123616354661143794283773986),(1076,1058466873409724530),(1080,16711590002),(1102,2398346971401226027025),(1104,86446682568575984750870560),(1108,131947905556544),(1109,138553901891708),(1112,130875075059018910893596686),(1130,8892312527214696603738),(1133,1135044011469906035),(1136,136355147202666),(1138,1121528813870227632),(1141,120410952753266),(1145,1099002568590942322),(1151,1139547610761625714),(1154,1139547610493157490),(1155,986406527370879090),(1156,5050916748228279694518374927663136),(1157,131951059410991),(1159,1049459124130234482),(1160,123159932780577),(1161,3383583),(1162,2629919),(1163,120410952876146),(1164,1139547609687883890),(1165,139104932528242),(1167,10551947470165694996502),(1172,3383599),(1173,12986944725439260139551),(1174,1035947767907999771),(1175,34156139337732941200875552),(1177,1058466873409249419),(1179,1139544862318485724),(1180,136904365744242),(1182,309519165923712734181814820878),(1183,11806425149669892284448),(1184,2482463),(1187,118210788794503),(1188,15436791929),(1189,16644882646),(1190,10551947470165694996494),(1191,15436791923),(1194,1360149213027319846),(1195,11142315338119512449038),(1196,119857236893723),(1197,16644882547),(1199,1085496717511073962),(1202,126457864577158),(1203,14508844018487257410519054),(1205,19647258443765338347929626),(1206,1053963273782337650),(1207,309514328670813196232205615135),(1208,995363693812990016),(1209,1139543212648366288),(1210,19647258394216945615552526),(1211,990912328974811250),(1212,123709018407069),(1215,3514721),(1218,29319845686888028321480733),(1219,139104932921458),(1220,2951812344557387202574),(1224,1135041810433212531),(1225,1058473471284396146),(1226,3383643),(1227,1139531664151781490),(1228,118211795402866),(1229,3416379),(1230,2580767),(1231,707150362641645626),(1232,15237978922786587140113),(1233,1445724207648178236),(1234,139103322218696),(1235,29319845722916825407553568),(1236,1013431426622922866),(1238,9187564045973415370897),(1239,138555109851260),(1241,3547439),(1242,139103053766856),(1243,3416445),(1247,16644751418),(1248,16644751390),(1249,1753209),(1252,14698602643),(1253,7933050323380293140618),(1254,132506252378321),(1255,121510733349021),(1256,139103053611165),(1257,19647258394225192422604814),(1258,3383631),(1259,986403230916870298),(1260,3416411),(1261,1139547611097473208),(1262,123709286916241),(1264,2951794321361710825489),(1266,123709890977992),(1269,132505379938449),(1270,1035913683047817277),(1271,1139544860841803964),(1272,136905574113449),(1276,16644882496),(1277,98967590600871),(1278,123705796829329),(1282,126454307012635),(1284,3481969),(1287,27808651491857247890653210),(1290,94905289007684416478355482),(1291,11806208971939372072977),(1292,131955691233424),(1295,101716705247376),(1296,37783211921949166198521888),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1304,11585037196439035723823),(1307,136355146301483),(1309,129207784136843),(1312,1139543212648317098),(1313,128108541436114),(1317,3416427),(1320,9298172442926029996188),(1323,1121528812594897041),(1324,14020088508102268911676),(1326,13577366650333239574576),(1331,136905372786872),(1332,103915929870492),(1339,16711614569),(1340,16710967353),(1344,15101173920),(1349,1139539913039519898),(1356,183631797157902),(1357,127007620407462),(1359,1292566082363932698),(1363,131956496572573),(1367,13356005721448725102666),(1370,1121528813870252208),(1373,29319698112917294823981070),(1380,309514329630138468605683433504),(1382,139104932765880),(1383,1585329197751697440),(1384,5050916748228279694518374927654944),(1387,29319698112917294823981078),(1389,126458267320520),(1391,1585333595798052896),(1396,109412398870107956040917039),(1397,309517654397557380915957006361),(1400,11584848044704326213661),(1407,14430126215),(1411,98967590600762),(1415,136904701657257),(1420,136905574195431),(1422,2951812335760220307470),(1423,2730433392477196206094),(1426,114859759342597481028821024),(1442,16980582581),(1443,94904624852840169098043423),(1444,37781330205425513064038426),(1456,309519165813032273038830600224),(1463,11806208973589042167833),(1467,1062978719844090060),(1470,1085496717980950733),(1472,1139547606466494494),(1479,1080943079298834479),(1481,122105197422654854925770786),(1482,253967),(1485,100957481266341228285886534),(1487,127000640020519),(1488,1657386792527601681),(1497,1630361895557619754),(1501,1139539913106366621),(1502,16711999657),(1507,4612208486017445355549),(1510,1292568831210225696),(1511,70427603630808318149271692),(1512,139102986313901),(1514,1139547611097038878),(1515,940931153109499728499986358304),(1518,1139514620849135674),(1520,9298240006262598221958),(1523,1878069771875745852),(1524,13577366650333239771216),(1539,1008921229120831632),(1545,6368958896100940945220405467365416),(1555,1121523315976626377),(1558,1022604971449958754996294475818),(1559,127008023060630),(1560,1085491219280551951),(1566,1085494518219423945),(1567,127008761258150),(1573,9335137998014275797193),(1574,29319845686869884500394006),(1577,16644882462),(1578,1080962878159519856),(1582,15503908999),(1583,11806479192865622130720),(1588,128658296430698),(1592,1139539913106604205),(1593,96718677547955175890878481),(1595,11806479192865622065184),(1596,136905372786914),(1597,1121528813870399654),(1598,129207784546474),(1599,9664061455),(1600,1657386792259026961),(1602,594245071879327059109264850984),(1604,131951865233435),(1607,131956832125040),(1608,1504264404458881038),(1609,4295352335),(1611,68009493840745369252798522),(1613,98967590600734),(1626,1139543212648366256),(1635,129208119345182),(1638,15771574302),(1640,1085496716369961130),(1645,13577348635934797389872),(1646,1085466478122246174),(1650,129758144315435),(1652,123709756276893),(1653,129206643695786),(1654,1288055334098952214),(1656,1134986279256858705),(1657,1288079525166710815),(1664,1053963273782313099),(1671,124806650757288),(1679,136903225057464),(1680,118207633670168),(1681,1080943078694838302),(1684,127001244287006),(1685,136904432885932),(1691,279805582075924179012030816273),(1699,1008927826593251472),(1700,1008905284121591904),(1703,225322920576877649162462814222),(1704,1035926881885814886),(1709,34155733486820580227538966),(1711,123151745146895),(1712,11806425149670160719904),(1723,309519165923789298674753200160),(1725,1504255606821888014),(1726,1044962122311319761),(1727,91284746525813397331984424),(1734,127008760971369),(1735,1080992560945946667),(1737,5111761502066551399430055597834254),(1741,18136064199188363872485390),(1752,1121528814205984849),(1754,126458467917914),(1768,9298239962829606887517),(1776,126458468679770),(1782,136355549724784),(1784,1139543212648317100),(1788,16644882490),(1795,86447051521447660141928462),(1796,1135035757279698987),(1798,131956831314032),(1804,1504258905759604750),(1808,14362239006),(1812,136354878668890),(1814,435805674616520401644369838214),(1817,4612194984013112664081),(1819,282282671486287045049010356255),(1831,138553901154425),(1835,1139543212648317117),(1838,79171347423290),(1840,911220587444230069240163860512),(1842,1139531116342124698),(1849,127558852731078),(1851,3948017612971300880415),(1853,132506655056073),(1854,11806713413031996907552),(1855,103916265373852),(1857,990912328639283339),(1860,37783101309038718284464145),(1868,1080980472493310064),(1881,128657893703713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aec36089290119 0x26bc2f882e111ea 0x26401189bf1bda 0x15c013806700fe) (w 0x262033c0030076 0x220c4e1807780ee 0x9c001803b00ce 0x5d4435403b80ae)) (q (w 0x5dc674851a80cf 0x33a42ca407f82e2 0x5c402b800300fe 0x5c4028407f8076) (w 0x31fc6c9408d805e 0x134412d83ad13ba 0x6040128171030e 0x123c4b6808d0152))) (q (q (w 0x15c01d807f005e 0x8c01980270006 0x256c001c03b001e 0x16441158384804f) (w 0xae415e82ff19b6 0x1ec43cf87b50a22 0xc0a019c2bf0f72 0xbd201dc5571346)) (q (w 0x18da02bc12508ce 0x37e203fc88512e2 0x4f4714408d8006 0x252a04cc003011a) (w 0x240c3f084990b8e 0x2812054c12b024a 0x17bc1f688ef1cca 0x1f4a058c1251292)))) (q (q (q (w 0x39a06cc3c91cca 0x2c405440e7891a 0x9c0018099011a 0x245c08284768133) (w 0x18dc2da8e568153 0x1e5a058c56f126e 0xb641ee810f13d6 0x24dc31b8c4b0bae)) (q (w 0x59e012856f0162 0x28dc03384fb1765 0x292c350816711c2 0xac053867b0cfe) (w 0x252c01288bb11da 0x96c04e84f480cf 0xedc01288fb02cf 0x35820bac8fb11da))) (q (q (w 0x1e5c360861d104a 0x96c0538d371226 0x232c01288fb11da 0x240c03388bb02ea) (w 0x23404c80270006 0x1c64006896480cf 0xf74191838d085e 0x24dc31b8c4b0bae)) (q (w 0x36015856f0162 0x17bc4708e371165 0x2d400686608163 0x1e3a006c0250162) (w 0x5de46187b50b9a 0x3600180270019 0xeb41db87251185 0x24fc73088250066))))) (q (q (q (q (w 0x4cc2f7825b1ac2 0x244c50486c1004a 0xce04385390cfe 0xc01380b10049) (w 0x19c00680030066 0x19c7278099011a 0x312c1ee400d8006 0xeb41fa40678ade)) (q (w 0xe3a033cc4b00ce 0x19c14888e1048a 0x2740b5867b1336 0x19e012894b07da) (w 0x232a058c48d10d1 0x252c058803302ea 0x28dc12d84448067 0x52421c40b1804a))) (q (q (w 0x7ec4bb810506c6 0x266c57887d90932 0x9b41f6816b0cf6 0x17bc5ca8291071e) (w 0x19c09980330162 0x34040d840339296 0xcc2b04067881e 0x2640138003011a)) (q (w 0x11ac434400d801a 0x2e540d14033959e 0x22ec30d872f1196 0x98400440998056) (w 0x31dc6b0827d04be 0x244c4cd86c10cba 0xbcc48f830b0cf6 0x23ea004c13d05c2)))) (q (q (q (w 0xb84001809902e6 0x9c43588bb001a 0x31dc062821e8133 0x1b0432e82d518be) (w 0xb8433d89131336 0x26400d40b1827a 0x3430d800310d6 0x37e409e8db48133)) (q (w 0xb840d585808293 0x37e4015872f1b6a 0x60648a8d6082eb 0x9404e813302d6) (w 0x5246fc82e102ea 0xc013800d0132 0x19ea04cc0031296 0xdcc300413397ce))) (q (q (w 0x5263f087590926 0x17bc50289a91185 0x171c08281490152 0xfb428a89170eae) (w 0xc095894b024a 0x23404c80270c36 0x11ac31140a9801a 0x16fc14885c510d2)) (q (w 0x26dc169826d071e 0x21a0a4c3ed1336 0x252c17081490cf6 0x9c001808d0152) (w 0x5aa006c099001a 0x109c2594027844e 0x241c42580c112be 0x1f2a009c3ed0026)))))) (q (q (q (q (q (w 0x4940958465091e 0xc00689f8810f 0x3c001894a801b 0x287c5334003801a) (w 0x28ba006c031156a 0xb64104802518fe 0xf54127849b19d6 0x2364b98cb510a2)) (q (w 0x23400683510ed5 0xc28f85f50046 0x18442ee89ea811b 0x16e42b2409992e6) (w 0x1592054c0310bc6 0x1a6c316801d0086 0xad414c84190216 0x10cc5338b1901da))) (q (q (w 0x2a44f587f90a0a 0x147c04c85f50046 0xc8a00ec08d0006 0x136463c404381aa) (w 0x76001801d011b 0xc42f185b30ac9 0x3544f540c18a3e 0xac421940c18182)) (q (w 0x15cc4fd40d58a0a 0x264c14f8b77161e 0x42e28f800b09b6 0x12720bac51f130d) (w 0x69600181a38a5a 0x27544bf805d0b15 0xc1c36086c91226 0x299c15a84a7049e)))) (q (q (q (w 0xb2c4bf84428357 0xad412783070d92 0xa9454d41b194ce 0x8c0d888e507aa) (w 0x16a40ba8a670356 0x7408581a5075a 0x17542b241a58006 0xc00e80310bc6)) (q (w 0x1ecc4f54031834a 0x740d280310357 0x17d4011401d8006 0x26cc09b81148063) (w 0x3344e88636834b 0x11b432341b185b2 0xb4c0f585af190a 0x2dbc0d88303060a))) (q (q (w 0x19ec489899b0d82 0xecc053821d0aee 0x31543dc880d075e 0x6fe37a866510ce) (w 0x149c292801d076e 0x2d1a0e0c0250006 0x19ec223899b0b5e 0x23c440680a706ce)) (q (w 0x7041db81c390ce 0x1bd45a280ff004a 0x1920e0c003003a 0x1b042c686870e7a) (w 0x244c3a782bb056e 0x96c4b381150186 0x8740128d5f0ee6 0x2d1407f8d4908aa))))) (q (q (q (q (w 0x207442e85270a1e 0xec4463811b117e 0x7400181c1118e 0x6fc0e140658062) (w 0x211c01283b70dea 0x6fe0018bbd01fe 0x946af825b0185 0x740df811b118e)) (q (w 0x18442ef8619056a 0x196018800300ca 0x219c3d2800503e5 0x1604e885f1016) (w 0x10dc2ee82a70c29 0x1bbc1d4832501ae 0x5e400280a70cfe 0x107430d84f30bf6))) (q (q (w 0x15a2002c09d01fe 0x96c114810d041e 0x22dc10e84750a26 0x2064457881b0f5a) (w 0x186c04e800510b6 0x1607f8b45177a 0x1b2c341893f1c0d 0xc9404e83cd0de6)) (q (w 0x184415a85dd01ae 0x16002850f0c32 0x15dc1b18ce51a9d 0x352400b8b1d04b6) (w 0x2174456811b118e 0x2d1401280051abe 0x740328031177a 0x2e5401640058006)))) (q (q (q (w 0x23f4433801785c2 0x5ca016c6f5076e 0x22b446688c705c2 0x37c261406590ba) (w 0x216c436886708e2 0xd3206fc85f1016 0x22dc47e810d972a 0x244c41a804e82e7)) (q (w 0x9412d80a71592 0x213a0dfc4f30bf6 0x70609c84410276 0xf345b083450951) (w 0x130c012825b01f2 0x1b0436489d512fe 0x22bc45e82e10d76 0x37c0b981bf1032))) (q (q (w 0xc0028065005a 0x11ac03e4005803a 0x14fc011802d883e 0x5ce37a885901bf) (w 0x9416c8181014d 0x23120dfc02b1232 0x231c0538e370246 0x217440e88bf115a)) (q (w 0x11ac48c412389e6 0x1f243908bdd0986 0x63412d8179034a 0x5e642f885b10ce) (w 0x108206fc0df116d 0x19fc55d80230dde 0x94053809d037e 0x2b467641bf827a))))))) (q (q (q (q (q (q (w 0x2064027809d1226 0x96c29f8023037e 0x48c0b9817901be 0x13cc2fd89f1004a) (w 0x203406340df8ba2 0xedc091c8fd004a 0x920b9c6f510b2 0x1d7c17882170942)) (q (w 0x1a0c39986bb012e 0x1c540e686cb1366 0x130c38f86990e42 0x219c23880010da2) (w 0x13cc00185fb10da 0x238c22681588003 0x2f456b8c4d0f7e 0x25e09e80ed0202))) (q (q (w 0x1e40be810d11ed 0x107427985f9012e 0x25e1ff8ac880f3 0x20d403c81c50375) (w 0x4091809711c6 0x2e6a000c0030bf6 0xeac1a1834f17d2 0x13140b440798dca)) (q (w 0x10fc211809b0736 0x11ec03c86d103e2 0x25fc49584c30226 0x1b2c48989d51412) (w 0x1aec36086c70d92 0x22bc45e88b705c2 0x5cc000885b1032 0x37c27985fb00ca)))) (q (q (q (w 0x6001801d000a 0xc6a002c5f310c5 0x2764525867d0b56 0x7433d8cf2803b) (w 0x39dc23683790e7a 0x16242f98c69119e 0x2c7200ec3af0766 0x4f46348367172a)) (q (w 0x186c05a8005003a 0x17cc477401d89be 0x5e00e8005002e 0x14fc011802d0b75) (w 0x18b44388b06803b 0xee43c18a57005b 0x19600e83750b82 0x4540b5832f0099))) (q (q (w 0x202c42f818d079a 0x26dc59280250d06 0x1c5438b86cb13aa 0x218c03284c30e42) (w 0x13600e886d08e2 0x295c3168871106d 0x2e4a032c5c119e2 0x152c1c5824b16de)) (q (w 0x2aec23684fd0652 0xd7c03284c3079a 0x1a8437786c10e2a 0x274053867f1226) (w 0x17ec2fb8375004a 0x20d447188ef027a 0x274063401d803a 0x5c026801d004a))))) (q (q (q (q (w 0x22ca00bc0030002 0x5c000801d8be6 0x1e629f8de0809b 0x16742b8852b0441) (w 0x9d40b040978b36 0x93c46a897513a6 0x1e2452b82c5012e 0x9404e83ad0772)) (q (w 0x274c3798e188137 0x1e2205ec09d034a 0x93c12c809713d6 0x22cc2e0809b017a) (w 0x1e445e82e1115e 0x1e41ba802510b6 0x37e08083468137 0x206415a815d0f5a))) (q (q (w 0x11040f4410d915e 0x31409c81d306ca 0x24a4676816b145a 0x317c4b786c11226) (w 0x80c3908113021a 0x83c517825504a2 0x22cc20e8025013a 0x22f417088af1032)) (q (w 0x26c45a885b00f2 0x5c0018001009a 0x5c026807906ea 0x13a00bc0030002) (w 0x17cc706882104b6 0x17ec01280a71226 0x5c0018001000a 0x49a00ec001003a)))) (q (q (q (w 0x1c544ea87210d06 0x63412d84f4809b 0x2164012807990ce 0x1f447e409b90c6) (w 0x96c27a804e818b 0x1a8409b80c5076e 0x27433f8913018e 0xac01285fb014e)) (q (w 0x1f408b88aa818b 0x314011841f08d6 0x5c00080030136 0x59c012401d803a) (w 0x7445986f5116e 0x230a00bc001002e 0x27ac04b401d8be6 0xb8463b85c3049e))) (q (q (w 0x8c2e0853f119a 0x1dcc48985f70d82 0x2174001801d004a 0x5c08d80011186) (w 0x2c43b98024818b 0xac03e88cd0012 0x231c2f985f70046 0x21740018539018a)) (q (w 0x22b445f80011186 0x2c41864009802e 0xb840128773041e 0x22fc42e853f119a) (w 0x8a058c8c5115a 0xc05880c58bee 0x5c004801d1186 0x3a411240018002)))))) (q (q (q (q (q (w 0xd8c192846b18e2 0x1c846bd83cd0986 0x1e0c1d681150de6 0x2644b985b3049e) (w 0x147c405885f196a 0x14142324009804a 0x31744cf40178ff2 0x2c643689090a62)) (q (w 0x120c3e48339133d 0x147c22980170162 0x24018886d0006 0x940c688410006) (w 0x264421940098006 0x23400140b19632 0x14bc72e40098012 0x31e2ea84a7019e))) (q (q (w 0x17443f389f10ac9 0x16d458c40cf8baa 0x4361d68d7d09ba 0x68c2da83ad09b9) (w 0xee40f841179632 0x14bc08a87830e42 0x46e405885f049e 0x8c08d810d1569)) (q (w 0x1754012818d018e 0x26001851f0012 0x8742c88d2b14ed 0x1e9408a82290e9e) (w 0x4fc0c680e104b6 0x202c42f861b004a 0x31e29c885910ce 0x130c1b18c5d0b61)))) (q (q (q (w 0x4543798721074e 0x202c42f802504b6 0x31c43680b310ce 0x400488590006) (w 0xc9428787508167 0x1bcc3a783cd0b22 0x940c6825b022a 0x1d3a063c80b10be)) (q (w 0x38612d874d022a 0xc05984d9018d 0x4004885910ce 0x136c0af40b38062) (w 0x940c680e0818f 0x31c432806d10da 0x2443388590166 0x4001885f1016))) (q (q (w 0xf341928e728013 0x26cc0a940b38de6 0x93c1d680b30d96 0x2742b78cb512e6) (w 0x31e28f808d004a 0x2cc1d680a90019 0x9404e816b0d06 0x31c28f8017024a)) (q (w 0x3600180010062 0x31c2054cbd104d5 0x1d0c62a80c786e6 0x3860698c5d168a) (w 0x2d140d980c71a1d 0x149c4da8c5d1392 0x7fc4da40c78a4a 0x186407082a5054e))))) (q (q (q (q (w 0x3a62086c3b7177a 0xb3c6178a8b04b6 0x33b40b580ed024a 0xf8c36589b30d06) (w 0x2408684dd0166 0xc0008025013a 0x544e582888167 0x84c35a80e1107e)) (q (w 0x149c06389b5168a 0x9404e80b30a4a 0x2f3a00ac0030002 0x1d0c0a080830342) (w 0x34c4da87610152 0x4fc1d6869f076e 0x26d41ef84d9161e 0x1d72041c0030a4a))) (q (q (w 0x68403780691c5a 0xdbc0a084671912 0x1432034cd8f0e86 0xad40e784e3085a) (w 0x1a412d85130d4a 0x2c3c01287610152 0xfbc00189b507be 0x149404184dd0002)) (q (w 0x9404e813f0a1e 0x3400a84d90002 0x9c3ee40698006 0x168a054cc890107) (w 0xc00a84d900d2 0x273c0c14015801a 0x37440a7406988d6 0x317408e40b39912)))) (q (q (q (w 0x14e403480b30282 0x392034cb950a4a 0x11ac4e78acf0a62 0x238c0d2874e81c3) (w 0x27412d8b610b22 0x1a41db802501cb 0x62a034c0030a1e 0x33b430b89130b8a)) (q (w 0x30bc28580ed0552 0x14e423589cf0666 0x1ee40598933021b 0x1d0c012822d013a) (w 0xecc06988d711fa 0x46e19c8539076e 0x24cc27b833f0219 0x8b404e87b90166))) (q (q (w 0x23f43a18373004a 0xce429c80d311ae 0x1b8c1cd40b38006 0xd0c1bf836b080a) (w 0xf341d3892b0986 0x2f84379872100aa 0xa2427283ef034a 0x9404e825b01ca)) (q (w 0x1a419c811b0166 0x34004800308a6 0x1a60008539002a 0x20a423589cf0151) (w 0x374404140a991ae 0x20e46b88291912 0x752059c7610239 0x50405940d381de)))))))) (q (q (q (q (q (q (q (w 0x149426c80a90106 0x1a4012809d0006 0x4004800d002a 0x3bc1db80e481df) (w 0x54004850f004a 0x33b4489819081df 0x28bc069825504a2 0x2cc3dc82e100aa)) (q (w 0x20a446b8d8f11fa 0x2ce04e84d909e6 0x69437984b90799 0xedc12d80e509ca) (w 0x94116809d0166 0x5403480ef09b2 0x3400480010006 0x36c426e400d8062))) (q (q (w 0x94110809d0dba 0x9200ac3ed187a 0x1a61f6834b03ee 0x340408e8b950511) (w 0xfb43b3801500d2 0x5ba00ac00300e6 0x53461f832307d2 0x1b44208be103ba)) (q (w 0x24e441f836d06e6 0x1a626d8b0f03b6 0x9404e811718f1 0x2ce036800280e7) (w 0x17f2054c0e10151 0x11c05180d38286 0x1ee40cb80bb016e 0xeb41d981b501d6)))) (q (q (q (w 0x224101872103e2 0x1e4c127825504a2 0x20c170889d145e 0x20a446b88fd1b1e) (w 0x20e1bd8025013a 0x13940d2872103e1 0x28e1db825b01ca 0x2a44b683230106)) (q (w 0x1a40118025013a 0x5400180730166 0x20e0008009001a 0x7c408981b50981) (w 0x95412882030e42 0x23f46c782e1145e 0x2a604e882911ae 0x2a41db80ad1ab5))) (q (q (w 0x267460940a9813a 0x1b04108830306e2 0x7341018c2d0e76 0x28bc393825504a2) (w 0x363c25482e1090e 0x20a446b88f111fa 0x28c054846b013a 0x20c19f8025013a)) (q (w 0xc03480730166 0x3400a802309e6 0x100a004c0010012 0x395c5208df1045e) (w 0x1f645028026801b 0x17cc00ac8cf1042 0x10f2013c46b0932 0x20e16c89ed00be))))) (q (q (q (q (w 0xb2408281d70565 0x50413c8d510e46 0x1142051c1cb0392 0x28c3ec8a05153e) (w 0x274041889d0f1e 0x34634820f0be6 0x1e3a041c02509be 0x10d41e789ed113a)) (q (w 0x18b45a28d510afa 0x31a410780830a56 0x137c00680250be6 0x27400289c9004e) (w 0x9e4a78003004a 0x1f62041c3e315b5 0x5aa051c0150906 0xe4410d40a9953e))) (q (q (w 0x49419189cf08ce 0x28bc3c7824f0152 0x83c17080a3113a 0x2df42f98c6911de) (w 0x137c46d80830646 0x140018025013a 0x160008009004e 0x9e46781af11dd)) (q (w 0x160048005129d 0x5623584990029 0x2b3c09c837f06d5 0x5ac4ab8c910dd2) (w 0x24a44ea80f90e42 0x96c02781a51226 0x233c4108025013a 0xc2fd85f31c1a)))) (q (q (q (w 0x24002809b08a6 0x51c0b640058002 0x243c1514083815a 0x26b456d409b922e) (w 0xb630f8557005a 0xb423588eb00cd 0x4940b5867b136e 0x103c2e2886d0136)) (q (w 0x25c14888f3064e 0xeb41dc87830a5e 0x1e8414484dd10ce 0x218c06283ed100e) (w 0x1744188402d813a 0xc94426406787da 0x245c1b180ed0f76 0x192056c3ed08d2))) (q (q (w 0x1961d680971cfa 0xb4c16b82e11c11 0x194148840f04da 0x2ba032c3ed00ce) (w 0x125c192897706c6 0x183c057c1e50872 0x1940fb8143023a 0x244c4cd86ef0d82)) (q (w 0x4940b5867b0cfe 0x170414484dd015a 0x196016809d07da 0x14ac36282c91209) (w 0x25b4174819305ee 0x42400a86350522 0x99c6a840158ba2 0x14ac059c59d14ae)))))) (q (q (q (q (q (w 0xeb42fb8493139e 0xb4c4308026816f 0x266c38a820b03d6 0x244c6cd806312ea) (w 0x2c7c0b584290cf6 0x11842328363024a 0x208446787a1016e 0x20c1dc878f075e)) (q (w 0x18e17085f7013a 0x14ac09887630b39 0x24e205bc46b139e 0x14ac09880b30a8e) (w 0x2dc233836d0646 0xcb407b842a8167 0x1bfc39080270882 0x95412881b50406))) (q (q (w 0x2cc473820f145e 0xeb441088cf024a 0xee43c783b3075e 0xb842fb809d0106) (w 0x82c12a88608167 0xb541828303004e 0x266c360871505a6 0x2cc0b5867b1226)) (q (w 0x28c03183d907d2 0x323c00a88ab05c2 0x233c41083b7075e 0xb404e85f70106) (w 0xc01280650046 0x1600080050012 0x261f685d10601 0x58c4e489330379)))) (q (q (q (w 0x93c3c580590932 0x32d404c856f0672 0x357c046851f001a 0x1862006c003004a) (w 0xdcc51d8cd11a56 0xce44e4881f00ea 0x2c200ac51f002e 0x73c2b685b901da)) (q (w 0x231426c820f18f6 0x340128d5f002a 0x1442e80030002 0xfbc499881e801b) (w 0x4ac06c87d301ce 0x18cc0614015824a 0x9412d8339002a 0x84c2ab86ea802b))) (q (q (w 0x143c29280c70b1a 0x96c0d2874f002a 0x7b200ac025117e 0xb7409c813501e2) (w 0x259c2b482b70576 0x23141078753145e 0x357c12d87af002a 0x22fc40e8025027e)) (q (w 0x1afc4624015918e 0x255c07681250fa6 0x96c676816b08a2 0x244c49480251abe) (w 0x233417086bb0d82 0xc00688c7002a 0xc4002885d0002 0x25b2006c005003a))))) (q (q (q (q (w 0x2ad410389eb139e 0x28bc44e824f0f16 0xb840f38d5f041e 0x231406788cd004a) (w 0x11ac4bb401580d2 0x7345578a5906c6 0x1b0c38f8733136e 0xb8435d86d10d82)) (q (w 0x17ec20e806d119a 0x1a446284f310ba 0xb6429289ee803b 0x83c0c78a2f120a) (w 0x17440128d5f04b6 0x1da2013c069118a 0xec41fb84090502 0x92016c40b076a))) (q (q (w 0x2964310802d0e9a 0x1b1c35889b71412 0xb8435d86c10d86 0x8c01388cd073a) (w 0x231400a88c7003a 0x217422985fb00d2 0x19c0624015917e 0x93c04b88c4803b)) (q (w 0x1b0416a8c77041e 0x19ec48989eb1336 0x2b4092816b0b86 0x23341708d5f0b82) (w 0x544618025003a 0x21740018001001a 0x5446180c5000a 0x140018001001a)))) (q (q (q (w 0x2b42bc8d60803b 0x233417080251abe 0x231c00a885d0012 0x54461801d018a) (w 0x40018005001a 0x18540aa8e7e8003 0x1841f1841b0aee 0xc8c37585dd00be)) (q (w 0x161098c27136a 0x105c3808e830365 0xf8c2c2843315fe 0x1dac2928322801b) (w 0x169c18f400d801a 0x12a00acbc708f2 0x17aa00ec3ed0f46 0x9e219843707c6))) (q (q (w 0x592016c5d30c29 0x1e0c1258c81173e 0x1212025c867171e 0x16a02cc3f70372) (w 0x16e20a825d0126 0x133c3138a510259 0x31fc0f1405f825e 0x8a030c0251a46)) (q (w 0x343c0084063801e 0x562d280148023 0x5c40288709099d 0x1961e8878e80a3) (w 0x1b603e80090055 0x1d642a80010fd5 0x1ac4360876d17ad 0x266242828a812f))))))) (q (q (q (q (q (q (w 0x2c3c12189fb0021 0x4624680050d6a 0x52a051c4b100e9 0xc6424840b18aae) (w 0x1ee0d3807a8167 0x155c4bf83870f19 0x2de6b0864b0d92 0x23fc2358557125d)) (q (w 0x2de05b82d91232 0x24c1dd853d074d 0x1ffa049c3811742 0x2de3f687f5016e) (w 0x21cc17a8c930895 0x204a05dc87d0fda 0x19c29f40cf805a 0x6cc0d68c7a80cf))) (q (q (w 0x2ce18e80b281b3 0x3860b6894d0a69 0x314a072c4510f35 0x6440f40e78006) (w 0x3ae165891a8033 0x154410c8bbd0e51 0xce42d9881106e6 0x71c1f78005018e)) (q (w 0x13742f9887b0d66 0x27445dd40ef8006 0x2d14423822501e3 0x1acc1b1887b177a) (w 0xbd42768b1d0be6 0x3be001887501de 0x1140d080530f09 0x1ac18b870d13ae)))) (q (q (q (w 0x154400684e100e2 0xdcc09f81c70a9a 0x21ec1f78c5d17c2 0x21cc26e85f30d66) (w 0xc0778885069a 0x1fb443a88a91926 0x1c4a006c0250146 0x12644e480459266)) (q (w 0x29a404082fa80a7 0x155c4e486370e26 0xb7c4c2864b08d6 0x31fc02987c10342) (w 0xce42d985190116 0x1fec7108005018e 0x96c3fa83b70be6 0x2e02002c0010146))) (q (q (w 0x149429389d11776 0x211c0788c9a80a7 0x14e02985b3177a 0x1fcc02983c10f81) (w 0x4fc49489d5000a 0x17cc71087fb009e 0x2e4401825b0fca 0x28c3ff87f5076e)) (q (w 0x16012800d0002 0x120c4e480450f81 0x25fc19c8acf08d6 0x1fec36487f30a1e) (w 0x388463b8ac916c2 0x96c00288050be6 0x43ff87f5076e 0x1601280a3001a))))) (q (q (q (q (w 0x1f40e380690aa5 0xfb4144400d80da 0x22141a68873008b 0xc0418023001a) (w 0x1fb443a88a91926 0x14012885510fe 0x1fcc4bf8032801b 0x16dc63b8ac90d92)) (q (w 0x96c07380b7100a 0x1ffc3fa8cc7076e 0x1400680010fd6 0x1bc32f4005804a) (w 0x15c23389670eba 0x20440a0836f0342 0x21fc14483ef02fe 0xc8c4da88751926))) (q (q (w 0x1fb400180050166 0x309c09f8b0f0ec2 0x9435985f310f6 0x1426c87ed0006) (w 0xbd43ef8872801b 0x172417281328067 0x14e09d864902da 0x13629b804d0225)) (q (w 0x132014c02910a5 0x643d3805500a6 0xa44e4813f18ba 0x156449e825704a6) (w 0x21ec019800d110a 0x324c04185f30d66 0x21f44548003004a 0x21dc43f87ed10ea)))) (q (q (q (w 0x360028075101e 0x1a5c28982bb1afd 0x11242268537000e 0x363423a400784b6) (w 0x26d41ef837b000e 0x73c1db80b909b2 0x142400380fa8033 0xe9402483250ab6)) (q (w 0x25540e780190fe6 0x24a44ea87330f3a 0x1fec027813f184e 0x200c40285f31c42) (w 0x83c05c825b1aee 0x1fd43fe83b7004a 0x43f287f70ffe 0x1426c8075001a))) (q (q (w 0xcc0228022800f 0x21f44548c930106 0x14000887f10ea 0x200a006c025000e) (w 0x35dc05c8805016e 0x1ffc3fa87fd076e 0x9400687eb0fda 0x1e3a002c005000e)) (q (w 0xb843ec87410c3a 0xac11a4007802a 0x1dbc25f400d8642 0xa6744860a8033) (w 0x1fb464984510f95 0xefc30c403390aa 0x16444d0850f0d82 0x6944ee874f0f1e)))))) (q (q (q (q (q (w 0x27412d83ad07c6 0x233c05f84cb0bc2 0x38344a787fb10f6 0x94002895b0be6) (w 0x19ec2988832808b 0x132c0b5814308d6 0x21c44281030b8a 0x245c05683010bc2)) (q (w 0x17dc01183ed0012 0x21543f68c9310f6 0xeec03c404981ce 0x9443388630f06) (w 0xb642fb85ce809b 0x2448c86a70046 0x39c30e848f0ba2 0x14e2f084ca809f))) (q (q (w 0x10a4347405587da 0xb8463b862b0d82 0x13c477406b8bee 0x1e3c1dd806b0b6e) (w 0x1540118c8f0bee 0x18744858c7f009a 0x940228049091e 0x325c056406b800a)) (q (w 0x8c30684d3109a 0x1340b385f7075a 0x12443387eb10c6 0x1b60028025008a) (w 0x14c4076857f1ac1 0x2282037c009122e 0x1f3c2fb82df0302 0x1c6073806f0046)))) (q (q (q (w 0x2433d814911f9 0x1f746478c8908a2 0x114012880d019a 0x26036806b01ce) (w 0x1bc03883c306f9 0x11402480e70012 0x1b40358005004a 0xf6c02a85b68013)) (q (w 0x2600280450012 0x11642a81570fd9 0x1a84006805b0f09 0x17cc2fb867f0046) (w 0x1443f887b008a 0x1560738009004a 0x35c5218357066d 0x23bc15a81510c32))) (q (q (w 0x96c003809d0186 0x253c43188b3125a 0x1401285f31c1a 0x17dc0068022800f) (w 0x240028863009a 0x1252026c05501ce 0x96c0bb82df01e6 0x323c00d87cf0bee)) (q (w 0x294006861d0046 0x1340128005096a 0x240738055000e 0x1e3c04788ee80b7) (w 0x158c03e84f5125a 0x154003804d0056 0x31fc485800901ce 0x43a035c02500b6))))) (q (q (q (q (w 0x128c3c7863505b2 0x6c2fb813d0ba2 0x6e07380231bc2 0x23a447e82e10179) (w 0x158c035807d11ae 0x154003804d0056 0x16c485800901ce 0x6c1be406b804a)) (q (w 0x1c026805b00d6 0x39c0048025000a 0x31fc27a400780aa 0x96c015800d0ac6) (w 0x1fec3ff85b70be6 0x240738055000e 0x6da003c025000a 0x187410a87c105be))) (q (q (w 0x1dfa004c7e50032 0x1fcc0048c7f07e2 0x333403b825b1a52 0x1ffc3f587ed0bda) (w 0x13cc00288031382 0x260128003000e 0x9c4f283c70995 0x177440a400d985e)) (q (w 0x14c41f0401993ba 0x272440882a106e6 0x21543f687cb0256 0x269400c84ca8037) (w 0x211c00a8885168a 0x31740e3801b10e6 0x1f2c42a85f50046 0x155c03f40198c3a)))) (q (q (q (w 0x28542d682d90d2a 0x21f416b82d50896 0x266c525801902fe 0xcc3e5867b0256) (w 0x12d442a87ed1926 0x279414940198c3a 0x3415386190a4a 0x18da00dc61d1392)) (q (w 0x14c417789a50162 0x1b0415b86bb05b2 0x20043a789130186 0x6343e481150d12) (w 0x13cc405885f0fd6 0x274344403384b6 0x2d146388224809b 0x5422e880506c6))) (q (q (w 0x1343f987c1025a 0x1ac44ca82d30b5e 0x25646b086c11226 0x1d2c2bb8636802b) (w 0xb7c2988b45134a 0x211c019801505b2 0x845de85fb0036 0x18742fa802301fe)) (q (w 0x3d44ee40158032 0xce00289e50996 0x216c43288010895 0x1ff2026c7eb031a) (w 0x1b0410789130dee 0x15612d8d6112d6 0x1f6c3e8809d0895 0x256402a82df0f82))))))))) (q (q (q (q (q (q (q (w 0x13646138033009a 0x1c30e8019002a 0x242fa8023004a 0xcc44f04015800a) (w 0x147439586db098a 0xf46408041007e 0x268432b87450156 0x203c3f687850776)) (q (w 0x12a00cc02310aa 0x1bcc3a7805d1282 0x1fac3c181150776 0x8c003880b10be) (w 0xce63f890b0bea 0x145f081b30021 0x24ca008c0070012 0x244267403d813e))) (q (q (w 0xf4008403f89a6 0x17d40118c5d1392 0x1642008c007000a 0x1b043a2893f14f2) (w 0x8c54c80d6807b 0x1e42020cc7f0bea 0x255c00887fd1342 0xf449489d50082)) (q (w 0x67c04f8aa70ac6 0x31fc00c8033007e 0x3fc01080151216 0x1c27985f50046) (w 0x1401280090bf6 0x1ec07c8770802b 0xeb401e89290e66 0x2ec26581cd04b6)))) (q (q (q (w 0x1b840fa802b0e3e 0x13cc20e801d0da2 0x9400485fb000e 0x7d200cc015000a) (w 0x1d6c3e5401d80d2 0x21543f687a702fe 0x1b3c04e80e48043 0x20142c18a5c8067)) (q (w 0x176c01987fd07b6 0x1b0436389131412 0x14c4010825b1ac2 0x7400c80230796) (w 0x1c0048025002a 0x18741e18021800a 0x25c44154033800a 0x1d747198989024a))) (q (q (w 0x1e140bf887d0776 0x1425a88550fda 0xfe63f890b08a6 0x24a44ea871d00c1) (w 0x64011803d1226 0xcc01f8c7f1216 0x1c0048015003a 0x67a01ec025000a)) (q (w 0x132c24789e50472 0x1c01e83ad09a6 0xce01980050012 0x1bcc3a786a10125) (w 0x1e0c43281a50cfe 0xf663f885f0bb6 0xfe165819d019d 0x324c43981a910f9))))) (q (q (q (q (w 0x82020c8550fda 0x14004861d007e 0x20042d04021802a 0x1964298804d0052) (w 0xf2c11e80210082 0x2400a801d09e6 0xcc0128005000e 0x8e40cc83348053)) (q (w 0xf433b80e0807f 0xfc1618c7f04b6 0x8c1e5823d0052 0xcc020825b0032) (w 0x540028009003a 0x8463f800709e6 0x242c08f4015804a 0x1c002801b0022))) (q (q (w 0x9440687ff0012 0x462fa8023002a 0x322406680ed1b35 0x1c002861d001a) (w 0x8c40687ff10ce 0x540088d8f0bea 0x193402e400d804a 0x22c40ef86f30d46)) (q (w 0x132c1d6800d0f26 0x363c26c8c2713ca 0x1c2fa80230022 0x20343ff80050012) (w 0x3222006c015004a 0x227405487930c3a 0xf2c6c788fd05c2 0x1c002800d003a)))) (q (q (q (w 0x1ffc433887f0012 0x3600a8025101a 0x23f456689a50469 0x1f741818037056a) (w 0x266c43f861d019a 0x1b0433d89b713b2 0x211c43380a71226 0x23c40fa85f50046)) (q (w 0x9440686650896 0x5400487ff116e 0x260068007000a 0x23f474c83970361) (w 0x141c63b8aa712f2 0x211c004890b023e 0x1b040fa85f50046 0x29c225891311e2))) (q (q (w 0x203400688b70cca 0x21fc43387ff004a 0x160028007002a 0x14003c00f1381) (w 0x17dc0ad40098006 0x460028063001b 0x1a9c04a84171025 0x4400ac9fd010a)) (q (w 0x46002800902e2 0x286468f8a810645 0x6540bd84d30596 0x66002800902e2) (w 0x1400dc5f500c5 0x154c10c80a0803b 0x31f458782410e52 0x5c403484db0016)))))) (q (q (q (q (q (w 0x142c28783928017 0x26cc3a28955039e 0x83c2ec873b0e66 0x8600284b11d66) (w 0x24440ed80d309d5 0x84574863d09ae 0x12c4156800f0676 0x3e0028eb30bb2)) (q (w 0x3c07e80470241 0xb419180890016 0x9400e80eb0472 0x5c433482ad0596) (w 0x1400481870022 0x5c400c80150032 0x1402002c0050012 0xfb40e840098006))) (q (q (w 0x27042ff846b0f2a 0x1fac401880505c2 0x2e00187f50fda 0xac4cb84351935) (w 0x331c00589c103f6 0x39c06e85290012 0x270a004c0050006 0x326c25d8035128e)) (q (w 0x3f4023811919ba 0x1407380dd0012 0x32a004c0031006 0x326c2f180e9075a) (w 0xac2568997086a 0x3334005c00b03f6 0x1fd431c88030bda 0x1407389c1025e)))) (q (q (q (w 0x270462e80090006 0x2702004c00301ce 0x142f68ccd0016 0x1fd431c80e71006) (w 0xc00481970336 0xc07389c118ba 0x201418b843c8013 0x1fcc16c82e1004e)) (q (w 0x2664107862f113a 0x8c08085ed1a52 0x14a43fa83b90be2 0x39c3f58803000a) (w 0x1fb4012825918fe 0x2e00180090efe 0x333436089290b79 0x31fc0058215142e))) (q (q (w 0x200c004877f004a 0x1352004c0030fda 0x245c4ac400b833a 0x130432484f8801f) (w 0x2b7c18186070572 0x94412a897f0d82 0xb544b586b70d62 0x1dfc00587f5001e)) (q (w 0x34a4080820f113a 0x200c00285ed1382 0x1f0416f87f70fca 0x2e00187eb0fda) (w 0x171c03b846b03c1 0x83c16a812512b2 0x3334358897f1a52 0x1b0436485ed1382))))) (q (q (q (q (w 0x39c00582150f8a 0x243e082df004a 0xc3f687eb1006 0xd1a001c003000e) (w 0x37c01140078596 0x2643d82cb0bee 0xe2005c0050002 0x24002400f8202)) (q (w 0x3e165800e8013 0x17dc05f802d01c5 0x3c0118375129e 0x24165862d13b6) (w 0x1400180250016 0x2e29583ea8013 0x132c30689a90946 0x40c057400f800a))) (q (q (w 0x461f681431022 0x51450a801310f9 0x266c37780110f96 0x4940b5867b0cfe) (w 0x17046498855015a 0x17cc0338885100e 0x94000800510f6 0x112404c40118006)) (q (w 0x130417383af0766 0xd344cd89b70e2a 0x19ec48981f908e2 0x4402282f510e6) (w 0x16242f98067110a 0x21dc42a85fb000a 0x243d38c9310ea 0xc012800110f6)))) (q (q (q (w 0x46000887b018a 0x38c306848d0015 0x2e00283e3139a 0x21ec00580bf00a5) (w 0x183463980648017 0x1b0405a88db11de 0x29c225891311ce 0x218c00588b3125a)) (q (w 0x137c2f9809d10f6 0x2f34676400b800a 0x18640768049056a 0xac29d8531122e) (w 0x19c2cf872f001e 0x9400280030016 0x564a7800b8022 0x13c3c78c731155))) (q (q (w 0x1b0443180150c3a 0x21ec3da82c71226 0x2401280110bee 0x67a00cc00b0046) (w 0x189c05f801907ce 0x17dc43d80050006 0x2c01180250022 0x7bc03e40098012)) (q (w 0x2c00a800906ea 0x2600180050022 0x1e3ce8d21000d 0x19c00988eb0e25) (w 0x2e4038003000a 0x1b0412882550309 0x1adc3588b4912fe 0x9b404d82d1024a))))))) (q (q (q (q (q (w 0xa443fe838f041e 0x1c3fb87e50016 0x19c40282e1004a 0x143fd87f50be6) (w 0x243f687eb0006 0x11241d780588017 0xa745758a21089a 0xfda008c2e101b6)) (q (w 0x1d1c22684490ace 0xb8412889a7105e 0x93c2ab821a8027 0x31cc63b86250efe) (w 0x1c8438b86cb136e 0xaec15b801302ba 0x1f942c485390022 0x1ab2008c2e10fee))) (q (q (w 0xb8406d8a210892 0xadc0098c12802b 0x283c06480150576 0x1ff4256820f1462) (w 0x1fcc29980970022 0x170440282e10016 0x17ec3fa85f300ce 0x1fec3f687f70fd6)) (q (w 0xc0048025000e 0x17cc3fd400b800a 0xad42e2803a8023 0x67c30c8611135a) (w 0x3c29d8c9b05c2 0x21c402f88050c1a 0x44033859f0e5e 0x1c083800b0c5a)))) (q (q (q (w 0x243f687eb000a 0x1e00485b70006 0x351c67580570fd1 0x93c73d8043180e) (w 0x30428f8973196a 0x14359808d000a 0xc00380251926 0x36427085a28013)) (q (w 0xd3443989c9002e 0x71c19c8809075a 0x1435988850a3e 0x70408981288017) (w 0x1a8c326897f02d6 0x5fc63d81cf049a 0x8b43d3800b09b2 0x21d46498009110a))) (q (q (w 0x1428f880f10ee 0xc00380250146 0x42c02040098002 0x21d403984f3000a) (w 0x1400480250002 0x1592000c0070006 0x16cc31683830afa 0xf140b640098a3e)) (q (w 0x10cc21780ed064a 0x132c28283ad1862 0x400480250ff2 0xc40028003000e) (w 0x1ecc4e681a28013 0x1c00180010012 0x7c5ea4001800a 0x24cc06c4009800a))))) (q (q (q (w 0x2e28f83391392 0x3e26c80d518f5 0x120c3ca800b0f81 0x2e40287f515a2) (w 0x10bc62f832501a1 0x14141d68c31056a 0x1fe400584cb14ce 0x244028e21001e)) (q (w 0xc0038005004a 0x2600087ed0fd6 0x1dfc66e81ab1569 0x5d440282e1113a) (w 0x34a42ea8025041e 0x43f587ed0012 0x60018005000e 0x14402f40078036))) (q (w 0x5c400281950312 0x44406e85648013 0x4bc334800d0baa 0x18c0048007005e) (w 0x14001800102e2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h39 h59 h91 h95 h97 h108
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3978 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1010 82),(R u34 Z2125 34),(R u59 Z3075 59)⟩,⟨⟨Z276,(R Z4076 u96 96),Z276,Z276⟩,(R u18 Z1297 18),Z2344,Z3465⟩,⟨⟨(R u91 Z548 91),Z4166,(R u91 Z548 91),(R u91 Z548 91)⟩,(R (R Z1628 u31 31) u64 64),Z2630,Z3725⟩,⟨Z785,(R u34 Z1911 34),Z2799,(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R u59 Z2178 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4118,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,(R u91 Z1369 91),Z2370,Z3540⟩,⟨(R Z616 u108 108),(R u98 Z1742 98),Z2679,Z3764⟩,⟨(R (R Z826 u79 79) u96 96),Z1955,Z2912,Z3921⟩⟩,⟨⟨⟨Z159,(R Z4024 u87 87),Z159,Z159⟩,(R u82 Z1121 82),Z2229,Z3321⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1418 u27 27),(R (R Z2458 u47 47) u64 64),Z3614⟩,⟨Z651,(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u82 Z903 82),Z2028,(R Z2962 u123 123),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4058 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1200,(R (R Z2323 u111 111) u125 125),Z3422⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,Z1504,(R Z2539 u97 97),Z3653⟩,⟨Z720,(R Z1850 u108 108),Z2762,Z3856⟩,⟨Z970,Z2088,Z3007,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1023,(R u34 Z2132 34),Z3085⟩,⟨⟨Z288,Z4083,Z288,Z288⟩,(R u18 Z1305 18),Z2356,Z3491⟩,⟨Z568,(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3735⟩,⟨Z789,(R u34 Z1922 34),Z2859,Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u59 Z2190 59),Z3220⟩,⟨⟨Z377,Z4122,Z377,Z377⟩,(R u91 Z1375 91),Z2376,Z3555⟩,⟨Z620,(R u39 Z1752 39),Z2683,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2922,Z3926⟩⟩,⟨⟨⟨Z173,(R Z4028 u87 87),Z173,Z173⟩,(R (R Z1153 u31 31) u55 55),Z2236,Z3328⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1429 91),Z2476,Z3618⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1810 34),Z2733,Z3829⟩,⟨(R u82 Z912 82),Z2053,Z2972,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4062 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2328 u111 111) u125 125),Z3434⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,Z1510,(R u34 (R u18 Z2561 18) 34),Z3670⟩,⟨(R (R Z747 u31 31) u47 47),(R u39 Z1868 39),Z2776,Z3866⟩,⟨(R u18 Z974 18),Z2096,Z3016,(R (R Z3963 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3988 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,(R u98 Z2148 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u39 Z309 39),Z4095,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1322 82),Z2361,Z3498⟩,⟨Z588,(R u34 Z1719 34),Z2652,Z3745⟩,⟨Z794,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),(R (R Z2218 u108 108) u111 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,(R u95 (R u91 Z1384 91) 95),Z2380,Z3589⟩,⟨Z625,Z1770,Z2693,Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2014 39),Z2932,Z3932⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4032 u87 87),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1184,Z2247,Z3341⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3633⟩,⟨Z700,(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125),Z3841⟩,⟨Z924,Z2057,Z2992,Z3951⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4068 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,Z2332,Z3451⟩,⟨⟨Z517,Z4158,Z517,Z517⟩,Z1515,(R u98 (R u82 Z2587 82) 98),Z3686⟩,⟨Z777,Z1888,Z2782,Z3875⟩,⟨(R u18 Z984 18),Z2106,(R u63 (R u59 Z3024 59) 63),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3997,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1059,(R u98 Z2163 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z317,Z4114,Z317,Z317⟩,(R u82 Z1329 82),Z2365,Z3519⟩,⟨Z612,(R u98 Z1736 98),Z2665,Z3760⟩,⟨Z816,(R u98 Z1944 98),(R Z2908 u119 119),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4018 u87 87) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1114 82),(R (R Z2222 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,Z1407,Z2448,Z3596⟩,⟨Z632,Z1792,Z2700,Z3808⟩,⟨(R u18 Z894 18),(R u39 Z2020 39),Z2948,Z3936⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4054 u93 93),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1190,(R (R Z2299 u47 47) u61 61),Z3395⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1500,Z2512,Z3641⟩,⟨Z712,(R u98 Z1829 98),Z2755,Z3850⟩,⟨(R u91 Z952 91),Z2064,Z2998,Z3955⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4072 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1286 u93 93),Z2339,Z3460⟩,⟨⟨(R Z536 u27 27),Z4162,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1546,(R u59 Z2608 59),Z3704⟩,⟨Z781,(R (R Z1901 u97 97) u103 103),Z2789,Z3881⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),(R u59 (R Z3042 u27 27) 59),(R Z3974 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3979 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1011 82),(R u34 Z2126 34),(R u59 Z3079 59)⟩,⟨⟨Z277,(R Z4077 u96 96),Z277,Z277⟩,(R u18 Z1299 18),Z2345,Z3467⟩,⟨⟨(R u91 Z554 91),Z4167,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1629 u31 31) u64 64),Z2636,Z3726⟩,⟨Z786,(R u34 Z1916 34),Z2802,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R u59 Z2180 59),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4119,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,(R u91 Z1370 91),Z2371,Z3542⟩,⟨(R Z617 u108 108),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3765⟩,⟨(R (R Z828 u79 79) u96 96),(R u39 Z1962 39),(R u59 Z2914 59),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4025 u87 87),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1126,Z2230,Z3323⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1423 91),(R (R Z2459 u47 47) u64 64),Z3615⟩,⟨Z653,(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u82 Z906 82),Z2031,(R (R Z2964 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4059 u93 93),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1202,(R Z2324 u111 111),Z3424⟩,⟨⟨(R Z483 u2 2),Z4151,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1506,(R u34 (R u18 Z2551 18) 34),Z3661⟩,⟨Z721,Z1852,Z2767,Z3857⟩,⟨(R u18 Z971 18),Z2091,Z3010,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3985 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1025,(R u34 Z2134 34),Z3091⟩,⟨⟨Z300,Z4085,Z300,Z300⟩,(R u18 Z1306 18),Z2357,Z3493⟩,⟨Z574,(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3738⟩,⟨Z791,(R u34 Z1924 34),(R (R Z2880 u55 55) u64 64),Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4010,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),(R Z2192 u47 47),Z3221⟩,⟨⟨Z378,Z4123,Z378,Z378⟩,(R u95 (R u91 Z1378 91) 95),Z2377,Z3560⟩,⟨Z621,(R u39 Z1753 39),Z2690,Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u59 Z2926 59),Z3929⟩⟩,⟨⟨⟨Z176,(R Z4029 u87 87),Z176,Z176⟩,(R (R Z1154 u31 31) u55 55),Z2240,Z3335⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1430 91),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3619⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z1811 34),Z2736,Z3830⟩,⟨(R u82 Z914 82),Z2054,Z2977,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4063 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1230 u87 87) u96 96),Z2329,Z3439⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1512,(R u98 (R u82 Z2577 82) 98),Z3680⟩,⟨(R (R Z748 u31 31) u47 47),Z1877,Z2778,Z3868⟩,⟨(R u18 Z981 18),Z2100,Z3017,(R (R Z3965 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4097,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1323 82),Z2362,Z3500⟩,⟨Z590,(R u34 Z1720 34),Z2653,Z3756⟩,⟨Z796,(R u98 Z1938 98),Z2897,Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R (R u91 Z1391 91) u123 123),Z2381,Z3591⟩,⟨Z628,Z1780,Z2696,Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2016 39),(R Z2937 u61 61),Z3933⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4033 u87 87),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,Z2276,Z3351⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1470 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3635⟩,⟨Z701,Z1824,(R Z2751 u125 125),Z3847⟩,⟨Z936,(R Z2058 u103 103),Z2994,Z3952⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4069 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1259 u27 27),Z2333,Z3452⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,Z1516,Z2594,Z3688⟩,⟨Z778,Z1898,Z2783,Z3877⟩,⟨(R u18 Z985 18),Z2109,(R u63 (R u59 Z3029 59) 63),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3998,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1070 u87 87) u93 93),(R Z2166 u108 108),Z3177⟩,⟨⟨(R u39 Z318 39),Z4115,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1332 82),Z2367,Z3521⟩,⟨(R Z613 u108 108),(R u98 Z1737 98),Z2670,Z3761⟩,⟨Z818,(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨Z141,(R (R Z4019 u87 87) u96 96),Z141,Z141⟩,(R u82 Z1115 82),Z2224,Z3317⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,Z1411,Z2450,Z3602⟩,⟨Z633,(R (R Z1794 u97 97) u103 103),Z2706,Z3809⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2021 39),(R (R Z2959 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4055 u93 93),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1191,(R (R Z2300 u47 47) u61 61),Z3397⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1501,Z2525,Z3642⟩,⟨Z715,(R u98 Z1837 98),Z2756,Z3852⟩,⟨Z953,Z2065,Z3001,Z3956⟩⟩,⟨⟨⟨Z244,(R Z4073 u96 96),Z244,Z244⟩,Z1288,Z2341,Z3462⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R (R Z1547 u93 93) u96 96),(R u59 Z2609 59),Z3706⟩,⟨Z782,Z1905,Z2793,Z3895⟩,⟨(R u82 Z1007 82),(R Z2115 u97 97),Z3071,(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3980 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1012 82),(R u34 Z2128 34),(R u59 Z3080 59)⟩,⟨⟨Z281,(R Z4078 u96 96),Z281,Z281⟩,(R u18 Z1302 18),Z2351,Z3488⟩,⟨(R u91 Z558 91),(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3729⟩,⟨Z787,(R u34 Z1917 34),Z2804,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R u59 Z2184 59),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,(R u95 (R u91 Z1372 91) 95),Z2374,Z3543⟩,⟨Z618,Z1746,Z2681,Z3767⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u59 Z2915 59),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4026 u87 87),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1132,Z2232,Z3325⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1424 91),(R (R Z2460 u47 47) u64 64),Z3616⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u82 Z907 82),Z2051,Z2965,Z3942⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4060 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1224,(R (R Z2325 u111 111) u125 125),Z3427⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1507,(R u34 (R u18 Z2557 18) 34),Z3663⟩,⟨Z722,(R u39 Z1854 39),Z2768,Z3860⟩,⟨(R u18 Z972 18),Z2093,Z3013,(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3986 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u34 Z2135 34),(R Z3097 u64 64)⟩,⟨⟨(R u39 Z307 39),Z4091,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1316 82),Z2358,Z3495⟩,⟨Z575,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3739⟩,⟨Z792,(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64),Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1095 18),Z2211,Z3222⟩,⟨⟨Z395,Z4124,Z395,Z395⟩,(R u95 (R u91 Z1379 91) 95),Z2378,Z3561⟩,⟨Z622,(R u39 Z1764 39),Z2691,Z3794⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R u59 Z2927 59),Z3930⟩⟩,⟨⟨⟨Z184,(R Z4030 u87 87),Z184,Z184⟩,(R (R Z1155 u31 31) u55 55),Z2241,Z3337⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1436,(R (R Z2483 u108 108) u111 111),Z3620⟩,⟨Z694,(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125),Z3831⟩,⟨(R u82 (R Z916 u66 66) 82),Z2055,Z2978,Z3947⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4064 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2330,Z3445⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,Z1513,(R u98 (R u82 Z2583 82) 98),Z3682⟩,⟨(R (R Z749 u31 31) u47 47),Z1886,Z2779,Z3873⟩,⟨(R u18 Z982 18),Z2102,(R u63 (R u59 Z3019 59) 63),(R (R Z3966 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,(R u98 Z2152 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z314,Z4099,Z314,Z314⟩,(R u82 Z1325 82),Z2363,Z3505⟩,⟨Z591,(R u34 (R Z1729 u2 2) 34),Z2654,Z3758⟩,⟨Z797,(R u98 Z1942 98),(R (R Z2906 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),(R (R Z2220 u108 108) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,Z1394,Z2435,Z3594⟩,⟨Z630,Z1781,Z2697,Z3803⟩,⟨(R u18 Z887 18),(R u39 Z2017 39),Z2946,Z3934⟩⟩,⟨⟨⟨Z194,(R (R Z4050 u93 93) u96 96),Z194,Z194⟩,Z1187,Z2285,Z3372⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2487 u108 108) u128 128),Z3637⟩,⟨Z703,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3848⟩,⟨(R Z941 u27 27),(R Z2059 u103 103),Z2995,Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4070 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1265 91),Z2335,Z3456⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1525,(R u59 Z2602 59),Z3697⟩,⟨Z779,(R (R Z1899 u97 97) u103 103),Z2787,Z3878⟩,⟨(R u82 Z997 82),(R Z2111 u97 97),(R u63 (R u59 Z3030 59) 63),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z2170,Z3197⟩,⟨⟨(R u39 Z320 39),Z4116,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1334 82),Z2368,Z3536⟩,⟨(R Z614 u108 108),(R u98 Z1739 98),Z2671,Z3762⟩,⟨Z821,(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z146,(R Z4020 u87 87),Z146,Z146⟩,(R u82 Z1119 82),Z2227,Z3318⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1412,Z2453,Z3604⟩,⟨Z634,(R (R Z1795 u97 97) u103 103),Z2710,Z3813⟩,⟨(R u82 Z901 82),Z2025,(R (R Z2960 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4056 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,(R (R Z2302 u47 47) u61 61),Z3399⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1502,(R Z2537 u97 97),Z3644⟩,⟨Z718,(R u98 Z1838 98),Z2757,Z3854⟩,⟨(R u91 Z963 91),Z2077,Z3003,Z3957⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4074 u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1290 18),Z2342,Z3463⟩,⟨⟨(R u91 Z546 91),Z4164,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1548 u93 93) u96 96),(R u59 Z2614 59),Z3719⟩,⟨Z783,(R u34 Z1906 34),Z2794,Z3896⟩,⟨(R u82 Z1008 82),Z2117,(R u59 Z3073 59),(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3981 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1021,(R u34 Z2131 34),(R u59 Z3081 59)⟩,⟨⟨Z287,Z4081,Z287,Z287⟩,(R u18 Z1303 18),Z2354,Z3489⟩,⟨Z565,(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3733⟩,⟨Z788,(R u34 Z1918 34),Z2805,Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u59 Z2186 59),(R Z3203 u64 64)⟩,⟨⟨Z361,Z4121,Z361,Z361⟩,(R u95 (R u91 Z1373 91) 95),Z2375,Z3553⟩,⟨Z619,(R u39 Z1751 39),Z2682,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u59 Z2916 59),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z172,(R Z4027 u87 87),Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),Z2235,Z3327⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1428 91),(R Z2461 u64 64),Z3617⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1803 34),Z2732,Z3827⟩,⟨(R u82 Z910 82),Z2052,Z2966,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4061 u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1227,(R (R Z2326 u111 111) u125 125),Z3432⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1509,(R u34 (R u18 Z2560 18) 34),Z3668⟩,⟨Z723,(R u39 Z1866 39),Z2773,Z3861⟩,⟨(R u18 Z973 18),Z2094,Z3015,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3987 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u34 Z2137 34),Z3112⟩,⟨⟨Z308,Z4093,Z308,Z308⟩,(R u82 Z1319 82),Z2359,Z3496⟩,⟨Z581,(R u34 (R u1 Z1669 1) 34),Z2647,Z3741⟩,⟨Z793,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3223⟩,⟨⟨Z399,Z4125,Z399,Z399⟩,(R u91 Z1381 91),Z2379,Z3582⟩,⟨Z624,(R u39 Z1765 39),Z2692,Z3799⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2013 39),(R u59 Z2928 59),Z3931⟩⟩,⟨⟨⟨Z185,(R Z4031 u87 87),Z185,Z185⟩,Z1182,Z2242,Z3339⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1455,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3632⟩,⟨Z695,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3832⟩,⟨Z917,Z2056,Z2989,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4065 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1242,Z2331,Z3446⟩,⟨⟨Z513,Z4157,Z513,Z513⟩,Z1514,(R u98 (R u82 Z2586 82) 98),Z3684⟩,⟨(R (R Z750 u31 31) u47 47),Z1887,Z2781,Z3874⟩,⟨(R u18 Z983 18),Z2103,(R u63 (R u59 Z3023 59) 63),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R u98 Z2160 98),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u39 Z315 39),Z4101,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1328 82),Z2364,Z3506⟩,⟨Z597,(R u98 Z1735 98),Z2664,Z3759⟩,⟨Z814,(R u98 Z1943 98),(R (R Z2907 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,Z1406,Z2446,Z3595⟩,⟨Z631,Z1782,Z2699,Z3806⟩,⟨(R u18 Z891 18),(R u39 Z2019 39),Z2947,Z3935⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4051 u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1189,(R (R Z2297 u47 47) u61 61),Z3392⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1473 u31 31) u61 61),Z2488,Z3639⟩,⟨Z704,(R u98 Z1828 98),Z2753,Z3849⟩,⟨(R u91 Z951 91),(R Z2060 u103 103),Z2997,Z3954⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4071 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1277 91),Z2337,Z3458⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,Z1545,(R u59 Z2603 59),Z3703⟩,⟨Z780,(R (R Z1900 u97 97) u103 103),Z2788,Z3879⟩,⟨(R u82 Z999 82),(R Z2112 u97 97),(R u63 (R u59 Z3035 59) 63),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1077 18),(R u59 Z2173 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4117,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R u95 (R u91 Z1368 91) 95),Z2369,Z3538⟩,⟨(R Z615 u108 108),(R u98 Z1740 98),Z2678,Z3763⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1950 98),(R Z2911 u128 128),Z3920⟩⟩,⟨⟨⟨Z158,(R Z4023 u87 87),Z158,Z158⟩,(R u82 Z1120 82),Z2228,Z3319⟩,⟨⟨(R u1 Z411 1),Z4133,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1413,(R (R Z2456 u47 47) u64 64),Z3613⟩,⟨Z643,Z1799,(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨(R u82 Z902 82),Z2026,(R (R Z2961 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4057 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1197,Z2307,Z3417⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1503,(R Z2538 u97 97),Z3651⟩,⟨Z719,(R u98 Z1841 98),Z2761,Z3855⟩,⟨(R Z966 u87 87),Z2083,Z3004,Z3958⟩⟩,⟨⟨⟨Z275,(R Z4075 u96 96),Z275,Z275⟩,(R u18 Z1293 18),Z2343,Z3464⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1617,Z2623,Z3724⟩,⟨Z784,(R u34 Z1910 34),Z2795,(R Z3897 u79 79)⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),(R u59 Z3074 59),(R Z3977 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
