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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044922) (lf 90119) (lf 90119)) (lf 129204227498123) (lf 14430150809) (lf 3178761)) (node (node (lf 2080514063) (lf 131956831289446) (lf 2080514063) (lf 2080514063)) (lf 16443154581) (lf 9298167940976811344028) (lf 3342661)) (node (lf 10330428900450345598984) (lf 1876173) (lf 9150634525732254580904) (lf 3342711)) (node (lf 53330676293657) (lf 183623811121166) (lf 134156727894194) (lf 376862))) (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 1117010369560772760) (lf 3359007)) (node (lf 7674638256168252850316) (lf 12416622745) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 50029859659795) (lf 5436416071) (lf 62129722712109) (lf 9664053264)) (node (lf 1859747) (lf 123709085524113) (lf 139104933028021) (lf 1335342))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 53332555817037) (lf 3195179)) (node (lf 12013756563) (lf 35738222026781) (lf 7047274535) (lf 3539297)) (node (lf 103914654638235) (lf 7181393995) (lf 139104127393965) (lf 10939990040)) (node (lf 10847144904496058220550) (lf 120410953375891) (lf 8121032761) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 3825639475) (lf 139103322218715) (lf 3473723)) (node (lf 47830836371475) (lf 1441187618913452064) (lf 62129454243881) (lf 3260781)) (node (lf 18144022470673) (lf 7315496973) (lf 132506990543024) (lf 10469269532)) (node (lf 11342766217) (lf 1810645) (lf 139104597278908) (lf 1876014)))) (node (node (node (node (lf 9518817198302440800262) (lf 548928) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 16711868617) (lf 3490065)) (node (node (lf 3154239499) (lf 131957099724906) (lf 3154239499) (lf 3154239499)) (lf 1515687) (lf 1843297) (lf 3375433)) (node (lf 10268876937) (lf 5839069255) (lf 1630362445917470794) (lf 3219847)) (node (lf 123705863938193) (lf 7583965261) (lf 68727597867123) (lf 14362001438))) (node (node (node (lf 13355786375) (lf 15704342595) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 1558296054712647754) (lf 3490079)) (node (lf 1812111379) (lf 16711622809) (lf 1089999767986790562) (lf 3391835)) (node (lf 50031738707987) (lf 12101532530700077023240) (lf 110016382146554406048989228) (lf 119856431841296)) (node (lf 1417379) (lf 1080978823225868432) (lf 9298262528114529304756) (lf 1335360))) (node (node (node (lf 900812294652502150) (lf 14630559834) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030833297) (lf 51133398294557) (lf 3359023)) (node (lf 15944596496403) (lf 68723570860061) (lf 128108608643271) (lf 3309923)) (node (lf 8117288054694580748428) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 117657945423896)) (node (lf 15503515783) (lf 1089988771796639890) (lf 16712016057) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 15435874405) (lf 13624500363) (lf 13624500363)) (lf 3825639445) (lf 139103053766861) (lf 3350935)) (node (lf 118207768879251) (lf 614467) (lf 108807456308923179341512744) (lf 3408241)) (node (lf 35736342749209) (lf 13758980237) (lf 7852679267) (lf 10469531676)) (node (lf 15637815465) (lf 16443416725) (lf 3162371) (lf 16241279022)))) (node (node (node (node (lf 1204363) (lf 827456) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 15101239449) (lf 3277079)) (node (node (lf 3154370575) (lf 133057014022256) (lf 3154370575) (lf 3154370575)) (lf 101167016493206) (lf 1585320401323032608) (lf 3342667)) (node (lf 6789122479188201341064) (lf 6912794631) (lf 130307900334283) (lf 3473789)) (node (lf 123156108083344) (lf 6510223377) (lf 112434528969722038816768052) (lf 1875998))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 121510733439179) (lf 3227941)) (node (lf 5570224147) (lf 33539064422427) (lf 958565) (lf 3244381)) (node (lf 120407060603019) (lf 13490512009) (lf 132507057873101) (lf 128652524994576)) (node (lf 1876137) (lf 50033618214931) (lf 991319) (lf 14630469667))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 68725987057749) (lf 3522863)) (node (lf 86321931657363) (lf 68723839311901) (lf 127558852821190) (lf 3309929)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 1657386792527921200) (lf 15369175064)) (node (lf 3825541159) (lf 7852433491) (lf 1711436585663037500) (lf 16912769148))) (node (node (node (lf 95117487743115) (lf 16108003440) (lf 95117487743115) (lf 95117487743115)) (lf 7852171285) (lf 123709890928797) (lf 3473729)) (node (lf 14429642899) (lf 630851) (lf 132506789404841) (lf 3539313)) (node (lf 53330676293663) (lf 15906611405) (lf 7718330451) (lf 126454307012636)) (node (lf 32438747504683) (lf 5839052823) (lf 3260675) (lf 548922)))) (node (node (node (node (lf 1006706695) (lf 16107044928) (lf 1006706695) (lf 1006706695)) (lf 11611234445) (lf 16711950489) (lf 3277083)) (node (node (lf 82209907429036952849072136) (lf 138554706460786) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737953443865) (lf 15101206689) (lf 3490127)) (node (lf 50029859676187) (lf 127008023044231) (lf 129758144315562) (lf 83572547584016)) (node (lf 811043) (lf 132506252353741) (lf 139104664576213) (lf 16241279006))) (node (node (node (lf 40133852209159) (lf 15369683030) (lf 40133852209159) (lf 40133852209159)) (lf 35737416622121) (lf 120960977551514) (lf 3162407)) (node (lf 10403094675) (lf 1414162721943142426) (lf 2007269) (lf 3440993)) (node (lf 119857170497674) (lf 1908937) (lf 130307900154029) (lf 138548129792016)) (node (lf 1026919682631073954) (lf 133605092925651) (lf 1684412238985478230) (lf 1876131))) (node (node (node (lf 10403029131) (lf 15033213024) (lf 10403029131) (lf 10403029131)) (lf 16308936883) (lf 68725987057693) (lf 3326259)) (node (lf 1237015) (lf 103915929829532) (lf 127008761233574) (lf 3457387)) (node (lf 1288047087694561294) (lf 1679437) (lf 132507057660081) (lf 133051108442136)) (node (lf 7046832169) (lf 1745107) (lf 139104664395965) (lf 14362001454))) (node (node (node (lf 112711552868493) (lf 16644874360) (lf 112711552868493) (lf 112711552868493)) (lf 12416622741) (lf 139103053717661) (lf 3178821)) (node (lf 31337759301641) (lf 1679561) (lf 136905372803273) (lf 3211639)) (node (lf 53328528777233) (lf 5436432455) (lf 134706483716307) (lf 136349911810076)) (node (lf 58827831861259) (lf 14430036119) (lf 3482023) (lf 827450))))) (node (node (node (node (node (lf 155655) (lf 16241279034) (lf 155655) (lf 155655)) (lf 94569476931722) (lf 15101255881) (lf 3178765)) (node (node (lf 3154255887) (lf 133056342933606) (lf 3154255887) (lf 3154255887)) (lf 9002857885867424759956) (lf 9298167940976811278492) (lf 3162439)) (node (lf 10330428900450345582600) (lf 1876181) (lf 9150666052578913616040) (lf 3424633)) (node (lf 53330676293649) (lf 183623408467982) (lf 134156727763122) (lf 475166))) (node (node (node (lf 2617434119) (lf 14630469699) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 1117015867118911640) (lf 3408159)) (node (lf 7674638256168252850312) (lf 16711622837) (lf 133606435250403) (lf 3424599)) (node (lf 32437673615371) (lf 7047028807) (lf 68726792478765) (lf 9664151568)) (node (lf 434217) (lf 132505178546321) (lf 139104664330421) (lf 475171))) (node (node (node (lf 92919001325703) (lf 136353804124246) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446957) (lf 68725987057755) (lf 3244331)) (node (lf 14161240211) (lf 68723839311931) (lf 6913024071) (lf 3162467)) (node (lf 103914386186389) (lf 6107521035) (lf 9298240007368016167084) (lf 10200924184)) (node (lf 11342766215) (lf 133605092909203) (lf 1693419988130267192) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 4094074931) (lf 123709890977949) (lf 3506491)) (node (lf 47830836371463) (lf 1441187618913386528) (lf 66528037642313) (lf 3342701)) (node (lf 35736342749213) (lf 14027432139) (lf 132506722107568) (lf 10469359644)) (node (lf 15637749927) (lf 2007253) (lf 139104060407996) (lf 15435874350)))) (node (node (node (node (lf 1138823) (lf 14362001472) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 14430052505) (lf 3522833)) (node (node (lf 25840603750407) (lf 133056611369066) (lf 25840603750407) (lf 25840603750407)) (lf 1466535) (lf 53332555735073) (lf 3424585)) (node (lf 12416393365) (lf 6912811079) (lf 1630362445917470762) (lf 3375485)) (node (lf 123705863905425) (lf 6510223433) (lf 68727329415221) (lf 14630469662))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 1558296054712647706) (lf 3522847)) (node (lf 5570207763) (lf 136901614280857) (lf 827491) (lf 3473755)) (node (lf 50031738707979) (lf 14027399367) (lf 110016824868412175078228012) (lf 123154966773776)) (node (lf 1482915) (lf 1728595) (lf 9298276040562678857908) (lf 1335363))) (node (node (node (lf 1138699) (lf 15369715802) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 68725718605901) (lf 3408175)) (node (lf 29139004497941) (lf 35738221977629) (lf 128108608643239) (lf 3342691)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 1974385) (lf 119856968712216)) (node (lf 1035920284480454790) (lf 1089990970819895442) (lf 136905574121656) (lf 16643981347))) (node (node (node (lf 9887797121270329483274) (lf 15436914790) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7852204085) (lf 121510733389981) (lf 3375425)) (node (lf 10268893319) (lf 680003) (lf 108807751456828358694338600) (lf 3457393)) (node (lf 53328528793625) (lf 14832771277) (lf 7852679251) (lf 117658213859356)) (node (lf 15637749897) (lf 1761367) (lf 3187075) (lf 16643981358)))) (node (node (node (node (lf 1335435) (lf 1876032) (lf 1335435) (lf 1335435)) (lf 7315234829) (lf 16711852185) (lf 3375385)) (node (node (lf 9597698182) (lf 136355548954736) (lf 9597698182) (lf 9597698182)) (lf 1515577) (lf 193520556703776) (lf 3359055)) (node (lf 1269787) (lf 98531217821732469624815622) (lf 130307900137643) (lf 3506557)) (node (lf 319523) (lf 7583965201) (lf 139104933028083) (lf 15435874334))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 120960977617098) (lf 3260709)) (node (lf 3422773267) (lf 1414163272303001642) (lf 1876195) (lf 3318163)) (node (lf 85772310036618) (lf 1712329) (lf 132507057873069) (lf 131951059927056)) (node (lf 1482925) (lf 63228026183699) (lf 942183) (lf 14631067738))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 53332555767837) (lf 3162419)) (node (lf 99516339658901) (lf 95509714816837451367415836) (lf 127558852821158) (lf 3342697)) (node (lf 18144022454287) (lf 119860459298954) (lf 1657386792527724592) (lf 126454038577176)) (node (lf 7046766631) (lf 7852499029) (lf 1711436585662906428) (lf 475182))) (node (node (node (lf 112709673787531) (lf 16241279077) (lf 112709673787531) (lf 112709673787531)) (lf 12685058227) (lf 139103322218701) (lf 3506497)) (node (lf 14429642887) (lf 696387) (lf 136904835915977) (lf 3277173)) (node (lf 35736342732825) (lf 14832738445) (lf 7718330419) (lf 128653330300956)) (node (lf 58827831877675) (lf 1540278906820018198) (lf 3293443) (lf 14362001466)))) (node (node (node (node (lf 4764803079) (lf 16241279040) (lf 4764803079) (lf 4764803079)) (lf 15906218155) (lf 16711753881) (lf 3375389)) (node (node (lf 6493974569610265067656) (lf 138555109113976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 66524816023593) (lf 123709823778976) (lf 3539279)) (node (lf 32437539397651) (lf 117661167575174) (lf 129207784521898) (lf 85771570872336)) (node (lf 1368227) (lf 123709085556881) (lf 139104664576181) (lf 16643981342))) (node (node (node (lf 40134926082057) (lf 126458199326806) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 120410617757850) (lf 3211559)) (node (lf 10403111059) (lf 1548349) (lf 1892455) (lf 3473761)) (node (lf 85835946946058649289785356) (lf 1646729) (lf 139104396091597) (lf 85772107743256)) (node (lf 1368103) (lf 133605361361107) (lf 2039929) (lf 15435874339))) (node (node (node (lf 11476770955) (lf 15369764960) (lf 11476770955) (lf 11476770955)) (lf 16308920467) (lf 105180088500219139439820828) (lf 3211577)) (node (lf 17044108140563) (lf 138551150149804) (lf 1908841) (lf 3506539)) (node (lf 1288046537603203086) (lf 6241755211) (lf 132506990739664) (lf 136349643374616)) (node (lf 3825541129) (lf 14832804051) (lf 139104127525053) (lf 14630469678))) (node (node (node (lf 1171471) (lf 16912449637) (lf 1171471) (lf 1171471)) (lf 16443187381) (lf 139103053652125) (lf 3195205)) (node (lf 31337759285257) (lf 1745097) (lf 136905372803241) (lf 3252619)) (node (lf 53330676293661) (lf 5436432399) (lf 134706483716275) (lf 138548935098396)) (node (lf 90067113590792198824411146) (lf 118211594469526) (lf 3514795) (lf 1876026))))) (node (node (node (node (node (lf 548871) (lf 16643981370) (lf 548871) (lf 548871)) (lf 1417261) (lf 16711950551) (lf 3293453)) (node (node (lf 25840603750411) (lf 136354877866086) (lf 25840603750411) (lf 25840603750411)) (lf 1515699) (lf 9298154428528259072156) (lf 3211591)) (node (lf 10805780631) (lf 125358554317000) (lf 1925227) (lf 3449251)) (node (lf 88521223381137) (lf 1712209) (lf 133605831098546) (lf 524318))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 1794139) (lf 3440927)) (node (lf 7674638256168252833928) (lf 12416524441) (lf 1053968771944571042) (lf 3539287)) (node (lf 50029859659787) (lf 4899528713) (lf 68727060930637) (lf 9664200720)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 9298276040563618513076) (lf 1335354))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 53332555816989) (lf 3309867)) (node (lf 14161436819) (lf 33539064504349) (lf 6913024039) (lf 3195235)) (node (lf 103914654638221) (lf 7181262859) (lf 8855504637150434525356) (lf 10201022488)) (node (lf 15503532199) (lf 133605361344659) (lf 16712114409) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 139103053766869) (lf 3522875)) (node (lf 10256777027746147745798) (lf 1441187618644951072) (lf 66528037642281) (lf 3285391)) (node (lf 53328528793629) (lf 14832738507) (lf 1085497268139327664) (lf 10469457948)) (node (lf 12416589993) (lf 1745045) (lf 1139544861982818492) (lf 15704342574)))) (node (node (node (node (lf 1204359) (lf 14630469696) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 16711868569) (lf 3277077)) (node (node (lf 2080497671) (lf 136355146301546) (lf 2080497671) (lf 2080497671)) (lf 12013854871) (lf 193520556802128) (lf 3162443)) (node (lf 12416458905) (lf 4899528711) (lf 1630362445917274154) (lf 3391869)) (node (lf 88521156264080) (lf 7583965257) (lf 68727597867093) (lf 15033171998))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 1558296054712582170) (lf 3178789)) (node (lf 1812127763) (lf 136901614182553) (lf 860261) (lf 3490139)) (node (lf 85232590957988797898440714) (lf 1646791) (lf 110016824881924623227781164) (lf 15369109520)) (node (lf 1417385) (lf 50033618231379) (lf 991347) (lf 14362001443))) (node (node (node (lf 1812045835) (lf 126458467762266) (lf 1812045835) (lf 1812045835)) (lf 97318323159184) (lf 51133398229021) (lf 3457327)) (node (lf 46731190542357) (lf 68723839311925) (lf 128108608413863) (lf 3178857)) (node (lf 8117414157133615939724) (lf 120410282221707) (lf 62129722695761) (lf 123155503644696)) (node (lf 1384489) (lf 1744981) (lf 2072701) (lf 16644333688))) (node (node (node (lf 9887797121271134789642) (lf 15705350250) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094074901) (lf 139103053766813) (lf 3408193)) (node (lf 118207768879239) (lf 811075) (lf 136905372803303) (lf 3482023)) (node (lf 35736342749201) (lf 15906513101) (lf 7852679219) (lf 119857237147676)) (node (lf 8560118009301034123400) (lf 5839151175) (lf 3195139) (lf 16912449582)))) (node (node (node (node (lf 1335443) (lf 15435874368) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 16711950537) (lf 3522841)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 35737953542169) (lf 15101305041) (lf 3408207)) (node (lf 17044376608779) (lf 127008023060679) (lf 129758144512202) (lf 3539325)) (node (lf 352291) (lf 62128917192777) (lf 136905641320661) (lf 15704342558))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 990912328639266970) (lf 3309861)) (node (lf 5570256915) (lf 1414163272303001626) (lf 1908965) (lf 3375457)) (node (lf 119857237680274) (lf 15638077641) (lf 139104127639757) (lf 133050571571216)) (node (lf 1876141) (lf 102158438002440724053245970) (lf 942167) (lf 15033172003))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 63225878437907) (lf 68725987057741) (lf 3195187)) (node (lf 117108525703317) (lf 139100905971869) (lf 1044962122311188646) (lf 3359083)) (node (lf 1288047087694594070) (lf 128656552321162) (lf 1657386792259289136) (lf 128653061865496)) (node (lf 3825606697) (lf 6241820693) (lf 1711436585126035516) (lf 524334))) (node (node (node (lf 95118293082253) (lf 16242221170) (lf 95118293082253) (lf 95118293082253)) (lf 16443154611) (lf 123709890863261) (lf 3522881)) (node (lf 963853893275631750) (lf 696393) (lf 136904835915945) (lf 3309941)) (node (lf 53328528777241) (lf 15906480269) (lf 7718199347) (lf 131951865233436)) (node (lf 32438747488267) (lf 14430134471) (lf 3326211) (lf 14630469690)))) (node (node (node (node (lf 1543626759) (lf 16643981376) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 1117015867253227720) (lf 3391773)) (node (lf 7674566190327676371080) (lf 66524816023577) (lf 1859683) (lf 3162451)) (node (lf 50031738724379) (lf 126457260597382) (lf 1941613) (lf 9663922192)) (node (lf 1400995) (lf 132505178579089) (lf 134706483601589) (lf 16912449566))) (node (node (node (lf 9740205152083120300038) (lf 128657222615126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737416622097) (lf 1810525) (lf 3309863)) (node (lf 12013723795) (lf 35738222026805) (lf 7047274595) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 15638012041) (lf 139104396091565) (lf 10200793112)) (node (lf 56628003282983) (lf 133604958691475) (lf 8121131113) (lf 15436374118))) (node (node (node (lf 13624254603) (lf 126458870415456) (lf 13624254603) (lf 13624254603)) (lf 1089970077883973778) (lf 123709890978005) (lf 3359035)) (node (lf 17044108140551) (lf 35738222010417) (lf 66528037642343) (lf 3539307)) (node (lf 1318945) (lf 7315497035) (lf 132506990739632) (lf 138548666662936)) (node (lf 7046897705) (lf 16443416787) (lf 139104597410012) (lf 15033172014))) (node (node (node (lf 1140973575) (lf 16913309820) (lf 1140973575) (lf 1140973575)) (lf 12685058197) (lf 9298167940976811344076) (lf 3227973)) (node (lf 10330320810210796666888) (lf 1876169) (lf 132506789159081) (lf 3277175)) (node (lf 35736342700049) (lf 183623811153990) (lf 134706483585203) (lf 286750)) (node (lf 90068884478223274941366282) (lf 15101255893) (lf 3547567) (lf 15435874362))))) (node (node (node (node (node (lf 155659) (lf 16912449594) (lf 155659) (lf 155659)) (lf 3288703019) (lf 15101255833) (lf 3457297)) (node (node (lf 2080497675) (lf 138553901154406) (lf 2080497675) (lf 2080497675)) (lf 12416606375) (lf 9298167940976408625308) (lf 3342663)) (node (lf 10268893321) (lf 1630279) (lf 59930564976683) (lf 3187075)) (node (lf 123705863938201) (lf 6510223437) (lf 2007157) (lf 548894))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 50033349713947) (lf 3473695)) (node (lf 1204243) (lf 16711622825) (lf 1089997568963535010) (lf 3359067)) (node (lf 50031738740763) (lf 7047094345) (lf 68727060930605) (lf 117657408552976)) (node (lf 1384611) (lf 1008921229187940496) (lf 9150688575524852891828) (lf 524323))) (node (node (node (lf 110511187435657) (lf 123159932829786) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 68725718605909) (lf 3326251)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 6912794663) (lf 3260771)) (node (lf 6936696433977169445004) (lf 58829979607051) (lf 9298226494919463764140) (lf 10201071640)) (node (lf 127004935774343) (lf 981902380739747986) (lf 16712114361) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 121510733455517) (lf 3277117)) (node (lf 10268893331) (lf 581699) (lf 62129453998121) (lf 3375473)) (node (lf 18144022437905) (lf 15906480331) (lf 1990771) (lf 10469507100)) (node (lf 11879653513) (lf 16443482325) (lf 1139544861982818492) (lf 16107044910)))) (node (node (node (node (lf 1335431) (lf 15033172032) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 16711950549) (lf 3211543)) (node (node (lf 3154239495) (lf 138554169589866) (lf 3154239495) (lf 3154239495)) (lf 1368215) (lf 193520556802080) (lf 3293515)) (node (lf 12416393353) (lf 5839052807) (lf 1630361895557480490) (lf 3416479)) (node (lf 123156108116120) (lf 7584096337) (lf 68727597867061) (lf 827422))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 1558295504352788506) (lf 3195173)) (node (lf 3422740499) (lf 1116994424494424216) (lf 893029) (lf 3539291)) (node (lf 120407060603027) (lf 15638012103) (lf 139104396091627) (lf 126453501706256)) (node (lf 1482921) (lf 63228026200147) (lf 991335) (lf 14362632278))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 131953275011240) (lf 68725718605853) (lf 3506479)) (node (lf 10182981059645553156114) (lf 68723839311917) (lf 127008828350631) (lf 3211625)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 1657386792527921232) (lf 10201374744)) (node (lf 3288670247) (lf 6241820755) (lf 1711436585663037532) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 16107044965) (lf 86321394720907) (lf 86321394720907)) (lf 7852236853) (lf 139103322218709) (lf 3440961)) (node (lf 14429659287) (lf 598083) (lf 132506789404873) (lf 3506545)) (node (lf 53328528793617) (lf 14027432077) (lf 64329148424243) (lf 123155772080156)) (node (lf 1400875) (lf 5839151127) (lf 3227907) (lf 524346)))) (node (node (node (node (lf 89070240874630) (lf 15704342592) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 15101141145) (lf 3244315)) (node (node (lf 82209907429036952849072140) (lf 136355683172466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 66524816023605) (lf 123709890896033) (lf 3457359)) (node (lf 32437673631771) (lf 127007083520135) (lf 129758144512170) (lf 3383707)) (node (lf 417827) (lf 62128917192721) (lf 136905641320629) (lf 16107044894))) (node (node (node (lf 13745036271623) (lf 14362124374) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688749) (lf 120960977617050) (lf 3326245)) (node (lf 5570453523) (lf 1414163272302936090) (lf 1941733) (lf 3408225)) (node (lf 119857237680266) (lf 14027399305) (lf 139104127639725) (lf 136349106503696)) (node (lf 1876149) (lf 120410953392339) (lf 843863) (lf 15033720928))) (node (node (node (lf 9597722763) (lf 138553095848026) (lf 9597722763) (lf 9597722763)) (lf 11289920812058490978322) (lf 53332555702301) (lf 3309875)) (node (lf 954862087250813074) (lf 139100905906333) (lf 127558852591782) (lf 3391851)) (node (lf 1288047087694594062) (lf 128657491845258) (lf 132507057856721) (lf 131951596797976)) (node (lf 3288670217) (lf 7852433429) (lf 139104664527069) (lf 548910))) (node (node (node (lf 112710479126669) (lf 16643981413) (lf 112710479126669) (lf 112710479126669)) (lf 12685090997) (lf 139103322218653) (lf 3547567)) (node (lf 1253401) (lf 11953940565911115726914) (lf 128108608430249) (lf 3342709)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 63228563054643) (lf 133051376877596)) (node (lf 58827831894059) (lf 14430134423) (lf 3350935) (lf 15033172026)))) (node (node (node (node (lf 2617368583) (lf 16912449600) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 1008923978503880856) (lf 3522845)) (node (lf 7674638247921714299016) (lf 11511308765289616048152) (lf 63229100089443) (lf 3277139)) (node (lf 32437673615379) (lf 1646665) (lf 68727060930667) (lf 10939924496)) (node (lf 1466531) (lf 132506252353737) (lf 139104933028053) (lf 376867))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446959) (lf 53332555817045) (lf 3162411)) (node (lf 14161207443) (lf 35738222026797) (lf 7047274567) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 1663051) (lf 132507057627309) (lf 10200834072)) (node (lf 56628003266567) (lf 133605361377491) (lf 8121131065) (lf 15704342563))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 123709890977997) (lf 3391803)) (node (lf 47830836387863) (lf 1441187618913452080) (lf 62129454243913) (lf 3244397)) (node (lf 18144022470681) (lf 7315529805) (lf 1085497268139327664) (lf 10469228572)) (node (lf 11879653543) (lf 14295916693) (lf 139104597409980) (lf 827438))) (node (node (node (lf 25840603766799) (lf 128658296356966) (lf 25840603766799) (lf 25840603766799)) (lf 16443220149) (lf 8265136760400524181660) (lf 3293509)) (node (lf 10330428900450345598996) (lf 1745101) (lf 8855486620552901755048) (lf 3309943)) (node (lf 53328528744465) (lf 183623811153934) (lf 134156727894226) (lf 1335326)) (node (lf 90068884532266470469812234) (lf 16711868629) (lf 3383707) (lf 15704342586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5244ec4af0a55 0x1c9244fc241048e 0x228644f8721047e 0xc12451c38f06f9) (w 0x1c5c31048a58666 0x19aa454c66b114f 0x22a417148ab8e2e 0x22be0938154915b)) (q (w 0xb9433ac5fd0ce9 0xb942fd86729163 0x1c1438148b38c52 0x1fda45ac66f0e07) (w 0x128c26848b7824e 0x22ee20583049173 0x124a45ec7170c91 0x229c35a48bf82e2))) (q (q (w 0x1972461c1591183 0x231635a865d8e2e 0x1922463c1830925 0x78c28146499156) (w 0x22961b188a49193 0x18aa465c7170dcd 0x1bec36f462b8bfa 0x1822295c52b0c62)) (q (w 0x22f437346098d7e 0x233e11f82e4919b 0x234642884450ee9 0x234e32686ed0c4d) (w 0x1db246ac2c10ee9 0x20ea46bc2e10582 0x210a46cc5af0b62 0x236e46c88850b6e)))) (q (q (q (w 0x5c446ec12702ad 0x1fac2d887d891bf 0x238e0e2888091c3 0x8b2472c05f0871) (w 0x1e043c188e783ee 0x5c40b6872a91d3 0x214c251884c91d7 0x194a476c5ad0b5e)) (q (w 0x69412b862d0e0e 0x23be16182de8ca7 0xc7213dc27b0b55 0x234c0ab48f18656) (w 0x85c10d85de91e7 0x23de32e866a91eb 0x20344078461103d 0x23ee297855a91f3))) (q (q (w 0x126c47ec3d91149 0x19f247fc439086e 0x116c17b86b10df6 0x1ac62c9858288b7) (w 0x240617188a902b1 0x240e386870f0d6d 0x1c2a482c7af002d 0xa9408849078bfe)) (q (w 0x242e35f86bc9213 0x243e248890d8ce6 0x1bb434b491185c6 0x1a6635f86988d2f) (w 0x24561c089138c9e 0x1242310c9070c41 0x1c3c33649079182 0x4c400b49178e1a))))) (q (q (q (q (w 0x1c5c3534919825e 0x198a48ec6b51237 0x1c3c32f491f8bf6 0x1ab2491c6231243) (w 0x24643fa491f923e 0x1ecc00b49198f4a 0x249648d870a8f67 0x5a3d4c7a9002d)) (q (w 0x1e9400b47b78f6e 0xbdc2fb86808f4b 0x11bc18249278c6e 0x100445d492988e6) (w 0x24ae48682e29177 0x8bc326c5f90c99 0xb642ef492d8ce2 0x6d40db84b70972))) (q (q (w 0x4dc0088134925f 0xc143dc8016826b 0x1ee612882b4826f 0x24c625b84b90bb9) (w 0x118424d8433114a 0x1a8e38286a29267 0x24d642285b11135 0xc12328c5fd0ca1)) (q (w 0x1c3c386493788d2 0x17ee2fd86289273 0x18a63c289110f19 0x69432d87090c5d) (w 0x20d42d888649277 0x20e43d781b8927b 0x24fe33c82f68f5f 0x250625b84b90bbd)))) (q (q (q (w 0x1f4643e87d10371 0x250e3f985b11009 0x25163c485b10f35 0x17de0d285f70c6d) (w 0x18de25984b90b01 0x206a4a3c53b0ab5 0x206a4a4c81d0b5a 0x6924a5c80b0b6a)) (q (w 0x164c2c0452b8a56 0x253e0328016929b 0xb8a4a8c4a30a2d 0x1c5c3494953925a) (w 0x1aa24abc6b512ab 0x13b444a49598e1e 0x1a5c313495b910e 0x20ea4afc38112bb))) (q (q (w 0x15824b0c83f09da 0xb043bd49638a76 0xb043b849658586 0xb0440149678ffa) (w 0xb443f649698eee 0x22cc0ac496b8ec6 0x21dc49d829e92db 0x25be3d080169277)) (q (w 0x25c625984b90afd 0x25ce11788d302b1 0x158a0e5c19b0395 0x21024bac1df03c6) (w 0x25e62db89778b66 0x1ff43c981170ee1 0x12d425c85ca92f7 0xccc19c856292fb)))))) (q (q (q (q (q (w 0x26062fc86ea92ff 0x260e03385190951 0x1dbc433844f108d 0x85c1128518930b) (w 0x12dc1b68548930f 0x262e38b86d49313 0x263616481f7056d 0x15424c7c23d05c9)) (q (w 0x232c36a4991919a 0x15724c9c50b0aa2 0x22ac36a49958a3a 0x245c17046d585c2) (w 0x265e4c5870a9157 0x17a24ccc4b70a8d 0x24316899b8e0e 0x8cc2b0499d834a))) (q (q (w 0x26860fb8230933f 0x268e116864905c5 0x224d2c23d0586 0x1ba22f4c5eb0bd2) (w 0x1c3c32545eb9272 0xada32fc65f0dd3 0x7dc3f548f791ee 0x17f433249a7900a)) (q (w 0x199628e85d48bfb 0x129e0d084b3094d 0x146a4d4c65d0e15 0x146a4d5c06500ce) (w 0x145a4d6c06100c6 0x232c34949af8a5e 0x1bac2fc86709197 0x1bae2a982e50bf3)))) (q (q (q (w 0x24da4d8c52f0bb9 0x26ce219893788ca 0x19844dac6ed0db1 0x17724dcc50f136f) (w 0x14324ddc5e304fe 0x26dc15b49bd83ee 0x1c3c36b49b78a1a 0x2706277855a937f)) (q (w 0x1b5a466c8cd0459 0x14742ad46d78dd2 0x270e1f385e28dd3 0x1a7633c87070d39) (w 0x1782346c7070d19 0x8f439949c58b3e 0x272611f89c78fce 0x17524e3c8a1138d))) (q (q (w 0xefc21d49cb8a3e 0x273e28f8552939b 0xc124c8c991045d 0xb243b349d188be) (w 0xc401a83fa93a7 0x27561f083048063 0x10da4ebc36b0666 0x7a428049d986ca)) (q (w 0xc12280c55b0ac2 0x100c18249db87c6 0x87416c49dd87fa 0x278620a830493bf) (w 0x1fba157c1ad055d 0xf6c18249e383ee 0x274622e89d093cb 0x5a4f3c8cd0aa5))))) (q (q (q (q (w 0x1c2c2ea47418e82 0x266c33c45ff8bfe 0x5a33cc2f70012 0xe7c18241a7834e) (w 0x266e26d85ca873f 0x126a493c9270349 0xf8c2ee49e98666 0x20cc08e876a93d7)) (q (w 0x129625984a493db 0x123a4f7c32d0635 0xbfc24149f19256 0xe5c24944818902) (w 0x27ce35f86ee8907 0x27d6234834b0871 0x10dc4fbc3e70afd 0x11842f049f98776))) (q (q (w 0x27f619683fa93f7 0x10ea4ffc8c1091d 0x30409949d993b2 0x280e06f81549403) (w 0x188a502c2c9056d 0xcac26b4a078e1e 0x128c2bf4a09866a 0x283649182b69417)) (q (w 0xd52507c1171406 0x284621b843300ce 0x151a509c2d105c1 0x17fc353454786e2) (w 0x255c24645ff8852 0x142250ac38f06fe 0xcc40244a178a3e 0x13b42b143318052)))) (q (q (q (w 0x1aa650386a89433 0x281e20b84110609 0xe7a4f0c40f13c1 0x464216439f8732) (w 0x8842a34a1b8682 0x1aaa2a3c5630ab6 0xc1236cc6d90dda 0x28764bf855d0a7e)) (q (w 0x55c50fc8c10925 0x288e04083911443 0xd4a512c11702a9 0x122513c305076e) (w 0x9e05280a1004e 0x123a514c4430859 0x28b62158a2b923a 0x1af2517c5350a29))) (q (q (w 0x9142a849f393e6 0x28ce1c785529463 0x1242272c4e51461 0xefc3ed4a31871e) (w 0x124c4ab837c946b 0x28e650f8154946f 0x71451dc4f109a5 0x28fe1c58492947b)) (q (w 0x123a520c38f0fcd 0x1a0417b4a438d6e 0x15240e38a3a8d03 0x3bc3a14a3b8372) (w 0x245e48b85d4948b 0x1faa523c2c30fa5 0x1f8c1ff8a498b5e 0x29362db87e29497))))))) (q (q (q (q (q (q (w 0x292c527c5b70fb1 0x23040aa4a4b8fc6 0x294633a8a129183 0x1f62529c2c90569) (w 0x27cc2464a4d949a 0x232c2a74a558a9e 0x126a465c38f1146 0xf8c2bf4a5782ba)) (q (w 0x292c52dc4a314b3 0x297618d84d09497 0x1adc52fc38f0919 0x173c530c70d0e1e) (w 0x1fb42bf8a638b0e 0x299e0938a3894cb 0x3643a1878102d6 0x29a63e983fb081a))) (q (q (w 0xe3c153899b14a9 0x9640dc87e31492 0x1f9c3f087a10af6 0x298c2c1499b8886) (w 0x14e428e8a651336 0x1fb422185310fce 0x1f8452583050a6a 0x298e2028a4e9337)) (q (w 0x1f74532c7e31492 0x194101499b9336 0x266c21987da94d7 0x292c182837106ce) (w 0x714269499b8fc2 0x6e42d58a6d89ea 0x128c2bf858504ea 0xc1429a85391336)))) (q (q (q (w 0x266e3f087a11496 0x5c4215891d0921 0x1f4c3c087d5024e 0x14d43f68443071e) (w 0x292e3f3899b0756 0x292c537c3d90609 0x292e3ee899b0fc2 0x14c418283b9149d)) (q (w 0x1f8c4cd87e11496 0x1f6c1df8a4e9497 0x298c3f1899b1496 0x292e3f18a490fc6) (w 0x1f5409381711459 0x6e2538c7d30f02 0xf742cb83050a72 0x165c12c858094e7))) (q (q (w 0x29de29a8a6e94eb 0xe5c0ae80a50e41 0x1c3c35b848d091e 0x1c3622185cf0e1a) (w 0x1f6c1e2894f0871 0x71c0f081df0e1a 0xdb41ba84d30a36 0x1fb427a836706e2)) (q (w 0xf742c98a73060a 0x14743f087a10b0e 0x1c3652584a31336 0x136c4a7c3f509a1) (w 0x14741e3838f14aa 0x128c3868581018a 0x297a386c99b1496 0x10a435387170d6a))))) (q (q (q (q (w 0x152410d851b067e 0x1094221870d05fe 0x128c4cd83ab0fc2 0x1a9e2e687e71496) (w 0x14e428d8a6b0871 0xeec182836706e2 0x1a9c3ed84a30e1b 0x266c53b87ed1496)) (q (w 0x2972353c7a10fc2 0x29cc1e384f5001a 0x292c25187a107ba 0x1f844cd8405084a) (w 0x297e1ec83c694bb 0x109452e8581018a 0x1f742028a4b0946 0x1f6a353c99b0d4e))) (q (q (w 0x1f843d086a70e1a 0x1a9e52584a31336 0x173a33ec67d05ed 0x6e22f5c54f0bd6) (w 0xd418d470d84b2 0x29ae2688a5d89a6 0x232626888c909b1 0x2382539c4db0a9d)) (q (w 0xfd44cd4a77877e 0x1f8425188c911c2 0x1c32353c6a71496 0x16042518a6b09e2) (w 0x14c418283b907ba 0x1f843d086a70a66 0x1a9e52584a31336 0xae4386c1270f01)))) (q (q (q (w 0x1afc3e986631337 0x7bc1c7848d0d7a 0x9443f684430a2e 0x1a9c2bf85850b26) (w 0x164c2ee4a4b8fce 0x29a618e8a6894f3 0x29ee2c185c70521 0x29f60f7833f0a31)) (q (w 0x198c349899b1146 0x1af435a86bf0e2e 0x1a4e1c78443091a 0x11ec1b2898705b1) (w 0x1a4c3f68a790bbe 0x29ec128857b04b2 0x3cc1fd83070fa6 0xe3c3538a690062))) (q (q (w 0x1f9c3f083051496 0x7bc50287d28063 0x1af435f86630a32 0x1d8c3f6838f091a) (w 0x10cc21e846b126e 0x1f6c4ec834b0226 0x1f8418286a70062 0x10143ee40318fce)) (q (w 0x49c15c40318062 0x1af60c187208d27 0x1c5e1a5845f0865 0xc63f18031149d) (w 0x1c8227fc1e309fd 0xe141c9849b0312 0x292e0408780940b 0x29a62cb82590b05)))))) (q (q (q (q (q (w 0x29ee2e582a9083d 0x108a53fc1270859 0xbda540c3fb01de 0xd2c219467f8cfe) (w 0x2a162d787e29507 0xc60188a878fd6 0x15fc2c282750b55 0x2a2e2fc82e29513)) (q (w 0x1c84119839d0ac1 0xb0c0938a2313e2 0x1e043ea87d302d6 0x6043ea4a8d8886) (w 0x10345468742951f 0xc1401887e3149e 0x1f72546c7e10d4e 0x2a1c3f18a8d14c6))) (q (q (w 0x156c27d81b894c7 0xd941b58273130e 0x164c53c85830bbe 0x1e8453187ed1492) (w 0x1f8418287e30d4e 0x255c2484a638062 0x2a360408a8786fe 0x1582548c1270fa5)) (q (w 0x1941b58203042a 0x14643d089d90866 0x1a7417b4a938696 0x298c54987da8d3b) (w 0x1a9c3f083050062 0x298e0b887d48063 0x9440f7899b0fa5 0x2a4e35f86ac9337)))) (q (q (q (w 0xc43f183ff149d 0x1772018c7e31492 0x1a41a94a4988ca 0x2912527c5170a2a) (w 0x1772522c7d5053a 0x1fb254ac59908de 0x2a5e21e84430bba 0x177254cc2510565)) (q (w 0x85c1014a9b9252 0x10142e28a6a953b 0xd942f18a89153f 0x15fc3f08a59060a) (w 0x128c28a8069153a 0x1e84353803112a2 0x1ab43868a2894b3 0x266c3e986630d7e))) (q (q (w 0x1afe52d80308d5b 0x174a356c6ad0fd9 0x178c356499b9352 0xc141a583650fb6) (w 0x1f8452c87dd0d7e 0x14540348a9d067e 0xc44a884a30b0a 0x156a018c7a10d4e)) (q (w 0x2040ab46ad89da 0x2044af81568d7f 0x257e04087208f43 0x972252c1a10949) (w 0x12e42d3425d833e 0x16a625c85a88b4f 0x80a254c1a10951 0x12e42d24203833a))))) (q (q (q (q (w 0x9ee25c827a8b4b 0x15122d5c4b90b55 0x12d42814545896e 0x152625b85488a07) (w 0x2a722a1c4b70a85 0x6540fe49a9833e 0x13a625684e883fb 0xd22189c2e70625)) (q (w 0x6540ff434985d2 0x13ae25684ea83ff 0x95a2c8c4b10b21 0x12bc2964257832e) (w 0x14a625785288a5b 0x7ea1dac2eb0769 0x64c0e041fb832a 0x12860cc84a08383))) (q (q (w 0x24ea329c1970ca5 0x6844c1493b8f96 0x28ee0078a3a9307 0x222f9c5f30011) (w 0x17b400445f58bea 0x17be2f780088bdb 0x692004c5f10011 0x18bc0d245f18c5a)) (q (w 0x18be31881a48c5b 0x692318c6330349 0x19ec17b41a58c6a 0x18ce345832885ef) (w 0x16e2194c6890651 0x1be42dc46358dfa 0x1a2637f85b88cf7 0x18722dcc7010b71)))) (q (q (q (w 0x1c14319461d8e1e 0x181e37686068c67 0x1852305c6770c15 0x19dc30f46158cee) (w 0x19de38386c28c3f 0x18e2341c7070d05 0x1c1c31f46398e0e 0x1a2e38486c48c7f)) (q (w 0x190232ac7090ca9 0x1c242f646418e12 0x18b6384862c8bdb 0x17ba17bc70905ed) (w 0x1bec31745ef8df6 0x19f637d867c8c5f 0x1b82361c6e50d8d 0x1b9400446c58dca))) (q (q (w 0x18c637286308013 0x1a3a302c6b30c09 0x1acc2f9468f8d66 0x19fe359867e8be7) (w 0x1962323c6690c8d 0x19a42fa46598cd2 0x66e0cd80168beb 0x5a0d5c1ab002d)) (q (w 0x67400b41a18342 0x67e0cf8016833b 0x5a0d4c1a9002d 0x1dfc00b46698f56) (w 0x1b1e3de80168d67 0x5a370c7c9002d 0x1f3400b46e58f8a 0x1be63e080168ddb)))))))) (q (q (q (q (q (q (q (w 0x6e200bc71f002d 0x4c0dc400f801e 0x5600a81b88027 0x6e625582ed0941) (w 0x260a250c4b30951 0x57c50744a980ca 0x1bf60b78a228df7 0xd4a37fc4b71475)) (q (w 0x1c0603483050776 0xc64382c1c909b1 0x3140cf83c70e0f 0xfd4382819c8e13) (w 0x160454f88e10786 0xd2c17f80690e12 0x1f8401889510e02 0x299435384a30a2a))) (q (q (w 0x1c164ac86948e03 0x67a384c11d14a5 0x10ba387c013001e 0xb04170471f8682) (w 0x1d8a3d5c29d0eff 0x3142c047bd823a 0xdc42b047c1878e 0x1f2629d8a9a8f8b)) (q (w 0x55a3e6c2b10a19 0xb0c15a49838d52 0x288e08b82b4941f 0x6244af4a3b8582) (w 0x37c0ac8a250ec6 0x14ec280495f82ba 0x27de1ed89f694a7 0x29662c083dd0b09)))) (q (q (q (w 0xe0c52dc95d02ad 0xff44f088e0953b 0x2a7e3f083050fc2 0x156c2b182211331) (w 0x2a8e354842e9543 0x17842a2c2250a89 0x38c07085f4954b 0xb3c2fb4aa782b2)) (q (w 0x1754492842c9553 0x2aae164844f023a 0x286a545c2c31515 0x12744644aad889e) (w 0xa741c986ea955f 0x6243a187211142 0x1bae0ae87d5030e 0xf1a558c91705c5))) (q (q (w 0x12742c24ab3817e 0x6e42fa86ca956b 0xe6c0c4849a956f 0x2aac3e94ab988ea) (w 0x22842a94abb8682 0x1f9428f89550dce 0x292c1bf4abd8e02 0x281455c8721157a)) (q (w 0xd0455d876308ea 0x1f943f3851f153e 0x22b44574a058e02 0x1d0c06f87d30586) (w 0x126c0ae87d50f02 0x10642b185470466 0x1f843ec88e109da 0xe6453285cd0e02))))) (q (q (q (q (w 0x17d43504a4b953e 0x7e422383b51577 0x10b4217801d01b6 0x246c0aa8157056e) (w 0xb8433588a70cba 0x5a43e981270586 0xfac2b3879f0fae 0x1f543c0829d0682)) (q (w 0x101420387eb0e86 0x281438087e51496 0x54007896e940b 0xeac2c14a4b8026) (w 0x194a55fc251157b 0x1ac15a813b0192 0x1424285834703f6 0x18fc30287630372))) (q (q (w 0x17c40d281890cee 0x228444f8243052a 0x19ac17182e103aa 0x229c30e8921137e) (w 0x37c54881550c46 0x57415d879f0fbe 0xe4c2a9406b8faa 0x1d0c03587808193)) (q (w 0xdb43f3849b0832 0x29e42f0851d0a76 0x159c3ec88e10b26 0x1f941ac8a650976) (w 0x28143f684730e02 0x296c1bf406b953e 0x2a441a3c0810277 0x1d0c3ea817d0f02)))) (q (q (q (w 0xe6c3908341080e 0x1ac38087e5070a 0xe4c09d4605953e 0x138c33c489f8102) (w 0x21c00e80db079e 0x554216842f0b86 0x229c48d870302ae 0x2a44170866b0cde)) (q (w 0x2a6c2f185870576 0x1e7c3eb87df0fc2 0x28143f6847306b2 0x2ad21e7c29d153e) (w 0x142452dc2510756 0x246c4c582b5085e 0xb04170866b0cba 0xd041e74ab58fa6))) (q (q (w 0x1f943ea849b02ba 0x101c3a187eb0e02 0x1fb454f84730c0a 0x2ad21e7c06b140a) (w 0x147437587630232 0x126c0ae8341079e 0x1fac3f287d5053a 0x11cc30284070e86)) (q (w 0x1ac50287ed153e 0xf3e3c087010fce 0x136c17088b50b85 0x178c2ad85870576) (w 0xa741e7853b1536 0x101c0ae87430faa 0x1f843f586050936 0x2a7c50287ed08e6)))))) (q (q (q (q (q (w 0x1ae035840500d6 0x2aaa1e7c4ed0a8d 0x2ac2302c51f0682 0x156c2b1851d0466) (w 0x26fc28448b589da 0xd8c53b8432940b 0x2a7c03587db08be 0x13c410e824c94ef)) (q (w 0x14ec2ad85610bc6 0x1b7452887629563 0x57428f8a170dd6 0x3cc4b746eb8faa) (w 0x156c26483fb01e2 0x2a2424e86eb0fce 0x1fac3f287e10fda 0xc1c2a6837c8dd7))) (q (q (w 0x36424e83fb0a12 0x1e0450081550b0a 0x156c3f3454d8226 0x1c0c2e184db0a9a) (w 0x19bc45389551316 0xaec0a082e10cd6 0x1bac54d85e30b0e 0xa7419f834d06ce)) (q (w 0xefc3a189d90866 0x5743ea88e1080e 0x1c043f287e10936 0x1f6c22f82ff14ca) (w 0x29dc3f58a9f00d6 0x1bae52382e08a9b 0x44c0be8a030f01 0x294420c874294a3)))) (q (q (q (w 0x147c2a986f10c56 0x1c8421c87e7138e 0xe141cd83630732 0x29463f6845f0fca) (w 0x17440f983d3124d 0xc2416182b70baa 0x1bac14a82990fa6 0x24e4351866b07e6)) (q (w 0x188c31288a71242 0x1f5c3ef80df1406 0x10e41d581130f3e 0x161c2bf46eb8866) (w 0x285c4b5849d0ba2 0x1c844df89390312 0x44c501889f0c46 0x1fb428f815d13b2))) (q (q (w 0x19dc1e9893e913f 0xc2416185d50ba2 0x1a8c50b83f30372 0x188c31289bf1272) (w 0xd643eb87df12be 0xeac3e980df0a3e 0x1e04375833f113e 0x1f942b387e70a3e)) (q (w 0x5743f683590976 0x1e0244fc45f0936 0x156c28e83670dd6 0x10643a1889f09da) (w 0x1f54528849b02ba 0x1f943f6845f06b2 0x6e41bc85088dd7 0x17c426d86770a9e))))) (q (q (q (q (w 0xa5414c82430b96 0xfcc17082e30526 0x26fc35189810cd6 0x188c3128627114e) (w 0x1e040ae80df1406 0x44c20c87430faa 0x10e424d82bb0756 0xdb42f087e70866)) (q (w 0x164c28e853b06ce 0x10143ec86eb14f2 0x1ac3ed845f0a9a 0x1f942b3879f0fbe) (w 0x2a7c53284bb0e02 0xde618c83fa80d7 0x1faa2a6c30706f9 0x1c063f486eb8b5a))) (q (q (w 0x17fa44fca050d29 0x10aa2ffc51f0682 0x1c262e987090ade 0x1e024afc8a905c1) (w 0x86c2a44a0582aa 0x153a532c51b14a3 0x153a53bc5dd0a3a 0x2a942ee4a9f8a3e)) (q (w 0x10e255ac59f154b 0x1f62560c33f0226 0xcfc2194ac38b6a 0x113c08e8708958b) (w 0x464227842a8e13 0x2b2613f85e2958f 0x35a565c27f0b4d 0x2b360a8814d0172)))) (q (q (q (w 0xfea567c30707f5 0x2b2c2f14ad1805e 0x1a9c2a24acb8bba 0x166421e8a970bc2) (w 0x2aea2a2c7e1060a 0x7e405a83b50042 0x1f4c214842d06fe 0x12741a0850f06fa)) (q (w 0xee4018857f0fca 0x246c4c588e10b62 0x151424686b512aa 0x1f8418283cd0b32) (w 0x1fa43f5879f0fae 0x10ba55dc7e7071e 0x1e0409388bf123a 0xed2569c7d30faa))) (q (q (w 0x1a1c350831305ea 0x8402780b50bea 0x2b564518429085a 0xb8a56bc3650a29) (w 0x156c119839d0d7a 0xe142ad46bd8aba 0x1424105852c95b3 0x1c8448588c695b7)) (q (w 0x156c35e839d0ce6 0x231e3f08a4a8d7b 0x13c42ad83850d79 0xaec16b87d5118e) (w 0x14ec54b85e30b36 0x1af62228763087a 0x1f54525c17b13e1 0xaec2b087630466))))))) (q (q (q (q (q (q (w 0x17742ef836b08f6 0x1a741da4add8a76 0x2b7e01083128d3b 0x2b861c7837f1146) (w 0x123233cc08d0cf1 0x17d43434ae39216 0xecc0278ae58042 0x10b4451837f15c2)) (q (w 0xc12573c38f0852 0x178c574c47908f6 0x2bb6548878095d7 0xeac28a833f0851) (w 0x1e02577c0310946 0x2d42fa4af194c6 0x2bce02980210d0e 0x2b844518429085a))) (q (q (w 0x138c1a0850d142a 0x14743538a550fca 0x2bd61c7879f0fae 0x10a418383ab07f5) (w 0x2bbc3f283411146 0xbfc21180ef15ea 0x23842d88abb0fc6 0x262c48d89550b5e)) (q (w 0x12342d687e90d6a 0x1fac3f387dd071e 0x6e444f4abb8fda 0x19fc34286c915c2) (w 0x2abc284489f85ee 0x232c37383071316 0x1f8c44f84e30a9e 0x1a9c3f283410b5e)))) (q (q (q (w 0x1f5c3ef87e10a3a 0xfac3f3838f0fd6 0xd0451b44e38fd2 0xfec53187e5060e) (w 0xa442be87810062 0x231c07781c5054a 0x178c2cd82d7150a 0x108c20e84e3152e)) (q (w 0x1bac3f4854505fe 0x110421f84450ec6 0x1f9c1c78abb087a 0x138e3f687eb0fba) (w 0x123a2a2c3e113d5 0x142436d890b151e 0x15fc45d849d0e86 0xd042cc83d911c2))) (q (q (w 0x1a9c29d87e5060a 0x29c2465c7e10a3a 0x2b3c1be49eb8756 0x29c624686b512aa) (w 0x92c557c249118d 0xe141c885610e42 0xc43f2834114e2 0x2b74077859b13d6)) (q (w 0x1f844658545060a 0x232c2a28423083a 0x1fb43ee86eb0fd2 0x2b2a20ec7db09c6) (w 0x1b5428448cb8a8a 0x1d0c24e8181053a 0x1b563f088bb0afe 0x178415d87d511c2))))) (q (q (q (q (w 0xc141a0859907b2 0x1474353853b0fca 0x1fa43ed87eb0fc2 0x1af45424a718fda) (w 0x1fa45388545060a 0x138c20e843d0dd6 0x1f6c3f587dd0fc2 0x604170441d8fda)) (q (w 0x14a636f852889c7 0xc54538c4ef09a1 0x2aee1d5842a950b 0x293a567c31509a1) (w 0x128c5424ae185f2 0xcbc195855a95ef 0x158419a855c95f3 0x2bf657b86a695f7))) (q (q (w 0xd3c1e1870712dd 0x2bdc28a8a4f0062 0xb943ea4aff8946 0x2b7c1be4b018466) (w 0x228c5798adf86fe 0x143450a8429085a 0x136c45c87e50682 0x2bd452a831f062a)) (q (w 0xe3c3cf87d70a3a 0x2b845774af38fc6 0x2852577c4250946 0x2bbc3f2834115aa) (w 0x255448d898b15e6 0x23842d886b50fc6 0x1f5c1c7848d0b5e 0x1bac3f487eb0f3e)))) (q (q (q (w 0x173c29d87ec95ab 0x1f841e683d1060a 0x128c5444aef8a3a 0x2bd657e8afe95e7) (w 0x13c01080b5156d 0xdfc21684290a12 0x255448d898b06fa 0x2ade1a0848d0d6a)) (q (w 0x262c284849d1511 0x2bbc182870b0a76 0x2d41d5869d079a 0x1f7c3f0842d0852) (w 0x2bbe28e87e90fae 0x107433f858d0b9d 0x1c2c28481b90d92 0x2bbc355891b136a))) (q (q (w 0x12243f587d70fbe 0x1fa43f18af50fca 0x123a2c6c51d084a 0x1b6c4858aef95e2) (w 0x1634542849d0a12 0x147455b838b070e 0xd042d8879f0fae 0x16bc3f18af50fca)) (q (w 0x2b543f388e10fd6 0x163621286eb0fd2 0x1a141da82f515bd 0x2d400485ed0d3e) (w 0x10b4214804f0042 0x255448d837d06fe 0x2a0257fc48d0d6a 0x291412c8291099a)))))) (q (q (q (q (q (w 0x9242e188c70526 0x156c2b084db09e2 0x1ae438184cd8fd6 0x1a741e683d115de) (w 0x10b421480b50756 0xd0424487d70fbe 0x10943f48af50fca 0x123c35a891b1382)) (q (w 0xe1c1c8872115e2 0x163457f83850716 0x1f8c57a87e50682 0x1f9c2d788e10b62) (w 0x1fac3cf87d715aa 0x2d637587e9084a 0x15fa2c6c4a30a29 0xc141f1869d8772))) (q (q (w 0xd04284849d150a 0x1f8428e8afd0fca 0x291622187ed0d7a 0xc5456ac1c509ad) (w 0x1a762cc869c95df 0xa74578c40b0e85 0x8cc3ea82e50faa 0x1b5257ec4ef0ac6)) (q (w 0xee42f087d50576 0x122c57e83050b32 0x1af421e87e1070a 0x1f941a084430fda) (w 0x19d428e842515ea 0x16bc3f18a450dba 0x1bac3f480b511c2 0x2bc420e448b8fd6)))) (q (q (q (w 0x242c2458493151e 0x110c2448a450db6 0x23842d787e3016a 0x109437587e90fd6) (w 0xc142788aee8917 0xb5c16a8599118e 0x1af424585e3152e 0x11143b1843d0fc2)) (q (w 0x1fa405a84430fda 0x16bc3f188e10dd6 0x1b9c539448b8fd6 0x2b7c3f289551172) (w 0xe3c3f187e9113e 0x1f5c3ef82f70d0a 0x9642cd85808d0b 0x14dc27b88c70dab))) (q (q (w 0xd043f284a31172 0x1fa418f83150d0a 0x122420e851d0fc6 0x10fc22086eb084a) (w 0x16bc05a84430fda 0x1f9c3f585b111c2 0x13dc26b448b8916 0xb5c16a88c7038a)) (q (w 0x13de2f187e3062a 0x110c21284890839 0x16bc470848b09ee 0x110c22287ed0ec6) (w 0x2d63f580b5087a 0x1f5220ec30709a1 0xd4421c448b82f6 0x2bdc01844f78262))))) (q (q (q (q (w 0xd2c28a4685877e 0x4c44b746eb8a62 0x227e21984390782 0x272522c0ed07f5) (w 0x3cc1bc4a7386d2 0x434087809c86f3 0x2844211829106d2 0xcb42678721114a)) (q (w 0xfec37e83e30946 0x1e0404985830b0a 0xde44b780c101e2 0x10cc21b811300ce) (w 0x16b43f187e9077e 0x12243f587e10b5e 0x2d43ed88e1087a 0x43e2fb86d2821b))) (q (q (w 0x123a2ebc5d70ab5 0x2bc62e98aef9206 0x1f4c3c082c302e2 0x24342474af58faa) (w 0xb0c0b88af785c2 0x16fc3e987d50f02 0x2bf63f5810d15ea 0xbe417f853b0999)) (q (w 0x27f414784d6899b 0x1332147c31509de 0x2b741b18ab10b0e 0xa3c49b8a110866) (w 0x5c424786b90e06 0x1f8434287d50f02 0x22e2266c3bf0912 0x1a1601883150672)))) (q (q (q (w 0xbfc19f854d1501 0x1536508843305f2 0x1e040b58a250fa5 0xfec45d80d90e86) (w 0x11a423683150ec6 0x2554342854d126e 0x123436086b50c56 0x1fb426687e7071e)) (q (w 0x1f8c3f483bf15fa 0x1f8447085af0b5a 0x2d43ed84890fd6 0x85c10140b5821a) (w 0x133609889cc821b 0x1362022c04503d9 0x161c2c0454d862e 0x10e4032851a8d0b))) (q (q (w 0x7242a64afd86a2 0x136419784d28a9b 0x292e1608a4a9607 0x293a582c27f0b55) (w 0x2c1e251858d06ca 0x552584c0d907f5 0xce447d4b0b920e 0x30c1e44b0d8666)) (q (w 0xd2c38b8b0f8872 0x126a588c2ff08be 0x44c3dc4b13873e 0xf1a58ac4370b06) (w 0x2c4a58bc3530022 0x13bc5504b1987fa 0x100c0354b1b85f2 0x2d43ee88e10e02))))))))) (q (q (q (q (q (q (q (q (w 0x1c0619f8438816b 0x10e2470c53b1595 0xf2400880c306aa 0x13bc2534b1d9422) (w 0x2c7e29788fb149e 0x1bda342c49d0d09 0x21c4ce4b218bee 0x91406d8b2381ba)) (q (w 0x5540ab820d0596 0x19d431582e105ca 0x265611989948597 0xc12592c29305c1) (w 0x2942593c46b08ce 0x294628a851b06e2 0x172a594c4090609 0xb842e982930b0e))) (q (q (w 0x1b0435b86751272 0x2cae45a83850922 0x2cb6317864303f9 0x2caa597c5b30fc5) (w 0x240c2ea4b2b89da 0x2cc622c82c90922 0x1c82599c53b0bb9 0xf3c3f34b358496)) (q (w 0x1f841c2838f166f 0x2cc459387629673 0xd1427581fb063e 0x285c28586d30c86) (w 0x162c2b485f70c5e 0x173c2ea81d9041a 0x1f8428f854f0aa6 0x1ad44c5879f0fbe)))) (q (q (q (w 0x1adc49c86bb1302 0xb922c5c43d0922 0xf044f74b318526 0x1344269803512de) (w 0x144447e855a9677 0x10dc21c83511676 0xc1247ec4ed0fc2 0xfd41ff84330696)) (q (w 0x134c01a89ef065a 0x2abc1d34b3b89a2 0x2abe2ae855b03ca 0xb9459ec2930b95) (w 0x8cc45287d507c6 0x1f84288855d0ab6 0x14c41ce855a967f 0x124c4868b3e9683))) (q (q (w 0x2ca41e44a6394c6 0xf2621980c307b2 0xf242888ad914c5 0x44c37e87211682) (w 0x1f8427688fd1676 0xc121e4c7dd016a 0xffc18248fd89f2 0x2bc5914a638812)) (q (w 0xad4122824304c2 0xb8c170815502ae 0x19d431585fd0226 0xd2c3a186c10872) (w 0xb0c531840d117e 0x1f543e9838f02e2 0x1f643f183c90fce 0x1f7c3f085b50b66))))) (q (q (q (q (w 0x1fa405a879f0fae 0x1fb43ed87810fba 0x2b3e2798ace8793 0x2b66268832d14d5) (w 0xc12591c6751661 0x19e2594c41b0826 0x14c42ad4679810e 0x13b453189d71663)) (q (w 0x16d42d987d90fc6 0x2cee3f480b50fc2 0x1f4c4b58117056d 0x14640f787630faa) (w 0x298c1a5837108d6 0x16d436087d90bfa 0x1fa405a87e1091a 0x2cec3f3838f087a))) (q (q (w 0x1f6c3c083c90fba 0x2c3e58784328793 0x2cee29b89870bc5 0x80a59fc5350609) (w 0x2cec28c85150952 0x298c1a589f50a6a 0x1fa43f085b50fb2 0x2d0e1e487db016a)) (q (w 0x2c061498b0115f5 0x24dc05a84091585 0x1fa43f083c91686 0xb0c17043c98fb6) (w 0x2d1609784369687 0x227c1a6896f0782 0x229422c88b4913f 0x10cc3ea876312d6)))) (q (q (q (w 0x1f8453187ed113e 0xb0c17148b587fe 0x1d0c0b588b492d7 0x134420683f50632) (w 0x128405a84ed15b2 0xfd45628a36916b 0x136c2688ac5860e 0x16d44c087d90a9e)) (q (w 0x2d1e1c784930d76 0x5ac3a1840d1585 0x147c5a38b49816a 0x12843f488b50fce) (w 0x1fa459787ed0fca 0xf243c087dd0fb6 0x23412a899c916b 0xb840ab82b504c2))) (q (q (w 0x2d1e33a862b0bfa 0x156a5a5c2510521 0xffc219853b114a 0x134456c83f514c6) (w 0x2d242494b4d89da 0x171453b4b49871e 0xa8c2e54a7789b6 0x7e45a34b4f8b42)) (q (w 0x45c15b82e3048a 0x178c15d87d50fa6 0x2d3c46382050a82 0x7240e2889f0ec6) (w 0x5ac5628a7709aa 0x1f64531840d0e86 0x19d42fe89810b6a 0xe3c5a486c10d76)))))) (q (q (q (q (q (w 0x1f7c3f08b4d0fce 0x2cbc05a879f0fae 0x1f743ed87e9116a 0xf243f284a10f02) (w 0x5ac2c58b36913f 0x16d43ec840d0e86 0x2d42dd84bb1672 0x1f844eb87ed0fca)) (q (w 0x1f622c5c7e9165e 0x162c23485b514c6 0x2d43f083c9113e 0x1e043ee87db0fd2) (w 0x162e1a58a2e8793 0xf2444fc4051585 0x178a1e4c7e9016a 0x28be29b88b585ae))) (q (q (w 0x1d8a561c2a7118d 0xc14548847b0596 0x1e7c3eb87df0fc2 0x19d417082bb0bc6) (w 0x2a2e54585548597 0x285a59bc4c90a29 0x1b9c2b48b399316 0xe3c28f854f0bd6)) (q (w 0x16cc3f184ed0fce 0xd043f480b509b6 0x15a61e484430fca 0x17ae16a82d7118d) (w 0x2d1e3c0812703f5 0x40407e8267019d 0x3643c0811902a6 0x2430683fb019f)))) (q (q (q (w 0xecc18383250ba6 0x13c1d5856b075e 0x10a41be8ae70042 0x1e7c3eb8a151452) (w 0x1b0430a85b50fb2 0x24e435a891b12aa 0x110c1c7848d0d6e 0x54e06c8a0481fb)) (q (w 0x54a502cb3707f5 0xeac2138a05151e 0x2bb42154153867e 0x18ac48d80fd02a6) (w 0x295436086b50a3a 0x13b43f3838f091a 0x110c25d84db0ad2 0x1f6420687430792))) (q (q (w 0x3f605a87e90b6a 0x183449f8325019d 0x242f483fb0ba6 0xeac2b583af0766) (w 0x10a41838021009e 0x24e41be837f1452 0x1adc30a89551236 0x1f7c24686c10d6a)) (q (w 0x1f64221879f0fae 0x291c4f840cf8b6a 0x1f540c085630466 0xe3c3f3840d0e86) (w 0x33c3f44153870a 0xc342738632819f 0x17bc33e862f0072 0x149c16381fd0c86))))) (q (q (q (q (w 0x109c2e785d30572 0x15ac1d783b30aea 0xd043cf87d70fbe 0xb0c4f840398686) (w 0xe4386842a83fb 0x1d0c3f08a6306b2 0x1fa42da87d9081a 0x1b042fe86b9016a)) (q (w 0x1adc49c86b51236 0xe61e48443091a 0x1c840bf896b0fa9 0x15742ad8233073a) (w 0x1f4c01c87e70a62 0x1f9424686c10cea 0x110c0a980cf0682 0xd64206874301fa))) (q (q (w 0x1fa42da87d914c6 0xe61e480b50fc2 0x93c4f880271141 0xaec4c3818f0faa) (w 0xd9423d8373151e 0x2a5c2ee85df13ae 0x1d0c3ee87e10a6a 0x19145a340cf8fce)) (q (w 0xecc2b885f30a1e 0x10b42148021009e 0x255448d898b06fa 0x295424685210d6a) (w 0xe3c3cf87d7142a 0x1d8c2f585e08043 0x8407ec43d088a 0x13d43f380cf0fca)))) (q (q (q (w 0xf2426d85c509da 0x298c3ee80390fda 0x1f6420684090fc2 0x8605a87e90b6a) (w 0xfec0a9c3ab085d 0x1ad418380d91236 0xe3c2498a371472 0x1bf43908b410fce)) (q (w 0xf2454787811522 0x10343a187e114c6 0x2d43f485b50fb2 0xc1c5478a3682ff) (w 0x1f64206874309a2 0x251c3f342c78b6a 0x12841638385071e 0xe43f6802102fe))) (q (q (w 0x16d43ec8a630fba 0x863f080b50fd2 0x171427684f5019d 0xa5415f85f0819f) (w 0xb2c2f482b70532 0x1b0406d80dd0bfa 0x1f9c1c784931472 0x1bf439080cf1682)) (q (w 0x2a3c3ea87811522 0x1e7c3eb87df0fa6 0x10343a183ff0812 0x14d428c81ef0686) (w 0x1fa42da87d914c6 0x1f9419f87e1016a 0x1fb41e480210682 0x1fa459787dd0072))))))) (q (q (q (q (q (q (w 0xe61cf8b308043 0x2d43f4889f0041 0xc422189ea8043 0x16343f140cf8672) (w 0xefc1a587d90b6e 0xf6418280cf0fb6 0x1f8419c80310d4e 0x2b641fa8030819f)) (q (w 0x5fe45c84a3065a 0x1f6420489eb0061 0x33c0bf87e30b6e 0x28d42218021016a) (w 0x16dc3ec84090062 0x84067817f0fc6 0x22ac2e940cf816a 0xb2e1e28584858f))) (q (q (w 0x33e3ee80cf0fd9 0xc43538a9713d5 0x1ef451643438672 0xeac0c0847b0fa6) (w 0x1d0c3ea8a79152e 0x102420685350062 0x1f8c2db87d914c6 0x164c3f0834302fe)) (q (w 0x24dc53c40318fba 0xd0e3f086a702ff 0xce420488b91499 0xc43ed8343065a) (w 0xc605a8021019e 0x1f8c57f84ed1481 0x2952067c79f0fae 0x15fa1a1c38f0a3e)))) (q (q (q (w 0x33c25d84a513d6 0xd04010856707d6 0x2d43f284430b8a 0xebc2768a4c875f) (w 0x2d426d83430fce 0x172a1d7c4430fca 0x123c2cb86c11646 0x9241258181118e)) (q (w 0x1c842b187d50466 0xe141c783910fce 0x159c3cf87d715fe 0x1ad21d9c0b50042) (w 0xd0c24684bd1672 0x6040fe43c9871e 0x1f8450e82330faa 0x130c158850e884f))) (q (q (w 0x24e41be842d0ba6 0x1adc4aa891b1316 0x110c1a0848d0d6a 0xe4459a8562897b) (w 0x109c46384bd070a 0x29a42bf87d30b0e 0x1f9c1ff802113d6 0x10343a183b30792)) (q (w 0xd0422183eb016a 0x109e12485648793 0x12941e444bd8a7e 0x10343a183b30976) (w 0x1f941a080b507d6 0x2ada1e4c3af0886 0x139e221838f0a3e 0x2caa2b4c2c31655))))) (q (q (q (q (w 0x1f543a18181148e 0x2d42e5856b8552 0xccc58d460d8886 0x19162c38af48c67) (w 0x139c3f384430c1a 0x1f5c3cf85670fca 0x16dc3f18021075e 0xc43f683c90fb2)) (q (w 0x13d407e43af8fba 0x2b4a067c7e3019e 0x2a5c29d87e7071e 0x12942bf83ab13d6) (w 0xf263f283410976 0xb84273c90d0925 0xe3c3ea81810c1b 0x1af42f087e70576))) (q (q (w 0x172c1d98293087a 0x1d0c1e487e3019e 0x1f841f58a63081a 0x164c3f283410ace) (w 0x10a2067c021016a 0x255448d88a307da 0xece1c7848d0d6a 0x13b427a87e701fa)) (q (w 0x2aba07ec5b70fc6 0x2b7429e86751602 0xecc24787e70d82 0x6041538b4f118e) (w 0x172c15487430faa 0x164c3f2834101fa 0x33c3ec80b50042 0xece3ee8031075e)))) (q (q (q (w 0x2a5c1e4c2250bc1 0xa9c46383b3087a 0x1f6407e85cb169e 0x841d78593019e) (w 0x1f941a087dd016a 0x27cc24840cf8062 0xebe4ca850881fb 0x15fc3f384ed0949)) (q (w 0x1f9426d85c50686 0x164417a84ea8767 0x129437986cf0976 0x8342bf86310c5a) (w 0x17540ec858704de 0x260449c85530b9e 0xd0c24686bb0d6e 0xbd62b3838f0a3e))) (q (q (w 0x1a9e2e582850b05 0x1ae61b883670865 0x1c8412584bd118d 0xe141c88565097b) (w 0xecc32286a68d7b 0xece01083bf016a 0x1fb4386c46914f1 0xefc53186b90766)) (q (w 0xece01080b50fc2 0x136c27683430fcd 0x107c18f84ea8e43 0x172c31682a90d9e) (w 0x764106858704de 0x24e42a985cf0baa 0xf6435d86b71302 0x147c1a182f5091a)))))) (q (q (q (q (q (w 0x2d20ecc5bb071e 0x172a137c7ed0ad6 0x7643f3826f0c8a 0x1c84010879f0fbe) (w 0x1f642db87e30fda 0x1f9406787db0766 0x76605a87dd0062 0x29e41c7851d14a9)) (q (w 0xce427689370fce 0x292137c7e109b6 0x89c19d89c7031e 0x24dc23689d70a7a) (w 0x8cc15d85e10bbe 0x1b0433a82e505c2 0x1f544638181091e 0xa4c15482a70e86))) (q (q (w 0x164c1378b4f0b96 0x1f642db87e303b2 0x1f7405a87e10766 0x8406787db0062) (w 0x3641c78a3883b3 0x132427683fb0fce 0x5ac2e2857f094a 0x28e2137c40d0e86)) (q (w 0x10dc0898ac51612 0x1a9c2cb86bc85eb 0x9bc17a838f0fce 0x1d0c089878102d6) (w 0x298c20684370d72 0x1f52137c7e1077e 0x1bbc4858781117e 0x1f741c784db0a9e)))) (q (q (q (w 0xbd601887e50a3e 0x1f4c0c082c30c19 0xa4c15487430faa 0x2b6219dc0b50b96) (w 0x3ac0e482910af6 0x4c4097841f12de 0x1654508843705f2 0x1f8c19dc33b0b8e)) (q (w 0x1d8c13787d90b6e 0x1f6c0ec843d08b2 0x2d40108031019e 0xd0e17a87dd071e) (w 0x142c161834503f5 0x19d44c582e1142e 0x1b2436086b50372 0x1a0433f84930c8e))) (q (q (w 0x231c18f8181040a 0xa9c3a1841f0faa 0x1f7c14982a30552 0x115422885670fae) (w 0x10f413787d90b6e 0x8406787db03b2 0x147c3ee838f016a 0x2b620fdc0310fca)) (q (w 0xf640fd85cb0af2 0x1f642db87e30686 0x1f6c0ec843d04de 0x1f7405a8021019e) (w 0xcea0fdc2f50062 0x1f8c0fd87e709da 0x1d8c13787d90b6e 0x1f6c0ec843d08b2))))) (q (q (q (q (w 0x843ee8031019e 0x12f42b142f5816a 0xbd41c283911542 0x7ec3f384ed14d2) (w 0x9bc3ec85b70fc6 0x1f6c0ec843d0fda 0x843ee8031019e 0x15e453d42f5816a)) (q (w 0x2b6431982f507b2 0x1f8c0fd87e709da 0x1fb413787d90b6e 0xc43ee80b50042) (w 0x76421e80cf0fb6 0xefc35c8a628063 0x122c485849283f7 0xe3c53b87630dde))) (q (q (w 0x13b427a87e70bd6 0x2d3c56185ca84df 0x1f642db87e304de 0x29e42f0822503f6) (w 0x76421e80310b26 0x1f6c3ee80b50fc2 0xc12018c021019e 0xe3c54f40cf86d6)) (q (w 0x298c0fd870c83b3 0x9be1c286e883f7 0x177a17ac3630ab5 0x14ec53c433b8a7a) (w 0xeec49b8343860a 0x122e3e0857e8767 0x84018841500d5 0xb243844021816a)))) (q (q (q (w 0x1ae29883048063 0xc1205ac21b0405 0x27cc2a944bd956a 0x17ae59384388ad7) (w 0x183618285351595 0x17da322c2fb08fd 0x194a323c243048a 0x1bd42c846a784c2)) (q (w 0xd944ea46bd8cfe 0x1bbe59085908dd3 0xc1237ac3670ab5 0x1c262978b0d0a8a) (w 0x158a386c8b10d81 0x1bd4550472183ca 0x1d8e1b289e48deb 0x153c3cfc9f30925))) (q (q (w 0x1f060e484d68f7b 0x23223e9c3c51689 0x23823edc4d10672 0x7e44ce47dd85fe) (w 0x13d415385ca8fbf 0x1f8e48f82b68fc3 0x1772306c9290c19 0x1a6436d47e593ae)) (q (w 0xc141b8855a8fcf 0x227e2e2855a8fdb 0x16a2455c53b0bba 0x15ac24145a987c6) (w 0xe3c2aa456b872e 0x140a463c9811163 0x22c2470c33903d2 0x47421548b189b6)))))))) (q (q (q (q (q (q (q (w 0x25be25188c8928f 0x27c20fec44303f9 0xe024cac2d108b2 0xb0417149eb92aa) (w 0x110c487896a940b 0x28d6251851a921f 0x25aa520c3410859 0x13a42e14a47922e)) (q (w 0x293614e8af689d3 0x17d252ac6490459 0xb8253bc11f0246 0x174a53dc297059a) (w 0x2a3e16682e104d6 0x2a4611a82390be1 0x2a5e16188f712d5 0x2abe09081250be5))) (q (q (w 0x2ad623a84710609 0xb8255bc4451495 0x2712561c2bd052a 0xe744b14ac588f2) (w 0x8d411c81a492c7 0xf8c1ec857e834b 0x10ca56ec4a315a7 0x2782573c4390186)) (q (w 0x123a576c40f0072 0xf645594af5887a 0x2bfe1a0850e9567 0x2c06247891d0851) (w 0x2c2628b836706a5 0x542590c95706fd 0x9a05cc14d0172 0x2c8e05281eb067a)))) (q (q (q (w 0x2cbe10e82210bc5 0x29962c684a314c9 0x2b7456c83390609 0x8742b04b318946) (w 0x2cde08e898c966b 0x1d7a59cc11902ad 0x24dc21b417982f2 0x273c0fb88cc968b)) (q (w 0x2d1e1b183a6919b 0x2d2618283e1086d 0x67a47bc8f705c5 0xf6c0674b4d817a) (w 0xc72067c43b0872 0x2d4e1fd8b51865a 0xefc2c24b558782 0x2d66104899c96af))) (q (q (w 0x1d2a5a4c9d91691 0x5dc1714b5b8302 0x27f45a44b5d8582 0x146c05a851496bf) (w 0x1b5e36b850c96c3 0x26725b1c33909ad 0x273a0dec1bf037a 0xdc423f4b6581fa)) (q (w 0x21e25b3c5e10bbe 0x18fc2f84b6992fa 0x2dae324822a8c7f 0x2d461fd802f16a1) (w 0x2db6016802f09b1 0x2dbe1fd83151691 0x134a5b8c23d12d5 0x25fc0354b7389da))))) (q (q (q (q (w 0x2dde27c855a96eb 0x2de628b83670a35 0x2dee04180910e39 0x1ef25bec3930aa9) (w 0xe4c39547bd871e 0xe3c590849296ff 0x1e140b787249643 0x117c21c4b81901e)) (q (w 0x45c3ba4b838696 0x123a5c2c8010f2e 0x14cc28b4b8788b2 0x20fc2db88809713) (w 0x2e361c7837e9717 0x1b825c7c0910f09 0x1b8643a8013001e 0x1fec009800f0f49))) (q (q (w 0x4c35947a5802a 0x1e4400a8791001e 0x4c00a87a89723 0x26625c9c813001e) (w 0x26662ae856306da 0x2e561c88341150d 0x13625cbcb030635 0x128c2694b998946)) (q (w 0x2e761ed83c69737 0x17724e1c9c30b4d 0x270c2d243c98792 0x110c222877a8b4b) (w 0x2e7e1c784929387 0x158a5d0c2ff074d 0x11143b24ba3873e 0x25541bf4ba58fee)))) (q (q (q (w 0x2ea6297855c974f 0x17dc5d5c6cb0371 0xdf61a0837c975b 0x2d4a5d7c34106fd) (w 0x116442b4bb18786 0x177a4e1c9c30eda 0x161c55e4bb38b26 0x26164e18984957b)) (q (w 0x1e624e1c51f0f29 0x1e244a285b514f2 0xe6c1d08304976b 0x2ede10d8b908743) (w 0xdac494893708fd 0x14625dcc3e715d2 0xce427f4bbb8a66 0x4c421c44ff8b96))) (q (q (w 0x2e8617d8ba0977b 0x16bc3cc8bb30f35 0x13742a84bbf8b66 0x9241258b909783) (w 0xbec1cf8b1a9787 0x14f40ef8b90978b 0x1e125e3c55b0ac6 0x16c43c44bc98306)) (q (w 0x2f362da87989797 0x1e245e5879b0b26 0x99c34185f09797 0xb8c0ed801b0626) (w 0x19ac04c838105ca 0x193c45e86090d32 0xfac1c28b7b045e 0xc7c2778bcb178e)))))) (q (q (q (q (q (w 0x1c740dd878f0efa 0x2b244d8401b8976 0x13e42b241db8a5e 0x16bc5df879b043a) (w 0x159629e89c10f26 0x1e6c3cc85930fc9 0x18263c885af0b66 0x1e042ef801b0f09)) (q (w 0x2bec5e48233043a 0x1c74304879309ae 0x159419a832b0746 0x6e29e82050366) (w 0x18262ef8bb90bc5 0x9a405585750ca5 0xb8409e82b503aa 0x19d430f85fd145a))) (q (q (w 0x47424886290d82 0x1e340bd878f088a 0xd8c18240ab8f0a 0x9a61df85990866) (w 0x1e4c30fc4ed0ab9 0x18a62d685b30f36 0xe7c055c0ab0f15 0x17645da859904d2)) (q (w 0x1e4430482bb070a 0x2a6c49b80aa84d3 0x18a43cc82690bba 0xb5c10e87830ebe) (w 0x1e441c286090576 0x2cd2055c53d040a 0x176605582698a7a 0x5dc3ca8b7b1729)))) (q (q (q (w 0x1c743c087850a32 0xd942b08bc3042a 0xc143c6878b0ebe 0xf9c494893715d2) (w 0x17642ef85e3087a 0x14f40d987910156 0x6c1cf878c8157 0x1e4405582fb0aca)) (q (w 0x2ae03381328037 0x1e140c0870d091d 0x172c59482930e7a 0xf9e21e85a10f22) (w 0x1e444eb84fb0e41 0x15942eb85ca8acb 0x159627d879113ae 0x27822ebc52f0bbd))) (q (q (w 0x1e222ecc7910f92 0x14ec53186298b6e 0x1e4c2e287910bba 0x267c55b468389da) (w 0x1d7c182853b0f0a 0x2ba44eb83e10f16 0x17643c68683126e 0x1e0c3c884f90b8a)) (q (w 0x158c11983e68bb3 0x275c29d89e10f1a 0x1e444eb855b0f22 0xf9c2b28b9087cf) (w 0x1c842e543e78bb2 0x298c4bc87928acb 0x12844558bc709a6 0x1e4447d85650b26))))) (q (q (q (q (w 0x60c49584928acb 0x151415d839f0f1a 0xccc1c287910c12 0x2f0c2ac871d0f0a) (w 0xb822a2c5650466 0x124c3608675167a 0x178415d87850302 0xc1439e878d0b3e)) (q (w 0x157429d8b2913c2 0xccc1c287910a8a 0xf9c2ec8b910aca 0x15962d085dc8a8b) (w 0x16842f082770b95 0xf9e2ec83e70a8a 0xc122a2c3410f15 0xb542f045d98746))) (q (q (w 0x3145318a5e8d07 0x1c3628883670b02 0x95a390c4690bb9 0x18f432b81c10346) (w 0xadc00f80b30be6 0x1974115822d0566 0x7dc16f866b117a 0x8b402782b68347)) (q (w 0x19ac027c8bd0cba 0x68e0fb82df0346 0x142a027c1f7009d 0xfdc314463d83ee) (w 0x128c3c984ff0522 0x17142e485810b06 0x110c3c547c98f22 0xce419688b89157)))) (q (q (q (w 0x2a6e0e28b909257 0x299410d8a3d1721 0x2b26251858d0a36 0x89c112814f0ebd) (w 0x1e7428e85491556 0x1acc18c8944966b 0xf1a59ec06904b6 0x1aca5cac31b001a)) (q (w 0x2e525dac3190786 0x1aca5dcc3050696 0xbe418b8a4f078a 0x161452c8bb51772) (w 0x1e442898069167a 0xd443594b3d8946 0x2a6a58bcb17078a 0x161454482750a6e))) (q (q (w 0xc5c5818b170afe 0x145c3c882fb062a 0x2a6e2518b3d16f2 0x30405e8b6f0635) (w 0x2e2428140bd801a 0xc6437f8a6b035a 0x16742cc80bd0d66 0x145c1a883bb0afe)) (q (w 0x2de454d830514b2 0x2f62518791167a 0x2e445c48b350f05 0x2de418289f70a2e) (w 0x152237fc4a30f22 0xfa437f81ad147a 0xee434e857f0b3a 0xd4c00580670636))))))) (q (q (q (q (w 0x2a6c18280bd0f16 0xcfc59e851716f2 0x2b2205ec4a30f22 0xee434e857f0b3a) (w 0x2a221f4c4a305fe 0xfa4182853507ea 0x16343c8800b0636 0x2a2237fc4a3017a)) (q (w 0x1e445da83e9167e 0x251405e858d0946 0x8cc04f40bd8dfe 0xfa6118822b16f6) (w 0xe041c985630f2d 0x1bfe04f871d16f6 0x2f605e83151289 0x2de42c684f5176d))) (q (q (w 0xcb41828bb914d6 0x16542518791176a 0x1aca54dc0bd0b2e 0x1714269803504b6) (w 0x2a6c2518585017a 0x2d8456e8bb8806b 0x1acc18b84a30afe 0x15fc2c08bb5018a)) (q (w 0xd62518791006a 0x2e4429b88f512a1 0x164c2c0825914da 0x1c342bf43178946) (w 0x145c28d83510f22 0x128c05e80350402 0x165419683048e1b 0x2e441008b790e1a)))) (q (q (q (w 0xd43c8825914da 0xfa2386c4a3017a 0x77c0f086ff1226 0x16c5c889890f02) (w 0x7860dd81ef0436 0x2de41828315162d 0xd400587910a36 0x128c3868a590b0a)) (q (w 0x26b418381e087d3 0x13d426980690b1a 0xd41f482011722 0x1c342c08597062e) (w 0x77c5ba84a3017a 0x16345c884f509a6 0x165c1f480690402 0xd4386858114b2))) (q (q (w 0xd62518791017a 0x2f629884ef0609 0x2f428182f914c9 0x160452c85970b36) (w 0x8042c68b9104b2 0x13640f1879100d2 0x78601a88b90946 0x6cc10140b5816a)) (q (w 0x1f221f4c1e1062f 0xf742be85ab09da 0xf7601a88b907d2 0x31437fc1c90d65) (w 0x1c341ee85808e1b 0x128c26c85cd03c2 0x3dd806a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,139104395567134),(16,46),(19,515043509127709532471063355532),(24,940939013525403965817992208413),(26,1094503917571072030),(28,72846451646456524242059469),(34,70124486732194071539032209),(39,124825538748690652589318155),(53,8892398125847609508040),(85,111610900471954),(90,8966185102142648705054),(92,8117414157133615882380),(94,72846525446946367144231124),(100,1657386792527462417),(103,8412701700842472407194),(126,1661881594988331040),(134,12684976266),(135,13318999609771288756258),(154,14631010459),(155,7822338331537795268742),(157,2951812335760220307470),(169,1558361475654434842),(188,702614870398582801),(191,76473745663678469782593736),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,155186539809360769894013406616960666820642),(210,122105197422654854925770786),(211,92918531571846),(212,95117554827398),(213,99515601338502),(220,194621209362531),(222,17115838850114959986196219847254360074),(224,1324114368224616454),(229,126455112851590),(236,13577366650333239771233),(237,1139543212648267957),(240,8966176092740343914526),(253,9335174031210213761239),(254,37782510941170765541015584),(255,10994736881380184383498),(257,11544125578),(299,1378164161628233746),(302,133052988022930),(308,1139543210836074669),(311,132506721296465),(317,1135043461982617785),(327,1085494518219423945),(343,1116994424494465176),(355,37783211921949166198521888),(357,1094498968963268755),(378,1085497268139303115),(379,14499591248083033849922),(393,12027736550504451858438),(395,12148105354),(404,15200585535083281694728),(408,109412682498185),(413,1139544862318100653),(417,626472924476876542457211945160),(419,2951812335760220307473),(420,12175328519691929477130),(444,127008023134343),(446,1504261105521393734),(463,1085492869623087313),(464,1026944424327389329),(471,109416679050661412314103857),(473,626472924476876542457144828104),(474,12470512451469814947858),(484,139104597278893),(487,623997044324487282064988283088),(494,73450914551750889728614430),(499,1139547611097038878),(500,8966176092741015265310),(526,127558852821063),(531,8892393620597372199057),(557,2028478672963555933725056765018140),(576,1135030266232520860),(577,1585329197751205905),(581,9003105606939157643476),(592,16242262243),(594,15705358563),(595,16242229475),(596,8929287106547042967691),(606,626472924366164552817562976456),(614,8966104026352293486731),(625,11806353092076122865689),(626,13577348635934797078569),(627,176478126473248),(628,7627077364375599745628965194629160),(629,13282196222757367775272),(635,1058466873409249419),(639,75264635363109006095089831),(640,74962293209726508034818248),(641,1117024664621220008),(660,14610325769466728251436),(661,2515288693821595256373964144181282),(662,13429788193594314162220),(673,1135039063399415980),(674,119853948690462),(675,76171219020335037466517712),(676,1135039063399170220),(678,127008761258119),(690,1139547610761887925),(692,5050916748228279694518374927654944),(693,4169450602747650113553),(709,1139539913509396685),(710,1094504467595583690),(712,13724918087124272185396),(722,9150688575525389566132),(723,1117027414004367540),(724,138554908754100),(725,1135043461982617780),(732,1837534626316075094),(747,1139544862318485692),(748,8892357580805304320145),(756,14351864145614343323654),(757,8412701696994047139994),(758,14499438098204019736582),(759,14647012050793696149510),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,3023169),(765,3514655),(766,3547451),(767,37783101309053563839332412),(770,4612194984015260246045),(771,3481873),(772,9335115476167445512380),(773,3547409),(774,626472622208501129055070486728),(778,3547417),(782,3416349),(783,1121528814205984944),(784,3121439),(788,14362140702),(789,3547423),(790,14499591230488700059682),(791,14647165183078376472610),(792,14794739135668052885538),(793,1135039612953878729),(794,1801505829297111126),(795,16309330098),(796,3186983),(798,13355929156955920621615),(799,11031603344631304355874),(800,3219755),(802,8265136760399987286172),(803,123616834470152191827386402),(804,2629935),(806,3481903),(808,3547439),(809,34458075442046894512341010),(810,3219763),(812,3350835),(814,3383611),(815,2580783),(818,1711498158918041660),(820,80273610948675),(826,3547457),(827,3187043),(828,2028448957264014187361745860968463),(829,1765477032278147158),(830,14647165200672710262850),(831,14942313105852063088706),(832,15052993570294320398402),(833,1139544860908757149),(834,133602609111139),(836,1819520227806593110),(837,3219811),(838,3187019),(839,3318091),(841,11584965138294637936671),(843,3481935),(844,3514703),(846,1139544311555875029),(849,3449175),(851,34458075464564892649193490),(852,2842911),(854,1121528814205984976),(856,1139547611231568050),(857,80273610948638),(860,130306826453197),(862,2434178864865468816033824912195636),(863,1288047087694594065),(865,3285347),(866,3285357),(867,1035908187906162790),(874,139104530219189),(875,1364650067902414890),(876,2974043),(880,8929034874177625145458),(882,1080944184179867760),(884,125359158288584),(885,1085496717980950733),(886,1116972981198831736),(887,2434178864865468816020628893401122),(890,9298244509318241714379),(892,1053922586415644778),(893,26296350451642499535708185),(894,53328394534929),(895,1040423332942528542),(896,120960977158219),(897,3449209),(898,2842959),(899,127008761372807),(900,1139543212648333516),(903,8412526043962317013138),(907,1058469622188753101),(911,1558304301049856026),(912,1139544861982810317),(928,684627416971264024),(945,1026942225236975816),(959,11806208973589243494429),(975,202866405539872),(976,2951794321361710825489),(978,1026919682631073850),(980,80273610948672),(981,96718529974002585207808025),(983,963869287847886934),(985,981864992377716826),(987,1008886590141939808),(988,1414228693312036890),(990,508966138500882464),(992,127558852591751),(994,1085489020191482032),(998,109411771653769707727052827),(1000,1135006073687965820),(1001,1094495670428213395),(1005,9150666051479402201286),(1006,9335169527061703000269),(1007,145657469730894100294040714567449183404038),(1008,136905574113449),(1009,1562782060006162458),(1010,1139544861982884049),(1011,2974031),(1014,72846340947973834312122568),(1102,13429788191944845393964),(1103,1121531013564825808),(1104,9664602161),(1105,1504264404458881094),(1106,125358554357963),(1107,3383583),(1108,2629919),(1109,981853444753825822),(1110,1292568831210160160),(1111,10551947470165694996502),(1112,1657452763561074736),(1113,1292568830941724704),(1114,1139540462862180509),(1115,1008859099196284955),(1116,1094503917638443206),(1117,125358755643545),(1118,3383599),(1119,1585320400517603359),(1120,1589788262728417302),(1121,1589788262728384526),(1122,2892091),(1123,1914091971019546672),(1124,74962256293719262832951494),(1125,1139547061408858332),(1126,309519165923712734181814820878),(1127,11806425149669892284448),(1128,8855419025868775497821),(1129,2482463),(1130,8855139778499468304443),(1131,792347517355601883927392223264),(1132,15436791929),(1133,16644882646),(1134,10551947470165694996494),(1135,86441775180659589822799886),(1136,136355549880497),(1137,1080956830509564006),(1138,990912328101912715),(1139,11142315338119512449038),(1140,1360145914559447054),(1141,1008885485730537503),(1142,1058470721632542810),(1143,11806479192865622130736),(1144,126457864577158),(1145,1364608281359892494),(1147,19647258443765338347929626),(1148,995363693812990016),(1149,1139543212648366288),(1150,9187564044325960188108),(1151,8412728728488691105946),(1152,19647258394216945615552526),(1153,3121505),(1154,963850593868234838),(1155,1292586425543950368),(1156,6235720156976914792584),(1157,3514721),(1158,2892097),(1159,309514329630138468605683433504),(1160,29319845686888028388589600),(1161,2744623),(1162,166581380890638),(1163,1445724207111176252),(1164,707150362641645626),(1165,3383643),(1166,2892123),(1167,2842939),(1168,3416379),(1169,2580767),(1170,3121499),(1171,2028448957264014187371642338213922),(1172,1139536065151606984),(1173,133606435250377),(1174,1445681871819423758),(1175,16980418716),(1176,16980418780),(1177,9335065931623943520416),(1178,138555109851260),(1179,1139536064883155144),(1180,3416445),(1181,74957828291418468139728920),(1182,136354475982944),(1183,14315123807345938333762),(1184,16980418748),(1185,16644751418),(1186,16644751390),(1187,12765561280206010277917),(1188,16644980800),(1189,16242098240),(1190,1139547611231699122),(1191,1044962122311327955),(1192,1094504467595583658),(1193,19647258394225192422604814),(1194,3383631),(1195,2892111),(1196,3416411),(1197,9298280537558256320614),(1198,2744607),(1199,1292568831210225696),(1200,9187528005075795230806),(1201,1139543210634641553),(1202,1134992872366907451),(1203,1035913683047817277),(1204,1089956879381569597),(1205,11806479192865622065184),(1206,19647110820264355939139598),(1207,614091710584585833374241325254),(1208,16309330130),(1209,14508844000472858901004302),(1210,132505111175335),(1211,133055269101654),(1212,16242098279),(1213,126454307012635),(1214,16711983288),(1215,16174882992),(1216,3481969),(1217,1562766664964194318),(1218,1135030266030686301),(1219,129206173802669),(1221,3383659),(1222,94905289007684416478355482),(1223,11806208971939372072977),(1224,34156139369233948128624654),(1225,34156139382775536758947882),(1226,4612122903328592232477),(1227,3121515),(1228,9298244509318241452204),(1229,1418702609883824188),(1230,2028404384168011861222355525255174),(1231,132506990542897),(1232,11142315338119445266446),(1233,19647258394225192691040270),(1234,309504657042841299420975341582),(1235,136347495784491),(1236,103915862712458),(1237,129207784136843),(1238,129207784038539),(1239,1139543212648317098),(1240,1139544862318485724),(1241,9335079442422691348680),(1242,3481963),(1243,32644945066126123295129626),(1244,1418692713071067178),(1245,139104060407989),(1246,13355929156954310008879),(1247,3416427),(1248,1085497268072218825),(1249,1053911039865626654),(1250,1139547609688088764),(1251,131951059542065),(1252,1080943079768596527),(1253,14020088508102268911676),(1254,1094495120404332698),(1255,13577366650333239574576),(1256,1026944424931451080),(1257,702630265642000443),(1258,125359158296776),(1259,15302631633),(1260,120410617782426),(1261,134705476894920),(1262,125359426822348),(1263,103915929870492),(1264,136904500322508),(1265,58828167438379),(1266,1026942225236984008),(1267,34156139261147557071765518),(1268,123709823721632),(1269,227054520418318),(1270,8043744272225300602907),(1271,14362927238),(1272,3579082717203525926944),(1273,3023201),(1274,1139539913039519898),(1275,133605831188693),(1276,1094498968963555482),(1277,1139544861244612796),(1278,118211594494102),(1279,157786428899360),(1280,98416760938634),(1281,10551929440923711389721),(1282,11806208973588706623517),(1283,125359426732185),(1284,127007620407462),(1285,1099011915513651410),(1286,1292566082363932698),(1287,11585118263981107462170),(1288,1053963273782313164),(1289,11806479192865420607517),(1290,508960090381434894),(1291,13356005721448725102666),(1292,1121528813870252208),(1293,12765628834750780399645),(1294,8892375604000107921581),(1295,157786428801056),(1296,3579028655864109285390),(1297,11584825526706189361181),(1298,10551803340134145040406),(1299,68916704768357243251392650),(1300,12765709902292852490266),(1301,190771777732640),(1302,3579082731498653351962),(1303,1139539913106366621),(1304,1585329197751697440),(1305,1657386792527863856),(1306,1094503917571096746),(1307,436893149286678560),(1308,3579028655864109285398),(1309,11584848044704326213661),(1310,132506655146153),(1311,193520556646432),(1312,1558304301117038618),(1313,228704928890912),(1314,968389381894381703),(1315,309517654212968340240143351840),(1316,1139544861982810325),(1317,3579082717203458818077),(1318,36573585126059736060657689),(1319,1062978719844090060),(1320,9298240006267967611082),(1321,626472622171585122908373622984),(1322,1445681871819456526),(1323,123709823778849),(1324,133605831123122),(1325,133597307232307),(1326,8560329705974331408583),(1327,119861130453138),(1328,209464549187676),(1329,136904500240588),(1330,76171292834334579537576138),(1331,29319808793396580555415574),(1332,136905506832565),(1333,1044962122311319752),(1334,136904701657257),(1335,125358487208136),(1336,1085494518957547718),(1337,62871706699349633019265160),(1338,136905506963637),(1339,123615100291544634567647238),(1340,1139547611231781084),(1341,11806479223652350337056),(1342,129758143275051),(1343,12765561280205473407007),(1344,74961665925842512922607814),(1345,1058466873409683661),(1346,1085494518957662409),(1347,3579082725450802528270),(1348,76171477315282266889027794),(1349,309519165813032273038830600224),(1350,29319845686892974311727121),(1351,114859759342597481028821024),(1352,117269494144196338226946082),(1353,3514715),(1354,1139544312227045589),(1355,37781330205425513064038426),(1356,1414228693312036906),(1358,2730433392477196206094),(1359,13577366650333239771216),(1360,9298244509318241714380),(1361,1292583126337929242),(1362,9335151511563212128460),(1363,8296213655892576140887563882840074),(1364,1012672734756945604285477224482),(1365,4612172457219889520669),(1366,12765709907790410276893),(1367,122407096840658888262115334),(1368,76473450461721297466007696),(1369,119861130453143),(1370,1026944424931295389),(1371,3579078213603831447581),(1372,123708816728209),(1373,1558361475721682970),(1374,133602609111123),(1375,134156726722611),(1376,120960976511003),(1377,11806208973589042167833),(1378,1139547609218121885),(1379,12765709898993713274909),(1381,9335169527061367455956),(1382,544757697290793403921059741836),(1383,1121523315976626377),(1384,968389378673074311),(1385,16309305557),(1386,127558852591785),(1387,1062978719844114637),(1388,127558852821206),(1389,7383693401798483610300883088785451),(1390,133606435250389),(1391,100957333674372041076719688),(1392,1062978719844090057),(1393,235851754471504),(1394,98832305488410670100766730),(1395,120960977551507),(1396,1139536064882999453),(1397,9335115476166841434269),(1398,9187564045425740382433),(1399,209463475404832),(1400,4612208489316651335712),(1401,623996742166823858302160109778),(1402,193528878342176),(1403,3579082717203525992480),(1404,132506990485703),(1405,132506990485680),(1406,1058470172011749515),(1407,1630361895557619754),(1408,3579082731498653696032),(1409,127008761258150),(1410,1135043461982617789),(1411,8966180598543021744346),(1412,8670987648019666911370),(1413,29319845686869884500394006),(1414,139104396075209),(1415,8929215044004330766538),(1416,8929282601297611768013),(1417,8892357587952868163744),(1418,777500098112323837167787278395),(1420,8892357587952868188320),(1421,9298244509318174605513),(1422,73148646153823890047664332),(1423,626470808782878213465190269129),(1424,508960089173131278),(1425,70427603630808318149271692),(1426,1441253589946695712),(1427,1026942225773822109),(1428,136904500150425),(1429,5050916748228279694518374927663136),(1430,2150183021712667094620374800023562),(1431,139102986313901),(1432,8966176092744169734348),(1433,1139544862318362829),(1434,343044507503655349990899240403052985278494),(1435,94905289007702009469853725),(1436,10551947455322220896270),(1437,1139539913106604205),(1440,1085496718383489169),(1441,11806479192865622130720),(1442,9335079442422691332250),(1443,1008921229120831632),(1444,1026941125658214554),(1445,101166211055667),(1446,98416425255046),(1447,139104932921525),(1448,1035946125889290383),(1449,1035946125889290374),(1450,8486488680432355401862),(1451,1094498968963571890),(1452,16616688737389691836617105506075492358),(1453,8043465016613079097377),(1454,11806208973588706598929),(1455,8412701704141543784598),(1456,129207784521866),(1457,127007083511974),(1458,309519165923789313519569469472),(1459,76473561110659443088392348),(1460,15369437304),(1461,1445681871819456550),(1462,127008760782983),(1464,96718677547955175890878481),(1465,1121528813870399654),(1466,8892398125847609508016),(1467,1121528814205796553),(1468,129207784546474),(1469,9664061455),(1470,1657386792259026961),(1471,1008885488952279121),(1472,123154966511649),(1473,1058469622188712090),(1474,131951865233435),(1475,1585335794820972573),(1476,1085496717980573866),(1477,131956832125040),(1478,1504264404458881038),(1479,4295352335),(1480,98967590600734),(1481,98967590600768),(1482,8043744303020015943879),(1483,8523413693230698774662),(1484,1094503917571063974),(1485,1094503917638443174),(1486,995415378779332754),(1487,193521630584864),(1488,123159598211216),(1489,8892375604000980631728),(1490,1008892084679827514),(1491,227054520451086),(1492,1139543212648366256),(1493,224308023312483),(1494,282281160255261575416230772770),(1495,1504261105521393678),(1496,8966153565944704819334),(1497,1139547611231781052),(1501,1085496716369961130),(1502,990912328102027403),(1504,13577348635934797389872),(1505,1085466478122246174),(1506,76171219020334487710736585),(1510,16241057822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfe26c825b0dfd 0x140a386c43d0bc5 0x1e742c980b515c2 0x16141e2858107ba) (w 0x13640f181e10dfe 0x2d601a88b90946 0x8ac45e86e716f9 0x2db404f871d0482)) (q (w 0x2d419a833d0d66 0x164c00d87970a06 0x16042c283dd0f3a 0x85410c87810dfe) (w 0x7bc0f083e91722 0x13640f181bb09b6 0x2d601a88b90946 0x78c29b86d51721))) (q (q (w 0x145c01a88b909b2 0x26420f0c4a3016a 0x27c38e8b7b0482 0x22e426d86ff135a) (w 0x147401a84d90376 0x1e0425180b50a2e 0xcd419e85ab0b02 0x13640f1850305f6)) (q (w 0x6cc3cb80351172 0x2de42a482270442 0x128c05a851703c2 0x1bfc0338b348433) (w 0xeec1ef878b0f06 0x16544fb8a590afe 0x1e4410c84f3060a 0x2de428b80351172)))) (q (q (q (w 0x128c05a851b067e 0x96452c41e183c2 0x7845c480bd1722 0x22e426c81e30f22) (w 0x128c05a8517006a 0x2d60338138806b 0x78657482d70bcd 0x223a062c0c504b9)) (q (w 0x2a4c4a342198682 0xbe450343dd8756 0x1bfe01a879887d3 0x1e062d785ad0f26) (w 0x2dd23e4c1831349 0x23d64cc85cb07c6 0x7024c4c4fb1331 0x1b3c31c82f7000a))) (q (q (w 0x12b40e984eb0d9a 0x1c740c1878c800b 0x166c341418391d6 0xbde29a85e283a7) (w 0x1462341c4750935 0x3f42aa46cd83de 0x1b3e23188fe81fb 0x23ae1b1836d0a31)) (q (w 0x55a4c8c09102b1 0x24459049a58122 0x168e2d183049537 0x18242f0836d13b5) (w 0x24424edc33313ae 0x2742488c2c102f6 0xb642f14ac98806 0x107a570c37500ee))))) (q (q (q (q (w 0x2aca58bc2f905fe 0x60c5c04ab387ee 0x29262cc8a488307 0x12a2387c0150e1d) (w 0x12dc05e44a98966 0x2a264b88a88817b 0x13fa35ec4b10d79 0x5ec4ca44ff92fa)) (q (w 0x7860da81e0932b 0x28724c4c1ad1311 0x64c0de4a1d836a 0x1e603c8ae0837b) (w 0x2932570c2f9163d 0xdcc03c4a4d8302 0xdce3fd87a480f3 0x16ae52c85ab0b01))) (q (q (w 0x4ca015c02b15a1 0x29723d2c00b001a 0x123a52ec8b90946 0xe4439c4ad19216) (w 0x2c8625b8a4e963f 0x2cd625a84b70ab9 0x2cf62698b030a05 0x1e5259fc33f1719)) (q (w 0x1a41014b6f8682 0x80a5bac5170a2a 0x25442c68069042a 0xdc03e80989703) (w 0x1f608784ea806f 0x1522087c27f0b95 0x1bb25dac51716f2 0x21e40078013002a)))) (q (q (q (w 0x13665cb84d8976f 0x2e5e2ad83751541 0xcea36cc6d90a1d 0x27725dcc53d0b4a) (w 0x540d04bbf88ea 0x2f1e259800f0026 0x1cd25e4c0150335 0x18c43334bcb8726)) (q (w 0x2f3e19f842c8ccf 0x15fa5e8c36306a9 0x3742fa4bd3877e 0xfec19689d497ab) (w 0x2f5e120871c93ab 0x2af62158abd0ba5 0x1e645ecc0350f29 0x16a62d485ca97b7))) (q (q (w 0x2f7615182a7178d 0x2f7e03280691399 0x1d4400980150e81 0x5625f0c751001e) (w 0x3c37c4be387e2 0x1be643680150026 0x1e844c084bf16f9 0xe4c46e81270c4e)) (q (w 0x192416f4be58102 0x3c0ce4649845a 0x45c3b64be7802a 0x2fae0ab88dd17d3) (w 0x1b5e0fb86d711cd 0xad40fb81170ee5 0x2fac31189210566 0x2fbe2c985ca97db)))))) (q (q (q (q (q (w 0x211a4dbc1f7136d 0x49c5f44bf18682 0x2fce1b583a697d3 0x4c00a800f0f6d) (w 0x474093875e97eb 0x1e0c06f87f297ef 0x234c46e4bf98e8a 0x216c5fa4bfb845a)) (q (w 0x5400786c697eb 0x1b825fec86b0026 0x244c1bf46e1802a 0xcfc2864bff845a) (w 0x300e1df8b5e9803 0x10dc4e683390dd1 0x24446146e9877e 0x2443c648c39462))) (q (q (w 0x301e11f82e2980b 0x25ca1bac3750a91 0x1dc23e4c098122 0x25b20a3c14b028e) (w 0x1bda605c23d00fe 0x99412b85910cb2 0x272445088188cb3 0x228648b88ee8def)) (q (w 0xaba48bc51f0c79 0x1f8c21642af8366 0xaf414b81a29393 0x2cf2606c5ad0b5e) (w 0x80c11581ad0376 0x16344a8806903de 0x1fc0ab4c0f8946 0x19d42714c11824e)))) (q (q (q (w 0x3056228867e9827 0x2aa2271c29d09c5 0x1440ff4aa9859a 0x30661c789ce982f) (w 0x306e22a84510d01 0x305e1158c17045d 0x2eb260ac4551829 0x17442c4c5890b1e)) (q (w 0x30760ee807c975b 0x307e268832b14d5 0x8ac116801f0381 0xe561ca84929843) (w 0xb8c33889811831 0x308e58183049833 0x30962f886391841 0x236c2d684a31081))) (q (q (w 0x16fc2e84c279086 0x20cc3e9876a9853 0x30ae21e844308b2 0x17d4189c6870625) (w 0x2bc42df8af68d0f 0xadc560850e95ef 0x17a2616c65d1316 0x13b42e54c2f8246)) (q (w 0x14a631785289863 0x1582619c4db09a5 0x23ba61ac727074a 0xcac33a85630466) (w 0x2f42e888b90e2a 0x160452c8587060a 0x2544251851d0a62 0xd2c28c4c378586))))) (q (q (q (q (w 0x2ae45034c398a62 0x20d4393876b1877 0x20e40b8816d02c6 0x2df261ec1690e92) (w 0x29641e34c3f848e 0x103c1cf4c418b0a 0x24e44ac8abc9887 0xadc491815a957b)) (q (w 0xad4568866282b7 0x3116164811708b2 0x311e16a82d70f5d 0x2ba2624c4f11751) (w 0x312e29e85e315f6 0x154c248851d0e19 0x19c433989811216 0x31363548a1a8e1b))) (q (q (w 0x20ca627cafb126d 0x314608981270872 0x1782629c9db0935 0x2c4a62ac27304ea) (w 0xf940a84c57881e 0x126c20883a098b3 0x7ce0f987de98b7 0x1ab23efc5930bc1)) (q (w 0x22fc28e8c5d870a 0x20fc61885870ba2 0xe1445f4c5f9076 0x318641f89610ac6) (w 0x23d4631c3e31439 0x20fc4b0861f1862 0x268a632c83b1072 0x103c5d14c678122)))) (q (q (q (w 0x31a641c883f12c2 0x15844bf83710609 0x18f434285d098d7 0x30be08f8c2e8d0b) (w 0x31b624d847513c1 0x1b6a637c53b0609 0x18f40c08c7195a2 0x128c594883d0e92)) (q (w 0x11ec236848b093a 0x1f7c28e843d08f2 0x20d441c85931766 0x8cc1174c739076) (w 0x31de04887d898eb 0xbec17f89f70979 0x31ee49b85e098f3 0x21604580850be5))) (q (q (w 0x1582045c5990bc1 0x1c9c1d28c7d8a5e 0x8cc11f823d107e 0x1c9c0c48b1298ff) (w 0x20e411f823d107e 0x320e1d2849a9903 0x308e25185991845 0x1daa635c3e118d5)) (q (w 0xaec16087df08ee 0x321e469822c990b 0x322622181271579 0xd44182854d1209) (w 0x44c62889f90696 0x20e46138c7702ae 0xd222a6c8db0fe6 0x94118838303ee))))))) (q (q (q (q (q (q (w 0x48c53b868d0046 0x55c0ac8c1b127e 0x11542288091147e 0x25544858af70886) (w 0x19ac33988a7117a 0x20dc410817105c2 0x1fcc16188350f5a 0x1a3642287d91086)) (q (w 0x1e22482c3411391 0x30540d2468d8d1a 0x1ad44b58a3f1917 0x8d43294c8d8cd6) (w 0x2b40fb88e70566 0x15340ac8157107a 0x323445388bd0cba 0x20dc4108c2b0122))) (q (q (w 0x159c14b829b0f5a 0x110c419843d0fb2 0x1e240b8868d15ee 0x20d43f982c31086) (w 0x16b4421468d908a 0x1a363468c2b9082 0x322609387b91911 0x1eba646c34114fd)) (q (w 0x29a2647c2a3054e 0x13e418287af0776 0x158c299853109f6 0x1462648c8390ac2) (w 0x3062649c2150442 0x228260cc2c3047e 0x314428c843d0a3a 0x229c324815703de)))) (q (q (q (w 0x5c416182e30cd6 0x2dc32c4649906a 0xad421585d307a2 0x188c49089591272) (w 0x2de221812711ba 0xa541c1833f0c91 0x18d407281bd098e 0x47c01180090c22)) (q (w 0x22f44aa8157045e 0x19ac0fa81f1114e 0x208417189a31202 0x1f6404887ad106e) (w 0x16ec2b3878902e2 0x20d442282c30d1a 0x231458a46358fe6 0x16541dd83e10926))) (q (q (w 0xe141ce83a3060a 0x8cc11e8c910e4e 0x2dc41988390c6a 0x1e240b887d90122) (w 0xb0c34685bb0ace 0x18d63f98835108a 0x1dac57d8b271859 0x318408b851d098a)) (q (w 0x242c0ab82310d0a 0x229c45e898b1272 0xb84335866d0ce6 0x152c41c8293050a) (w 0x20f40fb89a30466 0x24405b88330c6a 0x159c3c481710fb2 0x2114161868d0b76))))) (q (q (q (q (w 0x23f205bc7f3106a 0x14fe2b085630a7e 0x14fc2ecc39d0bb1 0x29d43d78ad30a7f) (w 0x319425d8649894a 0x1a3441c8989016e 0xb0c4d182330a96 0x7dc3e4872702e2)) (q (w 0x20d44228635107a 0x1f643c480910fe6 0x18d621e8c50816f 0x242c0ab8b3f1462) (w 0x19ac33988a712aa 0x2dc41f823f05c6 0x1e240b887d90122 0x1fcc41a88450586))) (q (q (w 0x1a160fb82b2816f 0x1c9c12582490f5d 0x1f2611989a30106 0xadc15980b30d4d) (w 0x242c2d98c609143 0x22ba462c8350ce6 0x1d405048fd81b2 0x129c21e8568962b)) (q (w 0x45c3b58b89029a 0x64403f81570226 0x85410e821f0e4e 0x1a341548c8f0492) (w 0x229c3c487d9016e 0xb0c11982e30cd6 0x202c41a87f3108a 0x87c2d98c5e843f)))) (q (q (q (w 0x19b433989391216 0xb0c41a823305c6 0x210434687f3108a 0x20fc3c4880b016e) (w 0x187c2d9883a843f 0x21043468c8f0a66 0x25e46324b89816e 0x20fc10f8b8918c3)) (q (w 0x87e40580b70d1a 0x2cfa5c4c4431461 0x18d40ab4b3f8122 0x242c59f80911462) (w 0x19ac33988a712aa 0x20d410f823f05c6 0x1f643f988450586 0x1c9a10fc7891016))) (q (q (w 0x8cc12488e700fe 0xb8433588c5117a 0x21141618293191e 0x2dc420868d0fe6) (w 0x242c62f4635907e 0x19b433989791272 0x2316161883505c6 0x318259fc33f18a1)) (q (w 0x211431a88c50466 0x1fcc41e80b70d1a 0x87c41e8c190fb2 0x211441a87f30f12) (w 0x1e2205bc80b0fb2 0x202c05b821f82e2 0xecc1e340b7906a 0x15fc569825b12fe)))))) (q (q (q (q (q (w 0xece41c85930b02 0x1c321e3c5ad1081 0xce45744635871e 0xa4219ccbef0fbe) (w 0x128c36a468d8376 0xadc53e842c8e1b 0xb8c335865d1236 0x20cc4f6876b0582)) (q (w 0x10f441c893715d2 0x25fe1d189c0918b 0x314605b870d078d 0x2bec3d782170c11) (w 0x2e044a88c7d1892 0x31441e3852f1072 0x314605b884311b6 0x139a62fc43d0bc1))) (q (q (w 0x14d461144e7871e 0x1dac57485e30bc2 0x139c17182bb0582 0x20e43d781c51606) (w 0x1c34251823f0fe6 0x193c21e8ad09847 0x7bc10b822b0bc6 0x14dc59e89510376)) (q (w 0x8fc2518c23035a 0x314446d83c7107e 0x1f6405b880b106a 0xdec2874ad19086) (w 0x19cc4c5890b0926 0xaec17189a30cd6 0x18f21bdc7f303ee 0x178428e843d18e2)))) (q (q (q (w 0x1b5424e837b0bbe 0x18f21bdc7f30b36 0x262c485849304de 0x9be171866b0ce6) (w 0x18f4287835d0a59 0x308432589bf06bb 0x17dc31686e30c76 0x134c24e826f057e)) (q (w 0x1ebc0e684f1038a 0x20dc4108c0d06f6 0x210c2e688350f5a 0x152c25d87f303ee) (w 0xa6c32e88a0839b 0x7dc17181a30cd6 0x20c1a08bfe84df 0x20cc12483850e4e))) (q (q (w 0x2ba42368c4b1382 0xaec16085e30ed6 0x734102853d04de 0x20e441b88210ace) (w 0x1fcc0fb88430f5a 0x73642183c70976 0xacc15b811b0ca5 0x19844da835c8237)) (q (w 0x12743b586e30236 0x97c36a82d50bee 0x7dc2e687ad106e 0x2c9208dc5670fe6) (w 0x10436e81ed0cea 0x282418d849d0c7a 0x158c26984d70a3a 0x10627881c50aba))))) (q (q (q (q (w 0x7b627783a30ac5 0x177c2f0853b13c9 0x9642cd811b0b06 0x1fcc41c80410f5e) (w 0xc1208dc1ed0a96 0x178c2f0853b0b32 0xaec160876b15d2 0x10f4482435d9072)) (q (w 0x29242ee883313da 0xe7416b83050b32 0x46c29e85610c12 0x1fcc0fb883906ba) (w 0x45c3c4411b83da 0xf1a1aec7f30ed6 0x8e411a87270236 0x210c0e68233047a))) (q (q (w 0x15420e6c8db107a 0x68c290837b8b82 0x19c42d6898104de 0x178a290c23f05c6) (w 0x18f4296c51d15ea 0x192c32789bf1216 0x1b2c31d81b91842 0x159c0fb85f70c5a)) (q (w 0xa6c31a82e48d97 0xafc15d823f0d96 0x20fc25d8521057a 0x20dc3d687f31086) (w 0x236c0e683c71042 0x202c4218ad1107a 0x7363ec80b7106a 0x29e415d843d13e1)))) (q (q (q (w 0x20ec4bc852f1766 0x1c9c1ce87088d97 0x1b2c119823d18fa 0x2a644a646cb9072) (w 0xb8c33589790cba 0xce419d8c8e920b 0x1dac4bc88390b26 0x7dc48282bb0582)) (q (w 0xecc4bc433b8fe6 0x129419dc33b0466 0xece41d86cb107a 0x1f240f788a50a31) (w 0x1822365c8390576 0x1f942cf86cb0666 0x20e429788fb1752 0x1b2e1d984ed169e))) (q (q (w 0x17d425085670b71 0x6ec00f80b309a6 0x13c11582b70566 0x268c33588bd0cba) (w 0x7e0fb84bb05c6 0x1c9c29e80410f5d 0x7c119823d0c3e 0x16ec3f987ad1042)) (q (w 0x10641e84ed169e 0x1ebc29e8af914d5 0x31cc2508a6d09a2 0x10415d82c10ed6) (w 0x12ec2768b4f0d96 0x13e41a87f30766 0x154421e851d14f1 0xece5f784db13e2)))))))) (q (q (q (q (q (q (q (w 0xb8a365c43d1461 0x20fc11f82bb09ce 0x20d405b87d9009e 0x21023e4c1cd1016) (w 0x19c42d989810766 0xce44bb43b385c6 0x323c1d982c10ed6 0x20ec41a87f31072)) (q (w 0x14dc5d989788767 0x20fc11f883b0766 0x18d441a43b3809e 0x279619684d692ef) (w 0x23143d784f3038a 0x1fcc2ef85e30b42 0x7144f2841e8bbf 0x172c3d7859f1652))) (q (q (w 0x27966478839169e 0x27161828ae91389 0x177c29a89e509e6 0x25dc17182c10ed6) (w 0xb8a2efc7f31072 0x146231ac23f0c6a 0x8ac0f782b1179e 0x1ad40dd86511236)) (q (w 0xcb424784d70d82 0xb043b5846d1066 0x10f446284f30c6a 0xecc2ef85370bc6) (w 0x8fc41a87f30f92 0x2dc0e6804f107e 0x24121d9c7d91016 0x7a2efc83b094a)))) (q (q (q (w 0x19c44c085df1162 0x1eb441082bb05c6 0x20f40fb823f0b76 0x11b424546358fe6) (w 0x25e42c98c790fbe 0x12942ef82c10ed6 0x20fc11f88391076 0x15422efc83d03ee)) (q (w 0x136c4c0890b0a5a 0xb8c00f86710ce6 0x8fc2dd87ad1042 0x14b631a87f3107a) (w 0x2ba42f3851d0f79 0x2d3c2d084db09e6 0x31cc2508a6d0f5e 0x20e429682c10ed6))) (q (q (w 0x20fc31a85df0976 0x14b63f98835009e 0x7c33884db118d 0x2baa2d0c23f05c6) (w 0x179e41c8ad909e6 0xb942a883951839 0x22f4485866b0dce 0x2c0c4e243958c9e)) (q (w 0x15041ca822b0376 0x31cc25085e70a3a 0x168416082bd0ed6 0x177c25d852d040a) (w 0xecc41e81f70c6a 0x16ec027883f047e 0x20dc41087d9039a 0x20d43f987ad1072))))) (q (q (q (q (w 0x2baa027c0b71016 0x87c02740b792fe 0x30ba027c80b106a 0xa5c12b41cd8046) (w 0x7bc1288657186e 0xadc15a80af010a 0xb0c09388af11ba 0x21632e88a70ace)) (q (w 0x27e410fc92b0609 0x1bac63b81570226 0x208445380851066 0x202c3f987ad1072) (w 0x1582042c7890946 0xe940f68ad300d6 0x25ac5b882330e4e 0x1fcc41c80850cd6))) (q (q (w 0x1ae251804f1016 0x14742e885bd0aa1 0x22f449c8981181e 0x25ac335866d0ce2) (w 0xb0c035883f047e 0x236c421880b0fe6 0x8cc11e8c3480d7 0x208428e852304de)) (q (w 0xb0c02787ad106e 0x18f2042c80b0fe6 0x8d44da870b175a 0x2a5c330865d0472) (w 0x9be0fb82c3056e 0x10dc0c383bb0841 0x20cc3b58b2711fe 0x44c3c48127022e)))) (q (q (q (w 0x20fc5e2808504de 0x159c035883d0a42 0x1eb441c88371042 0x202c3f982c3009e) (w 0x1f6446d84bb1086 0x1ae42183c7108a 0x2782042c09111b9 0x1c9c1d285610a62)) (q (w 0x25ac5b8823304df 0x20e446e88a70cd6 0x2cfc1c143958122 0x8bc1ae84c708c6) (w 0x229c45e895502ae 0x202c3f9896b0cd6 0x1e240488845009e 0x8f4137435d8fb2))) (q (q (w 0xe54419835d0466 0x202c3f988391076 0x1f640358845009e 0x13b4576426f8f12) (w 0x1ac027883904de 0x2141ae883284df 0x19ac45387891076 0x9bc41f823f12d6)) (q (w 0x202c3f988450fb2 0x8bc0118a7686bb 0x31dc2dc890102ae 0x1fcc3d688210ace) (w 0x27821cac4bb0fb2 0x20cc1ca83b39622 0x229c45e835d010a 0x20fc11f896b0cd6)))))) (q (q (q (q (q (w 0x13c41c878904de 0x202c3f988450586 0x9be3ec806b0b76 0xadc33185fb0109) (w 0x7dc3c482c3024e 0x202c3f988330fb2 0xd76137883d108a 0x1c9c640807f11cd)) (q (w 0x23fc21b81890776 0x44c08b876b08c6 0x20e445e865d056e 0x2624324439583ee) (w 0x1c9c634883f0976 0x25ac5b88233047e 0x13c41c83950cd6 0x202c3f988450586))) (q (q (w 0xf1e137883d00d6 0x258430f8233003d 0x174448b851d107e 0xacc41d856d0ae6) (w 0x19744c585b31272 0x1eb4410866b0cda 0x1fcc0fb85bb0586 0xa4c630401f907a)) (q (w 0x25ac1708233047e 0x21141618841003e 0x9bc035880b0fe6 0x7c1e38788803f) (w 0xea200fc35d0fb2 0x27a461d852f0a6a 0x11dc0c385e30936 0xb0414e876b0e92)))) (q (q (q (w 0x20e417182e50576 0x9be453808480d7 0x31fc035866b0f12 0x202c421801f009e) (w 0x2fea035c7f30fb2 0x13f4182435d8122 0x129436a8ad30f5e 0x158c4b1811b0a7a)) (q (w 0x20fc39383a50ac2 0x8fc11e8239046a 0x16b4420835d0466 0x1fcc0fb804f1072) (w 0x210c3ec806b107a 0x1ae3c4880b003e 0x153408dc25b0595 0x210c2d68c271082))) (q (q (w 0x19ac453804f08c2 0xb2e00f806b1066 0x32041aec09111cd 0xb044fd876b0b32) (w 0x16b442083950576 0x210c3f982cb107a 0x20cc23087d91016 0x22f400f804f00d6)) (q (w 0x314a165c7890cd6 0xa743b58749030e 0xb8c17282bb0582 0x1eac3b543a99072) (w 0x126c50381890e92 0x20fc3938963074a 0xea4119823f047a 0x1ac41984610596))))) (q (q (q (q (w 0x1fcc41c88430fb2 0x1ae00f804f1016 0x229c3ec80850f11 0x2782165c8330fe6) (w 0x118441c8a790a6a 0xe521d4c8390766 0x30045874395990a 0x27ec2f1859f0a3a)) (q (w 0x29b462343b388c2 0x45c24f876b1076 0xecc15d82b7185a 0x7dc1ca88410942) (w 0x1e243ec83a9107a 0x19744c582cb08c2 0x7c027880b0fe6 0xbdc4f042cb80d6))) (q (q (w 0xaec160876b08ee 0x1f6463f883905c6 0x7c027880b0fe6 0xcec020883a85ef) (w 0x20f4171823f107e 0xae42ba871e8083 0x49c311892112b2 0x20cc4208789010a)) (q (w 0x20f43f987d903ee 0x1ac165866b05ee 0x1294618883e8677 0xb84020823f0526) (w 0xcec2c98c8505c6 0x7c027880b0fe6 0x1ac165866b05ee 0x14ec4f0433b8fb2)))) (q (q (q (w 0x12ec63443959072 0x104119823f094a 0xbdc027880b05c6 0x7c3ec82cb0cd6) (w 0xc9c03e404180d6 0x8ac2a8855303a2 0x194441f82e512f2 0x1b7428e83951902)) (q (w 0xecc2f1876b0b3e 0xb0415e8c8513f6 0x20dc02082bb057e 0x1b9c2dd880b0f5a) (w 0x1f640fb804f08c2 0x20f43f9801f0676 0x1ac165866b05ee 0x1061a089bc803f))) (q (q (w 0x1e22027c18b18b5 0x7e00f880b187a 0x1ae238839f18d9 0x7dc473865f056d) (w 0xb2e47a855c8317 0x225a17bc0830459 0x135a19dc5b10b6a 0x185c0964395860e)) (q (w 0x234c11843a98bde 0x2af431143b382b2 0x123c1f788c0878f 0x199c169449f945a) (w 0x13f602d814e85a7 0x2402290c4430ba5 0x87430f452d80fe 0x8f4296454d844a))))))) (q (q (q (q (q (q (w 0xe441c787328a5b 0xe560dd83948ae7 0x2f9a2d0c0df1321 0x164c24545b98026) (w 0x179e55781a48bbf 0x268a2f7c8750dc1 0x28ca30bc23d0106 0xe3c40c4635847e)) (q (w 0x18d44f98a308c93 0x197e11f8b8e8caf 0x28a207ec38f01f9 0x110c39446678682) (w 0x22ac3ce46e18e72 0x1dd416888948e93 0x1dd408c88508f57 0x28c448688ce8f5b))) (q (q (w 0x1f666268b388f93 0x1fce22b84530d01 0x127a405c62b1671 0x8a415b449f824e) (w 0x20d61248b148453 0x1c3a41bc3850149 0x3540a4427584ea 0x34c08840d588ce)) (q (w 0x20f64d3888c8223 0x2a72307c60f01c9 0x692421c2e705d2 0x9ac2e848ab84be) (w 0xcee19d8c2a84d7 0x25e441d85b51105 0x23062d787929163 0x5437248c58f36)))) (q (q (q (w 0x249a463c013001e 0x23d642487b11046 0x1f0c437882b124d 0x15741128998920b) (w 0x223c221884e92c3 0xb6c111814892ef 0x2ca4039809a8447 0x165c2e54979820e)) (q (w 0x26260b2876692ff 0x1ab2349c1f70d25 0x111450d49bd8a76 0x7dc36c8a7e938b) (w 0x279610a85b88db3 0x202c35749ed83d2 0x27164e281651017 0x27ce38780151881))) (q (q (w 0x27e60b2816f0e35 0x31024fdcbd70f2d 0x45c4c64a078e1e 0x201444d87790f36) (w 0x20040fb88889413 0x1ce446687329453 0x2ab2519c7230e62 0x5e438e480b9016)) (q (w 0x2443c1417993f2 0x29262d9887e93f3 0x2dd254cc1651449 0x14744f34ad1896e) (w 0x5843b749e783de 0x1d5c0c0881895d7 0x5c40b587469623 0x5c40c0873c962b))))) (q (q (q (q (w 0x545e38a06964b 0x4c00787b2940f 0x37c3ad47b3802a 0x21c44634b3f8b62) (w 0x1ece42587b2918f 0x2eb651a821b0b19 0x1dd25e7c4590ef1 0x226a5ebc89508b2)) (q (w 0x16c43d74bcf979e 0x20cc2db884c8f5f 0x21142db888697cf 0x21542d888329803) (w 0x303604187289067 0x1ca46068241045d 0x16c44494c0d90a2 0x1c3c4a64c0f907e))) (q (q (w 0x30862978b74983b 0x215a267c4cf07f5 0x1582611c807024e 0x16bc4024c2786ce) (w 0xbfc2114c2b8ffa 0x3c407981a0986b 0x16b42d78882986f 0x2826504888c987b)) (q (w 0x27a623c5b3112d 0x16b439b43318662 0x1cd2626c7351897 0x31143bc4c518722) (w 0x223a62dc8051136 0x2152630c80703ee 0x10f42218bcf09ee 0x311c4424c659136)))) (q (q (q (w 0x12d42684c47987a 0x31c62d6889298d3 0x2e9a639c5b31101 0x2f225d3c6b50722) (w 0x108a5e4c013001e 0x13fa63bc3fb065a 0x2e943fa44ff8b26 0x31e61838a80974b)) (q (w 0x31fe2aa84bf0701 0xce01983f913dd 0xfe63b281190fe9 0xe024f7c12f0dd9) (w 0x25541178c81898e 0x321637886e70ca2 0x134a647cb7b0459 0x8b2648c1c503d2))) (q (q (w 0x16d43c448f391e6 0x325e2d7886a992b 0x326638d83970ee9 0x1daa64dc9cb10a1) (w 0x21523b5c7710b6e 0x223264ec84d0b5e 0xcdc0244c9f8b5e 0xdd219bc09b0142)) (q (w 0x12d43744375844e 0x2f1617e8bc48dd3 0x1f201cc3010071 0x6cc5dc407d895a) (w 0x6660cc85889773 0x14b2294c4af0a51 0x5b4605452d82da 0x302e0b28c448b13)))))) (q (q (q (q (q (w 0xb2a29fc1b50a7d 0xbf41f442cb966a 0x666258819887d3 0x14fa622cb3518d5) (w 0x4144bc453f8492 0x25e61c8837e820b 0x1cda635c21b0b71 0x2eda393c7270b62)) (q (w 0x147c42f47af8f5e 0x10cc12d80aa9943 0x2892651c585086e 0x2f343c44a2581be) (w 0x2f3608e877a8f13 0x32963ce815f0ef5 0x329e3cb815f0ee9 0x2332208c4111625))) (q (q (w 0x66c26c48cd8726 0x13660078013002a 0x1e32654c4610935 0x5e60bc872b15d6) (w 0x1d4c3b88a250f25 0x1d5a41dc83b0ffa 0x137c4934a25994e 0x316c43244e189c2)) (q (w 0xad455f8946924f 0x23324a3c65d1236 0xefc21948cd8482 0x288e1648a2295d7) (w 0x277262dc0910315 0xd0436b439b8736 0xe6e1cd849a994f 0x2a2247ec62b11f9)))) (q (q (q (w 0xefc6518cab93ee 0x18ec00181c09947 0xe0cb862d0ca6 0xc25584af0c79) (w 0x8c41068263039e 0x7dc4738693056e 0x24844df864d032f 0x73e09386230c4e)) (q (w 0x1a4a131c8e90f29 0x16bc43244ab84a2 0x247452044af90ba 0x2fdc5f4878a91d3) (w 0x73e0e78084995b 0x2143c64caf8122 0x2ed60ce8bb49963 0x3c42c183e318ed))) (q (q (w 0x1e12659c3c304b6 0x27a65acb15164a 0x8c20a2c0a3028a 0x1d1232fc22b0cbe) (w 0x148265bc7ef0302 0x2052577c44315de 0x5c44604cb98b5e 0x32ee2d788809183)) (q (w 0xdf265ec5af110d 0x14742f24cbf871e 0x2dae5b582e28bcb 0x1552660c675119d) (w 0x1704660479f8f3e 0x8fc249879f0d82 0x330e010838f1983 0x230465c4cc59972))))) (q (q (q (q (w 0x1e12662ccc51183 0x331465d49899312 0xf3407b8c76998b 0x1a8430883b501ca) (w 0x7405885f50012 0xeac31588af11ba 0x12242478a2d0d82 0x259c526401d824e)) (q (w 0x3bc21e846d0ea6 0x21ac1df8c03086e 0xb942e0855481ef 0xee61dc8582949b) (w 0x26240bd81710ebd 0x331e23684369313 0x332640a81710f25 0x332e40b871f1019))) (q (q (w 0x33363d481710d65 0x22344858c651461 0x226c4b58c190ce6 0x20f415b4c65847e) (w 0x260434b8c7e999f 0xe3c04280910c4e 0x201411f88550f36 0x221440e88930fd6)) (q (w 0x2445ff4c7f998a 0xd4441e879b071e 0x311c63f89cd067e 0x224c3f5823f11b6) (w 0x32ca63fccc5103a 0x215455b877901a2 0x96c1e18c03018e 0x1bb446d8c4701e2)))) (q (q (q (w 0x1fac11f880518fe 0x207444988790912 0x9ac1704c7f998a 0xafc15e84e084d7) (w 0x2d4a270c2e30aaa 0x1ad406c891b1576 0x2aee1c78a311616 0x19ac313898109c1)) (q (w 0x2aec3cd44e1914e 0x224c63f88db0226 0xdf255dccc510aa 0x138404247058e0a) (w 0x20bc3e5823f071e 0x1e6c42a880510ee 0x2aec21f84410fd6 0x224c40e888510aa))) (q (q (w 0x3644fe44e1998a 0xefc45389b31532 0x31941718c470cd6 0xb044498879047e) (w 0x4c43cd87eb0ef2 0x19c40288db09c2 0x138663f8cc5103a 0x30c05d8b5311b5)) (q (w 0x31fc27086ed0fd7 0x5c43cd44e1998a 0x331440e84e11533 0x294e529830489c3) (w 0x2bda55dccaf1189 0x31fe2218c658586 0x30ac2d78abb10fd 0x311c55dc5670042))))))))) (q (q (q (q (q (q (q (q (w 0x3316042879c9967 0x123c00e88fd0d81 0x2a044788a52803b 0x28bc6108579161a) (w 0x11144d887710b32 0x744358489087a 0x205463f8887118a 0x16bc2d887bb104e)) (q (w 0x159c0258c2b11b2 0x762708cb3188e 0x6ac0cf89af0b55 0x2d4a0d5c1a1033a) (w 0x6ac46d83c301e2 0x742708cb3188e 0x23f62d7884c803b 0x85c610401d803a))) (q (q (w 0x176c6274a2f935e 0x313e53d8c8a94a7 0x236a0e5c9750395 0x746238437077e) (w 0x205463288869917 0x10f4659cc2b0b5e 0x8cc4b54c8b9916 0x16bc07b881499a3)) (q (w 0x746238c8b11b2 0x322e0e5829081ef 0x334e06080c30b09 0x2aee6238abb11f9) (w 0x1b0431581551189 0x11a44ea80d9091e 0x4c42198ca3087a 0x2d5c4b8819f00ce)))) (q (q (q (w 0x334c08988db077e 0x3dc62384a51576 0x121e1f084869577 0x14c446d83bf0866) (w 0x19409885190a5e 0x3dc24481ab00ce 0x746238abb09c2 0x1e5200ec0f70fd6)) (q (w 0x230400e40f79482 0x6ae4fb847c803b 0x1fae3c881711025 0x2aee49082c31911) (w 0x300a651c33f1539 0x9443424cd581e2 0x12cc0da8ad099af 0xee62cc83b895a3))) (q (q (w 0x336612d83c30b09 0x10ca5aac0f116a9 0x12dc2ad4cdb869a 0x8fc4964cdd896a) (w 0x31a43ed492d919e 0x31a666d8a108fb7 0x10ca66dc23f0aa1 0xc1266fca1106a2)) (q (w 0x3386202840310f2 0x27dc544876314a1 0x233604188cc8ec7 0x18344ee83bf0e2d) (w 0x2842671c3fd1262 0x2ed2672c2ff0776 0x3220d4c1a10352 0x13b456c40c9848e))))) (q (q (q (q (w 0x339e4388304976b 0x3392674c5f905bd 0x14bc5274ceb93a2 0x1d140b9876499db) (w 0x1c163828a4099df 0x33c64478a4110ad 0x213a5e6cbcd10ad 0x7543184c9b9936)) (q (w 0x2a3c10384b10d3e 0x174c1e883b512d6 0x2144274cf385c2 0x19ac0fb88a719eb) (w 0x207a67bc2e3152e 0x1d9c40688170c0a 0x58c38d46059032 0x49c215471b82da))) (q (q (w 0x33ee0fb8bfa99f3 0x33f642f8171102d 0x1c1267fc1711019 0x24944e54705824e) (w 0x2fc43c682c314fe 0x203c430884710be 0x33fe67f878a924b 0x82680ccfd0f29)) (q (w 0x8cc4b58767166e 0x1dec502881e966f 0x1abc33a85fd166e 0x28161198bf71482) (w 0x2cde1618cf70041 0x1e2c42b880d17d2 0x2cdc40b4cf78466 0x2fdc5028795111e)))) (q (q (q (w 0x311455a823319ee 0x10f424a840319ba 0xd045fb89c8940b 0x1e2c0b1876c966f) (w 0x340e4b28b3719ef 0x1d9c3a3815f0f09 0x340e0fb8d0282bf 0x340c3ca81630ee5)) (q (w 0x337455a802102be 0x10f424a84070806 0x27240fb80209a07 0x1e3416181271a0b) (w 0x211c42f880f17e2 0x340e21e8d0310ce 0x2722683c1690e75 0xd04684c11d0592))) (q (q (w 0x2564520880c9a17 0x239c0c5864b0586 0x2d6e5ad880c8317 0x7f440c838f16c9) (w 0xf4429186ee96cb 0x17540ea87c310de 0x2a3c5a189cb0a42 0x147c3e645238586)) (q (w 0x2d9429188191396 0x19d452083410852 0x1ad44c5891b0d82 0x148e24786b71272) (w 0x1f3640682c31935 0x1f325b2cae30e25 0x1e12530c85114c2 0x25ac4068817191a)))))) (q (q (q (q (q (w 0x1b0435a86751236 0x31fc3c24c9b891e 0x246c1a0852314fe 0x33ca291c48f0d6a) (w 0x33e416182b70162 0x1efc40b8127115e 0x246c49c85230f2a 0x1adc33a862b0bfa)) (q (w 0x2c624786c10d6a 0x1e5c1c78b651395 0x1232291c2c302e2 0x1e141c78a7f123a) (w 0x34041a085231032 0x2c62448a610162 0x148e4288c8d0f2d 0x128c1b889f70909))) (q (q (w 0x7dc68547bf960e 0x19ac2c38946923b 0xb1e1648b43058e 0xf1a59bc1f7166d) (w 0x58c5f6808504a2 0x2cdc3ca87730122 0xf1e01082c317ee 0x2af2590c4b31641)) (q (w 0xbec23e47b98f72 0x296c2144abd85f2 0xd040fb86850a1e 0x296e4c5891b0cba) (w 0x19ac52d81fd10bd 0x12420fec2c312d6 0x2cde1c88083174e 0x82354c6a91481)))) (q (q (q (w 0x1abc3158b65810a 0x34125d3c1271482 0x10f467e81270682 0x31fe67f884697db) (w 0x2c1c25183710355 0x19b432e87b88357 0x9bc33547b98cd6 0x9243d9426f8042)) (q (w 0xdac3e24c8d8496 0x49c3f18cf88f8b 0x32ae24e8caa8fc7 0x33ce1b583710a01) (w 0x207267ec0910041 0x27c6064cb99972 0xd4c03180210442 0x1c5419e83350ca2))) (q (q (w 0x6ec2ea85491172 0x14741b88375062a 0x2c1c3b18a511606 0xb0c47685af109a) (w 0xcd642a884b087a 0xcf631189211911 0x12742fe84ab0b01 0xd0452086d90d5e)) (q (w 0x2dbc2144375824e 0x1b664e187968957 0x25ac3b1c23f0041 0x1b3636688a091db) (w 0x270e44385af1135 0x28162448d031409 0x10f450283c70c09 0x28143e643c78f7e))))) (q (q (q (q (w 0x5cc509866d1272 0x1d2c406876d053a 0x10f43df83c710aa 0x25c21e3c407080a) (w 0x2efc25984b5129e 0x101428043c7878e 0x47416346058806 0x1d5c3ba829d02e6)) (q (w 0x341a163c8191126 0x231447687cd82c6 0x32e41618bf70f72 0x10142038605058e) (w 0x12141808371193a 0x101424a83e1087a 0x325c43c42c7878e 0xf1c1638bbf090b))) (q (q (w 0x1c2c29042c7880a 0x1e540d18a5b0b7e 0x340c3c3879b0efa 0x159c16181fd17da) (w 0xdac62282330976 0x10f40d583e108fa 0x1e14093818a83fb 0x840fe8b8f102e)) (q (w 0x311411981ab087a 0xf84163847d06d6 0x2c605889248317 0x159c21e83eb0316) (w 0x290a0c5c2c70356 0x21943cd8abb02e2 0x33fc4f841fd903a 0x203421e8c450466)))) (q (q (q (w 0x211c1618a61078f 0xdac21e818b101a 0xb1c0d583e108fa 0x125665088608317) (w 0x6ac0c583cf0161 0xc042b3843d07d6 0xb1c1f0847d06d6 0x18162d7885c8317)) (q (w 0x21fa476c5ff1975 0xb0c40a49258b5e 0x23b649288ed0b5e 0x207444682c30bfd) (w 0x327428088ed1126 0x23b62528a890756 0x7f430288c11965 0x140419a41fd887a))) (q (q (w 0x10f447681fd101a 0xdc41b58301157a 0x62c16383e108fa 0x16042fe8cd683fb) (w 0x247c34243358042 0x16041d582510852 0x1c2c2e985870afe 0x217c161834114b6)) (q (w 0x3112460c021101e 0x230465a8c9b0466 0x161c19a48c1887a 0xb0c2478af10d82) (w 0x2034423884f19fe 0xfac25280b11182 0x11f41b58567087a 0x10340c582c707c2))))))) (q (q (q (q (q (q (w 0x83c36640b183fa 0x24e45a185d503aa 0x1adc25886750bfa 0x123c4f88af10d82) (w 0x1d8c430418b8586 0x1ee44b58233188a 0x1d34161812702d2 0x10f4423880f0f1a)) (q (w 0x10341f0847d06d6 0xd941b8818a866b 0x2d943c2418b887a 0x1b04315818b101a) (w 0x2c419a8cb5091e 0x159c21e81fd081a 0x2c61f082c708fa 0x2142020c51f0081))) (q (q (w 0x148c444418b871e 0xb1e1a08a1683fb 0x32f219accb1108d 0x19ac48d8cf10f7e) (w 0x259414e817305c2 0x207c5e6877b087a 0x101c5df889b0eba 0x148e058887d080a)) (q (w 0x1e740b88a2b14fd 0x219c40f888f0682 0x6ac65e46cd90ae 0x2c421e889b0d9a) (w 0x331401046cd8a46 0x123c360862b10ae 0x10f4206875d0302 0x148c433881f0d9a)))) (q (q (q (w 0x16bc3bc40b18162 0x1e52291c9670582 0x1b365fb8a41010a 0x27223dccc9f10fd) (w 0x2fc40fb811d0582 0x8443ec85f0ede 0x58c3c648c1901e 0x23b64c4880f0ede)) (q (w 0x12aa48fccaf0041 0x5c425744ab99f2 0x224a492c8c51972 0x14bc57d49899976) (w 0xdc434e847e9393 0x191234ecb070946 0x1f24010464585f2 0x211c1ba878c940b))) (q (q (w 0x2fdc15a4a2b90be 0x2e345728ade9487 0xd041be812b0252 0x1df43ca80f70b5e) (w 0xe3c25582eb0f36 0x4a6201892881ef 0x1b32095c87d101d 0x1b0435a862b1236)) (q (w 0x10f409588ed091e 0x2c449781290042 0x191434e8cf28257 0x1db416083c68c8b) (w 0x1914095880d108e 0x24bc4eb812908fe 0x28aa1e3c0b107c2 0x84542828f0af2))))) (q (q (q (q (w 0x219457485af10ba 0xf1c23b843d10b6 0xeac14746cd8162 0x21425588c510fb) (w 0x1b0435a862b1236 0x2ba445d8cb5091e 0x12ae010847b087a 0x12e443683750f21)) (q (w 0x10f436680210956 0x1c221bac3c70162 0x262c31e44ab9642 0x1ad4010849d0a3a) (w 0x32742478a851382 0x275c57488bb16b6 0xdd44258847109e 0xf1c23b847b0956))) (q (q (w 0x23021bac0b1087a 0x24bc09443c7887a 0xf1e05883c70957 0x1dcc444823f156d) (w 0x235440c46cd902e 0x2fdc474848e8e13 0xf1c01086cd11da 0x2c42558375087a)) (q (w 0x15542e08778878f 0x8411f891105be 0x1b0435d86751302 0x2624291838f091a) (w 0xf1c34e84af1972 0x2c42558375087a 0x21443b18a4a878f 0xf1c40688470eda)))) (q (q (q (w 0xdd4058843d0956 0x1e340b48cae878f 0x159c42f85af0042 0x1812257c8650e9a) (w 0x2ba445d84af1256 0x11dc42d8865101e 0x12be05883c708f6 0x246c04280f703f9)) (q (w 0x1b0435a862b12aa 0x10f41f58b25091e 0xd045c78a1481ef 0x8407b88171032) (w 0xf8421e8423063e 0x12141fa87da81ef 0x3dc45d84b312e2 0xf1c23d847706ea))) (q (q (w 0x231207bc4af0162 0x1ad41d5891b19f2 0xe3c079848d13aa 0xbf4495898909c2) (w 0x7f61f0843d0846 0x22ec25b8b070909 0xdd425780f703fa 0x2c41e3847b08ee)) (q (w 0x7f614e8a0481ef 0x214445d8b5b0e96 0x212c42a880d108e 0xf1c23b847b01ee) (w 0x3de058843d06ea 0x123c246838f1621 0x290c55f842a86eb 0x246c36085fd17ee)))))) (q (q (q (q (q (w 0x1f1423f43c78d6a 0x1db40ba89f10466 0x2d9c15d8847087a 0x1014058859307c2) (w 0x203407b840d0e96 0x12bc3b18850895f 0x10f4257c80d13e2 0x164c1f08b670576)) (q (w 0x1d2c3b681750162 0x10140958847081a 0x304c357412b81ee 0xd0415d84291026) (w 0x1d444a083ab0526 0x212c4b8897d10da 0x10f40958ae910b6 0x102420684050162))) (q (q (w 0xf74331412b81ee 0x7bc13982b70b06 0x13ec28c898717ea 0x47415d859311f6) (w 0xc2c26f832887bb 0x191c07d8681071a 0xf7443082e305c2 0x186c09e80cb019a)) (q (w 0x4740b989470cd6 0x1d343b7885d101e 0x101442c88250f6a 0x32e15d840d0b26) (w 0x160c1d587e307cd 0x261c5e381ef04e6 0x23ec27d85150a32 0xdd2066c2bb0b26)))) (q (q (q (w 0x164c06580cd078e 0x12ba065c2bb081a 0x1d2c3b681750576 0xd940658847081a) (w 0x11fc1ac836b06e2 0x1a742c983e116ce 0x101421e80b10256 0x2c8457440cb81ee)) (q (w 0x102409580cb08f6 0x1e0a058c0b101ee 0x284c335891b1436 0x1d14677829d087a) (w 0x201c3b288050fde 0x120405884070ffe 0x1cf40b9875e8197 0x30aa066c15f0f9a))) (q (q (w 0x32e06587bf0162 0x101406580b10fe9 0x337418240cb8902 0x11c423a8bc5092e) (w 0x1fdc1a08b3681ef 0x3ee3ff80210e46 0x108c23e8301079d 0x2a3208ecabd07c2)) (q (w 0x10f407d412b8722 0x69406e8aae82bf 0x18ac172899102ae 0xb3424786c10cea) (w 0x1d144028af7053a 0x1fbc3c189f90fee 0x5ce3d187f90fe2 0x1fd20baca8f1521))))) (q (q (q (q (w 0xdac08e818502be 0x57405883e108fa 0xf3a07bc0cb01ee 0x2f1455a411d99ba) (w 0x10f43fd80fb02bf 0x55a180c0cb0162 0x92c1b9430b8d52 0xf8c0a343298492)) (q (w 0xa8412c80d30506 0xc141ed89d4828f 0x44c0a383290f8a 0x2bdc15d80ef0616) (w 0x20143c189f902e6 0x8418080f7087a 0x2af43f788070ffe 0x32c3fd815f0fee))) (q (q (w 0x275c1e740f78162 0x1fd405887fb01ee 0x1fec0af40f78162 0x1fdc0b88782828f) (w 0x51c07b815f8fde 0x30ac07bc0b10196 0xca43e241478162 0x1e0c0b880fb14ea)) (q (w 0x1fbc202847d0fee 0x12944fb80b1087a 0x2c43fa814701ee 0x173c272819881ef) (w 0x26044da870b058e 0x10a416786ab1236 0x3ee28f83410bfe 0x51e1c78ae30db5)))) (q (q (q (w 0x1fdc0a38cab058d 0x201407d83ab177e 0x1ffc40387ef1002 0x3dc25d843d0ff6) (w 0x222207dc0b10196 0x265c4e54147871e 0xe041a0814682e7 0x125443341478706)) (q (w 0x195c2068cb68333 0x20043fb80210a3e 0xa0e3ff88070fde 0xa0a180c23f01f9) (w 0x2c421e80fb080a 0x3ee05887f501ee 0x30aa095c16f0255 0xa0a07dc0b101f6))) (q (q (w 0x3dc0588405087a 0x6ac61540f781f6 0x1fec5df80ca81f7 0x3dc07d80cb8162) (w 0x5b435f40fb8162 0x2c5598c8a82df 0xdcc101825914d2 0x146464984fb17ba)) (q (w 0xd943e2855b0a2a 0xf8423e836b06e2 0x32c0d580fb0162 0x18fc60b428381ee) (w 0x149c14c82950982 0x195c3e480fd0ca2 0x12343a28cb70d82 0x10f4010823f081a)))))))) (q (q (q (q (q (q (w 0x1ff43fc87a30a0a 0x3f6400838f0fde 0xdd611f89f90459 0x201c3fb828301f9) (w 0x3dc0d580fb0162 0x27e44e240cb8196 0x24ac57440f78f06 0x3ee06580b10ff6)) (q (w 0x3f6040824712d9 0x5de3af81770e39 0x21920d5c4dd0601 0x15143ca42839532) (w 0xf1e5e38c1c8603 0x821e7c4fb0ab5 0x1d9425587f701ee 0x2c43ff87f50196))) (q (q (w 0x30ac43e8b0081ef 0xf763fb840b196e 0x102c3a28cb703f9 0x1fbc40283dd1002) (w 0x2ba43ff83410fee 0x1fec3fa80f708ee 0x7f606580b1087a 0x20021eec4ab0195)) (q (w 0xf8423f86450356 0x1fdc34e817b0ffa 0x32c21e802107ba 0x1fbc40287fb03fa) (w 0x30aa0d5c0b10eca 0x2c40fe81ab01f6 0x6ae23d8a6281f7 0x1fec06580fb01ee)))) (q (q (q (w 0x7bc4d140f78162 0x1f1428c823313f2 0x8fc4f841fd86ca 0xaec2ed81fd1002) (w 0x5ec1f08b6708fe 0x10f43b284ab0fee 0x8405887ef0b26 0x3de06580fb01ee)) (q (w 0x2c407b87fb0355 0x5da058c0cb01f6 0x249c3cd40cb8e36 0x18ac67e8b3881ef) (w 0x24c41a140fb8d5e 0x5ee259839e82ef 0x15820d5c44f1a11 0x27820fec5331926))) (q (q (w 0x11cc230848b0966 0xd0e202859308de 0x1fd43ff87d90ec9 0xe642ab8a4e86cb) (w 0xf7604081588733 0x154c1f1c21100f9 0xb442e944238aaa 0x11be03781488853)) (q (w 0x2efa238cc3b0eed 0x7dc5ff447590ea 0x16419b447d8682 0xe541c0447f8466) (w 0x12845da4395845e 0x13b443a840515da 0x123620288b08903 0x22a45a144818902))))) (q (q (q (q (w 0x19ac4b5449591ba 0x301c01044ab914e 0x2641928380895f 0x260430386970846) (w 0x14b431382670532 0x24406f85a101fa 0x10643ac40fd847e 0x1cd45e580fd0847)) (q (w 0x120444885bb0f8e 0xeb41a440fd8f32 0x1a042a8850707e6 0xe0c1c6838909d6) (w 0x704000830f0702 0x17c434886d30c72 0x1a5c11682090bee 0x99c35189810c9a))) (q (q (w 0x25b4312862703a2 0x37c2d08c091202 0x108c1d6c23f0122 0x16ec3e3882d10e6) (w 0x21043cc84811122 0x11c43ac44238976 0x21d4211816902c6 0x5b407e44238f32)) (q (w 0x1e6442084230e6a 0x206c01084050976 0x2e0c4ee40fd891a 0x239c42981131116) (w 0x229c45e8c1102ae 0x1d6414e898f0cd6 0x200c0b6889710ea 0x1fa411e879900fe)))) (q (q (q (w 0x3f419d881b189a 0x11c645481568847 0x1ddc240c11716ba 0x1fc11e8423030e) (w 0x31340b688030fd2 0x108e3cc80fd1036 0x45c47f8bbf0eed 0x30440ab88530226)) (q (w 0xa744c7866b114e 0x1fa403f84070eb2 0x5b444b88751006 0x3f419d881b189a) (w 0xe6a211c4230f32 0x45c3bb818908ea 0xb9433588a702ae 0x5a43f480911006))) (q (q (w 0x101c3ac829d0f32 0xcec40d88750846 0x2c621cdc0fd112e 0x11c41704475988a) (w 0x6243bb8969022e 0x8fc44883a508ea 0x5a414e839b0466 0x1fa404884070eb2)) (q (w 0x206c3cc84231006 0x21d407e833b112e 0x1974114815681fb 0x45c170866b114e) (w 0x200c40d877712d2 0x2262114c7990fd2 0x123c2c382bb18be 0x1ad42e182e11686)))))) (q (q (q (q (q (w 0x189445387030cd6 0xc121cdc0fd10c6 0x2d7c2f583b706ce 0x237408980d910a6) (w 0xe6c211c15702b2 0x206c0ae88750452 0x22621cdc7991006 0x18f42e8888b18fa)) (q (w 0x55c31189bf1272 0x19dc3bb81b9022e 0x16fc3ac8a91030a 0xe6c14e82dd052e) (w 0x225c25d81ed0122 0x5743e38873188e 0x158428e87991006 0x8fc448856309b6))) (q (q (w 0x298a1cdc81b0fd2 0x21d40fb888b0a62 0x2d7c12f80c488eb 0x36442981bd0522) (w 0x6ec08980ad0246 0x8c40ab815911ba 0x1984331864d0bf6 0xa4c16e84751142)) (q (w 0x200c416887310ea 0x224411a82390f32 0x31640d87e9047e 0x31ba0dec8750845) (w 0x2d0c15d8899158a 0x6f4453866b05c2 0x200c43a80c50452 0x1fa411f88910f32)))) (q (q (q (w 0x220c04880c59036 0x158c1cd84ed09f2 0x1e6411f88910ac2 0x6f60ae881b0fd2) (w 0xf8a114c23f1035 0x2441c0439b83ba 0xe1c220849087c7 0x110622289108847)) (q (w 0x56223ac11702ad 0x14ec531448d990e 0x13960b8879889bf 0x2644275c38f143d) (w 0x15160e8822a8a67 0x14c01181d116b1 0x55c117822d015a 0x99c315865102b2))) (q (q (w 0xb9417180910aaf 0x206c3e3882d10e6 0x124c36086750fd2 0xf22dfc0fd10c6) (w 0xb841368103064a 0x2a4430880e5052a 0x1542f480090c02 0x55c0568be3004a)) (q (w 0x2444c883e306fe 0x25542df823d0472 0x1ad433a862b0c2a 0x20b443984930d82) (w 0x206c07e88630f8e 0xaf4401403d8fd2 0x255c1c140e59036 0x70460d84c7091e))))) (q (q (q (q (w 0x45402a823105a6 0x24461785f300a6 0x18ac4c880ad0ca2 0x200a081c6390bee) (w 0x40c01182310562 0xb8407281a51522 0x2443e3882d10e6 0x3f4431803d0716)) (q (w 0x194440d82350472 0x3963f4862b1322 0x31ba081cc1b15ed 0x40c44c856103da) (w 0x20b44398875187a 0x40e40d80fd10c6 0xa7c06e8c2f1005 0x19fc32d83cd0206))) (q (q (w 0x69454885f70c5a 0x8cc3e3882d10e6 0xb743f482350472 0x103445841039036) (w 0xa5444b87591432 0x26440728103052e 0x31441c2881b0c56 0xf41c3838b0fd2)) (q (w 0x39611980fd10c6 0x22c444180c50ac1 0x24427c82331432 0x31611985630fd2) (w 0xf342f7867f1155 0x14f429d830509e2 0x40e2b081ed0ac6 0x311c44b8c4f1132)))) (q (q (w 0x394360848f018a 0x1f1c416887310ea 0x31441c287e91036 0x218c01e83870716) (w 0x40a062c23301fa 0x1f1c416887310ea 0x39611987e91036 0x1b4414b858f09d1)) (q (w 0x226460d8c150bee 0x311c44b84bb01ca 0x218c3e3882d10e6 0x8d411c854b01fa) (w 0x72c81b0fd2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282281160255049905683988545575),(2,36271648864107700828045351),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(13,139104395567134),(14,1117019160418656353),(15,1753174),(16,46),(19,515043509127709532471063355532),(21,118211594018951),(24,940939013525403965817992208413),(25,1630359),(26,133606435250206),(27,82209907429036953385967623),(28,8892389116998885998797),(30,1089933787355414559),(32,109412398870107955571154991),(34,70124486732194071539032209),(39,1026944424863801489),(53,75264524628598619060306077),(60,1139523417747366029),(62,297137347494716228791800496162),(66,10551947470166701637663),(69,1139544311153205436),(85,111610900471954),(88,133605495619799),(90,119860391796882),(91,626470506366937860168507170961),(92,8117414157133615882380),(94,8892398125847945208020),(98,792354774046574141826215960603),(100,1657386792527601681),(101,85771571175457),(102,10470228001),(103,8412701700842472407194),(106,66196547657538609962229900),(114,511825890825900655493107912687567036284977),(123,76171477229674284435521568),(125,1562799100624363549),(126,16242188402),(130,616563054829780458474331816075),(134,12684976266),(135,1121523863249158325),(136,55617266144289887205113992),(141,133605831172243),(142,76171514199766513923891408),(148,1139536065151606999),(149,436899746356125713),(154,14631010459),(155,7822338331537795268742),(157,2951812335760220307470),(162,62871116281940435107168392),(163,100954161428872561898864654),(169,1558361475654434842),(173,18136064199188363872485390),(175,15032860705),(183,1288065229636452369),(185,13392899209596144156732),(186,528181378281776867204016186337521666637856),(187,76473745663681218024734920),(188,123155772473377),(189,1085492319867273425),(191,76473745663678469782593736),(193,15033565217),(197,1080983763846643793),(203,4036862325767564787853464871448045751810342926),(204,9298240005718076661856),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,155186539809360769894013406616960666820642),(210,122105197422654854925770786),(211,92918531571846),(212,9298240006262598221958),(213,4612095886679368613917),(220,194621209362531),(222,599227966451566596087325016113),(224,1324114368224616454),(229,1085493967993495686),(230,963137300016940955029874106391),(231,2312459644815663473041492838440974),(233,1139544311152943261),(236,13577366650333239771233),(237,1139543212648267957),(240,9335151509361906786461),(246,1085494517279621265),(249,17780452848009533727295386665674227718),(253,9335174031210213761239),(254,1085496716772851885),(255,10994736881380184383498),(257,11544125578),(268,1135035757280059467),(271,8966176092744169717964),(273,623988277693590458920372224148),(276,1089933789570146351),(299,1378164161628233746),(302,133052988022930),(305,1360215733547810830),(308,1139543210836074669),(309,940931148534630622182609690656),(311,1445705512124678175),(314,1103507265045233832),(317,1135043461982617785),(321,1117015860943790113),(327,1085494518219423945),(343,136351858401432),(355,13356005721448725102683),(357,76171514199765411257778348),(361,2515266397298923014271456770277404),(378,1085497268139303115),(379,1360113478899417105),(384,128657490796574),(389,32342160285446053338234894),(393,15053002578592818323462),(395,12148105354),(404,1085466478122246202),(408,515043206896254624415253381260),(410,86446461225628507155324960),(411,435805674616520401644369838214),(412,76473745663674069051441309),(413,16644980950),(414,710651029405472784137509625887),(417,1139547611231690973),(419,2951812335760220307473),(420,12175328519691929477130),(430,11142315338119512449055),(434,579421830598525479993894756366),(441,98967590600762),(442,11142342363016482644010),(444,127008023134343),(445,13577348635934797013040),(446,1504261105521393734),(458,827035228702344553834146553870),(460,72846451650959024357851345),(461,2434159055104830888741362848923682),(463,1085492869623087313),(464,1026944424327389329),(468,1825580289944514897476308764278790),(470,1338198536491371055317187598215622265697198105),(471,109416679050661412314103857),(473,14206428078128464511811598),(474,12470512451469814947858),(476,1139544310817661106),(483,76473745663674068514472104),(484,139104597278893),(487,1121528814205796521),(494,1288047087694561297),(497,1504246260704862239),(499,1139547611097038878),(500,15101141145),(508,981870484566302747),(520,8892357587952867737753),(526,127558852821063),(529,1585320401255899168),(531,8892393620597372199057),(532,14020088509750529499165),(544,29319808793399880902377501),(557,2028478672963555933725056765018140),(567,66496823744058005491163275),(568,1445673074652561422),(570,10551803340134145040398),(574,32342123342433154566053902),(575,3407841001077535926276414782881841),(576,160950038533970314825782403086),(577,1585329197751205905),(578,16644882661),(579,1135030266232406172),(581,9003105606939157643476),(582,14508844018487257410486286),(586,309512515282083774287235506190),(591,29319845736439718850330655),(592,16242262243),(594,15705358563),(595,16242229475),(596,1090000867430719627),(597,10588994084000791658528),(599,1441214007528095776),(606,626472924366164552817562976456),(614,8966104026352293486731),(615,8523418197380820164758),(620,69823878815973622005727400),(623,9335174030111306186967),(624,1117024664419352673),(625,11806461196059701379097),(626,1089933788496535585),(627,176479200354336),(629,157787502682144),(635,1058466873409249419),(638,66497856824778177679360139),(639,76473745663680668939780263),(640,74962293209726508034818248),(641,1117024664621220008),(656,14020088509750865256508),(657,9150620974240502358075),(660,277331515939561726010775109666),(661,2515288693821595256373964144181282),(662,2398346971400487747601),(665,4169401035662884593686),(671,1121528812594897041),(673,1135039063399415980),(674,11142090152090762821673),(675,76171219020335037466517712),(676,1135039063399170220),(678,1121528813870096557),(683,589385676195802809921743210661550512922638),(690,1139547610761887925),(692,5050916748228279694518374927654944),(693,4169450602747650113553),(697,131951059804241),(708,2398328957001978265617),(709,1139539913509396685),(710,1094504467595583690),(712,13724918087124272185396),(720,10551929449170115747865),(721,9335156008563756302517),(722,9150688575525389566132),(723,1117027414004367540),(724,9298280542513306992820),(725,9298276039463032750258),(732,1026919682631098536),(747,1139544862318485692),(748,1085492868750647441),(751,76473745663672971553325268),(754,1139544860908814445),(755,136128068075627420567365118791552516448262),(756,14351864145614343323654),(757,8412701696994047139994),(758,14499438098204019736582),(759,1089970077414260850),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,3023169),(765,3514655),(766,3547451),(767,37783101309053563839332412),(770,126458870571104),(771,3481873),(772,9335115476167445512380),(773,3547409),(774,626472622208501129055070486728),(775,14462634676551925514246),(778,3547417),(779,2398346971401226027025),(782,3416349),(783,1121528814205984944),(784,3121439),(788,14362140702),(789,3547423),(790,14499591230488700059682),(791,14647165183078376472610),(792,14794739135668052885538),(793,1135039612953878729),(794,13577312604388260847663),(795,16309330098),(798,13355929156955920621615),(800,3219755),(804,131947905556544),(806,3481903),(808,3547439),(809,34458075442046894512341010),(810,3219763),(811,34156139337732941200875552),(812,4427745561524495081490),(814,3383611),(815,1360149213027319846),(818,1711498158918041660),(819,12765709907790813421594),(820,80273610948675),(826,3547457),(828,2028448957264014187361745860968463),(829,1765477032278147158),(830,14647165200672710262850),(831,14942313105852063088706),(832,15052993570294320398402),(833,1013424279126278301),(834,11585037196439035723823),(835,2069018727022511956627962493747206),(836,1819520227806593110),(837,3219811),(838,101167016362023),(839,3318091),(841,94904624852840169098043423),(843,3481935),(844,3514703),(849,3449175),(851,34458075464564892649193490),(854,1121528814205984976),(856,1139547611231568050),(857,80273610948638),(860,130306826453197),(862,297140974714950986839901093940),(863,1288047087694594065),(865,3285347),(866,3285357),(867,1035908187906162790),(869,1585388572453380128),(871,8412728727934975844506),(874,139104530219189),(875,32644945066125572801159182),(876,1080992561818869790),(880,9298140877039728304144),(882,1080944184179867760),(884,1094502817254269082),(885,1085496717980950733),(886,1116972981198831736),(887,2434178864865468816020628893401122),(890,9298244509318241714379),(891,131951059410991),(892,1053941280395296874),(893,26296350451642499535708185),(894,53328394534929),(895,129208119345182),(896,120960977158219),(897,3449209),(898,32342160285472444234817567),(899,127008761372807),(900,1080949679992578107),(902,1139544312159985845),(903,1026919683100868776),(907,1058469622188753101),(911,1558304301049856026),(912,1139544861982810317),(915,136353804320784),(928,684627416971264024),(932,1135026959375114270),(949,126458199769116),(959,11806208973589243494429),(960,15771574302),(964,16242098206),(975,4169432588351288246304),(976,2951794321361710825489),(978,10470252679),(980,80273610948672),(981,9298239962829606625341),(982,8855419025868774957083),(983,1117010367413059752),(985,981883686357368922),(987,1008886590141939808),(988,136355147202666),(990,508966138500882464),(992,127558852591751),(996,34155733486830477442932768),(1000,1135006073687965820),(1001,1094495670428213395),(1006,9335169527061703000269),(1007,1139547611231649980),(1008,136905574113449),(1010,1139544861982884049),(1011,2974031),(1013,15368724513),(1014,72846340947973834312122568),(1017,123314123386407213708361757),(1029,37782879876034095910985742),(1049,136354073329754),(1050,72845455256526777952116878),(1051,6493974569610130817105),(1053,86446682568575984750870560),(1054,136355146301483),(1057,301758769300455438),(1102,13429788191944845393964),(1103,1121531013564825808),(1104,6368958896100940945220405467365416),(1105,1504264404458881094),(1106,125358554357963),(1107,3383583),(1108,2629919),(1110,1292568831210160160),(1111,10551947470165694996502),(1112,16242229462),(1113,1292568830941724704),(1114,1139540462862180509),(1115,1008859099196284955),(1116,1094503917638443206),(1117,125358755643545),(1118,3383599),(1119,1585320400517603359),(1121,34155733486820580227538966),(1122,16644882462),(1123,1080962878159519856),(1124,74962256293719262832951494),(1125,1139547061408858332),(1126,4612194984013112664081),(1127,11806425149669892284448),(1128,8855419025868775497821),(1129,2482463),(1131,792347517355601883927392223264),(1132,15436791929),(1133,16644882646),(1134,10551947470165694996494),(1135,86441775180659589822799886),(1136,136355549880497),(1137,1080956830509564006),(1138,990912328101912715),(1139,11142315338119512449038),(1141,129206643695786),(1142,15033663521),(1143,11806479192865622130736),(1144,126457864577158),(1145,14508844018487257410519054),(1146,539769061058762446553242501160),(1147,19647258443765338347929626),(1148,995363693812990016),(1149,1139543212648366288),(1150,126458467917914),(1152,19647258394216945615552526),(1153,3121505),(1154,594245071879327059109264850984),(1155,1292586425543950368),(1156,6235720156976914792584),(1157,3514721),(1158,2892097),(1159,309514329630138468605683433504),(1160,29319845686888028321480733),(1161,2744623),(1162,166581380890638),(1163,109412398870107956040917039),(1164,707150362641645626),(1165,3383643),(1166,37782879880570133010571293),(1167,34458333921665899053711391),(1168,3416379),(1169,2580767),(1170,136354878717985),(1172,1139536065151606984),(1174,34154552733070276633559054),(1176,16980418780),(1177,9335065931623943520416),(1178,138555109851260),(1179,1139536064883155144),(1180,3416445),(1181,74957828291418468139728920),(1182,136354475982944),(1183,14315123807345938333762),(1184,16980418748),(1185,16644751418),(1186,16644751390),(1188,16644980800),(1189,16242098240),(1190,1139547611231699122),(1191,1044962122311327955),(1192,1094504467595583658),(1193,19647258394225192422604814),(1194,3383631),(1195,2892111),(1196,3416411),(1197,9298280537558256320614),(1198,2744607),(1199,1292568831210225696),(1200,9298244509318241558704),(1201,1139543210634641553),(1202,1134992872366907451),(1203,1035913683047817277),(1205,11806479192865622065184),(1206,19647110820264355939139598),(1207,614091710584585833374241325254),(1209,14508844000472858901004302),(1210,132505111175335),(1211,9298212975316300472413),(1212,1504255606821888014),(1213,126454307012635),(1215,1121529913448792245),(1216,3481969),(1217,1562766664964194318),(1218,1135030266030686301),(1220,136355549855856),(1221,3383659),(1222,94905289007684416478355482),(1223,11806208971939372072977),(1224,1288055334098952214),(1225,34156139382775536758947882),(1226,563003284097728541),(1228,9298244509318241452204),(1229,1418702609883824188),(1230,2028404384168011861222355525255174),(1231,132506990542897),(1232,11142315338119445266446),(1233,19647258394225192691040270),(1234,1288055334098952218),(1235,136347495784491),(1236,103915862712458),(1237,129207784136843),(1238,129207784038539),(1239,1139543212648317098),(1240,1139544862318485724),(1241,9335079442422691348680),(1243,32644945066126123295170586),(1244,1418692713071067178),(1245,139104060407989),(1246,9335174030110903369933),(1247,3416427),(1248,1085497268072218825),(1249,138555109982332),(1251,131951059542065),(1252,1139543212648112304),(1253,14020088508102268911676),(1254,1094495120404332698),(1255,13577366650333239574576),(1256,1026944424931451080),(1257,702630265642000443),(1259,15302631633),(1260,120410617782426),(1261,139103523446972),(1262,125359426822348),(1263,103915929870492),(1264,136904500322508),(1265,58828167438379),(1266,1026919682966642856),(1267,71635164107590728847581198),(1268,123709823721632),(1269,227054520418318),(1270,1049464069583937707),(1271,74961481197161656525832312),(1272,3579082717203525926944),(1273,601707776203323071159241900200),(1274,1139539913039519898),(1276,3892699151),(1277,1080943078694838302),(1278,118211594494102),(1279,157786428899360),(1280,98416760938634),(1281,10551929440923711389721),(1283,73450656238788712510881960),(1284,94909975115782900746747951),(1285,1099011915513651410),(1286,1292566082363932698),(1287,11585118263981107462170),(1288,1053963273782313164),(1289,11806479192865420607517),(1291,13356005721448725102666),(1292,1121528813870252208),(1293,12765628834750780399645),(1294,1085495067773632685),(1295,157786428801056),(1296,3579028655864109285390),(1297,11585118260681968443421),(1298,1080949682677350433),(1299,68916704768357243251392650),(1300,1080992560945946667),(1302,3579082731498653351962),(1303,1139543212648317117),(1304,1585329197751697440),(1305,5111761502066551399430055597834254),(1306,1094503917571096746),(1307,436893149286678560),(1308,3579028655864109285398),(1309,11584848044704326213661),(1310,132506655146153),(1311,193520556646432),(1312,1558304301117038618),(1314,968389381894381703),(1315,309517654212968340240143351840),(1316,128658296430698),(1318,911220587444230069240163860512),(1319,1062978719844090060),(1320,9298240006267967611082),(1321,76473450448211049077776560),(1322,1445681871819456526),(1323,123709823778849),(1324,133605831123122),(1326,8966176093294126874824),(1327,119861130453138),(1329,136904500240588),(1330,76171292834334579537576138),(1331,29319808793396580555415574),(1332,136905506832565),(1333,1044962122311319752),(1334,136904701657257),(1335,125358487208136),(1336,1085494518957547718),(1337,62871706699349633019265160),(1338,136905506963637),(1339,123615100291544634567647238),(1340,1139547611231781084),(1341,11806479223652350337056),(1342,129758143275051),(1344,74961665925842512922607814),(1345,1058466873409683661),(1346,1085494518957662409),(1347,3579082725450802528270),(1348,9298276039463033012434),(1349,309519165813032273038830600224),(1351,114859759342597481028821024),(1353,3514715),(1354,1139544312227045589),(1355,37781330205425513064038426),(1357,4169401050507298209823),(1358,2730433392477196206094),(1359,13577366650333239771216),(1360,9298244509318241714380),(1361,1292583126337929242),(1362,9335151511563212128460),(1363,8296213655892576140887563882840074),(1364,123617277192009961460531234),(1365,4612172457219889520669),(1366,12765709907790410276893),(1367,122407096840658888262115334),(1368,76473450461721297466007696),(1369,14631461015),(1370,1026944424931295389),(1372,123708816728209),(1376,120960976511003),(1377,11806208973589042167833),(1379,12765709898993713274909),(1380,1026944424931451095),(1381,9335169527061367455956),(1382,544757697290793403921059741836),(1383,1121523315976626377),(1384,1925349),(1385,16309305557),(1386,127558852591785),(1387,1062978719844114637),(1388,127558852821206),(1389,7383693401798483610300883088785451),(1390,133606435250389),(1392,76473487400253688167137481),(1395,120960977551507),(1396,1139536064882999453),(1397,1094495670428688586),(1399,4612208489316584226848),(1400,4612208489316651335712),(1401,623996742166823858302160109778),(1402,193528878342176),(1403,37783396411922745173442592),(1404,132506990485703),(1406,1058470172011749515),(1407,1630361895557619754),(1408,3579082731498653696032),(1409,127008761258150),(1410,1135043461982617789),(1411,8966180598543021744346),(1412,8670987648019666911370),(1413,29319845686869884500394006),(1414,139104396075209),(1415,8929215044004330766538),(1417,8892357587952868163744),(1418,83569393541151),(1419,123159665287320),(1420,8892357587952868188320),(1421,9298244509318174605513),(1422,73148646153823890047664332),(1423,1134986279256858705),(1425,70427603630808318149271692),(1427,1026942225773822109),(1428,136904500150425),(1429,5050916748228279694518374927663136),(1430,2150183021712667094620374800023562),(1431,139102986313901),(1432,8966176092744169734348),(1433,1139544862318362829),(1434,16175112368),(1437,1139539913106604205),(1438,9150666051479267508390),(1439,1116976276310319127),(1440,1085496718383489169),(1441,11806479192865622130720),(1442,9335079442422691332250),(1443,1008921229120831632),(1444,1026941125658214554),(1445,101166211055667),(1446,98416425255046),(1447,139104932921525),(1448,1035946125889290383),(1449,1035946125889290374),(1450,1035948325248065670),(1451,1094498968963571890),(1455,8412701704141543784598),(1456,129207784521866),(1457,127007083511974),(1458,1288079525166710815),(1460,15369437304),(1461,19647258394225192691089440),(1462,127008760782983),(1464,96718677547955175890878481),(1465,1121528813870399654),(1466,129758144512172),(1467,1121528814205796553),(1468,129207784546474),(1469,9664061455),(1470,1657386792259026961),(1471,1008885488952279121),(1472,1094504467595583665),(1474,131951865233435),(1475,1585335794820972573),(1476,12987070839973862924320),(1477,131956832125040),(1478,1504264404458881038),(1479,4295352335),(1480,98967590600734),(1481,98967590600768),(1482,8043744303020015943879),(1483,9298244509318241714317),(1484,1094503917571063974),(1485,1094503917638443174),(1486,995415378779332754),(1487,193521630584864),(1488,123159598211216),(1489,8892375604000980631728),(1490,1008926173768163386),(1491,3948017612971300880415),(1492,1139543212648366256),(1493,224308023312483),(1494,1094503917571096749),(1495,1504261105521393678),(1496,8966153565944704819334),(1497,1139547611231781052),(1498,1121528813870399702),(1499,1116991675178483832),(1500,9335169527061702738093),(1501,1085496716369961130),(1502,990912328102027403),(1503,1026944424931418269),(1504,13577348635934797389872),(1505,1085466478122246174),(1506,9298244509318174744777),(1507,124806650757288),(1508,1026919682631073959),(1511,9298275991627162722397),(1512,128656887865482),(1513,1099011914909573335),(1514,1012654900665982928595003260938),(1515,9298239962829606887517),(1516,133606165790750),(1517,127001244287006),(1518,136904432885932),(1519,1094495120404078731),(1520,810742502202212376),(1521,10551929462364255281166),(1522,279805582075924179012030816273),(1523,126458468679770),(1524,981870484633411611),(1525,86446239585456102966550542),(1527,1139547611231748280),(1528,1008926170479853643),(1529,1008927826593251472),(1532,117657945194519),(1533,225322920576877649162462814222),(1534,1035926881885814886),(1535,2951812344557387202574),(1536,138553901891708),(1537,8966144560948835467414),(1538,123151745146895),(1539,11806425149670160719904),(1541,4612122900030191558685),(1543,136355549724784),(1544,86441553675605619815735313),(1546,122408351372412926619615298),(1548,309519165923789298674753200160),(1549,123315045737123898500644930),(1551,1044962122311319761),(1552,1139543212648317100),(1553,1135026961186545691),(1554,50180425894263872336332128754988285986),(1555,1085481873164558512),(1556,14020088512500382269497),(1557,16644882490),(1558,1022604971449958754996294475818),(1559,117570471193471488694116358),(1560,1121530463808970936),(1561,127008760971369),(1562,1117015866649149592),(1563,124808999395466),(1564,1085496717511073962),(1565,1026944420635943057),(1567,1657386792259166225),(1568,8966135553199758000274),(1569,1121528813669064913),(1571,16644980966),(1572,9335137998015349260457),(1573,136349106462736),(1576,1089950282312065105),(1577,9335079445721897205920),(1578,139102986346675),(1579,9187564041576979857568),(1580,8117526762517664342156),(1581,32340979549718945017880602),(1582,1121528814205984849),(1584,1135035757279698987),(1585,1103514415427616941),(1586,37783396411922745173434400),(1587,19647258394225192691040287),(1588,1053963273782313099),(1589,1067478468093370536),(1590,9187505493131415257245),(1592,136355548913776),(1593,131956831314032),(1594,1360184397399375886),(1595,74961665925842512922214550),(1596,74961665925842512922607687),(1597,9335151504965135564988),(1598,1139543212648169648),(1599,123159932780577),(1600,1504258905759604750),(1601,1085491220019675281),(1602,13614161041142954975246),(1606,8892312527214696603738),(1607,1360166255524700202),(1608,127008761061545),(1610,14362239006),(1612,8855139796093801996316),(1614,136354878668890),(1617,7489693363494260523022),(1618,1134992876326101017),(1619,32644945142686766466457614),(1620,1139534415481405600),(1622,119857236893723),(1623,282282671486287045049010356255),(1626,10201341985),(1627,83569393745953),(1628,16644882496),(1630,138553901154425),(1631,12322934006826255736902),(1632,36574175444396339576037408),(1633,544997683828891680),(1635,1139531116342124698),(1636,126450683093025),(1637,12766200861172085293082),(1638,657601420891791393),(1639,94909827478717237681414170),(1640,11806713413031996907552),(1641,133605830647955),(1642,8966144560948835467411),(1644,133605831139475),(1645,13577312604388730609711),(1646,16175112400),(1647,990912328639283339),(1648,1013428127887097976),(1649,626472621950201671628413919432),(1650,1094503367077224661),(1651,1080980472493310064),(1652,1661864000654606384),(1653,73450877644759643230740680),(1654,9335137998015014060236),(1658,708172432674942803185632542751),(1659,981870486714064929),(1660,12765561280206010277919),(1661,264946673646399610962649014286),(1662,253967),(1663,119853277724705),(1664,128657893703713),(1669,37782879880570133010530333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f411382250299 0x286445884fb0bde 0x97c4cf85630466 0x306c5c385f70eee) (w 0x8e43e3882d10e6 0x10f440d87e9046a 0x8cc07e8863091e 0x226426f85608207)) (q (w 0x39450c88b10206 0x19cc381890b091e 0x21d408980c50cde 0xe1c1c58c51070a) (w 0x8cc07e8863007a 0x40e43a84de818b 0x306c2fb8aa904d5 0x21cc28e81031132))) (q (q (w 0x3f443187c7105a 0x8d411c85611036 0x218c247881b0fd2 0x8cc50c88b101fa) (w 0x19ac35a848f01ca 0x189445389390e06 0xe1406281570c46 0xe2c3f4809118a2)) (q (w 0x3f4431803d070e 0x1b5c56088f2818b 0x10fc169885303ee 0x218c2fb86810fe6) (w 0x99c2e6843d01fa 0x1fa440d82e505c6 0x396439882d0f8e 0xa6c3ac8b29112d)))) (q (q (q (w 0x40e40d88750532 0xcfc1a0843910a5 0x824479850d0226 0x155c36e810301ca) (w 0x20b443982e505c6 0x1fa4048881b0f8e 0x10fc09640e5887a 0x17d430c86810fe6)) (q (w 0x2b401180530012 0x55c117822d11ce 0x19ac45388bd1322 0x14bc29d888b01ca) (w 0x218c3e3882d10e6 0x14743f4809101fa 0x8c02985f48013 0x55c117822d015a))) (q (q (w 0x24445388bd1322 0x40e4b5880281cb 0x226460d80e50cd6 0x1f1c41688730012) (w 0xe1c1c587e91036 0x31407e8863007a 0x2264081881a8013 0x206c17182bb0bc6)) (q (w 0x1ab42534103887a 0x239c4458acb135e 0xf3421f88990752 0x2b401181ef00a6) (w 0x8b434087f31836 0x3944c88157045e 0x40c33588a7117a 0x20b4439843d0012))))) (q (q (q (q (w 0x1fa404883850f8e 0x218c01e83870716 0xb92004c0c501fa 0x27c436086750aae) (w 0x2440628009091e 0x218c3e3882d10e6 0x1e643f4881b01fa 0x13c415280448013)) (q (w 0x88450c403d838a 0x25ac44e40458d5a 0x77403e405383ee 0x40e2a28c24818b) (w 0x19d4172855705c5 0x3fc0548154822b 0x1b0424940a981b6 0x21cc3cc8091022a))) (q (q (w 0x8a440d87c7105a 0x2244431838f0fd2 0x206c27280fd0012 0x314a004c0fd10c6) (w 0x42405240fd88ee 0x1792096c0770292 0x24454e41bd8576 0x124c4ab838083bb)) (q (w 0x18d2110c38f0413 0x19d44c082e3037a 0x8fc24986c10d76 0x59c3a341bd871e) (w 0x7dc12882b88453 0xb4e0b485a084d7 0x2b82192c43d1481 0xea62308929092e)))) (q (q (q (w 0x2d1419f81130275 0x13b453543cd8866 0xcfc0898a9c892f 0x22d226fc433168a) (w 0x2a8c46e44e58a7a 0x14bc30444e9824e 0x14541b18a4e89f7 0x151621e84908a1b)) (q (w 0x5522abc1691405 0x2ad4208458f87de 0x3ac484441187d2 0x110c24740438086) (w 0x110c1a0812a8b7f 0x170e27885628257 0x176e03b839d0149 0x1f222f2c0d10291))) (q (q (w 0x2e941b245ef8526 0x43e13b810e86cb 0x8fc467809114a9 0x13c20b892884ef) (w 0x10460c384108c03 0x2672304c8d71019 0x75c00c820d04da 0x40417280a901fe)) (q (w 0x181c35d401982b2 0x338a04bc0970926 0x2ac21b40a98806 0x58c3bf40ab8866) (w 0x6600c82e083af 0x83607880f30dc9 0x1824136ccf71019 0x58c3bc46098fea)))))) (q (q (q (q (q (w 0x49c4004611903a 0x2c54407461990a2 0x8ae11f822a8c73 0xba417685091051) (w 0x17e62fc86348c7f 0x18d62f182170a2d 0x29ca238c47105c5 0x17e4603464586c6)) (q (w 0x191e17c88ba8bf3 0x198623b81870935 0xe0a337c2331891 0x264401043838122) (w 0x91c45686be8cef 0x1aa637b8c8e8d3b 0x1d343c681690c71 0x8fc4e74639996a))) (q (q (w 0x1b362da80088d7f 0x3d2368cab913c1 0x336a07aca631652 0x76440788610332) (w 0x20643d582e283b3 0x1b5e3a4878c8da7 0x1c0e4c8895d0705 0x218238dc7eb10b5)) (q (w 0x60a2b9c57316fe 0x1cba39ac15d0136 0x14b640a87930a5a 0x1c60058071066d) (w 0x217c3acc3410275 0x219c48e876e8ec7 0x26143fb884710be 0x20e424586cc8eef)))) (q (q (q (w 0x10142e389e10966 0xc0c36845c79572 0x163c56345c78b8e 0x163e48d88a70232) (w 0x17542c780350db1 0x1b34335866d1272 0xe7c2ad46d9889e 0x13b43c6851d081e)) (q (w 0xb4436c8b2b0baa 0x1e6c3c287910f26 0x19ac336858f1272 0x1b6622785b10b6e) (w 0x13b46188c631331 0x1b3401a84af0f2e 0x1f0a01ac2e30466 0x30c43798631095e))) (q (q (w 0xf5c25885870b22 0x10a454785d50426 0x186c385813f027a 0x16d401a81190b1e) (w 0xa4c22785cd0b62 0x284c16882e303aa 0x12c61eb86ee806b 0x4f42148a8f046a)) (q (w 0x163c30d870b0042 0x1e6c43b87cb0232 0x113c2d885b5006a 0x284c16882e303aa) (w 0x175410984b0806b 0x4fc09e8429151e 0x4642c7861b0e16 0xd43dd879310d2))))) (q (q (q (q (w 0xb4450982e303aa 0x113c2d885b70b6a 0xcfc0d587ee806b 0x6ae4a8858d03de) (w 0x1d1c06f803b0201 0x206461882930552 0x18c40d588170a3e 0x161c2c886bd0de6)) (q (w 0xd841eb82710a3a 0x4f42ea85d30426 0x1e9c40e844f027e 0xee08c88111012) (w 0x1c2c01d82c90fdd 0x20542c786130c36 0x1b3436c80350f0a 0xd62d885b70b6a))) (q (q (w 0xef41ed80b5029d 0x128c505848b07be 0xeac5c784e88077 0x10ba05ac33f0f0a) (w 0x17ec549815507de 0x161412882b90cc6 0x843f78127016a 0x2eb419f878503de)) (q (w 0x29b440983eb13e6 0x16c440e84a314ea 0x1b342db8815084a 0x4060ee8020816b) (w 0xc1427988b9060e 0xec3f78595024e 0x145c5bc8227044a 0x27cc5d6833f016a)))) (q (q (q (w 0xfac2518a6d14ea 0x16c440e84250d9a 0x16dc40a87851026 0x2d6221849e8077) (w 0x1f542da85b7195d 0x1e1401d87ef102e 0x11201dc0350ece 0xe0208cc1b51886)) (q (w 0xc9c062413d8726 0x147c35f81ab8aa2 0x190c0e0800103fe 0x744316862f0c76) (w 0x301c2468973059a 0x189c4c0823f119e 0x60ac88a70cd6 0x74608a86dd058d))) (q (q (w 0x714265897f178d 0x2acc14841dd97ba 0x135a109c25914d2 0xc9e27a82718066) (w 0xef6148857b0b95 0x84c50384f5064e 0x7760ee8bdd0ff6 0x2acc2c185c504e1)) (q (w 0x2109c291084a 0x84c366400193f2 0x16c440285b70ffa 0x16dc00080208427) (w 0x1fe42d887a30f06 0x30c440080d9040a 0x16dc3fe85b1100a 0x1bc44fc81148003))))))) (q (q (q (q (q (q (w 0x8426d823f0aa2 0x200428f8001077a 0x1e0c109857b1862 0x1fc42d888050f46) (w 0x1b3425187ff0ff2 0x142a000c5b70ffa 0x262c0ac801900a2 0x1ad433a862b0c2a)) (q (w 0x1e8c221848f0d82 0x1463a287f90fe2 0x842e385890e45 0x147c02887f70526) (w 0x41548bf90526 0x128c3ff842503ba 0x16c4402849d0d9a 0x1ff401a87650f06))) (q (q (w 0xd61f5803b0b6e 0x19d431586150031 0x124458586c1024a 0x4641c287f70886) (w 0x1fe43f887a3008a 0xd440040198e8a 0xa4c1548bf90032 0x7743c1803b0002)) (q (w 0x16dc3fe85b1100a 0x61f586cd084a 0x6440089f91259 0xec14982a917f2) (w 0x16c440281dd0f06 0x6ec1f586cd084a 0x16dc3fe80010042 0x1e0c4fc81d08033)))) (q (q (q (w 0x8fc3fc87f10f46 0x1b3425187ff093a 0xd601085b70ffa 0x8cc3608b7b0229) (w 0x165450e88bf0bb2 0x46461883850fee 0x6401a8801008a 0x77400084cb0042)) (q (w 0xec21286cd07d6 0x1e8c3c185b70ffa 0x1fe43f885b1100a 0x165c61840018ff6) (w 0x2e243fb40198546 0x4543a286c10832 0x1e8c3c189f9075a 0x8fc3fc87f1100a))) (q (q (w 0x1ff45da88010042 0x16c440283eb0b6e 0xfca000c03b0002 0x111c22586810612) (w 0x17dc32983b119f2 0x25ac56181d5040e 0x2564351866b1686 0x280c3118625114e)) (q (w 0xd609385b501be 0xd401dc4190ea5 0x1eec1f588db056e 0x21740938869104e) (w 0x16dc40a82c3016a 0x95c32a865a806b 0x3840ea8261053e 0x22bc5018b4312d6))))) (q (q (q (q (w 0x198c32e85fb0cd6 0x49c2d885b5006a 0xea01ac5b7102a 0xad433185fb1406) (w 0x2d442e8127006a 0x205416183eb11b6 0xd62db87930b6e 0xee19083230a9d)) (q (w 0x221a028c0c10339 0xd62db8be7006a 0xad467c856f0a41 0x188c49089591272) (w 0x38622188dd024e 0x1f720e8c5b11039 0x167c63d41dd88d2 0xedc5a2421385f6))) (q (q (w 0x12dc635425785f6 0xa7e040873684e3 0x2d5c1df84cf0949 0x8bc11f8a28864f) (w 0x331c47643ad8462 0x1e140b087248763 0xe2065c0cb0ece 0xff4670403985fe)) (q (w 0xef62c9857e82c3 0xf21ebc00d16a9 0xc0c109403d8496 0xf6e2278d0a8427) (w 0x95a038c1ad00e1 0x33742a342578606 0xfbe66e850087bf 0x1202214c1951659)))) (q (q (q (w 0x14ec2f1444782c6 0x4b60c2812c8897 0xf32029c20b00a5 0x16ec00e420b926e) (w 0xf3617e8646803b 0x65a054c4050151 0x8f42384197824e 0x244479444f80fe)) (q (w 0x1206048890088e3 0x135a258c4f50949 0x2832267c4f112ea 0x2bfa280c475022e) (w 0x177228bc42f0aee 0x12e425b88750162 0x151e06f874a8a43 0x192c24d89590649))) (q (q (w 0xc9623e88e7070a 0x211c5f88127068d 0x153e3148792868f 0x15be3a980df0a59) (w 0x1ff21a3c3470e55 0x1fda2bbc5b7006a 0x123c3c6458f996e 0x171e62a870e8b23)) (q (w 0x237a2e9c9830855 0x156a19ec2c3067a 0x14c4286856113da 0x1640a8450d96f2) (w 0x52a09ac139026a 0x32bc40342238446 0x18563ce888f10ae 0x186e3a2829d1009)))))) (q (q (q (q (q (w 0x2faa312c1270e3d 0x55a314cbe9141a 0x4e2316cbeb07f2 0xd04274463180be) (w 0x1e7442b8807111e 0x217c1a387f68c87 0x86442b43478f1a 0x191e14e874c8433)) (q (w 0x1f7c53c82250e1d 0x534476464b929a 0xa0c40e465582ba 0x196e2868cec8507) (w 0x1a063c68763108d 0x14ec2ec832b074d 0x2182351c55d0ac6 0x23ca366c78d04ee))) (q (q (w 0x2bfa36ccb7b0dee 0x29e2377c623137e 0xada379c7df044a 0x1f9c1bf470b9372) (w 0x179c08a45098a12 0x264404880dd02ae 0x2bdc36082cd0c56 0x1fe43a284430b7e)) (q (w 0xb363fa87a30fe2 0x1e5a2f3c1ef11e5 0x3a4063471f8122 0x1d941688806818f) (w 0x4d40a542d192ca 0x61403b814c826b 0x1efe1618a468ec7 0x1f1628a82710a35)))) (q (q (q (w 0x14623e3c40307dd 0x275c3f6410d821a 0xd4426647c987c2 0x2360468158899b) (w 0xf3a3e6c38f1001 0x9842fb43cf8a62 0x315453785828fb3 0x296409b47db8b36)) (q (w 0x1c3c0078bc7002a 0x306a09bc7db0026 0x1c3e24784930716 0x1e32980070851) (w 0x10a639e829d0f35 0x112e574844b0609 0x19d44c0837b05bd 0x277216fc7150e22))) (q (q (w 0x2b24058437b9572 0x2aac3c146538f22 0x1e743af83410a3e 0x27444948ab50f16) (w 0x25145ec84150f22 0x194e3cb86530a9e 0x194c388c4ed0f91 0x10143c446538f22)) (q (w 0x16b43cd46538ca6 0x1e6405889448e2b 0x1e444e886530e2a 0x1e26202854e8ca7) (w 0x194e32988c50ca6 0x27021fccbe907f1 0xc1c1f147918a7a 0x5b434e479989ae))))) (q (q (q (q (w 0x1e5c0b187748d3b 0x1f7667485528fb7 0x27723f1c23f0aa5 0x1ad424740398072) (w 0x1fa64e680b08fcf 0x18d23f5c00d1761 0xdb450c46358a6e 0x111c40747ed8c3e)) (q (w 0x1dbc3c6824100fe 0x2e1c44a480390c2 0x288445383970d6a 0xe5e03f811708ea) (w 0x27ec3ce89950f09 0x180a1cbc095072e 0x1b41178159039a 0x2884328862b009a))) (q (q (w 0x1b042938525012e 0x120c120856b00fe 0x1d7c3bd87690ec2 0x200c1cb87751932) (w 0x1fda026c09502f2 0x1dbc3c6880f088e 0x25e2518cd280db 0x22a0bcc16d089d)) (q (w 0x11a4058408b88f2 0xa3a0e6c53b0bc6 0x166c2f080b1077e 0x1e4426b8975178e) (w 0xc1418a84ef150a 0x7364a089db039a 0x163a120c6eb0a19 0x1f7a1cbc2e511de)))) (q (q (q (w 0x111e36a86f305b2 0x2052234c99b056d 0xefc01544798b6e 0x105e20b89d08907) (w 0x14362978ad719d9 0x117e435845f13c1 0x146e28a89e70a35 0x2064399816d0f2d)) (q (w 0x1c9420882288a4b 0x1cb420842299026 0x8a40b4816d0e32 0x87e56e821e8453) (w 0x1bc06b827d0299 0x49c217427d8022 0x8f403f81148a4f 0x163e49885c68ad7))) (q (q (w 0x171e399807f0f2d 0x180e3ad81690f35 0x1cb65a188a9115d 0x4422bbc577003d) (w 0x8fc3cf41118542 0x23b420380cc8543 0x1dee2d687788ec3 0x15ca3c8c90d1685)) (q (w 0x1fb4531479f880a 0x2f1c5b94803966a 0x10f454348139792 0x206e21d8437067e) (w 0xcfc35a85450865 0x44c0ab813b114e 0xd7c29545459036 0x14ae491847486bf)))))))) (q (q (q (q (q (q (q (w 0x206e63e89c909f5 0x7a60f481df09ad 0x20b607980f10f51 0x1d6a420c54d05b5) (w 0x214e3a984050b5e 0x2e023e3c5310f8d 0x16b400448638a62 0x10143ad886310e7)) (q (w 0xe7c4ee85310ac2 0x218e429875107fa 0x21ca43ac0b110e5 0x1d444e88371160e) (w 0x1014439875a86e3 0x25bc1fa8af290e7 0x10143a885cd10e6 0x218c42983fd0806))) (q (q (w 0x18d41a7820290c7 0x14d4251851512a2 0xff4431875d0c1a 0x10143ad885306e2) (w 0xdc6201875113ba 0x127416181f70e15 0x2a243a387430226 0x2bac1df833f1692)) (q (w 0xff42e685ad0012 0x1d143aa84050eb6 0x100c3a889d106e2 0x6340d683308c1b) (w 0xb644ef83fb0126 0x26ec3a080bb0282 0xde45a489330bc6 0xd341b1836906ce)))) (q (q (q (w 0x16b40048aeb077e 0x10143ad83fd13ba 0x1d74201875113a2 0x57419241418c1a) (w 0x8fc6578091024e 0x1d6c2d687430e7a 0x12ec1b88755080a 0x1d1c0a0874b0e8a)) (q (w 0x9a42788be0831b 0x14ec2f189bb0ab6 0x24a40c68757073e 0xff43a889dd0806) (w 0x1cec1bd8718831b 0x1d440fb83db0c2e 0x8416183710eaa 0x1d740a0874b0e8a))) (q (q (w 0x2c640ae8747031a 0x10143ad88750ea2 0x30a43ee42698282 0x1f54161824705be) (w 0xdec38c88cd0726 0x1d5c28f8aab0e76 0xd040c6875d04d2 0x1d443a281410e96)) (q (w 0xdc43aa84050eb6 0x5042d787528283 0x2cc20a0c4050eb6 0x220c6c4a30dd6) (w 0x11ac53142699732 0xc965ab800885bf 0x9d2094c1291631 0x12c41de42758972))))) (q (q (q (q (w 0x118421b433197de 0xdc62c2800886d3 0xad21decceb0011 0x22162c2c504a6) (w 0x1ac400443db960e 0x7e41a2850e8963 0xd163f5800883f3 0x7c2d884190c21)) (q (w 0x23b406687850ec2 0x161620c80cc8ab7 0x16c4308460d91da 0x18342038945003e) (w 0x13a306c8ed019a 0x1c621f4c3e90ca6 0x1cf2308c71d02d2 0x1846308817d02da))) (q (q (w 0xcea31ac127141d 0x282a329c8db0946 0x3822cecaf30b3a 0x254400446b18586) (w 0x1d062518a748e17 0x9721dfc3bf0011 0x964004425d8ace 0x165e2cb800884b3)) (q (w 0x222cdc59b0011 0x15fc00445818b02 0x160e2c180088aff 0x169a251c4a30011) (w 0x159c25045a78ace 0x15ee2bd80088943 0xf2a2bcc5790011 0x164c00443cb8ace)))) (q (q (q (w 0x16662cc80088b27 0x221ddc3bb0011 0xf0c00443c5878a 0x15f62be80088787) (w 0x222cac5950011 0x159c4a5425b84b6 0x1f762b389488e87 0x22254c5670951)) (q (w 0x159c25347eb939a 0x214e5448008894f 0x22431ca790011 0x2a54004487394d2) (w 0x220e579800890fb 0x22445c5671595 0x296400448919172 0x16362c68008912f))) (q (q (w 0x2244cc5671639 0x159c58741fb83f6 0x122e24580089157 0x22456c5671195) (w 0x2b4c00448b592de 0x1f4e3e980089173 0x1692460ca650011 0x253400445a58ace)) (q (w 0x16ae2d580089197 0x2246aca5d0011 0x159c5dc48d797a6 0x23a65d9800891bf) (w 0x22477cbef0011 0x5fc00448ff97be 0x1ba6374800882ff 0x22484cc030011)))))) (q (q (q (q (q (w 0xce400447df8fbe 0x1c3638680088673 0x2236ac6d50011 0x3104004491b94ea) (w 0x249e51a8008923b 0x22c219dc5670675 0x159c62348b18ace 0x24b650580089257)) (q (w 0x2227fc4ff0011 0x46c004492f99b2 0xee61dc80088237 0x220eec56703b9) (w 0x2c4004493399aa 0x251e67280088163 0x224a4caeb0011 0xd0c00445df8bbe))) (q (q (w 0x5de0bb80088687 0x221d4c5670751 0x64004494b9736 0x159e2b385a88033) (w 0x22193c3270011 0x1bcc00445a98c6e 0xf1e1e380088c6f 0x22379c7e90011)) (q (w 0x192c00441d383a6 0x133626680088c97 0x2209bc1370011 0x734004433d867a) (w 0x22e0458008839b 0x2204bc0970011 0x111c004421f843e 0x120e2418008888f)))) (q (q (q (w 0x220c6c18d0011 0x167400443318662 0x263a080088b3b 0x2002027c417009d) (w 0xd0428b44178e12 0x13f603284fc8a2f 0x178c2f0853b0b45 0x129448d45a3836e)) (q (w 0x24e42ea47098032 0x2e409c814c8e83 0x5360d585528173 0x30d20d5c54103c1) (w 0xf6445541e185f2 0x42404e47e98866 0x253606085829157 0x1efa4a8c21d05b5))) (q (q (w 0x2c23dfc2330a3a 0x874529495788c6 0x14f40da863711d2 0x13e41d1842692bb) (w 0xe8c57484e48747 0x29c21d1c53d036a 0x16c4141442795f2 0x92403a80a492cb)) (q (w 0x25be2d8801e92d3 0x2502196c32d16c5 0xda41d849718576 0x14bc586817e8763) (w 0xbf425a8a6a92fb 0x2f7426c42fd8966 0xbf617e82a70546 0x136616889d3103d))))) (q (q (q (q (w 0x12142db84051071 0x6d40d881b717fa 0x2da42d685809073 0x20e426982890516) (w 0x20e625a84b90966 0x2e424bfc46d05b1 0x21b40fb871b18ce 0x12cc59a823316ea)) (q (w 0x1fec1618839096e 0x6d40d887d11726 0x2daa4c1c021036e 0x134c3a881bb0302) (w 0x21e45b4886b0552 0x2cd411985ad0b66 0x84610886d03ee 0x6c45c984b50966))) (q (q (w 0x20e442d81b5036e 0x1d464c189711306 0xb6423685210915 0x6dc3a885dd1282) (w 0xc0c0da84b90966 0xc0e3fd8983096e 0x1a6446b8cbf1095 0x8ac477864f0f5e)) (q (w 0x13440dd8287060e 0x12d425c84b309a6 0x2e4c2d4883910b6 0x21c40da81b70362) (w 0xa1447742878606 0xa1c24285a9096a 0x12cc5ba886d03ee 0x6d401087fb096e)))) (q (q (q (w 0x25044bf8930850b 0xdf2143c1b5036e 0xc1c1c7822b1226 0x21ac26984d10376) (w 0x12d4259884b0b66 0x6d40db81b11726 0xc0c438883910b6 0x21b4143802103ee)) (q (w 0x6d425b84b316ea 0x3062142c2850ff6 0x2b4443680210e36 0x2e4c3fd82850fa2) (w 0x216c0da81b70362 0x6c618188711072 0x5220dacccd0f6d 0x11ba02ec05d00ce))) (q (q (w 0x333c4a14067830a 0x136416887ee836f 0x1cac3708490850b 0x26141fc842a850f) (w 0x57402e88ec8607 0x10ae2188b9c80bb 0xdea218c3cb0161 0x11ac218437b8362)) (q (w 0x6c4120443185fe 0xc160d883048483 0x24a2237c1b11149 0x6c445d44858362) (w 0x12d60d889d68967 0x277225bc1b1126d 0x6c451344b98362 0x13660d888c889a7))))))) (q (q (q (q (q (q (w 0x27821cfc1b1073d 0x6c444145218362 0x560d880148b53 0x3a009c1b10025) (w 0x6c4531400f8362 0x12f60d884bc8dc3 0x7ea38dc1b11631 0x6c458941fb8362)) (q (w 0x1fee0d88b268ea3 0x22d23f2c1b10fc9 0x6c45af48398362 0x216e0d88ae89097) (w 0x26ca067c1b1019d 0x6c41d0486b8362 0x21b60d88ba28743 0x5fa438c1b113b5))) (q (q (w 0x6c4484417f8362 0xce60d8833890f3 0x31b205bc1b1016d 0x6c461d48838362) (w 0x16e60d885b8914b 0x17aa082c1b10209 0x6c449945eb8362 0x22ee0d889d0916b)) (q (w 0x2ad2464c1b1177d 0x6c42ec49098362 0x244e0d88c7a8bb3 0x13ea26fc1b109bd) (w 0x6c407e44fb8362 0x82e0d8820a81fb 0x10421d4c1b10751 0x6c459444118362)))) (q (q (q (w 0x18060d886009253 0x2f22498c1b113c9 0x6c407a49338362 0x1b3e0d886ce81eb) (w 0x192a1e3c1b1078d 0x6c4225464b8362 0x1f260d887c88897 0xe2351c1b10d45)) (q (w 0x6c436840398362 0x4de0d881368da3 0x1c4232dc1b10cb5 0x6c410f47118362) (w 0x204e0d88812843f 0x4a249bc1b118ad 0x6c402741298362 0xef60d883bc809f))) (q (q (w 0xfa216fc1b105bd 0x6c42ce43e98362 0x206e0d8881a8b3b 0x632035c1b100d5) (w 0x6c4564418d8362 0x6c60d8897c9283 0x1d424b8c36b07bd 0x1d4617f82f91212)) (q (w 0x193c4bec6990705 0x1fc24bfc2e905ce 0x1b6a4bfc97f11ce 0xba429346db92fa) (w 0x1bac10f452785d6 0x1d84421497d8946 0x19a43c3812f0122 0x1c5c4ec8c690226))))) (q (q (q (q (w 0x1f5c1df84b91282 0x20ba421c3bf06f2 0xc142ca89838b62 0x337c33481c91606) (w 0x210c410892d0e2e 0x2d824c3c4a30236 0x72458183050696 0x19a6251811b0cd2)) (q (w 0x128c4c383bb15fa 0x1f1448d8982930f 0x2c0c33481c506a2 0x128c4c388bb08ba) (w 0x285a334c8431042 0x20c4168882b02e6 0x22ec2308463178a 0x202417682e9087a))) (q (q (w 0x218c41841739052 0x144c9851d0a3e 0x143c36e86510456 0xba411f87f103ee) (w 0xbcc17782f105da 0x20bc41487d71012 0xa9c2bc85ca800b 0x1ab440986b9147a)) (q (w 0x4641cf84ed0032 0x148420780051056 0x19a40b985b1105e 0x1642188210976) (w 0x209c20285b71041 0x16bc4174173800a 0x16002882702e6 0x1e1a0b9c4650979)))) (q (q (q (w 0x1ad41c78809117e 0x1441288a312aa 0xb4641582e705d2 0x44c54e80910fad) (w 0x1e1c0b882e905ce 0xbbe00288251012 0x21e406c87030fad 0xb9c3c3817105de)) (q (w 0x14412880905d2 0x7dc36d850e800b 0x16dc413818d1052 0x20843c387d70fe2) (w 0xba417382d1000a 0x110c57b400585da 0x26bc4988c7c831b 0xb462518a3d0e1a))) (q (q (w 0x2c42c98b330dc1 0x1a5c1c187d685db 0x1441185270d56 0x1e1c17482e70fe2) (w 0x142d98826800b 0xd2c269843685df 0x17ac3fd835105e3 0x208c3b482f38812)) (q (w 0x20bc4108113022e 0x16b42da8a9d09d2 0xba417387f10122 0x1e1c0b8800505d6) (w 0x25fa175c8251012 0x11964048787047e 0x14740dd8c750c3d 0x26fc415863f16e6)))))) (q (q (q (q (q (w 0x1a54232882f0ca2 0xe0c04885ad0d36 0xb9c17588290942 0xbbc3c3800505d2) (w 0x101441042e78fae 0x142d685b5105e 0x37c4b6400585ce 0xa4c15486390e9a)) (q (w 0x72413442e78f1a 0x128c5bc821e85d3 0x140c17c88c085d7 0x246c36a8897017a) (w 0x1a42c687c504b2 0x22440f184a305d6 0xd4c5b042ef84d2 0x78c251850305f2))) (q (q (w 0x78e17782691122 0x128c14585c50b01 0xb4418b85aa86a7 0xd4c0f183990516) (w 0xbbc44882690946 0x78c584892683c7 0x23520f1c4a305de 0x9a62a481ad0a06)) (q (w 0x2e52145c535043d 0x293c17c82d187ea 0x128c0f1828b10fa 0x178c4d4837085df) (w 0x163403483db05de 0xa2e17584a30516 0x16a420285c511a9 0x78c25182d10afe)))) (q (q (q (w 0x293c17c82d18516 0xbfc52742ef8946 0x22e2177c4a305de 0x7143e243178946) (w 0xd4e251894b04b2 0x80a168c31705a1 0x77c13a891d0022 0xc54460886d0916)) (q (w 0x128c17c8b03065e 0x86c289828b03c6 0xb4418b82eb05de 0x21c092815683c7) (w 0x1406d8bd4810f 0x9d62ec85608437 0x159a145c5350dc1 0x7144a584f5054e))) (q (q (w 0x14e437042d189ea 0xa2e14582d11726 0x1f43c2803b07c5 0x26042a982370476) (w 0x124c35a86bb12aa 0x206432486390f7a 0x1b84206880f0a62 0x1e9c145825f080a)) (q (w 0x1f5425d85bb0a3a 0xc8c02a86868077 0x88451080ad004a 0xe3c0488a9b0a66) (w 0x8741274025800a 0x257c0aa4027804e 0x1f6459815680ab 0xedc2f5834b0609))))) (q (q (q (q (w 0x2b61bc81c9065a 0x4ca110c3b70609 0x55211bc43915ce 0x59c3c2423b941a) (w 0xa2e30887470e4a 0x177a168c1270475 0x240c2e742eb9172 0x1ce2177c4430b7e)) (q (w 0x5ac0b3886706f6 0x12e20b3c79d194a 0x263a0b5c3bf0e2e 0xc64174417d82fa) (w 0xc5e497819c85d3 0x2de429a858d069e 0xcbe17484a3043e 0xf0c1a7c8b90b51))) (q (q (w 0x146c30c43998946 0x15cc37b86d916f6 0x32440f58655013e 0x16ac00982db06a6) (w 0x8425189ad03c6 0x234c316409f8dfe 0x13f4048823103d7 0x6ec58282810caa)) (q (w 0x6bc12c8b3d0b02 0x8429886ff013e 0x16341b6805b0de6 0x67403280690402) (w 0x7bc17f82e90732 0x78c251821f16f2 0x29b448d801280d3 0x87c5bc82010946)))) (q (q (q (w 0xc5c19780690946 0x128c10f8b7905d2 0x21e4028832480d3 0x87c5bc806911fe) (w 0x2252028c4a305d2 0x10343ab40698672 0x67628681da813f 0x24b20edc307146d)) (q (w 0x1cca18bc59d0b36 0x196a1a9cb850dfa 0x18842ea419d833a 0x1e5c3ed87ab02ae) (w 0xd842944399912a 0x1f0c1cc813f151e 0x188c49c861d0f56 0x1dd444a8a1303aa))) (q (q (w 0x55c453866b0da6 0x1b4c1cc820f0f2e 0x1e5c0ab88a70cd6 0x83e38f8020827f) (w 0xd864c48c71012d 0x2bc42c3856d0b05 0x10f444a8c0b0592 0x1b841a5823710d6)) (q (w 0x2ec008836113fa 0x59440080c30182 0x1e5c097877510c2 0x2e2c2da80968183) (w 0x7ca060c0c1107e 0xb8c56182b703aa 0x1433a85fd03ae 0x40619f810083af))))))))) (q (q (q (q (q (q (q (q (w 0x1b042478bd710d6 0x37440c841703ae 0x44c43787c3014e 0x1dd40b288010186) (w 0x137a0ebc797025e 0x10f45eb84530cf2 0xe2c1c386b5091e 0x75c0aa8a39114e)) (q (w 0x22241fd89fd060e 0x44c43787c3014e 0x1dd40b280c30176 0x5960028797025e) (w 0x20043ba820f08e9 0x3040b241d78f2e 0x28a428741658912 0x252424e8021067e))) (q (q (w 0x1c5c44485ad125e 0x22ec20284b91126 0x30c4fe816510c2 0x4bc0eb8623137e) (w 0x17ec38f847482cb 0x25c51482b70cc6 0x1dd440087970226 0x4bc40c87db082e)) (q (w 0x59404f41d78042 0x2ec2da8c71107e 0x75c09788190fb6 0x262420280c0813f) (w 0x16cc08d84a51716 0xd5204fc09f1102 0x46c4ec843b0946 0x2ee04f8011078a)))) (q (q (q (w 0x20fc1e0820d1095 0x27c00880bb0b6a 0x2e2c63988b48177 0x754450409f813e) (w 0x19d42fe82e305c2 0x59611989a28183 0x4fa04fc0bb013d 0xaec15940bb970a)) (q (w 0x7ce5d7888883af 0x303a107c407107d 0x7ca164c37b0da2 0x220c0f9c1e3070a) (w 0xd564288c0f1716 0x255c1a281f30935 0x189c34b8355041a 0xb24399808102de))) (q (q (w 0x27c42880110c32 0x1f20b7c8190f2e 0x1fe01089c700fe 0x1e5c04f82930c32) (w 0x624399881902ba 0xa7403f41f382de 0x186439987571126 0x1a203fc09f0f2e)) (q (w 0x82034c2bb0586 0x1fc03482c9889e 0x1e5c04f88010c32 0x1ccc40c818702ba) (w 0x1a60f9816f0312 0x1fe40c82c31001 0x844e385c700f9 0x1e7c01b416f8f2e))))) (q (q (q (q (w 0x224c30381f50bd2 0x189c15f86d90be2 0x113c1338299053a 0x844e3816f1822) (w 0x214443787c3014e 0x1e5c30c88011032 0x143998757013e 0x1a42da883f06f6)) (q (w 0xdc20c8c70806f 0x2294292403780d2 0x1e5c01b81690eae 0x11cc24d40379032) (w 0x101463840698972 0x303a0b7c5b5107e 0x7ce10783eb0832 0x83e1a08adb15fd))) (q (q (w 0x18ac0aa80870435 0x1b140dc820f0dba 0x99e34f86a10d86 0xfac607825b0961) (w 0x11341d58267076a 0x286c21788950892 0x1dd43e180a7155a 0x28943ab87970f5a)) (q (w 0x22241a084bb006e 0x27c428816f03c6 0x1e5c3ba885101f6 0xde01b8a25013e) (w 0x3c41a240fb9716 0x7cc01b80fb04cf 0x32bc444403782de 0x5c404f885100a2)))) (q (q (q (w 0xdc43087971032 0x20040108c0f0976 0xdc430800d09c2 0x132c47740fb81ce) (w 0x5c405a416f9196 0xd560b784fe83e7 0x22540f9840d107d 0xaa4148880106aa)) (q (w 0x21843cb809f10a2 0x39c40c825b006e 0x1fe03f889481cf 0xad2073c0e701f5) (w 0x1b041e885fd0cb2 0x110c2df8aef145a 0x2004258889500fe 0x27c42880a70b76))) (q (q (w 0x1e5c40c817104b6 0x29e1e1803710c2 0xee444a807f0319 0x3c4053889318ee) (w 0x96c04f88510786 0x21843cb881902e2 0xa4203fc0e7006e 0x232c05f8bdd06aa)) (q (w 0x225460784b10c6e 0x1ad424785bf087a 0x1fc41f8557114e 0x20640b880e70eae) (w 0x1e5c04f885104b6 0x17ca01bc03710c2 0x142fa407f800a 0x2fe0028aa6814f)))))) (q (q (q (q (q (w 0x19fa073c0050cf9 0x1449f40fb800a 0xd5600285e883e7 0x1af21b0c0050bd9) (w 0x1422d4399800a 0xee60028aae876b 0x68a1e2c00514ed 0x1460a41a3800a)) (q (w 0x10be0028c1a87a3 0x1fca21dc005185d 0x1408a4449800a 0x39600280e4822b) (w 0x15aa226c0050e1d 0x229c0ab4005800a 0x2a222dc66b0226 0x1ac49b40a99282))) (q (q (w 0xd601a801e80d7 0xb0422785b70e5d 0x16dc3fe4465822e 0x7c3b5846508e7) (w 0x7c30684790a9e 0xb8c158822c88cb 0x1c7411e82628563 0x32a23cc0210f0a)) (q (w 0x82114c1830452 0x113c3c644b182f2 0x10da269c80f0e56 0xfc32244f5877e) (w 0x219c0b8881e89fb 0x1d72286c79d09ff 0x1e7427f8167080e 0x13fe36088be82cf)))) (q (q (q (w 0x21ec39c8b1f000a 0xeac27445138f9e 0x1f4442b833f10e6 0x14c41e78c390a32) (w 0xeac1df86428a4f 0x8646118a9c8a53 0x14e618c87c08433 0x149a2a4c88712b6)) (q (w 0x14a41ce853f0406 0x6043ce80910a26 0xffc01088670eba 0x201c202840d0dc2) (w 0x2c40f80f307f6 0x221c4ad87c08303 0x152c0c088450b6e 0x1ae417a84328303))) (q (q (w 0x59c04885290432 0xc1c37089710f3a 0x14a42e2857e85eb 0xbd43ce81670122) (w 0x152c2a484bb094a 0xf3c3e842f58302 0x219c289839d0a7e 0x6041fa840510e6)) (q (w 0x207c010879d02ce 0x820c0c3ff0dc2 0xbda0c0c18105ea 0x245411742f5847a) (w 0x32142aa84c1097e 0x19ac45389a485ef 0x75410386a6873b 0x1e0c1698744897f))))) (q (q (q (q (w 0x218445287568983 0x1f6c292817102d2 0x205a289c8190f2e 0xd542f8452593c6) (w 0x1d416b81508a4f 0x15265e387c48a53 0x23722a9c38f0a89 0x2e7a2abc443120e)) (q (w 0x216c2d1456b8d6a 0x92c2e1457f85aa 0xb9407c80988b03 0x3e60d280208133) (w 0xa8e15182a70f65 0x160e40681270fdd 0x1d322cdc3610c1d 0x14a400a459d8282))) (q (q (w 0xd342f5401581a2 0xf0e1e1894c8a53 0x26e051836f0135 0x214a051c39308f9) (w 0x1a0c25c45a3894a 0x12ca2d5c60d02ba 0x16ac31c818309fa 0x120e241815d1292)) (q (w 0x23243fd840b0c71 0x1fea241c60d0906 0x18e447683cd879a 0xa0a27eca571282) (w 0x171e20685ab8b5a 0x120e27e86390906 0x3a27eccc910b9 0x3b44b4824b0222)))) (q (q (q (w 0x1dc0ae803f014a 0x101c0c188ed0966 0x177e2d784fc8b9f 0x2e410e824f15aa) (w 0x274052802f0016 0x60c476807702ba 0xac21885cf11c2 0x10341418483001a)) (q (w 0x57401f809d014a 0x60c47684b300ee 0xdec145402b880e 0x8760668639005f) (w 0x101c0c1402b8056 0x332241c28b0863 0x120c01f863906f6 0x101c01780cc8907))) (q (q (w 0xa0c18c85de8b9f 0x177e2e78639081a 0x17a62e78a450c71 0x18e420685af0505) (w 0xd0467f45ed8b9e 0x135424e850917e2 0x6b403d802d0a06 0x147c4a882db0136)) (q (w 0x1440a48d0101a6 0xe140ae83cb0272 0x103419988ed0906 0x10042ec851306de) (w 0x13f400581670306 0x12d41b685dd0bda 0x177c2f4800d0056 0x173c31c80ed0966))))))) (q (q (q (q (q (q (w 0x26e2d68948805b 0x103414184b5005a 0xac31c840108de 0x71c148402d8b9e) (w 0x15f42e7863901da 0x16bc27e831907f6 0x3c09c81490216 0x2c142d382d71292)) (q (w 0x2c0ae802d04fe 0x12d407688ed001a 0xdbc237840d0506 0x173c31c84010966) (w 0x26c05c400d8056 0xa0c237836f001a 0x12d420684010966 0xac2e7863911da))) (q (q (w 0x10d2006c15d0016 0x6d2015c3c1025e 0x23b4006802b177a 0xae4768639079a) (w 0xf0409783b102cd 0xd34259402d91da 0x3401681b50137 0x18e2016c02b0c72)) (q (w 0x9cc111409b8136 0xf0406383cd0296 0x57404d81b501a2 0x17344768639001a) (w 0x4c409781b48137 0x23b4015802d0136 0xbc203802b801a 0x13c065402d8056)))) (q (q (q (w 0xac016802f819a 0x2840f380488057 0x5b43d4402d813a 0xf2a00bc6b3002e) (w 0xbfc1b5836f0bca 0xb5c16a80128093 0x9440fb81d68027 0x714148802110e2)) (q (w 0x4c438409b854a 0x3bc0af88ed0136 0x4e00681b50c72 0x147c54f85bd0ba1) (w 0xa0c28682c30a26 0x4c0e98014818f 0x24e437380c70136 0x1a544aa85ad0bfa))) (q (q (w 0xe140ae837d0d36 0xac63f815f11da 0x10042ec84b5060e 0xc7420682830306) (w 0x18e4077832b001a 0x16b402840138b9e 0x103414180131a02 0xc742e7863901de)) (q (w 0xf2a009c32b001a 0x82024c0490186 0x1b5c09380c7936e 0x34041a0851f0bfe) (w 0x14341d58c7f00a2 0xb0c28985af09fa 0x18e420682830a1a 0x18e420689248197))))) (q (q (q (q (w 0x17742bc84d881a7 0xfec02480cb01a6 0x103420588ed02ba 0x10040c185d9096a) (w 0x3bc31c84b306da 0x18e4009815f0056 0x1c2c68040138b9e 0x26c13f80148093)) (q (w 0x1a6c1e1850d0bfa 0x3404382837d0886 0xc1c18e87dd012e 0x57c0c18385001a) (w 0x1e14015880f18fe 0x103420580e90026 0xdbc25a81510292 0x18e4068815d0966))) (q (q (w 0x30c1fd85cf11da 0x12cc25a836f0292 0x18e40ae80e901a2 0x1f7200ac5cf11da) (w 0x13f204dc639081a 0x2e3c2d7847d0092 0x19439a82330042 0x4d432a81090c62)) (q (w 0x31fc0af863902ba 0x1260c188ed00de 0x17f415b81f70fa9 0x340466586af0187) (w 0xeac54040cb9072 0x12415d84e10196 0x203c0af83850136 0x17643c2802b0b06)))) (q (q (q (w 0x3400a81b50026 0xa0c25a840b0306 0x18e4259836d081a 0x30c34d409b8b9e) (w 0x163415d8d0106fa 0x160c63f815f0092 0xc743ee82830f0a 0x12d41b6809b060e)) (q (w 0x102c206846f0966 0x4c0158639070a 0x342e78015036a 0x4e2e786390802) (w 0x52200ac6031039 0x101c492404984fa 0x103431c409b843a 0x2c204dc09b080a))) (q (q (w 0x30e01589090b8e 0xd041bb851d018d 0x25c6808357018f 0x16b463f81130022) (w 0x103415d815f0506 0x1dc0a48151080e 0x57420583050186 0x26c20080130056)) (q (w 0x25e3b0843101a2 0x19540a886311155 0x21d40c188ed02ba 0x1034141802b0026) (w 0x3404b81b500de 0x30e203818311da 0x340428e8233194d 0x2c44938377025a)))))) (q (q (q (q (q (w 0x18431880210b5a 0x26c009807b00c6 0xc140158c7f02be 0x103414184010816) (w 0x3404b81b500de 0x18e203818311da 0x1746808113018d 0x31fc058805100ce)) (q (w 0x16b40c188ed00de 0x18c04e81070212 0xa0c03780c30576 0x60c0af81b5060a) (w 0x1004205840d11da 0x340ae8097080e 0x17604d80130056 0x150a024c05f0091))) (q (q (w 0x78c1ab8377044a 0xb402480b90b5a 0x100c46480770ea2 0x1a425c801507fa) (w 0x18e4066828b080a 0xac009809b00ba 0x218a006c00d02ba 0x14ec18240138a6a)) (q (w 0x12660286808057 0x19da02ec3b90349 0xf5407d40638c56 0x3fc247842301f2) (w 0x184c35a8ac305ca 0x1e442df40678cd6 0x1be2fb844c80d3 0x19ac35a80979586)))) (q (q (q (w 0x229c11a82390137 0x37c04885a11202 0x243425740c38586 0x32e236876e818f) (w 0x862066c4a30339 0x30a068c64307da 0x14cc40087c310de 0x2d400040d381be)) (q (w 0x15341f08c5881d3 0xc12076c0750a7e 0xaec25740ff87b2 0x42645b8846820f) (w 0x8c2085c09f0dc9 0x20da096c1950326 0x10f43fd8491008e 0xfc4104412f830a))) (q (q (w 0x4e6042880c826b 0x1de422289ff16c9 0x16b442a8865100a 0x11144ff414991da) (w 0xd940cb877310be 0x193431189bf1242 0x52e476862d0c4e 0x28f419f83170f89)) (q (w 0x2614181842d0756 0x12ec0a584a3019a 0x188c4ac802107f2 0xb8a0a5c8ed0c5a) (w 0x98422b80fb01f2 0x28fc22982c11476 0x20343b6860913fe 0x52c42488470fea))))) (q (q (q (q (w 0x193433586b5025a 0x188c31388a71242 0x23b401080910c5a 0xc1c54e40f98292) (w 0x52e358889a8293 0x2dc2d281af0499 0x14bc46f881b0bae 0xb8c3378bb6816f)) (q (w 0x2dc15d82d505ae 0x20f428b8692816f 0x844028127111a 0x59c05b814a82cf) (w 0x24844ac89bf0cd6 0x2440428623114e 0x219414188050042 0x3e42d687dd10aa))) (q (q (w 0x13944dd8bc68297 0x4544df83ae832f 0xc1c1c1869b0d2a 0x28f4278849d15aa) (w 0xd040e984e506e6 0x1e8c4a187ff0162 0x3e42c181270ff2 0x52c06680210122)) (q (w 0xdcc18384ce835f 0x74c2728a9d070a 0x1ffc0588341175e 0x189c34b80cd1286) (w 0x92c39841c782ae 0xf8c1c283910b86 0x1be42788ad5060e 0x7c05881d309ca)))) (q (q (q (w 0x32bc42f888d0b62 0x55c3138697038e 0x3e425d80cd035e 0x6be01080910296) (w 0x4ac39187630965 0xaec07780510ffe 0x110c57b82cd0162 0x49c61188051286)) (q (w 0x71e08981090b06 0x201c02880ef0599 0x1fdc3f788051286 0x207419e889a83af) (w 0x1d7414e806683cf 0x1ad451f833d10f6 0x19c2df881e80cf 0x7c02880d901de))) (q (q (w 0x19e35a81e70b62 0x1254077829d0b39 0x24f4432886700a2 0x2440eb8067101e) (w 0x1fdc33387fe80cf 0x22344bb8c6483af 0x75c657885f102e 0x193409680670c2a)) (q (w 0x188c31388a712b2 0x2440d781c702ae 0x52c07c84bb0042 0x344b2801e80cf) (w 0xaec0b2406780ce 0x1d2a0b2c5e30aba 0x100433a82bb09c6 0x18f418286dd0116)))))))) (q (q (q (q (q (q (q (w 0xc540b2851d0a76 0x28f40488ad5093a 0x1ecc01081f709e2 0x3340e984e5109e) (w 0x19ac271408b8162 0x3bc4c8874b114e 0x10ec15b40cd81b2 0x19744c889a10046)) (q (w 0x29ec33588a7117a 0x1b0451f81f311ea 0x268c11c82350182 0x334028884f03ee) (w 0x114422a80210122 0x22c42b82c315ee 0x1fd442487b11066 0x211c63f880d10aa))) (q (q (w 0x19e07c814b00ce 0x22b2045c5ad1009 0x26fc0b3852f0752 0x214311892112b2) (w 0x16b419d81290042 0x1de2066c08b00ce 0x256449c837b0062 0x5e43118c4b1242)) (q (w 0x226c1618021010a 0x49c2d6833b0fba 0xc6033808b019a 0xc4066c00d0675) (w 0x258c4dd89de8063 0x12e4558853b06f6 0x1c6c1fe81cd0932 0x394190831281f3)))) (q (q (q (w 0x19ac06e8383175e 0x5f411e85890d36 0x1d1430d8723000a 0x202c3b2841106f6) (w 0x3e440380210122 0x250c2d883410162 0x1e8c3f788050ffe 0xc40f184bb0ff2)) (q (w 0x101c0a0412980ce 0x3e430a8495053a 0x22342d8801f0162 0x840488caf102e) (w 0xc40f184bb0252 0x18cc484412980ce 0x18341d2849b08ee 0x78c094815d0452))) (q (q (w 0x1d2a018c0670062 0x203413681690822 0x185c1bd87288253 0x8404881f70c52) (w 0x2c407c88570586 0x4a440687f51066 0x21542d681e3109e 0x2e2018c03100ce)) (q (w 0x74c5e34067842e 0x13c456a40b989ca 0x50666080208253 0x20143fb8cc31001) (w 0x2142758c708297 0x16b443241678042 0x211a0b3c16702d3 0x59c42a88511986))))) (q (q (q (q (w 0x3f20a5c0310296 0xc8c06240fd8312 0xafc15e8981187e 0x1e8434e862700fa) (w 0x1cdc46e82470726 0x3163e58127053e 0xb040b3c26f095d 0xcec062837b0ef2)) (q (w 0x22c2d684bb1126 0x2152062c14b0062 0x1a32062c0c50b5a 0x334062414b81b2) (w 0x564528014818b 0x2222062c0c50fb9 0x22541978179923e 0x12ec3ab829d00d2))) (q (q (w 0x21844288801018a 0x5f60188893181e 0x5f4077805102f1 0x214440084bb181e) (w 0x247a0bcc0c50062 0x78c444817d8976 0xc4400885102f2 0x330c3fb4179818a)) (q (w 0xe3c53341af900a 0x7c67e8134838f 0x5f44468051039b 0x21941c781c701b2) (w 0x144077859c83af 0x32bc467885f053a 0x229c3358cc30042 0x16c400f84bb115e)))) (q (q (q (w 0x217a0f9c1af03ae 0x3640288cc3123e 0x16c400f84bb03e6 0x5020d7c1af03ae) (w 0x6bc42a88470316 0x5060bc80c50062 0x186a0d7c37b07f1 0x27e411f896d080e)) (q (w 0x75e0a081790042 0x1c8c1fd81af02a5 0xdfc1c18393060e 0x8fc08a869b0d5e) (w 0x75c06c802113f2 0x1e8c4a187ff0682 0x5040f181790ff2 0x19843b94153818a))) (q (q (w 0xb0463083850eaa 0x25ac5fd8a4d053a 0x2444678c07111a 0x19ac0108caf047e) (w 0x12ec31388a71302 0x3140a081e302f2 0x54e0a98b6502a6 0x215c5be80fd0e51)) (q (w 0xaec16183f90b82 0x268c47982770de2 0x8fc04881f7022a 0x1fd442a884f0042) (w 0x5e40a987b11092 0x3f6062814103c6 0x5340f7851d0e15 0x233c15f82bd0206)))))) (q (q (q (q (q (w 0x2604326866b095e 0x8fc25d8627114e 0x1ad45cf880e8207 0x21440b88a703c6) (w 0x203425d87d5195e 0x3f440c80c50fde 0x5439340318062 0x3400f85b1127a)) (q (w 0xc40b681710c1a 0x8411f835c802b 0x7c00a81d0818b 0xb2200ac031001a) (w 0x82018c1170582 0x10f424886c1000a 0x2b408986fc800b 0x1de400284f70dda))) (q (q (w 0xe442a283c10062 0x1f2c4028865053e 0x16b419d8c4b10ee 0x199428c4005802a) (w 0x18427b8351087a 0xa5403740318126 0x20d406a85d880df 0x2edc03ac18500ea)) (q (w 0x1d6c49d803d04be 0xb0c5a1803100de 0x2dc11c82351136 0x193433586b50562) (w 0x188c31388a71272 0x44c01087cb10ee 0x14bc12b888a81ab 0x254a07ec33b08da)))) (q (q (q (w 0xa6414a81c1034a 0x19cc485844c8283 0x1fc31d81411686 0xb0c06e821b06c2) (w 0x1c4c485812e8283 0x24c02b803109ee 0x17ac1a584b28063 0x1d45db8111008e)) (q (w 0x8c4a982330062 0x1d6c2cd803d030a 0x3f444d82c30282 0x2b406a815901b2) (w 0x45c091811f0ef2 0x21dc2da84bb0226 0x16b419d80210f96 0xd241868a9c8047))) (q (q (w 0x7d4347807f01f6 0x69412a845308ae 0x28ec4ff82b705c6 0x188c49082c1058a) (w 0xc60ab88a70cd6 0x94c023c06f1275 0x2d0c15a8239046a 0x2dc44d82c312d6)) (q (w 0x19ac35a80310ef2 0x55c31188a71242 0x21dc28284250046 0x2442d680210f96) (w 0x16b440288650042 0x17aa002c005002a 0x1bb2011c4f705e2 0x10dc05680318782))))) (q (q (q (q (w 0x33f40ab405789ee 0xcec02b811300eb 0x1de4236856b114e 0x12ba02bc8930582) (w 0x16b4449805709ce 0x15e0458005002a 0x136c34d81bb0f31 0xb0c545811512a6)) (q (w 0x224c44d838f047e 0x16b404888770f96 0x15c04580050042 0x25f400a400582d2) (w 0x1a6c5c64057800a 0x8fc28d8115067e 0x21dc3e58893071e 0x162c10f407f8122))) (q (q (w 0x35600a80b78946 0x25bc25183bf069d 0x54010807f01aa 0x1fe02b80050946) (w 0x364077864712d9 0x24411f893d00a2 0x15c43088650042 0x1ba2002c00500fe)) (q (w 0xa345a6894b1356 0x128c02882e9064a 0x1fe00287dc80af 0x5402b81d1003d) (w 0x1603f800501ab 0x30e425481fd0405 0x10e405e839f0dd6 0x250401c83fd0972)))) (q (q (q (w 0x1fe1a581608073 0xb0c257839d0041 0x2a421c889b0226 0x1fc01c88931282) (w 0x16b400a8005100a 0x544be80398676 0x294421585a880ff 0x2dd2054c4a308ba)) (q (w 0x2c0c59e8269035a 0x2d840d4834b0392 0x2f6251811b00ae 0x1fc05b80a915fa) (w 0x5400280570236 0x1f74002c0390946 0xe400280d48073 0x5c4006893c800b))) (q (q (w 0x8a203fc0050073 0x12054c15d1906 0x2dc05e40d5819a 0xbc23184f70152) (w 0x35400a800500fe 0x1fe006896e805f 0x16002802f103a 0x11a2017ca850675)) (q (w 0x3dc08b856d107a 0x2de2d6889b0ef2 0x1de44ff8cfd08e9 0x10f404585ad10ca) (w 0x223404889a0817b 0x14250802e81ab 0x226c60c8020805f 0x16b46388865111a))))))) (w 0x11b43fd802f0116 0x16ac0028015017a 0x541db833a805f 0x17b))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,562999987039322144),(1,282281160255049905683988545575),(2,136355214319647),(3,2312457168329683110406533138440232),(4,1121525515335147634),(6,1761313),(7,98967590600839),(9,9335174026811630264434),(10,136354945777695),(11,657604719695413281),(12,1121528813870030962),(13,139104395567134),(14,126452830773345),(15,1753174),(16,46),(17,71032509456158425533882522),(18,2292172283452076143622520578506783),(19,4868293348386008226625727820341388),(21,1139543212782420168),(22,515043508537341656271311437958),(23,74961924220796882928541727),(24,74961481458401221238898808),(25,1630359),(26,9298194960925038436384),(27,1080944732324888602),(28,1117015857252540447),(29,9187546031027163684928),(30,1085494515131949201),(32,109412398870107955571154991),(33,761196308224704647),(34,1121528813870252205),(35,32155801483845605906637762598541033592600668684320),(36,579423646274669193571785244698),(38,76171182081769100989030417),(39,123709756219537),(40,1058472920454709362),(41,60486364449180741304786930597185806368),(42,19647258430245742634549270),(43,1058472920723677298),(46,16617195807533303664053200469329403910),(49,238046415151126),(51,544759510126079971256888819850),(52,37782510941170765541081120),(53,1121528813467205789),(54,8264843959343528419342),(55,479138343840596636246881671159805177495577),(56,53199119357152700186869899),(58,157232310509594),(60,1139523417747366029),(62,19647110820264355939172366),(63,991265),(66,10551947470166701637663),(67,1288079523354763275),(69,16643940410),(70,1288047087694561287),(75,3925366737142264389423210059494496458737188889),(76,53174636844898881271768737781144231950),(77,560806111901621867478165363919724386451481),(79,131956093378672),(81,279806791001743793642212040718),(83,1841990940500246534),(84,1085491220018634783),(85,990912328638890130),(86,71032915284528044258312327),(88,121510666362994),(90,37782510941182860168790047),(91,343045836670813795107582482348548693426207),(92,76473450443706896271777906),(93,5111761478491317442441850055294990),(94,9150625509186009456671),(95,1012721393541430119660534218762),(96,8782565638935674197615564604915744),(97,170157800778025695948367784821151580282905),(98,11142342386106696687647),(99,1589832795231322144),(100,1657386792527601681),(101,9335061429124296605724),(102,16643940385),(103,986403230916870298),(104,623992510003618024677940912142),(105,4868087819205883398699464488378393),(106,747790745762802483938004877343),(112,2535585955985303143781221217329166),(114,124836680528061379620634655),(115,1787984033285242952),(116,4612122917624860639263),(118,75264524642080826546430097),(122,1121508467535921286),(124,76473450461724047050465394),(127,14161641672),(128,914269209410920474),(129,3200476839797942652692399975916725381598822432),(130,75262126214058377735159947),(131,1441255792191217696),(132,1008926169741123611),(133,1080984316354281584),(134,1062978718233239690),(135,136904768463029),(136,6678442016945168629896),(138,8782530966035846037480816169443342),(140,1121528813870391469),(141,124259511984242),(142,76171514199766513923891408),(148,132506654916777),(149,4612167956919937654801),(150,166029410197518),(154,3579060207449847029774),(155,76472675576862014193336434),(156,86446239171124938255106079),(157,2951812335760220307470),(158,1504264402646474766),(159,41875550031800872488483635652976656398),(160,766324105029919306196665166077608275677127336678463225866),(162,62871116281940435107168392),(163,100954161428872561898864654),(164,7342137425303093592078),(165,101167015452695),(166,61146921975065661993044060364001869858),(173,18136064199188363872485390),(175,15032860705),(176,123709488201848),(178,42041724011790268890252360062769299470),(179,34155512004301654411444255),(181,1058469622188793970),(183,76473745609606683595956338),(185,626472924366164547869290889416),(186,528181378281776867204016186337521666637856),(187,76473745654662473360932978),(189,1085492319867273425),(190,69819672422328832484442143),(191,9335174027361318928498),(192,76171514199756062120181874),(193,15033565217),(197,1080983763846643793),(198,37783396411922195417628704),(203,76473450484243144698560669),(204,9298240005718076661856),(205,91819019944070),(206,1139543212648317146),(207,98416089710726),(208,124804368777350),(209,18943669410322057190275958781101072418),(211,92918531571846),(212,9298240006262598221958),(213,9335151492319476555933),(216,9335174030111171895410),(218,1008886590141939745),(219,94909827478768918754459674),(220,194621209362531),(222,626471412470475263999385919520),(227,34155733482323577669935126),(229,1085493967993495686),(230,7895643356694155878423),(231,2312459644815663473041492838440974),(232,16643711040),(233,1139531664151781490),(236,61149599567608199656656304343408771119),(237,896269657529991200),(238,9335169526510470668403),(240,136354475909272),(241,1058472921126355058),(243,5111781274651687378437933902323726),(244,127006882013353),(245,11179708779150809751566),(246,1085494517279621265),(252,1630361895557357579),(253,1139547609620996210),(255,10994736881380184383498),(261,626463856315559594912370647054),(262,1080982118203474032),(263,901329760961728956335557140556),(265,1139547609620979900),(268,623992510003618015332092076046),(269,15089589791725851959306),(271,129208120082546),(272,986406530055766216),(277,11142342363015744405542),(283,990912328102019210),(285,18136064199188913963876374),(288,1085496717980836020),(299,1139531116678127770),(300,12148170866),(301,12013690994),(302,98968060182643),(305,1360215733547810830),(307,126458266804338),(309,11585361481450729627674),(312,130304208887976),(314,1085497266796888209),(315,34154552733070276901994527),(317,1135043461982617785),(321,136354475212833),(322,16912711741),(323,871585958248666644077842006032),(325,10201727009),(327,1085494518219423945),(336,34155991763773754454695968),(337,1121516166399230042),(343,136351858401432),(344,6491118808599484406086204083363854),(355,13356005721448725102683),(357,76171514199765411257778348),(360,27505276271257128777539606),(361,10551929459066727030809),(367,1121517817948725405),(371,616561846235745496803427352590),(373,9335174021863693795442),(374,9335174030110031011954),(375,4612208495364301086752),(377,9187537015030741704858),(378,1360122824748253201),(379,4169428075403664547854),(382,1121523315171074220),(384,128657490796574),(386,14228750536),(389,32342160285446053338234894),(402,1017933926738837618),(403,70730241089731879131857010),(404,1085466478122246202),(406,15503794342),(408,76473745623131776531898482),(410,86446461225628507155324960),(411,435805674616520401644369838214),(412,9335174000970690699378),(413,16644751475),(414,309519467786282299260091490318),(417,1139547610023698546),(418,1035946121862733938),(419,70730425570664718646509600),(420,12175328519691929477130),(425,8855139796094808760351),(426,1751918947952836614),(431,2515288693821595278891962281033762),(434,579423646274939397453792927758),(436,1139534415481421978),(440,124258908258418),(442,11142342363016482644010),(444,127008023134343),(445,123709487816849),(449,1504242962169978911),(458,827035228702344553834146553870),(459,96722330395131223055204400),(460,36272091640008665385730100),(461,2434159055104830888741362848923682),(463,132506252378321),(464,123709286916241),(465,9335174030107010637969),(470,91282754871937933362118670),(473,14206428078128464511811598),(474,247617025508246573941046968348),(477,120410819158130),(478,8634089656823047585906),(479,120410953375858),(481,1098996516981465202),(482,15089702383366206349318),(483,9335173996571838972018),(484,139104597278893),(487,9187564045424129581225),(488,14942425704640249831496),(491,126458535796883),(493,8707921675711766282354),(494,1288047087694561297),(495,9298244509318241820880),(497,1504246260704862239),(499,1139547611097038878),(500,123705326968862),(503,9150670557827942711496),(520,132506251927705),(523,131951865233469),(526,127558852821063),(531,1085497268072366281),(532,1116976274834137118),(535,15053106169082507141192),(544,29319808793399880902377501),(547,9335174021863827538034),(548,15052993577442286829597),(549,9335137985368885264541),(550,15054128499942016950304),(551,19647258389713345988214801),(557,1445740694684819470),(559,9187514500331542896742),(562,1035945572509548591),(568,1771099123350495289370),(569,15435751482),(570,10551803340134145040398),(572,1360215739990261774),(575,3407841001077535926276414782881841),(576,19647258394225192019943446),(578,139103322218696),(579,1135030266232406172),(581,9003029041347177382002),(582,14508844018487257410486286),(587,9187564043226314358984),(591,29319845736439718850330655),(592,15705333875),(593,129208120270962),(594,15705358563),(595,15436898419),(596,1062974317032202355),(597,10588994084000791658528),(599,1441214007528095776),(600,292766963208503313),(601,14430077081),(602,1810641),(603,139103053766856),(604,15101255884),(606,76473745650166570851860680),(607,34458075464564892984762386),(608,10552222205138342199343),(614,8670956121169920614514),(617,67705158993091014865190938),(623,5131994389537595341749926045671438),(626,1139543211641249949),(627,176479200354336),(628,27506087995559712257204238),(629,157787502682144),(634,990912328974418034),(635,1058466873409249419),(637,9335137998013873062076),(638,126458870415393),(639,1945608370707243039),(640,18136064199188913963900942),(646,138553498501153),(649,16107044897),(656,16711950540),(657,9150620974240502358075),(658,128647155802155),(659,247603725516224686323537100806),(660,8080597252170094690443),(661,11621714496409299034126),(662,8486150848331855028246),(668,127558852731015),(671,1121528812594897041),(674,66196436693305051794628622),(675,8043465012764586795031),(676,1058456975187476648),(678,1121528813870096557),(679,15436791838),(681,66196436765371991681392654),(683,309514329630138465305336471566),(685,10469507105),(690,1139547610761887925),(691,9298280537012527595635),(692,5050916748228279694518374927654944),(693,226506979418144),(695,569498362565541990585361358879),(697,131956428898385),(699,1135033564566044704),(700,134705409843314),(701,134705409581170),(703,1139543210299138205),(704,1085494517749325969),(705,119851062648859),(706,136904298430497),(709,1139539913509396685),(711,1139531664017686696),(712,1585390220311003166),(713,139104933027954),(714,136905641074802),(715,136905640812658),(716,139104664330354),(718,118207701319704),(720,10551929449170115747865),(721,76171477274750968814780530),(732,98967590625448),(735,1585335794821455904),(745,27808651527870649867649038),(748,132505379938449),(749,72845344589573134576918664),(755,51683349887643250088689678),(757,986399382491603098),(759,55916988558237003441102880),(763,15089887040847405711394),(764,34156139337718097458356256),(765,3514655),(766,3547451),(768,139103321661585),(770,126458870571104),(773,3547409),(774,1277985),(778,623992510003618039526045638688),(779,2398346971401226027025),(780,1080983764852793371),(783,1121528814205984944),(786,12765628834200420835359),(789,3547423),(791,14647165183078376472610),(793,1135039612953878729),(794,94905288935630121780789279),(795,1139547609687761010),(796,15033630753),(798,13355929156955920621615),(800,3219755),(802,7564079388915934544008),(804,131947905556544),(805,76473745587108476802629746),(806,3481903),(808,3547439),(809,136355214287062),(811,34156139337732941200875552),(814,3383611),(815,1360149213027319846),(816,1139534414742790297),(826,3547457),(829,1765477032278147158),(834,11585037196439035723823),(836,1819520227806593110),(837,3219811),(841,94904624852840169098043423),(843,3481935),(844,3514703),(849,76473450466227096385020080),(852,1360219038525284394),(854,1121528814205984976),(857,80273610948638),(860,130306826453197),(863,111225787599529898595065903),(867,1035908187906162790),(869,1585388572453380128),(870,594278922244948578102856204320),(871,1013430323420307610),(872,136904298438801),(874,139103388999794),(875,1135030266030170142),(876,72540862050863253211570202),(880,16711868620),(882,1080944184179867760),(885,1085496717980950733),(886,1116972981198831736),(887,1292591923504832554),(890,9298244509318241714379),(891,131951059410991),(893,26296350451642499535708185),(894,53328394534929),(895,129208119345182),(896,120960977158219),(897,2730433400723600564246),(899,127008761372807),(900,1121528814071357554),(904,1121528813870358728),(906,16643940382),(909,1085491220020125856),(911,131948911910927),(912,1139544861982810317),(915,136353804320784),(918,309512515282083774287235506198),(922,8264934056631018258465),(928,1878069771338743868),(929,14362239040),(932,1135026959375114270),(940,32342123342418310018056206),(949,126458199769116),(955,76170960720874307844833327),(957,136349911769116),(959,11806208973589243494429),(960,15771574302),(964,136904634540062),(978,10470252679),(980,80273610948672),(983,1117010367413059752),(987,1008886590141939808),(988,136355147202666),(990,508966138500882464),(991,71635385522569407101362208),(994,1058470170803470504),(995,614091105937186064025014370509),(996,132506722214088),(998,131947905556538),(1000,1135006073687965820),(1001,990912325082046578),(1004,123616354661143794283773986),(1006,16643940416),(1007,1139547609687883890),(1008,136905574113449),(1009,13577312604387119996975),(1010,139104597410001),(1011,226505905635360),(1012,990912328907702387),(1013,986406529451376754),(1014,1121528813870227632),(1021,121510733349021),(1025,1121528813870309552),(1033,9187564043223227007144),(1037,1139543212648005808),(1046,118207634554944),(1050,72845455256526777952116878),(1053,86446682568575984750870560),(1054,136355146301483),(1056,9298280541963484111028),(1065,9298276030116244635762),(1069,139103053611165),(1073,1139547610761887858),(1078,1085495068646342832),(1080,16980254908),(1081,136903292002418),(1084,986406526230118514),(1093,9335169523761758765171),(1100,70730278001254219290083443),(1102,13429788191944845393964),(1103,1121531013564825808),(1104,6368958896100940945220405467365416),(1107,3383583),(1108,2629919),(1111,10551947470165694996502),(1112,15436791923),(1114,986406526230093938),(1117,123709890977992),(1118,3383599),(1119,1585320400517603359),(1121,34155733486820580227538966),(1122,16644882462),(1123,1080962878159519856),(1124,123709890945181),(1126,4612194984013112664081),(1127,11806425149669892284448),(1128,8855419025868775497821),(1131,1099002568590942322),(1132,15436791929),(1133,16644882646),(1134,10551947470165694996494),(1137,1080956830509564006),(1138,990912328101912715),(1139,11142315338119512449038),(1140,1139547610761625714),(1141,129206643695786),(1142,15033663521),(1143,1139547610493157490),(1144,126457864577158),(1145,14508844018487257410519054),(1147,19647258443765338347929626),(1148,995363693812990016),(1149,1139543212648366288),(1150,126458467917914),(1151,986406527370879090),(1152,19647258394216945615552526),(1154,594245071879327059109264850984),(1157,3514721),(1159,309514329630138468605683433504),(1160,29319845686888028321480733),(1161,1139544860841803964),(1163,109412398870107956040917039),(1164,707150362641645626),(1165,136904365744242),(1167,34458333921665899053711391),(1168,3416379),(1169,2580767),(1172,16711778457),(1173,16644882547),(1174,1099007517198532722),(1177,98967590600871),(1178,138555109851260),(1180,3416445),(1182,136354475982944),(1184,123709890978007),(1185,16644751418),(1186,16644751390),(1187,1053963273782337650),(1188,990912328974811250),(1191,1044962122311327955),(1193,19647258394225192422604814),(1194,3383631),(1195,1013431426622922866),(1196,3416411),(1197,9298280537558256320614),(1198,9335174030110097776754),(1200,9298244509318241558704),(1203,1035913683047817277),(1204,72845455256526777952116872),(1205,11806479192865622065184),(1207,1753209),(1209,14508844000472858901004302),(1210,132505111175335),(1212,1504255606821888014),(1213,126454307012635),(1214,1085496718316494962),(1216,3481969),(1218,1135030266030686301),(1220,136355549855856),(1221,3383659),(1222,94905289007684416478355482),(1223,11806208971939372072977),(1224,1288055334098952214),(1228,9298244509318241452204),(1232,11142315338119445266446),(1233,19647258394225192691040270),(1235,136347495784491),(1237,129207784136843),(1239,1139543212648317098),(1240,1139544862318485724),(1245,139104060407989),(1246,9335174030110903369933),(1247,3416427),(1249,138555109982332),(1253,14020088508102268911676),(1260,120410617782426),(1263,103915929870492),(1268,123709823721632),(1269,227054520418318),(1271,74961481197161656525832312),(1272,3579082717203525926944),(1274,1139539913039519898),(1276,3892699151),(1278,118211594494102),(1279,157786428899360),(1280,98416760938634),(1284,94909975115782900746747951),(1286,1292566082363932698),(1288,1053963273782313164),(1291,13356005721448725102666),(1292,1121528813870252208),(1294,1085495067773632685),(1295,157786428801056),(1296,3579028655864109285390),(1297,11585118260681968443421),(1300,1080992560945946667),(1303,1139543212648317117),(1304,1585329197751697440),(1305,5111761502066551399430055597834254),(1308,3579028655864109285398),(1309,11584848044704326213661),(1310,132506655146153),(1311,193520556646432),(1316,128658296430698),(1318,911220587444230069240163860512),(1320,9298240006267967611082),(1327,119861130453138),(1333,1044962122311319752),(1334,136904701657257),(1342,129758143275051),(1344,74961665925842512922607814),(1345,1058466873409683661),(1346,1085494518957662409),(1349,309519165813032273038830600224),(1351,114859759342597481028821024),(1355,37781330205425513064038426),(1358,2730433392477196206094),(1360,9298244509318241714380),(1362,9335151511563212128460),(1377,11806208973589042167833),(1382,544757697290793403921059741836),(1383,1121523315976626377),(1388,127558852821206),(1395,120960977551507),(1402,193528878342176),(1403,37783396411922745173442592),(1407,1630361895557619754),(1408,3579082731498653696032),(1414,139104396075209),(1419,123159665287320),(1421,9298244509318174605513),(1423,1134986279256858705),(1425,70427603630808318149271692),(1429,5050916748228279694518374927663136),(1431,139102986313901),(1437,1139539913106604205),(1439,1116976276310319127),(1440,1085496718383489169),(1441,11806479192865622130720),(1443,1008921229120831632),(1445,101166211055667),(1447,139104932921525),(1448,1035946125889290383),(1449,1035946125889290374),(1458,1288079525166710815),(1461,19647258394225192691089440),(1462,127008760782983),(1464,96718677547955175890878481),(1465,1121528813870399654),(1467,1121528814205796553),(1468,129207784546474),(1469,9664061455),(1474,131951865233435),(1477,131956832125040),(1478,1504264404458881038),(1479,4295352335),(1480,98967590600734),(1483,9298244509318241714317),(1487,193521630584864),(1488,123159598211216),(1491,3948017612971300880415),(1492,1139543212648366256),(1493,224308023312483),(1498,1121528813870399702),(1501,1085496716369961130),(1504,13577348635934797389872),(1505,1085466478122246174),(1506,9298244509318174744777),(1511,9298275991627162722397),(1512,128656887865482),(1515,9298239962829606887517),(1517,127001244287006),(1518,136904432885932),(1521,10551929462364255281166),(1522,279805582075924179012030816273),(1523,126458468679770),(1529,1008927826593251472),(1533,225322920576877649162462814222),(1534,1035926881885814886),(1535,2951812344557387202574),(1536,138553901891708),(1538,123151745146895),(1539,11806425149670160719904),(1543,136355549724784),(1548,309519165923789298674753200160),(1551,1044962122311319761),(1552,1139543212648317100),(1553,1135026961186545691),(1555,1085481873164558512),(1557,16644882490),(1558,1022604971449958754996294475818),(1560,1121530463808970936),(1561,127008760971369),(1563,124808999395466),(1564,1085496717511073962),(1573,136349106462736),(1581,32340979549718945017880602),(1582,1121528814205984849),(1584,1135035757279698987),(1588,1053963273782313099),(1593,131956831314032),(1596,74961665925842512922607687),(1599,123159932780577),(1600,1504258905759604750),(1606,8892312527214696603738),(1610,14362239006),(1614,136354878668890),(1617,7489693363494260523022),(1620,1139534415481405600),(1622,119857236893723),(1623,282282671486287045049010356255),(1628,16644882496),(1630,138553901154425),(1632,36574175444396339576037408),(1635,1139531116342124698),(1639,94909827478717237681414170),(1640,11806713413031996907552),(1651,1080980472493310064),(1658,708172432674942803185632542751),(1661,264946673646399610962649014286),(1662,253967),(1664,128657893703713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f444c8a850609 0x128400a81dd1422 0x2f3c43240bd800a 0x2f414285ad016e) (w 0x22e01780050116 0x2de17d8a851131 0x4c421b85290441 0xde44f78436817b)) (q (w 0xcec38380bd0062 0xbc04584a10b5a 0x2da018c015000a 0x128400a803105f2) (w 0x2842017c02f000a 0x333a018c1dd0442 0xb04257866b0cba 0x8b2045c805022e))) (q (q (w 0x24411f856b117a 0x844328893107a 0xbc00285ad016f 0x137a017c7dd019a) (w 0x12dc048894718f2 0x3361df828f0042 0x1b0434483d1091d 0x268c1c582350182)) (q (w 0x8441e80910a8a 0xefc066889b0586 0x201443b84bb003e 0x248c0db40f790ca) (w 0x201408b82c108ea 0x142c08a86dc81f7 0x594351851d0466 0x251c05c84f10252)))) (q (q (q (w 0x24407d877908da 0x1f2c43b8021107a 0x127407b83eb111a 0xc1403b837681fb) (w 0x157c27787fb128e 0x143c1c2851d067e 0x1b0436e84930c7a 0x1de411982350182)) (q (w 0x185c07d89a30e4e 0xb0c010883d0122 0x201443b80fd1136 0x3dc1f5888d10ca) (w 0x140178283093a 0x13943bc40fd802a 0x24421380fb096e 0x1b543d780210a7a))) (q (q (w 0x2394049412f947a 0x25a441a833f007e 0x97c0dc87af0a1e 0xf442fb81850d92) (w 0x123c226875b087a 0x124c1c2838b0186 0x8e406086c10dba 0x3ec4d18779046a)) (q (w 0x20f430b80910e4e 0x4bc44d82c30042 0x20143e588770976 0x3f451e83eb111a) (w 0xa0c00a802f01ee 0xa0c05b800510ca 0x116457b40b7800a 0x250c0668807050a))))) (q (q (q (q (w 0x1fdc05b802f002a 0x1b02061c765000a 0x36421e848f00c6 0xde448c887909ea) (w 0x30c4a18425077e 0x18e3fb8015005e 0x84048823f0229 0xe3c24980c38d82)) (q (w 0x1fdc031880101ef 0x2842031c7f90f46 0x123c21e8949184e 0x229c1c282330d6a) (w 0x2444c885451202 0x1406682850042 0x3f600a802f077e 0xcfc35a8af51291))) (q (q (w 0x2440ab8a9d114e 0xc1c43c81130042 0xefc07e80d907f6 0x214a07ec02f002a) (w 0x251c3e98c690342 0x3644ff899082a7 0x54c21e87fb13fa 0xefc1bc80cd02cb)) (q (w 0x1407e802102d3 0x263207ec02f002a 0x45c0108c050a56 0x6ec1d941718ede) (w 0xc544fe84d701b2 0x1fec60281f709de 0x219c0b881530042 0xde407e885f019a)))) (q (q (q (w 0xbc00a8005077e 0x3f605b896f00c6 0x2ac23a843d13fd 0x15141c7809f0eea) (w 0x68419241798122 0x11b43e98c69033e 0xde40bc819f877e 0x54010896f077e)) (q (w 0x5940bc41a5800a 0x16c400f83bf06f2 0x5400281a50042 0x3f403180b7005e) (w 0x3640898878816f 0x8fc24688f3127a 0x21840108c0503ee 0x18c07e80b710be))) (q (q (w 0xe40178005002a 0x64c11587c28073 0xa14280876680c7 0x5401780cd02d2) (w 0x205c3f781f7101e 0xe43ea8b8f000a 0x2de01c881d12de 0x7442a283bf003d)) (q (w 0x5401780b70c92 0xe43ea8b8f101e 0xbe01c881d00fe 0x6243bc852b1411) (w 0x20f404886171896 0x1c6c44d82c30042 0x128454288bb0062 0xc62d688050676)))))) (q (q (q (q (q (w 0x226c12b851d1115 0xb0c15e8113029a 0x268c47986f1057e 0x8fc13b88c9022a) (w 0x8441e87790122 0x201401888930116 0x16b419d88770f96 0x1401780150976)) (q (w 0xcb421040318fba 0x1de405c8411038a 0x16c404880fb025e 0x11844a380f9003e) (w 0xc40178021000a 0x13241fd4039802a 0x31a442986f5186e 0x1de203fc3bf1292))) (q (q (w 0x16c4048841101f6 0xe7c03f801f0842 0xe45e283bd1176 0xc401780050042) (w 0xabc1484039802a 0x280416c80f1064e 0x26ec2f184070156 0xde463486b9033e)) (q (w 0x11841df84f51422 0x44c0c386ce80ff 0x12344798779167e 0x24411f883d01f6) (w 0x1fc00f8c0f0b62 0xc401780050042 0xa42045c039002a 0x96c1e1832704f6)))) (q (q (q (w 0x54c42980ab186e 0x25044a384f518d2 0x31205bc3bf06f2 0x2234257866b117a) (w 0x303c49a85b10586 0x22c05b801f1286 0xc401780050072 0x1fc05b4039802a)) (q (w 0xe440e896f00ff 0xbc00280150062 0x1fa40988bd08063 0xe6231849b0d9e) (w 0x1dea045c0d51009 0x57400681630072 0x2dc01c855a816f 0x5740178005002a))) (q (q (w 0x3a01cc031001a 0x178c16b81430086 0x1084098836d002e 0x74c36783a1060a) (w 0x340ae8ca913d2 0x3e30684630fa6 0xe141d08b7b1465 0x574289849b047e)) (q (w 0x3c054816d0042 0xe43068463128e 0x1400a802f0062 0xc4006801f03a2) (w 0xd7a007c92b000b 0xb745e085550422 0x1d4c26e82970536 0xa743ab874f0e7e))))) (q (q (q (q (w 0x44c21c8582802b 0xbe0028c2a802f 0xbc018c1271939 0x13d446d4039800a) (w 0x44c44d877908da 0x331c4bd4043822e 0x23642d783bf110e 0x331c3b740a98226)) (q (w 0x118406540b786d2 0xbc05480428173 0xe600780050072 0x21e4021c0f30039) (w 0x178c2bc8a2e8153 0x1cda062c52f1362 0xaec1f7844f0bb2 0x26c42f18b0d0b32))) (q (q (w 0x2bfa065c0210a5e 0x1ee441e808b098a 0x189c4df864d0196 0x221405880850c46) (w 0x22e46d802110aa 0x32e11f809105ed 0x22141c780211126 0x148c60340cd9126)) (q (w 0x229c39b866b06f6 0x221411f808517ca 0x33443280211126 0x226c46d808b10aa) (w 0xbc01c800f000a 0x43400588f08117 0xc140bd83631502 0x178c586859907de)))) (q (q (q (w 0x14bc0ce80c51362 0x32bc426400b8162 0x194a062c5af0f72 0x84062819d0016) (w 0x1d4c300872e8017 0x3c00540d590ba 0x198442e400b800a 0x148c00a8385071e)) (q (w 0x8fc60388cf149a 0x19ac01089890b5e 0x141431388a71302 0x314010401580ea) (w 0x1400a8005001e 0xe4017808b0016 0x2e002808b197a 0x22e2978b0d07dd))) (q (q (w 0x2c3404583850415 0x1ee413583248117 0x188c490808b094a 0x236c1df809102ae) (w 0x334432408b8042 0x5646d816b002a 0x8441e823f08e1 0xcfc0a483fa818b)) (q (w 0x11b40cf894901e6 0x188c4908a3b0ee2 0xc9412883bf02ae 0x3142d78cfd094a) (w 0x236c0458989002a 0x3c002802f1386 0x2522005c00b0072 0xfec3fd83071946))))))) (q (q (q (q (q (q (w 0x2a402187a513fa 0x58200ac3bf003a 0x7638d84990f8e 0x744328cfd03cd) (w 0x7605888550b9a 0x9841218245000d 0x19ac31a896b180e 0x8ec31188a71242)) (q (w 0x49c161872d115e 0x740b38892800f 0x215400582c3000a 0x12fa00ec00f100a) (w 0xadc5a1896b015e 0x229c490866b0c6a 0xe609382c30c46 0x14402801d0069))) (q (q (w 0x23f200ec00b0b9a 0x1812021cc2b024e 0x22e47e82c3031a 0x1c6c24c87c70971) (w 0x22e61580b10116 0x55c057c8a9180d 0x22c01080911312 0x740218c2b0586)) (q (w 0x236c002800f0016 0xe4042401d800a 0x21544d380210476 0x10e3dc82c310ee) (w 0x10c2d7891f1099 0x1401780310f72 0x76007801d0016 0x1bb423383510b45)))) (q (q (q (w 0x255c42e40318ef2 0xc405485af12f6 0x21e43f584f501e6 0x236c08983bf116a) (w 0x3c2e68005022e 0xc6005802f003a 0x9840ea8207008d 0x19ac35a82b512d6)) (q (w 0x8ec31188a71242 0x21dc161815500aa 0x4044a440438f96 0xfec3d287fb060e) (w 0x36443c8b5313fa 0x1292021c3bf0086 0xad4128832502d6 0x188c03a40479242))) (q (q (w 0xb0c0218865008e 0x5667e80148087 0x2d0c14e84070b39 0x5442e80470cda) (w 0x236c02182c30b5e 0x3c002802f0062 0x55a005c01d0016 0x30e4243400f93fe)) (q (w 0x4447f84cd0156 0x2c65c4011877e 0x1446d400b800a 0x1b82002c00b001a) (w 0x56356800b8a62 0x7bc0108b7b1345 0x8cc27d88eb0576 0x23ec5d48333074e))))) (q (q (q (q (w 0x1ce461186fc803b 0x2641ee402f90ce 0x25ac39187450102 0xc633a862b0c16) (w 0x1fdc08482c30961 0x1b02021c287117e 0x103401780430062 0xccc1d387ed0466)) (q (w 0x7c00e8015070a 0x7600284ed0b6a 0x23ec3f2859f0bb1 0xffc2ec40318a5e) (w 0x16d400f80150087 0x8ba00ec01d000a 0x6445bd8acd03d6 0x24cc2a6840d0042))) (q (q (w 0xdbc11981df0aca 0x1fb44de853b06d6 0x2dcc0dd86e105fe 0x25d41264075800a) (w 0x159a045c0451432 0x77c144824d0366 0x1d404583a70fda 0x2dcc2768bb5159e)) (q (w 0x1d6002801d0942 0x1142c08b4f1025 0xffc60f409989da 0x26627680990bb2) (w 0x261414289f10eed 0x2ae04882188153 0x1fd442782c318b5 0x30141618952818b)))) (q (q (q (w 0x2ac06282ef0fee 0xa04054814f0226 0x841448c310b0e 0x204c119851d021e) (w 0x28643568b970b02 0xc1c5b981bb008a 0x2b3c38884ed09a2 0x128403a8099176a)) (q (w 0x2ed40218005003a 0x1400e84a100ea 0x128c120821e803b 0x1f2409b40438012) (w 0x26f404581e5065a 0x13b447780451432 0x1f94199802a80eb 0xae2c980751742))) (q (q (w 0x19b44c282850e81 0xa4c13c839702a2 0x1d62cb810f0b96 0x210456680a90041) (w 0x2e5c08e819100ea 0x1ab428e8a190466 0xac0218aa105fe 0xaac2e5407589da)) (q (w 0x15ec148408b8b2e 0x30c401984970153 0x204c15681e903be 0xbc03a840d0116) (w 0x13b40228b1b1432 0x1d6002802b0086 0x1c8c3fa812b0ffd 0x1fb433a823312d6)))))) (q (q (q (q (q (w 0xbc45f83050d82 0xe145d083470c66 0x74021802b00ea 0x64409402b800a) (w 0x1400e80450b02 0xf2417e402f8056 0xbf203ac4ed0b96 0x2cac3bb408b8492)) (q (w 0x151a062c985050a 0x44c0248a3901d2 0x8430a80c5029e 0x187c4cc8961044e) (w 0x172c00f80750116 0xffc1f0841307ca 0xbc1c285d90b2a 0x13b400e80430056))) (q (q (w 0x7a00ec4bb000a 0x4b408a402b8b6a 0x216c2f1402f8ca2 0x174a03ac2bb082e) (w 0x7542ba8905087e 0x1d417082e3056a 0x229c490866b1586 0x21410285370c46)) (q (w 0x1d5c38f83870716 0x62c30c8801118e 0x24842ba86928117 0x2141a0862309d2) (w 0x31640088890e3e 0x14e31786df00a5 0x14d435a8af50bb9 0x339c0ab80c5114e)))) (q (q (q (w 0x62c1c780910c32 0x841ff85c509e6 0x14c0a640cd800a 0x19ac0f88299052a) (w 0x229c479807d1302 0x23741c4823f0c4e 0x211c08488610b3a 0x30143fb87b510b2)) (q (w 0x16ec01080cd00a7 0x14206801d0976 0x22c06240cd8056 0x2d2c15a408b8316) (w 0x1d4490803301d3 0xa9c29a862309ae 0x22c062808511c6 0x12ec30c880119ce))) (q (q (w 0xe3c0c58005169e 0x12ec2dd802100a6 0x10241ff80cd003a 0x14e0158005081a) (w 0x1d630c871f1441 0xa842568091005d 0x22fc3608075047e 0x2fec29a8a7c80eb)) (q (w 0x1b84024813b047e 0x211c0848861180a 0xac01080750fee 0x126002801d00a6) (w 0x14e1618cfd01c1 0x62c1c788951002 0x218416181668117 0x3163fb884710ce))))) (q (q (q (q (w 0x200422180c30921 0x1fe43d187f5100e 0x33667e85568187 0x212070c851112a) (w 0x232078c02109d6 0x23609183c50436 0xf8c5458323085d 0x1244010823f01ca)) (q (w 0x19ac33989551216 0x212442b82c3095e 0x30c07080f10f62 0x7402480c50116) (w 0x32bc00988888093 0x12ec05880210dc2 0x24b415383308117 0x18dc0e98a5f078e))) (q (q (w 0x7c24f843d11a2 0x49c2c980370116 0xde0c587cd071e 0x214657810310bd) (w 0x1ed442c884710c2 0xf1a045c4bb0fee 0xdc03a40c385aa 0xde2dd80210116)) (q (w 0x2254010871f0679 0x62c3e6838f00eb 0x7fc1ba80208117 0x12bc04382c7059e) (w 0x19d4328862b1316 0x190436086b50372 0x433d84910d16 0x16ec40388010886)))) (q (q (q (w 0x28e2000c4bb000a 0x223a043c12701b2 0x21c028817d019a 0x1440e681c680a3) (w 0x22fa000c00100ea 0xb0c25786731216 0x43fa885710a2 0x12401b80c50116)) (q (w 0x1ff2000c005003a 0x15c4107401d8b66 0xde4ac89bf0c4a 0x1b7c01b862316c9) (w 0x21a45d3843f01ce 0xe2c2a585b31492 0x33f409d4037870e 0xdc0938a490682))) (q (q (w 0x129c2e6819d003a 0x14c2d98886806f 0xbaa01bc037003a 0x10f44d88049894a) (w 0xbb400f8473093e 0x8cc08a40518b26 0x16fc29886c10ac2 0x1fe401089f90dc2)) (q (w 0x5d2029c3850f46 0x24e4335897306aa 0x188c45384c70622 0x51203ac9910e06) (w 0x2d4c5a883fb0052 0x35c03b83ab029e 0xd1420686e11602 0x494090807501b2)))))))) (q (q (q (q (q (q (q (w 0x27e41b2830b0226 0x1ffc19483410042 0xe4439180530e12 0x1ff43d187f9070a) (w 0xffc05888070886 0x172014c0510aee 0xf8c08a81570622 0x18ac3d187f913f2)) (q (w 0x255449c8a8f0042 0x1b0435a86b70cea 0x110c3fe80290922 0xa42014c051100e) (w 0x1724439825907ee 0x1b841e78b410fa2 0x14e29f81810396 0x2ac04284c30ddd))) (q (q (w 0x221c447802118c2 0xe140298b1e80bb 0x244510805387fe 0x49c2bb805d0042) (w 0x24419e405180a2 0xdc01480510042 0x2132014c0050002 0xa400080378b66)) (q (w 0x1761768be680a3 0x52a005c00b0ac1 0x3234480895304b2 0x14fc151800b0466) (w 0x2441c283910e52 0x1a6c64040758042 0x21e048802f12a6 0x8f400585d90e51)))) (q (q (q (w 0xffc03a80870466 0x215c1618849109a 0x15dc01087f500ba 0x10343a5407580ba) (w 0x21e42487b100de 0x26840df83c50899 0x19ac45388bd02ae 0x30436080871686)) (q (w 0x7dc4d18239046a 0x1ec442680210122 0x17442b82c31092 0x14403a884f0fea) (w 0x15dc01480050002 0x4014805100ba 0x15ac6394029800a 0x740108085114e))) (q (q (w 0x401b80290002 0x27e411f82f6806f 0x1f3401080519002 0x4c370405d8ffa) (w 0xcf42b588950027 0x840428091114e 0x2d460040758162 0x840de8b8a810f)) (q (w 0x127c21e80870b26 0x1402e8075003e 0x1d601b80290002 0x51c2638caf10fd) (w 0x189c3268697075a 0x17401080850122 0xdc014800100ea 0x21440658020806f))))) (q (q (q (q (w 0xa401b884d0316 0x16cc42e40298002 0x8cc2ec800a806f 0x219c161896b09a6) (w 0x19ac00f83ff05da 0x8419a88a70b6e 0x21743fb8005006e 0x1d601481090002)) (q (w 0x1c01c83350041 0x7c058801310ce 0x1d443085b30b6e 0x21743fb80050a0a) (w 0xa442388590002 0x7dc01c82d0800f 0x219c1618021066a 0x211c42c87f705da))) (q (q (w 0x16dc00f403990be 0x2174002803900eb 0x301411f8cfa8073 0xdc01c88610042) (w 0x1fdc423800710be 0x218a000c0010052 0x4a42a440078a5e 0xcfc183843d1676)) (q (w 0x1b044bc83e30922 0x1c8c1c281150d36 0xc447d8b4f0466 0x13b43d187f91752) (w 0x102438840298042 0x2161a586e08073 0x2462043c0390872 0x123c22c87650a72)))) (q (q (q (w 0x44c0ab88a70d6a 0x142768425010e 0x14014802b100e 0xa601089f912fa) (w 0xc1c25b83f509bd 0xe1437a408b959e 0xfd4055c5450866 0x1344045803909da)) (q (w 0x2ed405ac4ed0942 0x14250802113f2 0x1f8440940c58052 0x32e00c859312ba) (w 0x33627684b507bd 0x1c8c36083910925 0x1fe41198329022a 0x28744cc40d78f46))) (q (q (w 0x32c066894701ae 0x31400c802113f2 0xa600284ed0052 0x20043d187f901ed) (w 0x1342014c0010052 0x316250808b8116 0x18ac27f83850029 0x44c010809102ae)) (q (w 0x24405a40d7810e 0x401580d70042 0x8cc40140b5800a 0x93a06ccb6b01af) (w 0x14d439040e1965e 0xdda073c6e10b8a 0x12dc29a834b00f2 0xe142b984090dc2)))))) (q (q (q (q (q (w 0x8fc67340f1969e 0x44c158840913ea 0x19d4328862b02ae 0x3c42a284ff076e) (w 0x401080910052 0x1400080e7000a 0x1cc0c78b2281e3 0x1c1c07086e5017a)) (q (w 0x15cc1c7809f096e 0x1284536840d070a 0x1427984b7097a 0x16419b86d880e7) (w 0x10e45c2818f00be 0x28a4372834d017a 0x8438380e10542 0x1425b84bd14da))) (q (q (w 0x1cc2a280010782 0x24420684db09e6 0x3c425080010042 0x3a02cc005016a) (w 0x10f42368073970a 0xb5c0c7802681c3 0x12f403c85410bc6 0xe142b9838f118e)) (q (w 0x9c4a78544804f 0x1645a78409096e 0x24407884a114da 0x140008021081a) (w 0x1fec05d4027816a 0x2f5c09f4059887a 0x17240744079970a 0x44c0ab86231242)))) (q (q (q (w 0x1e405e8023041a 0xb0c279850500b2 0x132c67e84bb12b6 0x26ac52884388047) (w 0x8c38381a906a2 0xa140634023813e 0x16621e87fb1462 0x155443d802f0de1)) (q (w 0x2ee048823f1516 0x136c011838f0042 0xb7c27b4023800a 0x1b94010809100f2) (w 0x14141c78079813e 0x141403c409f8a72 0x13fa03cc0050a72 0x8fc05d84ad005e))) (q (q (w 0x1e40108091018f 0xa40028023013e 0x8e0008027016a 0x1ce21e87fb00e5) (w 0x1e65c28bd7001d 0x50204fc7070215 0x2f404f40db81b6 0x13cc250807300f2)) (q (w 0x8c0108091000a 0x3a600080b5004e 0x84074838f0175 0x3a6013802909b6) (w 0x8d44c888a70135 0x12c4d180db0472 0x225404f87570586 0x12ec3e1886f1452))))) (q (q (q (q (w 0xf8a025c0910942 0x12b4017869b083a 0x12c1c7823f0176 0x1284010840d0122) (w 0x14013802301d2 0xac05a80290002 0x9e0428ae68047 0x24435c8c5d0a89)) (q (w 0x12e1df80210dc2 0xefc16f81790041 0x33f42a94085800a 0x12c0428c690216) (w 0x1402b83bf06f2 0x1f141a5821e80af 0x2162518a6d1236 0x15e458b82a91861))) (q (q (w 0x2ac4a38a6b060a 0x32c0108091019a 0x32c319808509da 0x17c082409b810a) (w 0x10e411b83530522 0xd9c15481d302de 0x107c1e3824f0b1e 0x251c31b84bd037a)) (q (w 0x1f84042817f096e 0x27e00280210b26 0x23bc21e85ef01c1 0x27c17c84f3154a) (w 0x2142c980210122 0x164039409f800a 0x1ce098852880b3 0x294050803f0126)))) (q (q (q (w 0xe140698757030a 0x1dc06086c10926 0x268c3998233046a 0x28a403c82c30c2e) (w 0x84048886f112a 0x24e1c780c680f3 0x1644a3830500f2 0x21400f80210122)) (q (w 0x15c002809b013e 0x16600080290046 0x8d406086c1091d 0x225451482c31346) (w 0x230a03cc09110de 0x24403c838f026a 0x2fc49188a080f3 0x1b7433581f905c2))) (q (q (w 0x8d40dc80c1185a 0xf444d186c90472 0x2254514842f0586 0x2443e1886f1112) (w 0x2440498079087a 0x27c02c831f0042 0x12ec00280850136 0xa40118057003e)) (q (w 0x85440d40238002 0xa651789af1842 0x16cc007c97b001d 0x112a02bc43d08da) (w 0x16615d89670426 0xa9c07981c30521 0x2f412e8bfd0d8e 0x11d203cc57f0746))))))) (q (q (q (q (q (q (w 0x1e43b8897b141a 0x24402c86170e5e 0xa452481f70b66 0x15c2048021094e) (w 0x84048801d07ae 0x1dc202bc8b1000a 0x55a02cc00f08b2 0xd9c13a4079941a)) (q (w 0x44c18287fb0872 0x268c397823300f2 0x7dc16180590c2e 0x1bac2d98a49110e) (w 0x129c20483ff060a 0x7400280210122 0x76000802300ae 0x15e434844d110d))) (q (q (w 0x76011801d1161 0x3e21e846d001d 0x28c4091835b0691 0x55c4738b8d0d22) (w 0x22f44aa80e50d82 0x8fc2b5802f114e 0x21a43dd80210122 0x17421285b318e6)) (q (w 0x760008023003a 0x17609a8a1f02b1 0x21e44ec80f301e9 0xd9c44f4079877e) (w 0x123c21e89491422 0x44c0ab88a70d6a 0x2c25288d700f2 0xe141c887230652)))) (q (q (q (w 0x21cc2a985451002 0x1ff403a83bf04ce 0x334402940938122 0x3182029c3850016) (w 0x94415a82b90586 0x7ec02984a506e2 0xcfc1c14053877e 0xfec23583071292)) (q (w 0x4c4106809f8dc2 0x1a5c335805302f2 0x188c31388a71242 0x151403c811302ae) (w 0x2441df82670aa6 0xa9c47740538126 0x5dc16a84f90c96 0x17842528947088e))) (q (q (w 0x3e2c981b1001e 0x158c29f824b17f9 0x119c3fd84f90143 0x15a052c3850b6e) (w 0x7c40ea82b50fb2 0x15448089210d6a 0xfc431188a702b6 0xcfc0898a9d02ae)) (q (w 0x21cc0528433086e 0xe4439787bb10d2 0xb0c2db809100ba 0x2ddc3df856280ab) (w 0x29621e87fb09f2 0x2ddc05085111235 0x10e41a5830509f2 0x38c1f940a1814a))))) (q (q (q (q (w 0x1b0402b83c5061e 0x268c11a80c10d4a 0x44c050887f03ee 0x1cbc1c287bb10d2) (w 0x16dc048805d0722 0x8e43ec40a18586 0xb8c170805703e2 0x19ac35a82b5056e)) (q (w 0x55c31188a71242 0x1541d583bb0142 0x3c60082c300b2 0x21a43dd838f1716) (w 0x24c04885b700ba 0x140108053003e 0x3e000801d0046 0x65c01384f7034d))) (q (q (w 0x8cc395806d08da 0x2ea4018852f0a72 0x301406284ed0052 0x7600284ed0042) (w 0x2eec2ac8bdd0595 0xd444d584a9002a 0x14e401387b700ca 0x5601c84ed010e)) (q (w 0x217c0fb80d71345 0xb0c0108c05002a 0x14000801d10ce 0x1eda00ac00f0fee) (w 0x1dbc05c83c109ee 0x760898117016e 0x1b8437183591139 0xa5414c85f7029a)))) (q (q (q (w 0x74479807d03e2 0x12ec3da85bb0a72 0x8fc01786f10b9a 0x39c282802110b2) (w 0x47c06e8526803b 0xa5414c82bf0246 0x1b344d188f3091a 0x1d3400e885f03ee)) (q (w 0x842068c05047e 0x7643088590f6a 0x44c3b782f310bd 0x8fc0ab847511ce) (w 0x229c45e8021180a 0x219c16184af0cd6 0x1400a8861003a 0xac00787f70002))) (q (q (w 0x251a00ac00f006e 0x28640f685d90ff6 0x268c30b82330e56 0xb0c0b88c0503ee) (w 0x217c06588670042 0x10f44a4401d810a 0x6e450b89cb067e 0x19b4345898b1272)) (q (w 0xb0c257867b0cd6 0x16ec1f581fb10ce 0x21442f84bb0fee 0xaec27989128047) (w 0x7dc17389a311de 0x164c0108c05047e 0x288a014c08510be 0xe241cc83b504ca)))))) (q (q (q (q (q (w 0x8201bc3d3071a 0x272c2e880370d7e 0x19c432e89391302 0xb0c257866b0cda) (w 0x7c01488670332 0x217c00e88610046 0x1fdc21285bb010a 0x7ec03a401d90b2)) (q (w 0x8cc005885e8047 0x19ac15b896b03ee 0x188c45385d91242 0x1e4089815709a6) (w 0xb0c602826707fe 0x2174010802310ce 0x140008015003a 0x217403a800f0fee))) (q (q (w 0x140008015003a 0x116c603400b801e 0xb0c0108c0500f2 0x1fdc13381fb10ce) (w 0x2c03a8861003a 0x3c00a801d10ba 0x262000c001000a 0x2e27680310942)) (q (w 0x2eaa007c58b0dc1 0x232438d4015814e 0x8e006801e803b 0x4e00981fb0161) (w 0xa63f780010f05 0xa2003c343000d 0x110c2b4403182be 0x14e17d8172806f)))) (q (q (q (w 0x218a02ac19500c5 0x19cc28e890b0d96 0x195a02bcc070bf2 0x1f7c474843d0a3a) (w 0xdfa02bc0570576 0x32404183930a0e 0x15c3cb405985ea 0x1ce202bc7850f1a)) (q (w 0xbb2031c88f00b2 0x66c5b9406583f6 0xbfc029406d8342 0x56446e854680a7) (w 0x20e23a873a80fb 0x30a049c0051189 0x24a420d87e10356 0x26615485930672))) (q (q (w 0x1ea425489f50dc1 0xf0400780e70a72 0x16cc40a87430076 0x2882007c0050a8a) (w 0x3e407800f0b06 0x1340c7802d0e49 0x16c17c85eb019e 0x146437084a900c2)) (q (w 0xd44206803b0a2a 0x2b43b3402d8352 0xb45108113022e 0x16cc3a188150782) (w 0x207c2ab880d0a8a 0x19245c78005001e 0x840188785101e 0xb627b86b2801f))))) (q (q (q (q (w 0xb62026c46d004e 0x178c35989df00e2 0x17e421e851d004e 0x1d7c0c782c11222) (w 0xe5403d8b7b009a 0x32540738539169e 0x1e341c785b30f26 0x1360008031047e)) (q (w 0x1b042f18675020d 0x1b845cf853508f6 0x16c220875e80b7 0x22f44aa804d0f16) (w 0x8fc64a856b081a 0x1e341c78cc10f36 0x3c00080310f2e 0xb43af404d8042))) (q (q (w 0x28c421e8459004e 0x1e2c26d890b0a72 0x243c54587930ce6 0x1e742d98c9512d6) (w 0x8fc660879b009a 0x43cb878d071e 0x3e0108031001e 0x2034016c3bf0aa5)) (q (w 0x7c009881f0aae 0x19245c7800500ba 0x1fbc40c8785101e 0x25aa009c00f0042) (w 0x24c02b879d09ce 0x1e5c3c686ff047e 0x3c00980010f06 0x17c23f400f8042)))) (q (q (q (w 0x5c21c88f30db2 0x1ea405e834d031e 0x20642a983c10a4a 0xc1425b880f171e) (w 0x1e14002800f00a6 0x2b3c2068a6d0e0e 0x843a185b3102a 0x3c2508785000a)) (q (w 0x160c3ac880c8027 0x147c01287bc809b 0x16cc0268013103e 0x19240108b8f00ba) (w 0x20643c2880f102e 0xa82009c00f0f4e 0x6ec1c784a11866 0x1e4c2b588bd0cbe))) (q (q (w 0x1e5401081f70b66 0x4c00087970f1a 0x7a009c00f0052 0x2e3c02e804d005a) (w 0x206440788170c92 0x84009800f0002 0x1e7402b879a804b 0x1e541c78c191982)) (q (w 0x1e0c3c287970f1a 0x3c0098021004a 0x205c040804c801f 0x22c2009c7850e4a) (w 0x3c4958025880a 0xb6202801e8053 0x14e40a804d8b6e 0xe4c02840578126))))))))) (q (q (q (q (q (q (q (w 0x8440087fd0e46 0xaec2db856e80a3 0x7ec3ef8419003e 0x16e04986d108c6) (w 0x14b433583f113d5 0x1762db82c312d6 0x1742a7805b110d 0x2e2c2db872f0726)) (q (w 0x2dec0288405003e 0x15c04986d10dee 0x14600780210052 0x3c049804d0ff9) (w 0xb04057883a809b 0x101400f876b0b6e 0x11c311405d8126 0x1dd45c58b8508ea))) (q (q (w 0x84007871f082e 0xa602680510052 0x101402e804f08c9 0x8402b80930052) (w 0x1e240268051001e 0x1e12014c00f0126 0x3a023c7ef0272 0x3a028c09300a6)) (q (w 0x37c2404025804a 0x16dc11f80d50582 0x7c5c580350ed6 0x122404a84050da2) (w 0x1440268021001e 0x113a029c0290126 0x11dc39785e10576 0xd42db81270b26)))) (q (q (q (w 0xd6049801f17ce 0x15e0498405001d 0x14c02b803508c9 0x840078025009a) (w 0x1e2402880930052 0x68a012c00f0126 0xdec214875f0582 0x1c72014c77d07d2)) (q (w 0x1e2c0148b7b0146 0x1e0403f823f17b6 0x1e5c3c187850b5a 0x12ec007879b128a) (w 0xa60108005004a 0x7dc4538cf50f29 0x8fc60388f70cd6 0xa42da802c806b))) (q (q (w 0x1014014402d801e 0x2140f1404d801e 0x149437d876680a3 0x14e3f787850e8e) (w 0x15e2d080910105 0x17615d87df0509 0x23dc61680b30029 0x22404781f70d0a)) (q (w 0x15402b82630f2a 0x229c45e865d0982 0x14c11f8c070cd6 0x13c20a88bb00ba) (w 0x13400f84bb0da2 0x94014802100a2 0x1c0200ac02d001e 0x23345ff811311f2))))) (q (q (q (q (w 0x149440b83930db2 0x12243f787850e4a 0x2dec37b8425001e 0x1bc43268058809f) (w 0x1ffc01786270d36 0x2dec3fc84c10e46 0xbc34d813c80a7 0x2f8c2d0874f0e32)) (q (w 0xaec3ef8062805f 0x1a5c33584af12d6 0x189c45389810c9a 0xbe5bd8053005e) (w 0x233c56183090735 0xe043f185551346 0x7dc34c866b0dce 0x1e5432788bd0726))) (q (q (w 0x1df439e82630e3a 0x106445d802f0f06 0x1bdc5bd804f082a 0x7c2dd84bb002a) (w 0x840168051009a 0x5600780250052 0x2e3c40681cf102d 0x172027c7ef0f0a)) (q (w 0xd202ac285090a 0x19ac45384c1195a 0x106420a8055180e 0x13c026801f0da2) (w 0x3c0148051002a 0x8401284bb005a 0x14c255807c806b 0x1e52029cb7b047e)))) (q (q (q (w 0x1e0c3c5871d0146 0x1214068405596f6 0x106402a802f00a6 0x8fc01a8b7b082a) (w 0x7c0288015009e 0x3c010802d009a 0x5601480250976 0x1b4400184170d09)) (q (w 0x1aa456182350472 0x1934335848d0766 0x229c51488891242 0xb4c02886230c4e) (w 0x7c3ab85b501be 0x12ec00784050832 0x20644378029004a 0x8438f87971002))) (q (q (w 0x344a24003802a 0x560028003001f 0x8c012c5b709f9 0x1b442c240298006) (w 0xc00a8029005b 0x60c20c828a8053 0xd60018015005f 0xc026c5b50045)) (q (w 0xf6c100806680a3 0x2de453682710b72 0x57404284a30012 0x135c26d81d88013) (w 0x1944373865f0376 0x7dc28686dd1316 0x14e001815f1a02 0x31fc08d80730369)))))) (q (q (q (q (q (w 0x14c48b8041093a 0x57c476800d0636 0x1060018d010a1a 0x44c37885fd0571) (w 0x191411980cf0aa2 0x2db426d8735013a 0x57c006815d14d6 0x94401f88ed00ee)) (q (w 0x18e415480eb0522 0x132402940558392 0x1274054863d0b96 0x147c31c82a902be) (w 0xc28685131a02 0x1542e2848a80a7 0x724075805314d6 0x34040fb851f0082))) (q (q (w 0x104c18280770012 0x14404c850d0836 0x18e4476815f0042 0x542898029001a) (w 0xd401680350006 0x1c52001c003002a 0xefc0a94009800a 0x251457b843d0dae)) (q (w 0x1e0c3cd879d0586 0x36002878d0f0a 0x2c40e984e51721 0x1bfc0068945033e) (w 0x24c01e84110012 0x25ba004c003000a 0x4445e185db0966 0xc00480eb007e)))) (q (q (q (w 0x76a004c0050f36 0x2e442c08129070a 0x2c418081d309ca 0x1e04006c00d033e) (w 0x743c6879b0b5a 0x140018093128a 0x78419680fe802b 0x54014c3790392)) (q (w 0x240498945003a 0x2512004c0050006 0xc2d68781001a 0x6243c680930f36) (w 0x251401480050012 0x240c281890126 0xbe42254009800a 0xaec16184b30f3a))) (q (q (w 0x2f6c20081f70c2e 0xc2d8801f0b5a 0x8404987830f36 0x14004871d0f0a) (w 0x19ac45e8478801b 0x34214898f0f02 0x2438e802116f6 0x2600287850f36)) (q (w 0x3608988791959 0xa5c24785f70891 0x242c3358a3f05c2 0x198c32e82350472) (w 0x1e3400682b711ee 0x7dc30b871d07d2 0x16b44a28bdb01de 0xb043c7877d0f36))))) (q (q (q (q (w 0x143c187850ebe 0x1fc21e8590801b 0xadc0898cad09ea 0x19744858bdb03ee) (w 0x19cc2d689450f02 0x34214877f0cd6 0x1d7c16080210126 0x1e143c1879b0012)) (q (w 0x16002800f000a 0x20542db840d003d 0x2600284190002 0xefc098882d013d) (w 0x26340088816801b 0x1a5c00687670266 0x55c31186271242 0x2e3c3f780790226))) (q (q (w 0x16cc032881f04ce 0x840008003102a 0x110c3f3400d800a 0x34023880d114e) (w 0xc2d98065103e 0x840008815101e 0x440a8075000a 0x342028004801b)) (q (w 0x300200ac8b1001f 0x1b4402d872f16e2 0x19ac3fe8015000a 0x20543a982d3114e) (w 0x24010800d0b6e 0x148200ec00f003e 0x7bc0fb887f1872 0x743b5805d0df6)))) (q (q (q (w 0x54001800508be 0x342db87530ffa 0x24007801f0042 0x15dc00380488013) (w 0x3400780150012 0x1cf2003c0050006 0x11ac3d24009881a 0x3cc37088791506)) (q (w 0xc03280110d66 0x361df8267000a 0x19ac11a8239012d 0x198c32e8a971216) (w 0x94403c82b30226 0x12943ca832503ee 0x243c7877d001a 0x1e7416182670042))) (q (q (w 0x1e4c3c685b300ca 0x1e143c180050006 0x8d44f8400d800e 0x147413a400f8586) (w 0x25ac2ea871d0466 0x1adc33a893916e2 0xa64007806f0d82 0xb0c3c7877d00d2)) (q (w 0x1e74006878b0e92 0x1e342d9806507fe 0x243c987850f06 0xc00280070042) (w 0x1c2a78005080a 0x23ac00b85e6800f 0x10243708b4717e6 0x13b447d8ba90466))))))) (q (q (q (q (w 0x4a004c0030016 0x1d0c00484a10116 0x13b400587250722 0x845c7880f0006) (w 0x253a004c005000e 0x21c2a2806d0952 0xe142ab880d004e 0x13b401d85390d5a)) (q (w 0xc3a18039103e 0x55c046844c8017 0x8c432785fb1216 0x12842928b730376) (w 0x1d0c20687470016 0x203c5c78009103e 0xc400187a71022 0x400280070042))) (q (q (w 0xc021804e8013 0x12c04d400b8976 0x84000880f0016 0x1c00280030012) (w 0xac00284050003 0x15ec01982908013 0x204c61881df03d2 0x101456c801905fa)) (q (w 0x24207811910da 0x1c00284ed0002 0x6c1f340018006 0x13dc03640098006) (w 0x2e2768539004e 0x7dc5b981bb01b1 0x1e7416187950942 0x1b5c005875e801b)))) (q (q (q (w 0x1e743c6856908b2 0x32540068039080a 0x1c00180210012 0x43c28783000a) (w 0x1142a688708013 0xdc3c5400b87ce 0x17643c683e1128e 0x1c745e18a19074a)) (q (w 0x2c3ce82c30c2e 0x1bfc00c802103ee 0x1e0c3c2800917b6 0x1400180070002) (w 0x204a003c04d0003 0x9400c80ed007a 0x1c306806b0c72 0x40ae8023005e))) (w 0x3000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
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
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4061 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1059,(R u108 Z2253 108),Z3351⟩,⟨⟨(R u39 Z309 39),Z4154,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1334 82),Z2378,Z3641⟩,⟨(R Z590 u44 44),(R u98 Z1740 98),Z2697,Z3857⟩,⟨Z796,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125),(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4081,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R u108 Z2273 108),Z3460⟩,⟨Z403,(R u91 Z1423 91),Z2512,Z3706⟩,⟨Z631,(R u34 Z1800 34),Z2757,(R Z3900 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2055,Z3004,(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,Z1192,Z2331,Z3519⟩,⟨(R u65 Z449 65),Z1503,(R u59 Z2603 59),Z3764⟩,⟨Z700,(R u39 Z1866 39),Z2799,Z3921⟩,⟨(R Z941 u27 27),Z2103,(R u59 Z3080 59),Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1290 18),Z2358,Z3594⟩,⟨Z525,(R (R Z1629 u31 31) u64 64),Z2654,Z3814⟩,⟨Z779,(R u34 Z1924 34),(R (R Z2909 u119 119) u128 128),Z3941⟩,⟨(R u82 Z999 82),(R u108 (R u98 Z2154 98) 108),(R (R Z3226 u125 125) u128 128),(R Z4027 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4065 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R u108 Z2257 108),Z3397⟩,⟨⟨(R u39 Z316 39),Z4158,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u95 (R u91 Z1372 91) 95),Z2435,Z3652⟩,⟨(R u108 Z606 108),(R u39 Z1751 39),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨Z818,(R u39 Z2014 39),Z2966,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R (R Z2297 u47 47) u61 61),Z3465⟩,⟨(R u1 Z411 1),(R u91 Z1430 91),(R Z2539 u97 97),Z3735⟩,⟨Z637,(R Z1824 u44 44),Z2776,Z3908⟩,⟨(R u82 Z902 82),(R Z2060 u103 103),Z3016,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4125,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1224,Z2336,Z3536⟩,⟨Z460,Z1510,Z2623,Z3773⟩,⟨Z719,Z1877,Z2805,Z3929⟩,⟨(R u91 Z963 91),(R Z2114 u97 97),(R u108 Z3117 108),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4141,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1302 18),Z2363,Z3613⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z2670,Z3827⟩,⟨Z783,(R u98 Z1938 98),(R u59 Z2914 59),Z3947⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3317,(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4071 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),(R u108 Z2262 108),Z3427⟩,⟨⟨(R u39 Z320 39),Z4162,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R u91 Z1391 91) u123 123),(R (R Z2459 u47 47) u64 64),Z3670⟩,⟨Z612,(R u39 Z1765 39),Z2732,Z3877⟩,⟨(R (R Z828 u79 79) u96 96),(R u39 Z2020 39),Z2989,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),Z2307,Z3491⟩,⟨(R u1 Z421 1),Z1455,(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨Z653,(R u98 Z1829 98),Z2782,Z3913⟩,⟨(R u82 Z909 82),Z2077,(R u63 (R u59 Z3024 59) 63),Z3997⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,Z2341,Z3543⟩,⟨Z486,Z1516,(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨Z723,Z1898,(R (R Z2881 u55 55) u64 64),Z3933⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨Z276,Z4146,Z276,Z276⟩,(R u18 Z1308 18),Z2368,Z3617⟩,⟨(R u91 Z554 91),(R u34 Z1715 34),Z2680,Z3832⟩,⟨Z787,(R u98 Z1948 98),(R u59 Z2926 59),Z3955⟩,⟨Z1025,(R u59 Z2190 59),Z3323,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4075 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1108 82),(R u108 Z2268 108),Z3446⟩,⟨⟨Z378,Z4166,Z378,Z378⟩,Z1411,(R u108 Z2479 108),Z3686⟩,⟨Z622,Z1792,(R (R Z2750 u119 119) u125 125),Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,Z2997,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z150,Z4117,Z150,Z150⟩,Z1187,(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3760⟩,⟨(R (R Z670 u79 79) u93 93),(R u108 (R u98 Z1839 98) 108),Z2789,Z3917⟩,⟨(R u82 (R Z916 u66 66) 82),Z2093,(R u59 (R Z3042 u27 27) 59),Z4004⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4133,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u91 Z1265 91),Z2345,Z3561⟩,⟨Z512,(R (R Z1547 u93 93) u96 96),(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨(R (R Z749 u31 31) u47 47),Z1905,Z2901,Z3937⟩,⟨(R u18 Z983 18),(R u108 (R u98 Z2145 98) 108),Z3222,(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z289,Z4150,Z289,Z289⟩,(R u82 Z1328 82),Z2374,Z3632⟩,⟨Z573,(R u98 Z1735 98),Z2690,Z3852⟩,⟨Z792,(R u39 Z1959 39),Z2946,Z3959⟩,⟨Z1043,(R u108 Z2205 108),Z3335,(R Z4057 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4062 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1070 u87 87) u93 93),(R u108 Z2254 108),Z3372⟩,⟨⟨(R u39 Z310 39),Z4155,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1337,Z2379,Z3642⟩,⟨(R Z591 u44 44),(R u98 Z1742 98),Z2699,Z3860⟩,⟨Z797,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),(R u108 Z2275 108),Z3462⟩,⟨Z404,(R u91 Z1424 91),Z2525,Z3719⟩,⟨Z632,(R u34 Z1802 34),Z2762,(R Z3902 u93 93)⟩,⟨(R u18 Z891 18),Z2056,Z3010,(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,Z1197,Z2332,Z3521⟩,⟨(R u65 Z450 65),Z1504,(R u59 Z2608 59),Z3765⟩,⟨Z703,(R u39 Z1867 39),Z2801,(R Z3922 u87 87)⟩,⟨(R u91 Z951 91),Z2106,(R (R Z3097 u44 44) u64 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1293 18),Z2359,Z3595⟩,⟨Z530,(R (R Z1630 u31 31) u64 64),Z2664,Z3817⟩,⟨Z780,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),(R Z3943 u87 87)⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z2157 98) 108),(R (R Z3227 u125 125) u128 128),(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4068 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),(R u108 Z2258 108),Z3399⟩,⟨⟨Z317,Z4159,Z317,Z317⟩,(R u95 (R u91 Z1378 91) 95),Z2450,Z3654⟩,⟨(R u108 Z607 108),(R u39 Z1752 39),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨Z821,(R u39 Z2016 39),Z2972,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2299 u47 47) u61 61),Z3467⟩,⟨(R u1 Z415 1),Z1436,(R u34 (R u18 Z2551 18) 34),Z3738⟩,⟨Z638,(R u98 Z1826 98),Z2778,Z3909⟩,⟨(R u82 Z903 82),Z2064,Z3017,Z3991⟩⟩,⟨⟨⟨Z194,Z4126,Z194,Z194⟩,Z1227,Z2337,Z3538⟩,⟨Z471,Z1512,Z2624,Z3774⟩,⟨Z720,Z1886,Z2859,Z3930⟩,⟨(R Z966 u87 87),(R Z2115 u97 97),(R (R Z3119 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4142,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1303 18),Z2364,Z3614⟩,⟨(R u91 Z546 91),(R u34 (R u1 Z1668 1) 34),Z2671,Z3829⟩,⟨Z784,(R u98 Z1942 98),(R u59 Z2915 59),Z3950⟩,⟨(R u82 Z1012 82),Z2170,Z3318,(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4072 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1095 18),(R u108 Z2265 108),Z3432⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4163,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1394,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3680⟩,⟨Z618,Z1770,Z2736,Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2021 39),Z2992,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R (R Z665 u79 79) u93 93),(R u108 (R u98 Z1836 98) 108),Z2783,Z3914⟩,⟨(R u82 Z910 82),Z2083,(R u63 (R u59 Z3029 59) 63),Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,Z2342,Z3553⟩,⟨Z497,Z1525,(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨Z726,(R (R Z1900 u97 97) u103 103),(R (R Z2883 u55 55) u64 64),Z3934⟩,⟨(R u18 Z974 18),(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z277,Z4147,Z277,Z277⟩,(R u82 Z1319 82),Z2369,Z3618⟩,⟨(R u91 Z558 91),(R u34 Z1716 34),Z2681,Z3847⟩,⟨Z789,(R u98 Z1949 98),(R u59 Z2927 59),Z3956⟩,⟨Z1032,(R (R Z2192 u44 44) u47 47),Z3325,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4076 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1109 82),(R u108 Z2269 108),Z3451⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,Z1412,(R (R Z2485 u111 111) u128 128),Z3688⟩,⟨Z624,(R (R Z1794 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,Z2998,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,Z1189,(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R u65 Z443 65),Z1500,Z2594,Z3761⟩,⟨Z692,(R u108 (R u98 Z1840 98) 108),Z2793,Z3918⟩,⟨Z917,Z2096,Z3071,Z4005⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4134,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1277 91),Z2351,Z3582⟩,⟨Z513,(R (R Z1548 u93 93) u96 96),Z2647,Z3808⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128),Z3938⟩,⟨(R u18 Z984 18),(R u98 Z2148 98),Z3223,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z300,Z4151,Z300,Z300⟩,(R u82 Z1329 82),Z2375,Z3633⟩,⟨Z579,(R u98 Z1736 98),Z2691,Z3854⟩,⟨Z793,(R u39 Z1962 39),Z2947,Z3960⟩,⟨Z1044,(R (R Z2222 u111 111) u123 123),Z3337,(R Z4058 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4063 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,(R u108 Z2255 108),Z3378⟩,⟨⟨Z314,Z4156,Z314,Z314⟩,(R u95 (R u91 Z1368 91) 95),Z2380,Z3644⟩,⟨(R u108 Z598 108),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3861⟩,⟨Z814,Z2011,(R (R Z2964 u123 123) u125 125),(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),Z2276,Z3463⟩,⟨Z405,(R u91 Z1428 91),(R Z2537 u97 97),Z3724⟩,⟨Z633,(R u34 Z1803 34),Z2767,(R Z3903 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3013,(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,Z1200,Z2333,Z3524⟩,⟨(R u65 Z452 65),Z1506,(R u59 Z2609 59),Z3767⟩,⟨Z711,(R u39 Z1868 39),Z2802,(R Z3924 u93 93)⟩,⟨(R u91 Z952 91),Z2109,(R u108 Z3111 108),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),Z2361,Z3596⟩,⟨(R Z536 u27 27),(R (R Z1631 u31 31) u64 64),Z2665,Z3823⟩,⟨Z781,(R u98 Z1936 98),(R Z2911 u128 128),(R Z3945 u93 93)⟩,⟨(R u82 Z1007 82),(R u108 (R u98 Z2158 98) 108),(R Z3228 u125 125),(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4069 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),(R u108 Z2259 108),Z3417⟩,⟨⟨(R u39 Z318 39),Z4160,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u91 Z1381 91),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3661⟩,⟨(R u108 Z610 108),(R u39 Z1753 39),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R (R Z824 u79 79) u96 96),(R u39 Z2017 39),Z2977,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3488⟩,⟨(R u1 Z417 1),Z1440,(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨Z643,(R u108 (R u98 Z1827 98) 108),Z2779,Z3911⟩,⟨(R u82 Z906 82),Z2065,(R u63 (R u59 Z3019 59) 63),Z3995⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4127,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1229 u87 87) u96 96),Z2338,Z3540⟩,⟨Z472,Z1513,Z2630,Z3793⟩,⟨Z721,Z1887,Z2871,Z3931⟩,⟨Z970,Z2117,Z3177,Z4014⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4144,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1305 18),Z2365,Z3615⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),Z2678,Z3830⟩,⟨Z785,(R u98 Z1943 98),(R u59 Z2916 59),Z3951⟩,⟨Z1021,(R u59 Z2184 59),Z3319,(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4073 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),(R u108 Z2266 108),Z3439⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,Z1406,(R u108 Z2472 108),Z3682⟩,⟨Z620,Z1780,(R (R Z2747 u119 119) u125 125),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,Z2994,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,(R Z2324 u111 111),Z3495⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3758⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1837 98),Z2787,Z3915⟩,⟨(R u82 Z912 82),Z2088,(R u63 (R u59 Z3030 59) 63),Z3999⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1254,Z2343,Z3555⟩,⟨Z498,Z1545,(R Z2644 u123 123),Z3801⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1901 u97 97) u103 103),(R (R Z2884 u55 55) u64 64),Z3935⟩,⟨(R u18 Z981 18),(R u34 Z2135 34),(R (R Z3201 u61 61) u64 64),(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨Z287,Z4148,Z287,Z287⟩,(R u82 Z1323 82),Z2370,Z3619⟩,⟨(R Z560 u79 79),(R u34 Z1720 34),Z2682,Z3848⟩,⟨Z790,(R u98 Z1950 98),(R u59 Z2928 59),Z3957⟩,⟨Z1037,(R u108 Z2198 108),Z3327,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4077 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),(R u108 Z2270 108),Z3452⟩,⟨Z401,Z1413,Z2488,Z3697⟩,⟨Z628,(R (R Z1795 u97 97) u103 103),Z2753,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,Z3001,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4119,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1190,Z2329,Z3505⟩,⟨(R u65 Z446 65),Z1501,(R u59 Z2596 59),Z3762⟩,⟨Z694,(R u98 Z1841 98),Z2794,(R Z3919 u79 79)⟩,⟨Z924,Z2100,(R u59 Z3073 59),Z4006⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4135,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1286 u93 93),Z2356,Z3589⟩,⟨Z517,Z1617,Z2652,Z3809⟩,⟨Z777,(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z3939⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4152,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1331 82),Z2376,Z3635⟩,⟨(R Z587 u44 44),(R u98 Z1737 98),Z2692,Z3855⟩,⟨Z794,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2948,(R Z3961 u79 79)⟩,⟨Z1046,(R u108 Z2250 108),Z3339,(R Z4059 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1077 18),(R u108 Z2256 108),Z3395⟩,⟨⟨(R u39 Z315 39),Z4157,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u91 Z1369 91),Z2381,Z3651⟩,⟨(R u108 Z600 108),Z1746,Z2710,Z3866⟩,⟨Z816,(R u39 Z2013 39),Z2965,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4091,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2294,Z3464⟩,⟨Z406,(R u91 Z1429 91),(R Z2538 u97 97),Z3733⟩,⟨Z634,(R u34 Z1811 34),Z2768,Z3907⟩,⟨(R u82 Z901 82),(R Z2059 u103 103),Z3015,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,Z1202,Z2335,Z3525⟩,⟨Z455,Z1507,(R u59 Z2614 59),Z3771⟩,⟨Z718,Z1872,Z2804,(R Z3925 u96 96)⟩,⟨Z953,(R Z2112 u97 97),(R u108 Z3113 108),Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2362,Z3602⟩,⟨(R u91 Z541 91),(R u34 (R u1 Z1663 1) 34),Z2666,Z3826⟩,⟨Z782,(R u98 Z1937 98),Z2912,(R Z3946 u96 96)⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),(R Z3229 u128 128),(R Z4030 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4070 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),(R u108 Z2261 108),Z3424⟩,⟨⟨(R u39 Z319 39),Z4161,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u95 (R u91 Z1384 91) 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3668⟩,⟨(R u108 Z611 108),(R u39 Z1764 39),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R (R Z826 u79 79) u96 96),(R u39 Z2019 39),Z2978,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3489⟩,⟨(R u1 Z420 1),(R Z1446 u96 96),(R u34 (R u18 Z2560 18) 34),Z3741⟩,⟨Z651,(R u98 Z1828 98),Z2781,Z3912⟩,⟨(R u82 Z907 82),Z2070,(R u63 (R u59 Z3023 59) 63),Z3996⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1230 u87 87) u96 96),Z2339,Z3542⟩,⟨(R Z484 u2 2),Z1515,Z2636,Z3794⟩,⟨Z722,Z1888,(R (R Z2880 u55 55) u64 64),Z3932⟩,⟨(R u18 Z971 18),(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨Z275,Z4145,Z275,Z275⟩,(R u18 Z1306 18),Z2367,Z3616⟩,⟨(R u91 Z548 91),(R u34 Z1714 34),Z2679,Z3831⟩,⟨Z786,(R u98 Z1944 98),Z2922,Z3952⟩,⟨Z1023,(R u59 Z2186 59),Z3321,(R (R Z4050 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4074 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),(R u108 Z2267 108),Z3445⟩,⟨⟨Z377,Z4165,Z377,Z377⟩,Z1407,Z2476,Z3684⟩,⟨Z621,Z1782,(R (R Z2748 u119 119) u125 125),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z2995,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z146,Z4116,Z146,Z146⟩,Z1186,(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3759⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1838 98),Z2788,Z3916⟩,⟨(R u82 Z914 82),Z2091,(R u63 (R u59 Z3035 59) 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1259 u27 27),Z2344,Z3560⟩,⟨(R Z509 u66 66),Z1546,(R (R Z2645 u119 119) u123 123),Z3803⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1904 u97 97) u103 103),Z2897,Z3936⟩,⟨(R u18 Z982 18),(R u34 Z2137 34),Z3220,(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z288,Z4149,Z288,Z288⟩,(R u82 Z1325 82),Z2371,Z3620⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),Z2683,Z3849⟩,⟨Z791,Z1955,Z2932,Z3958⟩,⟨Z1038,(R u108 Z2200 108),Z3328,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4078 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),(R u108 Z2271 108),Z3458⟩,⟨Z402,(R Z1418 u27 27),Z2499,Z3703⟩,⟨Z630,Z1799,Z2755,Z3899⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,Z3003,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,Z1191,Z2330,Z3517⟩,⟨(R u65 Z447 65),Z1502,(R u59 Z2602 59),Z3763⟩,⟨Z695,Z1852,Z2795,Z3920⟩,⟨Z936,Z2102,(R u59 Z3075 59),Z4007⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1288,Z2357,Z3591⟩,⟨Z519,(R (R Z1628 u31 31) u64 64),Z2653,Z3813⟩,⟨Z778,(R u34 Z1917 34),(R Z2908 u119 119),(R Z3940 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z308,Z4153,Z308,Z308⟩,(R u82 Z1332 82),Z2377,Z3639⟩,⟨(R Z588 u44 44),(R u98 Z1739 98),Z2696,Z3856⟩,⟨Z795,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125),(R Z3962 u79 79)⟩,⟨Z1048,(R u108 Z2252 108),Z3341,(R Z4060 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
