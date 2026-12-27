import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677769774) (lf 90119) (lf 90119)) (lf 100617059377319) (lf 630859) (lf 3293443)) (node (node (lf 927837191354310790) (lf 1597552) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 14564368533) (lf 3547567)) (node (lf 6715326495144419672198) (lf 16443220149) (lf 121510263619740) (lf 3449251)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 68726792478797) (lf 15369207836))) (node (node (node (lf 10134560903) (lf 15369420854) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 113813011087502) (lf 3391773)) (node (node (lf 5570453523) (lf 14362083414) (lf 5570453523) (lf 5570453523)) (lf 35737416622125) (lf 118761685827734) (lf 3342675)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 860261) (lf 102264245534736)) (node (lf 53328528793629) (lf 1745091) (lf 64329148424243) (lf 10603986974))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 50033618231379) (lf 3211559)) (node (node (lf 99516339658901) (lf 827488) (lf 99516339658901) (lf 99516339658901)) (lf 63225878437907) (lf 1794139) (lf 3490145)) (node (lf 87421711769747) (lf 1531963) (lf 127558852821190) (lf 10200834072)) (node (lf 88521357631641) (lf 127007083520135) (lf 16443662549) (lf 548899))) (node (node (node (lf 25840603750407) (lf 13825065027) (lf 25840603750407) (lf 25840603750407)) (lf 1417261) (lf 8929206032956583854226) (lf 3326259)) (node (node (lf 87421443301523) (lf 128658296356966) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 53332555817037) (lf 3244397)) (node (lf 51131384569877) (lf 35738222026805) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 434217) (lf 1663051) (lf 1908953) (lf 15704809578)))) (node (node (node (node (lf 9518817198302440800262) (lf 11677859886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 14832738507) (lf 3514795)) (node (node (lf 792713258540826760) (lf 1597564) (lf 792713258540826760) (lf 792713258540826760)) (lf 1360113478899417126) (lf 1761367) (lf 3293509)) (node (lf 7896026205551489900678) (lf 3825655847) (lf 1585320401323098144) (lf 3391869)) (node (lf 1288047087694594062) (lf 614467) (lf 110016382146554406048989228) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 7046766601) (lf 6510207053) (lf 3408159)) (node (node (lf 10403111059) (lf 128657222615126) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 53332287348809) (lf 3539287)) (node (lf 7969822190145161560200) (lf 35737953558569) (lf 1908965) (lf 113259361976336)) (node (lf 35736342749201) (lf 1745101) (lf 134706483716307) (lf 128653464518686))) (node (node (node (lf 5033517067) (lf 548928) (lf 5033517067) (lf 5033517067)) (lf 58827831861259) (lf 102158438002440724053245970) (lf 3244331)) (node (node (lf 954862087519273109) (lf 917600) (lf 954862087519273109) (lf 954862087519273109)) (lf 100617462112403) (lf 1558296054712582170) (lf 3195235)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 127008761233574) (lf 102264782405656)) (node (lf 88521290514584) (lf 127008023044231) (lf 942167) (lf 13825064995))) (node (node (node (lf 87420906365063) (lf 14630469699) (lf 87420906365063) (lf 87420906365063)) (lf 4094042157) (lf 7852433491) (lf 3391803)) (node (node (lf 100615985504407) (lf 15704391786) (lf 100615985504407) (lf 100615985504407)) (lf 4094107701) (lf 68725718605853) (lf 3457393)) (node (lf 121506572230805) (lf 68723570860061) (lf 130307900334283) (lf 10940022812)) (node (lf 1482915) (lf 58829174300683) (lf 134155989614776) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 12214337590) (lf 1335443) (lf 1335443)) (lf 127005338427527) (lf 14832738445) (lf 3293449)) (node (node (lf 1204243) (lf 13825253454) (lf 1204243) (lf 1204243)) (lf 97318524510351) (lf 5839052823) (lf 3162443)) (node (lf 84628054144109948558278664) (lf 3691307031) (lf 106994141352965631956762658) (lf 3539325)) (node (lf 87421577519247) (lf 1663171) (lf 130307430383788) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 7584096335) (lf 3522847)) (node (node (lf 14161240211) (lf 14630518874) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 12691760790363645214744) (lf 3473755)) (node (lf 50031738724379) (lf 11511025036863824265240) (lf 7047274595) (lf 15369109520)) (node (lf 53328528777241) (lf 1630279) (lf 134156727894226) (lf 11677319203))) (node (node (node (lf 112161729937549) (lf 14630469696) (lf 112161729937549) (lf 112161729937549)) (lf 102816082665643) (lf 133605361361107) (lf 3408175)) (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 133602810945683) (lf 120960977617098) (lf 3178857)) (node (lf 120409073901723) (lf 103916399583387) (lf 13282128667113555558440) (lf 117657945423896)) (node (lf 352291) (lf 1646665) (lf 712759) (lf 14631067738))) (node (node (node (lf 113810124972175) (lf 1876035) (lf 113810124972175) (lf 113810124972175)) (lf 7315234829) (lf 6241820693) (lf 3277117)) (node (node (lf 118209782161559) (lf 1015920) (lf 118209782161559) (lf 118209782161559)) (lf 7852236853) (lf 53332555702301) (lf 3277173)) (node (lf 103914654638221) (lf 95509714816837451367415836) (lf 129758144512170) (lf 10469507100)) (node (lf 1482925) (lf 129206509478091) (lf 1711436585662906428) (lf 102266258800686)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 5302214671) (lf 3522841)) (node (node (lf 3422740499) (lf 13825343566) (lf 3422740499) (lf 3422740499)) (lf 96768768688270) (lf 119311441649815) (lf 3539279)) (node (lf 84122774184073) (lf 100617327796375) (lf 8929260084949279064226) (lf 86871082516496)) (node (lf 87421510402190) (lf 630851) (lf 1990771) (lf 13087522846))) (node (node (node (lf 92919001391241) (lf 12483035194) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 7584096329) (lf 3260709)) (node (node (lf 46732801155093) (lf 128657491050586) (lf 46732801155093) (lf 46732801155093)) (lf 97318323159184) (lf 119311441666201) (lf 3318163)) (node (lf 50029859659787) (lf 12416639145) (lf 128108608643271) (lf 133050571571216)) (node (lf 35736342700049) (lf 127007486189767) (lf 2007157) (lf 12482723875))) (node (node (node (lf 43432789811215) (lf 15704342592) (lf 43432789811215) (lf 43432789811215)) (lf 837765199746654370) (lf 133605092909203) (lf 3522863)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 133603213598867) (lf 990912328639266970) (lf 3359083)) (node (lf 981886983818403986) (lf 103366643761306) (lf 1925227) (lf 15369175064)) (node (lf 1400995) (lf 15638012103) (lf 2007225) (lf 1876131))) (node (node (node (lf 113811198697607) (lf 15436636262) (lf 113811198697607) (lf 113811198697607)) (lf 15906218155) (lf 16443416787) (lf 3440961)) (node (lf 100615985488007) (lf 12685090997) (lf 121510733389981) (lf 3211639)) (node (lf 6936696433977169445004) (lf 103915929829532) (lf 129207784521898) (lf 117658213859356)) (node (lf 1368103) (lf 1053955576194228418) (lf 3187075) (lf 113261375242286))))) (node (node (node (node (node (lf 155655) (lf 15369355310) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 893005) (lf 3326211)) (node (node (lf 88520417992841) (lf 16241279043) (lf 88520417992841) (lf 88520417992841)) (lf 15906218125) (lf 16443482325) (lf 3178821)) (node (lf 7895918115861830975622) (lf 9002857885867424759956) (lf 6510321753) (lf 3187075)) (node (lf 1302559) (lf 1441187618644951072) (lf 68726792478765) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 13893189774) (lf 3490077)) (node (node (lf 10134659219) (lf 14362124374) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 118211594469526) (lf 3359063)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 893029) (lf 9664200720)) (node (lf 18144022437905) (lf 1679561) (lf 7718330451) (lf 10604027934))) (node (node (node (lf 2885804043) (lf 12483166266) (lf 2885804043) (lf 2885804043)) (lf 58827831877675) (lf 47834460741651) (lf 3309863)) (node (node (lf 117108525703317) (lf 1876064) (lf 117108525703317) (lf 117108525703317)) (lf 92487031301390908245950482) (lf 51133398212635) (lf 3514795)) (node (lf 102815008792731) (lf 33539064422427) (lf 127558852821158) (lf 10939990040)) (node (lf 88521357631633) (lf 127008023109831) (lf 16443662517) (lf 1597475))) (node (node (node (lf 43432789794823) (lf 13826023502) (lf 43432789794823) (lf 43432789794823)) (lf 3288703019) (lf 1744981) (lf 3359031)) (node (node (lf 100615582834835) (lf 15435956326) (lf 100615582834835) (lf 100615582834835)) (lf 3825639475) (lf 68725987057755) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 1630362445917470762) (lf 10201563160)) (node (lf 10773348927599370633250) (lf 58829979623499) (lf 1908921) (lf 917539)))) (node (node (node (node (lf 1204359) (lf 133052584837166) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 15906480331) (lf 3547567)) (node (node (lf 792721505079378060) (lf 117661569302606) (lf 792721505079378060) (lf 792721505079378060)) (lf 1360113478899417102) (lf 5973401683) (lf 3342661)) (node (lf 7896026205551422750854) (lf 3825655831) (lf 1859683) (lf 3416479)) (node (lf 1288047087694561294) (lf 680003) (lf 110016824868412175078228012) (lf 10469998620))) (node (node (node (lf 13355835527) (lf 12214829110) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 7583948877) (lf 3440927)) (node (node (lf 12013723795) (lf 14362214486) (lf 12013723795) (lf 12013723795)) (lf 62126769446957) (lf 53332287348761) (lf 3211609)) (node (lf 1269787) (lf 35737953558553) (lf 1941733) (lf 117657408552976)) (node (lf 53328528793617) (lf 1876173) (lf 134706483716275) (lf 10604118046))) (node (node (node (lf 95118293082253) (lf 1597504) (lf 95118293082253) (lf 95118293082253)) (lf 90067113590792198824411146) (lf 120410953392339) (lf 3309867)) (node (node (lf 1237015) (lf 16241279072) (lf 1237015) (lf 1237015)) (lf 133602945179827) (lf 1558295504352788506) (lf 3309923)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 1908841) (lf 10201071640)) (node (lf 88521290481808) (lf 7896134315035445444742) (lf 942135) (lf 13825761358))) (node (node (node (lf 96216999387271) (lf 14631329882) (lf 96216999387271) (lf 96216999387271)) (lf 3288702989) (lf 7852466261) (lf 3473723)) (node (node (lf 118208171548823) (lf 133056611369066) (lf 118208171548823) (lf 118208171548823)) (lf 3825639445) (lf 68725987057749) (lf 3482023)) (node (lf 103914386186381) (lf 68723839311925) (lf 130307900334251) (lf 95667980976156)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 68726792364093) (lf 1015843)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 15906480269) (lf 3244303)) (node (node (lf 1543675923) (lf 15369617486) (lf 1543675923) (lf 1543675923)) (lf 96218744414351) (lf 12617969311018801217558) (lf 3244363)) (node (lf 84628054252200188107210772) (lf 11437233557518980268054) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 87971601793174) (lf 1728707) (lf 7584194609) (lf 102265185058846))) (node (node (node (lf 7305658333200028598407) (lf 113262180548666) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416589993) (lf 6510206993) (lf 3178789)) (node (node (lf 14161436819) (lf 14630559834) (lf 14161436819) (lf 14161436819)) (lf 97318524526737) (lf 14564384981) (lf 3490139)) (node (lf 32437673615379) (lf 101717107974297) (lf 7047274535) (lf 126453501706256)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 134156727894194) (lf 11678277678))) (node (node (node (lf 112161730035853) (lf 786496) (lf 112161730035853) (lf 112161730035853)) (lf 129204361732267) (lf 133604958691475) (lf 3440943)) (node (node (lf 30238650343447) (lf 15705350250) (lf 30238650343447) (lf 30238650343447)) (lf 102816619585683) (lf 990912328639266970) (lf 3211625)) (node (lf 120409073868947) (lf 102816351084699) (lf 15638257865) (lf 119856968712216)) (node (lf 417827) (lf 729161) (lf 1684408939645157430) (lf 786467))) (node (node (node (lf 113811198713999) (lf 1597541) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 7852433429) (lf 3350935)) (node (node (lf 100615985488019) (lf 16241361010) (lf 100615985488019) (lf 100615985488019)) (lf 12416622771) (lf 68725987057693) (lf 3309941)) (node (lf 121508719763613) (lf 103916399665309) (lf 1062978719843958954) (lf 10469531676)) (node (lf 1876141) (lf 129207314784459) (lf 1711436585126035516) (lf 11677466670)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 1504245711217672206) (lf 3277083)) (node (node (lf 5570224147) (lf 133054732320846) (lf 5570224147) (lf 5570224147)) (lf 96768768655502) (lf 118211661586583) (lf 3342673)) (node (lf 119307817394325) (lf 828762948696850582) (lf 8929278099347788546210) (lf 10939924496)) (node (lf 1318945) (lf 696387) (lf 7852679267) (lf 113260301500446))) (node (node (node (lf 110511187435657) (lf 12483076154) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 7584096273) (lf 3309861)) (node (node (lf 86321931657363) (lf 14630649946) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 14564384921) (lf 3375457)) (node (lf 50031738740763) (lf 12416639129) (lf 128108608643239) (lf 9664692240)) (node (lf 53328528744465) (lf 113812943986823) (lf 68727329415253) (lf 12483584058))) (node (node (node (lf 43433863553039) (lf 917568) (lf 43433863553039) (lf 43433863553039)) (lf 1053937981860438178) (lf 133605361344659) (lf 3211569)) (node (node (lf 47830836371475) (lf 16242221170) (lf 47830836371475) (lf 47830836371475)) (lf 6863008549520194945170) (lf 120410617757850) (lf 3391851)) (node (lf 981886983952621714) (lf 846779546229620890) (lf 59930565173291) (lf 126454038577176)) (node (lf 1466531) (lf 13490512009) (lf 16443580633) (lf 15435874339))) (node (node (node (lf 113811198828687) (lf 15704342595) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 14295916693) (lf 3473729)) (node (lf 118208171532423) (lf 12416622741) (lf 121510666338508) (lf 3252619)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 1941613) (lf 119857237147676)) (node (lf 30239724216359) (lf 1053962173263995074) (lf 3195139) (lf 117659421818926))))) (node (node (node (node (node (lf 548871) (lf 126455514972206) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 630797) (lf 3350935)) (node (node (lf 97317584773257) (lf 16241942642) (lf 97317584773257) (lf 97317584773257)) (lf 1433647) (lf 14832803989) (lf 3195205)) (node (lf 7896026205551489900690) (lf 1499191) (lf 6510321697) (lf 3219847)) (node (lf 17044242358287) (lf 1597507) (lf 68727060930637) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 3288670217) (lf 13893157006) (lf 3522845)) (node (node (lf 10403094675) (lf 15369683030) (lf 10403094675) (lf 10403094675)) (lf 35737416622097) (lf 1777753) (lf 3424599)) (node (lf 7969822186296669536392) (lf 1515577) (lf 958565) (lf 9664225296)) (node (lf 35736342749209) (lf 1745097) (lf 7718330419) (lf 15369224222))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 58827831894059) (lf 63228026216531) (lf 3326247)) (node (node (lf 954862087250813074) (lf 15435874400) (lf 954862087250813074) (lf 954862087250813074)) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3539297)) (node (lf 120407194837147) (lf 1414163272303001642) (lf 1044962122311188646) (lf 95667712540696)) (node (lf 88521357598865) (lf 118211393151111) (lf 1103514964915290292) (lf 1335363))) (node (node (node (lf 43433863667727) (lf 14362001475) (lf 43433863667727) (lf 43433863667727)) (lf 4094009387) (lf 5973385299) (lf 3211577)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 4094074931) (lf 53332555816989) (lf 3375473)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 1384611) (lf 58829979639883) (lf 1777849) (lf 1335408)))) (node (node (node (node (lf 1335431) (lf 11677958190) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 13758980237) (lf 3383707)) (node (node (lf 792721505079378056) (lf 119860592590926) (lf 792721505079378056) (lf 792721505079378056)) (lf 1360113478899384334) (lf 5973401623) (lf 3211591)) (node (lf 1253401) (lf 3691405351) (lf 63229100089443) (lf 3473789)) (node (lf 88521357615255) (lf 811075) (lf 130307900154029) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 12482773050) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 6510207049) (lf 3473695)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 53332287332377) (lf 3359067)) (node (lf 32437673631771) (lf 35737953542169) (lf 2007269) (lf 119856431841296)) (node (lf 53330676293663) (lf 1876181) (lf 134706483585203) (lf 133051511095326))) (node (node (node (lf 112710479126669) (lf 13825065024) (lf 112710479126669) (lf 112710479126669)) (lf 90068884478223274941366282) (lf 133605092925651) (lf 3326251)) (node (node (lf 17044108140563) (lf 1015904) (lf 17044108140563) (lf 17044108140563)) (lf 102816485367955) (lf 121510733373595) (lf 3342691)) (node (lf 102815008776339) (lf 103916399648939) (lf 62129454243913) (lf 13087473688)) (node (lf 88521156264080) (lf 8486430125394151096454) (lf 843863) (lf 14362001443))) (node (node (node (lf 113809185431687) (lf 786499) (lf 113809185431687) (lf 113809185431687)) (lf 7315267629) (lf 5973385237) (lf 3506491)) (node (node (lf 100615582834823) (lf 15704490090) (lf 100615582834823) (lf 100615582834823)) (lf 7852204085) (lf 53332555767837) (lf 3506545)) (node (lf 121508719730843) (lf 68723839311917) (lf 129207851638955) (lf 100066027552796)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 1711436585663037532) (lf 1335420)))) (node (node (node (node (lf 106663500726406) (lf 13087719478) (lf 106663500726406) (lf 106663500726406)) (lf 6715398561535624495238) (lf 1062970472097464460) (lf 3375385)) (node (node (lf 1812111379) (lf 126457662455886) (lf 1812111379) (lf 1812111379)) (lf 792729753094504590) (lf 119311441748167) (lf 3359055)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 133606435250403) (lf 83572547584016)) (node (lf 87971601793166) (lf 1859779) (lf 7584161841) (lf 10603724830))) (node (node (node (lf 9740205152083120300038) (lf 117660227125306) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653513) (lf 7583948817) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 15369715802) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 119311441764505) (lf 3539291)) (node (lf 50029859659795) (lf 12416639157) (lf 6913024039) (lf 128652524994576)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 134156727763122) (lf 12214255651))) (node (node (node (lf 1171471) (lf 1876032) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 133605361377491) (lf 3457327)) (node (node (lf 47830836387863) (lf 917605) (lf 47830836387863) (lf 47830836387863)) (lf 133603213631667) (lf 120960977617050) (lf 3309929)) (node (lf 837756402579759250) (lf 103366643826858) (lf 15638257833) (lf 10201333784)) (node (lf 811043) (lf 860233) (lf 2007273) (lf 1335392))) (node (node (node (lf 96217938911367) (lf 1876163) (lf 96217938911367) (lf 96217938911367)) (lf 12684992683) (lf 14564368595) (lf 3375425)) (node (lf 118208171532435) (lf 12685058227) (lf 105180088500219139439820828) (lf 3342709)) (node (lf 121506572181645) (lf 103916399599773) (lf 129758144315562) (lf 13087506460)) (node (lf 1876149) (lf 129207314800843) (lf 14020088509751603462204) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 12214599734) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 113813078204559) (lf 3293467)) (node (node (lf 3422773267) (lf 13825441870) (lf 3422773267) (lf 3422773267)) (lf 96218677297294) (lf 118761685926086) (lf 3162451)) (node (lf 119309428072601) (lf 101167352135846) (lf 1876069) (lf 95667175669776)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 7852679251) (lf 117658348077086))) (node (node (node (lf 900812294652502150) (lf 15369453626) (lf 900812294652502150) (lf 900812294652502150)) (lf 1400875) (lf 12396644405983100600336) (lf 3326245)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 32439284441139) (lf 14564368537) (lf 3408225)) (node (lf 50031738707987) (lf 12416622745) (lf 128108608413863) (lf 85772107743256)) (node (lf 53330676293657) (lf 127008023060679) (lf 68727329415221) (lf 524323))) (node (node (node (lf 25840603750411) (lf 16241279040) (lf 25840603750411) (lf 25840603750411)) (lf 1053944578930204834) (lf 8043744303020015894674) (lf 3162419)) (node (node (lf 47830836371463) (lf 1015909) (lf 47830836371463) (lf 47830836371463)) (lf 8929043885775664726162) (lf 1810525) (lf 3457387)) (node (lf 1286173) (lf 102816283967642) (lf 59930564976683) (lf 128653061865496)) (node (lf 1859747) (lf 15638143177) (lf 16443580601) (lf 15436374118))) (node (node (node (lf 783713206245908614) (lf 15705071722) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906250925) (lf 14832836821) (lf 3506497)) (node (lf 118209782210711) (lf 16443187381) (lf 121510666338460) (lf 3277175)) (node (lf 8117414157133615939732) (lf 1441187618913452080) (lf 68727060930667) (lf 10469769244)) (node (lf 56628003282983) (lf 1053962173398212802) (lf 3227907) (lf 119858445107246))))) (node (node (node (node (node (lf 155659) (lf 128654538260526) (lf 155659) (lf 155659)) (lf 100616656707719) (lf 7315496973) (lf 3482023)) (node (node (lf 720655664502898824) (lf 1015875) (lf 720655664502898824) (lf 720655664502898824)) (lf 26941189349391) (lf 9003002018649834406036) (lf 3227973)) (node (lf 7896026202252887867526) (lf 3825655859) (lf 6510288929) (lf 3375485)) (node (lf 1288047087694594070) (lf 581699) (lf 68727060930605) (lf 10469900316))) (node (node (node (lf 10134610055) (lf 12214730806) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 113813011087502) (lf 3359007)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 62126769446959) (lf 53332287348821) (lf 3473751)) (node (lf 7969822190145161576584) (lf 35737953558581) (lf 1876195) (lf 13087408144)) (node (lf 53328528793625) (lf 1876169) (lf 7718199347) (lf 126454441230366))) (node (node (node (lf 5033385995) (lf 12483264570) (lf 5033385995) (lf 5033385995)) (lf 58827026554891) (lf 50033618214931) (lf 3162411)) (node (node (lf 954862087519248530) (lf 15704342624) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619602099) (lf 1558296054712647706) (lf 3162467)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 127558852591782) (lf 100065759117336)) (node (lf 88521223381137) (lf 127007486173319) (lf 942183) (lf 1597603))) (node (node (node (lf 81605370723237347941498886) (lf 14362894422) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315234859) (lf 6241820755) (lf 3359035)) (node (node (lf 87421443301511) (lf 15436054630) (lf 87421443301511) (lf 87421443301511)) (lf 7852171315) (lf 68725718605909) (lf 3408241)) (node (lf 121506840682651) (lf 68723839311931) (lf 1630361895557480490) (lf 10469269532)) (node (lf 1417379) (lf 50033081278475) (lf 15638143161) (lf 16241279011)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 15906611405) (lf 3211529)) (node (node (lf 792721505079361672) (lf 13825212494) (lf 792721505079361672) (lf 792721505079361672)) (lf 1360112928808026126) (lf 5839151127) (lf 3293511)) (node (lf 48932092846103) (lf 3691405335) (lf 106993846205060452603936802) (lf 3506557)) (node (lf 88521357615247) (lf 1630403) (lf 130307833233580) (lf 95668115193886))) (node (node (node (lf 13355901063) (lf 12482797626) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 7583948873) (lf 3490079)) (node (node (lf 12013756563) (lf 14362312790) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 53332287234073) (lf 3391835)) (node (lf 50029859676187) (lf 35737953443865) (lf 1892455) (lf 9664462864)) (node (lf 35736342732825) (lf 1026937276964864194) (lf 133605898215603) (lf 10604216350))) (node (node (node (lf 94568470151309) (lf 14362001472) (lf 94568470151309) (lf 94568470151309)) (lf 90068884532266470469812234) (lf 118211795902611) (lf 3359023)) (node (node (lf 47830433718291) (lf 15435874405) (lf 47830433718291) (lf 47830433718291)) (lf 133603213615283) (lf 120410684874907) (lf 3359079)) (node (lf 120407194820755) (lf 103916399648923) (lf 62129454243881) (lf 113259898847256)) (node (lf 319523) (lf 8486466154191170060422) (lf 843831) (lf 14362632278))) (node (node (node (lf 96217938927759) (lf 1597536) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 7852499029) (lf 3522875)) (node (node (lf 118207768879239) (lf 16241279088) (lf 118207768879239) (lf 118207768879239)) (lf 4094074901) (lf 68725987057741) (lf 3539313)) (node (lf 103914654638229) (lf 68723839311901) (lf 129758144512202) (lf 102265050841116)) (node (lf 1876137) (lf 120410416455883) (lf 1711436585663037500) (lf 100067235512366)))) (node (node (node (node (lf 1006706695) (lf 113261912113206) (lf 1006706695) (lf 1006706695)) (lf 8486285992611741450374) (lf 1695823) (lf 3424537)) (node (node (lf 1812127763) (lf 128656685744206) (lf 1812127763) (lf 1812127763)) (lf 96768768688294) (lf 119311441748119) (lf 3457359)) (node (lf 84628054252200188107194376) (lf 101717107859607) (lf 8634112179769926238370) (lf 85771570872336)) (node (lf 87971601760398) (lf 598083) (lf 1657386792527921200) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 119859250413626) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 7584096333) (lf 3227941)) (node (node (lf 46730922074131) (lf 126458467762266) (lf 46730922074131) (lf 46730922074131)) (lf 97318457409704) (lf 14564384969) (lf 3244381)) (node (lf 32437673615371) (lf 101717107875993) (lf 13208337187768711561254) (lf 9664593936)) (node (lf 53330676293661) (lf 118211393167559) (lf 133605831098546) (lf 12215148598))) (node (node (node (lf 25840603766799) (lf 15435874368) (lf 25840603766799) (lf 25840603766799)) (lf 129205167055019) (lf 120410953375891) (lf 3506479)) (node (node (lf 47830433718279) (lf 1876080) (lf 47830433718279) (lf 47830433718279)) (lf 133602945163411) (lf 120960977551514) (lf 3342697)) (node (lf 981871590655615122) (lf 103366643826842) (lf 1049465172316979368) (lf 10201374744)) (node (lf 1368227) (lf 14564270279) (lf 2007257) (lf 1335397))) (node (node (node (lf 113810124955783) (lf 15435874371) (lf 113810124955783) (lf 113810124955783)) (lf 11611234445) (lf 14832804051) (lf 3408193)) (node (lf 118209782145171) (lf 16443154611) (lf 121510733455517) (lf 3162487)) (node (lf 121508719730837) (lf 103916332548268) (lf 1062978719843958954) (lf 113260167282716)) (node (lf 1026919682631073954) (lf 981897982156300482) (lf 3162371) (lf 13087653934)))) (node (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 13893189830) (lf 3375389)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 118761685926038) (lf 3277139)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 827491) (lf 100065222246416)) (node (lf 35736342749213) (lf 1679555) (lf 7852679219) (lf 119857371365406))) (node (node (node (lf 1006739467) (lf 126456320278586) (lf 1006739467) (lf 1006739467)) (lf 32438747504683) (lf 1728595) (lf 3162407)) (node (node (lf 99516339626131) (lf 14630748250) (lf 99516339626131) (lf 99516339626131)) (lf 63225878470707) (lf 14564270233) (lf 3473761)) (node (lf 85232590957988797898440714) (lf 12416524441) (lf 127008828350631) (lf 86871619387416)) (node (lf 53330676293649) (lf 118210990497927) (lf 13724904574675183108148) (lf 1335360))) (node (node (node (lf 43432789794827) (lf 1015872) (lf 43432789794827) (lf 43432789794827)) (lf 1053944579064422562) (lf 8929188018558074372242) (lf 3309875)) (node (node (lf 47832447049751) (lf 1876092) (lf 47832447049751) (lf 47832447049751)) (lf 8929061900174174208146) (lf 53332555817045) (lf 3539307)) (node (lf 51131384569883) (lf 1548349) (lf 58830516477995) (lf 10201464856)) (node (lf 368681) (lf 1044953874296258696) (lf 16443449529) (lf 15704342563))) (node (node (node (lf 927828394321764486) (lf 917571) (lf 927828394321764486) (lf 927828394321764486)) (lf 12684992653) (lf 16443449557) (lf 3522881)) (node (lf 118209782145159) (lf 12685058197) (lf 121510666272924) (lf 3342711)) (node (lf 8117414157133615939724) (lf 1441187618913452064) (lf 62129722712109) (lf 10469810204)) (node (lf 88859811120682653817520134) (lf 1679437) (lf 3260675) (lf 11677728814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a47ac4550939 0xabc3f9458b8a46 0xa9c39142a98552 0x1b3a154c2a90e3a) (w 0x1c4c31346cf8e26 0x61c47cc67511ef 0x23f6389867491f7 0x61a47fc8f90701)) (q (w 0x3d400a49018276 0x241605483569207 0x19fa483c0730845 0x182433e467f8c16) (w 0x1092484c62f0706 0x4ec41c490b804e 0x243e28a8540921b 0xeba488c4590029))) (q (q (w 0x1c4c32749138972 0x22dc09d883e922b 0x246647b86ba922f 0x1cca333c7130ccd) (w 0x2476471891b8876 0x247e3d5843b0e31 0x78c34486b90c75 0x209a491c39d1243)) (q (w 0x23f432749258b9e 0x24a61fa84d0924f 0x107a495c325063d 0x1154268492d8786) (w 0x24c648584a2925f 0xc7a499c7130dc9 0x108a49ac0e305ae 0x182c318493787e2)))) (q (q (q (w 0x24e603684248c63 0xc7a49dc2570539 0xa4212493d85aa 0x25060958358927f) (w 0xe0a4a1c2d506a9 0x13943c34945854e 0x1bac31649479176 0xd943c349498caa)) (q (w 0x25361d884249297 0x253e0cb80a90329 0xc8a4a8c0cb063d 0x10ec391495383f2) (w 0x255e07784a092ab 0x6224acc14f09a9 0x25760d6895b8276 0x1cba4afc2450515))) (q (q (w 0x151a4b0c1ad0352 0xb6400a49638422 0x1c0c32e496583b6 0x19760f182c30c66) (w 0x16c24b3c0fd0331 0x25a6226849f08fe 0x6224b5c36706f9 0x34c0c5496d9292)) (q (w 0xbcc16d496f834e 0x25ce333867492e3 0x1dec3bb83f50f09 0x1adc37d868692eb) (w 0x150a27ac4f5073a 0x23e40c546b7841e 0x1c2c35e49778702 0x3ac0c949798e12))))) (q (q (q (q (w 0x25f63c787fb12f7 0x654075807b1115 0x1ec0ca497f8326 0x219c3e780149303) (w 0x1fb444480149307 0x261e3068706930b 0x19f4360c6c30d81 0x1a5e37586969313)) (q (w 0x19da313c9870c4d 0x524c3c7090e16 0x1c4c356498b8292 0x19b24c7c6bb131b) (w 0x1c2c33449918c12 0x1aca4cac6291327 0x262c41b49919322 0x524c5c8310f76))) (q (q (w 0x51c3e8c86b0fa2 0x1c1a4c5c98b0296 0x1efc00a4997931a 0x21bc00a47bf9096) (w 0x1eec00a47d58faa 0x181434547bb9062 0x244a4ccc63d073a 0x181c32a4913896a)) (q (w 0x266e33d828d0cab 0x193e306864f0519 0x2676447807b0ffd 0xebc3ecc7d90029) (w 0xe441c984d0933f 0x198e38986629343 0xd1a4d1c0eb1305 0x1c0435249a58576)))) (q (q (q (w 0x1a8e38986a28d4b 0x20424d3c0a90215 0x1e724d4c84f0ba2 0x524d5c7910ba2) (w 0x19623dbc8150f6e 0x174441546598c16 0x26be1078322935b 0x18ba384c70b0e11)) (q (w 0x1c1431a46098c12 0x7da317c1e30cca 0xe723e7c8a50f9e 0x1fb40fb49b18d06) (w 0x181431e47ed91be 0xbac490460583c6 0x3840c942eb873a 0x16ca46fc14d0c7b))) (q (q (w 0x26ce29389218a5a 0x6624dac9890701 0x115c24f49b782a2 0x75c0ed83229373) (w 0xe3c1c984a29377 0x26fe03d8198937b 0x270642785c910b9 0xe024e1c5150ae1)) (q (w 0x53c0c949c59336 0x1a563898694938f 0x16da4e4c70b0d5d 0xf0c21249cb8a2a) (w 0x273e1db8424939b 0xf3a4e8c6970c59 0x83c2a349d3871e 0x275e107829c93ab)))))) (q (q (q (q (q (w 0x27661b383650f15 0x276e3b5836f1019 0x27761c783950a91 0xcc24efc9090315) (w 0x1fdc00a462f8c5e 0x26ec00a49e18f66 0x1f2c00a49bb937a 0x4bc45847cb90c6)) (q (w 0x14b42d849e38efa 0x25240c549e58a4e 0x16342b949e7851a 0x127a2b9c3f104a6) (w 0x85a4f4c4b5089e 0x171c456421783ae 0xb4c18f49eb8b9a 0x1ba24f7c0e313db))) (q (q (w 0x13a445849f18c0e 0x1b624f9c77d119a 0xf1c21247138e26 0x27de4cd838293eb) (w 0x158c2cb89330db1 0x27e61e284249267 0xf144fdc0790849 0x27fe0e0819293fb)) (q (w 0x23f436c4a0181d6 0x28161e280329407 0x281e1c78391083d 0x1c1a504c98706fd) (w 0x5040c94a0b8e26 0xf7e11c83de941b 0x1092481c0fb1205 0xbe41ab4a0f805e)))) (q (q (q (w 0x25cc1a34a1185e6 0x17da50ac37f1427 0x243198a178e06 0x9041238a1983c6) (w 0x28761af83569437 0xe0250fc245051d 0xc6a510c28b124e 0x17dc004431b8576)) (q (w 0x1b642b145f78bf2 0xc421245f98c1a 0x19ac32a82888db3 0x28960a787d49447) (w 0x1942513c27304b9 0xdfa334c6690e16 0x25cc1a44a2992e6 0x28ae195880e92e7))) (q (q (w 0x19ba516c15109a9 0x149c28c460b8c16 0x199c383451983ba 0x28be03b81968cdf) (w 0x17bc11e857b0ae1 0x28ce1fa84269463 0x226251ac3f50845 0x181c33d4a378876)) (q (w 0x28e612b82988c0f 0x8d611582351409 0x1eaa303c6070dd1 0x15414546e98876) (w 0x28ee0a984d4940b 0xa6251ec6eb0db9 0xa6251fc27504f6 0xafc1a34a418456))))) (q (q (q (q (w 0x291612285649487 0x136a36dc70b0db5 0x1a72523c3910726 0x1a4234ec6830e06) (w 0xfac34186918e06 0x1ec4f04a49873a 0xfd426d4a4b80ee 0xf6c1ec823a949b)) (q (w 0x20241528736949f 0x294e14282a714a3 0x17ca528c2a914a1 0xedc2504a558afa) (w 0x296621a885a94af 0xc7a52dc45509b5 0x109a52ec217045a 0xda43b84a5f8786))) (q (q (w 0xb401884a294c3 0x299623e83ae94c7 0x299e42680770f7d 0x1c8a534c0310941) (w 0xf5c24f4a6b886a 0x29be0a7819894db 0x128a538c1f10571 0x9144164a73878a)) (q (w 0x29de23b83ae94eb 0x108253cc3ef0841 0x1ec2134a7b804e 0x29fe116821694fb) (w 0x2bc540ca5d0645 0x52541c0f30326 0x17ca3a1c74d0e86 0x1a0a306c60d0e0e)))) (q (q (q (w 0x285e1ce8009142e 0xc8a0f2c1e50029 0xc9418e4a8585aa 0x2a2616a835c950f) (w 0xf2a28bc5270a2d 0x26d42844a8b87ae 0x13f41d484fe936b 0x13fe22a849e89fb)) (q (w 0x16c2546c91312ad 0x114426a8a8f8906 0x29b653684a29523 0x52549c4110111) (w 0x135254ac0f701fe 0x61a54bc4db0812 0xb542db4a9981aa 0x2a7629f85189537))) (q (q (w 0x18a254fc2c9063d 0xfe42684aa18e16 0x2a961b7837e9547 0x1836262860d0d59) (w 0xf2553c57d0ac1 0x142201ec02507b6 0xd9c4154aa9891a 0x2a843574aab9022)) (q (w 0x4ec26489010d5f 0x111c2208a169543 0xf9409784c88883 0x1b7437586b0888f) (w 0xf942b386dd898a 0x2ab610880148dd7 0xc0617b830106a9 0x253a557c12d030d))))))) (q (q (q (q (q (q (w 0x112c1fb4ab18386 0x128a559c391075e 0x138c2644ab58786 0x2906520829c956f) (w 0x131c55cc98f0a11 0x2af60e281969577 0xfbc2114abf80e2 0x2b0e16a85b29583)) (q (w 0x70c562c1430329 0x89c1c14ac780e2 0x19d43f982ad0b2e 0x11ac4cc4ac98dca) (w 0x1fd4564850903c6 0x10dc35d88010f62 0x1c456247b18872 0x26660cd81ad0f1e))) (q (q (w 0x1c1c40687b10bd9 0x17d4176837e8f63 0x17d6383867506d6 0x1ec2562c1450329) (w 0x17d63f9880d0bea 0x20223d8c0eb157d 0x69c3a24ac98862 0x2b3635e85089597)) (q (w 0xcde10383370641 0x150a345c68b0739 0x7ac2ab4acf8062 0x127c18a85e90b22) (w 0xea42e084b30b6a 0x173c3f74ad19006 0x17ca56ac80515a7 0x6f41bf8ad7930e)))) (q (q (q (w 0x2b4456a4ad986ce 0x2b441e7841e95a3 0x12cc24e4ad18fee 0x2b2656487fe95b7) (w 0x201256ec5cd0ff5 0x2b6c56e4adf8b9a 0x201456887f7079a 0x2b6e48c818695a3)) (q (w 0x16c2570c0ab0029 0x2b442b48ae38b82 0x1b1433f8aa495a3 0x2b9e21887f895cb) (w 0x1fbc25980ff093d 0xbc24f4ae98b9e 0x2ba44024aeb893a 0x2b464028ad115ba))) (q (q (w 0x2ba6211802b083d 0x29ea56fcadf0ff5 0x142253dca73078a 0xda41a34ae595ca) (w 0x2bbe28a8ae295db 0xf3424e4ad195a2 0x1c43c74af195d6 0xf3a57ac71d15e7)) (q (w 0x521e7c41f15d2 0x2bde3fb87b315d2 0x202456a82d715ce 0x1ecc54a831e95ab) (w 0x3dc57b4a958fee 0x127c2ef8a9495f3 0x16d43fb83cf15f2 0x102c56a8ad315ce))))) (q (q (q (q (w 0x2b441d788051012 0x2a563ff88030fee 0xc7418f802d042d 0xc44b2825895ab) (w 0x7dc2aa85410a86 0x16c42db857905ee 0x102c2c68a950a2a 0x200c3d98ad1075e)) (q (w 0x24441e74a958fee 0x2a543fb87b315d2 0x244640487ff15ce 0x102c1d7844d15b9) (w 0x2a543fb88031222 0x37c0c34911900a 0x1b1c381868295a3 0x24b45734683873a))) (q (q (w 0x200c22683af0816 0x1b1e4888a950fee 0x117456ec0ad063d 0x2be623c85ad0bb2) (w 0x183413c83e10af1 0x1fc41d483670b22 0x16cc05982d508ba 0x130427187f315f2)) (q (w 0x10fc2bd87f71006 0x2be63fd85d10fde 0xb542a4802f0645 0x15e400a82590426) (w 0x116c1d7840b0b1a 0x203257dc51508a2 0x1fbc57d87fd15f2 0x1ecc36387fb0ba2)))) (q (q (q (w 0x145454a87f71006 0x1b1e3ff88091222 0x24462aa82090a85 0x2a562e182cb0b65) (w 0x1522343c6870739 0x175c24f4af9878e 0xb5c07b8afb8b6a 0x1fdc3d9801515a6)) (q (w 0x2bf61f88a7b100a 0x394565cacb0f1d 0x1fdc3d980151206 0x2c060df87f295ff) (w 0x2bf4581cae71011 0x1ffc40187f7075e 0x2c162ef831e95fb 0xf3a583c13b0695))) (q (q (w 0x2b9c3fb83cf87e2 0x202440187f7075e 0x2c26118855695cf 0x17c2573cafd15cd) (w 0xb2c2da4afd8b72 0x2b9c3ff4b0b8b86 0x2c3609d84c895cf 0x1342344c6890739)) (q (w 0x142c2d84b0f87e6 0x2c4e2e185b49623 0x2bd60d681bf15e9 0x65c0a080690029) (w 0x1e3c3b5871d1206 0x6b40db81bf12fa 0x12243fb87b30336 0x1a7634e839c9207)))))) (q (q (q (q (q (w 0x12cc24f8aeb15c1 0x1aca3d9c7f70f66 0x1ecc56f46b38d86 0x1ece57385c10b6a) (w 0x121a356c8fd0d59 0xfdc2b744878186 0x25f60fc831c91fb 0x109a56fc0770849)) (q (w 0xf0c24e4ae18ada 0x2bbe57787b295cf 0x2c0a58ac66f0be1 0x1ffc57783af07e2) (w 0x14542b787f71006 0x6223d9c6c70f66 0xcac1c14aef80b2 0x14661ca85189607))) (q (q (w 0x145a54ec38f1539 0x76c16f451783ba 0x8560eb821485bf 0x171222ec39308b9) (w 0x77428d45c58a5a 0xf2e1c783ca8a37 0x118216ec1db05b9 0x76412c44618726)) (q (w 0x9760ec825c84b3 0xfda12dc1d904b5 0xe4c22f43f78722 0x8660eb821888bf) (w 0xb6a1e6c38f0799 0x76412f42db83b6 0xfee1c883fa84bf 0xff21fcc39107f1)))) (q (q (q (w 0x14a42ab43fd8722 0x164629585908aaf 0x25c22c7c52b0b1d 0x764513497183b6) (w 0x2a2e1c78a8a944f 0xfb2126c1d10499 0xe241f543ed8712 0x93e0e8824e87d7)) (q (w 0x16fa2a8c5210aa1 0x74c16245bf8a4a 0xb0e0e982c2858b 0x11222c4c5230b11) (w 0x74412544498716 0x7fe0e781fe8497 0xeca1dac3870769 0x75428843b3870e))) (q (q (w 0x143e0ea850e8a23 0x27a20eac1d50a25 0x3b419b451381ca 0x19760e9865c866f) (w 0x286a4f4c1d91559 0xe2c2204a1b83a2 0x180630080088883 0x22301c6030011)) (q (w 0x17f400445fb8bf6 0x262ff80088bfb 0x78a2ffc63303c5 0x18dc0f146338c6a) (w 0x18de31c81e28c6b 0xe720f1c63b03c5 0x1bf42e9439d8d0a 0x18ee37c85d28c73))))) (q (q (q (q (w 0x174a342c6ff0ba5 0x1c2c31045d38dee 0x185e38086168c43 0x1862311c6c30c45) (w 0x1a0431246198d02 0x18fe381863e8c4b 0x174a323c7030c8d 0x1c1436445d38e06)) (q (w 0x17ee38285fa8d03 0xe72319c7050c65 0x1bec2fe439d8e0a 0x18d637d86348bfb) (w 0x22343c6fb0d0d 0x1b8c31b40098dc6 0x184635c86108c6f 0x1a3a30ec6b90c39))) (q (q (w 0x1ae4300468f8d72 0x1a2635c86888c03 0x1932322c6730c89 0x19cc330464d8ce6) (w 0x180e33986028cc3 0x520ebc1d70029 0x77400a41e983d2 0x7660ec801483bb)) (q (w 0x520edc1db0029 0x1f1400a41e783ce 0x1ae63eb80148ce7 0x52361c78d0029) (w 0x1fa400a46c98fba 0x1bde3f280148dc7 0x5237cc7690029 0x1c6c00a46fb8fc2)))) (q (q (q (w 0x3600681f6802b 0x7da008c01103ed 0xe3428841f78f8e 0x143e1c6850e8a23) (w 0x14420eac38d03a9 0x147c28745118a3e 0x75628f81d48a1f 0x145a37ec8750fb1)) (q (w 0x149c28d46ff872a 0x7761ca81dc8a37 0x1ae2339c3850ce5 0x21d40fb46b990e6) (w 0x1b0e3cc86c283ef 0x1b8a364c8790d91 0x220437b46e3910a 0x1be63ba86f88def))) (q (q (w 0x5237dc87d0df5 0x84c16d40158e4e 0x1c0e0988aec8e03 0x17ba382c31512e1) (w 0x85a385c3470cde 0x340ed40238046 0x1da61b2837e8e37 0x1e3600580ad1501)) (q (w 0xd741ab827504b5 0x15923e3c0b10f8b 0x180432f47d78686 0x7e419047d98586) (w 0x1f8623b8a8e8fbb 0x1f962d984790b6d 0x1fa620d89d10311 0x1e3a439c12b0329)))))))) (q (q (q (q (q (q (q (w 0xfec20f4a8f8312 0x37406d8602955b 0xdb43024aed8316 0x2c661f08422962f) (w 0x4c42f989970991 0x77258dc36909d2 0x111a58ec0f901e6 0x10fc588444789d2)) (q (w 0x2c7e51e8aa69623 0x1172590c50b0ac1 0x2cc22e4b23815a 0x2c9e28585b6964b) (w 0x2ca6008800d13c1 0x562595c43f0b69 0x10fc5934b2d8016 0x3cc18f4b278576))) (q (q (w 0xaec4954b2f85ae 0x3dc07f89e09663 0x158c02483ea9667 0x2cde1e484a2966b) (w 0x183259cc997098d 0x131a59dc57d07ca 0x2ce42f84b3d8d5e 0x106a59cc3690262)) (q (w 0x23e41bf4b3f8d2e 0x2d0e0c3878e9683 0x15e45a2c2790b21 0x75a5a4c56f168f) (w 0xaec4a84b4b8052 0x2d361fa84d692a3 0x2bda5a7c069032d 0x3e40cb4af7899e)))) (q (q (q (w 0x2ce62748b3896a3 0x248e2c385851245 0x1c0a5a9c7090bdd 0x13a42d3859d162a) (w 0xf8409584d68b4f 0x2d261fa8b4896ab 0x131a5abc43f093d 0x1e325acc12f09d2)) (q (w 0xac251478d8166 0x2ca64018b2896b7 0x11225aec1b71369 0x3ac24f469d8d3a) (w 0x2d8621f84c496bf 0x10fc2b783e10989 0xdfa5b1c7b30a2a 0x15f42f64b65837a))) (q (q (w 0x240e481874496cf 0x128424e80ad08c1 0x1626370858896d3 0x1502481c1bd1205) (w 0x3ac2504b6b877a 0x2dbe199831e96db 0x2dc61e482130a91 0x1fca4abc3c912ad)) (q (w 0x14542b749039206 0x3ec0778aca96e7 0x3fc59b4acb95fe 0x2cde30286d695ff) (w 0x17c44bcc9790a11 0x2dde4c4850896eb 0xef448783dd0939 0xe8c2c84b798f66))))) (q (q (q (q (w 0x2dcc2bc86c704f2 0xf042a44b7b8a2a 0xb5c5bec9e10426 0xf642a14b7f8a2a) (w 0x52c1ab4b818a92 0x2e161b28b5c9707 0x14545b9840911f9 0x2e1e1e484a091fb)) (q (w 0xd741ac82f505b9 0x135c058845e9713 0x2e2e057831e88bf 0x4ac4d24b8d8152) (w 0x1f1a5c7c4d50b6a 0x9542c847c78166 0xc725c8c5790ade 0x2cf40c34b9385aa))) (q (q (w 0x2e5630286f4967b 0x2e5e27c84f7075d 0x15bc2bc840f1689 0x18d4324824c968b) (w 0x2e6e07d8b869733 0x12825cec5e10a8d 0xc410a4b9f877e 0xb7a5d0c5430a82)) (q (w 0x2e8e191832105e6 0x12825d2c0f90426 0xeba5d3c3bd096e 0x15025d4c4b70966) (w 0x154c5b54bab8aa6 0x2eb607f8b8696d7 0x12fe25f84bd075d 0xdfa22fc45f09a1)))) (q (q (q (w 0x52426a4baf86ce 0x2ece1b383809763 0xb725dac6010c85 0x2ede1aa8359015e) (w 0x2ee63f982a91765 0x92a5ddc5930be5 0xc8a125c5ff0c8e 0x3f45a14bbd85a6)) (q (w 0x14ec1904b438196 0x2f061b389b4977f 0x64a5dfc5e7177d 0x2c142d94bc38256) (w 0x282650485f0960b 0x2f1616a825506a9 0x2f1e1af83670fe2 0x2ca43a281bd1412))) (q (q (w 0xc9419c833b0fe6 0x20145998ad29793 0x2de622a8b79093e 0x61a5e5c45b0b6d) (w 0x102c2684bcd81a6 0xb545c14bcf881e 0x2e0e1b389db0fe2 0xd5a341c6830a21)) (q (w 0xb3c2da4bd185aa 0x2c942d94bd38b86 0xb5456a4b258b62 0x2dae28a8b6a97ab) (w 0xf0c5ebc3f1083d 0x108c0d38af297b3 0x2ea425d83f10e8a 0x652579c8030fee)))))) (q (q (q (q (q (w 0x1dac0388bdb8386 0x4ac09d81310f1e 0x2f7e1f0841e97bb 0x2d245a283a908bd) (w 0x2f8e2e487fa97c3 0x24b45f2c5c71009 0x1fdc4018ba907e2 0x2fa61e1854097cf)) (q (w 0x1c740388acb032d 0x66c0d381bb0f1e 0x2f8c5f48be49597 0x24b25f5cac90ff2) (w 0x292c5474bed87de 0x2f9c28d4a8f80aa 0x1fdc2e48beb0ff6 0x2f9e4058ac90ff2))) (q (q (w 0x2f9a5f5c3f1075d 0x9e412c4be78bc2 0xac4319865a97df 0xf1448584a08563) (w 0x2fc603689e08cb7 0x2b9c5d6845713c1 0x172c3fd88050fde 0x2b243fc85c90b8e)) (q (w 0x2fd632d89e097e7 0x2b9c1e18b69089e 0x2f9c56487f917ca 0x2ac44f04b699016) (w 0x1dac3c7871d078e 0x6dc0d681bf084a 0x2da45f14af595ea 0xfd45f04b699016)))) (q (q (q (w 0x202c5f98b6897c3 0x2e5c26b4b6997ce 0x2fd405684a097c7 0x107a5f2cae70786) (w 0xaec18f4be78772 0x135c0588af697e7 0x2d257bc3f51252 0xab430240bd817a)) (q (w 0x37c0c54bf78556 0x2dac3638b6297f3 0x2d8e171865c8d8f 0x2de422a84b70f65) (w 0xc7c19a8bc896f3 0xd9c3f882d51666 0x17a2599c80d0be2 0xc7c18e8231092e))) (q (q (w 0x2f2616a8bd50b6a 0xd9c1a38b4317e5 0x2f243f88bb917ba 0x18c433f8ac90ff2) (w 0x2ca25a1c7f30c16 0xcd419c837f178e 0x2ccc2dc8b43064a 0x20142e787f30fde)) (q (w 0x1ffc5bc87fd0d8e 0x1b1433f8b69101a 0x1af438486bb131a 0x1b1e40487ff1206) (w 0x10fc3d98b7f0b6d 0xf841fa87fd098a 0x20143f7851516f6 0x1b1c3fd85cd0ba2))))) (q (q (q (q (w 0x26345b48ac90ff2 0x85c19046c78d76 0xcec07881270072 0x196c40285cf0fde) (w 0x2b2c579874517ca 0x14240cd8ac90ff2 0x1ffc363843b0e3a 0x2bd43f949039012)) (q (w 0xeba579c5cd100a 0x27843d98af588a6 0x200c3fb83c70772 0x240c57987fa9653) (w 0x1fe43ff86c70a12 0x2c4426246c79592 0xfbc3fe4903954e 0x2f941f08ba91206))) (q (q (w 0x263440187f7125a 0x17b42dc86bb0e26 0x2bce2be86bd0e12 0x1e3c07e8a4b0331) (w 0x1fc455d812b0276 0x115422c82d50ffa 0x16c42d987ef087e 0x2bcc40285170b9e)) (q (w 0x1c242f685b90fee 0x292e403857d0d7a 0x2b429f8a850fe1 0x1e3c2da85b312b6) (w 0x1545f8807105ae 0x240c1f0841f0846 0x1ff45c187f29207 0x1fbc21d871d1206)))) (q (q (q (w 0x1fec2e685d1100a 0x18c456487f91496 0x1aec389898d0d8a 0x17cc1af85ed0b72) (w 0x201c2be86bd0e12 0x26643f84903901a 0x1c743f9836713b6 0x1af438485f30876)) (q (w 0x1fe4481880d0afa 0x1d123f8c8071592 0x240e5658be50976 0x1bce34486f30b7d) (w 0x49c1e28039042d 0xcec07884a10642 0x2b2c3a284bb0336 0x1fe4481880515a6))) (q (q (w 0x3a455f49039592 0x6b40de878f0e8a 0x17443f749998fe6 0x1fec56487f91332) (w 0x142421d871d1206 0x2da43ff86c70fe2 0x15421246c79012 0x240e2048a648fe3)) (q (w 0x27842e882130fdd 0x154c3d983af08a6 0xfc4594890f0a92 0x200c3fb851516f6) (w 0x1b7636e8aa68f67 0xf84211893517e1 0x1a2436585110dba 0x200421d84370e3a))))))) (q (q (q (q (q (q (w 0x1b7619d85990fea 0x1c764cc8b010e39 0x1c342fa836d0be5 0x1fcc4068a3d0e26) (w 0x17d459a8aa68beb 0x26c436586910a22 0x1b7438e84370d12 0x20042e8848b0fde)) (q (w 0x12a429785990fea 0x1fec2558745094e 0x2b243fc84a517ca 0x1ecc403880d0afa) (w 0x12945f287fb1012 0x16fa2facac90ff2 0x11ac3794691972a 0xf6420f42f185e2))) (q (q (w 0x116407b849e8dbb 0x1c762268ae28e1b 0xbc62f982f10bd9 0x1fbc3fd870d17e9) (w 0x201425285cf0b9a 0x116c0a984da8e8b 0x1fe42fa87448f67 0x1b1c5b487ff1592)) (q (w 0x1b1e22c849e8beb 0x2c921e7c3a3079d 0xedc556474595fa 0xb641ae48018746) (w 0x276e2048a769333 0x134e251841d09a5 0x2bda1f5c3eb0ac1 0xf1c2134a4b89ba)))) (q (q (q (w 0x1fe452585f494ef 0x9242b34a4b9592 0x27841e28930955b 0x137422a84d50292) (w 0x2b243fc84f30ed6 0x203427187fd16d2 0x1ff2498c7ff0bea 0x17d440684e31496)) (q (w 0x2df41d74a4b8ffe 0x135454883ef08b6 0x2b2e40187f709ae 0x2784569c21315f1) (w 0x151a565cacb0292 0x27842a983bb0426 0xfbc228845b075e 0x200c3fb84d709aa))) (q (q (w 0x18c454784248777 0x1fde56487f90dbe 0x1fdc55383e115d1 0x4ac0a489e1078e) (w 0x1fbc565850b0776 0x13742e685d1100a 0x138c3fe84f30ed6 0x1fe43ff85f5101a)) (q (w 0x24c43fd8b691592 0xeee52588071012 0x151a3b5c45b1761 0x11823fbc213078e) (w 0x2b457347fd88ea 0x2ad2401c3c30942 0x2eaa402c0b10152 0x92450c48078772))))) (q (q (q (q (w 0x17d428283ba9013 0x244c5b643bb8ffe 0x1ffe4b283568beb 0xd22406c0f30325) (w 0xaec18e49319322 0x292e074819693c3 0x65a547c7091775 0x10340284ac980e2)) (q (w 0x2b2e21b868a80a3 0x75a579c131098d 0x145a57bc02d015a 0x145e12b829b0422) (w 0x128257ec0fb0331 0x10ec40e4b01878a 0x2062588c8270e3e 0xf1c1e288230b9a))) (q (q (w 0xa6c3f74b29884a 0x1eda599c29f054e 0x3843db4ab19562 0x6b40de87910e8e) (w 0x2d0e4e58828966b 0x1c7a5b4c431104d 0x138c5e04b6d8876 0x20ac27189b496f3)) (q (w 0x10c440b4b7b9556 0x101423682ea96fb 0x5940b1822304d6 0x65c0738ab084d7) (w 0x1edc59a8a0c85d7 0x1e443a382eb00d2 0x6b40de871f0eda 0xbae0cd81bf036e)))) (q (q (q (w 0x209a236c4350e3d 0x2cd640e8ab18876 0x2dfe41384311039 0x205a572c4f315c9) (w 0x1c7c0388b7f96fe 0x13cc4da4b35966a 0xdbc3b64b8386de 0xd9c1ab880e972b)) (q (w 0x171c4114bab86be 0x2da65b488169763 0x15e25dcc25706b9 0x2b143b64bc18a2a) (w 0x20ac40d89b509e6 0x6f42558b7b1556 0x20640c68b35103a 0x1edc073874701f6))) (q (q (w 0xdbc4154aab8152 0x206425584e5136a 0x1db440d881d035e 0x2aac407814302a2) (w 0x1edc073874701f6 0x2072555c8110152 0x843db4ac589ca 0x17ca5bdc0a9011a)) (q (w 0xa7c5bd4bc786d2 0x1c7c59a818d1556 0xd2411e8298831b 0x182c41382a70fde) (w 0x203c1b2829f0256 0x65c40881c30eda 0x2aae38f8b35031a 0x20ac2c984f30be5)))))) (q (q (q (q (q (w 0x203c1b2881d104e 0x65c40881c30eda 0x1c4438f8b35031a 0x2ccc4134aab9556) (w 0x2cd440884250062 0x2aaa599c81d16d2 0x2aae59987b7029a 0x1294255849f1031)) (q (w 0x206c4078ac5170a 0x20740a7814d0162 0x1db40e287471022 0x2cd40c681970386) (w 0x2da20c6caab0e3e 0x20740c687b71652 0x63640e8ab1166a 0x209a555cad71765))) (q (q (w 0x10945b44ac596da 0x2cd40c68199005e 0x256440d4ad7903a 0x2b440e84dd09c6) (w 0x256659a818d0332 0x17342e48b431045 0x2b405580f51032 0x20440c68baa9653)) (q (w 0x1d1c25588189667 0x6625a1c0e101ea 0x2ca659a818d1652 0x2ccc5948a551049) (w 0x142435e87090156 0x6645a1882b12b2 0x2cd40c681950336 0x2b5c3db8827103a)))) (q (q (q (w 0x25661b5837e831b 0xdac1bf82ed0be1 0xa8415185fe95af 0xd9c4b98bb29653) (w 0x2cd603982989667 0x2d0e09a81390c01 0xd861b0832d06fd 0x2dee15082a303c5)) (q (w 0xd725c2c3f1120d 0x1eda5d5c35905ea 0x2db25e4c8210022 0x2f225b6c7ef00e6) (w 0x11d42d84bc9801a 0x1ac14d4bdd88fe 0x13660a484d897cb 0x2f725f9c25706b1))) (q (q (w 0x11d422e4bdd8a2a 0x290410c829c97eb 0x2fee050865c8433 0x2a725fec0310539) (w 0x289c14e4bff8b32 0x2c42684a278536 0x8142a14c0189ae 0x301603d84249807)) (q (w 0x1312591c4751645 0x1eda603c509131e 0x102c1fb4c09829a 0x30362bc8c0b8ae2) (w 0xd5a5e4c8211791 0x14545a34c0f85b2 0x25945e54b4796e6 0x16ca608c8150f6e))))) (q (q (q (q (w 0x1282609c2cf0b86 0xa5a60ac1970056 0x2bc1aa4c17840a 0xa414b4c1986b2) (w 0x11b44134c1b8532 0x307605487b688db 0xeba60fc12f0311 0x17942504c218772)) (q (w 0x12ec3aa4c238642 0x1b42104c258656 0xf1449c4c27878a 0xebc23e84d49273) (w 0x1c6437487a09853 0x127457b84a08dd3 0x2ac01381da9857 0x29be07a8a6e985b))) (q (q (w 0xd94617c9730701 0x9ec17a83789863 0x30d63fe84a09867 0xb6a61bc0ab03b5) (w 0x30e62db85b105ee 0xf324e3c0f5138d 0x128c24f8c3b87ae 0x1cba61fc457187b)) (q (w 0x11542db4c41886a 0x16c417b85b69887 0x99450c4c4588aa 0x311416d85b6988f) (w 0x2a5c6144c4588aa 0x312610783209853 0x312e0ec81d70539 0x29f61c7839114f9)))) (q (q (q (w 0x852626c07b13f1 0x8562a085490462 0x1282612cc251039 0x313e1e28a7308ea) (w 0xd125a8c07716a1 0x2fbc2b746698cd2 0x3d40c94bef8af2 0x1d4407a874298a3)) (q (w 0x31561e1854898a7 0x315e1c783910841 0x85262cc3bd075d 0xb7c18f4c5b8786) (w 0x2e8c10b81ed045a 0x2c0e1538b0298bb 0x151a493c9270511 0xac61d4c5f8786))) (q (q (w 0x135a61dc4a3093e 0xa042c84c61968a 0x31740148ba298c7 0xa4015854898cb) (w 0x127c1de8c2898cf 0x1282614c9bd0946 0xd7c5104c69877a 0x3e4079898298d7)) (q (w 0x2812637c19918db 0x3e461b4a05847a 0x16d2638c321063a 0x10242114c73815a) (w 0xa741a9832298eb 0x15c4205857898ef 0x31ee218884c98f3 0x19438c4c7d90a6))))))))) (q (q (q (q (q (q (q (q (w 0x15c3944c7f80b6 0x214a63fcc7f0f36 0x10c442d4c818862 0x32161b7877c9907) (w 0x1c8a643cc7d10b5 0x6ae42987950356 0x1e6c644c4310f41 0x323621888929917)) (q (w 0x238a647c4311141 0x324e4628c918862 0x20cc3cd812d0eed 0x1eac0968786992b) (w 0x13cc2844c979086 0x326e06989de9933 0x327640d85d1113d 0x1e6a645cc8b0f55))) (q (q (w 0x10c44454c9f8862 0x328e153884c9943 0x31e42b88c6306b1 0x2134032879498c7) (w 0x236c00686e2994b 0x20f400687ba994f 0x32ae0a8835c9953 0x32b60738075032d)) (q (w 0xa5a657c14f0c79 0x7dc00681d903ae 0x1f2c21886f69963 0x322664487aa9967) (w 0x2d2e14c8b4b052d 0x20ca654c0111951 0x30645a54cb58862 0x32c60088cb0996f)))) (q (q (q (w 0x32c465cc251196d 0x1b0a658c7990f4a 0x1e9400887a5001a 0x3400887be9977) (w 0x32fe42a8251197b 0x214a660c4351099 0x215465e4cc38876 0x8340768322997b)) (q (w 0x331e03a87be998b 0x1c8a664c14d0f7d 0x2cc26d4ccb8866 0x333e1e38032999b) (w 0x1c8a668cb810795 0x14542a44cc39986 0x335628a854299a7 0x216a665cccb1099))) (q (q (w 0x2c42da4cd78876 0x8cc116829699b3 0x33760e28b4e99b7 0xfe266fc3b10a91) (w 0x338626d8a9700f6 0x338e14e8253144d 0xd62672c0750331 0x28da673c251147e)) (q (w 0x10ec38b4a378866 0x1e2a675c78719d3 0x20e2676c4e309ca 0xa72677c7210876) (w 0x5343ea4cf1841a 0x10ec3904cf39072 0x33de218877699eb 0x223467cc4311175))))) (q (q (q (q (w 0x127c2ef85b099f7 0x1814366851099fb 0x34060a08c5099ff 0x3142681c4591879) (w 0x1bc00a4c51829a 0xc461a4d0580ea 0x31ec42d4d0794c6 0x342e21887369a13)) (q (w 0xb4c191829306b9 0x136c54b83f89a1b 0x339607d8ce49a1f 0x76422b8ce114dd) (w 0x95c0a88a4719ca 0xec459f86b099c3 0x3f44dd4b3f898a 0x344e10683229a23))) (q (q (w 0x2fa268ac4e31575 0x26ea68bc8030bce 0x22fa68cc0fd00d2 0x33b6676877b09e6) (w 0xd5a68dc43b0e71 0x150a616c195185a 0x335c3914d1d8a96 0x303612b8c0c99af)) (q (w 0x15e268fc02d032d 0x16e45954d2184ae 0x310662088c89657 0x342c3944d23911e) (w 0x342e6918a37946e 0x158a4f9cced13e5 0x33646074d258a16 0x349e2be87a899b3)))) (q (q (q (w 0x34a624f8aeb0201 0x34ae63382110535 0xa6a101c20317c9 0x32c2696c027005a) (w 0xa0413e81eb03e2 0x34be03686c29963 0x1c62698c03b0241 0xf942644d338866)) (q (w 0x34de0a584d49a6b 0x197c0ff81e10585 0x6c04e86010c86 0xa2414583450692) (w 0xdf433a89150cce 0x1041a44643848a 0x34e648a86670516 0x9141be86430cea))) (q (q (w 0x34e61228d388c87 0x1e7a69dc2450ac5 0xf5c4874d3d89c6 0x8145f74d3f87ba) (w 0x16dc2e189651976 0x350628a87990b62 0x303c153819b18d5 0x2fbc3c7808f0162)) (q (w 0x8bc02a807d0d86 0x108c3ca822b040a 0x1eac5b985430826 0xebc65d83f10aaa) (w 0x1e943cc85c10b86 0x2cc361478f8a2a 0xf1c28a878f0b66 0x2bd23c7c23d0772)))))) (q (q (q (q (q (w 0x9e45b986c307e2 0xf1c3d287990f1e 0x114c361478f8772 0x1e643c78c79075e) (w 0xee41e385150f4a 0x2bd62aa85428f1f 0x2dcc2c68d411976 0x17042e183af07e2)) (q (w 0x1e943cc878f0b62 0x1e3e1dc83c70a2a 0x322a6a0c35f0301 0x178c190478f8f1e) (w 0x2cc10886c29a87 0x304c2d885b304b2 0x9e465d8d458b86 0x243c28a85490462))) (q (q (w 0x7c46a24d478f1e 0x35163c785150a92 0x2c2ee831f0429 0x94c23c85ad08ba) (w 0x243c1188d451976 0x14543c7854915ee 0x1c0436145ad8f32 0x16b2380c0b30bbb)) (q (w 0x176c1d783f31856 0x1c042d987e50aa6 0x351c5b987a50f32 0x8c46a28cbb04aa) (w 0x1e3c48785150a92 0x2c16b82148b5b 0x16da2edc5490bba 0x94c12a85db0b5a)))) (q (q (q (w 0x15241188d451976 0x16b63c7890f0a2a 0x7c41078cb105b5 0xebc38e89aa8bbb) (w 0x31e43c7890f0aa6 0x1e643d285150b5a 0x1c0416a85da8e03 0x154c1d787e50bba)) (q (w 0x1e943cc859103e2 0x15c43c78549121e 0x176e28a85ad18f2 0x17042eec553075d) (w 0x1e943cc80b30b62 0x16b463c878f121e 0x17722edc5db0a2a 0x16b463c85db0fca))) (q (q (w 0x1e6428a878f121e 0x1ac61b45ad8f4a 0x176e14d8321063a 0x23b22eec0b305bd) (w 0x12ac445470187ca 0x26ec4c1478f8e9e 0x231c255875c9963 0x1d8425588ca9977)) (q (w 0xc7c05989ba9a8b 0x351e07e8ce5093e 0x1eaa6a4c6ff0b6d 0x2ac16f4d4b8862) (w 0x1eb26a6c321063a 0x35463d38d4f8b5a 0x354e11b82310535 0x32c26aac0f51895))))) (q (q (q (q (w 0x355e07e8967029a 0xfee1d183fb0845 0x27b25e6c19d1799 0x30dc1ab49ed81e6) (w 0x137426a89f29ab3 0xe7400281fe9ab7 0x154436886d30c7e 0x268a002c5210442)) (q (w 0x237c0ca8193004e 0x1c640df87a09347 0x19440b471992c2 0x146e1ca851a92c3) (w 0x2c8a57bc39315ed 0x14a45844b23892e 0x2fc60398bf09613 0x6aa636c0fd18d9))) (q (q (w 0xe4448141ab8e32 0x240e1c989da8e33 0x1c6a4edc0711a5d 0x39c66e471b8022) (w 0x344e07f8d1299bb 0x2a32637c96718dd 0x26845514a8d801e 0x1a761c5869c9547)) (q (w 0x1bca5d2c00b1749 0x6dc5c146f38a4a 0x248e29189229707 0x422697c11d0399) (w 0x15ba082c1050016 0x7dc38d410987ee 0x336616c8cd88e37 0x145a2d3c3690b4d)))) (q (q (q (w 0x184c0334517801e 0x20f465440678bfa 0x184e0138b5a8bfb 0x5525adc20d1745) (w 0x2b3c1e54ca98016 0x1422567c90f0a2a 0xf9458d4d5d8d82 0x358600987be9abf)) (q (w 0x12826b1c2f5063d 0x9c1904d65879a 0x35a60a0880c9acf 0x35ae07982d70645) (w 0x79c65e4d6d998e 0x35866b082cb05ae 0x274a6b7c57d0ac5 0x35c660283fb87f6))) (q (q (w 0x23126b9c1b10ee1 0x2e2c4064d758862 0x3a40c94d7781e6 0x35ee12c85709af3) (w 0x75a59bcb370aa1 0x312a6becc71041a 0x30da6bfc0f301f2 0xb2c18e4d81805e)) (q (w 0x15c463c85909b07 0x361e0088c4a9b0b 0x2e2a668ccd10a91 0x35fc4df8b8b81e6) (w 0x362653e807b1afa 0x26f26c5c0f30331 0x3636007898318da 0x159a6c7c3e50995))))))) (q (q (q (q (q (q (w 0xfd45744d9187ca 0x365605481569b27 0x2226cbc0a90201 0x3c418f4d9980e6) (w 0x2f541158b929b37 0x3400881dc9b3b 0xb1c38d4d9f8a4e 0x368e00881d69b43)) (q (w 0x11e42e24da583ee 0x369e132824a8b8b 0xc0a6d4c6370ce1 0x155a23cc47b08f2) (w 0xe7c5c845578dba 0x16c236ec3950722 0x11545754b9188aa 0x36b606886029b57))) (q (q (w 0xd741ac83751b41 0x36c6054835c9b5f 0x368456a82130639 0x36d601783209b67) (w 0xb545c9802d063d 0x81c6d0831e9b6f 0xf5c5324db9805a 0x299624f84a3137a)) (q (w 0x1bfc6ddc3c90a8d 0x36fe0de8aba9b7b 0xd526b3c0291acd 0x9c3614dc185a6) (w 0x361413e85709b87 0x371e163831c9b8b 0xc726e4c0f7063d 0x8246d04dcb841e)))) (q (q (q (w 0x17c26e6c31f0642 0x2d2a595c4c71656 0x173c3d34dcf82a6 0x1ea26e9c7911ba3) (w 0x367a6eac7ad0b5a 0xc726ebc3350672 0x3ec6294d819b02 0x3e43a14c538912)) (q (w 0x443a14dd981e6 0x1d663ac800d0eb2 0x7626edc2511831 0x1f2a6eec011001a) (w 0x377e4498011001a 0x1dea6f0c2c90639 0x6244ad8de3825a 0x223c1f288b09bcb))) (q (q (w 0x378e09d8de29bcf 0x23926f4c3e51541 0x34c3a84deb8b9e 0x343ea4ded81be) (w 0x4ec3b24def8022 0x4bc3b74df18262 0x1e4c06a88349be7 0x35440c4df58e92)) (q (w 0x256a6f6cded0e8e 0x37ba6fbc28b1292 0x343644def9186 0x329a6fcc8d10022) (w 0xf842b24ca78022 0x2a5c53284d49bf7 0xf7447a4dfd88aa 0x30dc2da43dd87b2))))) (q (q (q (q (w 0xebc38c84831b56 0x291c6fe8a5b07ba 0xf7622a84d5152e 0xa341448043188d) (w 0xd742b68a9a9bff 0x38060a987b308b6 0x16d2701c5d91585 0x8f41444e058bb2)) (q (w 0x184c531893a9c0f 0xa9c1c04e0988aa 0xcac0d2837e9c17 0x306e6e28c1a9c1b) (w 0x16e430285870bdd 0x142c0ea85b30d9a 0xd1c022824c9c1f 0x31cc18f424d868a))) (q (q (w 0x30dc6394e1185ae 0x104e209859098e7 0x384e29982210aa1 0x279a70ac065111d) (w 0x1abc5ac4e1780ca 0x16fc33086f49c33 0x22b2161c2e70586 0x216a330c5cb0ba2)) (q (w 0x34ea37aca530552 0xb542da4e1b8afa 0x387e055849e9c3b 0x24c42644e218166) (w 0xa0c13e808a9c47 0xd1429a8a229c4b 0xaec16a883506ce 0xc7457b831e9447)))) (q (q (q (w 0x288c2db85b30bb2 0x22ac15388af0a16 0x15e44544a23909e 0xf84285823d0abe) (w 0x222c1e78b488abf 0x389e2e78818879f 0xf3a2afc55f1446 0xf3e45588670862)) (q (w 0x3a466e8a831961 0x2a0e6bb8d7c9447 0x227a714c4eb0d11 0xdac58b4e2b87ea) (w 0x95c6e28cb6962f 0x219c1af8367106a 0x1bc4a789829c5b 0x6fc3ce872b195a))) (q (q (w 0x6f43a8819b035a 0x1e74511872a9c5f 0x64a511c1ad037e 0x288a616c143185a) (w 0xcdc6d94a238336 0x22942b882551306 0xa0465b433793de 0x95c2b88d851b8a)) (q (w 0x37ee11e8dfa9b67 0x38c603982990846 0x1de2719c4311116 0x6b40db879d185a) (w 0xdf41c1835f0336 0x2bdc54d437d90ce 0xdf271acb93127a 0x2f2a303c5970c0e)))))) (q (q (q (q (q (w 0xdf441a4e3785b2 0x50c4d1437d92d6 0x118c3a249a38ef2 0x10e444f868909c6) (w 0x7543658437079e 0x21941b385c7115a 0x2284297850b1146 0x22a445588af109e)) (q (w 0x93a3a2c6770e12 0x2a6c40c4e398086 0x138c26285cf087e 0x27ac2af83cf113e) (w 0x1d1441a8db30ff6 0x142c4338675131a 0x22a445788a10a5e 0x1d445118e26879f))) (q (q (w 0x14bc5d981bd1c5e 0x2adc715455f915e 0x2e4c57b893c8e8b 0x27ac71a88189c77) (w 0xc942af88350b9e 0x228428583cf06fa 0x17ba2afc8af109e 0x93433387070b26)) (q (w 0x19345fb82e305da 0xdfc2e381d50d9a 0x36cc7178835079e 0xa9c15587fb1c5a) (w 0x1f3445188a90abe 0x213c450850b10ce 0x29520eac8ab115e 0x19d41b38bb30a0a)))) (q (q (q (w 0xad43e743cf8e0e 0x1d422afce310566 0x164e0de8e2f1446 0x20d2511caf71725) (w 0xc942c98bb31c6a 0x165c377867f06fa 0x142c2e785311032 0x15f442788a10a5e)) (q (w 0x143445688ab115e 0xbb4379459383aa 0x17bc1bf84ef09d6 0x1a2a71ac57d14aa) (w 0x38ca71ec4ef09d6 0x15f433a8e338e26 0x1c1c3898e309c7f 0x10e42188e351116))) (q (q (w 0x38fc717857d10ca 0xa9c3fd82af0e56 0x380c71d4e31853e 0xd9c41a8e359536) (w 0x164c2e788191c62 0x142c0ea850d115a 0x22ac457884f1142 0x98411e8d8483ab)) (q (w 0x164e12683450a1b 0x38ee18e80ed186d 0x38e61448e390519 0x260a714c4ef1c51) (w 0x17c4271889f195e 0x390e6b489829c83 0x39163e782530ae1 0x17bc10d8e478af6))))) (q (q (q (q (w 0xaf42dc85c31c1e 0x1694456863b0b66 0x228c45585930576 0x1a04454850b0f9a) (w 0x75428786cd0c9a 0x19dc38486750cce 0x28c41a242bd8ff6 0x199c28585a50b36)) (q (w 0x164e33b87090cea 0xb6c11e81f11b09 0x16c415d80b3068a 0x381c2b84a318b66) (w 0x17bc2a1857b03f2 0xc1451885b90baa 0xaf42c988ad0c76 0x19dc48a86670e12))) (q (q (w 0x22a4453850b0cea 0x20d40ea850f0d02 0x383e72188188b27 0x8fc334c6690511) (w 0xc9c19483090c0a 0x1de466e8e0f060e 0x1d443fd879d0e56 0x38bc0d681bf036e)) (q (w 0xdf45d9819b037a 0x228c41a83670b26 0x75428786cd0f9a 0x2bd43e745939142) (w 0x15c471c825503f2 0x229c285857b0b0e 0x143c366864d1152 0x390e455834103aa)))) (q (q (q (w 0x1e72724c4391c51 0x6b40db87511346 0xc824d1c19b037a 0x39361098e4b81da) (w 0x20643a889ef1306 0xdb43028329065e 0xdf4192838106d6 0x393e4d187cd1146)) (q (w 0x38e419a82c712f9 0x20642f785871c86 0x1b3432685cb0b36 0x22ac1a081d50a1e) (w 0x142c4548db30ff6 0x39242f9497d90ce 0x25f44568c131c86 0x21944558db30ff6))) (q (q (w 0x22a428588671146 0x25f60ea850f0d96 0x206472185e31b8d 0x7e40fd86070a86) (w 0x181471c821f0442 0x36cc1b5836d0ff6 0x2454384897d1156 0xd0472786750cee)) (q (w 0x1f3445188a10b26 0x22a4453850b10ce 0x75428786cd0c9a 0x36cc15387fa83f7) (w 0x22aa2c9c8671156 0x7ec1b382bd054e 0x25f62cc8d4c857b 0xc9c40c863b041e)))))))) (q (q (q (q (q (q (q (w 0xb84717837f064a 0x22ac1538bf70ff6 0x229c3e688a31142 0x1de466e8e0e8c77) (w 0xaf431d4dc78f3a 0x7ec2c9883506ce 0x22a428786cd0d02 0x2be20fdc1d50a16)) (q (w 0x371c39542bd8422 0x312469689828a1f 0x10e41138b368b27 0x1f34451837d0b2e) (w 0x6c0ff463b8afa 0x1a0a340c2890516 0x13bc275859b0872 0x19dc3848a550bde))) (q (q (w 0x219471786838702 0x7ec2be81d51146 0x371e14f8e3e95f3 0xbb62cd82ed19fd) (w 0xbb42f78e330e0d 0xab43958dc706fe 0x2be414f82ab055e 0x1f3445188a11c5e)) (q (w 0x7ec455857d03aa 0x371e41a836719ff 0xc3404e86030d09 0xd141a4801b0b4a) (w 0x199c69c895f0512 0x219445083cf122a 0xa9c1b381d50f9a 0x371c3fd81fb048a)))) (q (q (q (w 0x19822d2c8ab106a 0x1adc2af88191826 0x10ec2a5888b0e56 0x1c4c4f885970862) (w 0x229c28586750cf6 0x157e450857d03aa 0x22b41948ac31031 0x228c2dc859b05da)) (q (w 0xbb60ea850b0f9a 0x52c26b8dfb06b1 0x17b426e84e3113e 0x1b9c389870905da) (w 0xbb61be863b0dca 0xdbc1b687790abe 0x228457c835f06d6 0x7ec455857d03aa))) (q (q (w 0x27bc3a8455f8b4a 0x36842f1831c8b37 0x206448886b7041e 0x94436685110b96) (w 0xd7c1b58cb717ee 0x228c2af829f19fe 0x142c43387cd114a 0x169445581d5114e)) (q (w 0x1a0e2be86828abf 0xa2411e8c191305 0x222c2a08221078e 0x10e4218854b166e) (w 0x19ec48a89f10b2e 0x142c3e688a30cea 0xbb42be81d5114e 0xdac1b7836d0ef2))))) (q (q (q (q (w 0x22844d1868306be 0x15f40ea88a310ca 0x1fec15385a503f6 0x260a0eac8ab0abe) (w 0x7ee2d985b10166 0x6dc0de850f0ea1 0xbb60cd81bf035a 0xc820eac1d5115d)) (q (w 0x38e2287c5491b02 0x213a286c2890a1a 0x178c28741d583aa 0x1f3a287c6b7041e) (w 0x17642e1831d0402 0x94c1a282bb0b66 0x16e40fd455f847a 0x15c42bd85ef03f7))) (q (q (w 0x229c4f5855f1836 0x19dc33387090a1e 0x38b441a83810cea 0x38bc45788671b66) (w 0x10c452445a59142 0x1a0e27184ef09d6 0x158c52a84390092 0x19dc3898709154e)) (q (w 0x1a161b38bb3079e 0x38d44f546cd8afa 0x143c45386cd106a 0x22bc71785a51152) (w 0x219c45188651142 0x3912287c84f03aa 0x17bc2a1857b040a 0x28c42dc85d50b86)))) (q (q (q (w 0x1c242e78661114e 0xe0433a86770cce 0x219c6d98e2d106a 0x228471788af1032) (w 0x295421c86828b4b 0x228c43286848d07 0x22bc2be88a103aa 0x19dc38486828d0b)) (q (w 0x8442a146838702 0xca430389650a96 0xd7c1b583551b4e 0x158c024823d0d06) (w 0x1f344518865154e 0x38bc14281d510ce 0x181e33088350afa 0xca4193836d166d))) (q (q (w 0xdf41c084390b2e 0x1b7c389867f0dca 0x1f34451852f0c0e 0x229a303c57d1c5e) (w 0x22a434286070b9e 0x22844578e2f0b4a 0x51c4c145a59032 0x143c2d2460786ae)) (q (w 0x38ac445450f909e 0x31bc3ce80650276 0x2ccc510812b00aa 0x27c34e45a586ce) (w 0x13142f884690b3a 0xfd444f84e3156e 0x228c21c84311116 0x1c2433a898d07c2)))))) (q (q (q (q (q (w 0x150c45346cd8cee 0x27be0fc854b0a66 0x10404f8465142d 0x142444f8ab7098a) (w 0x1b3444585eb07ea 0xa2c00d84390862 0x24544c686c10512 0x228c43286750cfa)) (q (w 0x15c411e85850f9a 0x16162bd856f07c2 0x1a040fc8b9313d5 0x292618289150512) (w 0x142425784ad1245 0x17fc31f8a490d76 0x17ac19b8751065e 0xdf41c0832506d6))) (q (q (w 0x8f42d288350b0a 0x15ec2c385710ade 0x1fec3e688a310ca 0xcde18288a105da) (w 0x17b4234859d0de5 0x1b3427184c506d6 0x28d42bc889f07c2 0xa34445823d00aa)) (q (w 0x27bc21b84310512 0x1c244f885970872 0x19dc33d8915131a 0x227a2c3c8650cea) (w 0xf84095814b156e 0x1696450857918c6 0x87c2ff863f1491 0x26342d2823d0512)))) (q (q (q (w 0xc943e688a3122a 0x17b423585089247 0x10dc0f18e290d12 0x1c1c21c8597044e) (w 0x1de449186bb0dca 0xdac1b7836d106a 0x161c1be83811766 0x219445082ed066e)) (q (w 0xc143fd87cd1146 0x20d219bc50f109e 0xdf41a285851346 0x8f41448309061a) (w 0x2454450857b0ae2 0x381c6c245858cce 0x2e842a181eb03f2 0x268c51888348b0f))) (q (q (w 0x165c377867f0702 0x16142c3854b0baa 0x22843fd89150cce 0x20642e788a70cc2) (w 0x33740fd8e408b0b 0x6b43a8872b0f3a 0xe04195819b037e 0x161433a870706fa)) (q (w 0x7ee45088190cc2 0x16942aa82550f9d 0x1fec48a898d0b0e 0xc44b286068b0b) (w 0x1f3c2aa85410a86 0x19444e485a504aa 0xc242ff86470a1a 0x161433a837d0652))))) (q (q (q (q (w 0x173c33088a71826 0xdbc1b688350ef2 0x7ec1af836b06ce 0x219c3e688a31142) (w 0x7ee40c88a90ff6 0x7ea194c14b1699 0x143c42788a9066e 0x15241e3888a83f7)) (q (w 0x227c453821307ca 0x1de40a589eb1306 0xdbc60c83591286 0x12411e868306be) (w 0x228c4328aa70ac6 0x1a1441a857d03aa 0xcde18288a105da 0xa244f5823d1285))) (q (q (w 0xdac1b689ef166e 0x165c21c822706be 0x1964372837d0702 0xcdc36f87130cfe) (w 0x22841768685106a 0xc142be87cd1146 0x7ec28787fb109e 0xf9453b888a866f)) (q (w 0x52c4c1889f18ce 0xdbc60c83590ef2 0x8f44d1868306be 0x158c1f08049106a) (w 0x228c4328aa71c36 0xe02286c57d03aa 0xc9c4d1863b06da 0x1b941e7837d106a)))) (q (q (q (w 0x143436f87130cfe 0x20642e788a71142 0x1fec42781fb066e 0x50431e41fb8a1e) (w 0x143631f8680866f 0x7ec457450f8bfe 0x1616065818683f7 0x1cc4eb856d0845)) (q (w 0x1de22c3c43b0e56 0x138c279889f0652 0x1cc395432989ba 0x222a2d2c43b084a) (w 0x161c44545d5991e 0x22a428c88a10862 0x94c6eb45878ff6 0x222c483872a8c0f))) (q (q (w 0x10dc218843b0d9a 0x38bc1b38bb30c7b 0xe02323c8a91142 0x95c4a1835f0c7a) (w 0x22847178647106a 0x161e3fd88a90b0e 0x173c3308515114d 0x227c66683228c7b)) (q (w 0x6244ad80cb0256 0x1c454e879d0316 0x108c20f81dd00aa 0x1b34445872b15d2) (w 0x2ecc21b84310876 0xbb440c88f706ce 0x191e454863d1142 0x108c11e80551441))))))) (q (q (q (q (q (q (w 0x222c21b86cd0aea 0x108a483c8a10862 0x1d12491c575140a 0xf842b683590256) (w 0x241c1af89230e8b 0x18f4176898d122a 0x241e45084311116 0x16ec02a80050519)) (q (w 0x15a42cb85ed0846 0x1c244f889070af6 0x18f448a86770cf6 0xca421c843713d6) (w 0x22b445084311116 0x7742b58c188ad3 0xd7c3a28ae91246 0x10c444585690702))) (q (q (w 0x22841768647106a 0x20642c3898d122a 0xc8a2b4c8a90c7a 0x7e40c582d70196) (w 0x1c4146879d03ba 0x1cac574842300aa 0x10c421d86cd1116 0x23dc1b38bb3086e)) (q (w 0xbb440c8587122a 0x22a431e85691142 0x36dc48281dc8ad7 0xe0c1af8325127a) (w 0x1d12323c2d50702 0x15ec49186cd06be 0x222c194850905e2 0x1b0421b84390862)))) (q (q (q (w 0x191c33b867d0e12 0x2284176856b106a 0x21942c385690b32 0x20644c689151146) (w 0x213c45788a90c7a 0x116c51d456983f6 0x161e03689f48ad7 0x1fec3428e2f1141)) (q (w 0x289a342c1d51c36 0x22ba366c20f00e6 0x29da342c8350d0a 0xf940c4888b00aa) (w 0x50c44f879d03ba 0x30643bc812b0296 0x1a0c1af836f06b2 0x8f402488a11346))) (q (q (w 0x2a9c2be83e10ac6 0x1bfc0ea88a310ca 0x15a434288af0ab2 0x7ec42788f70e26) (w 0x774256859a8093 0x219472785870d16 0xdf61be83251146 0x14241be86470a31)) (q (w 0x10ec445872b0652 0x20d421b84390862 0x22bc40c82ed1766 0x213c454863d1142) (w 0x12435d867503f6 0xdac1b6863a85db 0xf3c41a89a30702 0x1b9433a88a1115e))))) (q (q (q (q (w 0xbb42ac86ff0a5e 0x12642781fb0092 0x95c14c80731941 0x1bc0ca41fb906a) (w 0xa6c035898285db 0x319c03983ca8653 0xdf614d8b810a92 0x16e42e18e470bdd)) (q (w 0x83c40c86611462 0xd04457837d040a 0x19dc38486750cce 0xd146eb89e0879f) (w 0x83c14b823d04a6 0x199c1e7863d1032 0x1dac3bc43cf8cea 0x137427184f3113e))) (q (q (w 0x199c3838bbb0ad3 0xc9c31a8649049a 0x260c40c8661060e 0x228c1be8211041e) (w 0xab4155829f0f9a 0x1fec45082af0e56 0x9364578367054e 0x83c2c98de11a99)) (q (w 0x93431e85151032 0xa7c1e7837f064a 0x38bc45482af0e56 0x12415387fb1142) (w 0x22bc42783670682 0x15ec2b485f2849b 0x157c60d85711306 0x19d433b86670e12)))) (q (q (q (w 0x16da1e7c8af1142 0x8344c182d715ba 0xf3c1bf83250bb6 0xd9c4508e2f10ce) (w 0x181c2ed43cf915e 0x15a44c1455f852e 0x166e54786768b27 0x17c42dc8e1103b9)) (q (w 0x16941d885368c0f 0x1b3c218888b0b2a 0xdfc19286070e0e 0x7e410685930b36) (w 0x27ac40c83cf0abe 0xd9c12688a70b9e 0x1cac14f81d510ce 0x38bc45788a9055e))) (q (q (w 0x12415387fb1142 0xa7c45081fb109e 0xabc39582a70ff6 0x7ee454884f0092) (w 0x260a126cbf71595 0x38c2194c3290422 0x20641b383cf8b96 0xdf410788a1115e)) (q (w 0x1cac15387fb053e 0x7ec4278049055e 0x158c11e8b4a8abf 0x19d42cd87130ad2) (w 0x38bc2be836706fe 0x229c4f588a1115e 0xa7c0ea88670abe 0x213c02482a70ff6)))))) (q (q (q (q (q (w 0xf3c40c41d583f6 0xdf410788a1115e 0x1cac15387fb053e 0x1241bd81fb055e) (w 0x38c445743cf909e 0xf3c45385c71142 0x213c02481d506f6 0xd9c71841d583f6)) (q (w 0x213c02488a1115e 0x15640ea851b0b32 0x2c44cc41d583f6 0xb643e785b704a2) (w 0x83c40c86611826 0xdee1be8329040a 0x380c49e8af70bb5 0x173c4f588191536))) (q (q (w 0xdee433837b114e 0xdbc1ab81470ef1 0x22844578e3106be 0x1bfc19482d90b32) (w 0xabc395837b0a36 0xa7c42782a70ff6 0x20d40fd85590092 0xfd4600404983aa)) (q (w 0x7ee6338cd083ab 0x289a194cb530ced 0xc944f0437b80f2 0x83414d437d841e) (w 0xf3a2afc079079f 0x2d542b343cf9ace 0x15a633387130692 0x17da024c0491155)))) (q (q (q (w 0x81457a4593826e 0x16222cdc5150b2b 0x1f9422e45898c6a 0x157426445a58b6e) (w 0x2724595455d8be6 0xf4c50b45db8e12 0xfc23980930032 0x61c28485f1080a)) (q (w 0x1c1c0b281630312 0x199c31186090d82 0x4b427983470cda 0x1394579403f86d2) (w 0x101612188088127 0x181e1bf8307068d 0xc36144830d0689 0xc32311c3f517dd))) (q (q (w 0x19a2186c9150cce 0x19d44b583070612 0x164a186c367061a 0x17430041338266) (w 0x2cc16d459380c2 0x165c1ea85508c03 0x1e7231dc26904de 0x252414546479bda)) (q (w 0x138c09d85da8cd3 0x1cae28a8cd08d0b 0x1a1609d89a50d09 0x12c23a2c3e51619) (w 0x15d2258c39d0d56 0x1592355c27304fa 0x9142be8d390d06 0xa9c1c086750e26))))) (q (q (q (q (w 0x9141a2456586ce 0xd1404e8b628d07 0x32c48047cf8692 0xc746968c368ff7) (w 0xd1a404c20f1892 0x23dc333890112a2 0x206609d83810cea 0xc72451c0e31305)) (q (w 0x256a483c2f505f2 0xb8c5fd492380ca 0x25ae16b8bca92a3 0x35324d1c3e51489) (w 0x14c42cb49e18402 0xdcc1ba8bc893df 0xd7413a8378940b 0x10dc3794a3186ae))) (q (q (w 0x62c4a4828e9477 0x292614d83ba948b 0x2aec284848f15b5 0x122c2468b3c94ef) (w 0x36a41b84a7794ee 0x2a7627185f0951f 0x23ba2c6c58d0ae9 0xdbc3bb4acb8862)) (q (w 0x2be621888e895eb 0xa722c6c2550b19 0x15542a34b2b80f2 0x2d4e0308b42969b) (w 0x2d562e885cd1045 0x9445d0c2b30531 0x2f2e218889c9777 0x1cfa4b0c9610f21)))) (q (q (q (w 0x3662448ded01b2 0x3545fbc0650315 0xad4100829a97f7 0x323e0fb8ddc9837) (w 0x2fae2b7839117d5 0x236a5c0c20b1701 0x10dc50b4ca193ca 0x329e46d8ca6999b)) (q (w 0x33fe152805b1441 0x1cb269cc1d70639 0x1eba6c0c73b09c6 0xdbc4784d3d9a7a) (w 0x4bc45d4da78f0e 0x323c1ae4da98f0e 0x13b43454db38e36 0x18c460f44ed89e2))) (q (q (w 0x29de09d8a7689e3 0x1dda6e3c5c90f11 0xc826eec88d0262 0xe0c6fdc1f9064a) (w 0xa1c1a44e07851a 0xa1e33e866d0702 0x2e4a707cd330f41 0xe3c2a04e2b8412)) (q (w 0x27c42cb4e2d872a 0x1b41098cce9c5f 0x369a667c03701da 0x195a718c37f128a) (w 0x4400a4d5d9aba 0x2c0ad4e33801a 0x38e614084149c6b 0x42a71fc13b101d)))))))))) (q (q (q (q (w 0x5ea720c087004e 0x76c69c4e43809a 0x39162718a769a73 0x385a1f6c04707d9) (w 0x193a723c3090616 0x181a327c6750622 0x18a447b89930cea 0x39262168e3c8c0f)) (q (w 0x1c5a727c3e5049d 0x210a728c1b7037e 0x38c3614e538862 0x1bfc10981dc9cab) (w 0x173c2e58d509caf 0x396600986c89aa3 0x396e44b857d1131 0x22ba72ec5d10ef1))) (q (q (w 0x389c45349ad935a 0x4437c4b5596aa 0x394c4194e27801a 0x229c2e488e49cbf) (w 0x371c3bc48a793d6 0x12f406181229b8f 0x3400886f69cc3 0x8e11780229cc7)) (q (w 0x399647684e31171 0x399e1bb827f02f5 0x1f2a734c4311135 0x6843b84e6b8862) (w 0x2c1e1228b069cdb 0x323a640cc8110b5 0x172c3714e6f84e6 0x39c65e4800d0022)))) (q (q (q (w 0x1eb4739c5cb0f21 0x2ec62e58bb09ceb 0x37ae5d88deb1051 0x1ad273bc12d0311) (w 0x442d244f189e2 0x1c6c2d24e798e36 0x210c12288e89cf7 0x111e27884469cfb)) (q (w 0x13c641980650f25 0x1e4273fc5c711c1 0x17544554d519aa2 0x3a063838a548bab) (w 0x3a0e3af81bd10b5 0x3a160d681a70e95 0x3a1e0d681bd0e7d 0x3a263a385cf0eb5))) (q (w 0x39ee0088d9f1cf5 0x3a2e008800d0fa1 0x1cf2746cd95063d 0x1d92747c1a70342) (w 0x3a3e747873f0362 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,31738066279019207557824551),(4,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(17,126455515504777),(30,109412682498185),(31,20771215915279992755492794126762762269),(36,1753174),(40,111611974123661),(51,1582191371073917348503010435743750),(73,12765583798204147130397),(94,64383048328715367900954771),(108,6715326495140123959319),(130,963870386419859607),(132,8707921672962785788108),(153,117570471193471488694116358),(198,12215115830),(213,10604380193),(234,1058466873409659027),(235,106663836270726),(236,106664104706182),(237,106664641577094),(238,15234908294),(241,14905419600110310195234),(242,106663970488454),(243,106664238923910),(244,106664775794822),(251,107214464712872),(253,8523413693231168536719),(255,10847144912192706764806),(257,792729753027223687),(266,8523413684433464967302),(267,1035923583082487942),(268,8486322025257252274310),(282,64987400553562886739443847),(293,2028384577127457100133599765872650),(294,18777373921608059592012769921887248418),(295,10994736881380184383498),(300,102266259734699),(301,128654538801323),(302,128655344107691),(303,128655344124075),(309,25942769225122153478127861994331950864809295323162),(323,1059696320886729280101571313679),(340,95667176218673),(344,2271877479334687806636249575604240),(350,1040455772629491847),(353,4317051569788667977746),(354,11289920815357093109778),(365,837769598330101906),(366,1089971177462849682),(367,1089973376486105234),(373,819708462857895969),(374,788217906391629969),(376,63140865383266934065693321275441217602),(384,134702725243050),(390,37781330205429361757511722),(397,828762947891413043),(404,1445724207648178236),(411,720663362091032723),(432,11806208973589042167833),(445,8634008573885262643335),(446,1040432130981044275),(462,14499591248083033849922),(473,12027664488512367419398),(474,12027736546106405347334),(477,1425454),(485,963883583378350214),(486,1035941177416278150),(487,828762948562706567),(494,8966167083895043580058),(495,7969898772231695442056),(501,7343049349592778218679346689310730),(502,12175328513094859710491),(507,119860593524939),(508,128656686547147),(509,579425459663930110100766834822),(510,128657491869899),(514,17780452848009533727295386665674227718),(521,15906209933),(544,2028466291749516060052333485178886),(547,309517351944682983435171766286),(548,12470512451469814947858),(558,981902380739747986),(559,8929215044004330766538),(560,1089990970819895442),(566,100065222451254),(572,7859263338288086687922),(579,73752592536779443454320793),(600,247614909629780805311978291224),(607,1026940025743884441),(617,544759813907237043329574289551),(620,8117553796212875042963),(630,123314123386407213708361757),(632,7600896314764337471503),(634,2028478672963555933725056765018140),(638,14832844956),(639,1094495120471548054),(646,963208628226785770182269026344),(647,411078048925814595148352666896638757109794),(648,194621209362531),(649,118211795427475),(651,68613440138143526198296711),(652,16242229475),(653,16242262243),(680,1621353597059530792),(683,1049465170907709608),(686,7708172341677700124820318760296474),(687,932345739992227975),(690,20771479611373918284407259527203119136),(692,1022604971449958754996294475818),(693,1094495670428459155),(697,8670987641972487217325),(706,1288112508703596570),(707,127007485730951),(708,2271899778577775211286597128749090),(709,13429788191944845393964),(710,1058458625931436205),(711,15906717868),(712,15906472108),(713,122406174417886809864421391),(714,127008761045161),(717,1094503917570875561),(722,8966135553199758000274),(723,4612203982417885093917),(726,1094503917570736158),(735,1675403390463148084),(738,134706416476340),(745,1751962934055714870),(746,14362984534),(749,1032515441575152628765896966170),(750,1089987120784113843),(762,68916704736828746720600217),(763,14351864145614343323654),(764,1860046026913366058),(765,14499438098204019736582),(766,837768498281513018),(767,14315123789751604543522),(768,950361788171845811),(769,15089733908562725388294),(770,15089887040847405711394),(771,86742825904327642453377050),(772,3514655),(773,3547451),(774,37782916774058281973399612),(776,3318025),(777,118211594018951),(779,3449113),(780,3547417),(782,3318043),(784,3416349),(785,8670987648569691291822),(786,3547421),(787,3121439),(791,247605237042488134778759692312),(792,3547423),(793,14499591230488700059682),(794,14647165183078376472610),(795,14794739135668052885538),(796,1801502529956790326),(797,111234457569241792030023720),(798,1058470721363820599),(799,3186983),(801,1271288134118283426971757827006145081196797986),(802,3350823),(803,7896026205551489368087),(806,3350827),(807,11843057419692470886414),(810,3481903),(812,3547439),(813,118761685901447),(814,282280554095039643588122443794),(816,16242098231),(817,3383607),(819,3383611),(820,1292559484488859662),(823,3121467),(825,9798991939),(831,3547457),(832,747804643539490373091471999016),(833,11585037196439035723823),(834,8458542304514273450104985848602655),(835,14647165200672710262850),(836,14942313105852063088706),(837,15052993570294320398402),(839,3318087),(840,289712427268365146958739079202),(842,3383631),(843,3481935),(846,282280555275775397087943393298),(849,3383639),(850,3449175),(853,129206173704365),(854,2842945),(855,2842911),(857,3514715),(859,1044962122311065775),(860,9798991973),(864,3514721),(865,86871217586206),(867,1094493471136465043),(868,126453636186214),(870,70730683775565250262589585),(871,3383655),(876,113810661818503),(877,3416427),(878,15772180667),(881,133050705952882),(884,10604380190),(885,32342381650910976496230442),(889,35365286459720864111280180),(890,95667175694383),(891,9798991984),(892,85771705958428),(893,128652659441770),(894,15369126022),(895,15705358563),(896,1053910488633172043),(897,11585118278274758623261),(898,837771247530205330),(900,3416445),(901,37783211994004011390222362),(902,1094493471136735379),(905,3383659),(908,1026942225639629000),(909,1026919683100868776),(910,133605831139541),(917,73450914551752541345202310),(929,83572682702872),(930,104576031414278396255363103),(940,810742502202212376),(948,11806208973589243494429),(949,1094495670428213395),(966,1035943925054292115),(967,7896134288640320413774),(984,968387730009694353),(985,1094495119531794579),(987,100065357119542),(989,102264380375098),(991,9798991936),(994,1053945129088696474),(995,1053958323832209555),(997,113259496652878),(999,52174511276858908223245567086349860904),(1000,119856566419546),(1002,9798991968),(1003,109411771653769707727052827),(1004,2312358119223893354409706884513798),(1006,101167351906343),(1008,133605831188693),(1010,133605831123122),(1012,23879015370781403396653070),(1014,98967590600828),(1016,13893156879),(1019,1044962121035997319),(1021,10552217703737335218207),(1022,1089990971155439762),(1023,8965991421517195591814),(1024,1053962174002225353),(1025,1040450275608486035),(1026,1040449725315375251),(1027,127008761307337),(1028,8523269561548874842287),(1030,824246703410593939),(1036,3732416480631746550397719739105311),(1081,87971601694747),(1105,7896030706402270953558),(1107,16242229462),(1135,842261101920067731),(1146,1094495120471548102),(1147,3383583),(1148,2629919),(1149,1445673074652561430),(1150,601710194387062244390360170690),(1151,1292568831210160160),(1152,10551947470165694996502),(1153,1026942225236975816),(1154,846779546229465235),(1155,103916131229862),(1156,1292568830941724704),(1157,113812742267015),(1158,837722313356206107),(1159,1094503917638443206),(1160,127008761110697),(1161,8412692696941886718105),(1162,3383599),(1163,8486484160886587252763),(1164,2892063),(1165,1035907086716551265),(1166,126453501706337),(1167,86871083065374),(1168,133606032556210),(1169,86441553765684210439553055),(1170,12214730855),(1171,1445681871819456550),(1172,1058466873409683663),(1173,100617260548153),(1174,127008023109834),(1175,1094495670428688586),(1176,1562782060006162458),(1177,34156139382775536758947882),(1178,1094475876802961555),(1179,129206509478030),(1180,118211392708743),(1181,1058448728514674830),(1182,1094477526137757846),(1183,113812742398087),(1184,103366643761179),(1185,1094478076094898346),(1186,11806425149669892284448),(1187,981870488190722141),(1188,2482463),(1189,702623118883528763),(1190,13892698183),(1191,87971601735822),(1192,282280555164973319511150526504),(1193,100617260548135),(1194,79172421296192),(1195,1040450275608043655),(1196,11806479192865420779552),(1197,10551947470165694996494),(1198,86441775180659589822799886),(1199,11142315338119512449038),(1200,7600878300365559554063),(1201,1044962120431952007),(1202,1094481374629748870),(1203,968374535870169230),(1204,1094498968695120022),(1205,1094498968963309715),(1206,1364608281359892494),(1207,10551974489564368805902),(1208,837771247731761298),(1209,1445688469694529562),(1210,7490080713748104462364),(1211,19647258394216945615552526),(1212,1715924790516842528),(1213,968361891486449817),(1214,6863017558368784269427),(1215,52896408282400626865520718),(1216,932341340871843994),(1217,117657543163990),(1218,9798991996),(1219,3121473),(1220,2892097),(1221,707150362641645626),(1222,3383643),(1223,2892123),(1224,2842939),(1225,3416379),(1226,2580767),(1227,3121499),(1228,1094477525197996179),(1229,1445681871819423758),(1230,716150962276384814),(1231,7822338331541016559750),(1232,14765744323),(1233,109411771653779054783848495),(1234,1414228693312036890),(1235,7896026205551691227270),(1236,14362787904),(1237,117659959279646),(1238,14362787964),(1239,1040432131183337622),(1240,14315123807345938333762),(1241,16309330098),(1242,29319845722916825407553568),(1243,986391133402873998),(1244,986407080079573139),(1245,968374535266123910),(1246,14430003350),(1247,932341340804694166),(1248,16242098240),(1249,1094504467595583658),(1250,19647258394225192422604814),(1251,986406526632845459),(1252,3416411),(1253,1094503917571162290),(1254,127008023109774),(1255,118211393167502),(1256,2744607),(1257,1035945575462789254),(1258,1044962120432017583),(1259,1040432130981970062),(1260,85766269542459),(1261,932325396946477086),(1262,15503745190),(1263,19647110820264355939139598),(1264,73146875104243433854066857),(1265,981870487116439579),(1266,16309330130),(1267,14508844000472858901004302),(1268,8523269556600267137170),(1269,16242098279),(1270,842274297670262931),(1271,13577312604388663779376),(1272,3481969),(1273,14631010397),(1274,127007485706375),(1275,19647110820272602746191886),(1276,118211392684167),(1277,113812742463623),(1278,118211392954503),(1279,716158662750707862),(1280,968361341596418201),(1281,2974017),(1282,6973711533059362496566),(1283,1695939),(1284,37783211921949166198521888),(1285,3121515),(1286,720663362091008147),(1287,113809588076679),(1288,102816753819802),(1289,1445688469694595098),(1290,19647258443769736931311642),(1291,2028448957264014187361744988487686),(1292,2028404384168011861222355525255174),(1293,2170465435547780508135207559380998),(1294,102816283836477),(1295,11142315338119445266446),(1296,19647258394225192691040270),(1297,8966067982160903987351),(1298,986375739971518560),(1299,1053944579131490446),(1300,1418669620776599584),(1301,6863008486290155315225),(1302,990912328639144095),(1303,932333094467453063),(1304,842272098311438490),(1305,1058466322848465038),(1306,129207314800782),(1307,13825605729),(1308,1058448728581857422),(1309,289712427748039057264408543284),(1310,3481963),(1311,103915594293390),(1312,96218677321870),(1313,11585073225236054728730),(1314,14206428078128464511811598),(1315,14698438810),(1316,96768164479022),(1317,824246703410585742),(1318,1058466323049865370),(1319,7416487435123968778406),(1320,95667175825457),(1321,79169199677487),(1322,14020088508102268911676),(1323,972895730905194646),(1324,5302124561),(1325,1094495120404332698),(1326,69519986937908557633470598),(1327,1040449725315760270),(1328,702630265642000443),(1329,118211594215559),(1330,8412710711340798935190),(1331,716152614697943104),(1332,972895728220422279),(1333,79172421148736),(1334,118211594494102),(1335,986406526565638286),(1336,99517681959056),(1337,968389382498336903),(1338,837728358858350635),(1339,29319845736439718850330655),(1340,986402131606552718),(1341,968389382498762887),(1342,113812541137055),(1343,1035929630799093894),(1344,8486326530506415587462),(1345,7158165463547801501855),(1346,1094477526070509718),(1347,100617260679225),(1348,1094477526070542490),(1349,977398780709625990),(1350,8412683683694915035271),(1351,2515266397298923014271456770277404),(1352,1094498968963555482),(1353,8154384215269987958920),(1354,133605830877365),(1355,120410617782426),(1356,10551929440923711389721),(1357,1094498968359362743),(1358,14020088509750865256508),(1359,828762948898046099),(1360,27808651491856696322809878),(1361,8634067138824709456076),(1362,11806479192865420607517),(1363,13356005721448725102666),(1364,12986944727638752886807),(1365,309517654212968340240143351840),(1366,13355924648406880313355),(1367,10551803340134145040406),(1368,100062068129809),(1369,68916704768358342830153928),(1370,1040449725517127830),(1371,12765709902292852490266),(1372,1562802403186245664),(1373,29319845736440270149648410),(1374,716156463458951310),(1375,932332544308986001),(1376,120410416455822),(1377,1099011914909311159),(1378,100065222598710),(1379,932347937874485393),(1380,932333094467453073),(1381,133048558166095),(1382,1873550777474809888),(1383,73450914556265487358607560),(1384,10551929453568162258970),(1385,1040455772629557383),(1386,8486331036855090659496),(1387,114859759342597481028821024),(1388,309517654397557380915957006361),(1389,1589788262728417302),(1390,950360688727310483),(1391,113812742332551),(1392,8670992145571644792974),(1393,133605831123154),(1394,37782510927659966457446429),(1395,1040450275608510671),(1396,13893189767),(1397,118761685926023),(1398,8296213655892576140887563882840074),(1399,10551893412126692425745),(1400,69521204589670402503540930),(1401,12765561280206010277917),(1402,7600761188634916823101),(1403,14161338519),(1404,128649974784079),(1405,1094492921045336214),(1406,968361341394993287),(1407,1040449725516931207),(1408,972895730904776839),(1409,96718234826095207838384153),(1410,8966135552647921811606),(1411,94904624852840169098043423),(1412,128108541313191),(1413,133604757135541),(1414,12765561280205473407007),(1415,1058466873409683661),(1416,12214992950),(1417,133604757119154),(1418,1418702609883824188),(1419,123617277192009961460531234),(1420,13892698187),(1421,4612172457219889520669),(1422,124806851977367),(1423,15680295474736128606282),(1424,1630427866926506058),(1425,119861331779735),(1426,9003105606939157643476),(1427,133597307232307),(1428,117269494144196338226946082),(1429,932341341542989959),(1430,981886983818403975),(1431,1094475876803010707),(1432,100615380738099),(1433,37781330205425513064038426),(1434,932341891634380945),(1435,259998239548003133278107533346),(1436,4612208486017445355549),(1437,309519165923766794971811274812),(1438,27808651527870649867649046),(1439,60147454136610015368790030),(1440,1292568831210225696),(1441,122407096840658888262115334),(1442,129207784677578),(1443,1094503917571113162),(1444,1058470171944542412),(1445,873795096478564498),(1446,127006881947814),(1447,720663361621205127),(1448,932345738918355079),(1449,1002758937318736161087940681743),(1450,15436791990),(1451,118761685434451),(1452,12765709898993713274909),(1453,73146875099735434166681735),(1454,29319845722916825407553565),(1455,972895731106177177),(1456,1558361475721683018),(1457,282280554205729115229634494482),(1458,11806353092076122865689),(1459,14020088509751939129436),(1460,113261912268854),(1461,1094503917571203273),(1462,62568626423976765698785326),(1463,824258249557745814),(1464,1040455773166428295),(1465,1094504467595583690),(1466,37783211944482009621430304),(1467,1445708812874612768),(1468,309514329630174497402702397472),(1469,122105197422654854925770786),(1470,927841586380546102),(1471,13825916982),(1472,1040455772226789511),(1473,4612122915974116933661),(1474,1058459725644292241),(1475,1040450275608019079),(1476,8929066404872709161106),(1477,828762947421692051),(1478,101167351947411),(1479,777500098112323837167787278395),(1480,1099011914909573335),(1481,1094477526137757862),(1482,6715317473095985897526),(1483,8412710713539151020189),(1484,2150183021712667094620374800023562),(1485,1040450275608092807),(1486,127008157253798),(1487,972895730502123655),(1488,788225053955334286),(1489,8929061901822569136274),(1490,8929264565456209174663),(1491,127008023060630),(1492,1026940026482163906),(1493,102816485294234),(1494,1040450275608289415),(1495,11806479192865622130720),(1496,15436529779),(1497,11806479192865622065184),(1498,10883876259756947619846),(1499,8929070911221921120426),(1500,1058448728716075162),(1501,842269349196734606),(1502,842273746773524627),(1503,8597223194671707512982),(1504,1094503917571096746),(1505,87971601760283),(1506,8966176069101918019757),(1507,14020088505352482938909),(1508,819754099772031030),(1509,113258020085857),(1510,10551785325185745502233),(1511,130306826453197),(1512,1094478076094898330),(1513,133604757168309),(1514,73450729886136926427529384),(1515,129206509478086),(1516,1058472920455176397),(1517,716158662750642318),(1518,1094503917571219669),(1519,13893156939),(1520,8929282601847367581903),(1521,68916852301775236653883546),(1522,792729752825897095),(1523,127007486197961),(1524,1044962122311327951),(1525,71335294353922738880110792),(1526,1040451924875927757),(1527,1058470170803519662),(1528,932325396946477102),(1529,1058449279075868826),(1530,981904030141407378),(1531,10551893420373096783894),(1532,10551929453568162258958),(1533,86441406191725022686732313),(1534,896312544523829383),(1535,124807925784691),(1536,120960977551507),(1537,1044962122311000233),(1538,113812742463647),(1539,29319845736440270149992480),(1540,6899902026121131114550),(1541,8670987648019868508330),(1542,8670987648019868377263),(1543,1094478076094660755),(1544,73450582456301174026977334),(1545,133605830910133),(1546,7969961801734012715143),(1547,1040428282691272873),(1548,103366643761299),(1549,824254950418817166),(1550,819740354467119158),(1551,10551947455322220896270),(1552,69823878752919380542677186),(1553,968382783818088598),(1554,8006855301971831169081),(1555,968387732895309959),(1556,69823878784448976383066262),(1557,972895730301157543),(1558,7158183480144327598237),(1559,19647258443765338347929626),(1560,19647221500734295821754394),(1561,103915862761628),(1562,73148055835491134084399250),(1563,106664641618054),(1564,8966135548799832473746),(1565,8486470663288824971407),(1566,8486470663288824971398),(1567,69521315270132641979064454),(1568,9664462927),(1569,1094498968963571890),(1570,73450582456316567458594962),(1571,16616688737389691836617105506075492358),(1572,1040432681274695830),(1573,873794544776364166),(1574,968387731083485319),(1575,968391031765778567),(1576,968376734960574611),(1577,968361341260849176),(1578,1040455773166624934),(1579,13893132430),(1580,69823878766432928203858114),(1581,69823804979453883109982342),(1582,599232499111764944048062873734),(1583,1044962121573064870),(1584,1058470171944501402),(1585,1058470169796755610),(1586,599232499111764944048062873743),(1587,127008760782983),(1588,1040450275608436886),(1589,57124143269719434202447886),(1590,100615985487958),(1591,824246153319137366),(1592,873799495061913759),(1593,9003105589342474756230),(1594,121509928083598),(1595,56524034363536096271450254),(1596,129207784546474),(1597,113257281757248),(1598,13825351744),(1599,927828394320977935),(1600,647232),(1601,6510207040),(1602,702630267789516861),(1603,1687616),(1604,10603847710),(1605,13825720350),(1606,125907906732129),(1607,1026919682631098536),(1608,126450683093071),(1609,15435874383),(1610,7600896314770914394139),(1611,837756402579406875),(1612,12987070831177165439005),(1613,160949132097932079029763121166),(1614,119861130215514),(1615,927828392241012766),(1616,15369650290),(1617,927803650880184367),(1618,927828388952268815),(1619,1089970077414260850),(1620,837756402579759239),(1621,986391134678106271),(1622,788217906391621767),(1623,986376289995923603),(1624,824241204979875926),(1625,113259496652897),(1626,927843785403801658),(1627,7158183480145401471146),(1628,7158183480145401471149),(1629,1053925882802675799),(1630,98967590600768),(1631,6899893027719043416128),(1632,113257281486865),(1633,9664602176),(1634,824256600088977543),(1635,788217355763310656),(1636,842260551895662656),(1637,113259362132032),(1638,18777373921608059592012752877174996998),(1639,8523328107792261324935),(1640,8523413693231168536710),(1641,1094503917571063974),(1642,1094503917638443174),(1643,9664471104),(1644,1099011912359174291),(1645,101716571013289),(1646,87421443252359),(1647,127008760971335),(1648,8080642281020750913695),(1649,837765749569536142),(1650,968370137823658119),(1651,842269349196808334),(1652,702640714291093532),(1653,85771571437596),(1654,119857237205085),(1655,102264245985338),(1656,824254950485901447),(1657,716157561896435770),(1658,837748703112208442),(1659,927827292729384988),(1660,119853277724751),(1661,119860592648282),(1662,8966135551550222180502),(1663,23878683284360327426474001),(1664,968361891486474387),(1665,73450730012249808406995078),(1666,788217355763310608),(1667,73148055835466941607329927),(1668,13825220672),(1669,1687696),(1670,56524034363529498866114703),(1671,1053962723422486682),(1672,968374535870103686),(1673,968374537145409671),(1674,37782510941183411468107802),(1675,8523413693780991615123),(1676,7932924197847889485967),(1677,1089950282312196193),(1678,127008760971369),(1679,752189109372567687),(1680,1058470170803527855),(1681,13825605728),(1682,1630427866926506026),(1683,8633787863964255625246),(1684,65289927304997658451706002),(1685,1040455770549117063),(1686,96768768532615),(1687,977382834770772112),(1688,65289410570967669760229521),(1689,711647912471945246),(1690,12765628834750780792858),(1691,990912328639144093),(1692,873799495061749894),(1693,13355929156955920621615),(1694,981871586695684126),(1695,1094503917571219657),(1696,8117274542246028476477),(1697,128105386918038),(1698,1089954680358510679),(1699,65289927187904619036795034),(1700,1094503367748239538),(1701,86867928801310),(1702,8929061902373466046630),(1703,1058472916629209118),(1704,129204831371294),(1705,128104850071694),(1706,64986920929204273545330822),(1707,64986662710816038026526806),(1708,7158183480143924879494),(1709,115459191160925),(1710,1364644019581943840),(1711,37782916841612276182507549),(1712,8965941876972216959040),(1713,851281496925184150),(1714,69521204589668203077222534),(1715,101167351849095),(1716,824246703410618515),(1717,1094475325906346131),(1718,73448995838140904985714752),(1719,13356005721448725102634),(1720,4746653365566915461932288912244870),(1721,702614872478982169),(1722,126451421331535),(1723,828762947488833683),(1724,824246703410593945),(1725,8707921672960638042284),(1726,7158165463547801493650),(1727,7158160955549053804686),(1728,981863890114289680),(1729,1094475876803190950),(1730,129207784276138),(1731,564559297458000805908477755526),(1732,932346290217803935),(1733,824246153319178382),(1734,878302543322693718),(1735,12765628834200420999194),(1736,13355924648408021327914),(1737,129207314800775),(1738,981871590655615127),(1739,6715326496793754263686),(1740,7637744776267170939016),(1741,968375087236792473),(1742,73450729886136926427553966),(1743,124806650757288),(1744,8412557571359201657000),(1745,68915929865476964466614406),(1746,8412526040113757872262),(1747,85769423691837),(1748,981870488190181403),(1749,1094495120471548039),(1750,1012654900665982928595003260938),(1751,68915671624569631903293594),(1752,842270998262898835),(1753,8412557569709464420506),(1754,896317493198766215),(1755,1094477526137757831),(1756,68915671629080378624761991),(1757,1044962121572728967),(1758,8634121186418619629703),(1759,240188176272918693068134367257),(1760,846779546565165203),(1761,711651764051501086),(1762,129207784317098),(1763,133055269535772),(1764,968375087236792467),(1765,1040432681274720431),(1766,69823878640316744065187990),(1767,66195846802871445708161179),(1768,126454440845342),(1769,126456052301854),(1770,1040418382992457758),(1771,124806986391724),(1772,824246153184993304),(1773,846779546028318867),(1774,8043708243427744768027),(1775,927840490828922958),(1776,828762948898177171),(1777,981870484633411611),(1778,86446239585456102966550542),(1779,981897975645864011),(1780,264946977058585753522872246294),(1781,16242229430),(1782,963870386016215063),(1783,98967590600800),(1784,711654509138894875),(1785,6862891406993494630427),(1786,7896044219949998620695),(1787,225322920576877649162462814222),(1788,1035926881885814886),(1789,100615380738087),(1790,8966144560948835467414),(1791,3367548648892260790728930442054176270729756678),(1792,73450914497694500866375827),(1793,1094498966815842487),(1794,133604757151922),(1795,6491118844266153468700924303376398),(1796,73450914497709894297575559),(1797,11806425149670160719904),(1798,11806208974138932191257),(1799,86871082917918),(1800,1099011912090706067),(1801,197919140020263),(1802,927794302950825999),(1803,23878056036510077672480790),(1804,10588994098295986184221),(1805,109412398870107956040917039),(1806,1099011913835569335),(1807,972895731106341011),(1808,118761685672083),(1809,27808651491857247890653210),(1810,1067448230181216398),(1811,8412526040113757782044),(1812,122408351372412926619615298),(1813,8966158054153451397289),(1814,15571148995),(1815,1914091971288039472),(1816,11806618804453869215776),(1817,8412526040113757683728),(1818,981886983952621703),(1819,1094498968963342483),(1820,8117490741419173060748),(1821,7158165463547197464727),(1822,123315045737123898500644930),(1823,6863008500583537827867),(1824,4340886313718619984981052076687496),(1825,66498483964537087903039633),(1826,37782510941182860168790047),(1827,23878388113937700028153887),(1828,123315045737123898500702274),(1829,828762947891437703),(1830,1040432681274515591),(1831,737839769391406242160554893322),(1832,702640713217089569),(1833,102261091590202),(1834,6752219983841594490910),(1835,1053967119656738962),(1836,126456924520550),(1837,1053955570891857998),(1838,117658213605404),(1839,113262180704314),(1840,7859141725703172726934),(1841,1026919682631073904),(1842,1053962166686457949),(1843,544750745893543643508466991252),(1844,1089984367172657249),(1845,927821796580663393),(1846,702614872478982175),(1847,1026919682966642856),(1848,8929251052458102587560),(1849,100066162270238),(1850,133053122068510),(1851,10551803340134145040398),(1852,601707776203323071159241900200),(1853,73450656238788712510881960),(1854,1053944574902657067),(1855,128658296430698),(1856,15200680128819680215100),(1857,83570400698401),(1858,83569393541151),(1859,711652310518341665),(1860,126456052252696),(1861,8412697181297912905818),(1862,65893246395073014084632731),(1863,711654513232846881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a2a731c8d71cc5 0x1cc47194e8b916a 0x2f0413c8b728e63 0x1ddc279889c9c67) (w 0x23c427987869d23 0x3a5601a81109d27 0x227e44f85cd116d 0x2c2a3adc4ab0eb5)) (q (w 0x396c44e4bf597ea 0x3a662cb84311d2f 0x3a6e3af81b10f0d 0x3a7644e8e5b0be5) (w 0x31274fc12b1531 0x12160bc817f090a 0x27d26c0c43b1b01 0x9c5424ea1804e))) (q (q (w 0x3a9610989f51d47 0xc8425180311879 0x3aa629f84a29d4f 0x3aae423813b117d) (w 0x3ab607b80ff03b9 0x23b2757c3911259 0x3172758c847048a 0x3ace3c68ba30062)) (q (w 0x238a75ac9bd03ad 0x3ae64778eb78b8e 0x3aee44a85c71135 0x368a75ec3c30941) (w 0x2a2a6d1c1f7001a 0x20da24cc02f0932 0x2a7a545c76f025e 0xc410b4a9f81c6)))) (q (q (q (w 0x3b0621888949d7f 0x1dea761c431112d 0x150a762caaf1202 0x15e2763c209046e) (w 0x25b41454ec983b2 0x389e3c08e2692db 0x22a23cec5c90f39 0x22aa765c8e10b9a)) (q (w 0x22ea766c75f0956 0x32ec4544ecf94aa 0x238c2e688aa9977 0x1e0c2e687789da3) (w 0x1d2425588349da7 0x1cf42558778906b 0x3b5e6b38d389dab 0x3e469c4ed9832e))) (q (q (w 0x26445794ed99db2 0x2cbc76c47038e06 0x34e41098c7095e7 0x3896712858e98e3) (w 0x12276cc0f9169d 0x3f40cb4edb8b92 0x11543094edd9a32 0x3b860a7880c9dbf)) (q (w 0x3cc18b89dd03cd 0x104e14184129dc7 0x370a37ac2850de9 0x3ac6294dc38322) (w 0x37660748dd898a7 0x18f21eec52907b9 0x70419b463d8ba2 0x36618280d89dcb))))) (q (q (q (q (w 0x24126abc4891aad 0xb6470049058156 0x31ce0058c729c03 0x2cda6b1c2f91ac5) (w 0x7441254b378a42 0x162629185888497 0x3b8a5f1ca4717c5 0x68401f4ee381f2)) (q (w 0x18ee0ef863a807f 0x370a773c5150b61 0x4c6c64dc38152 0x31ce0098c729b1b) (w 0x52572c1b715c9 0x3cc0ec4ee98876 0x341c6ab4eeb81f2 0x63e07e818f02a2))) (q (q (w 0x30d6309802b1869 0x3a9a13cc279191d 0x231a2eec31f0bba 0x3545574d078afa) (w 0x355e1c985b0955f 0x3612776cd7718e1 0xb4c0ed4eef8502 0x95c36e8cb69de3)) (q (w 0x83c4ee88088dbb 0x3bce0ce877c996f 0xd1a4f0c1ed13c1 0x3bde1b48ef5825a) (w 0x7fa5abc4a516ad 0x18cc32e86410006 0x148c69d400383a6 0xb9410e80030a3e)))) (q (q (q (w 0x2c1c1a4828f04d2 0x1b6c32a824512be 0x4ec314862d1326 0x1bdc73587d48007) (w 0x8761698dc883a7 0x323a172cead1279 0xb5c6e4451f84a2 0x31240558d38960f)) (q (w 0x7646c24d3b863a 0x26e607b89b89df3 0x3bee7428e870f29 0x22277ec1bb0e45) (w 0x34120b8c08d02e2 0xde2663ccc7037e 0x2a1277fc1e703d2 0x2032780c2d514ba))) (q (q (w 0xfec2124f038386 0xb4c07b8a8087f7 0x3c1e0e288de9e0b 0x2e8a55ec06f1579) (w 0x2ef2784c3230166 0x312a52ec2d314ba 0x51c3df4f0b94fa 0x33243ca81a10ee2)) (q (w 0x31ae11e8c6a9e1b 0x762787c35d06ae 0x3c461ac835705a6 0x3952451c0f11145) (w 0x50c37c4e5581d2 0x249c1c04f13829a 0x3bf677e874a924f 0x47e05d81c7023d)))))) (q (q (q (q (q (w 0x26ea736ce6d0f29 0x2ef278ac14f18da 0xb4c1ae4f1781ee 0x6dc0d687649e33) (w 0x6b43cd4e6d9cda 0x6b43d34f1b909a 0x6b43614f1d90ae 0x39b478681471e3f)) (q (w 0x3c7e78f87be9e43 0x2a82788c35f1e21 0x7046bc4aa19632 0xe9423a8d648383) (w 0xf3258ccc3d08c2 0x2cc56e4d6587b6 0xf5c1ed812495bb 0xf6e4d08ec8824b))) (q (q (w 0x3c52092c12513a5 0x2c42db49d38912 0x6f438a4ec9815e 0x6dc7894f15837e) (w 0x6dc37c4f0d9e1a 0x3c8e3f084fa9e27 0x39443b881b50e45 0x1e940d688549ca3)) (q (w 0x264c1b386848f4b 0x3c9e07b8dfc9e4b 0x19b41bf8b31068d 0xaec3414b318cfa) (w 0xdee106837a9e53 0x147a795c1a50e9d 0x147e14d829d0466 0x2c627846114e5)))) (q (q (q (w 0x30d60058c3488c3 0x16da627c07b1e15 0x1272785c2d708b2 0x2a02796c393071e) (w 0x3dc61f4f2f9c42 0x2514153899a987f 0x30ac0ee8c549337 0x165a798c3c31006)) (q (w 0x3bdc4194f33854e 0x191a79ac79b0eee 0x156c14440d981b2 0x191e07d8b4e8ab7) (w 0x2a8a5a7c0eb1579 0x1b1a79bc3a908a2 0x6e43af4f3981ea 0x79c77c4f3b8e6e))) (q (q (w 0x3cf60738a2e9df3 0x2ba477cc1dd1df1 0x3cb462c4ae987ea 0xfd422f4c5991ea) (w 0x3cfe0a686f688bf 0x30e27a0c2af0e41 0x3d0e1ca83930026 0x3127a2c12b068d)) (q (w 0xbec0634f47814e 0xeea063c121024e 0x3b3c45c4f4993ae 0x1a7c11186369d9f) (w 0x2ecc56b82630a4a 0xdfc2f884690892 0xac01384a08d3f 0x217c2be8d5e9e97))))) (q (q (q (q (w 0x1dc44288859109a 0x4ec2634d5f90b6 0x3d3e2e788569e9b 0x3d2c1e64f519022) (w 0x3d4e07e89670942 0x1d5278dcf1b111d 0x1d3a7aac853034a 0x10ec1958729169e)) (q (w 0x1c441dd867f06fe 0x205c1b38e9d0aca 0x218444b8899109a 0x1f527abc88f1122) (w 0x6fc3944f598862 0x19727adc88f109a 0xb8c1858f5d8132 0x24041a382230556))) (q (q (w 0x18c43058bb306fe 0xd9c74e87110cfe 0x2264446884d0276 0x29527afc79b1122) (w 0x1e841b38b0d132e 0x232445888c71bce 0x1acc5984f6190a6 0x352a7b2c0cb1ec7)) (q (w 0x23c27b3cc83035a 0x6743ca4f698862 0x1cf20cec7710e96 0xda47114f6b834a) (w 0x3dbe1f28f6d8262 0x3d427b8c5cf1021 0x1d727b9ce89037a 0x1f2a7bac859037a)))) (q (q (q (w 0x314c66e81930282 0x66c7ad81bd0e9e 0x3a7438786c10a12 0x3d6e44e884d06ce) (w 0x1a427bbcb791905 0x1f8c46a84690b06 0x295454e85f30446 0x11a61b38ad7175e)) (q (w 0x216c52a857d0fad 0xf942628f7708d2 0x2634362867f1a6a 0x1af438486bb0e26) (w 0x10c474144698a12 0x227478d8f5e8faf 0xd2404d869e9ebf 0x4ec4808f4d06ce))) (q (q (w 0x11a43d487df10b2 0x18c4305898d0e12 0x1b1435d86bd0cfe 0x1a7e67c8f670a12) (w 0x1d1645d87450f55 0x212a3efc4311071 0x34c47d4f67834a 0x26942ed4e0d9c1a)) (q (w 0xe8c1d284fa934b 0x159c59384c49eef 0x199c1f282450d06 0x1cba593c713131a) (w 0x6e678a87550372 0x3c560cb80fb1895 0x34d27bcc1bd0fa9 0x103c7914f7b8d5e))))))) (q (q (q (q (q (q (w 0x269247ec8fd0a2a 0x269633a86770cce 0x3c8e33a88f71245 0x3d327bec0650775) (w 0x206a498c13b1262 0xd9c74e4f7f8b9e 0x59c60a4f81909a 0x2be44634c15879a)) (q (w 0x3e1621888b09f07 0x216a7c3c367190d 0xd9c6404cc39986 0x295459387069f13) (w 0x1a74257874e9f17 0x10fc23283e316be 0xd1c26384c90142 0xf8e44885990912))) (q (q (w 0x25fe0cd897f0e9d 0x25fa7c6cbaf16ca 0x351c0c68f570656 0x223c2448f8d064a) (w 0x3e04388867f109a 0xeec283856492ff 0x26341f1812b12fe 0x3d6c38887070c16)) (q (w 0x226444b884d1f02 0xf8e447889110c2 0x11a4235842d0de5 0x3a0c6568c4a8a0f) (w 0x21fc283819b198e 0x295417385811192 0xeec1a385f30be2 0x2634122860b0e0e)))) (q (q (q (w 0xf9469a8e230d6a 0x1a72283cf830b32 0x2634262897f885a 0x88c3484cad8cea) (w 0x32b45d78bb315ae 0x160c1f2846908d6 0x11ae2f985f10b02 0x1606232842912fd)) (q (w 0x11ac383898d098a 0x3a0a235c3e508d2 0x2354235819b12f6 0x25ee24488c90fc6) (w 0x2a9c07e850b1871 0x1c1c21f8713093e 0xf944bd8a551676 0x25ee79c83410b32))) (q (q (w 0xeec39a8d0517b5 0x3e0a4bfc2a7055e 0x141c095813d12f6 0x3e1c1f18c811e72) (w 0x182c04c8346827b 0x1ad4314890108d6 0x1d1409d8f25035a 0x16643f188d50f56)) (q (w 0x2be4244843110b6 0x4f47b08f5f07c7 0x137427e88fd1f0e 0x173c40b413d8b32) (w 0x173c412446b912a 0x2ac382450791c2 0x3d4c60a84a08e0b 0x173c64948e181fa))))) (q (q (q (q (w 0x3ddc470846b031a 0x22a470c13d09fa 0x1d3c0e3812302ea 0x154065810f0e52) (w 0x142421d8325053e 0x2ebc5d9895d1202 0x3c944d286290d7a 0x1e6c78d83670276)) (q (w 0x13744478899109a 0xf8e1f18f6082eb 0x3222394c33b1b35 0x10242ba823d1262) (w 0x10fc23b84fb081e 0x4f426e83e315e2 0x13f447081751eee 0x29544cb8d34827b))) (q (q (w 0x5d47c4813c87c7 0x1a1209ec4fd11c2 0x1a1631481759326 0x238a470cd270f55) (w 0x173c38f4925924a 0x22ec7c2888c92f7 0x233209ec13d132f 0x23c459dc89d0862)) (q (w 0x3daa09ec13d17b7 0x1a7c7b04c15833e 0x3e040de89788d3f 0x25e6447884d0e9e) (w 0x231a640cd071191 0x3a0a649c8c91f16 0x16642348b271d02 0x3e1c649cc9315f2)))) (q (q (q (w 0x33e667c88b0995b 0xf8c0e1806f10e5 0x21ce4648d23118e 0x21cc57c87d708d1) (w 0x33e47c38cad0776 0x23f425d89790d3e 0x12942cc84dd0912 0x2b32656c13d09fa)) (q (w 0x2b363cd8f1b1e4a 0xaec26289910d05 0x16e42d885b3087e 0xf9459387070be2) (w 0x1a0e42988c706ce 0x1a0c1b388730775 0x3c2c76e468390a6 0x21ce0cd81b91ee6))) (q (q (w 0x3c2c541816712fd 0x26d428388e90bca 0x324c1dd887308d2 0x12942cc84dd06ce) (w 0x1a0c64186ff0976 0x32b437f897909fa 0x137409e84a50976 0x129426e897919f2)) (q (w 0x2132234c13d0976 0x1a7c447888d159a 0x166426e848908d2 0x15da234c13d094a) (w 0x3a9c18f823d0b5e 0x9b440b87cf01fa 0x17cc192832b065e 0x19fc305870916ca)))))) (q (q (q (q (q (w 0x14244da86c50d7a 0x21343a78367037a 0x1a0e2cc888f1122 0x30ec4e285af12a5) (w 0x3f4095819900aa 0x173c5d9881d134a 0x1a7e1b388c5054e 0x634439ce111af9)) (q (w 0x254e2f285d70b9e 0x33fc0cc8d190e5d 0x8f407e8f0b0256 0x2ecc2bb881d134a) (w 0xeec153869f0b9e 0x15de1b388c512a6 0x1a7e037894f1e29 0x20744a9cd691db9))) (q (q (w 0x15dc0cd81b90b9e 0x1a0c42988c51192 0x15de26e84a50976 0x25e61a283070f9d) (w 0x9b44bc823d0ae9 0x1c245d785f30446 0x1af4292867f0c16 0x14244da8b750d8a)) (q (w 0x13743eb897986ce 0x21ca4bfc4bb094a 0x320a439c5e50bae 0x13f42cc857712fe) (w 0x137425284bb0d06 0x103c2048cad08d2 0x15de09e847d09f6 0x21cc1dd82a71175)))) (q (q (q (w 0xd9c2e789b51036 0x214445b88b1037a 0x129426e85770ea6 0x15de09e84bb195a) (w 0xeec1e78b071df1 0xa7c19288c9054e 0x269440e8bb3175e 0xd9c09d81a51c1a)) (q (w 0x22c442987a10eaa 0x25e21e7c4bb09ba 0x13742528409081e 0x20442f28ea68d07) (w 0x3d342e780cb087e 0x21443ca88571202 0x1aec318898d0d06 0xf3c77d85090d8a))) (q (q (w 0x32b425d84690aee 0x13ec252859909ba 0x268a09ec13d08fa 0x10c449243cf8afa) (w 0x15de3a288e888d3 0x1e82341c3e5154d 0x22da3a2c8b11246 0x2ae458648739efe)) (q (w 0x4f45ed4923835a 0x25e62e7882a827b 0x2a324bfca290691 0x3dd44634991877e) (w 0x4c41b28e229347 0x28a6218877c934b 0x2a0e44680930eed 0x214c3be819f0f41))))) (q (q (q (q (w 0x2ac2db4ab99cda 0x482566c49f1872 0x2e7a593c0bb01ca 0x3bf44294b6581fe) (w 0x173c40e4b9f8372 0x320e218846a97b7 0x216a649cdf1068d 0xe8427d494b9296)) (q (w 0x4f609e83a1873e 0x305439f81af0ec9 0x2bd444e419d833a 0x2a145348f0095eb) (w 0x1d7c195882694d3 0x32b64c38e0a982b 0x33e616782510e35 0x2e1a682ce1f1a51))) (q (q (w 0x33e41ab4d079a5a 0x8445f24cf986b2 0x6247bd873497cb 0x25943e247358866) (w 0x13142c085089a4f 0x18a447b89c90d76 0x128421f8b3e8b03 0x3fc5424b3f893e)) (q (w 0x51c0ec4d478426 0x23126cdc94317a2 0x2c8c5824bdb97b6 0x28060a18a00960b) (w 0x77270fcb9b03b9 0x39b63ff8e23828e 0x1f7e41987df1085 0x92a70fcf391c3d)))) (q (q (q (w 0x158c19382ab0272 0x1c4c1bf8381030e 0x1c1c10d867f0c62 0xdd474e8d9f0e22) (w 0x2bac0658e6d06be 0x142c1428bd3093e 0x227472d88971122 0xc0c6ef424b9132)) (q (w 0x5a412885e30aaa 0xd5c1aa83c912c6 0x8f42fc43279cda 0x5b474e835d0e0e) (w 0x16bc2d4832706be 0x205c78d879b0496 0x227442688971cb6 0x13743ef8e1f0a16))) (q (q (w 0x1a0c5058a548497 0xc9e46688c71192 0x15404885810315 0x1cdc15a829b03ba) (w 0x10c446a87ab0866 0x2be22c0c5990912 0x16062c085f987ca 0x3bec19f80390251)) (q (w 0x367c19385810356 0xd7c0bb837502e6 0x12740658e6d0a7e 0x13745e9849f15d6) (w 0x367a2c0ce1f0a16 0x9442f185550606 0xd541e4896302d2 0x16a42d78e6d06ae)))))))) (q (q (q (q (q (q (q (w 0x15546de81dc82d3 0xdd41ae8c8f13d2 0x16bc0b4816d06e6 0x92a0b4c52708b2) (w 0x92e3ef81690b02 0x7742c0c3c912c5 0x175c2f085b505b2 0x92e3ef81690496)) (q (w 0x387410785d91725 0x5a63ef81690496 0x34ca125c6eb1f05 0x8145a645a98e6a) (w 0xf2410885488e6b 0x51c0ec835493d3 0x1ffe3ff8a0b92ca 0x5b41ba85951b65))) (q (q (w 0x13ec1d589e90ffe 0x1f7c0b487e11826 0x7720b4c4fd027a 0x1f7c575849f120a) (w 0x2ddc5814b4d827a 0x205c3a781bd16ef 0x34ce447884d1132 0x30943418a031289)) (q (w 0x233446388531192 0x7740a38c0e9b67 0x17e62fc841a9c3f 0x6ac63f85a91b65) (w 0x13740958167010e 0x1ea434187aa8b53 0x18c43898bf70f5e 0x36cc28486c50d76)))) (q (q (q (w 0x34cc2d484850336 0x32c07d80210776 0xf246a386130946 0x2ea42088e1f0016) (w 0x2f4c5a684a50976 0x5a428587df0a4e 0x16a626e813d09fa 0xbc25a6ce2306ad)) (q (w 0x2c0c25786770e12 0x205c3a78d331e36 0x22744268e5b1132 0x36ce447889110c2) (w 0x31fc31881891c1d 0x131c04386b50356 0xd5c26e812b02ce 0x3d2c07780211b66))) (q (q (w 0xeec26e8b9b170e 0x231c4d1850882cf 0x320664088cc9347 0x15846408efb0a11) (w 0x28f435d89a307ca 0x50c26386b1131a 0x8f412549a38256 0x12ec69989a306b6)) (q (w 0x351c1dd8167094a 0x13ec1ff8411169a 0x16a421f84770b5e 0x5a428587df0b32) (w 0x59e26e813d09fa 0x64a125cd3515f1 0x382c78d81bd18a6 0x1fe474e87110cfe))))) (q (q (q (q (w 0xd6e447884d1132 0x1f122d4cf3903b9 0x11640ee47f99a0a 0x1fe609e87df0ff2) (w 0x6ac63f8f0f1995 0x4a42d580390dea 0x16a43fc833f0bd2 0xd6c19385550776)) (q (w 0x1374285813d0fbe 0x375c104831c8253 0x1f7c094833f85aa 0x31440ee4129827a) (w 0x36445ba88ec86b7 0xd742da823d0b72 0x259428486bb0e26 0x382c47445a986be))) (q (q (w 0x10fc60383e510b2 0x1424362867f0b52 0xd7c285835b1df6 0x129425d8d33064e) (w 0x5dc0b6835f0252 0x367c19f83bb02e6 0x1f7c0b3837506e6 0x137409e84fd0a16)) (q (w 0x82c2a3412982d2 0x367c2aa81290792 0x1f7c0b3837306ea 0x1f2a094c4fd027a) (w 0x32b452a4167828e 0x5de3ff87de82e7 0x5dc1e48c2b0a91 0x30ac2aa854482ef)))) (q (q (q (w 0xdd469383c9001a 0x304c1d5817702da 0x282c69341778fbe 0xa9c0328c9a864f) (w 0x232461287a10eaa 0x2fda19fc853103a 0x209c3d5875f01a6 0x1b14318843106b7)) (q (w 0xcfa2d4c33f0a12 0x214c3d08755034a 0x14244c7824a867f 0x4ac0a1833f1df6) (w 0xa2a125c4a51a66 0x8f402a8d231aba 0x3ec1ac86f50332 0x66c2d4819b0386))) (q (q (w 0xeec699824b090a 0x1374193800b1a8e 0x12ec2528c130822 0xb545828a9a8497) (w 0x15541058544864f 0xdd469383c9001a 0x304c0bb824b02da 0x1f8427d83ab0fbe)) (q (w 0x13f409e81690252 0x50c6724129932e 0x5de2188bda82d3 0x4a4125c46b124a) (w 0x5b40ec835c867f 0x151616a8d131b36 0x29a470180ff1a71 0xc9c37f8f0b0a8a)))))) (q (q (q (q (q (w 0x4f427e87df067e 0x2bc2094c1290dfe 0x2bba193c47708fa 0x4f43ef433f8352) (w 0x4a447e824a827b 0x16346eb82e48497 0x103c204856f027a 0x23f47bb832709f6)) (q (w 0x2322094c24b0252 0x4a209ec787036e 0x3dc0ec41298742 0x2852125c3231a26) (w 0x312419183250576 0x9c67842e5841e 0xe8614c83ba864f 0x1e422a2c3951aad))) (q (q (w 0x3db206ccded01b2 0xc46da458d89d2 0x39e23fcc4250b53 0x20fa47ecb250b86) (w 0x37ca4c7c78306d2 0x62a4cbc1871202 0x9c61a49a380b2 0x118648584609417)) (q (w 0x2ea428d8c2b18a9 0x221446d83ef07ea 0x19841e184610786 0x277a230c3051bd6) (w 0x39d439c80d3055e 0x146c10a8c0500e6 0x1540de832b11de 0x232c4e6876107e2)))) (q (q (q (w 0x221446d84bb1752 0xc146f586610786 0x37ac4428f3108c2 0x21742308661060a) (w 0xc146f58661125a 0x251432789de88c3 0x1941538e47054e 0x29a61b785f08c9f)) (q (w 0x2be6187830b1429 0x226c565cacb1195 0x22f2230c461160b 0x12bc3454b4d89c6) (w 0x20241dd4c05895a 0x382c1bf8325053e 0xba43174c258702 0xe041c1826f043e))) (q (q (w 0x195433a8597051a 0xa9c31688f713e2 0x3344129851a84df 0x30d61598be5052e) (w 0x329c19c82b51011 0x20a41078885186a 0x7e44934c3588c2 0x3fc07b86e298ff)) (q (w 0x332e1648dc8995b 0x1b8a678c2a710b9 0x346c4654d2393ea 0x38ec6244d3391de) (w 0x226c03283bb041e 0x229c2308829110a 0x20a466786e29aaf 0x351469988a708c2))))) (q (q (q (q (w 0x6b442e4ccf8912 0x2ecc4794d5d9196 0xacc15a8da1108a 0x83c404831d053e) (w 0x20a442e833b110a 0x126d9c8db08c2 0x33c44f3826f086e 0x23dc33a8db31016)) (q (w 0x23bc3f388d90316 0x1184465885d1aba 0x9bc6678d5684df 0x12a42e687ad1a66) (w 0x123446584a70956 0x351419d8489114e 0x3332667c4611052 0x2364137806100ba))) (q (q (w 0x23bc04887e71106 0xcec0718c491016 0x346c46584611052 0x123445388ef199e) (w 0x12a46a284ab094e 0x1eb446584890b9a 0x2c0607f8b0084df 0xc8458485c50bd1)) (q (w 0x333e52e86e2999b 0xc7c24f82f70b89 0x202465688a685ef 0x171644284611052) (w 0x23bc2ee80731a35 0x75c164821d1196 0x2024453831f041a 0x20a42e28321110a)))) (q (q (q (w 0x39a446545dd88c2 0x10ec6cc87389aaf 0x128c25d803d1196 0xa6413b8b05093e) (w 0x2b741648ca70bba 0x83410088ef03ae 0x229c2e2831f0642 0x118441488851012)) (q (w 0x3cc07c86e28b8b 0x1524570851a8bbb 0x30dc6b383c7064e 0x32b4453820f063a) (w 0x2b862308829110a 0x355a582c0951d29 0x1b8a570c8ef15c2 0x229c190820d1996))) (q (q (w 0x11844148ae11892 0x329c1598d1a9aaf 0xc8410088ef1aae 0x20a446585c515c2) (w 0x1cc61a45c588c2 0x118441485c5066a 0xabc4774ae1914e 0x15457089df0e72)) (q (w 0x229c7718ce30f5a 0xc9419180cb195a 0x6f419c8335194e 0x20a42e2833b0ec2) (w 0xb7c42e88cb08c2 0x1b8c10685c5066a 0x2d32570c4611052 0x15f44538ad91372))))))) (q (q (q (q (q (q (w 0x2b8428d88eb0d6e 0x232c1288253108a 0xcd4653832510ba 0x20a419d87610672) (w 0x17142f185e508c2 0x2cd256cc8f311de 0x10c439c889b0566 0xce419a8ca70876)) (q (w 0x171446584611052 0x36ba2e2cad911de 0x8cc4f04ad98296 0x19a6334818a95c3) (w 0x6f43d680e90ec1 0x232c2308829035a 0x17743d64b3590ba 0x124a2eec4611052))) (q (q (w 0x1a242c983b50886 0x348a1dac0610d1e 0x78c197876101c6 0xed61da86d50c76) (w 0xba402a8439086e 0x27c41c183810316 0x1afc33f86310d46 0x220c46c86c50d76)) (q (w 0x217423088290fce 0x9bc218889b19e2 0x32c59a85dd0306 0x110e46585c51016) (w 0x27e233809f142d 0x348a233c94d1135 0x87c144468f8122 0x18ec1b881e30686)))) (q (q (q (w 0x164c33886d31c7a 0x1a3c00485fb0c06 0xe0c1c082e902be 0x1a9c33f865913e2) (w 0x27c23384930d52 0x62c02a806100ba 0x1f9c44188d9030e 0x10c444d8cf110ba)) (q (w 0x14242e2880b0196 0x9bc22184370872 0x232c59a85dd0306 0x236402a83b4813f) (w 0x118441487e71106 0x10e406584311136 0x17740c1826f086e 0x27c431586a51196))) (q (q (w 0xe041c182e90c5a 0x33c404f88f70cea 0x217459a85c51016 0x162c12283708687) (w 0x1b842cb8e2909da 0x2cdc0f186050ce2 0x87c13286370c6a 0xba41a189e70cd2)) (q (w 0x27c433a83830702 0x10dc04f862d11ee 0x236422185090872 0x217446587e71106) (w 0x60c1378b350196 0x17144058cf10bba 0x22b44f588a711de 0x18445828592813f))))) (q (q (q (q (w 0x27bc2b1434380c2 0x27a1dac2410afe 0x27e2308829195a 0x11400e821f188d) (w 0x624146828b012e 0xba431886590316 0x199406683308887 0x23642ff86330bee)) (q (w 0xcc623087e71106 0x20a413287dd0511 0x27c2e2880b08c2 0x15fe22b8ab488cf) (w 0x1a2c27684df027d 0x2600486030c36 0x25c00e80450c05 0x2fdc0c4828d0516))) (q (q (w 0x7603288f7122a 0x17142308ccf1051 0x1e3461e44ed813e 0x70c0c9458b8016) (w 0x89c59b45dd8286 0x84c16986e28c37 0x27c1928321063e 0x1b8a31dc4611052)) (q (w 0x27c1908dc10426 0x285a332c4611052 0x45c06780d708e2 0x199419d8761022a) (w 0x10c11e89cd115a 0x884146828900aa 0x1f9c44188d90452 0x10e467884611052)))) (q (q (q (w 0x185c218889b086e 0x19f436085090cf2 0x171440588ef128a 0x23ca067c8cb10ba) (w 0x1f9c0678b3706d6 0x23bc1af852f0872 0x23ca06bc8cb10ba 0x143436842298bd6)) (q (w 0x33c06b855104ca 0x1b0428482290b2e 0x118431d89450cfa 0x17144058cf110ba) (w 0x23bc465852f0872 0x8f433240cf86be 0xc9419081f90512 0x33c377867f0706))) (q (q (w 0x202c678809f10ba 0x20a41af88ef0b8a 0x98459b40cf88c2 0xba42cb8dcd044e) (w 0x14241c18229064a 0x245436086750dca 0x1f9c46d80cf0cae 0x27c42e84611052)) (q (w 0x10e42e2880b19e2 0x33e47788cb0a5e 0x33c422836711e5 0xfd42ba40cf90ba) (w 0x15ec4798b79117a 0x23bc678885d1196 0x202c12288eb047a 0x2de447940d78b8a)))))) (q (q (q (q (q (w 0xa3402a8a35117a 0x35c2cb8b370442 0x21743f3824511d6 0x10e42e2880b19e2) (w 0x23bc46584311136 0x27400d87d8844f 0xd144938a210082 0x1f9c44182270692)) (q (w 0x199c48a8cf108c2 0x382c33d89f10cea 0x171440588ef10ba 0x27400d8bb4844f) (w 0x249c51086810082 0x22f200dc349068a 0x122423184df08be 0x1b4436985d3073a))) (q (q (w 0x35c47585970aa2 0x89c0f0801b048a 0x11843f3888311b2 0x10c444d84370872) (w 0x33c446589b509ba 0x27c433a8667122a 0x23bc42e8e0b0cf6 0x6a020c5c51016)) (q (w 0x220c02081df047e 0x245467884610fce 0x217470586750cce 0x6e2e2880b11de) (w 0x7e402a8bbd1a45 0x33c404f89271442 0x171440588ef10ba 0x1b8a020c4611052)))) (q (q (q (w 0x34dc2c3835d0166 0x138c3c488bd0296 0x10411e88f31706 0x26d426e801b108a) (w 0x232c218889b019e 0x202c4778cf110ba 0x6e699852f0b8a 0x3512020c1f913ed)) (q (w 0x3af4456826f157e 0x6c2528acb1136 0x3aca00dc09f1a66 0x12846668a81058e) (w 0x13b4759409d893e 0x33e58084a1093e 0x27c2308829094a 0x35e00d88a70b8a))) (q (q (w 0x27c00d80cf114d 0x33e2e284611052 0x19fc1c184430701 0x4cc304818683bf) (w 0xa242ff83310cae 0x220c46c824506c6 0x23bc678885d0fce 0x61a099c5c51016)) (q (w 0xcc421c82278686 0x182437283b503c6 0x195c48a86db0c2e 0x220c46c86510ca6) (w 0x239406b843b0fce 0x232c4778cf10036 0x1714405805d00c2 0x8fe42e832f065a))))) (q (q (q (q (w 0x14240af8e3d151d 0x186447b86c5030e 0xd405b81110c2a 0xcc430884390d16) (w 0x119c6ff860503c6 0xc840fc8133047e 0xe04192832d065e 0x1f9c44188d90706)) (q (w 0x27c42e84611052 0x23ac02e806107fe 0x35c3b0843b126e 0x171440588ef19e2) (w 0x236c0678ba91196 0x6c4538055110a 0x78c1988226816f 0x220c46c832d065e))) (q (q (w 0x35c21d885d0fce 0x17403088cb11de 0x45a088c5c51016 0x183c34580350172) (w 0x164c2fd860303c6 0x61a01ac05d00c2 0x2560668113012a 0xecc29b855b0b2d)) (q (w 0xd4346854f03fa 0x10e408880950bf6 0x1c4c30b89f1076a 0x19ec47b89150d9e) (w 0x23ac05b86750cf2 0x10ec030805d126e 0x232c3f3888311b2 0x171440588ef19e2)))) (q (q (q (w 0x35c20b88e50b9a 0x33c5d483ff0ec2 0x6c44288a711b6 0xfbc613403580aa) (w 0x1e2427288bd13a6 0x142421d87390386 0x23bc46584611052 0x2de06b801b114e)) (q (w 0x2e2c0c789f918b9 0x19fc1c183250642 0x259c0cb80b70d8a 0x20a402a80350f5a) (w 0x33c404f885d08c2 0x2ea42e2880b11de 0x221445388db019e 0x196470340358036))) (q (q (w 0x2dc0cb40b98cfe 0x33c5d4807112ce 0x6c44288a711b6 0x2e4362843b0e72) (w 0x202c04f8cf1006a 0x1184414885d0b8a 0x165a05bc8cb11de 0xe0411481118a66)) (q (w 0x23dc32a8675051a 0x33c442e81890c5a 0x23942e2880b11de 0x4dc19841178036) (w 0x38f44f3837101a2 0x18dc30281f90ce2 0xcb4197815f0642 0x23641c18381064a))))))))) (q (q (q (q (q (q (q (q (w 0x10e43b087e71106 0x45c47286df076a 0x33c5d4893711d6 0x6c453888511b6) (w 0x1b1428480b70f5a 0x2e437788cb01ae 0x202c04f88ef19e2 0x1184414885d0b8a)) (q (w 0x91c0044133806a 0xa2c4af80d1019a 0x19d447b89150316 0x24dc47581170266) (w 0x1d843f3888311b2 0x236c0678ba907fe 0x1bbc00d8885114e 0x2e436284390a12))) (q (q (w 0x202c04f8cf1006a 0x1184414885d0b8a 0x1eb446588ef01ae 0x4ec08b4009816e) (w 0x2bc2698845117a 0x2a04371878d14ba 0x2dc3d6800900da 0x142421d84dd0e72)) (q (w 0xd405c86c50dde 0x217446584611052 0x202c4778cf1013e 0x35c00d88a70b8a) (w 0x12841db809c8013 0x2425d833b1602 0x27c2e284611052 0x17a2004c01b114e)))) (q (q (q (w 0x2c24190401b85ee 0xcec250801b07b2 0x2473440358976 0x1b8a004c8cb11de) (w 0x1ce40e0814119ba 0x6fc3d687610f12 0x240d681bd036e 0x118441488cb10ba)) (q (w 0x276195837e8013 0x382a04fc0650fd1 0x77c37740b786de 0x35e27184c4819f) (w 0x76a08bc2b314d5 0xb4c6d841339656 0x57e07f87be826f 0xc7c10682d303ad))) (q (q (w 0x95c10c418f8642 0x8a62718852844f 0x131211fc35f14a9 0xce418f426f9392) (w 0xcc6107854885ef 0x29aa1a1ca590e45 0x3d43df436380d2 0x1abc265437181f6)) (q (w 0xece0068d86873b 0x219a1dac3e10aad 0xe744ad43d99e5a 0x2bc0cc44438276) (w 0x118e4ca834888bf 0x119e7628997106d 0x20743aa89e31c19 0x694706447190a6))))) (q (q (q (q (w 0x13b60a385a489a7 0x2e82286c4e90bb5 0x69454c453784a6 0x156e24781868aaf) (w 0x19822e2c12f1799 0x14222f5c63d0b62 0x24240c445fb89c6 0x1846119808e8c1f)) (q (w 0x209230ac0bb02f5 0x7a231dc8a90ba2 0xa22329cbd30162 0x19fc32c83830612) (w 0x277c18889f68cc3 0x762332c0651c8e 0xd646078735078e 0x23dc0c4467199f2))) (q (q (w 0x10941f78c208cf3 0x2cc16e46818846 0x1a3627284c885bb 0xd52347c2111655) (w 0x62c3c846a584b6 0x129c254868a8d4f 0x1a36098868c8d53 0x5c13482ef1431)) (q (w 0xe0c04a8113044a 0x1c6200bc18b022a 0x256211842507ae 0x1da208ac15509a9) (w 0xbe418f4225833e 0x80446b8da11cc6 0x62402a8a3e84d3 0xc94552867511ee)))) (q (q (q (w 0x3cfc3d5819f063e 0x23c4106812b069e 0x9a41ba878710b6 0xbbc5448eb885df) (w 0x9a6107826904ea 0x9a44a1820f1d71 0xbbe0a386f684d3 0x63a134c25104d1)) (q (w 0x22041348e63066a 0x9a6190818f8402 0xa5c66d827b1cc5 0x250457746af85f2) (w 0xa7c1c1867511ee 0x226419282970d5e 0x1d43d581a900f2 0x63c28f806b0e6e))) (q (q (w 0x1bdc46b8269058e 0x275a28fc85b05a6 0x94428f46bf98ce 0xb1c13483391cc6) (w 0xdfa0c7c18f0646 0x3e437b4017802e 0x147e1af8b4084d3 0x1b3e19a83391cc5)) (q (w 0xd52368c8fb06fd 0xc5436782510d5e 0x2a6a18ac18f062e 0x2e4c1078af70dfe) (w 0x4dc37b46af84ae 0xc540c78db70d5e 0x3dc07f86f6862b 0x1b4e2e488aa8d9f)))))) (q (q (q (q (q (w 0xc54477818f0d9e 0x79c0f282b6831f 0x1dec586876e856f 0x4ec42143158eca) (w 0x3a1442946e19176 0x1c6615382888dc7 0x2239cce190b89 0x10fc26547618b8e)) (q (w 0x1eb603989cc8f1b 0x1f1e0a987c71a1d 0x326a3ecc1c71a61 0x8ac49d47dd8656) (w 0x228a115c2570532 0x146460647e781da 0x95c15a8073182e 0x51c0bc480b8456))) (q (q (w 0x21160cd81969053 0x2bba20dc0650835 0x1b22433c2af11fe 0x3962441c52f0ec2) (w 0xc6416a888313ba 0x1b8a441c2d303b6 0x3bec3aa87a1034a 0xe044c38a9c8dc7)) (q (w 0x226e2e48008910b 0x3fc16a88a38092 0x103402948839106 0x10362e4884e80a7) (w 0x12fe5d484bf0205 0xe02456cecd1191 0x217a45ec85b1b4e 0x2262465c8f1054e)))) (q (q (q (w 0x34f43d048d99946 0x2fdc4e8841a91b7 0x1e7c153888491cb 0x1eac3d087950f5e) (w 0x23be642885291d7 0x1223d2c7a51185 0x265464948f38786 0x1df43d088b1155e)) (q (w 0x23fe41c87551142 0x23dc097855b16b1 0x16b4470455b931a 0x19dc38485f30ab6) (w 0x16b6274889b0cea 0x1dbc5e882d51d19 0x382c1928bb306be 0x23863c38e31054e))) (q (q (w 0xb8411e8b7b18fd 0x2a242c9835f120e 0x4d416a8bd11462 0x2a64233818b0256) (w 0x354470867511ee 0x1d9c3b9877f0eca 0x6743b6873d0ee2 0x1d9e260889b0ba2)) (q (w 0x1e543d3836f0b59 0x16b62e686750ab6 0x26ac3cc8c250f55 0x30943da49078912) (w 0x1bc431b87c30fc6 0x9c423985250b7e 0x58c5348ad70be6 0x156c30f870702ca))))) (q (q (q (q (w 0x17242e88907025e 0xdbc1c0822309d2 0x11cc3484525954a 0x29a456b85f304e2) (w 0x187c383816502c6 0x1e9c467812f0ab6 0xe0411185250fb6 0x17342e4836f154a)) (q (w 0x1634416416389d2 0x145411e83e11586 0x216a138c9c316e6 0x9c442c84738afa) (w 0x17cc2f8857b0b72 0x2d9c42d427189d2 0x16d428a85b910b2 0x2f440ab80b11d92))) (q (q (w 0xd7c1b4882d05aa 0x215c2ad870704e2 0x16b40b188110f2a 0x226c2e8815d09d2) (w 0x6020aec4c10b9a 0x11ec229847702b6 0x56e28a8ee7164a 0x32940c088071205)) (q (w 0x117422180b1014e 0x1e5442a84c1087e 0x123c265416387c2 0x19b430486b3030e) (w 0x58c2db82bb0696 0x20b409d815b0b82 0x95413b82750776 0x2a5473c816384a6)))) (q (q (q (w 0x145411e83e11222 0x11cc42c89c316e6 0x130444d84890af6 0x1744408815d0ee2) (w 0x173442b879510aa 0x1e5411e816284e3 0x122473c8e3307c2 0x145454a891110aa)) (q (w 0x215c26085d11022 0xeea0b1c89b0b9a 0x1adc42683b1013e 0xebc2a98807121e) (w 0x56c41685c10276 0x31e41418281178a 0x38cc1f081630ae2 0x14544888a951cf2))) (q (q (w 0x2044260889b0912 0x1e5442588550ba2 0x62204fc5cd10ae 0x214a001c13b0006) (w 0xdd44a141639c8a 0xce419a8e7b197e 0xa0e42a820f1726 0x51c11e8d250b49)) (q (w 0xb542448bd11286 0xce4715434b9136 0x1a941b98cbc88e7 0x18c474f874a88ef) (w 0xd2c6db86df0676 0x11dc1ba8bd11b36 0x20b416a828308e6 0x9c404f885902c6))))))) (q (q (q (q (q (q (w 0x2044425879510ae 0x226c2e884890ee2 0x27e0ae84c10b9a 0x18c44a281870f55) (w 0x108444c41638cfe 0x159c6b78d9107c2 0x9c2858943047a 0x7741098a85005e)) (q (w 0x130416a84890b4a 0x9c644d8bd1028e 0x23a43d488fb1289 0x32c0b186df04e2) (w 0x36dc1098325150a 0x9442d283bb03ba 0x2f444a1812b028e 0x13042448375178a))) (q (q (w 0x26ba0b1c89b05aa 0x23dc2c242719b2a 0x238419d8675063e 0x4ac13883bb0ece) (w 0x13040b187651462 0xb540f8809f02ba 0x1bfc27641639136 0x3b4c1ba8bc517a2)) (q (w 0x58c44d82d50912 0x21a0b1c15d0982 0x5e44d380270042 0x3902010c105038e) (w 0x71c01080bb0232 0xdd458881050096 0xfb2010c5d10912 0x1314263857d0d26)))) (q (q (q (w 0x129c24582f10d0e 0x142421884370872 0x172435a86c50e22 0x138c2e8881f1026) (w 0x5fc63a84fa820b 0xcbc3a381c71cc2 0x205c19282e903c6 0x10c44a28e0b0b26)) (q (w 0x4d402a8cf90776 0x18c40c3818b0256 0x12c41381050cfe 0x226c2608ab10e3e) (w 0x1e4413081f303d6 0xdd440f87b51026 0x27c0ae876d0042 0x862e88163103a))) (q (q (w 0x17fc1dd82a303bd 0x1c242fb8cf915ae 0x11c09581850cfe 0x301c55d86c50d7a) (w 0x123406e848f1552 0x2074271802101b6 0x7cc0f5889b013e 0x1ed4409879104c2)) (q (w 0x58c3b68375103e 0x186a010c15d0ba2 0x15f4023c59707aa 0x19240ff8001049e) (w 0x87c31986350c82 0x382c33489e706d6 0x18b44f882a7128a 0x3760c588f70cea))))) (q (q (q (q (w 0x46660985951cf1 0x205c384823f0ce1 0x2aa409584310d7a 0x414318818b0312) (w 0x2d5444d881d09c6 0x174440a88210912 0x46428a8825104e 0x12245aa84c11136)) (q (w 0x20720b1c5d11042 0xa9c0ef8105820a 0x207c3da88130f22 0x58c1dd88270ba2) (w 0x1ffa0b1c5d10f22 0x19fc1e3838106be 0x35bc02c86df102e 0xa7c15a823d0e3e))) (q (q (w 0x142c14d829d104a 0x464102822b0e6a 0x15440a88211136 0x17442448b55104e) (w 0x2d0c06d81868233 0xdb428781e31436 0x1964318838106d6 0x209406dc1050cfe)) (q (w 0x204c2e6889b19aa 0x209c153881f0f6a 0x4162448b550ba2 0x1ed440985cd01b5) (w 0x36e15385d1103e 0xebc209840f1a81 0x2fac4938147014e 0x8f40ec85b70fca)))) (q (q (q (w 0x14546c28965100e 0x7e410580db0c76 0x1841538817020a 0x209c08c83bb00ca) (w 0x226c260821b0aaa 0x2054410848916aa 0xb3c35240db8ba2 0x35ba082cc130a2a)) (q (w 0xc9441383831406 0x8f428b8479053e 0x1ffc66c835508ba 0x142c28a8825020a) (w 0x170c1678c1317a6 0x15406d8bc9140a 0x1db45aa881502c6 0x13042e884890f22))) (q (q (w 0x375c5c940db9136 0x46637f820f020b 0x14b405682f711f9 0x2b0c54d85a50fca) (w 0x834711416385aa 0x145449d8bb91da6 0x226c16a84890232 0x8bc0b88d9a8233)) (q (w 0x36dc5ea8d9d0e66 0x1e9c6eb80571726 0x173424485151da6 0x5c602a83951136) (w 0x323c15383730f0d 0xd7c0fc8209124e 0xb543e2421b847a 0x2c8c2f4421f9136)))))) (q (q (q (q (q (w 0xbe41808d631616 0x414104853b1cf6 0x1a9437f821f06a2 0x15408c83bb02e2) (w 0x149c44d82d50912 0xeec33a88e08233 0x1d940c5820f11ee 0xc7c71180cb1da6)) (q (w 0x226c16a84891b6e 0x226c0b181191bae 0x226c0b181050912 0x284464741718912) (w 0x86c3d3421f845a 0x1abc06583bb148a 0x4140fc821f063e 0x5c45e88a89047a))) (q (q (w 0xb540b185270232 0x226c244802101b6 0x27c0ae84c10b9a 0x17a47088bf48043) (w 0x82429d8d9f0b86 0xbc3dd40db9bae 0xc7416b81058a8e 0x360c73d83210aaa)) (q (w 0x46606d8dd7107a 0x58e2e8831d101d 0x109c38983e1154d 0x165c41980550dca) (w 0x1ee4153843101ba 0x30da0b8c57d1076 0xeec4048273064e 0x14e441c80cb02e2)))) (q (q (q (w 0x203c2f4854b1a86 0x210428588310ba2 0x16ac42182610a2a 0x5c62e6883f1136) (w 0x226c16b85e10209 0x173441f85d1101e 0x203c0b181710642 0x158a082c7930ba2)) (q (w 0x1c4c0c580170086 0x1aec33f86310c32 0x138c41a85090d8a 0x1d2441d882f0f72) (w 0xc9400bc57d1072 0x464082833b1bea 0x210426085d1101e 0x1e4c285889b0a2a))) (q (q (w 0x27c01085cd107e 0x41601088430912 0xcec6fa80171085 0x142c3c9809f064a) (w 0x122444d85151082 0x8441f85d1101e 0x1fc406e40178b9a 0x20ec3dc85cd0ba2)) (q (w 0xb5c3dd41638776 0x203c0b180cb063e 0x58e44d87930ba2 0x13c434181df0dbd) (w 0x20bc3dc87931066 0x142c0b182a71076 0x20fc44d85151082 0x5c42183bb0b9a))))) (q (q (q (q (w 0x41410782130a7e 0x226c244811904c2 0x1744407809f0982 0x5e01085cd107e) (w 0x110424981851575 0x18402e84370872 0x1b1435d81df0d46 0x20bc3dc84e30a12)) (q (w 0xa9c2a083b11076 0x20fc42186b70776 0x4162e8880f0b9a 0x20d419d89350f75) (w 0x150c1098839020a 0x226c2e8880f0f26 0x4162e6883f0912 0x173441f85e30d6d))) (q (q (w 0x20c469d85d1101e 0x203c1078549078e 0x4662e6883f0ba2 0xa9c27880cf0b2d) (w 0x20ec41787b90f26 0x129c2548a3a819f 0x20e427185fb0bda 0x1b043848c2506d6)) (q (w 0x1bbc37686e70cfe 0x174440785c90b2e 0x20bc41885cd107e 0x56a0b1c843054e) (w 0x9dc13a83af0b82 0x2104719857107e2 0x20f4418857b0afa 0x58c08c83ba82b7)))) (q (q (q (w 0x152c244884302b6 0x4142aa85fd0aa6 0x203c54a85cd107e 0x46644d84c10ba2) (w 0x83c6688c6719c5 0x106c1f08e3282b7 0x15f434c84911082 0x13c406781df01ba)) (q (w 0x20cc0ad83bb054e 0x15542fe82610232 0x210c54a81050a96 0x1ee4417883b002e) (w 0x203c41f876f0f26 0x226c2e884890042 0x5e04f815d0b9a 0x1e9c2e68e451189))) (q (q (w 0x2a40cb40218b9a 0x35fa04fc07b1302 0x239a067c07b14fa 0x862e6889f0042) (w 0x37610b8ebf127d 0x4167a685a11539 0x264c4e48709068e 0x138c4ad813b0c52)) (q (w 0x57644183208233 0xf0c22c80f70945 0x384410f832282c7 0x2a2413a82d518e6) (w 0x5c670e80b117a2 0x6ac0dd8dd9145d 0x2a120ddc19b0e46 0x37210bc031005e)))))))) (q (q (q (q (q (q (w 0x242a10dc207041a 0x86c191422f842e 0x86e75282d5045e 0x151a117c0291d45) (w 0x8fe70186ff0bc6 0x98613a83391bbd 0x4ac5448bd11422 0x251433a88f70aae)) (q (w 0x69411f893b0776 0x3e43a7888b0f36 0x85c54280ed01fe 0x22641178db7064a) (w 0xdd43bb423f909a 0x22743c78ae5178a 0xcec4478ddf1856 0x85c00783350bca))) (q (q (w 0x81c4268db7064a 0x16ca138c21b047e 0x84c13886ff0bb2 0xb546db821b047e) (w 0x36940b881e68437 0x218c10d83350bb2 0x241211fc22d1126 0x1f2a138c13704ea)) (q (w 0x3cac3cd4273826e 0x249c3e58eeb126a 0x8f435783bb054e 0x218c10d835f04e6) (w 0xc7c0fc884d1132 0x1f2a141c2d5047e 0xc7c1418301920a 0x8fe10d82d5047e)))) (q (q (q (w 0xc0417c826104e5 0x86c11f8a851726 0x9866cf8920847f 0xb545448275043e) (w 0x5c2139c2f9045a 0xc7c29381dd0bb2 0xb5418f8e0305aa 0x7741c98a9a8507)) (q (w 0x250c482830183b2 0x2a6c7018a228697 0x23ac74387a087db 0x3a147aa440f8f2a) (w 0x195c304840f0316 0x15b42118055051e 0x7e41dd825b1c02 0xd7c0658b930d5e))) (q (q (w 0x8f42dc80f301c6 0x7740b88271026e 0xa0c1a583ed0a4e 0x149c0ee81710bb2) (w 0x86c11f828307da 0xc8c1398bd082e3 0x2e0a10dc2d5063e 0x1c5439d87170956)) (q (w 0x373a11fc72f0e46 0x57418e427386a2 0xa0e03b819882bb 0xfb607581c50325) (w 0x54403a80f90331 0xebc5d48b64881f 0x81c19c815c8827 0x9e629582788883))))) (q (q (q (q (w 0x1bfa130c261191d 0x11de62184551d52 0x37223cc2a71cf9 0x172c230447b840e) (w 0x123e0768e5488c3 0x3c12248c333153d 0x50478144938016 0x132e0058c3e8953)) (q (w 0x3dba276cf2d1855 0xe8c4c844f189d2 0x143e0d287dc89f7 0xeca28bcf2d15e1) (w 0x7445cc41f783ee 0x149603d8d708767 0x162a27dc3a709f5 0x3c401a455b81ee))) (q (q (w 0x15b625d8daa806b 0x27ea2c2c14513fd 0xf240ee458b878e 0x11546fe84a3029e) (w 0x316c63389cc8b1b 0x96c7a581e68b2b 0x16ae098877c8b43 0x1dba2d6c0d50ea5)) (q (w 0x137427984d71316 0x8441f45bf8982 0x1c142da46198b9a 0x3a3c77987548c37) (w 0x2ecc0ba86768c3f 0x10fc263463386ce 0xd9c342895c8c6b 0x19262c881088c83)))) (q (q (q (w 0x19c63a980d31035 0x305a341ce6702f9 0xeea342cc03046e 0x4ec6c746919776) (w 0x1a964bd87328d47 0x1bc66f28a8b0311 0x1c5622c82d90b6d 0x22fa3b3c00b00fd)) (q (w 0x11a423547018e02 0x1e3e4bc88e688d3 0x20fa3e1c2b31a15 0x2eba3eec80f0b9e) (w 0xd9c26947f18616 0x20d6072811e9013 0x1e82449c913164d 0x13420a48e19c2a))) (q (q (w 0x23ee271889c91d7 0x240e3d580651131 0x214a483c05512dd 0x39405a49099012) (w 0x1dbc1b788469217 0x23ec446492193b2 0x24d60e18ed891f7 0x372a49fc3671555)) (q (w 0x15e24a0cc49186e 0x1efa13cc56f04f2 0x53c3df494d9ad2 0x66c0dd894c92f3) (w 0x1c8c0da87710356 0x1f5c28441b590a6 0x214c0d9872e8377 0x127a0d9ce510efa)))))) (q (q (q (q (q (w 0x7742db47d78976 0x127c26a8c370152 0x14224a6c45515d6 0x9b42ff497b9c92) (w 0xdfc11185f315ae 0xfcc5d445ff8702 0xaec62186ff129a 0x24bc26a812b068e)) (q (w 0x253622a887911a2 0x2ac0ed8ba91b55 0xd1c0958dfd152e 0x17c42dc85b50576) (w 0x234422a894d09ba 0x2536384899310f2 0x1e32e80070765 0x3c02135c3d304d5))) (q (q (w 0x8f46c843b39b6e 0x197605d882887a7 0x20a62f9866f0691 0xb5c22c81631a91) (w 0x128429e83209303 0x4824c8c0f10676 0x1dba17dc12705f6 0x378c41b812f1be2)) (q (w 0x1ddc1b2884c825f 0x269e1228896932f 0x27463a9832b10a1 0x206a0d4c1a910cd) (w 0x67c3c348679c7e 0xf4c1ac419f8f56 0x278e32d8f3087a7 0x250a4f5c33b1c99)))) (q (q (q (w 0x142213fc27f04ee 0x1aec1c0837f04d6 0x18a447b86210cea 0x296c09449ef86ca) (w 0x27fe0058d0293f7 0x100e20084030ac1 0x158616b80a9135d 0x892502c5151d91)) (q (w 0x127a4b9c36512e6 0x309225ac44d096a 0xc324c4c5091312 0x6dc3a54a17848a) (w 0x1df250cc73d0eaa 0x2c541a44a23835e 0x28ee07081d8945f 0x87a52ec5cb1021))) (q (q (w 0x168c6c8421f84aa 0xf944e486db098a 0xa3c114884d0ca2 0x216428d885f1a2e) (w 0xa4c53f83bb043e 0x76410e8f1703f2 0x1544258855047a 0x13042cc8a5d1416)) (q (w 0x296453342298332 0x259c78c8d190e46 0x34bc7a587be8b47 0x21546d0825515b2) (w 0x3f419c832094b3 0xc84191819314b2 0x259c07e8bbd1a32 0x296450587be94b3))))) (q (q (q (w 0x3f410d8967177a 0xb4c10f835c94b3 0x296401487bf043a 0x60210fc96710aa) (w 0x11d4062841309f2 0x184c6b3811d1a5e 0x9dc68c87bf0b42 0x96c16982c7069a)) (q (w 0x8a44288ce10f8a 0x64c42e821f0b46 0x215407e89670436 0x53c52640c59096) (w 0x87e4268a6708b6 0x8a642a83711bf9 0x96e42785cd10ad 0x1454163c96b1351))) (q (w 0x1efc4bc822904b6 0x1a41a1422980d2 0xd0a23ac00b14ce 0x213a10fc21f0452) (w 0x334c12d42298b9a 0x12dc0290056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943669410329915171187442776304508942),(2,31738066279019207557824551),(3,18943649122957368540276134029824450600),(4,1982578),(6,1026919682631073927),(8,1026919682631073939),(10,80274013601808),(11,5829734127279257632800),(13,73148572348830995663216790),(14,8377647825138995449960361045000223),(16,69521278372114502424944672),(17,126455515504777),(26,1089997568090759321),(30,109412682498185),(31,2535548817783202240660741470543901),(32,50475051297868320851886094),(35,7464206541237453734074509424951330),(36,1753174),(40,111611974123661),(41,111611974221965),(51,1582191371073917348503010435743750),(73,12765583798204147130397),(74,1026942225639661710),(78,11806208974138932199449),(79,932341340871843987),(91,96718677764131256539545629),(92,1072111387911702669827462397966),(94,64383048328715367900954771),(98,7932942225441410990144),(99,534854175943384603354314457224),(103,932345739924988055),(107,12765709902292852555850),(108,963870386419859479),(109,601708682934581270278743359655),(110,1035941725427007655),(130,517286689366230118061172669833153459150879),(132,8707921672962785788108),(136,13577312604388663361575),(138,66499000698567076326113426),(139,6530935627143310860352),(140,2535585955985303143781221217329166),(143,55616380669045303061651592),(146,569517102945257196904988704902),(148,1094496220117393614),(151,8043618172539943247899),(153,62569069307998211073687698),(155,842273747041968275),(158,85769423691809),(173,571996610354788220889556443309),(174,102816686727334),(175,968374535333232704),(177,8966158069548157690003),(179,7600900817820719300686),(180,7932942221043364503687),(184,133603213631566),(185,309519165923766780676683456544),(186,1032515439619671655611281924127),(187,126456051933263),(198,12215115830),(199,102816619552880),(206,86871888822305),(207,711654510548230177),(212,34155069282443883503108113),(213,10604380193),(217,10470162465),(218,932345737843834913),(220,83572547919905),(221,12987192428367373336655),(224,824246153520562329),(233,13825622150),(234,1058466873409659027),(235,106663836270726),(236,106664104706182),(237,106664641577094),(238,15234908294),(239,71946493676246668789299004826024402958),(241,14905419600110310195234),(242,106663970488454),(243,106664238923910),(244,106664775794822),(251,8412526041763293757582),(253,8523413693231168536719),(255,10847144912192706764806),(257,792729753027223687),(266,8523413684433464967302),(267,1094484123408851079),(268,8486322025257252274310),(269,1094477526070411414),(270,968376736571383955),(271,8966176086142468874304),(274,11806208973589243486237),(275,71032878246906568029356166),(276,14362140736),(277,1058448728514699406),(279,1094477526070321287),(282,64987400553562886739443847),(287,5756068777311416483856),(293,64986920965243517535608998),(294,18777373921608059592012769921887248418),(295,10994736881380184383498),(300,102266259734699),(301,8966176083392615997504),(302,128655344107691),(303,128655344124075),(304,8965928365623847772328),(308,824246153117843568),(309,3166841946426044110890936057734487742502641690),(311,1878051628255952970),(312,842273747243294867),(313,66195846811884692344004763),(316,1058470170803470504),(319,1094477526070567053),(321,932332544376094855),(323,1059696320886729280101571313679),(340,95667176218673),(344,2271877479334687806636249575604240),(347,873795646167072902),(350,1040455772629491847),(353,4317051569788667977746),(354,11289920815357093109778),(355,8966135553749513560128),(365,837769598330101906),(366,1089987120515678387),(367,1089973376486105234),(370,4685689757393953241241532473016346),(373,819708462857895969),(374,788217906391629969),(375,842259452384034928),(376,63140865383266934065693321275441217602),(379,100617260703894),(381,7969808679346279465096),(384,8965959893569951121542),(390,37781330205429361757511722),(394,856720400505552597449374777372),(397,828762947891413043),(403,824254950485975175),(404,1445724207648178236),(408,1040455772025577647),(411,720663362091032723),(415,10551893430268634284049),(421,8965964399369407094918),(429,708156714425885718883279953952),(432,11806208973589042167833),(433,5866708704410970218560),(440,118208171532352),(445,8634008573885799587975),(446,1040432130981044275),(462,1292583126337929242),(464,96768432914478),(473,73450729886136926427529366),(474,1049465170907430987),(477,1425454),(485,963883583378350214),(486,1035941177416278150),(487,896306371543924372040243961903),(489,896325414855913103338613989455),(492,14497112150),(493,71032730821593108833255558),(494,1094502817254269082),(495,7969898772231695442056),(497,309519165923766794971609792538),(501,7343049349592778218679346689310730),(502,968361341395083409),(507,119860593524939),(508,128656686547147),(509,70730646931632093517693062),(510,128657491869899),(513,199018786078797),(514,17780452848009533727295386665674227718),(518,14362239040),(519,8080516178032161185927),(521,68916704772860842274644103),(525,12322780866295170981919),(544,102816619503751),(545,27506087995559712257204238),(547,309517351944682983435171766286),(548,12470512451469814947858),(558,981902380739747986),(559,806231754541260942),(560,1982519),(561,1292566082363932698),(563,86446239720617418101612566),(564,126457663111265),(565,126457663111246),(566,100065222451254),(568,539796869009287016404792639519),(569,1094501715594895529),(570,87420772081728),(571,73450877604221746274427030),(572,8633913931764177690667),(573,8486434619646251688071),(578,465519862336850895076083253388),(579,73752592536779443454320793),(583,100615582834718),(584,100617461899411),(585,8486470650642897944723),(588,119310837670039),(596,824246153520504977),(600,247614909629780805311978291224),(602,1094492921246458006),(607,564566249666992866259488620678),(613,8486488680436113793171),(617,2398346975798534291481),(620,8117553796212875042963),(630,118761685827751),(632,37782879876059936313393181),(634,2028478672963555933725056765018140),(637,118210990121095),(638,14832844956),(639,1094495120471548054),(643,128658296979562),(646,1032515441575152628214060523546),(647,2398324453952106733582),(648,194621209362531),(649,118211795427475),(651,8486475169637500305608),(652,16242229475),(653,16242262243),(655,1292637001266692128),(658,579425459663930110099156361350),(667,1058442131310518414),(674,16376553667),(680,1621353597059530792),(683,10551929459065653248025),(685,8486470661088258408595),(686,7708172341677700124820318760296474),(687,932345739992227975),(688,8966158051953823932563),(690,20771479611373918284407259527203119136),(692,1022604971449958754996294475818),(693,1094495670428459155),(694,1094495120403931271),(697,8670987641972487217325),(699,856725237389422652494229135419),(703,8523382168583599734931),(704,1044962121572802695),(706,986375740105891990),(707,127007485730951),(708,277331515939561726010775109666),(709,127007485976711),(710,601708682971515293573735243926),(711,15906717868),(712,15906472108),(713,122406174417886809864421391),(714,8523413693780991590574),(717,1094503917570875561),(722,8966135553199758000274),(723,4612203982417885093917),(724,109413756493959),(725,702614324535320603),(726,8043465012764586795031),(735,542278794823679445675146977338),(738,10551947467966604615705),(745,1751962934055714870),(746,14362984534),(749,1032515441575152628765896966170),(750,842260552030011537),(757,1099007516057681975),(762,68916704736828746720600217),(763,14351864145614343323654),(764,100953939450947229094297614),(765,12987070831177367224352),(766,837768498281513018),(767,64475265903537215234865257122017591328),(768,950361788171845811),(769,15089733908562725388294),(770,15089887040847405711394),(771,86742825904327642453377050),(772,3514655),(773,3547451),(774,37782916774058281973399612),(775,19647110820264355939172366),(776,6826056503580221866120),(777,118211594018951),(778,66496823744058005826723980),(779,3449113),(780,69521278372129900352692256),(781,9003105598140916899991),(782,3318043),(783,711654513232322591),(784,3416349),(785,8670987648569691291822),(786,3547421),(787,3121439),(791,247605237042488134778759692312),(792,3547423),(793,4928935048016985983930494062166047),(794,1558361475721682970),(795,14794739135668052885538),(796,1801502529956790326),(797,128657223237738),(798,129207851728951),(799,3186983),(800,601676641603635984366515249166),(801,1271288134118283426971757827006145081196797986),(802,3350823),(803,968361891486376071),(804,8670987648019868516524),(806,3350827),(807,34155069282441135797829663),(809,8965991420967037132934),(810,3481903),(812,3547439),(813,118761685901447),(814,56826413324833400894414988),(816,130868618297737561342558240),(817,3383607),(818,23878683261842879380979743),(819,3383611),(820,14508844018487257410486286),(823,3121467),(824,8043600154838469697559),(825,9798991939),(828,1860004240370647054),(831,3547457),(832,69823878784447326914625678),(833,66497783078335928956305556),(834,1040455770481967273),(835,14647165200672710262850),(836,14942313105852063088706),(837,15052993570294320398402),(838,12765583798203610259485),(839,1040445325121503367),(840,842268247806033966),(842,3383631),(843,3481935),(846,282280555275775397087943393298),(847,7932973746240823222417),(849,104576031409769848825667615),(850,126456052187152),(851,86444911428887246354432014),(852,123314123386405015691821122),(853,129206173704365),(854,2842945),(855,73449143452635238231269527),(857,3514715),(859,1044962122311065775),(860,9798991973),(863,8523413676186657964167),(864,3514721),(865,86871217586206),(867,1094493471136465043),(868,126453636186214),(870,70730683775565250262589585),(871,118209782145136),(872,19647258430245742634549270),(873,14362239088),(876,113810661818503),(877,3416427),(878,1058449279075877039),(880,981886980864598043),(881,10604445729),(884,10604380190),(885,32342381650910976496230442),(888,86446239720617418101612558),(889,35365286459720864111280180),(890,9664077871),(891,9798991984),(892,85771705958428),(893,128652659441770),(894,15369126022),(895,15705358563),(896,1053962167894270027),(897,37782326473739374294351901),(898,102266997989527),(900,3416445),(901,37783211994004011390222362),(902,1094493471136735379),(905,3383659),(906,1094498968694907027),(908,11142342363015744405542),(909,1026919683100868776),(910,133605831139541),(916,118209782366361),(917,73450914551752541345202310),(920,810742502202146832),(922,127006881996969),(924,37782289539703984942719001),(929,83572682702872),(930,708167594758010030823435526176),(940,810742502202212376),(941,8486186877131357364311),(944,1982567),(947,927828394523099279),(948,11806208973589243494429),(949,1094495670428213395),(966,1558361475654434842),(967,15436529788),(974,117658348314654),(978,15369224225),(982,1040449725315539089),(984,968387730009694353),(985,1094495119531794579),(987,100065357119542),(989,102264380375098),(991,9798991936),(993,113261577363629),(994,1053945129088696474),(995,8634062628076712738963),(997,113259496652878),(999,52174511276858908223245567086349860904),(1000,119856566419546),(1002,9798991968),(1003,118211594100886),(1004,65289410557456870878118033),(1006,126456320933946),(1007,13825949754),(1008,133605831188693),(1010,133605831123122),(1011,100615582834774),(1012,23879015370781403396653070),(1014,98967590600828),(1016,96718677547955176427749399),(1019,1044962121035997319),(1020,932346290217533575),(1021,10552217703737335218207),(1022,1089990971155439762),(1023,8965991421517195616390),(1024,1053962174002225353),(1025,1040450275608486035),(1026,1040449725315375251),(1027,127008761307337),(1028,37781330205429360616488985),(1029,73148683038287243408384145),(1030,824246703410593939),(1036,3732416480631746550397719739105311),(1044,37782916774041237999403034),(1050,64986551913254707258335368),(1058,87421241901089),(1075,8043618185727237677083),(1081,126458468417626),(1089,102816619585687),(1090,309520072249192106574746091552),(1097,4624921765511848427887129443590280),(1101,1982551),(1103,126458468679770),(1105,1982678),(1107,16242229462),(1110,117657945636953),(1118,1441237650182111264),(1125,8321900591),(1132,113254932553775),(1133,119857371389982),(1135,842261101920067731),(1136,927828391099752463),(1138,23879015370789649801011222),(1141,8707854107422428995729),(1143,85770296361021),(1145,127007486173270),(1146,1094495120471548102),(1147,3383583),(1148,2629919),(1149,981897974974750798),(1150,601707776203323071161389383848),(1151,36225803781355591934204458140615196704),(1152,10551947470165694996502),(1153,927828392173494287),(1154,103366643605651),(1155,10552181678238582693913),(1156,37782473903561930608689177),(1157,64987511238522682488291475),(1158,837722313356206107),(1159,1094503917638443206),(1160,127008761110697),(1161,8412692696941886718105),(1162,3383599),(1163,8486484160886587252763),(1164,2892063),(1165,1035907086716551265),(1166,126453501706337),(1167,86871083065374),(1168,102265050898493),(1169,240188176272918688670088126495),(1170,15436529776),(1171,19647258394225192691089440),(1172,1058466873409683663),(1173,100617260548153),(1174,127008023109834),(1175,1094495670428688586),(1176,27808651527886044909617183),(1177,34156139382775536758947882),(1178,824246153520488583),(1179,129206509478030),(1180,118211392708743),(1181,1058448728514674830),(1182,1094477526137757846),(1183,37782916774043986778521632),(1184,8523269561548874834054),(1185,1094478076094898346),(1186,11806425149669892284448),(1187,981870488190722141),(1188,2482463),(1189,85769423659067),(1190,8458366513103154531687713296842811),(1191,87971601735822),(1192,282280555164973319511150526504),(1193,7932924198398517813393),(1194,79172421296192),(1195,1040450275608043655),(1196,11806479192865420779552),(1197,10551947470165694996494),(1198,86441775180659589822799886),(1199,11142315338119512449038),(1200,7600878300365559554063),(1201,1044962120431952007),(1202,1094481374629748870),(1203,968374535870169230),(1204,1094498968695120022),(1205,1094498968963309715),(1206,14508844018487257410519054),(1207,10551974489564368805902),(1208,837771247731761298),(1209,19647221536763092773609498),(1210,7490080713748104462364),(1211,19647258394216945615552526),(1213,8276094665860160089353458796740640),(1214,6863017558368784269427),(1215,19647258443769736394440730),(1216,8966171580347039801491),(1217,117657543163990),(1218,9798991996),(1219,3121473),(1220,38385393618872764366095698367854641184),(1221,707150362641645626),(1222,3383643),(1223,8486340029207381065789),(1224,8597223188624259342489),(1225,3416379),(1226,2580767),(1227,927827290380279867),(1228,1094477525197996179),(1229,34154552733070276633559054),(1230,716150962276384814),(1231,7822338331541016559750),(1232,14765744323),(1233,10551893412126692392977),(1234,27808651491859996669722653),(1235,8634004010904221769771),(1236,14362787904),(1237,117659959279646),(1238,14362787964),(1239,1040432131183337622),(1240,14315123807345938333762),(1241,16309330098),(1242,29319845722916825407553568),(1243,986391133402873998),(1244,986407080079843475),(1245,968374535266123910),(1246,14430003350),(1247,932341340804694166),(1248,16242098240),(1249,1094504467595583658),(1250,19647258394225192422604814),(1251,986406526632845459),(1252,3416411),(1253,1094503917571162290),(1254,127008023109774),(1255,118211393167502),(1256,981868287690743863),(1257,8080642278820653785222),(1258,1044962120432017583),(1259,1040432130981970062),(1260,85766269542459),(1261,932325396946477086),(1262,15503745190),(1263,19647110820264355939139598),(1264,8929061902373466005673),(1265,1040450275608486082),(1266,16309330130),(1267,14508844000472858901004302),(1268,1040455773166362759),(1269,127005875183751),(1270,842274297670262931),(1271,390660774542806199975480254115423709274138),(1272,3481969),(1273,14631010397),(1274,127007485706375),(1275,19647110820272602746191886),(1276,118211392684167),(1277,8966113033551817031834),(1278,118211392954503),(1279,8966153565948462940307),(1280,968376734893449369),(1281,2974017),(1282,1094503917570711699),(1283,1695939),(1284,37783211921949166198521888),(1285,1089990971020664967),(1286,720663362091008147),(1287,113809588076679),(1288,102816753819802),(1289,1445688469694595098),(1290,19647258443769736931311642),(1291,37782879758955350617096239),(1292,85772107784216),(1293,2170465435547780508135207559380998),(1294,102816283836477),(1295,11142315338119445266446),(1296,19647258394225192691040270),(1297,702614322790277145),(1298,986375739971518560),(1299,1053944579131490446),(1300,85769490915356),(1301,6863008486290155315225),(1302,990912328639144095),(1303,37783211921946417352228890),(1304,842272098311438490),(1305,1058466322848465038),(1306,129207314800782),(1307,13825605729),(1308,1058448728581857422),(1309,7158106903557029683334),(1310,3481963),(1311,103915594293390),(1312,96218677321870),(1313,11585073225236054728730),(1314,14206428078128464511811598),(1315,14698438810),(1316,96768164479022),(1317,824246703410585742),(1318,1058466323049865370),(1319,7416487435123968778406),(1320,95667175825457),(1321,79169199677487),(1322,14020088508102268911676),(1323,972895730905194646),(1325,1094495120404332698),(1327,1040449725315760270),(1328,702630265642000443),(1329,118211594215559),(1330,8412710711340798935190),(1331,716152614697943104),(1332,14020088509750529499165),(1334,118211594494102),(1335,986406526565638286),(1336,99517681959056),(1337,968389382498336903),(1338,837728358858350635),(1339,29319845736439718850330655),(1340,986402131606552718),(1341,968389382498762887),(1342,113812541137055),(1344,8486326530506415587462),(1345,856720401243413320762238025787),(1346,1094477526070509718),(1347,100617260679225),(1348,1094477526070542490),(1350,8412683683694915035271),(1352,1094498968963555482),(1353,8154384215269987958920),(1354,133605830877365),(1355,120410617782426),(1357,1094498968359362743),(1358,14020088509750865256508),(1360,512550096525354522710328467478),(1361,8634067138824709456076),(1362,11806479192865420607517),(1363,13356005721448725102666),(1366,13355924648406880313355),(1369,68916704768358342830153928),(1370,1040449725517127830),(1371,12765709902292852490266),(1372,10604478497),(1373,29319845736440270149648410),(1374,788217356233130129),(1376,120410416455822),(1377,1099011914909311159),(1378,100065222598710),(1379,932347937874485393),(1380,932333094467453073),(1382,73450582442805770187129014),(1383,73450914556265487358607560),(1384,10551929453568162258970),(1385,1040455772629557383),(1386,8486331036855090659496),(1387,114859759342597481028821024),(1388,68916852234211894783967389),(1389,1589788262728417302),(1390,116010826260627),(1391,113812742332551),(1392,8929061901823307538601),(1393,133605831123154),(1395,1040450275608510671),(1396,1058466322848432274),(1397,118761685926023),(1398,8296213655892576140887563882840074),(1401,8965991419317903949983),(1402,927827290380312637),(1403,14161338519),(1404,19647258443769185967489047),(1405,1094492921045336214),(1406,968361341394993287),(1407,1040449725516931207),(1408,972895730905047175),(1409,96718234826095207838384153),(1411,1094492919300546707),(1413,133604757135541),(1415,1058466873409683661),(1416,12214992950),(1417,133604757119154),(1419,123617277192009961460531234),(1420,599232500292500697545736077446),(1421,4612172457219889520669),(1422,124806851977367),(1423,15680295474736128606282),(1424,1630427866926506058),(1428,117269494144196338226946082),(1430,981886983818403975),(1431,1094475876803010707),(1432,1059731987518848873676346228762),(1433,37781330205425513064038426),(1436,4612208486017445355549),(1437,13825441905),(1438,27808651527870649867649046),(1439,534855082268526168386226962446),(1441,122407096840658888262115334),(1442,129207784677578),(1443,1094503917571113162),(1444,1058470171944542412),(1445,873795096478564498),(1447,968370137823649937),(1448,932345738918355079),(1449,1002758937318736161087940681743),(1450,15436791990),(1451,118207567044691),(1453,73146875099735434166681735),(1454,29319845722916825407553565),(1455,972895731106177177),(1456,1558361475721683018),(1457,282280554205729115229634494482),(1459,14020088509751939129436),(1460,113261912268854),(1461,1094503917571203273),(1462,62568626423976765698785326),(1463,824258249557745814),(1464,1040455773166428295),(1465,1094504467595583690),(1466,37783211944482009621430304),(1467,2292152473388800892537029227970585),(1468,309514329630174497402702397472),(1469,122105197422654854925770786),(1470,927841586380546102),(1471,13825916982),(1472,1040455772226789511),(1473,4612122915974116933661),(1474,1058459725644292241),(1475,1040450275608019079),(1476,8929066404872709161106),(1477,828762947421692051),(1478,101167351947411),(1479,777500098112323837167787278395),(1480,1099011914909573335),(1481,1094477526137757862),(1482,6715317473095985897526),(1483,8412710713539151020189),(1485,1040450275608092807),(1486,127008157253798),(1487,10201727009),(1489,8929061901822569136274),(1490,8929264565456209174663),(1491,127008023060630),(1492,1026940026482163906),(1493,102816485294234),(1494,1040450275608289415),(1495,11806479192865622130720),(1496,15436529779),(1497,11806479192865622065184),(1499,8929070911221921120426),(1500,1058448728716075162),(1501,842269349196734606),(1502,842273746773524627),(1503,8597223194671707512982),(1504,1094503917571096746),(1505,87971601760283),(1506,8966176069101918019757),(1507,14020088505352482938909),(1509,113258020085857),(1510,10551785325185745502233),(1511,130306826453197),(1512,1094478076094898330),(1513,133604757168309),(1514,73450729886136926427529384),(1515,129206509478086),(1516,1058472920455176397),(1517,15436529760),(1518,1094503917571219669),(1519,13893156939),(1520,8929282601847367581903),(1521,8412701696994047139994),(1522,1040428282691068039),(1523,127007486197961),(1524,1044962122311327951),(1526,1040451924875927757),(1527,1058470170803519662),(1528,932325396946477102),(1529,1058449279075868826),(1531,10551893420373096783894),(1532,10551929453568162258958),(1533,86441406191725022686732313),(1534,896312544523829383),(1535,124807925784691),(1536,120960977551507),(1538,123314123386405014953541657),(1539,29319845736440270149992480),(1540,6899902026121131114550),(1541,8670987648019868508330),(1543,1094478076094660755),(1544,73450582456301174026977334),(1545,133605830910133),(1546,819738702581866553),(1548,103366643761299),(1549,824254950418817166),(1550,819740354467119158),(1551,10551947455322220896270),(1553,968382783818088598),(1554,792351447766887042228163149856),(1556,69823878784448976383066262),(1558,7158183480144327598237),(1559,19647258443765338347929626),(1560,19647221500734295821754394),(1561,103915862761628),(1563,106664641618054),(1564,8966135548799832473746),(1565,8486470663288824971407),(1566,8486470663288824971398),(1568,9664462927),(1569,1094498968963571890),(1570,73450582456316567458594962),(1572,1040432681274695830),(1573,873794544776364166),(1574,968387731083485319),(1575,932341340804628614),(1576,968376734960574611),(1577,118208171532312),(1578,1040455773166624934),(1579,13893132430),(1580,601708682971479263127449272524),(1581,69823804979453883109982342),(1582,599232499111764944048062873734),(1583,1044962121573064870),(1584,1058470171944501402),(1585,1058470169796755610),(1586,599232499111764944048062873743),(1587,127008760782983),(1588,1040450275608436886),(1589,57128054056024804384047118),(1590,100615985487958),(1591,824246153319137366),(1592,8523269561548874702994),(1593,134156727279763),(1595,56524034363536096271450254),(1596,129207784546474),(1597,113257281757248),(1598,13825351744),(1600,15704367200),(1601,1035941176207614049),(1603,1687616),(1604,10603847710),(1605,13825720350),(1606,125907906732129),(1607,1026919682631098536),(1608,126450683093071),(1610,7600896314770914394139),(1611,837756402579406875),(1612,12987070831177165439005),(1614,119861130215514),(1615,927828392241012766),(1616,15369650290),(1620,837756402579759239),(1621,986391134678106271),(1623,986376289995923603),(1624,824241204979875926),(1625,113259496652897),(1626,927843785403801658),(1627,1040432681274704047),(1628,7158183480145401471149),(1629,1053959970750283865),(1630,98967590600768),(1632,113257281486865),(1633,1179712),(1634,824256600088977543),(1635,6457076578413041164321),(1636,842260551895662656),(1637,968375087236817043),(1640,8523413693231168536710),(1641,1094503917571063974),(1642,1094503917638443174),(1643,9664471104),(1644,1099011912359174291),(1645,101716571013289),(1646,87421443252359),(1647,127008760971335),(1649,837765749569536142),(1650,968370137823658119),(1651,842269349196808334),(1652,702640714291093532),(1653,85771571437596),(1654,119857237205085),(1655,102264245985338),(1657,716157561896435770),(1658,837748703112208442),(1659,927827292729384988),(1660,73450656103665879947215002),(1661,119860592648282),(1662,8966135551550222180502),(1663,23878683284360327426474001),(1664,968361891486474387),(1666,65289927304997659861041304),(1667,8523368657782637453447),(1668,13825220672),(1669,1687696),(1670,56524034363529498866114703),(1671,1053962723422486682),(1672,968374535870103686),(1673,968374537145409671),(1674,37782510941183411468107802),(1675,8523413693780991615123),(1676,7932924197847889485967),(1678,127008760971369),(1679,752189109372567687),(1680,1058470170803527855),(1683,73450877491616362158833798),(1684,65289927304997658451706002),(1685,1040455770549117063),(1686,96768768532615),(1690,12765628834750780792858),(1691,990912328639144093),(1692,873799495061749894),(1695,1094503917571219657),(1697,128105386918038),(1699,8966158069546815512711),(1701,86867928801310),(1702,8929061902373466046630),(1703,1058472916629209118),(1704,129204831371294),(1705,128104850071694),(1706,64986920929204273545330822),(1708,7158183480143924879494),(1709,115459191160925),(1711,8634058124475004092475),(1712,8965941876972216959040),(1714,1035941177348661382),(1715,101167351849095),(1716,824246703410618515),(1717,1094475325906346131),(1718,73448995838140904985714752),(1721,702614872478982169),(1722,126451421331535),(1723,828762947488833683),(1724,824246703410593945),(1725,8707921672960638042284),(1726,7158165463547801493650),(1727,7158160955549053804686),(1728,981863891188064349),(1732,932346290217803935),(1733,824246153319178382),(1734,107214665932886),(1737,129207314800775),(1738,981871590655615127),(1739,6715326496793754263686),(1741,73449401725068868234485894),(1743,124806650757288),(1744,8412557571359201657000),(1745,1026919682631073959),(1747,85769423691837),(1748,981870488190181403),(1749,1094495120471548039),(1750,1012654900665982928595003260938),(1751,68915671624569631903293594),(1755,1094477526137757831),(1756,68915671629080378624761991),(1757,1044962121572728967),(1758,8634121186418619629703),(1759,240188176272918693068134367257),(1761,85222285762590),(1762,129207784317098),(1763,133055269535772),(1764,968375087236792467),(1765,1040432681274720431),(1768,126454440845342),(1769,126456052301854),(1770,1040418382992457758),(1771,124806986391724),(1772,100615985487896),(1773,846779546028318867),(1774,8043708243427744768027),(1776,828762948898177171),(1779,981897975645864011),(1780,264946977058585753522872246294),(1783,98967590600800),(1786,7896044219949998620695),(1787,225322920576877649162462814222),(1788,1035926881885814886),(1789,100615380738087),(1790,8966144560948835467414),(1792,8966176086144348250259),(1793,1094498966815842487),(1794,133604757151922),(1796,73450914497709894297575559),(1797,11806425149670160719904),(1801,197919140020263),(1803,23878056036510077672480790),(1805,109412398870107956040917039),(1808,118761685672083),(1809,1022419930287661190),(1810,1067481765285863566),(1811,810742502202245148),(1812,122408351372412926619615298),(1814,15571148995),(1815,1914091971288039472),(1816,11806618804453869215776),(1817,1094503917571096749),(1818,981886983952621703),(1819,1094498968963342483),(1820,8117490741419173060748),(1822,123315045737123898500644930),(1825,66498483964537087903039633),(1826,37782510941182860168790047),(1827,23878388113937700028153887),(1829,828762947891437703),(1831,737839769391406242160554893322),(1833,102261091590202),(1835,1053967119656738962),(1837,1053955570891857998),(1838,117658213605404),(1839,113262180704314),(1840,7859141725703172726934),(1841,98967590600816),(1842,1053962166686457949),(1845,927821796580663393),(1847,1026919682966642856),(1848,8929251052458102587560),(1849,100066162270238),(1851,10551803340134145040398),(1853,73450656238788712510881960),(1854,1053944574902657067),(1855,128658296430698),(1857,83570400698401),(1859,711652310518341665),(1860,126456052252696),(1861,981883686357368922),(1864,927827291655610446),(1865,85769423954013),(1867,128656685768782),(1868,111229809408576032768532528),(1869,702645112270495777),(1870,14020579451587936239676),(1872,127007485780103),(1875,69521167673662056447795350),(1877,981886981669904411),(1878,124808999657623),(1879,127008023109827),(1880,1053944575707963435),(1882,968365739173101702),(1883,15435980912),(1885,133056343687246),(1886,1040450275608486038),(1888,1035941171577012321),(1889,1053955570086527073),(1891,1040455771018895529),(1892,133605830647955),(1893,128658297241706),(1894,963853890657984601),(1895,114856586921469712085499964),(1896,15436791920),(1897,126458199769116),(1898,7895909108658951888924),(1899,873799495061749903),(1900,824246703410520199),(1901,1753203),(1903,1094495120403849351),(1904,986388934446801043),(1906,87421711753363),(1907,1099011915513651410),(1908,657604719426805857),(1909,873798944500736151),(1910,8523269561548874711199),(1911,1067482319471222954),(1912,873801144329461894),(1914,11584825526706189361181),(1915,11585118260681968443421),(1916,129205636579462),(1919,873802242028880006),(1923,842260551761551505),(1924,8929174493463661822102),(1925,1094498968694874259),(1926,6899798441129268748321),(1927,463043377573595008880301309966),(1928,7158178974345274114109),(1929,5756041750216765349921),(1931,968376736504135827),(1934,1035914782559707169),(1935,711649014466748449),(1936,6899793937529641377825),(1937,97019654687312215718232095),(1939,73450656243292862095245459),(1940,11585361481450796834863),(1942,14497276099),(1943,569517707998458322523526422662),(1944,8523368657784717983878),(1945,13577312604388730609711),(1946,777488611213829415970521333810),(1947,8966171583096624423118),(1948,1094493471136538771),(1949,684626315714240545),(1950,932333094467477639),(1951,842260551895662704),(1952,6862837375893064073265),(1953,133603750527158),(1954,1414215499172503602),(1955,954879131560116373),(1956,1040432130646196270),(1957,118761685377159),(1958,12765561280206010277919),(1959,15435563063),(1960,15436529728),(1964,80273342341199),(1966,282280554095039643588122443799),(1969,859185701154617269142688104474),(1970,859185698018648258062359674903),(1971,107204598554649),(1972,8322293839),(1976,12214657088),(1977,1035927980054683681),(1980,657599217237499929),(1982,95662813470735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a1a1c22f1ee1 0x2f7c22145a18976 0x168c1a1882c8b47 0x10fc643806d0356) (w 0x154428825b0c26 0x334c23a879510ae 0x8a212dc0290056 0x334c42b825b1dbe)) (q (w 0x1efa114c0290056 0x25945dc425b8292 0x145416387be8687 0x8a424485cd10ae) (w 0x2ac5028dfc858f 0x215428a8c430f7e 0x11d6163884f0452 0x29343df84cb1ee1))) (q (q (w 0xb1c42784550452 0x2dd22d1c47510ae 0x1374429885f06d2 0x16e425289291572) (w 0x20b42da84ff1876 0x1dc40a980af0152 0x8a42d1825b0f7e 0xb1c4278455043e)) (q (w 0x3dc7b8421f88ea 0x96e11487bf10ae 0xb5c2da85df160d 0x215c2e7881108b2) (w 0x116412d849f0f7e 0x392a114c2290f7e 0x17842a0425b8676 0x2f7469f83ae858f)))) (q (q (q (w 0x84c6a187f688eb 0x173442b85a39d42 0x1b8a309c7bf109e 0x1e0a3fbc19b16a2) (w 0x228a42ec8e706de 0x572451c41702e2 0x1ab426249798bc6 0x283e0138a0e94b3)) (q (w 0xc8419182391b41 0x2de47454a5d8a52 0xeac2558b490fda 0x37bc3ac85fd1b3e) (w 0x1240058613001a 0xa7c4518a2719c6 0x1fdc03c820d0536 0x24844da88fe8bfb))) (q (q (w 0x10ec456475993e6 0x8fc490875911fe 0x144210423f8092 0xddc71a823f090a) (w 0x16a40e582bb1466 0x8cc60d8d7d063a 0x2c309800f0bfa 0xa7c4518a2719c6)) (q (w 0x1fdc03c820d0536 0x14419a87f880a3 0x146106825b00f2 0x3720e5c3f117dd) (w 0x96c103821300a2 0x20fc2b288e681bb 0x81e43b88cf118a 0x1247688ecb0b9a))))) (q (q (q (q (w 0x2ebc47c8900847f 0x10860058b5a84b7 0x1d6a242c6190091 0x1294580804901ba) (w 0x168c48e45a98b46 0x18661e28ade8bfb 0xc823acc5e51601 0x12407f875908f6)) (q (w 0x17f414285a30b9a 0x17ec51a889e88f7 0x16a436088e7047e 0x1244a285cd0cfa) (w 0x1b42d188a31da2 0x11ec49c832508f6 0x8fc03687f8847f 0x27e4028423f88f6))) (q (q (w 0xa4611405180f2 0xa607f83c513f2 0x231401485cd1141 0x168c02883bb047e) (w 0x214c49c89548053 0x2c014861310b6 0x37425d8b008053 0x29ca014c0290fee)) (q (w 0x2b410d40dd81fe 0xb5454d85a50162 0x2b40548a4c847f 0x2c1c2f2870c88f7) (w 0xeec14f8cb88b47 0x38c41c1835f1242 0x25ac44d45a986fe 0xf844ba8aa70a16)))) (q (q (q (w 0x14243bd84dd1802 0x1c4c36084310bf6 0x1dd42d486750cfa 0x6f43c387710f16) (w 0xce439e8ed51c4e 0x1dc4192833b066a 0x84c37c45a98912 0x1e0a2fec2d302ba)) (q (w 0xb542fe86138ec2 0xde4585889a8bfb 0x87413889050ef2 0xc7c01686f915ee) (w 0x3b4a138c15d0bfa 0x37240718ed51312 0x1e1c3be8775063e 0x17f613887711242))) (q (q (w 0x38843c184a51311 0x17f416b8dc70ec2 0x24843c3877d0eea 0x2ae2138c2710ee2) (w 0x356c138819b101a 0x3762138cb8d15ba 0xa467b45fd837a 0x1e1c3be82710df2)) (q (w 0xf844f9831484e3 0x1ddc0368423146a 0x1e1c3be843119d6 0x19d44c681830682) (w 0x1b63b8878b1766 0x174423084550091 0x1e1452a8ced1ab6 0x1e1c3be8ca900da)))))) (q (q (q (q (q (w 0xd9c1a082710eda 0x2ecc33b87090306 0x122036c7710f16 0x11842dc8b8f08b2) (w 0x17bc26e8ced0ba2 0x199c1b3857d14aa 0x2ecc33b87090cea 0x30042188974862b)) (q (w 0x13043c3877d09ba 0x18f427f84608eb3 0x1ddc4ba856f08f6 0x26d4218857b094a) (w 0xd9c26087590be6 0x1e145d986770e12 0x1dc4138876d062a 0xc563be87870f16))) (q (q (w 0x4bc3198a430f11 0x1b437c83150ef6 0x1df45d986750cce 0xd9c1a082710eda) (w 0x1b60c187710f16 0x18a45d7830b08cd 0x172c3c481750cee 0x9c43b6877d0ef6)) (q (w 0x1dc43c583670682 0x39425d84fe825f 0x1db4269873d1cba 0x1dc43c5836704e2) (w 0xf7472e4315825e 0x140423e84830bd2 0xc5409584d5152e 0x4bc138876d08b6)))) (q (q (q (w 0x9c4230876c825f 0x173c3c1412f825e 0x4bc37c831597ca 0xa9c15783bb0e2e) (w 0x1db43c3806d053e 0x3972036c77104e2 0x4be095819901ea 0xdfc33a86670692)) (q (w 0x253c0e2873d0656 0xa6411e83150df2 0xabc1dd871700de 0x1db43c3829f054e) (w 0x1dc43c5836704e2 0x2cca18ac06d0eca 0x1db414c823d025e 0x4be3b8878b04e2))) (q (q (w 0x1e2422c82d11625 0x1db42e885cb0092 0xacc15a8e2707bb 0x4be138806f025e) (w 0x3ce45e0840b1751 0x1243c487831386 0x172c2e78785047a 0x1e042b2830d0ba2)) (q (w 0x1db43b9877f0eea 0xeec0978ce88817 0x9c43c3877d0816 0x1e1a097c7710f16) (w 0x313472e440b9452 0x119e3c3877d19ee 0x3ec5c38515058d 0x1243c487830792))))) (q (q (q (q (w 0x17442e585cf0f0a 0x1be423383bb0aca 0x1b43b28315025e 0x1e1c3be87730efe) (w 0x9c43b687710f16 0x12ec2eb85ea80db 0x2941f181230f0a 0x64c3bb812b0162)) (q (w 0x384038877b13e6 0x337437c894f195e 0x2ae40de81b31432 0x1df41b3806d0336) (w 0x1db43b8878b0f0e 0x2594518406d84e2 0x1db43ba846107ba 0x1b43b782710016))) (q (q (w 0x118457d8048814b 0x2bc05480b10ba2 0x296138876d014a 0x115447a8a631739) (w 0x2e74575412f8792 0x1f1218ac3c914c6 0xb1c4b1890f0b5e 0x109467b43dd8bc2)) (q (w 0x1df40ab83dd1e96 0xc5409783c90f0e 0x4ac6df44618df2 0x129425d83dd0e7a) (w 0xc5421f84611736 0xf24097877b13e6 0x173c02487890f06 0x1dc43be85d10b96)))) (q (q (q (w 0x1dda097c6f90eda 0x1e1c2188ceb1272 0x1dbc052812e862b 0xe82036c27100da) (w 0x122052c29f054e 0x4be3be85d1062a 0x1be2138cc730d8d 0x1243c48271025e)) (q (w 0x17942ec85d10b96 0x184a097c76d00da 0x16a402485a31006 0x102c3bb80290df2) (w 0x1b42f2877d025e 0x4be0f68a7080db 0x66218aca13175d 0xf7603a820d18ee))) (q (q (w 0x15c2205c8f30849 0x11bc16144619dde 0x15f452a85ef0b3e 0x1c241a38099104e) (w 0xd9c33a86770cce 0x2ecc15788268587 0x119a161c2c308cf 0xb0c0c388f70cea)) (q (w 0x181c57c81868587 0x3112161c3670586 0x37f42c6814f02a2 0x11f603889cc88cf) (w 0x15be10a849b1871 0x181a2b8c5d71dcd 0xc2c18a458d86ce 0xd9c2c68901061e))))))) (q (q (q (q (q (q (w 0xc5625d8b5e861f 0x6840d887a71d12 0xc142e880490b9e 0x16a64a686bc8363) (w 0xe94259844d0a2d 0x2761b3809c8967 0x23141828ec11249 0x11ec36445178b9e)) (q (w 0x13fc6d58acd0dfe 0x16a464c45af88aa 0x2e5c3c1898f0362 0x2ea41f788e7125e) (w 0x145c2d784a5096e 0x115443c88d10682 0x2418285d10092 0x6c62e788c50b96))) (q (q (w 0x12ec2e78f731189 0x16a618285d10092 0x163433b87f11201 0x1e9c78e813b02ea) (w 0x6c443985cb0012 0x239c42b8367060a 0xed42f445af8b9e 0xb6c4b8860d03da)) (q (w 0x15f461c85b3087e 0x138c49285070dfe 0x21cc1a08517118a 0x172c00482710362) (w 0x215c1b385d10092 0xed62e788e7060a 0x3be22ecc0fb1df1 0x16bc2ec84a1078a)))) (q (q (q (w 0xed42e78879118a 0x1744024851704e2 0x24021dac5cb0012 0x27442b45d981a6) (w 0x142474486c50cfe 0xed425284bb0b52 0x174402488c509c6 0x239c18281b110e6)) (q (w 0x3ce4364409d8b9e 0x124462865b0b5e 0x2428b85cf0ba2 0x27604e85d70b96) (w 0x1cf20d8c0f51569 0x274419583470262 0x19fc305837f060e 0x357c28489d90d8a))) (q (q (w 0x12ec25283b593e6 0x2428a85d10092 0x6c228bc09d0b96 0x273403b81dd08b2) (w 0x3ec07a81dc8363 0x10522d4c52708ce 0x70c02680691c4a 0x4a428b81dd1a16)) (q (w 0x16a428a81b107fa 0x2741ca85271752 0x174402485cb0012 0x38e41bb45af860a) (w 0x1340bd817f017e 0x4a41a08d0b0386 0x145c0a0851507fa 0xe542938ba90b52))))) (q (q (q (q (w 0x1242d7809d0362 0x172c00483050ba2 0x5fe0378d0a817f 0xe0c47882af0e75) (w 0x5041da4517975e 0x12ec252819914de 0x27407a8ab50ae2 0x242e8804908b2)) (q (w 0x3d455a817f0b96 0x2742e5800908b2 0x27320bfc5d10092 0x125416345af80f6) (w 0x16bc65944958ae2 0x12404e89e902fe 0x1efa0bfc0bf0ba2 0x1ae433986fb0aca))) (q (q (w 0x28342f5c9850dee 0x70c32382150932 0x12ec252809d076a 0x2fc18285d10092) (w 0x30a21dac17f0776 0x31140a789e501ea 0x12541da449988aa 0x27424c817f0b2a)) (q (w 0x172c0048341017e 0x342c18285d10092 0x27405f817f0b2a 0x2fe18285d10092) (w 0x1b7c33f8b0310a5 0x223c46683cf02ff 0x1d5446483bb0b2a 0x126445888c70976)))) (q (q (q (w 0x172c0048341013a 0xc142e88049017e 0x70c6aa8196876b 0x2c6c3be8d0b00de) (w 0x16bc6f388cd1902 0x126445883b513d2 0x2741a085cb0012 0x174402488c710de)) (q (w 0x342a1dac0bf060a 0x2404e83b50362 0x12662e880490b96 0x1df424c81c30d3d) (w 0x2324466857d1636 0x22c446381b11bce 0x27443783b50b52 0x12405f85cb0012))) (q (q (w 0x159a24cc3050ba2 0x12641dd824502fe 0x142c0d885a91bce 0x172c00488c7076a) (w 0x12ec3aa88c9013a 0xc142e88049017e 0x2fc28a8494817f 0x172c00485d10092)) (q (w 0x3cc40e940bf813a 0x2fc1ec8b9b1e72 0x1242e58009013a 0x186c2f4417f8ba2) (w 0x77403a8a26876b 0x11846e286dc892b 0x3e41ee449984ae 0xb4013893a8c0f)))))) (q (q (q (q (q (w 0x30419e83028c1b 0xcf619d831e8607 0x2ef2309c2f3135d 0x3324062461b841e) (w 0x8cc08b8da0818b 0x4cc426829710aa 0x216c10782d31096 0x212c1698ed704ae)) (q (w 0x1efa08bc20f1276 0x26bc5dc80a9064e 0x110a08bc257022e 0x11ec0048851088a) (w 0x1c8c03f89c30346 0x1aac159827d07c2 0x32f203fc79500aa 0x213c3a5807f066a))) (q (q (w 0x1efc07980f701c6 0x83c4eb829719b6 0x26bc6e58117105a 0x92c4e589c080ff) (w 0x1efc42580ad041e 0x270203fc9af00fe 0x1fc0178d1319a6 0x358203fc20f135e)) (q (w 0x8e665b8d2b0472 0x39bc65e827d1385 0x14541658239046e 0x1fc107885519aa) (w 0x2e8c6b38c36846f 0x212c38d82c905e6 0x8dc03f820f10aa 0x2ad46604239822e)))) (q (q (q (w 0x216c39187050166 0x7c41598d4d05be 0x1fc10789d70472 0x8e608b823715c2) (w 0x39bc164815f1745 0x83c42a8ae10472 0x45e11b807f022e 0xbcc12983390e35)) (q (w 0x270408b8cb7052e 0x83c42a807f046e 0x179c24f407f8fe6 0x79c61b80b31382) (w 0xa446338cb704ba 0x1fc28d86b71096 0x68c4d141178fe6 0x83c08b8a2682bf))) (q (q (w 0x34b208bc7f300fe 0x368452e8d591d8e 0x45c128834d06a6 0x1adc10788551096) (w 0x45e3f9807f0a36 0x83c425824b1381 0x270208bc7f3022e 0x146c35f87bf01ee)) (q (w 0x68e3f9811700fe 0x10d44268c551381 0x32f4159885b0e46 0x68c62489af05e6) (w 0x146c08b82970d0a 0x45e03f87f3041e 0x32f416583351b95 0x45c3f982b3056a))))) (q (q (q (q (w 0x5e40ce41a39986 0x1b7c318818b0336 0x216c42f857d0ac6 0x21646eb827504ee) (w 0x1e5402a823d196e 0x32c03f85611ada 0x142c4d780a301c6 0x1efc16b824b19a2)) (q (w 0x1cc4258297022e 0x68c5f2820f0536 0x257a03fc7f31986 0x289c1dd41178dea) (w 0x8de30683ba8347 0x26c211cccd30011 0x1d0a125c4df09c2 0x1d0a12ec6471a02))) (q (q (w 0x1d4213bced91ad2 0x9dc3a3825d0ba2 0x1d5450c8e870336 0x2ea462c41b98372) (w 0x2212ec4f909ee 0x5d400442779886 0x1c7c02c881682eb 0x9f62db800880b3)) (q (w 0x22164c9990011 0x2bd474e42df93fe 0xc9e0dc874a85e7 0xd1a1a6c3e511d1) (w 0x367a26fc13b06ce 0xd9c08c44e186e6 0x16de4e180088ac3 0x2222ac4550011)))) (q (q (q (w 0xb3c00442cb8596 0xb461688008859f 0x222e1c5c30011 0x16c400445b38b66) (w 0x16d62da80088b63 0x2228ac5150011 0x166428d460d92ca 0x113622680088a37)) (q (w 0x22228c4510011 0x116c004445388a6 0x116622c800888b7 0x2216ac2d50011) (w 0xb6400445c18b82 0xb5e16b800885b3 0x22319c9690011 0x166428c463d94b6))) (q (q (w 0x196e54d80088a33 0x2234fca910011 0x2c2c00446b9950a 0x1b1e59780088d7f) (w 0x2236ec7e10011 0x1c7400446f98fca 0x1c5e5b580088e0b 0x2238ecb730011)) (q (w 0x16645d2473d91ea 0x1d665c780088ea3 0x22386c70d0011 0x1ecc004475b97aa) (w 0x1d962cc8be08ec3 0x223b5c76b0011 0x166462e476f988a 0x1dde2cc8ba28eeb)))))))) (q (q (q (q (q (q (q (w 0x223bccb470011 0x1664632477b9826 0x1e2660880088eff 0x223d9ccfd0011) (w 0x336400447e1981e 0x1fc656780088fcb 0x223f9cdab0011 0x36dc00447f79722)) (q (w 0x200e56180088ff3 0x2242ac9430011 0x2f4c004489b9726 0x23ce61c8008913f) (w 0x2247ac93d0011 0x2f1400448f99c12 0x13fe27f800891ff 0x22482cdfd0011))) (q (q (w 0x3804004490f9c06 0x250e71b8008927b 0x224a6cc730011 0x1694004494f952a) (w 0x176e2ed80088b4b 0x224aacbc10011 0x166c004456b8ad6 0x258e2cc8e708b37)) (q (w 0x22453c599114d 0x166475d49659c66 0x25c6579800892d3 0x224bac59913c1) (w 0x25ac00449899e16 0x263e2cc8a0a92d7 0x2c624ccc5991e11 0x3c9c00449a38b32)))) (q (q (q (w 0x270676480089363 0x22094c1290011 0x1ffc00449c39a8e 0x274679b80088fff) (w 0x22497c92f0011 0x33e400449d79b36 0x278662c800893b3 0x224f2cf430011)) (q (w 0x349c00449ff9e72 0x283654480089417 0xd200dc5990035 0x39ec00440358b32) (w 0x28662cc8bb69427 0x22514ce050011 0x151400448fd91fa 0x194e32980088a8b))) (q (q (w 0x22405c5991015 0x1abc00449cb9396 0x28c666a80088d5f 0x22519cbd10011) (w 0x11cc004417182e2 0x36e06d800888e7 0x22286c50d0011 0xc04004426184c2)) (q (w 0x86e10d80088603 0x2e221a5c34b0011 0x16643fe4a438b32 0x11de23b80088ffb) (w 0x222b6c56d0011 0x26cc004422f845e 0x58e0b180089367 0x2210bc2170011))))) (q (q (q (q (w 0x27ec0044a5b95c6 0x26064c0800893f7 0x2238ac7150011 0x9fc00443b38766) (w 0x1906320800884ff 0x22233c4670011 0x11d40044a05940a 0x6c60d8800888eb)) (q (w 0x2210fc21f0011 0x1664210456f8ade 0xed61da80088843 0x22138c2710011) (w 0x12d400443438686 0xb762cc82dc896b 0x222ccc5a30011 0x16a400444b38966))) (q (q (w 0x8fe11f80088b47 0x222b8c5710011 0x8a400445a99ad6 0x297676f80088453) (w 0x22395c72b0011 0x252c421400984ba 0x22e4122871884bb 0x2672535c8371176)) (q (w 0xc8a4cec2851882 0xb7a22fc0f308be 0x171c29b88a11302 0x6640a081cd0b9a) (w 0x4446280f3032e 0x6645c5833b066a 0x230c22f820f0402 0x1bc4ce445f81e6)))) (q (q (q (w 0x2ea4798445f88be 0x6ca450c0130016 0x65c0c980710282 0x2aec439499d8336) (w 0xf7607d83dc94df 0x1bfc5d8877b04c1 0xae404280330792 0x2ec431983ae8067)) (q (w 0x36f41fe84fb082a 0x8d40e6804f0b02 0xcc0f782b51aa6 0x24ec12883530b1e) (w 0x65c007829d0536 0x1d40b484fd01f6 0xce672815107ba 0x66c2e78a6f1189))) (q (q (w 0x298c252843f031a 0xcc108803109da 0x544095816913e6 0xf7407d819719ca) (w 0x7641ac403380ea 0x50c1bc404f8fc2 0x53401981e703d2 0x5340ec81db06aa)) (q (w 0x6444de40858066 0x8641638f2c82d3 0xcc0a681dd02d2 0x5346888085071e) (w 0x172c13e41698066 0xe4c0ee816906a6 0x5346888c09010a 0x115468740858066)))))) (q (q (q (q (q (w 0x5bc17f80c882d3 0x127c05a811b0902 0x46e25285e88193 0xb643f084590191) (w 0x74a064c0f518a2 0xcc2e580c9189e 0x34443db416f810a 0x664686818c8323)) (q (w 0xcc0b7819101ea 0x339475a4033810a 0x214453583ba810b 0x9320b7c1f9041e) (w 0x6f40dc41918872 0x93665e8def046b 0x1e42130c6470fa9 0x1a43db42ff831a))) (q (q (w 0x2044175881c87bb 0xdde13d837685d7 0x1262240c43f0b61 0x16ac45844ed8a2a) (w 0x3c78f886e89f7 0x16ae009889289fb 0x18ce68086470f7d 0x214a3f0c1bd1445)) (q (w 0x1f8619387e11ae6 0xa9c1548cdd0f7d 0xd8c53342a9850a 0x38bc33d43638f7e) (w 0x2412449ce0b054e 0x1dbc13b89c10156 0x24ee3f987b68edf 0x1e444158adb1931)))) (q (q (q (w 0x1354516876d0256 0x128c06582eb1a6e 0x1cf440e84a508aa 0x24ea511c8210ede) (w 0x115440a8a971752 0x20843b7827705b2 0x1640e4808685b3 0x1542518a73004a)) (q (w 0xbac0c381890196 0x1aec0a888f70f22 0x1fcc2b684a50a12 0x52c28087890822) (w 0x115417582d90256 0x1b7426e88210ede 0xf145bf4059903a 0x1dbc02c8a230f12))) (q (q (w 0xfbc5bf40599042 0x27d455141c9925e 0xfd45b442d98a2a 0x24bc02c82d90dfe) (w 0x72440e845514ba 0x258451387ee8393 0x205c23b87e900aa 0x11fc1d783ef07e6)) (q (w 0x13fc2da83b107ae 0x2a405787910946 0x7243db856b029e 0x24bc26a83e10256) (w 0x1154410881505d6 0x32c07a86a68393 0x164266890503ba 0x207428486c50c62))))) (q (q (q (q (w 0x137425282eb1042 0xb6652e80550392 0x6240ee814f0f21 0x297416c863d0256) (w 0x18c402c809500aa 0x208440e85090d8a 0x72426e84a505d6 0x3074526409596fe)) (q (w 0x16422a8ae70dfe 0x2da404a84ff0fe6 0x2ea40244059903a 0x25641088150b92) (w 0x146a0e4c5951761 0x2ec40e483c317ae 0x2df42e48049012a 0x1c7a04ac81d104e))) (q (q (w 0x10c421d88170f5a 0x25440e8bb1104e 0x354c0fb40959db6 0x1d466387d48393) (w 0xf5e2e8881c85b3 0x1efa1f7cf130f7d 0x104600a87d5037e 0x1c9a23fc1dd19a1)) (q (w 0x71468544cd886a 0x2484530885e8ad7 0x93e133824e8d4f 0x7bc0f985c71bf1) (w 0x172c41086b703ea 0x3282133c5290a4e 0x18060fa89b30c02 0x108236ecbe91919)))) (q (q (q (w 0x2d3c398442181fe 0x32f40df87a5049a 0x230c0f981f503de 0x7cc2938d7a849b) (w 0x1b7446847278a56 0x17242e386dd914a 0x22943fb81088fdf 0x37e437e85cd00a2)) (q (w 0x18044d986b705ae 0x149c0fa872704ce 0xeac0f9852d03de 0x46a028c52b0a52) (w 0x1b045d78509064a 0x2954388870f0cfe 0x1fdc45a84e3049a 0x149c6fc85cd114a))) (q (q (w 0x235c46185290a5a 0x7bc65e87ed06ce 0x234c41e81f303ea 0x1802084c26700a2) (w 0x149c13381090d6e 0x3b644cf41098a52 0x20843c087311ad2 0x66c0db81bf0f4a)) (q (w 0xeec1538565142e 0x1fb402888d30212 0xeb41d583a7107a 0x32f443a88710a3a) (w 0x230c0f981f503de 0x12ec00d405191ae 0x200a084c0f10676 0x14a429685270fde))))))) (q (q (q (q (q (q (w 0x14646b80511186 0x20842e885cf0db9 0x230c294852700a2 0x3c7c3ea405191ae) (w 0x7be50781028237 0x123c05680290205 0x125c58086c283e7 0x277a0f9c0ad03e6)) (q (w 0x34e414b8325053e 0x240409d839c83eb 0x1efc0fa807c849b 0x109402a8af703b2) (w 0x2b41c980cb0356 0x7d624b8b0103e6 0x2fc44ef82a70ded 0x1d0c0d2842500aa))) (q (q (w 0x7cc05680cb0f7e 0x7d407884971602 0x125c5808d39064a 0x7ba0f9c0ad0726) (w 0x1b220f7c1f3015a 0x7bc07687e70b9a 0x3a840ee41ef815a 0x2bdc05681ef0a92)) (q (w 0x7ce18c85a483df 0x34e20faca510701 0xbc08183930676 0x40e05681ef0936) (w 0x40c0568a0f0215 0x1a9c490882c8217 0x1edc2e786c883df 0xe4c24b89e284cf)))) (q (q (q (w 0x22fc12688468633 0xe9e04e87dc873b 0x40c0568a0f04cd 0x312a081c10b0632) (w 0x3e4056839300f6 0x70c029410b8206 0x108c01e8089011a 0x10ec00a8071084a)) (q (w 0x79c0f286f7056e 0x2b41c9810b0faa 0x5608180f901d2 0x540568a0f020d) (w 0x14e7988266807b 0x3ec00a80ad0726 0x278a046c4970206 0x10ec35240ad8726))) (q (q (w 0xf6046803c820f 0x23602485d10319 0x40c01e80eb002a 0xf62e88048802b) (w 0x40e5ed81071249 0x34a2083c0150939 0xeba085c0511752 0x144489426780a2)) (q (w 0xc660288a8c856f 0x421d5c0511565 0x144006401180a2 0xeb60288ba8801b) (w 0x17d21d7c051172d 0x14438d449780a2 0x14760288c288937 0x36e2293c0511b5d))))) (q (q (q (q (w 0x144532452980a2 0x14b602889048a57 0x258a2fac051191d 0x1445f1460180a2) (w 0x1a9e02889b08d4b 0x278236ec05113b1 0x1440fb46fd80a2 0x1c3e0288a1283ef)) (q (w 0x2b6238dc05111f9 0x144737472780a2 0x1e060288da28e63 0x104a25fc051097d) (w 0x144340441380a2 0x119e02884668d03 0x2223ac05108e9 0x144450400980a2))) (q (q (w 0x16ae02885aa8f4b 0x7223b7c0510edd 0x2c5c1bf405180a2 0xcd4294815c8393) (w 0x2a9c44347ef83e2 0xe341c486510db6 0xc4429980049043 0x18c4372818b0b2e)) (q (w 0x15f455386df0e26 0xe24410828d110e 0xe6c1cb8399071a 0x2b60568ae69043) (w 0x1744432483d875a 0xe2c1c480d690e3 0x21d62e7887681af 0x21243cb81ad10d9)))) (q (q (q (w 0x19cc32381b29143 0x66c4508c2d18a2 0xdac02348a5870a 0x1b941c083830482) (w 0x1b7c389867f0cc2 0xe341c48aa70afa 0x173c43f82a70f82 0x212445288870cc3)) (q (w 0x21b23e0c5d110ca 0x1c4c3838a550a0a 0xd7c4438aa70cc2 0x21241c683890f82) (w 0x82c11c450590fe 0x9540ec85f50792 0x1c1438a826718f2 0x1744432877b0e2e))) (q (q (w 0x21d443d83850a2a 0x82e3fa85050b96 0x221a282c43110d9 0xa9c105882f142e) (w 0x31e2330c87f0fea 0x1c141868267047a 0x21ec38b8515110e 0x172c42482a70cc2)) (q (w 0x21fc1828385074e 0x21c4105882f0fea 0xc3628a86228417 0x21fa330c5150b29) (w 0x145416347178862 0x21ec05683c30f83 0x28f42188aa710c2 0xe2444380d70d62)))))) (q (q (q (q (q (w 0x21942e5887f071a 0x35e2e788770ba2 0x1ac628a84ed0edd 0x1cc438cac10759) (w 0x10ec4308725015a 0xe1406b88690862 0x21dc2e8886510fe 0x35e436820b0b9e)) (q (w 0xfd44aa896b03b1 0x35c40983850a2a 0x1c946ec8ac88417 0x10ec0cd81bd1142) (w 0x2a9c36f867f184a 0xe341c2838906ce 0x21fc06b88131092 0x20bc105887b110e))) (q (q (w 0x204c430802902e2 0x173443b886d01ae 0x82e43f850510ca 0x142243ac50510fd) (w 0x1c3447b84a50d76 0x28d402a86730312 0x4ac4e98797035a 0x24a45268a7b09ba)) (q (w 0x35c409884907ea 0x2184105845510da 0x37433948a590ea 0x21d443088a51302) (w 0x35c409820b08aa 0x82e0a8821a81bb 0x22961af812b1465 0x204c43f850502e1)))) (q (q (q (w 0x3dc339450581ae 0x107467148b581fe 0xcc44a782790e1e 0x230e28a859b041e) (w 0x1543cb88a10885 0xe243398a270b52 0x20bc06e88690716 0x35c40980290a0a)) (q (w 0x230c06b8813041e 0x35c409850501ba 0x37643285cd10ee 0x142cb857d110d) (w 0x1c4c32c86e50512 0xe2412285670dbe 0xe6c1cb8399071a 0x21241538505105e))) (q (q (w 0x1be2144c87f01ae 0xfc4339826705ae 0x253c403891104f2 0x1fd4144887b0a2a) (w 0xa42e6887701ba 0x35c409838510ca 0x166433940dd90c2 0x35c409802901ba)) (q (w 0x128206ec87510c2 0x19cc53180310ffa 0x5140a181410eee 0x35c40980fd01ba) (w 0x1c9421d887e8513 0x3f414481930386 0x2192144c0d71026 0x374144838d8b92))))) (q (q (q (q (w 0x1c5c430428990da 0xe662e480dc872f 0x19ca1cdc39710d9 0xe6c0148ab50166) (w 0x3f406e85c710ee 0x35c409839910ca 0x1c9415289f68737 0x273423e87f500aa)) (q (w 0xc7c1928849135e 0x204c07e832303f2 0x171c43b450581ae 0xe5c06e85050ce7) (w 0x6dc1cc88650736 0x21b442482890ee6 0xd961b28ef48513 0xe321ccc67301b9))) (q (q (w 0xe242218055139a 0x1e5c0d680dd0716 0xe6443688490512 0x14165f386a48737) (w 0x3742e4892d10c9 0xe6c43483f50732 0xeac26a439b905e 0x1a941d783ab87e6)) (q (w 0x21a43b98673974e 0x110c432812b025a 0x1942e480cb0fd2 0x20bc1cd886111ca) (w 0xe2c1c28389070e 0xa243cb81ad01ba 0x4b61cc886d1092 0x1a6405c82a710fd)))) (q (q (q (w 0xe241c3841b00ca 0x21241448797035a 0xe1606b881310da 0x35c409892d1145) (w 0xe641c2886107ea 0x138c443412d825a 0xe2405684a5180e 0xa243cb81ad0716)) (q (w 0x21a41cc886d1092 0x4b41c28861071a 0x22d4409412d81ba 0x4b406e838d01ae) (w 0x6b41538820825b 0x21b442482890f2e 0x273402a838590fe 0x3741c6839910f6))) (q (q (w 0x1941c24387825a 0x4b443d838710c2 0x2efa096c2890f2e 0x31540568c5f1d5a) (w 0x21941cb820f0513 0x204c43680dd0b92 0xe6409687f501ae 0x1fbc22085f481af)) (q (w 0x4b622c81d881bb 0x17e02f81390311 0xe1606b80cd1b59 0x1b721c3c9190bf5) (w 0x1466a9805106e6 0x1efa1c4c4e10db9 0x321c5c4a9126a 0x32c368438d8882))))))))) (q (q (q (q (q (q (q (q (w 0x75c65881a5150e 0x1ca41c984890e86 0x1b0c3df827d0b4a 0x52c0a3812b1c46) (w 0xdd41c682d50286 0xe5e42a835f06e6 0xe6612a852903b1 0x156c22b80f70a39)) (q (w 0x110e0a88afc8737 0x552034c0690331 0x3df20aac4d71802 0x1543e586c31896) (w 0x339c5d581f689af 0xc82270c2570456 0x14a610e83990d9e 0x1a662da85d715d5))) (q (q (w 0xa0a05ec44f0179 0x70c4a9444f81f6 0x118e23181868e2f 0x1c963cc8f670e99) (w 0x1d2227ec01309f9 0x19fc5bc83831456 0x6423a1c5fb0d8a 0x3dc2bf419181ae)) (q (w 0x1da60d787688ee7 0x26f4133847518d1 0x127c5c3812c8f2f 0xf243e0412d937a) (w 0x113424f47c1970e 0x26f423a87970feb 0x4b422c857088eb 0x31e43e089bd03b2)))) (q (q (q (w 0x5a096c51508ea 0x28cc6d388f10286 0x22ac2e485d1104e 0x61a23ac84306be) (w 0x15c606b818b16a6 0xe323cbc4bb0ebd 0x16e42d9438d8fde 0x9dc4c481da9027)) (q (w 0x171c2e7804900b2 0x37844be48218b9a 0xb41e48238905f 0x25bc46447c18f82) (w 0x1eac3af88271206 0x4ac0d281869093 0xeec5dd805110b6 0x1cdc3c385471092))) (q (q (w 0x209c1e4815f0b8a 0x22643d5875f1386 0x138c5b08aea80a3 0xf242a388c90bc2) (w 0x23c402886291392 0xb4212889907ca 0x32c01380ef01f6 0x1f0447483c91176)) (q (w 0x301c25d8e82805b 0xf9447884a509c6 0x1f0447488c91176 0xb4251843f170e) (w 0x1bd428740518792 0x1eac25d875f10b6 0x15403c80770776 0x14444c89cd1272))))) (q (q (q (q (w 0x270c413802d170e 0x1aec2fd88f0805b 0x1eac4b7805191ee 0x10940d880550dc6) (w 0x129446483c318b6 0x57e41384bb0ebe 0x1eac0d6805106b5 0x1bda1adc4a50976)) (q (w 0x24940168f3f0192 0x232445d83bb06b6 0x12ec056435b90b6 0xdd412a8a188b8b) (w 0xce419a80109093 0x220412a85290dee 0x8ac40587668a53 0x84c07f8c228457))) (q (q (w 0x3adc41387678792 0x3454478480b8b96 0x10fc22a88c91176 0x1284251812b094a) (w 0x249410b80ff0436 0x17ca405c80b0f82 0x67c6d381890c4e 0x1622313c8f10f56)) (q (w 0x189c0b28ad7080e 0x1c243108da70fc6 0x23c455282230c52 0x23dc33a88bd0f0e) (w 0x189c13687ab0312 0x62447b8675117a 0x26bc1dd41658f56 0x16e42cf85b4880f)))) (q (q (q (w 0x23c401f836916ea 0xeb41f9815509ba 0x1f8c009849f094a 0x2c405780a911aa) (w 0x23240d081531086 0x53c3d581490f0e 0x1724502415581ae 0x5560aa88ab1da2)) (q (w 0xd841a482230809 0x19fc30582250702 0x1bfc410436981ae 0x16267498508880b) (w 0x216c12e83690d8a 0x23543f1809101a2 0x6840a988430256 0x53c3d581490f0e))) (q (q (w 0x23dc35d858886d3 0x127c2528369030e 0x2c4054812b11d2 0x1eac0a487870342) (w 0x159a0aac155029e 0x55446443699cfa 0x216c12e84d282ab 0x22aa2c4c7ab0acf)) (q (w 0x19b43048ad10fae 0x1d7c42d819f06ca 0x2c4054812b0b12 0x5243c3814f0f56) (w 0x209c0a98843057e 0x25cc1858462857f 0x4ac2e58a051cfa 0x9743c388430f56)))))) (q (q (q (q (q (w 0x53c42d819f02a6 0x24ac4b943658292 0x2a40958a051cfa 0x1e1c42187ab015e) (w 0x5240a7885b02a6 0xd961dd8365104e 0x22ac0aa8797093d 0xd9405880a90b92)) (q (w 0xd961428a8082ab 0x162605780a90016 0x1cdc1fa833f1131 0x15414c85370d56) (w 0x94c33a88f71cee 0xbf41168781044a 0x216c18f8323064a 0x8942c483ba844b))) (q (q (w 0x4ac4b586ff0b6a 0x1eac05880af0152 0x67c3c381531086 0x171c0a4814f10b6) (w 0x23220cfc92511c6 0x6863c387ab0342 0x174445584bb09fd 0xafc41385670ebe)) (q (w 0x2a40958155135e 0x67c3d58153015e 0xeea0aac14f0292 0xd9c51789d51cfa) (w 0x99c47883b90aa6 0xfe426e84830b72 0x136c26a85b50a2a 0x116c16b896b152e)))) (q (q (q (w 0x216c42181550026 0x115c367851c833f 0x67c2e482259156 0xfe20cfc155104e) (w 0x18f454b85150f4a 0x22ac22d82998ede 0x67c18285d10b96 0x3adc353419f82aa)) (q (w 0xafe0aa8ed1124a 0x275438983690775 0x17c41dc85530e0e 0x343c26e83af07c2) (w 0x142c009876b09b6 0x25ac28a88e90b72 0x16d44788367057e 0x216c0aa845b05ae))) (q (q (w 0x88c3e742fd9086 0x19fc305838106fe 0x22ac004876a867f 0x4c17e88270ba2) (w 0x8944134369857e 0xda4112c5cb0b92 0xafc0aa819f192e 0x554112419f8306)) (q (w 0x63c3e24225857e 0x5a454b87a486d3 0xda441385d11156 0x183422d827d0a2a) (w 0x554009800b044a 0x27fc4554369857e 0x28a205fc5d1017e 0x2fc41386c705ae))))) (q (q (q (q (w 0x67c3d5884308b6 0x6820cfc22506d2 0x66c1b48ee105fa 0x22aa0cfc225033e) (w 0x67c41385d10532 0xafc1b4822508b6 0x22b40dd415582aa 0x14ac26a419f9192)) (q (w 0x325c0b241a1952e 0x8960e18d0a8377 0xa6641385d11155 0xa642e584bb13fd) (w 0x87412e42bf904e 0x216c252811d16ba 0x4760aa89470f0e 0x4743868ebd0069))) (q (q (w 0x1c0c47840359192 0xb5c77884451086 0x4c005833d0576 0xd445581551176) (w 0x38442d89bf14a2 0x251c3c3880d038a 0x55415f88c90382 0xafc40681c51a16)) (q (w 0xd4057833c806b 0x1744413403581c2 0xd601a82be81c3 0x16a208ec5cb017d) (w 0x3d409641c1841e 0xbf62868676857f 0xda64a38e9b0a11 0x3ada1fcc5cb104d)))) (q (q (q (w 0xc9402044458b5e 0x3cec52880550083 0x11f44e68add1332 0x11141dd8eb7156a) (w 0xd0401a83f910b6 0x11160cd8d0087f3 0x116455a85991249 0x120e76883f987f2)) (q (w 0x294446488ad16f1 0x22ec6b484a90336 0x14ae42d803502aa 0x1e1c09882fd0ed1) (w 0x23c419283670a56 0x172436382d70382 0x22ec01a875f10b6 0x120c1fc88ab02aa))) (q (q (w 0xbf61fc88ab01c2 0xfe646488ad06d1 0x3d445580f301c1 0x111405f42fd85fa) (w 0x2fe2e885cb1156 0x209c6b482fd0449 0x2d5c04940bf817e 0x22ec46483f906d2)) (q (w 0x2cc435986c10f0e 0x3cc42d825d035e 0x4c41a080350ebe 0x55445d80bf0f0e) (w 0x232474d811c8127 0xd405f8093104e 0x5342e580c88127 0x3c4205fc0931086))))))) (q (q (q (q (q (q (w 0x210c0a680130016 0xf9c72740c98126 0x12946028b3f0c9a 0x1b0414783690852) (w 0xdfc33a867d122a 0x1c44a388990192 0x27dc37a82a10952 0x3c5c062832503f2)) (q (w 0x15405f8827043a 0x31440cc83bb0336 0x235400580f50066 0xd43af81551176) (w 0x23240498843029a 0x172410d40bf81ae 0x24c421814d01e6 0x22ac07080bf1156))) (q (q (w 0x1b844044093817e 0xb5c19e40bf9086 0x1442ab40c981c6 0x1d7c2cc88ab115a) (w 0x22ec42d81ad0192 0x232404987ab02aa 0x127a07ac29901c3 0x1004264411d81ca)) (q (w 0x2cf4314869d1392 0x12b425784e3030e 0x3943af88f1034e 0x244252849f0196) (w 0x24c3d588bb11aa 0x3d422c84891192 0x1440c341af82aa 0x472028c1a701a6)))) (q (q (q (w 0x6bc028875f0976 0x38441380f508b2 0x24c3d581551176 0x35c50d40519192) (w 0x3d606b860281c3 0x1a1a0d3c0d715d9 0x35c34441af81ae 0x97606b868a844b)) (q (w 0xbc214cc0d70bed 0x35c37942f181ae 0xda606b84f485fb 0x190a1f3c0d71685) (w 0x35c714440181ae 0x12b606b8e3c8907 0xfa257c0d70ac9 0x35c2c9403f81ae))) (q (q (w 0x77e06b81de8993 0x7227ac0d71809 0x35c258401d81ae 0x14ae06b86a88963) (w 0x9aa033c0d700cd 0x35c4bd426b81ae 0x159606b89ee8aaf 0x36a06bc0d70495)) (q (w 0xd5c1ae815d04ea 0x176c1bf812b064a 0xb5411f885b08ea 0x22ac76885d1104e) (w 0x19fc27184c10682 0x23c42fd86bd0d8a 0x1d7c79f83ec81b7 0xc2c2b8832b0f56))))) (q (q (q (q (w 0x7d41bf8b7b0ba6 0x23541c085ff15ae 0x7d624483bb0fc6 0xb4297835f10b6) (w 0x1c4c1e9424b8982 0x22640af80ac84eb 0x369c4eb8e2304ea 0x23a4125885b03ea)) (q (w 0x2204297802d0a2a 0x7d628584e30982 0x1bfc249880b03b9 0x2a720fac1f5124a) (w 0x10fc2dc84c7114a 0x92e271865b1006 0xf841f2871d11d1 0x249401686f684eb))) (q (q (w 0x13040fa87150496 0x263436286310cfe 0x17ec35e87090d76 0x1d7a06dc0db11e2) (w 0x1eac25d89cd120e 0x17444558033015a 0x23c42fd86c50c62 0x249406d818f104e)) (q (w 0xac20fac0db031e 0xe041bf85830446 0x10cc56b835f0be6 0x22ac016885b009e) (w 0x23a469a812b0ba2 0x7d444c892509da 0x36c142818f104e 0x1af433f898d0e12)))) (q (q (q (w 0x138c2fd86c50d76 0x22043f188d511e2 0x50c17640db8982 0x6fc09e87ab0e6e) (w 0x36c0cd885b035a 0x138c50e8a08837f 0xcac2da88f10b72 0x3a0c42d88271a0a)) (q (w 0x2bac17781f58ebe 0x2394294834c8497 0x63c0b88a0d0776 0xec406582ef0496) (w 0x3a0c24e849f15d6 0x9bc314424b8f56 0x1eac4748bf707ca 0x32c07f80fd0a52))) (q (q (w 0x26ea137c18f0776 0x9bc19184a10062 0x5c416a8459087e 0xe04312826a8063) (w 0x1e1c33b86b5154a 0x4ac1cb85db098e 0xc442a8a0d06be 0x235416a88f109c6)) (q (w 0x3a0c252885b0fc6 0x1bda018c43f1d9a 0xb4766826f88b2 0xc42608ecd124a) (w 0xac61cb8a0c8063 0xd2c5228379047a 0x7e40f681eb0196 0x1fe444d875b0766)))))) (q (q (q (q (q (w 0x6940c783bb064a 0x147c5fb42ed90b6 0xbbe06580ff0696 0xd3633a812b0cf1) (w 0xbbe177837f0436 0x2a5c07f80ef0215 0x55422a88810a5a 0x584284410b8306)) (q (w 0x23dc30b86bb0226 0x34c2698bcd0c56 0xc8a089c1ad0656 0x1d7a0b0c2d501fe) (w 0x52c3c381130ada 0x232442d810b0256 0x58441387f3094a 0x1eaa085c45514c6))) (q (q (w 0x1bdc52e810b0886 0x85c492410b82aa 0x105c0b889248227 0x6b450087aa82c3) (w 0x232442d813d1d06 0x9be137849e827b 0x1284137802d0225 0x27f41dd41138216)) (q (w 0x44c25280da84df 0x42c45d88c9027a 0x22ea1cbca0f0227 0x105c0b8810b02be) (w 0x57e0b080ad072e 0x12ec2eb894d0201 0xf4e07286f68767 0x2b40af80330765)))) (q (q (q (w 0x105c0b8839702c2 0x365c0fa415f8226 0x36c01681130062 0x42c45d89251192) (w 0xb41e98033027a 0x5860858113124a 0x58425281bf1191 0xd6a0b0c10b1176)) (q (w 0x5840af88990216 0x15ec13a84c4837f 0x10b425882f108ca 0x18a44e487090852) (w 0x43407587ab17ee 0x138c065848911aa 0x92c6d4805083eb 0x7d401887ab0202))) (q (q (w 0x4f406d889911e2 0x6fc492802d1192 0x44c0af81610776 0x1bda018c10b1176) (w 0x249401680310126 0x14bc31c402d8216 0xa8419682ed0c6e 0x6944bb82ef0446)) (q (w 0x1d7c3d5890306be 0x3c407e834b0776 0xb4182818f01fe 0x44c065815f1132) (w 0x12243f188d510b6 0xc618283a6805b 0x3c8206dc1830c3d 0x7c4424410b9e1a))))) (q (q (q (q (w 0x8601080488227 0x2ad206dc0db08e1 0x210209ec0ad0ffa 0x20b4421884702e6) (w 0x2ec43b78b5482bf 0x7740ea83da82c3 0x32c0c541a59802 0x75622a84d4837f)) (q (w 0x6b646681ad10bd 0x34c1ce41f58f5e 0x1d8c3d781f5087e 0x84425d84950946) (w 0x1e3c5c389e90792 0x3d2a005c00b1056 0x8341908a270bca 0x1154380800a83eb))) (q (q (w 0x7d43c783c90946 0x2cea005c9fd113a 0x9c01788f1084a 0x338c24d400b8016) (w 0xb2c190802b0672 0x3fc689820d1846 0x2e00587c10f1e 0x232c787812b0c1d)) (q (w 0x19442f82d5064a 0x26120fac84702e2 0x291411e8137826e 0x226c3fc80cb03f2) (w 0x5c403281f511ea 0x5c20fac3bb108e 0x15451c83bb00ca 0x16c4e2424b8312)))) (q (q (q (w 0x7e4044873b054a 0x28e435c83bb0046 0xa411780f9113a 0x283442f814d130a) (w 0x8c12587ae8047 0xdfc2db867511ee 0xd7c140827b0256 0x217c12a88ff141a)) (q (w 0xd040fa402384fe 0x1fe41a5831e80b7 0x1abc09b408985aa 0x16c16a87f9063e) (w 0x22fc380878c826f 0x22bc1068477187a 0x3544c686b9135e 0xdfc36886750196))) (q (q (w 0xd54506835f0256 0x1fb43b182510046 0xc9419a833b0672 0x217c16a8417026e) (w 0x128202dc17100b6 0x85c401823f0bbe 0x86c0a689851cae 0x8c02d87af0d72)) (q (w 0xc9419c83350fda 0x3cc07c89848047 0x4dc1058022826f 0x2612011c05b0f5e) (w 0x1ebc01186c70ff2 0x3bac10d402380b6 0x1ebc16a888906ba 0x233202dc023035a)))))))) (q (q (q (q (q (q (w 0x16c0a1878b036e 0x217c01181ad0f5e 0x88c1318b628047 0xd1c192831a80b7) (w 0x23dc4c9867506fe 0x7da09bc1890c52 0x6b614d83210466 0x2ab20dbc5b90901)) (q (w 0x1141a341f587d2 0x13d42fd4045868a 0x85e53a88588417 0x23ca111cd1f189d) (w 0x17042da424b8a2a 0x9d64f281d884c7 0x20541988bef04bd 0xe441c781dd0b96))) (q (q (w 0x259412c427f83b2 0x9fc13a833104be 0x7641c8838f03ba 0x97e2e48d8c84b3) (w 0x32c3f387251489 0x297c55a81f900aa 0xeec1c8839318aa 0x220213ac38f0662)) (q (w 0x260c13a87cb1eb2 0x97c36181dd0b92 0x76412c8301047a 0x944118878084bf) (w 0xe3c10a8e2d0a92 0x172c167827c842b 0x7641c981dd042a 0x85612f87b704b2)))) (q (q (q (w 0x17342d885d707b1 0x1b240ee85c70726 0x2e1a10ac1d9042a 0x3122118c0ef0976) (w 0x10e406b42598c26 0x25dc13685f281af 0x19d456b8b1703c6 0x62c314870911ee)) (q (w 0x9b60ef86c484bf 0x33ea13ac9d50775 0x4ec416427f8bf2 0xdc17d428190a2) (w 0x170c2da42a581de 0x172c17542d185a2 0xbbe2c583ba85db 0x98217dc98d098d))) (q (q (w 0x31443ea42619a02 0x107420a43458c8e 0xe4e25d8f4a86b7 0xe5e25087fd0945) (w 0x3ec0cd8393032d 0x66c3238b9e8727 0xe762d083938726 0x99c00683bf07bd)) (q (w 0x36007804d0096 0x30c0068f4b010d 0xe741528121024e 0x2ae40d580ef006e) (w 0x361c9819b0dc6 0x1cc2061cf1d1189 0x3be14d829d0466 0x3408d845709b1))))) (q (q (q (q (w 0x3408d41219572 0xebc15b87d8824f 0x49c00980e50176 0x2ae4371812109f2) (w 0xec2d541218356 0x1a0a119c4f9075e 0x242c119817d05ea 0x66c08d80bb08ae)) (q (w 0x6ac55c86e3001a 0x52408d417d8722 0x3455c812102fa 0xc9c62985848243) (w 0x343ea87bf037a 0x5f6090819b138e 0x340be83ef0fa9 0x486090819b138e))) (q (q (w 0x4840ac80b10629 0x3ac0cd81930fc2 0x66c13041598fc2 0x172c25a417d82b2) (w 0x66c31981bd0372 0x5f40ac871705d6 0x3ac11a83708373 0xa6e10a85788467)) (q (w 0x6e2152c2350c65 0x21120bec17d0466 0xa920dcc23300e2 0x1852152c1590336) (w 0x91437d42f58282 0x138c1b38a2f025a 0x12ec2508985079a 0x2af41dd800d0f7e)))) (q (q (q (w 0x7743e883a31026 0x13417a839f03b6 0x4842e5800d0336 0xbd43dd871705d6) (w 0x6e4006819b009a 0x4a217ac19b1786 0xbac15282f50b96 0x4840dc82330e2e)) (q (w 0x29b413341b982b2 0xef401842a5937a 0x8d44de849704ce 0xbac00684450f7e) (w 0x5640be82330e2e 0x5640cd82610372 0x34222841082fb 0x285a0acc15902fa))) (q (q (w 0xa541dd417d854e 0x8ce22682628373 0x390a11ac0730775 0x144c24f82670162) (w 0x49a14ac0e50176 0x171c22c412782b2 0x12ec09380e5093e 0xbd60ac86e30186)) (q (w 0x22c04089af05d9 0x2cc0bc82f906ee 0x66c24f81230162 0x2ec07282f5001a) (w 0x24b409484bb02b2 0x484133804d0812 0x2ce17a85130026 0xa52090c4b90fb1)))))) (q (q (q (q (q (w 0x66c09080b30976 0x6ac05d80e50026 0x2ce0ac8ab902b2 0x6e19d89910035) (w 0x56437180b3024d 0x3041b981788167 0xdd432e811a8183 0x2cc006819b0096)) (q (w 0x4860d58ab90dc6 0x4401c86111069 0x66c08d81470182 0x2ae437180b3001a) (w 0x2f2060c1210356 0xe41338011059a 0x51c07280bb0fb2 0x13408d82b70b56))) (q (q (w 0x6ac27e81210182 0x340cd86e31572 0xd8c42d40398166 0xd140858192817b) (w 0x66c3f081b301d6 0x360598039001a 0x2e7c13081bd0c65 0xe40068a01064e)) (q (w 0x32ca006c19b0166 0x3ec0e18c51158e 0xe60e183450bba 0x1edc6278c5b0139) (w 0x32cc32381dd0f76 0x1c5c0e186471a02 0xe601c81c304c2 0x1e12059c09f0775)))) (q (q (q (w 0x30626e84f30ed6 0xeea072c5cb0b45 0x339c1dd40fb84a2 0x48e39a83ba8243) (w 0x1aec1b086050aad 0x23dc15082a30cea 0x3540328bfb12ee 0x13841dd412786ce)) (q (w 0xe241ba86dc82b3 0x94627683ba82f3 0x49a130c4311da1 0x10c442187e311aa) (w 0xa562f583ba824f 0x5a166c45114b5 0xeea176c1831c8a 0xc94200415b82b6))) (q (q (w 0xbe669083ba85eb 0x233218ac90d1161 0x1bda1a2c3151666 0xe4414d436182aa) (w 0x399453b429b8026 0x73c14743639172 0x3bc624437183a2 0xa3c23c828c86ef)) (q (w 0x83c12c83768713 0xb9606582e484b3 0x264c12d837d09bd 0xd9c17289010c52) (w 0x4b402442e58276 0x102a1bbc0cb01be 0x75c62a437d80aa 0xdec0ee83308727))))) (q (q (q (q (w 0x9621bdc3c302c6 0x1fec12c439d9d5a 0x183c33a805511ee 0x1221d3c13b0706) (w 0x9641dd43b3815a 0x35e14c80d684b3 0x155a14cc0790ded 0xcb430283bf89ea)) (q (w 0xeac35243cd8852 0xf4e0958c2e8757 0x26643bb80af1499 0x7721ecc20f135e) (w 0x172c40e43db88f6 0x31543b981d687bf 0x20bc69c43e995a6 0x23ac13343ed841e))) (q (q (w 0x14ac112825e87df 0x89624684a70a06 0x1592040c0370101 0x325c08a8e7709ba) (w 0x1f8c46a81550f0e 0x4560c180650862 0x9da12fc2a7185d 0x1f8a204c1db03ba)) (q (w 0x1a02205c1cf0e32 0x13944d2407380e6 0x1c2408284de882b 0x19d433b8667131a) (w 0x10e4256410586ce 0xca6194837e883b 0x3ba219c9cf04cd 0x83468983210596)))) (q (q (w 0xb2c5b7444381fe 0x14dc60d870e888b 0x112407a86a088cb 0x11c611e80a48893) (w 0x1a23aca5d0885 0x382c17182ab055a 0x264c33a84df1766 0x2404231862911ee)) (w 0x1e09d836704b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,18943669410329915171187442776304508942),(2,31738066279019207557824551),(3,1393951762444975517780758790507484058292051990),(4,69823620530031943375626354),(5,7932937717442126250098),(6,1761313),(8,98967590600851),(10,14161666199),(11,5829734127279257632800),(13,69823436044559212833063027),(14,1022662088029581465168818470943),(16,8486484176283508367392),(17,102816619135090),(20,13893034119),(22,118210050277488),(24,15436562487),(25,118210050777247),(26,87421443268720),(28,118208171581585),(30,1753143),(31,309515236545769524621889232925),(32,55918980662457585532928014),(34,1414163272303001611),(35,7464206541237453734074509424951330),(36,1753174),(39,7158183480143924740210),(40,80821755969562),(41,65289927291493458249924742),(44,986406528108871734),(45,282280554205729115229970063378),(47,10551947481160811274251),(51,193132550029904561722414415878),(52,716157013214765191),(54,1277980),(57,69823546711526053099462801),(63,127005874454574),(64,62266099888743916917350537),(66,64986219916900675764797586),(68,846779546632380530),(70,14362787999),(73,10671513712),(74,119309226369078),(78,15435522103),(79,932341340871843987),(82,765690009562390577),(86,127008090284239),(89,932333094467428398),(91,96718677764131256539545629),(92,1072111387911702669827462397966),(94,87420973473856),(95,539798076791228337436114542617),(96,579422132498087639903411904605),(97,126454441230369),(98,7932942225441410826304),(99,534854175943384603354314457224),(100,100615582802034),(103,932345739924988055),(107,2292159902540378463859745679818758),(108,963870386419859479),(109,65893172486485231494725663),(110,842273747176349831),(112,264949393471234821048244518918),(114,69823841890960827084955703),(119,833264898855452814),(122,1841990940500246534),(125,102815948431406),(129,15436529808),(130,6510963002542203947807878729392159),(131,972895730905170071),(132,1044953323332116595),(133,842258351462817825),(136,13577312604388663361575),(137,8670811987840976789619),(138,298122249430545900926413622530336700497951),(139,11142481997694742421518),(140,2535585955985303143781221217329166),(141,86871217586209),(142,972895731106128019),(143,55616380669045303061651592),(144,842268248410013742),(145,127006881947694),(146,569517102945257196904988704902),(147,253190852144223991425442542907465159401497),(148,995415378846400626),(150,1058472920454709362),(151,12148154512),(153,62569069307998211073687698),(155,30409457654975815814022800758880288782),(158,69823509831548701609443443),(170,14698045552),(172,1058448727105191982),(173,571996610354788220889556426798),(174,102816686727334),(175,70729023050615381633130528),(176,1035952173807517878),(177,8523364149785433104498),(178,3205006988523055038949579540348942),(179,7600900817820719300686),(180,8634062633025789968498),(183,747786514412194790885234630746),(184,102816619053134),(185,309519165923766780676683456544),(186,1032479775902164654429017956383),(187,126456051933263),(188,68613440133636077340803186),(190,37783101309038718284652591),(191,87415134281760),(198,12215115830),(199,102816619552880),(200,279804675603032996262539829282),(206,86871888822305),(207,12987471681782182281295),(208,986406529988247702),(209,1053944578527313966),(210,8670960626971927199878),(211,1012721393541430119660534218762),(212,34155069282443883503108113),(213,10604380193),(214,55314997863460324112515214),(215,1787984033285242952),(216,8523418197380618772594),(217,10470162465),(218,932345737843834913),(219,124252666609747),(220,792727004046802990),(221,3772919422483864392096248014045198),(223,1288112508703596558),(224,8523220017003560591474),(228,8296297847301297351307029624668192),(229,8670987641972487307438),(233,13825622150),(234,990912328974418034),(235,106663836270726),(236,106664104706182),(237,106664641577094),(238,15234908294),(239,8782530966035846037480816169443342),(241,14905419600110310195234),(242,106663970488454),(243,106664238923910),(244,106664775794822),(247,12483526717),(249,559614792110191595643278082162),(250,13355924648407215857675),(251,810744151738220686),(253,8523413693231168536719),(255,10847144912192706764806),(257,792729753027223687),(259,569508637291333108608163766304),(261,8276094665860160089355107862577177),(266,11476811910),(267,1053944571681431595),(268,8486322025257252274310),(269,842273745968218226),(270,968376736571383955),(271,1058466318552809536),(273,62568368277671967506710670),(274,11419096710951953371158419721114710686990812307470),(275,71032878246906568029356166),(276,8671005660764881961024),(277,4766906060981850556087284066836595),(279,842273745229897842),(280,127008022667399),(281,118211795632242),(282,113809185431598),(283,1058448726903808046),(284,1058472919313989746),(287,8338910223695779127410),(293,71032915243979706371031154),(294,27506087995559712257204246),(295,10994750418568285085706),(296,1058472918575366190),(300,1040432129304018990),(301,309512515282083774287235506198),(302,1837523629186318408),(303,279794096136939706915794190362),(304,126458199285839),(305,117112082677874),(307,116561924391106),(308,824246153117843568),(309,386577386038335460941741772061737450971162),(310,7159938197743712403565036066562062),(311,118211392626734),(312,1098997070763810930),(313,66195846811884692344004763),(314,1044962120432017454),(315,1017933926738837618),(316,1058470170803470504),(318,124258908258418),(319,827014676446789690431554240526),(320,981886977643372571),(321,932332544376094855),(323,1059696320886729280101571313679),(324,1040449725315604646),(330,70728580571992677029470240),(332,932341339932188784),(333,129207784464518),(338,968390482211733654),(340,5866753746454557630511),(344,842273747042017394),(347,977399330331181209),(350,1040455772629491847),(351,8671010164365583343730),(353,3691708065215589379378009461702673),(354,11289920815357093109778),(355,127008761389254),(356,842266599142613106),(357,100617462112370),(358,124259512524914),(359,102816485367922),(360,115460868825202),(362,102816619585650),(363,100617327632498),(364,788217355763310625),(365,837769598330101906),(366,950359589014364275),(367,8486470661086043594866),(370,4685689757393031021134186086137887),(373,12214255649),(374,4612122917624860639263),(375,127007485648942),(376,7707625168855826912316079257256008),(377,114856586867443558987186241),(378,251827895190904785020087485457190065922082),(379,100617260703894),(380,1058470170803527726),(381,1860037229746470938),(382,4317051569790144544820),(383,12214255646),(384,6899906536317224271986),(385,9002857884217955819673),(390,71032915284523648158122098),(391,309512515282083773737479692314),(394,981886979790856219),(396,968386083359498375),(397,828762947891413043),(403,10200817688),(404,37783211994006760236449824),(408,1040455772025577647),(411,720663362091032723),(414,100617260572822),(415,71946777714161043026866710741162213408),(417,71031550081329411241590898),(418,4422025836307296327102214801981471),(421,6936818045460558168178),(422,1445740694684819470),(429,71334740857013389673750668),(432,14697939056),(433,579421828753873606565806997535),(434,8486326530504804843567),(436,247617025508246573941046968348),(440,166029410197518),(443,8671010108833265868823),(445,579425761784673012572466045042),(446,127007485247503),(450,15089589791725851959306),(451,10588994101595125514272),(452,91282533294836266733715470),(453,824246153520488512),(454,102816619528327),(457,69823804979453883915059334),(459,8043748798918967836787),(460,581890458266291085233161035922),(461,66196621651694782652825747),(462,8523418197379008290958),(464,96768432914478),(467,38385170492553433296406812990801969183),(469,581898317464849825274986209434),(470,119311441690818),(471,995415927595483293),(473,127008090218582),(474,73753035258635561605455986),(477,1425454),(479,8276094665860160089348510792810521),(485,963883583378350214),(486,3925101312742167678799194081404364583195639833),(487,896306371543924372040243961903),(489,46848273857044879218393120),(491,12214599767),(492,4766938251352618809032218267271283),(493,8670992152169318375558),(494,6715330995445109481526),(495,12214755424),(497,309519165923766794971609792538),(499,14942272545964605792262),(500,69823804997472681343860919),(501,7343049349592778218679346689310730),(502,571986937915114554886817103987),(503,584374197285107618698757382289),(507,119860593524939),(508,12987489730268505505904),(509,70730646931632093517693062),(510,128657491869899),(512,155186539809358292502740654338078587346978),(513,199018786078797),(514,8634112174819908829287),(515,1040432131183132718),(516,8080642284867095150706),(517,1360122824748253219),(518,14362239040),(519,8080516178032161185927),(520,80274013601825),(521,7933054826979316392071),(522,29319808766378283138105373),(525,12322780866295170981919),(526,15053106176229534081117),(528,7932937721842857205875),(537,7933054828629255012494),(544,102816619503751),(545,7932924206643713990770),(546,824258247879999602),(547,309517351944682983435171766286),(548,282276323961615239049438642182),(550,118211795902578),(551,968387730009702535),(552,120410819158130),(553,117112149532786),(554,120410953375858),(556,118211661160562),(557,120410684416114),(558,981902380739747986),(559,824254949747744864),(560,129207784415402),(561,18136064199188913963876374),(562,4766906063399554643885248539115634),(563,69823546725023105737212018),(564,126457663111265),(565,126457663111246),(566,100065222451254),(568,639573273856057387),(569,1040434330542088306),(570,8080642278821727363186),(573,1058466322848080019),(574,1040449725315408017),(575,8523359645634909061254),(577,14942425704640249831496),(578,8486484176285388226592),(579,73752592536779443454320793),(583,100615582834718),(584,100617461899411),(585,8486470650642897944723),(586,70730536107031019956461714),(588,129207784399023),(589,98968060395688),(596,824246153520504977),(598,15053106169082507141192),(599,2535581007247792759326507889188896),(601,1035946126091075698),(602,968391028141899890),(607,65591752859460905487974534),(612,14942074387581001416719),(613,8486488680436113793171),(614,107212048310351),(617,2398346975798534291481),(619,7600932343567262728207),(623,94905288935630121780789279),(632,37782879876059936313393181),(634,15052993577442018426905),(637,981870487116668955),(638,13087522849),(639,986407080079573106),(642,8523382164185217736858),(643,128658296979562),(646,1032495794575179479080858001434),(647,2398324453952106733582),(648,194621209362531),(650,129208120270962),(651,11806564761258542170144),(652,15436898419),(653,15705333875),(654,8523382168583801094294),(658,579425459663930110099156361350),(659,6899906535768945041562),(662,986406526230118514),(667,1058442131310518414),(674,16376160370),(680,1621353597059530792),(683,1010265462141132823407404638240),(685,8486470661088258408595),(686,7708172341677700124820318760296474),(687,932345739992227975),(688,2535585955985303166299219354181646),(690,47688082829932397421023843468236267546),(692,1022604971449958754996294475818),(693,113260503490713),(694,986406526162886770),(695,38386042735230309766337391595998986354),(696,1002817873374779577945752330262),(697,8670987641972487217325),(699,856725237389422652494229135419),(703,8523382168583599734931),(704,1044962121572802695),(707,127007485730951),(710,86745039536134485736423450),(711,15906717868),(712,15906472108),(714,8523413693780991590574),(716,118209782112370),(717,1058472917770510450),(722,8338910223695174844530),(723,4612203982417885093917),(724,824250001945419890),(726,8043465012764586795031),(727,1040449725315539103),(728,134155586912370),(729,134155586650226),(730,134154512908402),(731,1062978720179241074),(735,542278794823679445675146977338),(736,16443416690),(737,16443154546),(738,127008023109785),(746,14362984534),(748,86441553675610017862246425),(757,70727547500261010250784800),(762,98967590625448),(765,12987070831177367224352),(766,6752224486338085789729),(768,819754099772031091),(770,15089887040847405711394),(771,842273747377578119),(772,3514655),(773,3547451),(774,873801144060657778),(775,19647110820264355939172366),(780,118211392823431),(781,8523238035801190350995),(782,3318043),(784,3416349),(785,8670987648569691291822),(791,247605237042488134778759692312),(792,3547423),(794,1558361475721682970),(797,128657223237738),(799,3186983),(800,309519467786282299260091490318),(802,3350823),(804,8670987648019868516524),(807,34155069282441135797829663),(809,7158178973245829595250),(810,3481903),(812,3547439),(816,71032915266509249380204658),(817,3383607),(818,23878683261842879380979743),(819,3383611),(820,14508844018487257410486286),(823,3121467),(824,8043600154838469697559),(825,4766938251352914047015436273533078),(831,3547457),(832,8523382166934332653710),(834,1040455770481967273),(838,12765583798203610259485),(839,1040445325121503367),(840,842268247806033966),(842,3383631),(843,3481935),(844,968389380552056946),(847,1017933926604423282),(849,104576031409769848825667615),(854,2842945),(856,71032915284528045936205938),(857,3514715),(859,1044962122311065775),(860,842273746773524594),(863,115461003321458),(864,3514721),(865,86871217586206),(867,828762947421626482),(868,126453636186214),(870,70730683775565250262589585),(871,118209782145136),(873,14362239088),(876,113810661818503),(877,3416427),(878,6936818041063652671602),(880,981886980864598043),(881,10604445729),(884,10604380190),(885,32342381650910976496230442),(888,86446239720617418101612558),(890,9664077871),(891,9798991984),(892,124259109585010),(893,128652659441770),(894,69823546729544850863652978),(895,15705358563),(897,37782326473739374294351901),(898,124259244089458),(900,3416445),(901,37783211994004011390222362),(902,972895729294139506),(903,8043744285425212391538),(905,3383659),(906,1017931725836279922),(907,968374535870193809),(908,11142342363015744405542),(909,68312352552529565769334898),(915,8080516178031825715357),(916,118209782366361),(917,71032915262005098922950770),(920,98967926169768),(924,37782289539703984942719001),(926,986407080079966322),(929,30908242676918713102727459530913218592),(930,708167594758010030823435526176),(936,8523233532200489115763),(940,777500097263769101223275757627),(941,69520134538887693346340978),(944,986399381619105906),(946,8670987648570161225843),(947,127008022913159),(949,990912325082046578),(951,8338914727845095194738),(953,8523382168583600005267),(954,569508639874179046496250413171),(955,6863013045421294633075),(956,1058472919716937842),(957,124257364779122),(959,569508639874179046496250486899),(960,98967590600871),(964,68312389324404028024438838),(967,15436529788),(974,117658348314654),(982,1040449725315539089),(984,968387730009694353),(985,8338896710697739272306),(987,100065357119542),(989,102264380375098),(991,9798991936),(992,1058472920454586482),(993,113261577363629),(995,8634062628076712738963),(997,113259496652878),(999,52174511276858908223245567086349860904),(1002,9798991968),(1006,126456320933946),(1007,13825949754),(1008,10470228001),(1010,1098981675721973874),(1012,23879015370781403396653070),(1015,102816619602055),(1016,71032952232058840738758770),(1017,986407080079450226),(1018,972895731307430002),(1019,1099002568590942322),(1023,7158183480144126066802),(1024,1053962174002225353),(1026,1040449725315375251),(1027,127008761307337),(1030,824246703410593939),(1036,3732416480631746550397719739105311),(1044,37782916774041237999403034),(1054,1040449725315776706),(1066,846779546565165170),(1070,1035913683047817277),(1075,8043618185727237677083),(1080,8080651303615316115598),(1081,126458468417626),(1089,102816619585687),(1090,309520072249192106574746091552),(1097,34156139369243294849949728),(1101,842274297670320242),(1103,115461271756914),(1107,15436791923),(1110,117657945636953),(1118,1441237650182111264),(1132,113254932553775),(1133,119857371389982),(1135,842261101920067731),(1136,927828391099752463),(1138,23879015370789649801011222),(1143,85770296361021),(1147,3383583),(1148,71032472544640484764606578),(1149,981897974974750798),(1151,8670816494190054449266),(1152,10551947470165694996502),(1153,927828392173494287),(1156,37782473903561930608689177),(1159,1017916332539568242),(1160,127008761110697),(1162,3383599),(1163,8486484160886587252763),(1164,2892063),(1165,1035907086716551265),(1166,126453501706337),(1167,86871083065374),(1169,240188176272918688670088126495),(1170,15436529776),(1171,19647258394225192691089440),(1174,127008023109834),(1175,990912328974811250),(1176,27808651527886044909617183),(1177,34156139382775536758947882),(1178,824246153520488583),(1179,129206509478030),(1182,8670956105778502721650),(1183,37782916774043986778521632),(1184,8523269561548874834054),(1185,1017933924859535474),(1186,11806425149669892284448),(1188,2482463),(1189,85769423659067),(1191,124257096343666),(1192,282280555164973319511150526504),(1194,1058472919582457970),(1195,1040450275608043655),(1196,11806479192865420779552),(1197,10551947470165694996494),(1198,86441775180659589822799886),(1199,11142315338119512449038),(1200,7600878300365559554063),(1203,968374535870169230),(1204,126457662562382),(1205,1017933924591100018),(1206,14508844018487257410519054),(1208,7158165463546794860658),(1210,6863017558368448749683),(1211,19647258394216945615552526),(1212,128105655492774),(1215,19647258443769736394440730),(1216,8634044614227690414194),(1217,117657543163990),(1218,9798991996),(1219,3121473),(1221,707150362641645626),(1222,3383643),(1223,981902925864427635),(1225,3416379),(1226,2580767),(1227,927827290380279867),(1228,7785363769252576936051),(1229,34154552733070276633559054),(1230,932332544107634721),(1232,14765744323),(1233,569518312461471699435135221875),(1235,8634004010904221769771),(1236,14362787904),(1237,117659959279646),(1238,14362787964),(1242,29319845722916825407553568),(1243,986391133402873998),(1244,986407080079843475),(1245,968374535266123910),(1246,14430003350),(1247,932341340804694166),(1248,124255217016946),(1250,19647258394225192422604814),(1252,3416411),(1253,1058472920119394418),(1254,127008023109774),(1256,8634067138824910782578),(1257,8080642278820653785222),(1258,1044962120432017583),(1261,932325396946477086),(1262,15503745190),(1263,19647110820264355939139598),(1266,107214867447922),(1267,14508844000472858901004302),(1269,127005875183751),(1270,842274297670262931),(1272,3481969),(1273,14631010397),(1275,19647110820272602746191886),(1276,118211392684167),(1277,8154429267762761384050),(1279,972895727683526770),(1280,968376734893449369),(1281,2974017),(1283,1695939),(1285,70729318626425204192100466),(1286,842273747041992818),(1288,102816753819802),(1290,19647258443769736931311642),(1291,37782879758955350617096239),(1292,6936818044912748806259),(1295,11142315338119445266446),(1296,19647258394225192691040270),(1298,986375739971518560),(1299,1053944579131490446),(1300,115461137514610),(1303,37783211921946417352228890),(1304,1058473471284396146),(1306,129207314800782),(1307,13825605729),(1309,7158106903557029683334),(1311,103915594293390),(1312,96218677321870),(1313,6899902032168378056819),(1315,14698438810),(1316,96768164479022),(1317,824246703410585742),(1318,1058466323049865370),(1319,7416487435123968778406),(1321,79169199677487),(1322,14020088508102268911676),(1323,972895730905194646),(1324,1445706064028385354),(1325,124259109847154),(1326,986406525491798130),(1329,118211594215559),(1332,14020088509750529499165),(1339,29319845736439718850330655),(1340,986402131606552718),(1342,113812541137055),(1345,856720401243413320762238025787),(1353,8154384215269987958920),(1355,120410617782426),(1358,14020088509750865256508),(1360,512550096525354522710328467478),(1362,11806479192865420607517),(1363,13356005721448725102666),(1370,1040449725517127830),(1371,12765709902292852490266),(1372,10604478497),(1374,788217356233130129),(1378,100065222598710),(1379,932347937874485393),(1380,932333094467453073),(1384,10551929453568162258970),(1386,8486331036855090659496),(1390,116010826260627),(1396,1058466322848432274),(1397,118761685926023),(1402,927827290380312637),(1407,1040449725516931207),(1409,96718234826095207838384153),(1415,1058466873409683661),(1416,12214992950),(1419,123617277192009961460531234),(1422,124806851977367),(1423,15680295474736128606282),(1424,1630427866926506058),(1428,117269494144196338226946082),(1430,981886983818403975),(1432,1059731987518848873676346228762),(1433,37781330205425513064038426),(1436,4612208486017445355549),(1442,129207784677578),(1445,873795096478564498),(1448,932345738918355079),(1450,15436791990),(1451,118207567044691),(1459,14020088509751939129436),(1460,113261912268854),(1462,62568626423976765698785326),(1464,1040455773166428295),(1467,2292152473388800892537029227970585),(1468,309514329630174497402702397472),(1469,122105197422654854925770786),(1471,13825916982),(1472,1040455772226789511),(1473,4612122915974116933661),(1474,1058459725644292241),(1482,6715317473095985897526),(1487,10201727009),(1491,127008023060630),(1493,102816485294234),(1494,1040450275608289415),(1495,11806479192865622130720),(1496,15436529779),(1497,11806479192865622065184),(1500,1058448728716075162),(1502,842273746773524627),(1507,14020088505352482938909),(1509,113258020085857),(1511,130306826453197),(1515,129206509478086),(1516,1058472920455176397),(1517,15436529760),(1524,1044962122311327951),(1526,1040451924875927757),(1527,1058470170803519662),(1529,1058449279075868826),(1531,10551893420373096783894),(1532,10551929453568162258958),(1534,896312544523829383),(1535,124807925784691),(1536,120960977551507),(1540,6899902026121131114550),(1541,8670987648019868508330),(1546,819738702581866553),(1548,103366643761299),(1549,824254950418817166),(1551,10551947455322220896270),(1554,792351447766887042228163149856),(1559,19647258443765338347929626),(1560,19647221500734295821754394),(1561,103915862761628),(1563,106664641618054),(1565,8486470663288824971407),(1566,8486470663288824971398),(1573,873794544776364166),(1575,932341340804628614),(1578,1040455773166624934),(1579,13893132430),(1584,1058470171944501402),(1585,1058470169796755610),(1587,127008760782983),(1589,57128054056024804384047118),(1590,100615985487958),(1591,824246153319137366),(1592,8523269561548874702994),(1596,129207784546474),(1597,113257281757248),(1598,13825351744),(1600,15704367200),(1601,1035941176207614049),(1603,1687616),(1604,10603847710),(1605,13825720350),(1608,126450683093071),(1610,7600896314770914394139),(1611,837756402579406875),(1612,12987070831177165439005),(1614,119861130215514),(1615,927828392241012766),(1621,986391134678106271),(1624,824241204979875926),(1626,927843785403801658),(1627,1040432681274704047),(1629,1053959970750283865),(1633,1179712),(1634,824256600088977543),(1636,842260551895662656),(1637,968375087236817043),(1640,8523413693231168536710),(1643,9664471104),(1646,87421443252359),(1647,127008760971335),(1649,837765749569536142),(1650,968370137823658119),(1655,102264245985338),(1657,716157561896435770),(1658,837748703112208442),(1661,119860592648282),(1663,23878683284360327426474001),(1666,65289927304997659861041304),(1667,8523368657782637453447),(1668,13825220672),(1669,1687696),(1671,1053962723422486682),(1672,968374535870103686),(1673,968374537145409671),(1675,8523413693780991615123),(1676,7932924197847889485967),(1678,127008760971369),(1684,65289927304997658451706002),(1691,990912328639144093),(1692,873799495061749894),(1697,128105386918038),(1701,86867928801310),(1703,1058472916629209118),(1704,129204831371294),(1714,1035941177348661382),(1716,824246703410618515),(1722,126451421331535),(1723,828762947488833683),(1724,824246703410593945),(1725,8707921672960638042284),(1726,7158165463547801493650),(1727,7158160955549053804686),(1728,981863891188064349),(1732,932346290217803935),(1733,824246153319178382),(1734,107214665932886),(1737,129207314800775),(1738,981871590655615127),(1743,124806650757288),(1747,85769423691837),(1757,1044962121572728967),(1761,85222285762590),(1765,1040432681274720431),(1768,126454440845342),(1769,126456052301854),(1770,1040418382992457758),(1773,846779546028318867),(1774,8043708243427744768027),(1779,981897975645864011),(1780,264946977058585753522872246294),(1783,98967590600800),(1786,7896044219949998620695),(1787,225322920576877649162462814222),(1788,1035926881885814886),(1789,100615380738087),(1797,11806425149670160719904),(1801,197919140020263),(1803,23878056036510077672480790),(1805,109412398870107956040917039),(1809,1022419930287661190),(1816,11806618804453869215776),(1826,37782510941182860168790047),(1827,23878388113937700028153887),(1833,102261091590202),(1837,1053955570891857998),(1839,113262180704314),(1840,7859141725703172726934),(1841,98967590600816),(1845,927821796580663393),(1849,100066162270238),(1851,10551803340134145040398),(1854,1053944574902657067),(1855,128658296430698),(1860,126456052252696),(1864,927827291655610446),(1865,85769423954013),(1867,128656685768782),(1868,111229809408576032768532528),(1870,14020579451587936239676),(1875,69521167673662056447795350),(1877,981886981669904411),(1879,127008023109827),(1880,1053944575707963435),(1883,15435980912),(1888,1035941171577012321),(1889,1053955570086527073),(1895,114856586921469712085499964),(1896,15436791920),(1900,824246703410520199),(1901,1753203),(1906,87421711753363),(1908,657604719426805857),(1909,873798944500736151),(1910,8523269561548874711199),(1912,873801144329461894),(1915,11585118260681968443421),(1916,129205636579462),(1919,873802242028880006),(1923,842260551761551505),(1937,97019654687312215718232095),(1940,11585361481450796834863),(1942,14497276099),(1943,569517707998458322523526422662),(1945,13577312604388730609711),(1946,777488611213829415970521333810),(1950,932333094467477639),(1952,6862837375893064073265),(1954,1414215499172503602),(1955,954879131560116373),(1956,1040432130646196270),(1958,12765561280206010277919),(1959,15435563063),(1960,15436529728),(1966,282280554095039643588122443799),(1969,859185701154617269142688104474),(1970,859185698018648258062359674903),(1972,8322293839),(1980,657599217237499929),(1982,95662813470735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a23bc6091661 0xd245d78bb30132 0x23dc4c9867509be 0x16e09d83670c52) (w 0xeea035c06b0775 0x110c1dd40998abe 0x131c5ab85fa88f3 0x18a447b89c90d76)) (q (w 0x15449b448189c6 0x125e2b28188891b 0x127615b8a5704cd 0x126a253c1750ced) (w 0xc7c19082cb0402 0x12e62718aa08963 0x131632c837103bd 0x233446483670351))) (q (q (w 0x20e444783150e5e 0xc6e18d83468353 0xd9c1728f7d0231 0x136621888f11086) (w 0x23ec1b381051849 0x22644318833113a 0xeea26cccfb09b2 0xd9c1728c251e46)) (q (w 0x223c45888cd1192 0x1364270c83910de 0xf7c2e58b6889b3 0x190226cc4d907bf) (w 0x23c417283bb1206 0x129c61242e58306 0x10c4431889d06ce 0x138467d8e5f05ca)))) (q (q (q (w 0x1ab45d742e589b2 0x240420c830b156e 0x10c4478858d12ba 0x261c5d744198276) (w 0x24041bb830b1d3a 0x22741b3813b0b1a 0x33ec72f841911f6 0xdde17284d916d2)) (q (w 0xc54466830f1039 0xb941bb88391162 0xc3e19a8cca85cb 0x3ada16fc0f705bd) (w 0xb944b483778862 0x1542218ef88833 0x220447884438c82 0x227226cc2df0862))) (q (q (w 0xb7c26c88630886 0x1943208f688887 0xd9c2538bb289b3 0x136444c82a7113a) (w 0x3da2221c4430776 0x124722889d1c8a 0x10641728e5f0886 0x15dc7b28de88887)) (q (w 0x10c409d818311d2 0x397c7b4836709c6 0x137c1718f5c894f 0x18c43058baf1202) (w 0x1c4415682ab0cfe 0xd9c72d8a55127e 0x2264448889d11f6 0x397c18284a7112e))))) (q (q (q (q (w 0x7da155c4190886 0x33ea171c5371836 0xcd425842ab8556 0x15429b8c1b1bde) (w 0x16c3a2895b0776 0x23340d480070196 0x60c2ac88c90b8e 0xb944628839060a)) (q (w 0xaac458888f1182 0x6a62e388c4800f 0x206426f82ad12a1 0x18a419282431326) (w 0x240412d8463049a 0x1122121c367060a 0x1acc03186a30136 0x16c598895b00be))) (q (q (w 0xf8c27382430196 0x1f4c18288cd06ce 0x22c444784891182 0x1734024405f9bce) (w 0x6a4464805f00c7 0x231418a8007118e 0x1e17282ab1072 0x2f6c00382e508d1)) (q (w 0xeb2003c2e5000e 0x84c6dd405f87e6 0x93624b87868487 0xebc0dd425b992e) (w 0x3a4c0b241bb89ba 0x179c18d4165992e 0x2eb40c486291326 0xeac1b086cf0256)))) (q (q (q (w 0x15640c181bb02ca 0x59647883670aa6 0x154032839d0775 0x3be20b2c53b02ca) (w 0x10c40aa816516e2 0x6ee218836082cb 0x1c72f81650486 0xe445a289a082cb)) (q (w 0x5960038165072a 0x60c26e83af04b5 0x93212dc8d50fc6 0x1f8c0c18c971d26) (w 0x2dc41b0424d91aa 0x10c400381650a36 0x17c60041659db6 0x167c79a405f9372))) (q (q (w 0x218c26e83af0be2 0x4ac1d58c948557 0x3d420e85f0855b 0x10c00c859f0582) (w 0x6241a48187068e 0x60c2a982ab055a 0x199c47b87c91122 0x309433b87090cea)) (q (w 0x10e431889d06ce 0x16e42a383170bd1 0x17c425b83bd174e 0xaae44e84dd0556) (w 0x90c155805f1df1 0x19dc33387090086 0x22741b38c250cea 0x10e43188990306)))))) (q (q (q (q (q (w 0x3a6427585bd0321 0x27c42a58e9d0bde 0x19dc33d86b70e12 0x12bc2be8c250776) (w 0x146c44b889d06ce 0x218c44c88910086 0x1c0b28edb0f92 0x2bfc0dd40439cbe)) (q (w 0xbc6a1405f88aa 0x3be41098a310472 0x126a017c51512d6 0x32dc6e582cb0f86) (w 0x289a0b2c5550bc6 0x5944ea83cb0056 0x96a0b2c02f041e 0x20404541918862))) (q (q (w 0x49c3af81c7011e 0xa8c026842d044a 0x33fc5108737053e 0x23c473e824d06ce) (w 0x1940c187e311aa 0x99c21883ff0776 0xeec032819113a2 0x17c017804902ca)) (q (w 0x2060038e5f0086 0x154c4ea83c10375 0x10a411285088117 0xa8c150833f0d8a) (w 0x23c473e83671442 0x10c403287e311aa 0x69c4ca87ce811f 0x1b7c33a81f506fe)))) (q (q (q (w 0xa84288833f0ad2 0x120c51086cb0546 0x23c473e84ad06ce 0x1943f188d511d2) (w 0xeec218808f09ba 0xbc04083d10116 0x17c024852f060a 0x17e0038e5f0086)) (q (w 0xe7c19887790529 0x3c1c780130722 0x1141f54081872a 0x1b2c34982e70a22) (w 0x13ac24181af05fa 0x3a742f7843909de 0x19dc33387130e12 0xd9c72d8c250cea))) (q (q (w 0x225c4488899113a 0x10c040802f00be 0x1c260852f1cbe 0x11619c89748087) (w 0x10c4b4804306ed 0x206218888080bf 0x4da045c6cf0a59 0x4ac1b086cf041a)) (q (w 0x10c447883670116 0x342a045c05f000e 0x3a9a047c05505c6 0x10143f980ff0bbe) (w 0x22c04786ff0fee 0x397c22a86bf1922 0x22e003804300be 0xaec2dc812b0e15))))) (q (q (q (q (w 0x49e13e85b109aa 0x204021808b04c1 0x23941d8873c8103 0xf8406580ff097e) (w 0x60c26d852d152e 0xf8420d408b88aa 0x128c27c83b1125e 0x4541b086cf0826)) (q (w 0x4ac0c4862d0d2e 0xb7c25984310116 0x984729806508aa 0x9141b38a2e822b) (w 0x26142dc812b09ba 0x291c4d08bef0df6 0x4c1c888310a8a 0xeec08a8395001e))) (q (q (w 0x1c02f80430102 0x3fe07f87ca8103 0x11da08ac12b0a5a 0xd9c08a818901fe) (w 0x45207fc833113a 0x19bc1a3411585be 0x16e415d84dd0be2 0x396c3fb827d024e)) (q (w 0x49e44e84550dfe 0x32c15d86991879 0x18243338187068e 0xeec70582870cea) (w 0x3fc08a8127011e 0x1afc44c889d06ce 0x18c419845505be 0x10c02f8081112a)))) (q (q (q (w 0x17944dc4043800e 0x108443787d507da 0x231a02fc043000e 0x32c095877d0ce6) (w 0x2fdc0c48e7712be 0x17c1dd88e1054e 0x309433a88f7122a 0x60c46488cd06ce)) (q (w 0x223c4378839000e 0x10c0d48edb0086 0xda41738ef680bf 0x11bc217842b05fa) (w 0x199c3848a550bde 0xd9c61286750cee 0x231c46488cd1902 0x21bc41c84c1005e))) (q (q (w 0x1f52040c88f1182 0x382a047c2df08ea 0xeec470808b069a 0xb7c4668367011e) (w 0x223c43788390306 0x231403188c90102 0x1c021805f0102 0x3cb425d81008087)) (q (w 0x17e0078013137a 0x2062e5804316d1 0x22e0aa87f303b9 0x23e54b812b09a5) (w 0x22c25d83ad0ebe 0x10c422a88f106ce 0x2a5c3058f448117 0xca437e8711060e))))))) (q (q (q (q (q (q (w 0xed42dc85c10bde 0x115427f873d0a72 0x23c3a740ff86ce 0x396c07f84bb075a) (w 0x397c045889d06ce 0x115402c876f0a2a 0x204021800713ca 0x1242e88b7e8103)) (q (w 0x20602180810117 0x2ce4274859f0e05 0x4562fd8cfa811f 0x3b6a093c1dd0725) (w 0x55604a8137815a 0x5962bf89bd024d 0x60e00a8c3704f9 0xbac0c8c00d0079))) (q (q (w 0x6be0068eda834f 0x6ee2138bfd0431 0x12720fac05916a9 0x99c1db82b7020e) (w 0x866007829a820f 0x1ec04f8223144d 0x88e22b811c813f 0x2f1a112c5330519)) (q (w 0x218a11cc57d09e6 0x8041dd424d899a 0x94e12983ba8403 0xeea12bc2570775) (w 0x1e41dd420d841a 0x84610883ba80f3 0x1f203ac0750775 0xa5c1dd407d850a)))) (q (q (q (w 0x98614e83ba84b7 0xeea107c20f0775 0xa4c1dd406f80de 0x1ee03d83ba850f) (w 0xeea148c2910775 0xad41dd4205840a 0xa5615983ba8527 0xeea14bc5730775)) (q (w 0x29041dd429b947e 0xaae142875a853b 0x1dd2156cb850775 0x312c1dd42b3850a) (w 0xade142877e856b 0xeea160ca7d0775 0x2d2c1dd42cb99c6 0xbf666283ba85cf))) (q (q (w 0xeea183cd130775 0x35f41dd4317937e 0xcc66bf83ba8637 0xeea19fcd890775) (w 0x1adc1dd434d8a4a 0xdde47c83ba86d3 0xeea1c9c28515a9 0xa146bd439d9bb6)) (q (w 0xeae2cd83ba873f 0x188a1d8c2850925 0x1b741dd43b5850a 0xf061428a0a876f) (w 0xeea1e8cd070775 0xa142ad43e38b02 0x7de0fb83ba87d7 0xeea1ffcbf30775))))) (q (q (q (q (w 0x63c1dd44059772 0x104e14287c6831f 0xeea20cc68f0775 0x9cc1dd440f881e) (w 0x106e6e583ba84e7 0xeea20ec2850b29 0x33c1dd4427957a 0x10b64a083ba819f)) (q (w 0xeea099c1330775 0x1a141dd42038406 0x1126142856e8887 0xeea22bc4950775) (w 0x12641dd43438686 0x72e14281ca88c7 0xeea237c6070775 0x186c1dd447599ca))) (q (q (w 0x21604283ba88ef 0xeea241c5af0775 0x117c1dd42bd857a 0x124e62783ba88bf) (w 0xeea019c0330775 0xa1433042d985b2 0x125e35883ba892b 0xe6a0bcc1790775)) (q (w 0x89c1dd439b850a 0x8ae11583ba844f 0xeea0e0c1c10775 0x6b41dd400b8016) (w 0x3be07783ba835b 0xc3224cc2851e5d 0xa641dd4285850a 0xc3623283ba8533)))) (q (q (q (w 0xeea171c2e30775 0x27c1dd4045808a 0xf661ec83ba813f 0xeea232c7ad0775) (w 0x6ec1dd43ed87da 0xdee1bd83ba8377 0xeea210c4210775 0x1b341dd407380e6)) (q (w 0xe9e1d383ba893b 0x8621ddc00d0091 0x12ac1d94219872a 0x14f42124395894a) (w 0x23e2d3808e8767 0x1cca253c4b5020d 0xcdc0d944ab8072 0x364c5a281a4866f))) (q (q (w 0xf1418c44ad87ea 0x190402a84b88633 0x4b415f84488963 0x2552224c5150f82) (w 0x8b43c044b59816 0x12de0a78316845b 0x11a25fceaf1079 0x114c52d44cd8af6)) (q (w 0x135624a803c89a7 0x12e421d82350e45 0x214c42f885b10a2 0x1c6c14b826689b3) (w 0x3be40c1812d09a6 0x201c25683ab057a 0x279426a82978a2a 0xaf601885cb060a)))))) (q (q (q (q (q (w 0x135641680811071 0xc42e584970079 0xaf464382e5060a 0xc42e585591baa) (w 0x2324327888e85cb 0xaf41728c870102 0xc42e585591baa 0xa5c224803c857b)) (q (w 0x172c182803113ca 0xaf40bf87df057a 0x134c0e58266857b 0xea42c8839e8397) (w 0x169416d845d03e2 0x201c14b81cb0496 0x92e4f28515095a 0x88a15ec1910579))) (q (q (w 0xcdc5cf42238976 0xb66037819b05b2 0x11e2be836d008d 0x15411a8f410a1d) (w 0xf0c25d84250e92 0x210c41684d5015a 0xc143ee85d10092 0x1e4c2418cb485b7)) (q (w 0x124421883905b6 0xb6e18287dd0ba2 0x129425d8743106d 0x12441e80ad17da) (w 0xc1401884d50ba2 0x211c41c82a71062 0xb96416884305b6 0x32d40d8c1b10839)))) (q (q (q (w 0x1e4c2e887dd0092 0x172c182883905ca 0xb6e0c882db1086 0x13620bec17d1199) (w 0x17145f6874b01a6 0x26a43ca8d09097e 0xb6c182803102fe 0x114424342e590a6)) (q (w 0xcde2e084f7097a 0xb941cfc00d1351 0x24642ec42e5860a 0x12943a588510bf6) (w 0x20f405685c517da 0xc44d48d091096 0xc1416d885f10a6 0x1e540d88d088753))) (q (q (w 0xc1401889a90752 0xe7c17288530b96 0xf8449142e5860a 0x10ec6c0892d0e5a) (w 0x2b45f68465094a 0xc41728081107a 0xc142e8804900be 0x1ba21cfc2db02fe)) (q (w 0x1744024803108ca 0xe7c64f82db02fe 0x2fa1cfc2db02fe 0x20f43af80bf97da) (w 0x23c43d580810b8a 0x1744024805f073e 0xb6c182803102fe 0xc54484405f85ca))))) (q (q (q (q (w 0x171441e875517da 0xe7e466886f05b6 0x1d5454b812b1211 0x115407f84bb075a) (w 0x1e841cf80070ede 0xf5c024817f013a 0x17c4378c81119a 0xaf416d85cb060a)) (q (w 0x154287400785ca 0xf0c3b187af084a 0x17e18285c50362 0xa9c01885cb1796) (w 0x1744024800705ca 0x2fb42ec88b8813b 0x6c441e875d0f52 0x3b0c43e83050b8a))) (q (q (w 0x2ecc50b867511ee 0xa9c2e88049013a 0x1c17282db0b96 0x1eaa04ec031057a) (w 0x6c441e875f017e 0xb942e583050b8a 0x1dba05fc8f11102 0x1e1c27888bb01ca)) (q (w 0x226404087ab0072 0x294c2e88049017e 0x23c44748e7d142e 0x172c1828031013a) (w 0xaf400382e505b6 0x23240be88c68063 0xb6c15e80070062 0xcdc340400785ca)))) (q (q (q (w 0x1e0c880068063 0x6b2040c3af0ed5 0x83404c82cb025e 0x65c0e181410926) (w 0x63204cc31700f6 0xa7c1d0409d800e 0x4402a8bb304a6 0x138c1878119020a)) (q (w 0x1e9c45b86c906ce 0x171c41f885711ce 0x12b40148045090a 0x2fe0d48bb10a32) (w 0xcec19a82e30399 0x33c0cb8099067e 0x2fe05f807b1762 0xa415a88711371))) (q (q (w 0x11c449f40e590f2 0x22dc48b84e31052 0x239c1b3857d01ca 0x2472072c857107e) (w 0x23143d380e5046a 0x39fc75b88a70b8e 0xad205fcbb1017e 0xb0403d8331096e)) (q (w 0x264047806c81cb 0x3f441f88e7116e 0x2fc07288a70b8e 0x1d1a05fcbb10052) (w 0x2c4408782ad094e 0x19dc35e8baf0bf6 0x206c25881750196 0x205405f8b5500b2)))))))) (q (q (q (q (q (q (q (w 0x20ac1b38791103a 0x3fe0038811101e 0x19c26f80a11e99 0x92400c860b131a) (w 0x20a44ad87110e0e 0x138c161805b14aa 0x15f440d88670972 0x3fc37f882502c2)) (q (w 0x207c3da80bf082e 0xd9c3c8881d104e 0x1c408880f1056 0x1c413881d16da) (w 0x108c1fa84848033 0xa405f8ef90b32 0xad202dcc570032 0xad2033cc5712d6))) (q (q (w 0x16c0148c571302 0x19c2428019017e 0x64014805b0dfe 0x28a418f405b817e) (w 0x3be416b847b08b6 0x1f52050c0290432 0x1bfc4b580ff9dd2 0x28601483610142)) (q (w 0x86477c85990909 0x2fc00c80a10052 0x121208cc05b046a 0x3fc14c41619302) (w 0x4640b080ff846a 0xa402d82350142 0x27400cc0bf0032 0xcd418681cc80b7)))) (q (q (q (w 0xcfc2cc80b30132 0x1ec77c80cf0192 0x26601480e50582 0xd3401485990925) (w 0x16c01480e50132 0x2eca00cc0bf0032 0x1c0aa405b820a 0xfb2050c0190133)) (q (w 0x3d245248731066a 0x2ce10789dd008a 0x32c6fa89991569 0x1e4c39082af13be) (w 0x83c14440bf9086 0x1d941ed83d881cb 0x277c1d385ac820b 0x44129825b053e))) (q (q (w 0x15403f820f01fe 0x39402481050dd2 0xc9419d8335017e 0x2cc02a823507da) (w 0x2774022807f0052 0x11600c80a1041e 0x146c2a185e307d9 0xa410789dd008a)) (q (w 0x2ca022c0190142 0x11403d80a10052 0x2c7c33540458032 0xebc268875907c2) (w 0x142c15d803f0eda 0x170422882cd0b6a 0x205440f87b5074a 0x2860038ac4807f))))) (q (q (q (q (w 0xbb440d803f00e5 0x28411a89cd0092 0x203c408882b06ce 0xa5c412881d104e) (w 0x1c00c8045102a 0x106a01fc00705fe 0x1ce16b845b1452 0x7740ed8183080d)) (q (w 0x83c4ee802900e6 0x211c00b883680e7 0x277414b81a28143 0x11400c803f041e) (w 0x23dc33a8516817f 0x101c19280cb0316 0x1ba407f82d70836 0x28405f8055046a))) (q (q (w 0xdec024807f0052 0x2774022829700e6 0x1ce00c803f041e 0xa5c039807b0345) (w 0x11401f820f13ba 0x124417140198032 0x6ac371811b046a 0x33c0cb403f8052)) (q (w 0x66c01f804585b2 0xfe003801905d6 0xfea039c19b013d 0x6ac11a81af00ce) (w 0x3401f80730dfe 0x1c00c82eb0052 0xb8c199842c807f 0xa40d586e3046a)))) (q (q (q (w 0x66c022820f13ba 0x11424e81aa808b 0x68a033c00705d6 0x83c022806705b2) (w 0x1c00c82eb007e 0x1e642b0886a8033 0x98a01fc84b1112 0x2bc159404588a6)) (q (w 0x19e07e896706ca 0x1ce07982d706c9 0x1ee02a8071022d 0x2d443ea80f31339) (w 0x1dc4dd409f8336 0x2be07e8981139a 0xb5c363845b1451 0xe2c52587e0817f))) (q (q (w 0x33e0cd81b500e2 0x6cc3f080e91591 0x5d440d40e58336 0x2ecc5aa867700b2) (w 0x203c5d8882b06ce 0x209c153879105d6 0x16600c80071022 0x55407fc4950495)) (q (w 0x166003801900b2 0x209425780071055 0x207c407881100b2 0x64003882705d6) (w 0x20fa02cc007103a 0x171c42b41058b8e 0x239c271805a822f 0x3adc2e382a7116e)))))) (q (q (q (q (q (w 0x16e00c8519076a 0x6a208cc5c70f4d 0x41408b811900b6 0x1242cc87ba80b7) (w 0x164014883f0b9a 0x97c10f415580b6 0x2f3c2ba8423047a 0x4ac0a481ef0a02)) (q (w 0xb5c22d8045149a 0xfd40d283611df2 0x11610c80290032 0x24dc1d687f50865) (w 0x8411484b90196 0x1e54429885f10a2 0x1c3477c41498432 0x8410c8029075a))) (q (q (w 0x55402c805b008a 0x15ec088828c82c3 0x1bbc31685750caa 0x37dc262895b047a) (w 0x237445f893700aa 0xa9c1f887af11ce 0x15d42bd88928223 0x28844e2823d0a66)) (q (w 0x5d445b893700aa 0x2ecc33b836707e2 0x1c344ed4175854e 0x247c5bc8937094a) (w 0x8402c81750f3e 0x8600c8111054e 0x1e84458848d12b5 0x2ecc33a88f70042)))) (q (q (q (w 0x640a482a70222 0x16c0aa8059008a 0x1234320402182c2 0x1eac46488f11176) (w 0x1140a481610042 0x8602c805b02aa 0x3b6a022cbd91079 0x16e01083f5125a)) (q (w 0x20c42e480450091 0xfc43740458042 0xfc5eb883c807f 0x1244e683c300aa) (w 0x11402d80210b92 0x1160ed85a4807f 0x72c13c83f1107a 0x8644888807129e))) (q (q (w 0x8401f8515050a 0x8602c80290032 0xec0928bd704cd 0x38c08f80bb1cc2) (w 0x340cd80290236 0xcec0d584fd1572 0x6bc010403b8dc6 0x201c0e5811a807f)) (q (w 0x13f401d803f0a2a 0x8402c80290032 0x39fc2e382068043 0x6401dc1171d6e) (w 0x17ac3dd403f8042 0x644b5805b8faa 0x8437f80590052 0x26043df4111807e))))) (q (q (q (q (w 0xa442b85cd0092 0x45e02c8021007e 0x1c6429985351265 0xbc4284411f854e) (w 0x10dc3608709024b 0x165c37686e70872 0x15c404d84c68293 0xf9c26488f7131a)) (q (w 0x10dc092409b80c2 0xe22092c6bb0e0e 0x78c09289150136 0x524299854f0a9a) (w 0x138c0af836d06d6 0x20dc15388470afa 0x2104421883f1072 0x55600c87b91076))) (q (q (w 0x260400c80290bd5 0x260437d8245068a 0xa400c82a7090a 0xfc088811702aa) (w 0x24c20b0c0590042 0xd9c2718a2f036e 0x39f445d86e111e2 0x45c0aa81611192)) (q (w 0x8437f80190222 0x12bc3d7403f807e 0x1e543d587a10f52 0xfc088c7930f46) (w 0x287a01fc0190042 0xa040fc81891292 0x27341f48c5500aa 0x20b400c851b081a)))) (q (q (q (w 0x1daa08bc8591096 0x8e45b3877109ba 0x16e470d87130e0e 0x116c28585b510be) (w 0xa43df82d712d6 0x124176885e82ab 0x21440018055139a 0x2164429811702aa)) (q (w 0x164003882d10b6 0xfc29780190042 0x11e17480468007 0x1f426e804d0301) (w 0x20f4053850906be 0x1b843788315184a 0x5944de813d156a 0x6240c5812b0196))) (q (q (w 0x245430486c10cea 0x7e402a83890cae 0x2b462a89cd094a 0xa428d85c90092) (w 0x8401f80030032 0xf842df407d80b2 0x1b7c3888aa716ce 0x45e02a8680814f)) (q (w 0x16e42e080a7098a 0x116c28585b5108e 0xa43dd82d712d6 0x20c441d8019054e) (w 0x1240b187ba814f 0x210441c80a70142 0xfc01080590052 0x16ca050c00300fa))))))) (q (q (q (q (q (q (w 0x29e2a281dd03b6 0x17c20aac5eb0fa9 0x2ecc33b87090182 0x30646388ed06ce) (w 0x4ac05a80bb0ec5 0x32c06a81ef06ce 0x45c3348a2112da 0x16e42e080c1048a)) (q (w 0xb5c22d80490b6a 0xa40aa801302c6 0x12ba05ac019054e 0x2ee09d8eab1166) (w 0x28400c802902a9 0x231a060c0590042 0x35c53b40d586c6 0x237445f806100ba))) (q (q (w 0x2ec599896d0fd6 0x12406a8245068a 0x2d4060809102c6 0x8402c82a70142) (w 0x1f4001803f0032 0xd8437080508007 0xa403e80030dee 0x64010811100b2)) (q (w 0x30a010c1af0007 0x46a01fc3bb0b9a 0xc37180518192 0xe01080590052) (w 0x2de415b84a50931 0x239c15380fd00ce 0x229c4628857116e 0x2ec401485c71d6e)))) (q (q (q (w 0x14640018019076a 0x8600c803b020a 0xb4201dc38b0ee1 0x274001405988b2) (w 0xa40398ef880cf 0xc00c8a0700ce 0x12bc415407d8042 0x207c40e8827104a)) (q (w 0x640038811101e 0xec66b409180fa 0x216c42c885f0472 0x1eea01dc003105a) (w 0x640aa80910052 0x1cc03e80910052 0x6401080910052 0x26407f40218006))) (q (q (w 0x330a039c0210032 0x2b740fc832513ee 0xe5c02a86f51332 0x27340b2847d156a) (w 0x172402483c301fa 0xa400180210032 0x72c77c407d80e6 0xa403e8515100e)) (q (w 0x8400c8a0700e6 0x1f607e8ab480e7 0x16a048c1ef02bd 0x19c014801900e6) (w 0xee383803a80b7 0x4ac0a081ef0691 0x2454333807b1b16 0x20b442c82170076))))) (q (q (q (q (w 0x33ba01dc0030032 0x24c0a78d8b00e2 0x1ee001806700b6 0x20dc25484e30121) (w 0x64423807b19ea 0x19c02d80030126 0x172405f407b80e6 0x24600187730092)) (q (w 0x1f428d8d1715b9 0x32ec2fd407d815e 0x1c640b782451d62 0x19d433e89150d82) (w 0xc9419d81f9128a 0x2442e486c70b52 0x24c00c803b00f6 0x19c02d807d0092))) (q (q (w 0xee001802100e6 0x17241b382f50d8d 0x214c46388cd054e 0x12401d88390fa6) (w 0x19c02d809300fa 0x1c010852f00e6 0x2b2200cc0030032 0x35a4208809f0bfa)) (q (w 0x66c5a880e5019e 0xc00c800705d6 0x322a00ccc870007 0x1c5bf40218086) (w 0xc010403b8006 0x3422010c0190076 0x1c5b4403b8006 0x2cc4b440438006)))) (q (q (q (w 0xc2188d0b00de 0x3b6c02184210042 0x132c4e9808480b7 0x3a4213406781fa) (w 0x83c03389a280e7 0xc21080fd0eee 0x16c0498edb00cf 0x19a02dc0210086)) (q (w 0x3b6c003881d08be 0x25a202dc02100b6 0x1ee00180678862 0x274c4b38d191a15) (w 0xc010807b0ea2 0x1d444e9839b0086 0x8402d800300f6 0x269c419407b8086))) (q (q (w 0x265c61740858006 0xc4198ddd010a 0x10fc54188328123 0x12944c6849f0862) (w 0x7bc70589b50cea 0x266153800313e6 0x26404ec7171a15 0x3f401d807b0133)) (q (w 0x84021800300b6 0x27e75b807b9db6 0x24c04f87510ded 0x1ee021807b0042) (w 0x27140fc89990341 0x259c02a88cd06ce 0x3f44298839144a 0x233204fc007103a)))))) (q (q (q (q (q (w 0x274458877d011e 0x171c4628751013e 0x1c40e80031072 0x232442982a70042) (w 0x16e76d805b00f6 0x11e203dc07508f1 0x23e22a8c3d1876 0x32c204ec0031969)) (q (w 0x166407e848900f6 0xd9c1928a14813f 0x2c18d812b0576 0x2746888475060e) (w 0x12246c6803b0b32 0x2e010805b0086 0xc02485cd1d81 0x7da050c00b013b))) (q (q (w 0xeac0ad894f03f6 0x2be10780030a2a 0x964203807503b5 0x3e422b8cd08167) (w 0x7044ee80af0166 0x2c02180a1041e 0x2e02d80210006 0x26d2050c00318f5)) (q (w 0x1bfc58781ef09ba 0x1ecc15284a5028a 0x115427f852d1d4e 0x2d600184b301fa) (w 0x3f400c82a70132 0x2c02d80210086 0x274a00cc09d0006 0x26622a852d15fe)))) (q (q (q (w 0x2444cb83d30a59 0x20cc0428d0b0e2e 0x3f409682a70006 0x8400580a10086) (w 0x216218801900b6 0x2962048c0fd0131 0x2de45d983e10916 0x223444e88fb04f2)) (q (w 0x14540178911129e 0x12bc44e409990c6 0x20cc4488099112e 0x12402d80190006) (w 0x2c01d82a7010a 0x1bda005c4310086 0x66768809300f6 0x6405780fd0165))) (q (q (w 0x209c049888100b6 0x6601080070016 0x1e1c0958f630d19 0x342c037871712ce) (w 0x22ec1f288f106ce 0x3b4444c80fd011e 0x209c010884310b6 0x23a4001805b000e)) (q (w 0x2ca00cc00b0032 0x24c440801904d2 0x1c00588270042 0x945498b0e8033) (w 0x30ec152829f14a6 0x115405a84a3187a 0x8407e801910b6 0x12cc003800b104e))))) (q (q (q (q (w 0x342a012c00300b6 0x1acc31a403b8006 0x4c45968b31187a 0x1c5c68c878712ce) (w 0x24c45d84e30076 0x84478836701fa 0x210c0018007104e 0x1eca021c00b10b6)) (q (w 0x11540128ea70dfe 0x16c00180fd0086 0x84003800b104e 0x25fa012c00b1da2) (w 0x24d4192812b1296 0x39f437b8c7100d2 0x216c440805b005e 0x2c41380931086))) (q (q (w 0x9400c8021000e 0x178c51840438076 0x220437b8c710426 0x24d437b406f8126) (w 0x39f41f284150f0e 0x10c45d806f11d2 0x210c42d805b0076 0x209c00188990126)) (q (w 0x6401080070016 0x7cc3954019804a 0x62012c515005e 0x2c413809304d2) (w 0x2312005c021000e 0x8404f800b00c6 0x16c003800b103a 0x298c22a8b2c8033)))) (q (q (q (w 0xd1c15d832306ca 0x1c5c68c89670256 0x19d433384350e5e 0xfac46683671766) (w 0x84001888f1072 0xa9c02d8007103a 0x2c42988c90032 0x23142e6804901fa)) (q (w 0x1c005881d0042 0x2cc07c87d48033 0x2074010886f0382 0x6402d80070016) (w 0x1df427d8c308077 0x231c1228d0b0e2e 0xa9c07e8091025a 0xd9c46640439192))) (q (q (w 0x10046fd892680c7 0xbc463824500c6 0x14bc40e87d310de 0x249c11e8c0a805f) (w 0x350c518406f854e 0xd9c13c806f03f2 0x1454466894f1222 0x2ecc50183ce80df)) (q (w 0x1bc46388cd054e 0x20e402d802f1162 0x1c40e8003111e 0x232401d82a70032) (w 0xc72017c00b10a6 0xc940fc86671e52 0x382c20089270cea 0x231c0318245054e))))))))) (q (q (q (q (q (q (q (q (w 0xbc07c80f3004a 0x64297803b0086 0x21bc3e988531192 0x16c005881d1072) (w 0x2e00180070042 0x2a00cc3671111 0xfc0054021835e 0x27ac0108050804b)) (q (w 0x2c17580250dc6 0x35dc69c4021800e 0x3de41c540258676 0x9419387e10952) (w 0xada012c19b1db2 0x292c18d89711dda 0x2e7c6b4833b01d2 0xbac0cd80250366))) (q (q (w 0x960058021000e 0x19444c98019068d 0x1540fc82bb051a 0xaa4190831f0256) (w 0x3a40398d791496 0x6642580130676 0x643a681bd10dd 0x22040018021049a)) (q (w 0x66c00382eb1062 0xe012800b1096 0x3de2003c429077d 0x66c5cf83271db2) (w 0x661a080028017 0x1d8417c807903b9 0xc12b83f50376 0xfd417c851902e2)))) (q (q (q (w 0x118a010c003082e 0x342a012c0030a32 0x5641a1802f80d6 0x2d52010c0030042) (w 0x840a98ef906ee 0x3be2010c003004a 0x24f4139827b071a 0x118c28c8855141a)) (q (w 0x8600182570042 0xa012c2cf0005 0x954001403b86e6 0x14612b80028087) (w 0xa02dc60d0005 0x52c001406382a6 0x1ce0a8800280df 0xa03dc3530005))) (q (q (w 0x50c0014085869e 0x2460a68002811f 0xa04cc1470005 0xd64001409d86aa) (w 0x2861ab8002813f 0xb12057c35d0005 0x6409f40b38032 0x2ee16a8002816b)) (q (w 0xa05fc0fb0005 0xdd400140c185a6 0x33e1a880028193 0x262a06ac8df0005) (w 0x1ae400140d78032 0x3ee155800281cb 0xa07fc7610005 0xb2400141059812))))) (q (q (q (q (w 0x45e60c80028223 0xa08dcc630005 0x1e2400141318ef6 0x4fe5de80028277) (w 0xa0a0c01919e5 0x1f9400141439992 0x4860908002828b 0xa0a3cd370005)) (q (w 0x149c001414b9422 0x53e42a8002829b 0xa0a8c89b0005 0x23fc0014153913e) (w 0x56e1ce800282ab 0xa0afc90f0005 0x250c0014161927a 0x596348800282c7))) (q (q (w 0xa0b7c3b10005 0x3c1c0014175843a 0x5fe4f6800282fb 0xa0b3c1670005) (w 0x388c00141838ffe 0x65e1db80028323 0xa0d0ca010005 0x283400141a38782)) (q (w 0x6ae50c8002834b 0xa0d6c3ff0005 0x1c9c00141b5880a 0x6ee3298002836f) (w 0xa0c7c18f0005 0x6400b41bd8826 0x5c60b88002802f 0xa0e1c4730005)))) (q (q (q (w 0x103c00141cb8882 0x5760ae8002839b 0xa0f7c8830005 0x86c00141f38602) (w 0x81e1a5800283f7 0xa10bca430005 0x1c540014219845e 0x87623180028437)) (q (w 0xa10fc9790005 0x8fc001422988de 0x8de11b8002845f 0xa062c0c50005) (w 0x2eac001423988ee 0x9166558002847f 0x93a085c10b0005 0x13c00140198032))) (q (q (w 0x9265638002809f 0xa019c0330005 0x944001424b8fde 0x93e7788002849b) (w 0xa06ec0dd0005 0xe34001417982f2 0x94e158800284a3 0xa12ac3990005)) (q (w 0x89c0014257936e 0x5660ac8002844f 0xa089c1130005 0x8c001422b8456) (w 0xb601680028047 0x7da001c0890005 0x4860908089853a 0xa4c10141f7847e)))))) (q (q (q (q (q (w 0x9bc02d42039a16 0x1e436c425984ee 0x2d52099c05b0266 0x2ec401086ff04b2) (w 0xb46418bda84b3 0x9665aa82591762 0x98212fc43102e1 0x8040ae402f805e)) (q (w 0xc3c45342018672 0x3740ec896b0bea 0x80401086ff017e 0x18c77f426384b2) (w 0xa4127809d015e 0x63a134c201036e 0x98c134806780ce 0x6e2134c1a904b2))) (q (q (w 0x79c13d820d0432 0x25ac0a7894f06f2 0x80413181b704d2 0x8612c80210dfe) (w 0x2bc0ed80790241 0x76203cc111047e 0x89a088c21b04de 0x4860c4805513f2)) (q (w 0x45e04e81170265 0x4ce6ca82370321 0x1e3c43984810241 0x4cc0958d5116aa) (w 0x840288079043a 0x4445aa41219762 0x20041ad82668223 0x542c780890942)))) (q (q (q (w 0x5b40b580c90bae 0x16cc13e85a50df2 0x45c4e0808502ae 0x44400ac13100f2) (w 0x845d881210dfe 0x1e65ed81a708d2 0xa419a830f1a71 0x45e11a81648223)) (q (w 0x171c0888df91236 0x1e40c78201114e 0x17d419a815c8223 0x48610080bf050e) (w 0x762088c1110351 0x19a06ec0bf01ba 0x19e0d480790222 0x63a052c0550149))) (q (q (w 0x44603c806704be 0x18a41c080a5183d 0x4ac1af850d0cee 0x53c129802300da) (w 0x63c05d8051036a 0xb7c18381e6814b 0x1bfc098822f1bde 0x1e844588853014a)) (q (w 0x2ec10080210222 0x1e40338171082e 0xbf40c88178814b 0x343718ab9045e) (w 0x80403380bb014a 0x502010c02100f2 0x1d412740678216 0x2d5203ac159036a))))) (q (q (q (q (w 0x17d203cc0210066 0x2960db803b0192 0x42e0908eeb04ad 0x734085824f0489) (w 0x1bfc453822e8217 0x8408580750066 0x5fc18d407580f2 0x4ce01988a68223)) (q (w 0x53c387827b05cd 0x44406e83350266 0x80401980750122 0x8601080790216) (w 0x79c0f481e50e1d 0x1e622d8d0e80eb 0x376064803b0f01 0x128a085c3b31491))) (q (q (w 0x42a088c0a90162 0x842a08549050e 0x3b6a028c0510a36 0xf7c01080510786) (w 0xa444e68eda80a3 0x1461ef802100a2 0x2ac16e851d1db5 0x8411f8217015e)) (q (w 0x171408040ab80a2 0x2ad476d410b827a 0x840da82dd186e 0x2b41e182c68267) (w 0x4cc76d851b0042 0x126a099c051047e 0x6d408982170456 0x27c06486008227)))) (q (q (q (w 0x84089851b0886 0x44e09980ab00a2 0x96c5ff84a31db5 0x6b416e8c371866) (w 0x44c028821d036a 0x111c02a81648283 0x206c3b6881708da 0x39cc30088251056)) (q (w 0x50428d84430b96 0x2ac02880210226 0x2ae028823f0266 0x18c0d581e706f1) (w 0x2014085411380de 0x84089810b9db6 0x7a2089c0ab00a2 0x84089810b00c6))) (q (q (w 0x337c3f440ab8156 0x1b0c37d84d707ca 0x26406b816703ae 0xf7a06bc12b0042) (w 0x9ec0d540ab8156 0xac09182b9025e 0x844130825b00d6 0x45c11a808880d7)) (q (w 0x1ac0d780aa8113 0x2922028c02100a2 0x3272035c2350526 0x204055c9ad002e) (w 0x48c1dc83c30092 0x5ea040c02100a2 0x13411d8a490106 0x99c0518d0b0526))))))) (q (q (q (q (q (q (w 0x28a42eb85c1093e 0x27ec22c83bd0b6a 0x842aa82050246 0x20403c83fd0116) (w 0x764027805b06f2 0x2fc2fa8051049a 0xf1c101404f8042 0x2fc2fa8123009e)) (q (w 0x16c057404f8042 0x367a03cc051009e 0x319c12d812304f6 0x7dc03c82110056) (w 0x13e010804f013e 0x1ac02485d11621 0x8409182050786 0x342c1498a4e80d7))) (q (q (w 0x28a42eb849f0796 0x76405480b1028a 0x814091807b019e 0x80c028806b0042) (w 0x13c05f85f500d6 0x1bc0c8801480d7 0x106402d809d06f2 0x3240c140158042)) (q (w 0x1ee402812680f3 0x1c244d68a691351 0x1ba42dc81890c52 0x2c403185b513e6) (w 0x21414d81e700aa 0x14403c806d0256 0x79a031c02100f6 0x22400a806302b6)))) (q (q (q (w 0x84028824d0832 0x35a00ac06b009e 0x16c04e40638322 0x14fc088407986f2) (w 0x8412d82e71382 0x20614a8d0a80f7 0x1e4040807b0115 0x13c010824d00c6)) (q (w 0x13e028801500d6 0x540278211005d 0x560d3802100d6 0x116c017c0ab0091) (w 0x4c40a981dd00b2 0x1d3a027c051002a 0x10c4446889d0e72 0x1bac3cd405981b6))) (q (q (w 0x2dfc02c8dd50f3e 0xb4118816913e6 0x1b40cb835f049a 0x8f402782ef0116) (w 0x840f6823f02f2 0x54c21f81310a16 0xfba027c051002a 0xf8c22681290aa6)) (q (w 0xf4202cc02107fa 0xf8c02c85e1025e 0x7c42c7806f005e 0x93402781bb05de) (w 0x144010801502a6 0x55c22a808a80b3 0x2c40dd82ef00b2 0x14400a8153009e))))) (q (q (q (q (w 0xec181404f8042 0x170c0278ab90dc6 0x560288015004a 0x6d40d6814d1865) (w 0x146c10f8368804b 0x694100825b004a 0x57419a80ef0242 0x9600a8021041e)) (q (w 0x183c361898f0f39 0x6dc04c86e300aa 0xc94100807f04a6 0x48412d829f0676) (w 0xcd407780250256 0x8400a820f02ba 0xac10f82748077 0x183c6e182390d86))) (q (q (w 0x94095803b033a 0x15419d832500fe 0x3bc090825b053e 0x54107815d066a) (w 0xcc76d40158042 0xcc0464025802a 0x8a423f402b802a 0x940b881c1082e)) (q (w 0x54019802b041e 0x102c3de40158042 0x384147402183a2 0x2ec409b83de804b) (w 0x46a015c5cb012a 0x127c021853f0162 0xbdc2f280110942 0x3dc09f8175061e)))) (q (q (q (w 0x463b38ef9049e 0xce19c820902b9 0x3b6c008c0110055 0x82402187808077) (w 0xc7c19180af0296 0x4fc0208174809f 0x133c575404181ee 0x46c63c83ad07ee)) (q (w 0x92c12882790086 0x5bc28c8ef90396 0x229c01580150076 0x11c4cd403b8076) (w 0xca2023c2a7138a 0x16ec36b8325162e 0x14709822102ba 0x10bc215804703f2))) (q (q (w 0x233426286ef1e66 0x1f4c4608c81118e 0xc1464382a70862 0x17b2028c0650a5e) (w 0x10dc00285bb09d6 0x1c4474c8439008e 0x1f2a002c4c50dde 0x4d42634059837a)) (q (w 0x13d45b380f50b3a 0x164446811511f6 0x10dc084874f0486 0x1bbc3888e990a96) (w 0x18402e86b50d8a 0x22444478e97000a 0x213446c8897060a 0x16629787c9113a)))))) (q (q (q (q (q (w 0x5740ba82130f95 0x16433f8945064a 0x222a02cc015109a 0xac02880590b92) (w 0x12028c03b002a 0x233c47388c50afa 0x19473f85c70fb6 0x321c4b482a7060a)) (q (w 0xec00a802b00a2 0x129400d875e800b 0x232446a855709ea 0x6044f58f468037) (w 0x294025844b06c2 0x17c426e8e93028e 0x181417085bd1cc6 0x624065812b0036))) (q (q (w 0xdfc33a88f70316 0x1bd401987e311aa 0x5442d82a30542 0x232436284290e22) (w 0x3c43af404b91e2 0x23542ab84f50036 0x22ea00dc8c90852 0x181402585bd153a)) (q (w 0x1b14388801b162e 0x232447887e311aa 0x5442d82a30542 0x40ff828e8097) (w 0x13040db80b5047a 0x7c1f34001860a 0x1a5400088bb04fe 0x6c30e863f0d76)))) (q (q (q (w 0x2c5c04b8b7b1652 0x38c40c5818906d6 0x19643188aa506fe 0x1f8c46a804b0cfe) (w 0x14bc46488f11132 0x5442d82a30066 0x3c429e84a08003 0x1bda00fc4bb0212)) (q (w 0xc940ae81750426 0x7c3af40018002 0x2c5c192832f02ba 0x7433a83810706) (w 0x426286c50036 0x22643f188d5002a 0x1b4c75b885b11e2 0x5401580051206))) (q (q (w 0x6fc05c40018076 0x464540058c62 0xd7c11e809c8003 0x32c0f789770cd2) (w 0xa8c1e681c88037 0x19d435d80070542 0x7fc123828e803f 0xce0688645070a)) (q (w 0x2ca431f81ff0049 0xcb44ac40258546 0x1c362867f004a 0x25c06882a30066) (w 0x7c47b818917ee 0x9600f891500ca 0x124008816f1df1 0x401480150b92))))) (q (q (q (q (w 0x3ccc46a40118056 0x1efa019c5210a46 0x2b45f485e702ea 0x171c014840d10ae) (w 0x4f406589e68077 0xfa462a804103f2 0x34747994041802a 0x1f34023857d03f2)) (q (w 0x1bbc02088af1152 0x172400a82a7000a 0x1628d803b0b8e 0x2fa42f381750ded) (w 0xa400288ab015a 0x17241be851b0b92 0x1601580010022 0x171c00a816f0d91))) (q (q (w 0x229c000802b0052 0x5d44ed4005800a 0x2fa44e686e90bce 0x4428d8005015a) (w 0x143ce80010056 0x572000c0050232 0x6bc00040058676 0x4603785048003)) (q (w 0x632015c3c9072d 0x5ca01dc0010b96 0x1752020c4f306de 0x1032023c5c91a22) (w 0x154192899b018a 0x4fc637831f03f2 0x11c060809301e6 0x1a468540478b92)))) (q (q (q (w 0x400a804701f2 0x35d475b40478076 0xac2ea404b92d2 0x17240008c6d1962) (w 0x1cc04885c70096 0xae000803b008e 0x172c02480950159 0xee5d8802b0b92)) (q (w 0x93c0b7804f00f9 0xa400a80fd1a22 0xec01580011db6 0x34442e48982808f) (w 0xec01480470122 0x60d780010056 0x20346bc800b0179 0x1042005c19b032a))) (q (q (w 0x1c40d98b9f1dca 0x66c0c98195004e 0x4b410d8100804f 0x7ea014c7c10a2a) (w 0x2fdc0c480cb0256 0x1940008171002a 0xae0008171002a 0xa9c4ef85d112c1)) (q (w 0x7a01dc0d90092 0x209c5fc89df11ee 0x1d7c46a87e311e2 0xec48188c91132) (w 0x16da01dc0d90092 0x99417489f1099a 0x25dc31681cf047a 0x1945fb8e170cd2)))))))) (q (q (q (q (q (q (w 0x54153852f0002 0x1d3c1958816808f 0x12c0238c148097 0x353c00a8c870076) (w 0x1b8c000802901b2 0x3a2400e80068053 0xa9c235878f17b6 0x251433e86c10cea)) (q (w 0x27c401080331916 0x251433a867b122a 0x1b8c00a80291ea2 0xb2003c001005a) (w 0x2f6a00ec00118fa 0xb41538e4716d2 0xee02580150002 0xec39f832b0f21))) (q (q (w 0x1b8c0148007003a 0x1182003c02916aa 0x2b740a8800304aa 0x2ec28a89cb02be) (w 0x10c4016401d8002 0x215c2e6884f0053 0x74000817110a6 0x8f4129403b800e)) (q (w 0x7ac0fc8379051e 0x3ec0a8800303da 0x81a025c0150002 0xa3c0fc80e504a2) (w 0xd7c0a78155047a 0x19d4025832506fe 0xac31688f70caa 0x54000817100ca)))) (q (q (q (w 0x352c0b8404f803a 0xec02787a10002 0x2dfa003c0070dc6 0x54000802d0c9e) (w 0x23ec17881148077 0x10e4095843702d2 0x23dc38486c1030e 0x2c0c33a86770cfa)) (q (w 0x400a802d1d2e 0x223c4488c870dc6 0x1d3c0698007113a 0x321c371803b102e) (w 0xcbc12083cc8077 0x23dc4ef86690d76 0x1d1c40e818b004a 0x1ed440f8961102e))) (q (q (w 0x3644d6863b0ba2 0x1c297803b0092 0x1e64386e3002a 0x1e003803b16a9) (w 0x1e6c012c0010051 0x1c4d580070f42 0xc940fc8150800f 0x541538945051a)) (q (w 0x321c01680298002 0x40b8801500ca 0x23dc33a862d0caa 0xee00386e30056) (w 0x3a4c00d806f03f5 0x23540cf8115003e 0x8c3af88ad1192 0xa401d83710d76))))) (q (q (q (q (w 0x195447b8675190e 0x5c4032802b0c5a 0x5400386e30002 0x400381711912) (w 0xafc3e08ef8800f 0x50c0ca401b8002 0x3bac0fd401f817a 0x405d8073048a)) (q (w 0x2bc02a8c6a8053 0xee00a81990142 0x1c00d81770059 0x1c00d846b0002) (w 0x99c5c085f4809f 0x1a7c1f98043042a 0x318408d813102c6 0x2d54028c0010a2a))) (q (q (w 0x166003804f00e6 0x17d41d185550fe1 0x145409880430c92 0x1645aa8515096a) (w 0x752027c001009e 0x5cc26e89f300e6 0x10d4397803911de 0x5401288c7119a)) (q (w 0x13c000802d001a 0xbca012c007190e 0x1c2451b80391d22 0x1d3c40b8b030cee) (w 0x13c0038025111e 0x321c000802d001a 0x2172006c08b002a 0xa400340258956)))) (q (q (q (w 0x23bc2864029801a 0xe6218877d1162 0x23c19283830cee 0x7ec18f82a70256) (w 0x2ec00a80fd005a 0x13e000802302e2 0x19f4360803907f1 0x23c1928e310cee)) (q (w 0x540fd831f0256 0x401181710176 0x321c0068029009e 0x13c1178b1d000e) (w 0x40068c87000e 0x23c00540298052 0x3400380290fc2 0x105c0b88f50800f))) (q (q (w 0x3600080070017 0x217c06983870315 0x1d2c408885310a2 0x9b42fd40298f2a) (w 0x1d5c3a087530073 0x5402f850f0eaa 0x154000883d17da 0x13e05684a5139a)) (q (w 0x206c40e80391055 0x5402787b5103e 0x20f45f6841702e2 0x12944e680550002) (w 0x2ddc3d04039815a 0xe439f879111b6 0x1542528029054e 0x2734056802d17da)))))) (q (q (q (q (w 0x105c0b88015107a 0x12b2014c001000e 0x1c4c09240398a2a 0x142c3b58aa709ba) (w 0x10e42c3813b03ba 0x1db438f801107c2 0xe542be8b830876 0x2074412882b054e)) (q (w 0xf440f8747104e 0x401c841702e2 0x5c401489a9002a 0xbc0008007082e) (w 0x1c20b81710052 0x3fc57440298002 0x1c000803987ea 0xf1452e8a78809f))) (q (q (w 0x9dc694805b075a 0x105c0b884550436 0x13c37f8b550002 0x4003841702e2) (w 0xa4006404f8052 0x11346828232801b 0x15449b83ad0866 0x5c4744850f00b3)) (q (w 0x277a02ec001082e 0x420b817100b2 0x1b1421b820a80bf 0xa9c4bb81df162e) (w 0x105c0b8805880c3 0x18440e40598002 0x207c02f832f00b2 0x3a24439805d0f6a)))) (w 0x420b81710f1e 0x2ec015054e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589363),(1,103366442541170),(2,12282282137),(3,13826015384),(4,69823620530031943375626354),(5,126457729663040),(6,873785199329542176),(8,1040451924339015837),(10,1589294),(11,711637466708893728),(12,1342132619454013450),(13,1058472920455069855),(14,129208120000695),(15,720663361352679488),(16,20267261987),(17,12281938034),(18,69521167443921292860301328),(19,113810125045793),(20,1040438177154924576),(21,1288136158337040415),(22,14429339760),(23,981902378726047776),(24,571994494476295419116106399858),(25,202316918038575),(26,87421443268720),(28,1058466322848432242),(29,480374538308458649909121646624),(30,1753143),(31,15436333089),(32,309519165923789298673947770909),(33,15772000427),(34,68312352552519668419575922),(35,39050758093155237614427253105945206806),(36,1753174),(37,11142869355099841814542),(39,986394981626478624),(40,1058472920723505306),(41,65289927291493458249924742),(44,71032324934662945219215375),(45,106664641478770),(46,21468370180757418789162113791585408130512761118742),(48,93546427759660740873079049074692493389890862859862030),(51,87421577379873),(54,1277980),(55,14698127515),(57,14698143899),(58,8043744293120048676978),(70,14362787999),(77,8377637925548612413358645560205327),(83,134150217580658),(87,11946770586),(89,1378164161628233746),(91,96718677764131256539545629),(93,12282388594),(97,126454441230369),(99,534854175943384603354314457224),(106,87971601784979),(110,103915124482205),(112,264949393471234821048244518918),(114,100616455241842),(127,120410080436338),(129,15436529808),(130,819742553758810166),(131,7933054828629255012505),(142,972895731106128019),(143,747749939867752461023859564586),(146,68457777366408109009767006178523021344),(157,8338914709699663118390),(164,20771499908641220517549033045258272800),(176,1058466321237434482),(184,12281856078),(185,309519165923766780676683456544),(190,87421443268753),(198,12215115830),(208,118208171581593),(209,8633950009495168892975),(211,1490977),(216,69823399115041719041540143),(222,1053962723153567791),(225,127005875314802),(233,13825622150),(234,990912328974418034),(238,15234908294),(239,8782530966035846037480816169443342),(241,14905419600110310195234),(249,824252749851967602),(250,1035948323033202742),(259,846777345394131058),(269,124259243548786),(273,120410952900755),(274,11142306355109513519118),(278,101716906573991),(281,118211795632242),(292,113810125070481),(297,100616723734642),(298,71031550067823011547111570),(302,1837523629186318408),(309,386577386038335460941741772061737450971162),(312,1098997070763810930),(315,1017933926738837618),(321,932332544376094855),(381,1860037229746470938),(396,968387733029593223),(414,100617260572822),(450,15089589791725851959306),(457,8486331036855090610223),(477,704545),(491,12214599767),(494,6715330995445109481526),(499,14942272545964605792262),(513,199018786078797),(516,8080642284867095150706),(546,824258247879999602),(551,968387730009702535),(556,118211661160562),(563,69823546725023105737212018),(565,126457663111246),(582,129206509477903),(583,100615582834718),(595,64987400675173820775186546),(598,129207784661199),(601,1035946126091075698),(610,1072086299564922611997035716622),(643,128658296979562),(650,129208120270962),(680,1621353597059530792),(686,7708172341677700124820318760296474),(693,113260503490713),(694,986406526162886770),(696,1002817873374779577945752330262),(707,127007485730951),(738,127008023109785),(765,12987070831177367224352),(775,19647110820264355939172366),(780,118211392823431),(784,3416349),(791,247605237042488134778759692312),(807,34155069282441135797829663),(810,3481903),(817,3383607),(818,23878683261842879380979743),(824,8043600154838469697559),(877,3416427),(881,10604445729),(891,9798991984),(895,15705358563),(898,124259244089458),(900,3416445),(905,3383659),(916,118209782366361),(967,15436529788),(984,968387730009694353),(987,100065357119542),(992,1058472920454586482),(997,113259496652878),(1002,9798991968),(1081,126458468417626),(1090,309520072249192106574746091552),(1118,1441237650182111264),(1147,3383583),(1162,3383599),(1170,15436529776),(1179,129206509478030),(1186,11806425149669892284448),(1195,1040450275608043655),(1211,19647258394216945615552526),(1222,3383643),(1229,34154552733070276633559054),(1236,14362787904),(1237,117659959279646),(1242,29319845722916825407553568),(1263,19647110820264355939139598),(1267,14508844000472858901004302),(1269,127005875183751),(1272,3481969),(1273,14631010397),(1275,19647110820272602746191886),(1279,972895727683526770),(1306,129207314800782),(1309,7158106903557029683334),(1363,13356005721448725102666),(1372,10604478497),(1384,10551929453568162258970),(1402,927827290380312637),(1409,96718234826095207838384153),(1424,1630427866926506058),(1450,15436791990),(1460,113261912268854),(1471,13825916982),(1482,6715317473095985897526),(1517,15436529760),(1605,13825720350),(1612,12987070831177165439005),(1615,927828392241012766),(1646,87421443252359),(1668,13825220672),(1669,1687696),(1692,873799495061749894),(1703,1058472916629209118),(1704,129204831371294),(1714,1035941177348661382),(1747,85769423691837),(1768,126454440845342),(1769,126456052301854),(1801,197919140020263),(1816,11806618804453869215776),(1845,927821796580663393),(1860,126456052252696),(1864,927827291655610446),(1865,85769423954013),(1895,114856586921469712085499964),(1916,129205636579462),(1945,13577312604388730609711),(1950,932333094467477639),(1959,15435563063),(1960,15436529728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3ccc32580190515 0x14cc09c83e7122a 0xe0c4cd860f0cea 0x17ec40e4019854e) (w 0x1b143778019021e 0x207c411805903be 0x3a2406880d30f6a 0x5c402e86710f1e)) (q (w 0x1c2ac804f082e 0x34000802d054e 0x5c46a880150052 0x660008007082e) (w 0x154418981e10165 0x197c36a83d51c26 0x61c2b88f33026a 0x19ec47b866313e2))) (q (q (w 0xcac58187db0cea 0x5400080d30b9e 0x130c0b940598afa 0x153c0f18aa706d6) (w 0x47c79982410a62 0x1c4c4f881870ae2 0x19d433d88f7122a 0x1534092405d8afa)) (q (w 0x138c03081490136 0xcb41b6881d03c6 0x1741c18381065e 0x15f400a82a70002) (w 0x157202ec81f0f6a 0x6141b5843d09d6 0x38434d825d00ae 0x153c1c2840313ee)))) (q (q (q (w 0x91c2a685310a66 0x1c244f8811f1e66 0x19ec48a898d0e26 0xa9c1c186750cee) (w 0x15e06680d10afa 0x1b942b185311e65 0x47c32889150db6 0x15c197832d01c2)) (q (w 0x208c02e80d1019a 0x15f402c87b5103e 0x141c3c78e8910e6 0x4003841702e2) (w 0xb400c8dd3002a 0x105c0b8800d16aa 0x13c0148001000e 0x6c401e400d8dc6))) (q (q (w 0x5c4006818d002a 0x660008007082e 0x28d407f807703b9 0xa600083f5095a) (w 0x16e42528271014d 0x10ec0128885136a 0x249430c84e3054e 0x2d543c785cf17b6)) (q (w 0x6347a7802910e6 0x1c20b8171002a 0xa60008019001a 0x1c00c80010015) (w 0x68c2278b548017 0x5420b817100e6 0x3400c80290002 0x940b9404f800e))))) (q (q (q (q (w 0x2d545ed843b09c6 0x21cc01485070f1e 0x105c0b88925009e 0x640008007001a) (w 0x962e780150016 0x138c1248b9502e5 0x141c3c78bdb0206 0x249402788730052)) (q (w 0x1c006841702e2 0x5400580190002 0x105c0b881a7004a 0x3be2003c001000e) (w 0x88c204400b93fe 0x3600080070ada 0x3a4c6d3826b1931 0x227200cc8f1117a))) (q (q (w 0xcc00c80b7008e 0x6600a8d091c62 0x214c46480b71199 0x19d435d80210032) (w 0x23dc31089f10caa 0x37c56886290c5a 0x1bc5bf806d002a 0x46a780510256)) (q (w 0x2d5200cc00d0092 0x401c8019001a 0xcf40768ef8801b 0x58400080bb000e) (w 0x11aa006c001001a 0xb400a8d090c9e 0x322c5ed8b690002 0x1f0410d8ef88033)))) (q (q (q (w 0x3401780010a2a 0x279c18489de801b 0x41c02d82328043 0x9602a89370632) (w 0x2d5400080070042 0xa600a8925054e 0xc44253848d1335 0x5401480cb0616)) (q (w 0x24945aa8001000e 0xdac1b6862e8053 0x279c4bb89df03fa 0x94003810d002a) (w 0x207c3da8001000e 0x116402940259046 0x32c250849f078a 0x3d441538029004a))) (q (q (w 0x1e3c49284bb0032 0x4003801516aa 0xde2006cd51001a 0x9540f681eb04a6) (w 0x38c07682070726 0x5419e833b000a 0x7400080bb000e 0x116408e400d801a)) (q (w 0x3200cc001000e 0x3b40f9401d834e 0x96003800101c6 0x39418f84450459) (w 0x2ec1298043004a 0x2ae400e80070002 0x17144d4400d801a 0x75200ec0071a12)))))) (q (q (q (q (q (w 0x2603780010012 0x214a012c0550061 0x227200ecf51003a 0x225c57a8e9102e6) (w 0x42e2802d0862 0xa601e8015000e 0x199402485c5111d 0xa446482a707ae)) (q (w 0xf2014c007002a 0x9da004c0290012 0x4003856d00b6 0x7400486ff16aa) (w 0x40124009801a 0x1b7c590401d800e 0x161c26283e10276 0x2da438f801d0022))) (q (q (w 0x15f4020876d0876 0x207c41382a71056 0x20440008015104a 0x4400081f48023) (w 0x260068009103a 0xbc00385c51a11 0x1f2a008c00910a6 0xb44ab82a70cca)) (q (w 0x1c25d85c50032 0x4401780150002 0xdc02940118012 0x640108055010e) (w 0x54000802d054e 0x660268007038e 0x10fc0c282fb0ce9 0xc2c24f89f7128a)))) (q (q (q (w 0x41c00c80cb0622 0x104271846b0f06 0x40c3c786650b9e 0xa9c2838bdb10e6) (w 0x1c25d802d0e0a 0x1bfc7a880150002 0x340048011005e 0xbc2e288168023)) (q (w 0x6600388270862 0x78c48a809b0449 0xdb42a6854f024a 0x15f40b9814906d6) (w 0x209c153882b09c6 0x206c40f87b50002 0x209400c8823002a 0x240088811103a))) (q (q (w 0x171464f4009801a 0x1e8400387ab1356 0x243c88dd10012 0xcec0768d388013) (w 0x405d8007067a 0x40b88417037a 0x5c0244011802a 0xd7c06e89f31d9e)) (q (w 0x1ca4001804b0412 0x2ec003833b000a 0x1954314870900ca 0x540b8802b0c5a) (w 0x2400080230022 0x123c19e4003801a 0xc00080bb000e 0x260d380038012))))) (q (q (q (q (w 0x2401f80010385 0x374103400d8006 0x30c19e800513d6 0x2ae41dd80070b9a) (w 0x400480bb0006 0x39c1414003801a 0x40758466800b 0x6c0464009800e)) (q (w 0x17443db400d8006 0x1cc003819301ce 0x6f4003856b0092 0x140d14011802a) (w 0x5403980090022 0xc00680070002 0x12ec4ab81d2800b 0x26001800701aa))) (q (q (w 0x174408283dd0329 0x3600380d519ba 0xc00480491a16 0x6c479e80748013) (w 0x1c00a80d50012 0x15ac00280010006 0x232002c003000e 0x400a80050362)) (q (w 0x337437b40058006 0x3cf40334009806a 0x39aa008c19b004e 0x1f54003817d19ba) (w 0x1c66e817d0012 0x2ba00bcd0b0006 0x16c003803b1476 0x2400340198002)))) (q (q (q (w 0x337403980188013 0x35940634019800e 0x68425d84b30942 0x33740e2800101d6) (w 0x3be200dc00702fa 0xc0038cdd02fa 0x1864005401d9a16 0x400180070976)) (q (w 0x2e0028b55003a 0x71400d800d0091 0x1ec4022400d800e 0x7c1538019001a) (w 0x71466e817d0012 0x5400180070002 0x26002800b0dfe 0x1600480050205))) (q (q (w 0x1c0028011002d 0x3a419e40058006 0x400180050176 0xe0078001800e) (w 0x2002c38f0001 0xe4400040078026 0xc00381d28003 0x28001083e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h40 h59 h69 h95 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4026,(R u1 Z8 1),(R u1 Z8 1)⟩,Z948,(R u40 (R u34 Z1906 34) 40),Z3325⟩,⟨⟨(R Z352 u69 69),(R Z4096 u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u82 Z1120 82),(R u98 Z2158 98),Z3620⟩,⟨Z559,(R u82 Z1332 82),(R (R Z2381 u112 112) u126 126),Z3861⟩,⟨Z722,(R (R Z1630 u31 31) u64 64),Z2761,Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),(R (R Z2006 u104 104) u111 111),Z3452⟩,⟨⟨(R u1 Z426 1),(R Z4115 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1184,(R (R Z2221 u111 111) u123 123),Z3706⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z781,(R u98 Z1732 98),Z2922,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,Z2065,Z3500⟩,⟨⟨Z497,(R Z4133 u112 112),Z497,Z497⟩,Z1254,Z2276,Z3762⟩,⟨Z645,Z1447,(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨Z804,Z1782,(R u124 Z2994 124),Z3989⟩⟩,⟨⟨⟨Z317,Z4079,Z317,Z317⟩,Z1076,Z2115,Z3561⟩,⟨⟨Z539,Z4153,Z539,Z539⟩,Z1288,Z2331,Z3813⟩,⟨Z690,Z1501,(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R u18 Z891 18),Z1852,(R u128 (R u124 Z3114 124) 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4030 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u98 Z1936 98),Z3337⟩,⟨⟨(R Z402 u104 104),(R Z4102 u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1151 u31 31) u55 55),Z2170,Z3639⟩,⟨Z563,(R u59 Z1350 59),(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2776,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z986 18),(R u40 Z2013 40),Z3462⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,Z2228,Z3724⟩,⟨Z617,Z1399,(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨Z785,(R u98 Z1739 98),Z2946,Z3976⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4065 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1043,Z2088,Z3521⟩,⟨⟨(R Z511 u66 66),(R (R Z4137 u112 112) u120 120),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1264,(R (R Z2300 u47 47) u61 61),Z3767⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨(R (R Z826 u96 96) u112 112),Z1792,(R u63 (R u59 Z3030 59) 63),Z3993⟩⟩,⟨⟨⟨Z331,Z4083,Z331,Z331⟩,(R u18 Z1087 18),(R u34 Z2125 34),Z3591⟩,⟨⟨Z544,(R Z4158 u120 120),Z544,Z544⟩,(R u18 Z1299 18),Z2339,Z3829⟩,⟨Z704,Z1510,Z2732,Z3942⟩,⟨(R u82 Z903 82),Z1868,(R u124 (R Z3121 u123 123) 124),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4035 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u98 Z1949 98),Z3357⟩,⟨⟨Z406,Z4106,Z406,Z406⟩,Z1158,(R u59 Z2190 59),Z3661⟩,⟨Z587,(R u59 Z1361 59),Z2512,Z3879⟩,⟨Z761,(R u98 (R u65 Z1692 65) 98),(R (R Z2805 u120 120) u126 126),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),(R u40 Z2019 40),Z3467⟩,⟨⟨(R u65 Z450 65),(R Z4124 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,(R Z2247 u60 60),Z3738⟩,⟨Z628,(R Z1418 u60 60),(R u59 Z2596 59),Z3911⟩,⟨Z790,Z1746,(R (R Z2959 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4069 u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1051,Z2096,Z3538⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,Z1271,(R (R Z2323 u111 111) u125 125),Z3793⟩,⟨Z660,Z1481,(R Z2671 u60 60),Z3929⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u63 (R u59 Z3037 59) 63),Z3998⟩⟩,⟨⟨⟨Z335,Z4088,Z335,Z335⟩,(R u18 Z1095 18),(R u34 Z2135 34),Z3602⟩,⟨⟨Z548,(R (R Z4164 u120 120) u126 126),Z548,Z548⟩,(R u18 Z1306 18),Z2344,Z3847⟩,⟨Z711,Z1525,(R (R Z2748 u119 119) u125 125),(R Z3946 u96 96)⟩,⟨(R u82 Z910 82),Z1881,(R (R Z3200 u61 61) u64 64),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u40 Z1962 40),Z3439⟩,⟨⟨(R u1 Z420 1),(R Z4110 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1179 u95 95) u119 119),Z2205,Z3688⟩,⟨Z593,Z1381,Z2538,Z3897⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1715 34),Z2912,Z3968⟩⟩,⟨⟨⟨Z184,(R Z4056 u112 112),Z184,Z184⟩,(R u82 Z1011 82),(R u40 Z2028 40),Z3493⟩,⟨⟨Z475,Z4128,Z475,Z475⟩,(R (R Z1234 u96 96) u120 120),Z2258,Z3756⟩,⟨Z633,(R u124 Z1429 124),Z2623,Z3915⟩,⟨Z794,Z1778,Z2965,Z3985⟩⟩,⟨⟨⟨Z309,(R Z4074 u96 96),Z309,Z309⟩,(R Z1070 u69 69),Z2106,Z3543⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1280,(R Z2327 u125 125),Z3801⟩,⟨(R Z669 u69 69),(R (R Z1497 u95 95) u125 125),Z2700,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R u128 (R u124 Z3110 124) 128),Z4004⟩⟩,⟨⟨⟨Z345,Z4092,Z345,Z345⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3616⟩,⟨Z555,(R u82 Z1325 82),Z2364,Z3852⟩,⟨Z718,(R (R Z1552 u96 96) u126 126),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨Z917,(R Z1901 u69 69),Z3318,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,Z949,(R u40 (R u34 Z1917 34) 40),Z3327⟩,⟨⟨Z384,Z4097,Z384,Z384⟩,(R u82 Z1121 82),(R u98 Z2160 98),Z3632⟩,⟨Z560,Z1337,(R u40 Z2446 40),Z3866⟩,⟨Z724,(R (R Z1631 u31 31) u64 64),Z2762,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3456⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z782,(R u98 Z1735 98),(R u59 Z2926 59),Z3973⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4061 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1032,Z2068,Z3505⟩,⟨⟨Z498,(R Z4134 u112 112),Z498,Z498⟩,Z1259,Z2285,Z3763⟩,⟨Z647,Z1455,(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨Z805,Z1789,(R u124 Z2995 124),Z3990⟩⟩,⟨⟨⟨Z318,Z4080,Z318,Z318⟩,(R u18 Z1077 18),Z2117,Z3572⟩,⟨⟨Z541,(R Z4154 u120 120),Z541,Z541⟩,(R u18 Z1290 18),Z2332,Z3823⟩,⟨Z694,Z1502,(R (R Z2722 u55 55) u61 61),(R Z3939 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1860,(R u128 (R u124 Z3115 124) 128),(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,(R u98 Z1937 98),Z3339⟩,⟨⟨(R Z403 u104 104),Z4103,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1153 u31 31) u55 55),(R u59 Z2173 59),Z3641⟩,⟨Z564,(R u59 Z1351 59),Z2488,Z3875⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2778,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4049 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),(R u40 Z2014 40),Z3463⟩,⟨⟨(R u65 Z446 65),(R Z4120 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1197,Z2230,Z3726⟩,⟨Z618,Z1400,(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨Z786,(R u98 Z1740 98),Z2947,(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z287,(R Z4066 u96 96),Z287,Z287⟩,Z1044,Z2091,Z3524⟩,⟨⟨Z512,(R Z4138 u112 112),Z512,Z512⟩,Z1265,(R (R Z2302 u47 47) u61 61),Z3773⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),Z2647,(R Z3925 u96 96)⟩,⟨(R (R Z828 u96 96) u112 112),Z1794,(R u63 (R u59 Z3031 59) 63),Z3994⟩⟩,⟨⟨⟨Z332,Z4084,Z332,Z332⟩,(R u18 Z1088 18),(R u34 Z2131 34),Z3594⟩,⟨⟨Z545,Z4159,Z545,Z545⟩,(R u18 Z1302 18),Z2341,Z3830⟩,⟨Z705,Z1513,Z2733,Z3943⟩,⟨(R u82 Z906 82),Z1874,Z3197,(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z963,(R u98 Z1950 98),Z3385⟩,⟨⟨(R u1 Z408 1),Z4107,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1167,(R Z2192 u47 47),Z3665⟩,⟨Z588,(R Z1362 u31 31),Z2513,Z3881⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),(R u40 Z2875 40),Z3965⟩⟩,⟨⟨⟨Z139,Z4053,Z139,Z139⟩,(R u82 Z1007 82),(R u40 Z2020 40),Z3488⟩,⟨⟨(R u65 Z452 65),Z4125,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1211,(R u124 Z2252 124),Z3739⟩,⟨Z630,Z1423,(R u59 Z2603 59),Z3912⟩,⟨Z791,Z1768,(R (R Z2960 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4070 u96 96) u112 112),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1053,Z2100,Z3539⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,Z1273,(R Z2324 u111 111),Z3794⟩,⟨Z663,Z1490,(R u124 Z2681 124),Z3930⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1810 34) 40),(R (R u59 Z3042 59) u60 60),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z336,Z4089,Z336,Z336⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3613⟩,⟨⟨Z550,(R Z4166 u126 126),Z550,Z550⟩,(R u82 Z1316 82),Z2345,Z3848⟩,⟨Z713,Z1532,(R Z2749 u119 119),Z3947⟩,⟨(R u82 Z912 82),Z1886,(R (R Z3201 u61 61) u64 64),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,(R (R Z1984 u47 47) u55 55),Z3446⟩,⟨⟨(R u1 Z421 1),Z4111,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3696⟩,⟨Z604,(R Z1388 u95 95),Z2539,Z3899⟩,⟨Z777,(R u34 Z1716 34),(R u59 Z2914 59),Z3969⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,Z1021,(R u40 Z2031 40),Z3495⟩,⟨⟨Z486,(R Z4129 u120 120),Z486,Z486⟩,Z1235,(R u124 Z2259 124),Z3758⟩,⟨Z634,(R u124 Z1430 124),Z2624,(R Z3917 u126 126)⟩,⟨Z795,Z1779,Z2971,Z3986⟩⟩,⟨⟨⟨Z310,(R (R Z4075 u96 96) u120 120),Z310,Z310⟩,(R Z1072 u69 69),Z2109,Z3546⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,Z1282,(R (R Z2328 u111 111) u125 125),Z3803⟩,⟨(R Z670 u69 69),(R Z1498 u125 125),Z2707,Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R u124 Z3111 124),Z4005⟩⟩,⟨⟨⟨Z346,Z4093,Z346,Z346⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3617⟩,⟨Z556,(R u82 Z1328 82),(R (R Z2376 u112 112) u126 126),Z3854⟩,⟨Z719,Z1617,Z2753,Z3951⟩,⟨Z922,(R Z1903 u69 69),Z3319,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4028,(R u1 Z11 1),(R u1 Z11 1)⟩,Z950,(R u40 (R u34 Z1918 34) 40),Z3328⟩,⟨⟨Z396,Z4098,Z396,Z396⟩,Z1129,(R u98 Z2161 98),Z3633⟩,⟨Z561,Z1341,(R u40 Z2450 40),Z3868⟩,⟨Z735,Z1659,Z2767,Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z982 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3458⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1190,Z2223,Z3719⟩,⟨Z615,Z1394,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z783,(R u98 Z1736 98),(R u59 Z2927 59),Z3974⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1038,Z2076,Z3506⟩,⟨⟨(R Z509 u66 66),(R Z4135 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1260,(R (R Z2297 u47 47) u61 61),Z3764⟩,⟨Z648,(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),Z3922⟩,⟨Z808,Z1790,(R Z3016 u126 126),Z3991⟩⟩,⟨⟨⟨Z320,Z4081,Z320,Z320⟩,(R u18 Z1081 18),(R u34 Z2119 34),Z3582⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,(R u18 Z1293 18),Z2333,Z3826⟩,⟨Z695,Z1503,(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨(R u82 Z901 82),Z1866,(R u128 (R u124 Z3116 124) 128),(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,(R u98 Z1938 98),Z3341⟩,⟨⟨(R Z404 u104 104),Z4104,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1154 u31 31) u55 55),(R u59 Z2180 59),Z3644⟩,⟨Z565,(R u59 Z1356 59),Z2499,Z3877⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),Z2789,Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4050 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R u40 Z2016 40),Z3464⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,Z2236,Z3733⟩,⟨Z621,Z1406,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨Z787,(R u98 Z1742 98),Z2948,Z3978⟩⟩,⟨⟨⟨Z288,(R Z4067 u96 96),Z288,Z288⟩,Z1046,Z2093,Z3525⟩,⟨⟨Z513,(R (R Z4140 u112 112) u126 126),Z513,Z513⟩,Z1267,Z2311,Z3774⟩,⟨Z656,Z1478,Z2653,Z3927⟩,⟨(R (R Z829 u96 96) u112 112),Z1795,(R u63 (R u59 Z3035 59) 63),Z3995⟩⟩,⟨⟨⟨Z333,(R Z4085 u112 112),Z333,Z333⟩,(R u18 Z1089 18),(R u34 Z2132 34),Z3595⟩,⟨⟨Z546,(R Z4161 u126 126),Z546,Z546⟩,(R u18 Z1303 18),Z2342,Z3831⟩,⟨Z707,Z1515,Z2745,Z3944⟩,⟨(R u82 Z907 82),Z1875,(R (R Z3198 u61 61) u64 64),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4037,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z964,(R Z1955 u104 104),Z3432⟩,⟨⟨(R u1 Z411 1),Z4108,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1176 u95 95),Z2198,Z3680⟩,⟨Z590,Z1370,Z2525,Z3895⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),(R u40 Z2878 40),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4054,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1008 82),(R u40 Z2021 40),Z3489⟩,⟨⟨Z455,Z4126,Z455,Z455⟩,Z1214,Z2253,Z3741⟩,⟨Z631,(R u124 Z1424 124),(R u59 Z2609 59),Z3913⟩,⟨Z792,Z1769,(R (R Z2961 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨Z300,(R Z4072 u96 96),Z300,Z300⟩,Z1058,Z2102,Z3540⟩,⟨⟨Z519,(R Z4145 u120 120),Z519,Z519⟩,Z1274,(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨(R Z665 u69 69),(R (R Z1495 u95 95) u125 125),(R u124 Z2682 124),(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1811 34) 40),(R u128 (R u124 Z3108 124) 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z343,Z4090,Z343,Z343⟩,(R u82 Z1107 82),(R u98 Z2145 98),Z3614⟩,⟨Z551,(R u82 Z1319 82),Z2351,Z3849⟩,⟨Z715,Z1534,(R (R Z2750 u119 119) u125 125),Z3948⟩,⟨(R u82 Z914 82),Z1892,(R Z3203 u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4041 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z1997,Z3447⟩,⟨⟨(R u1 Z423 1),(R Z4113 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3697⟩,⟨Z610,(R (R Z1389 u95 95) u123 123),Z2541,Z3900⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R u59 Z2915 59),Z3970⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4058,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1023,(R u40 Z2033 40),Z3496⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,Z1236,(R u124 Z2265 124),Z3759⟩,⟨Z637,(R u124 Z1436 124),Z2630,Z3918⟩,⟨Z796,Z1780,Z2972,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z314,(R Z4076 u96 96),Z314,Z314⟩,(R Z1074 u69 69),Z2112,Z3553⟩,⟨⟨Z530,(R Z4151 u126 126),Z530,Z530⟩,Z1285,Z2329,Z3806⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),Z2710,Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R u124 Z3112 124),Z4006⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4094,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u82 Z1115 82),(R u98 Z2154 98),Z3618⟩,⟨Z557,(R u82 Z1329 82),(R (R Z2378 u112 112) u126 126),Z3855⟩,⟨Z720,(R (R Z1628 u31 31) u64 64),Z2755,(R Z3952 u112 112)⟩,⟨Z924,(R Z1904 u69 69),Z3321,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4029,(R u1 Z12 1),(R u1 Z12 1)⟩,Z951,(R u34 Z1924 34),Z3335⟩,⟨⟨(R Z401 u104 104),(R Z4101 u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1132,Z2166,Z3635⟩,⟨Z562,(R u59 Z1345 59),(R u40 Z2453 40),Z3873⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2768,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4046 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3460⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1191,Z2224,Z3721⟩,⟨Z616,Z1395,(R u98 (R u82 Z2577 82) 98),Z3905⟩,⟨Z784,(R u98 Z1737 98),(R u59 Z2928 59),Z3975⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4064 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1039,Z2077,Z3517⟩,⟨⟨(R Z510 u66 66),(R Z4136 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1262,(R (R Z2299 u47 47) u61 61),Z3765⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨Z814,Z1791,(R u63 (R u59 Z3029 59) 63),Z3992⟩⟩,⟨⟨⟨Z323,Z4082,Z323,Z323⟩,(R u18 Z1083 18),(R u34 Z2122 34),Z3589⟩,⟨⟨Z543,(R Z4157 u126 126),Z543,Z543⟩,(R u18 Z1297 18),Z2335,Z3827⟩,⟨Z701,Z1504,(R (R Z2726 u55 55) u61 61),Z3941⟩,⟨(R u82 Z902 82),Z1867,(R u124 Z3117 124),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z961,(R u98 Z1948 98),Z3352⟩,⟨⟨(R Z405 u104 104),(R Z4105 u112 112),(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1155 u31 31) u55 55),(R u59 Z2186 59),Z3649⟩,⟨Z575,(R u59 Z1357 59),Z2511,Z3878⟩,⟨Z752,(R u98 (R u65 Z1689 65) 98),(R (R Z2801 u120 120) u126 126),Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),(R u40 Z2017 40),Z3465⟩,⟨⟨(R u65 Z449 65),(R Z4123 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2241,Z3735⟩,⟨Z622,Z1411,Z2594,(R Z3909 u112 112)⟩,⟨Z789,(R u98 (R Z1745 u66 66) 98),Z2958,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4068 u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1048,Z2094,Z3536⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,Z1268,Z2320,Z3784⟩,⟨Z657,Z1479,Z2654,Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),Z1796,(R u63 (R u59 Z3036 59) 63),Z3996⟩⟩,⟨⟨⟨Z334,(R Z4086 u112 112),Z334,Z334⟩,(R u18 Z1094 18),(R u34 Z2134 34),Z3596⟩,⟨⟨Z547,(R Z4162 u120 120),Z547,Z547⟩,(R u18 Z1305 18),Z2343,Z3832⟩,⟨Z709,Z1516,(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u82 Z909 82),Z1880,(R (R Z3199 u61 61) u64 64),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4038,(R u1 Z89 1),(R u1 Z89 1)⟩,Z966,Z1958,Z3434⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1177 u95 95) u119 119),Z2200,Z3684⟩,⟨Z591,Z1375,Z2537,Z3896⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1714 34),(R (R Z2881 u55 55) u64 64),Z3967⟩⟩,⟨⟨⟨Z172,Z4055,Z172,Z172⟩,(R u82 Z1009 82),(R u40 Z2025 40),Z3491⟩,⟨⟨Z463,Z4127,Z463,Z463⟩,(R (R Z1230 u96 96) u120 120),(R u124 Z2257 124),Z3745⟩,⟨Z632,Z1428,(R Z2617 u55 55),(R Z3914 u120 120)⟩,⟨Z793,Z1777,(R (R Z2964 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z308,(R Z4073 u96 96),Z308,Z308⟩,Z1064,Z2103,Z3542⟩,⟨⟨Z521,(R Z4146 u120 120),Z521,Z521⟩,Z1277,(R (R Z2326 u111 111) u125 125),Z3800⟩,⟨(R Z666 u69 69),(R (R Z1496 u95 95) u125 125),(R Z2696 u120 120),Z3932⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u128 (R u124 Z3109 124) 128),Z4003⟩⟩,⟨⟨⟨Z344,Z4091,Z344,Z344⟩,(R u82 Z1108 82),(R u98 Z2148 98),Z3615⟩,⟨Z554,(R u82 Z1323 82),Z2362,Z3850⟩,⟨Z716,(R (R Z1548 u96 96) u126 126),(R Z2751 u125 125),Z3949⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1900 u69 69),Z3317,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3451⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1182,(R (R Z2219 u111 111) u123 123),Z3703⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z780,(R u98 Z1731 98),(R u59 Z2916 59),Z3971⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4059,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1025,Z2064,Z3498⟩,⟨⟨Z491,(R Z4132 u126 126),Z491,Z491⟩,Z1248,(R u124 Z2269 124),Z3761⟩,⟨Z643,(R u124 Z1440 124),Z2636,Z3919⟩,⟨Z797,Z1781,(R Z2989 u60 60),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z315,(R (R Z4078 u96 96) u126 126),Z315,Z315⟩,(R Z1075 u69 69),Z2114,Z3560⟩,⟨⟨Z531,(R Z4152 u126 126),Z531,Z531⟩,Z1286,Z2330,Z3809⟩,⟨Z681,Z1500,Z2719,(R Z3936 u120 120)⟩,⟨(R u18 Z890 18),(R Z1850 u104 104),(R u124 Z3113 124),Z4007⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4095 u120 120),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u82 Z1119 82),(R u98 Z2157 98),Z3619⟩,⟨Z558,(R u82 Z1331 82),(R (R Z2379 u112 112) u126 126),Z3857⟩,⟨Z721,(R (R Z1629 u31 31) u64 64),Z2757,Z3953⟩,⟨Z941,Z1905,Z3323,(R Z4025 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
