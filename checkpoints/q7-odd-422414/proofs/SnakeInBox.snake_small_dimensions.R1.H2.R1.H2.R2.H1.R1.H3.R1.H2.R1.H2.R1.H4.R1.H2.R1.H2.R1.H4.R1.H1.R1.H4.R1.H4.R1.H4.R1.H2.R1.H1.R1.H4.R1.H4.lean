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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436054630) (lf 155655) (lf 155655)) (lf 12684992683) (lf 5839052823) (lf 3539279)) (node (lf 1812127763) (lf 16443154611) (lf 128658297356515) (lf 83572547584016)) (node (lf 14698373275) (lf 103916332548268) (lf 1990771) (lf 15369224222)) (node (lf 1417385) (lf 15906480331) (lf 3293467) (lf 786496))) (node (node (lf 1400973) (lf 97318524477583) (lf 12691760790363645214744) (lf 3244381)) (node (lf 30238650343447) (lf 100617327796375) (lf 13208337187768711561254) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 1876173) (lf 2007157) (lf 16241279011)) (node (lf 100067236446375) (lf 7584096335) (lf 3326245) (lf 16241279043))) (node (node (lf 1171471) (lf 62126769446929) (lf 120960977617050) (lf 3359083)) (node (lf 84628054144109948558278664) (lf 12416639129) (lf 15638012073) (lf 10201464856)) (node (lf 18144022470681) (lf 14564270279) (lf 2007225) (lf 11677958190)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 3309875) (lf 126458199326806))) (node (node (lf 11745353871) (lf 133603213631667) (lf 121510733455517) (lf 3342709)) (node (lf 50029725442067) (lf 103366643761306) (lf 1941613) (lf 126454307012636)) (node (lf 53330676293657) (lf 14698520779) (lf 3260675) (lf 12482797626)) (node (lf 129205167038635) (lf 6241820693) (lf 3506497) (lf 15704342624)))) (node (node (node (node (lf 1543626759) (lf 16241279088) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 119311441649815) (lf 3342675)) (node (lf 5570256915) (lf 16443220149) (lf 827491) (lf 100065222246416)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 64329148424243) (lf 133051511095326)) (node (lf 1876141) (lf 1062970472097464460) (lf 3522845) (lf 15704342592))) (node (node (lf 1663119) (lf 96768768688270) (lf 119311441666201) (lf 3490145)) (node (lf 47830836371463) (lf 101167352037526) (lf 127008828350631) (lf 95667712540696)) (node (lf 1288047087694594070) (lf 98530627489893313900199942) (lf 16443662549) (lf 11677466670)) (node (lf 3288670247) (lf 6510190609) (lf 3162411) (lf 13825212494))) (node (node (lf 25840603750407) (lf 97318457409704) (lf 53332555817045) (lf 3539307)) (node (lf 84122774184073) (lf 1531963) (lf 59930564976683) (lf 10469269532)) (node (lf 35736342749209) (lf 14564270217) (lf 1777849) (lf 113261912113206)) (node (lf 1400875) (lf 133605361377491) (lf 3359035) (lf 14362312790))) (node (node (lf 927837191354318991) (lf 1482805) (lf 121510666272924) (lf 3277175)) (node (lf 50031738740763) (lf 35738222026797) (lf 68726792478797) (lf 10469998620)) (node (lf 88521357598865) (lf 15772278987) (lf 3482023) (lf 12483035194)) (node (lf 15772016811) (lf 16443416787) (lf 3195205) (lf 15435874405)))) (node (node (node (lf 9740205152083120300038) (lf 8707709976289488486540) (lf 118761685827734) (lf 3539287)) (node (lf 46732801155093) (lf 3825655847) (lf 1876195) (lf 113259361976336)) (node (lf 121508719763613) (lf 614467) (lf 134706483716307) (lf 12482723875)) (node (lf 30239724216359) (lf 13893189830) (lf 3473695) (lf 13825065027))) (node (node (lf 909820593553129612) (lf 35737416622125) (lf 1794139) (lf 3195235)) (node (lf 118209782161559) (lf 35737953558569) (lf 127558852591782) (lf 10201096216)) (node (lf 88521357615247) (lf 127008023060679) (lf 942167) (lf 119858445107246)) (node (lf 3288670217) (lf 12396644405983100600336) (lf 3359023) (lf 128656685744206))) (node (node (lf 9961593097067841052678) (lf 1466419) (lf 68725718605901) (lf 3375473)) (node (lf 119307817394327) (lf 1414163272302936090) (lf 1630361895557480490) (lf 10469507100)) (node (lf 53330676293663) (lf 50033081294923) (lf 1711436585663037500) (lf 12214640694)) (node (lf 58827831894059) (lf 133055538446547) (lf 3522875) (lf 126458467762266))) (node (node (lf 6493974569610265067656) (lf 4094107701) (lf 6510288929) (lf 3219847)) (node (lf 102815008792731) (lf 68723570860077) (lf 110016382146554406048989228) (lf 102265185058846)) (node (lf 88521156264080) (lf 630859) (lf 3211529) (lf 128655343566906)) (node (lf 4094009387) (lf 16443482325) (lf 3342661) (lf 1876080)))) (node (node (node (lf 109962438246537) (lf 1360113478899417102) (lf 53332287348809) (lf 3391835)) (node (lf 116560313417877) (lf 3691307031) (lf 1892455) (lf 15369109520)) (node (lf 6936696433977169445004) (lf 1679561) (lf 134156727894226) (lf 786467)) (node (lf 100617059377319) (lf 6510207053) (lf 3195173) (lf 1876035))) (node (node (lf 11611119757) (lf 62126769446959) (lf 1558296054712582170) (lf 3178857)) (node (lf 117659959230615) (lf 11511025036863824265240) (lf 62129454243881) (lf 10201333784)) (node (lf 87971601793166) (lf 126458200129735) (lf 712759) (lf 126455514972206)) (node (lf 11342766217) (lf 63228026200147) (lf 3506479) (lf 119861129461846))) (node (node (lf 13892722831) (lf 92487031319405306755432466) (lf 68725987057741) (lf 3506545)) (node (lf 7969822190145161560200) (lf 103916399583387) (lf 129758144512170) (lf 119857237147676)) (node (lf 53328528777233) (lf 12175328513094859710530) (lf 3162371) (lf 12214730806)) (node (lf 102816082665643) (lf 7852433491) (lf 3375425) (lf 14630748250))) (node (node (lf 792721505079378056) (lf 7852236853) (lf 106993846205060452603936802) (lf 3473789)) (node (lf 120409073885339) (lf 68723839311901) (lf 130307430383788) (lf 117658348077086)) (node (lf 811043) (lf 893005) (lf 3375385) (lf 548928)) (node (lf 7315267629) (lf 1761367) (lf 3244363) (lf 1876092))))) (node (node (node (node (node (lf 548871) (lf 15704391786) (lf 548871) (lf 548871)) (lf 11611234445) (lf 12617969311018801217558) (lf 3342673)) (node (lf 3422740499) (lf 12685090997) (lf 133056343867619) (lf 85771570872336)) (node (lf 981886983952629915) (lf 103915929829532) (lf 7852679267) (lf 126454441230366)) (node (lf 1482921) (lf 15906611405) (lf 3375389) (lf 827456))) (node (node (lf 1663117) (lf 96218744414351) (lf 14564384981) (lf 3318163)) (node (lf 47830836387863) (lf 101167352135846) (lf 128108608643271) (lf 9664692240)) (node (lf 8117414157133615890572) (lf 1876181) (lf 68727329415253) (lf 1015843)) (node (lf 126455515512999) (lf 6510206993) (lf 3162407) (lf 1015875))) (node (node (lf 25840603766799) (lf 91882494582086001678942224) (lf 120960977551514) (lf 3391851)) (node (lf 84628054252200188107210772) (lf 12416622745) (lf 1049465172316979368) (lf 133051108442136)) (node (lf 18144022470673) (lf 15638012103) (lf 16443449529) (lf 102266795671606)) (node (lf 12416524425) (lf 120410953392339) (lf 3326259) (lf 128657222615126))) (node (node (lf 13892837519) (lf 102266796671155) (lf 121510733389981) (lf 3162487)) (node (lf 50031738724379) (lf 102816283967642) (lf 68727060930667) (lf 128653330300956)) (node (lf 53330676293649) (lf 15772262603) (lf 3293443) (lf 113262180548666)) (node (lf 15772000427) (lf 7852433429) (lf 3522881) (lf 917600)))) (node (node (node (node (lf 2617368583) (lf 1015920) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 118211661586583) (lf 3359063)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 860261) (lf 102264245534736)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 7718330451) (lf 10604216350)) (node (lf 1876149) (lf 1695823) (lf 3359007) (lf 917568))) (node (node (lf 1400987) (lf 96768768655502) (lf 14564384921) (lf 3514795)) (node (lf 47832447049751) (lf 100617260679318) (lf 127558852821190) (lf 100065759117336)) (node (lf 1288047087694594062) (lf 98531217785703672605851654) (lf 16443662517) (lf 11677491246)) (node (lf 3825541159) (lf 7584096329) (lf 3244331) (lf 13825253454))) (node (node (lf 43432789794823) (lf 97318457409680) (lf 68725987057755) (lf 3244397)) (node (lf 119307280507029) (lf 33539064422427) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 53328528793625) (lf 15638012041) (lf 134155989614776) (lf 117659958689846)) (node (lf 32438747504683) (lf 119861130461395) (lf 3391803) (lf 14630518874))) (node (node (lf 1187857) (lf 3825639475) (lf 121510263619740) (lf 3342711)) (node (lf 50031738707987) (lf 35738222026781) (lf 68726792478765) (lf 10603487262)) (node (lf 88521223381137) (lf 15772377291) (lf 3514795) (lf 12483076154)) (node (lf 15772115115) (lf 14295916693) (lf 3227973) (lf 15436914790)))) (node (node (node (lf 92919001391241) (lf 1433647) (lf 118211594469526) (lf 3211609)) (node (lf 99516339658901) (lf 3825655831) (lf 1908965) (lf 117657408552976)) (node (lf 121506572181645) (lf 680003) (lf 134706483716275) (lf 524323)) (node (lf 56628003282983) (lf 13893189774) (lf 3490079) (lf 14362001475))) (node (node (lf 10537279629) (lf 35737416622121) (lf 51133398212635) (lf 3309923)) (node (lf 118209782210711) (lf 35737953558553) (lf 127008761233574) (lf 113259898847256)) (node (lf 720663361889681550) (lf 127008023109831) (lf 942135) (lf 11677728814)) (node (lf 7046897705) (lf 1728595) (lf 3408175) (lf 13825343566))) (node (node (lf 9961593105863934074886) (lf 32439284441139) (lf 68725718605853) (lf 3408241)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 130307900334283) (lf 10469531676)) (node (lf 35736342732825) (lf 58829979623499) (lf 1711436585662906428) (lf 15369420854)) (node (lf 10994520702001000833058) (lf 1744981) (lf 3277117) (lf 128657491050586))) (node (node (lf 720655664502898824) (lf 3825639445) (lf 1585320401323098144) (lf 3375485)) (node (lf 120407194837147) (lf 68723570860061) (lf 110016824868412175078228012) (lf 10603724830)) (node (lf 319523) (lf 6241755211) (lf 3293449) (lf 12483166266)) (node (lf 7315234859) (lf 14832803989) (lf 3211591) (lf 16241279077)))) (node (node (node (lf 109962438312073) (lf 1360113478899384334) (lf 53332287348761) (lf 3473755)) (node (lf 1237015) (lf 11437233557518980268054) (lf 7047274595) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 1745097) (lf 134156727894194) (lf 15435874339)) (node (lf 127005338443943) (lf 7583948877) (lf 3227941) (lf 15435874371))) (node (node (lf 13758603405) (lf 62125695688721) (lf 1558295504352788506) (lf 3211625)) (node (lf 117659959279767) (lf 12416639157) (lf 13282128667113555558440) (lf 10201374744)) (node (lf 87971601760398) (lf 1646665) (lf 1684408939645157430) (lf 128654538260526)) (node (lf 15637749927) (lf 50033483997203) (lf 3522863) (lf 14362083414))) (node (node (lf 96217938927759) (lf 102816619602099) (lf 53332555702301) (lf 3539313)) (node (lf 1269787) (lf 846779546229620890) (lf 129758144315562) (lf 10469769244)) (node (lf 53330676293661) (lf 120410416455883) (lf 3187075) (lf 133053121708086)) (node (lf 11745468587) (lf 7852466261) (lf 3408193) (lf 827488))) (node (node (lf 792721505079361672) (lf 12416622771) (lf 106994141352965631956762658) (lf 3506557)) (node (lf 12550660251) (lf 95509714816837451367415836) (lf 7584194609) (lf 119857371365406)) (node (lf 368681) (lf 630797) (lf 3424537) (lf 13825065024)) (node (lf 7315365933) (lf 5973401683) (lf 3359055) (lf 128658296356966))))) (node (node (node (node (node (lf 1161964990027153414) (lf 133056611369066) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 15906218155) (lf 119311441748167) (lf 3162451)) (node (lf 5570224147) (lf 12416622741) (lf 133056612303075) (lf 86871082516496)) (node (lf 51131384569883) (lf 35738222010417) (lf 7852679251) (lf 128653464518686)) (node (lf 1876137) (lf 14832738445) (lf 3391773) (lf 1876032))) (node (node (lf 1269903) (lf 96768768688294) (lf 119311441764505) (lf 3375457)) (node (lf 47832447000599) (lf 101167352135830) (lf 128108608643239) (lf 85772107743256)) (node (lf 1302559) (lf 125358554317000) (lf 68727329415221) (lf 100067235512366)) (node (lf 126456052383911) (lf 7583948817) (lf 3211559) (lf 117661569302606))) (node (node (lf 43432789811215) (lf 97318524526737) (lf 120410617757850) (lf 3457387)) (node (lf 84628054252200188107210760) (lf 12416524441) (lf 1925227) (lf 10201563160)) (node (lf 35736342749213) (lf 13490512009) (lf 1908953) (lf 12214337590)) (node (lf 15637749897) (lf 133605092925651) (lf 3359031) (lf 14362214486))) (node (node (lf 13892968591) (lf 133053122248883) (lf 121510666338508) (lf 3211639)) (node (lf 32437673615379) (lf 1548349) (lf 62129722712141) (lf 10469900316)) (node (lf 88521357631641) (lf 129207314800843) (lf 3326211) (lf 117660227125306)) (node (lf 12550791339) (lf 14564368595) (lf 3547567) (lf 16241279072)))) (node (node (node (node (lf 2617434119) (lf 16241361010) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 118761685926086) (lf 3424599)) (node (lf 15944596496403) (lf 1499191) (lf 893029) (lf 9664200720)) (node (lf 121508719730843) (lf 1441187618644951072) (lf 7718330419) (lf 11677319203)) (node (lf 125356406571176) (lf 5302214671) (lf 3408159) (lf 16241279040))) (node (node (lf 1663131) (lf 96218677297294) (lf 14564368537) (lf 3539297)) (node (lf 100615985504407) (lf 1515577) (lf 127558852821158) (lf 102264782405656)) (node (lf 1288047087694561294) (lf 118211393167559) (lf 1103514964915290292) (lf 113261375242286)) (node (lf 7046766631) (lf 7583899665) (lf 3309867) (lf 15369617486))) (node (node (lf 43433863536647) (lf 97318457376912) (lf 53332555816989) (lf 3309933)) (node (lf 88520954929289) (lf 1414163272303001642) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 35736342749201) (lf 1044953874296258696) (lf 68726792364093) (lf 119858981978166)) (node (lf 58827026571307) (lf 133055269994707) (lf 3473723) (lf 14630559834))) (node (node (lf 88520417992841) (lf 4094074931) (lf 6510321753) (lf 3449251)) (node (lf 10404369013426366930962) (lf 68723839311931) (lf 68727060930637) (lf 95668115193886)) (node (lf 88521290514584) (lf 1053962173398221003) (lf 3547567) (lf 15369453626)) (node (lf 1417261) (lf 14832836821) (lf 3260741) (lf 15705350250)))) (node (node (node (lf 110511187435657) (lf 26941189349391) (lf 1777753) (lf 3277145)) (node (lf 117108525703317) (lf 3691405351) (lf 1941733) (lf 119856431841296)) (node (lf 121508719730837) (lf 811075) (lf 134706483585203) (lf 13825064995)) (node (lf 56628003266567) (lf 13893157006) (lf 3522847) (lf 14630469699))) (node (node (lf 11611021453) (lf 62125695688745) (lf 1558296054712647754) (lf 3342691)) (node (lf 100066162573463) (lf 35737953542169) (lf 1908841) (lf 117657945423896)) (node (lf 720663361889681550) (lf 117661570236615) (lf 843863) (lf 11677769774)) (node (lf 11879653543) (lf 50033618231379) (lf 3440943) (lf 133054732320846))) (node (node (lf 10671497359) (lf 63225878437907) (lf 68725987057749) (lf 3457393)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 129207851638955) (lf 113260167282716)) (node (lf 53328528777241) (lf 58829979639883) (lf 1711436585126035516) (lf 126456051843126)) (node (lf 10994736874783114616866) (lf 5973385299) (lf 3309885) (lf 14630649946))) (node (node (lf 792713258540826760) (lf 7852204085) (lf 1859683) (lf 3391869)) (node (lf 12550643867) (lf 68723839311925) (lf 130307833233612) (lf 10603749406)) (node (lf 352291) (lf 7315497035) (lf 3211535) (lf 133053390143546)) (node (lf 4094042157) (lf 16443416725) (lf 3293511) (lf 16242221170)))) (node (node (node (lf 1171597) (lf 1360112928808026126) (lf 53332287332377) (lf 3490139)) (node (lf 17044108140563) (lf 101717107957911) (lf 7047274535) (lf 128652524994576)) (node (lf 8117414157133615939732) (lf 1876169) (lf 134156727763122) (lf 15704342563)) (node (lf 127005875314855) (lf 6510207049) (lf 3260709) (lf 15704342595))) (node (node (lf 95118293082253) (lf 62126769446957) (lf 120960977617098) (lf 3309929)) (node (lf 1253401) (lf 101717107875993) (lf 15638257865) (lf 126454038577176)) (node (lf 87421510402190) (lf 729161) (lf 2007273) (lf 11677859886)) (node (lf 12416589993) (lf 50033618214931) (lf 3211569) (lf 14362124374))) (node (node (lf 113810124972175) (lf 133602945179827) (lf 68725987057693) (lf 3277173)) (node (lf 32437673631771) (lf 103366643826858) (lf 1062978719843958954) (lf 10469810204)) (node (lf 35736342700049) (lf 129206509478091) (lf 3195139) (lf 12214829110)) (node (lf 129204361732267) (lf 5973385237) (lf 3440961) (lf 1876064))) (node (node (lf 1543675923) (lf 12685058227) (lf 106994141370980030466244642) (lf 3539325)) (node (lf 14698143899) (lf 103916399665309) (lf 7584161841) (lf 10603986974)) (node (lf 434217) (lf 7315496973) (lf 3522841) (lf 14362001472)) (node (lf 7315234829) (lf 5973401623) (lf 3408207) (lf 15435956326))))) (node (node (node (node (node (lf 1006706695) (lf 15704490090) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 119311441748119) (lf 3277139)) (node (lf 3422773267) (lf 12685058197) (lf 1876069) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 7852679219) (lf 10604118046)) (node (lf 1482925) (lf 15906480269) (lf 3490077) (lf 15435874368))) (node (node (lf 1400975) (lf 792729753094504590) (lf 14564384969) (lf 3408225)) (node (lf 47830836371475) (lf 828762948696850582) (lf 128108608413863) (lf 86871619387416)) (node (lf 17044242358287) (lf 1630279) (lf 13724904574675183108148) (lf 102266258800686)) (node (lf 1384489) (lf 7584096333) (lf 3309863) (lf 119860592590926))) (node (node (lf 43433863553039) (lf 97318524493969) (lf 1810525) (lf 3506539)) (node (lf 84628054252200188107194376) (lf 833265998702641304) (lf 59930565173291) (lf 86871887822876)) (node (lf 53328528793629) (lf 15638143177) (lf 1908921) (lf 12214362166)) (node (lf 8560118009301034123400) (lf 133605361361107) (lf 3211577) (lf 133055269191766))) (node (node (lf 113811198828687) (lf 133053390684339) (lf 121510666338460) (lf 3252619)) (node (lf 50029859659795) (lf 35738222026805) (lf 62129722712109) (lf 133051376877596)) (node (lf 88521357631633) (lf 14698537163) (lf 3350935) (lf 119859250413626)) (node (lf 129205167055019) (lf 14832804051) (lf 3178821) (lf 1015904)))) (node (node (node (lf 4764917767) (lf 15906218125) (lf 118761685926038) (lf 3473751)) (node (lf 46730922074131) (lf 3825655859) (lf 958565) (lf 9664225296)) (node (lf 103914654638221) (lf 581699) (lf 7718199347) (lf 12214255651)) (node (lf 1368103) (lf 1504245711217672206) (lf 3440927) (lf 1015872))) (node (node (lf 1663147) (lf 1450033) (lf 14564270233) (lf 3162467)) (node (lf 118208171548823) (lf 35737953558581) (lf 1044962122311188646) (lf 10201071640)) (node (lf 88521357615255) (lf 127007486189767) (lf 942183) (lf 117659421818926)) (node (lf 3825606697) (lf 7584096273) (lf 3326251) (lf 126457662455886))) (node (node (lf 43433863667727) (lf 97318323159184) (lf 68725718605909) (lf 3285391)) (node (lf 101715631349911) (lf 1414163272303001626) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 53328528793617) (lf 1663051) (lf 1711436585663037532) (lf 12214599734)) (node (lf 58827831877675) (lf 133055538430163) (lf 3506491) (lf 15369715802))) (node (node (lf 97317584773263) (lf 7852171315) (lf 6510321697) (lf 3187075)) (node (lf 10671595675) (lf 68723570860085) (lf 68727060930605) (lf 100066161770526)) (node (lf 88521290514576) (lf 1679437) (lf 3383707) (lf 126456320278586)) (node (lf 3288703019) (lf 16443449557) (lf 3293509) (lf 917605)))) (node (node (node (lf 109961364504713) (lf 1360113478899417126) (lf 53332287348821) (lf 3359067)) (node (lf 116560313385109) (lf 3691405335) (lf 2007269) (lf 9664462864)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 133605898215603) (lf 14362001443)) (node (lf 88859811120682653817520134) (lf 113813011087502) (lf 3178789) (lf 786499))) (node (node (lf 13758505101) (lf 35737416622097) (lf 1558296054712647706) (lf 3359079)) (node (lf 117658348617879) (lf 35737953443865) (lf 62129454243913) (lf 119856968712216)) (node (lf 87971601793174) (lf 126457663258823) (lf 843831) (lf 15369355310)) (node (lf 12416524455) (lf 47834460741651) (lf 3457327) (lf 13825441870))) (node (node (lf 11745239183) (lf 92487031301390908245950482) (lf 53332555767837) (lf 3482023)) (node (lf 7969822190145161576584) (lf 103916399648923) (lf 129758144512202) (lf 117658213859356)) (node (lf 35736342732817) (lf 12175256455500821782594) (lf 14020088509751603462204) (lf 128655075131446)) (node (lf 10994736881380184383522) (lf 6241820755) (lf 3350935) (lf 133055537627226))) (node (node (lf 792721505079378060) (lf 4094074901) (lf 63229100089443) (lf 3416479)) (node (lf 14698127515) (lf 68723839311917) (lf 130307833233580) (lf 113260301500446)) (node (lf 417827) (lf 761933) (lf 3244303) (lf 12483264570)) (node (lf 3288702989) (lf 9003002018649834406036) (lf 3162443) (lf 1015909)))) (node (node (node (lf 1269901) (lf 97318524510375) (lf 53332287234073) (lf 3539291)) (node (lf 17044108140551) (lf 101717107859607) (lf 6913024039) (lf 9664593936)) (node (lf 8117414157133615939724) (lf 1745101) (lf 133605831098546) (lf 917539)) (node (lf 127005875364007) (lf 7583948873) (lf 3309861) (lf 917571))) (node (node (lf 112710479126669) (lf 62126769446953) (lf 990912328639266970) (lf 3342697)) (node (lf 48932092846103) (lf 12416639145) (lf 15638257833) (lf 128653061865496)) (node (lf 1318945) (lf 860233) (lf 2007257) (lf 133052584837166)) (node (lf 11879653513) (lf 63228026183699) (lf 3162419) (lf 15369683030))) (node (node (lf 113811198713999) (lf 133603213615283) (lf 105180088500219139439820828) (lf 3309941)) (node (lf 50029859676187) (lf 103366643826842) (lf 129207784521898) (lf 15369207836)) (node (lf 53328528744465) (lf 13893214411) (lf 3227907) (lf 12482773050)) (node (lf 12550774955) (lf 7852499029) (lf 3473729) (lf 15435874400))) (node (node (lf 1812111379) (lf 12148170901) (lf 133606435250403) (lf 3383707)) (node (lf 120409073901723) (lf 103916399599773) (lf 1657386792527921200) (lf 10604027934)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 3277083) (lf 14630469696)) (node (lf 11879686315) (lf 5839151127) (lf 3457359) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cca407c3c90819 0x13ca408c6970476 0x90439444f3891a 0x8e434648138476) (w 0x18da409c8130d0e 0x19fc2c546378cfe 0x4a440bc5d9102b 0x206e01383929033)) (q (w 0xc2a40ec67f0bb1 0x3a4094481f902e 0x208e02f83929043 0x17822f1c56d0bc5) (w 0x20962c9830d0ad6 0x12aa413c0e90ed1 0x10a4192482988fe 0x20ae33f85b08853))) (q (q (w 0x20b63e880e90edd 0x1722417c8150c49 0xebc34d45c98cfe 0x1a12419c7fd1063) (w 0x167a41ac707075e 0x20de0bf85ef0c46 0x14dc3ac4839862e 0x20f640d84da9077)) (q (w 0xe4241fc81d0b61 0xab415248418816 0x211619983909087 0xc92423c0290729) (w 0x1942424c32d06be 0x211c1c8484b8cfe 0xc92426c333108f 0x941c9484f8712)))) (q (q (q (w 0x214e1b3844310a3 0xe4a42ac3691079 0x15b42ca485786ba 0x21660f3822c8b2b) (w 0xb7242dc2610549 0x8e4186485d84c2 0x1f5422686e490bf 0x16dc32b859090c3)) (q (w 0x219617586e490c7 0xa92433c3270729 0x63c15548698136 0x21b61d7868c90d7) (w 0x544437c0e90255 0x21ce0e8821890e3 0x1a5a43ac6ed0de2 0x16fa43bc151029a))) (q (q (w 0x5fc12b85970cde 0x21e6059813c8b7f 0x136a43dc2ed060d 0x4aa43ec2290052) (w 0x9ec131487f90c6 0x220e2e485d89103 0x1b6436a83650dc5 0x188433385ea910b)) (q (w 0x12b222fc45f062e 0x205c0964621833e 0x19dc31348878616 0x2bc09b48898cea) (w 0x2236376872f1117 0x4dc05680af0e95 0x2bc03387a4911f 0x4e2448c1370272))))) (q (q (q (q (w 0x184392489380ce 0x225e2b78672912b 0x1784314c62b0c51 0x17fe32b85fe9133) (w 0x176a2c5c8970b15 0x185a44bc6750cee 0x2276312889b8cfe 0x172a44fc56b0b9d)) (q (w 0x228e2c688a18cee 0x19ca44fc89f0c39 0x159c2f848a59136 0x10a2453c5a1062e) (w 0x15a42db4429884a 0x22a62ef821b0b6f 0x16c62b785b10435 0xb3a2e2c67f0b89))) (q (q (w 0x19b430648ab84a2 0x182e33f860a8c1b 0x22b63be85390e89 0x22be37785390df1) (w 0x8a22ddc56d0b75 0x14e43ae48b183b6 0x22d60cf82aa9167 0x164a33ac6770ce9)) (q (w 0x19c42cc456b8ad6 0x4e22c9c17f0b8e 0x1efc0c648b780c6 0x22ee2f383169173) (w 0x16823fcc7f90319 0x20da2b3c17f0ace 0x8b2139c31704e6 0xd9c22145a1804a)))) (q (q (q (w 0x22f60308138906f 0x124445fc4970a35 0x230e20583969183 0xac16e48c5888a) (w 0xb8a464c2df118f 0x3ec09c88cb804e 0x233e44c830a919b 0x3ec468c0610279)) (q (w 0x2356033813c91a7 0xc2a46bc47f09b1 0x19fc2fd48d99152 0x236e33b86188bf7) (w 0xe5246ec3330729 0x17fc2c848df865a 0xfcc08a809891c3 0xd7c1c94099850e))) (q (q (w 0x238e0cf84b0850f 0xbc472c19f0459 0xe541c9833911cf 0xbac37448e980ca) (w 0xbac3ba48eb85da 0xbe43a048ed8dce 0x209409648ef8d96 0x164e2c982b891e3)) (q (w 0x23ce24884970a31 0x19447ac1e50451 0x86c431812c91ef 0x14d429787c691f3) (w 0x1c0c06e86e091f7 0x15a432a48fd8ede 0x1f9c22987ca91ff 0x83426d49018db6)))))) (q (q (q (q (q (w 0x19fc32049038402 0xbcc0e882d08cff 0x241e454830c920b 0x2426010802700e1) (w 0x133427f884b0c81 0x2bc0b281369097 0x243640e86409217 0xc22487c3af0d29)) (q (w 0x19fc3394911912e 0x9ec14182de9227 0x245e44182ce922b 0x19bc2ac49198612) (w 0x5fc00285971237 0x87248fc1cd123b 0x20fc185492183a2 0x156400249238432))) (q (q (w 0xd9c1c945598ab6 0x15bc32084cc8ab7 0x249633b85b28c83 0xf9c23545cb8b96) (w 0x220e44182d0924f 0x120a2b6c56d0ba1 0x172433944838922 0xac01684de8ba3)) (q (w 0x72427084d89253 0xd941c9492b8aa2 0x9c01484de925b 0x24c61d787b2925f) (w 0x8b22b4c5690bbd 0x79c11449338392 0x15a62b48654926b 0x86232ac3af0e0d)))) (q (q (q (w 0xcb41c849378082 0x24ee32b86449273 0x81c114493d8b9a 0x6d4114493f8402) (w 0x250e015822c9283 0xb424a2c1d1099d 0x190a49ec4cf127a 0x249432149478cee)) (q (w 0x179c33786048c87 0x17de33785f68c0b 0x249618b83570bce 0x1a7a4a4c3650889) (w 0x8e44a5c73d046e 0x204c4a5494d8426 0x253e27185549297 0x11124a8c32d0821))) (q (q (w 0x6dc15249538792 0xccc1cb49558346 0x256617986d092af 0x256e114802b0271) (w 0xe4a4aec3ed0649 0xe94346495f80ce 0x93a4b1c78b12c3 0x7443af4965830e)) (q (w 0x9340c0824a92cf 0x9360c082c68497 0xe524b4c1e90459 0x19c1cb496b80c6) (w 0x25be0db81a292db 0x15524b8c9550555 0x179a2b7c56f0ce6 0x246e18b80051236))))) (q (q (q (q (w 0xaaa4b9c0550271 0x984171497584c2 0x1206248848092ef 0x11ca4bcc3410669) (w 0xc7c23448cf919e 0xf24207446788ce 0x25ee1f8851888d3 0x11ca4bec38500e9)) (q (w 0x11024bfc129105e 0x4a24c0c44506fe 0x98428f49838146 0x261e33b858c930b) (w 0x10f21a8c3511235 0xc224c4c441005a 0x3fc16f498b85f2 0x10d42b78616931b))) (q (q (w 0x102c20483f68adf 0x263e27184ca87ef 0x70c4c8c3450035 0x264e1fe84728387) (w 0x26563a282ed0eb9 0x208430cc9870c31 0x246a4c3c0e90872 0x10e21dac3bd076a)) (q (w 0x186a1dec35501be 0x191621a86450cae 0xb7232bc35509a2 0x4a24cbc2810512) (w 0x6c03d499981ba 0x267622584389337 0x21424a0c9410459 0x22742394851805a)))) (q (q (q (w 0x5a409d499f886e 0x1a1a4d1c05d1343 0x98428d49a5875e 0x26a60788138934f) (w 0x8fc27f81b30619 0x26ae32885d90e52 0x11cc0bf83db114d 0x1cd4386872b1356)) (q (w 0x1c361d583a70c4a 0x544376805d1351 0x1c342a748a7827e 0xc22386c6730e82) (w 0x176417a855704ea 0x1ca43a0870d0ce6 0x1540b481328aaf 0x1c361d0873c8267))) (q (q (w 0x26a637680ef0d95 0x25da4d5c14b02aa 0xcc03949ad83d6 0x26c60da81a2935f) (w 0xc5a4d9c62708e5 0x60426145f18be2 0x103c14e854b09f2 0xc7c29484230a3a)) (q (w 0x26de28982a2936b 0xb824dac7371369 0x14dc39249b990a2 0x4f24dec7391377) (w 0x225c2aa49bf80c6 0x270e02c83929383 0xe424dac9b51379 0x26d64da89bd8672))))))) (q (q (q (q (q (q (w 0x1cca4e2c4230819 0x14d4397470d8e1a 0x272629a8738938f 0x26d419b89c5138d) (w 0x20bc09449b58e72 0x10341b48336905f 0x272e2948518938b 0x1cb24dac9b509a6)) (q (w 0x272439749cd8742 0x273e17982ce9393 0x26d64da847f1395 0x1bb24e8c3370819) (w 0x1644d249d380ba 0xe044d2c9cd0726 0x1cdc4da83250e7a 0x68c15149b58e66))) (q (q (w 0x1cf44d2873293ab 0xc941e289c6934b 0x26d439b89a50702 0x19bc2f349a58e72) (w 0x27322f3c3170c5e 0xf141928381108a 0x18be4d289b50e6e 0x137a4e3c3e90795)) (q (w 0x13e42b78205069e 0xf2c393831f05da 0x1ca44e3851b04c2 0x138439b84310896) (w 0x1cbc29c87250766 0x137c0158442938f 0xf1c19283810706 0x271c3a049d788fe)))) (q (q (q (w 0x1cdc31789d70e62 0x1cf44d2847f136a 0x674256462f8e66 0x97428d49a5897e) (w 0x17ac18b49b58a56 0x17b41d383168bd7 0xcd425545ed8c9e 0x206e40d84de938f)) (q (w 0x276623f89d786d2 0x1ca24edc35d1079 0x18bc4ed49dd82c6 0x276c4e6873c93b7) (w 0x27363998737064a 0xb4a2a1c5430549 0xd744de49db81d2 0x277e0dd84c2937b))) (q (q (w 0x14724f0c5210aa5 0x10e24f1c52b04ba 0x17bc18b49e581d2 0x279e23a85188bdf) (w 0x5440ad89a91119 0xc5a4d4c3f9027e 0x271441e46058c0a 0x187241ec42313a2)) (q (w 0x20f44e4461d8c56 0x111241ec9cd0c5e 0x207430b49c58202 0x207601784d68c2f) (w 0x63c15149c989b2 0x235c23f881c939b 0x20f6317883d103b 0x154a4f4c3330819))))) (q (q (q (q (w 0x11409549eb8ba2 0x27be159830c93db 0x14b24f8c1b90035 0x124c261452d892e) (w 0x13e624a84f88987 0x13da27ac49509e9 0x5d40ea44f7892a 0xd66188835883ab)) (q (w 0x75a1abc31106ad 0x122c25d41d782ea 0x149e24785268977 0x95a12cc17704b1) (w 0x1234278425782ee 0xf0618983c089e3 0x65a0e9c17503a5 0xc3c195419782e6))) (q (q (w 0xca618783288657 0x11e223dc17908f5 0x5e423e447982f2 0x11f6030896882f3) (w 0x247a2dfc1770b7d 0xc441a8491f82ea 0xed618983b486a3 0x122b1c5630009)) (q (w 0x157400245658aca 0x157e2af80048abb 0x5fa002c5610009 0x16640bf45618b2e) (w 0x16662cd817e8b2f 0x5fa2cdc59d02fd 0x17a418b417f8b3e 0x1676334853a862f)))) (q (q (q (w 0x14ea2cfc6650a75 0x198c29d45e98cd6 0x161633b85848a77 0x161a2bdc66d0af5) (w 0x17942be45878c56 0x16262f285888afb 0x16a22d1c66f0b45 0x19bc29d45a98cde)) (q (w 0x179633886308a77 0x165a2aec6710ab9 0x19c418b45978ce2 0x157e333855e862f) (w 0x17aa2ccc6670b31 0x193c00245eb8cce 0x166e327859a800b 0x16022b9c6230ae5))) (q (q (w 0x188c2fa45818c46 0x158e31185628beb 0x16ba2f7c6230bdd 0x175c2e145af8bae) (w 0x15962eb85648b87 0x11e223dc31508f5 0xc540bc4479862a 0x11ee244847a82f3)) (q (w 0x5e223cc48908f1 0x124424241798912 0x175e07189ce890b 0x1542311c29d1101) (w 0xc22315c2cf0ba2 0xb2c267463185d6 0x198e30c812a8c9f 0x25ea332c18f0551)))))) (q (q (q (q (q (w 0xfa428f466787ce 0x36c09c46698a36 0x2a405385648cd7 0xbdc2b3466d825a) (w 0x19c61a783928cdf 0x38c2aa88a50871 0x279a33bc2f308a6 0x24ec4c749698766)) (q (w 0x273e23a851e92f7 0x14724f3c2611191 0x27d612889f38766 0x273e12883b3139d) (w 0xd42421c2511085 0x229421b4351877e 0x138c1aa856e877f 0x27e630c843693ef))) (q (q (w 0xbcc07183bf0aa5 0x27ee2ff838e877f 0x1bb24fec8170611 0x81427c49ff8252) (w 0x135c501c4df1403 0x21a61288868940b 0x281e27885ef0c99 0xd942214a0983f6)) (q (w 0xefe22983be9417 0x175a506c6750aa1 0x114c287850513d6 0xd3c06d84428a1f) (w 0x28161b28a04941f 0x284606f8453086d 0x233a509c7370319 0x18141e04a1582b6)))) (q (q (q (w 0x285e057840e8c0b 0xecc26b834f0869 0xc2250cc83d08fe 0x138c2a74a1b82c2) (w 0x26a64d486a8943b 0x13c250fc3cf0819 0x5844d444f18c96 0x288619884aa9353)) (q (w 0x135a4d4c9a90e51 0x2c42084a2388fe 0x289e1b58442944b 0xf244c44a2981ee) (w 0x28b62b3863e9457 0x28be4a980f708d5 0x154c444c88908e5 0x226644c84729463))) (q (q (w 0xdac18c831b145d 0x254a41ec3c9107a 0x4045134a2f81ee 0x81418c84f8944f) (w 0x11fc51184df0c5e 0x12cc1a184ac9467 0x28de07c82de946b 0x99250ac2eb1429)) (q (w 0x99617182e104fa 0x7ac51cc0f505c1 0x147406d88aa9477 0xb942a94a3d8882) (w 0x290613082a2947f 0x19824fcc9f90251 0x11841924a438ace 0xe0c5004a4588c6))))) (q (q (q (q (w 0x752500c4d709be 0x1a1a523c5990b56 0x4e4354805502be 0x223609f86ed111a) (w 0x99a524c1a10959 0x292e15582a904f6 0x293619884270821 0x293e21384230649)) (q (w 0x2882528c4bd0955 0x10b41924a21897a 0xbb41844a53885e 0x295e176830a94ab) (w 0x155252cc7291026 0x16a40e94a5b89f6 0xa2429645a98ac2 0x297e00980d694bb))) (q (q (w 0x27fa1a8c3b906a1 0x233a1dcc09b0166 0x150c28d49ff85da 0x244648885528a87) (w 0x298613081e105b9 0x298e17282ed0e4e 0x28da41ec83d1455 0xbb4477872704c2)) (q (w 0x179e2f3847a9457 0x147251bc26105bd 0x1462532c52b04be 0x9844ea4a678796) (w 0x29ae23f8a2094d3 0x1aa41c9814b13a5 0x1cdc527842b06ba 0x29b60b3813893a7)))) (q (q (q (w 0x1bb43658a6f80ba 0x29c606d80e901c6 0x1cba539c1c10985 0x14bc39c4a758a62) (w 0x29e619984aa94ef 0xfe40a589ab1119 0x90c2cb85bc911b 0x16f602c83968487)) (q (w 0x26ae45d85f706b1 0x29ee19983670721 0x1c34396884d14ed 0x29d639f8a750e7e) (w 0x287a53bca450885 0xe4250fc31b065a 0x9441524a7d865e 0x8f411f856694ff))) (q (q (w 0x2a0e055812c9503 0x18be535862f1431 0x1c9a50cc26b0b7d 0xb9417688ef1476) (w 0x152a535c7410aa6 0xa8c0dd8a85880e 0x984534851d054a 0xb3c1dc8a7e950f)) (q (w 0x1c9c52c8a7105da 0x178c386872d150e 0xee6394856d0b2a 0xafc1848a631425) (w 0x14841dc82ad0576 0x14dc394872514d6 0x20f4398862f0e72 0x18b42f18a750e82)))))))) (q (q (q (q (q (q (q (w 0x189c33a86251136 0xee639e87331352 0x1ce4317c3691465 0xee441ec72f0a6a) (w 0xee653a870d0e5a 0x35c00981a30551 0x1c944d4c2c10162 0x1aa442687390a6e)) (q (w 0x1c34396888d13a6 0xebc3438473027e 0x20f439e87330772 0xee6386872d14ea) (w 0x20f64c789690869 0x1bb44b4c0b3137d 0x1c9c4cf80db01d2 0xecc1e482610e62))) (q (q (w 0x14dc28c851b0e4a 0x148442687390902 0x138c31386750a9e 0xd3c4e149d38e76) (w 0x1ca241ec83d1427 0x1a1c41e87311456 0x1cbc29c8725075e 0x226c386872d13a6)) (q (w 0x153c29086250cfe 0x189c33a855505ca 0x20f63a0873b09c6 0xbb447788a70e4d) (w 0x15541d786870e52 0x1d0427186270cea 0x1cec386872d107a 0x17bc32f85268e4f)))) (q (q (q (w 0x10ac09f89a88cbf 0x1ce44dd888d0d52 0x20f6386872d109a 0x1bb435480ad1345) (w 0x1aa6394815102c2 0x1cb435485390e49 0x1a1c41e872f0e1a 0xee43938473075e)) (q (w 0xee639e8a750e66 0x263a376c37f12b9 0x18cc23d8a130c8a 0xebc1d386870bde) (w 0x1916280872b0e6a 0x1aa635489dd0d0d 0x19e42ab82f70aa9 0x1ca43a0893b0cfe))) (q (q (w 0x155c1ab898e8aaf 0x22ec31985f708f6 0x191435483a70bde 0x1cd429c83fb0e4a) (w 0x106424c85010e56 0x1cb4426872f082e 0x1cec3a084e30e1a 0x1c34396873d0c5e)) (q (w 0x17de52185268aaf 0x9e613c83db0cbd 0xe4a1c8c3430721 0x191602c862f86d2) (w 0x272a33cc3af0d0e 0x21241ca46a9878a 0xebc34380590726 0x9e42a746878e6e))))) (q (q (q (q (w 0x1aa434342798aaa 0x14d439786790902 0x1cb42ab87390e7a 0xee453a87330e1a) (w 0x155e18c89bc8773 0x4e233cc9e114cd 0xcb44234687805a 0x1cd613e82628e4f)) (q (w 0x132a39bc8510271 0x3dc41b435786ae 0x1cc422e86cb088e 0x1ccc1dc87410896) (w 0xf3a1dcc70d0e5a 0xcbc52846cb87ca 0x1cc60da81a08e1b 0xa8a399c89f05a1))) (q (q (w 0x19d452d473984a2 0x1cf602e813a8e77 0x10da3a0c3a70be1 0xe8c3a4483d81c6) (w 0x223607781389093 0x229e17282e10e85 0x8a2477c44b0eb9 0x8bc11c8725112a)) (q (w 0x26a61d78688912b 0xb94477c8ef119d 0x112c4ff49bb85c2 0x1d0c4ca88ee937b) (w 0x1d62477c74d1376 0xb41b388ef112a 0x79417048ef805e 0x18c4778392932b)))) (q (q (q (w 0x1d241d0875891df 0x9ca4e9c8511377 0x6bc0fb837b07ba 0x22320fbc109020e) (w 0x1b34377827380aa 0x58c0ad81510d12 0x295c45343dd827e 0xebc3ac48a78616)) (q (w 0x1d641d0874e93bb 0xbe422e88ce93c3 0x284e17c86cc93ff 0x1a22515c52f0ea9) (w 0x1d3c02a80631092 0x28ce0f382e29093 0x1d3a521c47f09bd 0xbcc2aa49d393a6))) (q (q (w 0x27064e08a5694a3 0x1d3c52cc9a90eb1 0x298e0f582e294b7 0x142c1d583a70c09) (w 0x263c1ea83fb0112 0x226c33f899d086a 0x2254453844b0bb2 0x23bc3a687590eba)) (q (w 0x1d443a3802f06ce 0x21244e98139027e 0xe4c1a7874f0e8a 0x18bc3ab450b9092) (w 0x1d3c4dd88490a16 0x212603283928a17 0x63244ac3790aa9 0xc22453c2ff05fa)))))) (q (q (q (q (q (w 0x9d42a948ef85ea 0x15824e9c2f50612 0x295a535c2310466 0x8a2538c2ed1106) (w 0x39c2b14a7580be 0x28562268a1494ff 0x2a1e118823302fd 0xb8a544c35d1045)) (q (w 0x2a361708a8b84fa 0x26a2547c7530319 0x1cc2392c72500be 0xf9428c47318442) (w 0x7a401843ef87de 0x2a460f382e09353 0xf2a1f7c47f07dd 0x6941164a9387ca))) (q (q (w 0x22c2df4a959282 0x11cc44e8434952f 0x1dc0df8990913b 0x11fc501499180e6) (w 0x14ac28d4a039446 0x37c0954a9984be 0x2a7619783249537 0x2a7e159842b0d71)) (q (w 0x1b1a550c2e50615 0x17444a74aa382b2 0x1bf2552c2f3120a 0xc2a553c6850caa) (w 0x2aa617588839106 0x81c555c27d0605 0x14641408262955b 0xd0419b4aaf8a3e)))) (q (q (q (w 0x1a5a558c413081e 0xf2428f4ab3874a 0x1464140851e956b 0x7c448e4ab78792) (w 0x2adc131851e9573 0x7941324ab78792 0x2af60cf82a89577 0xbc0d2833312d9)) (q (w 0x19c1158229036e 0xccc0178a9492db 0x68255fc3950726 0x2b0625584b30376) (w 0x2b0e17581570615 0xc9254fca9f0e9d 0xe0c27c4ac5850e 0x172e2e582cc958f))) (q (q (w 0x4e2564c3330965 0xcc41924acb81fa 0x2b3e1998ac0959b 0x60c0db82670549) (w 0x2472568ca4b0346 0x2a920cac1950326 0x138426d4aa588ba 0xd9c4624ad3869e)) (q (w 0x27be11c89ee918b 0x12c241fc83f042d 0x11c10d4ad58666 0x2b66261854a95af) (w 0x104256dc20d09f1 0xb944914add8662 0xf341f3844295bf 0x72449b4ae1938a))))) (q (q (q (q (w 0xb340c78738926f 0x2b8e2dd856d042e 0xe4a1e6c3e70799 0x2340834ae586fe) (w 0xe0426f408d81c2 0xe843bd40e189b2 0x1a12573c7810703 0x1a42574c047009e)) (q (w 0x2ba657486f70086 0x1a42575c3a10f01 0x1ea2576c3af0742 0xe843c54aef9566) (w 0x2bb65768ab295e3 0x1e2a579c2f90db5 0x53c3464af595ce 0x1bf257bc7810de6))) (q (q (w 0x2bee37b8af98742 0x1eea57ec3a10f59 0x27843a44aff8742 0x1f7c1d087fc93c3) (w 0x1bdc06e86d49603 0x3743724b038ec6 0x11ca582c7730e0e 0x2844784b0788ba)) (q (w 0x1d3429c87b89613 0x2bee57d87069617 0x1e92586c3a10ded 0x8e43bd4b0f8742) (w 0x136456d82e09623 0x13c3794adb81c2 0x1fd40c64b138ef6 0x2c5e3b6818c962b)))) (q (q (q (w 0x1c1a58cc0ff05c5 0x941144af995f2 0x2c7607d82e09637 0xb8258fc3a10ec5) (w 0xe9437b4b219636 0x2c96380818c9647 0x632593c3af0f01 0xe8c3464b298f0a)) (q (w 0x2cb651a83349657 0x12b2593cb270d19 0x2cac3bd4b2f88fe 0x2cc614182dc9657) (w 0x2cce0de81b70449 0xb8259ac3e70795 0x2cc259bc1d9127e 0xe8c4984b3184f6))) (q (q (w 0x1b941d786829263 0x112c22686e89673 0x2cf607d87689677 0x1dcc59fc3af0d15) (w 0x2d0e1d086d49683 0x1e9c5a2c3a10fa9 0x2d264a1813c968f 0x2d2e2b3863508f5)) (q (w 0x1a7a5a6c3810f15 0x27ec30d4b4f8742 0xb824fdc435064e 0x11743ec4b5181fe) (w 0x1a8259dcb3b0db2 0x2d564048b53875e 0x3ec09c802705c1 0x2d66014895296af))))))) (q (q (q (q (q (q (w 0x27ca5adc4b50959 0x2acc3f149f38a42 0x2d3c3484ab38f52 0x2d7655989319262) (w 0x1c12480cb3b1201 0x2d42074b5f89c6 0x79402b822896c3 0x2d9607b844296c7)) (q (w 0x6dc59980270455 0xe8c3424b67837a 0x2dae1aa843896d3 0x17040cb817d04ad) (w 0x2c04385630b4e 0x85c10c82cd05a2 0xc1c2ec882b0b92 0x74426645a783a2))) (q (q (w 0x2dbe22586fa96db 0x20a61a383411051 0x12b25b8c36909bd 0x276457d4b73897e) (w 0x2dd62a382a893b3 0x1e925bbc355100d 0x1c1a5bcc6b30836 0xd0c4e84b239646)) (q (w 0x106c35f4b7b881a 0x106c3f24b7d8fc2 0x18443c4b7f8d86 0x2e0e01382249703) (w 0xa8a5c2c3a10e0d 0x19455f426784ce 0x21f60f4887c957f 0x1c225c1cb830455)))) (q (q (q (w 0x2e263818b8793b2 0x6ee0e081bb0455 0x23d25c5c0fb10f1 0xc0cb48f580c2) (w 0x18e431d85a3062e 0xe24581ad0976 0x21dc34281630df9 0x2e36027874890ef)) (q (w 0x29725c7c4071525 0x124c4ef4a5d87e2 0x2bde43b8af693bf 0x197a302c3130c09) (w 0xc444d5465f891e 0x27fe0ad89fe9357 0x287a0cac1730329 0xbcc2874a1f884e))) (q (q (w 0x157c2bb80528a1f 0x1edc1d186a280a7 0x15de1aa86768abf 0xa925c8c4951391) (w 0xcdc2084b9384fa 0x2e5e33a894e972b 0xe4a5ccc4e30999 0x5543684b9b805e)) (q (w 0x2e760158b1a82ab 0x1a5a591cb230d09 0x1844ad4b9f8742 0x2e8628b848292b7) (w 0x12ea5d1c0ad026d 0x9742424a2d945a 0x2e9e12e82a2974b 0x2ea626c80e109f1))))) (q (q (q (q (w 0x1112596cb2d0965 0x10ea5d5c4850a2e 0x257c5964bad86aa 0x2ebe1aa84d092bf) (w 0xa925d8c34b0035 0x6d45204bb38162 0x12440c64bb594d2 0x2ee612d818c976f)) (q (w 0x174a5ddc3e90a59 0xe442614bbd8b36 0x130e1e485188723 0x110a5dfc09f0ac9) (w 0xbfc5dc4bc181f2 0xb6a5e1c2e305c2 0x136a5e2c2fd04b6 0xd044ae4bc7869e))) (q (q (w 0x17c21a0c40f0826 0x96c296495d8736 0x9449f452d84c2 0x3d45e24bc985c6) (w 0x2f265e482dc978b 0x2f2e5d4820909b1 0xa8a5e6c25b0545 0x9c5cd4bcf833e)) (q (w 0xaa40ce8bb897a3 0x27cc2a94bd3854a 0x14dc38149f3886e 0x1c125ebc6ef17ab) (w 0x257a5ecc70913b2 0xafc5db495f805e 0xbc4a94bdb8576 0x1eb40c64bdd8056)))) (q (q (q (w 0x2f8606e86d897bf 0x24f25f1c12b10de 0xd543e5493d83a2 0x3a45f04be58f52) (w 0x2f9e1aa898697c3 0x1ad25f4c5370ffd 0x1b1a5f5c0ab0142 0x1b3a5f6c0e301d2)) (q (w 0x28c3b24bef81be 0x1d2a5f8c6ad0de2 0x2fae5f586ab0146 0x2fce10c886310dd) (w 0x6325fac7dd0319 0xd3c2674bf78fd6 0x26041a0844097f3 0xd1c4074bfb8792))) (q (q (w 0xd9c5bd43478686 0x1bb4333880f0946 0x26044a98347064a 0x85a1a3c3c90882) (w 0x2e841714b7b9572 0x271408081eb09be 0x2ff62a089a69743 0xc2a5ffc1c9042d)) (q (w 0x5241844c018472 0x13bc2a84c038566 0x146c31a85210ace 0xb32602c47502f2) (w 0xe1c27c41d583aa 0x12740d684ba870f 0x302602787a8980f 0x1982605c04f11f1)))))) (q (q (q (q (q (w 0x9bc12b85270b86 0x14cc29c87c684af 0x2534409878a8b87 0x204e2718b6c8cc3) (w 0x1dc03981bf0491 0xb0c1628bde837f 0x303e130851c981b 0x1da608c7330871)) (q (w 0x1a4a609c20f0412 0xebc60ac7a51386 0xd3c3e287bb0742 0x1e942ab8a04982f) (w 0x281629b874a8aaf 0x155e3e283a10aad 0x2b460cc0550275 0x307622a85ee9837))) (q (q (w 0x19ba60fc3650f71 0x2f2c590466f85ea 0xb94176876503ce 0x1b5c02d888c9843) (w 0x58c0ad86f90d26 0x1a4a611c13f02a2 0x5440b186f91836 0x8345904c1b827e)) (q (w 0x79c26c8ba91796 0x309e27089c8984b 0x7245fc4c2989fe 0x17c114839317f3) (w 0x30b61d087a51857 0x4fc0a88b570df1 0x30be183830d05ca 0x1d922b4c4ff0ad2)))) (q (q (q (w 0x25ca617c87b185e 0x19e2618c6d701e2 0x1ee42f7844b07a6 0x18cc1d385570756) (w 0xbb429787c702f2 0x126423a87bd0f26 0x1f143e4877d0f76 0xf4e2ed86750f86)) (q (w 0x14dc1d989850e95 0x155c3dc844b086a 0xf4c3b288fb182e 0x126423a85d91136) (w 0xf4e3e187c90f76 0x58435a8c1b1409 0x307a2abc7c914ae 0xbc5d04679933a))) (q (q (w 0x305e53481811752 0x261460b85290795 0x14dc47d874b134e 0xab42ab8765184a) (w 0x126423a83d3185e 0x1f0c3e4877d0f76 0x19cc27d85508aaf 0x9ac13a81d50b92)) (q (w 0x5e431a85af1502 0x1d941e983090a5e 0x1cbc6108c251846 0x1f0c2ab8239047a) (w 0x1eec23a87170f7a 0x5e63e287c90efa 0xbb452b846f129d 0x22e21e9c6730bb2))))) (q (q (q (q (w 0x11be6158245048e 0x13ee0b08c1b0d69 0x295c17289e70ec9 0x196c2f184fb0616) (w 0x14dc24d874b09fe 0x1f24271877d0f76 0x5e423b87c70f8a 0x115413a865e89f7)) (q (w 0x253c2a8830908b2 0x11542f8455789c6 0x19fc6164c1788b2 0x307e27185d91837) (w 0x1e94339867f1855 0x1e4c1d583a10aae 0x1a4c60f8c2309c6 0x8bc11c872f0482))) (q (q (w 0x1d940f28b208aaf 0x1cbc2ab82e505da 0x11dc27d822f0472 0x1f243be87bb02f2) (w 0x7245d441798f8a 0x7560ea82cd03da 0x307223bc1d7042d 0x309c2a844fb88b2)) (q (w 0x223e077888e983b 0x30ae45c81dd09b1 0x30142a881a709c2 0x146c12985210a56) (w 0x94428687c70b3e 0x1c5c3de87c503aa 0x16bc2f287c308ea 0x17240bc84790c6a)))) (q (q (q (w 0x1cbc2ed86750bb2 0x140c49582cc83ab 0x17642e484750a1a 0x2ea2129c5db0cea) (w 0xb3413181c9030e 0x1362495c51b04a2 0x12b4270818f17fe 0x24ac290853d0aa2)) (q (w 0x94c3e3859f051a 0x20ac2e4867503aa 0x1f0423a85d90bb6 0x5e423c85e50f86) (w 0x172c10b42538eca 0xa442b381cb0b97 0x223c14782af0562 0x1ad439786f90dae))) (q (q (w 0x584611815102b6 0x94c6178a57027e 0x1c5c3de876505da 0x1eec0bc84790c6a) (w 0x63c5b988b884a7 0x13bc26c847703c2 0x1f0c3e0847509c2 0x5e423c86350b5e)) (q (w 0x13ea602c7c50592 0x30c43494c2d8756 0x5440b1815b0df2 0x28ec36b4c31827e) (w 0x30d617282f91867 0x30e66188c378616 0x11dc15d825b1399 0x1d2c2a884ef180a))))))))) (q (q (q (q (q (q (q (q (w 0x18d42d785330a06 0x1f14164817908f2 0x11d43e18c250e5e 0x3014616855489df) (w 0x1cbc27787c71532 0x1ef43c987c5184a 0x11e431987c308ea 0x151c5e644ef82f2)) (q (w 0x15a4256874b180a 0x6ac0d6818f0322 0xbdc397856708ee 0x13bc3e28c2505ea) (w 0x17642ed882b0cea 0x1eec12982c91872 0x1f0423a87170f7a 0x11e431a85af0f86))) (q (q (w 0x8e4397419182f2 0x1f12129c7c5184a 0x64417681d50472 0x99e280826683ab) (w 0xabc3a5859f033e 0x9a46118309055a 0x1f1411c8a810e5e 0x1f0438b87bd0f76)) (q (w 0x13be0cf8b8288ef 0x1ad437c888f0dad 0xbb40ea84768ad3 0x17940c882530eca) (w 0x11d43e184790c6a 0x6cc516419182f2 0x1ef461784ff0756 0x65a0eac4e30e2e)))) (q (q (q (w 0x94e10b82190016 0x115428183ab0bcd 0x19d44a7855108b2 0x308c23bc30b0bb6) (w 0x138c0bc87bd0f26 0x8bc60f44798322 0x140c13a8b4a8b3f 0x154460d86728bcb)) (q (w 0x1a4c2cf83090bca 0x8bc11e8241047e 0x1ef43dd8c2308f2 0x1f1427181790e2e) (w 0x1d94176859f8322 0x21c2b285e88bcf 0xb44005850d052a 0x17244398217059a))) (q (q (w 0x1e4c3dd83d31056 0x8e417681790e2e 0x179c397819103a2 0x170a286c7c50eca) (w 0x1884237874b1532 0xebc25a87a50d26 0x19fc47f84ff0742 0x1f0423a85d90bbe)) (q (w 0x11be3dd84e302f2 0x1f1c15889a70e95 0x1ef429085030bca 0x17960bc84750e2e) (w 0x3e42218bf905c1 0x153c223844b0f72 0x194c33f86750bca 0x179661781d50ca2))))) (q (q (q (q (w 0xbe417b86d708de 0x1eec23c82e505ea 0x6443e284e302f2 0x151c151446f8a1a) (w 0x2694310819f1772 0x18d423d85330e96 0xbd45908a8103b2 0x11bc117859f05ca)) (q (w 0x11d438b87bf0f7a 0x14343e281790f82 0x11de271847688df 0x6b410b81c91471) (w 0x23fc27f83ab145a 0x1ef42ec85df1056 0x179427181790e2e 0xbd417c82f70dae))) (q (q (w 0x1eec618847705ca 0x138c0bc87bd0f26 0x1cbc11c850d0322 0x2dc20bcc7c508de) (w 0x146c12882cd0392 0x56c0b085688323 0x1f22237c13f02a2 0x12d4614417982f2)) (q (w 0x5e43be4477895a 0x11de0cf847682f3 0x14ac15181991171 0xb34128851b0a82) (w 0x64223cc1c903ba 0xe842a887a50a42 0x23ec23c84d909c2 0x19d447f84770f82)))) (q (q (q (w 0x17642ed85df0b92 0x309461087650616 0x6463dd8c230f92 0x19fc03289330999) (w 0x12d427f8651165a 0x249223bc621033e 0x112c22c84550742 0x263c23cc94f0756)) (q (w 0xf4c2ed867f0cea 0x2f22286c2ed14ae 0x66445c856983ca 0x2a641308bfd0546) (w 0x1f04286876511f6 0x6443e184e308ee 0x1e4c3dd87c91846 0x6463be81790f7a))) (q (q (w 0x12b4270819b1855 0x148429e852b0aa2 0x14dc2e187c11256 0x17642ed85c90cea) (w 0x309461087650616 0x1eec61187c90e96 0x1ef43c9850c88ef 0x14363e487bb02f2)) (q (w 0xc2c2ed867508f1 0xb8407a86d688f3 0x167e23c82e505f2 0x1e4c4c784cd0392) (w 0x308c2f2c1790f7a 0x28b22f3c76509c6 0x13fc15882af05ee 0x1944617830b0756)))))) (q (q (q (q (q (w 0x179c324867f0bc6 0x308c38b87bd0932 0x14dc3e042b189c6 0x11dc3e1850d0562) (w 0x1d2c3dd87c91846 0x18120c8c77d0322 0x154c1ec85050112 0x1ee4225899d086a)) (q (w 0xeac1d087a506ca 0x176444d834f0f7a 0x1f02158c5db0cea 0x63c25a849d095a) (w 0x2241ea891a88ef 0x11cc3dc899d086a 0xac43d2854d06ca 0x86400583ab0742))) (q (q (w 0x20ac44d8629042e 0x1ef43c985d90bc2 0x13640e484ed0e2e 0x13b627084d7069e) (w 0x94c0c78a4111f5 0x179e146882b042e 0x153c1ec85050cbd 0xac4225843505ea)) (q (w 0x24b426f87b9069e 0x86c3d281c90082 0x11dc1d383a1042e 0x19d447f84ff0756) (w 0x176c2ef882b1136 0x1ee22f4c7930bb2 0xd3c06d80f9133a 0x1ad63dd84df15b6)))) (q (q (q (w 0x6ac2b085a30bcd 0x226c35a81c9042e 0xab438b87bd1056 0x153c1ed84728bcf) (w 0xe9c0bf84fb0bde 0x19cc1d584ff0366 0x1b5c2f386250ca2 0xbd417c82f70eca)) (q (w 0x17a4617830b14ae 0x1e4c3dd846f184e 0xa3439787170f7a 0x17a60168ada8bcf) (w 0x179e0c885e70ef9 0xb342768c310ec9 0x85c1488295185e 0x1eec27084d90392))) (q (q (w 0x2ea2276c5c91056 0x12b40c0818f17fe 0x24ac3b246b59492 0x196c2f1830b1862) (w 0x1ad425a853d09fe 0x1cbc41585c909da 0x14dc3e085c30f76 0xcc08c44ed8e96)) (q (w 0x98c13e827f01de 0x1b5c60e85210a36 0x5440ad86930df2 0xc2c09f8c3102c6) (w 0x170c27685d90ce6 0x1d92276c7bb0e96 0xb9417682f91866 0x282a276c7c309da))))) (q (q (q (q (w 0x179c27646b581f2 0x13b60c8877d0f86 0x14343b284e30bc9 0x179614687bb08de) (w 0x85c47d81c910b9 0xbd417b8477145a 0x13fc1d581b305ca 0x16ec3288c2f0616)) (q (w 0x1794324867f0bc6 0x1eec237850d0eca 0xa3427187170f7a 0x13b40c8872f0efa) (w 0x167e618859e88ef 0x204c26687650392 0x5e43de8793131e 0xbdc18545e589c6))) (q (q (w 0x1d941578c3103aa 0x178c32883d3185e 0x1eec2f286490cfe 0x13b423b874b0a6e) (w 0x6460c8872f0efa 0x1584129c5a304a5 0x6460c887c888ef 0xe4a276c09b0251)) (q (w 0x1a4c02f88e509aa 0x1ad436b45e5875e 0x111c225845d0f72 0xe5402f86928bcf) (w 0x2bfc3d246b5875e 0xe842f287a4911f 0x1cbc3e184830f76 0x1e9441186928bcb)))) (q (q (q (w 0xe9c1d083af0562 0x308c1768a571047 0xc2a45cc7c30f76 0x79c42e82e51046) (w 0x1eec61188b90eca 0x179639787c30bca 0x14dc2e1847f0f81 0xebc1588c149047)) (q (w 0xbb452b83a70742 0x1f0c41187bb08de 0x72402089229173 0xe9c15884db0726) (w 0x24963dd83a10f4a 0x24ae26d89370725 0x135417080db0cf1 0xb9449584d5869e))) (q (q (w 0x11bc44d882b124a 0x1eec1d087a51046 0x104001821a8cf3 0x13fc2a783930a46) (w 0x23fc33c84e109a6 0x20ac2ed85df0cea 0xeac1d388fb1046 0x1eec1d087a50bce)) (q (w 0x22e43b28c370f8e 0x1d2c2f287bb08de 0x2322269c7c31046 0x19e6130830b05ca) (w 0x24ac15882e509a9 0x179c239827909c2 0xe9c1d583a10f4a 0x176c2f086750c52))))))) (q (q (q (q (q (q (w 0x11bc45c87650cf2 0x179426985010f76 0x226c41587bd0f26 0x1f243e188230e96) (w 0x270a158c1910efa 0x308c3dd44d386ce 0x5e4409872f0a1a 0x1eea26ac7650f92)) (q (w 0x138c26681c90b3e 0x5e43de8793131e 0x19fc15884d50f92 0x30d43b242b18efa) (w 0x1f242378a570616 0x1df43e188230f76 0x11be15885d90322 0xc2c17a82f703a9))) (q (q (w 0x1f241e987651862 0x126432885d90f76 0xac423784c50902 0x2c3a0c8c77d0322) (w 0x1d940f3822900be 0xac602d813883ab 0x24bc1e9c1e90451 0x12cc02f833488df)) (q (w 0x11ba26ac22b146a 0x8e439787c3045e 0x208c277874a88df 0x1cbc3e1822f08de) (w 0x11be3be81910472 0xdac02b80331351 0x11743dc86d701ee 0x1cec2ed450d8896)))) (q (q (q (w 0x1554270887c8b3f 0x1ad419384a08bcb 0x18dc1d087a509fa 0x63c28685e50ce6) (w 0xbb423787c11706 0x904349822f02f2 0x1cbc3dd87c90f86 0x7543be81910472)) (q (w 0x8e4397822f0f76 0x1df40c882410d26 0x2a043a041d58f86 0x13f6299855688df) (w 0xd3c0e48b1b0885 0x112c4c784cd0f72 0x17642cf867f088e 0x308c27182ed0612))) (q (q (w 0x8bc0bc87bb0f92 0x1df40c882390e5e 0x13f43a5417983aa 0x13540cf87bb0f92) (w 0x1a4c11c872f045e 0x64418281d50482 0x15c45844d58efa 0x1eec2ab87c889fb)) (q (w 0xc1426a87c10a5e 0x7543be819102f2 0x1f24176855682f3 0x14043be81910f76) (w 0x7542628179090a 0x5e45b1876482f3 0x8e4120872f0d26 0x5e63be8191045e))))) (q (q (q (q (w 0xe520c8c0650451 0xdac5d041d580b2 0x143650685da89ab 0x1ce22abc0ef14dd) (w 0x13422cfc19f055a 0x172433f82d1141e 0x5e60bc87c48bcb 0x13c22f3c19b16e5)) (q (w 0x36c46a44f18b32 0x147c33483ca8cf3 0x155426484388cd3 0x19d446d89f28d27) (w 0x89e0e482268d6b 0x1f4004833d1235 0x11cc2a9837b07c6 0x424083812b0252))) (q (q (w 0x161c2b586290ce6 0x117416785cf0b92 0x20f203ec2f301ba 0xa3c167437b889a) (w 0xa54166472f8612 0xd9440d4295842e 0x20ac2e4829486cb 0xa3c14885ca852b)) (q (w 0xbb414a85d910f6 0x3960728558852b 0x12ea2e5c0490ac5 0x7d40fd84ff067e) (w 0x1cee5f586f88e73 0x1ad23a0c8630431 0x2cb23a5c44b01d2 0x22ac3a547bb88fe)))) (q (q (q (w 0xd544f2474b81d2 0xc5c30984208f7b 0x7fc10484da862f 0x138c23c84ce8c27) (w 0xc2c2ec867f03a2 0xb3223cc2ed0472 0x21c50c481383a2 0xb3a043c2d1059a)) (q (w 0x20542e4882110d2 0x206e074830b0bb2 0xa8a411c16b023d 0x21ba434c27d0506) (w 0x9ac54b487b809e 0x22e61aa89449163 0x2a3a492c49b09fd 0x28e2495c2fd05fe))) (q (q (w 0x3d45e1492d83ca 0x24de1d7880a9267 0xb7c17182010605 0x26a61d3865e928b) (w 0xabc54388950bdd 0x840138074912b 0x4b4431821c939b 0x11cc1ff882e93e7)) (q (w 0xff44fc482f933e 0xbea417c82f07f6 0x8409049f9977a 0x283622585529417) (w 0x2022507c043110d 0xbe436a4a358742 0x2bfe1d08802952f 0x8dc5074b0f8f62)))))) (q (q (q (q (q (w 0x2d2e1d786e4941f 0x1a8200cc34b0031 0x25fa1a5c7b50746 0x12fc258497f81be) (w 0x2dce0248a7e96e3 0x1d525d0c3f10a59 0x8a25dec5390a6a 0x2f360ec8bc9848a)) (q (w 0x202c5fcc3a10f6d 0x2e365c686ee97ff 0xfe45f580a50d4d 0x301615b817e814b) (w 0x8aa60ac04f0259 0x25fa60dc2470332 0x23cc3fa497f889a 0x307e1d3891a983b))) (q (q (w 0x308611b80471245 0x2c4a611c36b09b5 0x2dbc3854c278472 0x30a6223812096df) (w 0x30ae37282f91015 0x30b637280df0fa9 0x116e22d84570be1 0x20ba617c5951535)) (q (w 0x14c4373482f81d2 0x1e9c07186d49863 0x63c15682a89867 0x30de10d830d186b) (w 0x173c185821505a1 0x67452042158bc2 0x154c1bc8a089873 0x23fc27f4a098a9e)))) (q (q (q (w 0x30f61d388ba9877 0x30fe3eb844d0dcd 0x3106019805900e5 0x30aa621c01300e5) (w 0x1ea622c30910be 0x9c0394c478382 0x312e07487429893 0x46a626c02d0711)) (q (w 0x20ba627c461012a 0xa4c6054c518896 0xa642d84c538522 0xaf452f45b18bb2) (w 0x22842ec872e94bf 0x305a397c58d102a 0x6dc2564c55873a 0x3136626811e98af))) (q (q (w 0x31660ad81630d05 0x2e2262dc3a10ee5 0x10da5c4c5370a66 0x1eca1a8c43906a2) (w 0x2f7a62ec7b109c6 0x1f2262fc6d505fa 0x28143e048b39166 0x316c3b14a05977a)) (q (w 0x1f0429887fe977b 0x30c436b47c191f6 0x318607781329863 0x318e216809501a9) (w 0x20e2632c15b0da9 0x20e638f87ef0f3e 0x68a633c015135d 0x112c3e94c698372))))) (q (q (q (q (w 0xe843da4c6b900e 0x31be0a386d098db 0x1e2a4edc1d113b5 0x11341de4aeb95d6) (w 0x31c60ff818c877b 0x1d6a515c5331455 0x4aa5f4ca2b17d2 0x30bc30f4c7381ba)) (q (w 0x1a0a1dec3bd028e 0x200a0a7c147029e 0x71a617c77303a2 0x2a8c3424c75819a) (w 0x13c378414f829e 0x14bc3fd4aa38ec6 0x2e265c486ee98ef 0x1b6a447c88f0f89))) (q (q (w 0x19cc4a74c798286 0x1b040b0878a98f7 0x5440a586ae98fb 0x5440b086a68297) (w 0x1aac29b86bc98ff 0x32063f8818c8d7b 0x288a34cc6990319 0x1eda641ca43040a)) (q (w 0x1b92642c6d508ba 0x1f22643c80b08ba 0x302644c6c50836 0x14d43e84c8b8022) (w 0x14d440047b98f72 0x2a4c4f14c8d8f92 0x324662e87b6991f 0x1552649c4ff0742)))) (q (q (q (w 0x25a64ac7b718ba 0xfce08c811f07e6 0x110c22285171401 0x325e1bf80309403) (w 0x1f6264cc4a90825 0x75264dc77701d2 0xd242084c9d8666 0x11ca1a4c01b0386)) (q (w 0x3a43454c9f9202 0x4b409480430d2a 0x328631789308d2b 0xe22651c0f7087d) (w 0x7444034ca589ee 0x14bc3fe4ca78eee 0x1ed2655c8091953 0x1042656c7af0a5e))) (q (q (w 0x31dc4024caf8666 0x32ce29788009963 0x1d265ac1eb09bd 0x14bc34d4cb7803e) (w 0x2d566558b55075e 0x25e265cc3af0d45 0xe843d74cbb8812 0x32fe1d087b0997b)) (q (w 0x33064cc88210db1 0x111243fc87f0431 0x1be2493c443124e 0x14d43e14cc38a62) (w 0x18c1c94cc58ff6 0x106c3e24cc786ce 0x253c3ea4cc98d82 0x2df65be87c29997)))))))) (q (q (q (q (q (q (q (w 0x1f1245bc0ef116d 0x1b5a666c7fd0a6a 0x1d92667c6e10a6a 0x1b5a3b2c6ad0836) (w 0x4da36bc6a50836 0x18c3174cd181de 0x175c44f883c99a7 0x2b2e02a8aca8baf)) (q (w 0x1a1a609cc1309ed 0x14c40bc468780aa 0x154059813a99ab 0x3366012813a99af) (w 0x237266dc0ad026e 0x23cc5fd4cdd80c6 0x2ec2479c3c901fa 0x83c1c34bb1838a))) (q (q (w 0xe1e1098660841f 0x13f21a3c493068d 0xa3405244fd848a 0x9ce0b38272814b) (w 0x28b2330c2831725 0x5d42d44a2d8916 0x281e2468a068b53 0x283a278c48d09e1)) (q (w 0x51c03e4a0f829a 0x5ee0bd873880fb 0x25fa39cc47f0a31 0x4c45c5497f828e) (w 0x816102818c8263 0x2a6a5c9c4e30fc1 0x1f6437480430286 0x2ea20a1c70b0d46)))) (q (q (q (w 0x31e437e4cdf841a 0x18ba0a7c14f0d2e 0xebc3f04c7980ca 0x27d441e4ce18d3a) (w 0x20f62e4889b059e 0x27d617980dd059d 0x16fc2d28001032d 0x2db2000c1770b2e)) (q (w 0x6a40008489091a 0xb4410e81f504da 0x16dc0e8887313b6 0x16342c888a1128e) (w 0x3d416d400181d2 0x6a643a870482ef 0x8a2136c1d90319 0x2e0a16dc393005e))) (q (q (w 0x2c6c5ac44898332 0xf4a43acbdd0452 0x31fc37943d380ae 0xcc0b64b598296) (w 0x1a32671c07900ea 0x43c03a415f82be 0x309c10e407980f2 0x25544ba4c27842e)) (q (w 0x18409d495584c2 0x208e019882299cb 0x29da673c05b1341 0xa841164ce981ee) (w 0x231602c88c499d7 0x2b7a676c0550279 0x2b7e17182df0392 0x1aba41fc83f0615))))) (q (q (q (q (w 0x31bc379415f82be 0x3bc05686a498df 0x10dc1ec89aa99df 0x5ac08c4cf18872) (w 0x56c0a886c699e7 0x54437b4c6f98de 0x5443814cf58ef6 0x540394cf78f0e)) (q (w 0x33ee13f812099f3 0x2e8a338c671130d 0xf945ca498782ca 0xf9655883cf0636) (w 0x2f2e4978bcb0451 0x33f60328bd10459 0x1b425e5c1e91795 0xf9267fc78f08ba))) (q (q (w 0x8bc58d4d0190a2 0x58c0b086809a07 0x34160b08cee8d03 0x1192683c0f518dd) (w 0x5643464d098cce 0x1e120accc590da2 0x1d2a380c70102a2 0xb3a3c2c8a105da)) (q (w 0x17842e783091086 0x316612888129087 0x482685c1e505c5 0x4045704d0d812e) (w 0x20de07e883695c3 0x22a642f82391151 0x232a687c23909fd 0x232e5c5826101f6)))) (q (q (q (w 0x1bdc36a89f50ec5 0x344e1b38ae09a23 0x85a052c0a50e75 0x2bc67344c7898e) (w 0x339e1e389888e77 0x203a5cbcb970bb5 0x79454a4acd959a 0x345e06d82ce9a2b)) (q (w 0x1f6268cc8e50771 0x346e40387b716d6 0x1f4a68ec37f06d9 0x346c21b8ccb9996) (w 0x166a68dc67511b6 0x7bc2478607035e 0xf641e08a5713a6 0x15da303c3090aa6))) (q (q (w 0x1e243bd878f09c6 0x15de3c586d10efe 0x186468fc0e9086d 0x14dc3c34d219042) (w 0x2e52692c7451a47 0x157c3f34b958166 0x33d667a87a88abf 0x349e3f081510f11)) (q (w 0x1aca694c1510efd 0xebc15986910e76 0x19f41dc85e30612 0x1d241768c9508f2) (w 0x1e443d887b30ef6 0x1a42695c7a90f56 0x34b63d4877b02c6 0x16fa697c27316b9)))))) (q (q (q (q (q (w 0x9ac1498d318106 0x208416781af047a 0x16542b68a570612 0xbb464a867d0bc6) (w 0x1ecc3d3877b01d2 0x253a699c6f70f56 0x1bf417689e5114a 0x1f8c3e587e117ca)) (q (w 0x187442149e58f02 0x2e1269bc09b1a6b 0x1bea69ccaf102a2 0x349c3824d299a52) (w 0x34ee1d0880a9a4f 0x1bca69ec2731261 0x50636886af0282 0x304269fc1490d49))) (q (q (w 0xd546a0c0e305e6 0x1af40b08d249a87 0x11cc1398d2c9a8b 0xbb464a867b0c52) (w 0x2bc2696c7b70ef6 0x13ac2fb4d47937a 0x6bc38f87ef07b2 0x29544a78a0d0aaa)) (q (w 0x193a1ecc2ed13a6 0xf643c5894f09c6 0x2dac1aa84351a8e 0x19fc44d862d0bc6) (w 0x11cc31386750c4a 0x1dfc1768cca87b3 0x351e1d08c7c8c9f 0x34ce3db8cf51a65)))) (q (q (q (w 0xbb416880850c0d 0x1e2407488211a3e 0x19d41ec87050e3a 0x178c2ca856d1136) (w 0x11cc31686250c4e 0x1c1a303cb451a72 0x1da238ec7d50f7a 0x28440c47bd8742)) (q (w 0x12445c84c039806 0x22ae45586b49723 0x34e618c831b08c9 0x10d26a4c0af19a1) (w 0x74440984d1139e 0x19fc44d85c906aa 0x1ae40ae8696939f 0x4fc6a4815d8d02))) (q (q (w 0x5940778ba28d03 0x352630c8b6a82cb 0x3422694cd290f95 0x207640e847f0706) (w 0x17642ed85c91155 0x176440a887a9157 0x352e02783b89a13 0x1cce07487331a3d)) (q (w 0x32526a6c5370e99 0x1f826a7c77b05da 0xe843e54d5195fe 0x35561768af49aa7) (w 0x2baa6abcb270f15 0x273c3394d5985da 0x107c3594d5b929e 0xf541a98a170c0a))))) (q (q (q (q (w 0x10dc21c808b0766 0x1eac28083f9059e 0x4fc44886b2942f 0x357652a8a1b1123) (w 0x142c69582b31121 0x1ea41fc8d5d1702 0x353c33e85e30ef6 0xee423884789123)) (q (w 0x226c50b80db1122 0x34b433e86730ada 0x1ecc3d8877b1a9e 0x11c63d487ab0f22) (w 0xf641ed839d0cbd 0x2236030888c9123 0x1f8c3cf8891027e 0x154c4a7826f09d2))) (q (q (w 0x19cc1dc82cf0aaa 0x187c44d81d10ada 0x14041aa8b6b1822 0xe7430248919aa2) (w 0x176444d8435142f 0x274c0d785f69a57 0xf6c6958a5514ae 0x13a4275835507b2)) (q (w 0x285a274c5550aa6 0x226c21a83d50732 0xd541ec84e90ce6 0x4fc4458c7c89d3) (w 0x1f8c38f87ef09d2 0x11d4557488b87f2 0x19fc207898f0166 0x253c4fb86730766)))) (q (q (q (w 0xb2428083551116 0x1a740308a6c9117 0x285e11c82410772 0x36c075888b1aa1) (w 0x35542388aeb1122 0x15b404182ce88e3 0x187c2c6882109d2 0x1c74074878502a2)) (q (w 0x140438f87ef0e0e 0x2bfc1fc83a10f16 0x11c44f28d3309d3 0x111c233881d1aaa) (w 0x14dc3a444718a02 0x14dc3ab488b8f5e 0x252c52b47fb8ff6 0x142c29b8b009123))) (q (q (w 0x11c469c8b951116 0x354089807694db 0x2fc34886b302d6 0xab411780410136) (w 0x21c44108473075e 0x16343138a5514ae 0xbb407487851156 0x1ecc3bd86f719ea)) (q (w 0x2792089c4470f52 0xb045d944e989d2 0x7243998af895d7 0x11941c1837f09b6) (w 0x13a44e883b307ce 0x44c69c8471088e 0x2daa238c46714da 0x11c2274c94f114a))))))) (q (q (q (q (q (q (w 0x119c53681131ab2 0x11c6450874a8227 0x2d7c383474b8b1a 0x20ee41d87fc914b) (w 0x1e9a536c5370d11 0x44c580c7d51aa6 0x2d7e1d087a68227 0x1edc40583a10fcd)) (q (w 0x34fa089c1131767 0x181c4f24d2b828a 0x353c0b088888c0f 0x22263d4877b0d66) (w 0x1f824f2cb930fc5 0x31f25c9c7e31ab6 0x14041ec89cf18f6 0x35545c9cb9315fe))) (q (q (w 0x2d165a287ca98f7 0x13a40b3805b0cd5 0x19ae3f18ab30fc2 0x19ac57f8d4707b1) (w 0x2d146aa8c7b0772 0x207421588890c0e 0x1054280844707f2 0x26ca63dc11308ce)) (q (w 0x1e1637b8cf50f0a 0x94421a889f1025 0x148428c851b0766 0xd544e786730aa6) (w 0x26ce3c087e105da 0x26cc176866b0771 0x335c6a2466b8f02 0x285a4d9c13f02ba)))) (q (q (q (w 0x200c117895b0216 0xee44d983d9119e 0x140422382ed1726 0x19ac578842b082a) (w 0x31ec240888908ce 0x111c08984150856 0x10542238889168a 0x1dea085c1130856)) (q (w 0x181c3d487a70f0a 0x140422383f90216 0x1372085c113082a 0x2ac415281c90a2e) (w 0x7e43a480870166 0x155415682b3056e 0x178c2b686751436 0x11cc467862d0c4e))) (q (q (w 0x1dec35982ed02c2 0xf6628087a90f56 0x2ac446c851710d5 0x2cc06d813d0082) (w 0x14dc52b874f1156 0x181e17687df0472 0x1a5a335c1e909b5 0x36c610813d00aa)) (q (w 0x1d3c45581c90166 0x181c29b8a5709ba 0x1f7c33583b90472 0x335c3a744dd85da) (w 0x137409f815d0a6e 0xf643c087df0fc6 0x137622384150856 0xb36166828f010d))))) (q (q (q (q (w 0x7e416681c909b5 0x19d452a8555035e 0x189c24785e30ada 0x11cc4678a310c5a) (w 0x111c6a3860785da 0x1374578842b082a 0x105421583d90a02 0xdfc63d810b088e)) (q (w 0x44c1f684650706 0xee411c87d487b3 0x58417688cf0cd6 0xf6435b877f0f96) (w 0xdfc1c18415088e 0x44c21583ed08ca 0x21f41dc43d98216 0x295c11787e30472))) (q (q (w 0xbb407481491156 0x1f2c3c086fd0d72 0xfb42328383088e 0xe0c30344dd8856) (w 0x181e223841506fe 0x347c04d83b31561 0x181c3bf86f31042 0x18b431285951136)) (q (w 0xf6426e8b5908e6 0x111c63d842b0216 0xfb423284150a02 0x138c45c410b8226) (w 0xf661d0883a8227 0x263a26ec71d1005 0x21ec37e460786aa 0x35343e8466b8f96)))) (q (q (q (w 0x42e0858bb28e3b 0x1a423c2c5370eb9 0x21ae3bd86f7029a 0x304243dc2eb1085) (w 0x1b5243ec0e305d6 0x1bf2444c7a706f6 0x31bc3c086db028a 0x22e611c83069157)) (q (w 0x57e0ae815f0f01 0x222a4adc5370e9d 0x31943bd49b38742 0x2196432878a939f) (w 0x1b1a41ec0e31079 0x50469586a702a6 0x285e54b87b68283 0x2a5e36082b30eb1))) (q (q (w 0x153a5a2c8971801 0x97c1364b9398ba 0x2ece07888bc84db 0x9b6170826d05bd) (w 0x27ea608cd490255 0x27ee20784110766 0x1f7a632c3990c09 0x2cc2a1495b92b6)) (q (w 0x28da5cacb9504c2 0x226c06d8673147e 0xd5402784351822 0x1f9c3d487e10dfa) (w 0x150e5c78542947f 0x1dca608c0f11215 0x24b2637c7630f7a 0x16a25d9cbb30222)))))) (q (q (q (q (q (w 0xc2c26682af047a 0x69c2f1867f0612 0x32545db867d0ce6 0x299449682e505fe) (w 0x1ec43d584750426 0xabe3d987b718ba 0xb8c33981c90c81 0x24b4172810d192a)) (q (w 0x1d2467a82af0a2e 0x1edc3bd87b118ba 0x111c6378bb308ea 0x181c489894e855f) (w 0x16a63f387e10fc6 0xe8c34f824716c5 0xd5457f46418742 0xb1400980d89227))) (q (q (w 0x2edc32085a895ff 0x299449682e505fe 0x342a320c475088e 0x145c4968bb3821a) (w 0x31ec32082ae98f7 0x150452042af98de 0x31ec1578c0f033e 0x317426642af98de)) (q (w 0x2dc2320c7b70f62 0x179c0c64b718336 0xc8449682ff181f 0xabc3338a9908ca) (w 0xabe233810b18de 0x1acc2f1816113dd 0x152c32082c50c92 0x232417085130392)))) (q (q (q (w 0x2edc3d9847501ea 0x34ae0ef8a3898f7 0x1ea43bd874918f6 0xee420684a314ca) (w 0x2e7c34f4c7b93ce 0x17644158219008e 0x4fc1c38963061a 0xb145b083f304e6)) (q (w 0x84289854b055a 0x29945db80f51192 0x28e40ef81c90772 0x10342518c7b13ce) (w 0x42c23382af18de 0x58444c89ee808f 0x1dec3d987490d66 0x243442f48998f52))) (q (q (w 0x1e043f18a9f0c0e 0x1afa51cc7e70fc2 0x1e243ab880313de 0x18942f1867f175e) (w 0x4fc51c84730c5a 0x3d417083f30392 0xe3a35fc41508ea 0x1afc44c49139226)) (q (w 0x299422389e70772 0x293c1c2842b082a 0xabc63780470922 0xb7a023c10b08ce) (w 0x19d413c46bf81ea 0x33d44f7841f0bb6 0x1ecc3a486b31132 0x1e443db877b18ba))))) (q (q (q (q (w 0x1f9a51cc7a90f56 0x145c35f49e593ca 0x42c2338c6f008e 0x30041398cf4808f) (w 0x325433e85e31262 0x1ea43bd87b30e5a 0x178c1838af08d7f 0xc9c15689130c02)) (q (w 0x145c289840d0a96 0x9c13982e3070e 0x11d42d481390082 0x2ba449143078772) (w 0x195c0df8789070e 0x145c17181c9004e 0x42c6378b610766 0x11d42d48b590772))) (q (q (w 0x2b7c5954af1888e 0x4c1c38af715d2 0xb142a580d90a26 0x12fc1dc830715e2) (w 0x42c63786bf0b52 0xa8a183c44708ea 0x2bc61308bdb033a 0xc1e0858c6f060e)) (q (w 0x14845d78a31100d 0x19fc171851d0392 0x244a518c4730c4a 0xc42098041064e) (w 0xb9451882d5016a 0x28c623986250bf6 0xd543c48c011005 0x178c51883b3113a)))) (q (q (q (w 0x34f45ac84730c5a 0x202a518c2e508ea 0x16a2595c78f1802 0x105421588991462) (w 0x4341728d1d060e 0xee40888115022e 0xbfc17e8bb715e2 0x119c23a8c6f008e)) (q (w 0x11e15784470216 0xc1e5ab81671261 0x152c33985211725 0x634606867f097e) (w 0xb840e481df0c82 0x2d144a745a98f6e 0x6340d3866e9463 0x16a423d81df0c6a))) (q (q (w 0x126428080f505c2 0x28c43db87150f56 0x14041838a3919ea 0x1dec3db87a91532) (w 0x279c39687b30f62 0xc1c17286be860f 0x59c5ae4307888e 0x5ac0df45a996ae)) (q (w 0x2d401381df1566 0x13c4fd80f505c2 0xee43f086fd06aa 0x145462b854a8e5b) (w 0x2da251cc4bf16c2 0x26c1c38af71816 0x6d40dc840f12fa 0x152c2568515031e)))))))))) (q (q (q (q (w 0x63425f8a39058a 0xb7c170802703be 0x1cb454c832101ea 0x31bc18383850b52) (w 0xee4190836f088e 0x28c2162cc6f13ce 0x1f843c087e30d02 0xee413989310fce)) (q (w 0x2bdc57f8b608a2b 0x2fd44fb8a310766 0x1f9c3f087810fc6 0x6fc5a746818772) (w 0x1cb60e480271842 0xc451c8aff00d1 0x2bdc396497d85c6 0x25f401381bf12c6))) (q (q (w 0xee454c8681031a 0x145617f82e50a2a 0x2a6428a89a50319 0x43408a811105fe) (w 0xdbc1908307058a 0x4562238c6f070a 0x1ae411c804f1611 0x1d3c3f18a9f0dfa)) (q (w 0x28460a42c58f02 0xc1e3ac87070d82 0x11cc31685950742 0x3d41f9813f058a) (w 0x10541dc88991532 0xfce2d4842b13ce 0x1bf435c81490589 0x111c1f942c58f02)))) (q (q (w 0x154c2af43f3870a 0x63c10d85b30cea 0xe1c25f8521095e 0x2e3c139818d0a32) (w 0x4e409b80410812 0x1e22204c3b91532 0x2cac1838c01129e 0x189c2f185950cea)) (q (w 0xb145ac84730c5a 0x10ac20a83b90812 0x150c4c242c58d7e 0xbfc08882c504c2) (w 0x4541f982e5021a 0x199c232832118de 0x42c22382af008e 0x11e5808d1d08ce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,31738066279019207557824551),(2,1805979736741134342),(12,128104380104841),(35,73450877658268243022504142),(41,193138595101796551330933891078),(60,6973661979718022447240),(62,2535548817783202240660741470543901),(67,52174511276858908223245567086349860904),(70,703177750965524787600633831443),(76,14832607381),(82,7896026205551489114135),(112,129207784546474),(114,117570471193471488694116358),(133,8966113035201688485947),(137,896306371543924372040243961903),(152,7932942225441545248923),(153,716157013416132753),(160,86871888822305),(161,86446239594516636052193327),(165,83569393541151),(167,86871888756769),(170,702614872478982169),(172,85771571437601),(174,83572547919905),(175,10201727009),(178,100615985537177),(187,846779546229620893),(188,1753174),(189,13578424996245335941165),(191,14905419600110310195234),(200,113811266068650),(202,255045873673483133110347685906),(203,10847144912192706764806),(212,747786512751789650465547075598),(221,128104850071694),(223,6420241644757493858444),(225,109413823348873),(233,1342104577880981547),(234,13893157009),(235,1342130966965354539),(251,25942769225122153478127861994331950864809295323162),(258,1067478468093370536),(263,1941645),(266,1059696320886729280101571313679),(275,792729752825872427),(289,2271877479334687806636249575604240),(293,11879694480),(294,833265998702682264),(297,963208628226785770182269026344),(299,4317051569788667977746),(300,11289920815357093109778),(306,1089973926376063130),(307,6863017558368784269427),(310,73450656103665879947215002),(313,10671595665),(316,63140865383266934065693321275441217602),(323,13893214350),(330,37781330205429361757511722),(344,788217906391629969),(358,6368958896100940945220405467365416),(365,113811266068622),(395,247614909629780805311978291224),(404,12027664488512367419398),(405,12027736546106405347334),(416,8412710711340798935190),(419,1094502817254269082),(420,7932933209995349246089),(421,1089984369185931361),(424,57491443542417847953778846112267059206),(427,896368328807712184897381187660),(428,1486246156383649867),(434,129207784661199),(445,12765583798204147130397),(448,113257281757248),(451,9664077871),(456,1049465170907709608),(474,247615514129579597174357114886),(476,1425454),(478,32342344752912628957028366),(479,4612208486017445355549),(480,12470512451469814947858),(486,133055739773139),(489,129204428857489),(492,126456051802191),(494,819708462857895969),(498,8929260079450915717270),(503,1094503917571219669),(507,73752592532275843088703636),(532,1026940026482163865),(557,123314123386407213708361757),(559,2028478672963555933725056765018140),(563,14832844956),(564,1094495120471548054),(567,18777373921608059592012769921887248418),(568,1032515439619671655611281924127),(571,411078048925814595148352666896638757109794),(572,20771479611373918284407259527203119136),(573,194621209362531),(574,129204361674911),(576,15705358563),(577,16242229475),(578,16242262243),(580,100617126535337),(605,1621353597059530792),(609,1099011914909573335),(611,91277921253052160548397094),(617,14698537105),(618,129208053096635),(622,856725237389422652494229135419),(628,309519165923766794971609792538),(630,1288112508703596570),(631,127005875372207),(632,277331515939561726010775109666),(633,13429788191944845393964),(634,15906717900),(635,15906717868),(636,15906472108),(637,122408351372412926619615298),(638,11745468561),(645,12215115830),(646,1445724207648178236),(647,4612203982417885093917),(659,1675403390463148084),(662,1103498469489172659),(669,1751962934055714870),(683,113810125070481),(684,1751936541212688390),(685,14698537102),(686,1769950939722170374),(688,14315123789751604543522),(689,1823994135250616326),(690,1842008533760098310),(691,15089887040847405711394),(692,102816284008621),(693,3514655),(694,3547451),(695,37782916774058281973399612),(697,3318025),(699,8634058124475004092475),(701,3449113),(702,3547417),(704,3318043),(706,3416349),(707,3514653),(708,3547421),(709,3121439),(713,247605237042488134778759692312),(714,3547423),(715,14499591230488700059682),(716,14647165183078376472610),(717,14794739135668052885538),(718,1801502529956790326),(719,1040432130981044275),(720,96218677297307),(721,3186983),(723,1271288134118283426971757827006145081196797986),(727,3350827),(728,11843057419692470886414),(731,3481903),(733,3547439),(734,113813011087505),(735,282280554095039643588122443794),(737,16242098231),(738,3383607),(740,3383611),(741,122406174417886809864421391),(744,3121467),(747,37782326473739374294351901),(753,3547457),(754,1022604971449958754996294475818),(755,127008761045161),(756,1058470170870636714),(757,14647165200672710262850),(758,121198982830940527811690562),(759,14942313105852063088706),(760,15052993570294320398402),(762,3318087),(763,289712427268365146958739079202),(765,3383631),(767,3481935),(770,282280555275775397087943393298),(771,109412398870107956041179215),(773,3383639),(774,3449175),(777,129206173704365),(779,2842945),(780,2842911),(782,3514715),(784,1044962122311065775),(785,102266997989527),(788,3514721),(789,37783211994004011390222362),(791,15772278926),(792,11806208973589243494429),(795,3383655),(800,13356496664934795034666),(801,2973999),(802,15772278929),(807,114856586921469712085499963),(810,86867928399889),(811,32342381650910976496230442),(815,35365286459720864111280180),(816,103916131229846),(817,1562766664964194318),(818,101167351906343),(819,133605831188693),(820,1094498968896454834),(821,708167594758010030823435526176),(822,1012721393541574235948188950542),(823,123617277192009961460531234),(824,512550096525354522710328467478),(826,3416445),(827,4612172457219889520669),(828,932341340804661275),(831,3383659),(835,111611168940177),(841,7708172341677700124820318760296474),(842,708167595791243854139286085654),(844,810742502202146832),(852,133605831139541),(858,1032515441575152628765896966170),(862,126456052252696),(863,70729761289726828055478332),(869,133055538471123),(875,7895909108658951888924),(886,1026942225639629000),(896,125904685375521),(902,127008761307337),(910,126458468417626),(914,62568626423976765698785326),(915,14430101705),(918,236865109247570771614765833489683877060640),(919,86742825904327642453377050),(920,100067437764751),(921,27808651527886044909617183),(922,103916332564659),(923,113810192195726),(924,1099011915513651410),(925,968370137823649937),(926,932333094467453073),(928,1292559484488859662),(933,710651029405472784137509625887),(946,7896044216647773003834),(962,12214829159),(988,126458468679770),(989,8966176092743230144678),(990,102262165332026),(992,16242229462),(1020,98967590600828),(1021,128658296979562),(1031,1094495120471548102),(1032,783705507583754289),(1033,11585037196439035723823),(1034,3383583),(1035,2629919),(1036,1445673074652561430),(1037,3732416480631746550397719739105311),(1038,1094503917571252442),(1039,1292568831210160160),(1040,10551947470165694996502),(1041,8117414155484147163281),(1042,1292568830941724704),(1043,837722313356206107),(1044,1094503917571219657),(1045,3383599),(1046,8486484160886587252763),(1047,29319845736439718850330655),(1048,1035907086716551265),(1049,126453501706337),(1050,86871083065374),(1051,120960977592479),(1052,33853022344527157685223464),(1053,15436529776),(1054,1022612225890252600466699935773),(1055,19647258394225192691089440),(1056,968389932254576791),(1057,1059731987518848873676346228762),(1058,127008023109834),(1059,1695942),(1060,13893189807),(1061,34156139382775536758947882),(1062,15503909071),(1063,71335036063469212674883724),(1064,1695899),(1065,14765744335),(1066,15839617231),(1067,129206509478030),(1068,1058448728514674830),(1069,1094477526137757846),(1070,1094478076094898346),(1071,11806425149669892284448),(1072,981870488190722141),(1073,2482463),(1074,85769423659067),(1075,13892698183),(1076,103916131229862),(1077,927828394321231905),(1078,79172421296192),(1079,10551947470165694996494),(1080,86441775180659589822799886),(1081,11142315338119512449038),(1082,1094495120404119727),(1083,86871082803233),(1084,968374535870169230),(1085,1059731987518848873124778450970),(1086,27808651491859996669722653),(1087,14508844018487257410519054),(1088,102266998014131),(1089,19647258443765338347929626),(1090,7490080713748104462364),(1091,19647258394216945615552526),(1092,856720401243413320762238025787),(1093,126457663111246),(1094,96218006151325),(1095,14362984534),(1096,96720485684695055081103392),(1097,932341340871843994),(1098,284361177655804617240669902433188085618758873109618722),(1099,3121473),(1101,3383643),(1102,29319845736440270149992480),(1103,2842939),(1104,3416379),(1105,2580767),(1106,1053929182612791326),(1107,1026924631440031901),(1108,34154552733070276633559054),(1109,10604478497),(1110,14362787904),(1111,117659959279646),(1112,282280555164973319511150526504),(1113,14362787964),(1114,1040432131183337622),(1115,113810192195741),(1116,11806425149670160793647),(1117,14315123807345938333762),(1118,96218006151322),(1119,133606032556210),(1120,16309330098),(1121,7933050325029493072014),(1122,8080642292014457741457),(1123,103366643826843),(1124,12617998514),(1125,1094492919501873311),(1126,102816283885727),(1127,29319845722916825407553568),(1128,96217939001494),(1129,102816082550934),(1130,932341340804694166),(1131,1094504467595583658),(1132,19647258394225192422604814),(1133,3416411),(1134,127008023109774),(1135,118211393167502),(1136,2744607),(1137,1044962120432017583),(1138,1040432130981970062),(1139,1040443126635159694),(1140,963884133134033071),(1141,85766269542459),(1142,8929061886975671803965),(1143,11806479192865420779552),(1144,19647110820264355939139598),(1145,1094495120403980438),(1146,102816149790879),(1147,113812004274351),(1148,14508844000472858901004302),(1149,16242098279),(1150,8486340030308973068315),(1151,3481969),(1152,14631010397),(1153,129206173802669),(1154,94905289007684416478355482),(1155,19647110820272602746191886),(1156,792727553399988360),(1157,968361341596418201),(1158,2974017),(1159,981863891188064346),(1160,37783211921949166198521888),(1161,100953939450947229094297614),(1162,102816753819802),(1163,1445688469694595098),(1164,19647258443769736931311642),(1165,247613398103517356855681761286),(1166,247607957051759260403119570950),(1167,2170465435547780508135207559380998),(1168,11142315338119445266446),(1169,19647258394225192691040270),(1170,13577312604388663779376),(1171,986400482137440410),(1172,15772434587),(1173,6973711533059362496566),(1174,103366643802269),(1175,15772434575),(1176,13825605729),(1177,8412557571358597644445),(1178,1058448728581857422),(1179,8322293777),(1180,118211393175753),(1181,3481963),(1182,32644945066126123295170586),(1183,103915594293390),(1184,96218677321870),(1185,96218408771726),(1186,842272098311438490),(1187,3416427),(1188,1058466323049865370),(1189,95667175825457),(1190,79169199677487),(1191,14020088508102268911676),(1192,972895730905194646),(1193,1094495120404332698),(1194,8966153550553756844182),(1195,1040449725315760270),(1196,702630265642000443),(1197,15436529760),(1198,123314603015258981706301506),(1199,69823804974932690558304415),(1200,79172421148736),(1201,9664323648),(1202,99517681959056),(1203,837728358858350635),(1204,968387731620356250),(1205,13893157023),(1206,64987400589598832329089183),(1207,126456253759655),(1208,1035928531555958934),(1209,87971601793169),(1210,1094477526070509718),(1211,1094477526070542490),(1212,119311374598343),(1213,15680295474736128606282),(1215,3579078226246335963158),(1216,120410617782426),(1217,10551929440923711389721),(1218,1094498968359362743),(1219,824246153520562329),(1220,14765744338),(1221,11806479192865420607517),(1222,986391685037965471),(1223,13356005721448725102666),(1224,7342524800849396482188),(1225,12986944727638752886807),(1226,103366643802266),(1227,134702725243050),(1228,10551803340134145040406),(1229,60452784991338113027678348),(1230,12765709902292852490266),(1231,29319845736440270149648410),(1232,716156463458951310),(1233,932332544308986001),(1234,127008761110697),(1235,1099011914909311159),(1236,289712427748039057264408543284),(1237,32040223946947669793529928),(1238,1094503914618151066),(1239,720662261774008456),(1240,126455716888743),(1241,1035941176207614049),(1242,133605830877365),(1243,9039999095634050605222),(1244,113812071473322),(1245,113261912268854),(1246,309514329630174497402702397472),(1247,113810125045910),(1248,309517654212968340240143351840),(1249,13893189777),(1250,120410617757883),(1251,8560329705974331457736),(1252,15839617250),(1253,133605831123154),(1254,96768500048008),(1255,927827291655487521),(1256,8486475169637500305608),(1257,114859759342597481028821024),(1258,8486331036855090659496),(1259,15772434639),(1260,1094503917570736158),(1261,94904624852840169098043423),(1262,100062068129809),(1263,128108541313191),(1264,13825916982),(1265,133604757135541),(1266,15704367200),(1267,133603280773303),(1268,1040450275608510671),(1269,1418702609883824188),(1270,10551893412126692425745),(1271,96718234826095207838384153),(1272,109962371203209),(1273,14206428078128464511811598),(1274,11585118260681968443421),(1275,309519165923766794971811274812),(1276,2515266397298923014271456770277404),(1277,534855082268526168386226962446),(1278,1292568831210225696),(1279,4612122915974116933661),(1280,8966176086145354850458),(1281,1094503917571113162),(1282,15436791990),(1283,277331515939597768003812868140),(1284,63140865388219903370051416335550316610),(1285,8117414163180929892500),(1286,14020088509750865256508),(1287,2398346971400487747601),(1288,12765709898993713274909),(1289,6715317473095985897526),(1290,29319808829428677921341469),(1291,927827290380312637),(1292,282280554205729115229634494482),(1293,11806353092076122865689),(1294,14020088509751939129436),(1295,1089990971021189321),(1296,127008761372873),(1297,1094504467595583690),(1298,972895730301067417),(1299,129207382007995),(1300,129207382007965),(1301,15436529779),(1302,31738066224962816010682402),(1303,1094495120404332701),(1304,309519165923766780676683456544),(1305,1058448728716075162),(1306,133048558166095),(1307,1094478076094898330),(1309,129205234262173),(1310,777500098112323837167787278395),(1311,22199165584575060912452970961327077049944143945760),(1312,1094477526137757862),(1313,1094503917571096746),(1314,1026942225773822109),(1315,262473513392659557448776220706),(1316,8560329705972183711912),(1317,1089973376687325334),(1318,127008023060630),(1319,125358889951436),(1320,14020088505352482938909),(1321,125358889861273),(1322,11806479192865622130720),(1323,11806479192865622065184),(1324,100065222598710),(1325,12214992950),(1326,134706416558269),(1327,65288746528717261354746001),(1328,8966176069101918019757),(1329,129205167079578),(1330,133604757168309),(1331,9003105606939157643476),(1332,73450729886136926427529384),(1333,117269494144196338226946082),(1334,100065222647824),(1335,932332544577454225),(1336,37781330205425513064038426),(1337,128108541313201),(1338,932341891634380945),(1339,8412701696994047139994),(1340,1044962122311327951),(1341,127008291610831),(1342,127007486197961),(1343,122407096840658888262115334),(1344,123616834470152191827386402),(1345,10551929453568162258958),(1346,9003056061295472607383),(1347,122105197422654854925770786),(1348,1058459725644292241),(1349,851283146058317978),(1350,102816485294234),(1351,819754099772031030),(1352,1058449279075868826),(1353,119861331804371),(1354,1035927981598785678),(1355,819738702581866553),(1356,133605830910133),(1357,10551947455322220896270),(1358,8523422699330979070151),(1360,1441255788969852960),(1361,7600896314764337471503),(1362,309519165923789295375412863002),(1363,10604380190),(1364,19647221500734295821754394),(1365,103915862720668),(1366,103915862761628),(1367,1094498968359354550),(1368,1035946125889749142),(1370,1094498968963571890),(1371,8966135553749580988598),(1372,2028404386888390116774549011972102),(1373,1089973926376104090),(1374,1040432681274695830),(1375,118211393011887),(1376,1040455772025569454),(1377,11806208973588706598929),(1378,1026937277166190734),(1379,15906611372),(1380,1040455773166624934),(1381,120407261962385),(1382,601708682971479263127449272524),(1383,8523413693780991590574),(1384,8929260061856581927062),(1385,129204025663563),(1386,1044962121573064870),(1387,11142189231282564939793),(1388,9003047054645235482792),(1389,1058470169796755610),(1390,1040450275608436886),(1391,463043377573595008880301309966),(1392,1089991520709853371),(1393,1072111691360620170398830813226),(1394,121509928083598),(1395,13825351744),(1396,927828394320977935),(1397,118209782366361),(1398,113259362263119),(1399,113259362263136),(1401,702630267789516861),(1402,1687616),(1403,10604380193),(1404,10603847710),(1405,13825720350),(1406,125907906732129),(1408,14631419994),(1409,7600896314770914394139),(1410,837756402579406875),(1411,12987070831177165439005),(1412,160949132097932079029763121166),(1413,119861130215514),(1414,927828392241012766),(1415,128656685744225),(1416,927803650880184367),(1417,927828388952268815),(1418,1089970077414260850),(1419,837768498281513018),(1420,986391134678106271),(1421,96768768688283),(1422,103366643761311),(1423,927843785403801658),(1424,846779546095444138),(1425,113260302041118),(1426,810742502202261534),(1427,9664602176),(1428,98967590600768),(1430,1040455773099507878),(1431,1094503917638443174),(1432,102816753819818),(1433,101716571013289),(1434,121510666354899),(1435,842269349196808334),(1436,85771571437596),(1437,119857237205085),(1438,87421577068602),(1439,837748703112208442),(1440,102264245854266),(1441,927827292729384988),(1443,119860592648282),(1444,788221204926480526),(1445,85768416755729),(1446,13825220672),(1448,986391685037899935),(1449,1089950282312196193),(1450,133056343179361),(1452,86871619936289),(1453,127008760971369),(1454,1687696),(1455,981897976048525402),(1456,7969961829223346978968),(1457,102816149790865),(1458,120960977551517),(1459,12416573609),(1461,12765628834750780792858),(1462,13355929156955920621615),(1463,981871586695684126),(1464,127006881996969),(1465,1002758937318736161087940681743),(1466,128105386918038),(1467,1053910488633172043),(1468,7896134288640320413774),(1469,3367548648892260790728930442054176270729756678),(1470,1053959970750283865),(1471,1089954680358510679),(1472,968374536943952026),(1473,11812593830),(1474,86867928801310),(1475,1058472916629209118),(1476,129204831371294),(1477,968376736504078478),(1478,7600878300365559554063),(1479,119861331779735),(1480,1925349),(1482,4929195054417669023975366089695391),(1483,11843372707404541820988),(1484,13356005721448725102634),(1485,13892935822),(1486,11812593819),(1488,1103503417291497651),(1489,824246703410593945),(1490,1053967119656853683),(1491,1094475876803190950),(1492,129207784276138),(1493,8634098664021563957402),(1494,12765628834200420999194),(1495,13355924648408021327914),(1496,15637610633),(1497,8154312163725478846621),(1498,73450729886136926427553966),(1499,124806650757288),(1500,8412557571359201657000),(1501,134706416476340),(1502,113262180704314),(1503,123615100178952994213257234),(1504,990912328102273181),(1505,68915671624569631903293594),(1506,842273747780321437),(1507,129758144053323),(1508,788225053955334286),(1509,15772434607),(1510,842269349196734606),(1511,1040432681274720431),(1512,1695915),(1513,69823878640316744065187990),(1514,126454440845342),(1515,126456052301854),(1516,1040418382992457758),(1517,124806986391724),(1518,133605361377451),(1519,927840490828922958),(1520,981870484633411611),(1521,86446239585456102966550542),(1522,981897975645864011),(1523,264946977058585753522872246294),(1524,16242229430),(1525,963870386016215063),(1526,711654509138894875),(1527,6862891406993494630427),(1528,7896044219949998620695),(1529,225322920576877649162462814222),(1530,98967590600800),(1531,1035926881885814886),(1532,113258020085857),(1533,8966144560948835467414),(1534,1094498966815842487),(1535,13825441889),(1536,11806425149670160719904),(1537,19647258425742143007178777),(1538,1000285777286411091199117246489),(1539,197919140020263),(1540,927794302950825999),(1541,23878056036510077672480790),(1543,8523422707025748287660),(1544,968376734893449369),(1545,1067481765285863566),(1546,10551893420373096783894),(1547,123315045737123898500644930),(1548,87971601760401),(1549,824254950418817166),(1550,15369650290),(1551,2292159902540046336915619247702022),(1553,129758144454826),(1554,129207784399023),(1555,91281500151093737711550502),(1556,6936682921528617173085),(1557,85769423691837),(1558,981870488190181403),(1559,1053944574902657067),(1560,133055269535772),(1561,8043708243427744768027),(1562,100615380738087),(1563,6491118844266153468700924303376398),(1564,8966158054153451397289),(1565,1914091971288039472),(1566,117269973917192982993895490),(1567,8929206002163747922013),(1568,932333094333194376),(1569,6235720156976579199116),(1570,11806618804453869215776),(1571,8596943934656338821256),(1572,770203506942509192),(1573,6863008500583537827867),(1574,71334740847996841953042572),(1575,66196547657538609962229900),(1576,37782510941182860168790047),(1577,23878388113937700028153887),(1578,123315045737123898500702274),(1580,11585361481450796834863),(1581,102261091590202),(1582,1053955570891857998),(1583,62266653421680964301078556),(1584,716158662683574417),(1585,7859141725703172726934),(1586,2312442312143771848368405734817810),(1587,7416311779893550653582),(1588,126455515504777),(1589,1053962166686457949),(1590,1089984367172657249),(1591,13825949754),(1592,1026919682966642856),(1593,10551803340134145040398),(1594,574459795310133834048288792727),(1595,128658296430698),(1596,15772278959),(1598,83570400698401),(1599,711652310518341665),(1600,98967590600816),(1601,1094503917571096749),(1602,927827291655610446),(1603,85769423954013),(1604,963853891463290969),(1605,381160117260342301880228378392609048100870),(1606,15436791932),(1607,8966099523852983263413),(1608,128656685768782),(1609,111229809408576032768532528),(1610,14020579451587936239676),(1611,8154384211972057055372),(1612,8523418197380820164758),(1613,981886981669904411),(1614,127008023109777),(1615,12987489698378708353056),(1616,129202281103457),(1617,990912328639266973),(1618,8634067131127590912140),(1619,1053944575707963435),(1620,15435980912),(1621,16242229360),(1622,133056343687246),(1623,1040450275608486038),(1624,133056612319338),(1625,15436054643),(1626,129207784521915),(1627,792718756300308616),(1628,79173159624801),(1629,119310837670039),(1630,1035941171577012321),(1631,1053955570086527073),(1632,86446239585456102966550550),(1633,117658348314654),(1634,128658297241706),(1635,14698537119),(1636,963853890657984601),(1637,114856586921469712085499964),(1638,15436791920),(1639,126458199769116),(1640,87971601817750),(1641,15772278943),(1642,1753203),(1643,968374535937319057),(1644,87971601801366),(1645,100616052662425),(1646,127008023109791),(1647,1067482319471222954),(1648,128652525052010),(1649,6493965566259502366856),(1650,96218006151318),(1651,133605428519125),(1652,1026941125121343645),(1653,6752314571529672384654),(1654,87421510402193),(1655,6752224488540732620824),(1656,57491484122094753617131021208209915930),(1657,56825306493165181198278796),(1658,113260301500449),(1659,1035914782559707169),(1660,7416311777693990502540),(1661,66497856869826268782346380),(1662,13892968614),(1663,85768417288256),(1664,8929260079450915299478),(1665,96218677207089),(1666,453134114898949621847144275996),(1667,842260002139545633),(1668,97019654687312215718232095),(1669,102816284008602),(1670,544757697290793402271590973580),(1671,13577312604388730609711),(1672,777488611213829415970521333810),(1673,1089991520709894331),(1674,1035930730847658126),(1675,1414215499172503602),(1676,1040432130646196270),(1677,1032512722968162813316231036954),(1679,12765561280206010277919),(1680,27808651527885493341773846),(1681,15435563063),(1682,15436529728),(1683,128653464518689),(1684,119857371365409),(1685,103366643785885),(1687,13825728669),(1688,282280554095039643588122443799),(1690,859185701154617269142688104474),(1691,859185698018648258062359674903),(1692,14832845001),(1693,8322293839),(1696,37782326473734976247775261),(1697,309517351981630540618521722909),(1698,1035927980054683681),(1699,83569393917985),(1701,95662813470735),(1707,1179712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e02086c3a112b5 0x43441d41158616 0x279a157c0471116 0x258a162c2611766) (w 0x1afc57b8a3f0e5a 0xb94088807b05c6 0x279c634818101ea 0x2ff45208bb514d2)) (q (w 0x269c2908261088e 0xb141dc89850766 0x31bc1578b950902 0xe1469c810b08ce) (w 0x11c240866708ca 0xfb44e840479602 0xb9459042af87ce 0x31ba162c309045e))) (q (q (w 0xdfc26d81eb0216 0x34e415784650706 0x1772023c047103a 0x2bc4d0410b8af6) (w 0xb16162830c860f 0x1f8a1c2c9cf0f51 0xf3a1f6c6e502b6 0xabe02389d1055e)) (q (w 0xaac15682511231 0xee21e7c19f157a 0x29437743f38452 0x114c6a040a597d6) (w 0x4a44108bee8813 0xa344268be8895f 0x16c447845158b86 0x8e4629823910be)))) (q (q (q (w 0xbe42a94543809e 0xa5c14989188abf 0x16c651a87e48b53 0x145628a85c38f6a) (w 0xbb437381770ee9 0x46a0bbc2e505f2 0x90444346678066 0x107c2f84045808a)) (q (w 0x13bc1dc4681883a 0xc2c600822f0d7f 0x6ac13885928e5b 0x86c185830d03f6) (w 0x23fc2db85d909fe 0x7ee11c8591102a 0x4aa2c9c18f107d 0x207606e8ac3102e))) (q (q (w 0x10402788dd0f69 0x24660f484849133 0x18124b1c2390f19 0x1f92302c3d507f6) (w 0x2686404897d96a6 0x67c47289191659 0x1d6c3da804f0772 0x203248cc7c10a2a)) (q (w 0x28e63f289cf8896 0xb8427182e50add 0x21445e8834f100a 0x20bc3ba83930c5e) (w 0x28e43c6880d02a2 0x20241fd855b0fae 0x1e32317c7090fca 0x203251cc7e502a2))))) (q (q (q (q (w 0x91c5dc877514ae 0x13bc151822f048a 0x1d6c3c682c1033e 0xa51fc7f50a2a) (w 0x258c47c81fb074e 0x20542ec8a3f0e7e 0x202439087f3025a 0x14543f2878d1472)) (q (w 0x104317891883f7 0x14d438489a103f6 0x1f9420b841b0832 0x2dfc1fc87c107fa) (w 0x10842f6861483f7 0x7ec3d087f3017a 0xafc15444218fca 0x77c10b818d031e))) (q (q (w 0x2eec2a545ed8392 0x1c230ac2a913be 0x2f0c105820702da 0x113421b462f85c2) (w 0x40407a87d70dce 0x70c0c6862f01b6 0x96c2f68615057e 0x1a843f2821312e2)) (q (w 0x20ac28a875b0086 0x1fd402088dd1136 0x1044196840f0766 0x70e384804f0f6a) (w 0x10410988dd15a2 0x1d6c384804f0f6a 0x39461e49198a2a 0x12439087a10fe6)))) (q (q (q (w 0x1e340a8809b0252 0xe9c3f24a398fca 0xd9c46189c4947f 0x22ec2ac80e70fae) (w 0x4a451c8775147e 0x1fcc40a89190136 0x1e340a887210f42 0x1ed402480410fca)) (q (w 0x22ee3e38709009e 0x17c415b866f1019 0x17641d3885f1802 0x1e3439087a10fe6) (w 0x27c60f48c38fca 0x205445d812d013a 0x1fcc21086c31186 0x7ec20a87210f42))) (q (q (w 0x1f94384878d02a2 0xa045dd44219012 0xd2a140c2a5081e 0xb6c3f2805700ca) (w 0xb6e40487e518da 0x1f921a5c447129d 0x3f468048bb98da 0x2af411087c110f2)) (q (w 0x88628a875b0552 0x11f4116848512bd 0x2cc3e0819f00c2 0xb6c28a875b0442) (w 0x5dc40d87748443 0xd9c3eb880d05c6 0x1c240a8822f0726 0x1943f2878d0442)))))) (q (q (q (q (q (w 0xb6c10f85150eb6 0x1d6c67e82a110a2 0x1fc64541778a2a 0x20240bb88ba88fb) (w 0x253c07b8c2882ef 0x1b9c33a87d70066 0xbb403e85db1036 0x2f2c406880514ae)) (q (w 0x9f413f824f0eea 0x1e843f9818704b6 0x54416d822f0e42 0x1f943c682210e12) (w 0x2af424182a90332 0x1d6c0bb82a504a2 0x2d4a110c8090a2a 0x20241108b15048a))) (q (q (w 0xb6c0bb82a90332 0x5de28a875b0fca 0x2c52110c09d0ac9 0x1d6c15f82bb03b6) (w 0x29d213ec1770a2a 0xe8435087b5048a 0xafc15d8b15075e 0x5dc3f285150eb6)) (q (w 0x23c20bbc27d1012 0x2cc058870916b2 0x1f9428a875b0136 0x1d04096427d8f1a) (w 0x202216dc04304ff 0x28d43da474192c6 0x170e5e885c29177 0x58438480ad0d85)))) (q (q (q (w 0x1f9428a875b02a2 0x9cc61f48c38f1a 0xe8402a87b50ab6 0x1f941d784730d42) (w 0x1e3458e88ec9233 0x9cc35048ed85ca 0x178c18588ed075e 0x1f944b189190c5a)) (q (w 0x230c0bb873f0f1a 0x2cc3e38b7f0b86 0x14543ad8709015a 0xedc20148ed9012) (w 0x17d42f785cb0656 0xed4201432b8092 0xe542ad83270fae 0x10402483ab074e))) (q (q (w 0x18942ca860b025a 0x1ed439087f30c5a 0x23b409281fb0742 0x5dc39f809b1186) (w 0x22448d43b78fca 0x219c3da408987ae 0x39c2ad87d687af 0x219e0d582168beb)) (q (w 0x5ec17d817f0596 0x172c2e9863b182e 0x17d4002855d0aca 0xc341858271020a) (w 0x183c2f185bb11fe 0x2241eb84030c22 0x4a409680410092 0x1e3439087a10fe6))))) (q (q (q (q (w 0x26c1d087b512c6 0xeac23981770e7e 0x4940fd83b7074e 0x2263f288c311da) (w 0x7443eb897f05f5 0x85c2a684f30ab6 0x5fc0d981ab09fe 0x175431e864d02f6)) (q (w 0x1e843f980410656 0x26c1d087b50e42 0xedc1d383ab08e6 0x1f94476812503f6) (w 0x16dc47f858f0c1a 0xc2c18682710b22 0x258c04488150bb2 0x1e3446181770e7e))) (q (q (w 0x13cc0e882fa82f7 0x192c27f84fb08b6 0x28b40bf85670ba6 0x6ac0f8859b0b32) (w 0x9c40bd88f904fe 0x23fc2ec830d0616 0xe9c0448591102a 0x1fcc1db84730756)) (q (w 0x1e343f287210f42 0x4940fd88c30136 0x5dc39f896311da 0x2263e388fb1012) (w 0x1f9420f841d0841 0x172a0bdc1770e7e 0xb2e024857308fa 0x5fc17482e10ee9)))) (q (q (q (w 0xadc17280db0596 0xc34185812904e2 0x1fcc2f185950afa 0x1cfc3c687210f42) (w 0x170c461809b02ee 0x2c4361817b00d6 0x49428a875b0112 0x249426642fb91da)) (q (w 0x1f5a195c1cd09ce 0x1c843d08a7f118a 0x1fc48d43b781b6 0x42c06143d787c2) (w 0xad4602410b90be 0x1fcc1db83d70216 0x26c3c687210f42 0x11cc02787b50092))) (q (q (w 0x258c0bd82fb0c5a 0x2c436181770e7e 0x49428a875b0112 0x42e46187e511da) (w 0x17bc008808f0181 0xadc0bf85730b96 0x15ec2ec830d056a 0x42c094858f102a)) (q (w 0xbec324865b0656 0x258c0bd83ab074e 0x1f9439087a10fe6 0x494461809b0f1a) (w 0x12405886c300d6 0x1d6c0448645100a 0x1cfc02787b50a2a 0x1ffc40488ed02ee))))))) (q (q (q (q (q (q (w 0x23b40bb873f1132 0x9dc543410b8112 0x231445d42fb8186 0x115c3eb86e701ee) (w 0x189423980890892 0x26c085812d102a 0xede46187e511da 0x5fc44381f104fd)) (q (w 0xf5e15a82b7150e 0xf5c13e82fb0611 0x1cfc3c687210fe6 0x22405886c302ee) (w 0x163c2bd85150eb6 0x42c09688150bb2 0x9f647688c30136 0x9f42f783ab1011))) (q (q (w 0x1fcc2398377076e 0x205431287e50f42 0x230c04d810b025a 0x1d040bd410b91da) (w 0x22405886c30216 0x23b409285150eb6 0x20244be81770e7e 0x340d58ab88113)) (q (w 0x4ac10d82190102 0x9c42ca85bb025a 0x171c04e82b88217 0x1fcc2b085970ab2) (w 0x9f628a87210f42 0x1d6c0f88665042d 0x2240bb873f0a2a 0x116c22480ec8573)))) (q (q (q (w 0x142b2857f0be2 0x2040068564800b 0x20ac60a812b0436 0x2e2a006c04f102a) (w 0x1f0428a875b00c6 0x2014271880c85f7 0x28b21dbc8090c8a 0xedc27f83d78366)) (q (w 0x1c8415682710572 0x26840bb873f12c6 0x12641d087b50756 0x1f5a1dbc8090fca) (w 0x1043f2855b139e 0x258c0d683e18436 0x18a423983a10f6a 0x1cfc404885f0bc2))) (q (q (w 0x10863f2878d02ee 0x108451682f51019 0x202424c83ab0e42 0x203222bc7e50f1a) (w 0x94c31c445b8a9a 0x108422b84bb03e2 0x18a4239845b09fe 0x14541db885f0bc2)) (q (w 0x5dc39f89630f1a 0x20243f284990756 0xaa40c783e084a7 0x18a41868473055a) (w 0x94c32d86590bc6 0x1cfc4b180890f1a 0x1f941d087b502ee 0x94e28a875b1012))))) (q (q (q (q (w 0x2f4c0d981ed1459 0x116c156827109fe 0x17643288473061a 0x94c2dc882b0c52) (w 0x14543ad87210fea 0x1cfc4b180890f1a 0x1f9424c83ab02ee 0x219c23b41b39012)) (q (w 0x1dd4176880c84a7 0x1f5a0d9c78d0366 0x111c406844b10a6 0xe843da81b3119e) (w 0x20244b1878d0fca 0x2dfa0d9c1770e7e 0x32bc3e381fb1346 0x6cc20a85b10f6a))) (q (q (w 0x2b420d9c0891342 0x103c30a897104b6 0x5ec17d8ad083f7 0xcb40fd82c10d86) (w 0x14543ad84150822 0x1cfc40489630112 0x5ee0d987c102ee 0x17b409580db0c5d)) (q (w 0xbec38481c300b2 0xd244b187f515a2 0x205415d82bf162a 0xebc35085d91056) (w 0xcb40fd82ad10be 0x2240d987c10822 0x5dc39f85150eb6 0x70e3f288090f1a)))) (q (q (q (w 0x178c186810b0615 0x3942b581288217 0x85c2b0827d0b72 0x1e843f981d105d2) (w 0x20244b1878d0e42 0x4a2072c1770e7e 0x9f41d582cb8596 0x15ac328832b02fe)) (q (w 0x16e441589470af6 0x1e843f985b30b6a 0x1ffc0bd83af0e42 0x1f9440489630366) (w 0xad40bb873f0092 0x27e217dc78d056e 0x4a42398105182e 0x15e42be88150c5a))) (q (q (w 0x17c4008808f0182 0x5fc13e85730756 0xbec15c8b7b0ace 0xadc154818f01ca) (w 0xc3418582ad056a 0x1d6c39087a10fe6 0xdbc044878d0a2a 0xebc42b88050092)) (q (w 0x20244b1817b0d86 0x293c3f281770e7e 0x1f0402087f50386 0x9f4165408f8366) (w 0x1fcc15a82b702fe 0xebc3c687210f42 0x1243f2880902f6 0x31a060c1770e7e)))))) (q (q (q (q (q (w 0x15c42f880110122 0x172c2ae856502fe 0x1fc09440118092 0x13fa03fc09d0186) (w 0x64c19484a1098e 0x157400885f30972 0xcac1d580c100fe 0x18dc33f857b11fe)) (q (w 0x17742ef88151056 0x215c402808f0bb2 0x1e843f983af0092 0x20244b187e50e42) (w 0x1ffc29a81770e7e 0xdbc361817b0716 0x1f043fa81c3149e 0x1f5a008c0410366))) (q (q (w 0x59c373844d01fa 0x1f9423983af0d42 0x2b42047c17b1012 0x1c2443c813b0262) (w 0x14543ad80410022 0x6cc3e081770112 0x178c2dd8c368023 0x21e4047813a8123)) (q (w 0x1a840d987c100ba 0x44048862d075e 0x5dc39f808912c6 0x202428a875b0f1a) (w 0x127427f405d8fca 0x86c185845b011f 0x164440a85b70bb2 0x20244b1878d0256)))) (q (q (q (w 0x6cc3ff81770e7e 0x23e404f827c8183 0xad415b82a9031e 0xcac361830d055a) (w 0x215c40287ff0c92 0x1f043fa81c3149e 0x196c02e87090366 0x22440489630122)) (q (w 0x1d6c3c681770e7e 0x12063c0110a2a 0x4b4439809f013a 0x31c2ec88151056) (w 0x1fcc42b88050182 0xdbc36187210f42 0x1f043fa81c3149e 0xeac239865b0366))) (q (q (w 0x258c00880910c5a 0x1e340bb873f0112 0x20240bd85150eb6 0x16402e87090fca) (w 0x20243f283af0d42 0x104419681fa800b 0x1d6c002842b0582 0x1f0404481770a2a)) (q (w 0xa042a540058366 0x20240028c6c8023 0x318435040058fca 0x58c38486c30dce) (w 0x140a8816102b6 0x163f2878d0112 0xc2202ec0fb14c5 0xbe460040898566))))) (q (q (q (q (w 0x31e11c88ce8183 0x110a072c10b0cb5 0x82c03d410581fe 0x5de02b89608263) (w 0x253a0bdc2e50695 0x2cdc0c641b385ca 0x10d20e1c1e51282 0x67c25941fb91b6)) (q (w 0xa06556822884fb 0x10ea098c2070261 0x36c21b42b98c32 0xbee1a783908597) (w 0x21445e880650061 0xae4437432986ce 0x228c168432b81d2 0x330425787668693))) (q (q (w 0xede0a48c028697 0x1ad2162c1e70589 0x7745e443e188a6 0x10862f1872c83bb) (w 0x11ca22bc3ff0251 0x2094095445b8896 0x128667c832488fb 0x12be3e185390ead)) (q (w 0x314c4788299120d 0x61c12444c7809e 0x205409542498306 0xe541ad8a9c89cf) (w 0x113421c435b8726 0x13ce39883948873 0x145620b84190be1 0x10e22a6c39f12b9)))) (q (q (q (w 0x9dc48e443981c6 0x30c0d8800703ea 0x4b4062830d00fe 0x320414182a4800f) (w 0x1fe0cc87f11772 0x20540958041127d 0xa94156898b0bb2 0xb5c07d8707028a)) (q (w 0x1b943c5880b01b6 0x32aa061c07f05fe 0x1fc10080c312ee 0x30e4ca807f833e) (w 0x1fc42e819f1955 0x2ee446340c583b2 0x1fc0cc87f1018a 0x30e154807f8186))) (q (q (w 0x89459982071901 0x30c0f2807f0506 0x8b401289948187 0x1fe03f81e50186) (w 0x342a003c0070611 0xb944fe40c381f6 0x8b402b824e818b 0x7d60f281b19706)) (q (w 0xc2a13bc8190611 0x8bc3c581451032 0x36c38382e51636 0x30c17180f50dca) (w 0x221a061c07f0136 0x1a7c3c58707029a 0x10402b822f00c2 0x30c150822d044a)))))))) (q (q (q (q (q (q (q (w 0x30e03f809b05ca 0xb7417082a10b41 0x1fe0f2807f0186 0x1dca061c5310f89) (w 0x1e022b8c7d501d2 0x8e410b414b8296 0x15e645189f48ae7 0x10ea2bdc52f0009)) (q (w 0x17c46e457f8766 0xda40f484de8b1f 0x16862ec8c008b2f 0x21622d8c2b31611) (w 0x16d60f38229036a 0x27b22e1c04f071d 0x1a6a2e3c241103e 0x15ec6568787008a))) (q (q (w 0x1142bd8702808b 0x26c130899505ca 0x15c57b8065004a 0x13e2022c07f00c2) (w 0x152c26d852d063e 0x2dc425f84851976 0x9840c080450bce 0x19401481e5053a)) (q (w 0x2e0c10381f4808b 0x9402282a1132a 0x1bf40a4814a808b 0x28320a5cb590d72) (w 0x120fac30b112e 0x17560bc85d38a62 0x14c43be45dd84c2 0x293c52980b68bdb)))) (q (q (q (w 0x1f8c4f28d0e8be7 0x33243f145f58f02 0x177605985dc8c1b 0x1f4438183bd0dc1) (w 0x1f7a1dec57b1962 0x285c443460f8af6 0xc2a30ac6f70ef6 0x1dea30cc78b1856)) (q (w 0x1ecc36a87b70182 0x202c11c878e8c5f 0x18e658887b28c6f 0xef6381804f0779) (w 0x1f8c372897f0fa9 0x20542d087808c77 0x1e9a2d0cc150742 0x168436a87a912fe))) (q (q (w 0xe84656463b8c76 0x193660087868c97 0x305440a857b0bb2 0x199432587a88ccb) (w 0x199657d864b9956 0x50a350c9d10f81 0x17f42ca86750aa6 0x2ba430a838f0c02)) (q (w 0x5b41a78131070e 0x121405889030036 0x12c42568327066a 0x240455581810d42) (w 0xb94150809b04c2 0x50e5b786fc8263 0x17f660a88e10b85 0x1bec30ac23903e9))))) (q (q (q (q (w 0x1c1c37e86f30e16 0x1dec30a87a68d87 0x18563d987b70f52 0xc9c2428bc70bf9) (w 0x5e44e8840d134a 0x13e436186150ba6 0xb5c09882ff1786 0x14842ee809b05ca)) (q (w 0xc6c29e853f092e 0x2eec296831f1312 0x4c61308ba104b6 0xe1c6508aef0c31) (w 0x5b42568991090a 0x5e405889d1081a 0x4a440a85d30bb2 0xbe436146e78136))) (q (q (w 0x1b9c37986c70e16 0x36c012801f01ea 0x1b0c09882e08d87 0x14b418d8ba11312) (w 0x14fc29e825b1776 0x98415085dd0a42 0x6344d286a08263 0x4c40f581df090a)) (q (w 0x14b418d853f092e 0x4c6130825b1776 0x22ac57b80f50ccd 0x114116453d827e) (w 0x1992022c2a103ca 0x2f0c2f9854b097e 0xb9404d8323063e 0x12fc5e1432385c2)))) (q (q (q (w 0xb8417284930cca 0x2f7c2d08c808d43 0x1b403781c7164a 0x1f0405880970236) (w 0x1a842a58cbb0962 0x1a41dc809b0646 0x1b617082ff05ca 0x1bca037c5a11955)) (q (w 0x31e38386fd018e 0x32ec25883238c96 0x26c350854b082a 0x1b422382e105ca) (w 0x1b600e80250772 0xc64058816d1335 0x119e233892715c2 0x17d41d089130fa9))) (q (q (w 0x19d447f85ff192a 0x12cc2c68591064e 0x121457d8665025a 0x105431d80c68967) (w 0x240425984b50a96 0x60448184670886 0x4c40368aad1556 0xa7404d825b04c2)) (q (w 0xa402083b90542 0x17740228069003a 0x1b601282e105ca 0x254065852d0a95) (w 0x108c2a540c7853a 0x31c05b809707ea 0x31e2ee829d04b6 0x124c5e181c5188d)))))) (q (q (q (q (q (w 0x74012853d018e 0x22ac09f804500d2 0x2da034c5dd00da 0x71453b80d9055e) (w 0x15145e184c1097e 0x26617080990926 0x12c43e080b10295 0x297404c854b1976)) (q (w 0x1b409f88ab00d2 0x984014802505c2 0x1a62ee82a1053a 0x45c3ee86ed0061) (w 0x1b64558b590a7a 0x1edc3d4844b0f4d 0x111c220814300de 0xb84172806d0646))) (q (q (w 0xef4656406d882a 0x2bcc3c0406f8af6 0xc8c03787e70133 0x3d449489011156) (w 0x108c04b806d0202 0x26c0588407084e 0x1f72036c483082a 0x1b43e0406f8e02)) (q (w 0x1b61dc8cbb0962 0x14b409883f50a79 0x177402283b91742 0x7140e08070812f) (w 0x2bdc07a8bc30066 0x45e249813f1156 0x4c608b86a10771 0x1dc03a80cd02d9)))) (q (q (q (w 0x2ab4555820b16ba 0x26c13082e10262 0x3362ee8069008a 0x1cc1c38aed0c31) (w 0x18bc0588bb102da 0x20542e985d902f2 0x7c07a8afb0252 0x98408b80cd01b6)) (q (w 0x177402283b90136 0x1b42a540cd80d2 0x96c1308069019a 0x1142ee82a1053a) (w 0xe843074069812e 0x12142568cab195a 0x4fc0388af680db 0x2ba413f8b2280e3))) (q (q (w 0x70403889cd070e 0x1b4249818d038a 0x9c0ef81eb0042 0x1141dc80690392) (w 0xa8404d825b04c2 0x1b65e880698bba 0x1f9c3c08a310fc1 0xccc3c340718fc6)) (q (w 0x14c40ea81790af6 0xebc518878d0d1a 0x2ec45398ce2812f 0x14c40bc80b11592) (w 0x1a7c02c81d50686 0x2024383878b141e 0xccc0bc40cd8136 0x7542e98cb1022f))))) (q (q (q (q (w 0x45c40041318d3a 0x1a8c0ea857b0ba6 0x3341d78131012e 0x214417082e500e2) (w 0x2b240bc40cd890a 0x4c62bd85d31002 0xc8e08080f51201 0x13fc56484e31961)) (q (w 0x177c2e988ff02f2 0xef624282391802 0x1dfc1fac3671781 0x1b92203c44719fe) (w 0x101c1de87d507ea 0xfd6223844b08ba 0xfd43f183bd0f01 0x4c419182e105ca))) (q (q (w 0x12d41dc8485019a 0x9410682e0819b 0x128c25f8397031a 0xda426d8cb50906) (w 0x984249806d019a 0x1a42ee82a104b6 0x7ac4dc406d808a 0x92c63a811a819b)) (q (w 0x13e402c80c70706 0x240c0188303031a 0xccc05b80cd05ae 0x125410784830962) (w 0x7ac1b484db196a 0xa8414e825b04c2 0x1b42ee804500d2 0x2c450f8016818f)))) (q (q (q (w 0x16412587c1038e 0x2d5200bcbc30726 0x82c038803100b2 0xa7400b8aab1202) (w 0x12b402283b900d2 0x1b413080c7090a 0x5e16b82e50542 0x27145708bbb1509)) (q (w 0x1fb4225809680e3 0x25e3e787f10fba 0xa7412d8071002e 0x31c242813100da) (w 0xa8403480450772 0x32aa00bc2e504c2 0x19f42f1857b0c9a 0x112c27187d480e3))) (q (q (w 0x154c2a889e518d6 0x17cc2a5852100e2 0x5c1b3835f012e 0x1b4256829d05ca) (w 0xee406384850262 0xa842ee8069008a 0x2f44170401784c2 0x1c6034885100db)) (q (w 0x5e03882d5002d 0x4fc02282ff037d 0x2bdc019806900b2 0x1b42ee80171156) (w 0x177400b88ab01ea 0xda4242401780d2 0x2b6a022cac912ae 0xd403b40699252))))))) (q (q (q (q (q (q (w 0x37c22b8a1080db 0x2292038c89b102a 0x19d42aa807113b2 0x114c2e985d90bb6) (w 0xb944f386ce812f 0x1b9411c8c0114ae 0x7245438592818f 0x172c172886904d2)) (q (w 0x98451b894512ee 0xd2c09680db01ce 0x31c2ec88151306 0x1b4c36e86c70146) (w 0x1b3435286d10d92 0x10c42e985390282 0x1c0c17c8096819b 0x14d42ec80710de6))) (q (q (w 0x22bc3968706812f 0x1cb4387413187f2 0x149c32e859b0e3e 0x15540fe83e3091e) (w 0x424083855f13a6 0x37c03885830ce6 0x114c29885390262 0x262c17c830b035e)) (q (w 0x7f41f185f68263 0x41c2af89d30aaa 0x1c42c186730212 0x1c6c38187e901be) (w 0x262c18581af0262 0x114c29a853105f2 0x269c204875e820f 0x288c23f81c9069e)))) (q (q (q (w 0x138c3c5413191ae 0x138429081310f12 0x4c622985550aa6 0xb9417989e70ebd) (w 0x1e1c03886730262 0x25c08387450de6 0x1c629a85d30a72 0xfac1f3802d0241)) (q (w 0x25e23f873914ce 0x607480010255 0x30e2083cc510f01 0xbf45944131857e) (w 0xbfc4f341419192 0x9840988141038f 0x1bcc3c381070ebe 0x174c29c86d10e8a))) (q (q (w 0x174a083c0710a6a 0x20542764131838e 0x31c16085d9054a 0x36c2b483b9019a) (w 0x1c409886c7128a 0x174c1308187020e 0x4c61fc80ba819b 0x10d427185f906b1)) (q (w 0x105c1fd82790bd6 0x11cc1d083a70756 0x14c430f862d0cfa 0x112c29c87510e8e) (w 0x47c57284648283 0xadc355816b18c6 0x1d24156827102fe 0xe8442f8c010b96))))) (q (q (q (q (w 0x39c020826d0772 0x1654094812d01b6 0xf43ac81410bc6 0x174c21889dd0d12) (w 0x1bbc0f681890302 0xbfc3a8870f0e8e 0x41c03886cd0262 0xf629c80cd0e9e)) (q (w 0x15841dc82330215 0x19d42ac826d13a6 0x189c06d81270bc6 0xffc4c9899f0c5a) (w 0xf405383fd0152 0x174c083874f0896 0x1bbc0f681890302 0xbfc3a8870f0e8e))) (q (q (w 0x1c429c80cd0d9a 0x13fc19f83d6807b 0x16ac0eb84e30153 0x23e417a81ab0b32) (w 0x8e442f8c0104fe 0x20542ec859111fe 0x2a6460740cd825a 0x19d40d989948263)) (q (w 0x4ac4c980db0c4e 0x112c0a08595025a 0x1d5c3ac85390e9e 0x28142e9813108fe) (w 0x6ce29c875307f2 0x42c0a0c1410e9d 0x1c3c3a386ef0472 0xee43ac85390ea2)))) (q (q (q (w 0x6ce29c86ef0366 0xc2c0e3c2e51259 0x7245cc86490bc6 0x8ac1168757045e) (w 0x4c40cd85b508ea 0x1d6402087530ba6 0x4c629c83f9140a 0x247c53f80a70251)) (q (w 0xbd417b847702fe 0x178c2dd85950616 0x1c3c3a385350282 0x29e11c85390ea2) (w 0x12bc23f81eb1751 0x4c41dc8049014e 0x28142e981a70eb2 0x2322053c53907f2))) (q (q (w 0x29c547892b04be 0x14e437786cd0366 0x2f6c52040a78ba6 0x506240819f0263) (w 0x333a0cdc2610cd1 0x50423f8a3301ea 0x5062e9826107f2 0x1a6c0dc807913cd)) (q (w 0x10c5208a69176a 0x11fc667870317b6 0x1042e9853507f2 0x8e417e86e480f3) (w 0x63c0ce883f031a 0x6320d9c1c905ca 0x25d443480b7057a 0xfe44bb81b31482)))))) (q (q (q (q (q (w 0x174c13088c90772 0x278c5c7854a83fb 0x63414189970cc2 0xb64098819d094a) (w 0x1e4464848103fa 0x174c13081410772 0x176406340798922 0x4b40cf88150772)) (q (w 0x3d404d8ccf0d8e 0x174c13083f9054a 0x174c0cd807917b6 0x174c0cd813107f2) (w 0x24540c640c787f2 0x6cc3814141836e 0x79404d83b913e6 0x4c40c78141054a))) (q (q (w 0x31c51b89770392 0x9840cd849100f2 0x174c1fc803d014e 0x41c03884310a6a) (w 0x14ac647854a807b 0x2f6c0ce84a5176e 0x32c428811880f3 0x29e05b803b01a2)) (q (w 0x1db42588cbb0be6 0x26dc2a540c7897e 0x63425f82a9018e 0x2f6c3b68ba70602) (w 0xa8c3a140c780f2 0xd3c4c740d18a72 0x10432883970cfe 0xe8406684ff0ec6)))) (q (q (q (w 0x138c3b587110472 0x239403287628263 0xee427781ff0742 0x128c3b4809b0262) (w 0x1d0c2a584b516ea 0x11fc3b884750a72 0x174c289877303da 0x1082098c5350ede)) (q (w 0x11cc053862d05ca 0x32ec3b485f30896 0x1db41fc85450962 0x1dbc3b985390e86) (w 0x4c415484150a6a 0x1bc429c874301a2 0x16542be8006814f 0x1d94239862d0bc6))) (q (q (w 0x1dac3b087110896 0x2fc415687690d5a 0x1d0c06380a70582 0x1bc42e984310a72) (w 0x14d43b780710d9e 0x1e1fc8107007a 0xe541d780590d15 0x42c32440a78ed2)) (q (w 0x1bc43b18aa30c0e 0x8e43b587610e22 0x11fc3b88475014e 0xee429a876f0ba6) (w 0x1c0cf84a90ee6 0x1dbc29c8743020e 0x267a003c03d0a6a 0xeac1da8403024e))))) (q (q (q (q (w 0x42c3058049074e 0x112c239862d0c4a 0xc9c3b587610e22 0x18841dc82390956) (w 0x1d0c29a876f0ee6 0x10543b480a78a72 0x14a456240c78de2 0x33416080410a96)) (q (w 0x1da405383fd0eca 0x1bc431083b9018e 0x1dcc3b6876b0e22 0xfe42e985390e86) (w 0x29e29a876f0e1a 0x13bc0ff806511c9 0x14d43b785390e86 0x31c4da8b16818f))) (q (q (w 0x14e43a189a50ba6 0x1d8a063c5350ede 0x7b458b40d18f7a 0x1dcc06880a7134a) (w 0x1d0c4da85350ede 0x13fa053c5d30a72 0x1bc411c8aa301ca 0x3463b587610e22)) (q (w 0x153c20b84191351 0xbd43b4844b08b6 0x178c31486750e5a 0x13fc32d86590ca6) (w 0x1dbc29c87430a62 0x1dcc11c87610a6a 0xc94294809681cb 0x13641ae82030402)))) (q (q (q (w 0x138427187711906 0x31c1dc40978eda 0xfe43b9809701ca 0x12fc58b84bd096a) (w 0x26d429a876f014e 0x174c21885390e86 0x31e0cf8b2c812f 0x1dc42e1834f1905)) (q (w 0x33427186010802 0x8e455180d10216 0x25c3b180c70772 0x12d425f8b1703da) (w 0x1c3b989b5014e 0x1bc438887610ed6 0xf43a1876f0d9e 0x14d42e9853907f2))) (q (q (w 0x1f7a003c10700e2 0x14d4381853518a2 0x1c65e88976807b 0x200204bc4890319) (w 0xf629a87b9007a 0x1c2a053c5791331 0x33665386a305b6 0x34668f85091419)) (q (w 0x228446d8675059e 0x112c43780e90b1a 0x41e25389de81cb 0x1c2098c0170551) (w 0xbfc36a407190a2 0xaec2b4818c83db 0x6dc3d6826112de 0x279c4ff81ec83fb))))))))) (q (q (q (q (q (q (q (q (w 0x1edc254841116f2 0xb043d4818d134e 0x1eb415d85490a82 0x22d41dc8239036e) (w 0x1dec14f826103fa 0x190c32041ed8f66 0x28c20fec7b30ae6 0x1e9c37b8453028a)) (q (w 0xb8c101c10101f6 0x317c3db81fd0392 0x7f617287b10f66 0xb8c3db82030da9) (w 0xb940fe81df05fe 0x11d423f87b113ce 0x1dec3d98261134e 0x67c1dc819d031e))) (q (q (w 0xe14080861483fb 0x77c17282ff05c6 0x1484295818d13ce 0x67c0ce83b903fa) (w 0xee20fec2610f5a 0x1764600830b1a06 0x1bdc0a28129102a 0x36c07a80fb0daa)) (q (w 0x26c3bd826105c6 0x242409c886a8407 0x8e441f813f004e 0x7941dc8c691362) (w 0xb9410181c905b2 0xa940c7877b0f66 0x23240fe826103da 0xafc5ef41ed84c2)))) (q (q (q (w 0xb9414182030402 0x7b44ba8a411192 0x22fa0f6c2610f66 0x25dc1008141176e) (w 0x50614181b704c2 0x28da038c07103d9 0x98415282ab0282 0x4c609882a28283)) (q (w 0x812099c0af0265 0x326424041b7892a 0x30ba0f6cab50792 0x114c6a141fd8472) (w 0x8160a485b08407 0x2072105c175148d 0x3ec0e1420f828a 0x96e2478cf08387))) (q (q (w 0x70a134c3051129 0x207c09541c380c2 0x342a14ec043046e 0x38c36d42ab8202) (w 0x41e1a18106857b 0xb5634b881115ad 0xb5e38185350df1 0xb6629a803d0edd)) (q (w 0x1b6a182c6230a39 0xd6637283439686 0x10da1c2c663086d 0x1d2c43843b58766) (w 0x2843a643bd85da 0x7c09143d78d6e 0x2f341dc41038206 0xf8e0748bac8247))))) (q (q (q (q (w 0xfd65f0834917c5 0x213a1ffca6d0d35 0x2ddc3ec434d869a 0xf661ec888a8803) (w 0x22aa203c7851001 0x2d72204c13f023e 0x9145ae441980ea 0x115e294884e8843)) (q (w 0x119e3a185370edd 0xeda23bc29314a9 0x302437e448985da 0x12b622587b6892b) (w 0x12ce383804f0f65 0x1dda244c4890f01 0x130647586cf05f2 0x1e9a081c1030239))) (q (q (w 0xf34222411d895a 0xbb44e043cd8886 0x135c0db84de895b 0x13b61b38ce8836f) (w 0x1a5a284cd4708e5 0x56436d878102ae 0x5661b58a2e82af 0x11ca0d8c1e90361)) (q (w 0x7e42b0452798aa 0xc240d7855513a6 0xcf40fb452d8616 0x15060e48bae83ef) (w 0x15262aa85d105a1 0xb0420884a70551 0x176431845598162 0x37c5f686ce8ac3)))) (q (q (q (w 0x1dea06fcbe10ece 0x1ec22b4c6d505d6 0xacc3bf457983a2 0xa41c4457d8d6e) (w 0x164e0a685c68b07 0x1b922cccc4b0e99 0xb820a2c707028a 0x7dc23945418a82)) (q (w 0x1764312830b0612 0xbac2c688150b0a 0x16ae4a980468b43 0xdc61b883790995) (w 0x8ec021820f0f01 0x83e3f186db0dfa 0xebc3128b071015 0x19540218c73102a))) (q (q (w 0x1ac0a7820f1672 0xea419e8a068477 0x154c0e5879f07b6 0x241416883af14a2) (w 0x228406e82f308ba 0x10c639858d0cea 0x8ec59c8655126e 0x53e035814f041e)) (q (w 0x103a0a6c14d0539 0xa520e5c3c5084a 0x56c357420f83a2 0xb4211dc6a50d72) (w 0x1646ab429593d6 0x660e2801885e7 0xc920e2c5450955 0x10ea1d4c3ef1052)))))) (q (q (q (q (q (w 0xbe437043ef81d2 0x151c09844259002 0x132e30b84348957 0x1f7c3b784791001) (w 0x14d42a2c79b0fd2 0x16c60bc8ccd198a 0x171e52a88171041 0x345216cc2d902f1)) (q (w 0x2f4401845d380ca 0x164428835f006e 0xb8417288d8806f 0x15401383b9070e) (w 0x4dc020813f11a6 0x3ec0c786d1027a 0x1b822eec0170262 0x21441ac45f78666))) (q (q (w 0x13c46e86d486b3 0xb9446c8c310082 0xee40ef823905c2 0x1b4436f8abd17a6) (w 0x4c41ac8017031e 0x177445586c70dca 0x15ec370435984c2 0x55a1acc26106b2)) (q (w 0x6cc09f88ab12e6 0x61c0f283b913aa 0x1b7c4a282e30306 0xd6446481310da2) (w 0xe8442886d48367 0x6ce37286db0366 0xd6609f8cd91155 0x8bc2eecb9d0771)))) (q (q (q (w 0xd642ffc30b1802 0x94416785c90bb2 0x1b4426086e5054a 0xd6606d81b30d9e) (w 0x2cc07e86d7193d 0x18a409486c7015a 0x17fc2ec85e1102a 0x1b4426086e50db6)) (q (w 0xd6404d80db0366 0x17fc68288aa8bff 0xd6636886db06b2 0x22ac0b08ba30475) (w 0x1841dc45ff827e 0x10412088d90c0f 0xaa409e8683031e 0x1b945d180ad02d2))) (q (q (w 0xd642ff81b30982 0x290a307c6db0da2 0x1b8c0e48b3b06d6 0x20fc4678c31199e) (w 0x1b4c36e823908f2 0x67c66746158dd2 0x1b940c786150772 0x185636d86d10bfe)) (q (w 0x13f40c6825d0ba9 0x185415186df1836 0x21e430786db0dae 0x1304367835900aa) (w 0x2cb2311c6d10366 0x111c59d847f106e 0x233c2ea8ccf0dc6 0x188c1dc823908f2))))) (q (q (q (q (w 0x15443c86d70c2a 0x1ba437286d30dba 0x17fc0d986cf0982 0x183c36d86d106b2) (w 0x1b6a2eac6db1672 0x1645a1460f9672 0x183e37286db0c1e 0x1b941d083930da9)) (q (w 0x221230ac6db0c1e 0x8e423c83a11036 0x1ba437286d30dba 0x17fc0d986cf0982) (w 0x1b1c36d86d106b2 0xf244f146238baa 0x206c2bd86d9199e 0x23940c6822f0dc2))) (q (q (w 0xee460d84fd0452 0x1b7c30a802f0c46 0x1754363860f0982 0xd6436d86d10bfe) (w 0x1b6c59c81b30d9e 0x14dc2fb81788367 0x1b6c59c81d50a72 0x55a0d9c1b30d9a)) (q (w 0xd6609f88ab0d0e 0x15ee117823907e5 0x1b9436d81b31685 0x1b3c5b186828367) (w 0x295411782410772 0x1ba4372830d188a 0x17560d982ad0da2 0xd0a2fbc94f0dc5)))) (q (q (q (w 0x1b6430a86e506ce 0x1b6c2ec889b133a 0x175430a834f0dd2 0x17fe1ac86148687) (w 0xc0c00b80cf0499 0xa41708139027a 0x24544a28615005e 0x6cc2ff834301b6)) (q (w 0x1b5456a86e0819f 0x14e4263853702f2 0x1b1c2a386cd0342 0xee411c8181019e) (w 0xbc1708303166e 0xd0c06d8029122a 0x1b440d986150bfe 0x5b403641a18dca))) (q (q (w 0x2d2c34181a10582 0xa41708303040e 0x245430a86db005e 0x6cc2ff834301b6) (w 0x24042fb406d819e 0x2d0c374836706d2 0xd642ea85db0cea 0x1b4430a806d0982)) (q (w 0x2592036c6db0dca 0x2a340e140cf8306 0x29520b6c1e501f6 0x45c1ca41a1922e) (w 0x6ce66f84d8822f 0x154428383df04ad 0x20c3ac84e3129e 0x176c2e48675059e))))))) (q (q (q (q (q (q (w 0x1d62126c2ed0bb2 0x93412bca570482 0x20542ec8256849b 0x4a2126c24d0252) (w 0xbb4126872f0b52 0x4d602a8134849b 0x95e560840b155d 0x2a2a1a1c9290279)) (q (w 0x70e4ca81c303ca 0x2b221acc53f0e71 0x1cba26cc33309e6 0xa4c0d044f385da) (w 0xbb42798821052e 0x108c1e289d08343 0xbb404442978636 0xa3465e883a8113))) (q (q (w 0x2522211c5370fbe 0x2abc240853f90a2 0x5e416484230792 0x14cc002828d0a72) (w 0x14dc6a287de8b53 0xa3429c81790856 0x176c23b88208bab 0x33dc074847109e6)) (q (w 0x1c7429980050e06 0x1e1c176828d0b52 0x152a23bc5371002 0x22042b7818305f6) (w 0x2abc28d83b304c6 0x20ec3fd848109c6 0xb2421187df0896 0x14cc00285a90e3a)))) (q (q (q (w 0x2004146878705da 0xe442a542fb8a6e 0xe4613188810306 0x1b8406d8a6f1065) (w 0x19cc44d883d086e 0x11dc38e844b0aaa 0x142d484230fbe 0xa343c382ed0a66)) (q (w 0x25aa2b7c5371002 0xac4df45f78816 0x15bc27084db0bee 0xbec29b87df08ee) (w 0x108c1c8851d0766 0xa3429c81790592 0x15821c8c533000a 0xe422b0c15b107a))) (q (q (w 0xbee21182fb06d2 0x18b42f180890f0d 0x10ac2ea84730d7a 0x1f7c22582fb082a) (w 0x16a438e853902f2 0xbee29b8801051a 0x1f7a1c8c063050d 0x1c9c192456f8896)) (q (w 0x5e43ef84770722 0x108c29b87eb0a72 0x14cc00282fb0a52 0xb3c07186a485f7) (w 0xc24147857d0566 0x23ac31685e30ada 0xe46480857708e6 0x14e40bc842b082a))))) (q (q (q (q (w 0xbec299800508fe 0xf2407e89808847 0x98c39a8cfa88ef 0x11dc69784228afb) (w 0xbec66e8491149e 0x14cc002853902f2 0x16a603388dc8847 0x7161ac84050389)) (q (w 0x16a40e28d2f0721 0xb242998005156e 0x5e4215841505f6 0xd66211828d0a72) (w 0x10ac20a82730721 0x2b3c0e2853902f2 0x108c17d8ab706b2 0x5e429980050592))) (q (q (w 0x2b3c5ae828d0a72 0x5e417d842306b2 0x2d721acc28d0a72 0x14e40bc82fb19ba) (w 0x138c33b86db04e6 0x33745f287e30fce 0x293c23b87cb0fc2 0x14cc00282fb0fba)) (q (w 0xd6629c817906b2 0x5e41ac847f0389 0xbec29980050a72 0xd6623f8bca838b) (w 0x1ea44fb8d2f1201 0x237417687cb0fc6 0xe463f387e10f02 0x15b40e482cd14a9)))) (q (q (q (w 0x8f411f857b0bc6 0x47464a84ad0cfa 0xd6427183a10f56 0xbb4299800505f6) (w 0x1b0439d8930859b 0x10d430f85e30112 0x1f543d9844b06aa 0x2d3429c8179059a)) (q (w 0x2abc1d9839117fe 0x2adc03088dd06b2 0x14e40bc82c905f6 0x2c3c2998005051a) (w 0xd64030839111ba 0x2abc1d982fb156e 0x14e40bc8533000a 0x152a044c2c9051a))) (q (q (w 0x13dc22b82cd860a 0x76c0178021008e 0x12a4251822d17ba 0x103c20689e90662) (w 0x102c5a443058922 0x1f62202c0610952 0x176c41e86750c9e 0x15dc17586310bb2)) (q (w 0x16ac090890100da 0xac017802112da 0x12c415683c9043e 0x2bc16382850506) (w 0x152c5b384050822 0xd6403083050a22 0x5e417d80890592 0x14cc002828d0a72)))))) (q (q (q (q (q (w 0x15845a3421f838a 0x2afc2bb839111d6 0xf2448082ad0766 0x8a4127827300da) (w 0x2bc1638187043e 0x152c5b384050822 0xb2403083050a22 0xbec0e2808906b2)) (q (w 0x14e40bc8533000a 0x84652421f851a 0x8b402381db005e 0x12f425288dd064a) (w 0xc141e483c5043e 0xd64044849100c2 0x140e282fb0592 0x22629c81790a66))) (q (q (w 0x242a10fc25d0cd1 0xb0c14540f381e6 0xb0415242298126 0x9ee13d88b4849f) (w 0x1a02142c0ad1579 0x185c4ce42218442 0x5dc3bd428b94ae 0x1e2c4248ae682ef)) (q (w 0x5da161c02f0e52 0xb0c472878b00ca 0x38c36841778e52 0x110c0bd82e08587) (w 0x263c266834f0392 0x9cc63f417b89c6 0x5760ae86b90476 0x118c2308a4f1599)))) (q (q (q (w 0xc1655a800485d7 0x1d21acc4710009 0x74416d401b8036 0x1d636786830dc6) (w 0x325216dc51f0009 0x5743574391942e 0x3a417682ce880b 0x115e17e8bb68847)) (q (w 0x11861b38a451945 0x12231c8d70009 0x97400243c98792 0x97e12f800484bb) (w 0x12238c52b0009 0x1464002451b8a36 0x147628e80048a33 0x121223fc47f0009))) (q (q (w 0x144c00244858a02 0x145e28b80048a27 0x12288c5110009 0xf1c00243c5878a) (w 0xf4628083d0878f 0x12130c2610009 0x254c002451f8a52 0x120e28084828a53)) (q (w 0x12295c9850009 0x25d40024577935a 0x17564f180048b53 0x122fbc6a90009) (w 0x203c00245ff9446 0x185651e80048c1f 0x12311ca690009 0x1404568462f956e))))) (q (q (q (q (w 0x18ee2808a4a8c63 0x12320ca030009 0x140455d46439532 0x130e26180048c97) (w 0x12326c9a70009 0x2904002464f90ba 0x197653280048cab 0x12330caaf0009)) (q (w 0x216c002466397ba 0x1a0e53080048ccb 0x12234c4690009 0x2fec0024347868e) (w 0x1a264da80048d0f 0x12334c6690009 0x290c002468b8d6a 0x1a8628087c08d3b))) (q (q (w 0x12352c5011959 0x23cc00246a99402 0x1ad64aa80048d5b 0x121f2c50107c9) (w 0x232c00246b790ea 0x1b1e2808d128d87 0x12023c0470009 0x279c00246c999ce)) (q (w 0x9b613680048d9f 0x1236bcacd0009 0x140400846dd92ee 0x1b8e59780048023) (w 0x12373ca370009 0x1e4002407180e2 0xf861f0800480f3 0x9920a0c1410009)))) (q (q (q (w 0x140436542658a02 0x7b60f680048d97 0x12022c5010089 0x272c00246ed9182) (w 0xf3628083cc8e03 0x12280c5ab0009 0xef4002415982b2 0x15862b08004877b)) (q (w 0x1210fc21f0009 0x95c00243a98752 0xb36166800484af 0x120e5c1cb0009) (w 0x11dc0024297852e 0x66e0cd800488ef 0x122d5c7bb0009 0x276c3c4400585d6))) (q (q (w 0xbae3bf86f30ebe 0x70a384c4150a95 0x2e0432583c9183a 0x2edc5e5464b81f6) (w 0x2a3403085b5166e 0x13641b6470d83ca 0x23d454a84910642 0x2e04386864b02da)) (q (w 0x22f4170810f0062 0xa040f2806101f6 0x79417082e300c2 0x9140c6410f81f6) (w 0x3bc468416d848e 0x54e0a9806c8503 0x4fc44680af0476 0x282a11dc13f19ca)))))))) (q (q (q (q (q (q (w 0xeac23743218056 0x2fd40b0815c86db 0x142c377415d9652 0x1d141ee874e88df) (w 0xc06103830087bb 0x12b226cc3b30a31 0xab4478464b89c2 0x1c8623f8c248e1b)) (q (w 0x1dfa0c8c1db0321 0xaf43e542c38586 0x54c0aa8780857b 0x30ec2ef4153880a) (w 0x27820aacc010472 0x2144294440586ce 0x2822202c9e1080a 0x19cc23983a1083a))) (q (q (w 0x6ec0c647278c4a 0x1ca629c874e8377 0x124418e8493138d 0xafc15d818c863b) (w 0x5a45ae431d863a 0x13044ac878e8e5f 0x75e0f981d68e63 0x6140c4852f17ed)) (q (w 0x14cc3a986210316 0x1bb20f9c4930922 0x2bf2376c18b04c6 0x1cec34c473594f2) (w 0x2ca40b1806f02ba 0x1f740c4818b030a 0x1efc39a87ea82bb 0x1ce6298852f0e6b)))) (q (q (q (w 0x295423982ad0e11 0x19f433d85e30c52 0x1f3c225815d129e 0x2fdc29a87bf0986) (w 0x1f7424984970922 0x2ca43fc82ed0fe2 0x1db40c4818b030a 0x5760f98b910fda)) (q (w 0x7cc0ae86210dd9 0x1a620aec4930922 0x58c03786df04e6 0x5741dc847902b6) (w 0x1db43fc8b910fda 0x6145948799090e 0x1fc43ee81890316 0xb04215801080df))) (q (q (w 0x1ce4326415d8162 0x1f7424984970922 0x1cd2037c7f100de 0x1bc3a985390a6e) (w 0x1fc43ee84930922 0x61602c8af680df 0x62616b80291081 0x74449182ed0199)) (q (w 0x1c45c38bd90de2 0x1a140b182371986 0xee4020809b0de6 0xe2c0148189108a) (w 0x1b1c1e8418980ca 0x23a20c5c38b00e2 0x8de1e581f38636 0x8e427f8ae30cb5))))) (q (q (q (q (w 0x1c1c25a84e305da 0x744160854b0e16 0x8dc5ec86f30772 0x2a4c1e583d107d2) (w 0x8de0c586f105ae 0x1bf41b381890725 0xd6a243c0b7046e 0x8dc1e3848700b2)) (q (w 0x1bc66180b705ae 0x102c0c48394846f 0x102c0ea82370dfa 0x3a415c4189846e) (w 0xb408d41d59042 0xa8433442378046 0x1a340a7875e8573 0x1d406686190182))) (q (q (w 0x1bc1978387148a 0x1e1c448876e80eb 0x1a7403a40cd9002 0x205429a85d9019a) (w 0x194013812d0772 0x5e41b3804100b2 0x2bda03ac3670726 0x22ac27683451882)) (q (w 0x214c0378075027e 0x26c0c581790a62 0x1d6423840b0312 0xd2a066c16b0ccd) (w 0x4a406d80cd00e2 0xe2c038414f8716 0x94426082ce868b 0x10dc334877f0ece)))) (q (q (q (w 0xb042a589010946 0xd1442880cd01be 0xce41f483eb0766 0x2cd41e883cb0636) (w 0x54417544879526 0x19a41dc82510bea 0x190425a84a311ca 0x334160854b0056)) (q (w 0x53c09f88ab046e 0x187c30d859511fe 0x2a4c1a283e9090e 0xc6c19c805907d6) (w 0x2cd41e883cb063e 0x12460a8878a890f 0x4fc45582370725 0x121c2e7856b029e))) (q (q (w 0xf441f58b3500b2 0x8bc550414f8796 0x23940cf822b0642 0x1a541a583b902ee) (w 0x15ac0968041068a 0x2bdc2e485d90b9e 0xc864a5830a82ef 0x205417285d905d6)) (q (w 0x13d434a80390422 0x92c0b7818d04a2 0x87c33489d70772 0x12fc4748bd101b2) (w 0xb042a580190946 0x53c0bb8af7068a 0xc7c1f583e90672 0x2cd41e583d10636)))))) (q (w 0x62404d80751526 0x1bc423840b016e 0x1d7a01cc0bb0033 0x22aa03ac7310982) (w 0x128205dc13f046e 0x1642de835f0046 0xd980de 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915171187442776304508942),(1,31738066279019207557824551),(2,69823878793458374996631666),(3,5829734127279257632800),(6,8377647825138995449960361045000223),(8,70125667499463421895819379),(11,102816619585687),(12,950373333110866071),(13,60452784991333714511380620),(27,13893214353),(28,963886332626845847),(30,69521278372114502424944672),(34,8523364149784292212851),(35,995415378846400626),(41,193138595101796551330933891078),(46,129205167079583),(52,129207784399018),(54,1277980),(55,229),(56,102816619053134),(58,12483526717),(60,571996912733853104283539791986),(62,2535548817783202240660741470543901),(63,102816619552880),(67,52174511276858908223245567086349860904),(68,788217349924118560),(70,703177750965524787600633831443),(71,13577312604388663361575),(72,1072111387911702669827462397966),(75,8412539555311223431340),(76,85770296361021),(82,963870386419859479),(83,37781108803955435071840278),(84,7464206541237453734074509424951330),(93,990903529056141345),(96,96718677764131256539545629),(97,14362239088),(98,1292637001266692128),(99,8523413693231168676015),(102,8117274542246364086417),(103,12148154512),(104,517286689366230118061172669833153459150879),(108,7822351841238105399441),(111,8043618172539943247899),(112,129207784546474),(114,2535585955985303143781221217329166),(121,986406526565720217),(129,544759510679549847462653173908),(130,990912328102273183),(131,15637995687),(133,71946493676246668789299004826024402958),(134,126456051933263),(135,118210050777247),(137,896306371543924372040243961903),(138,1441204661343617056),(139,127007485706326),(142,981897974974750798),(145,842268247806033966),(152,102816686727334),(153,968361341395083409),(154,720663361889681553),(160,842273745968218226),(161,119857371389982),(162,711654510548230177),(165,10604445729),(166,2398346971400487780369),(169,10470228001),(170,34156139369243294849949728),(171,10470162465),(172,1058466323385000050),(174,1044953323332116595),(175,10201727009),(178,100615985537177),(182,1026919682966675601),(188,1753174),(189,7708211984171665776226566818062434),(191,14905419600110310195234),(194,113810057846817),(197,963886332627083447),(200,113811266068653),(202,255045873673483133110347685906),(203,10847144912192706764806),(205,8338910223695779127410),(208,309512515282083773737479692314),(212,747786512751789650465547075598),(216,1058442131243597990),(217,129207784415402),(219,1058470170803470504),(221,8597209658031483486350),(223,6420241644757493858444),(225,1026923531123024026),(226,977368534273679392),(227,102816082534461),(229,968391028141899890),(233,1342104577880981547),(234,27506087995559712257204246),(235,1342132619454136363),(238,1058442131310518414),(246,70730241089731879131857010),(249,963887432138678447),(250,309520072249192106574746091552),(251,3166841946426044110890936057734487742502641690),(253,1878051628255952970),(254,8633913931764177690667),(257,37782879876059936313393181),(258,2398324453952106733582),(261,32040223802814887383883816),(263,37782879758955350617096239),(266,1059696320886729280101571313679),(272,16617317561419301641822435184342130694),(275,792729752825872427),(276,9002857884217955819673),(285,968370137822928929),(289,2271877479334687806636249575604240),(292,12148154542),(294,3691708065215589379378009461702673),(295,100617260572822),(297,411078048925822023393198867443441444667426),(299,571996610391591634844800704626),(300,11289920815357093109778),(301,7018003432872599576237763172302874),(302,100617462112370),(303,102816485367922),(304,102816619585650),(306,842273197286178931),(307,6863017558368784269427),(308,34712057819312087065511462699363766470859855093794),(310,68915708536074926610923634),(313,10671595665),(315,19647258430245742634549270),(316,63140865383266934065693321275441217602),(317,8523229028602338467990),(318,1040455772025577647),(319,14508844018487257410486286),(320,96217939026070),(322,8523224525002308313241),(323,13893214350),(325,2535541388329872973888874172645402),(330,37783211921946417352228890),(331,1035946126091075698),(334,19647258389713345988214801),(341,120409074057391),(343,69521389070625237620080840),(344,788217906391629969),(348,68312352552513622515048562),(350,981870487116668955),(353,981870484969185307),(354,96722736381154319414001696),(357,1558330689396105298),(358,73753035258635561605455986),(362,747768377314694175176274599974),(363,126458199785502),(364,8486484176285388226592),(365,124258908258418),(373,777497074875284440977139712047),(377,13892706368),(381,15435522103),(384,103916332548273),(386,1017933926738837618),(387,968361341327909006),(395,247614909629780805311978291224),(398,8523359645636184432812),(400,11806699912678475268128),(401,12550627421),(404,120410416210060),(405,27506087995559712257204238),(416,8412710711340798935190),(417,1058470167917543566),(419,1049459124130234482),(420,1292566082363932698),(422,39216931959250222242361188026669957256),(424,57491443542417847953778846112267059206),(427,896368328807712184897381187660),(428,1032479775902164654429017956383),(429,8523422703179605336206),(434,129207784661199),(438,2292159902540046309893472935878690),(440,199018786078797),(445,12765583798204147130397),(448,113257281757248),(450,27808651527870649867649038),(451,9664077871),(456,114856586867443558987186241),(468,8671010171516301705330),(474,1558361475721682970),(475,2398346975798534291481),(476,1425454),(478,309519467786282299260091490318),(479,4612208486017445355549),(480,12470512451469814947858),(482,118211795902578),(483,120410819158130),(484,120410953375858),(486,986405979695562867),(487,4685689757393953241241532473016346),(489,129204428857489),(491,8043600154838469697559),(492,126457663111265),(494,12214255649),(496,1032495794575179479080858001434),(497,104576031409769848825667615),(498,8486484176836486152307),(502,85769423691809),(503,12765556771658043711519),(505,96768432914478),(506,539789007449265794708884676622),(507,73752592532275843088703636),(511,126456052187152),(512,1053962167894270027),(514,986406528108871734),(515,15436529788),(516,8117414156033902870561),(524,927838289792172168),(528,113261577363629),(529,94905288935630121780789279),(530,1035913683047817277),(532,1026940026482163865),(540,12765583798203610259485),(555,8375673092609590755485),(557,12987070831177367224352),(559,2028478672963555933725056765018140),(560,8412701701392563765405),(561,1062978720179241074),(563,126456320933946),(564,986407080079573106),(567,12214255646),(568,16443154546),(571,986406529652744306),(572,20771479611373918284407259527203119136),(573,194621209362531),(574,19647110820264355939172366),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(580,37782473903561930608689177),(584,61579160985631),(586,927828391099752463),(597,128105655492774),(598,37782916774043986778521632),(599,128657223237738),(601,927828392173494287),(605,1621353597059530792),(609,1099002568590942322),(611,23878683261842879380979743),(613,1445706064028385354),(617,14698537105),(618,129208053096635),(620,134155586125907),(622,856725237389422652494229135419),(627,1860004240370647054),(628,309519165923766794971609792538),(630,1026941125456887965),(631,127005875372207),(632,277331515939561726010775109666),(633,86745039536134485736423450),(635,15906717868),(636,15906472108),(637,122408351372412926619615298),(638,11745468561),(640,8154429267762761384050),(644,12987192428367373336655),(645,12215115830),(646,1445724207648178236),(647,4612203982417885093917),(648,134705409843314),(649,134705409581170),(650,123314123386405015691821122),(651,124808731189362),(652,134155586912370),(653,134155586650226),(654,134154512908402),(655,16443416690),(659,8276094665860160089353458796740640),(660,986406529451376754),(661,1017928977057505394),(662,64475265903537215234865257122017591328),(669,1751962934055714870),(670,990894732963119137),(671,129207314825423),(672,896325414855913103338613989455),(673,34155069282441135797829663),(674,569508637291333108608163766304),(676,37782916774041237999403034),(678,15053052125886106165314),(683,113810125070481),(684,8597223188624259342489),(685,14698537102),(686,1769950939722170374),(687,14020088509750529499165),(688,40543766306322926686809543506871648285),(689,1823994135250616326),(690,1842008533760098310),(691,15089887040847405711394),(692,927827290380279867),(693,3514655),(694,3547451),(695,1035896640617816155),(696,981886980864598043),(697,11142342363015744405542),(699,1058448729051447410),(700,8634004010904221769771),(701,765690009562390577),(702,66497783087353573571510412),(703,1558361475654434842),(704,3318043),(705,1062970472096981132),(706,3416349),(707,3514653),(708,3547421),(709,3121439),(711,1040449725315539089),(713,34155069282443883503108113),(714,3547423),(715,129207784562863),(716,8043618185727237677083),(717,14794739135668052885538),(718,1801502529956790326),(719,1040432130981044275),(720,390660774542806199975480254115423709274138),(721,3186983),(723,1271288134118283426971757827006145081196797986),(724,842273746773524594),(725,8671010163818981802098),(727,3350827),(728,70730646913602292315185184),(730,1058448728514699406),(731,3481903),(733,3547439),(735,282280554095039643588122443794),(737,12322780866295170981919),(738,3383607),(739,309512515282083774287235506198),(740,3383611),(741,122406174417886809864421391),(744,3121467),(745,1035941726299537583),(746,115461003321458),(747,37782326473739374294351901),(750,11812429870),(753,3547457),(754,1022604971449958754996294475818),(755,127008761045161),(756,1058470170870636714),(757,14647165200672710262850),(758,14362239040),(759,14942313105852063088706),(760,15052993570294320398402),(761,1026940025743589527),(762,1657453312712900655),(763,124259244089458),(765,3383631),(766,23879015370789649801011222),(767,1062978720179503218),(770,34458075608697675058839570),(771,10671480878),(773,3383639),(774,117657945636953),(775,986407080079966322),(777,129206173704365),(778,777500097263769101223275757627),(779,2842945),(780,1441237650182111264),(782,3514715),(784,1044962122311065775),(785,69520134538887693346340978),(788,3514721),(789,37783211994004011390222362),(791,8338914727845095194738),(792,8486340044054076768371),(795,8321900591),(796,113254932553775),(797,837770147146154099),(800,1058472919716937842),(801,124257364779122),(802,15772278929),(805,71633466912552109795049504),(806,1099002566443196530),(807,846779546565165170),(810,842274297670320242),(811,32342381650910976496230442),(814,115461271756914),(815,35365286459720864111280180),(816,1017928976990388338),(817,120410953048178),(818,842274297670189170),(820,1017933376915914866),(821,708167594758010030823435526176),(822,1012721393541574235948188950542),(823,123617277192009961460531234),(824,512550096525354522710328467478),(826,3416445),(827,4612172457219889520669),(828,932341340804661275),(831,3383659),(832,123314123386405014953541657),(833,8670816494190054449266),(835,8412701704137785655410),(836,124257096343666),(837,1032495794575179479632694444058),(841,7708172341677700124820318760296474),(846,1058472919582457970),(848,15436791923),(850,126457662562382),(852,8670956114024571551858),(854,986406526565662834),(858,8486344547653704138866),(859,986406527706718322),(862,126456052252696),(863,127005875372078),(865,968376736504078450),(867,986405980031377523),(868,120960977641586),(869,119861331779699),(871,103366643867762),(875,571997215002210520882378014834),(878,842273747041992818),(881,1058473471284396146),(883,846779546565034098),(896,124259109847154),(902,55915217450096557952253966),(910,126458468417626),(912,1058472918575865970),(914,62568626423976765698785326),(915,4594123671356724958304684588397862394318290969),(916,12214599767),(918,96722588789153246367678496),(919,113260503490713),(921,27808651527886044909617183),(923,113810192195726),(926,932333094467453073),(946,7896044216647773003834),(988,126458468679770),(1020,98967590600828),(1021,128658296979562),(1033,11585037196439035723823),(1034,3383583),(1037,3732416480631746550397719739105311),(1040,10551947470165694996502),(1041,8117414155484147163281),(1043,837722313356206107),(1045,3383599),(1046,8486484160886587252763),(1047,29319845736439718850330655),(1048,1035907086716551265),(1049,126453501706337),(1050,86871083065374),(1052,33853022344527157685223464),(1053,15436529776),(1055,19647258394225192691089440),(1057,1059731987518848873676346228762),(1058,127008023109834),(1059,1695942),(1060,13893189807),(1061,34156139382775536758947882),(1062,15503909071),(1064,1695899),(1066,15839617231),(1067,129206509478030),(1071,11806425149669892284448),(1072,981870488190722141),(1073,2482463),(1074,85769423659067),(1076,103916131229862),(1078,79172421296192),(1079,10551947470165694996494),(1080,86441775180659589822799886),(1081,11142315338119512449038),(1083,86871082803233),(1084,968374535870169230),(1085,1059731987518848873124778450970),(1086,27808651491859996669722653),(1087,14508844018487257410519054),(1089,19647258443765338347929626),(1091,19647258394216945615552526),(1092,856720401243413320762238025787),(1093,126457663111246),(1095,14362984534),(1097,932341340871843994),(1099,3121473),(1101,3383643),(1102,29319845736440270149992480),(1103,2842939),(1104,3416379),(1105,2580767),(1107,1026924631440031901),(1108,34154552733070276633559054),(1109,10604478497),(1110,14362787904),(1111,117659959279646),(1112,282280555164973319511150526504),(1113,14362787964),(1114,1040432131183337622),(1115,113810192195741),(1116,11806425149670160793647),(1118,96218006151322),(1124,12617998514),(1126,102816283885727),(1127,29319845722916825407553568),(1128,96217939001494),(1129,102816082550934),(1130,932341340804694166),(1132,19647258394225192422604814),(1133,3416411),(1134,127008023109774),(1135,118211393167502),(1137,1044962120432017583),(1138,1040432130981970062),(1139,1040443126635159694),(1140,963884133134033071),(1143,11806479192865420779552),(1144,19647110820264355939139598),(1147,113812004274351),(1148,14508844000472858901004302),(1150,8486340030308973068315),(1151,3481969),(1152,14631010397),(1155,19647110820272602746191886),(1158,2974017),(1159,981863891188064346),(1160,37783211921949166198521888),(1161,100953939450947229094297614),(1167,2170465435547780508135207559380998),(1168,11142315338119445266446),(1169,19647258394225192691040270),(1172,15772434587),(1174,103366643802269),(1175,15772434575),(1176,13825605729),(1177,8412557571358597644445),(1178,1058448728581857422),(1180,118211393175753),(1181,3481963),(1182,32644945066126123295170586),(1184,96218677321870),(1185,96218408771726),(1186,842272098311438490),(1187,3416427),(1189,95667175825457),(1190,79169199677487),(1191,14020088508102268911676),(1192,972895730905194646),(1197,15436529760),(1203,837728358858350635),(1204,968387731620356250),(1208,1035928531555958934),(1209,87971601793169),(1212,119311374598343),(1213,15680295474736128606282),(1216,120410617782426),(1219,824246153520562329),(1220,14765744338),(1221,11806479192865420607517),(1222,986391685037965471),(1223,13356005721448725102666),(1226,103366643802266),(1228,10551803340134145040406),(1230,12765709902292852490266),(1231,29319845736440270149648410),(1234,127008761110697),(1237,32040223946947669793529928),(1239,720662261774008456),(1241,1035941176207614049),(1245,113261912268854),(1246,309514329630174497402702397472),(1247,113810125045910),(1249,13893189777),(1250,120410617757883),(1252,15839617250),(1257,114859759342597481028821024),(1258,8486331036855090659496),(1259,15772434639),(1264,13825916982),(1266,15704367200),(1271,96718234826095207838384153),(1272,109962371203209),(1273,14206428078128464511811598),(1274,11585118260681968443421),(1275,309519165923766794971811274812),(1277,534855082268526168386226962446),(1279,4612122915974116933661),(1282,15436791990),(1286,14020088509750865256508),(1289,6715317473095985897526),(1290,29319808829428677921341469),(1291,927827290380312637),(1292,282280554205729115229634494482),(1293,11806353092076122865689),(1294,14020088509751939129436),(1296,127008761372873),(1298,972895730301067417),(1299,129207382007995),(1300,129207382007965),(1301,15436529779),(1304,309519165923766780676683456544),(1305,1058448728716075162),(1309,129205234262173),(1314,1026942225773822109),(1316,8560329705972183711912),(1318,127008023060630),(1319,125358889951436),(1320,14020088505352482938909),(1322,11806479192865622130720),(1323,11806479192865622065184),(1324,100065222598710),(1325,12214992950),(1327,65288746528717261354746001),(1333,117269494144196338226946082),(1335,932332544577454225),(1336,37781330205425513064038426),(1339,8412701696994047139994),(1341,127008291610831),(1342,127007486197961),(1343,122407096840658888262115334),(1344,123616834470152191827386402),(1345,10551929453568162258958),(1347,122105197422654854925770786),(1348,1058459725644292241),(1350,102816485294234),(1352,1058449279075868826),(1353,119861331804371),(1355,819738702581866553),(1357,10551947455322220896270),(1360,1441255788969852960),(1362,309519165923789295375412863002),(1363,10604380190),(1364,19647221500734295821754394),(1365,103915862720668),(1366,103915862761628),(1368,1035946125889749142),(1374,1040432681274695830),(1379,15906611372),(1380,1040455773166624934),(1381,120407261962385),(1383,8523413693780991590574),(1385,129204025663563),(1388,9003047054645235482792),(1390,1040450275608436886),(1391,463043377573595008880301309966),(1395,13825351744),(1397,118209782366361),(1402,1687616),(1403,10604380193),(1404,10603847710),(1405,13825720350),(1409,7600896314770914394139),(1410,837756402579406875),(1411,12987070831177165439005),(1413,119861130215514),(1414,927828392241012766),(1417,927828388952268815),(1420,986391134678106271),(1421,96768768688283),(1423,927843785403801658),(1427,9664602176),(1430,1040455773099507878),(1432,102816753819818),(1433,101716571013289),(1434,121510666354899),(1435,842269349196808334),(1438,87421577068602),(1439,837748703112208442),(1440,102264245854266),(1443,119860592648282),(1446,13825220672),(1448,986391685037899935),(1453,127008760971369),(1454,1687696),(1455,981897976048525402),(1456,7969961829223346978968),(1457,102816149790865),(1458,120960977551517),(1461,12765628834750780792858),(1462,13355929156955920621615),(1464,127006881996969),(1465,1002758937318736161087940681743),(1466,128105386918038),(1470,1053959970750283865),(1472,968374536943952026),(1473,11812593830),(1474,86867928801310),(1475,1058472916629209118),(1476,129204831371294),(1478,7600878300365559554063),(1483,11843372707404541820988),(1485,13892935822),(1486,11812593819),(1489,824246703410593945),(1490,1053967119656853683),(1493,8634098664021563957402),(1499,124806650757288),(1500,8412557571359201657000),(1502,113262180704314),(1503,123615100178952994213257234),(1505,68915671624569631903293594),(1506,842273747780321437),(1509,15772434607),(1511,1040432681274720431),(1512,1695915),(1514,126454440845342),(1515,126456052301854),(1516,1040418382992457758),(1517,124806986391724),(1522,981897975645864011),(1523,264946977058585753522872246294),(1529,225322920576877649162462814222),(1530,98967590600800),(1531,1035926881885814886),(1532,113258020085857),(1536,11806425149670160719904),(1539,197919140020263),(1541,23878056036510077672480790),(1544,968376734893449369),(1545,1067481765285863566),(1546,10551893420373096783894),(1547,123315045737123898500644930),(1548,87971601760401),(1549,824254950418817166),(1553,129758144454826),(1555,91281500151093737711550502),(1557,85769423691837),(1558,981870488190181403),(1559,1053944574902657067),(1561,8043708243427744768027),(1562,100615380738087),(1568,932333094333194376),(1569,6235720156976579199116),(1570,11806618804453869215776),(1572,770203506942509192),(1574,71334740847996841953042572),(1575,66196547657538609962229900),(1576,37782510941182860168790047),(1577,23878388113937700028153887),(1580,11585361481450796834863),(1581,102261091590202),(1582,1053955570891857998),(1585,7859141725703172726934),(1586,2312442312143771848368405734817810),(1587,7416311779893550653582),(1589,1053962166686457949),(1591,13825949754),(1592,1026919682966642856),(1593,10551803340134145040398),(1595,128658296430698),(1596,15772278959),(1598,83570400698401),(1602,927827291655610446),(1603,85769423954013),(1604,963853891463290969),(1606,15436791932),(1608,128656685768782),(1609,111229809408576032768532528),(1610,14020579451587936239676),(1611,8154384211972057055372),(1613,981886981669904411),(1614,127008023109777),(1619,1053944575707963435),(1620,15435980912),(1625,15436054643),(1626,129207784521915),(1627,792718756300308616),(1628,79173159624801),(1630,1035941171577012321),(1631,1053955570086527073),(1633,117658348314654),(1634,128658297241706),(1635,14698537119),(1636,963853890657984601),(1637,114856586921469712085499964),(1638,15436791920),(1640,87971601817750),(1641,15772278943),(1642,1753203),(1643,968374535937319057),(1645,100616052662425),(1646,127008023109791),(1648,128652525052010),(1653,6752314571529672384654),(1654,87421510402193),(1655,6752224488540732620824),(1657,56825306493165181198278796),(1658,113260301500449),(1659,1035914782559707169),(1660,7416311777693990502540),(1667,842260002139545633),(1668,97019654687312215718232095),(1670,544757697290793402271590973580),(1671,13577312604388730609711),(1672,777488611213829415970521333810),(1675,1414215499172503602),(1676,1040432130646196270),(1677,1032512722968162813316231036954),(1679,12765561280206010277919),(1680,27808651527885493341773846),(1681,15435563063),(1682,15436529728),(1683,128653464518689),(1684,119857371365409),(1685,103366643785885),(1688,282280554095039643588122443799),(1690,859185701154617269142688104474),(1691,859185698018648258062359674903),(1692,14832845001),(1693,8322293839),(1701,95662813470735),(1707,1179712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a0a7c2fb08cd 0xe601c816f8816 0x5de01c80b302f1 0x19c0f9855b0795) (w 0x1aba0c4c0390166 0x322435886bb08f2 0x183420d8b7d0eca 0xe1c5508d5683e7)) (q (w 0x11cc4808a6f0242 0x184430585e30c4a 0xfac09f81f30806 0xf2c59a81390046) (w 0x331c4288393064e 0x2b41d9809b072a 0x62c03183b902ee 0x62401c8cd30166))) (q (q (w 0x133c4868a5682ef 0xd3c09f89e50fce 0x18c42883930272 0x7443f187810472) (w 0xee4059818b0ed2 0x334c0bb87e10312 0x2e605c81778072 0x2e20c4c3af07fd)) (q (w 0x14e428540b982de 0x2e4057817702f2 0x14e40bc40398072 0x5be03187368173) (w 0x5de4ad81891075 0x47a0c5c0390819 0xc920f9c03b192e 0x1bc214421180de)))) (q (q (q (w 0x636037818c843f 0x291211bc06f149d 0x1bc5dc424b80de 0xce60378bc2864b) (w 0x1a1a1a0c06f0681 0x1bc53b434580de 0x9b6037826c8697 0x229a1e8c06f0dad)) (q (w 0x1bc63843e980de 0x100e037893287ff 0x17ca04bc06f012d 0x1bc1a6441b80de) (w 0x10a603784ec869b 0xea21adc06f06b5 0x1bc0e143a980de 0x1603780048387))) (q (q (w 0x5b2230c06f08c1 0x1bc0dd416d80de 0x6ee049811880df 0x17c4243c66f0611) (w 0x8cc33985d904d2 0xc4c18883ee84d3 0x10ec33c86f487df 0x124e189831107de)) (q (w 0x1de437a81510f2d 0x12861d08796892f 0x1e7a260c47f159d 0x21343c844ed8742) (w 0x14e43c9879f0742 0x18ba27ac5370f36 0x1e5a2dec47f0e42 0x74455444f589ea))))) (q (q (q (q (w 0x3dc45587610da6 0x1de406d80fd0202 0x11fc4eb45cf8f3a 0x1cf467789868be7) (w 0x125c34786d30d62 0xebc09f815b02c2 0x263c32485e30e5a 0x1de418a831105da)) (q (w 0x1e8c3cf84f50e8e 0x1c43b085f30f3a 0x1e5c27a87470f22 0x56e3c985350f36) (w 0x1e7a0b0c79f0942 0xf2429f45f38942 0x14fe2f9879102c2 0xca439582390b9d))) (q (q (w 0x14fc1b38529003e 0x1e7c0b085f30f22 0x2cc356401f8ef2 0xb9406d86e682c3) (w 0x1e7c25080708a7f 0xcaa250c4f50e8e 0x6da195c6f5092e 0x11fc34489a506d2)) (q (w 0x173e1c98790892f 0xc4402080630655 0x1d8400f87950626 0x173a195c7910942) (w 0x173e3c8832b06d2 0xfbc06d88790de9 0xcac323861d0876 0x173c3ce81d109a2)))) (q (q (q (w 0x1d8418983150622 0x56c00f87950942 0x1b4a189c4f50e8e 0x36c09f861d10f6) (w 0x2e0409d84930502 0x12843b087790166 0x56c3c8801f0f2a 0x1e8a0adc4f50e8e)) (q (w 0xc54188879d131e 0x186c49d8c790f3e 0x1d840ad86f507de 0x1e4400f87950942) (w 0x1cac03283130e56 0x7e2f987910626 0x1e420adc5310f25 0x14c400f431389da))) (q (q (w 0x33741898796862b 0x1e4c00f852f0f36 0x14bc3cd432b862a 0xdac1a543ef803e) (w 0x8e43cf443b949a 0x170c02786010122 0x1bd40a88311061e 0x1d1c3cb87790656)) (q (w 0x21341f7449389ea 0x124c3c8815b82b6 0xc3c2fe4493803e 0xcac37a81510622) (w 0x7a250c7970ef2 0x26c250879102b6 0xccc189415b8926 0x9f43cb85310f26)))))) (q (q (q (q (q (w 0x1d1c00f84c5090a 0xfbc0ad872b09ea 0x1941c787908627 0xc3c0f488e50082) (w 0x180427a87470622 0x1e741f7815b0e56 0xb1431d430f8626 0x54400f8abd055a)) (q (w 0x1e5c3bc832b0dea 0xfbc0ad872b033e 0xc4c3ce84f50e8e 0x112162c30f0bc6) (w 0xc5409687930082 0x17cc3c882c50136 0x1cac0cf830f0b2a 0x1bd40a8801f02b6))) (q (q (w 0x13d43a387790656 0x2efa00fc3ef0f2e 0x9b2022c01f013a 0xf0c108415b88ae) (w 0x2cdc546818c858b 0x335a0f3c1e70b6a 0xf9c1a0416782ce 0xd24094430f88ca)) (q (w 0xc4e25f86e28623 0xb943f3892d0131 0xcae00f836c862b 0xd0610883a915b9) (w 0xd041a4c3c5081d 0x1a240c643418752 0x10621b6c47f134a 0x63418981b50372)))) (q (q (q (w 0x1d9a0dac47f125e 0x12ca0dcc3f5070a 0x37c0dc8b1302aa 0x2e1c48088ab00ea) (w 0x146c25a813d0afa 0x6d40c184711492 0x13841b686610766 0x237428084d70772)) (q (w 0xd8c0f481e303d6 0x724494892f0042 0x198c23f834101c2 0x37e23f834101c2) (w 0x30ac40580f1000d 0x14c429c87590dce 0x3863b982e50f8a 0x7c0968b730251))) (q (q (w 0x6d613986e4827b 0x7ac34e847f0bd1 0x1a60f580688373 0x30ac095858b0aa9) (w 0x5164058707028a 0x4244e9837d09e1 0x1614615871f028a 0x262c0d7858d0cea)) (q (w 0x176430c86e51016 0x7e4383812b102a 0x20542ec8619028a 0x25c2084c7070256) (w 0x51c3f141458426 0x21a0a3c6e50e0e 0x15b41858309035e 0x51c05343138bc6))))) (q (q (q (q (w 0x183428440a78dca 0x29c38341478fc6 0x1c1c0a887e2814f 0xdb658281088683) (w 0x247a1bec15118a1 0x7c2b14385803e 0xea600f8564871f 0x17aa1f3c01f0cd9)) (q (w 0x7c2f743ef803e 0x106600f85f087eb 0x9e222bc01f0ab9 0x7c32f4279803e) (w 0x117e00f845e8927 0x652250c01f14fd 0x7c2d34195803e 0x13b600f84fa89af))) (q (q (w 0x11e2278c01f182d 0x7c03e4479803e 0x13d600f85ca80fb 0x1a02085c01f0215) (w 0x7c00644fb803e 0xc5e00f8316801b 0x1532284c01f0a29 0x7c0294515803e)) (q (w 0x7de00f81f680a7 0x168228dc01f0a4d 0x7c1104527803e 0x153600f87268443) (w 0x1e200fc01f04d1 0xb7c17181310402 0x1a2c18480db055a 0x9840cd878b01c2)))) (q (q (q (w 0x1f1466685390eb2 0x178c22584310592 0x202c22d86270c5a 0x1b0407d813280f3) (w 0xa4c09e82b30e0e 0xc841848a870a76 0x1fbc185852d13a6 0x3861fc83b90e3e)) (q (w 0x4ce24c82e50f16 0x1eca134c67f0a81 0x30ac07a8269109a 0x200c099878b01c2) (w 0x11d4225849908fe 0x26c06d812881c3 0x1b0c35a85770e0e 0x386070883b0902))) (q (q (w 0x148421b853f1419 0x112c295864d0766 0xd542ff88028267 0x19bc3c54269869e) (w 0x63423d81a70c6a 0x1fbc0e481df09a2 0x19fc40182e10e3e 0xb7c0f5846285bf)) (q (w 0x200a16fc4e104d2 0xc861a78355196a 0xb944ce80db05bd 0x1464290854f141a) (w 0x1ecc190889d0766 0x1d6441d8537159e 0x112c07086430266 0x226c31685950bc6))))))) (q (q (q (q (q (q (w 0x116c31386750c4a 0x70a03cc0791016 0x21343e240e181f6 0x1fc3ac85390267) (w 0x1e403f883b00f2 0x13ac0d782428387 0xb942aa830b0612 0x1e2c4ca83a313a6)) (q (w 0x1c844018b6b01b6 0x1fc0e187b31076 0x226c33a80790426 0x18b431286270bc6) (w 0x1fbc405844b08b6 0x3c415840798e3e 0x58c1f687070d3e 0x1e409f878b02a2))) (q (q (w 0xd540fd858c82c7 0x7ac3838803182a 0x1fc1dc809b0166 0x70c01581408387) (w 0x7da0e1c0710766 0x187c4c5830b0b12 0x1a2c21b86e50bb6 0x1b7417280db01ea)) (q (w 0x202c22581c30c9e 0x1e2c38f87ef04c2 0x70e1d98cc918fa 0x74a0fdc84d1075) (w 0x286c18681f1003e 0x226c23d85e30cae 0x10d42d786330c3e 0xdbc1aa84fb07ea)))) (q (q (q (w 0xcc406f82111006 0x105438f87ef0822 0x112c159841f083a 0x9cc622401f8932) (w 0xe8c30f869f0bc6 0xee44018355086a 0x7c05a810f0372 0x1d6415983c50766)) (q (w 0x70c405883b0896 0x1e2c63e86c11992 0x7ec3d9401f8592 0x7e66481c3003e) (w 0x7240e1c0f50db9 0x26c36789f30606 0x1ad40c781830302 0xee415686550c46))) (q (q (w 0x74e3c5814900fe 0x26c36780c51829 0x12cc0e98971018b 0x9843c583b90292) (w 0x1c1c3d9883b00fe 0x176406d84e683f7 0x31418481410487 0xac60808344818b)) (q (w 0xfc40c082c70a95 0x20ec11b83d11556 0x2c645a88a8d0222 0xd1c4c080af0272) (w 0x110422280290562 0x40433186dd0792 0x2a340b686b6858f 0x103419385fd0772))))) (q (q (q (q (w 0x2d41d1821f0d3e 0x1ecc16387070682 0x198c1a783670dba 0xac422289810136) (w 0xf243c587e30202 0x20ec36181fa8563 0x2134038883a83f7 0x304438342c78716)) (q (w 0x1e2c1f68c7d02a2 0x71c37242df8fc6 0xf6c1dc855f0aa6 0xe7418383170966) (w 0x226c020867316ba 0x2f4225843513f6 0x1fbc03c801f1016 0xb7c3f1878b07f2))) (q (q (w 0x200c1aa821106de 0xb1c3d9833701be 0x104420783b3078a 0x2baa00fc2b10faa) (w 0x7ec360883b04c2 0x1044163801f0662 0x7c20a8078803f 0xac43ea87e305be)) (q (w 0x11c4252854a803f 0x8b40b686431662 0x1a7c0f2805716c6 0x1ecc41d87e30746) (w 0x58c3f141c7858e 0xac43ea81c7082a 0x1384134843482c7 0xe7418b827907aa)))) (q (q (q (w 0x163446d86750732 0x2f40578707182a 0x112c04d83f90fde 0x1ecc40580b5017b) (w 0x20ec3f182df00f2 0x7c16381630772 0x31920e3c2b10faa 0x226c2c28435011a)) (q (w 0x311461585d90bb6 0xe8c34f82730dca 0x71c0dc880306aa 0x1b04159841d083e) (w 0xb7c2258079017a 0xee4405883b0fc6 0xfe43f7875902c6 0x1ecc00f87d50f16))) (q (q (w 0x167203cc2b1058e 0xad40e9859b0932 0x221c06281af0462 0x1c1c25982e50292) (w 0x2cc36783b90d82 0x1e4146807f0162 0x7c04d82c70f66 0xfe438f87ef0f16)) (q (w 0x1e6146814e803f 0x341a046c1251155 0xf40bc40bd81f6 0x316012855a807b) (w 0x1e041c9805910d9 0x319a0a4c78b06ce 0x10a443b814b030a 0x16c20a7c13f1156)))))) (q (q (q (q (q (w 0xee41c5807114fa 0x1904354897082c7 0x14a42ad806502c6 0x11140a4814f0032) (w 0x6618c8cc706ce 0x30bc6538a3119c1 0x10402c894b1246 0xee41b38443088e)) (q (w 0x1d41c188550726 0x64214821111d2 0x53c294838b00e2 0x110c22283c70292) (w 0x660628cc706ce 0x1dcc3bb8a310ee1 0x29ec66a41498ebe 0x21441e6414f8032))) (q (q (w 0x58e00c836707f2 0x844318803b0651 0x6423080390786 0xee201dc3671272) (w 0x1c0c47e8065029a 0xec1b38cc70726 0x1e1c34d880105da 0x58c0bc852f0ede)) (q (w 0xee0a784d30032 0x1e0434b829d0df9 0x2c9c5188cb2829b 0xb9463b8ca90772) (w 0x164013818505c2 0x13542238cc70726 0x110c00c86c7108a 0x212401d810106ce)))) (q (q (q (w 0x29443b4401986ce 0xee4f287e70db6 0x641b38a2b0a51 0x296a0a7c367108a) (w 0x5e42ad80590a72 0x66062814f0032 0x316515862f1409 0x11020a7c09b0259)) (q (w 0x3dc1a541638792 0x2b7c06d847c838f 0x1e3c13082ad0c6e 0x74e3bb8071009e) (w 0x26c0c7863711f1 0x13c0e986650caa 0x1f9a0e9c77700e2 0xee20fdc78f02a2))) (q (q (w 0x13c03841d383a6 0x4ac02089350772 0xa76130805c84d3 0x205414e82690e15) (w 0x81c06d83090bb2 0x78434186dd05ca 0xb240e941e18f1e 0x10042bf82da83a7)) (q (w 0xc2c11789350902 0x20543ec88db0bb2 0x4a415580250b1a 0x79417286dd01b6) (w 0xa943678bcf0136 0x9a60e9878f04c2 0x2ac43ec84010afd 0x16a445a87c903da))))) (q (q (q (q (w 0x176404d80a31136 0xb9406d830904ee 0x7640f082dd0dba 0xb0415f87f90d8a) (w 0xe2c13482ad0576 0x1c40e9878f04c2 0xbfc07d89448147 0xafc3fc82610d9e)) (q (w 0x74e051870b0576 0x7941dc8637107d 0xb9407d82e30392 0x74c32a86cf031e) (w 0x1e3c13080a30e16 0x4fc13088cc8147 0x28e05181fb0e16 0x74e07d80ef00e9))) (q (q (w 0x1a240b68cb90fcd 0x2004240852f1016 0x2e74015806111ca 0x4bc15d82a483b3) (w 0x136c1048bb704ba 0x137c2418941173a 0xac03088e5005a 0x2cc29a87c8825f)) (q (w 0x18447288010276 0x1860ec812f0056 0x1d74459823b0111 0x18407d87770f1e) (w 0x6bc0f78a1880c3 0x4ee29084d8825f 0x1e220d7c4fb08b5 0x11fc33041d992ce)))) (q (q (q (w 0x7b6248870683c3 0x7be3af81510de1 0x54638581510f1d 0x308a0fdc51f0a39) (w 0x9ec55e423b83d2 0x221c0fc855484d3 0x17644e9866f02fe 0x4b42c68675102a)) (q (w 0x9ee04e838e83f3 0x1d7a14ec913168d 0x2bda158c77f01d2 0x226c21b42c7848a) (w 0xb2459e897285bf 0xc5e1b0834a860f 0x104a190c3630c25 0x1f7a194c4110d96))) (q (q (w 0xd2e29b834199ee 0xffa0f7c1ef0ed1 0xd9e115822d037a 0x29321b7cb651155) (w 0x14cc1a083dd0162 0x6407b85010a5e 0xdbc455814b0496 0x5460a887e686df)) (q (w 0xc021c1ccf90421 0xcc066811f0126 0xd8462783828747 0x52c09f80330052) (w 0xdbc07b8af71156 0x2b2c0af43619156 0x3ce1b080f3027e 0x54c0ab80af0269)))))))) (q (q (q (q (q (q (q (w 0x3f41b0813f01e6 0x2bc60c40f386c2 0x4d609f815302ae 0x4fc668436184e6) (w 0x4d41b0815f015e 0xd8611c820e826b 0x10320f6c1ed0fc5 0x17c1dc436f878a)) (q (w 0xc0401280768707 0x3360198103019a 0xf0e058853707b9 0x1ec03980250745) (w 0xf0c20843cd8066 0x10ac1a08185066e 0x52c45583cd002a 0xf0e09a813f15ee))) (q (q (w 0x32411682490199 0xcdc5128411034a 0x1dc1d188510056 0xf3400980150786) (w 0xcc0a5842b01e6 0x4d409f8af71156 0xfc40698ad8819b 0x3104108830f0026)) (q (w 0x33469c82af006e 0x10ac57b88ab01e6 0x33609a813f0296 0xb0400881070c75) (w 0x14cc1ee80b1144a 0x3cc426804701a7 0x156400841a5819a 0xfdc1b740118582)))) (q (q (q (w 0x8446098388855f 0xa2414180d5055e 0x4c00a8207031a 0xac03980770d3a) (w 0x46c05d8103004a 0xcc06680f3027e 0x69409a8af71156 0x3241e640bb81a6)) (q (w 0x2ec0d28af7027e 0x35a064c1351156 0x34e009807b037a 0xc04106858300ed) (w 0xcc410880d3031a 0x33409f80c90822 0x24c0d28af70066 0x4d445580bb012a))) (q (q (w 0x8441048c4c8193 0x1dc0098015031a 0x324204802500e6 0x69405d8093012a) (w 0x4fc4558af70066 0x4d40a5842b026a 0x5401489ae8177 0x3e40b185290496)) (q (w 0x2bdc455814b027e 0x11c08f40158176 0x4fc07a86450066 0x1a741a540c98176) (w 0x3340148072819b 0xbfc17e818d0026 0x540a5813f0192 0xf740f58af70066))))) (q (q (q (q (w 0x2ec45580f50aee 0xd34198834080e7 0x70410f82110a6e 0xf7409f807b0712) (w 0x4c29e80950386 0x102417f82fd031a 0x540188185008e 0x2ec455803301ea)) (q (w 0x1cc27b8af70296 0x614023840905fe 0xcc07a80150062 0xc645580bb15ee) (w 0x1ce04982fd0231 0x77c0138c430319 0x3d457b803300e6 0x4fc05d814b1156))) (q (q (w 0x364196821080f7 0x4640f98047012a 0x310c0c682ff023e 0x1cc03d80310052) (w 0x4fc00a80f50066 0x2bdc455814b0176 0x2ec17f8d2a802b 0x10ac0a540319156)) (q (w 0x3d4132801480f7 0x297a00ac0bb1156 0xc40c680150162 0x1ec09f814b15ee) (w 0x52c45580f500e6 0x4c624813f0176 0x4fc07a8073031a 0x2bdc455814b0176)))) (q (q (q (w 0x22ac57b80330062 0xc1c05e81368027 0x4fc0a98157015e 0x57a00ac0bb0026) (w 0x54608803184e6 0xf42009c0bb0026 0x5629981c508ee 0x1dfc3ec89ff0f95)) (q (w 0x2cdc1dc40738db2 0x24e5b883b880f7 0x9b2057c1e70771 0xee205dc15b05fe) (w 0xe8466640bd8e42 0x3361e387008193 0x34e0928c51000d 0x1f2a063c0c70771))) (q (q (w 0x29c43f340d5904e 0x5cc10e40d781aa 0xd9c55e40d982ea 0x40e160828481e7) (w 0x86a08cc2310625 0x3ca08dc21d03fa 0xf3a079c19f04d2 0x167c211411f8136)) (q (w 0x20842c688a10b8e 0x47e07482ed023e 0x26c05580df02f1 0x45e0208116826b) (w 0xee209bc1e911c9 0x94c42f415b81e6 0x2dc43481ba830b 0x3cc0b6802b0066)))))) (q (q (q (q (q (w 0x17c0cf822b11ca 0x6960cf863a81e7 0x159c0ddc4fb0a35 0x23620dec399056a) (w 0xadc15a8197150e 0xe64110851a8383 0x70452a85e10c52 0x11422b838f0b4a)) (q (w 0x6c20e0c2ed013e 0x36c44141df830e 0x1b8c494834683cf 0x11fc06f83050542) (w 0x81e299874e83fb 0x3dc22083170589 0x886205863a8413 0x176431281bd14a9))) (q (q (w 0x149c04d899884cb 0xbb406e845d079e 0x14241fa81f881bb 0x7e61fe841708da) (w 0x262463984470a4d 0x1c7c3f786e5160a 0x9a6092804f0742 0x1ecc0e882391105)) (q (w 0x9a43d88b030ad2 0xd140bc426d824a 0x5cc2b9871e8507 0x17e02f835a850b) (w 0x1452144c44d10f9 0x34421142af9502 0x176c2e4889b0cea 0x13c2068c2ed0bb2)))) (q (q (q (w 0x143418442c58756 0x9ee04f827a860f 0x2ae04d80ab0505 0x1822141c8df0421) (w 0x15ea187c3c10752 0x8fc10543378392 0x295c600826b047a 0x205445085d90846)) (q (w 0x171c41083110b1a 0x4ba105c0e905da 0xb4452a8a570106 0x205445085d90846) (w 0x4be07482ed0b1a 0xd1e247848d0aa1 0x215a1a5c09b1561 0x149c095434d8082))) (q (q (w 0x87c4a8821086b7 0xe8e1ac85da871f 0xaa412e81990319 0x112c33843c1854a) (w 0xf3656985548787 0x42a1e7c2ed11b1 0x164a1eac5bb01b2 0x1a5c3f387e305da)) (q (w 0xf6e3b487a901aa 0x33c020870d04cd 0x26c5c18137045e 0x1882067c19f034a) (w 0x392067c0cf090a 0x1dcc176811f1a96 0x1cb2072c3a11016 0x1edc08e82ed01a2))))) (q (q (q (q (w 0x2d1c07287b30ec6 0x1cb468483b881cb 0x1f9c3f182ed023e 0x6963b487a90f96) (w 0x14cc4dd40e581ca 0x3960728207840e 0x47c1dc84b30779 0x1cb208fc1251016)) (q (w 0xe843db82ed0746 0x6945a38bbd023e 0x185c52a411f81ca 0x20841c68293133a) (w 0xe8440584f310e2 0x225c52a41a581d2 0x208409a8293192a 0x1edc17680e909e6))) (q (q (w 0x2d1c5de81a5023a 0x39608f80e51376 0x3543f381a10e9d 0x47c07287690f96) (w 0x47e1d08ca881cb 0xf4a09ac0e50d4a 0xef41c6828b045e 0x3a45ae83a11016)) (q (w 0x295c0f4857a8343 0xef41ac80410bb6 0x6843d987b705da 0x13c1de8d3a8343) (w 0xbb41d18a56834b 0x1ecc11c87b7071b 0x2ef40d083b9034a 0x13f404b41a1826a)))) (q (q (q (w 0x34dc5f341a582da 0x3a4092880309ba 0x34ec176844b0742 0x9ac69843a3977a) (w 0x15b452a88210846 0x8fc11e85e30b2a 0x31744a784ad0cfa 0x1eac3db811d05da)) (q (w 0xa341d187b10f66 0x4d609a81a1177a 0x6860ee8c1b0319 0xf0209ac135168d) (w 0x77460d8bf50576 0x19ac43783b90082 0xf6c105809b025e 0x13143f1852f0fce))) (q (q (w 0x1f7c3b4828d024a 0x1f2c3d487db01ca 0x14bc3ef41dd826a 0x108c11f88b08417) (w 0xab40e788a11036 0x171c18881d50b1a 0x73e176828d1042 0x12c1f18085061d)) (q (w 0x4bc421886f0c3a 0x13a422781cf0136 0x1c6414687e705da 0x1f2c3d483f90fb6) (w 0x14d40bc404b97ca 0x82c3f1804b039f 0x1f7c06a81dd0fc2 0x12e07281350ed2))))))) (q (q (q (q (q (q (w 0x256c02580e507b1 0x1b92025c0e50096 0x756582813586b6 0x776223824b06d9) (w 0x8fe5828c870211 0x131409281dd0412 0x4dc1dc41dd897a 0x7760ee8041009e)) (q (w 0x12fc2a381df04cd 0x7761d081dc83bf 0x153209bc057026d 0x30542a588150a42) (w 0x2934258809b053e 0x111c12584270662 0x1b0411f8a29098a 0x4dc1dc815d009e))) (q (q (w 0xe841ce87ef1016 0x774262812516ba 0x10447341dd8096 0x3dc1258887087e) (w 0x2e0c04d86e5045e 0x202c31d82ed01ba 0x67c25e871f0fde 0x67c13e82210742)) (q (w 0x92c0ea4221890a 0x1fbc38f8125088e 0x2c14643813483ab 0x4d63f7871f024a) (w 0x4d20e0c09d0381 0x13c25e81d50412 0x2ef40ee82210772 0x992110c3a10096)))) (q (q (q (w 0x8cc1188c15102a 0x1b0417689230382 0x1c7c3f78c2f1016 0xe840278499051a) (w 0x121431083b902ba 0x33545de81dd0442 0x154c2838d108383 0x886223824b03bb)) (q (w 0x154a11fca291605 0x141c12a83a9058a 0x4ac09482cf0012 0x49425e8221047e) (w 0x172440a87150f56 0x1cb42ed86750bb2 0x152a11fc7b705da 0x293429084b1053e))) (q (q (w 0x8842a984270662 0x772110c7b7088e 0x8fc1108a29190a 0x17642ed85c90cea) (w 0x4943db82ed0e5a 0x149419541dd8f66 0x32542a88c9308aa 0x188433a88ff096a)) (q (w 0x1cb41dc85db0bbe 0x1edc176847909c6 0x1eac0ee84850f62 0x70466a87150f66) (w 0xee20e0cbbd0096 0x1c7c3f7880b01ba 0x141d086e504da 0xf244c481fd0792))))) (q (q (q (q (w 0x1a241b581b681bb 0x6320eec47f134a 0x13bc5e7825d0842 0x238a0fec4bf0a8e) (w 0x7520fec1fd066a 0x3dc18b41d58742 0xe841dc804f026a 0x13c0ea86c90422)) (q (w 0x70406e81fd0772 0x221a09ac04b177a 0x2e0c11788cf07fa 0x7561d0880b05da) (w 0x3dc18e8bab179d 0x239c472822b03fe 0x111c23581d50082 0x2da0eac19f02f2))) (q (q (w 0x145c5e788b50582 0x49431081d51312 0x2de25e831b0632 0x18b41cc81f908e5) (w 0x248c11982310626 0x1fbc4058c2f05da 0x7561d0804f0e3e 0xc241f388a3010d)) (q (w 0x8c423d85e50bb2 0x13b449186330466 0x202c61784f105da 0x13c38f87ef1006) (w 0xee41d081d5088e 0x77409a833b016e 0x3740bc8499051a 0x21e0258bbd0382)))) (q (q (q (w 0x18cc2fc847b06ad 0x116422a84ed07de 0x19fc33a8c950756 0x317439685d90bb6) (w 0x1eac3d987b705da 0x7040ee80870f62 0x12c2188499177a 0x21c352811f010f)) (q (w 0xf242ea81a4816f 0x37605b804b16ba 0x1204182866319d5 0xd144c0846b02b2) (w 0x1041e482970882 0x1040d08b5c823f 0x148406d862a826b 0xb6c28c844104a2))) (q (q (w 0x21c06e80c88343 0x17f4193860e81bb 0x26041a7809b0836 0xf240928445068a) (w 0x69407b8268834b 0xee40648c5b0792 0x12c05b808701ba 0x56433a8c948193)) (q (w 0x26c223812d0b1a 0x36c581834502c6 0x1adc1dc40dd824a 0x17641858c01045e) (w 0x1ecc06e812b102a 0x3763b187b705da 0xee423c81590f61 0x1eac06d8b03023e)))))) (q (q (q (q (q (w 0xb3a08fc7b70ec6 0x94422385530ba2 0x130c16d81a10a42 0x1edc1e4848118ba) (w 0x15ac1a581288383 0x70409a83b9042a 0x1edc17680dd023e 0x4941e485d50f66)) (q (w 0x3243d781cf0ec6 0x21e0258087016e 0x67c0ef8137019d 0x149415784fe816f) (w 0x18842a884b50a46 0x1c6405b848513ca 0x176c33a87a90fb6 0xbb439685df11fe))) (q (q (w 0x21c3f187690fce 0x1b6c21d87e0816f 0x31cc439809b01b6 0x125411c8c150256) (w 0x205441580b70772 0x1f9c176872d0bb2 0x1da402581250fc6 0x82c66a80870f52)) (q (w 0x9bc4fa40b7810e 0xe7c1cd849308be 0x19d44a7855107be 0x1cb42ec85db0b92) (w 0x1f8c3f389e505da 0x1da421881dd0fc2 0x2b1a064c7a90fb6 0x8ec4c4846b0642)))) (q (q (q (w 0x33e1e481590d6e 0xc4c1508057044d 0x90411e8ab10d2e 0x1544256867d045e) (w 0xc140d08521088e 0x33c24089e50986 0xf243f187db051a 0x1da43f382ed052e)) (q (w 0x6941218c0080af 0xbb402b83b9092a 0x1ea43b481250fce 0x1f7c0e787e30192) (w 0x12c04380b70192 0x21e29989bb00af 0x1484488828f014d 0x26241668447000a))) (q (q (w 0x11a4307809b0946 0x29e40582ed0792 0x2de4c080db076d 0x29c21582370d82) (w 0x4941e4880b05da 0x15b468b40a78742 0xf4433e828f1302 0x148428f8551060e)) (q (w 0x11a430784a3059a 0x1aca064c2ed0792 0x3242158237016e 0x29c3db82ed18ba) (w 0x1014317847f177a 0x21c02b804b0792 0x5e429c89e0810f 0x21e02b8087014f))))) (q (q (q (q (w 0xefc22985070bad 0x33e22d8b46816f 0x2e206ec84d19a9 0x4961ee811f8026) (w 0x116a09ac01319a9 0xe9c33a862504f2 0x4a42c688150756 0x87c0c5838e826f)) (q (w 0x15d20acc211065a 0x224a028c05108ae 0x127410d418b90a2 0x6660cc83b88343) (w 0xee20d2c1e90771 0x8b41dc41c1844a 0x77e0f283b883ab 0xee20cfc19f0771))) (q (q (w 0x88c1dc405b80b6 0x19603283b883cb 0xee2033c0670771 0x9141dc41e9848e) (w 0x76e0ed83b883f3 0x68a0fec8f70771 0x25041dc41a38426 0x87e1098622842b)) (q (w 0xee2110ca890771 0x2ccc1dc42239636 0x89e5c183b8844b 0xee2115c8d50771) (w 0x84c4ea422d8c42 0x6fe10981be8477 0x6a211ecc1b0771 0x31e41dc41a98426)))) (q (q (q (w 0x90645e83b8847f 0xee2121cb810771 0x234c1dc42459796 0x9562f383b8848f) (w 0xee2132ca910771 0x224c1dc42679466 0x1fe03f83b884d3 0x922135c5970771)) (q (w 0xaac1dc42498426 0x25e04b83b884db 0xb52137cbcf0771 0x6c41dc427d8426) (w 0x95e10982568363 0xee2044c0890771 0x3841dc428f8ba6 0xa5e46883b881c3))) (q (q (w 0xee2037c06f0771 0x6441dc416d82da 0x43e08783b88323 0xee2140c2810771) (w 0x84c260429f9286 0xaae2de83b88427 0xee205dc0bb0771 0x1841dc42af862a)) (q (w 0x40e08183b880c3 0xee2162c3670771 0x62c1dc42c7858e 0xb5647383b88317) (w 0xee216dc58f0771 0x3cc1dc405f80be 0xc16009817881e7 0x2da187cbb71659))))))))) (q (q (q (q (q (q (q (q (w 0x72c0ac40b78a1e 0xc46139869a8397 0xc561de80410785 0x95e23f825701bd) (w 0x2e218bc4e10151 0x11fc13543218426 0x14cc146832104d7 0x21c3b4432180f2)) (q (w 0xaac05c432b8ebe 0x39414680790a66 0x13145ec832115ea 0x1ea2072c0790a66) (w 0x2bd404387e30a86 0x13145ec832101ca 0x2e2072c0790a66 0xc84637425784ae))) (q (q (w 0x14cc12b80e50112 0x2722072c28d00f2 0xf2c0c3831f09f2 0x640f0866904c6) (w 0x47c072418788fe 0x7860ba828481cb 0x2a627182f70151 0x14e40bc884d0655)) (q (w 0x2c7a12bc28d08ce 0x14e4233817919ba 0xa343b482570de2 0x1f9a12bc11f0ee6) (w 0x21345a6426386c2 0x1e418fc8ad0557 0x21a190c781051a 0x1e4190832b909a)))) (q (q (q (w 0x2a9a196c53902f2 0x14e40bc807905b6 0xcb458682570112 0x1c1a16dc2570112) (w 0x14e40bc82db0656 0xc8412b80790112 0x260406d848885b7 0x32421582370d72)) (q (w 0x2134025862f0792 0x5e404482fb0dfa 0xb6c4f287e70e52 0x39412b8533051a) (w 0x21345fc404b8642 0x22629c817900f2 0x224107884d197d 0x95c11c853902f2))) (q (q (w 0x1e4072804b0642 0x128c28f82cc8113 0xf24356860f002a 0x1b9410187d50c5e) (w 0x21c38381c504e6 0x14e40bc884d0f66 0x200c617820f129a 0xa3403c80891016)) (q (w 0x12c19082570a66 0x98c3f0401581ca 0x39402580150fc6 0x5608f832104ae) (w 0x142a025c32f0421 0x2f4468c4079802a 0x152419b84ac810f 0x643e8882d0896))))) (q (q (q (q (w 0x1dbc40082ed09c6 0xe0c41940898f0e 0x14bc3ef87030112 0x22611f8c771952) (w 0x1f4414080b700d9 0x14bc059876f1002 0x28ac04480190d42 0x8840e586aa8113)) (q (w 0x295422d8a5b017e 0xd6404d85db0c4e 0x2814202874d062a 0xbb4377874f0112) (w 0x543a287430eba 0x108c0458d1e8193 0x242b6889b00a6 0x253c437867d0ce6))) (q (q (w 0xf0c225824d025e 0x1d5c062874d0b32 0x2241c580c90902 0x1d3c3ac87510e1e) (w 0x1d0c3ae82ed0dde 0x1d3c39280150e8a 0x2cfa004c0150eb2 0x64404b405382da)) (q (w 0x1dcc0298768812f 0xdd419e825a80a7 0x26f40fa84ad129e 0x243c22580e90516) (w 0x17642ed889b0cea 0x32e44368a5705da 0x12b2062caa70716 0x112c1458a710992)))) (q (q (q (w 0x200c3ea880b0ae2 0x31655380c50f16 0x106413b80450d71 0xab41608377089e) (w 0xbb440d84ad075a 0x27943f380d50d2e 0x1f8c38c87db0f96 0x2a9c02980c50f02)) (q (w 0x1a2404b822f02da 0x22411f84810032 0x14e03c80098012 0x5c428f84651a19) (w 0xe405682a10a3a 0x8ac180816d03aa 0x25c017802306be 0x1a241c988510482))) (q (q (w 0x14c00c823f0902 0x26044800900ce 0x22011c0d114ad 0x25ec2e6405381ba) (w 0x92c21e8615069e 0x11d4128807d0d9a 0x147c1e380cd0a3a 0x19e3a8870f0636)) (q (w 0x17a03ec01514b1 0x5e4069874d00ce 0xbb403e838311ba 0x1d643a187450eba) (w 0x14c13587570e9e 0x5423780150012 0x1ddc003876680a7 0x24043805280bf)))))) (q (q (q (q (q (w 0x4fc0c5400980ca 0xb1c5cd83f280a7 0x8f409a8689031a 0x14c2408af70706) (w 0x5400483dd047e 0x2bdc07988aa80a7 0x541ee8013027e 0x181c14f826880cf)) (q (w 0xf74029819f00ce 0x2600a8009027e 0x18b2029c1f708e5 0x2b439e40678232) (w 0x22dc09f815702a6 0xd643a6407d827e 0x295c50285db080a 0x1d0c515875d05da))) (q (q (w 0x1d6411c86ef07ba 0x21e00480150e8a 0x22606e8213030d 0x1d72043c009010e) (w 0x21c3ab8479002a 0xf743a887430e8a 0x1d3c00480150eb2 0x14bc3b74087802a)) (q (w 0x3162978786812f 0x1f44400844b0045 0xd94654852f0472 0x1c0a011c0090906) (w 0x8c10540c98a5e 0x8e04b80c50192 0xda41c980591681 0xd2414140978ed2)))) (q (q (q (w 0x26c42b80d1846e 0x1dfc01e82f30786 0x39637987810f1e 0xda41c98059121d) (w 0xe4c02c8cb881e7 0x64079838d06d2 0x532079c0090472 0x1f9c176839300b2)) (q (w 0x3941b480f301aa 0x8c04b80190012 0x26c02080d081ab 0x202c3ea8315077a) (w 0x39401e80d50fc6 0xf604b80230032 0xf437e89c31069 0x23c10d403d86d2))) (q (q (w 0x164426d85b709c2 0xf5443781c90cb6 0x1f6442b804117e6 0xd7438588010fee) (w 0x13840aa408f8472 0x23640e4849d09b6 0x1f4442b80411246 0x176c176835d06b2)) (q (w 0x215a068c23914ae 0x23c068883500b2 0xd3443740d18012 0x205406886fd0f96) (w 0x8e40478a570bb2 0x25c00c800901ca 0xef2047c03d0046 0x1f8c40587d5069a))))) (q (q (q (q (w 0x39401e808f0e0e 0x8e01180970032 0x21c011849701ba 0x8c3228af68047) (w 0xf623c88008047 0x32a463b852f0a89 0x23e0118009018a 0x85c27a823502fd)) (q (w 0xbaa04bc1951242 0x2140418d1f113e 0xbaa062c77f0ebe 0x34842c6808b1142) (w 0xac43af80c50252 0xd4c302408b8efe 0x10dc4ce84730756 0x16cc2dc88db0c52))) (q (q (w 0xbc4177808b012e 0x1e3c271844b0a92 0x7643c082b10efe 0x1e0c3c587870f12) (w 0x64004875f0e26 0x212a045c023011e 0x8e42b9849d093e 0x34613c8472818b)) (q (w 0xeac1d386290cea 0x35627f86590ca6 0x226c09e8085086d 0x12425084f5102a) (w 0x19cc1d380d0810b 0x21408d40d18c4a 0x12dc0bf80d11056 0xbd406a849d0972)))) (q (q (q (w 0x138c225814905ee 0x1da43b382390eee 0x1dac3b887730ede 0x96a072c0090e22) (w 0x7d41d583a71136 0x295c17680e90bb2 0x1f844038c6b0fa6 0x2c414381ca81e7)) (q (w 0x11241dd8d1e8233 0xeac2c6841911b6 0x464362809d0252 0x25c27281930ace) (w 0x1fdc39180c50ae6 0x8e40e8887f0082 0x16fc0d381a2812f 0x26c04182ad054e))) (q (q (w 0xb4c410885f04a2 0x20ac450856b0bb2 0xba404b85b30b72 0x1fdc3ec888305ce) (w 0x74411c80151936 0x7d43e640838012 0x20c23c82ed091e 0xf2041c0090472)) (q (w 0x74406b80830fd2 0xe2c11c82d901e6 0x6404580e50012 0xf60438023011e) (w 0x112c14a813b0e65 0x1f542b8880b05da 0x39401e87e3185e 0x120400480190116))))))) (q (q (q (q (q (q (w 0x1c2a01ec08f0046 0x1c1c37e870508f2 0x20e37886ff0de6 0xf60048023007a) (w 0x63c09588631241 0x6456480410562 0x2424285ed11ba 0x1e3a045c7890ebe)) (q (w 0x10446e817901a6 0x22c00c877f0002 0x543af87890f02 0xf424c80090046) (w 0x22e13880a88003 0x2cfa047c0dd0079 0x6402f8179193a 0x11e202fc03d0ed2))) (q (q (w 0x25e0748c9b0f9a 0xf2c1f588510241 0xdc02540a98066 0x12e0fd8037872a) (w 0x17242db85d90309 0x12c12882d30b9a 0x20bc35184470152 0xb9403a82e705d2)) (q (w 0x1f640bc80410086 0x21fc44187230fee 0x35c04b8a71109a 0xe2c00a80f303a2) (w 0x6400482390932 0xf4000808f00be 0xdf40bc404b8046 0x1dcc00c87d5109a)))) (q (q (q (w 0x402587e31016 0x240118083007a 0xd0201ec1350003 0xe5a025c3050a6a) (w 0x33cc28c802d0946 0x318c04a854b0072 0xcc01b851f085a 0xb0457b813f00b2)) (q (w 0xde04380010296 0x154413a833f0925 0xdcc3c085f51172 0x152449e844b089e) (w 0x17642e688ff09c6 0x74416885c90ce6 0xdc17281ed0073 0x54400c8d2901d2))) (q (q (w 0x7bc693803d0096 0x404680230012 0x17e00982d680b3 0x6a42b9800b00a1) (w 0xe433e80eb0b76 0x5440a182e5129e 0x64694805f006e 0x22ac57b806b007a)) (q (w 0x8e437580010716 0x1c140e886f30e0e 0x16437880090046 0x2005c0790003) (w 0x11e43ae402399a6 0x1d443a787590eae 0x2400a87450e86 0x2a9436840378046))))) (q (q (q (q (w 0x1a344df827301b6 0x14d40bc83af0166 0x1e243c087870f1e 0x4004875f0f16) (w 0x52201ec023006e 0x21e43b381d30896 0x14d4031801902f2 0x243b787690eee)) (q (w 0x14601180370002 0xec3f780530dc9 0x7846228c010616 0x17242db85d90ce6) (w 0xb3c2c386290b9a 0x74c12888431202 0x21e40a280db01de 0x4031803d0166))) (q (q (w 0xdc01180510032 0x15bc51840378012 0x32343dc853505da 0xdc0bc8ccd198a) (w 0x8c00480510032 0x2240044023807a 0x6419440378046 0x14c40bc83330166)) (q (w 0x125c01b80010046 0xe201bc023006e 0x1a3413980750586 0x1e043c7877f075e) (w 0x643af878b0f12 0x18c46e81790a62 0x8c00480370002 0x9cc03a81488073)))) (q (q (q (w 0x1ddc3b38b3f0896 0xee00c80010012 0xf606d81d31105 0x285437482731971) (w 0xf44df80ad1912 0x8e400c87d9194e 0xf6000803b0012 0xfec20b89ab0869)) (q (w 0x31ac4de83ab074e 0x19d41a384790fa6 0x295c2ec85db1136 0x8e401d803d05da) (w 0x5e400c80090716 0xdec1fd8b068077 0xc4c372861f0c5a 0x14c44a6823104e6))) (q (q (w 0x20e201ec2ed0fde 0x6ac13a837909d6 0x12b40fa833d082e 0xf44de883f09ae) (w 0x30bc401844b05da 0x1c7c3b987d51016 0x400480150076 0xee0bc85310032)) (q (w 0x1144227833f0005 0xbb441f84ad02aa 0x1f2c3f3823903a2 0x1da43f189e50fc2) (w 0x6446e80390076 0x1264000801500c6 0x2c00480370046 0x5403e83dc8013)))))) (q (q (q (q (q (w 0x2bd4000c0010012 0x2e02b8afa8013 0x8e000801513c1 0x2401180010015) (w 0x8e0008b4c8017 0xde00080151375 0xf9405980fd052d 0x4059863b033e)) (q (w 0x2c01b8cd50073 0x5401c874e8077 0xe6005803b19aa 0x2d7201dc3a10d49) (w 0x3f401ec87900aa 0x14601b80010016 0x14e00085790ec5 0x30cc02985691105))) (q (q (w 0x1d8a02bc0010ec6 0x103c1d083b31112 0x233c2ec84151136 0x448080751802) (w 0x59c5ae40598472 0x14402cc05900bf 0x401c80b30046 0x14666a800b006e)) (q (w 0xf3c40540639952 0x21e40208055070e 0x1ae3b9878b01fa 0x253402a8cb710f1) (w 0xd4203ac78b045e 0x2854026861d083e 0x218406d88d91086 0x59c43c88650dca)))) (q (q (q (w 0x27c403a8b5d00aa 0xca4083815d0d82 0x18c526806b0faa 0xe4059863b031e) (w 0x1dcc3c587ef0e3e 0x14400087b30016 0x18ea026ccd5006e 0x1f9c17688d9031e)) (q (w 0x1da407e88790082 0x543a780b30f02 0x1b6c05b87e680a3 0x1da4028805f0f96) (w 0x2c00a874f0002 0x1343f187810472 0x56a01cccd50072 0xf24558404d8c0e))) (q (q (w 0xecc165824280a3 0x2c7a031c0b31562 0x15ec325406b8002 0xac030890109b6) (w 0x181c1218281005a 0x18c5af402b8166 0x36c48088430c3a 0x4121828103a6)) (q (w 0x4028806b0166 0xe401b80b30046 0xdc059804d0016 0x14d465e40618016) (w 0x184031c00102f2 0x423f80c680d7 0xb344bc809280eb 0x145c28983ff00de))))) (q (q (q (q (w 0x76c5ed826f04ba 0x2cb430382271a32 0xdc035819f009a 0xe4005800100c2) (w 0x1ae000838080c3 0x4037c0b300a1 0xdc059800900b2 0x403080390016)) (q (w 0x79c1a2400980c6 0x2d740b380570ad2 0x8e4000876300a6 0x1ac01b80b301be) (w 0x2401c800b00c2 0xfec26540538742 0x6dc4de8a57069e 0x1a243d387b7023a))) (q (q (w 0x15e23f81dd134a 0x15c3d884790f6d 0x2400087630f56 0x8e402981790072) (w 0xe8401b80610046 0xa9415685608013 0x145c288844b0dca 0x2ac43ea82450502)) (q (w 0x202c17680b300a2 0x2cc0264023999a 0xe4000802300ea 0x243ac87730f16) (w 0x10e2011c00b002a 0x21e437280db1a6a 0xbb45ae805b02ce 0x1443ea83551016)))) (q (q (q (w 0x1e2c66687b30166 0x543ac800b0ee6 0x8c40180010072 0x2eac13740378012) (w 0x76c4de831d0faa 0x346416a829f045e 0x202c5968607044e 0x13408180b30c1a)) (q (w 0x40118037033e 0x1d6400587730f16 0x1b92011c0150012 0x30bc1aa828900be) (w 0x58406f87d51006 0x1e2c00a87590166 0xde00087b30ee6 0xed2029c00116b9))) (q (q (w 0x38c4218ab10c3a 0x112c02981670dca 0x202c17680b30faa 0x400a87590016) (w 0x144004878b0ee6 0x1d6401c80010166 0x14600580150012 0x333202bc0fd19d9)) (q (w 0x2a028c00900a2 0xd0a02bc05300ae 0x16e23f805980aa 0x30bc1aa82890369) (w 0x15c3ea805b1006 0x1dcc3c5803900a6 0x2c00480010f66 0x16aa029c0510046)))))))) (q (q (q (q (q (q (w 0x15e23f81dd0572 0x202c4ff8067160d 0x1e2c3f788650dca 0x30bc056860d0ee6) (w 0x14401b805300ae 0xe400a87590016 0x9cc01180090002 0x26005800116ba)) (q (w 0x8e00481cf0fbd 0x2f9433b805f0db5 0x1f9c01587e113ca 0x8c03787e30f96) (w 0x2c00087810ed2 0xe400a80090e9e 0xb3c12881448047 0x1a5c02a887901b6))) (q (q (w 0x295c2ec85c9074a 0x1ea43b487e705da 0x543a7800b0002 0x1e043f180230472) (w 0x14d40bc80b30012 0x243a7800b0fbe 0x24342664023802a 0x7243f389e514ae)) (q (w 0x1f8423a8d19045e 0x16ac5968607044e 0x1da40cf804d0166 0x1d3c00580010f02) (w 0x8c01c80150012 0x1b6c15e8aa88057 0x1f840e88b5d02ce 0x8e4059816101be)))) (q (q (q (w 0xbb43f340378fc6 0x135c61a883e809b 0x7743f081d1009a 0x14624c874f0e32) (w 0x14e3d4805904f9 0x14c0c78b750dc5 0x1f9c52b85d91056 0x44a029c23908fe)) (q (w 0x1f9c11c8a57121a 0x1443e580530fc2 0x43d487690072 0x8c00580150e9e) (w 0x1e043f1802b0472 0x316415140518012 0x1764156818f0b92 0x8e460084d7107e))) (q (q (w 0x15c3f0804d03a2 0x1264015803700a2 0x1c643c087e30046 0xe4004874f0ed2) (w 0x2600080150016 0x12c004400b826a 0xae57b80088047 0x7a418781b11749)) (q (w 0x1afc1378b2d058e 0x8c0098001033e 0xf740a582c10056 0x102201bc0150012) (w 0xd8c63181b308ca 0x15c494803503c6 0x674344818d036e 0x42d581dd08fe))))) (q (q (q (q (w 0x2c1608013027e 0xac011814b1156 0xd600a800907ba 0x32c12584bd0599) (w 0xbb4679840905d6 0xb4c40980db05ca 0x144c5b686490ada 0x22ac0a884750a2e)) (q (w 0x7bc69381d10296 0xa8c0198b2d04a2 0xb0400080130552 0xd469384e3006e) (w 0x8c455800b02a2 0xf740a5802b03da 0x2872005c009002a 0x10bc223854b0a42))) (q (q (w 0x3dc0e38443097a 0x44c2678d29069e 0x309c2d989470cea 0x744271800b031e) (w 0x33d40f780351a4e 0x54401b82c10002 0x52c0f680231156 0x6004801507ba)) (q (w 0x4fc66d827302a5 0x55c0b2815e8017 0x400a83dd0016 0xe640dd40018012) (w 0x2e16480008013 0x200ac28f0001 0xbf4000402384be 0xce0f580008057)))) (q (q (q (w 0x201ac1010001 0x3fc000403781f2 0x13607d80008073 0x2028c0f50001) (w 0xb74000405381e2 0x15e170800080ab 0x96202cc2e30001 0x2c076405b8016)) (q (w 0x186130800080bf 0x2031c1df0001 0x7f4000406785fe 0x1be295800080d7) (w 0x203ac8c90001 0x28ec0004079944e 0x20e10f800080fb 0x2043c9c50001))) (q (q (w 0x1ec00040898c86 0x236598800080f7 0x2047c3250001 0x193c00040958672) (w 0x2a632a8000812f 0x205bc65d0001 0x48c00040c7978a 0x34e12380008197)) (q (w 0x206bc6cf0001 0x99400040e38dba 0x17602e800081cb 0x2074c2670001) (w 0xfa400040eb820a 0x1fe03f800081db 0x2003c00b000d 0x1c400040ef8806)))))) (q (q (q (w 0x3c6136800080e3 0x2079c1310001 0x5040004017802e 0x3de191800081eb) (w 0x207cc98d0001 0x12ac00040e181c2 0x3f60cd800081f7 0x207fc17b0001)) (q (w 0x2c640004101951a 0x2e00581d68207 0x2082c10f0001 0x2ec00040bd817a) (w 0x41e0e180008177 0x2057c0af0001 0x6e4000410f855e 0x1a603480008227))) (q (q (w 0x2051c0a30001 0x8540c64001803e 0x1ee080807b003f 0x28ac00089b312b5) (w 0x1c208cca050032 0x664079411b8742 0xec03f411f857e 0x82c08c80190077)) (w 0x243 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429339760),(1,31738066279019207557824551),(2,8523391177982414659698),(3,711637466708893728),(4,1010265462141132823406800273433),(5,163834548273195),(6,1022662088029581465168818470943),(8,69823436044559212833063027),(9,1761313),(10,126457730220078),(11,12282388631),(12,1794255),(13,60452784991333714511380620),(15,810742502336348206),(17,12148170866),(21,12685058205),(24,87421711745057),(25,1925291),(26,1794203),(27,14698127515),(28,14698143899),(29,8486430116042664321070),(30,968387181864542362),(34,1841990941372784663),(35,995415378846400626),(37,15436333089),(38,1302683),(40,1286299),(41,10671595675),(42,12617924778),(43,12617859226),(44,11946770586),(45,1378164161628233746),(46,15772041375),(47,1270064574820999186),(48,12282388594),(49,1400878),(50,13892706350),(51,12684992669),(52,1925346),(53,13892976686),(54,1277980),(55,124258908299378),(56,12281856078),(57,981870486714253360),(58,1540274),(60,15772385499),(61,93468824289326),(62,15772123293),(63,12281839662),(65,8486331036854419079215),(66,8377637925548612413358645560205327),(67,14698561738),(68,15168086130),(69,61147023387113378019977310188389924898),(70,12416622762),(71,100617327837352),(72,1072111387911702669827462397966),(73,127006881947694),(74,824252201572737178),(75,103366375325810),(76,85770296361021),(81,12281938034),(82,963870386419859479),(83,14362984630),(84,101167352037490),(85,8080367521303252688919),(87,129202952192046),(91,14094344306),(92,1753143),(93,8375578500523533156398),(94,129208119345198),(96,96718677764131256539545629),(97,14362239088),(98,747749939867752461023859564586),(99,100617462038685),(100,126454441336862),(101,95117487751214),(102,124259512524914),(103,106393515834313753963986976),(104,68457777366408109009767006178523021344),(105,10671538222),(106,20771499908641220517549033045258272800),(107,12617965682),(108,166029410197518),(110,15503843443),(111,1058472920454709362),(112,1302574),(113,100616723710066),(114,129205233991726),(116,129204562903086),(117,120960977551519),(118,12684951709),(119,100616723824797),(120,14698299438),(121,12349530278),(122,100615649935474),(123,1269853),(124,120409141166239),(125,15637864614),(126,1017933376915955826),(127,940943845723931660218104897634),(128,12148097178),(129,120408470012063),(130,14429708334),(131,100616723734642),(132,3205006988523055038949579540348942),(133,8782530966035846037480816169443342),(134,126456051933263),(135,6442950702),(137,15772475506),(138,1441204661343617056),(139,127007485247503),(140,15436832950),(141,100612965277793),(142,981897974974750798),(143,12282306606),(144,126458534977582),(146,1490977),(153,127007485460566),(154,942113),(155,1393951762445016082601780478846036970253271062),(158,1002817873374779577945752330262),(163,12987471681782182281295),(165,10604445729),(167,1288112508703596558),(169,10470228001),(172,968390482010407065),(174,1044953323332116595),(177,990912328974418034),(183,13892845727),(187,15436529808),(188,1753174),(191,14905419600110310195234),(196,1035927979517943905),(198,12081004712),(203,10847144912192706764806),(207,127005875298350),(208,11142306355109513519118),(210,15771983918),(215,8276094665860160089355107862577177),(217,129207784415402),(222,3925101312742167678799194081404364583195639833),(223,6346400617020588654639),(224,96768433111086),(234,93469629595694),(237,11611234350),(242,94019452526638),(249,61964384996721368115658894),(250,309520072249192106574746091552),(252,97318390079534),(258,2398324453952106733582),(259,13825917043),(260,990912328974794909),(261,15435980896),(264,14228750536),(273,96768433020974),(274,101716235460654),(276,9002857884217955819673),(278,1044962122311065646),(283,14564384972),(285,8486331036855090610223),(290,15772434478),(292,12148154415),(295,100617260572822),(297,411078048925822023393198867443441444667426),(298,127008760995886),(313,10671595665),(316,7707625168855826912316079257256008),(317,1823976542863302679),(319,14508844018487257410486286),(321,968390482010407054),(322,1360122824748253219),(334,827014676446789690431554240526),(341,127008022208576),(354,833264898251276334),(367,1860037229746470938),(387,37783211994006760236449824),(392,1035915336006549520),(395,7464513551878353782900970876141602),(399,127005807616064),(418,986406526230118514),(439,972895731307823218),(440,199018786078797),(449,113809185431598),(450,264949393471234821048244518918),(456,114856586867443558987186241),(468,224852409729030),(482,118211795902578),(483,120410819158130),(484,120410953375858),(486,114856623598785077390696508),(490,1072086299564922611997035716622),(491,8043600154838469697559),(492,126457663111265),(496,1032495794575179479080858001434),(515,15436529788),(524,1837523629186318408),(530,1035913683047817277),(557,12987070831177367224352),(561,1062978720179241074),(568,16443154546),(574,19647110820264355939172366),(575,129208120270962),(576,15705358563),(577,15436898419),(578,15705333875),(579,8296297847301297351307029624668192),(586,927828391099752463),(592,14942272545964605792262),(599,128657223237738),(601,927828392173494287),(605,1621353597059530792),(611,23878683261842879380979743),(635,15906717868),(637,15052993577442018426905),(640,8154429267762761384050),(645,12215115830),(649,134705409581170),(651,124808731189362),(653,1010265462141132823407404638240),(660,986406529451376754),(673,34155069282441135797829663),(683,113810125070481),(691,15089887040847405711394),(701,765690009562390577),(704,3318043),(714,3547423),(721,3186983),(731,3481903),(733,3547439),(738,3383607),(746,115461003321458),(750,11812429870),(753,3547457),(758,14362239040),(763,124259244089458),(765,3383631),(766,23879015370789649801011222),(771,10671480878),(774,117657945636953),(775,986407080079966322),(788,3514721),(796,113254932553775),(802,15772278929),(823,123617277192009961460531234),(826,3416445),(831,3383659),(841,7708172341677700124820318760296474),(848,15436791923),(850,126457662562382),(862,126456052252696),(910,126458468417626),(916,12214599767),(918,96722588789153246367678496),(919,113260503490713),(1021,128658296979562),(1034,3383583),(1041,8117414155484147163281),(1045,3383599),(1048,1035907086716551265),(1053,15436529776),(1055,19647258394225192691089440),(1062,15503909071),(1064,1695899),(1066,15839617231),(1067,129206509478030),(1071,11806425149669892284448),(1091,19647258394216945615552526),(1093,126457663111246),(1095,14362984534),(1101,3383643),(1108,34154552733070276633559054),(1109,10604478497),(1111,117659959279646),(1113,14362787964),(1132,19647258394225192422604814),(1143,11806479192865420779552),(1144,19647110820264355939139598),(1148,14508844000472858901004302),(1151,3481969),(1152,14631010397),(1155,19647110820272602746191886),(1176,13825605729),(1187,3416427),(1197,15436529760),(1204,968387731620356250),(1209,87971601793169),(1212,119311374598343),(1216,120410617782426),(1220,14765744338),(1221,11806479192865420607517),(1223,13356005721448725102666),(1231,29319845736440270149648410),(1245,113261912268854),(1264,13825916982),(1266,15704367200),(1271,96718234826095207838384153),(1273,14206428078128464511811598),(1275,309519165923766794971811274812),(1282,15436791990),(1286,14020088509750865256508),(1289,6715317473095985897526),(1291,927827290380312637),(1294,14020088509751939129436),(1296,127008761372873),(1301,15436529779),(1304,309519165923766780676683456544),(1318,127008023060630),(1333,117269494144196338226946082),(1345,10551929453568162258958),(1347,122105197422654854925770786),(1353,119861331804371),(1355,819738702581866553),(1357,10551947455322220896270),(1366,103915862761628),(1379,15906611372),(1395,13825351744),(1397,118209782366361),(1402,1687616),(1403,10604380193),(1404,10603847710),(1405,13825720350),(1413,119861130215514),(1414,927828392241012766),(1446,13825220672),(1453,127008760971369),(1454,1687696),(1456,7969961829223346978968),(1474,86867928801310),(1475,1058472916629209118),(1476,129204831371294),(1478,7600878300365559554063),(1483,11843372707404541820988),(1489,824246703410593945),(1512,1695915),(1514,126454440845342),(1515,126456052301854),(1517,124806986391724),(1530,98967590600800),(1531,1035926881885814886),(1532,113258020085857),(1536,11806425149670160719904),(1539,197919140020263),(1541,23878056036510077672480790),(1546,10551893420373096783894),(1558,981870488190181403),(1577,23878388113937700028153887),(1595,128658296430698),(1602,927827291655610446),(1603,85769423954013),(1608,128656685768782),(1609,111229809408576032768532528),(1620,15435980912),(1633,117658348314654),(1637,114856586921469712085499964),(1642,1753203),(1646,127008023109791),(1671,13577312604388730609711),(1677,1032512722968162813316231036954),(1681,15435563063),(1682,15436529728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x464090806101e1 0x256c00a83d881e3 0x18c4288058802b 0x47c1c180cb011e) (w 0x10945cb830a811f 0x18c03580c7045e 0x32a035c7871002 0x1ac5fb88310706)) (q (w 0x31dc3e888010896 0x120c122811f0a5e 0x23c57b406b80fe 0x1ae078801500d6) (w 0x7940c682bb01e5 0x82a047c11f03b6 0x82c00a803b00d6 0x1ae020857a8077))) (q (q (w 0x5401d811b00fd 0xc2c0358a9a818f 0xb941f085db0b1a 0x41c051806d01b6) (w 0x1840d280e9012e 0x3dc4fb406b80fe 0xecc0ed810f01c6 0x2240378bf50146)) (q (w 0x1e0403584810fc2 0x3c406386fd0f96 0xec03f8071023e 0x14405d406b802a) (w 0x1ac00988ab01fa 0x3c400a811f0076 0x1ae30380ae8077 0x34a018c03102a5)))) (q (q (q (w 0x1be0318103002e 0x41424086a101f9 0x5401d806f00d6 0x213400ac03b009a) (w 0x2c2a01dc20719aa 0xe22035c8b3000e 0x152c4bc82370a02 0x24c25f82250a26)) (q (w 0x19c07684f704aa 0x19400e802900ae 0x19e00a807b00b2 0x103410885171441) (w 0x1be11b801506de 0x12a419885f70421 0x54280838900de 0x2ab410681c1014e))) (q (q (w 0xa400e80670606 0x15c02c80bd00ca 0xec00a806300f6 0x7e012801e803b) (w 0x2d72014c8510039 0x7400f822303f2 0x5e200ec02900c6 0x18c080401f80d6)) (q (w 0x267c08a4029803a 0x346c20a85db00e6 0x12a425283970a96 0x2340ea822f05ca) (w 0x942ee807501ee 0x1440318035005a 0x11c40118089002a 0xa405b80db0766))))) (q (q (q (q (w 0x5401d80bd003a 0x52c01582288053 0x8c23880291156 0x2ab200ec03b003a) (w 0x8e07480e5012a 0x8c24280fb0459 0x23c071811f0382 0x67c07982bb058a)) (q (w 0xb14012801d002a 0x740cf80f30576 0x1c4a00ac0e1002a 0x136a00ec175050a) (w 0x872011c36b0066 0x205454d4025870a 0x37410340298bb2 0x834563402b9456))) (q (q (w 0xd4019802300ae 0x1f450b402380f2 0xf3421a402d85ca 0x176c282889b0cea) (w 0xb460081f50bb2 0x1dec31c87a7023a 0xcc00a83a10f6e 0xafc0ce80f2805b)) (q (w 0x1e0401480c08077 0xb43f384950f96 0x3bc0368023002a 0xa601580330076) (w 0x12cc3c58c2d0211 0xcc07789010052 0xec01184c5002a 0x1a2011cafb0056)))) (q (q (q (w 0x8e01180298906 0x8e446c808b1151 0xab43378306805b 0x6b407985230c7e) (w 0xb40c78003180e 0x196c687839f0736 0x27943f087e707aa 0x8e41d087190fb6)) (q (w 0x13c24c828d15ea 0x148c22a854e80c7 0xeac01683a70006 0xf5432d867d1926) (w 0x110c01780ee8007 0x140c2a78447190a 0x1ec43db803501fe 0x1414073843680cb))) (q (q (w 0x47427d8a1d0752 0x1acc03287a7019e 0x324c25a83a702ba 0x18b4324865b0cfa) (w 0xc024803b0c3e 0xa343d587a91922 0x1edc3bd86390f62 0x3ba024c4990e2a)) (q (w 0x285c17b82530392 0x16ec396885f05ea 0x126414680490bc6 0x1edc38a87ab0076) (w 0x12600a86390ef6 0x18c02485310f49 0x12601180150056 0x20043ef84e30005)))))) (q (q (q (q (q (w 0x31dc297871b0fd2 0x1a9411c828d009e 0x54015804915ea 0x4436040038046) (w 0x1fbc28d84fb082a 0x82464340118fc6 0x159c2928553088e 0x4b404d8a4d0022)) (q (w 0x1fbc18485d9102a 0x1e2c11982310e3e 0x18b41cc867d002a 0x1b02024c80b0fc6) (w 0x146c27d80110162 0x463f183990fde 0x1242928a0d0fa9 0x19f4008866f0ace))) (q (q (w 0x202c38f87ef0c5a 0x1e2c11982310fc6 0x10c402f4049802a 0xa7400784a080bf) (w 0x18942fd805f0faa 0x20454380110b02 0x4b409582f50cde 0x178c2ca898b0612)) (q (w 0x1ecc38f87ef0092 0x1e2c11987e31016 0x129c208400f802a 0x126215815d0162) (w 0x18b42ca827b0259 0x1b0415a81bd150e 0x3c15680f30092 0x1fbc00a82310466)))) (q (q (q (w 0x1e2c40587b30e3e 0x124360400f8fc6 0x19bc15682b701e6 0x342ec830b061a) (w 0x3c1ea862d0022 0x1ecc38f87ef002a 0x30c654878b1016 0x5401580030966)) (q (w 0x53c04840038046 0xc57d400f8b2a 0xb940e480548007 0x26c00b888704fe) (w 0x8cc0de84868023 0x176431280090462 0x168c0cb8024802f 0x23ba011c23314d6))) (q (q (w 0x18b42f18023056a 0x20404f80450012 0x5c40a812b182a 0x8e00b882b009e) (w 0x96222802f00b1 0xa4024c84d0005 0x1fba014c53102f2 0x156245848d1a1e)) (q (w 0x14bc2f6884d0f0d 0x63c5ad8d0e80b3 0x1f0c38b802d09c6 0x3c32d884d0f92) (w 0x14bc29880150472 0x14c4099848500b2 0xc0148531022e 0x2f4402b400f8056))))) (q (q (q (q (w 0x28c4172842500a2 0x1ff440087df0896 0x1f440148c7700b2 0xc29780150032) (w 0x1246614003801e 0xe00180c90006 0xa007c2c101e5 0xbe45184003826a)) (q (w 0xf4447402988ba 0x13401580030a62 0x25a466a402d8006 0x134015802d0006) (w 0x2e8c01840038006 0x2d406f402b827e 0x26c06d80f4805b 0x1c400a8c150256))) (q (q (w 0x1c400a804f0006 0x14e45c640318006 0x2940bc823911e2 0x23c440a8016807b) (w 0x1c7c40587591506 0x1f8c3d986c10fde 0x2940bc803d0966 0x23fc18b8462807b)) (q (w 0x5cc0e481f104e2 0x302c13f88870b22 0x1264001804f182a 0x1d22024c0150472) (w 0x2a5a02bc6b30566 0x2bd401e80570092 0xb40528b87002a 0x22016c14b0006)))) (q (q (q (w 0x101c4ad86bd001a 0x18a42ec82391116 0x15457d885f0bc2 0x177c41588ff003a) (w 0xb4692885f0bb2 0xc000814b002a 0xc57380008013 0x314c4dd895a801b)) (q (w 0x5400180010472 0xacc377401d80ae 0x24006801d0d4e 0xb4502814b005a) (w 0x35c01981b28013 0x2006c00308fe 0x14d43be801d8742 0xc03887810f0e))) (q (q (w 0x41a016c009001a 0x63c181821d0392 0x2a406b81830302 0xf600a80030106) (w 0xab418482e501ad 0x20542db85d9007a 0x1c402780310b22 0x12600680150006)) (q (w 0x1bf40018b8500e1 0x240a5802d0092 0x42a189e08013 0xd12016c0150006) (w 0x9e40674049816a 0x36c1d38049023a 0x19d431481290756 0x17642ed85e1102a))))))) (q (q (q (q (q (q (w 0x540008c9113de 0x1eac57a814b0006 0x28400487b70f52 0x52c01687490d66) (w 0x7340de402d95ea 0x23c413f8625056e 0x1d3c0968023102a 0x1d445c687490d56)) (q (w 0x22cc25785390e1e 0x12640168179014a 0x2bd40a580150012 0x240168a048013) (w 0x76001801c8013 0x22bc00486fd0dee 0x63c05440098012 0x8e442f821b055a))) (q (q (w 0x4011c003002a 0x16442db88150bb2 0x1c400a804f0062 0x2457a814b0006) (w 0x4401b80f4805b 0x51c0678017190e 0x1b0430687e30fde 0xb406c86250146)) (q (w 0x20542ec8af50046 0x13c01885910b6e 0x240a5800300e2 0x240388af9002a) (w 0xc08940098006 0x4408680008023 0x5e008888b0006 0x5e00b80111409)))) (q (q (q (w 0x111c480803902c5 0x1a5c13980991462 0x743f087e7074a 0xc0008013002a) (w 0x760048af5002e 0x24c41398c850721 0x1d244f785db0cea 0x2400e87a90d66)) (q (w 0xc0008013002e 0x4e053801515ea 0x6a00bc3110849 0xc0c18c81830492) (w 0xf1c088817108d6 0x8401280eb0272 0x3e4100802f004e 0x2400a80390206))) (q (q (w 0x6e001801300c2 0x1b6c3e5809907c1 0xab418685db0742 0xa9411c80db00a6) (w 0x54059800101ea 0xc051807100c2 0x1754549854a803b 0x2a40c684a508e2)) (q (w 0x80407e8bdb0076 0x13402e80e30902 0x2400e80fd01ae 0xc009806115ea) (w 0x14c015401b8036 0x4c004801b02a6 0x3492009c84d0013 0x2400dc38b00e2))))) (q (q (q (q (w 0x64004401d8006 0x1c4009801f0043 0x4e00180090716 0xf145b0401d803a) (w 0x10442b82370506 0x1c435e82050047 0x23c2012c0030716 0xc1c580710046)) (q (w 0x18b41d381ae804f 0x8e4443810b0cde 0xe2c03880228057 0xac3a740238006) (w 0x1d4401382b70046 0x1af438e80250e1e 0xc1c58071080e 0x862012c0150472))) (q (q (w 0x20ac68785ad0016 0x11f42ec849d0942 0x2e11c830d1152 0x2c05f845b0e9d) (w 0x8c085862d0cb6 0x28438787510eaa 0xf5c20386bd013e 0x841c58071004a)) (q (w 0x411c8009098a 0x54009801d0006 0x241c580711712 0x5f402d400b8006) (w 0xcfc60384bb0536 0x343c07385c10c7a 0x171447f8129027a 0x1c6c2ec85df102a)))) (q (q (q (w 0x28429b82b313de 0x8e27180150006 0x263c17a84331461 0x73424d84b902fe) (w 0x4a409e80c51a1e 0x2054415867f11fe 0x9627185d90bbe 0x35404284b701a1)) (q (w 0x1d3c0bf844b0056 0xc2c15b82b505ee 0x8e40018025061a 0x1d4438784e3002a) (w 0xec422a8692804b 0x1064021812705ea 0xdc448383850c06 0x126c24e84b9008a))) (q (q (w 0x23fc0628d0f096e 0x20ac44d867f0cea 0xc342ec85db0bbe 0x27404f84e30472) (w 0x133424d8d0e804f 0x16cc41589470ca2 0xadc15a8385018a 0x9404f809d004e)) (q (w 0x8c38787510eaa 0x101c35e871d09c6 0x241c580710ff6 0x2c5eb80150006) (w 0x1c400e8a050002 0x4c00180090716 0x2e2005c14b0042 0x2c009c50b19ba)))))) (q (q (q (q (q (w 0xc004838b00e2 0x15542708854803b 0xebc2ed80170cea 0x256c41d844b13de) (w 0x1c7420386bd0a6e 0x542858d230032 0x2c004838b00e2 0x6a011c003003a)) (q (w 0x6e004801d0006 0xebc22580171461 0x8c3fd840712b6 0x1c441d80210e3a) (w 0xc004800b0716 0x14dc00a801b003a 0x155c5098a30802f 0x101c4ad81770896))) (q (q (w 0x8438e80230ff6 0x2c1c580711076 0x6c00e80030012 0x1c40928017002a) (w 0x2600180090716 0x222a005c44b026d 0x400a8b4d0a86 0x2bec4ad89bb0006)) (q (w 0x23e414888f0802f 0x5c32281888037 0x44502883b12b6 0x60408383028023) (w 0x35c11d80330306 0x18400480150582 0x36008800d0006 0xcc0834011824a)))) (q (q (q (w 0x3445580110006 0xc0028162801b 0xc7c3c04005806e 0x28c43db40119a4a) (w 0xe843d88a17190a 0x54001884d0002 0x21343d440178172 0x8e439484c702f2)) (q (w 0x5400b801d8fc6 0x5c00280b8802f 0x21c1bf846a800b 0xc06683c91312) (w 0x5e0028481140a 0xd3c0ac85fd1115 0x183c2948981064e 0x54004842b0792))) (q (q (w 0x28140018481019a 0xc00b80370156 0x160068011000a 0x143a780191375) (w 0x1e04155801e800b 0xa43d84011800a 0x8e45fc84c70daa 0x54001884d0002)) (q (w 0x1f8a00bc00d003e 0x1f9c04c87e11462 0x4400a8901002e 0x208a00bc00d000a) (w 0xebc518869105ca 0x131c08e80510f62 0x4023823917f2 0x540018009109a))))) (q (q (q (q (w 0x5c00e800d003e 0x4600280150022 0x6fc03b81ff03e5 0x6c005804101b6) (w 0x5400180010472 0x2e01f800902d6 0xecc09382df0bb1 0xa4c207890710be)) (q (w 0xb94005809b0532 0x1fa43708a3102b2 0x138c014844b1116 0x5dc20384c70a6e) (w 0x8e43fd895b0e3a 0x2421580010bee 0x120469280150006 0x340028011003e))) (q (q (w 0x7c42687488003 0x682005c7590742 0x3440bf882b010a 0xbd417b84b70972) (w 0x112c2718a3101aa 0xc3ac82390eba 0x543a687510e1e 0x1d3c3ab800b0eaa)) (q (w 0x3400280010e8a 0x22bc4268b0c8003 0x2f5400086fd0e0e 0x38a000c0010dde) (w 0x63c4f981c9006a 0x24127800f0136 0x1c400a804f00c2 0x1c0bc40058006)))) (q (q (q (w 0xb9407689011996 0x2bac06b803d033a 0x18400482c1001e 0x16dc2c68675009e) (w 0x5403880310b22 0x400180a3000a 0x8e43834005801a 0x63c00a81c9107e)) (q (w 0x1c37d400b85ca 0x28c00580e3006a 0x3c57580d70df2 0x1bcc00180610012) (w 0x494000c001000a 0x1401d804a800b 0x3b406b40078002 0xc00280011156))) (q (q (w 0x1344b94001800e 0x5bc0008b5d000b 0x4004872f0002 0x12003c0010026) (w 0x16000800902d2 0x16002800702ed 0x14056804d01e9 0x480030002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4157 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1107 82),(R u59 Z2190 59),Z3688⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R (R Z2537 u81 81) u97 97),Z3895⟩,⟨(R u69 Z664 69),(R (R Z1548 u96 96) u126 126),Z2912,Z3974⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3447,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1161,(R Z2247 u60 60),Z3745⟩,⟨Z518,Z1381,(R Z2617 u55 55),Z3915⟩,⟨Z722,(R u98 Z1740 98),Z2965,Z4011⟩,⟨(R (R Z964 u67 67) u81 81),(R u40 Z2019 40),Z3496,Z4097⟩⟩,⟨⟨Z300,Z1202,(R (R Z2325 u111 111) u125 125),Z3801⟩,⟨Z587,(R u124 Z1430 124),(R u124 Z2693 124),(R Z3936 u120 120)⟩,⟨Z778,(R u98 Z1827 98),(R u128 (R u124 Z3110 124) 128),(R Z4033 u126 126)⟩,⟨(R u82 Z1009 82),Z2088,Z3560,Z4118⟩⟩,⟨⟨(R u69 Z340 69),Z1274,Z2362,Z3849⟩,⟨Z625,(R (R Z1497 u95 95) u125 125),Z2753,Z3955⟩,⟨Z796,(R u69 Z1887 69),Z3323,Z4051⟩,⟨Z1058,(R u34 Z2135 34),Z3618,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4162 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z2205,Z3706⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2922,Z3978⟩,⟨(R u82 Z912 82),(R Z1955 u104 104),Z3458,(R Z4074 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1179 u95 95) u119 119),Z2258,Z3762⟩,⟨Z530,(R (R Z1392 u95 95) u123 123),Z2636,Z3922⟩,⟨(R (R Z747 u31 31) u47 47),Z1768,(R u124 Z2994 124),(R Z4019 u96 96)⟩,⟨(R u18 Z971 18),(R u40 Z2026 40),Z3517,(R Z4105 u112 112)⟩⟩,⟨⟨Z317,(R (R Z1230 u96 96) u120 120),Z2330,Z3809⟩,⟨Z593,Z1447,Z2710,Z3941⟩,⟨Z783,(R u98 Z1840 98),(R u128 (R u124 Z3116 124) 128),Z4038⟩,⟨Z1023,Z2102,Z3589,(R Z4123 u126 126)⟩⟩,⟨⟨(R Z351 u67 67),Z1288,(R (R Z2379 u112 112) u126 126),Z3855⟩,⟨Z634,Z1502,Z2761,(R Z3960 u126 126)⟩,⟨Z808,(R u69 Z1894 69),Z3335,(R Z4056 u112 112)⟩,⟨(R u69 Z1065 69),(R u98 Z2151 98),Z3633,Z4141⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1126,(R (R Z2221 u111 111) u123 123),Z3724⟩,⟨Z475,(R u59 Z1350 59),(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),Z2946,Z3985⟩,⟨Z922,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3464,Z4079⟩⟩,⟨⟨(R u69 Z244 69),Z1184,Z2276,Z3767⟩,⟨Z548,Z1399,(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨Z752,Z1780,(R u63 (R u59 Z3030 59) 63),Z4024⟩,⟨(R u18 Z982 18),(R u40 Z2033 40),Z3536,Z4109⟩⟩,⟨⟨(R Z322 u5 5),Z1235,Z2337,Z3826⟩,⟨Z598,(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R Z3946 u96 96)⟩,⟨Z787,Z1854,(R (R Z3199 u61 61) u64 64),Z4042⟩,⟨Z1038,(R (R Z2116 u73 73) u97 97),Z3596,Z4127⟩⟩,⟨⟨Z400,(R u18 Z1299 18),(R u40 Z2453 40),Z3868⟩,⟨Z647,Z1509,Z2776,Z3965⟩,⟨(R (R Z829 u96 96) u112 112),(R u40 (R u34 Z1906 34) 40),Z3352,Z4060⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3641,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1153 u31 31) u55 55),Z2228,Z3735⟩,⟨(R (R Z510 u66 66) u73 73),(R u59 Z1361 59),Z2594,Z3911⟩,⟨Z718,(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨Z948,(R u40 Z2013 40),Z3489,Z4088⟩⟩,⟨⟨(R u69 Z281 69),Z1191,(R (R Z2300 u47 47) u61 61),Z3793⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1418 u60 60),Z2654,(R Z3931 u112 112)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),(R u63 (R u59 Z3037 59) 63),Z4028⟩,⟨(R u82 Z999 82),Z2070,Z3542,Z4114⟩⟩,⟨⟨(R u69 Z330 69),Z1260,Z2343,Z3831⟩,⟨Z617,Z1481,(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z792,(R Z1875 u5 5),Z3317,(R Z4046 u120 120)⟩,⟨Z1051,(R u34 Z2125 34),Z3614,(R Z4132 u126 126)⟩⟩,⟨⟨(R Z404 u104 104),(R u18 Z1306 18),Z2511,Z3877⟩,⟨Z654,Z1516,(R (R Z2805 u120 120) u126 126),Z3970⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1917 34) 40),Z3432,(R Z4065 u96 96)⟩,⟨(R u18 Z1089 18),Z2170,Z3665,(R Z4152 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4158 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1108 82),(R Z2192 u47 47),Z3696⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),(R (R Z2538 u81 81) u97 97),Z3896⟩,⟨(R Z667 u73 73),(R (R Z1552 u96 96) u126 126),(R u59 Z2914 59),Z3975⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3451,(R Z4071 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1167,(R u124 Z2252 124),Z3756⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),Z2623,(R Z3917 u126 126)⟩,⟨Z723,(R u98 Z1742 98),Z2971,(R Z4015 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 Z2020 40),Z3498,(R Z4101 u126 126)⟩⟩,⟨⟨Z308,Z1205,(R (R Z2326 u111 111) u125 125),Z3803⟩,⟨Z588,(R u124 Z1436 124),(R Z2696 u120 120),Z3937⟩,⟨Z779,(R u98 Z1828 98),(R u124 Z3113 124),Z4034⟩,⟨(R u82 Z1010 82),Z2091,Z3561,Z4119⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1282 u73 73) u81 81),Z2364,Z3850⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),Z2755,Z3956⟩,⟨Z797,(R u69 Z1888 69),Z3325,Z4053⟩,⟨(R u69 Z1059 69),(R u34 Z2137 34),Z3619,(R (R Z4137 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4164 u120 120) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z2211,Z3716⟩,⟨(R u1 Z426 1),Z1337,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),(R u59 Z2926 59),(R Z3980 u126 126)⟩,⟨(R u82 Z914 82),Z1958,Z3460,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1180 u95 95) u119 119),(R u124 Z2259 124),Z3763⟩,⟨Z531,(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R (R Z748 u31 31) u47 47),Z1769,(R u124 Z2995 124),Z4020⟩,⟨(R u18 Z972 18),(R u40 Z2028 40),Z3521,Z4106⟩⟩,⟨⟨Z318,(R (R Z1232 u96 96) u120 120),Z2332,Z3813⟩,⟨Z595,Z1455,(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨Z784,(R u98 Z1841 98),(R u124 (R Z3121 u123 123) 124),Z4039⟩,⟨Z1025,(R (R Z2112 u73 73) u97 97),Z3591,(R Z4124 u112 112)⟩⟩,⟨⟨Z353,(R u18 Z1290 18),(R (R Z2381 u112 112) u126 126),Z3857⟩,⟨Z637,Z1503,Z2762,Z3961⟩,⟨Z814,(R u69 Z1898 69),Z3337,Z4057⟩,⟨(R u69 Z1069 69),(R u98 Z2152 98),Z3635,Z4142⟩⟩⟩,⟨⟨⟨Z184,Z1129,(R (R Z2222 u111 111) u123 123),Z3726⟩,⟨Z497,(R u59 Z1351 59),(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),Z2947,(R Z3987 u96 96)⟩,⟨Z924,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3465,Z4081⟩⟩,⟨⟨(R u69 Z275 69),Z1187,Z2285,Z3773⟩,⟨Z557,Z1400,(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R Z771 u95 95),Z1789,(R u63 (R u59 Z3031 59) 63),(R Z4025 u112 112)⟩,⟨(R u18 Z985 18),Z2064,Z3538,(R Z4110 u120 120)⟩⟩,⟨⟨(R Z323 u5 5),Z1236,Z2339,Z3827⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),Z2732,Z3947⟩,⟨Z789,Z1860,(R (R Z3200 u61 61) u64 64),Z4043⟩,⟨(R Z1044 u5 5),Z2117,Z3602,Z4128⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1302 18),(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨Z648,Z1510,Z2778,(R Z3966 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z3357,(R Z4061 u120 120)⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3644,Z4147⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1154 u31 31) u55 55),Z2230,Z3738⟩,⟨Z512,(R Z1362 u31 31),(R u59 Z2596 59),Z3912⟩,⟨Z719,(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨Z950,(R u40 Z2014 40),Z3491,Z4091⟩⟩,⟨⟨(R u69 Z282 69),Z1192,(R (R Z2302 u47 47) u61 61),Z3794⟩,⟨(R (R Z564 u67 67) u73 73),(R u124 Z1424 124),(R Z2671 u60 60),Z3932⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,(R (R u59 Z3042 59) u60 60),Z4029⟩,⟨(R u82 Z1000 82),Z2071,Z3543,(R Z4115 u112 112)⟩⟩,⟨⟨Z334,Z1262,Z2344,Z3832⟩,⟨Z618,(R Z1494 u95 95),(R (R Z2750 u119 119) u125 125),(R Z3952 u112 112)⟩,⟨Z793,Z1880,Z3318,Z4047⟩,⟨(R u69 Z1052 69),(R u34 Z2131 34),Z3615,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1316 82),Z2512,Z3878⟩,⟨(R u69 Z658 69),Z1525,(R u40 Z2875 40),Z3971⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1918 34) 40),Z3434,(R Z4067 u96 96)⟩,⟨(R u18 Z1094 18),(R u59 Z2173 59),Z3680,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4159,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1109 82),Z2198,Z3697⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),(R (R Z2539 u81 81) u97 97),Z3897⟩,⟨Z681,Z1617,(R u59 Z2915 59),Z3976⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z3452,(R Z4072 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1177 u95 95) u119 119),Z2253,Z3758⟩,⟨Z522,(R (R Z1390 u95 95) u123 123),Z2624,Z3918⟩,⟨Z724,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2972,Z4017⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 Z2021 40),Z3500,Z4103⟩⟩,⟨⟨Z309,Z1211,(R (R Z2328 u111 111) u125 125),Z3806⟩,⟨Z590,(R u124 Z1440 124),Z2700,(R Z3939 u126 126)⟩,⟨Z780,(R u98 Z1829 98),(R u128 (R u124 Z3114 124) 128),(R Z4035 u96 96)⟩,⟨(R u82 Z1012 82),Z2093,Z3572,(R Z4120 u120 120)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1285 u73 73) u81 81),(R (R Z2376 u112 112) u126 126),Z3852⟩,⟨Z630,Z1500,Z2756,(R Z3957 u120 120)⟩,⟨Z804,Z1892,Z3327,Z4054⟩,⟨(R u69 Z1063 69),(R u98 Z2145 98),Z3620,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4166 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3719⟩,⟨Z460,Z1341,(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z707,(R (R Z1631 u31 31) u64 64),(R u59 Z2927 59),Z3981⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 Z1962 40),Z3462,(R Z4076 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1181 u95 95) u119 119),(R u124 Z2265 124),Z3764⟩,⟨Z544,Z1394,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨(R (R Z749 u31 31) u47 47),Z1777,(R Z3016 u126 126),Z4022⟩,⟨(R u18 Z974 18),(R u40 Z2030 40),Z3524,Z4107⟩⟩,⟨⟨Z319,(R (R Z1233 u96 96) u120 120),Z2333,Z3816⟩,⟨Z596,(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨Z785,(R Z1850 u104 104),Z3197,Z4040⟩,⟨Z1027,(R (R Z2114 u73 73) u97 97),Z3594,Z4125⟩⟩,⟨⟨Z384,(R u18 Z1293 18),(R u40 Z2446 40),Z3861⟩,⟨(R Z643 u5 5),Z1504,Z2767,Z3963⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1899 u97 97),Z3339,Z4058⟩,⟨Z1076,(R u98 Z2154 98),Z3637,Z4144⟩⟩⟩,⟨⟨⟨Z185,Z1132,Z2223,Z3729⟩,⟨Z498,(R u59 Z1356 59),(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),Z2948,Z3993⟩,⟨Z936,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3467,Z4083⟩⟩,⟨⟨(R u69 Z276 69),Z1189,(R (R Z2297 u47 47) u61 61),Z3774⟩,⟨(R (R Z559 u67 67) u73 73),Z1406,Z2647,Z3929⟩,⟨(R Z772 u111 111),(R (R Z1794 u67 67) u97 97),(R u63 (R u59 Z3035 59) 63),Z4026⟩,⟨(R u82 Z997 82),Z2065,Z3539,Z4111⟩⟩,⟨⟨(R u69 Z328 69),Z1254,Z2341,Z3829⟩,⟨Z614,Z1478,Z2745,Z3949⟩,⟨Z790,Z1866,(R (R Z3201 u61 61) u64 64),Z4044⟩,⟨(R Z1046 u5 5),(R u34 Z2119 34),Z3603,(R Z4129 u120 120)⟩⟩,⟨⟨(R Z402 u104 104),(R u18 Z1303 18),Z2488,Z3874⟩,⟨(R u69 Z652 69),Z1513,(R (R Z2800 u120 120) u126 126),Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3384,Z4062⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3649,Z4148⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1155 u31 31) u55 55),Z2236,Z3739⟩,⟨Z513,Z1370,(R u59 Z2603 59),Z3913⟩,⟨Z720,(R u98 Z1737 98),(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨Z952,(R u40 Z2016 40),Z3493,Z4093⟩⟩,⟨⟨Z287,Z1197,(R (R Z2323 u111 111) u125 125),Z3799⟩,⟨Z565,Z1428,(R u124 Z2681 124),Z3934⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),(R u128 (R u124 Z3108 124) 128),(R Z4030 u120 120)⟩,⟨(R u82 Z1007 82),Z2077,Z3546,Z4116⟩⟩,⟨⟨Z335,Z1265,Z2345,Z3847⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z3953⟩,⟨Z794,Z1881,Z3319,(R Z4049 u126 126)⟩,⟨Z1053,(R u34 Z2132 34),Z3616,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1319 82),Z2513,Z3879⟩,⟨(R u69 Z659 69),Z1532,(R u40 Z2878 40),(R Z3972 u112 112)⟩,⟨(R u18 Z891 18),(R u34 Z1924 34),Z3439,(R Z4068 u96 96)⟩,⟨(R u18 Z1095 18),(R u59 Z2180 59),Z3682,(R Z4154 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4161 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),Z2200,Z3703⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2541,Z3900⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),(R u59 Z2916 59),(R Z3977 u120 120)⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3456,(R Z4073 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1178 u119 119),(R u124 Z2257 124),Z3759⟩,⟨Z525,(R Z1391 u123 123),Z2630,Z3919⟩,⟨Z735,Z1746,(R Z2989 u60 60),Z4018⟩,⟨Z970,(R u40 Z2025 40),Z3505,Z4104⟩⟩,⟨⟨Z310,Z1214,Z2329,Z3808⟩,⟨Z591,(R Z1441 u96 96),Z2707,Z3940⟩,⟨Z781,(R u98 Z1839 98),(R u128 (R u124 Z3115 124) 128),Z4036⟩,⟨Z1021,Z2096,Z3582,Z4121⟩⟩,⟨⟨Z346,(R (R Z1286 u73 73) u81 81),(R (R Z2378 u112 112) u126 126),Z3854⟩,⟨Z631,Z1501,Z2757,Z3958⟩,⟨Z805,(R u69 Z1893 69),Z3328,Z4055⟩,⟨Z1064,(R u98 Z2148 98),Z3632,(R (R Z4140 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3721⟩,⟨Z463,(R u59 Z1345 59),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z711,(R u34 (R u1 Z1663 1) 34),(R u59 Z2928 59),Z3983⟩,⟨Z917,(R (R Z1984 u47 47) u55 55),Z3463,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1182,(R u124 Z2269 124),Z3765⟩,⟨Z545,Z1395,(R Z2644 u123 123),(R Z3925 u96 96)⟩,⟨Z751,Z1778,(R u63 (R u59 Z3029 59) 63),Z4023⟩,⟨(R u18 Z981 18),(R u40 Z2031 40),Z3525,Z4108⟩⟩,⟨⟨Z320,(R (R Z1234 u96 96) u120 120),Z2335,Z3823⟩,⟨Z597,(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨Z786,Z1852,(R (R Z3198 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨Z1032,(R (R Z2115 u73 73) u97 97),Z3595,Z4126⟩⟩,⟨⟨Z387,(R u18 Z1297 18),(R u40 Z2450 40),Z3866⟩,⟨(R u69 Z646 69),Z1507,Z2768,Z3964⟩,⟨(R (R Z827 u96 96) u112 112),Z1905,Z3341,Z4059⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3639,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1151 u31 31) u55 55),Z2224,Z3733⟩,⟨(R (R Z509 u66 66) u73 73),(R u59 Z1357 59),(R u98 (R u82 Z2587 82) 98),(R Z3909 u112 112)⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),Z2958,Z3995⟩,⟨Z941,(R (R Z2010 u111 111) u119 119),Z3488,(R Z4085 u112 112)⟩⟩,⟨⟨(R u69 Z277 69),Z1190,(R (R Z2299 u47 47) u61 61),Z3784⟩,⟨(R (R Z560 u67 67) u73 73),Z1411,Z2653,Z3930⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),(R u63 (R u59 Z3036 59) 63),Z4027⟩,⟨(R u82 Z998 82),Z2068,Z3540,(R Z4113 u126 126)⟩⟩,⟨⟨(R u69 Z329 69),Z1259,Z2342,Z3830⟩,⟨Z616,Z1479,(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨Z791,(R Z1874 u5 5),(R Z3203 u64 64),Z4045⟩,⟨(R Z1048 u5 5),(R u34 Z2122 34),Z3613,Z4130⟩⟩,⟨⟨(R Z403 u104 104),(R u18 Z1305 18),Z2499,Z3875⟩,⟨(R u69 Z653 69),Z1515,(R (R Z2801 u120 120) u126 126),Z3969⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1916 34) 40),Z3385,(R Z4064 u126 126)⟩,⟨(R u18 Z1088 18),Z2166,Z3661,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1156,Z2241,Z3741⟩,⟨Z517,Z1375,(R u59 Z2609 59),(R Z3914 u120 120)⟩,⟨Z721,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨Z961,(R u40 Z2017 40),Z3495,(R Z4095 u120 120)⟩⟩,⟨⟨Z288,Z1200,(R Z2324 u111 111),Z3800⟩,⟨Z575,(R u124 Z1429 124),(R u124 Z2682 124),Z3935⟩,⟨Z777,(R u40 (R u34 Z1811 34) 40),(R u128 (R u124 Z3109 124) 128),Z4031⟩,⟨(R u82 Z1008 82),Z2083,Z3553,Z4117⟩⟩,⟨⟨Z336,Z1268,Z2351,Z3848⟩,⟨Z622,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3954⟩,⟨Z795,(R u69 Z1882 69),Z3321,(R Z4050 u96 96)⟩,⟨(R u69 Z1057 69),(R u34 Z2134 34),Z3617,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1322 82),Z2525,Z3881⟩,⟨Z660,Z1534,(R (R Z2881 u55 55) u64 64),Z3973⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3446,(R Z4069 u96 96)⟩,⟨(R u82 Z1103 82),(R u59 Z2186 59),Z3684,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
