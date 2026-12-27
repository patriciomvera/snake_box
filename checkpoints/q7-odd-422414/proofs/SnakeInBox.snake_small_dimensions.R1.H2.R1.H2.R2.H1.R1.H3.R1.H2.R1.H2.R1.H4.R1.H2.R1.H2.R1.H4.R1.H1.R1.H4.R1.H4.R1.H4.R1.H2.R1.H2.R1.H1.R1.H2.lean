import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816351084699) (lf 139104933028021) (lf 123158187999296)) (node (lf 120409073885339) (lf 6107537483) (lf 3522847) (lf 120409073885339)) (node (lf 3825541159) (lf 123709622509721) (lf 3375457) (lf 3825541159)) (node (lf 132503030800529) (lf 66528037642343) (lf 85772107743256) (lf 132503030800529))) (node (node (lf 1171471) (lf 106115557187741) (lf 2072701) (lf 119861129461846)) (node (lf 10805829783) (lf 794701) (lf 3457327) (lf 10805829783)) (node (lf 58827026554891) (lf 53332555817045) (lf 3441003) (lf 58827026554891)) (node (lf 7852171315) (lf 1630361895557480490) (lf 105563585773596) (lf 7852171315))) (node (node (lf 1237015) (lf 1532063) (lf 8658067577) (lf 138553901154406)) (node (lf 53328528744465) (lf 12470404365078758055954) (lf 3506491) (lf 53328528744465)) (node (lf 15906349229) (lf 138553499295962) (lf 3309941) (lf 15906349229)) (node (lf 1396146124410372118) (lf 70926084186217) (lf 128653464518686) (lf 1396146124410372118))) (node (node (lf 119307280507029) (lf 12953559201) (lf 3326211) (lf 119307280507029)) (node (lf 160532187676712) (lf 14497276054) (lf 3457359) (lf 160532187676712)) (node (lf 35737416622097) (lf 15101296800) (lf 3506559) (lf 35737416622097)) (node (lf 136901614297257) (lf 1666395090623021106) (lf 131953610063926) (lf 136901614297257)))) (node (node (node (lf 4764852231) (lf 35738222026781) (lf 66528305946681) (lf 133053792796736)) (node (lf 8117414157133615939732) (lf 7181262859) (lf 3260709) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 51133398278171) (lf 3228003) (lf 7046897705)) (node (lf 63225610018867) (lf 13282160193960348811304) (lf 105563317338136) (lf 63225610018867))) (node (node (lf 3154255887) (lf 139101174472885) (lf 14020102025498824769596) (lf 126458467762266)) (node (lf 18144022470673) (lf 925793) (lf 3211569) (lf 18144022470673)) (node (lf 10994736881380184383498) (lf 68725718605909) (lf 3178861) (lf 10994736881380184383498)) (node (lf 12416622771) (lf 1941613) (lf 126454307012636) (lf 12416622771))) (node (node (lf 30238650327059) (lf 864793395251757214) (lf 8658034801) (lf 136355548954736)) (node (lf 123705863954585) (lf 7852433491) (lf 3350935) (lf 123705863954585)) (node (lf 1360113478899417126) (lf 6376087639) (lf 3424633) (lf 1360113478899417126)) (node (lf 828762948696850582) (lf 132507057856689) (lf 105564793733166) (lf 828762948696850582))) (node (node (lf 32437673631771) (lf 178126521466952) (lf 3514795) (lf 32437673631771)) (node (lf 30239724216359) (lf 1777753) (lf 3424599) (lf 30239724216359)) (node (lf 62126769446957) (lf 194621209362531) (lf 95667175669776) (lf 62126769446957)) (node (lf 136902151184537) (lf 1990834) (lf 1523770) (lf 136902151184537)))) (node (node (node (lf 1812062219) (lf 33539064438813) (lf 13872528070709319761976) (lf 1785946)) (node (lf 18144022421519) (lf 7315497035) (lf 3211559) (lf 18144022421519)) (node (lf 15637815465) (lf 12765570287955624935450) (lf 3424615) (lf 15637815465)) (node (lf 63225610002451) (lf 132506789404841) (lf 123155503644696) (lf 63225610002451))) (node (node (lf 3154370575) (lf 139100905971869) (lf 139104664395965) (lf 138553095848026)) (node (lf 35736342749209) (lf 50033618231379) (lf 3408183) (lf 35736342749209)) (node (lf 3288703019) (lf 68725987057741) (lf 3375473) (lf 3288703019)) (node (lf 9002857885867424759956) (lf 13429788191944845393964) (lf 100066161770526) (lf 9002857885867424759956))) (node (node (lf 47830836371463) (lf 35738221944865) (lf 8657969217) (lf 47830836371463)) (node (lf 123705863938201) (lf 1761367) (lf 3522881) (lf 123705863938201)) (node (lf 11879702695) (lf 6376054815) (lf 3375485) (lf 11879702695)) (node (lf 35737953558553) (lf 16175136944) (lf 102266795671606) (lf 35737953558553))) (node (node (lf 50029859659795) (lf 5839052807) (lf 3162391) (lf 50029859659795)) (node (lf 56628540137479) (lf 66526963769431) (lf 3440987) (lf 56628540137479)) (node (lf 91882494582086001678942224) (lf 1612345848116297766) (lf 1179664) (lf 91882494582086001678942224)) (node (lf 33539064487963) (lf 66528306159669) (lf 126456320278586) (lf 33539064487963)))) (node (node (node (lf 5033385995) (lf 68723839311901) (lf 136905574121656) (lf 1966192)) (node (lf 10551960966121102950414) (lf 614415) (lf 3309867) (lf 10551960966121102950414)) (node (lf 58827026571307) (lf 14765744282) (lf 3211625) (lf 58827026571307)) (node (lf 133603213631667) (lf 1925227) (lf 138548666662936) (lf 133603213631667))) (node (node (lf 5570224147) (lf 1581231) (lf 139104597278908) (lf 136354475212896)) (node (lf 53330676293663) (lf 63228026216531) (lf 3211577) (lf 53330676293663)) (node (lf 7315267629) (lf 139103322218715) (lf 3391859) (lf 7315267629)) (node (lf 31339772698647) (lf 131957302050988) (lf 117658348077086) (lf 31339772698647))) (node (node (lf 118208171548823) (lf 11806492703664571285536) (lf 3195139) (lf 118208171548823)) (node (lf 106113677861009) (lf 12617996333166656897046) (lf 3260741) (lf 106113677861009)) (node (lf 35737416622125) (lf 123709890961569) (lf 3383707) (lf 35737416622125)) (node (lf 66524816023605) (lf 64329148424243) (lf 119858981978166) (lf 66524816023605))) (node (node (lf 50031738707987) (lf 7047028807) (lf 3408159) (lf 50031738707987)) (node (lf 127005875314855) (lf 66526963769417) (lf 3178845) (lf 127005875314855)) (node (lf 106114751766673) (lf 15571148966) (lf 128652524994576) (lf 106114751766673)) (node (lf 1414163272303001626) (lf 13724936103172250435636) (lf 138550948364346) (lf 1414163272303001626))))) (node (node (node (node (lf 141838208024582) (lf 1548349) (lf 138554908754100) (lf 126456722931776)) (node (lf 102265185861787) (lf 7181279307) (lf 3178789) (lf 102265185861787)) (node (lf 7046766631) (lf 136903762043033) (lf 3490145) (lf 7046766631)) (node (lf 132504104607889) (lf 62129454243913) (lf 86871619387416) (lf 132504104607889))) (node (node (lf 17043571204103) (lf 139101174472891) (lf 68727329366077) (lf 123159664394326)) (node (lf 720663361889681550) (lf 925773) (lf 3506479) (lf 720663361889681550)) (node (lf 58827831861259) (lf 53332555817037) (lf 3457387) (lf 58827831861259)) (node (lf 4094107701) (lf 1933547) (lf 1277980) (lf 4094107701))) (node (node (lf 30238650343447) (lf 1499311) (lf 8658067569) (lf 131957099724906)) (node (lf 53330676293657) (lf 12470512451469814947858) (lf 3522875) (lf 53330676293657)) (node (lf 1433647) (lf 6510338139) (lf 3342709) (lf 1433647)) (node (lf 12282388647) (lf 62129722695729) (lf 131951999451166) (lf 12282388647))) (node (node (lf 119309428007063) (lf 12953526433) (lf 3350935) (lf 119309428007063)) (node (lf 1482925) (lf 14497276054) (lf 3490127) (lf 1482925)) (node (lf 62126769446959) (lf 15101264032) (lf 3539327) (lf 62126769446959)) (node (lf 136902151184565) (lf 1999091) (lf 136351656640566) (lf 136902151184565)))) (node (node (node (lf 2617434119) (lf 68723839311931) (lf 13872528070710125199448) (lf 136352327729216)) (node (lf 1302559) (lf 12175328519691929477130) (lf 3309861) (lf 1302559)) (node (lf 12416524455) (lf 51133398212635) (lf 3309923) (lf 12416524455)) (node (lf 63225475784723) (lf 13282196222757367775272) (lf 1245208) (lf 63225475784723))) (node (node (lf 25840603750411) (lf 106115557073053) (lf 14020102025498287898684) (lf 128657491050586)) (node (lf 35736342749213) (lf 794641) (lf 3162419) (lf 35736342749213)) (node (lf 129205167055019) (lf 51133398229021) (lf 3244397) (lf 129205167055019)) (node (lf 16443154611) (lf 68727060930667) (lf 131951865233436) (lf 16443154611))) (node (node (lf 47830836371475) (lf 1581121) (lf 8658034785) (lf 138554572243056)) (node (lf 123708011454623) (lf 6241853525) (lf 3375425) (lf 123708011454623)) (node (lf 1360113478899417102) (lf 778331) (lf 3449251) (lf 1360113478899417102)) (node (lf 1515577) (lf 16175169768) (lf 1425454) (lf 1515577))) (node (node (lf 50029859676187) (lf 5839069255) (lf 3547567) (lf 50029859676187)) (node (lf 56628540153895) (lf 53332287348821) (lf 3473751) (lf 56628540153895)) (node (lf 35737416572945) (lf 194621209395299) (lf 100065222246416) (lf 35737416572945)) (node (lf 136901614182553) (lf 2007157) (lf 117660227125306) (lf 136901614182553)))) (node (node (node (lf 2885804043) (lf 68723570860061) (lf 136905641238745) (lf 1835104)) (node (lf 17044242358287) (lf 761933) (lf 3309863) (lf 17044242358287)) (node (lf 15637881001) (lf 12765570287405265141786) (lf 3457383) (lf 15637881001)) (node (lf 11289920813158069854226) (lf 136904835915945) (lf 128653061865496) (lf 11289920813158069854226))) (node (node (lf 1187857) (lf 139100905906333) (lf 139104127525053) (lf 126458870415456)) (node (lf 53328528793625) (lf 63227757764691) (lf 3424567) (lf 53328528793625)) (node (lf 4094009387) (lf 68725987057693) (lf 3457393) (lf 4094009387)) (node (lf 1499191) (lf 13429788193594314162220) (lf 102265185058846) (lf 1499191))) (node (node (lf 47832447049751) (lf 35737953509409) (lf 8657838145) (lf 47832447049751)) (node (lf 106113677893777) (lf 48934106587159) (lf 3547567) (lf 106113677893777)) (node (lf 11745452199) (lf 778271) (lf 3391869) (lf 11745452199)) (node (lf 66524816023607) (lf 132506990739632) (lf 105565330604086) (lf 66524816023607))) (node (node (lf 32437673615371) (lf 6912794631) (lf 3277083) (lf 32437673615371)) (node (lf 10847144907794660253702) (lf 66526426882121) (lf 3473755) (lf 10847144907794660253702)) (node (lf 91882494649641645356941328) (lf 1612345298024710182) (lf 119856431841296) (lf 91882494649641645356941328)) (node (lf 33539064422427) (lf 68727329415253) (lf 128655343566906) (lf 33539064422427)))) (node (node (node (lf 5033517067) (lf 95509714816837451367415836) (lf 136905573990584) (lf 1982578)) (node (lf 10551960965571011592206) (lf 581647) (lf 3359023) (lf 10551960965571011592206)) (node (lf 58827831877675) (lf 14765744282) (lf 3309929) (lf 58827831877675)) (node (lf 102266796671155) (lf 1630362445917470794) (lf 86871887822876) (lf 102266796671155))) (node (node (lf 5570256915) (lf 1581215) (lf 139104060407996) (lf 138553498501216)) (node (lf 35736342732825) (lf 50033618214931) (lf 3359035) (lf 35736342732825)) (node (lf 7315365933) (lf 123709890977949) (lf 3424627) (lf 7315365933)) (node (lf 1396146674501828646) (lf 138554371817644) (lf 119857371365406) (lf 1396146674501828646))) (node (node (lf 100066162573463) (lf 11806492703664302850080) (lf 3260675) (lf 100066162573463)) (node (lf 123705863905425) (lf 12617996333166656798742) (lf 3293509) (lf 123705863905425)) (node (lf 26941189365777) (lf 15101296856) (lf 3408255) (lf 26941189365777)) (node (lf 35737953443865) (lf 1666395641519816786) (lf 123157516910646) (lf 35737953443865))) (node (node (lf 50031738707979) (lf 729161) (lf 3440927) (lf 50031738707979)) (node (lf 127005875364007) (lf 53332287234073) (lf 3244381) (lf 127005875364007)) (node (lf 132504104607917) (lf 15571148966) (lf 131951059927056) (lf 132504104607917)) (node (lf 1414163272302936090) (lf 139104933028083) (lf 1572928) (lf 1414163272302936090))))) (node (node (node (node (lf 1543626759) (lf 35738222026805) (lf 138555110105268) (lf 128655746220096)) (node (lf 1286173) (lf 7181393995) (lf 3195173) (lf 1286173)) (node (lf 3825606697) (lf 136904298930329) (lf 3514795) (lf 3825606697)) (node (lf 1466419) (lf 62129454243881) (lf 100065759117336) (lf 1466419))) (node (node (lf 25840603766799) (lf 139100906021045) (lf 14020102025498824900700) (lf 131955757547606)) (node (lf 1318945) (lf 794697) (lf 3522863) (lf 1318945)) (node (lf 10994520702001000833034) (lf 68725987057755) (lf 3506539) (lf 10994520702001000833034)) (node (lf 7852204085) (lf 15839617194) (lf 119857237147676) (lf 7852204085))) (node (node (lf 47830836387863) (lf 1499295) (lf 8658067553) (lf 136355146301546)) (node (lf 53330676293649) (lf 5973385299) (lf 3178813) (lf 53330676293649)) (node (lf 26941189349415) (lf 794719) (lf 3252619) (lf 26941189349415)) (node (lf 12282388631) (lf 70926084153393) (lf 136350046027806) (lf 12282388631))) (node (node (lf 7969822190145161576584) (lf 12953460897) (lf 3449251) (lf 7969822190145161576584)) (node (lf 12081004712) (lf 14497276054) (lf 3277139) (lf 12081004712)) (node (lf 62125695688721) (lf 63229100089443) (lf 83572547584016) (lf 62125695688721)) (node (lf 106115288604825) (lf 16376553650) (lf 138550679928886) (lf 106115288604825)))) (node (node (node (lf 4764917767) (lf 33539064504349) (lf 13872528070710125199416) (lf 138551351017536)) (node (lf 18144022454295) (lf 630859) (lf 3326245) (lf 18144022454295)) (node (lf 15637749927) (lf 12765570287955625001034) (lf 3342691) (lf 15637749927)) (node (lf 32439284424723) (lf 13282196226605859799080) (lf 117657945423896) (lf 32439284424723))) (node (node (lf 2080497675) (lf 139101174472877) (lf 139104664527069) (lf 131956025983066)) (node (lf 53328528793629) (lf 925713) (lf 3277107) (lf 53328528793629)) (node (lf 102266259734699) (lf 68725718605853) (lf 3342701) (lf 102266259734699)) (node (lf 16443187381) (lf 68726792478765) (lf 136349911810076) (lf 16443187381))) (node (node (lf 47832446984211) (lf 35738222010417) (lf 8658034753) (lf 138554706460786)) (node (lf 88521223381137) (lf 7852466261) (lf 3408193) (lf 88521223381137)) (node (lf 1360113478899384334) (lf 6376087583) (lf 3187075) (lf 1360113478899384334)) (node (lf 35737953558581) (lf 132506990739632) (lf 131953073193006) (lf 35737953558581))) (node (node (lf 50031738724379) (lf 56630687899719) (lf 3383707) (lf 50031738724379)) (node (lf 30239724199943) (lf 66526426882133) (lf 3490135) (lf 30239724199943)) (node (lf 62126769446953) (lf 1892455) (lf 102264245534736) (lf 62126769446953)) (node (lf 1531963) (lf 68727597867123) (lf 119859250413626) (lf 1531963)))) (node (node (node (lf 5033287691) (lf 35738221977629) (lf 136905641238713) (lf 1884262)) (node (lf 10551960966121102983190) (lf 893005) (lf 3162411) (lf 10551960966121102983190)) (node (lf 1400875) (lf 1802459) (lf 3506535) (lf 1400875)) (node (lf 11289920815357093109778) (lf 136905372803241) (lf 131951596797976) (lf 11289920815357093109778))) (node (node (lf 1812127763) (lf 1581243) (lf 139104597410012) (lf 128657893703776)) (node (lf 35736342749201) (lf 63228026200147) (lf 3473719) (lf 35736342749201)) (node (lf 7315234859) (lf 105180088500219139439820828) (lf 3482023) (lf 7315234859)) (node (lf 31339772796967) (lf 139104396091627) (lf 105563719991326) (lf 31339772796967))) (node (node (lf 47832446984199) (lf 11806492703664571351088) (lf 3162371) (lf 47832446984199)) (node (lf 123705863938193) (lf 47834326425623) (lf 3178821) (lf 123705863938193)) (node (lf 792729753094504590) (lf 6510321753) (lf 3416479) (lf 792729753094504590)) (node (lf 66524279136281) (lf 1990771) (lf 1490998) (lf 66524279136281))) (node (node (lf 50029859659787) (lf 56630687883271) (lf 3293467) (lf 50029859659787)) (node (lf 10847144912192706764806) (lf 66526963769429) (lf 3490139) (lf 10847144912192706764806)) (node (lf 106114751783057) (lf 1900775) (lf 123154966773776) (lf 106114751783057)) (node (lf 32439015923739) (lf 68727329415221) (lf 131953878499386) (lf 32439015923739)))) (node (node (node (lf 80396297311661228071944203) (lf 95509714830349899516968988) (lf 136904768684216) (lf 2031736)) (node (lf 88521357615255) (lf 5033746447) (lf 3408175) (lf 88521357615255)) (node (lf 32438747488267) (lf 1794202) (lf 3342697) (lf 32438747488267)) (node (lf 133053390700723) (lf 1630362445917470762) (lf 100066027552796) (lf 133053390700723))) (node (node (lf 5570453523) (lf 1532087) (lf 1139544861982818492) (lf 128658296356966)) (node (lf 53328528777241) (lf 63227757748243) (lf 3391803) (lf 53328528777241)) (node (lf 11879686315) (lf 139103053766813) (lf 3178869) (lf 11879686315)) (node (lf 1396146674501828630) (lf 138554573168812) (lf 123155906297886) (lf 1396146674501828630))) (node (node (lf 117659959279767) (lf 12953559225) (lf 3285391) (lf 117659959279767)) (node (lf 123708011454617) (lf 12617996332616565440534) (lf 3342661) (lf 123708011454617)) (node (lf 35737416622121) (lf 123709823844512) (lf 3441023) (lf 35737416622121)) (node (lf 66524816023577) (lf 1666395641519816754) (lf 126456051843126) (lf 66524816023577))) (node (node (lf 85232590831888008332066826) (lf 860233) (lf 3473695) (lf 85232590831888008332066826)) (node (lf 100067236446375) (lf 66526963769369) (lf 3342685) (lf 100067236446375)) (node (lf 106114751733905) (lf 1892518) (lf 136349106503696) (lf 106114751733905)) (node (lf 1414162721943142426) (lf 136905641320629) (lf 117660629778496) (lf 1414162721943142426))))) (node (node (node (node (lf 2617368583) (lf 35738222026797) (lf 2039929) (lf 131954281152576)) (node (lf 121508719730843) (lf 6107521035) (lf 3227941) (lf 121508719730843)) (node (lf 7046832169) (lf 1794139) (lf 3162467) (lf 7046832169)) (node (lf 32439284441139) (lf 66528037642281) (lf 102264782405656) (lf 32439284441139))) (node (node (lf 2080514063) (lf 106115557138589) (lf 14020102025498824900668) (lf 123159932829786)) (node (lf 18144022470681) (lf 925769) (lf 3178801) (lf 18144022470681)) (node (lf 10994736874783114616842) (lf 53332555816989) (lf 3539307) (lf 10994736874783114616842)) (node (lf 7852236853) (lf 1925290) (lf 123155772080156) (lf 7852236853))) (node (node (lf 47832447000599) (lf 1433759) (lf 8658067521) (lf 138554169589866)) (node (lf 123705863954589) (lf 6241820755) (lf 3277117) (lf 123705863954589)) (node (lf 25841409253391) (lf 6510338079) (lf 3375481) (lf 25841409253391)) (node (lf 12282290327) (lf 13577380161132188991536) (lf 138549069316126) (lf 12282290327))) (node (node (lf 1269787) (lf 869298094524989600) (lf 3482023) (lf 1269787)) (node (lf 1368103) (lf 1761430) (lf 3293523) (lf 1368103)) (node (lf 35737416605713) (lf 194620672491619) (lf 86871082516496) (lf 35737416605713)) (node (lf 136902151184553) (lf 16376553650) (lf 105565599039546) (lf 136902151184553)))) (node (node (node (lf 92919001391241) (lf 68723570860085) (lf 13872528070710125068344) (lf 1753174)) (node (lf 18144022454287) (lf 6241755211) (lf 3162407) (lf 18144022454287)) (node (lf 12416589993) (lf 12765570287955625000986) (lf 3408231) (lf 12416589993)) (node (lf 63225878470707) (lf 136905372803303) (lf 119856968712216) (lf 63225878470707))) (node (node (lf 2080497671) (lf 139101174472861) (lf 139104664527037) (lf 136354072559706)) (node (lf 18144022437905) (lf 7584096329) (lf 3359031) (lf 18144022437905)) (node (lf 128655344124075) (lf 68725987057749) (lf 3285391) (lf 128655344124075)) (node (lf 16443220149) (lf 13429734148749316948012) (lf 138548935098396) (lf 16443220149))) (node (node (lf 30238650327047) (lf 35738222010401) (lf 8657969249) (lf 138555109113976)) (node (lf 106113677893785) (lf 7852499029) (lf 3440961) (lf 106113677893785)) (node (lf 1360112928808026126) (lf 778327) (lf 3219847) (lf 1360112928808026126)) (node (lf 35737953558569) (lf 16175169712) (lf 136351119769646) (lf 35737953558569))) (node (node (lf 32437673615379) (lf 6912925767) (lf 3391755) (lf 32437673615379)) (node (lf 56628540203047) (lf 53332287348809) (lf 3391835) (lf 56628540203047)) (node (lf 62126769446929) (lf 1612345848116297798) (lf 105562780467216) (lf 62126769446929)) (node (lf 33539064487979) (lf 66528306159701) (lf 123157785346106) (lf 33539064487979)))) (node (node (node (lf 2885902347) (lf 68723839311925) (lf 136904835801273) (lf 1917034)) (node (lf 10551960966121102983182) (lf 7315628109) (lf 3244331) (lf 10551960966121102983182)) (node (lf 32438747504683) (lf 14765744282) (lf 3539303) (lf 32438747504683)) (node (lf 133602945179827) (lf 136355549880488) (lf 136349643374616) (lf 133602945179827))) (node (node (lf 3422740499) (lf 1581239) (lf 139104597409980) (lf 131956428636256)) (node (lf 53328528793617) (lf 63227623530515) (lf 3522871) (lf 53328528793617)) (node (lf 4094042157) (lf 105181121531399715324264476) (lf 3359091) (lf 4094042157)) (node (lf 31339772796951) (lf 139104396091565) (lf 1294366) (lf 31339772796951))) (node (node (lf 84023517438318590189256710) (lf 11806492703664571351072) (lf 3187075) (lf 84023517438318590189256710)) (node (lf 123708011454621) (lf 12617996333166656897094) (lf 3227973) (lf 123708011454621)) (node (lf 1450033) (lf 106390194929471084095537184) (lf 3359103) (lf 1450033)) (node (lf 35737953542169) (lf 64329148555315) (lf 117659958689846) (lf 35737953542169))) (node (node (lf 50031738740763) (lf 598087) (lf 3359007) (lf 50031738740763)) (node (lf 127005338443943) (lf 53332287332377) (lf 3539291) (lf 127005338443943)) (node (lf 132503030849681) (lf 15571148966) (lf 126453501706256) (lf 132503030849681)) (node (lf 1414163272303001642) (lf 13724918087124272185396) (lf 136351925076026) (lf 1414163272303001642)))) (node (node (node (lf 15944059559947) (lf 106115557187765) (lf 1121530463204868280) (lf 2064508)) (node (lf 10805829787) (lf 1504253957554880526) (lf 3440943) (lf 10805829787)) (node (lf 58827831894059) (lf 1810525) (lf 3391851) (lf 58827831894059)) (node (lf 4094074931) (lf 1630362445917274154) (lf 102265050841116) (lf 4094074931))) (node (node (lf 99516339658901) (lf 1532079) (lf 25636634718) (lf 131956831289446)) (node (lf 53330676293661) (lf 63228026183699) (lf 3473723) (lf 53330676293661)) (node (lf 15906218155) (lf 139103322218653) (lf 3277173) (lf 15906218155)) (node (lf 1396146674501730326) (lf 1974385) (lf 126454441230366) (lf 1396146674501730326))) (node (node (lf 1253401) (lf 12953559217) (lf 3293443) (lf 1253401)) (node (lf 123708011454609) (lf 1769687) (lf 3293515) (lf 123708011454609)) (node (lf 26941189333009) (lf 123709823844512) (lf 3473791) (lf 26941189333009)) (node (lf 94300641436780481642561560) (lf 1666395641519685682) (lf 128655075131446) (lf 94300641436780481642561560))) (node (node (lf 120407194837147) (lf 7047159881) (lf 3490079) (lf 120407194837147)) (node (lf 3288670247) (lf 136904298930391) (lf 3318163) (lf 3288670247)) (node (lf 132504104607913) (lf 1908841) (lf 138548129792016) (lf 132504104607913)) (node (lf 103916399648939) (lf 139104664576181) (lf 119859653066816) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19460b2816f0b91 0x19442b481630add 0x11de2ac84768ad3 0x152c24f46518996) (w 0x132a32ac5110ca7 0x1dc04a46578ab2 0x134623584d08cb3 0x133c2a4c54b0a91)) (q (w 0x197603b85ee8cb7 0x197e31480770be1 0x11b62368557087d 0x1404330c5590aad) (w 0x156425d4501887e 0x136c27f848a8977 0x144a331c26901c2 0x19961b9851388ce))) (q (q (w 0x10fc330c6610a8d 0x126e32b849a8ccf 0x1202334c10d072d 0x3bc0a4466b88d6) (w 0x19be0b1825a8cdb 0x158a338c561087d 0x1206240843f08d6 0x19ce250853508f9)) (q (w 0x169233ac2090b55 0x25a33bc2570412 0x19ee05c867980ee 0x15d233ec11f0295) (w 0x12aa33fc0b9016a 0x3840c984830a9a 0x1a060e981ba8957 0x1012341c20b04a9)))) (q (q (q (w 0x19cc04b4685835a 0x6a60d4819a8d0f 0x7dc344c4bb0995 0x111405c820b04ae) (w 0x1a361da83ca8d17 0x9a427d854509ad 0xc0c20e44fb866a 0xf9e1fd83e68d1f)) (q (w 0xd8a348c3b50745 0x14142814693860a 0x138629a84e08a07 0x1a562de84530b69) (w 0x1a5e2c484530b21 0x12ca271c50509c5 0x1554266446588ca 0x11a426046998aa6))) (q (q (w 0x12f62aa84bc8d37 0x1a6c27a469d88f2 0x189c22985fe8d37 0x15762ae843e8d3f) (w 0x1a861a5834f0c41 0x1282351c33906c1 0x156425746a588ce 0x1a9e32d840e895f)) (q (w 0x7e2257c4af0995 0x152c27446a9830a 0x1aae232847a89d3 0x10fc25085350abd) (w 0x1292356c14d0943 0x15542a944a588d6 0x11a6234847e8d5f 0x18e223fc3030835))))) (q (q (q (q (w 0x1ac62ed860103a6 0x38425c854f0909 0x65422e84ac8973 0x135413441958912) (w 0x384231848c88bb 0x7e425e84b088c7 0x1554277448d8382 0x1ad622085c68d67)) (q (w 0x18e235bc4e108f9 0x12ca35cc4450882 0x8242d744b38ca6 0x195c2ab46538416) (w 0x16a22abc43f04b2 0x170232bc5f10412 0xd9431a46bb86ca 0x53433980988d7b))) (q (q (w 0x16fc03485a88d7f 0x14142b046c18be2 0x1b0e24080988ac3 0xf42233c4670a65) (w 0x47c0fd453386fe 0x58412d46c58426 0x1b262a5853a8d8f 0xf3229bc5590a6d)) (q (w 0x44c1e843cd8752 0x10a434c82568227 0x176407786288ab3 0x14e42aa84b08d97) (w 0x12ce259814e8d9b 0x120c367c54d08a9 0x484368c0e10006 0xfb42e241218232)))) (q (q (q (w 0x1b562aa85388da7 0xf2a36bc11f029d 0x155428746d98752 0x1b4c2e346db8a72) (w 0x52c24d82588da7 0x115c22a80028937 0x115e25e850e88ab 0x127236ec3ed07bd)) (q (w 0x74c2cb46df8aaa 0x47c2e746e183a2 0x11ac26145cf8bee 0x130e077837288d7) (w 0x96a25dc4bb0aa1 0xed41d246e383a6 0xfac1018438874b 0x1b9e1da84348dcb))) (q (q (w 0x1872374c1d30b69 0x184a375c5fb03a6 0x1b7c29c4345868a 0x1bb629a85228a73) (w 0x63c0fc44bf897e 0x1bc608f839e8ddf 0x12fe1cf84bf03f5 0x12c4379c5550a3d)) (q (w 0x14ec2a585208deb 0x14ee23581f68a43 0xd6a28fc6df0a3d 0x5842bd46df8672) (w 0x17360a181630b9a 0x182a37bc3ab0855 0x152c28846f983aa 0x152e10985a08a23)))))) (q (q (q (q (q (w 0x181237dc0c706c1 0xe7a37ec60306ca 0x1b3c26a46ff8dda 0x1b4226ac2690006) (w 0x1012367c187031a 0x1842218c431035e 0xdfc20c47018696 0x1c161a7860e8e07)) (q (w 0x382383c33b0631 0x11404a4195832a 0x6641f4470986a2 0x1c2e2aa84788333) (w 0x2d40fc869d012d 0x1984207470d8416 0x1c3e1f68661887e 0x156a280c50106ad))) (q (q (w 0x10fc18687118d66 0xa0414384d48e27 0x1c5e34e81fa8e2b 0x1aae0de86ab0131) (w 0x1a9e22686a704ad 0xf4238cc3ab0735 0x1c2c277471b871e 0xaec15884d489df)) (q (w 0xa1403583108e17 0x13d428286708e3b 0x148c29a84f28e3f 0x14d603480948a47) (w 0xdda390c3250621 0x9a207cc0f90722 0x13b2391c4dd054a 0x19622b0c43f0ac2)))) (q (q (q (w 0x156c21f47258902 0x1ca619985008e4f 0x156a395c3250a01 0x154e21f85530aaa) (w 0x13741344425884a 0x156e2a8842689bb 0x10fa396c50509d9 0x11ac2b1455f8abe)) (q (w 0x1cc621f81fd0e5f 0x158c25bc4d3096d 0xd82269c43f037a 0x12dc0e04733814a) (w 0x1cde02980948e6b 0xe4c1bb810b0839 0xe4e26b82688217 0x135e1ba866906f9))) (q (q (w 0x10a2334c07703f9 0x1dc188473987d6 0x136e26d82688e77 0xf8c1f481ab0809) (w 0x199e33384108e7b 0x10fa27ac50509e9 0xdfc1b7472f8e5e 0x13b428283cb0a2a)) (q (w 0x141602981bc89db 0xc3a28ac72f03f1 0x25a388c43f0e22 0x74412d472f804e) (w 0x19661a686588e7f 0x19ea390c3430e41 0xd0c395467b868e 0x117e22f80028e57))))) (q (q (q (q (w 0xa230c4610005 0x116c001445988b2 0x76237801c8007 0x38222dc48301c1) (w 0x121c070446f890a 0x121624480e08907 0x9a2070c48b01c1 0x158c21f426989b2)) (q (w 0x762aa801c887f 0x11c2243c54d0a0d 0x153424744718a9a 0x122e2a684948913) (w 0x11ba22cc54f08b1 0x1514284446f8a9e 0x120e2a28482891f 0xa1c9c5450725))) (q (q (w 0x14bc24240038a5e 0x9a62978268890b 0x137a23ac4ff08e9 0x13fc273449589fe) (w 0x117e27f845e89b3 0x118226dc4ff09b5 0x111c34144618992 0x137e1a887368993)) (q (w 0xa7a273c4450e55 0x138418982dd0126 0x15742af86b309d2 0xc7c1b044ff8e4e) (w 0x142610482568a0f 0x7e2297c46d0995 0x1a40fc45458416 0xa7c35b80968a9b)))) (q (q (q (w 0x10e40a083b88a9f 0x9c413584d48773 0x9c6297825a84d7 0x2522aac0d506c1) (w 0x46c33144818902 0x198e03587088ac7 0x1c5218cc0670631 0x154c21442bf857e)) (q (w 0x14be29782568d07 0xef21ecc3d90851 0x146a1dec3a7027e 0x14641c446b789b6) (w 0x1bb4275451988de 0x9bc1b282d70736 0x10d2275c2b9050a 0xcb418743b98772))) (q (q (w 0x4d41d9472b80d6 0xa1438947378736 0x1d0608483888e27 0x14b23a1c05905c1) (w 0x14ac1d7474588c6 0x1b661bf86d88e8f 0xf92050c0a105c1 0x1d04207474987fe)) (q (w 0xf4160440b8816 0xe6a01ec3dd07b6 0x14723a0c297051e 0xfac1f2474b88c6) (w 0x1d3e265825a8e9b 0xb5a3a8c20b0aad 0x1024214475384de 0x1d5e24383688eab))))))) (q (q (q (q (q (q (w 0xf323acc30106b9 0x10417043cd86fe 0x198437282568eb7 0xef61de83a28dcb) (w 0x125e2418497024d 0x106a3aec183079d 0x82c12b475f85d2 0x1d8e10582588ec3)) (q (w 0x3ca3b2c38f06e9 0x1b241ed47678922 0x6bc20147698aba 0x8ce119843a8807) (w 0xd6a0f0c1e10839 0xad415f441d863e 0x1d4e15c8752857f 0x10c04a45618ac2))) (q (q (w 0x1db602082e68ed7 0x12a23b7c13f0259 0x10a20b8c17108de 0x5b423144a987da) (w 0x14c04c477182d2 0x136c2a083f68ee7 0x1962166c2cd0a83 0x3fc3b3477580a6)) (q (w 0x1dde1da83ce8ecf 0xb623bcc1230741 0xae416b477b8572 0x1dfe1f686a68efb) (w 0xd8a34dc69b03f5 0x10c355478184ca 0x1e0e23581fa8d57 0xc3a088c111072d)))) (q (q (q (w 0x122c094439780da 0xc04172478588b6 0x178415485da8f0f 0x1e2e155856a8f13) (w 0x17820eec1dd0bc5 0x1cc230478d8552 0x85c12b478f80de 0x69421441d983b2)) (q (w 0x116a3c8c21704ae 0x10e23c9c15902ba 0x3dc1bb42318462 0x1e56229867081ef) (w 0x1e5e035834d012d 0xf6a3ccc18f07b9 0x1c6431d43db8db6 0xf8c0d5819a8db7))) (q (q (w 0x4cc368419b87d2 0xdf408680fc8357 0x1dbc1d1479b86ea 0x8ec2fd476f874e) (w 0x1e7e0c783de8f3b 0x5221efc6d507bd 0x63c0dd47a1894a 0x1cfe0b1873e8f47)) (q (w 0x143a3d2c14503ed 0xcf418d450f8de6 0x18ca3d3c07f0637 0xe3c1bb47a981de) (w 0x61c10781f686ef 0x1eae1fd83e2841f 0x159a3d6c2a90c01 0x1b0a014c0290062))))) (q (q (q (q (w 0x1ea42ed47af8062 0x1ec602982d88f53 0x15ba3d6c7ad0c0d 0x1ece30085b5016e) (w 0x18fa3dac2a90b79 0x1ed42e147b78552 0x14ee29d843e8f6b 0x117c24c47b98416)) (q (w 0x1a1634283e48933 0x1eee301826f0bf9 0x15b62b682ab0bdd 0x15f23dec2a90c59) (w 0xa0438547bf8556 0x2941b147c1850e 0x100411284368f87 0x10b4087841e844b))) (q (q (w 0x43e1ca83cb07a2 0xdba20fc2850621 0x47c1ce43db87b6 0x3ec11e812c8f8b) (w 0x18ec225864e825b 0x19942af46b98d72 0x5041e7466586ca 0x1f261ca83d08f8f)) (q (w 0x16f23b5c0a70ed5 0x31633f8567018a 0x1eca33fc2370ba9 0x111c3b140c5818a) (w 0x1cee1a6873a8ec7 0x1bda254c4410951 0xd443d846f78886 0x1dee1a4877a8f63)))) (q (q (q (w 0x1caa38ec34b0e39 0xd4c397472b869a 0xd361a686788e5f 0x198a33cc34b0ea5) (w 0x11040ec4663814e 0xd461a8877283b3 0x15823a9c3470f29 0x110438745618696)) (q (w 0x156622385588e1f 0x7223b9c4470f21 0xd4c27f412d825a 0x13fe1a4877c8393) (w 0x1c4a39fc4510e7d 0x111c3a847138696 0x1df622387b88ea3 0xf921a7c34f09d5))) (q (q (w 0xd941b84405880a 0x1e46155857e89d7 0x19021b5c50d06d5 0x1d2c1c5479584de) (w 0x116c3ab839c8717 0x1d5e14283a08e97 0x131a3d9c3b7079d 0xfb42f144c7890a)) (q (w 0x1ce639c841a8f73 0x12a23e5c2a309b9 0x10a22a9c4410aa6 0x5fc1e7474d8e9a) (w 0x1f3e0c781bc8f9b 0x1f4633884e3053d 0x3923e9c17f0f91 0x1f123d9c4010f66)))))) (q (q (q (q (q (w 0xd9407783710a1e 0xf8c2f485d50c36 0xed42e586170c2a 0xe3c3d984370752) (w 0x8d411b83d106fe 0x1062287c7d30472 0x16923d9c4370792 0x25c1a687d580d2)) (q (w 0x1ece3d9850e8faf 0xd943e2852107b9 0x14e40a44521831e 0x1004072453987ba) (w 0x143c0bd87d30f66 0x143e11c85ca8803 0x8a4116c22d01c9 0xf4a3d9c4010453))) (q (q (w 0x10041ca8419085e 0x12fa1e9c7b302fe 0xa143134401823e 0x12fe03b87d48833) (w 0xf4c0f381e30459 0xf2c20a8436845b 0x392116c3d3045a 0x78c1168415876e)) (q (w 0x6ea0f3c3d303ce 0xd9407787c50dea 0x8d42f4422d831e 0xa4416486b687a7) (w 0xf7413c8107071a 0xdc41b983a107c2 0xd9408f822d0292 0x12d437685130d4a)))) (q (q (q (w 0x63c0dd84b10daa 0x10c2c6422d81de 0x1dc2cd44b180a6 0x1ac2cf44b580da) (w 0x161402285d68b1b 0x2cc2ba44b18962 0x1e8421f40af815e 0x1ade14984d48baf)) (q (w 0x157a2a7c3530a9d 0x14c0df46f58886 0x52400981aa8f43 0x1a43b547b3829a) (w 0x1f4e0b182588ed7 0x3823eac18d0381 0x1e7a3ecc101034a 0xfac3af479f8572))) (q (q (w 0x17342b486068ebf 0x177c077863c8ad3 0x9c22e6c14d0cfa 0x1a6c188427183a6) (w 0x1f6e19784da8d37 0x13723eec1af0809 0x1f6a3efc331065e 0x2c07943318662)) (q (w 0x1f86376839c8fb7 0x106a3f1c07308a9 0x120c3a347e5860a 0x1e0e3c1843e8e8f) (w 0xd1e1a380b90a5d 0x1d323f3c0a50a0d 0x1a7404d474d8d5e 0x13c22a47e983f6))))) (q (q (q (q (w 0x55608a81548fd7 0x13bc38e47ed81ce 0x1fc619383968fdf 0x116a1fcc2c907f1) (w 0x66c0ce44898912 0x1b9e1f586e6833b 0xdc41b982790719 0x53c04981c086e7)) (q (w 0x1f8e03787e2871b 0x1243f547f388b6 0x14ee08f853a8fd7 0xfe61ee83f907c1) (w 0x118c243854306ce 0xfc41ee448788b6 0x1fd628580e106ce 0x16e23fbc1170291))) (q (q (w 0xcfc1b045b98962 0x1f960f487e48ff3 0x1d323fdc6730295 0x114c1a3474d864a) (w 0x1dc354874c868f 0x1d360bb83ce8d53 0xf823fec11f03ed 0x65c3a447ff86ca)) (q (w 0x1d163a283b29003 0x155a401c2910765 0x55c3bb480582c6 0xa4429683b2900f) (w 0x14741b9480988c6 0x58c3a8480b88c6 0x203e018834c901b 0x1bea378c2850de1)))) (q (q (q (w 0x74c2ce46fb867e 0x264339814e9023 0x86e263821a8ce7 0x130a263c3250851) (w 0x6043e4481384de 0x20560e6845a8303 0x1612341c3250d05 0x16220eec6e103ba)) (q (w 0x160a2c2c6e10df2 0x11e16884b1008e 0xc3a370c0310131 0x1ab237cc4f505a6) (w 0xed42bc46ad81de 0x1be424048178af6 0x15aa37cc5010ce2 0x1c8240cc57d03a6))) (q (q (w 0x1fbc3cb481b8532 0x188c22985fc8f2f 0x1be603b86f88c47 0x17620f9c1f30295) (w 0xc42310c62100a6 0xc8c39386b3051a 0x207603b85d08fdf 0x15022e7c5cf0c89)) (q (w 0x58c138454184fa 0x12cc0e0481f889a 0x201622888048967 0x17d2410c18f0a29) (w 0xafc18748238552 0xbc420842bf8622 0x16b2412c45303a6 0xcf421d48119022)))))))) (q (q (q (q (q (q (q (w 0x63c15c83e0904f 0x1e403d845e9053 0x1ee25c81de80f3 0x16820efc2b309a9) (w 0x47c33444b9815a 0x1c76193871c8cd3 0xae43bd808d061d 0x4f609e80e49057)) (q (w 0x1912416c0ef09d5 0x20be323864303ce 0x16b42e280690d89 0x190a2d6c5f70c9e) (w 0xb8a362c5f5023e 0xc42d942e385d2 0x20ce034872e9063 0x20d605c80b30b11))) (q (q (w 0x20de05c80c30b05 0x160605980ad0b01 0x16042c180bd0b35 0x2dc0608582817b) (w 0x159c05985648183 0x5e413340c18182 0x18c2069c22b01a6 0x19120bcc5f900ee)) (q (w 0x1ac2f645658b5a 0x1a1c0a545678b3e 0x88406782668b03 0x8860a18568819f) (w 0x11a2b4c0590b15 0xd0c3f840478366 0x16b6228866e8b07 0x1eba337c4450d05)))) (q (q (q (w 0xd2c3e8468386a6 0xd261a4882a8d0f 0x107a263c445098d 0x1134138441f8696) (w 0xd0e1a1866e84e3 0x1aa215fc34b057d 0x4fc072434b888a 0x19be1d58634827f)) (q (w 0x14d2354c26f0b7d 0xbc42f74045808a 0x29c2d345358bd6 0x1536109854c8bd7) (w 0x12ac248800101e9 0x4dc0cf80ff08de 0x19f433481fb029e 0x11f425e86a5023e))) (q (q (w 0x184a000c07708f2 0x1ebe30c84ab8552 0x192431282f10c6d 0x1f4615485ee8c4b) (w 0x203a29ac5350bed 0xc52000c0310002 0x20dc2da47f18672 0xea421e482b906a)) (q (w 0x20de12285b6887b 0x16d2170c2e10c1d 0x2e42cd44b98972 0x16fa05fc4b9017e) (w 0x16da25cc6030172 0x1ffa41cc5fb0172 0x90c2e547ff8572 0x11b426586e49077))))) (q (q (q (q (w 0x77e15e81de8dcb 0x16da41ec6530ff9 0x20fe122835386a6 0x16e2420c2ff05bd) (w 0xbfc30e4047808e 0x27e04f83528b73 0xd4c173809d062d 0xc7204ec34506c2)) (q (w 0x274380409f813e 0x20fe41f85d4813b 0xfb410c80bb0d4d 0xba430d861f0b46) (w 0x1a9e1a2833b0672 0x1e72421c3390e79 0x7541a988430d4e 0xd142dc83010b16))) (q (q (w 0x27604e883f0e02 0xb7a2dcc1890d01 0x1a8204ec705013a 0x1a8417f83530142) (w 0x27e04f809d068a 0x27c1b182ff0e09 0x1e8a04ec345013a 0x3241af409f81ce)) (q (w 0x3262c285d28143 0xd16323841f0c61 0x19221a9c71f083d 0xc3a2c2c4410886) (w 0x16f2187c09d00ee 0x2be0608591015e 0x30631a80b90c09 0x1a862dd80b90bfd)))) (q (q (q (w 0x1692060c0c10b81 0x1402353c5bb0156 0x2c42fd4701813a 0x1c7e04e87508e0b) (w 0x1d52277c4ef083d 0x1c9c28083470d5e 0x12840a74501813a 0x189a250c09d01de)) (q (w 0x72c39c46a18d42 0x2741a986348e73 0x7861ca81e086a7 0xd2a3a8c7bd0c4d) (w 0x18da1a5c479097a 0x274236466f8cde 0x169c05585bc88db 0x95205fc0bf0c02))) (q (q (w 0x112c30e475582c6 0x2a42b8479d8c26 0x19d633a8606907f 0xd020e2c1c505cd) (w 0xfa21a0c73d1082 0x7160f6819b038a 0x14ba0f6c09d0aad 0xc041b1452f813a)) (q (w 0x1a6634c87d28aaf 0x13be04e84ef012d 0x18ea421c7d10be9 0x1a6437b466f8cde) (w 0x33e0f280ce8d33 0x1572422c0b50e5d 0x274138455d813a 0x123e247852a84e3)))))) (q (q (q (q (q (w 0x211e31c80b90b89 0xb8a388c09d0e21 0x134c33088498082 0x17ec375844d013a) (w 0xfa40c281990baa 0x8d430e83e307d6 0x17a41a083e307f6 0x12ec25441c5838a)) (q (w 0x27404a434183f2 0x26604e8098812b 0xd5a16bc09d05ad 0x27404b4357813a) (w 0x26e04e809a812f 0xc32188c09d0621 0x27416d430d813a 0xb7604e82dc85b7))) (q (q (w 0xc4a16cc09d05b1 0x27414f4313813a 0xfee04e86c2853f 0x1c3225dc09d0d7d) (w 0x27438746bf813a 0x134e04e84d28d87 0x10fa330c09d0cc1 0x274393443f813a)) (q (w 0x19c604e86708e1b 0x1cc22afc09d0abd 0x274240470f813a 0x1c9e04e877c8903) (w 0x19921cbc09d072d 0x2743b44665813a 0x109604e84248e63 0x154a3b4c09d0fad)))) (q (q (q (w 0x27428a4553813a 0x1a6e04e869a8a2b 0x1bd23b5c09d0ed5 0x27429d46f5813a) (w 0x1df604e880c8a77 0x175a3ebc09d0fd1 0x27437c45d7813a 0x1ab604e86ac8df3)) (q (w 0x1e0a3f4c09d0fdd 0x27440f4783813a 0x1aae04e86aa8fdf 0x2082402c09d1009) (w 0x2742c0480d813a 0x19ce04e86728b03 0x199a022c09d0089 0x2743704667813a))) (q (q (w 0x1ca604e87288dc3 0x1b92392c09d0e49 0x1cb416d409d813a 0x12c402385b085b7) (w 0x187c22385fa808f 0x12ce07784b28963 0x8d4372c2370335 0x207e30d87ab0962)) (q (w 0xcec410c0830639 0x8d4130884b86c2 0xd6418a484d8476 0x994425435984ce) (w 0x99611d823506b2 0x1e0413380d71041 0x8ec11a884d04ca 0x8d4131884a84cb))))) (q (q (q (q (w 0x16c2131c2650476 0x13dc23586ef046e 0x12d41968213072e 0x166c2e385b30572) (w 0x1762132c1e70b76 0x11e425e86ef046e 0x18c42c780450426 0x99425f81e70b4a)) (q (w 0x32c06b80dd103e 0x1632022c263014a 0x16a2196c0950cb2 0xae43ca826f0e56) (w 0x11ec35984e905ba 0xae43b2832d08f2 0x207c131826503ce 0x99605280cb01ae))) (q (q (w 0x11613180450bd9 0x1141328237008d 0x11606e80cb05a2 0x114131c2df0c1d) (w 0x99417f860e84cb 0x172a022c235008a 0xbec26e4265848e 0x1f4c41d42f785ee)) (q (w 0xcb6034809685f7 0xd6601287fb0131 0x11ee163803b09a9 0x5c00581010355) (w 0x25c0a6814b006a 0x68c33584a50132 0x47c3b183b08357 0xe2e084838a8763)))) (q (q (q (w 0x134412d81ab04b1 0x73410282548357 0x45c08e845f01c2 0x5340a580e901da) (w 0x19c208ec4d1094a 0x166e04d858d88d2 0xcd22d2c6af0e19 0x47c38745a989fa)) (q (w 0x276226809c8cb3 0xc4a395c2a50f81 0xfb430647818d66 0x3ee07d837c8f2b) (w 0x1c423fdc41d0619 0x1cb427f484b8572 0x213e15c8312909b 0x184a291c5230735))) (q (q (w 0x180a428c5fb08a6 0x1812429c63308a6 0x174a42ac63508a6 0x17ea42bc5db08a6) (w 0x17ea226c61d089a 0x13b242cc61908a2 0x9bc1a786790752 0x63c29c434f86ca)) (q (w 0x4d40fd44ed81de 0x77406445398276 0x18441a786148193 0xba430b860f0eca) (w 0x214422682ff0c36 0x1a4442884b10fe2 0x207c22641dd8962 0x21640ee83d5069f))))))) (q (q (q (q (q (q (w 0x19e60c781c083bb 0xd7a42dc23f0b95 0x98a063c33f018e 0xd3e1a781dd0572) (w 0xd3c25887f10c21 0x21761b284ec869f 0xc321a7c34f10a1 0x185414283650a46)) (q (w 0xc7c19c86170c22 0x148e1da83a906b6 0xe6c29284f50ff5 0x148a292c28506ca) (w 0xd3c428881f0eca 0x148e25881dd10b2 0xf2a3fdc3a30c2d 0x1fea1e5c8590a46))) (q (q (w 0x98c13783db06ca 0xe3c1bf83eb0c2a 0x185c11685e887b7 0xe8c2e585d50482) (w 0x101c1df8247048a 0xe3c20d81cb0c2a 0x207c29183cb07b6 0x11340ee8859069e)) (q (w 0x36c331858a869f 0x13dc33585710b46 0x207c15c8285061a 0x12c419f831f089a) (w 0xd3c2db80270c22 0xe8a1c7c1dd06b6 0xf2e1df8579102e 0xf2c0bb87770c2d)))) (q (q (q (w 0x16dc01880270b96 0x21641a784b1071e 0x98c42881dd06c6 0x1b7c428417783ba) (w 0x5de0ee84b102ee 0xc54258833910a1 0x8ce1db8232871f 0x1a5c41580b10c01)) (q (w 0x17403243cb8d2a 0x7840f5800f0d1e 0xd6c429400f872a 0x3442ce405d83ba) (w 0x11c42b806b06be 0x2641a880970c42 0x7740f0838f02ee 0x113442c834f0b6e))) (q (q (w 0x1a7c142885480cb 0x138414f835b0d1a 0x12c4137806508fa 0xe541c7817703ba) (w 0x188a032c44d10b2 0x172068c1dd06b6 0x113408580d100ca 0x43c0ee82df03ba)) (q (w 0x12c40ee8859089a 0x7743e1885080bb 0x31400783ca80cb 0x11341a7885903ba) (w 0x2941b1805d014a 0x168a007c1dd00ba 0xd6c19f85b70f2e 0x1940bb834f03ba))))) (q (q (q (q (w 0x77420e84b110a2 0x21641db87fb10a2 0xed430b405d8962 0xae429240c58ff6) (w 0xea43b282630c2a 0x1134428881f018a 0x34625881dd10b2 0x153c085c0770bd1)) (q (w 0x1854072826f044a 0x314142876504c6 0x19402e834f0b6e 0x11340688177001e) (w 0x184425881dd10b2 0x11b43a7400f871e 0x17c435685d080bb 0xae416e40658b9a))) (q (q (w 0x17bc28485a6818b 0x1572068c00f0c02 0xdba087c3dd0d92 0x2c4384417784da) (w 0x78639682dc83bb 0x138c04d82d5053d 0x8961ef870c83d7 0xb72136c0310135)) (q (w 0xb76189809b053a 0x19c21a7c6ff0abd 0x1bb42af438f801e 0x110c236855a872b) (w 0x58c02e43cb8756 0x67c0ca43db88a2 0xf7e0838518832b 0x3a0dac1b506e5)))) (q (q (q (w 0xa141a74373846a 0x107635a85c4869f 0xae4226c2850625 0x1e7a258c5d90bbe) (w 0x14c3d887cf0812 0x1b2427484f7096e 0x10aa270c2b909e2 0x20cc2ce442b8b4a)) (q (w 0x37c06b85b10ad6 0x17fa278c0a50196 0x135227bc00f0cee 0x1cec01c82c5002a) (w 0x1427a87e9072e 0x12043388469012e 0xb16380827b00d2 0xe5e17582ef09b9))) (q (q (w 0x19c2153c2a70f95 0x146613782db85b6 0x1092215c20b0855 0x8ec007442587da) (w 0x149611a876e8a47 0x1c322a7c0ab0a11 0x1a9c2ff455b801e 0xe561ca83a08af3)) (q (w 0xe862fb81d30bcd 0x13de2f6857909ed 0x15e631680770be9 0x1d1a2d2c8350c01) (w 0x10cc1dd45cd852e 0x1cd421f41418282 0x10ce0c7870e8777 0x1d82311c1630291)))))) (q (q (q (q (q (w 0xfda257c7cf095e 0x82c2158427059e 0xd321fbc46d0aa2 0x1fcc04b46638b1a) (w 0x13c0e681cf040e 0xfec02e81ed0cd6 0x19de125800f087e 0x1fac0fc820508b5)) (q (w 0x1f8c40a468d8126 0x1b3c346848109a6 0x92c007843f08d6 0x16362c680968d1b) (w 0x73c016802f0d19 0x96412d8677040e 0x92c007846d0996 0x6ec0f782568cef))) (q (q (w 0x92c00780ff020a 0x1a5602187248d1f 0xa7a34bc0250b01 0xc0c172469f8062) (w 0x43e1b2810e85cb 0x16442de80b10b49 0x1af431945a59056 0x31613780c48d4f)) (q (w 0x17e42d7832d0b8d 0x1af622285c68d6b 0xe2a36fc3250df1 0x1d9430c438b84fa) (w 0x1864224861c8df3 0x1a5e03486968893 0x17f430487ff0bfd 0x18222fec6050c06)))) (q (q (q (w 0x3c3028603021e 0x5340b186c4821f 0x794133414d829e 0x11400741e582fa) (w 0x36606c81e4808b 0x1f4a0f2c4470ec1 0x110c34c460988a2 0x12be22384ae8d33)) (q (w 0xbea37fc4450e51 0x4d41d842fb88a2 0x114622985008763 0x966125800f04b1) (w 0x10aa212c4410849 0xc42e5442b888e 0x114e37485b0888f 0x15f2200c06d0801))) (q (q (w 0x17e2280c57f0882 0x16da2d8c5f70882 0x21c18a46e98476 0x1642043c821063a) (w 0x19ea05ec0bd0bd6 0x134a1a5c20b0696 0x5e41a245eb83a6 0x1dc22641798b8e)) (q (w 0x12fc38b8768868b 0x1c261548578889b 0x159e3b48567012d 0x16f2394c0430ce5) (w 0x211c30546bd8d7a 0x1d1e22985c48e6b 0x19221d0c3a10ba1 0x1d3e2f0860703a6))))) (q (q (q (q (w 0x792162c3270589 0xc42de476183a6 0x1e5e01885c28ed3 0x194c2cf82190bf1) (w 0x8c61ff82308ca7 0xb5a1ffc20b08a1 0x4fc1d342d784de 0x63c326413f8746)) (q (w 0x7ee0fd81fd0416 0xe8e2ee80530b7d 0x4fe09f83fd07c5 0x7dc00b8131092d) (w 0xa5c27d43e383f2 0x16dc41f85a2852f 0x177c371864488a3 0x12d42cf44fb8c0a))) (q (q (w 0xcfc2d144b580d6 0x12fc25a85ec8c9b 0x7ae23481ea896b 0x12fe2d180ab0bf5) (w 0x17aa371c81d0bb1 0xfa42ea818500a6 0x17ec2db861d0332 0x1e022f5c00f0c1e)) (q (w 0xa142ad838f03d6 0x8243c141eb8062 0x4ac1d3438f80da 0x1e4c3fb845a8f03) (w 0x1f523cfc1cd039e 0x4041b847b1809a 0x8fc3cd41098212 0x17cc1b285f086e3)))) (q (q (q (w 0x1f4e08f866c8f97 0x15c214fc4e3053d 0xc3a3eac5fb016a 0x6aa270c2b909c2) (w 0x1b6a0b0c161004a 0x1b6e31b86350d4e 0x16fc2dd87ff0b81 0x5860b0843e8b77)) (q (w 0x17bc31b877d0c75 0x1fde393864a8b83 0x3c2258445105d 0x205618087c28ff7) (w 0x14bc38084090685 0x102632683608687 0xd8a40bc2a90c31 0x150c1fb4417882e))) (q (q (w 0x1c9c3b883d707ef 0x1bb41d5820f073a 0xf2c21f846b0dea 0x1dc41fb481d8416) (w 0x145404681bc87ef 0x13440e6818703ca 0x61e105843f096e 0xabc2a680770669)) (q (w 0x13f426e818f0dde 0x10fc235877107ee 0x61c21582930416 0xf5c2a083c6855f) (w 0x83c1ce8727103a 0x11ac37a86ed08ce 0x82c1e582cf087e 0xcd61d5842b0526))))))))) (q (q (q (q (q (q (q (q (w 0xa4c19a827d0ac5 0x119c26483c7039e 0xb3c21f84d10dea 0xeac215820b0796) (w 0xf5e12385c4866b 0xcd40b185cb055e 0xf2c16783bf0b0a 0x19141d5842b0416)) (q (w 0xf5c2e742af8bee 0xabc10781870797 0xefc2c2843f08d6 0x8c3f141878bee) (w 0x1c4a011c099012a 0x1d1204ac3290562 0x844378814f01d2 0x1bcc352832b041a))) (q (q (w 0x11e423e84ef089a 0x1b408f880f0062 0x83e02186e0841b 0xbdc38083210e45) (w 0xe418942118542 0x19c427a80710902 0x153434e832c8073 0xaec02582dc855f)) (q (w 0xb7618f809c8563 0x120429781f109a5 0x172217bc24b001e 0x26a194c2370486) (w 0x1b42d0432b80ee 0x62c15b83e0865b 0x14a429584550726 0x41c1e183b30e8a)))) (q (q (q (w 0x9e400a80090272 0x1294275814f0bae 0x1b542af8513087e 0xd941ca82910e1a) (w 0x9e619f835e8317 0xa46105873903c9 0x1bb421b83a90de1 0x107c34d84f30406)) (q (w 0x117215bc11f050a 0x164a190c3210646 0x15a417343238ede 0xe4e3d5861a86bf) (w 0xece0c787a50f45 0x16521ebc3e90c35 0x112c227859703ce 0xc6618c843287d3))) (q (q (w 0xfa622283e90b31 0x15f21fbc0270ad5 0xfa42c8444b804e 0x6c60f181b087d3) (w 0x3a0f1c44f0ff5 0xf4e30b811f07a6 0x113630f84410c39 0x13be2bf84430af5)) (q (w 0x8dc2f284430bc1 0x110c30c44f3801e 0x110c2e145418c3e 0x10c2c544438b8e) (w 0x18cc22286408a9b 0x166422085968ac7 0x15ae00786b901ba 0x15fe2bf84450ae9))))) (q (q (q (q (w 0x18d21f4c3e9001d 0x195441641e383c6 0x11142f245858cda 0x165e00782370bb6) (w 0x1e722e4c7030b09 0xdf430a45cf83ce 0x67232ac0e701de 0x6760078237046a)) (q (w 0x1a6e2f284410bc5 0x107428083590086 0x29406580450ad6 0x6f21acc00f046e) (w 0x52c24f84650a9a 0x2a434b469d804a 0x1a5e372800e8153 0x940b286ab0b29))) (q (q (w 0x8d42e841658d3a 0x13c6007823709e2 0x15ac01286ab0d35 0x29411b841d0a02) (w 0x165600780df0196 0x13cc221816509dd 0x32c06f8595008a 0x596052800f01ba)) (q (w 0x3c022841704cd 0x105c018841c882f 0xc4221441787a2 0x1f1c0724417882e) (w 0x3c11b869a8887 0x5060a083ce89df 0x110a217c42f0f99 0x942bf81830302)))) (q (q (q (w 0x60600786b90d7a 0x110e2f784450bf1 0x12dc235838d03f9 0xf341ce41fd894a) (w 0x7f428b852709d6 0xd9411a8443031e 0x78c1e9800f0c36 0x165c07785230d7a)) (q (w 0x7f600782350d2e 0xe362d784450b4d 0xfa405780430975 0xff442e861a879b) (w 0xf3401f81b107d6 0xdcc22180a9071a 0x5ec2bf80e5004a 0x7f40ab817f0306))) (q (q (w 0x6741e9800f01de 0x1af42cb86b903c6 0x1f24072403f8a46 0x60433980bd0456) (w 0x158c01f80ef001e 0x10c1e986b90eca 0x148c35e859707d2 0x1a438b876a82f7)) (q (w 0x87c1138443071a 0x6c61018597001e 0x5ec3398183015d 0xfa402181b10302) (w 0x158c01f80ef001e 0x165c29186bd0eca 0x3a057c3d30d72 0x1a5c30d417b84be)))))) (q (q (q (q (q (w 0x1a4029848d031e 0x110c23f838d0c1e 0x3bc10f81af044e 0x3c05781e90406) (w 0x165c3b28563007e 0x2be29186bd0d72 0xf4430d837f09d5 0x5ec00782350d2e)) (q (w 0x6040a7849f0a22 0x158c077803f015e 0x78c35c85230eca 0x1ca201fc3d30b2e) (w 0x140420e80ef004a 0x1142b580cb09de 0xf92057c00f014a 0x7dc0c7861b0fba))) (q (q (w 0x940a7849d097a 0x14042d8841d01de 0x80c0ce83d309de 0x17cc28884ea82f7) (w 0x12cc0a7818f093e 0x175401483d301de 0x1f9420d82ff008e 0x5ec40f83d50806)) (q (w 0x8ec12e83d106fe 0x8d401f800f046e 0x1d9430a4047801e 0x11e226804702f7) (w 0x9403480430fad 0x15ac06585af083a 0x96277800f01ae 0x3c06f814106c1)))) (q (q (q (w 0x191a023c03f008e 0x15940c784410e96 0x32e27783d30b62 0x7c06588090039) (w 0x59436781f1033e 0x11040ea80250b5e 0x11e425e86f30aca 0x10c339809901da)) (q (w 0x16c420e815b02be 0xd6428080af09de 0x35c06f80450ad6 0x8d41df83d3014a) (w 0x8ec023803f082e 0x10c2c3401d801e 0x17543d181bf0b66 0x8dc0a7849f08ca))) (q (q (w 0x7e40f83d3001e 0x1852012c67f001d 0x7c012804581de 0x72c22681e90eca) (w 0x8ec20b801d04ce 0xfc0078047046a 0x5ec077867e803b 0x1b641ce401f801e)) (q (w 0x1bcc40f83650b0a 0x185c0bd8149093a 0x740ab801f004a 0x7da00ec44d07a6) (w 0x7e0c784eb08ae 0x130415c84f5061d 0x173c007403f8cd2 0x147c1ce4047803a))))) (q (q (q (q (w 0x2be0778365029e 0x1ba2065c2b90619 0x15c42d185e90152 0x8d41e781570306) (w 0x2a6007843b067e 0x39400e819d0e91 0x11c1e980a9076e 0x105400e40a9803a)) (q (w 0x168c10685b681bf 0x185c18a85e90c22 0x8ec05280d70baa 0x10e40d6823504ce) (w 0x10841df800f046e 0xada06bc01d008e 0x168c11a85e900da 0x7400786170c22))) (q (q (w 0xce419f842d00db 0x11c00e80d7063e 0x2bc30a40d781be 0x175430b80fd06f2) (w 0xf4c0a1800f046e 0x8ec1d480290c36 0x35c0c183c90152 0x1d7400740a9801e)) (q (w 0x16dc2288566815f 0x55c0a584a308d2 0xf3c0148339067e 0x2bc007823b0876) (w 0x3c1e980a9046a 0x74114801d008e 0x10c40364029801e 0x11c0f3831f0672)))) (q (q (q (w 0x1b6007801d045e 0x17a42d182850801 0x10d41d486170c22 0x7411782230406) (w 0x3c217806d001e 0x13c2036c01d0052 0x128c234858b041e 0x3c06e80a5029e)) (q (w 0x1b413086a28153 0x7600e8047001e 0x3c0bf811304cd 0x1b432a80a880db) (w 0x11c0188029003a 0x148c2db802507a6 0x18642278612803b 0x72c1f585c88053))) (q (q (w 0xe741e0822d09da 0xd942c2849d0de6 0xa2023c4070cda 0xbfc1314029803a) (w 0x63c308803f0c1e 0xc7c19c85e90b6e 0xfe007823b046a 0xea429083750c29)) (q (w 0x10e420983eb0876 0x8d4372861b007e 0x8d42f48029001e 0x186c01f835b001e) (w 0x3c11a80290dca 0x7a014c0250c2e 0x18540778047078a 0xf4c30c86170bd2))))))) (q (q (q (q (q (q (w 0xa41118203003a 0x8dc3cd8025001e 0x186a00fc143001e 0x11240ce801f07ce) (w 0xb9c307401f803a 0xa60208053004b 0x7600e801f0a81 0x740a18525001d)) (q (w 0x7e018832a803b 0x3e007801d0a1d 0x1454388855107b1 0xc4200ec00f08da) (w 0x12fc2db403f8532 0x3c018858c808f 0x2a6007875480db 0x3c15c83ed0e61))) (q (q (w 0x35e03b8544815f 0x37603a82870625 0xf8a06fc0710561 0x44e082818f039a) (w 0x10cc0c781470775 0x13d401f4141801e 0x56e01885b68293 0x186a0afc1970c35)) (q (w 0x3c12d416587ca 0x5fe007825482f7 0x103a0c0c00f06ad 0x3c2084197801e) (w 0x6b6007840c833b 0x109a0d7c00f078d 0x3c21441b1801e 0x78e007825683ab)))) (q (q (q (w 0x1c020f3c00f07f5 0x66430d41e9801e 0x7c600784d28333 0x7220fec73d0c35) (w 0x3c23641c9801e 0x83e0078660841b 0x10fa10fc00f0815 0x3c2ae4223801e)) (q (w 0x8ae007870c8453 0x157a116c00f0ce1 0x3c3874255801e 0x96e007848084af) (w 0x126a12ec00f0ac1 0x66c30d425f801e 0x98600786648337 0x186a14cc00f0e61))) (q (q (w 0x101430d42b18d0a 0xcae0078514856f 0x14ea1abc00f0d0d 0x3c0f64359801e) (w 0xd6e400861a83db 0x1b1a1b9c00f0bad 0x3c3564379801e 0xe36007868286ff)) (q (w 0x1e0a1dbc00f0fd1 0x3c40643bb801e 0xf1600786668783 0x186a1e3c00f0e49) (w 0x3c25041c5838a 0xf3600787108793 0x212a0d5c00f0355 0x3c02e43d1801e))))) (q (q (q (q (w 0x476007811c80bb 0x153a032c00f00c9 0x3c21943d3801e 0xf8e007869487b3) (w 0x14621f2c00f0a11 0x3c1ca43e7801e 0xd3e007834e872b 0x166a162c00f0589)) (q (w 0x3c16d43e9801e 0xfee00786de85b7 0x43a1fec3d50bf9 0x3c112410f87aa) (w 0x8c6118861a844b 0x14ba1c7c00f071d 0x3c32c4401801e 0x7ee1ea81fa8807))) (q (q (w 0x186a1eac00f0cc5 0xd2c30d44058bd6 0x102e00784fa8697 0x58209fc13f0c35) (w 0x3c1a94161801e 0xcd6007833486a7 0x8421a1c00f0685 0x3c04a4211801e)) (q (w 0xe60078038812b 0xa420c5c00f0315 0x3c18c4291801e 0xc6640c856e801f) (w 0x1802206c6750be9 0xd943ab440f8b82 0x9541b287e08823 0x189c178862e8827)))) (q (q (q (w 0x17cc13085f0882b 0x6be1c581ae882f 0x17cc2f8882d0ba1 0x174c0c7810e8717) (w 0x107641685d28837 0x1812213c53f07f1 0x7c220ec603083a 0x63c2014429831e)) (q (w 0x26e017809a885f 0xfb425482970361 0x1dec2748228852f 0x25c00a884e8863) (w 0x9dc190845500ea 0x10c4025805103d2 0x10ce11684f508d2 0xc621e5c3cb03ed))) (q (q (w 0x19c18e43198556 0x10e612385b6886b 0x17ec2d180bb0b15 0x10fe28982548877) (w 0x4f63bb813d0749 0xe963d087a30b65 0x14fc28e81b507f1 0x7340e7848508c6)) (q (w 0x11060ae880a836b 0x78a196c32d0bfd 0x6b60e981ad0cb6 0x6f60de87db0375) (w 0x168a221c8390c25 0x16dc222c613015a 0x10bc21681648893 0x184430b8077079e)))))) (q (q (q (q (q (w 0x99c2e581a90bd2 0x8dc0c182390eee 0x184c05b857082cb 0xcf405281650353) (w 0x17542248235045e 0x5962db8443046e 0x172c0a0c14107d1 0x189c2f780770472)) (q (w 0x22c19f833d0b4a 0x1934053858a885b 0x10b2053c08b017a 0x175402180b3046a) (w 0x29c19f85a5046e 0x19a419140bd8116 0x161c2c7846b031e 0xcf42ea8223046a))) (q (q (w 0x169411b82390b96 0x2f4053808b067e 0x2f625b8222814f 0xeca191c0a70dd1) (w 0x30c309442d84a2 0xcfc191858b0bf6 0x29c2db823b0876 0x8d427085e8814f)) (q (w 0xc14180861d0c1e 0x8dc2ea861106c6 0x19342db80ab0bf6 0x29c18f80a50672) (w 0xd9c3ec83dc814f 0x113607681c08647 0x87a053c0a70891 0xb3c14c421f8a36)))) (q (q (q (w 0x9f40bb42b38566 0xcc43dc821e82ef 0x81c243421f8bc6 0x113e0e981e2859f) (w 0x5fe11184d102fd 0xebe1b3848f075d 0x1146329854b0c19 0x104a22bc6af0455)) (q (w 0xc043a143ab8756 0x11e619d831488db 0xf6c2f340838106 0x784116447f8bea) (w 0x114432985e683c3 0x794089876288a3 0x201c0bd44818416 0x4cc3c2448d83a6))) (q (q (w 0x3e41ad813c891f 0x57c158812c81f3 0xba414840e381c6 0xdf40a983a6825b) (w 0x43409f413d8f36 0x3e407182b6821b 0x43426b81c70386 0xe9c09e837506fa)) (q (w 0xb403a809681c7 0x16f4021825a81f3 0x2d402e410d8b22 0x19440bd40b582de) (w 0xfc41ef413d812e 0xb6209fc19d032e 0x1c142c5415f88f6 0x1d842fa416f8b6e))))) (q (q (q (q (w 0x192c30385e10c92 0x18243a78400832f 0x1faa0cec20d0996 0x1ada0e1c06d002e) (w 0xd5c18683130022 0xae417982ed0e2a 0x3e43f58320838f 0x7a423482a50523)) (q (w 0x103420042b1845a 0x6dc19542b78c0e 0x10342fa825b056e 0xa6e14d82da856f) (w 0x7043ec80f108bd 0x20ea16cc0530a0a 0x80c0fb42ed871a 0xd5e15081de861b))) (q (q (w 0x172c08e82530859 0x29405182470042 0xa1439b87568147 0xdd613e83c486b7) (w 0xb12206c08b0969 0x7cc12c40ad815a 0x17cc3b0864484b3 0xb1632385df0c0a)) (q (w 0x79a216c43f09d5 0xa243bc429b8536 0x7dc00b81f88513 0xcac0db825a802f) (w 0x144c36481b4836f 0x8a402e8365040e 0x9c438f81ed04aa 0x4c24b41f98c86)))) (q (q (q (w 0xcac1ec83d5040e 0x10fe0e681cf031e 0x12dc091868f0d19 0x88c1ec83d50996) (w 0x190c31f81f9041a 0x179c05c85b283f3 0x171c05c860c892f 0x1f3c12781f68937)) (q (w 0x8a4111846508d6 0x54c1be449d831e 0x4be3b7812e82a7 0x127e11e815382a6) (w 0x54a250c31f07a1 0x16a0a9c49f06e2 0xdc617382df0602 0x62c209449f8c1e))) (q (q (w 0xf24120815a8947 0x185408a85d50b96 0x4bc11e812f02a6 0xbbc1758714825f) (w 0x97415c80df0392 0x13d4396846904de 0x90c2ea41c9845a 0x17a403b83d905d7)) (q (w 0x1bb420886170256 0x1854097811504aa 0x127a095c61102a6 0x95604581b300a6) (w 0xa5413d870b03c1 0x183c1a7826f07ce 0x6643c083710c2e 0x45404980770bd2)))))))) (q (q (q (q (q (q (q (w 0x22c0a98615025e 0xf5a13dc02d005e 0x17a412b8185830a 0x96c12a85d50332) (w 0x4ac308811504f6 0x7fc030808884ab 0xf5c16f82e70402 0xe5c1f34061838a)) (q (w 0x334030860f00a6 0x168c23082110b16 0x185c142871d0072 0x13d40cc87810baa) (w 0x1854097822d0542 0x183a030c61102a6 0x64c3ba82b105c6 0xdc0cf8003095a))) (q (q (w 0xf1c12b83bb0082 0x11a403085e900ee 0x184c3088115045a 0xb42b8812b04aa) (w 0x4bc21c8027005e 0x226123812e80c3 0x17542f483d90335 0x16dc0478243047e)) (q (w 0x4bc08a80610112 0xc74041844280c3 0x4ae11f80cd8472 0xe5a0a9c23f025d) (w 0x137c17541938542 0x16dc095831d00ce 0x8b4234812f00c2 0x96c42481e8833f)))) (q (q (q (w 0xc7418a8067063e 0x16dc095819f0c1e 0xc72095c12f00c2 0x4ac30980838106) (w 0x4bc123806102a6 0xc5419e882080c3 0x19c06680968257 0x1841168469063a)) (q (w 0x8fc044812f0b6e 0xa7c1164089825e 0x19ec2db40cd84de 0x11a411c82470bf6) (w 0x4bc0a985e9045a 0x67e03080890c22 0x82c1dd80770871 0x16dc399834c83ff))) (q (q (w 0x1bec2f4822d08d2 0x168c0ff861f067e 0x8e42f485fb071e 0x18440cf861302a6) (w 0x45409780610112 0x1bbc344844e80c3 0xad417c84d48113 0x160c0c0828d002a)) (q (w 0x13d428180970e76 0xafa00ac32708d2 0x179a08ac097005e 0x452097c5ff00ee) (w 0xc8208ac25b0522 0xc94212415388aa 0xac417a845c8303 0x8b423480f90fd6))))) (q (q (q (q (w 0x11a41528114833f 0x5c208ac22d09ea 0x1a04102820701fe 0x1ba20ffc44f04e2) (w 0xd82059c58b0166 0x2cc30941c5838a 0x2ce11d823706e2 0x185a100c0a50aae)) (q (w 0x8d40cd876f085a 0x18541c080ef046e 0x18642e580fd06f6 0x99c0c181750222) (w 0x187411b80e5044e 0x98c03180d30606 0xd02031c2e705a2 0x63c308832500ee))) (q (q (w 0x17a4043819b0c3e 0x3640678203045e 0xc0c30e806302fa 0xb442db861304c6) (w 0x17540598201046e 0x80422480a5046e 0x18c0d485b680c7 0xf12031c23b0402)) (q (w 0xc6435840878a66 0x33e25c86328167 0x110a069c4970bdd 0x126c31d40d980c6) (w 0x2c43ac858a81fb 0x18c05285fb0b6e 0x18c02380d90676 0x164383843a81b3)))) (q (q (q (w 0x162a02cc06305ce 0x17ec2d180bb08da 0x166031805900fe 0x184c2fd80c306bd) (w 0x36402c807f80c6 0x30e105855280b3 0x187a06cc0a50389 0x2ec36185a30df6)) (q (w 0x9142fd861d0192 0x1f0c17482ff01b2 0x16440a858b00c6 0x61c327405980fe) (w 0xf04127842880ff 0x3260b6845a8177 0x205402c806302dd 0x6c4105860081b3))) (q (q (w 0x110a088c3ed0302 0x16602c806301b2 0x66a031c4570361 0x1042b481d10852) (w 0x8ec2fd85d505ce 0x36612082450bd2 0xd0c3b982a50599 0xc9427384c7003a)) (q (w 0x8ac35783b70416 0x88a00ec20d0996 0x96a0bac1630356 0x67a0bec2e90eb6) (w 0x143a0c0c3c70542 0x241304183871a 0xb740f44187800e 0x6ae19e85a68353)))))) (q (q (q (q (q (w 0x5da0e2c2a109b5 0x5de3e0846106d6 0x8063a984331099 0x24008829302bd) (w 0x79c0f4872d04ee 0x189c11682db04b6 0x6406640098862 0xb5c0ef802d012e)) (q (w 0x19ac2748293054a 0x88c11481e900a2 0x117c249401987ce 0x189a0efc0f302bf) (w 0x93408942118cba 0x19e2113c7cf0227 0x89c33b422f80a6 0x18042f785db00a6))) (q (q (w 0x88c25b822b097a 0x18603083a6844f 0x12f410684cb0901 0x1dd42fc423b8456) (w 0x8ea11fc6310bca 0x12841ae42478efa 0x13fc0f082e9011a 0xae4116872d014a)) (q (w 0x95626f84b0811b 0x176c2e880ad0b39 0x183c12d80530c42 0x1afc2be40ad881a) (w 0x175212bc5f70b8a 0x12240de427b80a6 0xa46407883a851b 0x103412d876d0159)))) (q (q (q (w 0x172a056c08b017e 0x2b414ac24300da 0x2b604580bf081a 0x79c17a802f09a9) (w 0xa940ab819f010e 0xa841d085f700ba 0x4bc03b80710dc6 0x8b423480f90422)) (q (w 0xad61aa82b0853f 0x67c2ea42bf8bc6 0xa8401f82bf054a 0x96c1168469012e) (w 0x176c0c781fe833f 0x67c30085ef0c72 0x1acc1df829f0e5e 0x134411684690ab6))) (q (q (w 0x90c0a18223096e 0x63c15581fe833f 0x17b42ff862f0bb2 0xefc121819f0c4e) (w 0x50c11184b709a2 0x2bc29c83ae833f 0xa0434880fd0222 0x1dc1a283130182)) (q (w 0x1a8406987350572 0xdb40cf80590c1e 0x1abc35984bd077e 0x17a2088c08b0ab6) (w 0xc41168469069a 0x3f20cfc1110b96 0xd9c05782990dce 0xc7c06084610a1a))))) (q (q (q (q (w 0xc3c1a280dd00a2 0x1cd415c80df003e 0x67c02c860f01a6 0x22c2ad86b306da) (w 0x172c116872d08d2 0x6b407a40dd8222 0x12441c483ef040a 0x116428e84dd0f26)) (q (w 0x574005846108aa 0xa2c006869e81eb 0x7d43fa849508be 0x3d436b800d829e) (w 0x1cc037815d02b2 0xa8403686e104b2 0x17b42ff862f054a 0xc406e86270d42))) (q (q (w 0x134425281110b96 0x88c36a846909c6 0xdb4045855b045a 0x90c0cd40dd877e) (w 0x17a20a7c0dd0223 0x11a40a785cb101e 0x3dc2e5414f845a 0x30407281eb0722)) (q (w 0x59434882310466 0x39604580590c1e 0x82c0bf8767037d 0x206c30086b108b2) (w 0x14c1f4809b005a 0x88c25b80770baa 0x11a42ad86b301be 0x164307822d0e5a)))) (q (q (q (w 0xdb40a1824301ef 0x1c8439583cc82cb 0x183c2ad86b3064a 0x61406b417f80b2) (w 0x7c028817f0c02 0x39407e81650b96 0x156c11684bd08d2 0x16430780d300ee)) (q (w 0x374056808b029e 0x1d341fb40ad8c22 0x9206bc48d076a 0x90c03b80d704aa) (w 0x18742fd85cb0082 0x1b426586b308d2 0xf1c1ea855b045a 0x962f48077041a))) (q (q (w 0x178c327820b0ddd 0x1d8430f40d78c16 0x17ec10684cb0baa 0x12f42e5824301ae) (w 0x1dc012855b00da 0xba41a440258bd2 0xd8c359872d063e 0x183c2ad822d06c2)) (q (w 0x2b401280a500b2 0x139413d82c2804b 0x107c01c82c70006 0x172a06ec285068a) (w 0x11a42f4880f0222 0xcaa072c025045a 0x187c1058077030a 0xd8419f85fb0bd2))))))) (q (q (q (q (q (q (w 0x9407280a5008e 0x9630880ad0116 0x17e2044c20b0111 0x2b62fb83a10d86) (w 0x1054412827d027d 0x39631781d30c4e 0xac2088c0770529 0x1fe209fc18105f2)) (q (w 0x5d441d40d581aa 0x24e14a82ed0126 0xa420a7c0250bea 0x59617d84cb08ee) (w 0xdf20a7c111029d 0x12dc2ea86eb013e 0x27e0a785e90446 0xcfc15685550ae5))) (q (q (w 0x5fe105840d0c62 0x186204fc09f0c21 0xacc19b4181804a 0x13e42868367015e) (w 0x9b2057c45508c2 0x2ba0c2c2230cd6 0x12c0a5867d0036 0x58c0c2809100a2)) (q (w 0xa3c30e82430b96 0xf4425284f50626 0x2ac05c8223045a 0x6042f480770572) (w 0xdb404f80590c1e 0x1dc05d401b8c22 0x16430780530bd2 0x18bc0e98428815f)))) (q (q (q (w 0x175402980af0bda 0x27c02c860f0036 0x4fc1e3401b8bf6 0x17d431b82950bc2) (w 0x942bc86490c5a 0x36c1808278813f 0xadc0cb857b0c1e 0x134401380530a9a)) (q (w 0x88c1ea83c70bc2 0x15e4316809f052a 0x1f4204fc0250bea 0x322057c7510222) (w 0x1743f58207040a 0xaa435885db0802 0x1f441ea83c7005a 0x1d44012809f015e))) (q (q (w 0x3542b940af804a 0x97c0bf85808193 0x172c0b18031023e 0x53c2f6862b0486) (w 0x6c05780e3013e 0x6f4027815e827f 0x5b401c819503e2 0x113c3f7828502d2)) (q (w 0x17441d085f304e2 0x3e425b84d10bee 0x185a0a7c2230cd6 0xf541e3802f01ba) (w 0x19ac07c814f00ee 0x37611684f50446 0x2d427b80c90c61 0x18bc2ec81d30ec2))))) (q (q (q (q (w 0x88c268808b0bda 0x374057809f027e 0xdb404f80e3027e 0x38c302409f8036) (w 0xdb40d983290002 0xf1a000c5e70bfe 0x42e980af8052 0x27c2f385ff0036)) (q (w 0x172c0f586168003 0x17a403b80e30486 0x400d80590c1e 0x6c071409f8c22) (w 0xcdc1b48740816b 0x1184163850b09fa 0xd1407b802d08be 0x37c00f83e90136))) (q (q (w 0x34c10880c106a6 0x17540298047010a 0x1cb4111866b0c1e 0x156c379822d09ea) (w 0xa9a00fc0590116 0xb41a28461058e 0x8b427a808b02f2 0xeec0ab81548137)) (q (w 0x134404d820b0992 0x111c01080770446 0x1e840c680e7000e 0x1fe403f81d303e2) (w 0x1dc1f486190c2e 0x2941b6801f0bd2 0x14c00d808b008e 0x88c25b860f0baa)))) (q (q (q (w 0x2e404f80b500b2 0x17ec30880250002 0x1bc07a800c8003 0x79c11684e300e6) (w 0x5640ae8223094a 0x96415282a100da 0x3611184a509a2 0x7642a985cd0361)) (q (w 0x56431d820b07da 0xc412c800d02ba 0x154411184a509a2 0x90c3b7400d841a) (w 0x7e1b3803c8037 0x55c00d80b300b9 0x1792012c3b5079e 0xf63df871f04e2))) (q (q (w 0x11a4011c7eb0045 0x44c0e684c108b6 0x49a04dc16b02ce 0x1a2c027809f8932) (w 0x1cc037809b095e 0x193c0c7816704ae 0x22c2f1857d0896 0x1fd436681bc8137)) (q (w 0x6c3c540b38926 0x4c419880b2816b 0x1dfc2ac810704fe 0x63c0e981ad0d16) (w 0x1e4410583ed016a 0x9401e809b06da 0xf61cc801b0ada 0xb2c13f86af052d)))))) (q (q (q (q (q (w 0x15640d6809b899a 0x63c3b082af0efe 0x1ac4013820b07da 0x18e42ba863b0bb6) (w 0x2ce0b0857c804f 0x1b42ad86d50019 0x9c01e80b3001b 0xc1c1b6856d004a)) (q (w 0x6c1df83990002 0x9e045812a804b 0x178c32783990475 0x12940e1879e807b) (w 0x88c20087270372 0x63c105803d071a 0x7a01ec5e30c9e 0x9a4178850b09ca))) (q (q (w 0xa94197821f0662 0x1abc2a484a90542 0x132c26684cf0a6e 0x4e4031401f87da) (w 0x1d8c0f2810502e2 0x82c1f6801f03b2 0xe64183836d0bca 0xbe423087de803f)) (q (w 0x1564039806f009e 0xfb404484af0efe 0x7c0e9861f0416 0xf41cc8307001a) (w 0x9401985e9004e 0xdb400083bf0036 0x1564034809a801b 0x2243b0877f035a)))) (q (q (q (w 0x176c358820b07da 0x9c00686390c76 0x4183801b0bd2 0x205a00dc843001b) (w 0x24c31b401f801a 0x8140b6828c804b 0x113c33b8033840e 0x176c358818f0fde)) (q (w 0x88c26584b7004a 0x7c31b8639041a 0x361b6800d0036 0x64a00dc0670529) (w 0xa6c12d802f0f1e 0x4ac0fe401f83ce 0x401ec08b004b 0x2006c00d00c7))) (q (q (w 0xc40ba4093804e 0x20c00685fa8137 0x110a006c0010116 0x20c00680b38116) (w 0x1ad2006c08b0002 0x172c2b285530062 0x88c234846b0486 0x20e228808b045a)) (q (w 0x1bbc06b85530bc9 0x1004235881100d2 0x22c41040b58446 0xffc30f40c98002) (w 0x35e2f4861d0c26 0x172a00fc053003d 0xcf406b40dd81f6 0x32618f80010192))))) (q (q (q (q (w 0x2e419e80c30c75 0x3240698735017e 0x30e000808b063e 0x30e06183150001) (w 0x113a064c76902e9 0x30c2fd40338066 0x35e08d81f68187 0x1a410481b707a5)) (q (w 0x18a071c20d0996 0x22c06440638186 0x2e605c86128187 0x262064c3df0789) (w 0x7d40e04099809e 0xc7c19d808281cf 0x36000800d00c6 0x24c006801b062d))) (q (q (w 0x20c40ba400d8002 0x1e4a00dc08b0bea 0x20e04b82590fc6 0x36000800d0079) (w 0x22c399833b008d 0x340318001007b 0x114405a85e8801b 0x418f833b0672)) (q (w 0x222049c00d00c6 0x175430f831700ce 0x24c2f487f10c3a 0x9400680630002) (w 0x1532006c08b0002 0x9630780410f0e 0x1fa006c00d0bf5 0x3203fc74f03a6)))) (q (q (q (w 0x60008063007a 0x363138419109d 0x13fc015827702a5 0x7a4116872d07aa) (w 0x8540e280e08057 0x172c384806c80c7 0x1fbc01940898486 0x17740c7827103a6)) (q (w 0x119410684cb0c7e 0xeb41ce40338452 0x200c1ca40938236 0x150c1fc81ef073a) (w 0x81410384630a5a 0x10b205ac2290d92 0x17405a810701fe 0x183a07ac3650802))) (q (q (w 0xc6c2d040f78602 0x179c033812f00d2 0x17a403b861081f7 0x41e19c81aa820b) (w 0x44e033831d0209 0xb40b681690d19 0x137c2ea41278cee 0xba404e412b8c1e)) (q (w 0x4e60898294813b 0x11a4095876d04b5 0x44e0898139045a 0x8b2095c17d09cd) (w 0x71a09cc3d50292 0x9bc06f80c500a2 0x13d4396846904ba 0x1cd400080cf045a)))))))))) (q (q (q (q (w 0x44c02c860f0116 0x37e089808b0d42 0x16430787e707a1 0x37c08981050c22) (w 0x41614280cc81bf 0xb41f382f30e15 0xc4c0668091005e 0xa1414980590c1e)) (q (w 0x2e40894091883e 0x4fe00086148173 0xf9c143805102ed 0x144411684f50122) (w 0x16430782bb0452 0xc7c17483cd0622 0x2943ea855506c6 0x8b427a808b008e))) (q (q (w 0x2e409f861d0216 0x246308811301be 0x44c01e80b30225 0x1d9401ec5fb0122) (w 0x2ce108810c8123 0x2e63de85790229 0x37e241852b0761 0x8b4234880f0035)) (q (w 0x2e615480b88217 0x42c2e582430f1a 0xa54113410b8f7a 0x189c108800d101e) (w 0x11a427a810b0bde 0x24416f860f045a 0x75c06f81ae801b 0x119c265811703b6)))) (q (q (q (w 0x11f423b8581027a 0x162c1a682a302c6 0x17bc31382110c6e 0x90c2e580890ed2) (w 0x2441b684070116 0x226006803d0606 0x2242ea80b90165 0x24401e808b0606)) (q (w 0xac3de4089801a 0xac06186368057 0x175412185cb0036 0x2402980510096) (w 0x3417480890c1e 0x82c0b240098122 0x17bc313863b0c6e 0x6e0b6817a801b))) (q (w 0x90c2e587970695 0x208c154808b0c96 0x241c9800d0f7a 0x192a006c03d0122) (w 0x208c03b82a9003a 0x2b8f7a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117019714067316767),(1,220453289410566),(4,4685791281474677274749321315876895),(6,4685791281474677274786704711221279),(7,8117553743976475320362),(10,4783674560860028456538367714326193956242735110),(11,1414163272303001611),(12,34760417780097321145729055),(13,11806425149669892235296),(14,37782510941170765540884506),(15,3579060195906518515743),(17,963203790937091816129009164298),(18,1013357198849597463),(19,139102919278623),(20,3691241495),(21,623994323392626675298372681759),(25,4868347812305061599175295669592096),(28,409868250168680467),(30,136352328269855),(31,1558296054712188943),(34,126447528566823),(35,105563720744993),(44,1761313),(46,35737886392352),(48,235),(49,240185757720199594671111208989),(50,747786514375157185341655736334),(54,25840670990362),(60,1824007880823758854),(61,36270136028414079079350296),(63,41875712499088503712552542970529128503),(65,435611613816572210490380969300062520852486),(67,1085464275340427320),(70,68006320514335243818508319),(72,1085494516675723295),(73,13356005718149585920045),(74,563008783401017429),(75,1288047087694594062),(76,10551785325735635435527),(77,508942495175147551),(78,76472675635365371458289696),(79,32038231518424478720802822),(80,1013430876934234265),(81,4828538781645542729975934756331812396978151442),(83,9335047883686570516513),(84,11806425149670160793647),(86,623996740285035259456425492538),(87,409860005374984223),(90,492749472769627473792103522737424108576808),(93,34759015656392787813941270),(94,311),(95,1008911880251736097),(96,8634085138376321482785),(98,12618090917005437362198),(99,1139534415279677597),(100,2454448891441507397899174631841836),(101,12765664863547799822410),(102,56630687907854),(103,8486511185786645037089),(104,792349332072929274772731658272),(105,8265006138415519318049),(106,139103321694353),(107,11585037196439035723821),(108,1761439),(110,15503646766),(112,222104838832168),(113,2398342472198974070813),(114,34348054074610060931856580038289966250726489727020),(115,93693927983656080322551830),(122,492749472769627473792103545255422111186976),(123,123709622001750),(124,1288079523354763275),(125,9334917294684364857371),(126,9298167925029865488417),(130,481941791085092878),(131,1139532216457232412),(132,1612345298024603689),(135,70730646814484620961644594),(136,824208763547549727),(142,1072075721242671580855396352014),(144,32340684347767820887670790),(147,279794096100028196122790060038),(149,64984374927203939310100506),(150,7708108006273021775885082789634080),(151,8043645209524696244251),(156,3394610769566388969498),(160,34758794277445106609111062),(166,747788327911460495553596801038),(173,10603585551),(183,105563720712225),(184,33851841631294956146851856),(186,4169256920474808737806),(188,856730678146176985348222976092),(193,106105019818006),(194,25840603840534),(195,517972787932028935),(197,2515303550009019421672902249234470),(204,12550856818),(205,12483739762),(206,614090802119094909275252056096),(212,76469022639588679740751904),(215,7464223873909382567510261274902572),(218,4126125166683064173642484422395012804478689324),(228,34760417780098970413162502),(234,1711436585662906428),(238,10551929459065653248025),(239,30829305680793252013359110),(240,47834259308566),(241,1441187618913452064),(242,11806479192865622130720),(246,35738154827808),(248,30790016974870),(249,91276150149420264703877134),(252,179610698221409561374890615317449401709117292385878022),(253,777502511240898437642916806682),(256,284755528844466903999750340639),(262,413),(263,66528238829624),(269,37478951172067865624117276),(272,1080969473349263407),(273,432),(274,63779392602162),(276,420),(277,416),(278,428),(279,93695994163116321102151711),(285,309519770349661499355042267168),(287,5801393134317497750423480742182943),(291,309519770608100567270501572640),(301,17594266632214),(304,517972787932479526),(305,1769558),(306,1302574),(309,3210111812980367835146),(310,1288055334031802390),(312,544971292731113504),(316,1139534415279685789),(324,1630361895557357579),(326,6287799533827022899667315317899304),(330,100607461679130),(332,63779392733266),(346,29319882629910272271441943),(354,6490995069910369124448569723273248),(359,4125806661722910743014262085153365794906062888),(364,51509958133631061579194132508788801546),(368,14496743510),(370,136903627317398),(379,19647221536770239666315286),(390,1414234190802993194),(397,139102919041178),(401,67133519155187911042231414372339908647),(405,32989308665882),(406,8043645193032022056987),(410,2535598340221989594370845293576240),(419,436884902009831455),(424,10551929453568162258958),(427,34760196374129690571522054),(428,481918149437308975),(429,901329760961728956335557140556),(440,123709488021662),(441,26391433527334),(442,66526359658552),(443,136905372786854),(444,11806208971939372072977),(447,463901001410535438),(453,7261682063565781206096727329161263),(454,25840670990358),(457,16980582514),(458,58830449360938),(465,8486322015906839584791),(466,767579045237236939775961128998),(469,4612203994514123972650),(473,6369444173129812637842476311650351),(476,1139544862251368668),(478,16913400043),(480,517946946456313882),(482,66527433523256),(483,409860003831472150),(484,463901001343385614),(485,6369290704535133238451958136061982),(490,409860003831472142),(492,517946396431958042),(493,508942495779250208),(497,3357573164031870754841),(498,11806208973589243494429),(500,17044175241230),(508,921139219441970303187357696050),(509,37782510941182860168790047),(510,7505070978810781986962331767668786),(512,35738154893344),(513,481917599077490714),(514,9150548936445861806194),(516,139103321718812),(517,792356587177400500631468638240),(519,623994323614014674710999457824),(521,517973337956999210),(523,70730646787462470421659686),(525,579425458704555253046377447483),(526,7261682063566002567025611843829807),(531,990463861641951598581708652594),(533,563009333223759931),(535,4243233054552609906714),(538,1794075),(542,1139544860908814445),(543,156547502900436067299636418740552481366042),(544,487304290122605574295806762269036482232358),(545,123158188507169),(546,123155771564063),(550,11437229051170372370439),(551,11806461178467179749408),(553,7084369466306188484638),(554,213856219643910),(556,216055242899462),(557,213308745809960),(559,222652312666118),(562,3449143),(564,3514655),(565,3547451),(567,216057524879400),(568,3186967),(570,3318043),(572,15101288605),(573,28110587807869520008265734),(575,72542633564303475236790304),(578,220455571390504),(579,61479310120983581885907971940762877992),(581,3186987),(583,32038784983802034270830602),(588,164378196393990),(590,34759015656392788417978390),(593,307043890308155370335036063782),(594,3547439),(597,1835121),(603,3547447),(606,3416379),(607,105563585519647),(609,13208332681418425950255),(612,11806479192865622130736),(616,3547457),(619,16644964583),(620,3318099),(623,10551929453568162258970),(625,3514703),(627,563003285842886688),(634,3514715),(642,11437373169657520209951),(643,15100805213),(647,1581102),(648,3449191),(666,9150593984536695742522),(678,83566574952471),(685,3408064),(722,1008911880251703329),(724,123313975794438577060413468),(726,11806425149669892284448),(732,93696215650149293718151206),(733,7505070978810781734718419558088734),(772,11806425149670160719904),(785,11142342363015744405542),(786,9150666047630171045977),(811,8486340029205837258813),(815,8486484160886587252763),(821,3547423),(822,11142297321521979711530),(823,9298240005718076661856),(827,2398342472200047820831),(830,11142315338119512449038),(831,1581110),(832,11437526296992653131814),(840,16980517099),(841,136904298463385),(844,309519165923766780676683456544),(847,1504242962169978911),(848,8265123235304366096417),(849,139103322202272),(851,8634112177563386011744),(852,1035914781552861214),(856,9150593972441799458873),(861,8633787858466026315806),(864,8486340030308973068315),(866,8855491099955487432747),(868,3449203),(869,8486484158686758821927),(872,1918659564040838266886),(873,9298275992726473170974),(874,3416435),(875,11142315338119445266446),(877,7342856270845887814182767992504394),(878,13651153631026661179442),(884,1581086),(887,11585073225236054728730),(889,3416427),(891,14020088508102268911676),(892,16711999600),(893,139103321710749),(894,8634112159971199967296),(895,563003285641101341),(899,123709756252314),(908,13356005721448725102666),(909,136905372786864),(911,562985691509030944),(915,562985691509047338),(918,3514711),(927,96718234826095207838384153),(931,9150449851754554531870),(941,14497275927),(943,136901546647641),(946,16712081639),(948,1008893184392421391),(950,1761303),(951,15772106926),(958,4612194960923368480800),(964,131956429209654),(966,131953609941046),(967,1842004685268148230),(970,9298023770806375309376),(972,13651113095330338922551),(973,15503638702),(975,960732746783178471124440047654),(977,11437499272096421175334),(979,139102919057565),(980,8486511180284925698087),(982,131956429291584),(983,1966304),(984,11437373171306787553299),(985,6125438744705404038538038238920710),(986,131956429013022),(987,131956831207521),(989,1035945574924869696),(990,131956025860186),(994,13355929156955920621615),(997,8634112156672665083962),(999,11437499272096421175318),(1001,91277847448039477437923375),(1004,1819518574713471015),(1009,1751932692720738310),(1013,1751930493697449994),(1014,792729751214448679),(1015,4464621008333423632416),(1016,16980386011),(1017,17833574498879822037737478),(1019,76171181577315914944495658),(1022,11585037196439035723823),(1023,111829881547431942942285874),(1026,508942496047685664),(1029,7261399777570449922909246547361830),(1033,13208332681419566800943),(1035,1966177),(1043,1139540462795194525),(1044,111829881506892948957519927),(1051,1499166),(1054,777502512753720606170252984367),(1056,16711950551),(1057,131956429242426),(1058,1288065229636452369),(1069,1531950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x26200dc1cf0035 0xe4c015402f805e 0x2601e80910012 0x17bc31380af0bb5) (w 0x1a7a004c00d0012 0x122c22a812504e6 0xe6c1ad81350a52 0xe5437982a101f2)) (q (w 0x156c01c846909c6 0x1f2c2f9822d050a 0x314131400d8be2 0x139c174822d0e5a) (w 0x183c02881c88057 0x139c174802b05be 0x17a2015c5f10bf2 0x17b201cc6110222))) (q (q (w 0x55c3f6402b8056 0x10fc33b81fb0376 0x1b42f285cb031e 0xf5403b80210256) (w 0x88c235822908ca 0xc40e680828043 0x18c411d802f03ca 0x11a410684cb0bb2)) (q (w 0xc611184a5045a 0x7411f80210c1d 0x1a44015803100ee 0x205c11684690732) (w 0x66a00ec0390012 0xaa00ec01d0072 0xefc2f6800d0842 0x175415a803e801b)))) (q (q (q (w 0x13d403b83c707aa 0x36308800d045a 0x1bbc10382a903f1 0x1dc111846b0baa) (w 0x1ef41ea83c7000a 0xe4004800d1086 0xad40bc4009803a 0xf1c09584f50bca)) (q (w 0x1dc0458393045a 0xe4c11f400d8bd2 0x183c1fd822d08d2 0x2430885e9001a) (w 0x184c01c803d003a 0xa52006c0270013 0x1c6a00ec009086a 0x22c124837702a2))) (q (q (w 0xb41ab4021807a 0xd4401782ef03c2 0x174400c826f00a6 0x6611684690be2) (w 0x183c00c801f0ba9 0x7e11d86468033 0xb9c16f830300b5 0xae3938640804f)) (q (w 0x8400c808b004d 0x210c00cc01d007a 0x49c3c780968043 0xb61168469005e) (w 0xc61ee83eb0771 0xe600e80190f19 0x734098806f0da1 0x1c9c1e08017039e))))) (q (q (q (q (w 0x192c33b820b03ca 0x88c235820d0996 0x63c1168469005e 0xe4010802f8552) (w 0x210a010c019001a 0x77a017c789005e 0xa40c140398202 0x1bc01c81c08053)) (q (w 0x19fa01cc18f0f9e 0x19f430b40298052 0x12e19e80a6807f 0x55c0a2830d04cd) (w 0x16e1f5822480a3 0x45c22f850d0645 0x5c0fb806f0f1e 0x1b240c783c10ffa))) (q (q (w 0x3b4111846b0452 0x22604781f28107 0x29402880830282 0x72c111846b094a) (w 0x8bc0c7805303e2 0x164307822908ca 0x1e6a028c2370baa 0x8ba041c239046e)) (q (w 0x183c2ea805101de 0xb02028c23700b2 0x541f083dd0592 0x14f427283f9043a) (w 0x1fac00181a7098a 0xd94099812307ba 0x1b241e0818f07b2 0x8b423484df0452)))) (q (q (q (w 0x5612d804f0092 0x1240098133013d 0x12600283c107b2 0x8e42e580bd00a1) (w 0x24604187b680a3 0x26607780e70791 0x183c029808f0122 0x8a423285cb0baa)) (q (w 0x8dc01480590472 0x27e02981848123 0x183c11c85cb0122 0x8dc01485d500b2) (w 0x14c04780988123 0xfa204cc0590c1e 0x8e42e580990ed2 0x244319822908ca))) (q (q (w 0x183c02980830116 0x8dc01485d500b2 0x14602880288123 0x24a053c2390edd) (w 0x129c286817306d2 0xc6c3f1878f0c82 0x1b0432f80e901da 0x23c04c814b0dae)) (q (w 0x1754045824b00ce 0x12941148465023e 0x8dc11586f30446 0x8b4234826d0106) (w 0xefc30b82390b96 0x16430780530122 0xa405b82370baa 0x183a028c0a700a2)))))) (q (q (q (q (q (w 0x8dc2ea8059013e 0x172c05e80988117 0x18cc11b85d50472 0x146041802900a2) (w 0x14411c808b0b95 0xeac25140298052 0x14413a812080a3 0x105c1c281910312)) (q (w 0x17c4077838b0382 0x144423285f30ba2 0xa42f440518452 0x153402980f68053) (w 0x184438385a28107 0x1a6033807700d2 0x9203bc08305c1 0x8b4234825b09be))) (q (q (w 0x143a012c5e900d2 0x183c029808384da 0x11a4034802500b2 0xa42f485d5045a) (w 0x62c2614029846e 0xe7c1f5843c8117 0xc7c184830b044a 0x1f12047c22b0de6)) (q (w 0x1d7c0ea408b8116 0x154419982130dfe 0x1b4c3cc4091841a 0x2662d985bf0d76) (w 0x1e6a04fc1430491 0x16430740a78286 0xa601486e8815f 0x16da059c5070ded)))) (q (q (q (w 0x1eb205bc029007a 0x99405b40b98052 0x2f606c8534816f 0x11e0528279008d) (w 0x276063833f0139 0x25a061c0290bf5 0x1543d940498092 0x25e07781c10f62)) (q (w 0xa404f40c583de 0x19b4009848e818f 0x121a06fc5f106fe 0x37c0c78207012e) (w 0x201400d83db0346 0x129410684cb02c6 0x8a43648223096e 0x4a401b8498812f))) (q (q (w 0x6fc00980050266 0xdfc33687a30376 0x3a4243401381de 0x63c10387a3040a) (w 0x58c05480130be2 0x58c00980a8806f 0x137c00387f28027 0x5ba054c351045e)) (q (w 0x115206fc047060a 0xdfc3d881c1000a 0x45c243845b01de 0x73c0e6801703ee) (w 0x2bc0b18037049e 0x1d6c0e04005831e 0x12201bc223096e 0x814027845b0fc6))))) (q (q (q (q (w 0xd1c02e82f7026e 0xda024c2230cd6 0x3bc30780378606 0x190404b8599009f) (w 0x132c203877d0e7e 0x28a073c18f041a 0x12dc0578041009a 0x1a42db40f788d6)) (q (w 0x115207cc20b0782 0x7043d88055002e 0x243da410b8f3e 0x4460d9819a821b) (w 0x132c192812d09cd 0x312089c20d0aa2 0x17433681a3039e 0x88c25b84a503da))) (q (q (w 0x179c00c85b2818b 0x4e200cc0290bde 0x17fc097860d064a 0x45601486010b6a) (w 0x15403e800308e5 0x7c41958017009a 0x17c2001c22308d6 0x3fc14641179026)) (q (w 0x1743d18207040a 0x63c11184b70802 0x11bc103801681ff 0xe94079849108b2) (w 0x154026838707e2 0xf1410784bd096e 0xa42ad822303e2 0x11c2e340f3831e)))) (q (q (q (w 0x1b5417482d30dba 0x2bc2ad81f101e6 0xa42da81b308a6 0x472023c5b3031e) (w 0xcac1ec8251028e 0x1343d180a300ce 0x7c425b846b0082 0x28e0c780af0446)) (q (w 0x12dc23583b30991 0x1132079c20b09a2 0x9942db411d80aa 0x56410280c88247) (w 0xf6c13884010c4a 0x18941ba40c983a6 0x3260e983db0192 0x179c2f780210b65))) (q (q (w 0x49601480d30052 0xb3a093c26501a5 0xf6c402801b039a 0x49e01481268253) (w 0xa42da80fb09bd 0x52095c2230cd6 0x180c300860501f6 0x5621080610052)) (q (w 0x38c08386a70061 0xa43da80150042 0x4940c782290d92 0xb1c2d4402180c2) (w 0x10ac01683e10506 0x18ec31b86a70db6 0x6cc01780e30cde 0x63c183822b0de6))))))) (q (q (q (q (q (q (w 0x1ed403082290d92 0xa409280210f5a 0x49401087ad003e 0x52010c0610052) (w 0x49401487b50012 0x2408681148013 0x260148021024a 0xb6403d80730175)) (q (w 0x14c11785050202 0x63c0578223096e 0xcd412980028043 0x842da85c30416) (w 0x1bcc1f6809307ea 0xaf41ee88290456 0x8a4364836507c2 0xc2016c0af031e))) (q (q (w 0x1a8401680fd0096 0x63c042805f1052 0x49c05f85a506ca 0x2405780c1019e) (w 0x18411486c90052 0x942db400984ca 0xbe1328009004b 0x834265844f0795)) (q (w 0x63c030822308d6 0x179c0c783fc8063 0xf2025c0610052 0x63c13285bb01be) (w 0x1a8c05780290bd2 0x18411486c9014a 0x30613280de8177 0x2601780bb0011)))) (q (q (q (w 0xaf408180f10da1 0xf841fa826106de 0x106c3dd80930512 0x180c30686050dfa) (w 0x8ac37985110366 0x2ee11486c9031e 0x2ac058802d0c3d 0x3c41c1847a805b)) (q (w 0xdbc1e086f70506 0xa24105871904c2 0xf8401685c70d52 0x1444106855106ca) (w 0x63c057822b0de6 0x185430c82290d92 0x16405780bb0c2e 0xbc00485e904ca))) (q (q (w 0x109a004c02900c2 0x61c09084850322 0x7340a686230266 0x3bc1c083850c12) (w 0x17cc2f385f508fe 0xa42f887cb0716 0x129410684cb0366 0x8a436485110446)) (q (w 0x1f12016c00900c2 0x1bf420e87d30786 0x6cc30186070c0a 0x164c04b804e805f) (w 0xbc0c786430c7a 0x8ac3798009005a 0x88c25282290a22 0x1914203802900c2))))) (q (q (q (q (w 0x132c32187ef0e7e 0x24016802f041a 0x8a4288822b0de6 0xa40308223094a) (w 0x1f4c12687a2809f 0x25e0c7835901de 0xea403c88270d95 0x188c0d780e101da)) (q (w 0x195c0b183db0036 0x81c04b863f0066 0x10bc1ac8203040a 0x63c017804f023e) (w 0x132c0d98029005a 0x12dc252820d0a62 0x1bcc11485110446 0x108400480610456))) (q (q (w 0xa401785e6805b 0x8a42888223094a 0x24030822b0de6 0xf840d08298805f) (w 0x13431182d50242 0x3bc261838500aa 0xe2c2f985f500a2 0x12940d985f10f96)) (q (w 0x8a436485110446 0xce017800900c2 0x18f400281d30025 0x129410684cb0c86) (w 0x1b24111846b096e 0xbc00480610452 0xb405780330842 0x19c07b83a2800b)))) (q (q (q (w 0x47c2178097093a 0xb40578033000a 0x88c25b84a50366 0x532002c02f0012) (w 0x3bc2618719053a 0x1f2c2f985f50bf2 0x144411184a50be2 0x18411586f30452)) (q (w 0x4e002802f0012 0xa432180e70589 0x18410684cb0366 0x4c002802f0012) (w 0x47c04b802a805b 0x42c057402b831e 0xb4079820b01de 0x63c01586470c7a))) (q (q (w 0x2401780050026 0x88c25284b708d6 0x1c01c400580c2 0x14c1a884df00e6) (w 0x9943a34009845e 0x3fc0d980290002 0x6cc013401386da 0x1406185e90026)) (q (w 0x183c00485b68027 0x88c25b866b0026 0x99400285e906da 0x402385c48013) (w 0xa422140018c32 0x37c00040138012 0x141b680290026 0x2ca000c2650012)))))) (q (q (q (q (q (w 0x185c30c861f0416 0x42f480130186 0x8342a88009014a 0x31c000c26500c2) (w 0xce400740098366 0xab406a856e801f 0x10bc05c800f065a 0xa43038605023e)) (q (w 0x3e2f480610002 0x4e32181630815 0x132c2d682a90d61 0x322016c1b3041a) (w 0xdb4016864901b2 0x132c0948642805b 0x8a4364818f041a 0xec02d8436805f))) (q (q (w 0x3b400883a908aa 0x188c33e845b035e 0x132c0b1801b0b5a 0x88c252820d0a62) (w 0x814101842f023e 0xce0c78359040e 0x18b4142808f0195 0x16ac06c860f0636)) (q (w 0x19c10182090066 0xbc08f842f06b2 0x13d41b6802d080e 0xb6210818f045a) (w 0x9c2019c7ef0065 0x16ac32480d50442 0x67400982090066 0x4e10684cb0366)))) (q (q (q (w 0xcc10486fb0b55 0x4c203802f06b2 0xa4210800f005a 0x184000800506da) (w 0x162f4818f0012 0x4e32182470c8d 0x1c9c32582a9081d 0x4c014818f023e)) (q (w 0x1842f480050186 0xc14050402d8002 0xb403f85990676 0x38407680790c62) (w 0x6c2d6873f0c46 0x1c9c10282070c96 0x47c2178359107a 0x63c00280c30026))) (q (q (w 0x6cc01480090bd2 0x11ac252820d0996 0x1603080010446 0x81c02680e90da1) (w 0x4424e8623040a 0xfc08f842f06b2 0x63c08e84a50c2e 0x2bc0308223096e)) (q (w 0x3dc2e1400982c6 0x127403382510112 0x190c362842f06b2 0x3c2f4818f0012) (w 0x1840008223094a 0x47c3fb400f800a 0x3c00286170012 0x63c00080610186))))) (q (q (q (q (w 0x27a000c1110bd2 0xbc402b40058366 0x55c22d808708e2 0xf40188271040e) (w 0x12dc340800b0052 0x40c781f10446 0xa400280b68013 0x86c07785b8800b)) (q (w 0xbc40d4400b8be2 0x1e8c3d480d90c1e 0x1421081b30016 0x88c25b81d30802) (w 0x2dc138815d02b2 0x21a005c0850186 0x1e9c072400f817a 0xf6403c82e70c1e))) (q (q (w 0x104076814501c2 0x3c10287cf0f46 0x141df800b06da 0x88c25b820d0a8e) (w 0x9c40ae815902ae 0x74c0008401016e 0x18c2cf400b8186 0x10bc01a8008801f)) (q (w 0xbe400782050f9e 0x21c30b82fd05ea 0x1004030800b01a2 0x834265802903a6) (w 0x55c0008223096e 0x2dc138815d02b2 0x2630e81110186 0x28c005c7cb022d)))) (q (q (q (w 0x66a007c061015e 0x74c2f480118146 0x2400280c30366 0x168a004c61d016e) (w 0x142f483e5013a 0x2410684cb03a6 0x2da004c61d0186 0x242f481b30022)) (q (w 0x187406181d3000a 0x4640ac866c800b 0x4601d807c8013 0x4e2f480150245) (w 0x3ac07a80490c69 0x88c25b87a301fe 0x3200ac22b0de6 0x6d2006c5b70052))) (q (q (w 0x34009401b81ae 0xd9405a801a801b 0x1bcc288822308d6 0x8a4364818f0456) (w 0x9940064013839e 0x43b281b30336 0x3bc045400d800a 0x181430186fd023e)) (q (w 0x8a411586f30a22 0x12dc02287a28037 0xb62f4800d0446 0x31422a824d002d) (w 0xdc30780550f62 0x25c0e085930f3e 0x11ac25b84a501de 0xbe0e8818f0446)))))))) (q (q (q (q (q (q (w 0x1c03c831b0c51 0x195c070867d06e6 0xd640338207049a 0xbc31e811f0806) (w 0x6c01681cd039e 0x10840308029031e 0x142f48223094a 0x1d940d9819b001a)) (q (w 0x16da003c0050002 0x1c132812b00ee 0x88c25b87cf0082 0x3d430b400d8bd2) (w 0xefc030800d01fe 0x1bcc20384210002 0x362f480050456 0x10042bb80d50cad))) (q (q (w 0x3400d837901de 0x108403080290f46 0x12dc10684cb000e 0x7da006c5e90446) (w 0x121408d84130276 0x6941fc81090a7e 0x181408786030dfa 0x1b24288822308d6)) (q (w 0x994012402d8452 0xbc30a4007800e 0x63c006802d000e 0x108403080290bd2) (w 0x141c98005080e 0x1400083bf0df2 0x3c00481b4800f 0x49c06987cb0be2)))) (q (q (q (w 0x41df80290bce 0x18430b84070842 0x1b242888223094a 0x3600380050452) (w 0x1084030801b04c9 0x63c28285b70052 0x2bc11184b7001a 0x3c1324025800e)) (q (w 0x12dc28285b7004a 0x2bc11485110446 0x3e006818f000e 0xd641328013019d) (w 0x63c007802d049e 0x41df8029001a 0x185c00284070842 0x992006c00700c2))) (q (q (w 0x1b2402585e90146 0xa406f80590452 0x29400686a3000a 0xa4060400f800e) (w 0x960028007001a 0x704012814700c9 0xf040fb806701ee 0x63c0078253049e)) (q (w 0x11ac364804b0bd2 0x88c11484a5096e 0x37c02c80610366 0x3435180050052) (w 0x141c98007014a 0x41df80050df2 0x182c3ca810e800b 0xf41328098800f))))) (q (q (q (q (w 0x1411486c90052 0x2f4056400d80c2 0x3e00281b30052 0x3c0c7802b000d) (w 0xf41628099001a 0x83426581b30052 0x1b2411184b7094a 0x3603080050452)) (q (w 0x3e13280190001 0x10c30782e50b11 0x63c3e785050082 0x96c03782c08033) (w 0x38402183e309b2 0x64084807b0152 0xfcc1fa809307c2 0x180c37e860d0b6a))) (q (q (w 0x12dc3358605021e 0x8ac37985110446 0x8a4364818f080e 0x79400a85c68033) (w 0x190200ac20d0996 0x441f040138026 0x16fc35d81130122 0x5c423a80230b7a)) (q (w 0x5c09880e108b6 0x82c38f87270782 0x72c0e681cf0026 0xefc00c801f002a) (w 0x101c111846b0cd6 0x99411486c9031e 0x140008029001e 0x1102007c00d00c2)))) (q (q (q (w 0x132c0f1805d042e 0x461148511041a 0x440e681cf1015 0x17c42fc80ef0012) (w 0xa42f985e70f96 0x88c2528001077e 0x18400282290a22 0xd6421187c48013)) (q (w 0x181408786fd0036 0x460c7822b0de6 0x4e31e802f01e5 0x24008802b0c8e) (w 0x12dc0068407001e 0x140148223094a 0x2c093400980c2 0x8a42888009015e))) (q (q (w 0x11d403e400d80c2 0xc13083c10fb2 0xa24137820b0042 0x2ec1f683f5057a) (w 0x17c04983dd07c2 0x16941b287ff010a 0x99407e80cf017e 0x185c05780590052)) (q (w 0x1bcc11486c90012 0x63c03080050456 0xac0084003801a 0x129425b800d0006) (w 0x185c00280290446 0x2ec307400380c2 0x179c0c780071082 0x18400280030052)))))) (q (q (q (q (q (w 0xc07c861e800f 0x9942f48007000a 0x191c00982c48007 0xa42f480110056) (w 0x129410684cb0366 0x1840028223096e 0x144400540078006 0x2bc00180610452)) (q (w 0x1ec422a4009800e 0x82c077879f002e 0xac323863d01e6 0x240c78011023a) (w 0x11ac0018007015e 0xa411184a5096e 0xe0888061000a 0xc05b81b3014d))) (q (q (w 0x600080030eca 0x16da001c0db0d25 0x42ea8443003a 0x175412280290bf6) (w 0xc2c540058002 0x19ac42281dd0ae2 0x1a442082230c1e 0x17a401485fb007a)) (q (w 0x42ea8837000a 0x2001c2350003 0x8f400040058102 0x2642d8000800f) (w 0x2005c2410001 0x1014000400d8332 0x3e17882008003 0x11a430783510ba9)))) (q (q (q (w 0xa8c1354011845a 0x5610c86988027 0x19c2db80af00d9 0x14c1f44017863a) (w 0xc7403385b7002e 0x17ec25f8014802f 0x185c00b85d5046e 0x12ac3f8861f077a)) (q (w 0xc7c2db861902b6 0xc7400285a3062a 0x37401384d6802b 0x11a404184be8033) (w 0x183c029822d04b6 0x5406e85d50032 0x16dc18e8067000a 0x254009869e802b))) (q (q (w 0x187c1de8617050a 0x1c403a80a50812 0xfa400884e300d6 0xdc43078053045a) (w 0x18442db86190366 0x4e05781748023 0x1ebc00880070ba9 0x2c004801502b6)) (q (w 0x58c00185fa8023 0x234308401586fe 0x26c13784bf08f2 0x8dc00685fb0026) (w 0x56c3d780150baa 0x16dc00886150c32 0xe32006c00b0012 0x2bc30780118eda))))) (q (q (q (w 0x14222806c8027 0x2002c31d00ce 0xc2fd8443001e 0x184c00687650c3a) (w 0x14308801305a2 0x41430a40018b6e 0x4c00280010c22 0x16dc030861702b6)) (q (w 0x442db40018012 0x12fa001c60f015e 0x19c2ea806d046e 0x16dc18e801708f2) (w 0x29a000c15b0002 0xa140668615000e 0x56c00180010c22 0x2c00480610c2e))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h95 h97
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u103 := (R (R (R (R (R Z2005 u99 99) u101 101) u104 104) u111 111) u119 119)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1490,Z3004,Z4070⟩,⟨Z654,(R u39 Z1854 39),Z3467,Z654⟩,⟨(R u18 Z972 18),Z2256,Z3758,(R u18 Z972 18)⟩,⟨Z1227,Z2652,Z3918,Z1227⟩⟩,⟨⟨Z300,Z1529,Z3177,Z4114⟩,⟨(R u95 Z756 95),(R u40 (R u39 Z2013 39) 40),Z3540,(R u95 Z756 95)⟩,⟨Z1039,Z2330,Z3805,Z1039⟩,⟨(R u18 Z1297 18),(R (R Z2726 u55 55) u61 61),Z3946,(R u18 Z1297 18)⟩⟩,⟨⟨Z512,(R u127 (R u95 Z1595 95) 127),(R u63 Z3265 63),Z4157⟩,⟨Z795,(R Z2086 u33 33),Z3595,Z795⟩,⟨(R u82 Z1120 82),(R (R Z2376 u102 102) u106 106),Z3848,(R u82 Z1120 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2870,Z3976,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z595,(R u95 Z1635 95),Z3327,Z595⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3885,Z1190⟩,⟨Z1429,(R (R Z2938 u59 59) u61 61),Z4046,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1503,Z3087,Z4076⟩,⟨Z720,(R u39 Z1868 39),Z3493,Z720⟩,⟨(R u18 Z985 18),Z2283,Z3769,(R u18 Z985 18)⟩,⟨Z1239,(R Z2670 u50 50),Z3925,Z1239⟩⟩,⟨⟨(R u39 Z310 39),Z1539,(R Z3200 u61 61),Z4127⟩,⟨Z779,(R u40 (R u39 Z2019 39) 40),Z3546,Z779⟩,⟨(R Z1048 u17 17),Z2335,Z3810,(R Z1048 u17 17)⟩,⟨(R u82 Z1316 82),Z2753,Z3955,(R u82 Z1316 82)⟩⟩,⟨⟨Z524,(R u95 Z1600 95),(R u63 Z3269 63),Z4163⟩,⟨Z810,(R u34 Z2125 34),Z3613,Z810⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2394 63),Z3860,(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1391 u123 123),Z2898,Z4019,(R Z1391 u123 123)⟩⟩,⟨⟨Z621,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3337,Z621⟩,⟨Z922,Z2223,Z3719,Z922⟩,⟨Z1197,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3900,Z1197⟩,⟨Z1439,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R u97 Z4052 97),Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1508,(R Z3096 u59 59),(R u97 Z4084 97)⟩,⟨Z729,(R u34 Z1911 34),Z3500,Z729⟩,⟨(R u82 Z1009 82),(R Z2300 u61 61),Z3787,(R u82 Z1009 82)⟩,⟨Z1251,Z2680,Z3931,Z1251⟩⟩,⟨⟨(R u39 Z320 39),Z1545,Z3222,Z4132⟩,⟨Z783,Z2065,Z3574,Z783⟩,⟨(R u18 Z1077 18),Z2343,Z3826,(R u18 Z1077 18)⟩,⟨Z1337,(R Z2778 u50 50),Z3964,Z1337⟩⟩,⟨⟨Z530,Z1620,(R u63 Z3273 63),Z530⟩,⟨Z816,Z2170,Z3619,Z816⟩,⟨(R u95 Z1160 95),(R u63 Z2401 63),Z3873,(R u95 Z1160 95)⟩,⟨Z1400,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4034,Z1400⟩⟩,⟨⟨Z631,(R u39 Z1764 39),Z3422,Z631⟩,⟨Z937,Z2229,Z3737,Z937⟩,⟨Z1205,(R (R Z2616 u55 55) u59 59),(R u97 Z3905 97),Z1205⟩,⟨Z1453,Z2969,Z4059,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1516,(R (R Z3119 u123 123) u128 128),(R u97 Z4096 97)⟩,⟨(R Z749 u31 31),(R u40 (R u39 Z1962 39) 40),Z3524,(R Z749 u31 31)⟩,⟨Z1027,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3794,Z1027⟩,⟨Z1274,Z2700,Z3939,Z1274⟩⟩,⟨⟨(R u1 Z421 1),(R u127 (R u95 Z1588 95) 127),(R (R Z3226 u125 125) u128 128),Z4139⟩,⟨Z787,Z2076,Z3582,Z787⟩,⟨(R u18 Z1089 18),Z2358,Z3835,(R u18 Z1089 18)⟩,⟨Z1349,(R (R Z2802 u102 102) u114 114),Z3970,Z1349⟩⟩,⟨⟨Z545,(R Z1630 u31 31),Z3319,Z545⟩,⟨Z820,(R Z2193 u59 59),Z3637,Z820⟩,⟨Z1184,Z2474,Z3881,Z1184⟩,⟨Z1407,Z2922,Z4040,Z1407⟩⟩,⟨⟨Z637,(R u34 Z1802 34),Z3462,Z637⟩,⟨Z952,Z2240,Z3742,Z952⟩,⟨Z1222,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3913,Z1222⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2991 u50 50),Z4064,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1500,(R (R Z3016 u106 106) u114 114),Z4073⟩,⟨(R (R Z665 u69 69) u73 73),(R u39 Z1855 39),Z3488,(R (R Z665 u69 69) u73 73)⟩,⟨(R u18 Z974 18),Z2259,Z3762,(R u18 Z974 18)⟩,⟨Z1228,Z2653,Z3919,Z1228⟩⟩,⟨⟨Z305,Z1530,Z3195,Z4115⟩,⟨(R Z772 u111 111),(R u40 (R u39 Z2014 39) 40),Z3542,(R Z772 u111 111)⟩,⟨Z1043,Z2331,Z3806,Z1043⟩,⟨(R u18 Z1299 18),(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),(R u97 Z3948 97),(R u18 Z1299 18)⟩⟩,⟨⟨Z518,(R u127 (R u95 Z1597 95) 127),(R u63 Z3266 63),Z4158⟩,⟨Z796,(R Z2088 u33 33),Z3596,Z796⟩,⟨Z1129,(R u63 Z2385 63),Z3849,Z1129⟩,⟨(R u95 Z1378 95),Z2872,Z3977,(R u95 Z1378 95)⟩⟩,⟨⟨Z601,(R u95 Z1638 95),Z3328,Z601⟩,⟨(R u82 Z910 82),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3686,(R u82 Z910 82)⟩,⟨Z1191,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3886,Z1191⟩,⟨Z1433,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z4048,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1504,(R Z3092 u59 59),Z4077⟩,⟨Z724,(R Z1877 u33 33),Z3495,Z724⟩,⟨(R u82 Z998 82),Z2285,Z3773,(R u82 Z998 82)⟩,⟨Z1245,(R Z2671 u50 50),(R u97 Z3927 97),Z1245⟩⟩,⟨⟨Z314,Z1540,(R Z3201 u61 61),Z4128⟩,⟨Z780,(R u40 (R u39 Z2020 39) 40),Z3553,Z780⟩,⟨Z1064,Z2338,Z3813,Z1064⟩,⟨(R u82 Z1323 82),Z2755,Z3957,(R u82 Z1323 82)⟩⟩,⟨⟨Z525,Z1606,(R u63 Z3270 63),Z4164⟩,⟨Z813,(R u34 Z2128 34),Z3614,Z813⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 (R u39 Z2396 39) 63),Z3861,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1394,(R (R (R Z2906 u104 104) u119 119) u128 128),(R u97 Z4021 97),Z1394⟩⟩,⟨⟨Z622,(R u39 Z1751 39),Z3339,Z622⟩,⟨Z926,Z2224,Z3721,Z926⟩,⟨Z1199,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3901,Z1199⟩,⟨Z1440,Z2965,Z4054,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1510,Z3111,(R u97 Z4086 97)⟩,⟨Z735,(R u40 (R u34 Z1916 34) 40),Z3505,Z735⟩,⟨(R u82 Z1011 82),(R Z2302 u61 61),Z3789,(R u82 Z1011 82)⟩,⟨(R Z1259 u17 17),Z2682,Z3935,(R Z1259 u17 17)⟩⟩,⟨⟨Z353,Z1546,Z3223,Z4135⟩,⟨Z784,Z2067,Z3575,Z784⟩,⟨(R u18 Z1081 18),Z2345,Z3829,(R u18 Z1081 18)⟩,⟨Z1341,(R Z2779 u50 50),Z3965,Z1341⟩⟩,⟨⟨Z531,Z1623,(R u63 Z3274 63),Z531⟩,⟨Z817,Z2174,Z3620,Z817⟩,⟨(R u95 Z1166 95),(R u63 (R u39 Z2402 39) 63),Z3874,(R u95 Z1166 95)⟩,⟨Z1401,(R (R Z2911 u104 104) u128 128),Z4035,Z1401⟩⟩,⟨⟨Z632,(R u39 Z1765 39),Z3446,Z632⟩,⟨(R Z940 u17 17),Z2231,Z3738,(R Z940 u17 17)⟩,⟨Z1208,(R (R Z2620 u55 55) u59 59),Z3908,Z1208⟩,⟨Z1455,Z2971,Z4060,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1525,(R (R Z3120 u123 123) u128 128),(R u97 Z4098 97)⟩,⟨(R Z750 u31 31),(R u40 (R u39 Z1965 39) 40),Z3536,(R Z750 u31 31)⟩,⟨Z1032,(R (R (R Z2326 u101 101) u111 111) u125 125),Z3799,Z1032⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2721 u55 55) u61 61),Z3940,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1589 95) 127),(R (R Z3227 u125 125) u128 128),Z4140⟩,⟨Z789,Z2077,Z3589,Z789⟩,⟨(R u18 Z1094 18),Z2359,Z3837,(R u18 Z1094 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2804 u102 102) u114 114),Z3971,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z1631 u31 31),Z3323,(R (R Z559 u67 67) u73 73)⟩,⟨Z821,(R Z2195 u59 59),Z3639,Z821⟩,⟨Z1185,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3882,Z1185⟩,⟨Z1411,(R (R Z2933 u59 59) u61 61),Z4041,Z1411⟩⟩,⟨⟨Z638,(R u40 (R u34 Z1810 34) 40),Z3463,Z638⟩,⟨Z961,Z2241,Z3745,Z961⟩,⟨Z1223,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3914,Z1223⟩,⟨(R (R Z1471 u31 31) u61 61),Z2992,(R u97 Z4066 97),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1501,(R (R Z3017 u106 106) u114 114),Z4074⟩,⟨Z671,(R u39 Z1866 39),Z3489,Z671⟩,⟨(R u18 Z981 18),Z2268,Z3763,(R u18 Z981 18)⟩,⟨Z1235,Z2654,Z3923,Z1235⟩⟩,⟨⟨Z308,Z1533,(R Z3198 u61 61),Z4120⟩,⟨Z777,(R u40 (R u39 Z2016 39) 40),Z3543,Z777⟩,⟨(R Z1044 u17 17),Z2332,Z3808,(R Z1044 u17 17)⟩,⟨(R u18 Z1303 18),(R (R (R Z2748 u113 113) u119 119) u125 125),Z3951,(R u18 Z1303 18)⟩⟩,⟨⟨Z519,(R u127 (R u95 Z1598 95) 127),(R u63 Z3267 63),Z4160⟩,⟨Z797,(R u34 Z2119 34),Z3598,Z797⟩,⟨Z1130,(R u63 (R u39 Z2390 39) 63),Z3854,Z1130⟩,⟨(R u95 Z1379 95),Z2877,Z3979,(R u95 Z1379 95)⟩⟩,⟨⟨Z616,(R u95 Z1640 95),Z3333,Z616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2221 u99 99) u111 111) u123 123),Z3703,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,Z2499,Z3895,Z1192⟩,⟨Z1437,(R (R (R Z2960 u113 113) u123 123) u125 125),Z4049,Z1437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1506,(R Z3093 u59 59),Z4078⟩,⟨Z725,(R u40 (R u34 Z1906 34) 40),Z3496,Z725⟩,⟨(R u82 Z1000 82),(R Z2297 u61 61),Z3774,(R u82 Z1000 82)⟩,⟨Z1247,(R Z2673 u50 50),Z3929,Z1247⟩⟩,⟨⟨(R u39 Z315 39),Z1541,Z3220,Z4129⟩,⟨Z781,(R u40 (R u39 Z2021 39) 40),Z3559,Z781⟩,⟨(R (R Z1070 u69 69) u81 81),Z2339,Z3817,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z2762,Z3959,(R u82 Z1329 82)⟩⟩,⟨⟨Z528,Z1617,(R u63 Z3271 63),Z4166⟩,⟨Z814,(R u34 Z2131 34),Z3615,Z814⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2398 63),Z3866,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1395,(R (R Z2907 u119 119) u128 128),Z4030,Z1395⟩⟩,⟨⟨Z628,Z1754,Z3341,Z628⟩,⟨Z934,Z2226,Z3722,Z934⟩,⟨Z1200,Z2594,Z3902,Z1200⟩,⟨Z1447,Z2966,Z4055,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1512,Z3112,(R u97 Z4092 97)⟩,⟨(R Z747 u31 31),(R u40 (R u34 Z1917 34) 40),Z3517,(R Z747 u31 31)⟩,⟨Z1023,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3791,Z1023⟩,⟨(R Z1260 u17 17),Z2691,Z3936,(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z417 1),(R u127 (R u95 Z1583 95) 127),(R (R Z3224 u125 125) u128 128),Z4136⟩,⟨Z785,Z2070,Z3577,Z785⟩,⟨(R u18 Z1083 18),Z2351,Z3830,(R u18 Z1083 18)⟩,⟨Z1343,Z2781,Z3966,Z1343⟩⟩,⟨⟨Z532,(R Z1628 u31 31),Z3317,Z532⟩,⟨Z818,Z2185,Z3632,Z818⟩,⟨(R Z1178 u119 119),(R u40 Z2446 40),Z3875,(R Z1178 u119 119)⟩,⟨Z1404,Z2912,(R u97 Z4037 97),Z1404⟩⟩,⟨⟨Z633,Z1766,Z3447,Z633⟩,⟨(R Z941 u17 17),Z2235,Z3739,(R Z941 u17 17)⟩,⟨Z1216,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3909,Z1216⟩,⟨Z1464,Z2972,Z4061,Z1464⟩⟩⟩,⟨⟨⟨Z218,Z1526,(R (R Z3122 u123 123) u128 128),(R u97 Z4100 97)⟩,⟨Z751,(R u39 Z1971 39),Z3538,Z751⟩,⟨Z1037,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3800,Z1037⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z2722 u55 55) u61 61),Z3944,(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),(R u127 (R u95 Z1592 95) 127),(R Z3228 u125 125),Z4153⟩,⟨Z790,Z2080,Z3591,Z790⟩,⟨(R u82 Z1103 82),Z2365,Z3842,(R u82 Z1103 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2805 u102 102) u114 114),Z3972,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u95 Z1633 95),Z3324,(R (R Z564 u67 67) u73 73)⟩,⟨Z822,(R Z2196 u59 59),Z3641,Z822⟩,⟨Z1187,(R (R Z2483 u104 104) u111 111),Z3883,Z1187⟩,⟨Z1413,(R (R Z2934 u59 59) u61 61),Z4044,Z1413⟩⟩,⟨⟨Z640,(R u40 (R u34 Z1811 34) 40),Z3464,Z640⟩,⟨(R (R Z964 u67 67) u81 81),Z2242,Z3749,(R (R Z964 u67 67) u81 81)⟩,⟨Z1225,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3916,Z1225⟩,⟨(R (R Z1473 u31 31) u61 61),Z2995,Z4068,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1502,Z3071,Z4075⟩,⟨Z707,(R u39 Z1867 39),Z3491,Z707⟩,⟨(R u18 Z983 18),Z2276,Z3765,(R u18 Z983 18)⟩,⟨Z1236,Z2665,Z3924,Z1236⟩⟩,⟨⟨(R u39 Z309 39),Z1538,(R Z3199 u61 61),Z4124⟩,⟨Z778,(R u40 (R u39 Z2017 39) 40),Z3545,Z778⟩,⟨(R Z1046 u17 17),Z2333,Z3809,(R Z1046 u17 17)⟩,⟨(R u18 Z1306 18),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z3952,(R u18 Z1306 18)⟩⟩,⟨⟨Z522,(R u127 (R u95 Z1599 95) 127),(R u63 Z3268 63),Z4161⟩,⟨Z807,(R u34 Z2122 34),Z3602,Z807⟩,⟨Z1141,(R u63 Z2392 63),Z3858,Z1141⟩,⟨(R u95 Z1384 95),(R Z2881 u55 55),Z3980,(R u95 Z1384 95)⟩⟩,⟨⟨Z618,(R Z1658 u128 128),Z3335,Z618⟩,⟨Z917,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3704,Z917⟩,⟨Z1196,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3897,Z1196⟩,⟨Z1438,(R (R (R Z2961 u105 105) u123 123) u125 125),Z4050,Z1438⟩⟩⟩,⟨⟨⟨Z184,Z1507,(R Z3094 u59 59),(R u97 Z4082 97)⟩,⟨Z726,(R u34 Z1910 34),Z3498,Z726⟩,⟨(R u82 Z1007 82),(R Z2299 u61 61),Z3786,(R u82 Z1007 82)⟩,⟨Z1248,Z2678,Z3930,Z1248⟩⟩,⟨⟨(R u39 Z318 39),Z1542,Z3221,Z4131⟩,⟨Z782,(R u40 Z2028 40),Z3572,Z782⟩,⟨(R (R Z1075 u69 69) u81 81),Z2341,Z3823,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1332 82),(R Z2776 u50 50),Z3960,(R u82 Z1332 82)⟩⟩,⟨⟨Z529,Z1618,(R u63 Z3272 63),Z4167⟩,⟨Z815,(R u34 Z2134 34),Z3616,Z815⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 (R u39 Z2399 39) 63),Z3868,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1399,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4032,Z1399⟩⟩,⟨⟨Z630,(R u39 Z1763 39),Z3363,Z630⟩,⟨Z935,Z2228,Z3735,Z935⟩,⟨Z1202,(R (R Z2615 u55 55) u59 59),Z3903,Z1202⟩,⟨Z1452,Z2968,Z4056,Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1513,Z3117,(R u97 Z4094 97)⟩,⟨(R Z748 u31 31),(R u34 Z1922 34),Z3521,(R Z748 u31 31)⟩,⟨Z1025,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3792,Z1025⟩,⟨Z1265,(R (R Z2699 u100 100) u114 114),Z3938,Z1265⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u95 Z1586 95) 127),(R (R Z3225 u125 125) u128 128),Z4137⟩,⟨Z786,Z2074,Z3579,Z786⟩,⟨(R u18 Z1087 18),Z2355,Z3833,(R u18 Z1087 18)⟩,⟨Z1344,Z2794,(R u97 Z3968 97),Z1344⟩⟩,⟨⟨Z534,(R Z1629 u31 31),Z3318,Z534⟩,⟨Z819,(R Z2191 u59 59),Z3635,Z819⟩,⟨Z1182,Z2458,Z3880,Z1182⟩,⟨Z1406,Z2921,Z4039,Z1406⟩⟩,⟨⟨Z634,(R u40 (R u34 Z1800 34) 40),Z3460,Z634⟩,⟨Z950,Z2236,Z3741,Z950⟩,⟨Z1218,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3912,Z1218⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2989 u50 50),Z4063,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z249,Z1527,(R Z3123 u128 128),(R u97 Z4102 97)⟩,⟨(R u95 Z753 95),(R (R u39 Z1984 39) u55 55),Z3539,(R u95 Z753 95)⟩,⟨Z1038,Z2329,Z3803,Z1038⟩,⟨(R u18 Z1293 18),(R (R Z2724 u55 55) u61 61),Z3945,(R u18 Z1293 18)⟩⟩,⟨⟨Z497,(R u127 (R u95 Z1594 95) 127),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4154⟩,⟨Z793,Z2083,Z3594,Z793⟩,⟨(R u82 Z1109 82),Z2371,Z3847,(R u82 Z1109 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2859,Z3975,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z565,(R u95 Z1634 95),Z3325,Z565⟩,⟨Z823,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3668,Z823⟩,⟨Z1188,(R (R Z2484 u111 111) u128 128),Z3884,Z1188⟩,⟨Z1420,(R (R Z2935 u59 59) u61 61),Z4045,Z1420⟩⟩,⟨⟨Z648,(R u34 Z1813 34),Z3465,Z648⟩,⟨(R u18 Z971 18),Z2255,Z3756,(R u18 Z971 18)⟩,⟨Z1226,Z2647,Z3917,Z1226⟩,⟨Z1478,Z2998,Z4069,Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
