import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2576426 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117657408552976) (lf 90119) (lf 90119)) (lf 123705863954577) (lf 1581231) (lf 132506789404873)) (node (node (lf 25840603766799) (lf 133051511095326) (lf 25840603766799) (lf 25840603766799)) (lf 1400875) (lf 99739700883462732043010058) (lf 1099011914909499570)) (node (node (lf 117110136348821) (lf 13087752250) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605713) (lf 7852499029) (lf 3383707)) (node (node (lf 120409073868939) (lf 136353804124246) (lf 120409073868939) (lf 120409073868939)) (lf 35737953558553) (lf 68725718605853) (lf 3342667))) (node (node (node (lf 2617434119) (lf 105563317338136) (lf 2617434119) (lf 2617434119)) (lf 417827) (lf 12953460897) (lf 130307900334283)) (node (node (lf 113810124955787) (lf 15033172003) (lf 113810124955787) (lf 113810124955787)) (lf 8633859947400709554314) (lf 1679437) (lf 9150688575524852891828)) (node (node (lf 118207768879251) (lf 119859653066816) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 14430134423) (lf 3522847)) (node (node (lf 121506572230797) (lf 133055940280416) (lf 121506572230797) (lf 121506572230797)) (lf 864792845361676440) (lf 139103322218701) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 10940022812) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876149) (lf 1745097) (lf 139104127639725)) (node (node (lf 720655664502898824) (lf 105564793733166) (lf 720655664502898824) (lf 720655664502898824)) (lf 15906250925) (lf 13893189830) (lf 8121131065)) (node (node (lf 101715094462601) (lf 15033983072) (lf 101715094462601) (lf 101715094462601)) (lf 837768498751226002) (lf 16711950537) (lf 3457327)) (node (node (lf 1288047087694561294) (lf 136354877866086) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 846779546229620890) (lf 1859683) (lf 3244397))) (node (node (node (lf 13624369291) (lf 138548935098396) (lf 13624369291) (lf 13624369291)) (lf 3825541159) (lf 127008023044231) (lf 132506990739632)) (node (node (lf 14161191059) (lf 548918) (lf 14161191059) (lf 14161191059)) (lf 11879702671) (lf 1728595) (lf 139104127525053)) (node (node (lf 32437673615371) (lf 13825253454) (lf 32437673615371) (lf 32437673615371)) (lf 12416622741) (lf 121510733439179) (lf 3277117)) (node (lf 53328528793617) (lf 139101174472891) (lf 6913024071) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 1433759) (lf 136905372803273)) (node (node (lf 43432789794827) (lf 442403) (lf 43432789794827) (lf 43432789794827)) (lf 58827026554891) (lf 129207314784459) (lf 68727597867123)) (node (node (lf 17044108140563) (lf 123157785346106) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446929) (lf 14832804051) (lf 3424537)) (node (node (lf 8043618171440365453450) (lf 15369715802) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 66524816023605) (lf 68725987057693) (lf 3539279))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 1466531) (lf 581699) (lf 1062978719843958954)) (node (node (lf 113811198828687) (lf 15436374118) (lf 113811198828687) (lf 113811198828687)) (lf 3288703019) (lf 893005) (lf 991335)) (node (node (lf 118208171532435) (lf 128655746220096) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320616) (lf 15101255893) (lf 3260709)) (node (node (lf 121508719730829) (lf 15436914790) (lf 121508719730829) (lf 121508719730829)) (lf 33539064422427) (lf 139103053652125) (lf 3539297))) (node (node (node (lf 2885804043) (lf 105563585773596) (lf 2885804043) (lf 2885804043)) (lf 56628003282983) (lf 1876181) (lf 132507057627309)) (node (node (lf 792721505079361672) (lf 117659421818926) (lf 792721505079361672) (lf 792721505079361672)) (lf 8707709976289488486540) (lf 113813011087502) (lf 16712114361)) (node (node (lf 10268876937) (lf 15704342595) (lf 10268876937) (lf 10268876937)) (lf 1482805) (lf 1117015867253227720) (lf 3309875)) (node (node (lf 10671579279) (lf 138554169589866) (lf 10671579279) (lf 10671579279)) (lf 35738222026781) (lf 8929278099347788546210) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 102265185058846) (lf 86321394720907) (lf 86321394720907)) (lf 7046897705) (lf 598087) (lf 1990771)) (node (node (lf 12013756563) (lf 14630469686) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 133605361361107) (lf 139104060407996)) (node (node (lf 87421711769739) (lf 131955220676686) (lf 87421711769739) (lf 87421711769739)) (lf 16443154581) (lf 120960977617098) (lf 3440961)) (node (lf 53328528777241) (lf 139100906021037) (lf 128108608413863) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (lf 123705863905425) (lf 1441187618913452064) (lf 9150634525732254580904)) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (lf 129204361732267) (lf 120410416439435) (lf 139104933028083)) (node (node (lf 47832447000599) (lf 131953878499386) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 2007253) (lf 3391773)) (node (node (lf 85835946946058649289785356) (lf 133055537627226) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3342675))) (node (node (node (lf 11208417415) (lf 15369175064) (lf 11208417415) (lf 11208417415)) (lf 1384611) (lf 1630403) (lf 1941613)) (node (node (lf 2214731791) (lf 16107462768) (lf 2214731791) (lf 2214731791)) (lf 7315267629) (lf 13758980237) (lf 942167)) (node (node (lf 963857191810515078) (lf 138551351017536) (lf 963857191810515078) (lf 963857191810515078)) (lf 32439284441139) (lf 16711950551) (lf 3211559)) (node (node (lf 8117414157133615939724) (lf 16242221170) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3342691))) (node (node (node (lf 5033517067) (lf 119857237147676) (lf 5033517067) (lf 5033517067)) (lf 88859811120682653817520134) (lf 118211393167559) (lf 9298226494919463764140)) (node (node (lf 5570207763) (lf 126455514972206) (lf 5570207763) (lf 5570207763)) (lf 1360113478899417102) (lf 5302198289) (lf 68727329366109)) (node (node (lf 1269787) (lf 16241942642) (lf 1269787) (lf 1269787)) (lf 4094107701) (lf 1117015867118911640) (lf 3424567)) (node (node (lf 18144022470681) (lf 136355683172466) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860077) (lf 958565) (lf 3309941))) (node (node (node (lf 95118293082253) (lf 113260301500446) (lf 95118293082253) (lf 95118293082253)) (lf 15637749927) (lf 15638012103) (lf 7718199347)) (node (node (lf 1220629) (lf 15435874358) (lf 1220629) (lf 1220629)) (lf 26941189365777) (lf 133605092909203) (lf 3260675)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (lf 3825655831) (lf 120410617757850) (lf 3547567)) (node (lf 35736342700049) (lf 106115557073053) (lf 127558852591782) (lf 85771570872336)))) (node (node (node (node (lf 873787397950750854) (lf 10939990040) (lf 873787397950750854) (lf 873787397950750854)) (lf 8265006124671624773784) (lf 12953559217) (lf 1630362445917470794)) (node (node (lf 113809185431687) (lf 13825761358) (lf 113809185431687) (lf 113809185431687)) (lf 129205167055019) (lf 8043708269824413548682) (lf 139104664576181)) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (lf 106114751766673) (lf 1761367) (lf 3408159)) (node (node (lf 86322065875085) (lf 15369764960) (lf 86322065875085) (lf 86322065875085)) (lf 106115288604825) (lf 121510733389981) (lf 3473755))) (node (node (node (lf 84122371432583) (lf 133051108442136) (lf 84122371432583) (lf 84122371432583)) (lf 1482921) (lf 11953940565911115726914) (lf 139104396091627)) (node (node (lf 97316511015049) (lf 16912449571) (lf 97316511015049) (lf 97316511015049)) (lf 12684992683) (lf 1062970472097464460) (lf 712759)) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (lf 92487031319405306755432466) (lf 16711868569) (lf 3375405)) (node (node (lf 18144022454287) (lf 16913309820) (lf 18144022454287) (lf 18144022454287)) (lf 103916399648939) (lf 6510321697) (lf 3391851))) (node (node (node (lf 10403045515) (lf 128653330300956) (lf 10403045515) (lf 10403045515)) (lf 783718705347707014) (lf 118210990497927) (lf 1657386792527921200)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 7584096333) (lf 1711436585126035516)) (node (node (lf 32437539397643) (lf 16913031292) (lf 32437539397643) (lf 32437539397643)) (lf 12685058227) (lf 1558296054712647754) (lf 3391803)) (node (lf 18144022437905) (lf 68723839311917) (lf 2007269) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 15369224222) (lf 918828892453707914) (lf 918828892453707914)) (lf 12416524425) (lf 15638012041) (lf 133605898215603)) (node (node (lf 99516339626131) (lf 16643981366) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 8929188018558074372242) (lf 3449251)) (node (node (lf 120407194820755) (lf 126458199326806) (lf 120407194820755) (lf 120407194820755)) (lf 11437233557518980268054) (lf 68725987057755) (lf 3162439)) (node (lf 88521357631633) (lf 139100905906333) (lf 62129454243881) (lf 102264245534736))))) (node (node (node (node (node (lf 155655) (lf 119856431841296) (lf 155655) (lf 155655)) (lf 88521223381137) (lf 1581215) (lf 132506789404841)) (node (node (lf 43432789811215) (lf 136350046027806) (lf 43432789811215) (lf 43432789811215)) (lf 58827026571307) (lf 120410416455883) (lf 1099011914909499570)) (node (node (lf 954862087250813074) (lf 113262180548666) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446957) (lf 6241820693) (lf 3293453)) (node (node (lf 6862900449933387776138) (lf 138552827412566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 66524816023607) (lf 68725987057749) (lf 3359055))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 9597689991) (lf 9597689991)) (lf 811043) (lf 106115557171377) (lf 130307900137643)) (node (node (lf 113811198697611) (lf 15033720928) (lf 113811198697611) (lf 113811198697611)) (lf 8633913990596238000266) (lf 630859) (lf 9298262528114529304756)) (node (node (lf 87421443301511) (lf 123158187999296) (lf 87421443301511) (lf 87421443301511)) (lf 132503030800529) (lf 14430036119) (lf 3178789)) (node (node (lf 121508719730843) (lf 136354475212896) (lf 121508719730843) (lf 121508719730843)) (lf 1116998273120764072) (lf 123709890863261) (lf 3408225))) (node (node (node (lf 1138699) (lf 95667980976156) (lf 1138699) (lf 1138699)) (lf 1026919682631073954) (lf 1876169) (lf 130307900154029)) (node (node (lf 792713258540826760) (lf 11677491246) (lf 792713258540826760) (lf 792713258540826760)) (lf 12684992653) (lf 113813011087502) (lf 1693419988130267192)) (node (node (lf 10268893321) (lf 1876163) (lf 10268893321) (lf 10268893321)) (lf 1089973376486105250) (lf 15101141145) (lf 3506479)) (node (node (lf 1288046537603203086) (lf 138553901154406) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1548349) (lf 106994141352965631956762658) (lf 3342701))) (node (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (lf 7046766631) (lf 7896134315035445444742) (lf 16175169712)) (node (node (lf 10403111059) (lf 1597494) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 102158438002440724053245970) (lf 139104597410012)) (node (node (lf 50029859659787) (lf 15369617486) (lf 50029859659787) (lf 50029859659787)) (lf 16443187381) (lf 121510733439131) (lf 3350935)) (node (lf 53330676293663) (lf 103916399665309) (lf 6913024039) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 105565599940766) (lf 136905372803241)) (node (node (lf 25840603750407) (lf 1335350) (lf 25840603750407) (lf 25840603750407)) (lf 58827831861259) (lf 120410282221707) (lf 68727329415221)) (node (node (lf 17044108140551) (lf 15369453626) (lf 17044108140551) (lf 17044108140551)) (lf 97318524526737) (lf 16443416787) (lf 3490073)) (node (node (lf 8043618172539877081226) (lf 126458467762266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35737953443865) (lf 123709890978005) (lf 3342673))) (node (node (node (lf 10134610055) (lf 119856968712216) (lf 10134610055) (lf 10134610055)) (lf 1859747) (lf 614467) (lf 129758144315562)) (node (node (lf 6420178585566483398790) (lf 15704342563) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094009387) (lf 6241755149) (lf 991319)) (node (node (lf 118208171532423) (lf 131954281152576) (lf 118208171532423) (lf 118208171532423)) (lf 8855234388183685070992) (lf 16711868629) (lf 3309861)) (node (node (lf 6936696433977169445004) (lf 15705350250) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3162467))) (node (node (node (lf 5033287691) (lf 13087506460) (lf 5033287691) (lf 5033287691)) (lf 30239724199943) (lf 1026937276964864194) (lf 139104127393965)) (node (node (lf 1204243) (lf 119858445107246) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 6510207053) (lf 16712016057)) (node (node (lf 12416393365) (lf 15705071722) (lf 12416393365) (lf 12416393365)) (lf 3825639475) (lf 1008923978503880856) (lf 3326259)) (node (node (lf 10671546511) (lf 133057014022256) (lf 10671546511) (lf 10671546511)) (lf 68723839311931) (lf 827491) (lf 3482023))) (node (node (node (lf 112709673787531) (lf 105563719991326) (lf 112709673787531) (lf 112709673787531)) (lf 11879653543) (lf 860233) (lf 7852679267)) (node (node (lf 14161240211) (lf 15033172022) (lf 14161240211) (lf 14161240211)) (lf 792729753094504590) (lf 133604958691475) (lf 3162371)) (node (node (lf 102815008792731) (lf 133054732320846) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3473729)) (node (lf 35736342732817) (lf 139100906021021) (lf 127558852821190) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (lf 123708011454617) (lf 1441187618913386528) (lf 9150666052578913616040)) (node (node (lf 113809185431691) (lf 548899) (lf 113809185431691) (lf 113809185431691)) (lf 102815948431499) (lf 129206509461643) (lf 136905641320661)) (node (node (lf 30238650327059) (lf 133053390143546) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783057) (lf 1745045) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 136354072559706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 139103053766869) (lf 3539287))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 1663171) (lf 68727060930667)) (node (node (lf 3288473609) (lf 16241680498) (lf 3288473609) (lf 3288473609)) (lf 7315234829) (lf 15906611405) (lf 942135)) (node (node (lf 31337759301653) (lf 13825065027) (lf 31337759301653) (lf 31337759301653)) (lf 32439284424723) (lf 15101255833) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 16643981413) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107379) (lf 9298154428528259072156) (lf 3309929))) (node (node (node (lf 10403029131) (lf 123155772080156) (lf 10403029131) (lf 10403029131)) (lf 127005338443943) (lf 127007486189767) (lf 9298240007367613317292)) (node (node (lf 1812127763) (lf 128654538260526) (lf 1812127763) (lf 1812127763)) (lf 1360113478899384334) (lf 7584096335) (lf 1711436585663037532)) (node (node (lf 32437673631771) (lf 16643981379) (lf 32437673631771) (lf 32437673631771)) (lf 7852204085) (lf 1794139) (lf 3522871)) (node (node (lf 18144022470673) (lf 138554706460786) (lf 18144022470673) (lf 18144022470673)) (lf 68723570860061) (lf 1876195) (lf 3342709))) (node (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 12416589993) (lf 13490512009) (lf 134706483716307)) (node (node (lf 29139004497941) (lf 15704342582) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688749) (lf 133605361344659) (lf 3293443)) (node (node (lf 102814874558603) (lf 123159664394326) (lf 102814874558603) (lf 102814874558603)) (lf 3691405351) (lf 1810525) (lf 3178821)) (node (lf 53328528744465) (lf 139101174472877) (lf 127008761233574) (lf 86871082516496)))) (node (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (lf 8265006124671624741008) (lf 12953559201) (lf 1630362445917470762)) (node (node (lf 96217938927759) (lf 14362001443) (lf 96217938927759) (lf 96217938927759)) (lf 129204361715851) (lf 8634004080183119200394) (lf 139104933028053)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 5839151127) (lf 3440927)) (node (node (lf 103914386186389) (lf 126458870415456) (lf 103914386186389) (lf 103914386186389)) (lf 136902151184553) (lf 139103053766813) (lf 3490139))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 1876137) (lf 1679555) (lf 132507057873101)) (node (node (lf 97317584773263) (lf 16912769148) (lf 97317584773263) (lf 97317584773263)) (lf 15906218155) (lf 1695823) (lf 13798705061769037660214)) (node (node (lf 101715094462613) (lf 14630469699) (lf 101715094462613) (lf 101715094462613)) (lf 133603213615283) (lf 16711950549) (lf 3359023)) (node (node (lf 17044242358287) (lf 128658296356966) (lf 17044242358287) (lf 17044242358287)) (lf 103916399648923) (lf 193520556802080) (lf 3457387))) (node (node (node (lf 11476787339) (lf 131951865233436) (lf 11476787339) (lf 11476787339)) (lf 1035920284480454790) (lf 127008023109831) (lf 132507057856689)) (node (node (lf 5570453523) (lf 138550143057966) (lf 5570453523) (lf 5570453523)) (lf 97318524510351) (lf 7584096329) (lf 139104664527069)) (node (node (lf 50031738724379) (lf 117661569302606) (lf 50031738724379) (lf 50031738724379)) (lf 12148170901) (lf 1558296054712647706) (lf 3473723)) (node (lf 35736342749209) (lf 68723839311901) (lf 1892455) (lf 3449251))) (node (node (node (lf 1171471) (lf 126454441230366) (lf 1171471) (lf 1171471)) (lf 15637881001) (lf 1663051) (lf 134156727894226)) (node (node (lf 117108525670547) (lf 16912449590) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622097) (lf 8929206032956583854226) (lf 3482023)) (node (node (lf 120407194820747) (lf 128657222615126) (lf 120407194820747) (lf 120407194820747)) (lf 1515577) (lf 53332555816989) (lf 3342663)) (node (lf 123705863954589) (lf 7084401006900703232156) (lf 66528037642281) (lf 105562780467216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123154966773776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677893785) (lf 1532079) (lf 136904835915977)) (node (node (lf 43433863553039) (lf 138549069316126) (lf 43433863553039) (lf 43433863553039)) (lf 58827831877675) (lf 129206509478091) (lf 133605831098546)) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416572945) (lf 7852433429) (lf 3211543)) (node (node (lf 8043618172539944263826) (lf 123159932829786) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 66524279136281) (lf 53332555767837) (lf 3457359))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (lf 1368227) (lf 869298094524989600) (lf 129758144512202)) (node (node (lf 113810124955783) (lf 1876131) (lf 113810124955783) (lf 113810124955783)) (lf 8633913991695749628042) (lf 6241755211) (lf 9298276040562678857908)) (node (node (lf 118208171548823) (lf 15369502784) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 118211661586583) (lf 3195173)) (node (node (lf 103914386137229) (lf 138553498501216) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 139103322218653) (lf 3490145))) (node (node (node (lf 1006739467) (lf 10469425180) (lf 1006739467) (lf 1006739467)) (lf 1368103) (lf 1745101) (lf 139104396091597)) (node (node (lf 792721505079378060) (lf 13087653934) (lf 792721505079378060) (lf 792721505079378060)) (lf 15906349229) (lf 13893189774) (lf 16712114409)) (node (node (lf 12416393367) (lf 15435874371) (lf 12416393367) (lf 12416393367)) (lf 8929061900174174208146) (lf 16711950489) (lf 3522863)) (node (node (lf 10805829775) (lf 131957099724906) (lf 10805829775) (lf 10805829775)) (lf 35738222026805) (lf 133606435250403) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 95668115193886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825606697) (lf 8486430125394151096454) (lf 16175136944)) (node (node (lf 12013723795) (lf 13825065014) (lf 12013723795) (lf 12013723795)) (lf 96218744414351) (lf 120410953392339) (lf 139104597409980)) (node (node (lf 50031738740763) (lf 126457662455886) (lf 50031738740763) (lf 50031738740763)) (lf 12685058197) (lf 121510733373595) (lf 3375425)) (node (lf 18143888220177) (lf 139100906021045) (lf 6912794663) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 133050571571216) (lf 1597575) (lf 1597575)) (lf 123708011454621) (lf 1581121) (lf 136904835670185)) (node (node (lf 43432789794823) (lf 12483584058) (lf 43432789794823) (lf 43432789794823)) (lf 90068884478223274941366282) (lf 129206375243915) (lf 68727597867061)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 14295916693) (lf 3522841)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 123709890977997) (lf 3162451))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 434217) (lf 680003) (lf 1062978719843958954)) (node (node (lf 7600842263877932630150) (lf 15704809578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094042157) (lf 14832738507) (lf 991287)) (node (node (lf 711652314142883974) (lf 133053792796736) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827363070096) (lf 14430150809) (lf 3326245)) (node (node (lf 8117288054694580748428) (lf 16107044965) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3228003))) (node (node (node (lf 2885902347) (lf 113260167282716) (lf 2885902347) (lf 2885902347)) (lf 56628540203047) (lf 1630279) (lf 9298240007368016167084)) (node (node (lf 1812111379) (lf 123156980039726) (lf 1812111379) (lf 1812111379)) (lf 26941189316623) (lf 6510207049) (lf 136905574121656)) (node (node (lf 12416393353) (lf 16107044931) (lf 12416393353) (lf 12416393353)) (lf 4094074931) (lf 1117015867253227672) (lf 3359031)) (node (node (lf 720663361889681550) (lf 136355548954736) (lf 720663361889681550) (lf 720663361889681550)) (lf 33539064504349) (lf 860261) (lf 3539313))) (node (node (node (lf 95118293049483) (lf 10603749406) (lf 95118293049483) (lf 95118293049483)) (lf 12416524455) (lf 598025) (lf 7852679251)) (node (node (lf 14161436819) (lf 827446) (lf 14161436819) (lf 14161436819)) (lf 1450033) (lf 133605361377491) (lf 3187075)) (node (node (lf 120407194837147) (lf 136353267253326) (lf 120407194837147) (lf 120407194837147)) (lf 3825655859) (lf 120960977617050) (lf 3506497)) (node (lf 53328528777233) (lf 106115557138589) (lf 127558852821158) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 1441187618644951072) (lf 1925227)) (node (node (lf 87420906365063) (lf 1597603) (lf 87420906365063) (lf 87420906365063)) (lf 129205167038635) (lf 129207314768011) (lf 136905641320629)) (node (node (lf 47830836371475) (lf 136351925076026) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607919) (lf 16443482325) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 138553095848026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184565) (lf 121510733455517) (lf 3359067))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 1482915) (lf 1728707) (lf 68726792478765)) (node (node (lf 79724190736521) (lf 16643981347) (lf 79724190736521) (lf 79724190736521)) (lf 90673421238059478307651596) (lf 14832738445) (lf 843863)) (node (node (lf 10330428900450345598996) (lf 13826023502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 63225878470707) (lf 16711868617) (lf 3326247)) (node (node (lf 8117414157133615890572) (lf 16644874360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107371) (lf 9298167940976408625308) (lf 3342697))) (node (node (node (lf 11476770955) (lf 10469810204) (lf 11476770955) (lf 11476770955)) (lf 127004935774343) (lf 113812943986823) (lf 1974385)) (node (node (lf 3422740499) (lf 131953073193006) (lf 3422740499) (lf 3422740499)) (lf 1360112928808026126) (lf 6510206993) (lf 1711436585663037500)) (node (node (lf 50029859676187) (lf 16644595832) (lf 50029859676187) (lf 50029859676187)) (lf 4094074901) (lf 51133398278219) (lf 3211577)) (node (node (lf 35736342749213) (lf 138555109113976) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977629) (lf 1908965) (lf 3162487))) (node (node (node (lf 112711552966797) (lf 119857371365406) (lf 112711552966797) (lf 112711552966797)) (lf 11879653513) (lf 1908937) (lf 134706483716275)) (node (node (lf 46731190542357) (lf 16107044918) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 8929206034056162730178) (lf 3326211)) (node (node (lf 120407060603019) (lf 14362124374) (lf 120407060603019) (lf 120407060603019)) (lf 3691405335) (lf 53332555817045) (lf 3293509)) (node (lf 53330676293657) (lf 139101174472861) (lf 1908841) (lf 95667175669776)))) (node (node (node (node (lf 1006706695) (lf 10200989720) (lf 1006706695) (lf 1006706695)) (lf 319523) (lf 12953526449) (lf 1630362445917274154)) (node (node (lf 113810124972175) (lf 14362632278) (lf 113810124972175) (lf 113810124972175)) (lf 129205167022219) (lf 8634058123378647646346) (lf 139104933028021)) (node (node (lf 84023517546404981246148614) (lf 113262583201856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030833297) (lf 1540278906820018198) (lf 3473695)) (node (node (lf 121506572230805) (lf 128657893703776) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184537) (lf 139103322218709) (lf 3539291))) (node (node (node (lf 92919001391241) (lf 138548666662936) (lf 92919001391241) (lf 92919001391241)) (lf 1482925) (lf 1745091) (lf 132507057873069)) (node (node (lf 97316510998665) (lf 11677384750) (lf 97316510998665) (lf 97316510998665)) (lf 12685025453) (lf 5302214671) (lf 2039929)) (node (node (lf 10268893333) (lf 14631329882) (lf 10268893333) (lf 10268893333)) (lf 133602810945683) (lf 15101239449) (lf 3408175)) (node (node (lf 1288047087694594070) (lf 131956831289446) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 12550824107) (lf 15101304993) (lf 3506539))) (node (node (node (lf 13624270987) (lf 133051376877596) (lf 13624270987) (lf 13624270987)) (lf 1384489) (lf 118211393151111) (lf 16175169768)) (node (node (lf 10403094675) (lf 12482723894) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 7584096273) (lf 139104664527037)) (node (node (lf 32437673615379) (lf 119860592590926) (lf 32437673615379) (lf 32437673615379)) (lf 16443154611) (lf 1558296054712582170) (lf 3506491)) (node (lf 53328528793625) (lf 95509714830349899516968988) (lf 7047274595) (lf 3539321))) (node (node (node (lf 17043571204107) (lf 128653464518686) (lf 17043571204107) (lf 17043571204107)) (lf 15637749897) (lf 58829979639883) (lf 134156727894194)) (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 6241820755) (lf 3514795)) (node (node (lf 120409073901723) (lf 131955757547606) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558581) (lf 51133398294557) (lf 3162443)) (node (lf 88521357598865) (lf 9298023808194401697964) (lf 108807751456828358694338600) (lf 13087408144))))) (node (node (node (node (node (lf 1138823) (lf 126453501706256) (lf 1138823) (lf 1138823)) (lf 123705863938201) (lf 1532063) (lf 136904835915945)) (node (node (lf 25840603750411) (lf 11678277678) (lf 25840603750411) (lf 25840603750411)) (lf 58827831894059) (lf 113813212455051) (lf 2007157)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 62126769446953) (lf 1745107) (lf 3375385)) (node (node (lf 8043618172539944263818) (lf 14630559834) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35737953542169) (lf 68725987057741) (lf 3490127))) (node (node (node (lf 11208302727) (lf 113259898847256) (lf 11208302727) (lf 11208302727)) (lf 1400995) (lf 1597507) (lf 129758144512170)) (node (node (lf 113811198697607) (lf 15435874339) (lf 113811198697607) (lf 113811198697607)) (lf 1417261) (lf 761933) (lf 991347)) (node (node (lf 118207768879239) (lf 126456722931776) (lf 118207768879239) (lf 118207768879239)) (lf 7084346957107568115856) (lf 118211594469526) (lf 3227941)) (node (node (lf 121508719730837) (lf 15435874405) (lf 121508719730837) (lf 121508719730837)) (lf 33539064487963) (lf 139103053717661) (lf 3514795))) (node (node (node (lf 1812062219) (lf 102265050841116) (lf 1812062219) (lf 1812062219)) (lf 30239724216359) (lf 1876173) (lf 139104396091565)) (node (node (lf 792721505079378056) (lf 113261375242286) (lf 792721505079378056) (lf 792721505079378056)) (lf 15906218125) (lf 13893157006) (lf 136905641238713)) (node (node (lf 101715094446217) (lf 15436636262) (lf 101715094446217) (lf 101715094446217)) (lf 1089973376418857106) (lf 16711753881) (lf 3162419)) (node (node (lf 10671579287) (lf 136355146301546) (lf 10671579287) (lf 10671579287)) (lf 35738222026797) (lf 8634112179769926238370) (lf 3375473))) (node (node (node (lf 9887797121270329483274) (lf 10603642910) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288670217) (lf 8486466154191170060422) (lf 132506990739632)) (node (node (lf 14161207443) (lf 14362001462) (lf 14161207443) (lf 14161207443)) (lf 11745452175) (lf 133605092925651) (lf 139104597278908)) (node (node (lf 87421711769747) (lf 128656685744206) (lf 87421711769747) (lf 87421711769747)) (lf 16443220149) (lf 120410684874907) (lf 3408193)) (node (lf 35736342732825) (lf 103916399599773) (lf 128108608643271) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 136349106503696) (lf 1204363) (lf 1204363)) (lf 106113677861009) (lf 1441187618913452080) (lf 8855486620552901755048)) (node (node (lf 43433863667727) (lf 12885426211) (lf 43433863667727) (lf 43433863667727)) (lf 90068884532266470469812234) (lf 129207314800843) (lf 112434528969722038816768052)) (node (node (lf 47830836387863) (lf 128655343566906) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 1810645) (lf 3375389)) (node (node (lf 51131384569877) (lf 131956025983066) (lf 51131384569877) (lf 51131384569877)) (lf 66524816023577) (lf 139103322218715) (lf 3277139))) (node (node (node (lf 13355835527) (lf 10201374744) (lf 13355835527) (lf 13355835527)) (lf 10773348927599370633250) (lf 811075) (lf 129207784521898)) (node (node (lf 7600842271574514024582) (lf 16107044899) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3288702989) (lf 15906480331) (lf 942183)) (node (node (lf 963853893275631750) (lf 136352327729216) (lf 963853893275631750) (lf 963853893275631750)) (lf 1466419) (lf 15101255881) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 16108003440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3309923))) (node (node (node (lf 5033385995) (lf 117658213859356) (lf 5033385995) (lf 5033385995)) (lf 56628003266567) (lf 98531217821732469624815622) (lf 8855504637150434525356)) (node (node (lf 3422724115) (lf 15369355310) (lf 3422724115) (lf 3422724115)) (lf 1360113478899417126) (lf 7583948873) (lf 2072701)) (node (node (lf 6789122479188201341064) (lf 16107724912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7852171315) (lf 1117015867253129368) (lf 3408183)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 893029) (lf 3277173))) (node (node (node (lf 112710479093899) (lf 13087522846) (lf 112710479093899) (lf 112710479093899)) (lf 11342766217) (lf 1646791) (lf 7852679219)) (node (node (lf 7748434236364146507923) (lf 1876022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 120410953375891) (lf 3195139)) (node (node (lf 102814874558611) (lf 138552290541646) (lf 102814874558611) (lf 102814874558611)) (lf 3825655847) (lf 120960977551514) (lf 3522881)) (node (lf 53330676293661) (lf 139101174472885) (lf 1044962122311188646) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 7084274890716363292816) (lf 12953559225) (lf 59930564976683)) (node (node (lf 96216999387271) (lf 13825064995) (lf 96216999387271) (lf 96216999387271)) (lf 129204227498123) (lf 8634058124478226456770) (lf 139104664576213)) (node (node (lf 30238650327047) (lf 138550948364346) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 14832803989) (lf 3359007)) (node (node (lf 121506840682651) (lf 15033213024) (lf 121506840682651) (lf 121506840682651)) (lf 136901614280857) (lf 139103053766861) (lf 3391835))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417385) (lf 1859779) (lf 110016824881924623227781164)) (node (node (lf 97316511015053) (lf 16644333688) (lf 97316511015053) (lf 97316511015053)) (lf 11879686315) (lf 15906480269) (lf 843831)) (node (node (lf 10330428900450345598984) (lf 14362001475) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 92487031301390908245950482) (lf 14430052505) (lf 3244331)) (node (node (lf 1302559) (lf 16912449637) (lf 1302559) (lf 1302559)) (lf 12685107355) (lf 1843297) (lf 3359083))) (node (node (node (lf 13624254603) (lf 126454307012636) (lf 13624254603) (lf 13624254603)) (lf 127005338427527) (lf 127008023060679) (lf 7584194665)) (node (node (lf 5570224147) (lf 133052584837166) (lf 5570224147) (lf 5570224147)) (lf 97318524510375) (lf 7583948817) (lf 1711436585662906428)) (node (node (lf 32437539397651) (lf 16912449603) (lf 32437539397651) (lf 32437539397651)) (lf 12416622771) (lf 51133398212635) (lf 3359035)) (node (lf 53328528793629) (lf 68723839311925) (lf 1941733) (lf 3252619))) (node (node (node (lf 918828891648401546) (lf 123155906297886) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637815465) (lf 1646729) (lf 134706483585203)) (node (node (lf 86321931657363) (lf 16241279030) (lf 86321931657363) (lf 86321931657363)) (lf 26941189333009) (lf 8043744303020015894674) (lf 3350935)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 3691307031) (lf 53332555817037) (lf 3342661)) (node (lf 53330676293649) (lf 139100905971869) (lf 62129454243913) (lf 9664118800)))) (node (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 12953526433) (lf 1630361895557480490)) (node (node (lf 113811198713999) (lf 14631067738) (lf 113811198713999) (lf 113811198713999)) (lf 6862972516324592599178) (lf 8634058124478159274122) (lf 9298276040563618513108)) (node (node (lf 87421443301523) (lf 117660629778496) (lf 87421443301523) (lf 87421443301523)) (lf 106114751733905) (lf 14430134471) (lf 3490079)) (node (node (lf 103914386186381) (lf 131956428636256) (lf 103914386186381) (lf 103914386186381)) (lf 136901614182553) (lf 123709890928797) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 86871887822876) (lf 110511187435657) (lf 110511187435657)) (lf 1876141) (lf 1679561) (lf 139104127639757)) (node (node (lf 6493974569610265067656) (lf 102266258800686) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 1504245711217672206) (lf 8121131113)) (node (node (lf 10805780631) (lf 15033172035) (lf 10805780631) (lf 10805780631)) (lf 133603213598867) (lf 16711852185) (lf 3440943)) (node (node (lf 1288047087694594062) (lf 133056342933606) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 12550824091) (lf 15101296800) (lf 3539307))) (node (node (node (lf 11476885643) (lf 136349911810076) (lf 11476885643) (lf 11476885643)) (lf 3288670247) (lf 127007486173319) (lf 132506990739632)) (node (node (lf 12013707411) (lf 12885426230) (lf 12013707411) (lf 12013707411)) (lf 97318524477583) (lf 12396644405983100600336) (lf 139104664395965)) (node (node (lf 50029859659795) (lf 123159127523406) (lf 50029859659795) (lf 50029859659795)) (lf 12685090997) (lf 1558295504352788506) (lf 3522875)) (node (lf 35736342749201) (lf 106115557187741) (lf 7047274535) (lf 3187075))) (node (node (node (lf 17043571204103) (lf 131951999451166) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 58829979607051) (lf 134156727763122)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688721) (lf 7852433491) (lf 3547567)) (node (node (lf 120409073868947) (lf 133055269191766) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 51133398229021) (lf 3293515)) (node (lf 123705863954585) (lf 1581243) (lf 136905372803303) (lf 113259361976336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x275e17f83091181 0x275c3fa82fd0ff5 0x268c269896c93af 0x20416849d9939a) (w 0x1c5e3f6871693b7 0x277e0de89dd8eca 0x1d924f0c05b0989 0x277420949e38fda)) (q (w 0x279e0b281bc93cb 0x1dba4f4c09f0989 0x27ae20a876f8dfe 0x1c7c20a86fd0ed9) (w 0x1f663ed87d893db 0x24224f7c02b098d 0x17142f549f182ca 0x27d629b844a93e7))) (q (q (w 0x1e824fbc7ed0e75 0x1ec26249f98e2e 0x27f63f6875693f7 0x21fc4ffc4dd0fe5) (w 0x280e4f1873a9403 0x1302502c48f0ad1 0x9c43094a0788b6 0x282e3f687c69413)) (q (w 0x112a506c05d098d 0x1642624a0f890e 0x284e24284c49423 0x1bfc3904a158896) (w 0x285e04c84c68e43 0x28664d184dd101d 0x105250dc02d098d 0x15ec42d4a1d85fa)))) (q (q (q (w 0x1f2c38e4a1f931e 0x2742634a218e82 0x28960b281be9447 0x1aac4644a2783c6) (w 0x1ae447c4a2991b2 0x1ab44734a2b8d56 0x28be5158a2d9302 0x28c635486ad11e1)) (q (w 0x28c447c86b71381 0x28c614382d09383 0x28ce0f181df1009 0x28d6114833f0031) (w 0x1c8c3a3c7df0e8d 0x103a51bc22f066e 0xd8c3524a398796 0xb3c5018a389477))) (q (q (w 0x28fe0138040947b 0x702520ca21037d 0xd02521c1dd021a 0xaec3724a4586ae) (w 0x27f43b24a478572 0x292e31c865c9493 0x702526c6910cfd 0x1e8a527c41313ba)) (q (w 0x2192528c7e50fce 0x62529c4030802 0x1e9252ac939113a 0x295e3b687a58f4e) (w 0x1e1a3c2c7cb0f09 0x1d423c3c7430f4e 0x1f9c3b346f98df2 0x1fb43ca47518fca))))) (q (q (q (q (w 0x1d7252dc7a114b3 0x1f9c3ac4a5d8dfa 0x1e6a530c71914bf 0x227c00c4a5d94ba) (w 0x29643f1489f927a 0x246c448801894c7 0x228c4a080189123 0x240444680189147)) (q (w 0x112c2d085be911b 0x112a532c5430a7a 0x15ba533c5a10b3a 0x29ae2cb8a698906) (w 0x1d024fac52d13e9 0x1dac16987418df6 0x17641fd86e494db 0x29be11f82410bae))) (q (q (w 0x1cee380873b05a5 0x6160c3800f0309 0x61e00980170305 0x229622588a50031) (w 0x29c621984350ad1 0xeb23a6c7ed0e99 0x17643714a73865e 0x1ab44724a758bae)) (q (w 0x38c0984a7792da 0x29ee35c88de94f3 0x1ae44394a7d923e 0x222c00c4a7f90ce) (w 0x1bfc3a2488b91c6 0x239c1c189808e8b 0x1ae447d4a81923e 0x2a162cb844a9507)))) (q (q (q (w 0x1c7a3f2c7e70fc9 0xe0c4d146fd8dfa 0x268a38fc8eb1246 0x90a543c9730d56) (w 0x10e244ec977113a 0x17643724a898ee6 0x22ec1214a8b8bae 0x1aac44148bb9372)) (q (w 0x15145174a8d90e6 0x220a548c533151f 0x1cb2549c8670d5a 0x15ba37bc22f0dee) (w 0x27dc3d0472d8922 0x2a5e20388dc952b 0x149a54cca570825 0x18aa54dc431086a))) (q (q (w 0x1a9c49642998532 0x1ab44974a9d925e 0x1ab44d14a9f91be 0x1d3a551c8eb1543) (w 0x1a4433e474f94be 0x2a9e2e28626954b 0x1e0a554ca6d0825 0x2aae3d087838fda)) (q (w 0x131a556c7e70f2d 0x11442634aaf88b6 0x2ace3c2871c9563 0x2ad64be85ff12f1) (w 0x41255bc6450cc5 0x4161b28517034e 0x131c260805d0155 0x10cc256844a834f)))))) (q (q (q (q (q (w 0x15a255cc5bf0982 0xf244304abb8922 0x27b40e04abd8796 0x221c4628018957f) (w 0x24d444c80189583 0x2b0e2cc81ac9133 0x2b162e985d90cf5 0x2b1e1698a210381)) (q (w 0x121414886430c51 0x112c324865c8c53 0x9ac13886649593 0x17542ec86cc9597) (w 0x2b3e23a8664959b 0x261237dc6fb0f91 0x1f2642989a50b02 0x2b4615c82c50c55))) (q (q (w 0x131a569c7ed0f6d 0xa1c1d74ad588be 0xbec20a4ad787a6 0x29b6536841495b3) (w 0x186c32c8a0b0f6d 0x2b6e31886629417 0x131a56ec45d098d 0x1eda56fc45d014e)) (q (w 0x2b8620887b793c6 0x2b8e11b823d0745 0x2b9621884330981 0x25f2573cad30fc5) (w 0x175c3284ae989ba 0x2bb601984c695d7 0x1044577ca490759 0x2bce3ef86ea95e3)))) (q (q (q (w 0x2bd611780050e46 0x198a57bc2830512 0xa1c16a4af985da 0x2bf605c814e95f7) (w 0x2bfe1688a030825 0x1bae37686eb0009 0x1b52376c4910989 0x5e44514b018d0e)) (q (w 0x2c163f3873c9607 0xe0c41d47598eb2 0x29242084b078702 0x292652483ae9613) (w 0x2c2e48a828711b1 0x15b2586c38111b9 0x1bfc3af4b0f82fa 0x1d7e4fe87e28dff))) (q (q (w 0x2c4602f80610c5d 0x18ba589c48f0989 0x25a258ac05b00ba 0x18e43134b1789ba) (w 0x2c6e31c86e29633 0x2a1258ec4dd10fd 0x2c7e2b48a858b26 0x27d2590c4510981)) (q (w 0x5fc2b64b23802e 0x2c9e3e587ba964b 0x2ca637483670dc5 0x1872595c3350759) (w 0x1f9c3dc4b2d850e 0xf0c31886e8965f 0x2cce300865c9663 0x19923dccb050f71))))) (q (q (q (q (w 0x10d42b84b0585da 0x1f7c3c64b358866 0x1f7c3be478d8ee6 0x1df621c84810ee6) (w 0x1b9a59bc48f0ae1 0x1a6c3734b3987c2 0x235417d880a9677 0x1b6259ec2cb05fa)) (q (w 0xe144974b3f8c66 0x2d06283844a870b 0x112a5a1c4ed0ae1 0x16342b44b458b1a) (w 0x2d261e98848968f 0x2d2e01880350a4d 0x13125a6c50f0895 0x120c2254b4f8152))) (q (q (w 0x198c13b861096a3 0x14bc22546118cba 0x11742934b538a52 0x2d5e0fd85be96ab) (w 0x2d66225850f0ad9 0x112a5adc5410895 0x18c457c4b5d88de 0x2d86256856c96bf)) (q (w 0xfea5b1c5090895 0x162c5a24b6586b2 0x130e24184c28b17 0x625a2c4310981) (w 0x1b6240cc8251032 0x1dca380c7010fc6 0x2bce21c800515e6 0x2d9e198833315e9)))) (q (q (q (w 0x1ba2118c2310031 0x14443714b698786 0x171e2e985c696d7 0x16ea5b6c46f08c5) (w 0x11142d84a999532 0x145433d45af8b5e 0x16c6274856d0a2b 0x15b25b7c48f0981)) (q (w 0x11bc2934b718b22 0x2dd604087f696e7 0x12d40614b77917a 0x2dee4fc85ba96f3) (w 0x2d842b84b7d837a 0x2dfe08781bc96c3 0x6fa5c0c7e70e31 0xf2c0ef83ad14c2))) (q (q (w 0x2e1610a85be9707 0xeba5c3c5c50cf5 0x54c5bf8b8994c2 0x15a4030849a96ff) (w 0xf6c2084b8b8ada 0x19462598650971b 0x1c062ac87010f29 0x18625c7c3210cbd)) (q (w 0x11cc0204b918c66 0x17fc33244738052 0x1e5e5c087969727 0x2e060b2855d13ce) (w 0x14f62a1853d0895 0x15725adc53b16b5 0x19425cac47d02aa 0x1946332865d0582))))))) (q (q (q (q (q (q (w 0x1eee3dd87cb0f31 0x1f2e23e861f0ab2 0x204a5cbc1530379 0x1025ccc7ef03a6) (w 0x8e06480c50046 0x15725cdc45b0a4d 0x1845084b9d8af2 0x2e7e52d85ba9423)) (q (w 0x18fc3124ba18ab6 0x2e9626e87f49747 0x19625d3c4830989 0x232a2fdc5fb060e) (w 0x134c46a4ba989da 0x2eb603480c09757 0x210a5d7c7a30b75 0x15e42bd88db07d6))) (q (q (w 0x1dde3bb84389763 0x17b25d9c039029d 0x1adc45e4bb5806a 0x1b625dcc8d1176f) (w 0x294c4604bbb8ea2 0x23041e588be977b 0x2f0635488d8977f 0x23225e1c29d1469)) (q (w 0x3c14f4bc58d6a 0x27e40de4bc78682 0x1ea43b78b8c9793 0x2f3626988c69797) (w 0x13023a9c7710ea5 0x2efa5e7c4c5005e 0x2efe4328a53080e 0x16fa5e8c3d30759)))) (q (q (q (w 0x1ab445e4bd3839e 0x1a4c5ebc8d917ab 0x2f665dc85c50cf6 0x119a5edc09d10c9) (w 0x6fa233c4c1179e 0x24c5d24bdd93f2 0x2f0c14f4ba58032 0x2f0c5e34bdf80b6)) (q (w 0x181c2f585ed006a 0x18bc1ae82430d4a 0x2ee42e2867b0d0a 0x112c257863f0c86) (w 0x2314467888717b2 0x119c2788ba48c87 0x231444384c5179e 0x23544668bcd0c86))) (q (q (w 0x112c2738bc4974b 0x233c5d2863b178f 0x2e964688643118a 0x233c5d284af178d) (w 0x2e964688643118a 0x23445d285311789 0x1eac3ef8772974b 0x2e945e047738872)) (q (w 0x281c5e64ba591a2 0x233c273844b095e 0x2f065d28643118a 0x2f1646486b91179) (w 0x18ba5e0c8d51782 0x14c45e24bc7853e 0x118a5e0cbc1119a 0x2f362f585ed006a))))) (q (q (q (q (w 0x13125f0c45f0be5 0x28242f94bdf97be 0x147c3214a098bd6 0x233c2e28a091452) (w 0x18ba5e0cbc1174a 0x171400c849317be 0x117c50d85f297bf 0x2f1a50dc5c517be)) (q (w 0x9642f94bc78932 0xcec5e3800708c6 0x17145e686030486 0x23144438a1a978f) (w 0x142c33e8bc70c7a 0x112c27584e909ce 0x221c5e0863d0c76 0x171432188c5119e))) (q (q (w 0x5945df4643974a 0x2e9634886e29437 0x18aa5e0c9e10c55 0xec25e3c28108f6) (w 0x2f8e45f8bdf82ca 0x2d1a5f2c48508cd 0x5942ae4b478912 0x1dd63ba843897cf)) (q (w 0x19ea5f4c4890ad1 0xd743524beb8b82 0x2ef25f6c67b0d0a 0x198a5dec1dd03ea) (w 0x1e3421c4bef856e 0x1e363d3879a8873 0x18aa5f8c1810ae1 0x278c3ca4bef97de)))) (q (q (q (w 0xef45f147958822 0xeaa4f1c32f0502 0xef44f188bf177e 0x16ea4f1c32f0502) (w 0x18c24c4bbf9796 0x2f025e5c6270c4a 0x16743714bc18926 0x236a5f9c69717c7)) (q (w 0x2fd62b985790dc6 0x16fa5fbc11b1179 0x299c3714bf98a1e 0xee415c829e97f7) (w 0x2ffe288867a97fb 0x2fb429886c51799 0x112c25684850dd2 0x19ec46288cf17fe))) (q (q (w 0x1a14312806317fa 0x190c5dc8aa70b8a 0x286c5ce4bff910e 0x1e9c3f1879b0dae) (w 0x22fc3ab875d0fda 0x1d5e2bc83bd13c6 0x236a3cdc75f0dad 0x12b446586e90eae)) (q (w 0x23345ec844b0912 0x1a1c46288cf17fe 0x18c5fe847b0cf6 0x2a9c2e286850c4a) (w 0x1d5e44386431772 0x6fa3f6c5ff0cb9 0xe0420a48878106 0x278e1378a3e917f)))))) (q (q (q (q (q (w 0xd122e3c22b0b8d 0x89412c43458452 0x1a7e2ec869e84b3 0x1a8227bc43509ed) (w 0x176435146a18bb2 0x172611585c88d47 0x13ea231c43108c5 0x89c14f44fb886a)) (q (w 0xa8e11382a2853f 0x1262150c2270541 0x10d427a44998866 0x13e621a84f889eb) (w 0xd1a12dc22504b5 0x10c423243478452 0xd0e114834288cb 0x28ea1a0c2290681))) (q (q (w 0x17643524a1b8bb2 0xa9611382a48d4b 0x193a24ec4330939 0x10cc24d464f8bae) (w 0x125e21984968937 0x183a24fc433093d 0x1754309460f8baa 0x194e2eb86528c27)) (q (w 0x2912326c5d70c99 0x10c45b64a3b8452 0x29161148bfc947f 0x113a146c21f0519) (w 0x10ac24044298852 0xa3e10f828e889f 0x1a3a240c5cd0bf9 0x88419c45fd8ba2)))) (q (q (q (w 0xcde11083368673 0x138a31bc5cf0c6d 0x87412844e3885a 0x170e11185c284a3) (w 0x2bda347c221146d 0x8fc5644a37843e 0x1bce37980049593 0x1237ac6f50009)) (q (w 0x1bc400246ef8dde 0x1bc6391822e800b 0x8ba391c725045d 0x1ca411747258e4e) (w 0x8be395822e8e4f 0x1aea15ac7390569 0x1f9c38846bb8faa 0x1c263ed87088e23))) (q (q (w 0x1c4a385c7a70e15 0x1dc438647138f4e 0x1c563b887148e1b 0x1de2394c7df0f55) (w 0x1f7c397472b8fbe 0x1aee3ef86ba8e5f 0x1c8a377c7e10ddd 0x1f5c3d647238fc2)) (q (w 0x1c963eb87248e73 0x1c9a002c7c50009 0x1e7c38147278f8a 0x1dc63cf877e8e07) (w 0x1dd2379c79f0de5 0x1d8c39a47758f3e 0x1d2e3b1874a8e6b 0x6237ac7630de9))))) (q (q (q (q (w 0x8d400c4225844a 0x8ae1158018846b 0x62113c2270031 0x8cc00c42298452) (w 0x1d8e43180188467 0x623bcc8a90031 0x22c400c477f9166 0x1e9e42080188f3f)) (q (w 0x623d5c8b70031 0x2c1214019915a 0x4600882428017 0x90a00ac0150485) (w 0x10bc2e14243912a 0x10dc2e345c38b96 0x17262e985c88f5b 0x90a115c4370455))) (q (q (w 0x21bc3b142439286 0x1de64a387788ec7 0x1e7a3bfc9510efd 0x212c3d3479f929e) (w 0x1eae4aa87aa8f4f 0x2dfa00cc94b0031 0x10c456447c583a2 0xa7c11e83408fab)) (q (w 0x13da3ebc0ed077a 0x1f6e076822908c2 0x2f423efca5f0759 0x2c11447e182b6) (w 0x168c2df47e78022 0x218e2b985be9083 0x104244ac4ad0989 0x3b433e48a98792)))) (q (q (q (w 0x12cc33148ad89ee 0x22ce3228bfa9163 0x187245bc6450c21 0x1e5c0df49438752) (w 0x2bde0a983ac9593 0x1c625b6c48308cd 0x142428a47df8fbe 0x19f428586848a2b)) (q (w 0x12fc55981be8a17 0x2f4602e849c96ff 0x2baa5ecc4c70982 0x2bae32e86650582) (w 0x2ff637382c50c9d 0xf6437b4be397c6 0x300623d84c497ff 0x56c36c8a630ab9))) (q (q (w 0x2e52601c3d30b02 0x13845f54c058b02 0x301e5938b9097d7 0x2e6a604c5c10c31) (w 0x2eec2094c0b89c2 0x303e07384f6981b 0x16fa608c5c10d09 0xa82609c5a30416)) (q (w 0x281c4634c1580b6 0x2f5a60bc47b08fa 0x2b0260ccbc50a62 0x306e00880150016) (w 0xcbc60ec4e10cfd 0x30860048188983f 0x304619784e11821 0x3032611c5ff0ca1)))))))) (q (q (q (q (q (q (q (w 0x1974332863105da 0xf843744c0d8bfe 0x294e5fb8a52984b 0x1ba430182bd064d) (w 0x2fde322865d0cc6 0x1c02613c4610a4d 0x22f2380c63308fa 0x1042614c8d70d66)) (q (w 0xfac3734c2b93ba 0x30be15d8652985b 0x123c2b74c318c5e 0x28445e78ac09867) (w 0x2ff437145678ace 0x156a61ac69b17fb 0x1ba261bc1550b02 0xd9c3504c3986ce))) (q (q (w 0x6c406e81028d43 0x11342934c3b836a 0x30fe0178526987b 0x1a8637186a10dd1) (w 0x3022620c4ad0c49 0x233c60d4c438c62 0x306c301865c9837 0x2fd4374869907f2)) (q (w 0x15ec42185730c8a 0x31160f78a9897eb 0x1ba221cc43909c5 0x2bca5d8c5731762) (w 0x16a4225408d811a 0x11ec2ac4c478b4e 0x1d5c2e284e10c4a 0x1f0e37b87c29893)))) (q (q (q (w 0x2daa625c281154d 0x2b8430c4b6b8a1e 0x31360fa841095c3 0x313e22b86010bd5) (w 0x313a628c4570bd5 0xc943324c538b8a 0x315e2e28bec98ab 0x19ea62cc5c50c49)) (q (w 0x17c262dc69709ce 0x1a6433e4c5d88ae 0x18ec244862498bf 0x318e1f6801098c3) (w 0x1092632c4b10181 0x1bdc3da4c67864a 0x31a636d865c8f6b 0x1b5c528ca510b75))) (q (q (w 0x31b652b85ba98d7 0x11d44f94c6f8822 0xa7a638c75708ae 0x1a1c33e4c738572) (w 0x17cc23885ec98eb 0x31e61db86e898ef 0x1a9263dc3c91889 0x12b45e54c7d86ce)) (q (w 0x1ba25e5c5c518b2 0x11d452543bb8776 0x1a6419d867c98ff 0x15bc07584f89903) (w 0x321610685be9907 0x15b433f815114e5 0x126400784f6990f 0x10fc3008aea9913))))) (q (q (q (q (w 0x31d62e08c749917 0x112a646c6f70fa5 0x30ba647c5990b2a 0x30be312862f0966) (w 0xa3639287370519 0x1b8a648c03504b1 0x32442f54c938c8a 0xdec20a4c918bda)) (q (w 0x325e31d865c992b 0x112a64cc63b0c49 0x14ac2254c9b8c12 0x18142f54c9d8a6a) (w 0x31463028c50993f 0x32862f5846f1799 0x112a64ac76f1929 0x232651c5470a7e))) (q (q (w 0x320c2b440898112 0x190456886e8811b 0x32961e584109907 0x104a653c1710ad9) (w 0x12245d14ca98796 0x1a741f286e69747 0x32b635888c89957 0x1ba2657c2730cc9)) (q (w 0x32ce3208cb187f2 0x2eaa65ac2b7064d 0x32e64688cb78bfe 0x210a65dc3cb1531) (w 0x32ce2b9857b1966 0x1d5a65bccb71771 0x17142378ca10a3e 0x32dc5dc88c513e6)))) (q (q (q (w 0x1d5e25d8c2917ae 0x2ee265bccb717ad 0x1a12638c4ed18e2 0x1d5c4664cbd89e6) (w 0x1ea464a86cc8eaf 0x7d460d85bb0d2a 0x2304176831d0646 0x23543fa8c550cca)) (q (w 0x2f5c61484d309aa 0x2f5c29c881b1183 0xf2c3ca4c958af2 0x192418e86668f2b) (w 0x325665b8c94997f 0x2f1265bc3cb1819 0x325646688db192a 0x32e44608bf51755))) (q (q (w 0x14e440d8bb711a2 0x2f5c46788c5193a 0x233464a8bc51852 0x2eae16286e69183) (w 0x19ec46a85ff0b8d 0x2ede46286c509a6 0xd5c07483bf0681 0x6f264ac6cd0cfe)) (q (w 0x12bc2b44cb9821a 0x32fc60d4cc18966 0x135433387f50646 0x134c46a8c950d2a) (w 0x32746608b61176e 0x13b446288cf17ae 0x165c5d24bb79852 0x23345db8bc4992b)))))) (q (q (q (q (q (w 0x1d5e46088cb0eae 0x32723b9c7730b85 0x19fa460c4ed1982 0x32525dbc6950676) (w 0x2e92460cc9d1182 0x13a4542844b0c8a 0x22b6456867a992b 0x1d5a628c5c518a1)) (q (w 0x1c09647579832 0x330e24284c0997f 0x206c26281dd17b5 0x231464e8539090a) (w 0x9dc3074bdb919e 0x331e31d844a998b 0x1df2664c45b0bd5 0x11bc233405180a2))) (q (q (w 0x141c5024ccb8982 0x333e3228ca2999b 0x112a668c483140d 0xaec14f4cd3890a) (w 0x335e04984c899ab 0x336604c80931581 0x112a66dc6410dc9 0x7044324c35986a)) (q (w 0x3376647856e90cb 0x1ec08381cb10c9 0x112c31f86a090cb 0x337e4f0862e8d43) (w 0x143c6664ce18926 0x338e22984c0999b 0x3262672c48f140d 0x3ac2b34c99890a)))) (q (q (q (w 0x159e2478a050ade 0x131c673c02d04b1 0x1b5a674c27108b6 0x11042d64ceb8d12) (w 0xc0c18386f699db 0x33be08d81c0860f 0x312662886431891 0x2ee2678c34b0d1d)) (q (w 0x232c3d08a591892 0x31265e28c2918e2 0x16ec3ab8bdb118d 0x233462484dd0fea) (w 0x15625edcbc511aa 0x232a5f5cb9117d6 0x11ec64e8beb0906 0x236446788c5140e))) (q (q (w 0x1a1c3d08ad314b2 0x18cc3d187e50da6 0x231c5dc88db178a 0x206a5f5c8d30eae) (w 0x17f240dcbbd0a72 0x2f123e8c7750fa2 0x2f6c5f585bb1036 0x236446a8c29119a)) (q (w 0x112c2428c58977b 0x23146288c5b0c86 0x2f145edc5c5119e 0x312643284c697d7) (w 0x1d5c4638beb1771 0x2194605855897d7 0x1ea439084c7182e 0x219622d87a114b2))))) (q (q (q (q (w 0x302e22d8c491735 0x1c8460588651751 0x2ee4466881b0f52 0x2fac4698757118e) (w 0x219661488d9177a 0x2364432881b0b75 0x12b45a6481b919a 0x206e40d8bc490cb)) (q (w 0x27cc469c4751411 0x2ea622d88cf0b8a 0x17f240dcbd51035 0x124c2624bbd991a) (w 0x302e349867a97d7 0x5fc2b84c1789ce 0x12bc32e4c4989e6 0x32362ff8a0718e3))) (q (q (w 0x233c4628c9d1772 0x206c5e28757118e 0x112c3048aea9037 0x33ce5bd8a249773) (w 0x23625f2c43f17c9 0x2dac225481b9036 0x1ea25b5c63918fe 0x32bc3664cf593d6)) (q (w 0x281c5e884c699ef 0x11142a44bd188b6 0x11445ec4cf9887e 0xd641a04cfb887e) (w 0x31c66388aea99fb 0x149a5c7c603171d 0x131c66c84f10242 0x33fe31c866299b3)))) (q (q (q (w 0x2d8a40dcbd51035 0x141c4564b63895a 0x1a4446885c50cf6 0x28a64648a290d6a) (w 0x116c6648ce90be5 0x232c2b9856697ab 0x231c466881b0af2 0x2f5446845678eae)) (q (w 0x23142b385c90d5e 0x236c46b8757118e 0x33a622f84c88acf 0x159e46b85671959) (w 0x2b0422e89ef16a9 0x13b455d856d02e2 0x231c2c488430ae6 0x15e446585670eae))) (q (q (w 0x2f14466881b11b6 0x210e2798ca68acf 0x13ea46bc45f0be1 0x38c5cd48db8a0e) (w 0x124c14f4ac181d6 0x32cc5d886250c4e 0x234c2f54bb18c72 0x327e2298c9e91a7)) (q (w 0x2ea2656c26b04b1 0x17145d88a2917b6 0x232c40d8757118e 0x2ea62b38c29119a) (w 0x23645d285350c85 0x23442b98a290d52 0x206c2b38c291752 0x12bc5d285508c87))))))) (q (q (q (q (q (q (w 0x281c66c843f088a 0x116c26e87f517a2 0x15cc4668757118e 0x159c61486431036) (w 0x2fd45e847f591aa 0x1d5c4638bc50fea 0x159c614881b119a 0x13023fac6431196)) (q (w 0x14d4225851f095e 0x316c3488ba50cf6 0x1ad435488c911b2 0x171c2b988cf118a) (w 0x231c46287f511a2 0x206c2b38c290eae 0x23045eb45c78c86 0x159c61488cf118a))) (q (q (w 0x131a2b3cbc50b8e 0x59c0e6445588aa 0x190e52e83ae8b8f 0x1a822b3cc190acd) (w 0x31fc5ec46a194ce 0x2e023abc43f08de 0x150453347f5821a 0x1b9a462c5bf1037)) (q (w 0x12cc32e48cb8d32 0x1fb466548cd8896 0x1a8a468c4b3119f 0x9dc30946a38a22) (w 0x12c403b48d588ea 0x2ea60ad855a9453 0x1fda504c5c51411 0x15e465d4bb189ba)))) (q (q (q (w 0x28bc22d89c0978b 0x2f6e26988e497af 0x23d25fac1671115 0x135c3fb4c2989ae) (w 0x23d2659c8e518ff 0x134c4754cbb89ba 0x16245df4cd991ea 0x340626988f4977f)) (q (w 0x2a62681c67f11ed 0x1fda682c3db0b12 0x2745d84d0789aa 0x342e1c788f89a13) (w 0x2392684cd0917b5 0xf242094d0d89ae 0x34462e2862e9a1f 0x2392689c3db11f5))) (q (q (w 0xf4c36c4d15898e 0x34665ed88f49a2f 0x340a5fac16917e9 0x23d2681c6870d12) (w 0xe3c6374d1b9762 0x5740b086f49a3b 0x34861eb84109a3f 0xf5c20883530dad)) (q (w 0xbbc17a86f09a47 0xf2c5248ca89a4b 0x57c0b186f29a4f 0x168c2cf844a9a53) (w 0x34b62bd8c7a9a57 0x34be1e283870821 0x8ba59dc5a71675 0x222a698c2ef05ea))))) (q (q (q (q (w 0x34ce47780150022 0x168c2d08d131089 0x34d616e85f09a27 0x34de45e809f1761) (w 0xb7e01682df1959 0x34ca69cc57b1741 0x141c33d4d338016 0x34f62e28d3b8a22)) (q (w 0x13da69fc0a30991 0x16fc4754d418a0e 0x351620488669a87 0x2d7e36c8b5f0825) (w 0x351e2b780eb0ad1 0x2d6a6a4c3f70dcd 0x94c2f64c97992e 0x353605484c69a97))) (q (q (w 0x1562607c507181d 0x153a6a7c5bb14b6 0x34ca2a6c54d0882 0x2844445454f91de) (w 0x3546609853c9a67 0x11ca6a9c16f035d 0x355606080c504ea 0x355e1f883ed0a9d)) (q (w 0x6d26a9c0f91aa5 0x8a06ec1b101ba 0x11e6064827d08f2 0x356615e82c10dd1) (w 0x222a6adc27104b5 0x30c26aec0990126 0x112a618cc590b8a 0x34f46508d5f88ea)))) (q (q (q (w 0x28d465e4d618b8a 0x19f265ec8e31116 0x2b5a6b1c33b0d2a 0x38c6994d6582b6) (w 0xe4c1cc854e9a67 0x35a60aa81be9acf 0x29ac6b5c4530895 0x35be259862a9adb)) (q (w 0xe0438f85391059 0x2ae05584c48e3f 0xf4c56b875f167d 0x285e22e8a169ae3) (w 0x21da6b9ca850ad9 0x104a58ec7f3163a 0x4ac4514d759492 0x35e607282289aef))) (q (q (w 0x1a1433d835d0681 0x35f623784649af7 0x135c4024d7f8a4e 0x360e27686849b03) (w 0x13b433d835d0d09 0x361e1558af49b0b 0x13b46c283410d09 0x2d665b08b589b13)) (q (w 0x17ac2f9827104b1 0x36360fa882a9b17 0x363e1e481eb0825 0x2d5238fc71f11d5) (w 0x5ec5814d918a0e 0x364e5b98b589607 0xeaa6cac4571b15 0x335431247598eb2)))))) (q (q (q (q (q (w 0x1ee430e4cd58c5e 0x366620189229b2f 0x20626cdc4750be1 0x17ca6cec8290252) (w 0x116c6c54d9f88b6 0x93c1248af49b43 0x1b9425985ac8493 0x2b344da424f8dce)) (q (w 0x175466489a89b47 0xbf445f4da58ba6 0x369e28f84c6917f 0x187a6d4ca03059d) (w 0x116c2f84dab88f6 0x149c0178d7c9b5b 0xb401785f29afb 0x149c22b8b58805f))) (q (q (w 0x166c2b74b599536 0x17fc2f64daf82da 0x9b428886cc9b63 0xeaa6d9c5ed1922) (w 0x14f2198c331079e 0x114c6cd4db59082 0x36e62298a669b6f 0x331e3318acf198d)) (q (w 0x22b26ddc6090cb9 0x1b9c2eb8561193a 0xef41d986270c5e 0x1a4433d84350cfa) (w 0x9046af86cc8ac3 0x15846afc3411476 0x19f433d80ed086a 0xee41a045618d22)))) (q (q (q (w 0x1b9425683590c5a 0x1582316c63f0dc6 0x19ec076862d1a76 0x194a2b0c6910cfa) (w 0xe8411b82730cca 0x328c22584750d9a 0x358c1ff86270bae 0x10d42b08d5f077a)) (q (w 0x34ec33e867b01da 0x189c257862e8c5b 0x273c0418b829abf 0x202c488887f1256) (w 0x1ae44004dbd92d2 0xc246934dbf89ae 0x36fe6df87ff12de 0x370648184d70ff1))) (q (q (w 0x370453e8dbf1965 0x5446dec1cf1b7a 0x152c2b780c30b7e 0x17cc23087db08e6) (w 0x2f3c01782570812 0x10d41978227053e 0xd0411e82390502 0x118a6dfc0ed077a)) (q (w 0xa6c6708d8b0a3e 0x36f40a74dc1800e 0x28ec140832f1b7e 0x2f3c230803306b6) (w 0xbc16c80290186 0x17cc3ed856f02a2 0x102421a822704ae 0xef41a0823d053e))))) (q (q (q (q (w 0x370414f840101da 0x12bc25b863b0c1e 0x8f411c843f0966 0x3b46af83bd0682) (w 0x198c2f9860e8fb7 0xa7c28f82d905c6 0x1894244848d115a 0x8e411e86cd0fb6)) (q (w 0x357c1de83411476 0x3b42b0862d087e 0x18b669d867d0cf6 0x248c3edc4d31239) (w 0x21404787f29b7b 0x21c404087fe9b7f 0x134c4954dbf9b7e 0x370e03980c89b83))) (q (q (w 0x1fea6e2cdbd1255 0x371e491886b03c2 0x21c46e4c4d310ed 0x373626989629b97) (w 0x26f26e7ccd911c9 0x16ea6e8c99b09a6 0x43455f4dd38b12 0x375e31e86269bab)) (q (w 0x376647486b912e1 0x26f26e5cdcb10fd 0x21ea6edc97d0d6a 0x21c26eec8670d6e) (w 0x134c4ad4ddf89a6 0x44005877e9bc3 0x2c446477f9362 0x23d26f1c90b0022)))) (q (q (q (w 0x1e7a6f2c4d70cc6 0x13543fc4de789a6 0x378a6f5c9031bd3 0x134c4814de3802a) (w 0x158c28484fa9bdb 0x2c00887629bdf 0x37c643c801510f2 0x286a6f9c4dd1245)) (q (w 0x247250dc67d0a16 0x37d63fd892309aa 0x17ca6f9cdf30ff5 0x17142f64df78b8a) (w 0x37ee28484f69bf3 0x25aa5d5cbab0dc5 0x19043134dfd89aa 0x2c5e26a8b169bff))) (q (q (w 0x38062bc857b10c1 0x2574701c4d3131d 0x24242bd88469c0b 0x1bdc3d885c29c0f) (w 0x35fe2788d7e9c13 0x202a3edc7db1255 0x2d8424d4e0b89a6 0x1b1c3334e0d8ae2)) (q (w 0x384626a88029c1f 0x209a709c66511e9 0x13544074e1589a6 0x16244ca4e1792da) (w 0x2572700ce0110a2 0x1a443724e1989aa 0x3876259864e9c37 0x307270fc5f50bd9))))))))) (q (q (q (q (q (q (q (q (w 0x36044cf4c1d8d0e 0x2002710c95f1b03 0x382c3ff4e2389aa 0x382e7108b17962e) (w 0x387a3e4ce010f91 0x18cc43e4e018b82 0x1b9470e86e69c3f 0x389615d8df09c3b)) (q (w 0x197a713c1750add 0x2643b14e2984e6 0x30e458d4e2b8126 0x17fc32f4c398c72) (w 0x38be03081829c5b 0x38c634e83e50dc9 0x16dc2a9850f0b59 0x299c43b418d831a))) (q (q (w 0x311c43a883f031a 0x21bc3328609150a 0x38c465584b310f2 0x7d467a85ba831b) (w 0xdec1ca881510d6 0x21e443786cd1946 0x21da67ac5730d3a 0xbb432d8cf51036)) (q (w 0x32ac71884b3031a 0x32ba0c6c87910de 0x13543f9481b8c16 0x206c63486cc995f) (w 0x182c67b481b8c16 0x33de188866498d3 0x38ce44086b310cd 0x31a66f88c690d22)))) (q (q (q (w 0x22cc5ad418d831a 0x21ca459c87910de 0x1b8c3228c9d0d6a 0x21ec362886f10f2) (w 0x2be46964e358bfe 0x191437283ef10d6 0x143c43a883f0896 0x21dc71a8a85188e)) (q (w 0x18243628df11166 0x21a443c886f0c16 0xbb467a418d831a 0x19145ad88770cca) (w 0x22ce32e886f10f2 0x634459881b1be1 0x1b9c1af86cc9037 0x63440d8c690d3a))) (q (q (w 0x206e23e8874831b 0x21ea459c47d0ab9 0x5dc2b64af98bfe 0x33d664e8d4098d3) (w 0x1d24128822d066d 0x7c06c86f30e66 0xb3c16883ab075e 0x103c3b289f713fa)) (q (w 0x11c1d74e35850e 0x38de4fb89fd05a2 0xa1c2078e350eca 0x38de1438e369c6b) (w 0x21d271cc2870c35 0x11bc4f94e3b8af2 0x3c66a4e3d88ea 0x2f0c6f882530682))))) (q (q (q (q (w 0x21bc33d86850d2a 0x1ae44334e3f8b8a 0x390e22d8a7e9c83 0x6ca722c6070bd9) (w 0x184c6484e478786 0x13da724c2370522 0x1d8a725c4630012 0x392a726c46109e2)) (q (w 0x1d8a727c44b0912 0x322664484f3092a 0x1fcc26b866510fd 0x181c7124e518186) (w 0x393c5e68d5f18b2 0x21bc726846f0896 0x1a4c72185c510f2 0x38fa5e6ca930d2a))) (q (q (w 0x37c430385ed006a 0x2a4c2e28c590576 0x94c5e1829e9c4b 0x37c430385ed006a) (w 0x38fe54985c510de 0x21c423185311b91 0x372400483409b93 0x1fb443f8e3f052a)) (q (w 0x112c6af8e25095e 0x1a4c721887910de 0x17143428a930d2a 0x372422b8a7e9b93) (w 0x3b41a04bcd979a 0x17145e6862c9b93 0x17142b04bcd9526 0x2f0c6af8b5c9c4b)))) (q (q (q (w 0x21bc34986950682 0x3c00385c510f2 0x17143168a93179a 0x9bc7284e3f9526) (w 0xaec02a8df104d6 0x115c6444e4d90e2 0x21bc3178d5f0896 0x2f340038e4310f2)) (q (w 0x171471f850b0d0a 0x2c547218e4c9913 0x181c2f6806318b2 0x2f3464482971be2) (w 0x2a4c71f867d0d2a 0x18042254bcd8b8a 0xa6c6c54c898c76 0x38fe5e685c5000e))) (q (q (w 0xa7c07682570ec5 0x1a546b1867b0cfa 0x17142f9823d1526 0x362a71fce3f179a) (w 0x1d143ce4e438012 0x142c36286a49c9b 0x1b3c14a8dc90cfa 0x17cc1388e3f1be2)) (q (w 0x393e5e689f30b8a 0x2a4a721ce430681 0x1a1472788850d22 0xa4414a8e430cfa) (w 0x17cc1388e3f1be2 0x38fe5e689f30b8a 0x181422586930c59 0x38fc6af8bcd13e6)))))) (q (q (q (q (q (w 0x2a4c43788790b8a 0x2f36030818a90f3 0xd7433b80ed0689 0x1634245856a868b) (w 0x390e269887e9c7f 0x1e36270878d1751 0x393e1f883ed1be1 0x1ba402984b700ed)) (q (w 0x2be2728c1af036a 0x2be64338a930d6e 0x394e1cd83951be1 0x21ec72ac8791101) (w 0x396630586649caf 0x384a65cc1d11971 0x7dc43b4e1389a6 0x27d2519ca330fe6))) (q (q (w 0x29e40d74e5b80e6 0x1314237803310ca 0x100c26988e5098e 0x23d40a7853d11d6) (w 0xc9405b80bd1cb6 0x396e03988ef11c6 0x53c060802b14f1 0x131253cc54908ee)) (q (w 0x285c2568d3315fa 0x34ce47188ef13ea 0x143c6998db514f1 0x6ac0da88ef11c6) (w 0x29e620184251cb6 0x62c26280e315f9 0x28446518599095a 0x6d447788e314f2)))) (q (q (q (w 0x100c2128e5b0356 0x3f453ccbdb07fe 0xc6418f88f50a9e 0x106420e8421064a) (w 0x12c425b88ce95fb 0x6d443288d0919f 0x135447a88e5119e 0x328c29c854709ba)) (q (w 0x151447588e311de 0xc8418d854e919f 0x233c07e8cbb11a3 0x10642108afd0fee) (w 0x2e5a467c54511d6 0x2e843d4851b0e42 0x2bf60a9857b0b76 0x12c42624d3383ae))) (q (q (w 0x23c5bb80c111ca 0x1ba272ec8bd00f6 0x23cc47d8e5f8c7e 0x16ec14385730b12) (w 0x1c5c3a087a105a2 0x75c0a981bf0e3a 0x23c5d388e49cc3 0x34cc4748e6100f6)) (q (w 0x239c47588cf108a 0x238c29c85451946 0x22f420c82ed11de 0x237420188670802) (w 0x11cc26348cf87fe 0x2ddc72e88e5063e 0x22f4210807b011e 0x11ce20188670802))))) (q (q (q (q (w 0x23ac2df88651add 0xa0414388f31cc2 0x6fc38e874105a2 0x23bc471815303a2) (w 0x22f420c842105da 0x237420188670802 0x11cc21f881d07fe 0x33cc4744ba7919e)) (q (w 0x23bc4718573191e 0x18ec5e78d1899e7 0x351c31581750456 0x34ce6af84890ade) (w 0x16ec699857911d1 0xa1c4798e5f11f6 0x1d043d082d10502 0x6c2699c71d0e2e))) (q (q (w 0x544474856f0962 0x33cc69981bf144a 0x211442088eb03ba 0xbb421f8473174e) (w 0x100445e84190842 0xffc46e840310ce 0x23da239c8cf103a 0x194c3078ba7954e)) (q (w 0xafc03b83250d62 0x6bc0da827700a6 0x144459d85130d9a 0x106420e84210896) (w 0x23bc4718c9d11ce 0x22f414388f30502 0xafe1ff88dd0802 0x17c459dc6b511e1)))) (q (q (q (w 0xb4415f847508de 0x2b1c38e82450e82 0x100445e82ed0382 0x77464e88e7021e) (w 0x238c2398b5b11d6 0x219c467881d11de 0x2b5411442bf8806 0x6bc1b5860f01d2)) (q (w 0x112c28885130d9a 0x153c2378d5500ae 0xc6418f84c7098a 0x23c5bb88e5064a) (w 0x23bc47182bf00f6 0x22f420c841d0842 0x233c20188670802 0x23c68a42bf88e6))) (q (q (w 0x219c20088bd00f6 0x1e842dd4cf38806 0x33cc5bd81c09a2b 0x15cc287844b08de) (w 0x100c43388ef11c6 0x34ce59d88e699e7 0x1b9c6b7cdd311f5 0x14445ae4e5d8d8a)) (q (w 0x34cc72e86cd0be2 0x100445e8ac7048a 0x2e5c38b87a119e6 0x23ac0ee83ff11ba) (w 0x3274473810f16b6 0x100c43388e311de 0x355402b80789a67 0x239418c84c7098a))))))) (q (q (q (q (q (q (w 0x34cc03d808f16ee 0x77467982bf108a 0x2d6c47388eb021e 0x23bc4718473193a) (w 0x106420e842105da 0x100c4338401117a 0x18aa03cc8cf103a 0xc6468d42bf8502)) (q (w 0x2ec2239c8d10a9e 0x234447a8473063e 0xc6418f854e88e7 0x34ce2c885be919f) (w 0x28940a988e9108a 0x18c45d34e5d837e 0xf4c36c8ceb1382 0x163c2c888fb108a))) (q (q (w 0x27025d3c57311f2 0x157447b847b1a22 0x2e9c47481650d4e 0x23cc2df88f90ae6) (w 0x1d041688281050e 0x1c6438e8aad0fca 0xbb423988eb1cba 0x22f41ff88dd0842)) (q (w 0x100c4338b7700f2 0x14f2239c8cf0802 0x238c6da4ba78b46 0x23ac40e884511de) (w 0x11cc0f081d903a6 0x1fdc20188670842 0x2f5c55c4473919e 0x143c03c88ef0a5e)))) (q (q (q (w 0x35c447a4ab98842 0x1e455c8a2e9ae3 0x397e5a98a2e9573 0x398647788e30b1a) (w 0x1b5c19784e11a05 0x2ab43f287e10ab6 0x74472e871914be 0x210447d884507a6)) (q (w 0x239c2978b5314ce 0x23e447788e31456 0x398447481650ae6 0x3976548881c9a07) (w 0x2ae4472808f1a06 0xffc46e8401117a 0x1084201886700f2 0x340e04788e49573))) (q (q (w 0x1ec04784c511c9 0x100c4338401117a 0x23d419287f69cc3 0xdaa731c4d309aa) (w 0x1b5c078832f0d0e 0x297c3f28193075a 0x2f72078c3d30e22 0x238c43285bb1cc2)) (q (w 0x15cc201886711de 0x16ea5eecab911d6 0x2ae44758e618ae6 0x239423784c69ccb) (w 0x1c840df807b011e 0x22f45ee8e650f52 0x2f7620188670802 0x13b467981071b25))))) (q (q (q (q (w 0x16643538a2f11ee 0x5940a988e9108a 0x23bc4718bdd02a2 0x219c47c83ff11ba) (w 0x1e455c88eb0806 0x3f453c88f497bb 0x1fdc40e8845064a 0x2f740f081dd03ae)) (q (w 0x106420e8ab911d6 0x1084201886708e6 0x10045e780aa94f3 0x2d445e640ab8806) (w 0x28a40da80dd0202 0x13544728a110156 0xffc47788e30fee 0x16fc475823d0806))) (q (q (w 0x144c07e85508157 0x2e2c69e89c08203 0x8a40c58347142e 0x1444283836b01d2) (w 0x14c039854d0aa2 0x6bc0da80ab1cb6 0x106420e88e30202 0x16fc201847307fe)) (q (w 0x2ae03c842114f2 0x3c62c480f1175d 0x10741b486e711f6 0x23740a984730832) (w 0x100c43381d707fe 0x108453c85bf11d6 0x75c0a980f08203 0x1a6435388f681e3)))) (q (q (q (w 0x3c607888fb0dce 0x106420e80ab108a 0x11cc47c83ff11ba 0x16fc475840310ce) (w 0x2ae03c842114f2 0x237420c841d01e1 0x219c23988f907fe 0x29e42df88eb0806)) (q (w 0x131a078c0790842 0x23d45ed841d97ae 0x14c03b8325016e 0x3c442281af036a) (w 0x23ac239823d0832 0x1e42108a790b7e 0x322a03bc0ab087e 0x2f5c47b860113e6))) (q (q (w 0x357419586a71382 0x100473188e5083a 0x3e4055823d0472 0x23e420c83690dce) (w 0x11cc080884500f2 0x29e42df88eb00ee 0x14bc2c540778842 0x47c091888a80f3)) (q (w 0x3c610085be8157 0x40621f84450a95 0x303a195c4370b91 0x3ac6f743698a42) (w 0x11ce2008a52883b 0x21922a6ca331b8d 0x10d45b145c98866 0x28a604e8e2a90cb)))))) (q (q (q (q (q (w 0x1f9a519c3e31aa5 0x103438f47e7802a 0x294e21a8cf48e3f 0x27d253cc5d71911) (w 0x29c45c54ab9801a 0x2d8e5628bec96a3 0x1f4221cc42d0871 0x10d464a47d18ba2)) (q (w 0x2f362188d6c9717 0x328a5eec1ef1a09 0x10fc5b64bed8482 0x92610e824896db) (w 0x1262607ca9b1b25 0x3226312862700c6 0x34723f3c2430fcd 0x242c6f14c9583ea))) (q (q (w 0x142c352867c99e7 0x30fe0158c3e99eb 0x118a682c3170cc9 0x118e4f985c5176a) (w 0x356a5dac0071841 0x16ea01ac0350bd2 0x13544084c218f4a 0x11f46014d1d92de)) (q (w 0x356e2eb8c889aa7 0x35b62ea85d70cbd 0x13126c9c6330c35 0x7a44244dc780c6) (w 0x17b463b86129bc7 0x38ae26b880e9bdf 0x266a72dc4d512d9 0x8244ff4e6389a6)))) (q (q (q (w 0x1894031829e9ccb 0xadc14f4e678c4e 0x39a65538c5900c6 0x1b323dac7b50901) (w 0x357c3294e6b86ce 0xfec3734e6d8c4e 0x4400a87aa9cdf 0x157a738c9b50016)) (q (w 0x11f430f4e7388fa 0x197425b8aea9ceb 0x39e62478bce9cef 0x4b273dc6470cc5) (w 0x298c36b4e7d81c6 0x1eec30f4e7f986e 0x3a0e2d18b529d03 0x2c00880150455))) (q (q (w 0x541124e858ba6 0x217c2c089929d0f 0x2d165a28cca9d13 0x33a216dc2db0989) (w 0xa644794ccb814e 0x19ea674c6310c66 0x42c37a4e8b89da 0x3a3e0bb856e9d1b)) (q (w 0x1dda5f8c49517e1 0x2d32267c4cf060e 0x3a462938a9b08de 0x1b5a749c6490cc5) (w 0x199260ec55b183a 0x3a5e1908e958c06 0x123c5b7843108cd 0x220443c887c88cf))))) (q (q (q (q (w 0x181c35186cc9103 0xe6c36646a38736 0x3a641ca8e849d33 0x36cc5ae4e998d9a) (w 0x18c5a14b5d8bfe 0x5440c4db380be 0x20c400588310022 0x4400580189d37)) (q (w 0x103a00cc9ab002a 0x89a501c2d11406 0x226274ec0150016 0x258c00a80110016) (w 0x3a861908e589d3f 0x112a751ce7b0485 0x1a6c7518ea5956e 0x1adc445469b8d3a))) (q (q (w 0x4c00b8ea38ef2 0x143c2258ea7801a 0x1a6c37286e70c8a 0x368c33286090bfe) (w 0x1b3234dcea10d7a 0x2142754c6e50cb6 0x6fc5128eab82a6 0xa1c6cb8a309d5b)) (q (w 0x3aa6754869a9b2f 0x1da757c5ff1921 0x1a7400a877f0d66 0x3a8475485d90d22) (w 0x306a34dc69b0636 0x1acc3bf4c1b8802 0x5474287e7154a 0xfcc35e8da30eff)))) (q (q (q (w 0xfcc2a7869b07de 0x19726d1c69b07de 0x199a750c5d50bae 0x1a6c30586cd0dba) (w 0x1b3234dcda30642 0x11f44c24da38d22 0x5947554ea992be 0x3ac623e8b809d57)) (q (w 0x175c323877f0a9d 0x1dfe34d839b072a 0xe6c2a786b70ef1 0x153a759c69b072a) (w 0x1a6c1ca839b0d6e 0xe54759800b1352 0x26a2759c69b0736 0x153c75980110d6e))) (q (q (w 0x3ace34d83950736 0x542ea84230cbd 0xe541cd877f1d66 0x542ec86e50d36) (w 0xe6c1ca877f1d66 0x3a141658eaf0d36 0x306c34d83950736 0x108e34d839b072a)) (q (w 0x20a24dfc6b7137d 0x1b9260dc11b021a 0xfcc18d869b1c1e 0xec2211c77f0846) (w 0xa1c479469b8e9e 0x2c451474f91ba 0x1fba3bfc011002a 0x20fa707c1ed03d2)))))))) (q (q (q (q (q (q (q (w 0x239a759c15b02ca 0x43e60d881d021e 0x3ad60ec81dd1009 0x3ade1688a211449) (w 0xb423bfc9990efd 0x2c3bc4a95952a 0x3ae64d48011002a 0x303a75dc0811d6d)) (q (w 0x11d42e44ebd89da 0x3afe276856d1686 0x37fa760c1531971 0xbf42094dff852a) (w 0xe040ed84109d87 0x3b1e25b86529d8b 0x98e2ef82630901 0x2b1a764c08f12bd))) (q (q (w 0x144434f4ecb811e 0x1fb431d8ca28d3f 0xbec0408abe9d9b 0x17f43a587d29d9f) (w 0x1b9a3a5c34f066e 0x260c4b8884f0b36 0x1acc35c897e8fa7 0x2cf44eb892a9da3)) (q (w 0x23cc12689ba93af 0x28e259ec2d31462 0x9cc1944bbb9776 0x3b563198e389da7) (w 0x213c2d189390a79 0xd0276bc53312ee 0xee45228ed9801e 0x1a1453386990dd2)))) (q (q (q (w 0x2d8a1dcc5d916c6 0x3b6e21b8435087a 0x39fe1ed85811cfd 0x1c1a76ec6430ab9) (w 0xb0406247078e2e 0x3144004edf858e 0x6fa058c1cf0162 0x3aea770c1650102)) (q (w 0x2044394ee3850e 0x3b9e3b78c4c9dcb 0x2ffa774c5830ee9 0xd4c3e84bff87ae) (w 0x1b5420885870b06 0x1dda3e8c633167e 0x3ba2775c5870b06 0x1d641674ee98b0e))) (q (q (w 0x3bb63d785c28eb3 0x1a26344868d1c11 0x1ec2346c25717c1 0x7c1284be1860e) (w 0x1dca704c2cf05a2 0x161c2c1866b09b6 0x1d9c3f28b3f0daa 0x1df2335c6330826)) (q (w 0x15e42c3858309a6 0x1d9c3f28b3f09b6 0x5bc52a47738826 0x2c603d80b08efb) (w 0x30ca777c0690355 0x1cbc7044c3382ee 0x17144bc4e098de2 0x2c92778c6b71da2))))) (q (q (q (q (w 0x26456a4ef389e6 0x3bde54084149deb 0x213a625c6311895 0x15e42c489711086) (w 0x123c6a34ef98ae6 0x5d45e78a549df7 0xc5c7114efd8ade 0x3bfe1358c909c47)) (q (w 0x3c0663586c118dd 0x1b320b0c1610dd5 0x3bc433e4f038bfe 0x3912782c97b11ce) (w 0x3c1e2e28e4584a6 0x3c1c784c6b712f1 0x3c145178695113a 0x3b444bd829111ce))) (q (q (w 0x2ad4332429191ce 0x3c2e2ed8f0592fa 0x141c2a583971139 0x3c0c188830d1916) (w 0x1f42786c97d1e16 0x2b4c3b787e309b6 0x1f46319861b0f7e 0x24dc2db81e31e1a)) (q (w 0x3c3630a82810d9e 0x16fa787c2d91e15 0x15cc4278f11840e 0xebc59f882902a6) (w 0x1dbc37f87e31d8a 0x18cc30d87bf15a6 0x1ab478689731e1e 0x19fc2e087ad145e)))) (q (q (q (w 0x247c1e588e70cfa 0xa4430a828110e6 0x2272786c669120a 0x25f47858311061a) (w 0x170c5f08a389e1f 0xeac198861b06da 0x1f8c3b786ff15a6 0x3c3c31986d50fd6)) (q (w 0x28bc35b869512f2 0x226c4ba8f0d0d0e 0xa0448f83cb11ce 0x3b4433489050522) (w 0x5945ce429191ce 0x2f8623d848f12e2 0x25c42b98ef91df9 0x73c4314efd8af2))) (q (q (w 0x3c36242862a90c7 0x38f42254f0f8c76 0x25e46af850b1e27 0x24e44bb86b71de2) (w 0x239a78ac97b11ce 0x3c5678a8f179da2 0x131278cc6310fd9 0x227278dc4af05c2)) (q (w 0x1fb433286490622 0x3c7e18488009e3b 0x3c864008d51109d 0x2baa791cf0911cd) (w 0x1b3c77e87ed095e 0x30342c4884f0bfe 0x15e40284efd83c6 0x1f4426d85870b06)))))) (q (q (q (q (q (w 0x3bf44be8b3f1722 0x18544ba89370976 0x1992028c1e30cd2 0x25f22c3c5ff1c46) (w 0x19f22c3c58709a6 0x25f42e086331602 0x161c4ad8efd00a2 0x1d943b38ad30fca)) (q (w 0x78c2088a2f0d5a 0x1f4630a88e712e6 0x2f3c2b78a1114a9 0x2e4459f847b0ae6) (w 0x1d943b38ad30fca 0x3c962a288289c47 0x17042798e231d8a 0x1972711c67d0cfe))) (q (q (w 0x14ec22586651e36 0x279a78dcc8b0bfe 0x156c1ba857317a6 0x1c5c4fe8a59075a) (w 0x218c59f4f2782ca 0x3c9c3b287e30822 0x13844b888638796 0x388e1e5867f1c46)) (q (w 0x1dbc7628a911051 0x3c9e34386d50fd6 0x3c6c4be86331c46 0x1b3c473893912ee) (w 0x388e51786150796 0x1c5c0e08545021d 0x20043b281df0106 0x199417683171472)))) (q (q (q (w 0x43c0de4f1b8bfe 0x15cc2b781510a8a 0x1f945c88b3f08f6 0x1d943b3871715a6) (w 0x3b5c4144f298822 0x73c0ed81d50b7e 0x239c43189711e52 0x17042708a2f0796)) (q (w 0x18cc793867d0cfe 0x388c4ad8f1b12fa 0xf2c47387d1145e 0x17fc78e47d190e6) (w 0x25dc78186951946 0x3c7c52748639272 0x256c263807b013e 0x19f436685e709a6))) (q (q (w 0x113c5c84e2383c6 0x1e0426984d90b86 0x6f418380470f62 0x2b4c20989e70382) (w 0x1fac3f1876f0e42 0x18cc71186870daa 0x78c1b8886312fa 0xf2c44d897512e6)) (q (w 0xdf41bd85db0cd2 0x20a42a283811052 0x3c8c3e88a810702 0x3c54439891f11ce) (w 0x241447382911da2 0x75479089728523 0x24e44bb81e303be 0x13da183c1db1052))))) (q (q (q (q (w 0x157226cc6850a16 0xa423c0c6d90c2e 0x15e45bd42918812 0x1f945568c1c8fa3) (w 0x307619983b090c7 0x54c42785911909 0x298653081c29c47 0x388c4b84ed7875e)) (q (w 0x10041484e2382ca 0x2cdc0cb8a048523 0x2816247862f0cf2 0x2bd259bc6010cc9) (w 0x44c1bf837d0602 0x1d940de84110826 0x27f403f807d0dfa 0xf2c1d68b830eba))) (q (q (w 0x1adc2c389789e2b 0x144335897c8b0f 0x256c502897b1dfa 0x28bc35b89790b0e) (w 0x25d449b89730d5a 0x1f943b28ad311ce 0x73c17684130ece 0x8f4781832c80a3)) (q (w 0x28ec1a289790472 0x15b451786b70682 0x1442c8820b1086 0x54c1408971109e) (w 0xeb41d5815102ca 0xbb4209876513fa 0xf2c148832f11ce 0x73c4828873123e)))) (q (q (q (w 0xcb608b86ea80a3 0x15b451d83451e05 0x241465b85731df2 0x1adc4bc8ae9068b) (w 0x5440b28971145e 0x80c4b988011e2a 0x226c4ba8937040e 0x2414148832f11ce)) (q (w 0xa041754a05839e 0xde41d5807b048a 0x1c5c3a689fd0382 0x43c1c08ec50eca) (w 0xf2c77cc8e71052 0x374c2a289729dfb 0x1e943b284111502 0x54c1d6875d13fa))) (q (q (w 0x14477e8a05109e 0xf2c148832f039e 0x1464828873123e 0x123c4bd866b1721) (w 0xb844be84c508f6 0x161c4bc895b068a 0x25d449b8a2f0d6e 0x25c40a88ad311ce)) (q (w 0x1d944fe83ad02ca 0xcbc1e582ed0826 0x25ca1a2c9050522 0x25c442783451a66) (w 0x27f41d6816502a6 0xcbc17684130eca 0xd1648283cb0522 0x279c3b283710821))))))) (q (q (q (q (q (q (w 0xeb43e889fd0b0f 0xd02335c3cb02ca 0x210c0d881ad06ca 0x151c6518c8f00e6) (w 0x24e44bb84dd1002 0x21cc3358971145e 0x24144738291065e 0x328c03980be940b)) (q (w 0x295440080970072 0x54407481751e2a 0x226c4bb8975126e 0xcbc47389051272) (w 0x3c2a78ac8730522 0x19ac4b88f15140a 0x239c51786b712f2 0x1441a28291065e))) (q (q (w 0x19ae48f8873120a 0x1d744fe86fd0b0d 0x21cc4b88165075a 0x28163d28dd28b0f) (w 0x3c2e0a983ad0eba 0xa44197866b109e 0x2414439891f0796 0x3c562a28a808cd7)) (q (w 0xeb44fe87650822 0x25cc699884f02a6 0xcbc47385870cd6 0x21cc48f83cb0522) (w 0x247c1838051120a 0xd1477e466b90e6 0x144335882903b6 0x247c148832f120a)))) (q (q (q (w 0x1464738ed110e6 0x142148c2ed0825 0x30843ae40518812 0xf4c7854345875a) (w 0x14620080508cd7 0x3bf61fb83f91139 0x260c77e831115d1 0x260635689809e17)) (q (w 0x28ba78dcba5145d 0x3c7e3738f1d8d22 0x2e52790ce1b145d 0x1b843314f278f2e) (w 0xc3c78588009e53 0x3c2e4b989831dfa 0x1b9c4c0c6911301 0x279c4b8859b1e16))) (q (q (w 0x260c20a87650e2e 0x31a785c2ed0702 0x3cae4008203007e 0x25ea788c5a51e21) (w 0x170423d86210c32 0x15bc4b84f2d8c62 0xeb2797c15102ca 0x6f4798c9fd06ea)) (q (w 0x1c5c5698f2d1e5e 0x1b8c1e184110eca 0x247c4738f1d0cfa 0x18fc3d64f3390e6) (w 0x2e943038ca31e6b 0xdec5408aa51b46 0x3bf449c89771e66 0x3cde2708ba09e67))))) (q (q (q (q (w 0x25c433f897302ca 0x15cc2cd86df0b4a 0x279a799c8731e66 0x3ce63ce872106ea) (w 0x156c2708f1d0cfd 0x59447385871e72 0x161e48f887312e2 0x3c8279bcf370cfd)) (q (w 0x25cc0b28f370db6 0x15cc2cd85a512e2 0x21cc4828f331e3e 0x227236dc0511306) (w 0x28ba790cefd1196 0x3c8413b82731b46 0x260c78585a51ab2 0x1b8a785c8e710e6))) (q (q (w 0x3cbc4c0867d1e5a 0x1d9438b8ad3037a 0x3b141e18f1e9303 0x239c414810f1302) (w 0x3c8617484c69303 0x14443989811305 0x2dec4f34981920a 0x16944b889731e5b)) (q (w 0x2604797c5730b36 0x247c48286db021e 0x1b6e028898310e6 0x1d9438b8f31172d) (w 0x247c1e488e70826 0x2606482884f02a6 0x28ba532c21114c9 0x2c6e58d87ad1e06)))) (q (q (q (w 0x134c25789e912b5 0x28bc18488011946 0x26041af8b1b12fa 0x19f437182c507f6) (w 0x3c7c4b9893912ee 0x26060288983123e 0x3c7c4c086dd1e35 0x1b6c54780511306)) (q (w 0x151c540498190e6 0x2a146368411151f 0x24e44bb89730b0e 0x161e2b9891f0792) (w 0x1e7437f8f390759 0x161c2c789711752 0xf24473867f09c2 0x15cc4398153123e))) (q (q (w 0x1444c189811e3a 0x161e48286db109e 0x26060a987171971 0xf244c087651d89) (w 0x247c439884f1052 0x239c48286db0b0e 0x1b9a36dcf170b0f 0x3cd24c0c35906ba)) (q (w 0x368c651867b0c0e 0x3bf41a0839f01da 0x1a445d286e707ee 0x24e44bb8f17145e) (w 0x2c6e02886db1306 0x2e9437382c516c9 0x2c6c78b8a2d0d22 0x1b6e02886db1306)))))) (q (q (q (q (q (w 0xcbc19a858712fd 0x3b422c3c8e7120a 0x20a4439810f1e16 0x28b64398ef911ce) (w 0x1f7e0a987df1d81 0x20a44398a2d109e 0x3c7c4c14a2d91ce 0x1b6c48f8a2d0786)) (q (w 0x3b4448280510b0e 0x5941a246db91ce 0x166c2d2897112e6 0x2bba1a2c57310e6) (w 0x1143754a2d82a6 0x2e5c0df8113022e 0x65415786f102a6 0xeb43ae87130dfa))) (q (q (w 0x104c208837f06fa 0x239c44d8975126e 0x1160a98573123e 0x112157c6090cc9) (w 0x21cc1a2884f145a 0xec452e8be6808b 0x45c37580490096 0x5940de81bf0226)) (q (w 0x1bc41828f2a8093 0x24dc0df804900f6 0xbb40b2889b12ea 0x31b4547841516f6) (w 0x311c2d2897112e6 0xf241e2884f0b36 0x24e44bb8045078e 0x15cc439891f11ce)))) (q (q (q (w 0x213c1e487de808b 0x114414810f1e5e 0x239c48285870db6 0x21cc48f80511306) (w 0x11648f8873060e 0xfea024c5130369 0x1a4437340519872 0x10441b683ac868b)) (q (w 0x116204804486fb 0x112289c3f31139 0xdcc1d540458802 0x2c0236dc2cf0b0f) (w 0x1c4e553862d0c62 0x33523efc0450815 0x32645ae4a2d99be 0x3c12547c5c513e6))) (q (q (w 0x1fb2580c2ed05fa 0x3b344be4b1b8c76 0x38e25aec93912ee 0x312c36a4b658c62) (w 0x27dc4fe87e50db6 0x312e1e587650ece 0x378404e8c9f1429 0x7dc414880116ba)) (q (w 0x25dc6258ca903ea 0x3b447788f091272 0x18b434386931602 0x3b4478485db1de2) (w 0x285647388c91306 0x2d764fb89fd0db5 0x28e41b6836f0eb1 0x1d661e58b5d0eca))))) (q (q (q (q (w 0x28544bd82871602 0x25cc5178f090bb6 0x11446488e7120a 0x28563ef891f1306) (w 0x20041008bf9198d 0xbb417e82fb12fa 0x32425fcc93912ee 0x12cc2254c4b8bea)) (q (w 0x38e2663c663159e 0x1bc43d786350b86 0xcd419986eb0de6 0x2b4c71b83ab0662) (w 0x1d94125824713fa 0xa1c1e58a39147a 0x37861c08f2499bf 0xa9c34a86071139))) (q (q (w 0x1714117862d0bda 0xcd4199897f0de6 0x11c122824b048e 0x28f41d58331075e) (w 0x226c4ba89371406 0x1d944fe83cb11ce 0x171438943339472 0x1f9419982811da2)) (q (w 0xf2c4738a390ece 0x2fe435b8de112f2 0x28f2199c98311ce 0x11e433347139bc2) (w 0x2d6c2a284b3096a 0x25f440082010b7e 0x25dc17682fd05f6 0x378466f42019272)))) (q (q (q (w 0xa1c1008713049a 0x2854517833312f6 0x25d449b891f0fbe 0x11446488e71136) (w 0x28b2199c9051306 0x25ea389c0450b8a 0x2f843894a03850e 0x16e40e04a15920a)) (q (w 0x1bf41d586d706ea 0x1cf43a18a5f0fca 0x323c10481b08b73 0x213c40083f100e2) (w 0x54c17f889d12e2 0x2ad4303815102ca 0xddc63b85ed1dae 0x16e416882d5048a))) (q (q (w 0x25e4778893912ee 0x13dc6bd45b98d6e 0x12145898cd5001e 0x23c4ad8c9f0896) (w 0x1a5434985b900f6 0x25dc778862d0d0e 0x11446489051272 0x1adc4bc83331306)) (q (w 0x31d436a45b991ce 0xc947824a2d9c72 0x28b43198a3d92fa 0xdd40e081e11002) (w 0x1f9437e83ab065e 0x1cf43a18a5f165e 0x3c12516c6b71306 0x2c9c2e18be19daa)))))))))) (q (q (w 0xeac68f875b0f62 0x92c1bb83731dae 0x28b416882d505da 0x19a44c1889b126e) (w 0x1dc42274a2d8d6e 0x12942bc844f8f5e 0x3b5430e8b3f0b86 0x1d6c4fe8b270fc6)) (q (w 0xbcc17c8b670756 0x24dc1768f050c66 0x170a252c89b12ea 0x18742558579089e) (w 0x18d415a86d91c72 0x2b58fc6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053941280395296874),(17,60452784991338113027678348),(23,127008760782983),(26,15637995687),(34,117660227854422),(36,8117526762517664342156),(40,5132046387855317505098096957554844),(59,12953460790),(60,8412728729038447370434),(68,16617053865335653605904364094353457167),(70,8929215044004330766538),(85,716156463526002742),(88,7895999174053690875919),(110,8117414157133615882380),(120,123709823377553),(128,123159665287320),(130,121508719665298),(135,117657944973335),(176,963137300016918435382201303046),(194,981886983952629915),(195,878304192523108507),(198,9335174030106943537182),(211,7637843854910089724038),(256,616562149537395282962643558447),(274,873790146729820294),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(289,107214464712872),(292,2089335797133173826439968242941962),(295,76473561110659443088392348),(296,10847144912192706764806),(300,95668787273862),(301,126455112851590),(305,1621361843598065703),(326,2150183021712667094620374800023562),(327,10994736881380184383498),(328,1441249191900184608),(332,1062978718233223343),(335,837765199746654346),(336,1053937981860438154),(337,1053944578930204810),(338,1053944579064422538),(343,136905372541104),(346,2525823543325707127226825405185488169009811415529647587338),(351,129758144315435),(365,932356185419800747),(367,11879637135),(387,963817603619627039),(405,16242262243),(406,963137299869344482792256454666),(408,11585118260682304167978),(409,1135024766727962710),(411,11289920813158069854226),(412,11289920815357093109778),(416,102266662445202),(417,133053390684339),(418,1139547611231649980),(419,133053390676114),(436,14631461015),(446,792376528217830102324822147098),(450,9150449786876590481433),(476,2765625921717467369494812263307431251170148523),(477,9335115471767922434203),(526,133055739748507),(529,139104932995265),(532,12027736550504451858438),(540,282280555275775397087943393298),(554,113812943519879),(561,73450914556265487358607560),(562,1035941177416278150),(563,8671005662968670707912),(569,106108710928407),(572,8596975459854200217740),(576,13282196222757367775272),(587,1053962173398221003),(588,981897982156300426),(589,1053955576194228362),(590,1053962173263995018),(591,1053962173398212746),(594,102443405857749143257056347505778302434242283759724044277896003590),(609,986402131606552718),(615,18777373889420107560892317077718048802),(620,8966135553199758000274),(625,12470512451469814947858),(634,1089990970954121427),(635,981902380739747986),(636,1089988771796639890),(637,1089990970819895442),(645,133605831123122),(649,76472454166387487000559702),(650,133605831188693),(670,1026944423790395545),(678,1008911880251637793),(679,98967590600758),(688,1139547611231772898),(691,1425454),(707,11584825526706524995623),(709,8412728729038447247554),(727,1135030266232520860),(728,1094498968963555482),(732,343046003006882206867839752108885915549727),(737,194621209362531),(739,5903674262249538740366),(740,125359158288584),(765,13577348635934797078569),(766,13724918087124272185396),(775,1080992019110232232),(776,9150670557827942875336),(777,1117024664621220008),(788,8670987641972487217325),(790,1121530463943221474),(795,13429788193594314162220),(801,1562782060006162458),(806,1135039063399415980),(807,1080994218401956012),(808,9298244509318241878237),(809,1135039063399170220),(821,37782510797047329315872797),(836,2535600817310809674953263623241762),(838,1040455772629491847),(839,282280554095039643588122443794),(845,1400651923061030938),(847,138555110105330),(848,5132063721132041249219137427275970),(849,76171514204268461733347497),(850,1135043461982617780),(861,14352107383980324208694),(877,777517620784474748602292756522),(885,14351864145614343323654),(886,120410415939723),(887,14499438098204019736582),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,3449143),(893,3481969),(894,3514655),(895,3547451),(896,309519165923766794971811274812),(897,3318029),(899,2351385),(900,3449113),(901,3514649),(902,3547417),(904,3416349),(905,601709892007956819252069482582),(906,3547421),(907,3383583),(911,1008924520473960505),(912,3547423),(913,14499591230488700059682),(914,14647165183078376472610),(915,14794739135668052885538),(916,3187043),(917,3187015),(918,990912328437547147),(919,3186983),(922,3350823),(924,3252579),(925,1860013037537509390),(928,3481903),(930,3547439),(931,3186995),(933,36272091640008663909163026),(934,3383607),(935,1053944571010342955),(936,3121473),(937,3547447),(939,1139543211507310793),(940,37781330205429361757511722),(943,3121467),(945,711649014735487006),(951,3547457),(953,1393950400318465135298120220238428231199621130),(954,14942313105852063088706),(955,15052993570294320398402),(956,1035908187906162790),(958,64684431138816591129526358),(959,1008905284121591904),(960,7708172341677700124820318760296474),(961,3383631),(962,3481935),(963,2744623),(966,15828256725347812728861),(970,12802603372845937917984),(971,2842911),(973,1418702609883824188),(975,1080944184179867760),(978,3514721),(979,702641815480746012),(981,1116972981198831736),(982,15705358563),(986,2434149150677748454006948261855266),(987,2974017),(988,2973999),(989,2974043),(993,13466573562360965169186),(994,26296350451642499535708185),(996,1135030266030686301),(997,32342381650910976496230442),(1000,1292601819042373664),(1001,73752371049700833052246044),(1002,8892375595203209781421),(1003,950357939344203914),(1004,3449209),(1005,1080977173152276544),(1007,963875885857095766),(1008,11585118278274758623261),(1010,3416445),(1011,1026919683100868776),(1014,136905372827879),(1018,227808473021290068920909422617),(1036,684627416971264024),(1037,8043492043707663343646),(1056,123708816752797),(1057,1094495670428213395),(1073,1032515441575152628765896966170),(1074,1026942225236975816),(1084,1094503917570736158),(1088,1040418382992457758),(1091,10551893412126692425745),(1093,80273610948662),(1094,837749804301860922),(1096,864771402066083904),(1098,121509928083598),(1100,927821796849270862),(1102,963869287847886934),(1103,981864992377716826),(1105,1008886590141939808),(1106,64080595611984007657504902),(1108,11806208973589243494429),(1110,9003105606939157643476),(1112,132505983885488),(1113,12765628834750780792858),(1115,76473708761179824573751496),(1117,1135006073687965820),(1119,96718234826095207838384153),(1120,76473745663674071132070082),(1122,9335174022963675021472),(1125,1139544311153000629),(1126,72846340947973834312057026),(1127,869293696008462390),(1128,1085473625149415478),(1129,9150666051479402201286),(1130,136355549880497),(1131,1044962121035858055),(1133,133055538421906),(1185,109411771653769707727052827),(1216,139102986346675),(1247,133056342933559),(1248,2031846),(1259,8855301942176215605295),(1260,1117024664017289336),(1261,11142049619144025038865),(1262,2629919),(1263,1445673074652561430),(1264,113813010866315),(1265,109962371203209),(1266,1292568831210160160),(1267,10551947470165694996502),(1268,113813010899089),(1269,1950094376537817120),(1270,1292568830941724704),(1271,113812742267015),(1272,8264979067335235330075),(1273,1094503917638443206),(1274,1026938926232256665),(1275,3383599),(1276,2892063),(1277,13893189647),(1278,3383611),(1279,711647913545834526),(1280,1080950781651984414),(1281,8634040044099287244843),(1282,1932112966128500765),(1283,127008023109834),(1284,614091710584585833374241325254),(1285,34156139382775536758947882),(1286,113813078196363),(1287,68916594069877852527411339),(1288,13892804747),(1289,129206509478030),(1290,470991175885889050094411444307063946788895),(1291,118211392708743),(1292,1117015862554853489),(1293,9298276039463032791218),(1294,11806425149669892284448),(1295,8855419025868775497821),(1296,2482463),(1297,113812742332561),(1298,10551947470165694996494),(1299,86441775180659589822799886),(1300,932325396946477086),(1301,2031703),(1302,1544941851312498570791548256648865129869680297273253421070),(1303,2031830),(1304,11142315338119512449038),(1305,8117409665079062012051),(1306,8965991420966902775942),(1307,2170465435547780508135207559380998),(1308,11806479192865622130736),(1309,102266997989522),(1310,75263528346748664006099030),(1311,117661570228358),(1312,1364608281359892494),(1313,10551974489564368805902),(1314,851278747542053002),(1315,139104596893867),(1316,1445688469694529562),(1317,139104396075240),(1318,1139547611231568050),(1319,19647258394216945615552526),(1320,209463475404832),(1321,9187505489283326247058),(1322,963850593868234838),(1323,2892097),(1324,3383643),(1325,2892123),(1326,2842939),(1327,3416379),(1328,1418650926796947470),(1329,3121499),(1330,9335079445720152088721),(1331,9335079445721964413122),(1332,990912328437964954),(1333,1139531116141191322),(1334,19647110820272602746191886),(1335,1139536612692541596),(1336,14765744323),(1337,1414228693312036890),(1338,16980418780),(1339,16644685902),(1340,72846525446946367144100034),(1341,12885614656),(1342,14362869824),(1343,14362591262),(1344,1117010368217661497),(1345,16912449623),(1346,9335079443522806939842),(1347,136354475982944),(1348,14315123807345938333762),(1349,16980418748),(1350,136353804435486),(1351,41377150591097325787829372972053315758),(1352,1843353),(1353,16644292638),(1354,1589797059895312398),(1355,10670784566),(1356,3579082717203525926944),(1357,14430003350),(1358,136355683762240),(1359,16644571200),(1360,136354475016247),(1361,16644833376),(1362,1139547611231699122),(1363,1094504467595583658),(1364,19647258394225192422604814),(1365,2892111),(1366,3416411),(1367,127008023109774),(1368,118211393167502),(1369,2744607),(1370,9187528005075795230806),(1371,139104395829424),(1372,1026938926231920775),(1373,990912328639307915),(1374,1134992872366907451),(1375,19647110820264355939139598),(1376,1040449725315375251),(1377,66196252509633430609363084),(1378,16309330130),(1379,14508844000472858901004302),(1380,1562766664964194318),(1381,16174620839),(1382,16711983288),(1383,16174882992),(1384,129206173802669),(1385,3383659),(1386,127007485706375),(1387,94905289007684416478355482),(1388,11806208971939372072977),(1389,16174678125),(1390,118211392684167),(1391,118211392954503),(1392,267427390867211971266286649376),(1393,136352328261805),(1394,1695939),(1395,3121515),(1396,1080981564823355409),(1397,1135039612953886924),(1398,113809588076679),(1399,1445688469694595098),(1400,19647258443769736931311642),(1401,2028448957264014187361744988487686),(1402,2028404384168011861222355525255174),(1403,11584825526706189361181),(1404,132506788806686),(1405,11142315338119445266446),(1406,29319808824921777947009053),(1407,19647258394225192691040270),(1408,75263527936888659167813679),(1409,8265127720761850642528),(1410,16175136817),(1411,1116976274834137143),(1412,1418669620776599584),(1413,9150422825756194070571),(1414,837705268711596057),(1415,990912328639144095),(1416,129207784136843),(1417,129207314800782),(1418,129207784038539),(1419,131955220938849),(1420,1139543212648317098),(1421,1121528814138876109),(1422,1080987066475610142),(1423,76472970792326687528386754),(1424,118211393175753),(1425,1026938926231920787),(1426,990912328639144083),(1427,3481963),(1428,139104060407989),(1429,11585073225236054728730),(1430,13355929156954310008879),(1431,3416427),(1432,139102985756733),(1433,132506990731465),(1434,14698438810),(1435,132506654941360),(1436,1139544860908855483),(1437,15435751478),(1438,91282533492991351870316558),(1439,14020088508102268911676),(1440,1026936727209050306),(1441,1094495120404332698),(1442,126458200187082),(1443,1058469622188753101),(1444,7084252354570109820987),(1445,118211594215559),(1446,1026942224767189186),(1447,113813010899103),(1448,8634067138824709456076),(1449,1026944424528675010),(1450,968389382498336903),(1451,123709823377565),(1452,69823878784448976383066262),(1453,1121521666641985730),(1454,124823804750241925240840234),(1455,940931152814351823320633540640),(1456,120410617782426),(1457,9298276039463033012434),(1458,13356510121307851415599),(1459,16616688732438838669006218255830958086),(1460,139104060407869),(1461,9335137998015148163266),(1462,8486488679886425268418),(1463,129207314800838),(1464,1013430326775750810),(1465,118211594494102),(1466,648548036309671951),(1467,783705503623798799),(1468,8154384215269987958920),(1469,157786428899360),(1470,3579082699059637731350),(1471,23879015370781403396653070),(1472,27808651491856696322809878),(1473,309504657042854804172140847118),(1474,123709823656081),(1475,1099011915513651410),(1476,1292566082363932698),(1477,626472924476876542457144828104),(1478,11806479192865420607517),(1479,1085497268072095913),(1480,13356005721448725102666),(1481,136905372786864),(1482,104576031414278396255133725),(1483,10551803340134145040406),(1484,5756068777307792465944),(1485,1040449725517127830),(1486,12765709902292852490266),(1487,190771777732640),(1488,3579082731498653351962),(1489,1139539913509396685),(1490,1139547611231781084),(1491,8412728729036769173657),(1492,12765561280206010277917),(1493,139104597278893),(1494,5903665248452677296264),(1495,228704928890912),(1496,79172421296182),(1497,55616491349509745386070151),(1498,981886983818403975),(1499,1121529911972421813),(1500,623997044324487280414646960322),(1501,309517654212968340240143417392),(1502,2434178864865468816020628893401122),(1503,4612122903329129103389),(1504,129758144356491),(1505,73450914385104509913620614),(1506,37782510941170765541015584),(1507,129758143275051),(1508,1589788262728417302),(1509,601710194387062244390360170690),(1510,626467483757186866425871523994),(1511,13893189767),(1512,8634116677871190270156),(1513,15101296673),(1514,1040455773166624942),(1515,16644694215),(1516,1053962173465329862),(1517,113257281757238),(1518,563003284097728541),(1519,11584965138294637936671),(1520,492770243863759148459676412747407249858607),(1521,626471413208890032881827225804),(1522,8671005660219421860034),(1523,12765561280205473407007),(1524,1058466873409683661),(1525,129206508961931),(1526,1121508470421889177),(1527,1085497268340605101),(1528,1058466323049701515),(1529,1139544312227045589),(1530,716158662817660982),(1531,626470506182420867191395434640),(1533,76473561164708137047490754),(1534,9335151511563212128460),(1535,123617277192009961460531234),(1536,13892698187),(1537,4612172457219889520669),(1538,104576695564619044209549341),(1539,15680295474736128606282),(1540,1630427866926506058),(1541,1121529913046376658),(1542,616566985867709920896671514656),(1543,8412701704141543784598),(1544,133597307232307),(1545,123708816728209),(1546,1053937981860438159),(1547,1121529913046393045),(1548,15100919854),(1549,963853886832238615),(1550,11584821020907001823251),(1551,134156726722611),(1552,235851754471456),(1553,76171514199766513923948765),(1554,1139540462862344379),(1555,1040449725516660871),(1556,131946697375761),(1557,1292568831210225696),(1558,1139544860908806301),(1559,9298240006267967611082),(1560,76171292834334579537576138),(1561,8670960626971927077021),(1562,5132066196407620016681475903127746),(1563,12765709898993713274909),(1564,1139543212648267957),(1565,544757697290793403921059741836),(1566,118211594076231),(1567,118211594018951),(1568,1062978719844114637),(1569,1630433372470599754),(1570,3579082717203525926941),(1571,9335079443521531822237),(1572,1094495119531794579),(1573,1040455770414841961),(1574,11806353092076122865689),(1575,1085494518957662409),(1576,9187573052624927908041),(1577,8966203116541158547657),(1578,132506721984657),(1579,623996742166823858302160109778),(1580,1094504467595583690),(1581,1139544311555875029),(1582,1044962121573015718),(1583,1139544311555596466),(1584,1085496717980950733),(1585,68915893012521213693763723),(1586,7564079388915934544008),(1587,8892199941622528737425),(1588,990912328639144093),(1589,4612208489316651335712),(1590,176478126571552),(1591,3579082717203525992480),(1592,1135039612953886923),(1593,851282595832750218),(1595,127008761258150),(1596,1139540462862295195),(1597,3579082717203458818077),(1598,1135043461982617789),(1599,79172421148726),(1600,1139544311555645621),(1601,1139539913106604205),(1602,123709823656093),(1603,777500098112323837167787278395),(1604,8707921672962785788108),(1605,1135039612953878729),(1606,9187564043225576104141),(1607,8412710713539151020189),(1608,1044962122310992040),(1609,1139544862318362829),(1610,4464548965583463874585),(1611,75264524660127665212891330),(1612,1085496717980852429),(1613,75264524651118265860980930),(1614,1121521665970897090),(1615,1121523315976560841),(1616,8560329705974331457730),(1617,1121521665232617625),(1618,11806479192865622130720),(1619,990912328638898323),(1620,11806479192865622065184),(1621,1139547609687875765),(1622,97318457368710),(1623,711647912471945246),(1624,1139540462862180509),(1625,113259362263094),(1626,7084346957107501006992),(1627,616566985867709920896671506464),(1628,10551785325185745502233),(1629,131947905335313),(1630,73450582456301171074187318),(1631,711652314142883979),(1632,130306826453197),(1633,129206509478086),(1634,1080992019110232241),(1635,8892357585753307889840),(1636,1044962122311327951),(1637,1040445326933483655),(1638,129207314849999),(1639,76473745654671820283461785),(1640,1040451924875927757),(1641,71032804572534009650282690),(1642,8670987639222433071242),(1643,932356186828841099),(1644,131956428365878),(1645,1139544861915447469),(1646,68916852301775236653883546),(1648,129207784562827),(1649,127007486197961),(1650,1058472920723677391),(1651,95668787273871),(1652,61057653761021002545733686),(1653,14020088512500852293692),(1654,8265136760399987286172),(1655,10551929453568162258958),(1656,282280554205729115229634494482),(1657,837768498281513018),(1658,9298276039463032750258),(1659,132506721837225),(1660,136354475983053),(1661,1053962174002225353),(1662,103916332540050),(1663,139104396075184),(1664,131947905540150),(1665,927771213206642703),(1666,132506721837201),(1667,79171347406902),(1668,716150963417391158),(1669,1116928445541433369),(1670,113257281404945),(1671,11806208973588706623517),(1672,1094503917571096746),(1673,8302030241391251529782),(1674,226505905635360),(1675,14020088505352482938909),(1676,131955220553782),(1677,131951059804214),(1678,1135020365459718241),(1679,123615100291544634567647238),(1680,11806479192865420779552),(1681,114859759342597481028821024),(1682,117269494144196338226946082),(1683,37781330205425513064038426),(1684,122407096840658888262115334),(1685,8412728729037172129949),(1686,3579078213603831447581),(1687,11806208973589042167833),(1688,122105197422654854925770786),(1689,123709756276893),(1690,1044962120431968431),(1691,7637596123391385321518),(1692,3579078222947868188698),(1693,16309305557),(1694,133606435250389),(1695,932356186829086859),(1696,119861130453138),(1697,120957017260086),(1698,11744493598),(1699,120960977551507),(1700,1139544860908757149),(1701,1044962122311000233),(1702,113812742463647),(1703,3579082731498653696032),(1704,8412728714190879137937),(1705,37782916841612276182507549),(1706,7342524800849396482188),(1707,869298643206905910),(1708,139102986313901),(1709,8671001163217602461900),(1710,932325396946477110),(1711,129207784546474),(1712,601709892008019873495411949762),(1713,1121529913046163637),(1714,94905289007702009469853725),(1715,869296444452053046),(1716,10551947455322220896270),(1717,69823878752919380542677186),(1718,16175112368),(1719,12987642788327559790621),(1720,4868087822228382388159026053750810),(1721,76472970792326687394119834),(1722,19647258443765338347929626),(1723,67707778714526292569571424),(1724,873796744135131270),(1725,1094498968359354514),(1726,8486470663288824971407),(1727,73450730012249808406995078),(1728,1080987065535692879),(1729,1094498968963571890),(1730,1094498968963571893),(1731,16616688737389691836617105506075492358),(1732,8966135553749580988562),(1733,1040455772025503878),(1734,8043465016613079097377),(1735,11806208973588706598929),(1736,968391031765778567),(1737,13356005721448725102634),(1738,8523413693780588871814),(1739,32644945066125572801159182),(1740,123155973406784),(1741,127007083511974),(1742,48060409819999336426815512),(1743,1040455773166624934),(1744,8523413693780991524998),(1745,1139547611231748280),(1746,125908511481958),(1747,118211661652110),(1748,1445681871819456550),(1749,1630414672719790122),(1750,1044962121573064870),(1751,1139531115805270173),(1752,1121528813870399654),(1753,1094495120404078731),(1754,8412728714191080497305),(1755,127007486189734),(1756,626467483757213892971438072002),(1757,136905372827849),(1758,1008919579114479680),(1759,927828394320977935),(1760,1080969470195392576),(1761,7563957791726800871560),(1762,1080987069697228864),(1763,113810930253963),(1764,116010960453811),(1765,1080987069696950302),(1766,125907906732129),(1767,131956429406262),(1768,1080990369439334479),(1769,1585335794820972573),(1770,160949132097932079029763121166),(1771,1085496717980573866),(1772,14631485530),(1773,131956832125040),(1774,15436333086),(1775,927828392241012766),(1777,7084252339176946802713),(1778,1062946274384723985),(1779,8855094756801476567119),(1780,837748702038319162),(1781,927843787484176442),(1782,927843785403801658),(1783,9150666051479267508390),(1784,810742502202261534),(1785,1008911879311859776),(1786,1008919579114733632),(1787,1094503917571063974),(1788,1094503917638443174),(1789,995415378779332754),(1790,1089984367172526097),(1791,1139539913509134509),(1792,127004733939811),(1793,1080983763846643791),(1794,1080983771161567322),(1795,8264979100320718872634),(1796,411078048925814595148352666896638757109794),(1797,131956429406352),(1798,8634062630277010899082),(1799,684626314707345437),(1800,981863890114265167),(1801,1044931877083406390),(1802,927825093706129432),(1803,1117005966950203489),(1804,981897974974726161),(1805,1139547611231781052),(1806,9335151511563211866284),(1807,8633787863964255625246),(1808,1080987069696835680),(1809,68009973429028449807491099),(1810,1139547611231772903),(1811,990912328102027403),(1812,1085497268139139241),(1813,1116971880479072335),(1814,1121528814205984944),(1815,7490215850328657715346),(1816,1139547610761617589),(1817,16241639454),(1818,1271288134118283426971757827006145081196797986),(1819,124825538748690652589318155),(1820,13355929156955920621615),(1821,8043492053604476100638),(1822,133606435250377),(1823,8302021236950171861131),(1824,10603913246),(1825,1080950778497720350),(1826,1121523315976298665),(1827,8117274542246028476477),(1828,614090803705735664516096958635),(1829,65894353330339971014918343),(1830,2842927),(1831,7121294485151041167390),(1832,626464157735231702525732356240),(1833,9187347845151808798750),(1834,1058472916629209118),(1835,1058432781501906974),(1836,136905372336297),(1837,1117005965339402257),(1838,15099936792),(1839,1117018067014615234),(1840,193528878342176),(1841,1035951067181662287),(1842,58336611359652652526608414),(1843,8707921672960638042284),(1844,73450951463264431780536494),(1845,1121523863249158325),(1846,9298240006267967209642),(1847,626471412470831097305934168220),(1848,1116991675178483832),(1849,12765628834200420999194),(1850,13355924648408021327914),(1851,1135039612953886861),(1852,129207314800775),(1853,139104395591853),(1854,711653963477475462),(1855,37783211917454912755327005),(1856,1562807901146923050),(1857,8412728729038178762909),(1858,124806650757288),(1859,564559297457987292910505246854),(1860,9150566931049000927325),(1861,1099011914909573335),(1862,1012654900665982928595003260938),(1863,990912328102273181),(1864,8412710711340798935190),(1865,132504909906093),(1866,132506654736553),(1867,132506654875817),(1868,9187577554575019221164),(1869,810742502202212376),(1870,68915929865476964667949194),(1871,927840490828922958),(1872,1974501),(1873,126453636219014),(1874,76473450448206100000424112),(1875,1884355),(1876,8265123242997524987979),(1877,981870484633411611),(1878,86446239585456102966550542),(1879,9187564043226314031272),(1880,264946977058585753522872246294),(1881,711654509138894875),(1882,1008885483583037465),(1883,225322920576877649162462814222),(1884,1035926881885814886),(1885,225322920576877649162462814225),(1886,8966144560948835467414),(1887,8966167083895043580058),(1889,11806425149670160719904),(1890,11806208974138932191257),(1891,1135039063398908045),(1892,8265069139324829949967),(1893,23878056036510077672480790),(1895,19647110815760756311769105),(1896,16242098231),(1897,8855301948225745174700),(1898,109412398870107956040917039),(1899,18136064199188363872485390),(1900,102266662445195),(1901,138555110088899),(1902,27808651491857247890653210),(1903,1067448230181216398),(1904,86441553675605619815735313),(1905,264946673646399610962649014289),(1906,7895918079570966880271),(1907,15975317252734481530905),(1908,122408351372412926619615298),(1909,123315045737123898500644930),(1910,222109000056931),(1911,56825417187140972093513867),(1912,1058470721363820599),(1913,1094495670428459155),(1914,127007485730951),(1915,792356586439530684903776976928),(1917,1058466873409659027),(1919,8560329705971848167591),(1920,37783396411922745173442592),(1921,1121530463808970936),(1922,9187442415792154263638),(1923,9187573052624927580329),(1926,1062978718568915114),(1927,1085496716705767594),(1928,139103321694361),(1929,73450914551760238329561282),(1930,8301998709052940140601),(1932,136905372786797),(1936,113812742463655),(1937,15436791894),(1939,86744375574962615928217629),(1940,1139543211708489904),(1942,29319845736424323875594262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576426,get4 s2576426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19641a484db0f69 0xc644be889d0c66 0x226c4ba8325063e 0x3b547008658889f) (w 0xad42278f050c66 0x914123875b164e 0x19a435e82cf0db6 0x2d743e386b712f2)) (q (w 0x1b6e6d584c4856b 0xebc68f87b10b86 0xad439e8a5f165e 0x2044ad8801094a) (w 0x1ec043808b011e 0x24dc2dc897b145a 0x260c02288c91136 0x1adc3348333120a))) (q (q (w 0x82440042b591ce 0x2ad436382ff084a 0xb5417682450bda 0x3282252c97905a2) (w 0x39a4160889d04ee 0x20a41ce8205084a 0x2ab437e8a151486 0x24e4252873d0e86)) (q (w 0x260c02288c911ce 0x18b434a89790666 0x1c4c64f8cd2894b 0x1a4c252808f12b6) (w 0x24e44bb8ef10c5a 0x1adc4bc80451192 0x5740b044a591ce 0x57453083b082bb)))) (q (q (q (w 0xddc1b982470de2 0xdd40e141618496 0x19cc2b843a7874e 0x25f423d8f031d5e) (w 0x170c12e8ed50c3e 0x347c0ae87b10de2 0x232444d8975126e 0x25c40a889790cd2)) (q (w 0x18cc32c45b982ca 0xc94227897d04d2 0xde456381e11002 0xe9c1d885b9022e) (w 0xe74102842505da 0x1bf43e38a431052 0x27dc52f8b2f0df2 0xb5439e873f0e86))) (q (q (w 0x226c4ba893702c2 0x239c35b86bd1192 0x213c1e783d10786 0x1a6c1bc411787a6) (w 0x43c3788b6702ba 0x3c141bd839d05f2 0x24dc16782ed084a 0x16e6473889b12ea)) (q (w 0x1bec593844f17c1 0x5742e183b10eb6 0x91c16686f10e52 0x226c4ba893706e6) (w 0x200404586b70d7a 0x347c60e42cd8102 0x170c3d787b10de6 0x297c5978a3d1daa))))) (q (q (q (q (w 0x82416685b90e7a 0x21c04580811002 0x213c252897b022e 0xf0c1e983d1079e) (w 0x226c49b86b7056a 0x260c02288c911ce 0x45e3348333120a 0x18b43498d5f1e25)) (q (w 0x25ec35b8ef112f2 0x25dc08b8281050e 0x232447389051272 0x28bc7688973008a) (w 0xcb208bc87311ce 0x1d0416a42b58226 0xebc76b875b06ee 0x1bf41d383b0859b))) (q (q (w 0xb5439e874314be 0xb341e883cf02c2 0x16fc2568b5a82c3 0x256c4008215098a) (w 0x58403d808f0102 0x226c4bb8975126e 0x21cc71188e71272 0x3bc46af8b5a82c3)) (q (w 0x25ec473893912ee 0x28bc0b08281050e 0xccc08b89831192 0xccc2018905008a) (w 0x16fc2d18b5a822f 0xb3635b88e682c3 0xcb65ae8765081d 0x2b3c28386450895)))) (q (q (q (w 0xbb417e897d1c5a 0x3bc44bd8287065a 0xcbc1b68aa50cfe 0xcce348893912ee) (w 0xe9e4738ef10ac1 0x1d6c3a08b01059d 0xe9c4bd82870756 0x113e4bc88e70666)) (q (w 0x31347168ccf1051 0xbb417e876512fa 0xa1c1d5832d13fa 0xccc1d3836f12f6) (w 0x241449c8977089e 0x45c02288c911ce 0x239c768897912e6 0xcb648f82cd145e))) (q (q (w 0x7d4199cc210f79 0x328c4bd88291c72 0x166c45685c10b8a 0x18c42b985a70b52) (w 0x25dc3488e1b068a 0x3b444bc89731272 0xf2442783c30d6e 0x241448f832d145e)) (q (w 0x45c02288c911ce 0x113e2018872865b 0xfbc28944a58376 0x144c3038e988a27) (w 0x2c42dd45b987e6 0x1ef43a287a505aa 0x38e416082c70f7e 0x15cc25986310c9e)))))) (q (q (q (q (q (w 0x17042dc86e71c36 0x1a444bc8423154a 0x386a058c97b050e 0x17042dc8e390c62) (w 0x145461a45b98d22 0x1b9a34dc441088a 0xfbc30286c7950a 0x22b451d83411b46)) (q (w 0x16e433d869b01da 0xcbc1d5875b164e 0x1a44211893912ee 0x45c712897b050e) (w 0x3b602288c9120a 0x16e43df86ff0b0d 0xa1c0768aa50162 0x25e44738e2512f6))) (q (q (w 0x45c4b9832d059a 0x28bc48280451192 0x1bca076c8e71da2 0x113c043c08b010e) (w 0xb3c17982f9045e 0x226c4ba893705aa 0x3722179c42312fa 0x193c552867b047a)) (q (w 0x161e34b86e685f3 0x25ec25985b905f1 0x38943488e1b068a 0xf0c02288c9120a) (w 0xcb408b842301da 0xbe61668979145e 0x43c1ce820f0849 0xbfc400840310e6)))) (q (q (q (w 0x129625282d105da 0x3b4419783730161 0xd4406582f28b73 0x1d4c05883790682) (w 0xd14259864f047a 0x16e41d884a51c36 0x25ec14386ff12e6 0xbe43df8745074e)) (q (w 0x108c4be88e71da2 0xf0c5178117059a 0x114464832d01da 0x55c37940b1920a) (w 0x1c9c3b083dd02b2 0x59422742f3845e 0x91c17983cd0fa6 0x16e41d880b10496))) (q (q (w 0xa1c32786ff054e 0xbe44bd84b30f7e 0xe9c3488e1b068a 0xb3451784231da2) (w 0x241444d8975126e 0x1b3c02288c911ce 0xcb42068973022e 0x21ca058c0ed0786)) (q (w 0x143c66340ed821e 0xd142d2884e859b 0x20a2179c3c30792 0x247c47383811e2a) (w 0xcb62d285be85f3 0x1d941d38a0316b9 0xbcc17c88e7081e 0x1f7c1008117120a))))) (q (q (q (q (w 0x232448f8a2f0162 0x1164738ed1008a 0x227470d864b16b5 0x25dc1ca839b0a26) (w 0x13cc1a042019272 0x1eb455288ad0cf6 0x18fc1f785130c0e 0x14ec2d08bfb068a)) (q (w 0x8046d18b5b0a82 0x45c49c89770d22 0x1160228a2f0162 0x3b42058c2151189) (w 0xb42022c8e7008a 0x59443141179442 0x8060b28a730af2 0x18aa10ac47d17cd))) (q (q (w 0x1872179c2b70582 0xa1c3198e370ee6 0xbf4209876515a6 0x192464d42f98796) (w 0xeaa1e6c6630cca 0xc7444e43dd850e 0x364678444f8646 0x131206cc3af0756)) (q (w 0x11d466244a5813a 0x11d462345139b46 0x18da2dccda3068a 0x1a7470e46498f86) (w 0x1a6e597861e8c9f 0x58234ec08f1449 0x160443146f98416 0x1cfe23e8b2c8e27)))) (q (q (q (w 0x6d2108c2110b7d 0x2dec770474380e2 0x15e44c947538af2 0xf9c2a7476193aa) (w 0x288416a477187c6 0x146c5e447738382 0x1b5a3d7cba10b76 0x20452747c38af2)) (q (w 0x1f7e26989ca8fa7 0x3962482c4d31389 0xc5c5c949798646 0xb1415e8e2c9407) (w 0x1f4e17d87d2942b 0x288647885ff11e9 0x28b64b584d51019 0x34a251ec15516f9))) (q (q (w 0x1ae459d4a618116 0x16ec2bc8e18965b 0x143c23a854a9677 0x134c4b74b5d8d9a) (w 0x219a5e4c9cf16fb 0x342c40e4be19a06 0xe144104bf9960e 0x44440a4385960e)) (q (w 0x375a088c519021e 0x23c0e04c1d852a 0x2a3e2ff8a8e9843 0x31d612180111d39) (w 0x3c3264dc6911159 0x10cc6694cc58c7e 0xf943bf4cc78c4a 0xdbc1694ccf87d2))))))) (q (q (q (q (q (q (w 0xc8c3f34cd395b2 0x15ec51e4cdf863a 0x340e17e899e947b 0x342e17d808515fd) (w 0x273268fc60b0cb9 0x2143fd4dab89a6 0x15e44014dd7923a 0x38ec4424de19022)) (q (w 0x216c1ed89ce9c03 0x216c0aa898e9c33 0x38de7938d689c47 0x1eba71dc7211ad1) (w 0x56c42647af82ca 0x1d946694e9d92ba 0x334e38e87170e82 0x3b0642286ad10bd))) (q (q (w 0x3b3621b84310bd5 0x31276ac0730181 0x5cc3be4ed785da 0x3bc603881b08efb) (w 0x3be603480930181 0x31277ec03d0181 0x51c0644f09857a 0x3c361ae87e69e17)) (q (w 0x3c5642f83db13a9 0x237278bc2c50971 0x1cc0d64f1b82ca 0x3bc61fc8ef09e3b) (w 0x3c7e2ca80ff0359 0x3c9607e83f7035d 0x3c9e371836707f5 0x3b2a585cb0b138d)))) (q (q (q (w 0x1cea795c36f06e2 0x362a39dc76506ee 0x3cbe21b800d0862 0x1c5c52f876506f9) (w 0x1334775437d8e32 0x3cc61918e949dd7 0x1fc2799cea91339 0x244279ac1ef03ee)) (q (w 0x1acc72b4f3789a6 0x1a6c39e4e578d6e 0x1a6e12282cf0b82 0x3ce64b3863312d1) (w 0x260a79dc3e31139 0x2cb47914a839506 0x3cf6269885a9e47 0x1b3279fcf371205))) (q (q (w 0x1e7a7a0c39f0c0e 0x3d0e008800b002a 0x26327a2c1ef1099 0x6b27a3c9c90af2) (w 0x112a7a4c3fd0586 0x292c1954f4b9abe 0x3d3e32287ec9e9b 0x3d46225863f198d)) (q (w 0x21227a9c6950d99 0xa1c5ef4f5583ae 0x3d5e2bd884897bf 0x2f9a7acc57b1729) (w 0x157a740c2871d02 0x31d27adc16308fe 0x23c27aec277056e 0x3d863598f5f8d5e))))) (q (q (q (q (w 0x26fe7b089bf11ed 0x75c7b1ce3b0f39 0x3d960478f599eb2 0x3d9e3f3801509b1) (w 0x3a127b4c31b1d09 0x39c27b5c3f307de 0xe646b38f6d8d5a 0x1ab44744f6f8726)) (q (w 0x181c7b54f719326 0xfcc1f78e709ed7 0x8f41f78e1c9ee7 0x3dde12c8dee9eeb) (w 0x2b5a7bcc7e709b1 0x275442f888302a6 0xa1c4e24f7b922a 0x1ab44ea4f7d9222))) (q (q (w 0x3d8c6024f7f91f6 0x240c0478868980b 0x3e060eb8b969ec7 0x399a7c1ce5710cd) (w 0x1ab448a4f858bae 0x2cfa7c4c8dd1f0f 0x7843a94f8b8fc6 0x20dc0fa892a8ea7)) (q (w 0x78c0ee88209f1b 0x23a434e88dc9f1f 0x7d440a4f9191ca 0x1ab44e64f9383c6) (w 0x1adc4194f9591ea 0x3a147bc4f97903a 0x2c44f4f79802a 0x21fa44fc0150022)))) (q (q (q (w 0x75c4094e659cca 0x7a441f4f9983ba 0x3d0a7cccf99102a 0x262444f4f43935e) (w 0x204c0f987f0913f 0x162442d4e0f9c1e 0x7cc40a4f9b939e 0x7743f74f9d83c2)) (q (w 0x3a7a7cecf9d0fe6 0x21327cfcf4309a6 0x216a7d0c82703d2 0x3e8e269883703d2) (w 0x3e964b78f390db1 0x6ac0d885170205 0x82418c84249f4f 0xfc41f6889e9f53))) (q (q (w 0x378626e8de09f57 0x152a7d6c7e71549 0x18366d18d3b0c1a 0x399a7d7cc551019) (w 0x14d43074fb18c72 0x3ed625680649f67 0x9fa7d4c3f11f51 0x774796427f8c16)) (q (w 0x12bc3314f2d8af2 0xc947dbcbd1140e 0x3eee04984c69f73 0x3ef648686a91229) (w 0x281a7dfc4450aa1 0xfc46314fc18866 0x3dee7bd89c698c7 0x3f0e48b82871391)))))) (q (q (q (q (q (w 0x27327e2c5d50bd5 0x8242124fc78d4e 0xa743174fc987be 0x90c0058e869f97) (w 0x5944ae4e878022 0x7040de808f1ec6 0xfce1f98cda9ec7 0x336e293846f0aa1)) (q (w 0x28fa703ce07120d 0x241a51fc0330a46 0x25927e6c84702aa 0x134c4b34fcf89a6) (w 0x3f4e18c80c49fa3 0xb427eac2270c5d 0x8142124a419482 0x3b7c3264fd787be))) (q (q (w 0x5ec5628ebc9dbf 0x2144b64fd989da 0xb1c7634085901e 0x275e16589d6858f) (w 0x3dba75fc5d51d7d 0x10ec5b64ec7873a 0x2f9621d8be496db 0x28ba351c2390d45)) (q (w 0x16745f143a7874e 0x1ed62e687b497c7 0x1f4a344c2230d11 0x77c76747d383be) (w 0x19262e786489d9f 0x19aa66ecb3519b9 0x8845b3466b83ae 0xf3611f83cc96cf)))) (q (q (q (w 0x2f8a1dcc3b90cf5 0x17443444be38d2e 0x2eee1e58bba8d13 0xf32166cd6d0599) (w 0x75c51e4d6d863a 0x2efe0f78bbe947b 0x34e27b7c2bb18e9 0x1aac4074d3982b6)) (q (w 0x56c42c4fdb9002 0x3f7e319899c9fbb 0x19ea582c5ff1609 0x7643f84fe1886a) (w 0x2e665cc88149fc7 0x3f9644281d110c1 0x14f27f3c3ed0efd 0x7447f14fe98b1a))) (q (q (w 0x7444294fe39732 0x3fb652c8c369fd7 0x2ea216dc2db0c55 0x27f452c83ad183e) (w 0x13b45a38b529fdf 0x3fc62768568968f 0x10a257bc3d315ed 0x2d8a268c77b09a2)) (q (w 0xc128477b8a2a 0x884391868f0e62 0x172c2e78e388007 0xab41a6825f0006) (w 0x28c45ef83af05aa 0x2cbc3a08221850e 0x59438c871d14be 0x175c3f3867c869b))))) (q (q (q (q (w 0xfce1f986e51d0a 0x2e6441f81e50fe5 0x134c4164b999fc6 0x3fce0ad88b29fc7) (w 0x3fd6047834d0d39 0x21aa7fbc2271cd9 0x1fea7fccf8f1f26 0x7d440f41f383e6)) (q (w 0x29443e14ffb91fa 0x24c5f54ffd8af2 0x400635489bc9fff 0x104a777c2031ddd) (w 0x7cc4104da99b52 0x3dc101814e83e7 0x3d567aa886aa007 0x6aa802c4e70cfd))) (q (q (w 0x3d5c49050078406 0x7bc0f1883e9eaf 0x78c4384f559eaa 0x166c2b65009923a) (w 0x249c0f1887aa017 0x2484739891ca01b 0x78c3b1500f9252 0xfc06050119122)) (q (w 0x405605186eca027 0x2e020d9c35b0365 0x18c4f0435b9802 0x22de45b844a93c3) (w 0x30062bc83cb1e01 0x8d41148b1919e9 0x184280bc22b044e 0x130421f8447095e)))) (q (q (q (w 0xae47d8501997b2 0x29c47ea4fb19632 0x406e20485669fab 0x1a1280ec35f07f5) (w 0x1fba80fc0e901d6 0x1e9a810c1f703ea 0x14542d5502383de 0x21240f687faa04b)) (q (w 0xf2c1004f359e6a 0x2eac737502794be 0x40a619783dc9cdf 0x2d52815c48316b5) (w 0x36460048d9109f6 0x40b621f863f17f5 0x3e162e9823f1f09 0x1302802c6972009))) (q (q (w 0x15a2506c451141a 0x6042b7502f8916 0x3f1446950318916 0x3f16219902a91a7) (w 0x2c925f5c0a117d5 0x40bc5a84b2589de 0x40be17e8658a057 0x40ce219848316a5)) (q (w 0x40d6219848516a5 0x187a613c107184d 0x4440765037850e 0x281c2568bd081db) (w 0x40e64f0829e8223 0x1fc281dc1eb0fdd 0x204a81ec1e703e2 0x8cc7fb503ba076)))))))) (q (q (q (q (q (q (q (w 0xf6c59f4ff78456 0x8ec1d08acca07f 0x2b5c46e50418482 0x328256bc8f3108a) (w 0x3a845dc50438bfe 0x244481f89169773 0x260a822c847121e 0x213c4bd897d207e)) (q (w 0x17b41358e58a08f 0x1322824ceaf0bfe 0xc243fc44c9893a 0x10d400b8d7a8ff3) (w 0x384081504b886e 0x413e31c8c88a09b 0x23ca81dd03d2075 0xe1446f503d8d5a))) (q (q (w 0x23cc6b88844870b 0x22cc4ca4d7191f6 0x125a828c9c912de 0x2c241d74497895a) (w 0x1e3c13287269613 0x32a469182a90ba2 0x104436b84ff09c6 0x263434e89668553)) (q (w 0x349c3b282870e2e 0x18cc6a950538826 0x2484494891d1262 0x2d7a6a9c92b1092) (w 0x1d9438c87e5157a 0x7543f84b5f8e2e 0x5942ad47f183be 0x25b43548964a0ab)))) (q (q (q (w 0x19443048fbca0af 0x3ef64858d2b1916 0x416646f86b7124d 0x269282dc2870eb1) (w 0x1fd443b505d9a3a 0x23ac4ce882d1d52 0x23a435b898a8feb 0x20b475a8876a0bf)) (q (w 0x1adc4dd4eb59f3a 0x40244af49bb91e6 0x2f9c5318b3e9f3b 0x267475488770796) (w 0x4026491899f130a 0x41866e081e31c85 0x2692831c4d3139d 0x308c48a4bc99792))) (q (q (w 0x1adc356890d20cb 0x1f943c050679216 0x32943b2876714b2 0x34ac1c78e9d1612) (w 0x14bc1e5896d104e 0x257448e85310a66 0x257c4b3896f12c6 0x2964459438f8ae6)) (q (w 0x159c18b87fa9613 0x21244358d65110e 0x359675982ed1952 0x35944308d0f1261) (w 0x1e743b787210dfe 0x21861768eb31166 0x221c2b383171005 0x3aac1e58b5f20a6))))) (q (q (q (q (w 0xbb443a89951242 0x159c18b88089acb 0xf2c5af9053110e 0x218443e89c91252) (w 0x34ac1768d651d66 0x15cc2978ea1059a 0x209c0f3884c90c3 0x2474299852f1a56)) (q (w 0x3e525afc95f12c6 0x359652c87e3167e 0x3b726cbc2fd1b2d 0x2142755c47d1d66) (w 0x2af4755887503aa 0x20840e8886aa0a7 0xa1c82950699092 0x21f40ea8858a0a7))) (q (q (w 0xc5c2b3906920a6 0x3a841668d2b1732 0x414e2b985330a5e 0x3b7418b82870acd) (w 0x15341e58165059a 0x26744918ea910ee 0x15cc82989a5130a 0x76c409505396be)) (q (w 0x56c1e98edca0d7 0x237a837c47d20db 0x7d482c50718d6e 0x363449050739f2e) (w 0x24a40fa88349b1b 0x275429c883ca0eb 0x1874324838d0716 0x2b4c20a90510752)))) (q (q (q (w 0xf1c1e2876f14b2 0x16ec54c87a90f42 0x37021c6c8b91392 0x18d45de43a9978a) (w 0x99445789ad09fe 0x329459f87c30db2 0x250a1e2c3cb1a46 0xf144958b3f0c66)) (q (w 0x22cc23e85590752 0x2b4c52c87a90ede 0x16ec3d187e50f42 0xf162698f8c8753) (w 0x2484494821510d5 0x1e843b78a591952 0x21aa1e3c5bb0f52 0x11f41d48be71802))) (q (q (w 0x18d62dd87a114b2 0xf2c1d780d70551 0x24a40b289e720aa 0x1f9431a887d1156) (w 0x1dbc39086ff14b2 0x16ec3d487a10f46 0x271a154ce0320c2 0x134c4844635a07a)) (q (w 0x22ae55585ba8c93 0x16ca45cc1db1235 0x2f2c2e284b30a2a 0x2aae143906e9287) (w 0xa5dec2871d55 0xb542f0825f06ee 0x23c51881c3097e 0x215441f8bdf0c3e)))))) (q (q (q (q (q (w 0x1c8437f8785164e 0x41b41e783d10e8a 0xa1c5de879d0f32 0x18d4759847d1166) (w 0x4344ef40038cd2 0x174c6ad425f9d8a 0x1e1653988628bc3 0x215621f84410b55)) (q (w 0xf7430f8c110ab1 0x29644fe847d050e 0x2f144ce486395a6 0xf2c654876510c6) (w 0x20b40f8880493bf 0x3c044b64a73a042 0x221c4074bbd92be 0x2a8c8138f010e32))) (q (q (w 0x3dc40b283cb177a 0x2ef62a68a931bea 0x29648138f3317cd 0x32a43b2876715f2) (w 0xbb482f854d1bea 0x14542d584b30cc6 0x19445de8c230f5a 0x22ca328c5731d42)) (q (w 0xc5c2054af98f2e 0x17142599024977b 0x27f43c24c019796 0x23aa3c2c7650ece) (w 0x4152608c99b0d6e 0x159a6adc1650c86 0x91c37b4df58802 0xf443d882d50442)))) (q (q (q (w 0x1d1437f8b27079e 0x3b7411185cb0b86 0xa1c740879d0f32 0x159c23e88b3011e) (w 0x29dc0b284010c6a 0x88e33485730bb6 0x111c2e5c4b30c21 0x88c3d685150b56)) (q (w 0x30044e0422390aa 0x12b417988b08f63 0x3a066008c1085e7 0x3aae4b286b711c9) (w 0x23ea799c3251161 0x3004810c9c30d6e 0x24741e58fa4a04b 0x41462698f94a07b))) (q (q (w 0x359410a50619546 0x29da10aca930c6a 0x24144ce4d65a0c2 0x41de2698984a0db) (w 0x371283cc9431381 0x174c67a507b8796 0x13c41a0507d8482 0x37ce6f9892aa0ff)) (q (w 0x271442d8f7d20dd 0x218c3f15081874a 0x298c4595083967e 0x297c1004a63967e) (w 0x3cb2842c7190403 0x387c43f4f2d821a 0x421e10681609c3f 0x42264de86b711e9))))) (q (q (q (q (w 0xe3a845c6b70fed 0x56c3c2438f96be 0xbb41e58ec11472 0x15cc1668a9f17f2) (w 0x1e143198fdc96bf 0xbf45fc840f1776 0x2d7c6a990810796 0x14cc2b984090ace)) (q (w 0x16dc4a1838f0a62 0xe3c8298860881f 0xf2c10a47858b6e 0x15cc20787851aa6) (w 0x16dc4a1838f0a62 0x17aa10ac5311ee2 0x174c2ea8ac50a3e 0x270210ac2151d06))) (q (q (w 0x754835438f8a62 0x85610a838e881f 0x10042b384030005 0x15cc4a18a771ee2) (w 0x41f2001c2150a62 0x8561208ac520fe 0x85474180031381 0x23e2001c3a50a62)) (q (w 0x1d6451c87c30d82 0x218c14387650fc6 0x2a8c54f86350796 0x194210ac4090ace) (w 0x15cc10a83a5177a 0xb341768a771802 0xaa480442158006 0x29dc10a90608553)))) (q (q (q (w 0x294210acf710006 0x2474413903d03ea 0x3f7c4cf438f92be 0x267c841899c8ca3) (w 0x218c7c58f8c8f0b 0x1e1448286690752 0x26123c2d07b0753 0x1e1480d48619c06)) (q (w 0x308c1c782a910c2 0x300410a86bd0a72 0x111c33485730a32 0x856001850f0b56) (w 0x21c47ce9027175d 0x1e1610a89c0871f 0x159c33e86ff2051 0x16ec20486870f52))) (q (q (w 0x21861e581f518d6 0x257c48e882712ce 0x156452e83dc9287 0x19ec33e84e1065e) (w 0x218c3f186d70d0e 0x248c4ce83cb08fa 0x1e8483985ba94a3 0x7e423c4a5d90c6)) (q (w 0xbb417d86671012 0x297441a81f513be 0x41643d68a510796 0x1eb44a184090ace) (w 0x2946528901a93bf 0x15cc1e583a92035 0x29446e085390d7a 0x12d425985af13be))))))) (q (q (q (q (q (q (w 0x1eb44a1850f0b56 0xc3c28539042a 0x21844c643a98ae6 0xea44158921130a) (w 0x1e1429c80030ae6 0x24721d4c2150f5a 0xe3e4af895d071e 0x21dc41681db0fe9)) (q (w 0xbb416648619246 0x21847fc83c71287 0xaa482f8573071e 0x15cc28c83a9071e) (w 0x14e410a80030cd2 0xdb406c42a98f0a 0x99415882bf0756 0x1bfc3f28ca50db2))) (q (q (w 0x1ea43d185d10ede 0xf2c2dd8a9918d6 0xafc0fa8f96857f 0x304482c85390ae6) (w 0x8543c282a90cd2 0xc2d584b3095a 0x194439f42158a1e 0x26742008c230ace)) (q (w 0x1e645938aa31822 0x15cc201887717ce 0x26144af899d08fa 0xaa628785ab088e) (w 0x85420182231525 0xaa453b90510006 0x88e7b88003042a 0x239215fc6330e7d)))) (q (q (q (w 0x1ea439081bd021a 0x21c40ee81650b76 0x32ba1c7c573104e 0x36fc3d48721144a) (w 0x100475a85670b76 0x42221d4c5731e66 0x3cb447a43c789a6 0xea4269883710fe)) (q (w 0x143c2d58403071e 0x3e421c7c5390552 0x10044c585670d6e 0x1ea43908e031846) (w 0x100c43a81dd0b76 0x14e41c7895d1056 0xe942b982a90446 0x143c00185ab088e))) (q (q (w 0xc7408223842a 0x395c6df8eb68553 0xbb403b85670502 0xb342008eb50c56) (w 0xe3e25684b31e66 0xf1a1d4c1dd10fd 0x417c29c8eab071e 0x30044e082a90806)) (q (w 0x88c28780030b56 0x11f45c84003842a 0x261434e8876842b 0xc2988f7e8447) (w 0x78c5cf8be68553 0x1a760018f7e871f 0xbb433d86c50ccd 0x1954611838d0f5a))))) (q (q (q (q (w 0x11f42ac84e11372 0x29644ca896f1392 0x20f40fa85bb0f42 0x25bc83185730a72) (w 0x12cc498869d204a 0x269428785ab0942 0x2e7a1c6c0030552 0x100c4428be703ba)) (q (w 0x26544e4847d0ae6 0x409429c883d12de 0xaa44d2838d0d3a 0xf2468540038006) (w 0x3b047f986348553 0x3b021c6ca591ee2 0x3b0234eca9f1a1e 0x1e165518a9f03de))) (q (q (w 0x174c11d85d51921 0x262e83a899c90c3 0x26e60ad83c91db9 0x26744298ea9050e) (w 0x214c0ea887693bf 0x3742528cf551246 0x297682b89d90d52 0x2d7e54981e3153d)) (q (w 0xc5c59b4b9f9546 0x313c6218b32975f 0x1e645938ea1188e 0x15cc31a847d1166) (w 0x40044e64bbb82ca 0x342e6ca844a9887 0x17142598c5b0b59 0x10fc6764d0f9796)))) (q (q (q (w 0xc68789c099db 0x37461c486f09b2b 0x248a72bc5a51545 0x19f20f9ca7303e6) (w 0x9042e98ac520fe 0xa1c3e54e8194ce 0x3a042ec844a9e5b 0xfca740c59d0b42)) (q (w 0x8ee120823b0bb2 0x3b0453b8f651525 0x29da120caa30c6a 0x3acc1d643f3a0a2) (w 0x3d962978a669eab 0x1a727c5cd2d1099 0x2a8c2dd87a90ede 0x102416682ed14a2))) (q (q (w 0x277c491469d8ae6 0x3d167a2891c93bf 0x29dc2dd838d0f41 0x15cc4ef838d8f0a) (w 0x29bc7b2869d0ace 0x172a34ec3a50006 0x3dc22e5cced1a1e 0x3d942d685cb0d3a)) (q (w 0xc28783a514de 0x29dc5dd8a928b97 0x17c234ec4091382 0x11bc62782ed0d36) (w 0x218462382cd08ea 0x18d453b828708fa 0x1a7434dc5671382 0x2daa34ec5cb0006)))))) (q (q (q (q (q (w 0x2b4c71c47858bc2 0x1e1434e8f7093bf 0x172e00185cb0b52 0x2a8c34eca6f1ec9) (w 0x34b23c2c3a50006 0x24a442c89c505fa 0x15cc1c6878494df 0xe361d280030d3a)) (q (w 0x172c1c68d0f14b9 0x395c1d280030d3a 0x172c1f9438d8006 0x2fe420a438d871a) (w 0x2a8c2978e808b97 0x90234ec3a50006 0x16dc20085670806 0x1a6a3c2c69d071a))) (q (q (w 0xe3400187850802 0x365234dc69d07e6 0x1a7634d869d0b6e 0x311c3c2ce3d1381) (w 0x1a6c34e83f50476 0x8ee7b8838d0006 0x10242008a510fe9 0x56c76e82870ace)) (q (w 0x14c44ce88531d52 0xaf4166438d8a72 0x1eb4552835907f6 0x1a4412783a50fda) (w 0x143c2d684b30006 0xeba34dc23b0a62 0x1e8437f88631d3a 0x3d1234ec2870f52)))) (q (q (q (w 0x29ba1e2c5bb078a 0x307c2ad47f58d3a 0x1ea437f8eb31eaa 0x1024431c7a114b2) (w 0x1a6c1e287f50ace 0x93c1e1838d0a72 0x8ec29886910a1e 0x16ea34dc5730006)) (q (w 0x1fd64b38fa10d3a 0x216452ec15b1fdd 0x16ea34ec7a10d3a 0x37d434e87f51f46) (w 0x15cc1c6869b0846 0x143c12783c30a72 0x8ec29880030d22 0x7a44a18a98871b))) (q (q (w 0xf0c4c2857310a2 0xc348850f049e 0x8ec29c882b0a62 0xe04474469b9242) (w 0x1a763d4876f189a 0xf0c2b989210b76 0xc348850f049e 0x14e4415885103d2)) (q (w 0x8ec298838d130a 0x21462118e028feb 0xe344ae89850fea 0xe36001823b0a62) (w 0x15644928ee70f39 0xdec23e83c307ea 0x26ac4188a8b09c2 0x26244b18ac5159a))))) (q (q (q (q (w 0x15cc1c68c471332 0x14d429c85310006 0x1e343ae438d8476 0xa041ac83af0cfe) (w 0x182c3158ad10efe 0x56c1e186911496 0x267c26784128f1b 0x64c07980f50f1a)) (q (w 0x79c7f787650e1e 0x20b4429892302b6 0x265c49f88a112be 0xf0c29c86910a62) (w 0x56c3218ba881eb 0x7340e78a991092 0xc9c14f809100be 0xda46ad818d05b2))) (q (q (w 0xa041ac867f09c2 0x18ac56882ed1d0a 0x292c67f860b0c4a 0x133e1e18691074a) (w 0x190e74e8fef1099 0x216c17e81f51531 0x159c52e88131092 0xf143d088630812)) (q (w 0x14e434880f5099e 0x307c82a40f58786 0x1c6452f8aad1eaa 0x100c43b81d10446) (w 0x1004429895f0ace 0x3cf2111c691105a 0x16ea267c64314ba 0x133c3d084031f32)))) (q (q (q (w 0x14c407a84230446 0x3d61e185390d22 0x248434d869d0789 0x261429c882b0786) (w 0x128425984ad01ea 0x1a44287824f0b5a 0x14c42b98003071a 0x25744c288510476)) (q (w 0x128425984ad01ea 0x143c2b985ad049e 0x8ec00186910a62 0x178462340f5871a) (w 0x14d41c680f50b52 0x16aa001c0030476 0x10ec21e8edb0a62 0xe94825800281eb))) (q (q (w 0x1d9458486348007 0x3b04549841302aa 0x2e54441422394ee 0x29644b6885f138e) (w 0x105468987650d5a 0x3c5211dc57317f2 0x2a7c1118d130d5a 0xe362b988b105da)) (q (w 0x103c76081e71029 0x3e24203838d20d2 0xc28785330b66 0x170410a438d8b5e) (w 0x1f8c2708ad316c6 0x24441ed90450e02 0x243c48b884711fa 0xbf47ca443d9206))))))))) (q (q (q (q (q (q (q (q (w 0xbf411d42238446 0x101c54f82231c32 0x101460c85b30ae6 0xe342b98003087a) (w 0x79c41f42238b5e 0x103c203823b902a 0x103c11d44cf953e 0x133c111423ba0d2)) (q (w 0x15cc001838d087a 0x103e1ed8f7e8447 0x3dfc31a8a631f29 0x554760443d94ee) (w 0x88a21eca93087a 0x40fa111c5af0a66 0x23f4488821515ce 0x240c4878917108e))) (q (q (w 0x10f42078ec0899f 0x17042678407153e 0x15cc1c682230a2a 0x88e7b890790006) (w 0xffc1c6c0031f11 0x32e2111c223081f 0x220c47c843d82aa 0x23d2267c83b10be)) (q (w 0x3b0a2d9c8370702 0x1adc42b46438ea2 0x14c4111469b908a 0x111c61142238b5e) (w 0x215428785510b56 0x1a762dd8aa28b5f 0x242c46e86ad20c9 0x3a84611478d8006)))) (q (q (q (w 0x2136202878c8feb 0x168c64588610895 0x2be440448518b3e 0x6fa404c4d5037e) (w 0x1cac21448a195f2 0x12fc692810b099a 0x1c843c185cb1842 0x16ec3d487a10ede)) (q (w 0x23b4444808f103a 0x12fc0838c3c8853 0x138439087831842 0x16ec6a787a90f42) (w 0x159c047863508fa 0x2a8c53b8a930ae6 0x21343c68851080e 0x14e42d7472b8446))) (q (q (w 0x88c428872b0b5f 0x308c7b8472b909a 0x2a8a395c72b1312 0x101c7ce478d90a2) (w 0x1e342038b5e9313 0x213439580031f12 0x213442885af0446 0x1e364e0872b8446)) (q (w 0x242445883171bd1 0xc4818fbd0b56 0x1cac3d685150446 0x419c46e484d880a) (w 0x298e20389978006 0x36fc6578a430fed 0x199c3d48cdf0e42 0x14e436285bb1f2e))))) (q (q (q (q (w 0x353c27086850cf6 0x1eb44dd847d09aa 0x15cc2b38eab1822 0x16ac25984471ac6) (w 0x14543c689970a62 0x2134531872b0f5a 0x37740f190708ccf 0x14c43338c11201a)) (q (w 0x417c531872b0f1a 0x1cae20786678e56 0x37aa2d7c8510b5d 0x14c448485ab1e66) (w 0x16bc3d6851507fe 0x88c39580030802 0x17ec34445af8cce 0x2c9c3f182150da6))) (q (q (w 0xf643cc8a590df6 0x18cc23e87010ab2 0x26ac49289af136a 0x199e2e98e828bf7) (w 0x29dc7bf85fb1d05 0x2d8c27085db0ae6 0x8aa2cfc59f0cce 0x167c6b245fb82de)) (q (w 0x24422cfc2230b5e 0x2cfa324c9030c92 0x26744cf821515ce 0x11f44824667934a) (w 0x259c79c861a8d13 0x1f2c836472b92de 0x1f2e4048cae8f1b 0x202623082570be5)))) (q (q (q (w 0x16bc00184050c91 0x22fa426c59f0a62 0x209c0fa885198da 0x257c48e896911ca) (w 0x8543db8a1c924b 0x2674491899f0e3e 0x5cc2fd47b7934a 0x1a2634484be8bf7)) (q (w 0x1e0c344808f1c85 0x11343db85bb0f42 0x4b47d38527039e 0x1e1c1684997924a) (w 0x15346df87b70d12 0x17c45bc844d13ae 0xadc11b82590082 0xf0436282810542))) (q (q (w 0x3c19f80af0cfe 0x249420385fb132e 0x170429885730ace 0x327425a8539176e) (w 0x1f2c3db40af8ba6 0x65c060854d1b7e 0x21fa0cbc57302a2 0x3084442887d042a)) (q (w 0x1ea43d0872115a6 0x3e9c0e787b70b76 0x942b38925032e 0x30fc29381070256) (w 0x12d4057800908c2 0x21545db8539193a 0x21342e086490ba6 0x16bc111859f0a62)))))) (q (q (q (q (q (w 0x16ea057c5730006 0x26920cbc99d1316 0x3fe42dd42158ca2 0x65c23e8619042a) (w 0x1e6452c8b270f42 0x65e0a8816b0ab6 0x65c1e082810f19 0x19e42b38539124a)) (q (w 0x170432480af09c2 0x88c2cf8531109a 0x2be2b980030b5e 0x3b0a0cbc8b31209) (w 0x3e943f5876f1312 0x19e648e8969118e 0x1e1e4988ec3139d 0x147c3c6c26d0be1))) (q (q (w 0x31ac343867f0d9a 0x16ec3d4876f0f0e 0xf0c20383b31ff2 0x249433385390c0e) (w 0x3a142b383c30a72 0x192405783e707c6 0x16bc11185310b82 0x21342cf85730006)) (q (w 0x118412a85f0815f 0x190e3218b3e8ccf 0x37523dbc1f91c15 0x21dc41682fd011e) (w 0x248c475899f0e3e 0x1f2e0868c208e3f 0x22ce47a887f106e 0x16ec3d4872109a6)))) (q (q (q (w 0x22ac34448c78e3e 0x1940e7807b0e3e 0xefc1de8a351f4e 0x113428f8685067e) (w 0x159c49284071b16 0x1c7a344c5391ac6 0x248c43b882d03b6 0x16ec52d81968e3f)) (q (w 0x5440b5871f1ff2 0x101c463416b924a 0x24940b58fa7039e 0x15cc34480090ace) (w 0x14e46b184b50a62 0x3b0c59f892882d7 0x1c843f287871166 0x16ec3d487a30ede))) (q (q (w 0x159c203871f1ff2 0x5ac1e186790a72 0x2bc28a85ab0c92 0x15cc2cf8531109a) (w 0x16bc24b82230006 0x3dc42989076815f 0x16bc057895d131e 0x19220b5c40f015f)) (q (w 0x2bc0b5853107fe 0x2704057c5af0006 0x65e1cc8fd682d7 0x30420b5c53102d5) (w 0x2bc0b58eab078e 0x12b414c40af8b5e 0x1784741416b8966 0x88e11185a3015e))))) (q (q (q (q (w 0xa6611187b1015d 0x103e48686b711b9 0x88c0578c010006 0x1d1404782d0892f) (w 0x3e4c2dd87a91f06 0x416429c8eab1822 0x18ac17684070502 0x12b425985731162)) (q (w 0x167e2d5816b0ace 0x16ec17e808f1529 0x1c7c7fc90891f06 0xa0482c8eab0a72) (w 0x159c2b984070c56 0x12b425982990b3e 0x143c2d5849702d6 0x2be05782231802))) (q (q (w 0x2be05783ff092d 0x5ae001890b1eca 0x1ea41e183811dcd 0x14e42dd824f103e) (w 0x211c0f785730a1e 0x1a4447e88dd1212 0xa662d48c9c8447 0x242c0578f890446)) (q (w 0x3cda111c00302d6 0xc48180af0846 0x5ac4848223071a 0x21847b240038006) (w 0x2bc00184051382 0x88e384876882d7 0x904356840511b1 0x3dc40b58003080e)))) (q (q (q (w 0xe3620380028483 0x23c24bc4051179 0x211420388671eb2 0x239447988e911d6) (w 0x5ae0b580030482 0x316c2d085d71e25 0x2bc2e28d0f1796 0x5ae0b589c10483)) (q (w 0x167e41f81eb0fe5 0x9645218ab91075 0x203c59b832316f6 0x1ab4441808f09aa) (w 0x101c30085f11546 0x10142b38a7708ae 0x1ab46d545af8ae6 0x16a453b85af1542))) (q (q (w 0xfac5458c470b4a 0x16be00180af02d6 0x153c1a485370851 0x2cdc19188670c8e) (w 0x311c28c84071666 0x1fdc2ed83eb1516 0x23ac202856709aa 0x11f468085730b4a)) (q (w 0x23a447288eb11e6 0x5ac00185a50b5e 0x311c3c289c1015e 0x5ac00183eb1516) (w 0x78c4414429815e 0x78c43345af9346 0x16bc35685e191d6 0x16942148003080e))))))) (q (q (q (q (q (q (w 0x5ae54f80af02d6 0x5aa214c7210f7d 0x21f20b5c00307fe 0x9cc28946499036) (w 0x19e658b8d808a27 0x368a344c4050005 0x2a943f3860b1c52 0x19e238fc7ed0f5a)) (q (w 0x3b4c13c89250192 0x8642b386071b46 0xf947cf8cce8cf3 0xecc552478587d2) (w 0x1c7c3c286790f5a 0xf941f484b5071a 0x143c12785ad0dc2 0x1a4400185732082))) (q (q (w 0x1a24057816b0a62 0x1a267428fac8cf3 0x19e60b585390cf1 0x370238fc53102d5) (w 0x275c7108e0f1532 0x29cc5544785924a 0x23ac491899b049a 0x11e43c2424d93ae)) (q (w 0x212471d886a8f0b 0xf1454c87a91242 0x3244eb8dbf049a 0x144c3c28da304f2) (w 0xe3452882191a3e 0xfa425a8e850a72 0x16b41e186e107ca 0x159c38f850f049e)))) (q (q (q (w 0x1a440018573080a 0x5ac33c85610482 0x90600183ff015e 0x9041f58a8b0531) (w 0xe057800302d6 0x4c00b86ad1115 0x19ec3488955001a 0xc21b843501ea)) (q (w 0x2be3f8859e8007 0x3d635686b313a1 0x23dc0b5c6a711f1 0x1d7c675424181ea) (w 0x14c44bf424d875a 0xe3621b8fe08533 0x2e9434886450896 0x3b443343c594ea))) (q (q (w 0x3a847e240ed821e 0xf32289c531168a 0x1a547b345618636 0x18f45f7459f915a) (w 0x22b42e98b5a8b5b 0xe342ce85a10b1e 0x24322cec5310d22 0x112a31ec85707a6)) (q (w 0x38dc42346799162 0x1b864838903121e 0x144a38fc1871669 0x3b9440045139726) (w 0x1e1e04181c08f0b 0x36423d8c0810381 0x120c64e47f193de 0x3d43f889511362))))) (q (q (q (q (w 0x1fc64df8ed108b6 0x20340868309157d 0x362c6a6809f1c66 0x7d41c089cb0656) (w 0x20e4646848500f6 0x14e464e89a1155e 0x3d44a889b10a62 0x1fc44df8ed108b6)) (q (w 0xcac2008d8a901b 0x25444d88c9d090a 0x1fc4406892d08b6 0x281c4df8ed101ea) (w 0x2afa3f8c9bf1da2 0x203617e8a1d0e76 0x206e04782fd1e56 0x213607a85391da1))) (q (q (w 0x2682455c3db0dad 0xdc457848c789a6 0x1cec20a48d986ea 0x3d2485cabf0e77) (w 0x2afa486ced10a62 0x206c04789cb160a 0x1fc44b589bf01ea 0x20e40ed8381021a)) (q (w 0x280c07a497f909a 0x26fc719897f0ace 0x26843f8896b0fbe 0x24344d08a2d121a) (w 0x1fc46fe47df8fe2 0x243414c89a0921b 0x17fc7d786b901ea 0x231a14cc9bf01ea)))) (q (q (q (w 0x25ac76880f50a62 0xa644e587f18fe2 0x268214cc7df125a 0x122463847df8a62) (w 0x21740b6856f193a 0x15cc2bc85891322 0x25444d889d3196e 0x1914716485d8bfe)) (q (w 0xcac2f6826b193a 0x17fc4a889b11496 0x213441c81f510ba 0x100c49684071226) (w 0x26fc14c87f11396 0x3aba463c0f51da2 0x7d442e88c71e9a 0x1024203892d1226))) (q (q (w 0x213441c8ed10806 0x1fc44e585ff0532 0x3b443ef89bf01ea 0x277465240f581ea) (w 0x27740df47df944a 0x20e60a98d8f0fe3 0x702426c153037d 0x21760408117822e)) (q (w 0x4fc25b84b30369 0x2bca09fc54b0896 0x4d2281c503019a 0x361a111ca1d0446) (w 0x34c026802104c2 0x7040df82d305a2 0x231e1a887210e8a 0x34c010804d0de9)))))) (q (q (q (q (q (w 0x30840df82d305a2 0x86047871713ee 0x1363f682c11725 0x104a134c2690f69) (w 0xb4e3b78415118e 0x42409a80cd0379 0x3d607a88f6819b 0x322463cf0b0355)) (q (w 0x1cc0a4c1ad0292 0x1a40b481ac91ef 0x244e39081c0921b 0x2d9a309c2390c25) (w 0x1d045ef82d50496 0x1c7417882f714be 0x2047708ee30e32 0x11dc02042f1850e))) (q (q (w 0x24b61c0841085ef 0x2dba4a8c3db1d85 0xbfc4ed496b88de 0x262616180c892ff) (w 0x26460bf80e71c19 0x22424cbc47b0abd 0x26224d0c12b0252 0x1e5c2af4989857a)) (q (w 0x26c62ff8c968f2f 0x371a4e5c4ad0931 0x2f624e8c2a1182a 0x2f924e9cae51b72) (w 0x276e6dd844b0fda 0xe124f7c5ff1d99 0x18c25c438597f2 0x10142b34a2d80aa)))) (q (q (q (w 0x191431c8b5094b7 0x11ec0a88b7e94c7 0x29be53885691ae6 0x32c253ac151037d) (w 0x1e5c5124a958c8e 0x2cf42074aa182ca 0x2b9e44a844a959b 0x1ba2578c4ad179d)) (q (w 0x191c58c82f30572 0x97e0ed825e95e7 0x6fa57cc51b0379 0x21ca584c8730f0a) (w 0xc1e1838045080e 0xc1c48f83ff0089 0x2c5e2d18f1c860f 0x16ea58cc4070089))) (q (q (w 0x328c77b4b3d8af2 0x3944063807305da 0x2cf42b98983036a 0x24e46da89730b76) (w 0xedc0bb897112ee 0x1df4015803b046e 0x6f438b87a10eca 0x54458c8873020e)) (q (w 0x1141ff891f060e 0xe7c5174b45827a 0x2cf46da897296bf 0x1e8418389771272) (w 0x5dc4b8871716cf 0xac436c4b6f808a 0x348c11783d90826 0x12c3b787e50de6))))) (q (q (q (q (w 0x15e45ce87a90f46 0x29642df8973167a 0x2d7c0a7819d16ce 0x2dbc0df81bd0226) (w 0x24dc44d8975123e 0x54458c8873060e 0xec12e88e70036 0x5dc4b88b450efa)) (q (w 0x113c0644b6f808a 0x256c5bcc4d312fa 0x354404c8973172b 0x2ba25d4c9771272) (w 0x151465189730c8a 0x200451789771272 0x66411c8ba915d3 0x2d7c0a7819d0dd2))) (q (q (w 0x260c3be803b168a 0x1141db83ff16de 0x67457486e89753 0xec5a28b5f029e) (w 0x2dbc4c183b70efa 0x2ea4060804507fe 0x2d145af814f0332 0xee022877d0076)) (q (w 0xd8e36483630745 0x66444e82c10191 0x151c51742c181fa 0xb040a7813f0d93) (w 0x25dc49c851106c6 0xbb454089ea827f 0x16ec0648ca30f52 0x1b9c2b981a10b52)))) (q (q (q (w 0xc1c4bb8939027e 0x247c4b9877d0072 0x1e3c35984e2827f 0x12c369800509fe) (w 0x6f42ae87e50226 0x1c5c52c87a3037e 0x15e45b38b3d1742 0x24dc44d813f1306)) (q (w 0x25c40a88873060e 0x2c641db801b02ee 0x1143be803b11ce 0x25dc49c8d5112e6) (w 0x1e9459e40058c62 0x1b943b689830037 0xc1c1bd8363082a 0x6843744113923e))) (q (q (w 0x1c5c5b380c11306 0xc1c083802b037a 0x5dc4b8815110e6 0x1df401c8b19076e) (w 0x1bc209fc005008a 0x12c20a82b506fe 0x6fc0de8b9d0ede 0x1c5c52c87a907ae)) (q (w 0x15e45b38b3d1532 0x227437482a71306 0x4fc0a780fd033a 0x24dc44d89750226) (w 0x25c40a88873060e 0x239c58c83b702ee 0x1143be80390076 0x25dc49c8d5112e6)))))))) (q (q (q (q (q (q (w 0x322025c005123e 0xbb43be80390332 0x6766518a2e8227 0x1ec05f81a180e6) (w 0x260c5b38717037e 0x4fc0a783630dca 0x25c40a88873060e 0x24e43be803902ee)) (q (w 0x12c08982ed12ee 0x2c641db803b000a 0x1602283ff008a 0x3cea01dc7651439) (w 0x24e46a8404b87ce 0x80c002411392ee 0x113c47b819c827f 0x16ec269857312fa))) (q (q (w 0x25d449c82d30f52 0xc1c4bb89371136 0x8e408989730406 0x4fc02283ff123e) (w 0x53c07f85488583 0x80c332827b08ea 0xe7c13f437f807a 0xbb417e897d06fe)) (q (w 0xb4464895b0582 0x44c04b80990056 0x1141ff891f007a 0x370c0ce409780f6) (w 0xf410189771272 0x9fe07b81ac833b 0x16ec77c85730462 0xb4c16087a912b6)))) (q (q (q (w 0xbb418780b71192 0x24e403d8097033a 0xc1c49b889b12ea 0xf408989730406) (w 0x4fc02283ff123e 0x684060409790e6 0x67610189771272 0x25e58c8097007a)) (q (w 0x12b4160d0130895 0x3dc52a829300ca 0x1c40d581b101fe 0x25c02589771272) (w 0xdfe1018005008a 0x24e427fcbed145d 0x3f40d581af096a 0x12c1018005113a))) (q (q (w 0x161bf8045012e 0x1600280390339 0x12d403884ff1139 0x80c49c81af0356) (w 0x67602280970096 0x26601c80991729 0x25f405c803f0cf1 0x24c4ad84d316f2)) (q (w 0x1c40d8809914aa 0x3fc07b80fd113a 0x12c002813f033a 0x80c0898973012e) (w 0x1602289771272 0x23ca025ce070dc1 0x17b204bc97b0d72 0x9cc13586cd0cea))))) (q (q (q (q (w 0xcec026889d1d2a 0x2ad44be8f230782 0x11451788e70d6e 0x44e1af8e6a8133) (w 0xbec3e983771551 0x227479888010f0a 0xc1c1e18a150226 0x21cc35b8ab512fa)) (q (w 0x2c2417d8cd2827f 0x67618388010f0a 0xdde5db80eb0469 0x3c145088ef5089e) (w 0x1adc49c8151033a 0xffc48f840712fa 0xf021bfc4050ace 0xc74227833b13a2))) (q (q (w 0x25f409f8f05151e 0x28bc79189771272 0x101c4738ed10d6e 0x10142b383ff123e) (w 0x8f44e8444f808a 0xdbc16744ff880a 0x19e63b78745082a 0x186c32c85c11895)) (q (w 0x19e43df87cd0dc3 0x2a0c4be863305fa 0xadc15d8e1b1c5a 0x28bc7918307046e) (w 0xffc48f88e71da2 0xed414084050ace 0xdc439d46e5808a 0x101437289d08e77)))) (q (q (q (w 0x1b6a372c097008a 0x260a36dc5ed0b82 0x213c30383db1b46 0x200419d8005113a) (w 0xf0c414885d0782 0x104c1bd838106e2 0x28bc7918307082a 0x101c43988e71da2)) (q (w 0x10142b383ff123e 0x38c44c1478f808a 0x196444e86310c66 0x113c36d85f50c0e) (w 0xb44122807b0f0a 0x1e3c3b289f7059e 0x25c2038a2f1e46 0x19e43e687bf0dca))) (q (q (w 0xffc48f84050ace 0x113e18388e7008a 0x18cc4c183e91c35 0x28bc79186e10c62) (w 0x19e43e687bf1da2 0xffc48f84050ace 0x8dc18388e7008a 0x1b6c026897c8db7)) (q (w 0x25c5178f23089e 0x3c8c09f8098889f 0x101c4738ed1145e 0x10142b383ff123e) (w 0x213a04cc6e5008a 0x25443c28829000a 0x25d43b782d3117e 0x239c18389371136)))))) (q (q (q (q (q (w 0xffc48f840710e6 0x1602284050ace 0x1b5423583d70f69 0x143e687eb0cb2) (w 0x3244541825d0c66 0x226c34386c50d22 0x1ab47688a2f1e46 0x247c20288e70d6e)) (q (w 0x40fa09fc04507fe 0x1442785730fd6 0x120c5418cdd0ade 0x112c09f88ad0d8e) (w 0x25dc49c8d3b193e 0x3b4422782831e46 0x159c58080970132 0x1141ff891f080a))) (q (q (w 0x4fe51788e70d6e 0x13141bd807b1019 0x196423d85f50d9a 0x143df87cd1722) (w 0x101c43983070c66 0x247c20285671602 0x239c35b804507fe 0xe845ae46c7945e)) (q (w 0x192c11b8b5b1946 0x260c70d83451c3a 0x4fc2e086750d8e 0x25dc49c83c10676) (w 0x239c02283ff1da2 0x19543728097145e 0x33451b413f8132 0x3b4045822301e6)))) (q (q (q (w 0xdec1cf880d1052 0x213c12e86070d9a 0xfa434883eb113a 0x3c8c49b897507ca) (w 0x21cc4738ed1145e 0x1c243b28717080e 0x247c1e18ec30ed2 0x10142b3830707fe)) (q (w 0x170436340f3808a 0x18cc36a86870cfa 0x1d9c3f280f31506 0x4fc1e183b31d86) (w 0xc1c04b844f0132 0x10142b38b011da2 0x1adc02283ff123e 0x1ed204cca2f11ce))) (q (q (w 0x9741eb83d908d6 0x18c47b786d50cb2 0x1f343f58cc71abe 0x1434386930896) (w 0x358c3168c9f12fa 0xe9c2e28a8f1506 0x3c8c4bb89391136 0x159c5808ed10d5a)) (q (w 0x1141ff891f080a 0x3ce51788e70d6e 0x213c82385811bb1 0x3bd452a877d02fe) (w 0x1b3c00287eb1422 0x5440ce86b71602 0xffc48f84050ace 0x2641bf8655080e))))) (q (q (q (q (w 0x3b447918a2f01e6 0x3502002c04511ce 0x1a4433f80eb0ac6 0xefc0028983068a) (w 0x28bc0798099076e 0x1602288e71da2 0x2c1404ccf2b1215 0x256c047881b12fa)) (q (w 0x21cc48f8567000a 0x11420383ff080a 0x239c5178f23060e 0x8e411e8328800b) (w 0x4fe1ca8f5281e7 0x131426384831ad5 0x88e2bd855c833b 0x152a194c23d0c9d))) (q (q (w 0x81c6da437f8a1e 0xe9e6478c32873f 0x15b216fc2df098d 0x13021dbc677077e) (w 0x704433444f895a 0x6f438381348ac7 0x34627180d701a2 0x2bd2111c15b0445)) (q (w 0x99c00e82ad06aa 0x4dc20a80cd026a 0x3b455f40cd8382 0xc041828dd084cf) (w 0x17221aac4130822 0x138e26284c708de 0x192e2b48e2f0ad9 0x1042327c1d51151)))) (q (q (q (w 0xf2c76e40cd819a 0x24bc0ea885e8ceb 0x244233bc3070d56 0x248a363c98f02ca) (w 0x13b44df46db9f1e 0x1b9617e82ce8dc3 0xa8a383c09f155d 0xbac4f082bb0c46)) (q (w 0x1df631d89da8547 0x189e37482b90c4d 0x131426380350545 0xc5c04f86650cc6) (w 0x124c14d862e806b 0x124e3f884128547 0x37523c2c43f1571 0x11dc5a6478f8702))) (w 0x23c25f47b5829e 0x1ec60ef87b08fe3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1094496220117393614),(2,1753174),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053941280395296874),(13,1932112966128984096),(16,8377647825138995449960361045000223),(17,60452784991338113027678348),(23,127008760782983),(26,1085481322133446801),(29,15200626059232449781792),(34,14362820694),(36,8117526762517664342156),(37,38884462676264130927638662805811617806),(38,136905372786861),(40,5132046387855317505098096957554844),(59,12953460790),(60,8412728729038447370434),(66,9150512881256066572303),(67,122406174417886809864421391),(68,16617053865335653605904364094353457167),(70,8929215044004330766538),(75,15705227370),(76,195614173281016867888986054670),(85,716156463526002742),(87,711654512695713825),(88,76473745596118425776169105),(102,29233222134314315883381309761762851770956257607690),(104,56162195229558589182323228187994308633),(108,52174511276858908223245567086349860904),(110,8117414157133615882380),(118,117658348617751),(120,123709823377553),(121,1080969475833340078),(122,1982578),(128,123159665287320),(130,121508719665298),(135,117657944973335),(136,8634116679520659103951),(137,136904768463029),(139,14508844018487257410486286),(159,1121529913448865973),(164,544746815925295618040519598220),(174,117570471193471488694116358),(176,9187505493130475733149),(181,16643940406),(194,981886983952629915),(195,878304192523108507),(198,9335174030106943537182),(203,7121285482350571135129),(206,69823878784447326914625678),(208,68916667798282060287844493),(211,7637843854910089724038),(217,66497856869826268782346380),(249,1008911879848984609),(256,1032515439619671655611281924127),(264,123709823328401),(266,9298240005718076661856),(272,33069976172687890742095584226902422332824149508110),(273,12765583798203610259485),(274,873790146729820294),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(285,864778000343957537),(288,2031858),(289,107214464712872),(292,2089335797133173826439968242941962),(294,309521584070553912365539541018),(295,76473561110659443088392348),(296,10847144912192706764806),(300,95668787273862),(301,126455112851590),(303,2398346975798534291481),(305,1621361843598065703),(307,4340826890175451125205040338558990),(308,297137347494716231541116469282),(319,66496823744058005826723980),(326,2150183021712667094620374800023562),(327,10994736881380184383498),(328,1441249191900184608),(332,133051511095351),(335,837765199746654346),(336,1053937981860438154),(337,1058470171138973835),(338,1053944579064422538),(340,195614173428586314130256011281),(343,136905372541104),(346,117570471175457090184601610),(351,896306371543924372040243961903),(352,4624914337871612715603280488677516),(355,138554573168781),(358,132505983795376),(361,71946493676246668789299004826024402958),(365,8707921662516351344815),(367,113812742480039),(376,145657470237971673661908501195201980801034),(377,1085496717645291693),(379,92369178402950),(380,20771479611373918284407259527203119136),(387,14362001441),(404,9335174029561348718773),(405,16242262243),(406,139103321718941),(408,11585118260682304167978),(409,199567870754848),(411,11289920813158069854226),(412,11289920815357093109778),(416,102266662445202),(417,133053390684339),(418,1139547611231649980),(419,133053390676114),(422,47688366808428672603897123629693132814),(426,7870367244415686452791706793541649),(429,512550096525354522710328467478),(433,134703060820136),(436,14631461015),(443,616567588965839938867956891782),(446,86742825904327642453377050),(447,1008927826928795800),(450,136352327991353),(454,16376553667),(455,29319845736432572427624479),(463,1026944423119003801),(467,581900735316453022437379367069),(468,8855148785700870299673),(475,9039999091788108751027),(476,337600488073151205944757994323605647114411),(477,9335115471767922434203),(482,76473745663681218024734920),(483,131956831166543),(486,9187564032778806100141),(494,11585037196439035723823),(505,136355549659233),(519,15436562490),(526,133055739748507),(529,139104932995265),(532,2973983),(540,282280555275775397087943393298),(542,10551947467966604615705),(551,121509928083654),(554,113812943519879),(561,73450914556265487358607560),(562,1035941177416278150),(563,8671005662968670707912),(569,106108710928407),(572,8596975459854200217740),(576,13282196222757367775272),(585,19647258394216945615585294),(587,12549799982),(588,981897982156300426),(589,1053955576194228362),(590,1053962173263995018),(591,1053962173398212746),(594,113813010768017),(609,986402131606552718),(612,70730204160229230425260170),(615,86447346399161059162128475),(616,123314197123836215996588038),(620,8966135553199758000274),(625,125359158321294),(634,1089990970954121427),(635,981902380739747986),(636,1089988771796639890),(637,1089990970819895442),(639,1053956124809011371),(641,16617236399593237087901235419493253126),(645,133605831123122),(649,9187564039927309656240),(650,133605831188693),(670,1026944423790395545),(678,1008911880251637793),(679,98967590600758),(688,9187564032778806239405),(689,10552249208591949676558),(691,1425454),(707,1139544311153205436),(709,8412728729038447247554),(718,1139547611231690973),(719,5050921699085469258634026959601832),(726,132506923385005),(727,9150593953745940783137),(728,1094498968963555482),(729,1080947480969355321),(732,626472924476817976968210743453),(737,194621209362531),(739,5903674262249538740366),(740,125359158288584),(741,11807033183448947097632),(752,1008893182312103969),(765,1022419930287661190),(766,13724918087124272185396),(774,5132066197314019215469570044534936),(775,1080992019110232232),(776,9150670557827942875336),(777,1117024664621220021),(787,9335115480016877224109),(788,8670987641972487217325),(790,1121530463943221474),(794,16644915306),(795,13429788193594314162220),(798,8486340029207381065789),(801,309519165923766780676683456544),(804,8634058098081557733406),(805,66499000698567076326113426),(806,1135039063399415980),(807,11806208973589243486237),(808,8855491120847081283680),(809,1135039063399170220),(819,1044962121572753543),(821,4612122900030191558685),(826,309512818472836928721450778650),(827,9150548936443780407327),(828,130868618297737561342558240),(836,76473745663674068514472104),(838,1040455772629491847),(839,282280554095039643588122443794),(845,15436316700),(846,1585403423309398048),(847,138555110105330),(848,5132063721132041249219137427275970),(849,9298280542513239957673),(850,1135043461982617780),(861,14352107383980324208694),(867,8855419042361449373723),(868,14362943641),(877,8265006119717513207839),(880,126458535796947),(882,11142342363015744405542),(885,14351864145614343323654),(886,120410415939723),(887,14499438098204019736582),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,9187505493130475708561),(893,3481969),(894,3514655),(895,3547451),(896,309519165923766794971811274812),(897,3318029),(899,1040449725315539089),(900,3449113),(901,3514649),(902,3547417),(904,3416349),(905,1032515441575152628214060523546),(906,3547421),(907,3383583),(911,986395533261389980),(912,3547423),(913,14499591230488700059682),(914,14647165183078376472610),(915,14794739135668052885538),(916,3187043),(917,896344759624742151614636867626),(918,990912328437547147),(919,3186983),(922,3350823),(924,3252579),(925,19647073926784454924361742),(927,109411771653779054783848495),(928,3481903),(929,66497856833787026402869393),(930,3547439),(931,3186995),(933,36272091640008663909163026),(934,3383607),(935,1053944571010342955),(936,3121473),(937,37782510941167466200686609),(939,1139543211507310793),(940,37781330205429361757511722),(943,3121467),(944,9298276025712023183453),(945,711649014735487006),(951,3547457),(952,851283145185796150),(953,14206428078128464511811598),(954,14942313105852063088706),(955,15052993570294320398402),(956,1035908187906162790),(957,9298276039463033086162),(958,5050916749441006070399324900663490),(959,1008905284121591904),(960,7708172341677700124820318760296474),(961,3383631),(962,1026938926030594183),(963,10551893412126692392977),(966,1044962120432033961),(967,19647073926776208520060942),(970,12802603372845937917984),(971,1292583126337929242),(973,1418702609883824188),(975,1080944184179867760),(978,3514721),(979,702641815480746012),(981,1116972981198831736),(982,15705358563),(983,29319845736439718850330655),(984,10551830369978246414353),(986,4624936620792319960538468557439124),(987,8855446074957619257501),(988,2973999),(989,2974043),(993,14020088509750865256508),(994,26296350451642499535708185),(996,1135030266030686301),(997,86441110935733452277014553),(1000,1292601819042373664),(1001,2398346971400487747601),(1002,8892375595203209781421),(1003,950357939344203914),(1004,3449209),(1005,1080977173152276544),(1007,309512515282083774287235506190),(1008,11585118278274758623261),(1010,3416445),(1011,1026919683100868776),(1014,136905372827879),(1016,12322780866295170981919),(1018,9298280541963685781725),(1020,6862837375893064073265),(1028,1040455773166362759),(1036,684627416971264024),(1037,34155069282441135797829663),(1052,160950038533970314825782403086),(1056,123708816752797),(1057,1094495670428213395),(1062,10551803340134145040398),(1064,279803768724115270662749421593),(1066,1135030266232520905),(1070,14508844018487257410486289),(1072,15504023726),(1073,7160294778276284340555670570369083),(1074,1026942225236975816),(1084,1094503917570736158),(1088,1040418382992457758),(1091,10551893412126692425745),(1093,80273610948662),(1094,837749804301860922),(1096,864771402066083904),(1098,121509928083598),(1100,927821796849270862),(1103,981883686357368922),(1104,264946977058585738679398121486),(1105,1008886590141939808),(1106,64080595611984007657504902),(1108,11806208973589243494429),(1109,14020088509750529499165),(1110,9003105606939157643476),(1112,132505983885488),(1113,708174243850270131006313193504),(1115,626472622171585122908642017474),(1116,878307482668359705),(1117,1135006073687965820),(1119,96718234826095207838384153),(1120,76473745663674071132070082),(1122,9335174022963675021472),(1123,3813551096499689358700880822673548),(1125,1139544311153000629),(1126,72846340947973834312057026),(1127,869293696008462390),(1128,1085473625149415478),(1129,1117024664487215302),(1130,136355549880497),(1131,1044962121035858055),(1132,19647258443769185967489047),(1133,133055538421906),(1147,544755581227797146908958597265),(1154,1080992560543703119),(1158,66496823753066854013345931),(1161,1950076232918024206),(1170,594278926303804284251211939887),(1174,11806208974138932199449),(1185,132505983795249),(1192,96718677764131256539545629),(1205,129207314800841),(1212,136905372278929),(1215,11142342353119804121105),(1216,139102986346675),(1220,851275448067432584),(1221,8634085138375918829601),(1224,70730241049204429214081162),(1227,1558357077607989274),(1232,7932964730244871307328),(1240,75264524660127115457077442),(1244,27808651491859996669722653),(1245,15705358442),(1247,1982694),(1248,2031846),(1253,995415378242396298),(1257,5132029055486136986701180584976588),(1259,1080969473349263407),(1260,1117024664017289336),(1262,2629919),(1263,15237497052474294886447),(1264,13892935819),(1265,109962371203209),(1266,1292568831210160160),(1267,10551947470165694996502),(1268,113813010899089),(1270,1292568830941724704),(1271,136905372786883),(1272,8264979067335235330075),(1273,1094503917638443206),(1274,1026938926232256665),(1275,3383599),(1276,2892063),(1277,13893189647),(1278,3383611),(1279,711647913545834526),(1280,1080950781651984414),(1281,1121528813869981841),(1282,1932112966128500765),(1283,127008023109834),(1284,614091710584585833374241325254),(1285,34156139382775536758947882),(1286,118211393167499),(1287,68916594069877852527411339),(1288,13892804747),(1289,129206509478030),(1290,1121528813870096557),(1291,118211392708743),(1292,1117015862554853489),(1293,9298276039463032791218),(1294,11806425149669892284448),(1295,8855419025868775497821),(1296,1121524407836917814),(1297,113812742332561),(1298,10551947470165694996494),(1299,86441775180659589822799886),(1300,932325396946477086),(1301,2031703),(1302,1062970472097210507),(1303,2031830),(1304,11142315338119512449038),(1305,8117409665079062012051),(1306,8965991420966902775942),(1307,2170465435547780508135207559380998),(1308,11806479192865622130736),(1309,102266997989522),(1310,436899193714614294),(1311,13826056343),(1312,14508844018487257410519054),(1313,10551974489564368805902),(1314,851278747542053002),(1315,139104596893867),(1316,1445688469694529562),(1317,139104396075240),(1318,1139547611231568050),(1319,19647258394216945615552526),(1320,1008911880251736097),(1321,9187505489283326247058),(1323,2892097),(1324,3383643),(1325,1531950),(1326,1022612225890252600466699935773),(1327,3416379),(1328,1002758937318736161087940681743),(1329,76473450488742895968469198),(1330,9335079445720152088721),(1331,9335079445721964413122),(1332,990912328437964954),(1333,1139531116141191322),(1334,19647110820272602746191886),(1335,344403642784541989143871934271339628847118),(1336,14765744323),(1337,1008889889078911009),(1338,1288114707726852110),(1339,16644685902),(1340,72846525446946367144100034),(1341,12885614656),(1342,14362869824),(1343,14362591262),(1345,16913186940),(1346,9335079443522806939842),(1347,136354475982944),(1348,14315123807345938333762),(1349,16980418748),(1350,136353804435486),(1352,1843353),(1353,16644292638),(1354,1139543211641249949),(1355,10670784566),(1356,3579082717203525926944),(1357,14430003350),(1358,136355683762240),(1359,16644571200),(1360,27506087995559712257204238),(1361,16644833376),(1362,1139547611231699122),(1363,1094504467595583658),(1365,309517351981630540618521763869),(1366,3416411),(1367,127008023109774),(1368,118211393167502),(1369,2744607),(1371,139104395829424),(1373,990912328639307915),(1374,1134992872366907451),(1375,19647110820264355939139598),(1376,1040449725315375251),(1377,66196252509633430609363084),(1378,16309330130),(1379,14508844000472858901004302),(1380,1562766664964194318),(1381,16174620839),(1382,91282533493061170858680334),(1383,16174882992),(1384,129206173802669),(1385,3383659),(1386,127007485706375),(1387,777497073694557694128294322202),(1388,11806208971939372072977),(1389,16174678125),(1390,118211392684167),(1391,118211392954503),(1392,267427390867211971266286649376),(1393,136352328261805),(1394,1695939),(1395,68916926133791376459448462),(1397,1135039612953886924),(1398,113809588076679),(1399,1445688469694595098),(1400,121509928083591),(1401,9335137998015013953709),(1403,11585118260681968443421),(1404,10551929468961325047834),(1405,11142315338119445266446),(1406,29319808824921777947009053),(1407,19647258394225192691040270),(1409,8265127720761850642528),(1411,1116976274834137143),(1413,9150639005139001606187),(1414,837705268711596057),(1415,990912328639144095),(1416,129207784136843),(1417,129207314800782),(1418,129207784038539),(1419,68009641239055374371422353),(1421,1121528814138876109),(1422,1080987066475610142),(1423,76472970792326687528386754),(1424,118211393175753),(1425,1026938926231920787),(1426,990912328974688403),(1427,3481963),(1428,139104060407989),(1429,11585073225236054728730),(1430,1884247),(1431,3416427),(1432,139102985756733),(1433,132506990731465),(1434,14698438810),(1435,132506654941360),(1436,1139544860908855483),(1437,106393515834313753963528209),(1438,1585335794821455904),(1439,14020088508102268911676),(1440,1026936727209050306),(1441,1094495120404332698),(1443,73450914538247790649860290),(1444,7084252354570109820987),(1445,118211594215559),(1447,113813010899103),(1448,8634067138824709456076),(1449,1026944424528675010),(1450,968389382498336903),(1451,123709823377565),(1452,69823878784448976383066262),(1453,1121521666641985730),(1454,75264635291046463315312792),(1456,120410617782426),(1457,9298276039463033012434),(1458,13356510121307851415599),(1460,139104060407869),(1461,9335137998015148163266),(1462,1035948325181448397),(1464,1013430326775750810),(1465,118211594494102),(1466,648548036309671951),(1467,783705503623798799),(1469,157786428899360),(1470,1135020364117450849),(1471,23879015370781403396653070),(1472,27808651491856696322809878),(1473,309504657042854804172140847118),(1474,123709823656081),(1475,1099011915513651410),(1476,1292566082363932698),(1477,626472924476876542457144828104),(1478,11806479192865420607517),(1479,1085497268072095913),(1480,13356005721448725102666),(1481,136905372786864),(1483,10551803340134145040406),(1484,711654513233231905),(1485,1040449725517127830),(1486,12765709902292852490266),(1487,1117015865776390177),(1488,3579082731498653351962),(1489,1139539913509396685),(1490,1139547611231781084),(1491,8412728729036769173657),(1493,139104597278893),(1494,5903665248452677296264),(1495,1085494517279613073),(1496,79172421296182),(1497,55616491349509745386070151),(1498,981886983818403975),(1499,1121529911972421813),(1500,76171514199766512648683714),(1502,8892195436922919960721),(1503,563003284097794077),(1504,129758144356491),(1505,73450914385104509913620614),(1506,37782510941170765541015584),(1507,129758143275051),(1508,1135039062526771324),(1509,601710194387062244390360170690),(1510,626467483757186866425871523994),(1511,13893189767),(1512,8634116677871190270156),(1513,15101296673),(1514,1040455773166624942),(1515,16644694215),(1516,1053962173465329862),(1517,113257281757238),(1518,563003284097728541),(1519,94904624852840169098043423),(1520,927828388281180175),(1521,76473524289237686672859340),(1523,12765561280205473407007),(1524,1058466873409683661),(1525,129206509101195),(1528,1058466323049701515),(1529,1139544312227045589),(1530,716158662817660982),(1531,626470506182420867191395434640),(1532,136349642924089),(1533,76473561164708137047490754),(1534,9335151511563212128460),(1535,123617277192009961460531234),(1537,4612172457219889520669),(1538,309517351944682983435171766286),(1539,15680295474736128606282),(1540,1630427866926506058),(1541,1121529913046376658),(1542,616566985867709920896671514656),(1543,8412701704141543784598),(1544,15436873824),(1545,123708816728209),(1547,1121529913046393045),(1549,963853886832238615),(1550,1085496717980688557),(1552,10551893420373096783894),(1554,1139540462862344379),(1555,1040449725516537879),(1556,131946697375761),(1557,1292568831210225696),(1558,1139544860908806301),(1559,9298240006267967611082),(1560,76171292834334579537576138),(1562,5132066196407620016681475903127746),(1563,12765709898993713274909),(1564,1139543212648267957),(1565,544757697290793403921059741836),(1567,118211594018951),(1568,1062978719844114637),(1569,136355549855856),(1570,3579082717203525926941),(1571,9335079443521531822237),(1572,1094495119531794579),(1575,1085494518957662409),(1576,9187573052624927908041),(1577,8966203116541158547657),(1578,132506721984657),(1579,623996742166823858302160109778),(1580,1094504467595583690),(1581,1139544311555875029),(1582,1044962121573015718),(1583,1139544311555596466),(1584,1085496717980950733),(1585,8412584596254762442891),(1586,7564079388915934544008),(1587,8892199941622528737425),(1588,990912328639144093),(1589,4612208489316651335712),(1591,3579082717203525992480),(1592,1135039612953886923),(1593,851282595832750218),(1594,1026919682631098536),(1595,127008761258150),(1596,1139540462862295195),(1597,3579082717203458818077),(1598,1135043461982617789),(1599,79172421148726),(1600,1139544311555645621),(1601,1139539913106604205),(1602,123709823656093),(1603,777500098112323837167787278395),(1604,8707921672962785788108),(1605,1135039612953878729),(1606,9187564043225576104141),(1607,8412710713539151020189),(1608,1044962122310992040),(1609,1139544862318362829),(1610,4464548965583463874585),(1612,1085496717980852429),(1613,76473745663672971553325268),(1614,1121521665970897090),(1615,1121523315976560841),(1616,8560329705974331457730),(1617,1121521665232617625),(1618,11806479192865622130720),(1619,990912328638898323),(1620,11806479192865622065184),(1621,1139547609687875765),(1622,97318457368710),(1625,113259362263094),(1626,7084346957107501006992),(1627,616566985867709920896671506464),(1628,10551785325185745502233),(1629,131947905335313),(1630,73450582456301171074187318),(1631,711652314142883979),(1632,130306826453197),(1633,129206509478086),(1634,1139539912234213546),(1635,71335294353922738880110792),(1636,1044962122311327951),(1637,1040445326933483655),(1638,129207314849999),(1640,1040451924875927757),(1642,8670987639222433071242),(1643,932356186828841099),(1644,131956428365878),(1645,74961665925842512922214550),(1646,8412701696994047139994),(1647,8892357563211104788625),(1648,129207784562827),(1649,127007486197961),(1650,1058472920723677391),(1651,95668787273871),(1652,61057653761021002545733686),(1655,10551929453568162258958),(1656,282280554205729115229634494482),(1657,837768498281513018),(1658,9298276039463032750258),(1659,132506721837225),(1660,136354475983053),(1661,1053962174002225353),(1662,103916332540050),(1664,131947905540150),(1665,8855446014478036377647),(1666,132506721837201),(1667,79171347406902),(1668,716150963417391158),(1669,4685801187413691864390696734933126),(1670,113257281404945),(1672,1094503917571096746),(1674,226505905635360),(1675,14020088505352482938909),(1676,131955220553782),(1677,131951059804214),(1678,1135020365459718241),(1680,11806479192865420779552),(1681,114859759342597481028821024),(1682,117269494144196338226946082),(1683,37781330205425513064038426),(1684,122407096840658888262115334),(1685,8412728729037172129949),(1686,3579078213603831447581),(1687,11806208973589042167833),(1688,122105197422654854925770786),(1689,123709756276893),(1690,1044962120431968431),(1691,7637596123391385321518),(1692,3579078222949680152605),(1693,16309305557),(1694,133606435250389),(1695,932356186829086859),(1696,119861130453138),(1697,120957017260086),(1698,11744493598),(1699,120960977551507),(1700,1139544860908757149),(1701,1044962122311000233),(1703,3579082731498653696032),(1704,8412728714190879137937),(1705,5111761502069282085085689812615227),(1706,7342524800849396482188),(1707,869298643206905910),(1708,139102986313901),(1710,932325396946477110),(1711,129207784546474),(1712,601709892008019873495411949762),(1713,1121529913046163637),(1715,869296444452053046),(1716,10551947455322220896270),(1718,9187564032778806075537),(1719,12987642788327559790621),(1720,5111761502066994175337067939487770),(1721,76472970792326687394119834),(1722,19647258443765338347929626),(1723,67707778714526292569571424),(1724,873796744135131270),(1725,1094498968359354514),(1726,8486470663288824971407),(1727,73450730012249808406995078),(1729,1094498968963571890),(1730,1094498968963571893),(1732,8966135553749580988562),(1733,1040455772025503878),(1734,8043645190835213647905),(1737,13356005721448725102634),(1739,279807093823562070999276314638),(1740,123155973406784),(1741,127007083511974),(1742,48060409819999336426815512),(1743,1040455773166624934),(1744,8523413693780991524998),(1745,1139547611231748280),(1746,125908511481958),(1747,118211661652110),(1748,19647258394225192691089440),(1750,1044962121573064870),(1751,1139531115805270173),(1752,1121528813870399654),(1753,1094495120404078731),(1754,8412728714191080497305),(1755,127007486189734),(1758,1008919579114479680),(1761,7563957791726800871560),(1762,1080987069697228864),(1764,116010960453811),(1765,1080987069696950302),(1766,125907906732129),(1767,131956429406262),(1769,1585335794820972573),(1771,7600923328665922953231),(1772,14631485530),(1773,131956832125040),(1774,15436333086),(1775,927828392241012766),(1776,9298140877040802078813),(1777,7084252339176946802713),(1778,1062946274384723985),(1779,8855094756801476567119),(1782,927843785403801658),(1783,9150666051479267508390),(1784,810742502202261534),(1785,1080987068757311552),(1786,1581102),(1787,1094503917571063974),(1788,1094503917638443174),(1789,995415378779332754),(1791,1139539913509134509),(1792,9298140884736309698590),(1794,1080983771161567322),(1796,411078048925814595148352666896638757109794),(1797,131956429406352),(1798,8634062630277010899082),(1800,981863890114265167),(1801,1044931877083406390),(1802,927825093706129432),(1803,1117005966950203489),(1805,1139547611231781052),(1807,8855491084563197567006),(1809,8855419025868774957083),(1810,1139547611231772903),(1811,990912328102027403),(1813,1116971880479072335),(1814,1121528814205984944),(1818,1271288134118283426971757827006145081196797986),(1820,13355929156955920621615),(1822,133606435250377),(1823,8302021236950171861131),(1824,10603913246),(1825,1080950778497720350),(1826,1121523315976298665),(1827,8117274542246028476477),(1828,614090803705735664516096958635),(1829,65894353330339971014918343),(1830,2842927),(1831,7121294485151041167390),(1833,9187347845151808798750),(1834,1058472916629209118),(1836,136905372336297),(1837,1117005965339402257),(1838,15099936792),(1839,1117018067014615234),(1840,193528878342176),(1841,1035951067181662287),(1842,72542670345256614331424798),(1843,8707921672960638042284),(1844,73450951463264431780536494),(1846,9298240006267967209642),(1847,76473561092630749182853276),(1848,1116991675178483832),(1849,12765628834200420999194),(1850,13355924648408021327914),(1851,1135039612953886861),(1852,129207314800775),(1853,139104395591853),(1854,711653963477475462),(1855,37783211917454912755327005),(1857,8412728729038178762909),(1858,124806650757288),(1859,1026919682631073959),(1860,9150566931049000927325),(1861,1099011914909573335),(1862,1012654900665982928595003260938),(1863,990912328102273181),(1864,8412710711340798935190),(1865,132504909906093),(1866,132506654736553),(1867,132506654875817),(1868,9187577554575019221164),(1869,810742502202212376),(1871,927840490828922958),(1872,1974501),(1873,126453636219014),(1874,76473450448206100000424112),(1875,1884355),(1876,8265123242997524987979),(1877,15436726350),(1878,86446239585456102966550542),(1879,9187564043226314031272),(1880,264946977058585753522872246294),(1882,1008893188151312417),(1883,225322920576877649162462814222),(1884,1035926881885814886),(1885,225322920576877649162462814225),(1886,8966144560948835467414),(1887,1094502817254269082),(1888,16644276252),(1889,11806425149670160719904),(1890,11806208974138932191257),(1891,106115288629401),(1892,8265069139324829949967),(1893,23878056036510077672480790),(1894,15571148995),(1895,2398328957001978265617),(1898,7563885732482690171016),(1899,720655664502898737),(1900,102266662445195),(1901,138555110088899),(1902,27808651491857247890653210),(1903,76171182140358783877128334),(1904,86441553675605619815735313),(1908,122408351372412926619615298),(1909,123315045737123898500702274),(1910,222109000056931),(1911,56825306493165181198278795),(1912,76472675437228434505547921),(1913,1094495670428459155),(1914,127007485730951),(1917,1058466873409659027),(1918,6235720156976579199116),(1919,8560329705971848167591),(1920,37783396411922745173442592),(1921,1121530463808970936),(1923,9187573052624927580329),(1924,6973648470568407777420),(1926,1103507265045233832),(1927,1085496716705767594),(1928,139103321694361),(1929,73450914551760238329561282),(1931,8117490741419173060748),(1932,136905372786797),(1933,837719562094108699),(1934,66498483964537087903039633),(1935,66196547657538609962229900),(1936,113812742463655),(1937,1884374),(1938,76472675473257231524511897),(1939,626468994619191869697254850716),(1940,1139543211708489904),(1941,23878388113937700028153887),(1942,264948790484262719457119920175),(1943,15503745198),(1944,132506654679185),(1946,864776900026572833),(1951,1080977172749623354),(1952,1121530463137374361),(1953,1080962878159519856),(1955,9298212975316300472413),(1956,41875144472763757057525538908229812372),(1957,71032804635587153011163306),(1959,1139547611097522381),(1960,626468692683038006252437831874),(1963,8043645193034236928064),(1964,32342344752912628957028366),(1965,12765628834200420605963),(1966,1049464069583937707),(1967,15435980854),(1968,1884275),(1969,5801308950768048777592174132060182),(1970,9335079445721964536002),(1972,8892353066758370107560),(1973,76473745618639724662497469),(1974,1116991675178483767),(1975,1067478468093370536),(1976,16644784218),(1977,9335169500120178032760),(1978,9335151511563211907253),(1979,74962256293718159831400582),(1980,73450656238788712510881960),(1981,6369300612288459074867893543829551),(1982,8855491099955487432747),(1983,16913465468),(1984,10551974491763392094230),(1985,15771877406),(1986,129207985717422),(1987,136351924568119),(1988,16644522042),(1989,510078447871619864547312492592),(1990,8855301930079440609313),(1993,711652310518341665),(1994,16644964464),(1995,15436283928),(1996,711654513232846881),(1997,9298239962829606887517),(2002,940910601039015841510602686524),(2004,869295894763380881),(2005,8043649714780571410522),(2008,76473450479738993235148974),(2009,9187559540726467059880),(2010,66800715464475091397607563),(2011,72846414748459278966317232),(2012,596757829619378413292070903953),(2013,113812742217867),(2015,1117015866649149592),(2016,127008023109827),(2017,9298212957725321977899),(2018,9187505493132153839819),(2019,136355548913776),(2020,7121285486749087408273),(2021,1058470170803527819),(2022,8043618171433854951451),(2023,1035941171577012321),(2024,1053955570086527073),(2025,7121222423158084190348),(2026,581900130890490747562029564038),(2028,8966104026349407748235),(2029,136353804320784),(2033,1008889886998650904),(2034,9297870667660967288857),(2035,67706967192906584519057504),(2036,8412728729038447198361),(2037,8264843959342521901081),(2038,15237573604870793191453),(2040,1094495670428688586),(2042,18943669410329915909079727572120764447),(2043,76171182131329593450250374),(2044,864778000075071521),(2045,7084387477404552478753),(2046,4612208489316584226848),(2047,129206508986507),(2049,55616380669045303061651592),(2050,1139544310817661106),(2051,56825306493165181198278796),(2053,1139531116342124698),(2054,8486367051903113371681),(2055,856725237389638869256136818714),(2056,58034269170230913495998497),(2057,7416311777693990502540),(2058,120410416210059),(2059,614091710621479301175191879814),(2060,74962293200719308108980422),(2061,1302574),(2062,7084401006901038776476),(2063,133605830647955),(2064,16913318012),(2065,47153494035810483368894497),(2069,8634067138824709456011),(2070,76473561160204537420161218),(2071,13577312604388730609711),(2072,990912328303599755),(2073,8412728727938667241675),(2074,8670996659068017959115),(2075,13355924648406880313391),(2076,932347389125427371),(2077,702645114417717281),(2080,136904567160984),(2081,75264524642109967228846274),(2084,1121528813870399662),(2085,16309051578),(2086,954879131560116373),(2087,76473450479738995181469900),(2090,12765561280206010277919),(2092,15436611648),(2093,37782879758955350617096239),(2094,1135030265225281660),(2095,15436824666),(2103,309517351981630540618521722909),(2105,1035933477612822561),(2114,710651029405472784137509625887),(2115,9187505493130476003485),(2116,16108011632),(2117,9664520208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a400c20f0191 0x20ca406c30913ca 0x20ce43d899b03ba 0x20b443b81db0db5) (w 0x1ac407a46db9ff2 0x21ce0fa8e14909f 0x1fc244dce0110ed 0x214a44ecc211566)) (q (w 0x26744d2895f1556 0x23263e48909130a 0x30da473cae51269 0x296438b815515f2) (w 0x242c43c8e1e9217 0x1d943b387e50db2 0x1b6243cc581109e 0x21ec1ed88791e32))) (q (q (w 0x242c3f2888310d6 0x1aac35a87650ece 0x222439348798b02 0x14142e885fd0f9e) (w 0x22ac69186d90566 0x1c3c3f181950326 0x1ae472081551216 0x9942c086ab0d62)) (q (w 0x237c5c683db0826 0x1eba0cac6b910f2 0xd340df42b38af2 0x2cf4475450582ca) (w 0x137402688f48ba3 0x3c0c29f83a08bfb 0x8dc11e8d6d0d26 0x15e43d485ba8e1f)))) (q (q (q (w 0x6c444a85aa8e4f 0xe2c40e82030a7e 0x21c4728351045e 0x159c2698a1d1d86) (w 0x5440af807b080a 0x1dbc39081bd0382 0x1c438788f50e4e 0x1b3c2a985fd0fee)) (q (w 0x23e443382a7109e 0x3c8c44488e10d56 0xf9c47188ed0a32 0x23ac53d8195108a) (w 0xbd416945ab8d72 0x101469186f10ace 0x6ec3b787e50dd6 0x2e843d487a3009e))) (q (q (w 0x46428d85bb1a9e 0x23ac2bc85ab022a 0x238443382a714f6 0x13e35c88ed1112) (w 0x81c08cc8e302c1 0x1464433823f021e 0x146e35586b911f2 0x10145bb820b0231)) (q (w 0x11ac134423f847e 0xa3c31982698cb2 0x1cc439b82510002 0xf5c13087230e4a) (w 0x28747618117158e 0x1d9438e86fb05fa 0x296c000c1c10e2e 0x13447a851b047e))))) (q (q (q (q (w 0x211479188ed009e 0xa9c43388f91112 0x1aac35a86b90a32 0x99a027ca7b032a) (w 0x1a54781837b072e 0x1514076851c847f 0x18c430c86d30aaa 0x113459e88eb0fda)) (q (w 0x9ac78185f10d0e 0x1fac11f8f7904e6 0xb4c3c987a90f7e 0x154c2ff866505da) (w 0x238435588f910ce 0x170447688ef1112 0x3c8c42785c511e6 0x43a11fc6b90a32))) (q (q (w 0xa0c0b08001040e 0x1efc3938d9311d6 0x8fc47a82fd05a6 0x213c2e085c511e6) (w 0x1aac47c88670d6a 0x1464791888911c2 0x1ae447188ed11de 0x41ec8a4e847f)) (q (w 0x1c9c4758a9101da 0x219c35a82fd05a6 0x146444488e10d56 0x23d2000c6b911da) (w 0x159c11f80012092 0x3c8c35588f9080a 0x2dda000c6b90a32 0x8fe3038cf712f2)))) (q (q (q (w 0x28dc69481150379 0xf5c1ec8e09045e 0x1dbc3a287210826 0x1c9c37c88ea84cf) (w 0x213c6fc88f304ce 0x238435588f90d6a 0x238c47688ef1112 0x3c8c35c88f505fa)) (q (w 0x82c063428f8a32 0x1ad4133872711d6 0x1ae4476888911c2 0x12cc723426785fa) (w 0x5bc070844b058e 0x1a142858cc71b52 0x327c140829d044e 0x25c2e28e6d1786))) (q (q (w 0x9ac12a826f04ce 0xbf4472828f048a 0x159c5bb808f0116 0x181c11f88f5080a) (w 0x23e442786cf04ba 0x23bc28c8f230d56 0x8fe03d86b911c6 0x13dc22f84450991)) (q (w 0x9760b9816f0bf6 0x239412e84ff0781 0xcec03d8567011e 0x10146b185c5176e) (w 0x411f854f0ee2 0x219c47c88451e46 0x154c35586b90a32 0x29ec0ca804f109e)))))) (q (q (q (q (q (w 0x253a000c6b911ba 0x2e4c47a404f93de 0x9760748226847f 0x33da133c31b1d3d) (w 0xc4474a428f8c16 0x29c22e84c2854f 0x11042728d72858f 0x30c01c82188993)) (q (w 0x175c7b744e5818a 0x1a5c274867e89ff 0x69e7dd81a68a37 0x294228ece391389) (w 0xe642124555a016 0x74c3fd45ab863e 0x2be057884910d6 0x175e11d854514a1))) (q (q (w 0xa622fdcfe90b7d 0x1a4433d42998d66 0x83e10785aa8bfb 0x24322d5c44517c5) (w 0x82c58b46d383f2 0x111e223902c8e1f 0x41ba392cabb2055 0x27bc4d847318b02)) (q (w 0x1e4e00789908e6f 0x13223c7c1db0f1d 0x3b3465044498892 0x1f3e0db8f628993) (w 0x20e2146c21f0519 0x1c0d3483983aa 0x213e32286e8834f 0x46243cc20311ed)))) (q (q (q (w 0x10ec223411991de 0x110e22187848877 0x882223c9ef2085 0xbec249422182ca) (w 0x23c2b344938102 0x225630387ac8f0b 0x3a12455c5471715 0x386a47bc3e907ca)) (q (w 0x15b2485c6e70966 0x1b7636f86dd18f2 0x8aa36fc8f70dcd 0x3af4293817908c2) (w 0x2aba486c4ed1fb2 0x15f43ba491f80f6 0xc371457d8afe 0xfbe1f788ca8aff))) (q (q (w 0x1c7c59a81a314e1 0x1dd67fd89088347 0x232e7cc8feb1059 0x1f9a099c1330325) (w 0x2b242ad49359302 0xf2c8428a269273 0x198c7ae865c92b7 0x23a24b8cd5f0c76)) (q (w 0x6d24bac82b021a 0x14e0c5818500a6 0x39ca0c2cf49035d 0x422c403497b82ca) (w 0x260e76c829e900f 0x26467568fcd037d 0x26c6278833f0d09 0x1cfa4e8c05d093d))))) (q (q (q (q (w 0x1f9a4edc3dd1662 0x2a941a28ba5058a 0x73c0d88a5093cb 0x16be2d7892e93d7) (w 0x23d449583831399 0x27364b8904e8707 0x29da52ac0c31c15 0x14443524a7b89a6)) (q (w 0xd141628ba49503 0x18d423e8618951f 0x97a554cf7114ee 0x15ec1c74aab8796) (w 0x2ad609090029567 0x25ba55ccec910ed 0x23c4b44abb8af2 0x105454f4ac990fe))) (q (q (w 0x248a572c7a90ede 0x3dcc3734ae99556 0x1a644ea4af593aa 0x3b842b34af98d2a) (w 0xc9418a8807081e 0x4840774b019e06 0x211c1ed8916960b 0x1a646a44847957a)) (q (w 0x14e02981ae9613 0x1f0a55dcabb12b9 0x264c4ea89150796 0x13fc3174b17925e) (w 0x5e444844ff8c4a 0x18fc64e4b1982f6 0x141c02f808d0c56 0x17e24a85690ade)))) (q (q (q (w 0x18fc3748c730c55 0x17e2cb805f0912 0x40e2046c50f1199 0x7ac40248cd85b6) (w 0x201679a88531246 0x18b2598c2ed18f5 0x2d3627f8b458d2a 0x2d7e07580e91499)) (q (w 0x26041c68b410cfd 0x142c452438d8d32 0x2c74280150486 0x2e1c680110fce) (w 0x16ea1c6c0951c15 0x32744e048a59dd6 0x1eb45b3c4891683 0x5441d6832f1b06))) (q (q (w 0x251c4d48ff10ada 0x2d845a04b6f89da 0x19fc19783ad02a2 0x2dbc2b986d70d0e) (w 0x297c4a389a909da 0x213c2254b6f8fca 0x1d7c1d7484f988e 0x304c5a9475f8db2)) (q (w 0x29fc2988a9296f3 0x2e562ff808c9717 0x2cca5d4c2e10acd 0x3b1441d4b338c8e) (w 0xe044904bbb925e 0x77c4064bc39056 0x2f8e06f81ac901b 0x25525f2cf1b11d1))))))) (q (q (q (q (q (q (w 0x2d0c0014bed8d56 0x30060048d7e97df 0x2cd4609cb611939 0x128c2548618982b) (w 0x12a632086268947 0x112a313c4450ef9 0x171480f42af855e 0xf24524864e8c83)) (q (w 0x29260ef84928efb 0x161a033c4ab00cd 0x277c3b244ab8b4e 0x18c420a85670b0f) (w 0x170417682dd03ea 0x271c4d1865d0be2 0x14bc3008c4f159e 0x12ac427845718a6))) (q (q (w 0xf241e5885f13aa 0x24bc1e189b512aa 0x277e50380028b4f 0x19143748597095a) (w 0x307e5e880029833 0x307c2768b4b04b1 0xb7474286990dce 0x2b3c59985f11596)) (q (w 0x2dac22b8601189e 0x115e5458c190896 0x412c545c4051b15 0x115c21b800d0862) (w 0x39d433c87be88af 0x23ec4e4896f03ea 0x3da2567c83d1f86 0x2b3c4ca4b339d2e)))) (q (q (q (w 0x105451c8774959f 0x214e0f388529473 0x3066666896b0895 0xeba236c46d0a05) (w 0x34ac5ab45038f36 0x2d5e2768c3e8f37 0x307e31c8c41209d 0x36c4716826b1d5d)) (q (w 0x328c5ad8b5c9847 0x34f47894c338d22 0x30f623e8edc986f 0x310604a81230399) (w 0x1a408183650361 0x2041694c4b801e 0xf6c42b4c4d85f6 0xac5764c539386))) (q (q (w 0x20ec0ed888295db 0x242e348890a98db 0xff2639cb2d0089 0x121466a49899312) (w 0xb2425981b098f3 0x7543d3407580ea 0x1ac4f0806483ab 0xb260498a11090e)) (q (w 0x32920eac1d51121 0x1a9c42f4aef95de 0x325e7b285be98f7 0x1eb4650cf6b1d31) (w 0x326c21d86e71756 0x2d6c29d86910b42 0x1a9c08583909757 0x1c8c34786f30eaa))))) (q (q (q (q (w 0xe4606a834b045e 0x4743188e2d1659 0xd4c69788f90daa 0x1bbc37883550e0a) (w 0x222447683cb0dd6 0xc0418282ed11c2 0x96c72c89c086a7 0x4540228add155e)) (q (w 0x23943b287e306a6 0x20c03f89fd05d6 0xe445c183ad00f6 0x159c1d282810516) (w 0x222447683cb0926 0xc0418282ed11c2 0x2abc29c89c084b7 0x4540848045103a))) (q (q (w 0x1ec03e807f06a6 0x1f8c44381bf11ca 0x1d744fe86fd0eca 0xf2c1d2825b075e) (w 0xcdc358811c84b7 0x1bbc1c587490e0a 0x3541a583910de6 0x27f40df83ad00fe)) (q (w 0x1d9414582850e2e 0xf2c12d84131a4e 0x476470888911da 0x197c18683110a9d) (w 0xd241a786d50c62 0x28ac59683370bfe 0x265c262425b8d62 0x1a146c184e120be)))) (q (q (q (w 0x11455787ad137e 0x1d2a12dc32f04b6 0x140418486590d7e 0x18cc59f86d50cde) (w 0x1bcc3a4825b11ea 0x1ec03e807f01aa 0x221c0df83ad11ca 0x27f452c87e50df6)) (q (w 0x1d943b3876b0e2e 0x124c2b38615074a 0x1f647088890796 0x1044184811d11e9) (w 0x1f61e5807d1952 0x19a47b08b930481 0x1a1c30b86d480ff 0x362482f867d0abe))) (q (q (w 0x3d45c987ad1e46 0xbaa06ac61500fe 0x1c944458257187e 0x15cc2af88e909da) (w 0x1b0436a86d70c2e 0x35447c8a2f1382 0x3d419b80cb01b6 0x1bc447a874700fe)) (q (w 0xd2c17683050612 0x10441408285065e 0x1d941d783ad1952 0x1c5c52f8aad0fca) (w 0x222403e81bd0e32 0x159c30a83a511da 0x6f203ec3cb0926 0xf2c03e837d11b2)))))) (q (q (q (q (q (w 0x4ac09487aa80fb 0x5e40be8d8880ff 0x35ea06acebd121a 0x3e5208ec4ed080e) (w 0x1420888bf0b4e 0x270435980f50d72 0x203a12dc6ad125e 0x7c4551885f16f2)) (q (w 0x96c175c1f503ce 0xe1430f87bf0ede 0x100c2b38b0b125e 0x170420389150812) (w 0x11ec24a89c7023a 0x1fc41d817b0ae2 0x13b406a81250252 0x1acc07a86b9000a))) (q (q (w 0x1ab44da89551382 0x1ae4175800480ff 0x47635689b512aa 0xbae0b480910399) (w 0x1eac07b8f1d13e9 0xbac4da89551882 0x3b544fa4337824a 0xd260b387ab0072)) (q (w 0x255400183370392 0x7dc40782eb136a 0x2a4455181ef10be 0x47441d812500fe) (w 0x73c3568403125e 0x1acc07a86b9000a 0xd3e04e8aae8697 0x2a8c0fb880f0696)))) (q (q (q (w 0x1408e883b1522 0x100c49789c10d72 0x1a1c58b411d8d5a 0x3e5452e87e5156e) (w 0xbb417e87a10f46 0x15ec1e48d2d0b76 0x72419b8ec113ea 0x101c48a8f7112aa)) (q (w 0x100c49784090ace 0xc5488aa3023a 0x270435689b5069e 0x3d435c800500fe) (w 0x2c2c61e43378d66 0x1eaa1a5c915138e 0xd2c32085c51622 0x3b045da857b0792))) (q (q (w 0x3dc44e086b301ea 0xd2e0a886ad122a 0x7341a582eb0691 0x25541a7896d066e) (w 0x24bc2048407136a 0x2a4455186ad0806 0x1fc35c8005024a 0x2abc72d43379382)) (q (w 0x270435c80050392 0x3e521a4c6ad101e 0x3dfc1e184dd08ae 0x271c585905b15fe) (w 0x1acc07a86b9000a 0xbec35689151382 0xbc056434b8ace 0xd2c2e28b1517aa))))) (q (q (q (q (w 0x203c1a481cd00f6 0x27045488aa3066e 0x100c4978409080e 0x3d4296811d0d5a) (w 0x1ae400281250d66 0x2abc70b8aa2866f 0xcdc0e281ff03fa 0x1ab44e086b9000a)) (q (w 0x34ec71e855083fb 0x276a0ffc5b70b8a 0x416c1678f7f06e6 0x34941988636866f) (w 0x1ce439482fd0f82 0x1cfc2e183370562 0x7fc4e38b0b1cea 0x26cc4e086b70996))) (q (q (w 0x27dc4978f71116a 0x96c3b28ad313fa 0x10242b3811d070a 0x20ec20389150806) (w 0xc356896d03fa 0x3d435c800500fe 0x3c440741ff8d66 0x271c585833705f6)) (q (w 0x27dc497807f1ee2 0x96c3b28ad313fa 0x10242b3811d070a 0x20ec20389150806) (w 0x3d2a158c6ad03fa 0xb44122828118ee 0x203c04282fb14da 0xac42e28d3b01e2)))) (q (q (q (w 0x25b400181ff1546 0x3d435c8005155e 0x26d44aa89c10d66 0x1d944fb892f00fe) (w 0x159c08e838504b6 0x101c48a84030812 0x21635681fd1076 0x7fe6c585251af5)) (q (w 0xdcc7ca85a70755 0x2c2c51882d505fa 0x3d435c8005138e 0x159c48a89c10d66) (w 0x1542158c6ad125e 0x38f400180ad01e2 0x2c5469d8bd5005e 0x21403d82b10b8a))) (q (q (w 0x96c3b289f713fa 0x4740fe883b070a 0x102420189150ace 0x3d435c8005080e) (w 0x1fc35689c10d66 0x21652b8ca480ff 0x476356807f1105 0x30520fec5311c15)) (q (w 0x71e27680d5038e 0x7e478183610369 0x1cc442481130d2a 0xa1c82d8e851cee) (w 0xc7418b85672092 0xbb42ff8323064a 0x1425d85530006 0x96e35980f50d72)))))))) (q (q (q (q (q (q (q (w 0x1d1451884031bad 0xa1c82d8e750f7e 0x170412d82ed0976 0x412212dc4090ace) (w 0x96e12d82b18812 0x159c82485c1159d 0x347419283171262 0xe9430a825b134a)) (q (w 0xf1417685390a62 0x3d425d85530006 0x1429a852b0d66 0xac212dc07f0d72) (w 0x32b2158c9c90b8a 0x27cc6fc840908c2 0x262c5e28928866f 0xc6c00c4349933a))) (q (q (w 0xac41a48e97027e 0x154c00183c504b6 0x14ac29c85350a62 0x1fc2ff833705da) (w 0x1ae400286b301ea 0x26ac0e340198976 0x2b140e3425b931a 0x2cec40141c789da)) (q (w 0x159c3b683170f4a 0x24846c6905b1952 0xc6c44f42b185da 0x26541588e97027e) (w 0x71c0018985078a 0x14c425d801904b6 0xcdc29585390a6a 0x1acc07a807f0bfe)))) (q (q (q (w 0x99a00cc6b9000a 0x96e2ff8e97027e 0x96c48e81f51789 0x2344ae83c512de) (w 0x258c4af8827038e 0x14e429a853113de 0x71e2ff82ed0a56 0x27bc6468da51939)) (q (w 0x71e0e38b9284b7 0x96c0e380191725 0x3d435c80050d6e 0x36c200cc07f0d66) (w 0x102a0e3ce871d0a 0x4fc599425b874a 0x645c985ff04b6 0x17b212dc6b301ea))) (q (q (w 0x2e4c2ff825b1dfe 0x99e28f8d3484b7 0x1a5478183570cfe 0xc3418a9041038e) (w 0x2e4c29c825b0622 0x3d435c80050bfe 0x15cc34e425b8d66 0x3dc45b0856d16a6)) (q (w 0x1db40a881650f4a 0x1ae40028ca900fa 0x77c35689b512aa 0x260428784568563) (w 0x2be433f833d19fa 0x39c449782b11efe 0xc441868315101e 0x3d435c8005062e))))) (q (q (q (q (w 0x96c44183a50d66 0xac617680190d5a 0x39c422b850f07dd 0x102c190831b0832) (w 0xd2664789de866f 0x16fc7b887531545 0x187c23d83491fe2 0x1cf452f8b2f1ef6)) (q (w 0x203c21080811462 0x416c54f83251916 0x1ae400283371efe 0x26d44aa80191106) (w 0x159c4e385c105da 0x3d42e2825b1616 0xcde35683a50d66 0x99c6d3865b0afd))) (q (q (w 0x59403e8f7f05c2 0x13b433981df1ee2 0xc54158880f125e 0x1ae40028337062e) (w 0x17144e380191106 0x1ab412d86b301ea 0x196c62e844a84cf 0x401434c8b291926)) (q (w 0xc4416e89351ce2 0xac66ac89b512aa 0x102c19083ef1ce1 0x2a8a19bcd590562) (w 0xd260e781e10b7e 0x2c2c6af8d3b0895 0x313c4da89550502 0x3aec6c28f708697)))) (q (q (q (w 0xc6c4078e710692 0x1d6454f83250642 0x1419b8f7f0696 0xe9435980f50d72) (w 0x64356825b1106 0xcde2b3826705da 0xd2e2768a850ef5 0xcdc1a58bd50005)) (q (w 0x26d44aa86b301ea 0x99c62786ad04b6 0x367a19bc6b9000a 0x3dfa16fc45b05be) (w 0x221c158837d0796 0x59416f896d0006 0x24bc6c281df1ee2 0xc3418a880f1ce2))) (q (q (w 0x99c19b83170622 0x1acc07a86b9000a 0x64356825b1106 0xac61e5837c84cf) (w 0x279c1ba837115dd 0x24bc16fc3cb0562 0x220c7b881650802 0x96c7bf80190d5a)) (q (w 0x16fc20085ae8623 0x3a9219bc6ad039e 0x3d419b831118b6 0x99c4da89550d66) (w 0x96c35c8005189e 0x3dca188c0190d5a 0x112c32286e9171e 0x26d44aa8c5b0816)))))) (q (q (q (q (q (w 0x33f433e434b989e 0x834551435398fa 0x73c49c87611d12 0xd567bf8f710d5a) (w 0xd542128a3b1435 0x2d8c27084f106a6 0x3d435c80051a76 0x59413383a50d66)) (q (w 0x220c2b3808f1ee2 0x96c356896d0032 0x16bc1588a2686a7 0x24bc44181651546) (w 0x203c41d82110d5a 0x24bc1e58a4904be 0x23c1a58f7f06a6 0x144b683110ace))) (q (q (w 0xe9435980f50d72 0x96c4418f7102ca 0x2b72188c0190d5a 0xd2e6cf8da119ce) (w 0x33246cf86031e42 0x1ae4002831108b6 0x362480f856c8623 0x1ae4002831109da)) (q (w 0xc461d286b301ea 0x2d442f38cc10cc1 0x17140718ac10a4e 0x198a1a9c4ed0ada) (w 0x149c5768b511982 0x1c941a987ab08c2 0x1ab435c800509da 0xd4e35980f50b8a)))) (q (q (q (w 0x1acc07a85c51f6d 0x96c133831106a6 0x19921aac6b9000a 0xcdc3c2437584ce) (w 0x3dc40b289e70386 0x220c133831106a6 0xdf600c86ad04b6 0x2cbc1c8cadb1551)) (q (w 0x149c083837d0e32 0xd544b683750bce 0x17142e086b9000a 0xd4c35686b301ea) (w 0xd5612d82670622 0x25b457a85791e59 0x2a8c2d78fb91d2e 0xcdc2df880f0ace))) (q (q (w 0x170444181cf0692 0x3dc435685c5138e 0x96c00c826706a6 0x19cc35c800509c2) (w 0xc4435980f506aa 0x1e645938390866f 0x170444184bb12f6 0x3dc435685c5138e)) (q (w 0x64133831106a6 0x3d41aa84e104b6 0x1ec55043498d66 0x116c26084c708f6) (w 0x138419b834912da 0xc441a98f7106aa 0x6444186b9000a 0x6613386ad04b6))))) (q (q (q (q (w 0x13040888e3d0b91 0xb32188c00308b6 0x96c4aa801904ce 0x14e47cb40198d5a) (w 0x270435c800503d2 0x99e29a8c8e84b7 0x266a19bc9471352 0x1adc12d83498a62)) (q (w 0xd4e4e086b9000a 0x18f41aacb6f0f45 0x23044cd89c30b76 0xcdc42b83530a62) (w 0x1adc4a389a9074a 0x142b980191382 0xcde35980f50d72 0x159c1a9d05b124d))) (q (q (w 0x6435b830d0636 0x1d4c403430d85da 0x284049856710f6 0x3ae419e82290146) (w 0x17f434089c3061a 0x138c82f89bb0f5a 0x2bc4298899b059a 0x234362860b193a)) (q (w 0x3d419b8003128e 0x14d435b89a90d66 0x644e086b9000a 0x3c3c17988cc86eb) (w 0x172416684b306ea 0x26a41d28535193a 0x644e086b7128e 0x1ae400283370006)))) (q (q (q (w 0x3272179c6b301ea 0x3934566437595e2 0x28c43d856720aa 0x1314176807b0142) (w 0x112c78788651162 0xdd43bc8a0d13c2 0xbcc27084f109ce 0x15cc19b905f0006)) (q (w 0x1acc07a86b9000a 0x1adc4a389a9074a 0xbc2179c0191382 0x26ec43d856703c2) (w 0x3c3c82f80a10146 0x3fc426288071336 0x121c164853113c2 0x1acc07a86b9000a))) (q (q (w 0x644d389451382 0x327402182f30d6e 0x251c4d486b9000a 0x10e00c89c10d6e) (w 0xb264a389a91939 0x16b433182db053d 0xbc678784850c76 0x542b3832106a5)) (q (w 0x19943ea82ed05c2 0x1a1433d833d0d8a 0x2f3c262877909e2 0xf144e189a90982) (w 0x26ec21f82f3088a 0x1adc16482f10f5a 0x1ae400283a50086 0x644e086b301ea))))))) (q (q (q (q (q (q (w 0x1de405288328643 0x369c27084f11a9e 0x3ae434a867b0a72 0x182c3318579061a) (w 0x120c63884af20be 0xf144e1832108f6 0x14c44cd843f088a 0xbc43d689bb05e6)) (q (w 0x270402186b70592 0x3d435c8005074a 0x3002021c0190d66 0xb266bd868501ca) (w 0xc36419840320e5 0xcde35b83219336 0x1c842018b0110f5 0x2cf45e287a9124e))) (q (q (w 0xf144e1899b074a 0xbcc35980f50a56 0x270435c80050a6a 0xd4e17680190d6e) (w 0x1b141a98be920bd 0x18ec331865d0d96 0x3d419b82c90f5a 0x14e402183a50d66)) (q (w 0x14c44a389a9193a 0x270417986b9000a 0xa7a164c6b70032 0x18ec3158409145a) (w 0x11f40b289bb10f6 0xe946a78ba108f6 0x26a464e804312ca 0x417c2bc84e1128e)))) (q (q (q (w 0xf144e182c909da 0x14d435980f50a56 0x1ae400285311336 0x1adc00c89c105e6) (w 0x14c44cd8539061a 0x644e086b9000a 0x1584839430d8d6e 0x266c4a385390a56)) (q (w 0x270435c80050a62 0xcde18686b70032 0x270435c85390009 0xe0463743538032) (w 0x14298899b0796 0xc3454789c30d72 0x1acc07a89c105e6 0xd4c7cb83370d6e))) (q (q (w 0x100c49343758032 0x14c44cd857906ea 0x2a3c4e186b9000a 0x3d44e082f3061a) (w 0xdd600c86b70d66 0x1ae400284ed0591 0x417a164c6b301ea 0xdd600c82c906ea)) (q (w 0x2e044dd847b0b59 0xdd443d810d1d62 0x3e5c164905f0af2 0x2a3c4e1833706a6) (w 0x14298899b061a 0x270435980f50d72 0x64021896505e6 0xf2c49640198d6e))))) (q (q (q (q (w 0x647e790888087 0x374a164c6b71336 0x215c31e825b06aa 0x120c4e18ff1191e) (w 0xb2429a8c9d1182 0x251c4d489c1074a 0x1acc07a86b9000a 0x1429886b71336)) (q (w 0x1212dc9c10d72 0x2704164c6b90a62 0x259400c90891cc6 0x14c419042f38d6e) (w 0x144e085390d6e 0x13c467e430d8d72 0xc8634885fd0cfa 0x138c43180a9053d))) (q (q (w 0x15cc62385bb1782 0x18fc568862b174a 0xf0c19087ad090a 0xbcc12d905f074a) (w 0x14d435980f50d22 0x26a435c8005193a 0xbce4e086b7128e 0xbcc1a28c47049d)) (q (w 0x1ae400285350a56 0x96c35b89471352 0x270435980f50d22 0x141a4830d0b6e) (w 0xbce35b89c10d72 0x21ea19bc10d13cd 0x10c49383370806 0x3e5c3d4876f0e42)))) (q (q (q (w 0x15e429c830d0b76 0x1ae400285311336 0x270c12d905f1382 0x2e6a021c6b705e6) (w 0x64705425b8252 0xeb40ad881285e7 0x10441b68bc30702 0x2af43d4876f0dfe)) (q (w 0x643e48d530b76 0x134c569851c861b 0xd262dd89250f42 0x134c17e8f8b12b9) (w 0x159c1a48a1f1eae 0xc345d284090c62 0x14e429880190006 0x1ae400281b7023a))) (q (q (w 0x3d42e285c10806 0x96a1a4c0430d66 0x294050822b09e2 0x5ec115425b955e) (w 0x3545b0812b0252 0x6ca06ac5d309da 0x382a0d9c34119fa 0x19fc34a81030da6)) (q (w 0x148429c85310032 0x8ac03781690366 0xd2400181290256 0x10dc2e98c9d01aa) (w 0x6dc08e852b04b6 0x1435980f50086 0xbaa081c3a50d72 0x6470581b383f2)))))) (q (q (q (q (q (w 0x327406a83490a62 0x47412d84370ba6 0x1ae40028043036e 0xbae08186b301ea) (w 0x1b3413c838d006d 0x2c24742860704aa 0xd242988019151e 0x174c64e80d50006)) (q (w 0x6dc08e825b086e 0x8ac23085270ce6 0x14081804305d6 0xde35980f50d72) (w 0x1cc04a8edf0971 0x8ac01b82f303f2 0xc1a485310032 0x171412d82eb093e))) (q (q (w 0x10dc2e98c9d01aa 0x3d402181b7023a 0xde35c80050d66 0x6c407c8f1707f9) (w 0xbcc0fc8073035a 0xc2018531074a 0x59c2e282eb093e 0x174c64e80d50692)) (q (w 0x6dc08e825b086e 0x1ae400280370086 0x6b2081c6b301ea 0x293425b80df0f6e) (w 0x14c400c8103174a 0x3541a481670006 0x96c21b85d3193a 0xdc27881b7023a)))) (q (q (q (w 0x1acc07a86b9000a 0x2a455740378086 0x40e19083448153 0x13c40b38be30d09) (w 0x2fc079834084f3 0x1b144f1802d0cfa 0x147c2f585f31b16 0x327403982791af6)) (q (w 0x14d41d288612096 0xc18681f90a72 0x10c00c86b301ea 0x6dc08e85390a62) (w 0xdc20186b9000a 0x4a45ac40f38812 0x13b46c48179158a 0x260c11b8c9084f3))) (q (q (w 0x1a146af86950d8a 0x3cc7c28c37170e 0x5c2788da10bfa 0x10240db811d0012) (w 0xe94021803704f2 0x1ae400286b301ea 0x17ac362862c85d7 0x3cc179cd7b0a3e)) (q (w 0x2f54001810305d6 0xdc02182790812 0x3d41d281b7023a 0x3ce35c80050d66) (w 0x2e1c11b86c51921 0x3c2788d5f053e 0x3e14179904b193a 0x2f540798e0a85d7))))) (q (q (q (q (w 0x10c00c80370812 0x140db811d0a62 0x22fc6cc40378d72 0xafc079c7bf0ede) (w 0x257c0018103134a 0x644cf856717aa 0x26144ce8539105a 0x3d41d2804304f2)) (q (w 0x47429880370d66 0x102435c8005036e 0xa1c079861e84f3 0x35475484090ace) (w 0x267413c85c104b6 0x267c02186b301ea 0x327429c882d0032 0x14c401b89411332))) (q (q (w 0x6dc08e86b9000a 0x171420482ea806f 0x3d435c8005006e 0x47402183a50d66) (w 0xfc400a4037836e 0x39429340f387da 0x9e633d867f0bce 0x2cc09b42eb8d8a)) (q (w 0x52610181488167 0x70a179c1d90f0d 0xff20e1c34d02ca 0x275c518430d942a) (w 0x20ec356881c8643 0x1dbc14843498a62 0x1574318879d0cc6 0xf2c2c08c0302b6)))) (q (q (q (w 0xc545a78216869b 0xd56356883a86a7 0xdb62e28c611ac1 0x20da1bacdf701e9) (w 0x15e433a437d90e6 0x15d42bb8a88871b 0xfbe62586d28723 0x1dd440e801906f9)) (q (w 0x20b47c9840d080e 0x242c07a437d8976 0xc35980f48833 0x3e5c5578828892b) (w 0x127e04e881d0d72 0x140626380731aa9 0x147622584511445 0x3e4c1be849f104d))) (q (q (w 0xa621bec82d14e6 0x3c0ba812d1d7a 0x100c40e8831000e 0x149c0128c64893f) (w 0x20645ab8461193a 0x20c413385691086 0x20ec14c84ed104a 0x967cb881d0d5a)) (q (w 0x9214ccd8301e9 0x20544658eb5093e 0x73c1be88210806 0x80610080f4804b) (w 0x127e3fb808311c9 0x1576407808312d9 0x220c40781e11345 0x15de2c789d28ac3))))))))) (q (q (q (q (q (q (q (q (w 0x1ae404b828711b9 0x1764786457f800a 0x170e08683488b4f 0xcaa2ecc58f0ad9) (w 0x182e2ff9049027e 0x217230bc68501e9 0x219a17fc2ff03b2 0x100c437462b8806)) (q (w 0x18f634c8f748c6f 0x399a32dcbcb01e9 0x3d232fc3ff0b8a 0x319c75a4661949a) (w 0xc5d24675839e 0x170e2e18c1a8d03 0x14c4342c6b10009 0x1a7660080f48d33))) (q (q (w 0x15da35fc3851719 0x19dc54645778b42 0x294411d85d70a66 0x1b061be88208cef) (w 0x1b2e2698a0311e9 0x1b5e3f981db0fdd 0x1b5c0f881df1029 0x1bae1b983b08daf)) (q (w 0x21c2377caa701e9 0x1c1641381dd0806 0x21da391c5c51689 0x13b407a47298806) (w 0xcee19d80f489db 0x3d219ec33d01e9 0x19f407a46958d2a 0x19ee33d80f48cfb)))) (q (q (q (w 0x3d233fc67f01e9 0x171407a46838d06 0x1cc651a80f48b8b 0x3d2195c6690655) (w 0x19a427d46738ce6 0x1a4634880f489f7 0x3d234bc69701e9 0x13a407a44e789ce)) (q (w 0x13ae27580f489d3 0x13e227ac66909e9 0x13cc07a44f98cd2 0x13c627880f489e7) (w 0xd0a1a3c669068d 0x1a4c07a43438cd2 0xcfe19f80f48d27 0x3d239cc6691539))) (q (q (w 0x16c407a473f9686 0x1d1e5b180f48b63 0x3d23a5cba501e9 0x16ac07a475597e6) (w 0x1d6662b80f48b57 0x3d23b0cc5b01e9 0x145407a477b93e6 0x142e28580f48a2b)) (q (w 0x3d23c2cc1701e9 0x316407a47b798a2 0x1f5646080f48f83 0x3d23f7cc8701e9) (w 0x312407a47f3915a 0x1a8633486a09027 0x3d240cca0901e9 0x34f407a48299a76))))) (q (q (q (q (w 0x20ce42180f49063 0x3d2421cd8901e9 0x18b407a48579b0a 0x217661880f48c5b) (w 0x3d2430cd6301e9 0x19a420e4863997a 0x219655280f4883b 0x3d2439ccf501e9)) (q (w 0x3a2c07a446388c6 0x22b670d80f49107 0x3d2458cc5f01e9 0x19a435148c19db6) (w 0x23366d180f48d47 0x3d246ccbb701e9 0x35ec07a43b98772 0x24366d980f49217))) (q (q (w 0x3d2492cebf01e9 0x320407a49279d7a 0xd161a280f49253 0x3d22dcc5b901e9) (w 0x136407a492d9cd2 0x24d671280f489b3 0x3d24b1cd1101e9 0x3c1c07a49659de6)) (q (w 0x265e5a380f492db 0x3d2306c60d01e9 0x407c07a49aba02e 0x9063348240937f) (w 0x3d2001c00301e9 0x412c07a49c39fe2 0x27267bc80f4938f 0x3d22cfc59f01e9)))) (q (q (q (w 0x167407a45fd8bfa 0xf161e280f48b3b 0x3d21bbc37701e9 0x4fc07a49d39bf2) (w 0xede1db80f4827f 0x3d234fc6690d3d 0x19a446d47138e26 0x22ae45580f491b7)) (q (w 0x3d228dc51b01e9 0x2a3c07a49db9816 0x27865af80f493bf 0x3d2344c68901e9) (w 0x2c2407a49e397de 0x27f65a280f493e7 0x3d24f2c9e501e9 0x19a402f49b19362))) (q (q (w 0x2e00580f480bf 0x3d2334c95b01e9 0xc4407a495b969a 0x115e22b80f48623) (w 0x3d2081c10301e9 0x38f407a44ab8956 0x286e61980f49413 0x3d2320c64101e9)) (q (w 0x30dc07a427984f2 0x96e12d80f49447 0x3d20ffc1ff01e9 0x2eac07a40d581aa) (w 0xbae17580f4945b 0x3d2518cb5701e9 0x18f407a436d86da 0x197e32f80f48c7b)))))) (q (q (q (q (q (w 0x3d2340c68101e9 0x3fa410840f58e46 0x28d61018ac28e47 0x187251dc0171939) (w 0x13b4706461d8f76 0xf4c3c083ae8f77 0x20da524c15b0b02 0x1f9436c4a4d9fc6)) (q (w 0x3740c581b094af 0xdf60fa837c8317 0x1acc47a4a5d8fb6 0xfd43a18d6694e7) (w 0x2a263f68d188e87 0x2a36433840311bd 0x1fb4547ca071a31 0x12cc25688eb1ec2))) (q (q (w 0x238c1208c9d0a62 0xffc46f4a9d91de 0x2a9e2b38951154b 0xf6c2c48c0d1ec1) (w 0x147c2608bda9553 0x19142578cc111ea 0x327429888eb0dd2 0x3d8255ec8ef11c6)) (q (w 0x23d426988e5140e 0x3d82561c645095e 0x2b0c37186c50cce 0x222c55e83e90a9e) (w 0x14c44758b252062 0x23bc4718c9d1956 0x2af6176823e8ccf 0xf8446f8a991d86)))) (q (q (q (w 0x16ec3d4876f0786 0x19142578a8e9587 0x15ec7b08ac30dd2 0x159c54e866711d2) (w 0x23bc4718c9d080a 0x207429888eb03d2 0x237a333c8450a72 0x2aa45c98ac380ee)) (q (w 0x199c47d8f6111ea 0x207429888eb03d2 0x1dbc55388450a72 0x199c47d8dd30f52) (w 0x14c440e88eb03d2 0x90420288450a72 0x19146118f608ccf 0x2a9e47d82410656))) (q (q (w 0x23a40a88a6b17b5 0x23d417e8d2d1aea 0x21141e481ef154e 0x199c3a788fb11ba) (w 0x14c41204a6b8ace 0x29ac562c8eb154f 0x10fc29886a094d7 0x292c68c46a1888a)) (q (w 0xfec15c86c5198a 0x103459486e90dc6 0x8fa15cc2410c7e 0x31147b082ed05fa) (w 0x23ac12082b90ae6 0x23bc2b38a6b0d42 0x237442283c911c6 0x219a11fc8fb0cce))))) (q (q (q (q (w 0x122420488e91566 0x1ba41fd8c8308f6 0x199c46e8a9d1652 0x1a84475863f081a) (w 0xae642288ef11c6 0x19143748a151e4d 0x239405f8d068d43 0x1b142f68cc905d2)) (q (w 0x1b8c2a782bd0586 0x2fe7228b290dd2 0x2fc2578a0717b5 0x86402086a111ea) (w 0x3d8420488091c8a 0xcac21f840d0ae6 0x90429c85b70572 0x4cc7c040bf8cce))) (q (q (w 0x2a45ed413382a6 0x104447a813310ce 0x1dbc39087151726 0x31143d48f6105da) (w 0x14e440e80bf0b76 0x21141e481ef0482 0x8fc562866711ba 0x327412040bf91f6)) (q (w 0xa32099c8e311de 0xbf41818b3f02b2 0x1bfc3f283ab075a 0x1e8c345866f11ea) (w 0x31ac1328aa90f52 0x2efc5ee82411ba6 0xf2447681ef0b12 0x2fc33388dd108a)))) (q (q (q (w 0x3efa05fcac50266 0xc548244133887e 0xba45ea423f9726 0x134c4728aaf1b3e) (w 0x23ac195823f11ea 0x2fc46f8241154e 0x2f1c111423f9ec2 0x1e8437f8a590762)) (q (w 0x15ec33885bb0f52 0x23a2111c15b1a72 0x18fc200822300be 0x2fc46f866711ba) (w 0x211455388eb03d2 0x23bc4718241193a 0x2bdc315405f847e 0x1ea463586ff0cde))) (q (q (w 0x23ec1e98dd30b12 0x237442281e900be 0x23ac05f88df0cce 0x75c315405f954e) (w 0x7a629c8240817f 0x1fda02fc05f103a 0x17c342422394ca 0x238c477839e80bf)) (q (w 0xa3603b8424847f 0x1e6a15cc6990481 0xb0e47188ef0a86 0x5aa181c1fb1a65) (w 0x12c407084f9193a 0x238c47781b1035e 0xc56283805f02ee 0x6b40b584b11939))))))) (q (q (q (q (q (q (w 0x141c18a83e3209a 0x238c4778e8f18d2 0x9020b5c05f02ee 0x1a140b58c8f0a6a) (w 0x7a402f88e311de 0x7a4342416b8d0a 0x32ac25b8c3a83d3 0x327429585a90dd2)) (q (w 0x238c477824107d6 0xc56358800500be 0x23b43fb8c4d14b5 0xffc46f88e11112) (w 0x6f4613888a8757 0x1cc0d8815102e6 0x17c51988db0756 0x2cf43d487211ec2))) (q (q (w 0x23a447d8241193a 0x238c15c88eb02d6 0x281c0fe43ab91de 0x12c425b80730fda) (w 0x3d8402f83ab1876 0x14ac47788e3193a 0x140ee83150482 0xae4475881d0d62)) (q (w 0x3b0c674856683fb 0x30346a788f508f6 0x3ff436c88df0cda 0x3d842bc83c307be) (w 0x1f943d4876f0482 0x2a3a1d5cb3d0f46 0xeac0fe84ad172a 0x3d841208c9d0a6a)))) (q (q (q (w 0x1ac4002831511f6 0x23a40f4881d03ba 0x17c47188ef02d6 0x5ae43382b911d6) (w 0x41c2708d550a4d 0x279c82a807b093e 0x12d44748a07144a 0x14e464e8599095a)) (q (w 0x1e84022872114b2 0x17c2dd86b10f52 0x237443382b911d6 0x23bc471857302d6) (w 0x237c1ce828c82d7 0x7a60ee81e3103a 0x20020b5c16b1ec1 0xfb46ab88cf007a))) (q (q (w 0x207446f87f70352 0x7740f181e103d2 0xae4475805f02d6 0x200202fc24110ce) (w 0x238c4778ca300e6 0xe742128d57007a 0x100c43381d7108a 0x7d4546416b839e)) (q (w 0x74454641a983ba 0x23ac2d2884503ce 0x23aa0fec81d0352 0x7bc0f582238446) (w 0x88a0f5c8e311de 0x238c47781d703a6 0x74e0f588df0c56 0x1a405541eb83fa))))) (q (q (q (q (w 0x1b22111c1cd0182 0x23bc4718c470a6e 0xeae0388800862b 0x7f40f583151089) (w 0x233c0a383aa83d7 0xa341c987431ace 0x73c2f088df07ea 0x238c4778a6503d6)) (q (w 0x1b9c139836283fb 0x6640cf80ab029e 0x31c060822300d2 0x9ec709419f8806) (w 0x3c94801854f04e6 0x2ac5fa888b1de2 0x274048809511ca 0x23bc53288eb033e))) (q (q (w 0x3c942a7419f91c6 0xe401e8bf51de2 0x7ac0e781fd033e 0x67c0e98844833f) (w 0x7d407888ea833f 0x20740f5840311be 0x7746a141d3833e 0x67c40e81d310ce)) (q (w 0x23aa0cfc1eb039e 0x7640f0881d1b6a 0x73c47188ef10ce 0x74e201819f0fee) (w 0x7f646f81f71a85 0x1fdc0f581cf03a6 0x7b46a141d3833e 0x67c3fb81d3108a)))) (q (q (q (w 0x23aa0cfc1cf03d6 0x397205fc845017e 0x2114201886703a2 0x233c06440bf817e) (w 0x111428b87b483a7 0x23ac0f38e5c83d7 0x211405f88df03de 0x2ac2f08ac2817f)) (q (w 0x237a0f6c1cf029e 0x66446782230bc2 0x1a429e81ed01fa 0x23bc06080c700e6) (w 0x7b605f81cf11c6 0x222c46f8c410bc1 0x6940cc80f7084a 0x66605f8069039e))) (q (q (w 0x222a0f7c3ed119d 0x14f2111c091012a 0x7bc803427b8e1e 0x7be05f81cf0192) (w 0x7bc05b816b145d 0x9ec47585e111be 0x2ac4458ab501c6 0xac05f88e311de)) (q (w 0x7be0f681cf029e 0x4c40d6805f13c5 0x1a4049805d00b2 0xac0f7800f0122) (w 0x7b405f81cf029e 0x9ee6a885e083df 0x238c47788cf11be 0x14f40cc4315817e)))))) (q (q (q (q (q (w 0x238c47780c900e6 0x6660f780bf039e 0x66405f80fd0629 0x7b40f780f70446) (w 0xe4c0e94199817e 0x27434e41d3839e 0x59c51a81ad0622 0x237c2f080c10446)) (q (w 0x23e403986a703a6 0x23bc299853913ea 0x51405f81cf11c6 0x26220f6c1990296) (w 0x101c0b3900706be 0x23bc13d81ef8296 0x2fc0cf81cf11c6 0x153a13dc8df0332))) (q (q (w 0x3240da827306be 0x23bc0b085a315c6 0xc5605f81cf11c6 0x17841b1c2230181) (w 0x52c0e7827b062a 0xd8a13dc8df0332 0x9ec29e85e103de 0x67c0e788e311de)) (q (w 0x68446f8199017e 0x7b405f88e311de 0x359c03881d28343 0x6660cc80bf0342) (w 0x249c07b80030359 0x237c2f081250446 0x73c4778d570d4e 0x16c03a41a1817e)))) (q (q (q (w 0x3fc07b844b1116 0x73c47188ef0356 0x68467c4075817e 0x2740d681a18f6a) (w 0x1784111811f01ee 0x1d46ab88df0746 0x73c47188ef047a 0x68203ac8f9017e)) (q (w 0x1784111809d023e 0x6b41af83ed11be 0x1d42a780fd200e 0x2fc0e788e311de) (w 0x534212407591f2 0x2fd42f088df1aae 0xfc05f81cf00ea 0x2d405c803d0072))) (q (q (w 0x11f46cb40758332 0x198c47988f50c66 0x23ca0d0c2c515a2 0x23d430787c10e02) (w 0xb3425984f509c2 0x1ed40f5853901de 0x153c1cb811306b2 0x323c4e588e90342)) (q (w 0x401c0d683cb0ae6 0x3dc45e8a9711ca 0x24404e8bf5023e 0x237c2f082230136) (w 0x23bc475807502d6 0x67c47d81cf11c6 0xf401c803f017e 0x66405a80b900f6))))) (q (q (q (q (w 0x2fc47188ef1aa2 0x2fc4718d5080eb 0x3c242a7409b91de 0x1ac467e867f06ce) (w 0x1b4c0348c8f1bf6 0x494055811f000a 0x17845fa81cd0272 0x23bc6ab877111be)) (q (w 0xfc05f81cf11c6 0x1d40cc803d0072 0x3bbc05540b58136 0x73c5fa81cd0272) (w 0x1d40cc8039017e 0x5041464039816a 0x26c01c85e111be 0x2ae0cc80b5039e))) (q (q (w 0x17a08fcfd31acd 0x47a02fc1cf0072 0x7ac2a4411f839e 0x73c47188ef023e) (w 0xc2968ae6823f 0x7a403a805f023e 0x2d40e788eb10ce 0x26c01c85e111be)) (q (w 0xfc47780bf191e 0x17e05588e30332 0x1cc0388d670f69 0x73c47188ef00be) (w 0xe42f088df017e 0x109202fc0ab0136 0x73c07e8147119e 0x359c2124075817e)))) (q (q (q (w 0x17c0da8071017a 0xe42f088df00ea 0x73c0cc809b016a 0x7846a14039817e) (w 0x1fdc0e7840310ce 0x1fdc0e781fd0072 0x2e9c475405f8072 0x238c47788df03ee)) (q (w 0x17c01c87f7017e 0x23ac0f0862a80eb 0x23bc471805f174e 0x1d405f80390fee) (w 0x17e61488e48073 0x1d647188ef0f35 0x28ba04dc32f0cfd 0x2f4c6958e830a82))) (q (q (w 0x2ae05f88e311de 0x207405581a911d5 0x58451740398072 0xe1406640ab96f2) (w 0x82c05540b591be 0x3292055c8e311de 0x2fe01c88df070a 0x1b0a08fce831909)) (q (w 0x23ec2ac86190da2 0x30b43ce87bf0fba 0x17043398c4d0bea 0xb401788bd0be2) (w 0x2a8444588dd014e 0x222447684e109e2 0xb603d803911c2 0xbb41848fb711e9)))))))) (q (q (q (q (q (q (w 0xb42938107157e 0x11ec819848711d2 0x1e6c50388f310ce 0x14bc5578cc300f6) (w 0x237c1c28b531d06 0x27041208bd7023e 0xe447188ef145e 0xb647c80ab0fee)) (q (w 0x2afc38d87090165 0x1d4433849f0f0e 0x1fdc01c88df070a 0xb4472881d0156) (w 0x32140838a2f0a5e 0x23bc4718e830a4e 0x134425f40b3945e 0x1d9408587890042))) (q (q (w 0xbec56c8ecf189a 0x2a8446e8405117a 0x222447688f308fa 0x4e6472803911c2) (w 0x2b2c33182d91969 0x17141ba863b1abe 0x237c1c2805f0272 0x1fdc24f85bf041a)) (q (w 0x28ac016881d0156 0x2d4c47c86a91382 0x138447788e31d06 0xae405984ed11d2) (w 0x1d4433405f945e 0x17e517852f00be 0x237c1c283c30821 0x22f46268aa48167)))) (q (q (q (w 0x219c51288dd080a 0x12fc3c4872100ea 0xe4470888911da 0x113429780ab0fee) (w 0x239423e8a2f00be 0x2fd40e64075805a 0x1ec041886703f6 0x20cc392888a8107)) (q (w 0xae4479807511d2 0x147c47788e31d06 0x17c23085230106 0xb44728a2f1382) (w 0x379203ac0ab0fee 0x357c31f83b905b2 0x147c03a85c50eb2 0x2d4c297852900be))) (q (q (w 0x238c4778a2f1382 0xb447280ab0fee 0x351445e405f8572 0x28bc120800280eb) (w 0x584161805e8107 0x4e647188ef03f6 0x31e42428d4b09fd 0x1a4c22586c519c2)) (q (w 0x150407a85c50c5a 0x59453488e88283 0xf0c209416b82a2 0x1c5c47d8765068a) (w 0xc240b581bd00fa 0x2d6c076908711be 0x238c47785450a62 0xae409c88670072))))) (q (q (q (q (w 0x23cc47a80ab0fee 0x23bc2a08d2b0282 0x50615c88dd11c6 0x5040ccc5311e45) (w 0x6861fa83448283 0x1fdc47a81411a19 0x1d9414841418156 0x3c8c38b83cb1726)) (q (w 0x34ac1e2878711f6 0x15142a0853b01da 0x1fdc01c88e311de 0xae447288670156) (w 0x50446e88df0272 0x199409f88d08353 0xae40d48c730bfe 0x189a0d4c5310282))) (q (q (w 0x23ec03e88f30a62 0x14ec2de83c502d6 0x237c0b0854116b6 0x1fdc0a081a9210e) (w 0xe447188ef0156 0x237415c813910ce 0x23bc1cf802c8283 0x14cc02f402d91c6)) (q (w 0x5060a08a2f0282 0x17a0b5c20700bd 0x5ac02fc23f0232 0x23a43398cc08233) (w 0x43f690491e06 0x2afc47d837b1e46 0xbec1e2800501da 0x14c45ad853b0b7a)))) (q (q (q (w 0x101445e8b770a82 0xe447188ef0232 0x5041d2813910ce 0x81c05587f70572) (w 0x46602f820d11be 0x23a431983a711e5 0x23ec155800104d2 0x1d041a288bd12fe)) (q (w 0xd442a084050df6 0x2afc35a871d0786 0x23bc44481c1149e 0x4e4433803911c6) (w 0xc2415c8141074a 0x17c10688df11ea 0xb435e80ab0fee 0x14c400280ed0232))) (q (q (w 0x10145bb805f040e 0x219c0558141005a 0x343402f85bd0272 0x2ac3fb811911ea) (w 0x17e0cc89c0805b 0x3e22055cb5b1cbd 0xaf479441198032 0x4e632389df115a)) (q (w 0x246c42581e71049 0x4c808894082d7 0x1ae41834199801a 0xe4c1cc80108353) (w 0x67e359819e83a7 0x78600380131a15 0x3020f4c46f1b35 0x4a46bb41eb88ee)))))) (q (q (w 0x7be359803883db 0x248a0fbc1f510a5 0x7de36081f71bc6 0x15520fecf9910ed) (w 0x39449342078bb2 0x8364218299137e 0x2d8447788e31681 0xeec5b0422389da)) (w 0x2d4c3a3858d1982 0x20a414c84ed0a62 0x47f 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,995415378846400626),(2,1753174),(5,626466576767606689680808280178),(8,1026919682631073931),(10,1026919682631073939),(12,16173719607),(13,1932112966128984096),(16,8377647825138995449960361045000223),(17,60452784991338113027678348),(18,8265127751547974066200),(22,15100780598),(23,127008760782983),(26,1085481322133446801),(27,87415134281760),(28,442401),(29,15200626059232449781792),(33,15435522103),(34,14362820694),(36,8117526762517664342156),(37,38884462676264130927638662805811617806),(38,136905372786861),(39,136904701403248),(40,5132046387855317505098096957554844),(41,4462669911486872350414054800654482),(47,1884385),(51,9887873682463994781706),(58,3624255518),(59,12953460790),(60,8412728729038447370434),(62,309517350985362219609727647761),(63,16644300855),(65,136354274689230),(66,13023964301730452537376),(67,122406174417886809864421391),(68,16617053865335653605904364094353457167),(70,8892375604000712097986),(75,15705227370),(76,195614173281016867888986054670),(77,134154512384051),(84,1040449725315539103),(85,125359426732226),(87,864778000343892001),(88,76473745596118425776169105),(89,96723216019025936419045408),(90,1961808328495139584532336618168893180950552534208122896394),(95,96723216019005593642033206),(102,29233222134314315883381309761762851770956257607690),(104,56162195229558589182323228187994308633),(106,69823841890960828628459634),(108,52174511276858908223245567086349860904),(110,8117414157133615882380),(118,117658348617751),(120,123709823377553),(121,8412584596254762442899),(122,1121525515335147634),(128,123159665287320),(129,76473745587108479151587442),(130,121508719665298),(135,117657944973335),(136,8634116679520659103951),(137,136904768463029),(139,14508844018487257410486286),(140,136355616604215),(142,16643448862),(143,8412728725738234585245),(153,136354475909272),(156,1139547611097047154),(159,1121523863517569138),(160,123707541659702),(164,66497414039868364532359308),(174,117570471193471488694116358),(176,9187505493130475733149),(181,878307490923741217),(194,5111711971772808855189187672096916),(195,878304192523108507),(197,4462669911486872350414054800588938),(198,9335174030106943537182),(202,58034269075629479643316253),(203,7121285482350571135129),(204,8265019652512937033761),(206,69823878784447326914625678),(207,16979484705),(208,9335174018563480723570),(209,986395533462945950),(211,932353986195079307),(212,14361747489),(217,716158662482206859),(225,18943669410329915171187442776237326350),(227,75264524642111064458494120),(233,8412584594056007590027),(234,58034195383254618657267743),(240,571997215260460432664879808651),(244,15503794342),(245,905311495763640460),(246,8265109706363072757856),(247,942113),(249,1008911879848984609),(251,1008911880117485601),(254,8264852999535111446558),(255,4685796232327918636607165634232434),(256,1032479775902164654429017956383),(259,76472638710391065552306209),(262,8412733231538294440050),(263,869298093518168209),(264,123709823328401),(266,9298240005718076661856),(272,4036862325767564787853464871448049601174822926),(273,8486488680432623566902),(274,873790146729820294),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(279,14905419600110310195234),(280,873791246241448070),(281,873793445264703622),(282,873797843311214726),(285,864778000343957537),(287,564568970524962871600584548466),(288,2031731),(289,107214464712872),(292,2089335797133173826439968242941962),(294,309521584070553912365539541018),(295,76473561110659443088392348),(296,10847144912192706764806),(300,95668787273862),(301,8523418197380618772594),(302,7158142938951252525190),(303,2398346975798534291481),(305,1621361843598065703),(307,75264044981724206283112605),(308,61146921975065661993044060364001869858),(316,73753072219680453824766066),(319,66496823744058005826723980),(326,869298094524858422),(327,136905372328105),(332,1017933926738837618),(335,837765199746654346),(336,1053937981860438154),(337,1058470171138973835),(338,1053944579064422538),(339,132506654728361),(340,195614173428586314130256011281),(343,75264524628591471094153392),(344,86745039536134485736423450),(345,37782510941182860168790047),(346,117570471175457090184601610),(348,1843315),(351,896306371543924372040243961903),(352,4624914337871612715603280488677516),(355,8080642292017880490119),(356,16711950391),(358,132505983795376),(361,71946493676246668789299004826024402958),(365,8707921662516351344815),(367,309512515282083773737479692314),(373,75264229494198740293148786),(376,8892389103253648261258),(377,10551893411576533925905),(379,92369178402950),(380,20771479611373918284407259527203119136),(383,34153888587224431340994577),(385,123709756268701),(387,14362001441),(390,623997044324473749823011897524),(392,8523422704279519682674),(400,747788326361744865268194467854),(404,9335174029561348718773),(405,15705333875),(406,139103321718941),(408,11585118260682304167978),(409,199567870754848),(411,86441553675610017862246425),(412,11289920815357093109778),(413,102816485367922),(414,99517816004722),(415,102816350888050),(416,102266662445202),(417,102266662445171),(418,1139547609687883890),(419,102266595065971),(420,123709487775768),(421,8523413693780991525032),(422,596724881225056973188738842653),(423,1040449725315408017),(425,4888573282713601545764418247393424),(426,136349642842136),(429,512550096525354522710328467478),(436,14631461015),(438,4888642616122395485348916507459698),(442,1058472919313989746),(443,616552779366268206736076750962),(446,1008889885924794401),(447,1008927826928795800),(449,1117024661869035577),(450,136352327991353),(454,309514329630111447007919161370),(455,29319845736432572427624479),(456,117269494288334069109948482),(468,8855148785700870299673),(475,9039895508444775866482),(483,131956831166543),(486,9187564032778806100141),(494,11585037196439035723823),(503,4462655047742924050855373231497355),(505,136355549659233),(519,15436562490),(524,1139547608681250930),(526,121510196109427),(529,139104932995265),(532,2973983),(540,282280555275775397087943393298),(541,1139544861915750605),(542,10551947467966604615705),(545,118210990121095),(547,9187564043226314358990),(548,9335038907827223019674),(551,121509928083654),(554,113812943519879),(555,76473450461718548955234418),(561,71032952232058840738758770),(562,1035941177416278150),(563,8671005662968670707912),(566,16617236399591422518548664261655207942),(569,106108710928407),(572,8596975459854200217740),(576,13282196222757367775272),(585,19647258389713345988214801),(586,995415378846400567),(587,12549799982),(588,981897982156300426),(589,1053955576194228362),(590,1053962173263995018),(591,927820691699654671),(593,199018786078797),(594,113813010768017),(596,1139539913509404845),(597,1139527816330846322),(609,986402131606552718),(612,1044962122311319758),(615,86447346399161059162128475),(620,8338910223695174844530),(625,125359158321294),(626,4543735173391625697801987450568839),(627,118211795902578),(628,120410819158130),(629,117112149532786),(630,120410953375858),(632,118211661160562),(633,120410684416114),(635,981902380739747986),(637,981901281160478835),(639,1058470170803470504),(640,62569475050789542951002254),(641,37783211921946417352228890),(642,18943669410329915171187442776304508942),(645,124259109585010),(649,9187564039927309656240),(650,124259646742642),(653,1139531116543623282),(654,564565645499289536211063136401),(678,1008911880251637793),(679,98967590600758),(686,9150512881256066441231),(688,9150593953747551846433),(689,10552249208591949676558),(691,1425454),(699,76473192207308664719777999),(702,122407429003680743806222365),(703,1053959973031501867),(707,11843296142911737389103),(709,8412728729038447247554),(718,1139547610023698546),(719,5050884560279532621497785340199026),(723,134702188298408),(725,9335133493865563725938),(726,132506923385005),(727,9150593972440189042721),(728,1017933926604423282),(729,1080947480969355321),(732,626472923923262529070790058098),(737,1013393482733314071),(738,129208120270962),(739,5903674262249538740366),(740,125359158288584),(741,11807033183448947097632),(744,12987516702933639413792),(747,1121501870935998497),(765,8412728727937257570457),(766,1139547610090717298),(773,75264524655623513480536238),(774,5132066192176010650078611258933362),(775,1080992019110232232),(776,9150670557827942875336),(777,1117024664621220021),(779,124258908258418),(782,1562808451506716714),(787,616566986015747811327707029698),(788,8670987641972487217325),(789,12952453150),(790,1121530463406276722),(794,16644915306),(795,13087809566),(798,9335133493863415980146),(800,1058472916428152946),(801,309519165923766780676683456544),(804,8634058098081557733406),(805,66499000698567076326113426),(806,1135039063399415980),(807,11806208973589243486237),(808,8855491120847081283680),(809,1135039063399170220),(813,584378731457993026648455790706),(815,71335294367415393269940338),(816,1139547609016713330),(820,309519467786282299260091490318),(821,4612122900030191558685),(825,134705409843314),(826,596754805902741702082668199969),(827,105563720744993),(828,130868618297737561342558240),(829,134155586912370),(830,134155586650226),(831,134154512908402),(832,76473745632143375913828466),(833,1099002567986659442),(834,1753203),(836,76473745596093685287944306),(838,1040455772629491847),(839,282280554095039643588122443794),(840,139104933027954),(841,136905641074802),(842,136905640812658),(843,139104664330354),(845,15436316700),(846,8486470661086043594866),(847,138555110105203),(849,9298280536463375671411),(850,1135043461982617780),(861,14352107383980324208694),(863,792356585627693823115938496541),(864,1008911879848075288),(867,8855419042361449373723),(869,75264155454982375831363638),(873,8117283551094550700171),(875,711652313672458273),(877,1008911880251703329),(878,9335156003616356540603),(879,9335151504415446753448),(880,126458535796947),(882,11142342363015744405542),(885,11584821020907001929754),(886,120410415939723),(887,1062978720179241074),(888,14315123789751604543522),(889,14942159955973048975366),(890,15089733908562725388294),(891,15089887040847405711394),(892,9187505493130475708561),(893,3481969),(894,3514655),(895,3547451),(897,3318029),(898,7600927836665811681313),(899,1040449725315539089),(900,3449113),(901,3514649),(902,3547417),(904,3416349),(905,1032495794575179479080858001434),(907,3383583),(911,986395533261389980),(912,3547423),(913,8412728727937257513105),(915,1945623765011095584),(916,123158255108126),(917,896344759624742151614636867626),(918,990912328437547147),(919,3186983),(920,7158178972145177116786),(922,3350823),(923,9187564045425673273569),(924,136352327688256),(925,19647073926784454924361742),(927,986406529451376754),(928,3481903),(930,3547439),(931,9298276030116244635762),(933,1139547610761887858),(934,3383607),(935,1053944571010342955),(936,3121473),(937,37782510941167466200686609),(938,1139540463198052466),(939,1139543211507310793),(940,623996741871657937073956601970),(943,37782916774041237999403034),(944,1139534964968824946),(945,711649014735487006),(951,3547457),(953,14206428078128464511811598),(954,8265006138415116664865),(955,15052993570294320398402),(956,1035908187906162790),(957,1058473471284658290),(958,19647221536763092773609498),(959,1008905284121591904),(960,7708172341677700124820318760296474),(961,3383631),(962,1121520566459342962),(966,1044962120432033961),(967,2398324453952106733582),(969,8634062628076712550547),(970,12802603372845937917984),(971,1292583126337929242),(975,1080944184179867760),(978,3514721),(979,702641815480746012),(981,1116972981198831736),(982,15705358563),(983,29319845736439718850330655),(984,10551830369978246414353),(987,9187537021627811831922),(988,2973999),(989,70730241089747271422132338),(992,1062978720179503218),(993,14020088509750865256508),(994,26296350451642499535708185),(996,1135030266030686301),(997,86441110935733452277014553),(999,708167596529302768272017711126),(1000,1292601819042373664),(1001,2398346971400487747601),(1002,76473745596115128650580082),(1003,950357939344203914),(1004,3449209),(1005,1080977173152276544),(1007,309512515282083774287235506190),(1008,11585118278274758623261),(1010,3416445),(1011,1026919683100868776),(1014,136905372827879),(1015,777500097263769101223275757627),(1016,12322780866295170981919),(1017,9003029041347177382002),(1018,9298280541963685781725),(1020,6862837375893064073265),(1024,7121235930108675588232),(1026,1008911880117420065),(1027,15436218384),(1028,1040455773166362759),(1030,34155069282443883503108113),(1033,986399381619105906),(1036,614090803705735665615608791154),(1037,34155069282441135797829663),(1044,15168348274),(1048,129208120156274),(1049,990912325082046578),(1052,19647221500728248306376718),(1056,123708816752797),(1059,1135009371148263485),(1062,10551803340134145040398),(1063,626470506071704371203474423965),(1064,279803768724115270662749421593),(1066,1135030266232520905),(1067,1017933926738862194),(1070,76171182131349938308202610),(1072,1121520564580032626),(1073,68312389324379838768627766),(1074,1139547610090455154),(1081,9298276030114096889970),(1084,66498484036594681941008529),(1088,1040418382992457758),(1089,1099002568590942322),(1091,10551893412126692425745),(1093,80273610948662),(1094,837749804301860922),(1096,864771402066083904),(1098,1121524965713928361),(1100,927821796849270862),(1101,9298167939323516395550),(1102,23879015370789649801011222),(1103,981883686357368922),(1104,264946977058585738679398121486),(1105,1008886590141939808),(1106,1010265462141132823406800551968),(1108,11806208973589243494429),(1109,626472924403031014418811134066),(1110,1139547610761625714),(1112,1139534962686836850),(1113,708174243850270131006313193504),(1115,626472622171585122908642017474),(1116,878307482668359705),(1117,1135006073687965820),(1119,96718234826095207838384153),(1120,138555109695602),(1122,9335174022963675021472),(1123,3813551096499689358700880822673548),(1124,5111746643766496111482519551737903),(1125,8264852999535111446559),(1126,1139547610493157490),(1127,869293696008462390),(1129,1117024664487215302),(1130,136355549880497),(1131,1044962121035858055),(1132,1121511768487010418),(1133,119860928594035),(1139,1597518),(1147,1139535512979595432),(1154,1080992560543703119),(1157,1017928976990093426),(1158,986406527370879090),(1161,1950076232918024206),(1167,127008023109647),(1170,1049459124130234482),(1171,8412701704137785655410),(1172,1139534963089514610),(1174,71335294367411545180586098),(1178,1139547610694869106),(1180,27808651527870649867649038),(1185,132505983795249),(1192,96718677764131256539545629),(1197,9187537018878160076914),(1201,1058472919582457970),(1202,990912327095312498),(1205,129207314800841),(1206,9187537021625127215218),(1208,8892389114799929794740),(1210,981868287690530839),(1212,136905372278929),(1213,104576031409769848825667615),(1216,139102986346675),(1217,6862999541770848927915),(1221,8634085138375918829601),(1224,86446239720617418101612558),(1227,71032804631087402681122930),(1232,7932964730244871307328),(1237,614091105937023891002551746674),(1240,1017931725836279922),(1244,27808651491859996669722653),(1245,15705358442),(1248,2031846),(1249,990912328974811250),(1251,13087752306),(1252,68916815462319288170643570),(1254,626470506330030860124707995828),(1256,1053962173398212751),(1257,1058473471284396146),(1259,1080969473349263407),(1260,1117024664017289336),(1261,1121520566325100658),(1262,2629919),(1263,1139547609687761010),(1264,1139547605325471858),(1265,8154429267762761384050),(1266,626472923923406661850783613042),(1267,10551947470165694996502),(1268,113813010899089),(1269,554663635604325655665584472097),(1270,1292568830941724704),(1271,136905372786883),(1272,8264979067335235330075),(1273,1139531664151781490),(1274,1026938926232256665),(1275,3383599),(1276,2892063),(1277,13893189647),(1278,1121525514999603314),(1279,711647913545834526),(1280,1080950781651984414),(1281,1121528813869981841),(1282,1932112966128500765),(1283,127008023109834),(1284,129208120057970),(1285,34156139382775536758947882),(1286,118211393167499),(1287,68916594069877852527411339),(1288,13892804747),(1289,129206509478030),(1290,1121528813870096557),(1291,118211392708743),(1292,1117015862554853489),(1293,5132066192780362879432480383238258),(1294,11806425149669892284448),(1295,8855419025868775497821),(1296,1121524407836917814),(1297,8671010171515429208178),(1298,10551947470165694996494),(1299,86441775180659589822799886),(1300,932325396946477086),(1301,2031703),(1302,5132066192780510471404966127345778),(1303,2031830),(1304,986406525491798130),(1307,2170465435547780508135207559380998),(1308,6490925728341436600939762757861424),(1309,1121521665970897043),(1310,436899193714614294),(1311,13826056343),(1312,14508844018487257410519054),(1313,10551974489564368805902),(1314,851278747542053002),(1315,139104596893867),(1316,940939013525403961419945697309),(1317,139104396075240),(1318,1080987066072424472),(1319,19647258394216945615552526),(1320,1008911880251736097),(1321,9187505489283326247058),(1322,72543814246061062153666696),(1323,1878069771338743868),(1324,3383643),(1325,1531950),(1326,72543814246069858917425185),(1327,3416379),(1328,1002758937318736161087940681743),(1329,76473450488742895968469198),(1330,9335079445720152088721),(1331,9335079445721964413122),(1334,19647110820272602746191886),(1335,344403642784541989143871934271339628847118),(1336,14765744323),(1337,16107069552),(1338,1288114707726852110),(1339,16644685902),(1340,72846525446946367144100034),(1341,136353267196001),(1342,14362869824),(1343,14362591262),(1344,138555110105268),(1345,16913186940),(1346,9335079443522806939842),(1347,136354475982944),(1348,9187541525226834370614),(1349,1040455772025610374),(1352,1843353),(1353,16644292638),(1354,1139543211641249949),(1356,3579082717203525926944),(1357,14430003350),(1359,16644571200),(1360,27506087995559712257204238),(1361,16644833376),(1365,37781330205429360616488985),(1366,3416411),(1367,127008023109774),(1368,118211393167502),(1370,64986551913254707258335368),(1371,139104395829424),(1372,8265069173412978876431),(1373,9298140911124588765262),(1374,1121523308324896817),(1375,19647110820264355939139598),(1376,1040449725315375251),(1379,14508844000472858901004302),(1380,8855364983772758269967),(1381,16174620839),(1385,3383659),(1386,127007485706375),(1387,777497073694557694128294322202),(1390,118211392684167),(1391,118211392954503),(1392,267427390867211971266286649376),(1394,13024518314303406080032),(1396,4543735157975533664551676160458777),(1397,1135039612953886924),(1398,13892771975),(1401,9335137998015013953709),(1403,11585118260681968443421),(1405,11142315338119445266446),(1406,29319808824921777947009053),(1407,19647258394225192691040270),(1409,8265127720761850642528),(1410,64987511238522682488291475),(1411,1116976274834137143),(1413,9150639005139001606187),(1414,837705268711596057),(1415,990912328639144095),(1417,129207314800782),(1418,129207784038539),(1420,8080538682834816122944),(1421,1121528814138876109),(1422,1080987066475610142),(1423,76472970792326687528386754),(1424,118211393175753),(1425,1026938926231920787),(1427,3481963),(1428,139104060407989),(1429,11585073225236054728730),(1430,1884247),(1431,3416427),(1432,6530584301838933647389),(1433,8892371099849449701553),(1434,14698438810),(1435,132506654941360),(1436,1139544860908855483),(1438,1585335794821455904),(1444,7084252354570109820987),(1445,118211594215559),(1448,8634067138824709456076),(1449,1026944424528675010),(1450,968389382498336903),(1453,1121521666641985730),(1454,75264635291046463315312792),(1456,120410617782426),(1458,13356510121307851415599),(1459,71032878431574496401514690),(1460,139104060407869),(1461,9335137998015148163266),(1462,1035948325181448397),(1464,1013430326775750810),(1465,118211594494102),(1466,648548036309671951),(1468,8412728725738234290321),(1469,157786428899360),(1470,1135020364117450849),(1471,23879015370781403396653070),(1474,123709823656081),(1476,1292566082363932698),(1477,15100788766),(1478,11806479192865420607517),(1480,13356005721448725102666),(1481,136905372786864),(1483,10551803340134145040406),(1484,711654513233231905),(1485,1040449725517127830),(1486,12765709902292852490266),(1487,1117015865776390177),(1488,3579082731498653351962),(1489,1139539913509396685),(1492,11879440430),(1494,5903665248452677296264),(1495,1085494517279613073),(1496,79172421296182),(1497,55616491349509745386070151),(1500,76171514199766512648683714),(1501,792356585627693820366824071199),(1502,8892195436922919960721),(1503,563003284097794077),(1504,129758144356491),(1506,37782510941170765541015584),(1508,1135039062526771324),(1510,626467483757186866425871523994),(1511,13893189767),(1512,8634116677871190270156),(1513,15101296673),(1514,1040455773166624942),(1515,16644694215),(1516,1053962173465329862),(1517,113257281757238),(1518,563003284097728541),(1519,94904624852840169098043423),(1520,927828388281180175),(1522,981886976972283931),(1523,12765561280205473407007),(1525,129206509101195),(1526,16644595799),(1528,1058466323049701515),(1531,626470506182420867191395434640),(1532,136349642924089),(1533,76473561164708137047490754),(1534,9335151511563212128460),(1535,123617277192009961460531234),(1537,4612172457219889520669),(1538,309517351944682983435171766286),(1539,15680295474736128606282),(1540,1630427866926506058),(1542,616566985867709920896671514656),(1543,8412701704141543784598),(1544,15436873824),(1545,75264044972714807669571738),(1548,8670996655768946180290),(1550,1085496717980688557),(1551,76473450479738995382894798),(1552,10551893420373096783894),(1554,1139540462862344379),(1557,1292568831210225696),(1558,1139544860908806301),(1559,9298240006267967611082),(1562,5132066196407620016681475903127746),(1564,1139543212648267957),(1565,544757697290793403921059741836),(1567,118211594018951),(1569,136355549855856),(1571,9335079443521531822237),(1574,8782530966338704681682979587874833),(1577,9298194926832661831741),(1578,132506721984657),(1585,8412584596254762442891),(1586,7564079388915934544008),(1588,990912328639144093),(1589,4612208489316651335712),(1590,9150296712871999447073),(1592,1135039612953886923),(1594,1026919682631098536),(1595,127008761258150),(1596,71032730763038616022532234),(1597,136349911769116),(1599,79172421148726),(1604,8707921672962785788108),(1605,1135039612953878729),(1606,9187564043225576104141),(1607,8412710713539151020189),(1608,1044962122310992040),(1609,1139544862318362829),(1610,4464548965583463874585),(1611,9335079445721561710752),(1612,1085496717980852429),(1614,1121521665970897090),(1615,1121523315976560841),(1616,626472924513724994056789401772),(1617,1121521665232617625),(1618,11806479192865622130720),(1619,990912328638898323),(1620,11806479192865622065184),(1625,113259362263094),(1626,7084346957107501006992),(1627,616566985867709920896671506464),(1628,10551785325185745502233),(1629,131947905335313),(1631,711652314142883979),(1632,130306826453197),(1633,129206509478086),(1634,1139539912234213546),(1636,1044962122311327951),(1637,1040445326933483655),(1640,1040451924875927757),(1642,8670987639222433071242),(1643,932356186828841099),(1644,131956428365878),(1645,74961665925842512922214550),(1646,8412701696994047139994),(1647,8892357563211104788625),(1648,129207784562827),(1649,127007486197961),(1650,1058472920723677391),(1655,10551929453568162258958),(1656,282280554205729115229634494482),(1657,837768498281513018),(1661,1053962174002225353),(1662,103916332540050),(1664,131947905540150),(1665,8855446014478036377647),(1666,132506721837201),(1667,79171347406902),(1668,716150963417391158),(1674,226505905635360),(1675,14020088505352482938909),(1676,131955220553782),(1677,131951059804214),(1680,11806479192865420779552),(1682,117269494144196338226946082),(1684,122407096840658888262115334),(1685,8412728729037172129949),(1686,3579078213603831447581),(1688,122105197422654854925770786),(1691,7637596123391385321518),(1695,932356186829086859),(1696,119861130453138),(1699,120960977551507),(1701,1044962122311000233),(1703,3579082731498653696032),(1704,8412728714190879137937),(1707,869298643206905910),(1710,932325396946477110),(1711,129207784546474),(1716,10551947455322220896270),(1718,9187564032778806075537),(1719,12987642788327559790621),(1720,5111761502066994175337067939487770),(1722,19647258443765338347929626),(1724,873796744135131270),(1726,8486470663288824971407),(1733,1040455772025503878),(1742,48060409819999336426815512),(1743,1040455773166624934),(1744,8523413693780991524998),(1748,19647258394225192691089440),(1750,1044962121573064870),(1751,1139531115805270173),(1752,1121528813870399654),(1755,127007486189734),(1758,1008919579114479680),(1761,7563957791726800871560),(1762,1080987069697228864),(1764,116010960453811),(1765,1080987069696950302),(1766,125907906732129),(1767,131956429406262),(1769,1585335794820972573),(1772,14631485530),(1773,131956832125040),(1774,15436333086),(1775,927828392241012766),(1776,9298140877040802078813),(1779,8855094756801476567119),(1782,927843785403801658),(1783,9150666051479267508390),(1784,810742502202261534),(1785,1080987068757311552),(1786,1581102),(1791,1139539913509134509),(1794,1080983771161567322),(1797,131956429406352),(1800,981863890114265167),(1807,8855491084563197567006),(1809,8855419025868774957083),(1811,990912328102027403),(1813,1116971880479072335),(1814,1121528814205984944),(1818,1271288134118283426971757827006145081196797986),(1820,13355929156955920621615),(1823,8302021236950171861131),(1825,1080950778497720350),(1828,614090803705735664516096958635),(1829,65894353330339971014918343),(1831,7121294485151041167390),(1833,9187347845151808798750),(1834,1058472916629209118),(1836,136905372336297),(1840,193528878342176),(1842,72542670345256614331424798),(1843,8707921672960638042284),(1847,76473561092630749182853276),(1850,13355924648408021327914),(1851,1135039612953886861),(1852,129207314800775),(1853,139104395591853),(1854,711653963477475462),(1855,37783211917454912755327005),(1857,8412728729038178762909),(1858,124806650757288),(1859,1026919682631073959),(1862,1012654900665982928595003260938),(1863,990912328102273181),(1864,8412710711340798935190),(1865,132504909906093),(1867,132506654875817),(1869,810742502202212376),(1872,1974501),(1873,126453636219014),(1875,1884355),(1876,8265123242997524987979),(1877,15436726350),(1879,9187564043226314031272),(1880,264946977058585753522872246294),(1882,1008893188151312417),(1883,225322920576877649162462814222),(1884,1035926881885814886),(1888,16644276252),(1889,11806425149670160719904),(1890,11806208974138932191257),(1891,106115288629401),(1893,23878056036510077672480790),(1895,2398328957001978265617),(1899,720655664502898737),(1902,27808651491857247890653210),(1908,122408351372412926619615298),(1910,222109000056931),(1914,127007485730951),(1917,1058466873409659027),(1918,6235720156976579199116),(1920,37783396411922745173442592),(1921,1121530463808970936),(1928,139103321694361),(1935,66196547657538609962229900),(1937,1884374),(1941,23878388113937700028153887),(1943,15503745198),(1944,132506654679185),(1951,1080977172749623354),(1952,1121530463137374361),(1953,1080962878159519856),(1955,9298212975316300472413),(1959,1139547611097522381),(1960,626468692683038006252437831874),(1964,32342344752912628957028366),(1965,12765628834200420605963),(1967,15435980854),(1968,1884275),(1970,9335079445721964536002),(1974,1116991675178483767),(1976,16644784218),(1979,74962256293718159831400582),(1982,8855491099955487432747),(1983,16913465468),(1984,10551974491763392094230),(1985,15771877406),(1987,136351924568119),(1988,16644522042),(1990,8855301930079440609313),(1994,16644964464),(1995,15436283928),(1996,711654513232846881),(1997,9298239962829606887517),(2002,940910601039015841510602686524),(2004,869295894763380881),(2005,8043649714780571410522),(2008,76473450479738993235148974),(2009,9187559540726467059880),(2010,66800715464475091397607563),(2011,72846414748459278966317232),(2016,127008023109827),(2018,9187505493132153839819),(2019,136355548913776),(2020,7121285486749087408273),(2021,1058470170803527819),(2024,1053955570086527073),(2026,581900130890490747562029564038),(2029,136353804320784),(2034,9297870667660967288857),(2035,67706967192906584519057504),(2038,15237573604870793191453),(2042,18943669410329915909079727572120764447),(2043,76171182131329593450250374),(2047,129206508986507),(2053,1139531116342124698),(2054,8486367051903113371681),(2055,856725237389638869256136818714),(2056,58034269170230913495998497),(2057,7416311777693990502540),(2058,120410416210059),(2060,74962293200719308108980422),(2061,1302574),(2062,7084401006901038776476),(2064,16913318012),(2065,47153494035810483368894497),(2071,13577312604388730609711),(2073,8412728727938667241675),(2074,8670996659068017959115),(2075,13355924648406880313391),(2077,702645114417717281),(2084,1121528813870399662),(2090,12765561280206010277919),(2092,15436611648),(2093,37782879758955350617096239),(2094,1135030265225281660),(2095,15436824666),(2115,9187505493130476003485),(2116,16108011632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576426 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83414c83b71105 0x238c609427b91de 0x862148c8ef09da 0x127c06080c3119e) (w 0x1ec2938b550052 0xe40de81bf020e 0x1e840be871710ce 0x218c25a85390b76)) (q (w 0x5440bb81810b6a 0x13b401c87470522 0x16dc477820d10ae 0x6f2014c5150ae6) (w 0x1ea47488721020e 0x23ac01485bb0b2e 0xe40be8867047e 0x23bc10684ed11c6))) (q (q (w 0x17bc11140298ae6 0x249c4928b4b0066 0x88a061c4ed11de 0x30c445840503c2) (w 0xa6419f84ed16c2 0x30e28a88ef041a 0x9ec06181510051 0x15443f68d008053)) (q (w 0x1afc46f40c38b6e 0x1ba20bec03907fe 0x5f447d8c250166 0xe40de87170eca) (w 0x49c06188eb0a62 0x1eb42308527020e 0x3304241848911ca 0x270c014843f088a)))) (q (q (q (w 0x31a4422856d02a2 0x2ce2768b0f10ce 0x30e2e28ad516a1 0x23d43d08b6b1add) (w 0x22f461084d30e2e 0x1eb4247840511ca 0xa401c81070186 0x31a44228a311386)) (q (w 0x23ac2768b0f10ce 0x238c47780b316a6 0x22f45f08b7e8167 0x2d5422688e5080a) (w 0x2c3c43380b30a4e 0x5444e1847b0072 0x23d2059c4ed0ada 0x23ac64e84d30c22))) (q (q (w 0x1eb44cb84890c42 0x2d5422c846111ca 0x13b447788e30a4e 0x2d9a0bec9c30052) (w 0x270c47788e306ea 0x13b40be80331696 0x330454481328067 0xcc3d680c315aa)) (q (w 0x4ac325802d11d6 0x28c4059817d024e 0xce27680290012 0x1b0a059c5311b9d) (w 0x2b4c3ec86190cae 0xe1445487650ed2 0x23e426988eb0a66 0x197446f88f50166))))) (q (q (q (q (w 0x179c5f088bd0802 0x239423288f316fe 0x112c66084830912 0x113423786870a22) (w 0x219c29388450cfe 0x38c41980e911ba 0xcc445896502f2 0x15b423d815100c2)) (q (w 0x23bc47180391386 0xce01485c109da 0x31ac1d686870135 0x23ec01c88dd07a6) (w 0xcc03c8cd88137 0x2ce47288e311de 0x21141668b3111bd 0x23ac2b9816d0806))) (q (q (w 0x238c477803300f2 0x165c04d88448187 0x6f40838e910b32 0x13b40a880c310ce) (w 0x16ec3d486ff0e42 0x238c477807911d6 0x237401985730072 0x315405f88fa8137)) (q (w 0x135442287f70b36 0x172a05fc039172e 0x100c16688df05da 0x32744fa80bf10ce) (w 0x24944938b61020e 0x1dbc27688dd0136 0x23ac2dd87a90e42 0xe447188ef00f2)))) (q (q (q (w 0x2cc47280330ae6 0x1fdc62a80b48137 0x6f426a81c1008e 0x32744fa8107103a) (w 0x15942568925124e 0x1dbc470888911da 0x16ec3d4870d0e42 0x238c477807911d6)) (q (w 0x239401985730072 0x2cc04d840710ce 0x6fc5f084968167 0x219c05989e302a2) (w 0x1ea4390809b080e 0x23bc03c88eb0b76 0xcc2b9803911c6 0x41c09485628137))) (q (q (w 0x159424889270456 0x16ec3d487210052 0x238c477807911d6 0x26c01985730072) (w 0x219a059ca3100f6 0x28440df822b02f2 0x28c4059873f02a2 0x1c8401484e300f6)) (q (w 0x1e447585bb0f52 0x15cc01c88e311de 0x31fa014c09b0066 0xce47788e30e46) (w 0xa447788e306d9 0x134c47a8f230976 0x39ec028409b8052 0x14631c858f0dd2)))))) (q (q (q (q (q (w 0x14447d8cf115ed 0xc1452f87650c9e 0x1c6438b82ed0602 0x127c46f88871072) (w 0x17ec39182130fee 0x23bc471803911da 0x4540db80ed0976 0x21140a98029000a)) (q (w 0x23d2028c8dd005a 0x26c47580510066 0xce01481b701da 0xcac47a90490481) (w 0x90464e800480a3 0x26e47788e30d62 0x12141958bd51ec1 0x281c7af40b38136))) (q (q (w 0x2c6c02840b38166 0x3d84120809b11ea 0x1ac4059800480a3 0xae4475805117b6) (w 0x1fda059c40500a3 0x134c26a88f51406 0x1b2c24f40b591ca 0x3d8403d8aaf11ca)) (q (w 0xae447588670d0a 0x1c1c3fb40bf80a2 0x23d426984dd11ca 0x1e8459e88fb1e9e) (w 0x3d8405f8a250e2e 0x26c15c88eb0072 0x2cc46e886700a2 0x334405a40b38d0a)))) (q (q (q (w 0x14415c88eb1ec2 0x1a1405988e90136 0x14602884090482 0x224204dc3590685) (w 0x2d2449840b3a046 0x33246e640b5908e 0x1ae435b89771352 0x26bc2ea85d311de)) (q (w 0x14c44da40bf9d42 0x23bc35c86ad12ee 0x29c205fc0bf1332 0x228a061c1870b22) (w 0x15340498115a022 0x283450784c082fb 0xbb455f4187817e 0x279c0b2879683c3))) (q (q (w 0x15c03081ac8427 0x39c576813080c3 0x2d442388fc8433 0x8662908218816b) (w 0x88e43481dd103d 0x1860e7806114a1 0x335c24380570581 0x103a02bc0bf0126)) (q (w 0x2bb4097423f8086 0x222a097c52101ce 0xda424880e70d72 0x4bc09280050246) (w 0x72c26240e78432 0x1b8479141238432 0x39e0738122825f 0x61a091c6b90009))))) (q (q (q (q (w 0x4c400985230a5a 0x30210cc007025a 0x814705805900de 0x2fc00989f50a66) (w 0xa462998e0a84f7 0x44148831f1001 0x9ec0d583ed07e2 0x4f40a189f500de)) (q (w 0x4b410281310026 0x4f605f8219000e 0xa0a1c0bf18c5 0x3ed40d8427b89f6) (w 0x2fc5bc406f80de 0x442ff813e8523 0xc6c359823f0232 0x81421283ff051a))) (q (q (w 0xa15ec0bf0286 0x1b408c81b50052 0xe740e9824107fe 0x8140a182bd0276) (w 0x3a5c4e0406d817e 0x86409e806d0a72 0x1b60038131025a 0x25c2098c0bf1939)) (q (w 0xc6c749413b817e 0x50e05f844a827b 0x27d20e9c0bf14cd 0x2fc5424219817e) (w 0xb0605f8b22857b 0x2d6a161c0bf16a5 0x2fc3ac42cd817e 0x5605f801485b3)))) (q (q (q (w 0x2fea008c0bf0021 0x2fc61a4301817e 0xc2605f87d4860b 0x231218ac0bf191d) (w 0x2fc651431b817e 0xd0e05f8818867f 0x311a1afc0bf181d 0x2fc3f34363817e)) (q (w 0xda605f8b1e86cf 0x294a1cfc0bf1799 0x2fc2e443a3817e 0xeae05f8e90874f) (w 0x16e21dbc0bf124d 0x2fc6a843b9817e 0x58605f81608777 0x33721e2c0bf18e9))) (q (q (w 0x2fc45b440d817e 0x116605f8fc48897 0x40d2232c0bf2065 0x2fc7b2446f817e) (w 0x121e05f8cde88ef 0x3a0a24bc0bf0b15 0x2fc69544ad817e 0x12de05f8a6e896b)) (q (w 0x167a25fc0bf1391 0x2fc27144d1817e 0x13d605f908689c7 0x67227cc0bf14c9) (w 0x2fc5b5419d817e 0x145605f8f5089f7 0x3a1a28bc0bf0df1 0x2fc4554521817e))))))) (q (q (q (q (q (q (w 0x14f605f86888a47 0x2792157c0bf055d 0x2fc4274543817e 0x23605f808c8a93) (w 0x189a2aac0bf0e6d 0x2fc0054559817e 0x158e05f89cc8017 0x286a188c0bf0621)) (q (w 0x2fc5114565817e 0x71e05f81c68b17 0x3062079c0bf01e5 0x2fc516458d817e) (w 0x167e05f8c968b1f 0x1c8a058c0bf0161 0x2fc13345a3817e 0x147605f851c84cf))) (q (q (w 0xdb22bbc0bf0aed 0x2fc51d436d817e 0x47e05f811e8b6b 0x832055c0bf0155) (w 0x2fc03c420d817e 0x2fe63884c480f3 0x23aa2dcc4e10cc1 0x4c44b985bd8d72)) (q (w 0xd1445684b31282 0x4d423681368b93 0x2ffc208446d894e 0x174e5188aae894f) (w 0x17564a985391045 0x1c840e086ad021a 0x176635c89370f7e 0x17522f0c3ff1231)))) (q (q (q (w 0x1ae449b86ad0f1e 0x38b43058b328bab 0x17542f045e7a092 0x101400c88fe8bab) (w 0x17ee298893e8bc3 0x21b4176808f0ba9 0x23fc4a984071726 0x17842b380190d5a)) (q (w 0x323409845d59266 0x1ae44a989370bc3 0x17562ea84270d5a 0x182e18a8171035d) (w 0x162a308c6b9126d 0x50a30cc5c51932 0x1adc4a246218d26 0x24fa2eac5d50c4f))) (q (q (w 0x21b42eb81e302c2 0x175e0e78919084e 0xf5c1344647880e 0x1f1c20984150506) (w 0x1efc569876f0cf2 0x10bc2158b910c66 0x17544a682fd1126 0x4c2325c6ad0d6e)) (q (w 0x192c4ab86578832 0x254c48c84270c8e 0x197635c89370d5a 0x181c28f878d1199) (w 0xf941d9853d0cc2 0x191c325466787d2 0x24dc32e866712ae 0x1ab435c894512a6))))) (q (q (q (q (w 0x191e35989190d6e 0xdd2325c4d31265 0xf14230865d84aa 0x357c14e8295044e) (w 0x1edc3c289b10286 0x1ae44a9893710c2 0x252421385c50d5a 0x230c32386b30c4e)) (q (w 0x40dc4a4429587fe 0x254c26985fa8c4f 0x18442ea894d0d5a 0x191e2e28bd48c23) (w 0x1ae449b825b17a9 0x24cc14a823f0d66 0x1764313466d8c22 0x2f540ee807b0b8a))) (q (q (w 0x14e449f8823098e 0x254c49b845b0a62 0x8fc35986ad0d72 0x23fc461842f0856) (w 0x21b43088933052a 0x25ac1b442958cda 0x192a217c4ed091e 0x175c550807b155e)) (q (w 0x100420488ff10da 0x2534216842b080a 0x1adc4a282950baa 0x1ae449b86ad12a6) (w 0x10b673e8b608857 0x2e6c0988539058e 0x253421384090c96 0x1adc4a282950baa)))) (q (q (q (w 0x24ec27686ad12a6 0x1acc35c89370856 0x1714202820c852b 0x24dc14a85fa858f) (w 0xa5635686b912a6 0xdb2213c5930609 0x15e4780436d8c32 0x1a4464981308857)) (q (w 0x1756671840c8b27 0x281a2ebc07b157d 0xa54470446f88de 0x357c56a8498852b) (w 0x242c1ae83bd09fe 0x1dec138867b0c2e 0x17140178009000e 0x39fc760435d86ea))) (q (q (w 0x395454f8f7f1ee2 0x19f4203820b0d0e 0xadc210892d064e 0x16fc53c86630fae) (w 0x28240a183431abe 0x20c427b8aaf0006 0x1dec138835d09c2 0x242e2802f001a)) (q (w 0xade1ba8257000e 0xadc1dec6c50c59 0x148215bc77b0b8a 0x282425483431872) (w 0x20c427b8aaf0006 0xbc15b893506ba 0x1dec13885c50012 0x357c2c542b786ea)))))) (q (q (q (q (q (w 0x101417189c706bb 0xadc2e28d8b06ea 0x10c42e2835c856f 0x18fc2c5435d856e) (w 0x392a210c2b70862 0x322421f84998a3e 0x171415b84210eaa 0x114c24281428bb3)) (q (w 0x1ab42ae45fb8862 0x1b0c5dd455d8382 0x1c6c38b87d90eca 0x17d472a85c30aba) (w 0x504788820b070a 0x73c1fd8d4b0812 0xf0c1da841b148a 0x16fc30b86870b4e))) (q (q (w 0x1ba43a584a91652 0x322432d85d90876 0x1d543e080630bf6 0xadc21885c50842) (w 0x1b14231442186ba 0x126433d82d90a62 0x10ee21082b70b8a 0x17142fd8c89087e)) (q (w 0x171441487c1056e 0x171411c8c9088c7 0x20c421d44998682 0x9ac16b8c908877) (w 0x31dc238885d0cca 0x108415b85c5087e 0xb5e1ae84630c46 0x73c72a80ed0ee5)))) (q (q (q (w 0x1a942a285bf038a 0xb942b382590472 0x12cc2108281048a 0x116c3f9814308be) (w 0x10ec262807b0b8a 0x188c15b843105ae 0xb96418835d08c6 0x11c611c86070d49)) (q (w 0x17b423884d11bdd 0x326422d82e50fe6 0x20c416b81430876 0xd7421084630576) (w 0xade2e282b70862 0xaee14a81091d19 0x6f216bc0030b25 0x27b40df42e59856))) (q (q (w 0x1086244814286bb 0x76c3e589dd1d89 0x118e277835e8877 0x60e2b78d470305) (w 0x6f2238c0a515b9 0x181c4e944a99712 0x1fec0ec886a8abb 0x152a2d3c6d71042)) (q (w 0x22e441245d98d26 0x5c0cc45ed90de 0x17ee17e8a4e8333 0x183630688951199) (w 0x2f1420a8b0d103d 0x184659e87a90ede 0x7644d282911021 0x25644428fe503ba))))) (q (q (q (q (w 0x2a6c5d1858a8c47 0x2a6c2c546278b8a 0x353c2bc8f7e8c97 0x197a32dcaa31ee2) (w 0x198a09ec63b027a 0x196c0e78c65196a 0x18ec3e0847b027a 0xadc2e28d5f0686)) (q (w 0x1ba41da8fb0827b 0xef41a1813d0c72 0x95427084ed04f6 0xdd42938d5f004e) (w 0x20c42c58aaf0ef6 0x118401788091412 0x9e2e28a9b0012 0x392473382530789))) (q (q (w 0x3922017c5e91496 0x295209ec43f15e6 0x180c13e827705ce 0x274c09e8e67078a) (w 0x185c293833d005e 0x1a0411384f11362 0x1f0424284b1091a 0xadc21f8d5f0c7e)) (q (w 0x171454d86270c96 0x20a416c402f804e 0x126209ec5c509e2 0x3dda129c3410c26) (w 0xa6c12988730472 0x1714325843f1abe 0x9c54d813d1fee 0x18ec7fb84af1f96)))) (q (q (q (w 0x4f432585c51536 0x89c03187c1004e 0x357c0138a9b027a 0x2952031c5c50c96) (w 0x442ae826b04de 0x27f42e28b15056e 0xa5c55786250c76 0x357c58a8055091a)) (q (w 0xbc03185c50c96 0x96411b898280ab 0x185c4e9833d05c6 0x89c27889b105d6) (w 0x9c54d806300aa 0xbc2e2864b1abe 0xedc12e8298805f 0x357c0178a9b121a))) (q (q (w 0xbe2e280270c96 0x244202ac40710fd 0x7e42e34063880e 0x25f435c88f484a7) (w 0x70453081bc84bb 0x14e441b426b852a 0x9ee60f8c3884ef 0x158a13ec6870cf9)) (q (w 0xa4022427b84f6 0x1ad435786b710c6 0x1dec2928616852f 0xdd214dc02f0b8a) (w 0x9e013803108c2 0xfac4958e2304bd 0x3e52018c3c307c2 0x23d40188003068a)))))))) (q (q (q (q (q (q (q (w 0x4ac43f8127106e 0xc6230802b098e 0x159c1ff86db1165 0x216c4a784050522) (w 0x23d4179843d1016 0xb664b4887f106e 0x14c44cf81dd1679 0xb6438b87a11f2a)) (q (w 0x21fc2638031139e 0xac093812b106e 0xae230898f020e 0x14e441b84070751) (w 0xc62bc8f951a9e 0x30b47c68a1f1a9d 0x263c34885391672 0x138401889cf1f2a))) (q (q (w 0x11f4230802b0a4e 0xc01389c5131e 0x14c47ca402b8976 0xac16cc99f0063) (w 0x24ac4eb878e8057 0x3e5429c83ff106e 0x29c052856710fe 0x25a45578a1700f6)) (q (w 0x273a015c8f50056 0xe9c2578b3d0e96 0x290c38b8a070f42 0x96c03d86db10fe) (w 0x116c6d084c707fe 0x253c0988535133e 0xb9e47a8539106e 0x3e541a28b3d139d)))) (q (q (q (w 0x10ec38b83c30f42 0x78c47a88371166 0x14e47ca42eb90fe 0x12ec001840705d6) (w 0x24ac4cf898f0ace 0xbce22d88d285d7 0x6060bf81810f3d 0xd0e6218fc70c81)) (q (w 0x31ac343866f0cfd 0x15cc4e7866b07a6 0x4c4244818306d2 0x3c00b834316e6) (w 0x244407580e901c6 0x216c4cf81d702fe 0x5fe0bc887f02e2 0x25f46ed86b10c81))) (q (q (w 0x1eb414b417f82fe 0xa5e0078009137a 0x5e443f810d11e9 0x161404484b68687) (w 0x1e842dd85731f36 0x6f438b84cd0996 0xa5c56089690686 0x32c2938b73089a)) (q (w 0x38c0a889ad115e 0x5c442d81d701d6 0x5fc14a817910fe 0x25f413b82d90b6e) (w 0x22647a86b91f2a 0x1ae44be8b610b69 0x29cc27988f51f2a 0x1ec0ce40898112))))) (q (q (q (q (w 0x3ae09083aa81c7 0x8620bfc6b912f9 0x14e408e429790f2 0x9741a1c1b705b3) (w 0x4a401743a791ea 0x7340e780368753 0x23d40b3825d0252 0x216c0f380368757)) (q (w 0x20dc47a84031256 0x3e344cf43b5874e 0x5c03f803702c2 0x71447a8403074e) (w 0x18e03183b50756 0xe9e48886c71555 0x25f21d5c4ad0b7d 0x23d435c8f950a62))) (q (q (w 0xfd412f892a876b 0x15cc4e783450786 0x216c3d085bb167a 0x4340de8a3d0e2e) (w 0x3e5413bc27703ba 0x2244c788f504ba 0xed44cf806310fe 0xf162788b04876b)) (q (w 0x1bca1f0c295146d 0xa5437a443d852a 0x126614a8776891b 0x922265c2951a51) (w 0xa5471a4249852a 0x13ce14a8ee8899b 0x21a17cc29505f1 0xa5415a4087852a)))) (q (q (q (w 0x57614a815c856b 0x82169c29505a5 0xa540664021852a 0x149614a857c819b) (w 0x31322aec2951149 0xa541c84563852a 0xa5614a846c8723 0x25a2175c55305d5)) (q (w 0xac1ff82eb05ce 0x97484485530b6e 0x6041db402b880a 0x290c02381bc84bb) (w 0x1dbc390870d019a 0x20dc2dd8b070f52 0x49c2b9813111ea 0xedc2b68b61020e))) (q (q (w 0x13b44a788af135a 0x63c2dd404783c6 0x1c5c38487a1026a 0x43412f8cb90e36) (w 0x3d0a066c1e30702 0x159c185830f10ae 0x122456484e50f5a 0xda440584b70962)) (q (w 0x11844e784d50b2e 0x149c5df8969089a 0x49c10c838316aa 0x33441b84430a72) (w 0x11c0a8817710b6 0x24ac4a781b703c6 0x23d4518899f07fe 0x4b2023c05509da)))))) (q (q (q (q (q (w 0x9745b084070432 0x13b44a780470302 0x159a023c0310112 0xac7ca405595be) (w 0x11c4c78031133e 0xc6051879e8057 0x232a01ac4050069 0x3c0364047836e)) (q (w 0x11e02381fc80db 0x1bb2044c5b706f9 0x114c0d3413580b2 0x245c321890e8303) (w 0x1120c7c8fd1222 0x60424b41fd8d62 0x28479190150026 0x125c590872d0dda))) (q (q (w 0x28624880130e5a 0x281c2488f610e7d 0x4bc2b841818922 0x1fb465d412f8922) (w 0x23ac3fb84b317ae 0x130422986b90286 0x1bb40498013025e 0x14240c080050142)) (q (w 0x4d424885710ade 0x3d841068f228143 0x28477d8fd4825f 0x4d66a380a10456) (w 0xa0c0c4ed0ad9 0x14e47bf425d89c6 0xbc2173c623107a 0xa52175c63b1782)))) (q (q (q (w 0x290c2dd801d02c6 0x1bf43d28137037a 0x7608681dd0e16 0xe4474861111bd) (w 0xd5401c413791f6 0x39e4247813482c7 0xbc62e2890a852b 0xc2e44281e31261)) (q (w 0xc3e03883f90369 0x17ca1aace8509fd 0x8ac113843105c6 0xb8c66a82a485c7) (w 0xa9611384330456 0x89c218822b1515 0x14cc0964227854a 0x89c75142a59536))) (q (q (w 0x30e0618b34844f 0xb8e538859b0e3d 0x1ea215ac2b50721 0x18ec0a1436985a6) (w 0x77408e803886fb 0x285c17b80c88707 0x394c038831905ef 0xfe60e78eb50736)) (q (w 0x19fa202c86f0261 0x10a19ec33d0d2a 0x32423c826f1b5a 0x13c419e8df1063e) (w 0x101403985011452 0x88c1fc8fa90d66 0x73c75a8f9907fe 0xe0c0ee85b70072))))) (q (q (q (q (w 0x64721426f8806 0x88c13788710072 0x7760ee840307fe 0x14ac61d82670005) (w 0xc7c1cd84248447 0x1c142e0834a84cf 0x18cc14384d31416 0x20dc30780f5106a)) (q (w 0x17d429a82ed107a 0x207c21283b90cea 0xffc1ca83ed027e 0x7bc41281cf0472) (w 0x159c2db81dd1f32 0x209c32388348473 0x1a1c28184d3050e 0x159c11f86070d9a))) (q (q (w 0x20da137c81f0736 0x5942bc826f1cb2 0xf0c1fa881f107a 0x3a6c18f826707fe) (w 0xe40e784010472 0x7bc40a8eb51056 0x16dc0ee80251f32 0x30ec1888f968473)) (q (w 0x8f41f880710a56 0x940e781ef0472 0x7747cc85b71d6a 0x9620181dd02c6) (w 0x16fa0b1c3491059 0x7643fe41dd8006 0x3ea47f341d990de 0xbdc1114239884a)))) (q (q (q (w 0x105c3bf80710d66 0x73c5518239072a 0x88e01c80251282 0xb52137c39b1545) (w 0xf741d783730372 0x1b543f587450dfe 0x304430386cd0d0e 0x21dc01c8e59042a)) (q (w 0xa1c0e784250786 0xfd455189a5133a 0x9bc7e484251212 0x159c2018025039e) (w 0xa6a0dcc2230802 0x1b46bc429b8c0e 0x1a8c013802f0536 0x100c4a08aa31822))) (q (q (w 0x73c21283f5004a 0x88c13781b90446 0x5c15241b9804a 0x6e4111c291001a) (w 0x3d47d941b98806 0xd2c55c426f827e 0x282c3a285c105a2 0x85432c82870f9a)) (q (w 0x14d42fa860f133a 0xe5409f826f0772 0xfb42b3899f1282 0xffc3598aa31212) (w 0xc7c18c82230efe 0xe40dc82ed064a 0x4fe2008403004a 0x3b020dcc5c51921))))))) (q (q (q (q (q (q (w 0x4fc012816303a2 0x100c09f80471716 0x100c09f80470a62 0x58c0ec84ac808f) (w 0x11c75a8b99004a 0x11c75a85bf0806 0x14cc012c1cf0806 0xffc35789c6808f)) (q (w 0x235412c85ef128e 0xfb421283250626 0x3421884370486 0x2a6c0a28fa90a72) (w 0x15e40b2824c827f 0x271c4ac8335127a 0xf0c1fa89010346 0x4fc18f820f032e))) (q (q (w 0x21bc4a0853912aa 0x49c0368230827f 0x4140d2814880db 0x2ad4036814f0336) (w 0xc7c107803d0732 0xe40128047027e 0x51c063406d839e 0x52063c42500a6)) (q (w 0x14a00ac0f7061e 0x10941c980150296 0xfc445d401587ea 0x54173405387da) (w 0x560e7802500da 0x62c06e8059018d 0x227c02cc0710362 0x31e7d584250726)))) (q (q (q (w 0xe4c3bf83f100b1 0x5406385790472 0x1b40e78025008e 0x52c0da40158ae6) (w 0x1acc106405980e2 0x164082ce85018f 0xe20a2c4250726 0x51401c4147820a)) (q (w 0x73c00a857300da 0xfc40824145804a 0x540a2810587da 0xe200ac06d0072) (w 0x1092082c06d020a 0x940e781051d8e 0x110c18a8058828b 0x5d446340598466))) (q (q (w 0x4fc0a2807100b2 0x109401c8025008e 0x182a02cc1cf020a 0x41402c80f70a6e) (w 0xe40128047027e 0x5346e14059839e 0x11c09f84250432 0x4160e78039004a)) (q (w 0x1f8c595827d0f85 0x41543ce8a590dfe 0x51667981651d0a 0x14e454081ef0d05) (w 0x3a143bf814509c2 0x3cc7d58cfd00a6 0xfd41f683f11c9e 0x5402c81050786))))) (q (q (q (q (w 0x1b402380250072 0x49c5d9401587fe 0xdac34f825c80b3 0x3740d585a901d2) (w 0x2f429c82190c16 0x3f455a803f0172 0x2f650880028173 0x2f41a3869f06d5)) (q (w 0x14e429b817506c6 0x8d403481ab036a 0xe4c07e80590172 0x2e6063803880b3) (w 0xd9c742853910e5 0x2f429e8f6c817b 0x4fc1ff805903de 0x73c01c8025008e))) (q (q (w 0x16600a831900da 0x7bc0a284e10c2d 0x1dfc0a3889f0af2 0x3cc67e80531d0a) (w 0xf7c1fa83ed1c9e 0x5418c80590786 0x56023803900da 0x14e01282d90071)) (q (w 0x11c01285391545 0x9429c8ec080b3 0x14c00a805903ae 0x14e00c8868802b) (w 0xe429c86ad0ac1 0x560128047002a 0x960568a310005 0x149a00ac4030029)))) (q (q (q (w 0xd0c01c404791b6 0x1b611f803880b3 0x10740b685bf03ed 0x2b600a81cf039a) (w 0x2540f980790b7d 0x3400a81cf015a 0x1184023852700b2 0xeaa023c0090256)) (q (w 0x240c4800d039e 0x149c2768007080e 0x2b6095804708c2 0x1d1437f86eb059d) (w 0x3aa417e855f0f3a 0xa1c0fa8985133e 0xf0c32b8930817b 0x2c9c1d782bf023a))) (q (q (w 0x403c3ce87990dfe 0x2f448e892b1242 0x262c00c8287002a 0x159c05686c10eea) (w 0x10240e48add0072 0x6dc006801502a2 0x101c01784e100b2 0x4ac230852709da)) (q (w 0x16fc0f940ad808e 0x102404a80a5004a 0x73c02380ad039a 0x1640958007002a) (w 0x1fec0f28848804b 0x101c0364047a076 0x40344cd4025804a 0x5429c8b9e80db)))))) (q (q (q (q (q (w 0x2f601280ad8a66 0x8ec063c2910b4d 0x5405e86db01d3 0x15aa012c025001a) (w 0x45205ec4ef02e2 0x294401280bd1c4e 0x7bc4f140bd802a 0x9408a80a102ea)) (q (w 0xb0405e801514a2 0x294436d80bd0b32 0x81c17340bd802a 0x5452884ef02e2) (w 0x41618589a481e7 0x3fc09fd0130285 0x1a4030805d0916 0x3cc08281150b36))) (q (q (w 0x294436d8025039e 0x2f421980150a9a 0x122c78f813e80c3 0x1b6c0e7806900ba) (w 0x10cc00a854d14a2 0x4162cc82c081e7 0x4140d783590309 0x45407b84ef160a)) (q (w 0x1b6c01281cf01e6 0x3ce367801514a2 0x3cc0ba81710229 0x5452880bd00c2) (w 0x14cc1a44061804a 0x22443b181db017b 0x182079c025002a 0x3cc00980c70a66)))) (q (q (q (w 0x168a063c061002a 0x5411d80af0026 0x3cc0ea876281e7 0x1840128015018e) (w 0x8ec2d180ae818f 0x329a057c017002a 0x31c27780af0b22 0x5e4231406180c2)) (q (w 0x40ec44840af8252 0xb0c03c80f11c7e 0x2dc40b580af004a 0x31e00a835f024a) (w 0x2c643d381e70179 0x54063817b02da 0x3c205ec0af004a 0x14cc81d80c780f2))) (q (q (w 0x79406387fa81e7 0x3cc42485330692 0x2f421a8303002a 0x9411580b8817b) (w 0x103205cc061015e 0x4940e6805d0a6e 0x7ac18a40c7839e 0x1a401c86b30302)) (q (w 0x4c06381f30122 0x2f40e780150172 0x2cc45140b980c2 0x201409281cd0122) (w 0x9400a80b903ee 0x18405e81cf015e 0x5b40598b028173 0x2bc05e80b902f6))))) (q (q (q (q (w 0x186012801500c2 0xe400a834303ed 0xe4295807e815f 0x49404489a080ff) (w 0xd3c11f40b3802a 0x9d402040b98072 0xfba020c0c1018a 0x215402040bd82d2)) (q (w 0x1a405e8003033e 0x73c09280b30122 0x1acc1d440b3804a 0x191452e40c593a2) (w 0x31425c82c507fa 0x6b41b280e11afa 0x22440e484950362 0x540e780890082))) (q (q (w 0x2cc0d98039004a 0x10fc030807f0172 0x9fa062c0af00e6 0x16406240c782ce) (w 0x2dcc35984f0818b 0x38601c80170286 0x3ce54d8b730285 0x22440448a9b0431)) (q (w 0x6cc012801501c2 0x18403f80b90166 0x382044c0c5015e 0x940d988a300fe) (w 0x416a059c0af0112 0x26744d2830d1a06 0xbc1b280df0cc2 0x31c06e81ad0266)))) (q (q (q (w 0x1acc00184f10d3a 0x228c0b380b300e6 0x18401281b30172 0x5449189090072) (w 0x2bc04484090ace 0x140428e40b3839e 0x7b40e580bd092a 0x2244a080b3024a)) (q (w 0x1840e7803900fe 0x1640f9407f815e 0x11a02cc07f002a 0x73c29983491082) (w 0x3672023c059002a 0x1ff454d853303e2 0x5428c80131236 0x16402382c3004a))) (q (q (w 0x1fe0e781dc808f 0x12b439c81e718f5 0x14c400a801717a6 0x22435387aa8113) (w 0xd24012853100fe 0x12c4020407f8a66 0x940e7852f0586 0x1fc04e84a50866)) (q (w 0x11c02c80610a66 0x1fe17e905a80c3 0x14bc161806b0081 0x24400980250a66) (w 0x1640238061039e 0x166349867e808f 0x159a030c09f0acd 0x31b44974035806a))))))))) (q (q (q (q (q (q (q (q (w 0x2262f680e880d7 0x11c05640af8db6 0x11e00a8047015e 0x45401f805d1759) (w 0x1cfc5b080eb062a 0x73c0bb84ed0302 0x153452886db004a 0xfe02380150332)) (q (w 0x3ffc03480030361 0x2be02381cf02e6 0x1cc40b780f70789 0x1b6c0238025022a) (w 0x2ce00a819914a2 0x1b64b186b700d9 0xf4036805d0181 0x2bc1f383e30022))) (q (q (w 0x1a401f86db039e 0x2cc01c829d0a9a 0x1b6023801514a2 0xc0cc84b90431) (w 0x3c012806502fa 0x2cc0348173007e 0x153436d804714a2 0xf9c036864d002a)) (q (w 0x5f400189eb07d6 0xfc007802500ca 0x1534059806902e6 0x1b600a8a51008e) (w 0xf403683230191 0x27ac1f383e30022 0x73c032817d0006 0x3c01f86db004a)))) (q (q (q (w 0x2cc034804702e6 0x9600a854d14a2 0xf607e83e30355 0xa4c02d8efd0021) (w 0x5cc2a68069007a 0x5436d8a510166 0x50a02dc1cf008e 0xc07f805708a2)) (q (w 0xf9c0d881ab00de 0x9402e8efd0022 0x5cc034803d00b6 0x11c0e7803f0166) (w 0x6642a68a510db6 0x222008c1ef002a 0x101c0088015015a 0x646f34011808e))) (q (q (w 0x5644c888d1116 0x8ac00a8da10085 0x101c44588a3111a 0x18fc3a540158812) (w 0x9476b8136804b 0x3d8429c813100e6 0xe3447d403d9382 0x23cc3d6847d0206)) (q (w 0x237c001803d0e9e 0x417c7b08eab1382 0x100c20380431822 0x2b7400684090ace) (w 0x4ac0e6816d02a2 0x23d201ec09503f2 0xebc26983c308ae 0x157c47d879d0dfe))))) (q (q (q (q (w 0x23cc5d0847d0af2 0x9c27085070e9e 0x149c47488eb11ca 0xf4230803700a2) (w 0x10242b384070022 0x7340b6815115ba 0x5404a81f90256 0x134c2c98910807b)) (q (w 0x13845d08579122e 0x1acc23080030a4e 0x340088f89081e 0x241c48188dd0256) (w 0x5440b6803d1212 0x2540958add039a 0x5620381f9002a 0x50c03984b30359))) (q (q (w 0xf6331866508ea 0x1cc24383590355 0x71a01ec0f3007a 0x336c5c98d6d0646) (w 0x5c07b80f901f6 0x2dc13c8664807f 0x14440d781ad0136 0xfc077803d0a1e)) (q (w 0x94c00b840703f2 0x239201ec12902ce 0x23aa01fc903006e 0xfc2698909006e) (w 0x94c04e84070022 0x14201fc0150252 0x15e27880478d66 0x18c02b803d1af9)))) (q (q (q (w 0x4a4129809d007e 0x7ac0204015802a 0x1a4048800703f2 0x1e00a81b3024a) (w 0x7e4369850d0179 0xf60088096802b 0xfe04b85390c69 0x1d2a020c1210455)) (q (w 0x33445038f47095e 0x1c5c3d085bb0ae6 0x96c43e810d0382 0x131c5ea807b0656) (w 0xf44a5845b0262 0x100401f883511e6 0x241201ec0971376 0x23cc1ff890f0032))) (q (q (w 0x18d401ec03d12ce 0x15e0428b3c807f 0x276a02dc5c504f5 0xacc000406389d2) (w 0x12143104065836e 0x2854287804880d3 0x2672024c0711ada 0x10f4399403d807a)) (q (w 0x1be4f8898480db 0x5c21982270c5d 0x87c10e82d4810b 0x237457e88448113) (w 0x11435c8dd911d6 0x264c57e885e8123 0x1143558a87122a 0x46c01988e4812b)))))) (q (q (q (q (q (w 0x26e35c8d068067 0x2ebc55b852d0285 0x135440e87f7062e 0x23e42bd83c9192a) (w 0x2a8c54f8ec11f12 0x23e2056c119138e 0x2a8c54f88fb1e02 0x6dc52887c9016a)) (q (w 0x2b447440af8232 0x294404a8241015e 0x2dea056c119036e 0x88442c899d0af6) (w 0x1c645978a5f0096 0x29444c8871d0e82 0x4f40ff404b836e 0x1714017802700b6))) (q (q (w 0x23a42b385db0096 0x4640568567011e 0x6dc52884bb012a 0xa9c2a7404b8482) (w 0x12ec04189f3152a 0xf2c2158aa2812b 0x2b654f88f91efe 0x90402580951f12)) (q (w 0x6dc205404b8232 0x3dc40db8b9f0096 0x85c18b8ab68097 0xb42cf85330586) (w 0x3b0204aca2f11c6 0x18d4016847d069a 0x6dc04a8a9f1efe 0x3fd431a4095856e)))) (q (q (q (w 0x4647c480950ace 0x12c12082b70bb6 0x322c5f684b4812b 0xc1c33b85bf0b4a) (w 0xadc04a81cf0022 0x3dc402581b70482 0x46c01780448097 0x12c53b4095820e)) (q (w 0x2be1128d9e8097 0x24ba059c44f17b1 0xb847db40b78d56 0x28bc22d8619098e) (w 0x12c4e381b70816 0x30fc020404b8482 0x2f5455084e11736 0x131c099847b00f6))) (q (q (w 0x6dc5e88a07034e 0x44517404188b6 0x2f6105832c8173 0x2a8a060c04b1f29) (w 0x217a062c0c114f6 0x13e414883850c9e 0x1c5c15887651efe 0x31e47c8955145e)) (q (w 0x31c19b82111075 0x59453b88f91c56 0x2fe427c8f7e8193 0x59475882e50b02) (w 0x13f406840dd8792 0x29643c8897b17ce 0x42c3b2828b091a 0x2074327877d0212))))) (q (q (q (q (w 0x59423e84f9070a 0xb4422888911c6 0x23ec3198c0281a3 0x1fdc42280dd01a2) (w 0x32435688e3005a 0x20c7c4847d09ae 0x18d47b88a771456 0x90406080c5056e)) (q (w 0x31631886ee8183 0x3e5450c86ad1761 0x1c1c02040c99546 0x3267b88a2f0192) (w 0x12bc3b28b690821 0x281c08887171efe 0x1ec1c28a250fbe 0x3245578a910586))) (q (q (w 0x2f5c46984370b8a 0x12c7b88a2f1f12 0xc2025c0c10482 0x12c54f4031814e) (w 0x25541dd806a8097 0xc1c3558a871fb6 0x78c0db86770022 0xc1c05b804b03be)) (q (w 0x1572025c04b0022 0x28ba035c3870dee 0x1acc47540a7841a 0x9042e280a6816f) (w 0x338c24b40a78096 0x1b603682508183 0x2bea064ccd10431 0x91430f807b0f72)))) (q (q (q (w 0x338c2f8847b098e 0x23e2068c4530c02 0x20ea06ec9d90232 0x25540a980cd0192) (w 0x1ea43b78bba819b 0x15cc18a85bb0a6e 0x33451740df92aa 0x174c3d540cd91f2)) (q (w 0x386050859b1066 0x6040a882b10379 0x3844ea83cb01be 0x28bc2768b9b020e) (w 0x374066885f11f2 0x6dc2d789151346 0xa2066c04b0482 0x22ba06eca2f0d5a))) (q (q (w 0x230206fc21d0dca 0xa451740e185c6 0x1522075c11901d3 0xf2437388450d2e) (w 0x2bb411540ef8786 0x37406640f39582 0x33654f804b0482 0x3de025824101d5)) (q (w 0x31c0de8a910b85 0x6040a884d7101e 0x3747ca802900f2 0x33453b8a2f1f12) (w 0x6dc025824101c2 0x672063ca9f01ee 0x11944e1409f813e 0x38451780f780f2))))))) (q (q (q (q (q (q (w 0x33402581b70482 0x26e2025c0b9018e 0x261c37840b98af6 0x23aa063c16502ba) (w 0x2ac40a140cd805a 0x4064228844a81f3 0x112a07dc7ad0ec2 0x19ec114869708aa)) (q (w 0x277476140fd8c2e 0x12e02589c081ff 0xd6a082c7a11679 0x18ec09841158af2) (w 0x1144f787ed024b 0xc9a094c04b0d62 0x1345c98acb05ba 0x4a41958db10257))) (q (q (w 0xc5c75741378096 0x232209fcb931e62 0x5163e480b51532 0x4a4195813f026d) (w 0x4ec2c541298096 0x27bc07a85c5026f 0x7a4046800a8277 0x2e4c7a7812b04e6)) (q (w 0x17fc46689ef009a 0x1f2405a8a568017 0xd8451c81b50ece 0x1a5408986cd06f6) (w 0xa3c0a285668227 0x44c18681c71876 0x39dc3fa804d0436 0x1fb43188b9305da)))) (q (q (q (w 0x2c09d8aeb088a 0xe5c36641138bfe 0xa3c205412b8d2a 0x4174089812b038e) (w 0x2c2ff81b7009a 0x2e4a089c1290096 0x44c02581b7177a 0x1d1404482d28227)) (q (w 0x5161c885ba8253 0x44c05b86b31a31 0x51e13b817e816f 0x14e41e1825f104d) (w 0x1120a4c003068a 0x134c0a4814b8d72 0x381479f8165028e 0x14e40a541479a32))) (q (q (w 0x17241e1825f105a 0x51e0a3806f11d6 0x12f41b887951739 0x273c1588a2713ce) (w 0x32920a4c16509a6 0x2541b88fa50ea2 0xf2c0b282b113ce 0x3cfc0a48abb12de)) (q (w 0x2dc0a38d191c0a 0x23aa0a4c04b0226 0x261403789a505be 0x2dc0a381491212) (w 0x198a05bc04b0226 0x4961768113824a 0x32a2012c0250261 0x2dc7b04125824a))))) (q (q (q (q (w 0x52618b8112828f 0x10c810849f0cd1 0x271c16b81491c22 0x102c2078eab1e46) (w 0x51c02580b7036e 0x5241e38eaa8293 0x15e41c74149816e 0x26ec755902108fa)) (q (w 0x1eb40018103081e 0x5240a3905f1e46 0x2dc60880b70096 0x5261718308828f) (w 0x6fa0a6ccc10fd9 0x14e4096414f9712 0x5e00680171536 0x13b44e3814d0261))) (q (q (w 0x2d840a8825e829b 0x14e4098883702bb 0x52427689cf0796 0x209a0b1c4d3036e) (w 0xf2c29c813102ba 0x53479f816312de 0x6dc27680290292 0x12c0238147138e)) (q (w 0x1ae404d88e4829b 0x12c0db840b1406 0x373a0aec14d008a 0x534022815d0d72) (w 0x5760148f22829b 0x203a0b1c7cf1be9 0x3e540b3c4d7170a 0xc08c86ad14ee)))) (q (q (q (w 0x37d20b4ca2f0482 0x5be479816b9fea 0x5c647488e511ba 0x176c12082b702d2) (w 0x3e5403c816682d3 0x46406e8a77145e 0x6dc0b482410186 0x1e60b4824101d2)) (q (w 0x1e435c85310089 0x176c15c82b702e2 0xa0406286d482cf 0xcc31684a90d0e) (w 0x54c56b83d30b8a 0x213438c87e514be 0x237442281b717c2 0x3b417f881c8067))) (q (q (w 0x15143fb88f50e9e 0x23ec0588423126a 0x11435c81410066 0x100406185670a62) (w 0xae40b38079036e 0xcc41e880c68067 0x91c5e483b107ba 0x297c10e83730496)) (q (w 0x23c14387190ee6 0x381203cc0191842 0x1e46fa40b1967a 0x17aa03cc033007a) (w 0xbc2e283bd147e 0x1f444f3407980f2 0x1e44ae895f12de 0x277c65040798066)))))) (q (q (q (q (q (w 0x30e3488103068a 0x209a062c5391499 0x43406280c78a72 0x30c019801900f2) (w 0x1c840b140798006 0x245c4838b3d0f52 0xcc48480030186 0x43429c881e818b)) (q (w 0x1e60a58079018a 0xcc551811907e5 0x23ea03cc079018b 0x40e47488eb167a) (w 0x176c081893502dd 0x279c38b87a111ca 0x5aa081c8dd11d2 0x10040ff41418bb6))) (q (q (w 0x1714013802f027a 0x4f402d8d18827b 0x40c5178141007e 0x237447288e911d6) (w 0x4f6017816e8207 0x237447288e90bb6 0x58e1fa83b88283 0x3b4159839d11f6)) (q (w 0x6dc0a080450122 0x237447488e311d6 0xcc03c8103020e 0x50409e8a2e8283) (w 0xcc2ed8103020e 0x1e446e88e511d2 0x1fda081c6b300f3 0x346426a85ff18aa)))) (q (q (q (w 0x23ac120813d91ca 0xcc03c81030283 0x40e12a852080f3 0x330429c85e71499) (w 0x43402284ed0262 0x271c01980950236 0x1acc06280790802 0x26943288e3882cf)) (q (w 0x1bac57d41699212 0x5a42698f3f1efa 0x330401e81510bce 0x4c42e085c516c2) (w 0x1d04276820d0292 0x1c740228a5f165e 0x59c0e086b90e32 0x271c01981b7011e))) (q (q (w 0x31403c84010ace 0x31c02241678d66 0x1caa063c11b021a 0x179c14381bd0852) (w 0x2d84660803d02a2 0x52409885c10b8a 0x271c0db84ed041a 0x52c48184010ace)) (q (w 0x3143598167018e 0x502062c0790066 0x31407480c50066 0x314475813d00f2) (w 0x8ac05740338066 0x25d4512881e80f3 0x114557853900f6 0xa32057c11b021a))))) (q (q (q (q (w 0x3161ce8d57040a 0x159c6658d3f00f1 0x13c4550850508f6 0x23a4479807b09c2) (w 0xa40178aaf1736 0x176c0838a2f08b6 0x237447180470066 0x10043238040818f)) (q (w 0x70c6fa40418b6e 0x2abc237807b11e6 0xa447480411546 0xcc2ed80c7145e) (w 0x38a063c8dd008e 0x33442240e391c6 0x15fc0a8814e819b 0xf0c2418963081a))) (q (q (w 0xa3414f833f0a8e 0x238c0628205046e 0x100407180a111ba 0x11c063839d0a7e) (w 0x120c19f413d8066 0x238c2dd85730306 0x2a4447541418142 0x213438b87a10282)) (q (w 0x11cc071813d108a 0x14fc02288dd0066 0x4f606381b701da 0xacc47d81630121) (w 0x4f4474854511d6 0x6dc02280ed073a 0x31c46e88e3008e 0x23d46ae8bb0827b)))) (q (q (q (w 0x14c464684f111d6 0x4f40988aaf1736 0x238c0238033020e 0x3bd43fb413d818e) (w 0x23d444584dd0283 0x16ec2b98b931066 0x16542b641638142 0x6f4071815109d2)) (q (w 0x58c3d487210382 0x1a442418bfc81c7 0x15cc47d82950306 0x1e845c985bb1ba6) (w 0x38c4228f810e2e 0x28409e88dd036e 0xcc063804700ee 0x123c2bf82fe81c7))) (q (q (w 0x20745c281830fee 0x144c2a2849711ea 0x38c47584f50a82 0x28420080770ace) (w 0x31c4718033036e 0x15cc0d040e3827a 0xacc3d7809111f6 0x23a402288dd0b6e)) (q (w 0x29242c788fa8123 0x13d415b884511e6 0x2ab43f2809111d6 0x23a44f3871914be) (w 0x2374471804701c6 0x512048c13d018e 0x1aec38b84db0f42 0x323447589e711ea)))))))) (q (q (q (q (q (q (w 0xa4098853111d2 0x1af409e80910a32 0x238c47688dd018e 0x24602380330bb6) (w 0x2abc3d4807b1225 0x3cc0c085730b76 0x13b45cd81070142 0x38e07b80c79546)) (q (w 0x6dc0708a2f041a 0x3dc2070c0470066 0x100458540418082 0x281c597847b0c3e) (w 0x47c29984cf0e32 0x171431a80411546 0x4644aa82f30b82 0x2440db86ad1ee2))) (q (q (w 0xcc02380e1145e 0x1ae404840419f12 0x2e6c61f842c81c3 0x4c42768539155e) (w 0x6dc4e380e1008a 0x38602080470066 0xad2079c14b0121 0x2ab449c8f5b09b6)) (q (w 0x20dc38c816509c2 0x2e6c01e882f102e 0x25408680af12ea 0x3840488047020e) (w 0x1ec64685390a62 0x10400b8131098e 0xcc079845b036e 0x2e442798eec812b)))) (q (q (q (w 0x261c4c7899509b6 0x10e40658078815f 0x273c27084db187e 0x2cf42ba8213136e) (w 0x11ec02e803d015e 0x15cc5038cc30186 0x1c5c59787a10b76 0x176c04a81c10e32)) (q (w 0x14c428c80e1008e 0x131c03d8c8d0942 0x6dc02080170262 0x25601980f308b6) (w 0x159c5ef837315f5 0x191a01ec03d0802 0x1d0401e40af8802 0x289438c871d14be))) (q (q (w 0x1ec2988095130a 0x244070845b098e 0x11c02080f3015e 0x30c48b403d8066) (w 0x1e842dd8b3d0ae6 0x242440f8a430e2e 0x131c03d803d120e 0x3cc22d85310a72)) (q (w 0x11c048804101c2 0x49c03c40338066 0x35e430b403d8242 0x15642c6404181ce) (w 0x1782048c9ef19ca 0x440d4409593de 0xcc070c0390197 0xfe01f899c8067))))) (q (q (q (q (w 0x4ba079c0331ec1 0x46601980f78f5a 0x20a461d88550045 0xe54467854f00e2) (w 0x824133828d018a 0x1d7c3fb83c31382 0x15e43198d7109ba 0xa1c01987ad11f6)) (q (w 0x23ac2b380f3007e 0x23d408c8be511d2 0x219427883408047 0x18f44e08f230bfa) (w 0x3cc01987ad0046 0x3c8a011c033047e 0x100401140718022 0x31650980f88047))) (q (q (w 0x2f9207cc033047d 0xcc0ae411982ba 0x40847308024823f 0x270438b87d10f42) (w 0x6fc03d80c48243 0x27042958d190242 0x46408f88e911c6 0x8c01988eb01e6)) (q (w 0x1c40198f2301f2 0x4bc5f240238066 0x31607c80330f5a 0x3ce2b387530fed) (w 0x18c423d861d1739 0x1ec5f08663098a 0x36c23f82488233 0x1d041d88b9d15f6)))) (q (q (q (w 0xab41e78a5f155a 0x24e40a787190e3a 0xc9408c8a251d6e 0x23a447d857901e6) (w 0x3144e0812f0846 0xa1c07c88f111da 0x1eb401f84010ace 0x3160118033036e)) (q (w 0x238c4e080770225 0x314019802301f2 0xcc60880331e46 0x198c304837c8047) (w 0x1c401140778cca 0xcc20740238066 0x8e019805f0046 0x10dc00680130109))) (q (q (w 0x30c1848310801b 0x24c088818a8027 0x280422d84c700e6 0x292436c883f0786) (w 0x1e8c37f8a590fca 0x2cf470f87a90f42 0x21dc43a88851136 0x100c01f802310d2)) (q (w 0x4c404a801319a2 0x1ae43598045015e 0x4e011823f023a 0xce422815b1ae1) (w 0x4e01180130c55 0x1ca2038c0231b95 0x100c7c140858046 0x6403840938046)))))) (q (q (w 0x4c011840310d2 0x8c31b80230c56 0x1c6732883e8027 0x2be31985891a2d) (w 0x17f2061c0230239 0x1592062c8651b92 0xd1406dc4190262 0x4c4e3841b083e)) (q (w 0x1fa2079c6b30186 0x1c443f80af140a 0x100c0118869110a 0x24c01f80f30026) (w 0x8c0294013810a 0x60a009c4030026 0x123c060848f0142 0x7f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,995415378846400626),(2,1753174),(3,1008924524702572689),(5,76473745654668519332249714),(6,1925315),(8,1761313),(9,1008912431885770784),(10,66498705320962372656046219),(11,136903627661470),(12,16173719607),(13,1932112966128984096),(14,8701401337294232373236341236031513),(16,1022662088029581465168818470943),(17,12953534495),(18,76473745627640875797987442),(19,1058472920454586482),(20,120410952581174),(21,1080982120619196528),(22,15100780598),(23,1058472920454709362),(24,8855369496720516964464),(25,5111761502066994175354660461133871),(26,132505043869742),(27,87415134281760),(28,442401),(29,15200626059232449781792),(30,69823399115048315708956810),(31,4766938253166450354893571285565596),(32,68311946634054414225162354),(33,15435522103),(34,14362820694),(35,115),(36,616566985868020713807557140625),(37,136352328269855),(38,136905372786861),(39,136904701403248),(40,942134),(42,118211392626734),(43,37782510941170765541081120),(44,1121513419297931378),(45,76473450479741743960539250),(47,1884385),(48,113809185431598),(49,1121520566727778418),(50,58033051464419825246535711),(51,9887873682463994781706),(52,616568194941472844316923150450),(53,3925101312742167678799194081404364583195639833),(54,252556089988697558548417167366),(55,8265123232001669980187),(58,3624255518),(59,9187564045424397926576),(60,69823399115048315239088262),(62,309517350985362219609727647761),(63,37783101309038718284652591),(65,136354274689230),(67,14942074387581001416719),(68,166029410197518),(70,1085495068377809090),(72,9187564045425673199823),(74,1121528813870309583),(75,15705227370),(76,195614173281016867888986054670),(77,79171347472463),(79,69823546711526053099462801),(80,14698537099),(83,9150643533478849101855),(84,1040449725315539103),(85,15101165762),(86,623996741465653851740063580192),(88,106394327545140724812750880),(89,1053963823470993606),(90,1135012671697158205),(91,4685791281475193810644015610331167),(92,29319808766378283138105373),(94,139103321694353),(95,9298244509318241706126),(97,136352395378743),(98,9335174021861546033266),(99,41210753668043321357989306733496107039),(100,8523382168583600095385),(101,450593),(102,6442893340),(104,4888632705347529655972022144327722),(106,69823841890960828628459634),(108,52174511276858908223245567086349860904),(109,76473745564576185551618162),(110,136354139676786),(111,11142914320168420458531),(112,33),(113,41210753668041810053104799913506766879),(115,14161666199),(116,136354139619382),(117,1117025213437395058),(118,117658348617751),(119,42041723972166515267553268678324084790),(120,123709823377553),(122,1121525515335147634),(123,128658297282746),(125,42041866001037499677332962344336638066),(126,2821381867769768285201828584872763006733336690),(127,10588940040805330313248),(128,123159665287320),(129,1040430481513177223),(130,1855551772463685664),(135,117657944973335),(138,4198810400709563766922617561538582),(139,14508844018487257410486286),(142,16643448862),(145,1753143),(146,53174170748146075442517215988832231456),(148,1072086299564922611997035716622),(149,1121523862712033394),(152,136903627735234),(153,136354475909272),(154,8670960626971927199878),(155,72846451641951823022424178),(156,1139547611097047154),(157,1121528814138876018),(159,1121528813870399633),(160,1040445322436198416),(161,116561924391106),(163,554663031657942712200563261471),(164,76473745555580531034538098),(166,4685791277847899815895538187108383),(174,126458534969398),(176,1121520015293808797),(192,990912328974418034),(195,7933054828628852359307),(198,9335174030106943537182),(199,41875550224943700084874300167228350496),(202,58034269075629479643316253),(206,8523382166934332653710),(211,932353986195079307),(220,8671014676762310541426),(233,1139534415615557826),(240,53497365846896096621805582),(254,14362820723),(255,4685796232327918636607165634232434),(256,1032479775902164654429017956383),(265,27506087995559712257204246),(268,118211191783577),(274,873790146729820294),(277,124804368777350),(279,14905419600110310195234),(280,873791246241448070),(282,873797843311214726),(285,864778000343957537),(287,15436562487),(288,2031731),(295,76473561110659443088392348),(296,10847144912192706764806),(301,8523418197380618772594),(305,1621361843598065703),(308,61146921975065661993044060364001869858),(309,1002817873374779577945752330262),(316,73753072219680453824766066),(328,1013428126678753425),(331,544758604206501027729477148817),(332,1017933926738837618),(336,1053937981860438154),(337,1058470171138973835),(340,195614173428586314130256011281),(343,9187564032779477336240),(347,1058472921126355058),(349,15089589791725851959306),(350,1139532216458084546),(353,123709488201922),(355,8671010166568364925042),(356,16711950391),(358,136904298823874),(361,8782530966035846037480816169443342),(363,626472924402985976223178965106),(365,8707921662516351344815),(370,19647258430245742634549270),(373,1085496716705767610),(376,8671010161618616205426),(380,2535581007247792759326507889188896),(384,9335151509363584729282),(386,626472924366164548418442690754),(388,9335174018015201607794),(392,1040453024588947570),(394,995415927595483293),(397,1139547610023477408),(400,747788326361744865268194467854),(404,9335174029561348718773),(405,15705333875),(409,199567870754848),(411,86441553675610017862246425),(412,11289920815357093109778),(413,102816485367922),(414,1121511768084078706),(415,136902889455769),(416,102266662445202),(418,1139547609687883890),(420,123709487775768),(425,4888573282713601545764418247393424),(426,1058456975187476648),(430,19647110820264355939172366),(433,1139532215182966941),(435,98968060395688),(436,7159938197743712403565036066562062),(438,72846451641947976074018930),(442,1058472919313989746),(443,616552779366268206736076750962),(447,1008927826928795800),(450,136352327991353),(455,29319845736432572427624479),(463,76473081472792229632860314),(465,1121516168144322706),(467,4868318102953192130084776423186457),(468,8671010164365583343730),(474,1080944732324888602),(475,986406526230118514),(486,9187564032778806100141),(496,264949393471234821048244518918),(519,15436562490),(524,1139547608681250930),(528,8670956119523740680386),(531,5132066196407619976145230966096066),(535,76473229046746468576673906),(541,23878683284364725808521241),(547,9187564043226314358990),(548,9335038907827223019674),(555,76473450461718548955234418),(556,1121520016971915467),(562,1013430327111704779),(563,8671005662968670707912),(567,1058472921126330575),(568,118211392823431),(571,1139534415615680706),(576,13282196222757367775272),(585,19647258389713345988214801),(587,1013431426891710658),(588,1837523629186318408),(589,1053955576194228362),(590,1053962173263995018),(593,199018786078797),(595,8296297847301297351307029624668192),(597,1139527816330846322),(607,8043744285425212391538),(609,986402131606552718),(612,1044962122311319758),(613,14942272545964605792262),(614,155186539809358292502740654338078587346978),(616,616562451916671906465533198450),(620,8338910223695174844530),(625,14832754830),(627,118211795902578),(628,120410819158130),(629,117112149532786),(630,120410953375858),(632,118211661160562),(635,981902380739747986),(636,1139534413803233425),(637,1139543212648136898),(639,1058470170803470504),(645,124259109585010),(650,76473229078270016700874946),(651,1121520015293784209),(653,1139531116543623282),(657,76473745654661923537625202),(658,14942313110800872046621),(670,9335173996571838972018),(673,76473745587108476802629746),(676,76473450376141908490027165),(678,1008911880251637793),(679,98967590600758),(682,1121528814138876129),(686,123323420671525002857275424),(689,1072086299564918101250582765585),(691,1425454),(699,9335106470618532126927),(707,11843296142911737389103),(713,76473745654662473562210418),(718,1139547610023698546),(719,1139534415212855456),(721,1013430325701976209),(723,864778000075456545),(725,9335133493865563725938),(726,132506923385005),(728,1017933926604423282),(729,1080947480969355321),(732,1139547606868705363),(734,15033172055),(737,1013393482733314071),(738,129208120270962),(741,11807033183448947097632),(744,12987516702933639413792),(746,8523382164185217736858),(747,43221496380180544797007894),(748,75264672184530761503932530),(765,279794096136885655473190256654),(766,1139547610090717298),(774,5132066194593862289307869608345714),(776,460559638407429735794497421344),(780,8892389116447922077810),(788,8670987641972487217325),(789,12952453150),(790,1121530463406276722),(794,16644915306),(801,309519165923766780676683456544),(803,8671010164368804790386),(804,8634058098081557733406),(809,1135039063399170220),(811,9335174015814769016946),(814,8671010155020405497970),(816,1139547609016713330),(819,76473745609623726764548210),(820,309519467786282299260091490318),(821,4612122900030191558685),(825,134705409843314),(827,105563720744993),(831,134154512908402),(832,76473745632143375913828466),(834,1753203),(838,1040455772629491847),(839,282280554095039643588122443794),(840,139104933027954),(841,136905641074802),(845,15436316700),(867,8855419042361449373723),(877,1008911880251703329),(878,9335156003616356540603),(879,9335151504415446753448),(882,11142342363015744405542),(887,1062978720179241074),(893,3481969),(897,3318029),(899,1040449725315539089),(904,3416349),(905,1032495794575179479080858001434),(907,3383583),(915,1945623765011095584),(919,3186983),(920,7158178972145177116786),(922,3350823),(925,19647073926784454924361742),(928,3481903),(933,1139547610761887858),(934,3383607),(935,1053944571010342955),(939,1139543211507310793),(944,1139534964968824946),(951,3547457),(956,1035908187906162790),(957,1058473471284658290),(960,7708172341677700124820318760296474),(961,3383631),(962,1121520566459342962),(967,2398324453952106733582),(969,8634062628076712550547),(978,3514721),(982,15705358563),(983,29319845736439718850330655),(984,10551830369978246414353),(989,70730241089747271422132338),(994,26296350451642499535708185),(997,86441110935733452277014553),(1000,1292601819042373664),(1001,2398346971400487747601),(1005,1080977173152276544),(1008,11585118278274758623261),(1010,3416445),(1014,136905372827879),(1015,777500097263769101223275757627),(1016,12322780866295170981919),(1017,9003029041347177382002),(1018,9298280541963685781725),(1020,6862837375893064073265),(1027,15436218384),(1030,34155069282443883503108113),(1033,986399381619105906),(1037,34155069282441135797829663),(1049,990912325082046578),(1062,10551803340134145040398),(1064,279803768724115270662749421593),(1072,1121520564580032626),(1073,68312389324379838768627766),(1074,1139547610090455154),(1088,1040418382992457758),(1089,1099002568590942322),(1093,80273610948662),(1101,9298167939323516395550),(1102,23879015370789649801011222),(1104,264946977058585738679398121486),(1110,1139547610761625714),(1112,1139534962686836850),(1119,96718234826095207838384153),(1126,1139547610493157490),(1131,1044962121035858055),(1132,1121511768487010418),(1139,1597518),(1147,1139535512979595432),(1167,127008023109647),(1172,1139534963089514610),(1178,1139547610694869106),(1185,132505983795249),(1192,96718677764131256539545629),(1197,9187537018878160076914),(1202,990912327095312498),(1206,9187537021625127215218),(1210,981868287690530839),(1212,136905372278929),(1216,139102986346675),(1237,614091105937023891002551746674),(1240,1017931725836279922),(1245,15705358442),(1248,2031846),(1249,990912328974811250),(1251,13087752306),(1261,1121520566325100658),(1263,1139547609687761010),(1264,1139547605325471858),(1268,113813010899089),(1271,136905372786883),(1275,3383599),(1276,2892063),(1277,13893189647),(1279,711647913545834526),(1281,1121528813869981841),(1283,127008023109834),(1285,34156139382775536758947882),(1289,129206509478030),(1291,118211392708743),(1294,11806425149669892284448),(1296,1121524407836917814),(1303,2031830),(1304,986406525491798130),(1312,14508844018487257410519054),(1313,10551974489564368805902),(1315,139104596893867),(1319,19647258394216945615552526),(1324,3383643),(1325,1531950),(1327,3416379),(1329,76473450488742895968469198),(1334,19647110820272602746191886),(1338,1288114707726852110),(1339,16644685902),(1341,136353267196001),(1342,14362869824),(1343,14362591262),(1345,16913186940),(1353,16644292638),(1356,3579082717203525926944),(1359,16644571200),(1361,16644833376),(1367,127008023109774),(1373,9298140911124588765262),(1374,1121523308324896817),(1375,19647110820264355939139598),(1379,14508844000472858901004302),(1380,8855364983772758269967),(1385,3383659),(1392,267427390867211971266286649376),(1394,13024518314303406080032),(1396,4543735157975533664551676160458777),(1407,19647258394225192691040270),(1417,129207314800782),(1422,1080987066475610142),(1430,1884247),(1431,3416427),(1435,132506654941360),(1438,1585335794821455904),(1454,75264635291046463315312792),(1456,120410617782426),(1458,13356510121307851415599),(1462,1035948325181448397),(1466,648548036309671951),(1470,1135020364117450849),(1471,23879015370781403396653070),(1477,15100788766),(1478,11806479192865420607517),(1480,13356005721448725102666),(1481,136905372786864),(1483,10551803340134145040406),(1485,1040449725517127830),(1492,11879440430),(1496,79172421296182),(1500,76171514199766512648683714),(1503,563003284097794077),(1506,37782510941170765541015584),(1511,13893189767),(1512,8634116677871190270156),(1514,1040455773166624942),(1515,16644694215),(1516,1053962173465329862),(1518,563003284097728541),(1520,927828388281180175),(1522,981886976972283931),(1525,129206509101195),(1528,1058466323049701515),(1531,626470506182420867191395434640),(1532,136349642924089),(1534,9335151511563212128460),(1538,309517351944682983435171766286),(1539,15680295474736128606282),(1540,1630427866926506058),(1542,616566985867709920896671514656),(1544,15436873824),(1550,1085496717980688557),(1552,10551893420373096783894),(1558,1139544860908806301),(1559,9298240006267967611082),(1567,118211594018951),(1577,9298194926832661831741),(1592,1135039612953886923),(1595,127008761258150),(1596,71032730763038616022532234),(1605,1135039612953878729),(1609,1139544862318362829),(1612,1085496717980852429),(1615,1121523315976560841),(1620,11806479192865622065184),(1625,113259362263094),(1627,616566985867709920896671506464),(1631,711652314142883979),(1633,129206509478086),(1634,1139539912234213546),(1640,1040451924875927757),(1648,129207784562827),(1655,10551929453568162258958),(1661,1053962174002225353),(1662,103916332540050),(1666,132506721837201),(1667,79171347406902),(1668,716150963417391158),(1674,226505905635360),(1676,131955220553782),(1677,131951059804214),(1680,11806479192865420779552),(1682,117269494144196338226946082),(1686,3579078213603831447581),(1688,122105197422654854925770786),(1691,7637596123391385321518),(1696,119861130453138),(1703,3579082731498653696032),(1710,932325396946477110),(1716,10551947455322220896270),(1718,9187564032778806075537),(1722,19647258443765338347929626),(1733,1040455772025503878),(1748,19647258394225192691089440),(1750,1044962121573064870),(1751,1139531115805270173),(1752,1121528813870399654),(1755,127007486189734),(1758,1008919579114479680),(1762,1080987069697228864),(1765,1080987069696950302),(1767,131956429406262),(1769,1585335794820972573),(1772,14631485530),(1774,15436333086),(1775,927828392241012766),(1776,9298140877040802078813),(1782,927843785403801658),(1785,1080987068757311552),(1791,1139539913509134509),(1834,1058472916629209118),(1840,193528878342176),(1843,8707921672960638042284),(1847,76473561092630749182853276),(1850,13355924648408021327914),(1852,129207314800775),(1858,124806650757288),(1863,990912328102273181),(1875,1884355),(1877,15436726350),(1884,1035926881885814886),(1888,16644276252),(1889,11806425149670160719904),(1893,23878056036510077672480790),(1895,2398328957001978265617),(1902,27808651491857247890653210),(1914,127007485730951),(1920,37783396411922745173442592),(1921,1121530463808970936),(1937,1884374),(1941,23878388113937700028153887),(1943,15503745198),(1944,132506654679185),(1952,1121530463137374361),(1959,1139547611097522381),(1964,32342344752912628957028366),(1968,1884275),(1976,16644784218),(1983,16913465468),(1985,15771877406),(1987,136351924568119),(1988,16644522042),(1994,16644964464),(1995,15436283928),(2011,72846414748459278966317232),(2016,127008023109827),(2021,1058470170803527819),(2024,1053955570086527073),(2038,15237573604870793191453),(2043,76171182131329593450250374),(2047,129206508986507),(2053,1139531116342124698),(2061,1302574),(2062,7084401006901038776476),(2064,16913318012),(2071,13577312604388730609711),(2084,1121528813870399662),(2092,15436611648),(2093,37782879758955350617096239),(2095,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576426 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa82029c2570acd 0xb2c20540718596 0x24e1748566810b 0x159a051c0a30acd) (w 0x27a42b340af8c52 0x3ce1658bf68183 0x399a07cc2cb1b15 0x25b42b341118596)) (q (w 0x46616d85668227 0x159a08fc2cb2091 0xa8c2b341219a0a 0x4be16581a6824f) (w 0x7fa09ec2cb17a9 0xb2c63c41458596 0x53e1a985668297 0x159a054c0a90acd))) (q (q (w 0x280c2b341638d1a 0x59e165864682cb 0x6e20b4c2c70acd 0xb2c797416b8596) (w 0xc6018856682df 0x159a0b8c7070acd 0x32c009409f813e 0x4c011862a8027)) (q (w 0x30c2988a7e8027 0x4e20180230026 0x18aa061c52908ad 0x3714009c0230026) (w 0x9418480028047 0x15cc1e1834482e7 0x5e6009808482eb 0x4d20bdd01b10d1)))) (q (q (q (w 0x4d62478e79185e 0x4c20b0c1fb02c1 0x464331417d938e 0x1d7208cc63b090a) (w 0x1104157401b8036 0xbac58984671752 0x19a403d811482ff 0x8fc053811c8307)) (q (w 0xea40a240a78026 0x5162e28027005e 0x4c20c2c6070991 0x15e465b41899f82) (w 0x406c0b2854c8317 0x6663188268832f 0x48a0cdc4eb13b5 0x1843fd419f82ce))) (q (q (w 0x24ac490811509ba 0x256a08ac9231262 0x50a034c62d00d2 0xbc0cd84d1015e) (w 0x58c0938ff70082 0x171464f81350226 0x271c49a819f0083 0x2be11f86b3014e)) (q (w 0x4c47e814d1211 0x1acc0b48122824f 0x4c6e280b7047e 0x1acc30a8881015e) (w 0x206c4af40b7847e 0x2dc011814d133e 0x18540098881015e 0x48a011c23f0d66))))) (q (q (q (q (w 0x406c01140af828a 0x8fc3598023015e 0x50a011c0a70592 0x3e007819b0296) (w 0x8f422286530221 0xbc426c834109ee 0x4d464f8041001e 0x3e4e385c5126a)) (q (w 0x4da011c0cb0045 0x17144e3802301ea 0x8e11f80a70d66 0x37ca053c441084d) (w 0xca2057caaf00c2 0x2de43280c506b2 0x1e3a088c6b30046 0x207c03d80610ff2))) (q (q (w 0x49c22d8539098e 0x3e24488801311fa 0x4de20786b9000a 0x4dc43480a91bd9) (w 0x1ae400289111212 0x3e240028531081e 0x96c6f640a98d72 0x1eb435c800502f2)) (q (w 0x8c3598f870222 0x4de48480a91222 0x14e40a5c611120d 0x1ae4002813119a2) (w 0xbf4480823f024e 0x1ab448a89171212 0x23f448880a9026e 0x96c09e41278026)))) (q (q (q (w 0x103c0028ded026f 0x242409388690d72 0x2a605489110d66 0x2a435682c91229) (w 0x12c08e40a98196 0x2bc3ed41278026 0x1eb4009892314fa 0x2be09380230222)) (q (w 0x9e20b1c0130299 0x24c03c8dad09e2 0x116c02a84c70146 0x1ae40028149028e) (w 0x271c3488013015e 0x4443d686b32036 0x27fa02ac1270046 0x24e80d887702e2))) (q (q (w 0x18c41c083c315c1 0x1a043248815068a 0x24c43885390006 0x21ac43e8a7f0292) (w 0x406c2e0801300aa 0x1acc01181110f5a 0xed40184003824e 0x21fc0a48aaf0d8e)) (q (w 0x21fc0b181232036 0x4c001892b133e 0x8c08887ad2036 0xe06581270d66) (w 0xc00981b70109 0x21409b81228063 0x4443d686b30026 0xe0118003024e)))))) (q (q (q (q (q (w 0xc400180371b95 0x2692001c0cb0152 0x43408a403180fe 0x62429c8cd11042) (w 0x406c53e886b0fb6 0xc09380a9047e 0x15606580131246 0xcda03fc01114f9)) (q (w 0x20844908b3d13f2 0x246c098853919a2 0x248c11f8a7d0fb6 0x2a400181271262) (w 0x4dc3ed40858026 0x8fc53e808510d6 0x15400989230d66 0xe3a02ac01300fe))) (q (q (w 0x3784503880308f6 0x4c4668817109ba 0x1540018013029a 0x1ae40028017047e) (w 0x1fe054901b024e 0x1411f81711639 0x1fc6ef901b0d72 0x33441d3407fa036)) (q (w 0x14e40988837010b 0x1fc4e7887f029a 0x406c35c8005002e 0x49c0018013047e) (w 0x1bc574401780aa 0x14e4098882d19a2 0x250409380a90026 0x2ba2037c003134a)))) (q (q (q (w 0x4c44168b6102a2 0x1bc0a384ed0a72 0x1480d804310ee 0x5c4a089a50b7a) (w 0xc05486b30026 0x1e3a00bc055024e 0x20f444284c700f6 0x10e29c813708b6)) (q (w 0x49c00186b316fa 0x5c02a82fd047e 0x2632037c6b9000a 0x20d443e8cd1066e) (w 0x252c29c81370262 0x416c3b287171fa2 0x1ae4002806f1952 0x49c05486b305fa))) (q (q (w 0x8fc011801700aa 0x20dc042887e80df 0x1acc29c81370262 0x273c4a78055024e) (w 0xdc43f407f8006 0x1ae4002807f02c6 0x154054823f00de 0xc44ce4037802e)) (q (w 0x8c00b8037133e 0xe02a80030152 0xa00bc53f0339 0xb2409340038196) (w 0x50a001c0030063 0x2cdc2a4403788a6 0x53404a812280ab 0x23f4093800310d2))))) (q (q (q (q (w 0x1be80d89090026 0xd5c1ac80db1301 0x8fa03fc865018a 0xc2416b406f80de) (w 0x1ae40028095010b 0x1bc11f811f0656 0x49c00180231202 0xb32037c0030032)) (q (w 0x1bc11f804f1e9e 0x32c09380030caa 0x10fc0468c9280df 0x28e5b68bb88127) (w 0x23f2054cc710add 0x2be00180130032 0x242404a814d02f5 0x4c35c8019000a))) (q (q (w 0x2bc0018127047e 0xc11f8013032e 0x3540a540c5824e 0xbb443485390262) (w 0x242404a8b93029a 0x1ae400c8005122e 0x2bc32a804f0026 0xc062811f0656)) (q (w 0x8c093823f00de 0x235a001c0310196 0x162465b401980a6 0x8ac1128db08047) (w 0x322c18a88330063 0x6432a804f0142 0xc43340198bfe 0x406c027c0130096)))) (q (q (q (w 0x3c8c271802480a7 0x238c7b0807f0f5a 0x23d469b80530006 0x2cf2037c00311d6) (w 0xa447482010f46 0x219c4758f611e46 0x237403788fb0796 0x406c001801311be)) (q (w 0x10649a804080df 0x222a053c445014d 0x131c22f839f13c2 0x29e47180a1014e) (w 0xfdc25f8f410201 0xd144ef8bfd108a 0x23a43d785730af6 0x23745578045014e))) (q (q (w 0x34dc348800311d6 0x238c02088eb11ea 0xc029806f008e 0x11ec603875a815f) (w 0x211418a85690fde 0x19fc2e0832f0cd6 0x110434984e900c6 0xc68d40c591c6)) (q (w 0x23a4062809e8197 0x184557804500ca 0x2bc47d83cb0196 0x23d446e801311be) (w 0x238c02088f311d6 0xc029806f008e 0xe2020c00300ea 0xe402040618006))))))) (q (q (q (q (q (q (w 0x19602f80418006 0xb401f8685056d 0x238c020806508de 0x85a01fd01b0006) (w 0xc142a284af0182 0x150418d81d30e96 0x23a422c80c080cb 0x23ec03e81950fee)) (q (w 0x14c4022804700ca 0x238c433804b02a6 0x237c020802d108a 0xfc47988dd0026) (w 0xc01c901b0006 0x1060018050807f 0x23a419f80ed0305 0x23ac020817d02fe))) (q (q (w 0x13ec47d88dd11be 0x4c433804b0232 0xb3400188e3007e 0x4c433804b0232) (w 0x406c00188e3007e 0x44c64f806880cb 0xc47180510b8a 0x12c03a406580ca)) (q (w 0x196001801300ca 0x2f942d880290145 0x1fc47d807d02a2 0x12c01a87f71ec2) (w 0x237400988df007e 0xc3d688f311c6 0xd6001807500ca 0x12c0b280410015)))) (q (q (q (w 0xfc009800310ce 0x644224069806a 0x62c65b88e90b12 0x237c01f806911f6) (w 0x10401a806511ba 0x4c00188670096 0x16fc2a2814e8033 0x199400587f518e2)) (q (w 0x59400c88eb005a 0x4c433804b1442 0x194001803f0caa 0x406c02080350bb6) (w 0xd627580588033 0x6600180390031 0xfe03d809d0641 0x1a9c35581370089))) (q (q (w 0x23e402789c10032 0x59c00740598006 0x1a667e832880cb 0xfea037c1790031) (w 0x331420c85a9148e 0x3400980250262 0x7f2006c0590d22 0x178c50540258a62)) (q (w 0x1d617e86e50bbe 0x296413580d70ab5 0x22c26580870e2e 0x1eb429887f280fb) (w 0x13ea043c6910b56 0x27ec57f408b85d6 0x17fc5c982ed18e2 0xc00988de813b))))) (q (q (q (q (w 0x2be278833c813f 0xc0068beb1116 0x36037805908e2 0x23a40068bc511f5) (w 0x23d479182fd0052 0x6400188dd11d6 0x23ea006cf61013e 0x23d447982f9016e)) (q (w 0x237c46e88ed11d6 0x16400c80030026 0x3600687ad1ec2 0x16400c804700c9) (w 0x1a41a04065801a 0x29c052888a80d3 0x1a43308d410142 0x16400c806f026e))) (q (q (w 0x342405340698006 0x34b442240a591ea 0x23ac0e68bb103f2 0x39433040a791ea) (w 0x29c47440b781ce 0x2cbc5b288ac814f 0xfc57f873d0786 0x29405b80a700f6)) (q (w 0x1fc2e0806913c2 0xbf417c88fb00a2 0x23ac47a874f11e6 0x237c46e88ed11c6) (w 0x1bc02c80030026 0x3600c8065001a 0xfe00188e30115 0x23ec0c5809111d1)))) (q (q (q (w 0x3d84175817c80cb 0x16401f80651e46 0xc46e801311be 0x10443188586807f) (w 0x2341bd874b01de 0x1eb406885ff1e06 0x144348807f0b82 0x237400988df00b2)) (q (w 0xc479874f11c6 0x6c06c40518032 0x15c5e2826505de 0x2547b0802911d2) (w 0x15e47d83cb11da 0xf2c02b809d1e45 0xfc3a7805111f6 0x4c46f88dd11d6))) (q (q (w 0x16400680190006 0xfe2ec8f02801b 0x32018c9ef0061 0x94006405180be) (w 0x7c036405780b2 0x13340ab815904c2 0x23cc6ba8aff1b52 0x3c17e83c90e9e)) (q (w 0x222447a802d108a 0xc00988df11ba 0x14429885db0032 0x3e02b8059001a) (w 0x3d3c2df81c5017d 0x155429d8143011a 0x150400788e70bfe 0x16425d800d00a2)))))) (q (q (q (q (q (w 0x36001803900de 0x23ac00680031a31 0x1abc0ae400f8006 0x17c007401991e2) (w 0x12c5c5800e803f 0x56c6ba404b8026 0x5141e488e90e9e 0x28bc17e88450052)) (q (w 0x237c46e802d0482 0x14c02580030026 0xc47a800f003e 0x9600780250097) (w 0x3d427f84890599 0x1462e28113056e 0x33c0c880670325 0x8bc1d687030d1e))) (q (q (w 0xe2c1c3871114be 0xb94142828b0e32 0x43c40e87c5172e 0x222401485a3008a) (w 0x4c46f83c911da 0x2374016884502a6 0x16e2029c0030fee 0x10641098e6f06b2)) (q (w 0x1504055810f03a6 0x65447d869109f2 0x23a423e8531008a 0x9402888f300a6) (w 0xf240a9880d0fee 0xb44728867108a 0xc00988df11ba 0x7c007804b001a)))) (q (q (q (w 0xf2407f884c80a3 0xb44338be1108a 0xc00988df11ba 0xd1405a4053801a) (w 0x2d40e980130786 0x14c02840578026 0xc47a4051801e 0xc659405180a2)) (q (w 0x125c0784053801a 0xcc47440598a82 0x15c2b981d3031e 0x16415b854101e2) (w 0xc00985172036 0x144007804b003e 0xaa2007c053004a 0x23943fb88450e9e))) (q (q (w 0x4c46f88dd005a 0x23d200fc00d0006 0xc4718003001e 0x640a3400f80c2) (w 0x27c00680030026 0x219c791804f0a62 0x53447540198006 0x27c00680030026)) (q (w 0xb410b40258032 0x17fc00180130242 0x1fb425985bf0a8a 0x5e4027800f059a) (w 0x63200cc019004a 0x644334025809a 0x6600180390006 0x1c6834033a036))))) (q (q (q (q (w 0x11f405c8845000f 0x16c80d88f30e9e 0x3ac51788e9015a 0x237c46e88e511d6) (w 0x6400680030026 0x12e00789c10082 0x13602080eb001d 0x20c078801f2035)) (q (w 0x64006804d056e 0xe402589c10082 0xdb4791404b8006 0x1040018029009b) (w 0x148c00a404f801e 0x402c0058c930936 0x4c3488daf0b36 0x104025800f001a))) (q (q (w 0x2a2005c01902da 0x2c47d8cb70ae6 0x5b40278f230bfe 0x12c00780190052) (w 0x237400988df0082 0x62005c0030072 0x23ac00688e5000e 0x4ec79140078006)) (q (w 0x560258041001e 0x1e9420881750b75 0x39d43df87bd0ede 0x47c46685c106f6) (w 0x3c8c2ff818b11f6 0x1c00a88f30e9e 0x3c00588e90066 0x4c46f804b0082)))) (q (q (q (w 0x34472803911ba 0x1332003c00311d6 0x40741bd83451286 0xf244448139119a) (w 0x237400988df108a 0x64020901b0006 0x2e007804b0bfe 0x1ad4005802311f5)) (q (w 0x13c02288f301ee 0x104025800f0052 0xe446e801311be 0xc003884511d6) (w 0x1c4c3b381248017 0x23ec00d87e1065e 0x3409d8f23010a 0xf24020804b001e))) (q (q (w 0x23ac01c801311be 0x237400588e902b6 0x560018007108a 0x11f405c874f2035) (w 0x2c474801511e6 0x644758007108a 0x239446e801311be 0x7a003c003001a)) (q (w 0xa402c901b009a 0x6400380390082 0x2e001800f0096 0x1c02082b700bd) (w 0x15cc76e400f8016 0xcc00f874f01e2 0x56c00788f308fa 0x21141e4800b11d2)))))))) (q (q (q (q (q (q (q (w 0xe4472800702c2 0xc00988df11ba 0x238c0258019001a 0x1e1d280038006) (w 0xa005c3ff0005 0xf94001400d8676 0x4e3988002801f 0xa00ac1770005)) (q (w 0xfac00140198782 0x7e00383388037 0xa011ca5b0005 0xefc0014033880e) (w 0x1061d980028073 0xa022c3e90005 0x2184001404b9026 0x13e4318002809b))) (q (q (w 0xa028cbf10005 0x24a4001405391b2 0x1664b2800280af 0xa02dce8f0005) (w 0x1e4c00140619f96 0x19e1bb800280cb 0xa000c0070001 0x23dc00140078dba)) (q (w 0x1b66ff800280d3 0xa037cc1d0005 0x26c4001407f8dbe 0x22e61680028107) (w 0xa048c6670005 0xf6c20940038056 0x237c016884511f6 0x27605e85a68057)))) (q (q (q (w 0x27e11d85170b4d 0x1454180011bb1 0x87c06f888e8003 0x29e1f082d4814b) (w 0x2a61c483d50821 0x129a007c00f0651 0x157417782f500d6 0x2d63b287a1015b)) (q (w 0xaec128828905a9 0x29a05bc10b0e6a 0xbd4692872f04a2 0x29c1c38d20814f) (w 0x2dc2ae87a90ede 0x3084069810b05ea 0x23c05a8717037e 0x412053c0b513ee))) (q (q (w 0x2de23e87f10f06 0x17342e7902f1359 0x2f600a85d48173 0x2fe2c483db0c85) (w 0x3c8a060c11f0045 0x316023893502e6 0x171401780830259 0x31402389c10197)) (q (w 0x33c01389c0819f 0x3145178047018a 0x32e01380ca818b 0x2f8204ec09d0ced) (w 0x1417e8abf0d72 0x1c5c05a40cf81da 0x273c47a8cef157e 0x25a441b89ad115e))))) (q (q (q (q (w 0x140678ac9133e 0x66437740cf81da 0xa0415583510df6 0x45c527871d043a) (w 0x11c0478c211d96 0x34601182fd0bb6 0x34e413838111c9 0x33c06980d10b65)) (q (w 0x395406280231b8a 0x1b6c02380cb01da 0x32c2e286bd088e 0x11c0658a2f008e) (w 0x256c3028420819f 0x18c068c18502d6 0x11c15b85c50046 0x11c06580cf145e))) (q (q (w 0x86010855c8197 0xbf475590211822 0x28743b687a50eca 0x1bec05280b91b96) (w 0x28743b2876b13ee 0x8c06580c520b2 0x29602380030db6 0x2e60238dbd0005)) (q (w 0xbf47958d191821 0x34c01180470006 0x20541c08866819f 0x29405c80cf01ab) (w 0x23ea052c6db0196 0x23b4475881d015a 0x3e5c4d380b4815b 0x2b435b90211822)))) (q (q (q (w 0x1d043b287a10112 0x2afc610871d0e2e 0xbb403b4089811e 0x1d943d4802080ef) (w 0x23b403b84150252 0x3e5c295810d1112 0x2244e090211822 0x3e0c7558023011e)) (q (w 0x417c09487268043 0xe04476802900ee 0x23c8108c111f2e 0x3545fc80470046) (w 0x845fc80d30a56 0x32c82c86db014a 0x860658f23018a 0x23ec0168b8d1089))) (q (q (w 0x21147f68764814b 0x32c02f8020815b 0x17e26980028043 0x11c54f80850fb5) (w 0x248205cc92314fa 0x1fd46388b3d1386 0x2a7c53e87db0bfe 0x248c02380b91262)) (q (w 0x1f2c38b87a10042 0x208448e88df10d6 0x2e682c86db0046 0x134c416878f11d5) (w 0x11c042800305fa 0x150a062c023011e 0x18345ae80cb80fe 0x346455140cf8d22)))))) (q (q (q (q (q (w 0xc01180c51036 0x11c18440d5808e 0x35c00e895c81af 0x29dc06988bf0eda) (w 0x225c4af882711ca 0x8c00180d512c2 0xaf4531401d808e 0x1e3c1768663166e)) (q (w 0xa406e84ed1076 0x11c0428a77011e 0x12ac22b40d58046 0x3dc47ac8ec10036) (w 0x18d453b808f01aa 0x8c00e80851546 0x15cc03f401d808e 0x1e84798813f0b76))) (q (q (w 0x70404d87171a32 0x1a445f088e511d6 0x140768a2f0d72 0x8c0108047003a) (w 0x373a00ec0b90db6 0x8c02380031036 0x266047809880ff 0xa4094872711d1)) (q (w 0x26447688fb11d6 0x23c0238b9305da 0x1c5c521409b8046 0x26cc41d88b5016a) (w 0x35604786ad0132 0x29c4748ae51679 0x2224476881d0052 0x2a8c31a8f7f01aa)))) (q (q (q (w 0x11c03f809b070a 0x32fa03fc5db0046 0x1961db87bb00ca 0x1e940de81510162) (w 0x22fc3b2876d0e2e 0x1b6c02380230006 0x844b7895f0172 0x26e4728827021a)) (q (w 0x1e942768abb0b75 0x1054742876d00a6 0x47c1768323063a 0x3b3c3ff809b1726) (w 0x239453b80d3021a 0x8c03f895f104e 0x11c05c86db0042 0xa0c0354053803a))) (q (q (w 0x2afc08b87a10716 0x23ac0e080a70e2e 0x23b45f088e5103a 0x2a0c04b86b91112) (w 0x74029800501da 0x1b6c01180210bb6 0x314755401d8172 0x14e00e80b91382)) (q (w 0x1ae1c0810d0111 0x1c5c2f280b51d95 0x353a03fcc21113a 0x1134293808989c2) (w 0x11f403f8107016e 0xa4478905f0af2 0x3e5c035888911da 0x8c4dd90211822))))) (q (q (q (q (w 0x840298eab008e 0x3c8c00e80b90db6 0x2146e5401d803a 0x11c02f4053808e) (w 0x545ee883e80bf 0x2cf443a406580ca 0x10543b687a500ca 0x221402f8b9305da)) (q (w 0x2a4c35b887b00a6 0x21c436d8021008e 0x2e4433838110ee 0x7453f801d102a) (w 0x14e2988a9e803b 0x30c4e0405f803a 0x206c1e18003010a 0x19602380230876))) (q (q (w 0x23e42e580a91a61 0x11a429887650a4a 0x35a45bf88a10e2e 0x23a4422847d02aa) (w 0x23b44798029005a 0x11c04780651112 0x14c453b40658046 0x8402f806500d7)) (q (w 0x3b0202fc01d0692 0x3dfc40783db0522 0x201c1488c5280cb 0xc17680651726) (w 0x1adc04c843b1d9e 0x170c1c086ad1036 0x2112032c0470046 0xa401688e9180a)))) (q (q (q (w 0x23c03288f311f6 0x14c03580470046 0x74010834900be 0x23d41e18ec28043) (w 0x2ac2d08f4f068a 0x2af2029c0470046 0x14c541802b12a2 0x70442287170eca)) (q (w 0x28bc35c8be1005a 0x140768b2d14fa 0x38400e80230042 0x76019801d1716) (w 0x1a442ce8c930599 0x330c1d14021808e 0x11c21784f10a3e 0x1984020865680a7))) (q (q (w 0x2702029c04700a6 0x14c023802302ce 0x40c07c4053803a 0x1b428a845318ee) (w 0x8c2e288b10a16 0x117c32e405f808e 0x3384036801306ce 0x11c2e2805f00ae)) (q (w 0x15c0298f2280af 0x24420c4053803a 0x1e202bc0470262 0x4bc26380591462) (w 0x1e942dd857317b2 0x2a7c50e8aa30eda 0x116c01180030266 0x17e023801d070a))))))) (q (q (q (q (q (q (w 0x70438b803b153d 0x19cc2938a93020e 0x281c03d84af0dc6 0x17c55782c308ee) (w 0x4f422d8057070a 0xc0298023003a 0x22c34d403b808e 0x93a02bc5730af6)) (q (w 0x2a641e1834506c6 0xbf4608905f00ae 0x220c043853520b2 0x1d8400180230d22) (w 0x11c029803b0f5a 0x47201dc03b1382 0x4cc5e88029018e 0x254011813d00a6))) (q (q (w 0x15e00e803b008e 0x127407980bb1f6d 0x15c2bb859f08ca 0x116c503812f098e) (w 0xec00e80530046 0xc2428f80b280af 0x17e02385930bfa 0xa6407e8c3f0025)) (q (w 0x17c07d80a109da 0xec02b87ad0106 0xee029801d008e 0x36dc080837f0609) (w 0x7406783a104da 0x23d202bc047001e 0x1ae453e8a7f0bf6 0x12bc1e184c500f6)))) (q (q (q (w 0x150416683010832 0x3b4002869100ae 0x14c01180470076 0x3c8c01d8a2f003a) (w 0x19c00c40578076 0xe840348ef5001a 0x3b3c35c87f712f2 0x28409c807114fa)) (q (w 0x74011811f000a 0x11c3488f0306f6 0xd1402086608033 0x1d5c2a5808d0a0e) (w 0x842ff80250032 0x11c01d80ed00a6 0xec517801d00ae 0x1b6a00cc03b1e46))) (q (q (w 0x70200cc019013a 0x2484498810d0fa2 0x21ac41088df1246 0x961b48b3c8043) (w 0x20b441788171056 0x14c401180430f1e 0x1ec023813119a2 0x9447d403b955e)) (q (w 0x222447688e911d6 0x334429880230076 0xee557807b0262 0x219c44d885110ed) (w 0x8417e803b102a 0x2abc0018cd100f6 0x7401185310262 0x4d2010c019008e))))) (q (q (q (q (w 0x15cc199403b8b8a 0x8ac2e088331722 0x2f423d8ef5009e 0x2f7426e88450fee) (w 0x23ac47988fb05fa 0xec050812311ea 0x8453e8023008e 0x502021c01d0032)) (q (w 0x222c42283db0fa6 0x8c35c802d11f6 0x125c02c8a7d14fe 0x6405080430a82) (w 0x7401080ed000a 0x640108001008e 0x211463880bc8043 0x1ae454188eb177e))) (q (q (w 0x25401f837b000a 0x11c30c8c8b0bfe 0x1645e78030807f 0x322c2ff849718e2) (w 0xfc05080470c32 0x8400c809514fa 0x8404a8001003a 0x3fda010c019003a)) (q (w 0x11c247804b1cf2 0xc600e80190142 0x4c422e8a310985 0x28402382990026) (w 0xc43d68f23007f 0xd52018c021003a 0x12c73c82350462 0x11c050848f0b5a)))) (q (q (q (w 0x18c01f80a28087 0x11c01880430f5a 0xc60108019003a 0x4c201fc02120b1) (w 0x1e3c021c07b1426 0xbf4012404b9f2e 0x941ed80cc804b 0x22244768043149e)) (q (w 0xbf4810905f0096 0x14c447540538046 0xb4c02bc7a9167a 0x43444488ed0086) (w 0x14c4ba90211f2e 0xbf400e80310032 0x8401f80470006 0x7a029cf830046))) (q (q (w 0x98c2408379045a 0x57c3a487b308d6 0x1bec0de826b205e 0x1d943b587170e9a) (w 0x1adc1c088bf114e 0x18cc0118047021a 0xf5c2ab8642803f 0x17742fc822f1722)) (q (w 0x9ac03a902f0506 0x27dc56986fb037a 0x18cc3b2876b0e2e 0x9403e8d1480b3) (w 0xf64475822f0af2 0x104c015838b070e 0x8c17e8059082a 0x1e02012c8ed1112)))))) (q (q (q (q (q (w 0x6ec1eb84df0b06 0xf843c584990102 0x17e415d84a314da 0xa242fb85dd0bbe) (w 0x1f9437d8075205e 0x1dac4fb8a5915a6 0xbf420a87650ece 0x166084810b0c66)) (q (w 0x1f1c30d85dd205d 0x1d439e89f7165e 0x1641c5838707c2 0x23c4012810b0212) (w 0x18cc00f888911da 0x26ec8108f9720be 0x3774011801d0976 0xfc791800300a6))) (q (q (w 0x8435e8019008e 0x35b475c401f8062 0x1e146b6854e804b 0x3a12029c047009a) (w 0x20c0578035079a 0x12c3bc801305da 0x25e450b86b71ffe 0x4341c08ecf100e)) (q (w 0xd602380231f2e 0x1eb402687850049 0x3b3c4038979006a 0x8c35b810d0702) (w 0x15a012c0471f2e 0x8c02180770252 0x23b482f90210a56 0xfc00c8031004a)))) (q (q (q (w 0xd600e8021003e 0x1742021c97900a5 0x1ec438b87650056 0xb42e8402b85f6) (w 0xf82025c155108a 0xd7452083510716 0x42c084804b0926 0x158c17d87a90056)) (q (w 0x23cc021880716ea 0x222447680350f5a 0x40847cb905f004a 0x7c01880190046) (w 0x377400e8021007e 0x7e0108f230042 0x142c01b4021953e 0x11c011801301f2))) (q (q (w 0x341388366804b 0x117c26c877b06ea 0x4f2004c0250012 0x8c0238a2f01c6) (w 0xbf42eb8aae801b 0x8400f83850006 0xe00e8023008e 0x12bc03d81e10cc5)) (q (w 0xc5038bd1098e 0x59c5eb8021070a 0x340238a2f0046 0x2b2001c01d003e) (w 0x15442e180a5005a 0x2e6c67d84e109ce 0x347b88003020e 0x8c5178f7f02ce))))) (q (q (q (q (w 0x8400f83850032 0x7c549801d008e 0x28ba001c01f1382 0xc00886db013e) (w 0x14e4001c00b0066 0xdb401d80d0801b 0x8c49a8063001a 0x4a008c0470b8a)) (q (w 0x13b414c802700a2 0x4e51780470b8a 0x3479140118022 0x270200ec0110033) (w 0x1fda008c01d0022 0x34000401d8ac6 0x11c0088935003f 0x9629c8f228043))) (q (q (w 0x2afa010c0210031 0x2272015cac706de 0x59c53d402d88f6 0x8c5178aa31f2a) (w 0x844e08021008e 0x64023813a8063 0xb403040198062 0x41c07c89ab089a)) (q (w 0x29dc01780270106 0x640188023145e 0x22013c0470b8a 0x9c09e8c9919c2) (w 0x11c01185c500de 0x644e080310022 0x151400140099f06 0x4e01080128023)))) (q (q (q (w 0x4e00980211381 0x8400982b71381 0x260708009008e 0xcfc7a085970195) (w 0xc023800f0d22 0x1a44049833e8027 0x17fc00cc003008e 0x5e03d80168043)) (q (w 0x41c08d83b70009 0x360068122800b 0x302200bc0170005 0x4a423d804f0f7e) (w 0x28400b80bd1dea 0x211426e8d190fee 0xbf447d8633017e 0x23cc47688f50026))) (q (q (w 0x3032009c0470046 0x3a1200bc58907b6 0x2e4c10180490646 0x11c2ff812b0182) (w 0x31c402d40278006 0x158c3d485bb0ae6 0x5c42280270fee 0x4c2ff802111f6)) (q (w 0x8c46f88ed1112 0x3447580291e46 0xcfa006c009008e 0x277c02288ad0966) (w 0x3c3488f410a7a 0x2400f80470006 0x629c8000801f 0x2009c73b0055))))))))) (q (q (q (q (q (w 0xc00785ff0032 0x6001800d004a 0x4001853914fd 0x4a006ca9f0003) (w 0x206c17e8a77123e 0x40068a2f1f2a 0x13c45cd400f8046 0x2abc02e8d5d007a)) (q (w 0x4e0018047140e 0x346426e87f7145e 0x400788eb11ea 0x1042248456801f) (w 0x115a00bc0470072 0x5c28d867f000e 0x4517804709da 0xc8c0794007801e))) (q (q (w 0x14b422b8fb700d2 0xc011813d0432 0x15200bc0470622 0xbb442f801b0a5a) (w 0x29dc04780991eb2 0x2a8c31a8f710d5a 0x240018023002e 0x1c006800f0002)) (q (w 0x115a006c001145e 0x3d64422801b0a5a 0x8c00b8be111ca 0x2447980470006) (w 0x23ac0038a2f11d2 0x1e0078001001a 0x602002ca750009 0x3638b87a11cc2)))) (q (q (q (w 0x3400a8dd31d81 0x367bf87170f42 0x23c00680051841 0x1c0118aa314ee) (w 0xc06480470002 0x11c0748001145e 0x54414b40058002 0x2284176885f101e)) (q (w 0x23c04c8f5909aa 0x15e435680030046 0x11ec0448b9a801b 0x14b40c384c1007a) (w 0x15e40068a7708b6 0x2a8c31a8f711efe 0x40018311153e 0x240038005008e))) (q (q (w 0x862006c001145e 0x54410181b100e6 0x239426a88a10fee 0x15e4001802317c2) (w 0x4c00e87a8801f 0x11c188800f167a 0x8c47488ed1112 0xf0c1ed8845145e)) (q (w 0x23ec47485791e02 0x237c47588f311f2 0x240038005001a 0x2a4c00089c10002) (w 0xa000c0e10002 0x4451780010a66 0x600580330002 0x8c0008ea702de))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h59 h91 h95 h108
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2576426 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3907,(R u1 Z8 1),(R u1 Z8 1)⟩,Z812,(R u127 (R u95 Z1588 95) 127),Z2679⟩,⟨⟨Z308,Z3978,Z308,Z308⟩,Z1023,Z1874,(R Z2962 u123 123)⟩,⟨⟨Z504,Z4052,Z504,Z504⟩,Z1196,(R u34 Z2134 34),Z3341⟩,⟨⟨Z664,Z4122,Z664,Z664⟩,Z1400,Z2339,Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3925,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z838 1) 18),(R u95 Z1640 95),Z2732⟩,⟨⟨Z341,Z3999,Z341,Z341⟩,Z1072,Z1905,Z3015⟩,⟨⟨Z542,Z4069,Z542,Z542⟩,Z1226,(R u108 Z2200 108),Z3467⟩,⟨⟨Z706,Z4138,Z706,Z706⟩,(R Z1441 u91 91),Z2369,Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3942,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z914 82),(R u98 Z1736 98),Z2788⟩,⟨⟨(R Z401 u104 104),Z4019,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1115 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u59 Z3075 59)⟩,⟨⟨Z599,Z4086,Z599,Z599⟩,(R Z1282 u91 91),(R u108 Z2266 108),Z3540⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4156,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R Z1498 u125 125),Z2488,Z3813⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3960,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z972 18),Z1792,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R u65 Z441 65),(R Z4036 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1163 95),Z2064,Z3223⟩,⟨⟨Z632,Z4106,Z632,Z632⟩,(R u82 Z1328 82),Z2307,Z3602⟩,⟨Z786,Z1530,(R u59 Z2608 59),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,(R u127 (R u95 Z1599 95) 127),Z2690⟩,⟨⟨Z315,(R Z3983 u91 91),Z315,Z315⟩,Z1039,Z1886,Z2966⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,Z1202,(R u98 Z2148 98),Z3434⟩,⟨⟨Z669,Z4126,Z669,Z669⟩,Z1407,Z2345,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119)⟩,⟨⟨Z346,Z4006,Z346,Z346⟩,(R u18 Z1077 18),(R u40 (R u34 Z1917 34) 40),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z551,Z4074,Z551,Z551⟩,Z1230,(R u108 Z2250 108),Z3493⟩,⟨⟨Z717,Z4142,Z717,Z717⟩,Z1455,Z2375,Z3764⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3946,(R u1 Z206 1),(R u1 Z206 1)⟩,Z924,(R u98 Z1742 98),Z2795⟩,⟨⟨(R Z405 u104 104),Z4023,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1126,(R (R Z2010 u111 111) u119 119),(R u108 Z3113 108)⟩,⟨⟨(R u108 Z606 108),Z4093,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1288,(R u108 Z2270 108),Z3560⟩,⟨⟨(R u95 Z764 95),Z4161,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1503,Z2539,Z3829⟩⟩,⟨⟨⟨Z275,Z3965,Z275,Z275⟩,(R u18 Z985 18),(R u40 (R u34 Z1800 34) 40),Z2912⟩,⟨⟨(R u65 Z449 65),(R Z4040 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1172 95),Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z646,Z4110,Z646,Z646⟩,(R u82 Z1334 82),(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z790,Z1535,Z2630,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3917,(R u65 Z29 65),(R u65 Z29 65)⟩,Z821,(R (R Z1629 u31 31) u64 64),Z2697⟩,⟨⟨Z328,Z3988,Z328,Z328⟩,Z1053,Z1893,Z2992⟩,⟨⟨Z522,Z4061,Z522,Z522⟩,Z1215,(R u108 (R u98 Z2157 98) 108),Z3452⟩,⟨⟨Z692,Z4130,Z692,Z692⟩,Z1418,Z2359,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z901 82),(R u98 (R u65 Z1689 65) 98),Z2753⟩,⟨⟨(R u40 Z362 40),Z4010,(R u40 Z362 40),(R u40 Z362 40)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z564 u91 91),Z4078,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1236,(R u108 Z2255 108),Z3500⟩,⟨⟨Z721,Z4148,Z721,Z721⟩,(R (R Z1473 u31 31) u61 61),Z2379,Z3774⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3951,(R u1 Z213 1),(R u1 Z213 1)⟩,Z941,Z1777,Z2804⟩,⟨⟨(R u1 Z415 1),Z4028,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z2018 40),Z3194⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,(R u18 Z1299 18),(R u108 Z2275 108),Z3575⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,Z1509,(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩,⟨⟨⟨Z287,Z3969,Z287,Z287⟩,(R u82 Z1000 82),(R u98 Z1828 98),(R u59 Z2928 59)⟩,⟨⟨Z459,(R Z4044 u91 91),Z459,Z459⟩,Z1185,Z2106,Z3323⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R u59 Z1351 59),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z794,Z1540,(R (R Z2645 u119 119) u123 123),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3921,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z826,(R u95 Z1634 95),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,Z1064,Z1900,Z2998⟩,⟨⟨Z530,Z4065,Z530,Z530⟩,Z1222,Z2170,Z3462⟩,⟨⟨Z702,Z4134,Z702,Z702⟩,Z1437,Z2364,Z3738⟩⟩,⟨⟨⟨Z172,Z3937,Z172,Z172⟩,(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2781⟩,⟨⟨Z385,Z4015,Z385,Z385⟩,(R u82 Z1107 82),(R Z1955 u104 104),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,Z1260,(R u108 Z2259 108),Z3527⟩,⟨⟨Z726,Z4152,Z726,Z726⟩,Z1478,(R u40 Z2450 40),Z3803⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3956,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z964 u91 91),Z1781,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4032,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1157 95),(R u40 Z2025 40),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z626,Z4102,Z626,Z626⟩,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z782,Z1515,(R u98 (R u82 Z2587 82) 98),Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3974,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1841 98),Z2958⟩,⟨⟨Z491,(R Z4048 u91 91),Z491,Z491⟩,Z1189,Z2114,Z3333⟩,⟨⟨Z657,Z4118,Z657,Z657⟩,(R Z1362 u31 31),Z2332,Z3642⟩,⟨Z805,Z1546,Z2654,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z814,(R u127 (R u95 Z1589 95) 127),Z2680⟩,⟨⟨Z309,Z3979,Z309,Z309⟩,Z1027,Z1880,(R Z2963 u125 125)⟩,⟨⟨(R Z509 u66 66),Z4053,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1197,(R u34 Z2135 34),Z3378⟩,⟨⟨Z665,Z4123,Z665,Z665⟩,Z1401,Z2341,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z840 1) 18),Z1643,Z2736⟩,⟨⟨Z342,Z4000,Z342,Z342⟩,Z1074,(R u40 (R u34 Z1906 34) 40),Z3016⟩,⟨⟨Z543,Z4070,Z543,Z543⟩,Z1227,(R u108 Z2205 108),Z3488⟩,⟨⟨Z707,Z4139,Z707,Z707⟩,(R Z1442 u91 91),Z2370,Z3759⟩⟩,⟨⟨⟨Z194,Z3943,Z194,Z194⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1737 98),Z2789⟩,⟨⟨(R Z402 u104 104),Z4020,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1119 82),(R (R Z2006 u104 104) u111 111),(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u108 Z600 108),Z4090,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1283 u91 91),(R u108 Z2267 108),Z3542⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4157,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1500,Z2512,Z3817⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3962,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z974 18),Z1794,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),(R Z4037 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1166 95),Z2088,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z633,Z4107,Z633,Z633⟩,(R u82 Z1329 82),Z2309,Z3613⟩,⟨Z787,Z1532,(R u59 Z2609 59),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,(R u95 (R Z1600 u91 91) 95),Z2691⟩,⟨⟨Z317,(R Z3984 u91 91),Z317,Z317⟩,Z1043,Z1887,Z2972⟩,⟨⟨Z517,Z4058,Z517,Z517⟩,Z1211,(R u98 Z2151 98),Z3437⟩,⟨⟨Z670,Z4127,Z670,Z670⟩,Z1411,Z2356,Z3696⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z347,Z4007,Z347,Z347⟩,(R u18 Z1081 18),(R u34 Z1923 34),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,Z1231,(R u108 Z2252 108),Z3495⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,(R (R Z1469 u31 31) u61 61),Z2376,Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3948,(R u1 Z207 1),(R u1 Z207 1)⟩,Z934,(R u98 (R Z1745 u66 66) 98),Z2799⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,Z1129,(R u40 Z2013 40),(R u108 Z3117 108)⟩,⟨⟨(R u108 Z607 108),Z4094,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u18 Z1290 18),(R u108 Z2271 108),Z3561⟩,⟨⟨(R u95 Z767 95),Z4162,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1504,(R u34 (R u18 Z2551 18) 34),Z3830⟩⟩,⟨⟨⟨Z277,Z3966,Z277,Z277⟩,(R u82 Z997 82),(R u40 (R u34 Z1811 34) 40),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z450 65),(R Z4041 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1178 u119 119),Z2100,Z3317⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,Z1337,(R Z2324 u111 111),Z3617⟩,⟨Z791,Z1536,(R (R Z2641 u119 119) u123 123),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3918,(R u65 Z30 65),(R u65 Z30 65)⟩,Z822,(R (R Z1630 u31 31) u64 64),Z2699⟩,⟨⟨Z330,Z3989,Z330,Z330⟩,Z1057,Z1894,Z2994⟩,⟨⟨Z524,Z4062,Z524,Z524⟩,Z1216,(R u108 (R u98 Z2158 98) 108),Z3456⟩,⟨⟨Z694,Z4131,Z694,Z694⟩,Z1432,Z2361,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z902 82),(R u98 (R u65 Z1692 65) 98),Z2755⟩,⟨⟨(R u40 Z372 40),Z4012,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u18 Z1095 18),(R u98 Z1948 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z568,Z4079,Z568,Z568⟩,Z1247,(R u108 Z2256 108),Z3505⟩,⟨⟨Z722,Z4149,Z722,Z722⟩,(R u95 Z1474 95),Z2380,Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3952,(R u65 Z225 65),(R u65 Z225 65)⟩,Z950,Z1778,Z2805⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1154 u31 31) u55 55),(R u40 Z2019 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,(R u18 Z1303 18),Z2276,Z3579⟩,⟨⟨Z779,Z4166,Z779,Z779⟩,Z1510,(R u98 (R u82 Z2577 82) 98),Z3849⟩⟩,⟨⟨⟨Z288,Z3970,Z288,Z288⟩,(R u82 Z1007 82),(R u98 Z1829 98),Z2946⟩,⟨⟨Z471,(R Z4045 u91 91),Z471,Z471⟩,Z1186,Z2109,Z3325⟩,⟨⟨Z652,Z4115,Z652,Z652⟩,(R u59 Z1356 59),Z2329,Z3632⟩,⟨Z795,Z1541,(R (R Z2646 u119 119) u123 123),Z3897⟩⟩⟩,⟨⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z828,(R u95 Z1635 95),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z334,Z3995,Z334,Z334⟩,Z1065,Z1901,Z3003⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,Z1223,(R u59 Z2186 59),Z3463⟩,⟨⟨Z703,Z4135,Z703,Z703⟩,Z1438,Z2365,Z3739⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,(R u82 Z909 82),(R u98 Z1731 98),Z2782⟩,⟨⟨Z387,Z4016,Z387,Z387⟩,(R u82 Z1109 82),Z1958,(R u59 Z3042 59)⟩,⟨⟨Z594,Z4083,Z594,Z594⟩,Z1268,(R u108 Z2261 108),Z3536⟩,⟨⟨Z735,Z4153,Z735,Z735⟩,Z1479,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3806⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3957,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z967 u91 91),Z1789,Z2898⟩,⟨⟨(R u1 Z426 1),Z4033,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1158,(R u40 Z2028 40),Z3220⟩,⟨⟨Z628,Z4103,Z628,Z628⟩,(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨Z783,Z1516,Z2594,Z3861⟩⟩,⟨⟨⟨Z300,Z3975,Z300,Z300⟩,(R u82 Z1011 82),Z1852,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z492,(R Z4049 u91 91),Z492,Z492⟩,Z1190,Z2115,Z3335⟩,⟨⟨Z659,Z4119,Z659,Z659⟩,Z1394,Z2333,Z3651⟩,⟨Z807,Z1547,Z2665,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3909,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z815,(R u127 (R u95 Z1594 95) 127),Z2681⟩,⟨⟨Z310,Z3980,Z310,Z310⟩,Z1032,Z1881,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4054,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1199,(R u34 Z2137 34),Z3424⟩,⟨⟨Z667,Z4124,Z667,Z667⟩,Z1404,Z2342,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3927,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z859 65) 82),(R Z1658 u128 128),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z344,Z4004,Z344,Z344⟩,Z1075,(R u34 Z1910 34),Z3017⟩,⟨⟨Z545,Z4072,Z545,Z545⟩,Z1228,Z2211,Z3489⟩,⟨⟨Z714,Z4140,Z714,Z714⟩,Z1447,Z2371,Z3762⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3944 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,Z917,(R u98 Z1739 98),Z2793⟩,⟨⟨(R Z403 u104 104),Z4021,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1120 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u108 Z3111 108)⟩,⟨⟨(R u108 Z601 108),Z4091,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1286,(R u108 Z2268 108),Z3543⟩,⟨⟨(R u95 Z758 95),Z4158,(R u95 Z758 95),(R u95 Z758 95)⟩,Z1501,Z2525,Z3823⟩⟩,⟨⟨⟨Z244,Z3963,Z244,Z244⟩,(R u18 Z981 18),Z1795,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4038 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1167,Z2091,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z634,Z4108,Z634,Z634⟩,(R u82 Z1331 82),Z2311,Z3614⟩,⟨Z788,Z1533,(R u59 Z2614 59),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,Z819,Z1606,Z2693⟩,⟨⟨Z318,Z3986,Z318,Z318⟩,Z1046,Z1888,Z2978⟩,⟨⟨Z518,Z4059,Z518,Z518⟩,Z1212,(R u98 Z2152 98),Z3439⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1412,Z2357,Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z891 18),(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125)⟩,⟨⟨Z349,Z4008,Z349,Z349⟩,(R u18 Z1087 18),(R u98 Z1936 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z559 u91 91),Z4076,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1234,(R u108 Z2253 108),Z3496⟩,⟨⟨Z719,Z4145,Z719,Z719⟩,(R (R Z1470 u31 31) u61 61),Z2377,Z3769⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3949,(R u1 Z211 1),(R u1 Z211 1)⟩,Z935,Z1746,Z2801⟩,⟨⟨(R u1 Z411 1),Z4025,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1135,(R u40 Z2016 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u108 Z611 108),Z4095,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u18 Z1293 18),(R u108 Z2272 108),Z3572⟩,⟨⟨(R Z772 u111 111),Z4163,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1506,(R u34 (R u18 Z2557 18) 34),Z3832⟩⟩,⟨⟨⟨Z281,Z3967,Z281,Z281⟩,(R u82 Z998 82),(R u40 (R u34 Z1812 34) 40),(R u59 Z2915 59)⟩,⟨⟨(R u65 Z452 65),(R Z4042 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1182,Z2102,Z3318⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,(R u59 Z1345 59),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z792,Z1538,(R (R Z2642 u119 119) u123 123),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z823,(R (R Z1631 u31 31) u64 64),Z2700⟩,⟨⟨Z331,Z3992,Z331,Z331⟩,Z1058,Z1898,Z2995⟩,⟨⟨Z525,Z4063,Z525,Z525⟩,Z1217,(R u98 Z2160 98),Z3458⟩,⟨⟨Z695,Z4132,Z695,Z695⟩,Z1433,Z2362,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z903 82),(R u98 (R u65 Z1694 65) 98),Z2762⟩,⟨⟨Z380,Z4013,Z380,Z380⟩,Z1100,(R u98 Z1949 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R Z588 u44 44),Z4080,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1248,(R u108 Z2257 108),Z3506⟩,⟨⟨Z723,Z4150,Z723,Z723⟩,(R u95 Z1475 95),Z2381,Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3953,(R u65 Z226 65),(R u65 Z226 65)⟩,Z953,Z1779,Z2859⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1155 u31 31) u55 55),(R u40 Z2020 40),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,(R u18 Z1305 18),Z2281,Z3582⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,Z1512,(R u98 (R u82 Z2583 82) 98),Z3850⟩⟩,⟨⟨⟨Z293,Z3971,Z293,Z293⟩,(R u82 Z1008 82),(R u108 (R u98 Z1839 98) 108),Z2947⟩,⟨⟨Z472,(R Z4046 u91 91),Z472,Z472⟩,Z1187,Z2111,Z3327⟩,⟨⟨Z653,Z4116,Z653,Z653⟩,(R u59 Z1357 59),Z2330,Z3639⟩,⟨Z796,Z1542,Z2647,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3923 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z833 1) 18),(R u95 Z1637 95),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z335,Z3996,Z335,Z335⟩,Z1069,Z1903,Z3004⟩,⟨⟨Z536,Z4067,Z536,Z536⟩,Z1224,(R (R Z2192 u44 44) u47 47),Z3464⟩,⟨⟨Z704,Z4136,Z704,Z704⟩,Z1439,Z2367,Z3741⟩⟩,⟨⟨⟨Z184,Z3939,Z184,Z184⟩,(R u82 Z910 82),(R u98 Z1732 98),Z2783⟩,⟨⟨Z391,(R Z4017 u91 91),Z391,Z391⟩,(R u82 Z1113 82),(R u40 Z1962 40),Z3071⟩,⟨⟨(R u108 Z595 108),Z4084,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1271,(R u108 Z2262 108),Z3538⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4154,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u95 Z1484 95),(R u108 Z2474 108),Z3808⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3958,(R u65 Z233 65),(R u65 Z233 65)⟩,Z970,Z1790,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4034 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1160 95),(R u40 Z2031 40),Z3221⟩,⟨⟨Z630,Z4104,Z630,Z630⟩,(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z784,Z1526,(R u59 Z2596 59),Z3864⟩⟩,⟨⟨⟨Z302,Z3976,Z302,Z302⟩,(R u82 Z1012 82),Z1866,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,Z1191,(R u34 Z2122 34),Z3337⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,Z1395,Z2336,Z3661⟩,⟨Z808,Z1548,Z2671,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3912,(R u65 Z24 65),(R u65 Z24 65)⟩,Z816,(R u127 (R u95 Z1595 95) 127),Z2682⟩,⟨⟨Z314,Z3982,Z314,Z314⟩,Z1038,Z1882,Z2965⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1200,(R u108 (R u98 Z2145 98) 108),Z3432⟩,⟨⟨Z668,Z4125,Z668,Z668⟩,Z1406,Z2343,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z862 65) 82),Z1659,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z345,Z4005,Z345,Z345⟩,Z1076,(R u40 (R u34 Z1916 34) 40),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,Z1229,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨⟨Z716,Z4141,Z716,Z716⟩,Z1453,Z2374,Z3763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3945,(R u1 Z205 1),(R u1 Z205 1)⟩,Z922,(R u98 Z1740 98),Z2794⟩,⟨⟨(R Z404 u104 104),Z4022,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1121 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3112⟩,⟨⟨Z605,Z4092,Z605,Z605⟩,(R Z1287 u91 91),(R u108 Z2269 108),Z3553⟩,⟨⟨(R u95 Z762 95),Z4160,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1502,Z2537,Z3826⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z3964 u91 91),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z982 18),Z1796,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4039 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1169 95),Z2093,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z645,Z4109,Z645,Z645⟩,(R u82 Z1332 82),Z2320,Z3615⟩,⟨Z789,Z1534,Z2623,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3916,(R u65 Z28 65),(R u65 Z28 65)⟩,Z820,(R (R Z1628 u31 31) u64 64),Z2696⟩,⟨⟨Z320,Z3987,Z320,Z320⟩,Z1048,Z1892,Z2989⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,Z1214,(R u108 (R u98 Z2154 98) 108),Z3451⟩,⟨⟨Z690,Z4129,Z690,Z690⟩,Z1413,Z2358,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z352,Z4009,Z352,Z352⟩,(R u18 Z1088 18),(R u98 Z1937 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z562 u91 91),Z4077,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1235,(R u108 Z2254 108),Z3498⟩,⟨⟨Z720,Z4146,Z720,Z720⟩,(R (R Z1471 u31 31) u61 61),Z2378,Z3773⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3950,(R u1 Z212 1),(R u1 Z212 1)⟩,Z936,Z1770,Z2802⟩,⟨⟨(R u1 Z414 1),Z4027,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1151 u31 31) u55 55),(R u40 Z2017 40),Z3177⟩,⟨⟨Z612,Z4096,Z612,Z612⟩,(R u18 Z1297 18),(R u108 Z2274 108),Z3574⟩,⟨⟨Z777,Z4164,Z777,Z777⟩,Z1507,(R u34 (R u18 Z2560 18) 34),Z3847⟩⟩,⟨⟨⟨Z282,Z3968,Z282,Z282⟩,(R u82 Z999 82),(R u108 (R u98 Z1827 98) 108),(R u59 Z2916 59)⟩,⟨⟨Z455,(R Z4043 u91 91),Z455,Z455⟩,Z1184,Z2103,Z3319⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,(R u59 Z1350 59),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z793,Z1539,(R Z2644 u123 123),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z824,(R u95 Z1633 95),Z2710⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,Z1059,Z1899,Z2997⟩,⟨⟨Z529,Z4064,Z529,Z529⟩,Z1218,(R u98 Z2161 98),Z3460⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,Z1436,Z2363,Z3735⟩⟩,⟨⟨⟨Z139,Z3936,Z139,Z139⟩,(R u82 Z906 82),(R u98 (R u65 Z1695 65) 98),Z2779⟩,⟨⟨Z382,Z4014,Z382,Z382⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R Z590 u44 44),Z4081,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1259,(R u108 Z2258 108),Z3521⟩,⟨⟨Z724,Z4151,Z724,Z724⟩,(R u95 Z1476 95),Z2435,Z3801⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3955,(R u65 Z227 65),(R u65 Z227 65)⟩,Z962,Z1780,(R u40 Z2871 40)⟩,⟨⟨(R u1 Z421 1),Z4031,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1156,(R u40 Z2021 40),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z624,Z4101,Z624,Z624⟩,(R u82 Z1316 82),Z2285,Z3589⟩,⟨Z781,Z1513,(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3972,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1009 82),(R u108 (R u98 Z1840 98) 108),Z2948⟩,⟨⟨Z486,(R Z4047 u91 91),Z486,Z486⟩,Z1188,Z2112,Z3328⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,(R u59 Z1361 59),Z2331,Z3641⟩,⟨Z797,Z1545,Z2653,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),(R u95 Z1638 95),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z336,Z3998,Z336,Z336⟩,Z1070,Z1904,Z3012⟩,⟨⟨Z539,Z4068,Z539,Z539⟩,Z1225,(R u108 Z2198 108),Z3465⟩,⟨⟨Z705,Z4137,Z705,Z705⟩,Z1440,Z2368,Z3756⟩⟩,⟨⟨⟨Z185,Z3940,Z185,Z185⟩,(R u82 Z912 82),(R u98 Z1735 98),Z2787⟩,⟨⟨Z400,Z4018,Z400,Z400⟩,(R u82 Z1114 82),(R (R Z1984 u47 47) u55 55),(R u59 Z3073 59)⟩,⟨⟨(R u108 Z598 108),Z4085,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1280,(R u108 Z2265 108),Z3539⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4155,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u95 Z1485 95),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3809⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3959,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z971 18),Z1791,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4035 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1161,(R u40 Z2033 40),Z3222⟩,⟨⟨Z631,Z4105,Z631,Z631⟩,(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z785,Z1529,(R u59 Z2603 59),Z3866⟩⟩,⟨⟨⟨Z305,Z3977,Z305,Z305⟩,Z1021,Z1872,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,Z1192,(R u34 Z2125 34),Z3339⟩,⟨⟨Z663,Z4121,Z663,Z663⟩,Z1399,Z2338,Z3668⟩,⟨Z810,(R u127 (R u95 Z1583 95) 127),Z2678,Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
