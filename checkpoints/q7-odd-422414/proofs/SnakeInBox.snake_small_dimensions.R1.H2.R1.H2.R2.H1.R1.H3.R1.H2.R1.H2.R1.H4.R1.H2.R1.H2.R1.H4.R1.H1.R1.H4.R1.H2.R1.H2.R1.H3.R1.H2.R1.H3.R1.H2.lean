import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132504104607917) (lf 1558296054712582170) (lf 95667980976156)) (node (lf 6420178585566483398790) (lf 101717107875993) (lf 68727060930637) (lf 126455514972206)) (node (lf 102815008776331) (lf 1679555) (lf 1990843) (lf 16913031292)) (node (lf 15637749927) (lf 132505178595473) (lf 3342667) (lf 15637749927))) (node (node (lf 11208351879) (lf 133603213631667) (lf 14832738461) (lf 95668115193886)) (node (lf 14161207443) (lf 1414163272303001626) (lf 647215) (lf 12214681654)) (node (lf 87421510402190) (lf 7896134315035445444742) (lf 3187075) (lf 16242098262)) (node (lf 837764100167843978) (lf 133605092909203) (lf 3342701) (lf 837764100167843978))) (node (node (lf 11476787339) (lf 16443220149) (lf 2007269) (lf 11677319203)) (node (lf 118207768879251) (lf 106115557187765) (lf 16309182643) (lf 136351925076026)) (node (lf 417827) (lf 120410416455883) (lf 3490079) (lf 1982693)) (node (lf 3288719375) (lf 1540279456911474710) (lf 95667175669776) (lf 3288719375))) (node (node (lf 43432789794827) (lf 35737953558569) (lf 136904835915945) (lf 1335402)) (node (lf 10330573028832560988168) (lf 175926222979120) (lf 2039929) (lf 14362001475)) (node (lf 1368103) (lf 1695823) (lf 3506487) (lf 16913416316)) (node (lf 35737416622097) (lf 119311441764505) (lf 102264782405656) (lf 35737416622097)))) (node (node (node (lf 1597575) (lf 132504104607889) (lf 14698569931) (lf 10469531676)) (node (lf 1187857) (lf 136902151184565) (lf 139104396091565) (lf 136351119769646)) (node (lf 8043618171440365453450) (lf 1745101) (lf 1711436585663037532) (lf 126457662455886)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 3408215) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 1482805) (lf 9298154428528259072156) (lf 10603749406)) (node (lf 46731190542357) (lf 12550824107) (lf 132507057660081) (lf 138550679928886)) (node (lf 1302673) (lf 4899528713) (lf 3326211) (lf 126458467762266)) (node (lf 7315365933) (lf 7852433491) (lf 3252619) (lf 7315365933))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 128108608413863) (lf 12483584058)) (node (lf 100615985488019) (lf 103916399599773) (lf 68727597867093) (lf 113262583201856)) (node (lf 1859747) (lf 981896882577490058) (lf 3260709) (lf 131956831289446)) (node (lf 97318524510375) (lf 119311441649815) (lf 113259361976336) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 9150666052579048063176) (lf 1982627)) (node (lf 1269787) (lf 12953526449) (lf 136905641238745) (lf 1876163)) (node (lf 100616656707719) (lf 114363102478534) (lf 3506491) (lf 100616656707719)) (node (lf 35737416572945) (lf 136903762043081) (lf 113259898847256) (lf 35737416572945)))) (node (node (node (lf 1335443) (lf 32439284441139) (lf 68725718491165) (lf 119857237147676)) (node (lf 1204243) (lf 136901614182553) (lf 925799) (lf 12214362166)) (node (lf 1302559) (lf 118211393167559) (lf 16980549869) (lf 136353267253326)) (node (lf 58827831894059) (lf 50033618214931) (lf 3391835) (lf 58827831894059))) (node (node (lf 756688309946753158) (lf 7852204085) (lf 14765719760) (lf 119857371365406)) (node (lf 17044108140563) (lf 35738222026805) (lf 132506990543024) (lf 113262180548666)) (node (lf 1286289) (lf 13490512009) (lf 3547567) (lf 136354072559706)) (node (lf 15906218155) (lf 16443416787) (lf 3187075) (lf 15906218155))) (node (node (lf 918828892453732493) (lf 100617327796375) (lf 1044962122311188646) (lf 13825761358)) (node (lf 118208171532423) (lf 9298023808194401697948) (lf 136905641320661) (lf 126456722931776)) (node (lf 1482915) (lf 14027432139) (lf 3326251) (lf 16107044970)) (node (lf 792729753094504590) (lf 118761685827734) (lf 131951059927056) (lf 792729753094504590))) (node (node (lf 113811198713999) (lf 66524816023593) (lf 9150666052578913616040) (lf 105564793733166)) (node (lf 50029859676187) (lf 614467) (lf 136905574121688) (lf 1597546)) (node (lf 127005338427527) (lf 14027448525) (lf 3408193) (lf 127005338427527)) (node (lf 106114751783085) (lf 136903762026649) (lf 126454038577176) (lf 106114751783085)))) (node (node (node (lf 2617368583) (lf 100617462112403) (lf 14832853149) (lf 16241623068)) (node (lf 3422773267) (lf 9150449853405299277976) (lf 876623) (lf 119858981978166)) (node (lf 1288046537603203086) (lf 127008023109831) (lf 139104664527069) (lf 15369683030)) (node (lf 96218878664843) (lf 133605092925651) (lf 3514795) (lf 96218878664843))) (node (node (lf 2885804043) (lf 12685058227) (lf 958565) (lf 131951999451166)) (node (lf 30238650327059) (lf 68723570860061) (lf 16443662515) (lf 126456320278586)) (node (lf 1581201) (lf 8560262142083443769480) (lf 3522845) (lf 1876074)) (node (lf 15906349229) (lf 16443482325) (lf 3539325) (lf 15906349229))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 136905372803303) (lf 14631067738)) (node (lf 7895918115861830975622) (lf 1441187618913452080) (lf 136905641074869) (lf 136352327729216)) (node (lf 1482925) (lf 15906513101) (lf 3309875) (lf 16242311280)) (node (lf 96218677297294) (lf 48934106505241) (lf 86871619387416) (lf 96218677297294))) (node (node (lf 96217938911367) (lf 136901614297269) (lf 7181262891) (lf 117659421818926)) (node (lf 32437673615371) (lf 1728707) (lf 2072819) (lf 1982659)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 3547567) (lf 8486322021408760414342)) (node (lf 97318524493969) (lf 136903761928345) (lf 136349643374616) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 1558295504352788506) (lf 100066027552796)) (node (lf 7600770206283894702214) (lf 136901614297257) (lf 68727060930605) (lf 11677810734)) (node (lf 120407194820747) (lf 1679561) (lf 1794235) (lf 117661569302606)) (node (lf 12416589993) (lf 16174948557) (lf 3277139) (lf 12416589993))) (node (node (lf 13355835527) (lf 133602945163411) (lf 16980353181) (lf 100066161770526)) (node (lf 12013756563) (lf 1414163272302936090) (lf 1974385) (lf 131953610063926)) (node (lf 10671595673) (lf 8486430125394151096454) (lf 3260675) (lf 136353804124246)) (node (lf 3288703019) (lf 8043744303020015894674) (lf 3285391) (lf 3288703019))) (node (node (lf 13624270987) (lf 9002857885867424759956) (lf 1892455) (lf 11678277678)) (node (lf 100615985504407) (lf 106115557187757) (lf 133605898215603) (lf 138550948364346)) (node (lf 1368227) (lf 113813212455051) (lf 3522847) (lf 16644874360)) (node (lf 3154468903) (lf 1540279456911376406) (lf 100065222246416) (lf 3154468903))) (node (node (lf 25840603750407) (lf 35737953558553) (lf 136905372803273) (lf 16107044899)) (node (lf 12416393367) (lf 1441187618913452080) (lf 1693419988130267224) (lf 14362894422)) (node (lf 88859811084653856798556166) (lf 114912858300615) (lf 3522871) (lf 138555109113976)) (node (lf 62126769446959) (lf 14564384969) (lf 105563317338136) (lf 62126769446959)))) (node (node (node (lf 1204363) (lf 7084346957107568115856) (lf 1810525) (lf 13087506460)) (node (lf 9731956873) (lf 136901614280857) (lf 132507057627309) (lf 138550143057966)) (node (lf 10478164998020038606868) (lf 1876173) (lf 1711436585663037500) (lf 13825294414)) (node (lf 1400875) (lf 16174948497) (lf 3424599) (lf 1400875))) (node (node (lf 13745036271623) (lf 3825639475) (lf 1810649) (lf 13087522846)) (node (lf 99516339626131) (lf 12550758555) (lf 132506789224625) (lf 105565599039546)) (node (lf 1581215) (lf 14027399367) (lf 3350935) (lf 14630600794)) (node (lf 7315234829) (lf 5704933397) (lf 3375481) (lf 7315234829))) (node (node (lf 7453250302387237781643) (lf 101717107957927) (lf 127008828350631) (lf 12886237248)) (node (lf 118208171532435) (lf 139101174472885) (lf 68727597867061) (lf 117660629778496)) (node (lf 10773348927599370633250) (lf 1679437) (lf 3326245) (lf 16242229350)) (node (lf 97318524510351) (lf 118211661586583) (lf 117657408552976) (lf 97318524510351))) (node (node (lf 113809185431691) (lf 35737953542169) (lf 9150666052579048063144) (lf 16912769148)) (node (lf 17044376608787) (lf 106115490054320) (lf 136905641238713) (lf 15435874371)) (node (lf 127005875314855) (lf 114363102478478) (lf 3522875) (lf 127005875314855)) (node (lf 62126769446953) (lf 136903762043033) (lf 117657945423896) (lf 62126769446953)))) (node (node (node (lf 1597587) (lf 11289650596080848748562) (lf 14832853205) (lf 126454307012636)) (node (lf 3422724115) (lf 7084382990303170461848) (lf 925775) (lf 13087719478)) (node (lf 157232243359766) (lf 127007486189767) (lf 16980549821) (lf 138552290541646)) (node (lf 58827831861259) (lf 12470386349580669698066) (lf 3490139) (lf 58827831861259))) (node (node (lf 1138699) (lf 7852236853) (lf 1035953273856082082) (lf 15369224222)) (node (lf 30238650343447) (lf 35738222026781) (lf 132506722107568) (lf 117660227125306)) (node (lf 1581213) (lf 14564335817) (lf 3383707) (lf 138553095848026)) (node (lf 12685025453) (lf 14295916693) (lf 3375485) (lf 12685025453))) (node (node (lf 1171471) (lf 828762948696850582) (lf 127558852591782) (lf 14362001443)) (node (lf 118209782210711) (lf 9298023808194401632412) (lf 136905641320629) (lf 12885770304)) (node (lf 1417385) (lf 14832738507) (lf 3244337) (lf 1982570)) (node (lf 96768768688294) (lf 118211594469526) (lf 16241524752) (lf 96768768688294))) (node (node (lf 96217938911371) (lf 66524816023577) (lf 7315742795) (lf 11677491246)) (node (lf 50029725442067) (lf 680003) (lf 136905574121656) (lf 16107044931)) (node (lf 127005875298439) (lf 132505178595533) (lf 3440961) (lf 127005875298439)) (node (lf 97318524526737) (lf 16711885001) (lf 10201415704) (lf 97318524526737)))) (node (node (node (lf 4765048839) (lf 133602945179827) (lf 16980353237) (lf 136349911810076)) (node (lf 5570453523) (lf 1531963) (lf 876591) (lf 12214640694)) (node (lf 10671579287) (lf 118211393151111) (lf 139104664395965) (lf 126458199326806)) (node (lf 102816082649227) (lf 133605361361107) (lf 3244397) (lf 102816082649227))) (node (node (lf 5033287691) (lf 16443154611) (lf 1876195) (lf 16241639454)) (node (lf 30238650327047) (lf 68723839311925) (lf 134706483716275) (lf 12483117114)) (node (lf 864778000343957648) (lf 1663051) (lf 3359007) (lf 16107044965)) (node (lf 1433647) (lf 14832803989) (lf 3383707) (lf 1433647))) (node (node (lf 43432789811215) (lf 101167352037526) (lf 132506789404873) (lf 1876131)) (node (lf 7896026202252887867526) (lf 1441187618913452080) (lf 139104664330421) (lf 138551351017536)) (node (lf 1876141) (lf 15906611405) (lf 3326259) (lf 136355548954736)) (node (lf 1450033) (lf 66526426882073) (lf 10939990040) (lf 1450033))) (node (node (lf 113810124955783) (lf 106115288719529) (lf 1941613) (lf 119858445107246)) (node (lf 50031738740763) (lf 1859779) (lf 2072795) (lf 16643981379)) (node (lf 3825606697) (lf 114912858284177) (lf 3178821) (lf 3825606697)) (node (lf 132503030849705) (lf 9150562459341049888920) (lf 138548666662936) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607913) (lf 14832853203) (lf 102265050841116)) (node (lf 7600842271574581174410) (lf 136901614297241) (lf 110016382146554406048989228) (lf 131953073193006)) (node (lf 8043618172539944263826) (lf 1745097) (lf 138554707230906) (lf 119860592590926)) (node (lf 15637815465) (lf 132505178579089) (lf 3342675) (lf 15637815465))) (node (node (lf 11208417415) (lf 6863008549520194945170) (lf 139103053717661) (lf 102265185058846)) (node (lf 1220629) (lf 103916399648939) (lf 132507057856721) (lf 16241836086)) (node (lf 1302685) (lf 8486466154191170060422) (lf 3285391) (lf 138552827412566)) (node (lf 3020251149) (lf 8929206032956583854226) (lf 3309941) (lf 3020251149))) (node (node (lf 11476885643) (lf 1499191) (lf 128108608643271) (lf 12214255651)) (node (lf 100615582834823) (lf 139101174472891) (lf 1099011914909499570) (lf 12885450816)) (node (lf 1400995) (lf 120410416439435) (lf 3178789) (lf 16913309820)) (node (lf 3154468879) (lf 1540278906820018198) (lf 102264245534736) (lf 3154468879))) (node (node (lf 43432789794823) (lf 66524816023607) (lf 136905372803241) (lf 16107462768)) (node (lf 14563877015) (lf 12953559225) (lf 1693419988130267192) (lf 14630469699)) (node (lf 100617059377319) (lf 114912858300559) (lf 3359035) (lf 100617059377319)) (node (lf 62125695688721) (lf 16711885015) (lf 10201096216) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 8855301943827363070096) (lf 68725718605909) (lf 113260167282716)) (node (lf 11879456911) (lf 106115288604825) (lf 1135037413527748780) (lf 102266795671606)) (node (lf 10478164998020038606860) (lf 1026937276964864194) (lf 1711436585662906428) (lf 131955220676686)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 3539287) (lf 32438747504683))) (node (node (lf 22541666230281) (lf 4094074931) (lf 1810641) (lf 113260301500446)) (node (lf 954848893111279762) (lf 846779546229620890) (lf 132506990739664) (lf 12482797626)) (node (lf 10537345169) (lf 14564270279) (lf 3449251) (lf 131956025983066)) (node (lf 11879686315) (lf 14564368595) (lf 3424633) (lf 11879686315))) (node (node (lf 1155085) (lf 101717107957911) (lf 127558852821190) (lf 1335363)) (node (lf 118209782145171) (lf 106115557073053) (lf 13724918087123332661300) (lf 119859653066816)) (node (lf 1384611) (lf 7315497035) (lf 3260711) (lf 136354877866086)) (node (lf 97318524477583) (lf 118761685926086) (lf 119856431841296) (lf 97318524477583))) (node (node (lf 113809185431687) (lf 66524816023605) (lf 8855486620552901755048) (lf 100067235512366)) (node (lf 17044376608779) (lf 1597507) (lf 136905641107641) (lf 15436636262)) (node (lf 100617059360903) (lf 114363102445710) (lf 3350935) (lf 100617059360903)) (node (lf 62126769446929) (lf 16711885013) (lf 119856968712216) (lf 62126769446929)))) (node (node (node (lf 873787397950750854) (lf 11289668610479358230546) (lf 14832853197) (lf 10469851164)) (node (lf 3422740499) (lf 9150449853405433594008) (lf 925743) (lf 113261912113206)) (node (lf 157232243359758) (lf 113812943986823) (lf 16980484317) (lf 119861129461846)) (node (lf 90068884478223274941366282) (lf 12470404363979179180050) (lf 3539291) (lf 90068884478223274941366282))) (node (node (lf 2885787659) (lf 7852171285) (lf 1089996469384528034) (lf 126454441230366)) (node (lf 47830836387863) (lf 68723839311931) (lf 16443662563) (lf 119859250413626)) (node (lf 1253521) (lf 15638077641) (lf 3424537) (lf 15436914790)) (node (lf 11879686285) (lf 14832836821) (lf 3391869) (lf 11879686285))) (node (node (lf 17043571204107) (lf 101167352135846) (lf 127008761233574) (lf 14362632278)) (node (lf 118209782145159) (lf 9298010295745849426076) (lf 139104933028053) (lf 131954281152576)) (node (lf 1482921) (lf 15906480331) (lf 3162419) (lf 16643981418)) (node (lf 96768768688270) (lf 1777753) (lf 136349106503696) (lf 96768768688270))) (node (node (lf 113810124955787) (lf 106115288719541) (lf 7315742763) (lf 13087653934)) (node (lf 50031738724379) (lf 1630403) (lf 136905573990584) (lf 16107724912)) (node (lf 6715398561535624495238) (lf 114912858316945) (lf 3506497) (lf 6715398561535624495238)) (node (lf 132503030849709) (lf 14564270233) (lf 131951596797976) (lf 132503030849709)))) (node (node (node (lf 9597689991) (lf 133602810945683) (lf 14832803997) (lf 138548935098396)) (node (lf 10403111059) (lf 33539064487963) (lf 843855) (lf 15369420854)) (node (lf 10671579279) (lf 127007486173319) (lf 1139544861982818492) (lf 14362165334)) (node (lf 837765199746654370) (lf 133604958691475) (lf 3260781) (lf 837765199746654370))) (node (node (lf 13624254603) (lf 12685090997) (lf 1908965) (lf 136350046027806)) (node (lf 47832447049751) (lf 35738221912093) (lf 16309313747) (lf 131953878499386)) (node (lf 319523) (lf 58829979639883) (lf 3408159) (lf 16108003440)) (node (lf 3288719403) (lf 1761367) (lf 85771570872336) (lf 3288719403))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 132506789404841) (lf 15436374118)) (node (lf 7896026205551422750854) (lf 175926223011896) (lf 9298262528114529304756) (lf 13825065027)) (node (lf 1876149) (lf 14832738445) (lf 3359031) (lf 138554572243056)) (node (lf 35737416622125) (lf 14564384981) (lf 95667712540696) (lf 35737416622125))) (node (node (lf 113811198697607) (lf 106115288719513) (lf 68727060930667) (lf 11677769774)) (node (lf 102815008776339) (lf 11953940565911115726914) (lf 2072763) (lf 16644595832)) (node (lf 11879653543) (lf 16174948559) (lf 3293509) (lf 11879653543)) (node (lf 132504104607919) (lf 1558296054712647754) (lf 86871887822876) (lf 132504104607919))))) (node (node (node (node (lf 1335431) (lf 132503030800529) (lf 14832853195) (lf 105563585773596)) (node (lf 7600842271574581174406) (lf 106115288703129) (lf 139104396091597) (lf 16241770542)) (node (lf 8043618172539944263818) (lf 1876169) (lf 2072701) (lf 15369617486)) (node (lf 15637881001) (lf 16174948553) (lf 3359063) (lf 15637881001))) (node (node (lf 13355901063) (lf 8929061900174174208146) (lf 139103053652125) (lf 105563719991326)) (node (lf 15944596496403) (lf 12685107379) (lf 132507057856689) (lf 136351656640566)) (node (lf 1302681) (lf 1646665) (lf 3293443) (lf 15369715802)) (node (lf 7315234859) (lf 5973385299) (lf 3342709) (lf 7315234859))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 128108608643239) (lf 12215148598)) (node (lf 118209782161559) (lf 103916399665309) (lf 2007157) (lf 13087801408)) (node (lf 1466531) (lf 981897982156300482) (lf 3227941) (lf 15435907174)) (node (lf 3154436111) (lf 119311441748119) (lf 105562780467216) (lf 3154436111))) (node (node (lf 43433863667727) (lf 66524279136297) (lf 132506789159081) (lf 1982499)) (node (lf 12416393353) (lf 12953559217) (lf 1693419987324829752) (lf 14631329882)) (node (lf 127005338443943) (lf 114912858267791) (lf 3391803) (lf 127005338443943)) (node (lf 35737416605713) (lf 14564384921) (lf 13087473688) (lf 35737416605713)))) (node (node (node (lf 1597579) (lf 1466419) (lf 68725718605853) (lf 117658213859356)) (node (lf 14026940559) (lf 136902151184553) (lf 925803) (lf 105565330604086)) (node (lf 8117414155484147122316) (lf 1630279) (lf 1711436585126035516) (lf 16242032718)) (node (lf 58827831877675) (lf 1728595) (lf 3359067) (lf 58827831877675))) (node (node (lf 40133852274697) (lf 7852171315) (lf 1777873) (lf 117658348077086)) (node (lf 1237015) (lf 1548349) (lf 132506990739632) (lf 13087752250)) (node (lf 1286297) (lf 15638012103) (lf 3514795) (lf 16242131034)) (node (lf 12684992683) (lf 14832804051) (lf 3449251) (lf 12684992683))) (node (node (lf 42333143965709) (lf 101717107859607) (lf 127558852821158) (lf 1597603)) (node (lf 100615985488007) (lf 139101174472877) (lf 139104933028083) (lf 15369502784)) (node (lf 1417379) (lf 7315496973) (lf 3244331) (lf 138553901154406)) (node (lf 96218744414351) (lf 118761685926038) (lf 9664544784) (lf 96218744414351))) (node (node (lf 113810124972175) (lf 35737953443865) (lf 9150634525732254580904) (lf 102266258800686)) (node (lf 32437673631771) (lf 581699) (lf 136904835801273) (lf 868419)) (node (lf 127005875364007) (lf 113813011087502) (lf 3375425) (lf 127005875364007)) (node (lf 91882494582086001678942224) (lf 14564368537) (lf 15369175064) (lf 91882494582086001678942224)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 16980353243) (lf 131951865233436)) (node (lf 5570224147) (lf 9150449853405433495704) (lf 876647) (lf 117659958689846)) (node (lf 157232243326990) (lf 127008023060679) (lf 16980484285) (lf 14362124374)) (node (lf 102816082665643) (lf 120410953392339) (lf 3318163) (lf 102816082665643))) (node (node (lf 1812062219) (lf 12416622771) (lf 893029) (lf 10604068894)) (node (lf 47832447000599) (lf 68723570860077) (lf 16443662547) (lf 15369453626)) (node (lf 1581209) (lf 15638143177) (lf 3391773) (lf 868453)) (node (lf 15906250925) (lf 16443449557) (lf 3416479) (lf 15906250925))) (node (node (lf 17043571204103) (lf 101167352135830) (lf 1908841) (lf 14630469667)) (node (lf 6715326495144419672198) (lf 1581121) (lf 139104933028021) (lf 16241918016)) (node (lf 1876137) (lf 14832771277) (lf 3277107) (lf 16912449642)) (node (lf 96768768655502) (lf 48934106603545) (lf 138548129792016) (lf 96768768655502))) (node (node (lf 113811198697611) (lf 101717107974297) (lf 59930564976683) (lf 113261375242286)) (node (lf 32437673615379) (lf 1663171) (lf 136904768684216) (lf 1982531)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3522881) (lf 8486285992611741450374)) (node (lf 106114751783081) (lf 16711884953) (lf 16241590296) (lf 106114751783081)))) (node (node (node (lf 10134610055) (lf 102816619585683) (lf 16980353229) (lf 10940039198)) (node (lf 12013723795) (lf 1414163272303001642) (lf 843823) (lf 126456051843126)) (node (lf 10671546511) (lf 127008023044231) (lf 3162371) (lf 131955757547606)) (node (lf 783720904639398026) (lf 120410953375891) (lf 3309933) (lf 783720904639398026))) (node (node (lf 10403045515) (lf 16443187381) (lf 1941733) (lf 138549069316126)) (node (lf 100615582834835) (lf 68723839311901) (lf 16309313715) (lf 16241868858)) (node (lf 352291) (lf 99740291179273090748661770) (lf 3440927) (lf 1982565)) (node (lf 3288719399) (lf 1540279456911474758) (lf 86871082516496) (lf 3288719399))) (node (node (lf 25840603750411) (lf 1515577) (lf 136904835915977) (lf 868387)) (node (lf 10330573028832560988180) (lf 175926223011888) (lf 9298276040562678857908) (lf 13826023502)) (node (lf 1026919682631073954) (lf 15906480269) (lf 3424567) (lf 16644980856)) (node (lf 35737416622121) (lf 136903762043093) (lf 100065759117336) (lf 35737416622121))) (node (node (lf 113811198828687) (lf 136902151184567) (lf 68726792478797) (lf 15369355310)) (node (lf 120407194820755) (lf 1646787) (lf 1990875) (lf 16912449603)) (node (lf 12416524455) (lf 14027448465) (lf 3342661) (lf 12416524455)) (node (lf 132503030849681) (lf 1558296054712647706) (lf 10940022812) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7960f281ed0ce1 0x7942e081e30b8d 0x1244249870883cb 0x1d9e199830c8ecb) (w 0x1da61b7832b06d5 0x1dae3a484950d01 0x1dac248849f0d09 0x1db62dd853a8ed7)) (q (w 0x1dc6089876f8ade 0x15da3b9c76f05bd 0x14bc2ba45778a62 0x16b22bac54105c2) (w 0x1dd62b985ad8b5e 0x16aa3bbc2e109ca 0x16ec2b247798b76 0x1de63bc855c8acb))) (q (q (w 0xdb23bdc18108e1 0xd443b3477d803e 0xc323c0c36d0eff 0x150a1bdc37506f6) (w 0x78c17045438a62 0x1e1615986168f07 0x75a3c3c0af04ad 0x125c3a4478980fe)) (q (w 0x3ec08a478b891e 0x1e063c0836e8f1b 0x84c2a285b10aa9 0x34c09045558296) (w 0xcbc224846e8f1f 0x1e4e15a82da8f23 0xf423cac23f09bd 0x8923cbc32b0666)))) (q (q (q (w 0x15942b74225846e 0x1e6e22c84ae8f33 0x45a3cec16f089d 0x523cfc2df0ede) (w 0x1a523d0c6e30caa 0x16ca3d1c66d00fe 0x14b42af45338a66 0x14ea2afc2490a5b)) (q (w 0x16dc2b845338a66 0x16ec2c7453b8b6a 0x1e9629785688b1f 0x14f42b3c5b70acd) (w 0x1e963d285928f4f 0x196637386590029 0x52373c58f0b65 0x523d4c66b0e02))) (q (q (w 0x52325c6c70c96 0x15fa324c6af0c92 0x14ae2a582fd0a56 0x107c20d83770619) (w 0x15fe18c83688a97 0x1eae20f841b0619 0x1eb60fe816f03a5 0x416083800b0209)) (q (w 0x52083c3710619 0x157232dc30d0cb6 0x9242b7855d8b76 0x92429785608f5f) (w 0x16bc2c545618a82 0x1ec61e1853f0b17 0x16ac2c3c5bb0b0d 0x1ece296853e8b77))))) (q (q (q (q (w 0x191e34986470029 0x1b2c34b82650e45 0x1ede0b7825c8f6b 0x15022dac5b70b69) (w 0xfac27a452f8a5e 0x15060c0815e87d7 0x155a3dcc07f03a9 0x14962a482150a4a)) (q (w 0x195638c865502bd 0x19ae3a2866b02bd 0x15023a2c4cf09e9 0x13d427b844109a6) (w 0x51c12e45418286 0x1cc09047bb8286 0xf4a080c1010f7b 0x4823dfc2f505f2))) (q (q (w 0x7f417547c180fe 0x1f162db85908f87 0x13c23e3c31906d9 0x116438d47c9899e) (w 0x121c25847cb8e3e 0xda402180808f9b 0xbd419247cf86da 0x1f4e3d881168fa3)) (q (w 0x1bd23eac6210cf2 0x12a3ebc6ed0922 0x1f661a98415020a 0x1f6e31c848f0c6d) (w 0x7623eec16f08a5 0xc9402487df82de 0x1f8603b836d06d6 0x1f8e31684990c6d)))) (q (q (q (w 0x1f9615a82b30c39 0x1f9e30c82b30d7d 0x1a2a3f4c5010dad 0x11523f5c601057e) (w 0x74a3f6c2f505f6 0xdf40fa84b10362 0x1fc62ba81168fdf 0x190e32186750029)) (q (w 0x1eee3df87bb0029 0x194636f86510029 0x1fce03b819b03a9 0x11ba0bbc14302ed) (w 0x1fd625884af066a 0x1fde24b84910ea1 0x1fe611d84b9044d 0x1fee0b281f703ad))) (q (q (w 0x1ff621e844109e5 0x1ffe19983370965 0x20063a8849b0d09 0x200424a848f0d05) (w 0x200e18e836c9003 0x201615c81910545 0xa5614b81550529 0xb7214bc1830415)) (q (w 0x10fc24648078a76 0x202e3cc82a09013 0x16c428f480d85ba 0x52c00085450b63) (w 0x20460ed84b0901f 0x204e3aa82650da5 0x147e290851f0001 0xdb2290c32b0fa1)))))) (q (q (q (q (q (w 0x1de42734815804e 0x14841b547798492 0x6b40d0452186de 0x98c13285f8902f) (w 0x1e663cc82a29033 0x206e10282d505d5 0xc3240ec15302aa 0x14c42b5481f86f2)) (q (w 0x15ae23d850e8a63 0x16ca410c2b90c21 0x62c0ec48238aca 0x209e1328626904b) (w 0x1bf636382650df9 0xbaa414c17d03a9 0xde41b6482b84f6 0x20be22d84ac905b))) (q (q (w 0x10c2418c47b0959 0xcbc0c4483386fa 0x7842e841898662 0x6ec0f183318d0a) (w 0xcc60f28330906b 0x143a41bc1610491 0x83c12b483988fa 0x20f613486d89077)) (q (w 0xdaa41fc31906dd 0x10541864841807e 0x211615c86069087 0xdaa423c3b50619) (w 0xc441b4484980fe 0x12c40c2846e9097 0x13e436b484d895a 0xf741f1830c909f)))) (q (q (q (w 0x214e1be84b090a3 0x204242ac3f30619 0x54c14c481188f6 0x13dc11f84dc90af) (w 0x104c421485989e2 0x213e42786da9087 0x13c427a818708d9 0x60c0c284f690b7)) (q (w 0x75c0ec8199041a 0x41e1bb810690bb 0xda242fc07f06dd 0x176c00a486186fa) (w 0x16c42bd45db8bce 0xbc01582fd0002 0x37c07080a9014e 0x146c12084de8057))) (q (q (w 0x2a60a68014805f 0x52a06fc3870619 0x3d4307414d8a56 0x62419243878e2a) (w 0x10ce21d84328313 0x52a28dc32d0641 0x2d408945258a4a 0x15ee10c82568a57)) (q (w 0x4522d8c5b70a79 0xad415088638f4e 0xcd4195845290cb 0x21a63d382a290cf) (w 0xf3a435c0ef0a56 0x1ecc08b486d87ca 0xafc16e486f848e 0x12361ad848c90e3))))) (q (q (q (q (w 0x44a439c4590965 0x16c42c8487581f6 0x3ec20088750b23 0xfd41f7830c8b63) (w 0x76c22b84b287eb 0x21de13982e109ce 0x37a42ac3ed10a9 0x3c420040df8706)) (q (w 0x6dc2464879867a 0xc3243dc4b3095a 0x21f63ff84af0916 0xf4a43fc0ef0225) (w 0x20a40ec48818632 0xdb401087ce9053 0x210602388409107 0x1ec605e87b10225))) (q (q (w 0x22160b5845d089d 0x13c229dc53b0a1d 0x15e42b144a5894a 0xf3401383ce8ac7) (w 0xdac0118368910f 0x222e15c82a09113 0xf32446c37d1111 0xc92447c8870646)) (q (w 0x10c2192c3691112 0x494310489187ca 0x940bb48938c02 0x44a44ac25504ae) (w 0xd642184897817a 0x1294218489986b6 0x113c0bf84f6894b 0xa4190489b88c2)))) (q (q (q (w 0x115244ec44d089e 0x1dec22a489f863a 0x1164278477b889a 0x228e0c0846c9143) (w 0xbf2452c0fb0801 0xf9444742fd8afa 0x229e1f884f48afb 0x91a2c9c5990b25)) (q (w 0xf744474599817a 0x139c3ba82dc9153 0x22b618c83cc9157 0x452457c4590959) (w 0x9fc27a48b180b6 0x10ce0a484329167 0x5d2113c147044d 0xbe41d141758286))) (q (q (w 0x137622084dc8747 0xc8221ac1490869 0xbe41d2432185ea 0x6760a2819c874b) (w 0x67a0d0c1450341 0x50c0bc419f828a 0x1e4621e879082f3 0x1e52191c2f50645)) (q (w 0x110426f47958882 0xd2617b834889bf 0x1dfa1a3c2f7068d 0x10f4235477f85ee) (w 0x11a621e846888d7 0x11c2236c43d08d9 0x10f42374471887a 0x8960a3822488df))))))) (q (q (q (q (q (q (w 0xcc23fcc1470ff1 0x51440b433185ae 0x146e17a851a902f 0x652017c3b9005d) (w 0xbc419f4195827e 0x133621c84cc867f 0x84a10ac1410429 0x10dc24242138282)) (q (w 0xe561798394890b 0x58a1c9c2f30725 0x5042aa413d827a 0x62617a818882c7) (w 0x1f822aac4210fb1 0x1cc42e47d9801e 0x149e29380008fc3 0x2294c5290001))) (q (q (w 0x15140a540018a46 0x15162a3814a8a47 0x14da0a5c5490295 0x16bc29a45378b6e) (w 0x14e62bc85388a6b 0x15322a2c5a90a89 0x168c2ce45478b46 0x62d180008a93)) (q (w 0x149a0a5c5a30295 0x165c17e45278b2e 0x15362b6855085fb 0x14a22a8c56d0ab5) (w 0x50c00a45298ada 0x5460a880148287 0x520a4c1490029 0x51c00a4145828a)))) (q (q (q (w 0x53e0a78014828f 0x522adc64d0029 0x197400a456d8c3e 0x165e33480148af3) (w 0x522cec6650029 0x198400a45a38bfe 0x1e003815e802b 0x57a006c00d02bd)) (q (w 0x193c0af40118022 0x10ce17d843282bf 0x1e4221ac43b0869 0x110401745a98302) (w 0x52617d8148805f 0x57a2adc2ed0ab5 0x18ac2b6415f8dd2 0x15e637685788adb))) (q (q (w 0x16722cbc6f90b2d 0x182c2d1459d8dea 0x5637880148b47 0x1f622aac35d0aa9) (w 0x11bc25945af8006 0x16de40481b702a6 0x3d444545ff909a 0x89612682248c17)) (q (w 0x187e34184970d01 0x19360068007028d 0x177431080fb0a55 0xb72327c12f024a) (w 0xd6c258465d8566 0x19962bb82de8cc3 0x1562334c3c704ad 0xd0419245598a4e))))) (q (q (q (q (w 0x1ba607888968d03 0xda4376c0430691 0x6dc404479186da 0x10023ecc4ad0966) (w 0x103c07a850f0dce 0x2d42d846e78572 0x180431085dd081e 0x2176099812b026e)) (q (w 0x19da445c4d11141 0x143a45ac6830932 0xa842b285b308e6 0x1f6422284c5041e) (w 0xcec400837d10c2 0xebc1dc840b0d06 0x180407a868b0572 0xb7c33848b7883a))) (q (q (w 0xdf4258885d03b6 0x11f42ca86850aee 0x22dc373840108f6 0x22b415c80f50cf2) (w 0x102c20e83af0c02 0x143a45bc68b0d06 0x103c07a852b0a66 0x180431085dd0572)) (q (w 0x22e6099812b026e 0x200245dc3991159 0x22e245bc8b71066 0x22aa45cc85d08e6) (w 0x22e433882b504e6 0x20041be87d908ae 0x215433c85dd0d12 0x22dc1ea83dd07de)))) (q (q (q (w 0xc3430f8683116a 0x13e434586750cfe 0x13fc33d85010cde 0x22ae207887887df) (w 0xb7a45ac3db10ed 0x2841d148b78a76 0x143c29981149173 0xcf42bf86768a67)) (q (w 0x218c15148bd8676 0x19bc07d82b510c7 0xdac02984790a02 0x188419d833d0cee) (w 0xb843ba84e6917f 0x12c425681db08ae 0x23060c781628eeb 0x230e1c985290b09))) (q (q (w 0xc3c22b816108a5 0x143c41182a2918b 0x102c463c47308f2 0x108430082b901ea) (w 0x14c423a82a29193 0x232437384010b2a 0x180415c80f50816 0x1a2c34183ef0842)) (q (w 0x2326280866f09f2 0x232e1f783831001 0x49c09b88bf0ce1 0x187c34188bd07f6) (w 0x13e434583ef0612 0x22fe46488cb0862 0x12c42ca81db0cc9 0x2004332c40108f6)))))) (q (q (q (q (q (w 0x1fac07d840f0dce 0x4bc33886210c02 0x19e41fd885d024e 0xba441d47eb8d16) (w 0x14c433684b10542 0x165405780b30d0a 0x10042d8847b08fa 0x3ec20782b90dce)) (q (w 0x4ac09986210c02 0x402b81149077 0x4942c185c10c42 0x26c30083930262) (w 0x100c0c9840d081e 0x19cc15182a10802 0x3d444940018c82 0x15942c7800101f6))) (q (q (w 0x9cc16e856f0eda 0x177441d8671056a 0x22fc3f583bd07ce 0x1a2446488cb0862) (w 0x1a2c1f783090d06 0x6280866f09f2 0x170611180c904ad 0x2004320c45910f5)) (q (w 0x2d43ea46738cfe 0x177402986790c42 0x11ec0ed88b68d13 0x1f5622c84ad0966) (w 0x180415a840f1002 0x1a2409581250ce2 0x19cc21883d507ee 0x19dc1b58369061e)))) (q (q (q (w 0x1a0c19d833d117a 0x11f437346738d16 0x108432086010d0a 0x1a2634586830cfe) (w 0x1b9c3ea847d0d09 0x58a342c2b5081e 0xe44131826b04de 0xa8420182dd031e)) (q (w 0x159c3e2856f0546 0x188429e876d01f6 0x1a1430081250c9e 0x177442e8671056a) (w 0x10c444883f70cf2 0x446586730d12 0x13e4280868b0cde 0xfbc30f86830cfa))) (q (q (w 0xe460be82548003 0x600084ff0cf5 0x222a1f7c31f07a5 0x4343460187da) (w 0x16e42bb82e28c3f 0xc3e8836c85c7 0xc94327c3490086 0x19f610787868ce7)) (q (w 0x53624184810299 0xffa240c4c709e9 0xc32241c0f1081e 0x1a1a212c425084e) (w 0x2841d2442789f2 0x1212342c3d1079a 0xcac256459b8b36 0x13fc3434689865e))))) (q (q (q (q (w 0xfbe06a83ee8d17 0x1e1e22a832f089d 0x95a18fc31f07a1 0x2d41e147d58146) (w 0x1a0e24c86828fd7 0x53413881eb05b5 0x143c28684cb0992 0xc1418b8684829b)) (q (w 0xc0c22d87d883d7 0x13261108254862f 0x89a265c27f05d5 0x20ee12e825b046e) (w 0x1dfa42ec0cf02e6 0x118c186477f875a 0xfa41ef830c9127 0x22de22f844c87bf))) (q (q (w 0x22f6226832d1139 0xfc61fc83f10619 0xfe61da83570ecd 0x1d9e182846310b1) (w 0xb7a45fc2b505b9 0x9e427948c9856a 0x87c12e48cb89ae 0x233e13c84f4919b)) (q (w 0x2242468c3050c3d 0x1372469c35106a6 0x233a46ac46d02aa 0x201c28648cf89a6) (w 0x19be280866e900f 0xbaa46bc0b30225 0x88444a48d98586 0x237623187d891b7)))) (q (q (q (w 0x113246fc18508d9 0xcb419248e18632 0x1df41e848e386d2 0x1ac1b7477d8636) (w 0x239e1d8830c91cb 0x190e036806b0c85 0x23a6232845902ed 0x23ae18283110d09)) (q (w 0x2202476c04106d5 0x2f408b48ef819a 0xbf42d284cc91e3 0x16961a9884685fb) (w 0xf3a423c32f06d1 0x12b2479c3a1019a 0x11642bf88f586aa 0xdcc40f48f786e6))) (q (q (w 0xc341bc88dc903f 0x212e1bc884a91bb 0x12ca47cc3a1079d 0x1bb41b648fb8306) (w 0x21d2376c3190afe 0xd542db48fd817a 0x23d647a87d88b6f 0x1f622dbc5b71099)) (q (w 0xc0c27f8791065e 0x164408c48ff86f2 0x227a08cc0fb0802 0xc74229489f82e6) (w 0xeb41d2490182e6 0xf4405088ac9207 0xcdc3bd49058632 0xa4427b4907889a)))))))) (q (q (q (q (q (q (q (w 0xc4c45b429188c2 0x5d60be8174916f 0x2426230828309e5 0x8ce16e823309c9) (w 0x139618883a10799 0xc0c485c32d0f21 0x234408386870002 0x19d433f86830cee)) (q (w 0x234408384310d16 0x19d433f86830cee 0xcec18788608d17 0xc443be87ce921b) (w 0xcec2d8866e921f 0x19dc468810706d2 0x1a1c33a867f0d06 0x188631085dd016a))) (q (q (w 0x188418988ff0ed5 0x4bc343890f0cf2 0x187c33d842b024a 0x41c345840b0832) (w 0x19fc341867711a2 0xa8a30fc1310cea 0x242c21846218f4a 0x19dc46881070852)) (q (w 0x187c33a867f0d06 0x13fc34380010606 0x13d2213c4270d0e 0x220c22a461f89ae) (w 0x19d61b888548cdf 0x13cc33bc3b709b9 0x19fe12084f28cf7 0x50a240c4810a19)))) (q (q (q (w 0xf42341c0250142 0x126434a468b8636 0x1a9a468c6a10f4b 0xdd41a448ff84e6) (w 0xae4287437586de 0x243e0c581d49217 0x14a2488c53b1191 0x143207cc0f701f2)) (q (w 0x8c615d82dd0462 0xaee15a87991191 0x244e210841d0619 0x9ac16e49158862) (w 0x3432342b18562 0x1a8248bc69d0022 0x7340ba49198932 0x13fc3c841758042))) (q (q (w 0x1a4c22684351237 0xccc19683370606 0xcce34f89190d2a 0xccc48cc4970d41) (w 0x12cc0ba84528667 0x125c34f848f0d46 0x126434a836d0d42 0xc2448d491d8d42)) (q (w 0x9c446082ba9237 0x219425881db0eea 0x1404354868d01f6 0x245c347822909f2) (w 0x1a6425881f503fa 0x246c186834106aa 0x116422e86a70d4a 0x188c3238091123a))))) (q (q (q (q (w 0x10c02987a300fa 0x1a74349836906da 0x19b419983d50d36 0x1a7c24786a30936) (w 0x1a8424c8695092e 0x21960ff81d48f47 0x1a8a460c1f503a9 0x126434a848f06fa)) (q (w 0x1a923d1c7a30d42 0x247634c891b89fe 0xdaa48fc07706dd 0xeb41d1492186fa) (w 0x1a8c24786a09247 0x249e27c86a4924b 0x24a6414817903b1 0xdac495c37d1249))) (q (q (w 0x249c3ec492d80ee 0x1a8c34f81d90892 0x124350848f092e 0x1dc49683630686) (w 0x126c35043638f46 0xd8c496c66d124f 0x1a5c3f585de86c7 0x1a74349885107ea)) (q (w 0x1fae3d1830f07aa 0x762497c09b02c5 0x131240bc1d7102e 0x1a941c784c7043a) (w 0x161c2d683bf09c6 0x1a3210ec56f0ae6 0xafc15986a909fa 0x7d448b821d05be)))) (q (q (q (w 0x115c22e844503b6 0x87618784ad0962 0x14c15f840f0a65 0xd54243836b0d52) (w 0x180c078821d08f6 0x4dc09786230d1e 0xf5418483fb024e 0x1a8c24d866d0666)) (q (w 0x191c18c8697091e 0x1a8424b869f063a 0x246c34c83630f46 0x16ac45a421d8d4e) (w 0x16342c385df0aee 0x1a7434987eb07ea 0xc6434b848f0d46 0x188c3d184970d3e))) (q (q (w 0x246c1b183491092 0xcce350849b0cda 0x1aa21dfc1a103a5 0x682271c6a509f2) (w 0x74c0d8880909fa 0x7f425984b10892 0x14cc199868e8a67 0x123c35184970d3e)) (q (w 0xd8c350849b0cda 0x876353821d0f46 0x1a74349848710a9 0x87424b869f115e) (w 0x1a8424786a31256 0xd8e05a87d28667 0xfdc1b585df00a6 0x1f641aa88490c46)))))) (q (q (q (q (q (w 0x87422c88af0666 0x1a7c18c86971256 0x123c24b866d0d46 0xc3c1ea86a10936) (w 0x59c227421d8f46 0x87610e88d08667 0x22e2299c07f06d9 0xd441a44647875a)) (q (w 0x1a9e0c081788cdb 0x20123d1c16703a5 0x3c408a47d381ea 0x201441188388fd7) (w 0x1b41b648238572 0x235442d431b8636 0x1a0c1e8485990b2 0x7d43fa48b5879a))) (q (q (w 0x1e6416f48b982a6 0x245e3d782e091ab 0xdb248dc09f028d 0x24ae42f866d8cda) (w 0x24c60ec8045102d 0x1dfe1b6877f07a1 0xacc13187af05b9 0xf3c19683228f5f)) (q (w 0x5bc12d493387a6 0x24de27f8720926b 0x24e60a2814303b1 0x217e17a82f710bd) (w 0xdac18c80491251 0x98c48b493b86da 0x3440658658922f 0x24fe15982de927b)))) (q (q (q (w 0x11524a0c07b1005 0x89c12b49438632 0x20ec0bb815502fe 0x1d0e3fe8742928b) (w 0x10ec21e88e10e69 0x20fc3bf8880928f 0xcbc1e8477f8632 0x8441d4949866e)) (q (w 0x8c22a494b928a 0x784464494d8042 0x33c06487a0929f 0xc00580da92a3) (w 0x954067891a92a7 0xc54416495584b6 0x1f64197836c905b 0x1164227495786f2))) (q (q (w 0x256e18987aa92b3 0x1f424aec3530691 0xcb43e8495f865e 0xaae15581d892c3) (w 0x42a4b1c3030691 0x16fa053c0f3014e 0x172202ec05d00ce 0x17602e862d00b2)) (q (w 0x1ac431680ef0c19 0x18e4077861681e7 0x1c2cb45bf8d7a 0x1a4b2c741001a) (w 0x19324b3c1f703e2 0x74a4b4c1f703e2 0x57c0068007028a 0x25ae00680070286))))) (q (q (q (q (w 0x1adc00680070c91 0x25ae0af896a92db 0x25aa4b6c01112d9 0x342b6496b8022) (w 0x18cc0088633000e 0x103c171883892df 0xd6440442e3857e 0x5121acc4af0966)) (q (w 0x74c0eb819900f2 0x1e1c190497183ea 0x60c0bf81d292e7 0x25de1d783a292eb) (w 0x7624bcc4891171 0xcf4373497b82da 0x25fe4a4846e92fb 0xab24c0c0df0965))) (q (q (w 0xc142144983833e 0x221c06b49858606 0x5c40eb4887879e 0x113a4c4c94d130f) (w 0x75a4c5c501086a 0x25ba4c6c01f004a 0x18d24b7c1fb03ea 0x126c24b842702de)) (q (w 0x13d419b88a2931f 0x228c27b499189e6 0x264426e83b7060a 0x75c02081a09327) (w 0x60c0bf815312ea 0xb1616282ea92eb 0xc1417f80df062d 0x23ee23288fa862f)))) (q (q (q (w 0x14724cac0df0861 0x18ea252c7ab094a 0xcf4200499789f2 0xe261c4830c9333) (w 0x96c03b807d1235 0xc8a4cdc1d704aa 0x1a161d28685000a 0x13bc0c3833708e1)) (q (w 0xdfc038836a933b 0xb440ac82d2933f 0xb4e13f88d885a3 0xc943e883530f21) (w 0x268e13f82549343 0x269636083db0bc1 0x11c24d3c0291169 0x9fc27b49a9866a))) (q (q (w 0x11b425581d49357 0xc241c649ad866a 0x50a1c6c431060a 0x95207fc0ff0206) (w 0x1eec3d041038476 0x7c416782ea8f43 0x10602081d28f77 0x96c12a809f044d)) (q (w 0x24ee03b893a935f 0x172020c04103ad 0x9524d8c37d0716 0x75a4d9c9af054e) (w 0xdb24dac1850302 0x255a4afc95f135a 0xd243b449578606 0x11941ac49b78606))))))) (q (q (q (q (q (q (w 0xf3419784f69373 0x16062a68580865f 0x29410784c70485 0x16d408582a10a1a) (w 0x29615c85370ace 0x1a0a21ac2fb0869 0xf1c323468385f2 0x123621f848c8c8f)) (q (w 0x190a451c43d1145 0x34c4a8464380e2 0x169617b85a492a3 0x25e2326c0110c99) (w 0xc1c3b3497982b6 0xcbe1f4832e8ecf 0xbf242ec00510b9 0xc49d42fd8872))) (q (q (w 0x26463fe89909277 0x21f24dcc1531371 0xc0c340487d82b6 0x21400180868d03) (w 0x21e0af864c810b 0x22e21f4c3e911d5 0x1fc495464d82b6 0xb8e0f682e29173)) (q (w 0x25b2495c82912bd 0x7fc4c0495f8d6e 0x26ee15f880692db 0x26f601484490d4d) (w 0x26fe13a82cb05d5 0x6c40d049c192d6 0xbaa4e1c1d30082 0xc0c40449c584ea)))) (q (q (q (w 0x89c0028176938f 0x272611c89b302ef 0x272e21e843f095d 0x131228bc517095d) (w 0x25324e6c4c7071e 0x1fbc04149cf897e 0x5bc0b287f493a3 0x275600f825a93a7)) (q (w 0x26424e3c9c708dd 0x88c12e49d782de 0x14824edc0c913b3 0x275c12d49dd8092) (w 0x113c3c3847093bf 0x115c18787dc88e3 0x25540b6814293c3 0x324067893893c7))) (q (q (w 0x1f403b856c93cb 0x27a603e881493cf 0x95a4f5c21904a9 0x24e24f6c4f30476) (w 0x259c00689ef8022 0x259e0f881f702be 0x1f524b9c97308a9 0x278c4f287c10192)) (q (w 0x1f623eac85f00fe 0x14ca1afc4ad06be 0x59412a49e586fa 0xb0c160896a93e3) (w 0x27d610082d293e7 0x260e005809d1305 0x1322415c2051055 0x259246dc8db02fa))))) (q (q (q (q (w 0x27e63a089f78022 0x440a449fb8a02 0x27f621d8007001a 0x21a4ffc16f08e1) (w 0x440a14a01842e 0x28160af800d1407 0x1cc246cc1f111b1 0x1cba30dc61b081e)) (q (w 0x211a503c619081e 0xda2423c46d066a 0xdb2471c8e305ea 0x3ac2944a098052) (w 0x9c12d40ed81da 0x132401282569417 0x280412b44c98442 0x1152506c02502d2))) (q (q (w 0xf2406c4a0f886a 0x275601089d49423 0x284e1f283f701b1 0x1376110821709b9) (w 0x87c156809d04ad 0x271e4e38358942b 0x95250bc0cd04ad 0x5ac5004a1982de)) (q (w 0x26aa50dc25704b6 0x2876232867b8cf6 0x13da50fc4c71165 0x1de2510c4f30cee) (w 0x1de613483db016e 0x288e13c828313f9 0x4400680070029 0x1c0a24a258e72)))) (q (q (q (w 0x1c3284a278022 0x28a63838011001a 0x13ca515c20505d5 0x10ac27a4a2d894e) (w 0x126c3a34a2f8a3a 0x3bc3084a31893e 0x28d608a878d1467 0x28b61758a2d145d)) (q (w 0x110426784d713ed 0xbac1008a2b145a 0x4427c896493ef 0xb3c270874312cb) (w 0x13ca515c9f70596 0x28ac4fb84650a26 0x133e26784f28a27 0x144a4fbc0fb1465))) (q (q (w 0x4c2cb4a2b85ca 0x13bc2528009001e 0x13e421e84eb08c6 0x28b417484ae945b) (w 0x2652515c5131456 0x215427884d50a32 0x12240af843f090e 0x144c144828f1456)) (q (w 0x118c17284a48a33 0x57c42a851909d6 0x28ac21f8489090e 0x1296289828f0512) (w 0x2592289c33d0b61 0x17aa28cc43f0912 0x1a824b2c0bd0166 0x269a515c68d0322)))))) (q (q (q (q (q (w 0x17f24d3c0030012 0x1c3a516c0f501f6 0x12643824a2f8932 0x28de07886049467) (w 0x1aca517ca2f0ea5 0x28e62f08625016a 0x25942ef80b50d2d 0x28f651884269477)) (q (w 0x12cc51fc37d145d 0x15e2520c4f905d2 0x1cd40068011000e 0x290428b82ea9487) (w 0x290624d87528a2f 0x145c0fe842709f2 0x27264e488948a2f 0x12ca522c49b0e55))) (q (q (w 0x2f41244a478702 0x292e07788d69493 0xb72526c3b70f29 0x70c1244a4f84c6) (w 0x14fc2b3852d0546 0x15442d341c38a7a 0x13361178213099a 0x1546220843d09e1)) (q (w 0x79641a81e50da9 0x169e3ab87930da5 0x1c2a29dc53b0f25 0x2552528c4a10936) (w 0x56442b49558082 0x1886310840090af 0x294e07d80590229 0x11c22cfc59f0909)))) (q (q (q (w 0x229252ac44f136a 0x1b44014a578676 0x296e2d7881694b3 0x205a52ec07703a9) (w 0xd143414a5f80fa 0x298e22c84f294c3 0xfcc23683830961 0x299627984f510aa)) (q (w 0x166a533c3f709e9 0x204416f459b8a8a 0x6c41ac48118a1e 0x1c7c3e58a698f36) (w 0x7d432a4a6b8886 0x102c4194a6d83f6 0x10341c94a6f87aa 0x14a420084030b0a))) (q (q (w 0x2e405d803908f2 0x163c43a878d0546 0xe607d876d0aca 0xd6427b84d110f9) (w 0x1ed40ed87cb14c6 0x15bc16e82df04be 0x125c38f871b0072 0x1b8c32986e1091e)) (q (w 0x1b2c15a85070d2e 0x18bc27f87150e3a 0xe1a05cc6b30e42 0x29ac0ea40bb824a) (w 0x125c38e452983b6 0x112c4e647cb8e36 0x11d40ec84030a16 0xa8c1b6818b08f2))))) (q (q (q (q (w 0x163c2da80bb06fa 0xad42b785710aca 0x1fc247871f0e2a 0x1ed223cc4990e06) (w 0x11e416e82df0a52 0x123c24c870300fe 0x1c7436582b50a0e 0x143c23b840088f3)) (q (w 0x103c092860e88ef 0x1f2c27f84788a53 0x11e639080b90d66 0x243a3dac60101bd) (w 0x21f608a82a300a6 0x139a340c3710d01 0x11ec391850f14de 0x12cc258845708b2))) (q (q (w 0xe42d585b306fa 0x126438186530dc2 0x1c7c0fe84970e36 0x183a01cc71d091e) (w 0x1c8a487c2b90266 0x12cc2f5845904d2 0x243c01c837d026e 0x1c0c38f871b03fa)) (q (w 0x1a5c24c848f092e 0x14c443e40398e3a 0xdf443945318a86 0x13fc01c87148e37) (w 0x18bc23c86b30073 0xa2427a47238e42 0x4ac391490f89a6 0x49c05c447988f2)))) (q (q (q (w 0x49427f83868e47 0xb742b785650542 0x1a5c39185eb04c6 0x1b2c15a8479041e) (w 0x2e639080b90d66 0x1c84359862f0072 0x8e411b87c28073 0xe409580b888f3)) (q (w 0x1db42b2887c8073 0xe427c87248173 0x17ae01086a68073 0x1c7234bc1070861) (w 0xe439046a7891e 0x1c8e27c87208073 0x1c724e6c4631301 0xe433c8a6b8936))) (q (q (w 0x1ffc1ad830c8073 0x4a42e54a6f8962 0x214c38f4a7183c2 0x18ba429c47b08fa) (w 0xed45374a739476 0x29d61be84b294df 0xa8a53bc18b0575 0x163c2da8a7988ee)) (q (w 0x29ee2b785710aca 0x1c742ca833d1149 0x229635980fb0a62 0x12c4259848b1125) (w 0x224c1c283889127 0x94432384c4870b 0x29f605788748713 0x29fe029818b0fbd))))))))) (q (q (q (q (q (q (q (q (w 0x954020898d1235 0x264a540c16f126a 0xa8a541c9910476 0x29fe07d878d14fe) (w 0x159443a867d0541 0x3ec16f856f0eda 0xefe02083be8cfb 0x1d14267833711bd)) (q (w 0x11b419b84f48e8b 0x21f246fc8cb09ae 0x8f412a487d81f6 0x97c5404a858472) (w 0xad446482dd03b6 0xdf403f8a5a950f 0x2ec53b87de94b7 0x29de01c86cb0d66))) (q (q (w 0x25444b984bf04b9 0x296c53b807300f2 0x13fc38a8a7f0c5e 0x15943b6816f056a) (w 0xe43658a870ade 0xe1a4a8c6e30d66 0x18bc15188570246 0x10443e818b0342)) (q (w 0x76c38a8a8103a6 0x1c6418b895109fe 0x1db42b2872102de 0x1b8c01c8a870ade) (w 0x1c9436582b50f96 0x49431743878d66 0x1c542078a7f0c1e 0xe1c38f84ff1072)))) (q (q (q (w 0x15942da871d0e42 0x2a1c2b785710eda 0x1c9415a86e30f96 0x19e401c86cb0d66) (w 0x3ec05d862e870f 0x1f2e35984ff0e2a 0x1e321c3ca6b070d 0x4c42e5487d80ce)) (q (w 0x11f438f495194a6 0x133413c850b14da 0xa840ed80950cfa 0x2e42da840d10ea) (w 0x15c453d876d0aca 0x138415a82450ade 0x25635980fb0072 0xfcc33a83550649))) (q (q (w 0x131c53284f510aa 0x214c4cd850b02ca 0x24ba38cc6e30e32 0xa8c150818f0456) (w 0x19404b88c290a7 0x14bc3c6887500c2 0x100c20688530ad2 0x1c64381833d114a)) (q (w 0x2e429885b30b2a 0x2a1c0ed825f02f6 0x3ec04a88c905ba 0x1b8c32987170dc2) (w 0x1acc39282b5048a 0xe438e83870d96 0x19605d86b280c3 0x25615a852914f5))))) (q (q (q (q (w 0x150409084d30711 0x7540cc80450caa 0x25544f1816500e6 0x76c12f84330b82) (w 0x25446482dd150e 0x1414030862f00ca 0x1acc39282b50dc6 0x1c7401c83870d96)) (q (w 0x103c2b540618e2a 0x25441c5860f0962 0x14bc2d9871f0b96 0x15940ed81e303c2) (w 0x3ec15182bb0ad2 0x1f2c2824065856a 0x1943178a710576 0x1c5403086790322))) (q (q (w 0x1c7439286cb0d66 0x26ba030c723126e 0x7f444a406582ca 0x1d1a04ac27f08b2) (w 0x85205cc78b0fee 0xbcc1e240bb8ab2 0x26405d42ef85de 0x1f44c340998282)) (q (w 0x9840f482e08177 0xe1e02c879e84c3 0x6ce0dc81b30f35 0xe1a1c4c07d03b1) (w 0x123c396438783c2 0x103602988f08717 0x14a624c848f0e19 0x14c634f84590d45)))) (q (q (q (w 0x7522acc3b909b9 0x177a0f9c19703e6 0x178a2b5c81911fe 0x17622e5c819107a) (w 0x183e1de8a3b016e 0x17a4329c4990be5 0x7e40b281d68cab 0x57c0068a2683f3)) (q (w 0x1b8e24484b08cf3 0x81e1018207010d 0x1c0e25084950e19 0x17562ea82650b85) (w 0x1d7238bc14304a9 0x1cb238cc617057e 0x1faa391c61701e2 0x6f416f47258a86))) (q (q (w 0x1db42b3856f0546 0x3d430641bd8a7a 0x5ac4d7478b8e0a 0x7040e282ba8f37) (w 0xad407d81bd0f1a 0x71622c84f6837b 0x1c5638a80bd0d31 0x1f2e17d82f50899)) (q (w 0x6fe29f81bf0abd 0x26ba2afca011129 0x51c38b47f78302 0x206626e84f48e2f) (w 0x15b241ec33d0c29 0x5cc0a44853817e 0x134c27a48a58866 0x11f4386428b8516)))))) (q (q (q (q (q (w 0x99438848c38e16 0x134c27948ff8d2a 0x12be0dc84ae925f 0x165249bc1ad0cf1) (w 0x294c2e447258e4a 0x3bc40249518c5a 0x1af40c8875092ab 0x1b0c3c6863e930f)) (q (w 0x24c1d584cc9337 0x42c30584830a1a 0x14dc2b387c50b6a 0xae402c87eb0a7a) (w 0x1c4c03387ea8127 0x2a144d740678c3a 0x1c4c461850e8757 0x182e3a18086899b))) (q (q (w 0x1641b1830f0cdd 0xf3a337c1bb0b9e 0x266c3994a27876e 0x130433488b29337) (w 0x111c2624669896e 0x13a4226444789e6 0x11244d54a53879a 0x111c25a8a530792)) (q (w 0x111e33482571346 0x294e12883c908a9 0x294c12d844907a5 0x12fc25c88b309e6) (w 0xbaa1e9c669088e 0x12c2223c201095e 0x12be376857f06aa 0x1712334c90707a1)))) (q (q (q (w 0x44c02c85cd01f6 0x3540a44a53822e 0x112425940cd819a 0xc644a3866894b7) (w 0x7ac530857e8cd3 0x241c3bd89a9115a 0x110c18c894711c2 0x110c334477b88e2)) (q (w 0x252c50489448cd3 0x5543cd49079076 0x251616089f88f37 0x9fc3fe89f50abd) (w 0x5540b589b28abf 0x251e13d820505d6 0x252e13d81551439 0x280a4d4c31907a1))) (q (q (w 0x280e006815f000e 0x95444a817d05d5 0x287617b87809413 0xd621e9c27f07a5) (w 0x8160a9820508ba 0x250a530c3550f21 0xf2428d4a659106 0x28741b7451b804e)) (q (w 0x15ee05f857a943b 0x26ba535c4591355 0x26ba536c7fd1326 0x18420bbc89502ee) (w 0x113a538c87f10ea 0x206a0b5c16b030a 0xd1438b481b82a6 0x20e4396434585ee))))) (q (q (q (q (w 0x93c3f6814e94ef 0x1d4090414f8192 0x279e03f89e694f7 0x183a0f2c1bb03c9) (w 0xc1c18b460f848a 0x27b613c89ec862f 0x2524c1c09f1305 0xc04340409588ca)) (q (w 0x1a06252894a8603 0x166a3fac9cb0fe9 0xc144e6459b886e 0x53e067814e9297) (w 0xe12449c15b1125 0x9fc33d438582b6 0x264e3fe89928cf7 0x14ea4e6c7fd1505))) (q (q (w 0xbfc4a5453b856a 0x29be4e58a6e9297 0x5121c2c2030709 0x165a53fc0cf0192) (w 0x6c433c40fd81fa 0x55413d87f68cf3 0xdf433747f792fe 0x10d45188a510be6)) (q (w 0x1f4c3184a838936 0x1f4e28084ff0c4a 0x462543c5010b89 0x1642078363121a) (w 0x1cac35d83db016a 0x1c2c3a8871d0c6e 0x17cc30a85cf0eae 0x125427f85010eaa)))) (q (q (q (w 0x290409584a10936 0xd8e09b81390266 0xd8c27c812b0c75 0xdf41ed866e921b) (w 0x29443aa85f30e3a 0x6ec40084351462 0x4ac09c81370936 0xd8e1b184f9121a)) (q (w 0x24a337c2b910d5 0xf545354093881e 0x200431b871d1506 0x28c424d81370376) (w 0x243609583630272 0x1aec39580ef0125 0x1d5c31b86150b9e 0x1384122849b09fe))) (q (q (w 0x243428081390266 0x243427c83630256 0xd8e4d286b28127 0x181230ec0f50c39) (w 0x1faa359c6b5081e 0x1cbc30c890d80b2 0x25124d2c63b0ba6 0x61433d49458586)) (q (w 0x3d4411467b82aa 0x440a189729507 0x2a260af8007001a 0x1c7638e83db0be5) (w 0x362545c1f70d0d 0xa9404f81d113aa 0x1a1c0b2825504b6 0x4dc099812b05aa))))))) (q (q (q (q (q (q (w 0x2a2c175815302aa 0x1c32545c27b0126 0x1d263b28749093a 0x18e2546c5431469) (w 0x1c7c2fa85bf0a56 0x10d44ff86868b7f 0x1a1e54580930172 0x26ce0b78a851365)) (q (w 0x2a2e0b787ed1501 0x1d2a4c7c98f0c6d 0x1d3a3a5c753092e 0x1fd23a7c757092e) (w 0x16a425949c7938e 0x20c1a4837d10c2 0x140c24582ad007e 0x7544e9816d0496))) (q (q (w 0x27144b5819703a6 0x4e4095882b0f86 0x16da01fc1fd1396 0x624041886106fa) (w 0x119c1528253131a 0x1fec1ac81d30082 0xb0c4f989b302ca 0x4e4095803f05ca)) (q (w 0x25320c4c1fd1396 0x6c4041864d086a 0x74c0eb80410fde 0x2184203899484a7) (w 0x16a417f83050ffe 0x272c1be84b30bfe 0x94c0b7874a854b 0x4e441589c512d6)))) (q (q (q (w 0x4ac21381fd1396 0x271a129c6870126 0xb0e40e87f50372 0x62412982e51366) (w 0x1a1c099842703fa 0x12fc12a41898126 0x2e44ff825382de 0x62421382e903ee)) (q (w 0x19bc30a42ff8126 0x123c3ab86bb0be6 0x19bc30b44678d4e 0x1d7438f86bd0bea) (w 0x53c3ed813308ce 0x9ec4ff84bf04ba 0x2a040c581a104fa 0x5bc3f681d30082))) (q (q (w 0x140421382ff0172 0x1f0a0a7c1890126 0xefa13ec1fd0586 0xb0e1ac89c70302) (w 0xbfe35d84970d71 0x119e30984970c29 0x19be39484970e55 0x242c4c78a8d0b71)) (q (w 0x14c233840f0256 0xbfc099866f0e9e 0x11ec0d889c303aa 0x7f427f82c30c9a) (w 0x53c0498501084e 0x27644b841b18312 0x273c12e446794fe 0x7f40b781d7131a))))) (q (q (q (q (w 0x23c23389d10d0f 0x1040eb84b10342 0x5bc4e181d30fda 0x6c4280842703fa) (w 0x53e0c4814f0126 0x1f0c13e82cd0585 0x626280842703fa 0xdaa0d8c0590b9d)) (q (w 0x55403242cd8396 0x19a40c0877a80cb 0x1cba0c0c8e11286 0x124c38746698a06) (w 0x53c05c84350302 0x290421341818eb2 0x1ae613d879a8d4f 0xae43bdc0ef0541))) (q (q (w 0x18c42078a828f37 0x20ae31286370bfa 0x2a0425f81f708e1 0x11c60b787ed04aa) (w 0x10425f80cd04b9 0x11c413d82e913fe 0x53c0c0880102de 0x20ac31c41818172)) (q (w 0x1d74249871288e3 0x9ec0fb8a809057 0x1afc4aa875292e3 0x1f1c02e49558c32) (w 0x21823e3c0531362 0x26c619d898f8632 0x1f1443c84010e1e 0x1cbc29e840f01e2)))) (q (q (q (w 0x18643a9863b134a 0x140c09581390ec2 0x4cc0a78181147a 0xe5c4c0472f884e) (w 0x14f42b38954934b 0x1afc31d80ef022a 0x29924aac7610c32 0x10d4528831906fa)) (q (w 0x4e43e389549367 0x60451e814f0256 0x1cbe099872f084e 0x104c20a83170619) (w 0x55413d881a92ab 0x181448685c49037 0x263c4a8490d8d6a 0x1884297833b067a))) (q (q (w 0x1f4c516840f0ad2 0x18dc31881910572 0x1f4e31285fd0c7e 0x22ac20089b10d61) (w 0x2434078853d0f8a 0x1ad435986050d76 0x15242ab46b38d86 0xd3c11a8213090a)) (q (w 0x29c287850d031a 0x103c151810d0216 0x18542f982b90f36 0x42e24d80a78eae) (w 0x1ccc39588050c21 0x159c2da89f70216 0x1acc51a853d0a6e 0x4dc09c87c70fa6)))))) (q (q (q (q (q (w 0x4ac21384a3048a 0x28f428084ff0266 0x42e0c0814f0e5e 0x27c20c6c4990e11) (w 0xfc17289f3054e 0x60408581fd1396 0x1fdc4d28932807f 0x5b412782a50f7e)) (q (w 0xb0c13e89c30916 0x206c3fa89cb0a0a 0x53c0c0810b03fa 0x9ec032403f807e) (w 0xfe099803e80cb 0xc341cc8a270989 0x1efc4bf84b30f2e 0x122c4e1824f0496))) (q (q (w 0x10cc161827b0c9a 0x53c01f85010312 0x42c0fe89cb0376 0x4ac041403f8302) (w 0x10d44a1894d0313 0x8d61d088ee8427 0x1a1c23381450106 0x19e4258808f0426)) (q (w 0x25c4540827512d6 0x74c3f681d70082 0x7f44e5803f02de 0xfe0a781810216) (w 0xe4444a410b89fa 0x6060c5829e829f 0x18c2109c4f913f1 0x25aa125ca2d13ee)))) (q (q (q (w 0x272c4df84f900ca 0x2e451e81fd12f2 0x27fa085c03f0216 0x13e427e843500ca) (w 0x19601f810b1002 0x13e409581391365 0x42c03284270126 0xd9c0c44093807e)) (q (w 0x75c3718023011e 0x26fc4b584550082 0x10f404981fd02de 0x13e428b8947086a) (w 0xfe01f810b00ca 0x285a032c1650081 0x217c49c408f8446 0x42e06188528127))) (q (q (w 0x62626284f91499 0x1b4a127c4fd0ec1 0x23b213ec6d1092e 0x1a443242a58092) (w 0x15e424b8014854f 0x1960fd80648587 0xc0c18583551099 0x74a1a7c79106d2)) (q (w 0xa8a1c8c1fb02ca 0x6343a344678566 0x145e0d18162831b 0x1c2a2a4c0530fd5) (w 0x6360c68497093a 0x127631a84970c6d 0xdb20c4c189142d 0x49408445798702))))) (q (q (q (q (w 0x19e60c882ba8c9b 0x2152343c66d06dd 0x60c10646b38682 0x1b8e0b68a5e8da3) (w 0x2232384c5010e41 0x1fc049472f8692 0x268c4c288a28127 0xdb23a3c1331356)) (q (w 0x245409d47978086 0xf8e1f188ea8f7f 0x1f1e17a82f706d1 0x1f4e17c82f50799) (w 0x1fd60ed81d50661 0x1c5c12e80c30531 0x5440548143028e 0x16dc21e88f48fef))) (q (q (w 0x1f6421e85fe8b6f 0x12b23ecc35b0bff 0x242a429c43d087e 0x1c1430686b1081e) (w 0x219620b895490ab 0x250a359c2f70d65 0xc6448288b50292 0x215646188549157)) (q (w 0xf44260844904b9 0xe5c08348eb879e 0xbdc1a08850872f 0x23be07180d691db) (w 0x1bb2482c60f14e5 0x1d02376c57f06a6 0x1054209830d09fe 0x23e606588f8882b)))) (q (q (q (w 0x20e2486c3db0ee9 0x131c4034933857e 0x251e27b84f104be 0x1b0a46ec85311b9) (w 0x181435d86bd1266 0x25360be89b89267 0xf9444583990af9 0xebc1dc84c49117)) (q (w 0xe6384803892a3 0xf32384c34906dd 0x1bd418649558656 0x1ec09049718e7a) (w 0x25e6528842680f7 0x91443d89bd03b2 0xe2e1c5872a92ff 0xb842b7858f07fe))) (q (q (w 0x102c2e5897f0fea 0x26f40ec892c8feb 0xf4427c887b11d6 0x1f7c3818426925b) (w 0xf443fa892d124a 0xebc214830b071e 0x1b22381c4f9079e 0x1c0c3fac6d30932)) (q (w 0x163c1ff8a448e07 0x1c6416c492d8ade 0x1b5216cc92d0f06 0x181c36986db1046) (w 0x109c0f282d90d56 0x97c47589bd0fc2 0x1c0c45084f509e2 0x42400180450646)))))))) (q (q (q (q (q (q (q (w 0xf441c783a1096e 0x47408d8985079e 0x49409381290256 0x3a428084f90816) (w 0x64415a86208213 0x17342eb85c5067a 0x109c0f085c90b9e 0x1a3a08dc1db03aa)) (q (w 0x208c351411d8b96 0x79635486a10c06 0x1d5c38989990e65 0x426216810885b3) (w 0x3d4213811b0cf1 0x24e432580150f52 0x24f432481450b46 0x34608f80cb01a2))) (q (q (w 0x168e32884990029 0xf4409083a10046 0x140427c80d1079e 0x42420581290256) (w 0x62c3cc40d1824a 0x12c402581db05c2 0x10b444c835d06a6 0x202c17045cb8fca)) (q (w 0x2544020820f03b6 0xebc1e684450b52 0x26d423785cb0852 0x10b4429887b130a) (w 0x25e4222c4f90fca 0x1ac424c86ba8b97 0x172e28085cb0cf3 0x60230ec61d0e65)))) (q (q (q (w 0x606121804b041e 0x10a4056835d06a6 0x1440c040ad8016 0x2b418483bb068e) (w 0x1464da81f5001a 0x12a056c353068d 0x14410581b5035a 0x143c23d84b1030a)) (q (w 0x15bc2b885650b6a 0x187440382dd098e 0x21ec056840b0fca 0x15ac2e5867910a6) (w 0x140427c82d1085a 0x124c3a84051852a 0x16d426681818a52 0x102c3f282dd0ae2))) (q (q (w 0x181417186bc8487 0x1ad435d85c50d86 0x15ac0288243052b 0x13e4069811f0fea) (w 0x4ac09381290a02 0x90e528800080a3 0x13e44c280510f7a 0xb46320818c80a3)) (q (w 0x1442a8842d09f2 0x832171c10901a2 0x12c0ea8829036a 0x15942b782dc836b) (w 0x29dc39543478546 0xff407a883c86bb 0x15c42c785b506ba 0xf341c782dd0ade))))) (q (q (q (q (w 0xd1c224878b0c3a 0xa4c0bc84d309e2 0x62c0cc854102fe 0x1f9400187e1036a) (w 0x136026810c836b 0x62c0c8804b0c2a 0x185a1ddc7e5068e 0xd7407a86151072)) (q (w 0x14dc2da83bb0c3a 0x419882db0ae2 0xa5409487e5036a 0x123c2fa40018252) (w 0x413181b58be6 0x140420582e3124a 0x49c27c8985015a 0x42406880510256))) (q (q (w 0x14e4026804a8003 0x266431085950316 0x1b6c07a82b9067a 0x1b3430386d30d92) (w 0x13e420580010d56 0x34408480ad0a02 0x1cc12140018256 0x34427c89850002)) (q (w 0xc8c47584f08003 0x34c1e783d1096e 0xc08480510002 0x627c898501a2) (w 0xb64025c3ff06b9 0x2026c5b50f8a 0x26f445a4001824a 0x115444c884c80a3)))) (q (q (q (w 0xf341d784bd0852 0x2b642984f9130a 0x2264426831f0b45 0xf3c1d083af0852) (w 0x34642984f9130a 0x234084c9c30961 0x9c4bc88170106 0x140400080ad01a2)) (q (w 0x13e4429887b00a2 0x13e442982d1085a 0x124c30b40ad885a 0x14f42da80a510aa) (w 0x20ac3ed8a7113ee 0x2544017879509be 0xf3c057891b098a 0x50c19183a10896))) (q (q (w 0x102c40b88b5134e 0x140400084f9130a 0xbe0568801015a 0x52a052c1810d61) (w 0x68c21c858302f6 0xea41c988c90462 0xb64068c2dd0a1a 0xa84151809b0282)) (q (w 0x1f142da804d0ade 0x28d429e876d0ace 0x2943f287e313ee 0xf420a0c4f90a02) (w 0x20c0a5c023003e 0x14c0a087f50272 0x102c1de80a5005e 0xbe05680010a02)))))) (q (q (q (q (q (w 0x1db4395887d0e15 0xb7c15d856f0322 0x261c13183468463 0x20d40f181350bea) (w 0x11c44fb81e50462 0x251c0288817084e 0x126438941e58fca 0x7960f282318eae)) (q (w 0x1b6c121c47d12f9 0x181c36686d30d92 0x266430a42958daa 0xa8c15c860d0c22) (w 0x29c429e85670f8a 0x90c31c42d193ee 0x18c431686370bfa 0x2bc0c582d08487))) (q (q (w 0xe8417483cf03aa 0x269c028814309ee 0x90c4008501102e 0x13e40f282951056) (w 0x26c06840518a02 0xa8c02682a1027e 0x15bc2da85670fca 0x28d4068c53d0eda)) (q (w 0x266a09fc24313ee 0x50e30e82d90b22 0x20c09c8295027e 0xef402880530296) (w 0xbc052850109f2 0x1404000840b015a 0x23240c5811a805f 0x1db42b3856f0546)))) (q (q (q (w 0x22c42ea40518a7a 0x174213844511fe 0x4142058051146a 0x1f943f189f70a02) (w 0x155421440ad89f2 0xd1c1d781058316 0x2b409a856b110e 0x13e43f287e313ee)) (q (w 0x672056c00b0a02 0x155425881ad03fa 0x221c1d784291132 0x46e005842d026e) (w 0x46c3fa80ad0461 0x2042056c50109f2 0x14f43b685b50ade 0x13e43f287e3146a))) (q (q (w 0x7f44de80408237 0x4e406b808507a2 0x2160058003026e 0x2143fa811b0285) (w 0x140420580ad00a6 0x10b427c885310f6 0xf4447784f4810b 0x19044478323096e)) (q (w 0x19e2056c85309f2 0x13e44c280ad010a 0xc2808001085a 0x1752042c02f0016) (w 0x15c416e88ff00b6 0x2bc1e7838f009a 0x1f944fb805114e2 0xe3c0268570815b))))) (q (q (q (q (w 0x4d42b5888705ba 0xef43f28141015a 0x90c4fb850109f2 0x1341ff8820815b) (w 0x16cc025404d8f8a 0xa8c2b485650b26 0x183402d85bc8097 0x14f451a804b0572)) (q (w 0x10a42aa818b009a 0x4e4443838f075e 0x102c05687f5026e 0x27dc005850109f2) (w 0xe3c44340ad8486 0x1fd429e8137009a 0x2b40298141146a 0x102c1de824313ee))) (q (q (w 0x13e4118800b09f2 0x26f4412804a815b 0x2bc1e783d1071e 0x14402e8a71084e) (w 0x1463f2824313ee 0xe3c1d781050095 0x14409a88870097 0xef43f2813f128e)) (q (w 0x2c28084f90816 0x14612189f7015a 0x28d4020805d084d 0x13c44de853d05d2) (w 0x12dc1e8804d09ea 0x4e444380d7071e 0x2c00184f9026e 0x142026c24313ee)))) (q (q (q (w 0x13414a813f00a6 0x2b427c840b077a 0x21405284f91056 0xbe0008501005e) (w 0xf4426085a904b9 0x144c32c404d879e 0x3542b680150ca2 0x269c12e4015815e)) (q (w 0xf3c3d084c100a3 0x5647983bd002a 0x109c0c880a70e55 0x1eb409d408593ee) (w 0x21403282a708de 0x62c29b85670b6a 0x1f8c53882d10a7a 0x13e402680af018e))) (q (q (w 0x2162518015048a 0xe1445980c70275 0xc8c00684b707a2 0x19044678465111e) (w 0x214c43d80031116 0x1cca052c42d09f2 0x18fc3ab87130a26 0x2940268085015e)) (q (w 0x13e44c2885310f6 0x40178015085a 0x12c1e740858816 0x14c0688a71015e) (w 0x102c1de87e5027e 0x90c4fb850109f2 0x22cc25c87468097 0x12c14a803f07a6))))))) (q (q (q (q (q (q (w 0x12e205801509f2 0x109c26087b70645 0x2bc03383cf07a2 0xcf42ca85b10a86) (w 0x1c4c399861d05b2 0x214025863f0eae 0x420580150006 0x5601784f9130a)) (q (w 0x189402680af0225 0x354028404b8a02 0x29444786490982 0x13e443d804b0c82) (w 0x140435b88f3085a 0x142450f803e8097 0x1af4499847d0d56 0x163c2a185b30096))) (q (q (w 0x181407888790b2a 0x1ad435886bb0d86 0x102c01780150c4a 0x13e44c280010a02) (w 0x244c18b818c802b 0x13e4017c42d10a6 0x98c29d404b802a 0x172436485e903da)) (q (w 0x60434a88c30e1a 0x4cc09781310816 0xffa026c04b002a 0x134415405181f6) (w 0x140433c84f90096 0x21d42c880508097 0x25c42478738809b 0x9cc29d4067922a)))) (q (q (q (w 0x1c4436485e903da 0x216461870d0b92 0x1d543a882b50299 0x15bc32f87370da6) (w 0x1db4179833d0b6a 0x21d402685b10a7a 0x171c15a8838814b 0x16cc45885cf0ba2)) (q (w 0x1442ca858f0a86 0x29405783cf071e 0x146042838b01f6 0x7b429d825f0cf9) (w 0x1c142e486c9056a 0x169a042c8c30e1a 0x1b4c3a885cf03da 0x16c43b6833d0ade))) (q (q (w 0xcbc057825f10ea 0x2bc4a440a5879e 0xe3c25b804d09e2 0x2141c584f9014a) (w 0x1f6c033832700a2 0x10b4099812f0262 0x12c210841d0816 0x13e40008015005e)) (q (w 0x5427c802f1056 0x621585010cf2 0x5607a82b90c41 0x1264378402f867a) (w 0x1dc2000c0010dbe 0x2282025ca4f0166 0x28cc395404d89a6 0x19e12f848080a3))))) (q (q (q (q (w 0x1c2a042c3570cc1 0x892052c5290302 0x154442d40a7813e 0x3462b08112815b) (w 0x22a2082c7850da9 0x60c3a2411b875e 0x5063238256827f 0x4447811b0d09)) (q (w 0x1c4424c87548237 0x97c107880c8287 0x5360b7893504ba 0x193a0f2c01f12f5) (w 0xdf4258832506aa 0x46e421811a844b 0x188a121c1330c31 0x1aca14aca3b120a))) (q (q (w 0xf941be88e310a6 0xb460dc84b0854f 0xb6610084cb085e 0x1312171c21b0c15) (w 0xb6417181418282 0x138413f84f308ca 0x103c00a42d989fe 0xba60148a0a802b)) (q (w 0xc4ae431f86da 0x1882191c9a1064a 0x7419c432781ea 0x157c4e443318046) (w 0xd1e4218430867b 0x1f1c15388431065 0xd764a5837d0e36 0xa3e147828912d5)))) (q (q (q (w 0xe160e985eb03a9 0xe4e0898875146d 0x1f4c4ca80850851 0x3c433486be8777) (w 0x52c45543cd81de 0xa4e11f82928297 0x262a1e8c12b0dad 0x22fa1e9c459129a)) (q (w 0x10c21fec78d0ede 0x13d21ffc99d06ce 0x25ca20ec2790206 0x2a040d681e5086a) (w 0x283a0f2c16f126a 0x93a0b9c173063a 0x1ac1b6424f857e 0x35606a868a8843))) (q (q (w 0x13dc27a846311cd 0x111607781148857 0x174a225c1ed0eb1 0x40c531447183fe) (w 0x2c06c410384f2 0xe7c440447d8006 0x120623184b2873f 0x21ca25bc4d51141)) (q (w 0x27e20dbc8af036e 0xfa143c28d050e 0x1cc460428d9356 0x133613b89f88983) (w 0x115226fc077028d 0xaac090450982de 0x144e1be81b68557 0x27ba294c5910805)))))) (q (q (q (q (q (w 0x1eaa29cc00d000e 0x20cc20b84f907c6 0xb340cf43e38aa2 0x67e0d682a50692) (w 0x684001807713b9 0x256c3c8419d833a 0x118c33942cd8f8e 0x12c443984b3090e)) (q (w 0xc8c28e453b8f8e 0x118c22c84a709d6 0x13da29dc53b0f8e 0x11643e5454191f6) (w 0x6a40d382a28aa3 0x4762b5811c834f 0x6a6457844101bd 0x226a2aac7cb1139))) (q (q (w 0x157e23287c9086a 0x158607d85290f19 0x122445084b70351 0x157c22c87cb1452) (w 0x196a0d4c8a109ae 0x340038487116e 0x6dc45789fd0022 0x110426b81a9103e)) (q (w 0x12dc22c87cb0abe 0x144427841a99142 0x119428c4489895a 0x119410944b78912) (w 0x7d451e42138912 0x84e25b84b10426 0x14ea25bc3231065 0x13d411e84fb07c6)))) (q (q (q (w 0x6a4244821309ae 0xe4c35a41a98f8e 0xdf40d4421394e2 0xe4e00186868353) (w 0xa41f1c0030e11 0x33c41d448991d2 0x13e43874511800a 0x14ee05989168a33)) (q (w 0xcae44e832b0899 0x11361ed80b50781 0xcfe19f85810329 0x1fec0b280410105) (w 0x160607888d68abf 0x24ba11ec23d0cfd 0xa4c27b42898512 0xd9c228429389e2))) (q (q (w 0x2602278c1d70966 0x160e3d5841b08b6 0x12b40ed84570eed 0x19dc0e245918962) (w 0x5d41b6459394c6 0x143c23984008b2b 0xb24163896a8b47 0xb261a98368858f)) (q (w 0x169e2b785ab10ed 0x16922d5c8511065 0xcb61b5836d065a 0x105c39687230801) (w 0x169629e87c50816 0x16f644883e50235 0x22c00e80e70061 0xce4229836d02fe))))) (q (q (q (q (w 0xfcc22f831309ee 0x1d5c2078614803b 0x1b0413286aa8063 0x1a94478863a8117) (w 0x1cb407d86bc81cf 0xce63d3879a82ff 0x26b21f9c16513e5 0x11603f8841008a)) (q (w 0x1e3c495819b0339 0x9e43ea8003008a 0x1160ac815500fe 0x13cc0aa833708d9) (w 0xe9c1ca419d94da 0x1c821cac3c3078a 0xfc40e243a78efe 0x98c13285f70ebe))) (q (q (w 0x117e37c874104be 0x1d0405780bd074d 0x17262478752874f 0x172e13180b30fe1) (w 0x29ba2eac07f01cd 0x299c06c45eb87f2 0x614020461d87ca 0x93410b82211442)) (q (w 0xcdc40c462184a2 0x884510846d060a 0x7d40434647842e 0x85c1c881d30c9f) (w 0x15641c684dc8723 0x191c0f283e509ea 0x3c10b8221010e 0x66c12687fd0722)))) (q (q (q (w 0x1a403b862104a2 0x87c110859680d3 0x87e15481d883cb 0x109c25086870e1d) (w 0x27541288503043e 0x8840f2824d004e 0x87e0cd839083cb 0x85c27e85931479)) (q (w 0x9343fe821f0442 0x13d210fc25103ca 0x10bc1b642a98c3a 0xe4610f8800871b) (w 0x191a1d2c3b10749 0x1a43ef81d1030a 0x93410b82211442 0x7940cd821f04a2))) (q (w 0x1b5438c82de80d3 0x240c1d284f483a3 0x87e1e487d083cb 0x1a627e80690721) (w 0x93614184651441 0x93412d8a1b1399 0x85c11080870506 0x8780d2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393614),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,4612095886679368613917),(14,1121523314768601289),(21,3122240455364105195389349438561857214248787978),(23,309517351981630540618521722909),(24,1134992875118633051),(28,14362787926),(31,16644579511),(32,96768768655499),(34,616564567979546548695912013983),(37,2398346975798534291481),(38,9187573055923462799541),(40,14631419994),(46,927828394320977935),(48,117660630597718),(50,1085468127255666827),(51,114857140314784724117061689),(52,1121499123834839191),(61,932332544376094855),(66,132505983885488),(67,76171514141193877023252652),(69,9150449853946866901047),(71,1094492919300546707),(73,7637740263871517638790),(74,75264524651099022461124785),(76,19949416080169151672434694),(82,1966286),(83,102266997989527),(84,873791246241448070),(86,9187577558973267247304),(92,1966310),(93,1040445325188653191),(102,1022435325195247754),(104,2066283055127776673814),(106,972895730905047175),(111,1085492868750647490),(115,10552627581337849225230),(118,123615100178952994481725446),(121,7600896314770914394139),(124,123615100291544634567647238),(126,8929066392227318677638),(127,8080547694432385982598),(128,842269348257251467),(129,9187564043223428407462),(130,8855301932278463569979),(131,1026937277300465858),(132,8892267494516890919078),(133,6752197464743073595422),(140,27808651491856696255627278),(141,569521334997426736627015286978),(142,1116998272919207993),(158,10847144907794660253702),(159,76473745663680668939722921),(160,604188189753717388217981264050),(161,16644685944),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,69823436044572409724002442),(166,571983612963129057768741756954),(167,8486331036855090684078),(168,873797843311214726),(175,107214464712872),(177,30225137972940911122120722),(181,1040455771018895529),(185,1089998117309702279),(186,100067437764751),(187,599232499111769452597506064552),(188,1035927981128999046),(191,8855419042361449373723),(192,16107814991),(196,5030639288877022623496438497558675),(198,1884366),(202,10994736874783114616842),(206,41875732791404047301230847084618776759),(207,8043717278673002700971),(208,102266125508746),(211,1414190210337841178),(212,9335174030109896728654),(216,648576623611994127),(217,1121528813870096557),(218,16107372568),(219,1121528813870252205),(222,4612095881731566329887),(223,10588683330128273858582),(225,710595718614070529746301829142),(226,1121528813870317752),(232,96723363809152957745594416),(242,9187568539678109270162),(245,8929264583050610270409),(249,842269349196734606),(252,824254950418817166),(258,1135039612752240809),(259,8892357563211104788625),(265,10552519497145680912406),(266,1378133375302656018),(270,14564114486),(271,8486479664990051819654),(274,596756620213925433949422108848),(275,1089973376486105234),(280,16913121404),(281,113650833504975050414424117),(282,8966158069548157690003),(286,136904768463029),(289,16241926172),(293,981871590654828571),(295,1089973918523432989),(297,8966158076143683952815),(304,1441187618577784849),(318,15436611648),(323,1089977225112289433),(324,1121529913448865973),(325,1121529912375025817),(326,127557845917879),(327,75264044855604722401665196),(328,1121523315305160857),(329,75264192533143952200892568),(330,963870386419859479),(331,7084382987553988771984),(338,114363102224523),(339,9187564042676088807631),(340,75264635110867839376048262),(341,6899870504772298784910),(344,1441187618846318617),(349,4611978784841981575194),(353,126453636219014),(354,1139516821147680944),(355,68915745429563624255717533),(356,995409880751382726),(358,626467483757195876923728322764),(360,1085481872090595501),(361,9187347846252058771629),(364,616567893005318980871837458615),(369,73449032767664997121982584),(372,109413756493959),(375,188022327369750),(382,36272091504896278249619508),(383,15436562490),(384,1035948325181448397),(395,138554640228553),(397,968388282986668167),(399,7674777880953391005831),(400,963883583378350214),(401,569519219266552935536223912130),(402,69521130771167260737863874),(403,27808651491857247890653213),(405,70126220951341723503149250),(406,8412710712440176369806),(407,1121514518809747640),(408,8560262142083443318919),(409,1044962122311000233),(412,10588994080701652656157),(414,41377130308686209539849217613772472488),(415,262466865186225998015146319882),(418,66196326490279354777616518),(419,8412701704691165757634),(420,119860459298954),(423,74962293182698311858643142),(428,1135039612819210412),(430,9187564041576577097904),(431,1135039612819472525),(433,9150548933144977547322),(442,65894168840374084862853258),(445,8412670175645416308881),(450,8597218666330316988586),(451,2398346971400487747601),(452,932341341542989959),(453,16107913306),(454,119310904770702),(457,981898531508961415),(458,103375627981416422011224082),(459,68916852360328080130695362),(463,8523382168583599734931),(465,981902380739747986),(467,73148535414770310765076503),(469,8929075414271926919334),(477,5111763976135971971472940265242780),(479,837766299459616934),(486,133042987573275),(488,16241647680),(489,76171514199764862173143209),(495,9187505488733838868674),(497,8043712773423704948871),(500,9187568539678377894089),(501,1121530462063755417),(503,1040449725516931207),(504,9187505488733100589209),(505,564558995558641344821335548071),(506,1026940025743884441),(508,1026942225639678146),(510,37782289463144991978414094),(511,72544146350521829964587151),(518,1288108114348269599),(522,121510733349058),(526,1121515066753458342),(528,936862535235281035),(530,9335079443521531822237),(531,1425454),(533,616566985757439349450776002744),(537,1884387),(538,1982691),(546,1288061931101593614),(547,1085495066498629805),(549,1090003055581470737),(550,12618117929806504124441),(559,73148904457772261544763447),(563,11584848044703789326362),(564,1117024664621465800),(565,1117024664621465768),(566,1080992019110232232),(567,1117020816129196200),(568,1090003612854509584),(571,7708172341677700124820318760296474),(572,1085473625216540847),(574,963857191877664907),(576,1121528812326690992),(577,12765709898993713274909),(578,13429734148749316948012),(580,5050916748836174194180938469269646),(582,138554371711148),(590,15436333086),(594,139104932995265),(599,72846304009446391815987376),(603,4888630232792550973419557064605890),(608,8892118868581959327883),(612,1094477526137757831),(613,1121502422705299632),(614,8929057398223344566425),(615,1139547611231748280),(623,62569069307998209462886534),(625,12214829110),(626,8966090515553747280019),(632,596757225156504630374375481510),(644,1040455772025577647),(648,8929061901822569209991),(649,1121528813870244013),(651,247604330274331946661393530898),(652,16980230222),(653,119310837670039),(655,14351864145614343323654),(656,8486466158039661658246),(657,14315123789751604543522),(658,247605539200151558541587791890),(659,14942159955973048975366),(660,1292583126337929242),(661,1288077324264357913),(662,3449143),(663,3514655),(664,9187527987483609186358),(665,936862535235526815),(666,3449113),(667,3416349),(668,68915929865478614002499726),(669,2398324453952576544793),(672,9187564043775399035049),(673,3547423),(674,14647165183078376472610),(675,3285287),(676,1288108114616508445),(677,9335079443522135908546),(678,3350827),(680,136905372786883),(682,8560329705974331457736),(685,80273610948675),(686,3383607),(687,4178654278522258553625329458610310),(688,3357676757270472679438),(689,3547447),(690,3383611),(691,3416379),(693,1116992773347090489),(694,711649014735487006),(698,157784281120816),(699,3547457),(700,1085481322938507406),(701,828762948898070675),(702,75264118741673954950840514),(703,1040449725382910154),(704,10551947467966604615705),(705,76473450461725696384843952),(707,3383639),(709,3449175),(711,3383643),(712,72846488431799449416114232),(714,7674777888649905578151),(715,133050705985670),(716,11437373169657520209951),(717,277331515939561726010775109666),(718,1080944184179867760),(719,14905473674646081077292),(721,940939006552453628518105317402),(722,710654055963331439755054891039),(723,124528251687765581851271193),(724,136355079839911),(725,72846193337989148746285250),(726,3449209),(727,64685206127272410331078795),(728,3394610777814538117142),(730,3416445),(731,76171477306276165937881288),(733,3088727),(734,616563661211430903971785015490),(735,708174245916458614943049252976),(736,1094475876803010707),(740,1982577),(741,2398324453952106733582),(746,708174850121096000172169289742),(749,684627416971264024),(757,8892357585753643434160),(767,76171477306276165937889480),(768,1121529914053157077),(773,6789212565475876470904),(775,711652309847171095),(781,9150566931049000927325),(783,1139547609419415733),(800,76171514199764864455123152),(801,932325396946477102),(803,5111783786803820587637561634480296),(804,837749804301860922),(805,864771402066083904),(806,8043618173089632895114),(807,72846193157825370428661928),(809,10201194520),(810,13825671192),(812,981864992377716826),(814,1441187618846343197),(818,4888575730483018485642105547358234),(821,1135006073687965820),(822,8043712772873949134986),(823,15436824666),(826,9187505488733436240066),(828,13825949754),(829,76171514204247570341306537),(832,9187568552321285021865),(833,116009685147786),(835,981898531508961418),(836,132506990485703),(843,8412706208291061620930),(851,1982638),(860,8929264569304701395113),(872,8855301948225745158288),(881,7637789816663504404615),(883,4612172457219889520669),(884,10551947485560401289245),(886,8523391177432659263695),(894,1116999922856960055),(900,8043712773423704948874),(906,8043744286519219970071),(907,7158165463545855164550),(908,9298239962829606625341),(909,1121528813870244016),(910,963853891262038105),(913,8855419025868774957083),(914,1562799100557238286),(919,8892312542059915460743),(929,15369437304),(932,16108011726),(933,1982694),(935,16913318012),(946,15436726385),(947,9298280542513911234761),(948,113813011112078),(949,16108011694),(950,3383583),(951,2629919),(953,157784281153584),(954,72846488431799447537066040),(956,4464580488031405129753),(957,11584825526706189361181),(958,972895730972352647),(959,8523422700980246069390),(960,68916778559838786648817806),(963,127008761258150),(964,932341891634348191),(966,1288079525166702606),(968,981899081869263046),(969,11806479192865622130736),(971,936862535571259531),(972,1445688469694529562),(973,11585118260681968443421),(974,1044962122311065775),(975,2398346971950243561486),(977,1040428282691272873),(978,113261912350774),(979,2580767),(980,1134987379708313724),(981,1139536064882999490),(983,19647221532257293988732950),(984,3247018808627060531226),(985,2547999),(986,75264598474125008059375810),(987,1040432131183337622),(988,932341891634380959),(989,1139516820946280621),(991,4624924242601074332332822050832528),(992,932341340804694166),(993,1085473625686343855),(994,3416411),(995,13960339651),(997,15571148995),(998,1139543210836205744),(999,62871780463815627174445190),(1000,1035945575462789254),(1001,14497276099),(1002,7637780809464249835658),(1003,16108011715),(1004,623996742093045888656351035592),(1005,16107421726),(1006,1044962120432017583),(1007,1040432130981970062),(1008,5050914267817201515230301978230923),(1009,13825720350),(1010,1134992872366907451),(1011,1089973374874558525),(1012,12886433856),(1013,1288079523287638030),(1014,15503745190),(1015,1085481321395232934),(1016,2398328957551734079502),(1017,932347939015483531),(1018,13825998912),(1019,614076899472173896322188918918),(1020,134702658117778),(1022,16711983288),(1023,132505715417264),(1024,1966254),(1025,1040445877024571527),(1026,94905289007684416478355482),(1028,138554371571884),(1031,2028404384168011861222355525255174),(1033,1116998267818156087),(1034,936862532081139847),(1035,837765749099577482),(1037,76171218835662160956563612),(1038,76171218835662161023672476),(1039,8892357580805304344770),(1043,7084261359569871495198),(1046,1085481323139809415),(1047,1085497268072218825),(1048,132506722107501),(1049,132505916866767),(1051,1396207697464320022),(1055,1040449725315760270),(1056,114363102093451),(1057,1026942225773822146),(1058,7084252354570109820987),(1059,8855486620551492485288),(1060,936862535503962271),(1061,1085485721589465289),(1062,74962293209726508034818248),(1063,12885917760),(1064,1026940026482163906),(1065,16175112400),(1067,1116998273120706712),(1068,5111783787408652626005325860470984),(1070,8929264565456209174663),(1071,113812541137055),(1072,132505044336838),(1073,2213875024314985824270),(1074,8892371100401084883138),(1075,127007620407462),(1076,1292566082363932698),(1077,26296350451642499535708185),(1078,136903627784342),(1079,2066283061724846407694),(1080,1441220604597829661),(1081,1121528813870252208),(1082,1288079525166702614),(1085,9298244508218461757648),(1087,1288061931101593622),(1089,62871780463815627778539664),(1090,1085494518957400233),(1092,114363102478471),(1094,132505044336775),(1095,69521204589670402503540930),(1096,136903963369680),(1097,75264524556531677361733805),(1098,8486331036855090659496),(1099,1288077325875011610),(1100,15906570445),(1103,1040455772629557383),(1104,1121530463808970968),(1105,1080992019110232231),(1106,1022417731935420554),(1107,1121530461929537689),(1109,69823436044572409723961478),(1110,1040450275608510671),(1111,1121528814205984976),(1112,1288072926217846801),(1113,1121530462130938039),(1116,8043712770123626700938),(1117,8966158070098450620623),(1118,70126220951343373106135234),(1119,1441220604597854264),(1120,1085463729074946190),(1122,127000640020519),(1123,37782879880561336984756250),(1124,1441220604597854256),(1125,1139547610493149365),(1126,842273746773524627),(1127,1121529912375042229),(1128,13825916982),(1129,136903627743435),(1130,2398346977998698528794),(1132,869297544769167533),(1133,73450729886136926427553966),(1134,623997044324388190227392987330),(1135,626472924366146514227314466984),(1136,1044962122311327951),(1138,932356186828841099),(1140,9187564044322335940742),(1142,8412701705241391390923),(1144,1288077325875011598),(1145,1094493471136735379),(1146,1135039612819472587),(1147,9187564043225576104141),(1148,1094493471136538771),(1150,10551947485560669921311),(1152,1044962121035997319),(1155,4908912639373555927299068930474130),(1156,1121530463137489065),(1157,14020088505352482938909),(1158,596758433233301073673889185817),(1159,1121529912375124149),(1160,37782916774043986845720624),(1161,1026942224498704541),(1162,8412688189493700214941),(1163,2398324453952576495638),(1164,12214657078),(1165,873796744135131270),(1166,12214550582),(1167,932356186829086859),(1168,132505044336782),(1169,981904030141407378),(1170,16107618358),(1171,12214255663),(1172,8486322025257252274310),(1173,576949579437753854169768378502),(1176,837765749099683982),(1178,1040432681274695830),(1179,1026919682966642856),(1180,7158124910807975280774),(1181,7933036814229268979851),(1183,1441187618846277661),(1184,1040445877024710791),(1185,1040455773166624934),(1186,1089977225380847784),(1189,1121528813668868272),(1191,11806479192865622056977),(1192,1094498969097773234),(1193,963870386017198219),(1194,972895731106586825),(1195,1135039611141693582),(1196,1121528813870399654),(1199,837768498281513018),(1200,1035947225669755014),(1201,119860392173706),(1202,963853886832238615),(1203,8412584591307564245134),(1204,564559297937638673671957897362),(1205,8412526042313250930856),(1206,72846340947968885301567633),(1207,8892141388779454971934),(1208,1080980472493310064),(1209,8523413693231168536710),(1210,102266997956777),(1211,995415378779332754),(1212,1687726),(1216,8892375604000108069040),(1217,6936818040514165268627),(1220,1040455770549117063),(1221,1044962120163614886),(1222,96768768532615),(1224,9187577558973266985127),(1225,623997044361407791257462669479),(1226,8892357585203820658882),(1227,16979836958),(1230,131957033476281),(1231,113813010899089),(1233,1121502422369714342),(1236,1040450275608486038),(1237,1121523865061171383),(1239,8929061902373466046630),(1243,981898531710288010),(1245,4612208486566060294173),(1246,128106460790951),(1247,1139516820879220912),(1248,626466575771387920914379538600),(1250,869298094457921712),(1251,76171477306276163790143656),(1253,16175112368),(1254,623997044361407791257462661287),(1258,101167351849095),(1259,75264635363083714307678375),(1261,1094475325906346131),(1263,75264635363083714307678358),(1264,1040432130981437511),(1265,58639691477383589835980938),(1266,1085481322938753183),(1267,932341339932188702),(1268,936862533691826311),(1269,828762948898177171),(1270,1121523862846480534),(1273,68915893012529460567990440),(1274,9187564022332975931565),(1275,981870484633411611),(1276,133052987965608),(1277,102816418201768),(1278,124806650757288),(1280,8412557571359201657000),(1281,1026919682631073959),(1282,8412526040113757872262),(1283,1089990967061094493),(1284,69520355917831526730317998),(1286,68915671629080378624761991),(1287,133056410730662),(1288,65591568229887283272237190),(1289,9187455916698049331334),(1290,6936818046012461760659),(1291,968375087236792467),(1292,1040432681274720431),(1294,8412692695292820635790),(1297,1121521114201645228),(1298,98967590600810),(1300,927840490828922958),(1301,837769589873303595),(1302,711654509138894875),(1303,1982670),(1304,1884207),(1308,7896044219949998620695),(1310,1884334),(1311,16242319569),(1313,1035926881885814886),(1315,1085495067438088337),(1316,11437373169657520111647),(1317,10551803352778528759833),(1319,1441187618913443865),(1320,1687599),(1321,86446239720610822038478870),(1322,74962256293718159898493070),(1323,12766061180315008196639),(1324,1040445877024596103),(1325,8892371089404491858087),(1326,932341891634380939),(1328,8744738590020196720838),(1329,1121530463808970936),(1331,136905573728409),(1332,76171514199765414411894955),(1333,9187564043225643098295),(1334,5111783787408652625982233968566452),(1338,132506722099376),(1340,63145348290970494991996903881989120026),(1341,932332544376094859),(1342,1288112512663248927),(1346,103916131229862),(1347,133600326926352),(1348,571997215260455925765106925736),(1349,1040432681274704047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe0be813f135d 0x8860ad87b5036d 0x93613c84d314c5 0x86c2698141119d) (w 0x13a40a0439184f2 0xe962a886f48283 0x5121d8c0b70785 0x1f7c0b987b70146)) (q (w 0x28e3e0807f10be 0x13cc4b083b70f01 0x1fc42f8045051a 0x9fc3ea80030ffa) (w 0x28441c64045807e 0xfa449543b781ca 0x7341db828d10b2 0xfa601f802502de))) (q (q (w 0x95c46c81651401 0x12e44e644dd84b6 0x59411d860b0f76 0x96c12b89df126a) (w 0x12e601f827f09c2 0x9fc0f88a8b0ec9 0x1d922acc70d007e 0x11b22c9c70d02de)) (q (w 0x146c2798337141e 0x25a4171841d0476 0x9fc3fe84e103ee 0xfc4d1809f0dbe) (w 0x13e409982d48c3b 0x18741758a850756 0xfc13f85590b26 0x5941df43ab8972)))) (q (q (q (w 0x2a2c05c43bf92d6 0x1122acc03f04fe 0x25843c0404581a6 0x148449582f7051a) (w 0x164e01f827f0ffa 0xa341f48345108d 0x1142c98a17076e 0x7240e68a6d09b2)) (q (w 0x94128816f13ae 0x7dc01f827f0ffa 0x9c09583b6808b 0x7c26f428d871a) (w 0x8ec0ce87ed051a 0x268c4d7809f083a 0x11601f827f008a 0xa34013807f01b1))) (q (q (w 0xcdc23684551286 0x27c20e88cb01ca 0xfc13f89a3135e 0x135c4b3419d886a) (w 0x1140ce89d7039a 0x7dc01f827f0ffa 0x7342698966808b 0x11417189a313ae)) (q (w 0xeac2ac81f703e2 0x9fc3fe84e10972 0xbdc1b74045807e 0xd441b6419d85ea) (w 0xce443f41f186de 0x27540138780851b 0x22cc15483ed0012 0xfc13f87fd0ff2))))) (q (q (q (q (w 0x11440042e3813e 0xce60958a12808b 0x96c10780af0519 0x211a1a2c27f1346) (w 0x228a1a8c8a312c6 0x243c14489a3066e 0x87c1b643378436 0xb6210fc511023e)) (q (w 0x1fe44598227097e 0xb8a16cc03f013e 0x86c26584ab043e 0x13cc23182d9150a) (w 0x27c3fc8a631166 0xfc13f89a304b6 0x12ac483409f808a 0x86c11d89ed14c6))) (q (q (w 0x86613f82510432 0x32404088f506d5 0x136440f83390016 0x941d28a6b14c6) (w 0x86412b814f012a 0x9fc3fe84a30412 0x9045318894812b 0x9fc04a84cb0472)) (q (w 0x940d98a04812b 0x1222064c257112a 0x12c44ea84ff06e6 0x6cc0dc88e9067a) (w 0x132c064860b088e 0x32613f87fd09c2 0x1ff406482011405 0x27c01f809504fe)))) (q (q (q (w 0x4cc40d4095808a 0xfa04ac045012a 0x2560228095094a 0x2014385409f8a32) (w 0x174222853d0ace 0x4ac306862d01e6 0x27c38981390266 0x17604a86b1084e)) (q (w 0x7f413f8a8b0319 0x256022803f00ba 0xd3c20387ff1065 0x16a40b7886108de) (w 0x9fc1be8a750fde 0x272c13a827b12d6 0x1eec4e0409f83fa 0x272c0aa83be8193))) (q (q (w 0x50428240f383fa 0x10cc4e3835d1166 0x3244b584790482 0x29d425881b901e6) (w 0x27c3e18a8b06fa 0x1740fe89cb012a 0x19ec3234045808a 0x9fc2658a0911b6)) (q (w 0x364197885880bb 0x140c50a833903ca 0xcdc26b84d90392 0x5bc50282c1138a) (w 0x9540b289d702da 0x236426e812b00d2 0x25613f87fd026e 0x27e4008045007e)))))) (q (q (q (q (q (w 0x268c034c06904b5 0x140402240c984fe 0x260c19c8a6a81e7 0xb044e287c3029e) (w 0x95c0798681140a 0x3244fa8087141a 0x11413f87fd094a 0x952022c03f013e)) (q (w 0x1194259406980d2 0x5a41418068813f 0x3ce21087ce8193 0x42a0a0c3610301) (w 0xddc00e410b818a 0x53e183894a803b 0x13020b2c2770af5 0x154411041698332))) (q (q (w 0xbe207802e8303 0x17aa0e4c4fd07a5 0x214c43d41e59396 0x826429884c8403) (w 0xc9210cc7d3111d 0x1f2c45e421f8f8e 0x9463e5832a8443 0x10aa0afc15f0a71)) (q (w 0xc079427585f2 0x46e3e9811a81e7 0x1be1bf806f06d5 0x237a0e4c5510391) (w 0x7f4213427b84f2 0x7de0fb855e85b3 0x1640f087730229 0xb8e22c835880b3)))) (q (q (q (w 0x262192c8270c45 0x17b201bc0370032 0x9fc09f4099816a 0x1ae209fc155007e) (w 0xfc13f8461099e 0x182c50182548657 0xfc13f84e10e86 0x146c10d8a0e865f)) (q (w 0x4fe195813e866f 0x55430f833704f5 0x96c4d1804506c2 0x1d2212dc03f04fe) (w 0x109a13dc04506c2 0xcf60b783378942 0x1af43ae8639068a 0x4ac01f80450c2e))) (q (q (w 0x114249827b0266 0xd1419e8068868b 0xcf6022803f04fe 0xb4c26582c1065d) (w 0x25402e42d3807e 0x17619e8345007e 0x17416085011325 0x9fc1a28069067a)) (q (w 0x25627e805d807e 0xcba160c3370089 0xb043dd816f04b6 0xfc13f8095027e) (w 0xcba04ac27b00ba 0x26fc16282cf0656 0x17413d80950996 0x1f0a02ec03f04fe))))) (q (q (q (q (w 0x13843a181fd07e6 0xfc13f806900ba 0x4fe0d982e2812b 0x10bc06f84d11165) (w 0x89c19781b90962 0x1f0c270874308f2 0x9fc02e81fd012a 0xe0c13a4095807e)) (q (w 0xce406c85bd0afa 0x3c005809504ae 0x2a2c09581f70106 0xd840fe8139029e) (w 0x1742708743008a 0xfc13f89d5026e 0x1140fe8336801f 0x3c460404580ba))) (q (q (w 0x11426581af00ba 0x27d40434095807e 0x129413f84e10e86 0xb52043c03f00ba) (w 0x8e4099808705a2 0x17402284cb094a 0x1fe4459414f807e 0x5dc111814f085e)) (q (w 0xb5404a827f103a 0x129411c8133010e 0x174022803f0996 0x8e404382d50366) (w 0x132c099805d094a 0x12ca043c03f008a 0x11402e89ab085e 0x2c0d0414f807e)))) (q (q (q (w 0x3c12081d50552 0x119447482d3065e 0x132c095805d029e 0x95c12a8025008a) (w 0x3e01f827f010e 0x3c0a980951129 0x1142658087027e 0xfc13f805d094a)) (q (w 0xccc0c287a2801f 0x1c1407d86b0807f 0xc9431e40458c5a 0x21e045868c80bb) (w 0x1a8c36a82650eb5 0x25613288be8117 0x1f9430282bf0d85 0x5de0fd864e829f))) (q (q (w 0xa920d7c2b51221 0x3943e041b386fa 0x7de50387608373 0x186030800f0071) (w 0x18f204fc1fb013d 0x212a113c5d904e6 0x8e6188881f0f2e 0x28b4120c2b914f1)) (q (w 0x10c448a840b0bfa 0xd1a12ac62b0c66 0xa541e1425b854e 0x109c4b781cd0206) (w 0x23242b785870936 0x82a139c62f03b6 0x18944c581c9039a 0x116431582d704e6))))))) (q (q (q (q (q (q (w 0x109a0e4c9970c7e 0x189c0fe81cd8936 0xfdc187808d0392 0x2244430836b07aa) (w 0x265c24688f51066 0x21cc22c88af036e 0x18920e4c637093a 0x7243f1425584aa)) (q (w 0x23c27684c48393 0x10cc0c488f30446 0x23cc11183a1046a 0x189c43885fc811f) (w 0x286410d896e8313 0x1f6c12f81cd1516 0x1892139c63b0c6e 0x11cc23a8501064e))) (q (q (w 0x6242b885b50a1e 0xafc31d863704e6 0x18c4205800f0c4e 0x17f43d5863f1086) (w 0x626319862b1226 0x15942c785b504a9 0x15c428083d504ab 0x76c16d87750ade)) (q (w 0x210c318835b010a 0x17f415f87db06fa 0x18ac48987ab0c7e 0x9542b842738c66) (w 0xed443885010ade 0x18f402e8273061a 0x17f4318837d0c82 0x1f6c3d5863f1226)))) (q (q (q (w 0x210c0c4863705ae 0x9563f186330c56 0x21408489bd0f21 0x1f8c24d842703fa) (w 0x14043f1837d0402 0x18cc31587ab1086 0x95431386370312 0x299a0c4c63b0fb6)) (q (w 0x10b40e44255850a 0x6243ec82088393 0x724319862b0f56 0x124439a4189885a) (w 0x107c20d87ab12e2 0x145434441c98fae 0xbd41be88530f56 0x1002139c18d0172))) (q (q (w 0x184c31a80f10e4a 0xdf43c842758e52 0x9cc20b841f031a 0x18e42d287ea84f7) (w 0x9d424886170e5a 0x14cc20b84230816 0x14c1b4833b0ed6 0x9cc0e4837706da)) (q (w 0x1aea0e4c27b0e92 0x1642139c6bd091e 0x28b4302427584ca 0x3c64fb86b501e2) (w 0x169a13dc3f70389 0x1264512427f87b6 0x18f41ed85d8854b 0xdb402188aa8553))))) (q (q (q (q (w 0x215fc77d0afe 0x13e42eb42c189fe 0x2a1c00785c7056a 0xc3440f8480858b) (w 0xacc3cc865c859f 0x24a4014839285a3 0x29ea169c07f03b2 0x280412e42d59082)) (q (w 0xb8e00786d684bb 0x109a188c0fb0805 0x126c36943258dc6 0x192c192800f064f) (w 0x33c03d4325801e 0x3c3f4832480f7 0x17cc24b85f0864b 0x5ce28081728657))) (q (q (w 0xc0c18a83350f21 0x12da197c46d062b 0x13bc197837d08c6 0x5cc0c385030012) (w 0x11bc4b1888c865f 0x140c001832f08d6 0xd220c3c18702e6 0xc44484b10916)) (q (w 0x3241a88068865f 0xc5423443338006 0x7c424443158666 0x1a44ea816d0052) (w 0x11bc0c282248667 0xc541998009136e 0x140c0c3800302e6 0x1daa0c3c18713aa)))) (q (q (q (w 0xc560b982258376 0xe240eb81970da1 0xc54213807d02da 0xba43434315801e) (w 0xc54281800300fa 0xdf418ac1730ed6 0xcd61aa83488667 0xc1998889095a)) (q (w 0x61e18a81870a06 0xcd4104431586fe 0x140c001888d105a 0xc543b5818700da) (w 0xccc18a88028667 0x97218ac18700da 0xdfc0cf89e90616 0x5b40eb81f90712))) (q (q (w 0x140c0b6c06d03e6 0xdb20cfc315030e 0x7ce036800906f6 0x7e64e684d51321) (w 0x7e41c08207065d 0xba4506821703e6 0x140c2648069112a 0x1a60cf80c9030e)) (q (w 0x1dac1c08203065d 0x140c0348279000e 0x5cc0c3819f0192 0x5740ad89fa800f) (w 0x5b40cf80c9000e 0x2222003c503030e 0x2402034c35706a6 0x13fc21a40c988b2)))))) (q (q (q (q (q (w 0x277c400416d913e 0x240427480c9133a 0x2433a8803003e 0x1e420b9c901087a) (w 0x2002034c43100d2 0xdc41a4836f00fa 0xc18e817300d2 0x95a034c0c902da)) (q (w 0x299c3fc8285018a 0x1fe2064c005050a 0x41c18f416d800a 0x8412c41738012) (w 0x11040b68173003e 0xcc43df416d89a2 0xc8a036c00900da 0x5ce0048003136e))) (q (q (w 0x13b4275843100da 0x1104268810702da 0x324034800f0012 0x205c47a876a80db) (w 0x10c401482e909de 0x13e40b9836d1112 0x24083800300d2 0x109c0348a308053)) (q (w 0x2b2014c02900fa 0xc1418483ed0e5e 0x1b403480030052 0x22fc3b788748053) (w 0x19ac05a825f00db 0x1ff431984f90e4e 0x55c0ad86b70bde 0xc94064802902ba)))) (q (q (q (w 0xa60308003000a 0x1b8a056c0690e95 0xa405640c98006 0x2b61f280d48053) (w 0xc014864d00f5 0x2e2002c0ad000a 0x104c46e402980d2 0xa9c41981a90602)) (q (w 0x1c002802906fa 0x1a40048361015a 0x2600f8814800b 0xa631a81bd0e51) (w 0x1b4a034c4990c19 0x256203dc5cf03da 0x1652056ca0313fa 0xc6447089430956))) (q (q (w 0x56e376800082af 0x56c40f83f91175 0x11942a0415b8002 0x5b64aa821882bb) (w 0x21720b9c0b310e9 0x25cc01180270556 0x27ca011c16f0a12 0x73c343418785ce)) (q (w 0x1d520cfc9430632 0x123c3ac41a9891e 0x1edc1d386a483e7 0x44c08a80af00a6) (w 0x124c2b7870f0eda 0x174a0fcc6d705be 0x4bc30c4203826a 0x1d640ab80dc840f))))) (q (q (q (q (w 0x1a9c3a5848f0fbe 0x1b5a10bc753086a 0x7ec278421985be 0x1d6212bc45d02ce) (w 0x123c00484510956 0x1d4c21a8a2f0e96 0x1a9c4c68025004e 0x55c0938952804b)) (q (w 0x1dc10b87df0eb2 0x28bc3a5848f14ba 0x66c0058753086a 0x112447a419b8d4e) (w 0x22e442481d9042f 0x85c1b5425d80fe 0xa160ec8687042f 0xb1c23d81f70a1d))) (q (q (w 0x14f40ed85b50962 0xa1402981170f3e 0xdf436b825d0c76 0x123c01f8759128a) (w 0xabc3b08a2f0e96 0x1d0415684fd0a06 0x1d4c21a80af0d4e 0x165c04e86f91236)) (q (w 0x3941fd403f8336 0x20244198309013b 0x72c4ac84b1091a 0x39618b837d039e) (w 0xd4c22c809d0d2d 0xdac1a488f50612 0x1d641be831701ca 0x28bc3a5848f033e)))) (q (q (q (w 0x1d4c21a86f90e82 0x1a9c01f81970336 0x44a01fc50309fa 0xde37b8117006e) (w 0x922012c025007d 0x95c3ac403f84d2 0x1d4c51789f9091e 0x2763538197086a)) (q (w 0x1d6412b81f513f1 0x10d43a98a2f091e 0x1e9c22240e58d4e 0x16c101419b8f36) (w 0x292c1d385f70e1e 0x15a4297887f088a 0x62c0b782a30d4a 0xae435381d503ae))) (q (q (w 0x186431d874b01de 0x1d620cfc6bf0ec2 0x1c3c0fc88b108e2 0xa8435283a7041e) (w 0x1db42b287df10fe 0xb7c15d856f0316 0x3bc15c86a705ae 0x17243ac41cb83b6)) (q (w 0x7de36b81fd03ab 0x1a9c0cf874b0396 0x1afc30c863b0ec2 0x76c16f81f6833f) (w 0x1d8430c82b90d4e 0x12142a685a08397 0xd40278475032a 0x7de086850f034a)))))))) (q (q (q (q (q (q (q (w 0xf5413480b30055 0x20cc0c9875f0bee 0x1d4c3a5871b026e 0x1d640fb840b0822) (w 0x199c03885d30b92 0x14dc0dd873f0dee 0x72c29f85350b6a 0x159c151876d0ade)) (q (w 0x111415c80ef0a7a 0x14c00786a50d4e 0x18ec51787610c32 0x22401980828057) (w 0x124c24c81ef032a 0x68c35381bb0e1e 0x99422c875e8067 0x1d640b18a750e96))) (q (q (w 0x174c2cb81ed0122 0x154c019807100ee 0x8ac0bd85450a9e 0x1b5c16f82dd0346) (w 0x72c0e980210056 0x159c2b782a30316 0x11140cd853d0eda 0x18ec077819f00a6)) (q (w 0xae4353873f0cce 0x863b086bf0c32 0xdf43a5821706d9 0x1d6401086a700fe) (w 0x7640d988168057 0x1a9c03f802b0067 0xdb2010c7590042 0x7f410c402b94b6)))) (q (q (q (w 0x13c19f408383b6 0xa8c20081a5006a 0x14dc2b387c5021a 0x862e48020806b) (w 0x28ba027c3db0761 0x49431d40218042 0x61c3dd80208113 0xb94353874113f2)) (q (w 0x65609980208327 0x14c03f81150c75 0xa6c0ca419b8d4e 0x2c440741958a0e) (w 0xac40f3801700aa 0x17dc2e981150226 0x49409781310c76 0x1cfc37b86670042))) (q (q (w 0x15bc16e817b0536 0xa8c2b485650a5e 0x65436b82bb056a 0xe9c08940558a0e) (w 0x20c353417b8336 0xdf401581d68107 0x1a9c517874b0336 0x1594297856f0106)) (q (w 0x1e42015c2a30ad2 0x28bc3a584870892 0x12c4259810909f6 0x14720cac6a7147e) (w 0xde440f842509b6 0x1be43a084a9145e 0x1a9c0fd81f513f2 0x1d7c13a86a48337))))) (q (q (q (q (w 0x8fc26b823b1432 0x1a9c28e874b098e 0x1094417874a833f 0x1b5c37c8741033e) (w 0x7ec0fa89f903fa 0x5ec044419f8d4e 0x117c170856f0eda 0x10d43a5879d0d4a)) (q (w 0x28bc0cf84a7090e 0x7f436b87e70336 0xac157819503b6 0x1543b0829b0d4e) (w 0xde01b82468057 0x1d2a02ac2810999 0x15449a4089813a 0x2d405e85f70d4a))) (q (q (w 0x1eda02ac6a7015e 0x124343409d846e 0x1244db417b86de 0x29a20cdc7d10a42) (w 0x5bc466419f88b2 0x75c4de836c8347 0x1a9c02985d4834b 0x7be0d284b28397)) (q (w 0x1c842848157145d 0xff20abc4350d4e 0xc6451741f980b6 0x114a0abc72102ae) (w 0x7520c2c18502fa 0x20cc517415782ae 0x1be40ab85830407 0x1f3210bc1d50e82)))) (q (q (q (w 0x75410b8851085e 0x55c39086f90e82 0xd542bf8a2e842f 0x1d04428842f0962) (w 0x80c39081570df2 0xf3c01280208407 0x7ac1868913075e 0x80c432808503ca)) (q (w 0x55c39086f90e82 0x1b5a042c1d5042e 0xb2c01041578266 0xdf40e581a483ab) (w 0x28bc3b6875914ea 0x1a9c527856f091e 0x7963528753010a 0x7ae3b6887f040d))) (q (q (w 0x9943af827b03e5 0x7ac2b788bf04be 0x1a9405e81e50bee 0x79615a8753010a) (w 0x25cc0d087ef03e5 0x5bc4c481d30082 0x2141de86a703ca 0x79614d8753086a)) (q (w 0x11644398a7504a1 0x1d8414d81948407 0x6562e4875903ca 0x16b42b782330a49) (w 0x14fc3b681e903ce 0x72c43787f10ba6 0x2f4132805300e2 0x2440d186a5034a)))))) (q (q (q (q (q (w 0x1fcc1be84570b2e 0x1cfc3338a750176 0x1d7c0ca86bf004a 0x2141de84350406) (w 0x1d4c0f98a2f0d4e 0x40407e8120832b 0x245a012c6a7004a 0x17dc01580b70896)) (q (w 0x4a409380e90ba6 0x1ebc2fb40fd8242 0x2bc09281270c32 0x73c01286bf01fa) (w 0x65431d80850316 0x3f6353817102c2 0x1a9c07e87b9145d 0x25ca07ec1950c76))) (q (q (w 0x3f40eb807900fe 0x10d404283bd0d4e 0x8a07ec1950c76 0x3f4352816f0f12) (w 0xef435381950c76 0xf44011c435010a 0x4cc0ea819281fb 0x1a9c3a082eb030e)) (q (w 0x3441e682428203 0x5840b3810104be 0x3f431d80bd0d4e 0x1b5c00786a5010a) (w 0x8c0ab40d18046 0x155c2a3813c8243 0x174c10a801b005a 0x4e404d83c301c2)))) (q (q (q (w 0x17dc114844d07b6 0xa1c4fc829b0ebe 0x6ec3a081a1051e 0x14d402081d30886) (w 0x2f41238a490b16 0x14fc29686a50c76 0x3440eb805301ce 0x40407e8085001e)) (q (w 0x6e35380230dae 0x113c4b987ab07fd 0xac4c4878708aa 0x65c35f802101de) (w 0x1be43a081010036 0x1b5c21a8085077a 0x75c07e863b0046 0x1a9c06881d30316))) (q (q (w 0x68200dc1210c32 0x74c0aa81530112 0xae35380d10082 0xac080825f0035) (w 0x7ca00dc0230dae 0x1d4c00d86a703fa 0xb5405186a48047 0xf541e180af016e)) (q (w 0x1eac2b788330b0e 0x9435f8021127e 0x14cc4a0830f0626 0x28bc3ac807f06fa) (w 0x1a9c37c8741091e 0x6c0ed8753010a 0x49430c80230dae 0x1b5a010c1270bee))))) (q (q (q (q (w 0x9630c8023049e 0x3ac07685850729 0xdb408986e9061e 0x14c02b876d0b0e) (w 0x9416f879f0ade 0x76c37b86670c32 0x28bc1be80230dae 0x214072815900aa)) (q (w 0x7fc2e980210c76 0x1a9c3a9848f0eb2 0x157401b40258036 0x98c170856f0eda) (w 0x9409785f70a76 0x8c36b81db0536 0x3940ac80550452 0x8431d80850036))) (q (q (w 0x14c0b08032804b 0x20a015c5cb0a76 0x7ac097856f0fce 0x9435f802b0bee) (w 0x8c36b81db0d4e 0x1d4c2478759145e 0x6c072815900aa 0x86010863b010a)) (q (w 0x59412f890d0bed 0x1d7c2d7859713d6 0x227c0818787094e 0x84352816f0f3a) (w 0x394517875906fa 0x2141de86a7091e 0x1b5c00d8753086a 0x1b4a00dc74b0046)))) (q (q (q (w 0x8e0078021891e 0x2b40db83670fb9 0x9612684590506 0xf6c27389e10785) (w 0x8c36a80250db2 0x45c29f85ad0b16 0x2bc05f825f0bc6 0x23c3db8a190d96)) (q (w 0x1dc313864b0446 0x19c4367807f00fa 0x5da011c2e3001e 0x9650c8a8b0436) (w 0x8e00780230fe9 0x8340b5818304a5 0x75c3ef81ad05c6 0x3c338816f0046))) (q (q (w 0xb60d987f48057 0x19c401187df0056 0x140440b402b801e 0x5bc011802b0067) (w 0x8e00782e30ce2 0x1b52015c0530065 0x1b3c0128033891e 0x3c33882e30da6)) (q (w 0x60c016820c806f 0xac0eb81ad006e 0x14c3ef816f05c6 0x8e00786710046) (w 0x1b4c33881ff0065 0x1fd2015c023001e 0xac0b781d700e2 0x8e00786710046))))))) (q (q (q (q (q (q (w 0x8d42ed80c90399 0xae2f485f30a02 0x7f42f1811d0ee9 0x123c21385f5095e) (w 0xd5400d802b0936 0xcac2bf83430682 0x17e442883d50be6 0x179c2f4810707ca)) (q (w 0x6a015c3dd0bde 0x140400d402d82b6 0xde27f801a8067 0x1992020c4f90035) (w 0xad420786e701ea 0x15e329802a80ab 0x10c44ca839902d9 0x22642ff40839066))) (q (q (w 0x13fc000837d0412 0x179c02b801b0106 0x8e42ed40858bde 0x214182808989ca) (w 0x13fc000837d0efa 0x179c2f7801b0106 0xc1411c400180ae 0x17bc041801a810b)) (q (w 0x1d9a041c0570bce 0x17bc041811b0582 0x1d9a041c00100ae 0x179c2f783050112) (w 0x1dc24f85dc8113 0x4ec0fe80808137 0x23404d85db11f2 0xc341dd88d306d6)))) (q (q (q (w 0x96c41989130be2 0xdf402b877d0112 0x42f780830bce 0x26e21989508113) (w 0x13d404d8501014d 0x2241d783b910da 0x402b80831066 0x7f4424813a8003)) (q (w 0x6000801a8107 0x2261be8319057d 0x1952051c20f1431 0x15c2f380010112) (w 0x60da801b09f2 0x15e15a8067117d 0x291a033c3990035 0x16c34a408983fe))) (q (q (w 0x2dc351405b8b86 0x105c16640a78bea 0x396020875681a3 0x6a073c0b30001) (w 0x134c00d40eb8512 0xbdc43086de81db 0x134400d40fd85ea 0x39e07389648203)) (q (w 0x2b208dc37d03dd 0x168a026c1b7009a 0x1892090c7c50b6a 0x4f6313863f0f26) (w 0xa820aac05307f9 0x6a0abc0fb056a 0x12ec00d4159898a 0x596261801a82b7))))) (q (q (q (q (w 0x6a0b3c4bd0035 0x12d400d416d897e 0x61e1cd801a82ef 0x6a0c9c39d0035) (w 0x88c00d41958742 0x68e300801a832f 0x6a0d2c5c10035 0x60400d41ad849a)) (q (w 0x6d61c8801a8303 0x6a0e5c2350035 0x23c00d41d5858a 0x7964ed801a811f) (w 0x6a012c0250035 0x13400d409b8136 0x6e145801a809b 0x792082c1050d79))) (q (q (w 0x1fc3bf41e782de 0x7f409f87c283d3 0x103c120413f894a 0x1243dc41eb81ea) (w 0x7ce03f883f0126 0x181a055c0ab021d 0x7fe36986c9005e 0x6d60d684330369)) (q (w 0x80e05787b70e29 0x472103c13701cd 0x6a104c12b024e 0x47445f401b87ee) (w 0x295c3b442158d1e 0xff42b780530b1e 0x188c019868d042a 0x10643548699024a)))) (q (q (q (w 0x1a7420584231226 0x85e08e868f0d26 0x86610e88331249 0x85e10c8133042d) (w 0x142a10cc067020d 0xa4a10dc5710b6a 0x4bc48a815d08c6 0x2344099837d043a)) (q (w 0x876349869d124a 0x85e10e812f042d 0x188c3c6813100b5 0x247410b868d024a) (w 0x15bc097821480b7 0x1a3410e805b0eda 0x16e01984e30266 0x297210ac45709cd))) (q (q (w 0x10f42aa42178332 0x2b210ec43b060e 0x7d40e288a1047e 0x288c544422383f6) (w 0x87610e828304f2 0x2940fd82a51451 0x8ae13282dc83f7 0x103c03442338d52)) (q (w 0x1b6a034c2310062 0x1c1a11ac14f108a 0x10f4256837d0932 0x123c39e4237887e) (w 0x18da11bc739046e 0x141544239839a 0x139a11dc56d0216 0x115c1e0823f8b76)))))) (q (q (q (q (q (w 0x14480863d044e 0x2bc23e80d90476 0x3c31380a1071e 0x1f6a113c49d0c5e) (w 0x8e44f387df0366 0x89c085849d0142 0x2140c48994844f 0x3542b687db046e)) (q (w 0xbe411383c70142 0x41a042c22700ce 0xbe41b48227846e 0x76c3f8423980ce) (w 0x8ee38b81d304be 0x294c120c0fb0a51 0x2002121c5cd0b8a 0xdb40dd824d86fa))) (q (q (w 0x9061208874849f 0x1243ef837d0171 0xdb412784271272 0xf1c06a823905f2) (w 0x8ec040424f8142 0x10c34181450c96 0xbe4057824f00a6 0x354042800f0142)) (q (w 0xb3a0a2c239078e 0x1674258806706aa 0x190c3f881db03c6 0x8dc17c805306ca) (w 0xdb4033837a83c7 0x78c11b823b85f2 0x2a432581510532 0x3c05082f9015e)))) (q (q (q (w 0x31c1e380d5010a 0x2a612f81450472 0x31e36682410d55 0x1ae0a2806b0475) (w 0x1aa054c2370152 0x3540548717046e 0x1ae05082f9078e 0x36400380c91479)) (q (w 0xb0a003c06b0142 0x1e0508007018a 0x2a61d183090e11 0x7c443381870619) (w 0x8dc00f82f90012 0x11540a4801f0152 0x1a0c03580a1000e 0x1f7c41980b8800f))) (q (q (w 0x28403589771246 0x10e00380430092 0x1ad4308819108cd 0x1f1420186cd0e56) (w 0x84c078853d0ace 0x90c1c380c68153 0x2a4087812d055e 0xf40238043084e)) (q (w 0x3c1c780af0676 0xecc4bb808508fa 0x1ac00380330746 0x73435d403d8142) (w 0x253c0724043923e 0x247c21381cd0da6 0xa8a023c76d0ade 0x17340c880fb03aa))))) (q (q (q (q (w 0x14f42b380470b9e 0x247c213800f14a6 0xcc01e88e50086 0xdc0428007015e) (w 0x109c0e681b0800f 0x10e0978212807b 0x10c29f858b0789 0xdc1c7803300c2)) (q (w 0x3641878085015e 0x1c1e580a1004e 0x9c204836e800f 0x1c05080dd003e) (w 0x8d40a786aa8087 0x7c01383e2808f 0xe8c184800701ba 0xb0a003c0a10086))) (q (q (w 0x28417c801f0296 0xdb200fc007078e 0xbe400f8687072e 0x7e11b80070796) (w 0x862021c21906d9 0xf2c079823705f2 0x10a035c007003e 0xf2c00f806b00ee)) (q (w 0x1e11b82f9000e 0x49c08f89530e11 0x61c033800706e2 0x9c11b82f9020e) (w 0x1c050812701b6 0x8dc17c810700ce 0x28409380da803f 0xf2c08f836c8087)))) (q (q (q (w 0x10a035c01f000e 0x7c003806b0012 0x10c420289768013 0x1c00480d30142) (w 0x7c01b8922803f 0x1c00480d30142 0x8601086d4803f 0x5bc3f0816714a9)) (q (w 0x47c12689390172 0xdfc083837d075a 0x2400780cf003e 0x8dc00380a105f2) (w 0xf241f08a1c800f 0x10cc0ac4009846e 0x10e11b830c803f 0x37a035c23710a1))) (q (q (w 0x8dc50e4085846e 0x2a611b83f48143 0x42062c2370c81 0x8dc0064011846e) (w 0x31e11b83de801b 0xfc206ac23707f1 0x8dc48a40d9846e 0x37611b877e81b7)) (q (w 0x260206fc237103d 0x8dc47640e5846e 0x43e11b896c820f 0xa3a08fc23702bd) (w 0x8dc196412d846e 0x52e11b8936828b 0x96a0a7c237077d 0x8dc0164151846e))))))))) (q (q (q (q (q (q (q (q (w 0x2b611b80ac805b 0x920acc2370d2d 0x8dc0264025846e 0x34611b80d0809b) (w 0x152a0afc23703d1 0x8dc2d54167846e 0x6c611b8222830f 0x21fa01fc0b7007d)) (q (w 0x75605e865d0ede 0x7ac12582b90069 0x1fc08d41e3881e 0x10340f7411b83fa) (w 0xbbc2c6854306fa 0x91408d8629017a 0x1c4d4411b83fa 0xdc3724007915a))) (q (q (w 0xbcc17880af0482 0xe7c37241e98c52 0x14c03b85610ab6 0xbc431481e901ba) (w 0x32c0f941e985e6 0x46c37081e902be 0x2ee0fe80bb0d5a 0x2ec065c4990db9)) (q (w 0x1a05dc033039a 0x1792063c8f7018e 0x1b9208dc0b7024e 0x24c4201817101fe) (w 0xbcc17682f101d2 0x99432e860881ff 0x38c0e286fb0246 0x1ab405d86c50372)))) (q (q (q (w 0x38e06581cd0f82 0x179440b8263106d 0x3fc3e080e312a6 0x16242bb85630f8a) (w 0x1fc08d82ef0b1a 0x73405d86c5048a 0x38e1de80cb0066 0x293c295829d0b31)) (q (w 0x4bc30440ff84c6 0x1b1407f85e503aa 0x99413d86fa8237 0x3fc2f2811b04be) (w 0x16342bb85430ac6 0x38c31480bd05de 0xcc35680bb0d8a 0x38e1f380068177))) (q (q (w 0x904372810710c1 0xbc407185e50166 0xc6401986ad05e6 0x32c05d86e1000e) (w 0x38c4f2862881c7 0x73405d86e10632 0xc4205dc6ef0196 0x13d2065c2f305e2)) (q (w 0x125c37540e38202 0x1bba05dc6ef0176 0x1a07fc6eb092e 0x123c377410787ca) (w 0x48e09286088237 0x2ec08dc11b0de5 0x57e0c080ac8177 0x18a20b8c4990ddd))))) (q (q (q (q (w 0x5c436e41238246 0x734377417186fa 0x7ac06581228373 0x15c42b2858f0b6a) (w 0x97c0ed82db0ade 0x6e40b780250212 0x1b1401986ad056a 0x1bfc05d8691001e)) (q (w 0x5c437780370dca 0x2ee08d80ff0082 0x1fc2065c2b30ef5 0xf7405040ff80a6) (w 0x213a050c319000e 0x46e1b0819103fe 0x48e089876f05b9 0xc6a08ac5750229))) (q (q (w 0x21a410941718702 0x44a0c8c29b0496 0x7343ab41b990d2 0x2bc06e41c58376) (w 0x157452482490072 0x71c0e082e10ade 0xf9c4d441c180a6 0x2cc05e85f50072)) (q (w 0x1fc2059c6a3015e 0x7040598117037e 0x89416b808b0d46 0x45e020875c8167) (w 0x6fe12387b30225 0x167a0e0c66d107d 0xd3401d81ab0a4e 0x4342878097002e)))) (q (q (q (w 0x16d408984830802 0x15c43b6858f0a6e 0x5e05d840f0ade 0x12a01dc7b7084d) (w 0xbf204bc6d5020a 0x8bc1ec83d708fe 0x91c1e1804f0a1e 0x15c42ae85870b6a)) (q (w 0x98c43889bb0ade 0x1d7436a840f0e32 0x494020812b0c2e 0xc3c18c871f014e) (w 0x2c3a880a51172 0x49c2fa80370e5a 0x2e405d81e70d46 0x7ac3a840a79002))) (q (q (w 0x44e131865c821b 0x436020810d0eb9 0x3040ca83e7079d 0x1dbc47840c18e3e) (w 0x23c38f41958456 0x7e4091870d016a 0x18e401b872d056a 0x1af40bf8117014e)) (q (w 0x29c31c80370066 0x4cc36a812f0bea 0x23e12f81310ba2 0x1af40bf82b50095) (w 0x1043ae80330357 0xdc04781c78d46 0x4bc2fa80a70c72 0x45a047c1330daa)))))) (q (q (q (q (q (w 0x286405c4117856a 0x5fc08b8059084e 0x29c31c80370d7a 0x4c42e881330daa) (w 0x71c0198197011e 0x4bc09985f50daa 0x23e0538639006e 0xaf42b782610a49)) (q (w 0x6fc091876d045a 0x22c05e86e903aa 0x38c0ac417f8d46 0x48c12f808b014a) (w 0x38e36a86a3017a 0x2fc0dfc7b70171 0x16421380e3032e 0x4dc36a80410e32))) (q (q (w 0x4c06081350ba2 0x29c31c808f0e46 0x198c0bf40e3806e 0x109a0bfc6d50e76) (w 0x1af43ae81bd037e 0x65c05f80330082 0x174409b86d502fe 0xf9c1fb871f026a)) (q (w 0x185c396809101c6 0x29c31c808f0e46 0x48429e40bf806e 0x51402987510fd6) (w 0x107c3ae8719014a 0x185c39680a901aa 0x22a054c40b0e46 0x21c40ed825f1516)))) (q (q (q (w 0x2e4090857103a2 0x1c643ae86170ea2 0x18e4391872d0daa 0x7240b380d081ab) (w 0x29440080d5083e 0x2fc01b80130816 0x48a068c08f014e 0x1a8c12f80d5817a)) (q (w 0xdaa071c25509ea 0x16e41a985430a92 0x4042868429044e 0x1c6405280e3098e) (w 0x1c8c30b872d0eba 0x34402080a90816 0x23c05f80c10daa 0x4c01b80a70c72))) (q (q (w 0x16d408686bc8153 0x14f401985670f8a 0x2a609b80a8817f 0x3c35180bf0b01) (w 0x25a05fc5f50e5a 0x25e39186a30066 0x9bc13581630195 0x14f4091818f0ace)) (q (w 0x1c7c2df80b510d6 0xcc0e586bd020a 0x2e43a88097048a 0x17d405f86d5014a) (w 0x185c39d80910152 0x29c31c808f0e46 0x22c06a408f806e 0x147a04bc6d50d46))))) (q (q (q (q (w 0x2ec17e40a78176 0x2d605d80f88153 0x3c205dc0770b39 0x3c3fb40bf8222) (w 0x32e0a981788183 0x3463ed80bd1249 0x1d5206ac48f0c29 0x1a8436986bb012a)) (q (w 0x5941f740e38eae 0x205c21340f18866 0x40e0b7810281f3 0x41615b81a70a1d) (w 0x1bd2053c0a70a45 0x436247849901fa 0x32e0d080cb102d 0x109a04ec09d1269))) (q (q (w 0x2400341458fba 0x60c0a5400981ba 0x7a0a5c1d703b2 0x19e033801f8202) (w 0xdd20a9c071084d 0xe0018a59063a 0x58e07a81f70545 0x139a0b2c1f5084d)) (q (w 0x59e22b853f0b5a 0x22204fc09f084d 0x125c3aa408988b2 0x23f436141798e9a) (w 0x185a0bfc7330d52 0x52c49a40d581aa 0x1d7424787568307 0x5bc04e8182831f)))) (q (q (q (w 0x536057814c8307 0x28a0d0c0bf0426 0x159c036815704be 0xad40a688750a7a) (w 0x19e411880a381f6 0x53621380230082 0x39c00b812f0c29 0x38c15a806d07fa)) (q (w 0x204c07d80410462 0x1fd433c865f11a2 0x12641b084a3029a 0x5e1b080510942) (w 0xc64257808d1105 0x5361be80a11286 0x1c4434a80950e25 0xf20d3c6c90d62))) (q (q (w 0x109a01ec0530af2 0x6f60de81bf8146 0x1e420e3c6d30eae 0x6f438941c98592) (w 0x4bc30641d18d92 0x163c2da870b03d6 0x15bc2b885e90aca 0x74434a81a70096)) (q (w 0x1ac40228713056a 0x10400b81110d92 0x1dc0bd87de808b 0x7460648649034f) (w 0xe040b884210c91 0x61442b820a82e3 0x220c06680f104b2 0xf9c25780f30f9e))))))) (q (q (q (q (q (q (w 0x7440b8837d029a 0x44400383190396 0x3fc40b4171808a 0x3fe08485af03b6) (w 0x257c13b8a3906fa 0x97c4ba83170fde 0x734088816f004a 0x11435586bb02e2)) (q (w 0x69c0a441718082 0x9620d3c0c90a12 0x204066885701e2 0x22940c2808d0416) (w 0x5341f384af01e6 0xc64003837d0142 0xc640e581a70396 0x272040c0450222))) (q (q (w 0x1fbc07f866b015e 0x25d4051837d062e 0x5bc012802304be 0x7340e3409d8376) (w 0x1140b88081013a 0xd543ba40818082 0x21c1be818710c2 0x2761ea86ab0d82)) (q (w 0x14c08e81db0229 0xdf405083e7095e 0x5ca051c0fb000e 0x408e88f502ce) (w 0x1b641be83e710c2 0xf5404e80a30d1e 0x1040038319005a 0x1dd2000c081008a)))) (q (q (q (w 0x1e44419835507aa 0xb61be81c910c2 0x27605f80470245 0x9fc051c587009d) (w 0xc3c04e812f0bc2 0x21c05e837d005a 0x10435586c10d1a 0x21e0408061008a)) (q (w 0x9fc04e812f0bf5 0x1aa43b68265017a 0x15204ec76302fe 0x16c301840f118e) (w 0x186a05fc2b50d42 0x9942b58121025e 0x2f429e806d1026 0x27415a80bf11fa))) (q (q (w 0xc3c3c8409d81f6 0x178c1fd804f0612 0x7ac303812f01b6 0x159c3e285b50b16) (w 0x1b4c47e853d0a7e 0x27434786db0db2 0x2040308041062e 0xdf40228001010e)) (q (w 0x1bf40aa4001808a 0x1abc0ce86930e02 0x11404080010d8e 0x72c0d340018082) (w 0x26407f40458632 0x1841be8317025e 0x15bc3b681a1008a 0x5bc012825f05ba))))) (q (q (q (q (w 0x1c1435a8733056a 0x5c020872b039a 0xb2040c0010d9a 0xc3c1ca40878632) (w 0x6405a802d0b0a 0x65444b8a4901ee 0x161c04380610e2a 0x2542b7876d0aba)) (q (w 0x9940208733056a 0x1b3439880810d32 0x432b87050d6a 0x29f40c14001802e) (w 0x4542b780530eda 0x29200bc0fb05c2 0x60c21340198002 0x266020818e8103))) (q (q (w 0x26204ec00104e5 0xe2c000809d037a 0x2c06b40998002 0xc06e80090382) (w 0x994492400380e2 0x2e03e80ba8013 0x2840308117012d 0x23c05984270016)) (q (w 0x3ec04c80190002 0xc03d400b813a 0x125408a8427091e 0xc64050800900a6) (w 0xb82001c0fb0222 0x3542b7813100f6 0x23f40ea848f0eda 0xc0308009124a)))) (q (q (q (w 0x404e800b0352 0x41c580990032 0x109a000c0010042 0x12440b40038a12) (w 0x123c3ad40098fbe 0xdc000400b8eaa 0x22c13281a88003 0x9cc07780d48033)) (q (w 0x1a7a024c0470246 0x86c16e40719232 0x22e064842680f7 0x267a047c5b71241) (w 0x255c04740978676 0x10dc285408f86fa 0x417f40998872 0x4020874e813b))) (q (q (w 0x2d6000818c8167 0x2322014c49f0051 0x55c15180990a2e 0x2442b385b50ade) (w 0x1db4138826504da 0x1e341fe82c30a7a 0x3ec029807700fa 0x2d40bc866f011e)) (q (w 0xa421382b50a0e 0x444000809d0166 0xa601b80010172 0x9f203ec041011d) (w 0x132000c0010052 0x131c1f5402982ba 0x1c2c0f5860c809b 0x26608088a68123)))))) (q (q (q (q (q (w 0x70c1a682670b35 0x242c2d881050422 0x1d5c018828d0572 0x16d42b380fb0cbe) (w 0x2f447e86150a7a 0x1d5435d80610266 0xcec08c409d8e56 0x15fc01e8031040e)) (q (w 0x10404e83190266 0x125435d872b06fa 0x7343508801084e 0x173a01ec00f006e) (w 0x103c0f585b1012e 0xd8408880d503c6 0x1f142b3838b0376 0x27629e80978b6a))) (q (q (w 0x63c059c8fd0266 0x10403080bd0716 0x3c01b8925007a 0xac04e8a4a816b) (w 0x4cc1f380d501ce 0xd8405a8007031e 0xdc492803d0082 0x2182003c273001e)) (q (w 0x424258844914c2 0x1c0fe837d14ea 0x242003c037007a 0xae2da87c50ace) (w 0x4e415181f70b9d 0xac24c86150572 0x14f429b85670b6a 0x4cc034820710ea)))) (q (q (q (w 0x294407d80410462 0x128c028867911a2 0x3c01b8007014a 0xf62a880c6800f) (w 0xe2c08880d10165 0x3c4928273006e 0x2464008041031e 0x1c048810700c1)) (q (w 0x6045124091814a 0x3ac25281cd040a 0x7f438d409d88b2 0x2760038091013a) (w 0x4fc0fe81810259 0x1c048809d12f2 0x9a411f804e800f 0x18436085e106c6))) (q (q (w 0x7bc0e783848123 0x3c0fe810914ea 0x2e204ec37d000e 0xac38940b3800e) (w 0x27451e402b8e0a 0x1c0c680b3000e 0xae01586b0800f 0x17ca04ec849084d)) (q (w 0x1272059c755009e 0x118c10040b5800e 0xdf415381510862 0x2d609580b48177) (w 0x109a03cc079084d 0x75c21340bd83a6 0x31e0dd820a817f 0x109a064c1d9084d))))) (q (q (q (q (w 0x1cc21340cd82de 0x1de03b842680e7 0x109a03fc07f084d 0x6ec40040d78332) (w 0x3760dd829681b7 0x109a073c93b084d 0x25bc21340f190be 0x3de4ba842681e7)) (q (w 0x109a07fc99f084d 0x278c21341018f82 0x4463ef8426820b 0x109a032c065084d) (w 0x43c21341098212 0x45608f8426821f 0x109a08bc169084d 0x28642134119829e))) (q (q (w 0x47e1698426823b 0x109a012c025084d 0x80c21340838106 0x4b60d884268247) (w 0x109a098c1fb084d 0x24c2134133842e 0x4e649884268127 0x109a09fc1e7084d)) (q (w 0x22421341038206 0x52e0a584268113 0x109a065c0cb084d 0x11421340098012) (w 0x25e04b8426808b 0x10a00bc017084d 0x231401f414d88c6 0x60407580ac807f)))) (q (q (q (w 0x2d4252820508b2 0x4ac00387da816b 0xd54035862e81d7 0x176443088330ef2) (w 0x4dc0b089bd0312 0x12cc084845708b6 0x126c1be82d90962 0x3c24e86370fc6)) (q (w 0x1c31e80eb000e 0x1ae07580b50256 0x1ac05ac10d0de1 0x1ac095862280d7) (w 0x55a003c00f000e 0x13da007c8fd0f4e 0x1ae06c8099029a 0x185206cc12f0bb1))) (q (q (w 0x6aa075c5f30226 0x82084c5f5006e 0xfc2734021800e 0xe438e85f30166) (w 0xdc1c5403f848a 0x49c01f81eb0167 0x16d42d6812501aa 0x15742b285870b1e)) (q (w 0x2842b785710ae6 0x63c005807f012a 0x2e400c87db014a 0x9cc12280070002) (w 0x562005c0410042 0x14f404c8097082a 0x354024887f04be 0x63c00383f7025e)))))))) (q (q (q (q (q (q (w 0x2d405c80a5003a 0x98c03680b28033 0x4240c7848f0be6 0xe40688019031e) (w 0x91405c80a5020e 0x84020800b0fb6 0xcec037400b84e6 0x163c01a84010b9e)) (q (w 0x3d4075856f0ae2 0x17d42b881128033 0x49c00c848f0242 0xe2c06a80f5081e) (w 0x63c01b8125056a 0x9cc0058141014a 0x2e06d80410042 0x6603f81390201))) (q (q (w 0xf94448840b00ad 0x159401c856f0b66 0x3e1228157001e 0x87a00ec1651125) (w 0x11ec1aa850b009a 0x1ac18183730962 0x127403f808e8043 0x1c020800b0002)) (q (w 0x224a01ac18d1462 0x12621881650136 0x17cc00d83f7144a 0x124521404d813e) (w 0x125c2f8801b07ee 0x3c025820f009a 0x2ec04f866f01f6 0x63451880b506fa)))) (q (q (q (w 0xbfc020874f056a 0xd4005800704fa 0x19c06f80e6801f 0x404013819b0196) (w 0xa8c14f80e9041e 0xbfc020874f056a 0x62c078800704fa 0x1fc122811f02f6)) (q (w 0x2c5188037031a 0x841954027806a 0x232412f826303b6 0x15942b785b3117e) (w 0x3c24e80f1004e 0xad40c68a310016 0x9f417f80410e9e 0x46a007c035000e))) (q (q (w 0x254c07c4021824a 0x115c04840198032 0x2484187812711ea 0x1fc1be836d0142) (w 0x3c02086790c4a 0x9e00580070002 0xe42fe804f01b1 0x16d4187831903d6)) (q (w 0xb42b285870b1e 0xdc2b785710c62 0x18dc31f87e3117e 0x91402e863d0c4e) (w 0x4005800f0082 0x5201ac027000e 0x181c19d86e708ea 0x1b3403f81251242))))) (q (q (q (q (w 0x1c36987f50db6 0x15ba00ac0410016 0x17ec01c830f0146 0x2841b680470466) (w 0x1fc1be8125024e 0x91400382310ec6 0x126005800f0082 0x49c47a85a90031)) (q (w 0xdf4050892106da 0x3c020824500fe 0x58c2e740198016 0xac03484990c2a) (w 0x1042518129024a 0xdc0288015056a 0x15942da85370016 0x50c04a856f0ae2))) (q (q (w 0xdc00a80490032 0x21a00ac027006a 0x49c01f4019806e 0x15742c385ad0032) (w 0x1d54409856f0ae6 0x294436980e30c6e 0x412280150936 0x2c020800f000e)) (q (w 0x23d40ba836a802b 0x4f200cc45910e6 0x3a412f85770f62 0xf0c0558a630b1a) (w 0x183c0a480ed047a 0x20c04e8077015a 0xe42898007013e 0x22340ed835f007a)))) (q (q (q (w 0x23421883f707aa 0xc3c53a80c51242 0x256422c88f510c2 0x914020837d0032) (w 0x6600a800f0016 0xad413184c700f5 0x1b4c35d85f314c6 0x6424d80dd038a)) (q (w 0x11ec49083f7011a 0x22bc06288f50862 0x1c289837d14ea 0x3c00a84590082) (w 0xca405440198016 0x142c07083c30752 0x161c2da85350782 0x23242b785710ae6))) (q (q (w 0x195413180b7056a 0xfdc114847b0072 0x22bc1a583d507ca 0x10c0ed812d0262) (w 0x6040d18359010a 0x294411887f50cf2 0xe9422c83170032 0x104007801509c2)) (q (w 0x1c122800b0946 0x3e09981188017 0x1f6a00ac00b1249 0x45200cc0070002) (w 0x35c00d83f70522 0x20408880f908fa 0x97c08e401b819a 0x1ea40f68197002e)))))) (q (q (q (q (w 0x8c3ae87330bae 0x7b4091879e802f 0x1cb432c85cd032e 0x8c00b81bf056a) (w 0x14c0a980770fb6 0xdc02082730036 0x22c05c8019020e 0x5b408e4017802a)) (q (w 0x3fc106816b01ee 0x3e405f800901ae 0x33400b807f0192 0x2605c8007002a) (w 0x20a00ac00b00e1 0x10401488f507ee 0x2241be805b14ea 0x1c31180010a62))) (q (q (w 0x110c00580090946 0xcec02a4015802a 0xdf402d89210c06 0xdc02086990d52) (w 0x1a3c346801500fe 0x56004800b000e 0x5e00380010939 0x1940068165001d)) (q (w 0x64c00f400f8012 0x7404f80108033 0x4c0cb801901be 0xb0c008c037036a) (w 0x1401b81b5001e 0x4e00a8009002e 0x5e03f807d0011 0xdc04981b5001d)))) (q (q (q (w 0x4c00b80050022 0xb2002c0150012 0x42c15483c3061e 0x15b40cb803b015e) (w 0x18f4012825f0046 0x20413b847c8023 0x161c0088077001e 0x189431f88bf0ade)) (q (w 0x22c012825f0046 0x10401b804500c2 0x5400480070002 0x6cc07c400f800a) (w 0x334007807f0192 0x3e00a8009000a 0x5140a58367036d 0x116408189591446))) (w 0x140668025001e 0x28c4002c009002a 0x13 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136352328269855),(1,1040455772025577518),(2,13893058606),(3,1581242),(4,15436734650),(5,1523767),(6,98967590600843),(16,475417033834928809845897781295),(17,127005874454574),(18,1085494516138827822),(20,1121528813870317776),(23,37782879876059936313393181),(24,1134992875118633051),(25,187),(27,219),(29,1040432131183132718),(32,253),(35,1135012671697158205),(42,596749967690269139898234003485),(44,2398346971400487780369),(45,12215099446),(48,14362820694),(50,1085468126852767790),(55,113813010768017),(57,87420772114478),(60,87420772081710),(64,1040432129304018990),(66,132505379938498),(79,1121528812326428718),(82,1966286),(83,247603725516224686323537100806),(86,9187564043223227007144),(94,96768433111086),(96,74960558977053760920043654),(99,7084346956007787855919),(102,127005875298350),(109,1966127),(110,7084382987553854324783),(114,1085495067773780144),(121,8892141388778313203742),(126,16174833742),(130,58639691477374792870477870),(135,8892375595202806685742),(139,1085462628623540270),(159,1040432129908039726),(161,16644685944),(162,1044962120432017454),(163,873796743799586950),(173,16443531443),(175,1121528813870022824),(187,2007267),(192,136905372786861),(194,127006882013353),(198,1884366),(200,539789615453954977121853235222),(207,9298280541963484004523),(209,136905372786901),(210,101167351980179),(214,1121528813870047413),(215,4612172457769041354800),(218,1121528812997632181),(220,2213875024314985824278),(242,100616455315603),(260,136351656960057),(266,1693481561116835896),(270,75264155630656302309892268),(272,8560329705974532849870),(330,963870386419859479),(360,2398342472749400956954),(395,138554640228553),(400,963883583378350214),(403,12885426223),(571,7708172341677700124820318760296474),(649,1121528813870244013),(653,119310837670039),(711,3383643),(726,3449209),(730,3416445),(810,13825671192),(978,113261912350774),(1009,13825720350),(1048,132506722107501),(1072,132505044336838),(1073,2213875024314985824270),(1081,1121528813870252208),(1090,1085494518957400233),(1130,2398346977998698528794),(1156,1121530463137489065),(1168,132505044336782),(1171,12214255663),(1184,1040445877024710791),(1196,1121528813870399654),(1301,837769589873303595),(1320,1687599),(1329,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4002849b0c6d 0x2c493400f800e 0x36c0024011800a 0x5624d86ba8027) (w 0x7940d784491061 0x1d42e780c103c2 0xcec490886100de 0xc430a875700aa)) (q (w 0x54193849b0e56 0x3f401b8941024a 0x44020801306fa 0x240028361000e) (w 0x9ac053400f801e 0x77c031805f0162 0x218c0dc82d103ba 0x4d42ef8a2b11aa))) (q (q (w 0xacc07780590b86 0x1a6c311805b0c06 0x1c347868d0c8a 0x2422008c0050016) (w 0x6b4056888502ee 0x3c00880090a26 0x5dc4ac40118026 0x3740638a6302fa)) (q (w 0xdf428988730252 0x1400380090026 0x51a002c011001e 0x20401d807900e6) (w 0x3e00280a48013 0x1c00080050fc5 0x46002818c8003 0x2c00380230d1d)))) (q (q (q (w 0x2b40d6805a8027 0x1c087809f0276 0xfdc0c084590016 0x3c0d180850052) (w 0xad40c840158002 0xa5401b8a2b0d52 0x1c347868d00b6 0x146c12c40178016)) (q (w 0x298c0be818502b6 0x5c0d6821d015a 0xfdc1108041002a 0x214072802907ca) (w 0x116400281a30302 0x5600780110002 0x3cc020819f0179 0x18b425081ad019a))) (q (q (w 0x2c00880150c46 0x6000800f000a 0x16d423b4015824a 0x15c4207802f0b1e) (w 0x10416e86a90ade 0x1a6435080f50412 0x16c30182b3006e 0x1c347868d0d2a)) (q (w 0x5e00080050016 0x4c36680210da5 0x1400386ab0d92 0x4e0008011006e) (w 0x16b40a283db0429 0x15cc190865500c2 0xb7406780c301a6 0x4fc12f80090286))))) (q (q (w 0x4c18b8005004a 0x440208015008e 0x1c0008017001e 0x1e92003c00514a2) (w 0x2600586a1000a 0x3608b80650019 0x42009c1a50209 0x34009828302be)) (q (w 0x1c0008037036a 0x2942000c00f0012 0xa000c001000a 0x1a4c36f80110942) (w 0x1400082fb05ea 0x330016 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h55 h57 h80 h112 h117 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1223,(R (R Z2300 u47 47) u61 61),Z3943⟩,⟨Z347,Z1428,Z2767,Z4028⟩,⟨Z658,(R u98 Z1731 98),(R u127 (R u125 Z3163 125) 127),Z4102⟩,⟨(R u82 Z1000 82),Z2047,Z3670,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1274,(R u112 Z2370 112),Z3963⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2826 55) 63),(R Z4045 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),Z1794,Z3318,(R Z4121 u57 57)⟩,⟨(R Z1074 u117 117),Z2106,Z3817,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u98 (R u82 Z2587 82) 98),Z3981⟩,⟨Z542,Z1527,(R u125 Z2957 125),Z4063⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z3465,(R Z4148 u57 57)⟩,⟨(R u55 Z1139 55),(R (R Z2193 u47 47) u59 59),Z3900,(R u55 Z1139 55)⟩⟩,⟨⟨Z315,Z1399,Z2682,(R Z4008 u117 117)⟩,⟨(R Z590 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3071,Z4081⟩,⟨Z917,Z1958,Z3578,(R Z4166 u57 57)⟩,⟨Z1190,Z2253,Z3924,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1228,(R u125 Z2319 125),Z3947⟩,⟨Z353,Z1433,Z2794,Z4032⟩,⟨Z669,(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),Z4108⟩,⟨Z1021,Z2056,Z3718,Z1021⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2380,Z3967⟩,⟨Z472,(R u125 Z1491 125),Z2901,Z4049⟩,⟨(R u112 (R u80 Z812 80) 112),(R u34 Z1803 34),Z3327,Z4127⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2630,Z3986⟩,⟨Z550,Z1534,Z2977,Z4067⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u117 117),Z3493,Z4154⟩,⟨Z1156,Z2205,Z3906,Z1156⟩⟩,⟨⟨Z329,Z1404,Z2694,(R Z4012 u57 57)⟩,⟨Z618,(R u80 Z1649 80),Z3111,Z4090⟩,⟨Z951,(R (R Z2005 u111 111) u119 119),Z3595,Z951⟩,⟨Z1199,Z2257,Z3928,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1236,Z2349,Z3951⟩,⟨Z406,Z1440,(R u63 (R u55 Z2811 55) 63),Z4036⟩,⟨Z724,Z1777,(R u125 Z3208 125),Z4112⟩,⟨Z1038,Z2077,Z3735,Z1038⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1303 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3971⟩,⟨Z513,Z1501,(R (R Z2909 u119 119) u128 128),Z4053⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1829 98),Z3339,Z4131⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3866,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1381,(R Z2643 u119 119),Z3994⟩,⟨Z556,Z1549,Z2994,Z4073⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3525,(R Z4158 u117 117)⟩,⟨(R Z1176 u95 95),(R (R Z2221 u111 111) u123 123),Z3914,(R Z1176 u95 95)⟩⟩,⟨⟨Z336,Z1412,Z2699,Z4019⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),(R (R Z3118 u123 123) u128 128),(R Z4094 u117 117)⟩,⟨Z962,(R u112 Z2039 112),Z3615,Z962⟩,⟨Z1210,Z2265,Z3934,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1264,(R u112 Z2359 112),(R Z3958 u57 57)⟩,⟨(R u1 Z423 1),Z1446,(R u63 (R u55 Z2820 55) 63),Z4040⟩,⟨(R (R Z750 u31 31) u47 47),Z1789,Z3220,Z4117⟩,⟨Z1052,Z2093,Z3763,Z1052⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3977⟩,⟨Z524,Z1510,(R u125 Z2945 125),Z4059⟩,⟨(R u112 (R u80 Z823 80) 112),Z1850,Z3458,(R Z4144 u117 117)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3879,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,(R Z1391 u123 123),Z2678,Z3998⟩,⟨Z560,(R (R Z1627 u16 16) u31 31),Z3007,Z4077⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3560,(R Z4162 u57 57)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2232,Z3919,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z343,Z1424,(R u55 Z2716 55),Z4023⟩,⟨Z632,(R u98 (R u65 Z1694 65) 98),(R u127 (R u125 Z3151 125) 127),(R Z4098 u57 57)⟩,⟨Z967,Z2043,Z3620,Z967⟩,⟨Z1214,Z2269,Z3938,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,(R (R Z2302 u47 47) u61 61),Z3944⟩,⟨Z348,Z1429,Z2768,(R Z4029 u117 117)⟩,⟨Z659,(R u98 Z1735 98),(R u127 (R u125 Z3166 125) 127),Z4103⟩,⟨(R u82 Z1007 82),(R u112 Z2051 112),Z3703,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1277,(R u112 Z2371 112),Z3964⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),Z2859,Z4046⟩,⟨(R u80 Z804 80),Z1795,Z3323,Z4122⟩,⟨(R u18 Z1077 18),Z2112,Z3823,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1337,Z2594,Z3982⟩,⟨Z544,Z1528,Z2958,Z4064⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,Z3467,Z4150⟩,⟨(R u55 Z1142 55),(R (R Z2195 u47 47) u59 59),Z3901,(R u55 Z1142 55)⟩⟩,⟨⟨Z317,Z1400,Z2690,Z4009⟩,⟨(R u80 Z597 80),(R (R Z1632 u16 16) u64 64),(R (R Z3092 u59 59) u64 64),Z4082⟩,⟨Z940,Z1985,Z3579,Z4167⟩,⟨Z1191,(R u112 Z2254 112),Z3925,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1229,Z2329,Z3948⟩,⟨(R u80 Z384 80),Z1436,Z2795,Z4033⟩,⟨(R Z694 u16 16),(R u98 Z1740 98),(R (R Z3199 u61 61) u64 64),(R Z4109 u117 117)⟩,⟨Z1023,(R u112 Z2057 112),Z3719,Z1023⟩⟩,⟨⟨Z146,(R u18 Z1290 18),(R u112 (R u80 Z2474 80) 112),Z3968⟩,⟨Z491,(R u125 Z1493 125),Z2904,Z4050⟩,⟨(R u112 (R u80 Z813 80) 112),(R u98 Z1826 98),Z3328,(R Z4128 u117 117)⟩,⟨(R u18 Z1095 18),(R u34 Z2126 34),Z3858,(R u18 Z1095 18)⟩⟩,⟨⟨Z244,Z1369,Z2636,Z3988⟩,⟨Z551,Z1539,Z2978,Z4068⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3496,(R Z4155 u57 57)⟩,⟨Z1158,Z2211,Z3907,Z1158⟩⟩,⟨⟨Z330,Z1406,Z2695,Z4016⟩,⟨Z619,(R (R Z1654 u95 95) u128 128),Z3112,Z4091⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z3596,Z952⟩,⟨Z1200,Z2259,Z3929,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1259 u57 57),(R u112 Z2356 112),Z3955⟩,⟨(R u1 Z414 1),Z1441,(R u63 (R u55 Z2814 55) 63),Z4037⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1778,(R u125 Z3210 125),Z4113⟩,⟨Z1043,(R Z2088 u57 57),Z3739,Z1043⟩⟩,⟨⟨Z194,(R u18 Z1306 18),(R Z2537 u117 117),Z3974⟩,⟨Z518,Z1503,(R (R Z2910 u119 119) u128 128),Z4054⟩,⟨(R u112 (R u80 Z819 80) 112),(R u98 Z1836 98),Z3341,Z4132⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3873,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R (R Z2645 u119 119) u123 123),Z3995⟩,⟨Z557,Z1550,Z2995,(R Z4074 u117 117)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3547,(R (R Z4159 u57 57) u117 117)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),(R Z3915 u57 57),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1413,(R u55 Z2703 55),Z4020⟩,⟨Z625,(R u34 (R u1 Z1668 1) 34),(R (R Z3119 u123 123) u128 128),Z4095⟩,⟨Z963,Z2040,Z3616,Z963⟩,⟨Z1211,(R u112 Z2266 112),(R Z3935 u117 117),Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1265,(R u112 Z2367 112),Z3959⟩,⟨(R u1 Z426 1),Z1447,(R u63 (R u55 Z2821 55) 63),Z4042⟩,⟨(R u80 Z751 80),Z1790,Z3222,Z4118⟩,⟨Z1063,Z2096,Z3813,Z1063⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),(R Z3978 u57 57)⟩,⟨Z529,Z1513,Z2947,(R Z4060 u117 117)⟩,⟨(R u80 Z824 80),Z1852,Z3460,Z4145⟩,⟨Z1129,(R u98 Z2161 98),Z3881,Z1129⟩⟩,⟨⟨Z309,(R (R Z1392 u95 95) u123 123),Z2679,Z4004⟩,⟨Z562,(R (R Z1628 u31 31) u64 64),Z3010,Z4078⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3561,Z4163⟩,⟨Z1182,Z2233,Z3921,Z1182⟩⟩,⟨⟨Z344,Z1425,Z2753,Z4024⟩,⟨Z634,(R u98 (R u65 Z1695 65) 98),(R u127 (R u125 Z3153 125) 127),Z4099⟩,⟨(R u18 Z981 18),Z2044,Z3632,(R u18 Z981 18)⟩,⟨Z1215,Z2273,Z3939,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1226,(R u125 Z2308 125),Z3945⟩,⟨Z350,Z1430,Z2776,Z4030⟩,⟨Z667,(R u98 Z1736 98),(R u125 (R Z3175 u117 117) 125),Z4104⟩,⟨(R u82 Z1009 82),Z2053,Z3706,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1282,Z2374,Z3965⟩,⟨Z459,Z1478,Z2897,(R Z4047 u57 57)⟩,⟨(R u112 (R u80 Z807 80) 112),Z1796,Z3324,Z4123⟩,⟨(R u18 Z1082 18),Z2115,Z3848,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,Z2623,Z3983⟩,⟨Z546,Z1530,(R Z2962 u123 123),Z4065⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,Z3488,Z4152⟩,⟨(R u55 Z1145 55),(R (R Z2196 u47 47) u59 59),Z3902,(R u55 Z1145 55)⟩⟩,⟨⟨Z318,Z1401,Z2691,Z4010⟩,⟨(R u80 Z598 80),(R u80 Z1644 80),(R (R Z3093 u59 59) u64 64),Z4083⟩,⟨Z948,Z1988,Z3589,Z948⟩,⟨Z1192,(R u112 Z2255 112),Z3926,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1234,Z2335,Z3949⟩,⟨(R u80 Z387 80),Z1437,(R Z2804 u117 117),Z4034⟩,⟨(R Z695 u16 16),(R u98 (R Z1745 u66 66) 98),(R (R Z3200 u61 61) u64 64),Z4110⟩,⟨Z1025,Z2060,Z3724,Z1025⟩⟩,⟨⟨Z158,(R u18 Z1293 18),(R u112 (R u80 Z2476 80) 112),Z3969⟩,⟨(R Z507 u66 66),(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),Z4051⟩,⟨(R u80 Z814 80),(R u98 Z1827 98),Z3333,Z4129⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3860,(R u82 Z1103 82)⟩⟩,⟨⟨Z247,Z1370,(R (R Z2641 u119 119) u123 123),Z3991⟩,⟨Z554,Z1540,(R Z2989 u57 57),Z4069⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),Z3503,Z4156⟩,⟨Z1161,(R (R Z2217 u111 111) u123 123),Z3908,Z1161⟩⟩,⟨⟨Z333,Z1407,Z2696,Z4017⟩,⟨Z620,Z1659,Z3113,Z4092⟩,⟨Z960,(R (R Z2009 u111 111) u119 119),Z3613,Z960⟩,⟨Z1202,(R u112 Z2261 112),Z3930,Z1202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1260 u57 57),(R u112 Z2357 112),(R Z3956 u117 117)⟩,⟨(R u1 Z420 1),Z1443,(R u63 (R u55 Z2815 55) 63),Z4038⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1779,(R u125 Z3211 125),Z4114⟩,⟨Z1046,(R Z2089 u57 57),Z3741,Z1046⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1308 18),(R Z2539 u117 117),Z3975⟩,⟨Z519,Z1504,(R u125 Z2943 125),Z4055⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1837 98),Z3434,Z4142⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3874,(R u82 Z1114 82)⟩⟩,⟨⟨Z302,(R (R Z1389 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3996⟩,⟨Z558,Z1551,Z3003,Z4075⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3553,(R Z4160 u117 117)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3916,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z341,Z1421,(R u55 Z2704 55),Z4021⟩,⟨Z628,(R u98 (R u65 Z1689 65) 98),(R (R Z3120 u123 123) u128 128),Z4096⟩,⟨Z964,Z2041,Z3618,Z964⟩,⟨Z1212,(R u112 Z2267 112),Z3936,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1271,(R u112 Z2368 112),Z3960⟩,⟨(R u65 Z443 65),Z1453,(R u63 (R u55 Z2823 55) 63),Z4043⟩,⟨(R u80 Z752 80),Z1791,(R Z3229 u128 128),(R Z4119 u117 117)⟩,⟨(R Z1071 u117 117),Z2100,Z3814,(R Z1071 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3979⟩,⟨Z531,Z1514,(R u125 Z2955 125),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z3462,Z4146⟩,⟨(R u55 Z1133 55),Z2170,Z3896,(R u55 Z1133 55)⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2680,Z4006⟩,⟨Z564,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3016,Z4079⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z3572,Z4164⟩,⟨Z1184,(R u112 Z2250 112),Z3922,Z1184⟩⟩,⟨⟨Z345,Z1426,Z2755,Z4026⟩,⟨Z656,(R u34 (R Z1729 u2 2) 34),(R u127 (R u125 Z3154 125) 127),Z4100⟩,⟨(R u82 Z997 82),(R u112 Z2045 112),Z3639,(R u82 Z997 82)⟩,⟨Z1217,(R (R Z2297 u47 47) u61 61),Z3940,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1227,(R u125 Z2310 125),Z3946⟩,⟨Z351,Z1432,Z2793,(R Z4031 u57 57)⟩,⟨Z668,(R u98 Z1737 98),Z3177,Z4107⟩,⟨(R u82 Z1011 82),(R u112 Z2054 112),Z3716,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1286,Z2375,Z3966⟩,⟨Z460,(R u125 Z1480 125),Z2898,Z4048⟩,⟨(R u112 (R u80 Z810 80) 112),Z1799,Z3325,Z4126⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3849,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2624,Z3984⟩,⟨Z548,Z1532,Z2965,Z4066⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1899 u117 117),Z3491,(R Z4153 u117 117)⟩,⟨(R u55 Z1148 55),Z2200,Z3903,(R u55 Z1148 55)⟩⟩,⟨⟨Z320,Z1403,Z2692,(R Z4011 u57 57)⟩,⟨(R u80 Z608 80),(R u80 Z1646 80),(R (R Z3096 u59 59) u64 64),Z4084⟩,⟨Z950,Z1991,Z3591,Z950⟩,⟨Z1196,(R u112 Z2256 112),Z3927,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1235,Z2339,Z3950⟩,⟨(R u80 Z388 80),Z1438,(R u63 (R u55 Z2808 55) 63),Z4035⟩,⟨Z722,Z1746,(R (R Z3201 u61 61) u64 64),(R Z4111 u57 57)⟩,⟨Z1032,Z2064,Z3733,Z1032⟩⟩,⟨⟨Z159,(R u18 Z1297 18),(R u112 (R u80 Z2479 80) 112),Z3970⟩,⟨Z512,Z1500,(R (R Z2907 u119 119) u128 128),Z4052⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1828 98),Z3337,(R Z4130 u57 57)⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3861,(R u82 Z1107 82)⟩⟩,⟨⟨Z262,Z1375,(R (R Z2642 u119 119) u123 123),Z3992⟩,⟨Z555,Z1541,Z2992,Z4072⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),Z3521,Z4157⟩,⟨Z1167,(R (R Z2219 u111 111) u123 123),(R Z3913 u117 117),Z1167⟩⟩,⟨⟨Z335,Z1411,Z2697,Z4018⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z3117,(R Z4093 u117 117)⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z3614,Z961⟩,⟨Z1205,(R u112 Z2262 112),Z3933,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,(R u112 Z2358 112),Z3957⟩,⟨(R u1 Z421 1),Z1445,(R u63 (R u55 Z2817 55) 63),Z4039⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1780,(R u125 Z3212 125),Z4116⟩,⟨Z1051,Z2091,Z3756,Z1051⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),(R Z3976 u117 117)⟩,⟨Z522,Z1509,(R u125 Z2944 125),Z4058⟩,⟨(R u112 (R u80 Z822 80) 112),(R u98 Z1839 98),Z3452,(R Z4143 u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3875,(R u82 Z1115 82)⟩⟩,⟨⟨Z305,(R (R Z1390 u95 95) u123 123),Z2647,Z3997⟩,⟨Z559,Z1606,Z3004,(R Z4076 u57 57)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3559,(R Z4161 u117 117)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2227,Z3917,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1423,Z2710,Z4022⟩,⟨Z630,(R u98 (R u65 Z1692 65) 98),(R (R Z3122 u123 123) u128 128),(R Z4097 u57 57)⟩,⟨Z966,(R u112 Z2042 112),Z3619,Z966⟩,⟨Z1213,(R u112 Z2268 112),(R Z3937 u57 57),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1273,(R u112 Z2369 112),Z3962⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),Z4044⟩,⟨(R u80 Z755 80),Z1792,Z3317,Z4120⟩,⟨(R Z1072 u117 117),Z2103,Z3816,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),Z3980⟩,⟨Z541,Z1516,(R u125 Z2956 125),(R Z4062 u57 57)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z3463,(R Z4147 u57 57)⟩,⟨(R u55 Z1136 55),(R (R Z2191 u47 47) u59 59),Z3897,(R u55 Z1136 55)⟩⟩,⟨⟨Z314,Z1394,Z2681,(R Z4007 u117 117)⟩,⟨(R Z588 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3017,Z4080⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3575,(R Z4165 u57 57)⟩,⟨Z1187,Z2252,Z3923,Z1187⟩⟩,⟨⟨Z346,Z1427,Z2761,Z4027⟩,⟨Z657,(R u98 Z1730 98),(R u127 (R u125 Z3162 125) 127),Z4101⟩,⟨(R u82 Z998 82),(R u112 Z2046 112),Z3641,(R u82 Z998 82)⟩,⟨Z1218,(R (R Z2299 u47 47) u61 61),Z3942,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
