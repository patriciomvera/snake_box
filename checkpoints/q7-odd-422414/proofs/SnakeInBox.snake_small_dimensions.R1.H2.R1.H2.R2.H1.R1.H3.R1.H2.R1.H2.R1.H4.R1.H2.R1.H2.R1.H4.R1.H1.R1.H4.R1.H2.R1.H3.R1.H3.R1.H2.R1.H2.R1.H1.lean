import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2522499 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473761) (lf 155655) (lf 155655)) (node (lf 87421577519247) (lf 16643981413) (lf 87421577519247) (lf 87421577519247)) (lf 11953940565911115726914) (lf 1089997568963535010)) (node (node (lf 95118293049483) (lf 10939990040) (lf 95118293049483) (lf 95118293049483)) (lf 1026919682631073954) (lf 14027432139) (lf 9298240007368016167084)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 97318524477583) (lf 118211795902611) (lf 136905641238745)) (node (node (lf 101715631349897) (lf 15033172032) (lf 101715631349897) (lf 101715631349897)) (lf 3691405351) (lf 136903761928345) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3539307) (lf 2617434119) (lf 2617434119)) (node (lf 53328528793617) (lf 136355683172466) (lf 53328528793617) (lf 53328528793617)) (lf 118210990497927) (lf 127008828350631)) (node (node (lf 25840603750411) (lf 86871887822876) (lf 25840603750411) (lf 25840603750411)) (lf 7046897705) (lf 1504245711217672206) (lf 1990771)) (node (node (lf 1220629) (lf 102266258800686) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 7852433429) (lf 1925307)) (node (node (lf 32437673615379) (lf 16643981379) (lf 32437673615379) (lf 32437673615379)) (lf 136901614280857) (lf 990912328639266970) (lf 3309875))) (node (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123705863954585) (lf 14564270279) (lf 9150634525732254580904)) (node (node (lf 113811198697611) (lf 138548935098396) (lf 113811198697611) (lf 113811198697611)) (lf 102816082665643) (lf 62128917192777) (lf 68727597867093)) (node (node (lf 47830836387863) (lf 524342) (lf 47830836387863) (lf 47830836387863)) (lf 1080961228892078224) (lf 5839151127) (lf 3293443)) (node (node (lf 120409073885339) (lf 15369683030) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 121510733455517) (lf 3506497))) (node (node (node (lf 9597722763) (lf 9664118800) (lf 9597722763) (lf 9597722763)) (lf 1859747) (lf 129206509478091) (lf 62129722712141)) (node (node (lf 114908697059465) (lf 138549069316126) (lf 114908697059465) (lf 114908697059465)) (lf 12684992683) (lf 132505178546321) (lf 942183)) (node (node (lf 963853893275631750) (lf 113262180548666) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825639445) (lf 103972048106303450790821912) (lf 3424531)) (node (node (lf 121506572230805) (lf 15033213024) (lf 121506572230805) (lf 121506572230805)) (lf 1135011022429913244) (lf 1585320401323098144) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 87971601793166) (lf 128658296356966) (lf 87971601793166) (lf 87971601793166)) (lf 1745101) (lf 893029)) (node (node (lf 112711552868493) (lf 10201071640) (lf 112711552868493) (lf 112711552868493)) (lf 88859811120682653817520134) (lf 14832771277) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 15436374118) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 792729753094504590) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 7969822186296669536392) (lf 16107044928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 1794139) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (lf 53328528777241) (lf 127008023044231) (lf 127008761233574)) (node (node (lf 43433863667727) (lf 102265050841116) (lf 43433863667727) (lf 43433863667727)) (lf 15637749927) (lf 936862535504150670) (lf 64329148424243)) (node (node (lf 10182981059645553156114) (lf 117659421818926) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446953) (lf 14295916693) (lf 1711436585663037532)) (node (node (lf 50031738740763) (lf 123159127523406) (lf 50031738740763) (lf 50031738740763)) (lf 136351858458776) (lf 68725987057755) (lf 3211577))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 123705863938193) (lf 15638077641) (lf 1630362445917470794)) (node (node (lf 113811198828687) (lf 102265185058846) (lf 113811198828687) (lf 113811198828687)) (lf 129205167055019) (lf 114912858316945) (lf 136905641320661)) (node (node (lf 30238650327047) (lf 14630469686) (lf 30238650327047) (lf 30238650327047)) (lf 63225878470707) (lf 118211661586583) (lf 3514795)) (node (node (lf 120407194820747) (lf 133055269191766) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860085) (lf 139103322218701) (lf 3195205))) (node (node (node (lf 10403045515) (lf 117657408552976) (lf 10403045515) (lf 10403045515)) (lf 434217) (lf 120410416439435) (lf 68727060930605)) (node (node (lf 114910844559497) (lf 1335350) (lf 114910844559497) (lf 114910844559497)) (lf 15906250925) (lf 8855378520966094717072) (lf 843831)) (node (node (lf 48932092846103) (lf 12483076154) (lf 48932092846103) (lf 48932092846103)) (lf 12416622771) (lf 123709622509769) (lf 3522841)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208974138999439392) (lf 123709890961617) (lf 3293523)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 18144022470681) (lf 138553901154406) (lf 18144022470681) (lf 18144022470681)) (lf 1630279) (lf 1941733)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (lf 1035920284480454790) (lf 14832738445) (lf 1657386792259289136)) (node (node (lf 14161191059) (lf 16107462768) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 1089990970954113170) (lf 2072819)) (node (node (lf 17044376608787) (lf 13825065027) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023607) (lf 1558296054712647754) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (lf 35736342700049) (lf 5973286983) (lf 136905372803303)) (node (node (lf 113809185431691) (lf 119857237147676) (lf 113809185431691) (lf 113809185431691)) (lf 12416524425) (lf 1712209) (lf 16443662563)) (node (node (lf 117108525703317) (lf 15369355310) (lf 117108525703317) (lf 117108525703317)) (lf 97318524493969) (lf 16443482325) (lf 16980549853)) (node (node (lf 87421711769747) (lf 128656685744206) (lf 87421711769747) (lf 87421711769747)) (lf 1414163272303001642) (lf 68725987057749) (lf 3506491))) (node (node (node (lf 900812294652502150) (lf 3506557) (lf 900812294652502150) (lf 900812294652502150)) (lf 1008894837687255184) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 1187857) (lf 119857371365406) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 132506252353743) (lf 136905641074869)) (node (node (lf 87421443301523) (lf 15435874358) (lf 87421443301523) (lf 87421443301523)) (lf 133602810945683) (lf 118761685827734) (lf 3211529)) (node (node (lf 8043618171440365453450) (lf 14630559834) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723839311901) (lf 139103053652125) (lf 3342661))) (node (node (node (lf 13624369291) (lf 126453501706256) (lf 13624369291) (lf 13624369291)) (lf 1417379) (lf 1053962173263995018) (lf 139104396091627)) (node (node (lf 7674638256168252850316) (lf 1335360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488486540) (lf 1728595) (lf 8121131113)) (node (node (lf 84122774184073) (lf 131953878499386) (lf 84122774184073) (lf 84122774184073)) (lf 16443187381) (lf 119311441666201) (lf 3490077)) (node (node (lf 1302559) (lf 15435874405) (lf 1302559) (lf 1302559)) (lf 1441187618644951072) (lf 123709823844512) (lf 3391835)))) (node (node (node (node (lf 4764803079) (lf 3359083) (lf 4764803079) (lf 4764803079)) (node (lf 18144022437905) (lf 138554169589866) (lf 18144022437905) (lf 18144022437905)) (lf 98531217821732469624815622) (lf 7047274567)) (node (node (lf 43431850270727) (lf 131951596797976) (lf 43431850270727) (lf 43431850270727)) (lf 7046766631) (lf 44535523139599) (lf 132506990739632)) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 6241853525) (lf 1990891)) (node (node (lf 32437539397651) (lf 15435874371) (lf 32437539397651) (lf 32437539397651)) (lf 35737953443865) (lf 1558295504352788506) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3277173) (lf 13355901063) (lf 13355901063)) (lf 88521357631641) (lf 7047159881) (lf 136904835915945)) (node (node (lf 113810124972175) (lf 128653330300956) (lf 113810124972175) (lf 113810124972175)) (lf 58827831877675) (lf 62128917192783) (lf 1099011914909499570)) (node (node (lf 1237015) (lf 133052584837166) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 1761367) (lf 3187075)) (node (node (lf 102814874558611) (lf 138552290541646) (lf 102814874558611) (lf 102814874558611)) (lf 12685107371) (lf 123709890978005) (lf 3375425))) (node (node (node (lf 1812062219) (lf 85771570872336) (lf 1812062219) (lf 1812062219)) (lf 811043) (lf 50033081278475) (lf 15772246187)) (node (node (lf 82209907356971112272592904) (lf 128653464518686) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7315267629) (lf 123709085556881) (lf 991347)) (node (node (lf 118207768879239) (lf 16643981366) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 53332287332377) (lf 3326221)) (node (node (lf 51131384569883) (lf 131956025983066) (lf 51131384569883) (lf 51131384569883)) (lf 139100905971869) (lf 9298154428528259072156) (lf 3162443))) (node (node (node (lf 9887797121270329483274) (lf 136349106503696) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1876137) (lf 7315497035) (lf 139104396091565)) (node (node (lf 1812111379) (lf 14362632278) (lf 1812111379) (lf 1812111379)) (lf 1360113478899384334) (lf 63228026183699) (lf 8121032761)) (node (node (lf 101715094462601) (lf 548928) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3440927)) (node (node (lf 1288046537603203086) (lf 16107044965) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 680003) (lf 1859683) (lf 3244381))))) (node (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 720663361889681550) (lf 16644874360) (lf 720663361889681550) (lf 720663361889681550)) (lf 1679561) (lf 1089999767986790562)) (node (node (lf 112710479093899) (lf 95667712540696) (lf 112710479093899) (lf 112710479093899)) (lf 1368103) (lf 14832738507) (lf 8855504637150434525356)) (node (node (lf 3422773267) (lf 1335397) (lf 3422773267) (lf 3422773267)) (lf 96218744414351) (lf 133605361361107) (lf 136905641238713)) (node (node (lf 6789122479188201341064) (lf 1876032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405335) (lf 9150593986187843240136) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293663) (lf 138554706460786) (lf 53330676293663) (lf 53330676293663)) (lf 127008023109831) (lf 127558852821190)) (node (node (lf 43432789794827) (lf 10940022812) (lf 43432789794827) (lf 43432789794827)) (lf 11879653543) (lf 114912858300559) (lf 7852679267)) (node (node (lf 15944596496403) (lf 11677466670) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 14564368595) (lf 1794235)) (node (node (lf 50029859659795) (lf 16912449603) (lf 50029859659795) (lf 50029859659795)) (lf 136901614182553) (lf 1810525) (lf 3326259))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 123705863954577) (lf 15638012103) (lf 9150666052578913616040)) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (lf 96218878664843) (lf 62128917192721) (lf 68727597867061)) (node (node (lf 47832447000599) (lf 548918) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 119311441748167) (lf 3326211)) (node (node (lf 102815008776339) (lf 126458199326806) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026797) (lf 121510733389981) (lf 3522881))) (node (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (lf 368675) (lf 113813212455051) (lf 68726792478797)) (node (node (lf 97317584773263) (lf 11677319203) (lf 97317584773263) (lf 97317584773263)) (lf 15906218155) (lf 132506252353681) (lf 942167)) (node (node (lf 963857191810515078) (lf 117660227125306) (lf 963857191810515078) (lf 963857191810515078)) (lf 7852204085) (lf 123709622509781) (lf 3326229)) (node (node (lf 121506572181645) (lf 15369764960) (lf 121506572181645) (lf 121506572181645)) (lf 1135011022429847708) (lf 1585320401323032608) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 87971601760398) (lf 131956831289446) (lf 87971601760398) (lf 87971601760398)) (lf 1876173) (lf 958565)) (node (node (lf 112711552966797) (lf 113259898847256) (lf 112711552966797) (lf 112711552966797)) (lf 127005338443943) (lf 15906513101) (lf 1657386792527921232)) (node (node (lf 10134659219) (lf 15704342563) (lf 10134659219) (lf 10134659219)) (lf 96768768688270) (lf 1089990970954121427) (lf 136905573990584)) (node (node (lf 7969822190145161576584) (lf 16241279040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 51133398278171) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (lf 35736342732817) (lf 963883583378350214) (lf 1908841)) (node (node (lf 81605370723237347941498886) (lf 10469507100) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12416589993) (lf 114363102478478) (lf 7718330451)) (node (node (lf 86321931657363) (lf 119858445107246) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 14832836821) (lf 1711436585663037500)) (node (node (lf 50031738707987) (lf 13825253454) (lf 50031738707987) (lf 50031738707987)) (lf 136351858360472) (lf 53332555816989) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 123705863905425) (lf 14027399305) (lf 1630362445917470762)) (node (node (lf 6420178585566483398790) (lf 10603724830) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361715851) (lf 123709085573321) (lf 136905641320629)) (node (node (lf 47830836371463) (lf 15033172022) (lf 47830836371463) (lf 47830836371463)) (lf 63225878437907) (lf 118761685926086) (lf 3547567)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860061) (lf 123709890863261) (lf 3227973))) (node (node (node (lf 11476787339) (lf 119856431841296) (lf 11476787339) (lf 11476787339)) (lf 434221) (lf 129206509461643) (lf 110016382146554406048989228)) (node (node (lf 114910844690577) (lf 12482723875) (lf 114910844690577) (lf 114910844690577)) (lf 12684992653) (lf 8855446076609906966672) (lf 712759)) (node (node (lf 84626873552489231146975240) (lf 15369453626) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16443154611) (lf 136904298930391) (lf 3244315)) (node (node (lf 8117414157133615939724) (lf 133055940280416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1441187618913452080) (lf 123709890961569) (lf 3342675)))) (node (node (node (node (lf 1335443) (lf 3260777) (lf 1335443) (lf 1335443)) (node (lf 18144022470673) (lf 131957099724906) (lf 18144022470673) (lf 18144022470673)) (lf 43435608825863) (lf 2007269)) (node (node (lf 17043571204107) (lf 15369175064) (lf 17043571204107) (lf 17043571204107)) (lf 1035923583015338118) (lf 15906480269) (lf 132507057660081)) (node (node (lf 10403111059) (lf 16241279011) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 5973385299) (lf 2072811)) (node (node (lf 17044376608779) (lf 14362001475) (lf 17044376608779) (lf 17044376608779)) (lf 66524279136281) (lf 1558296054712647706) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 53328528744465) (lf 7047028807) (lf 132506789404873)) (node (node (lf 87420906365063) (lf 123155772080156) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 53331750412365) (lf 16443662547)) (node (node (lf 954848893111279762) (lf 126455514972206) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849705) (lf 14832803989) (lf 16980484317)) (node (node (lf 87421711769739) (lf 131955220676686) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272303001626) (lf 68725987057741) (lf 3522875))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (lf 319523) (lf 1663051) (lf 15772442827)) (node (node (lf 26939175854093) (lf 123155906297886) (lf 26939175854093) (lf 26939175854093)) (lf 4094009387) (lf 123709085573265) (lf 9150688575524852891828)) (node (node (lf 118207768879251) (lf 15704342582) (lf 118207768879251) (lf 118207768879251)) (lf 837768498751226002) (lf 118211594469526) (lf 3326217)) (node (node (lf 8043618172539877081226) (lf 15369715802) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 95509714816837451367415836) (lf 9298167940976811344076) (lf 3162439))) (node (node (node (lf 13624500363) (lf 128652524994576) (lf 13624500363) (lf 13624500363)) (lf 1482915) (lf 1053962173398212746) (lf 132507057873101)) (node (node (lf 7674638256168252833928) (lf 1335363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 63228026200147) (lf 8121131097)) (node (node (lf 101715094462613) (lf 133053390143546) (lf 101715094462613) (lf 101715094462613)) (lf 12685058197) (lf 136903762043033) (lf 3522845)) (node (node (lf 1288047087694594070) (lf 15436914790) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 11806208974138999439392) (lf 123709823778976) (lf 3473755)))) (node (node (node (node (lf 1543626759) (lf 3391851) (lf 1543626759) (lf 1543626759)) (node (lf 35736342749209) (lf 133057014022256) (lf 35736342749209) (lf 35736342749209)) (lf 118211393167559) (lf 7047274535)) (node (node (lf 25840603766799) (lf 133051108442136) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 1504246261309063238) (lf 132506990543024)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 35737416622097) (lf 7852466261) (lf 1990875)) (node (node (lf 50029725442067) (lf 15704342595) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023593) (lf 121510733439179) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (lf 88521357631633) (lf 5973286921) (lf 136905372803273)) (node (node (lf 113811198713999) (lf 131951865233436) (lf 113811198713999) (lf 113811198713999)) (lf 58827831894059) (lf 53331750412305) (lf 2007157)) (node (node (lf 17044108140563) (lf 136351119769646) (lf 17044108140563) (lf 17044108140563)) (lf 797232803100295312) (lf 5973401683) (lf 3195139)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (lf 12550758555) (lf 123709890977997) (lf 3408193))) (node (node (node (lf 5033287691) (lf 86871082516496) (lf 5033287691) (lf 5033287691)) (lf 1368227) (lf 99739700883462732043010058) (lf 1062978719843958954)) (node (node (lf 82209907429036952849072140) (lf 131951999451166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315365933) (lf 132505178579089) (lf 991335)) (node (node (lf 118208171532435) (lf 16912449590) (lf 118208171532435) (lf 118208171532435)) (lf 3557187605) (lf 66526963769417) (lf 3244303)) (node (node (lf 85835946946058649289785356) (lf 133055537627226) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905906333) (lf 1843297) (lf 3359055))) (node (node (node (lf 9887797121271134789642) (lf 138548129792016) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1482925) (lf 7315529805) (lf 132507057627309)) (node (node (lf 3422724115) (lf 14630469667) (lf 3422724115) (lf 3422724115)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 8120901689)) (node (node (lf 101715631349909) (lf 13825065024) (lf 101715631349909) (lf 101715631349909)) (lf 3825655859) (lf 136904298930377) (lf 3473695)) (node (node (lf 88521357615255) (lf 16108003440) (lf 88521357615255) (lf 88521357615255)) (lf 811075) (lf 106994141352965631956762658) (lf 3318163))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 720663361889681550) (lf 16912449637) (lf 720663361889681550) (lf 720663361889681550)) (lf 1745097) (lf 827491)) (node (node (lf 95118293082253) (lf 10200989720) (lf 95118293082253) (lf 95118293082253)) (lf 30239724199943) (lf 15906480331) (lf 9298226494919463764140)) (node (node (lf 5570256915) (lf 1876131) (lf 5570256915) (lf 5570256915)) (lf 792729753094504590) (lf 133605361377491) (lf 136904835801273)) (node (node (lf 7969714099905612644488) (lf 15435874368) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691307031) (lf 8265118743802991411352) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (node (lf 18143888220177) (lf 138555109113976) (lf 18143888220177) (lf 18143888220177)) (lf 118211393151111) (lf 127558852821158)) (node (node (lf 25840603750407) (lf 95667980976156) (lf 25840603750407) (lf 25840603750407)) (lf 12416524455) (lf 114912858267791) (lf 7852679251)) (node (node (lf 29138736029715) (lf 11677491246) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672337) (lf 14832804051) (lf 1135040162709586106)) (node (node (lf 32437673615371) (lf 117661569302606) (lf 32437673615371) (lf 32437673615371)) (lf 101716906541208) (lf 53332555817045) (lf 3473717))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (lf 88521223381137) (lf 13490512009) (lf 1925227)) (node (node (lf 113810124955783) (lf 95668115193886) (lf 113810124955783) (lf 113810124955783)) (lf 129204361732267) (lf 123709085573325) (lf 112434528969722038816768052)) (node (node (lf 30238650327059) (lf 13825065014) (lf 30238650327059) (lf 30238650327059)) (lf 32439284441139) (lf 119311441748119) (lf 3350935)) (node (node (lf 120407194820755) (lf 128657222615126) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026781) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 11476770955) (lf 9664200720) (lf 11476770955) (lf 11476770955)) (lf 434211) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 114908697043081) (lf 11678277678) (lf 114908697043081) (lf 114908697043081)) (lf 12685025453) (lf 8855446076609906966728) (lf 942135)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 4094074901) (lf 136903762043093) (lf 3211543)) (node (node (lf 6936696433977169445004) (lf 126458870415456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1135011022027194524) (lf 1585320401054597152) (lf 3162451)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 87421510402190) (lf 133056342933606) (lf 87421510402190) (lf 87421510402190)) (lf 1876181) (lf 1876195)) (node (node (lf 918828891648401546) (lf 117657945423896) (lf 918828891648401546) (lf 918828891648401546)) (lf 127005338427527) (lf 14027432077) (lf 1657386792527921200)) (node (node (lf 10403094675) (lf 15704809578) (lf 10403094675) (lf 10403094675)) (lf 96768768655502) (lf 981902380739747986) (lf 1121530463204868280)) (node (node (lf 7969822190145161560200) (lf 16643981376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558569) (lf 51133398212635) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (lf 53328528777233) (lf 1035941177416278150) (lf 66528037642343)) (node (node (lf 87420906365067) (lf 113260167282716) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 114363102445710) (lf 7718330419)) (node (node (lf 99516339626131) (lf 123156980039726) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526737) (lf 16443449557) (lf 1711436585662906428)) (node (node (lf 50031738707979) (lf 15369617486) (lf 50031738707979) (lf 50031738707979)) (lf 1531963) (lf 68725718605909) (lf 3391803))) (node (node (node (lf 756688309946753158) (lf 3416479) (lf 756688309946753158) (lf 756688309946753158)) (lf 725166411895472272) (lf 15638143177) (lf 1630362445917274154)) (node (node (lf 7600770206283894702214) (lf 113260301500446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8633913991695816810658) (lf 132505178595529) (lf 139104933028053)) (node (node (lf 47832447049751) (lf 827446) (lf 47832447049751) (lf 47832447049751)) (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3383707)) (node (node (lf 8043618172539944263826) (lf 138552827412566) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 68723839311925) (lf 139103322218653) (lf 3260741))) (node (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (lf 10773348927599370633250) (lf 1053962173398221003) (lf 110016824868412175078228012)) (node (node (lf 6493974569610265067656) (lf 12483584058) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 8855446076609906933904) (lf 13798705061769037660214)) (node (node (lf 84628054252200188107210772) (lf 126456320278586) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685090997) (lf 123709622509721) (lf 3375389)) (node (node (lf 8117414155484147122316) (lf 136354475212896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1441187618913452064) (lf 123709890896033) (lf 3211609)))) (node (node (node (node (lf 89070240874630) (lf 3309929) (lf 89070240874630) (lf 89070240874630)) (node (lf 35736342749213) (lf 133056611369066) (lf 35736342749213) (lf 35736342749213)) (lf 56630687948871) (lf 1892455)) (node (node (lf 43431850270731) (lf 126454038577176) (lf 43431850270731) (lf 43431850270731)) (lf 1384489) (lf 8707854109071898132620) (lf 132506789224625)) (node (node (lf 12013723795) (lf 16241680498) (lf 12013723795) (lf 12013723795)) (lf 26941189365777) (lf 7852433491) (lf 2072795)) (node (node (lf 32437673631771) (lf 14630469699) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542169) (lf 1558296054712582170) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (lf 53330676293657) (lf 5973352521) (lf 132506789404841)) (node (node (lf 113809185431687) (lf 15369207836) (lf 113809185431687) (lf 113809185431687)) (lf 15637749897) (lf 53331750412361) (lf 134706483716307)) (node (node (lf 954862087250813074) (lf 128654538260526) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849681) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 102815008792731) (lf 133054732320846) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272302936090) (lf 68725987057693) (lf 3326269))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (lf 352291) (lf 50033081294923) (lf 15772442795)) (node (node (lf 44533509398541) (lf 15369224222) (lf 44533509398541) (lf 44533509398541)) (lf 4094042157) (lf 132505178595473) (lf 9298262528114529304756)) (node (node (lf 87421443301511) (lf 16107044918) (lf 87421443301511) (lf 87421443301511)) (lf 1089970077883973778) (lf 1777753) (lf 3195149)) (node (node (lf 1286173) (lf 126458467762266) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 9298167940976811344028) (lf 3211591))) (node (node (node (lf 7453250302387237781643) (lf 131951059927056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417385) (lf 1679437) (lf 132507057873069)) (node (node (lf 1204243) (lf 13825761358) (lf 1204243) (lf 1204243)) (lf 1360113478899417126) (lf 63228026216531) (lf 8121131065)) (node (node (lf 119307280507029) (lf 136351925076026) (lf 119307280507029) (lf 119307280507029)) (lf 16443220149) (lf 136904298930389) (lf 3359007)) (node (node (lf 1288047087694594062) (lf 15704342629) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 581699) (lf 123709555343520) (lf 3490139)))) (node (node (node (node (lf 2617368583) (lf 3457387) (lf 2617368583) (lf 2617368583)) (node (lf 53328528793625) (lf 136355548954736) (lf 53328528793625) (lf 53328528793625)) (lf 127007486189767) (lf 128108608643271)) (node (node (lf 43432789811215) (lf 136349643374616) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 1504246261309063182) (lf 132506722107568)) (node (node (lf 14161436819) (lf 16912769148) (lf 14161436819) (lf 14161436819)) (lf 62126769446959) (lf 5973385237) (lf 1990843)) (node (node (lf 32437539397643) (lf 16107044931) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023577) (lf 121510733439131) (lf 3522863))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 22541666230281) (lf 22541666230281)) (lf 123705863954589) (lf 7047028745) (lf 136905372803241)) (node (node (lf 96217938911371) (lf 133051376877596) (lf 96217938911371) (lf 96217938911371)) (lf 58827831861259) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 17044108140551) (lf 138550143057966) (lf 17044108140551) (lf 17044108140551)) (lf 1080961229026328720) (lf 5973401623) (lf 3227907)) (node (node (lf 102814874558603) (lf 123159664394326) (lf 102814874558603) (lf 102814874558603)) (lf 846779546229620890) (lf 139103322218715) (lf 3440961))) (node (node (node (lf 2885902347) (lf 10939924496) (lf 2885902347) (lf 2885902347)) (lf 1400995) (lf 99740291233316286277107722) (lf 1941613)) (node (node (lf 82209907429036952849072136) (lf 133051511095326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315234829) (lf 132506252353737) (lf 991319)) (node (node (lf 118208171532423) (lf 12482773050) (lf 118208171532423) (lf 118208171532423)) (lf 7852171315) (lf 53332287234073) (lf 3457297)) (node (node (lf 85837127663781805736280084) (lf 136354072559706) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 851282596235411612) (lf 53332287299617) (lf 3408207))) (node (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (lf 1876141) (lf 5436448781) (lf 139104127393965)) (node (node (lf 1812127763) (lf 14631067738) (lf 1812127763) (lf 1812127763)) (lf 97318524510375) (lf 120410953392339) (lf 66528306077785)) (node (node (lf 101715094446217) (lf 14362001472) (lf 101715094446217) (lf 101715094446217)) (lf 3825655847) (lf 123709622395033) (lf 3490079)) (node (node (lf 88521357615247) (lf 16241279077) (lf 88521357615247) (lf 88521357615247)) (lf 630857) (lf 133606435250403) (lf 3375457))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539297) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 87971601793174) (lf 16913309820) (lf 87971601793174) (lf 87971601793174)) (lf 1876169) (lf 860261)) (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (lf 56628540203047) (lf 13758980237) (lf 9298240007367613317292)) (node (node (lf 5570453523) (lf 15435874339) (lf 5570453523) (lf 5570453523)) (lf 96768768688294) (lf 120410953375891) (lf 136905574121688)) (node (node (lf 7969822190145161576596) (lf 15704342592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437233557518980268054) (lf 9150593986187708924056) (lf 3260709))) (node (node (node (lf 79187223900077411688054791) (lf 3342701) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 35736342732825) (lf 127007486173319) (lf 127558852591782)) (node (node (lf 43432789794823) (lf 10469425180) (lf 43432789794823) (lf 43432789794823)) (lf 11342766217) (lf 114363102478534) (lf 7852679219)) (node (node (lf 46731190542357) (lf 113261375242286) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 16443416787) (lf 2072701)) (node (node (lf 50029859659787) (lf 119860592590926) (lf 50029859659787) (lf 50029859659787)) (lf 136351858458792) (lf 53332555817037) (lf 3359031))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (lf 123705863938201) (lf 14564335817) (lf 59930564976683)) (node (node (lf 113811198697607) (lf 10603642910) (lf 113811198697607) (lf 113811198697607)) (lf 102816082649227) (lf 132505178595533) (lf 139104933028083)) (node (node (lf 47830836371475) (lf 14362001462) (lf 47830836371475) (lf 47830836371475)) (lf 32439284424723) (lf 119311441649815) (lf 3482023)) (node (node (lf 102815008776331) (lf 131955757547606) (lf 102815008776331) (lf 102815008776331)) (lf 68723839311931) (lf 123709890928797) (lf 3178821))) (node (node (node (lf 13624254603) (lf 113259361976336) (lf 13624254603) (lf 13624254603)) (lf 368681) (lf 129207314800843) (lf 68727060930637)) (node (node (lf 114910844559501) (lf 442403) (lf 114910844559501) (lf 114910844559501)) (lf 11879686285) (lf 8265082710607389065360) (lf 843863)) (node (node (lf 31337759301653) (lf 123157785346106) (lf 31337759301653) (lf 31337759301653)) (lf 93091568025198314593337364) (lf 119311441764505) (lf 3424537)) (node (node (lf 8117288054694580748428) (lf 128657893703776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221944865) (lf 12986944727638820388896) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 125358554317000) (lf 1908965)) (node (node (lf 918828892453732493) (lf 119856968712216) (lf 918828892453732493) (lf 918828892453732493)) (lf 783718705347707014) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 12013707411) (lf 16107044899) (lf 12013707411) (lf 12013707411)) (lf 96218677297294) (lf 1089990970819895442) (lf 136904768684216)) (node (node (lf 1269787) (lf 16912449600) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 50033349713947) (lf 3309863))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (lf 53330676293661) (lf 1035945575462789254) (lf 108807751456828358694338600)) (node (node (lf 96216999387275) (lf 117658213859356) (lf 96216999387275) (lf 96216999387275)) (lf 15637815465) (lf 113813011087502) (lf 7718199347)) (node (node (lf 99516339658901) (lf 11677769774) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 14564368533) (lf 1711436585126035516)) (node (node (lf 85231410240267290920763402) (lf 126457662455886) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064422427) (lf 68725718605853) (lf 3473723))) (node (node (node (lf 900812294115631238) (lf 3473789) (lf 900812294115631238) (lf 900812294115631238)) (lf 1008894837821472912) (lf 15638012041) (lf 1630361895557480490)) (node (node (lf 7600842263877932630150) (lf 117658348077086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8633913990596238000266) (lf 114912858284177) (lf 139104933028021)) (node (node (lf 84023517546404981246148614) (lf 1876022) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 102816485367955) (lf 118761685926038) (lf 3424519)) (node (node (lf 8043618172539944263818) (lf 123159932829786) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 68723839311917) (lf 139103053717661) (lf 3293509))) (node (node (node (lf 11476885643) (lf 15369109520) (lf 11476885643) (lf 11476885643)) (lf 1384611) (lf 1053955576194228362) (lf 110016824881924623227781164)) (node (node (lf 7674566190327676371080) (lf 524323) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 8855446076609772716176) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 128655343566906) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416622741) (lf 136903762043081) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 138553498501216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1441187618913386528) (lf 123709823844560) (lf 3359067)))) (node (node (node (node (lf 1543577607) (lf 3342697) (lf 1543577607) (lf 1543577607)) (node (lf 53328528793629) (lf 136355146301546) (lf 53328528793629) (lf 53328528793629)) (lf 56630151012359) (lf 7047274595)) (node (node (lf 17043571204103) (lf 128653061865496) (lf 17043571204103) (lf 17043571204103)) (lf 3825541159) (lf 1695823) (lf 132506990739664)) (node (node (lf 14161207443) (lf 16643981347) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 5704933397) (lf 2072763)) (node (node (lf 50029859676187) (lf 15033172035) (lf 50029859676187) (lf 50029859676187)) (lf 66524816023605) (lf 12765561280206010400794) (lf 3408175))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (lf 53330676293649) (lf 7047094345) (lf 136904835915977)) (node (node (lf 96217938927759) (lf 126454307012636) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 44535523123217) (lf 16309313747)) (node (node (lf 954862087519248530) (lf 131953073193006) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833297) (lf 9003002018649834406036) (lf 3162371)) (node (node (lf 120407194837147) (lf 136353267253326) (lf 120407194837147) (lf 120407194837147)) (lf 1414162721943142426) (lf 105181121517887267174711324) (lf 3350935))) (node (node (node (lf 5033271307) (lf 83572547584016) (lf 5033271307) (lf 5033271307)) (lf 417827) (lf 58829979639883) (lf 129207851638955)) (node (node (lf 44533509398537) (lf 126454441230366) (lf 44533509398537) (lf 44533509398537)) (lf 3288702989) (lf 132506252353741) (lf 9298276040562678857908)) (node (node (lf 118208171548823) (lf 16241279030) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 66526963769431) (lf 3293453)) (node (node (lf 33537051025429) (lf 128657491050586) (lf 33537051025429) (lf 33537051025429)) (lf 103916399599773) (lf 9298167940976811278492) (lf 3342663))) (node (node (node (lf 1155085) (lf 133050571571216) (lf 1155085) (lf 1155085)) (lf 1482921) (lf 6241755211) (lf 139104396091597)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 1360113478899417102) (lf 50033618214931) (lf 8121032793)) (node (node (lf 101715631349911) (lf 138550948364346) (lf 101715631349911) (lf 101715631349911)) (lf 16443154581) (lf 123709622493337) (lf 3408159)) (node (node (lf 1288047087694561294) (lf 15705350250) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 614467) (lf 1013430876934635680) (lf 3539291)))) (node (node (node (node (lf 4764852231) (lf 3506539) (lf 4764852231) (lf 4764852231)) (node (lf 35736342749201) (lf 138554572243056) (lf 35736342749201) (lf 35736342749201)) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 43433863553039) (lf 138548666662936) (lf 43433863553039) (lf 43433863553039)) (lf 3825541129) (lf 1504246261309030414) (lf 1085497268139327664)) (node (node (lf 7748434236364146507923) (lf 11677384750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688721) (lf 7852499029) (lf 1925339)) (node (node (lf 50031738724379) (lf 16241279043) (lf 50031738724379) (lf 50031738724379)) (lf 94300641405253634983526424) (lf 14698504347) (lf 3162419))) (node (node (node (lf 9740205152083120300038) (lf 3211639) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88521357598865) (lf 14027399367) (lf 8855486620552901755048)) (node (node (lf 113810124955787) (lf 136349911810076) (lf 113810124955787) (lf 113810124955787)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 30238650343447) (lf 12482723894) (lf 30238650343447) (lf 30238650343447)) (lf 1080961229026295952) (lf 47834326425623) (lf 3260675)) (node (node (lf 120407060603019) (lf 14362124374) (lf 120407060603019) (lf 120407060603019)) (lf 1548349) (lf 123709890977949) (lf 3473729))) (node (node (node (lf 5033385995) (lf 95667175669776) (lf 5033385995) (lf 5033385995)) (lf 1466531) (lf 120410416455883) (lf 68727060930667)) (node (node (lf 88520417992841) (lf 136350046027806) (lf 88520417992841) (lf 88520417992841)) (lf 11879686315) (lf 123709085524113) (lf 991287)) (node (node (lf 711652314142883974) (lf 12482797626) (lf 711652314142883974) (lf 711652314142883974)) (lf 4094107701) (lf 66526963769369) (lf 3522833)) (node (node (lf 85837127663781805736280076) (lf 138553095848026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1135011022429913260) (lf 1585320401323098192) (lf 3457359))) (node (node (node (lf 112709673787531) (lf 86871619387416) (lf 112709673787531) (lf 112709673787531)) (lf 1876149) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 3422740499) (lf 15033172003) (lf 3422740499) (lf 3422740499)) (lf 97318524510351) (lf 133605092925651) (lf 66527500640313)) (node (node (lf 119307280490633) (lf 14630469696) (lf 119307280490633) (lf 119307280490633)) (lf 3825655831) (lf 136904298930329) (lf 3522847)) (node (node (lf 88521357582479) (lf 16242221170) (lf 88521357582479) (lf 88521357582479)) (lf 696393) (lf 1053968771944571042) (lf 3408225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24b2513c5050a95 0x248a514c86d063e 0x2192515c31f0656 0x28b6515885f063a) (w 0x103a517c4b90935 0x10442a54a31888e 0x28d637489589467 0x1ee451bc8550ee9)) (q (w 0x1ee251dc1f31473 0x28e41f74a3d90aa 0x29060d481f2947f 0x27b2521c6db1129) (w 0x1f0a522c9e50db6 0x1d243e04a478e96 0x259a524c77d07e2 0x17f43114a4b8352))) (q (q (w 0x293e2b8840e949b 0x1792528c8550f29 0x28dc3fe4a538446 0x28d636d8a3494ab) (w 0x28d450786df12a1 0x1eae42a87aa946b 0x295e46d84c310b5 0x9b43e787fb0f11)) (q (w 0x296e51e879494b3 0x254a52ec2a90c85 0xc42564a5f8dbe 0x298e2408a3094c3) (w 0x21544154a65895a 0x1324267840e94cf 0x29ae231840e94d3 0x208a536c74b0efd)))) (q (q (q (w 0x100433687cb1082 0x208e164830e8cdb 0xfc2537ca511055 0x20cc3bd4a71863a) (w 0xf1445d4a738f32 0x29de36e89ec94eb 0x179253cc6dd1319 0x261253dc4c30466)) (q (w 0x5642a84a7d8db6 0x2a060d481f494ff 0x1b744944a838446 0x1bac4ac4a859276) (w 0x1b7c4a34a878dba 0x12ba544ca871396 0xaec17b4a6594ca 0x88c10f886c9517))) (q (q (w 0x179437f8690951b 0x1ee43fe882b07e2 0x2a3e121820a8dff 0x1e043cfc8450f3d) (w 0x1902548c26d069a 0xfaa549c4430c3e 0x122c34c4a95878e 0xb40284a978d3a)) (q (w 0x10fc2238550805b 0x87409f81f69533 0x2a761b483529537 0xec454fc7ab0f71) (w 0x2a8611183c707da 0x1dec3a3879905f1 0x148c5314aa383ee 0xfbc51c81f6954b))))) (q (q (q (q (w 0x2aa62be85f4954f 0x2aae425884d0ffd 0x13442fa4aad8bc6 0x2ac60ab820a955f) (w 0x24a4559c157040d 0x55c4a34ab5918a 0x3244d24ab7840e 0x2ae6103820902ae)) (q (w 0x5255dc0c90411 0x55c0c24abd91f2 0x3244a24abf8ada 0x2f400a4ac1923e) (w 0x2122561c91d127a 0x1bac4a04ac58e9a 0x256c37589cc958f 0x55c2b881849593))) (q (q (w 0x2b3640288029597 0x2b462f18acf8f82 0xbe23efc8330fbd 0xfbc3dc874d0f2a) (w 0x1d343ed849e8f2b 0x13742fa4ad38ffa 0x1e6c40287e095ab 0x237c36f88c68fc3)) (q (w 0x2b66562877495af 0x1eea56dca550bc5 0xfbc56ec84b109a 0x1d243e083ee95bf) (w 0x6fc00a4ae19006 0x21543f74ae38376 0x1ec2573c7fd15cb 0x21343d64ae98e92)))) (q (q (q (w 0x1fd2576c77715d7 0x2b8c4b24ae995d2 0x23f400a4ae391da 0x7040dc81bd11fb) (w 0x2b9442441c195c6 0x26ec375894895c7 0x247648e801495df 0x52478c8f10029)) (q (w 0x23b400a49019202 0x2bc60d881b311db 0x17242e284cb081d 0x129a579c5f10bea) (w 0x13142f94af58846 0x15f42bb840f0b92 0x17142074af395e6 0x159c5274af78b92))) (q (q (w 0x1e663a38798949f 0x26a255fc241157d 0x73257cc901017e 0x103a0e6c1cf001e) (w 0x241400a41cf898a 0x1e9a57dc40f120b 0x1b7451247a790aa 0x299c3ba4afd939a)) (q (w 0x1a443a588368eeb 0x1b7c4a247c38f86 0x2b1c4be4aff936e 0x2c0637588ce958f) (w 0x23a400a4b03918e 0x1e763a5879c91d3 0x25f44a383911395 0x251c2ab8958960b)))))) (q (q (q (q (q (w 0x213442545579296 0x1d263a4877c9097 0xa023bec5730e15 0xe444f64b078552) (w 0x26f2584c94b1302 0x2fc1044a7794ee 0x2c36064830a9617 0x23e64e088f90501)) (q (w 0x237a587c7c70801 0x2a22588c8cf0dba 0x1e2a589c56d0afe 0x29623a2c26d0e8a) (w 0x8221b0c40106c2 0x544103478b817a 0x2c1a58ac1c314b3 0x1c2c38786130d96))) (q (q (w 0x2fc4784b0784b6 0x2c6605e820c962f 0x2c5c4bd4b1b838e 0x2c76064820c962f) (w 0x250458fc6df1319 0x252c36f89ec9643 0x2c96375894a9647 0x81a562cac50fb5)) (q (w 0x21543ed4b27838a 0x2bda595c7fd1653 0x21343f84b2d89ba 0x238459688da965f) (w 0x2cb44aa4b3191aa 0x1c1a596c94f12b6 0x1f7c3bd4b338d8e 0x270a59bc49f166b)))) (q (q (q (w 0x32a59cc9c70c62 0x2cee25684a700da 0x120c2dd81cd00e9 0xf1c1e288c0967b) (w 0x22f41e28972967f 0x22941e8893c9683 0x2d1652481f69687 0x4da5a3c8e50029)) (q (w 0x2d26086853303c2 0xc2a47ac8f50029 0x2d360608b4b858e 0x2d3e2e883db03d9) (w 0x159c5a8c5010a9d 0x1b9c37089c896a7 0x235c0ca88b696ab 0x184c3844b5792da))) (q (q (w 0x113434e4b598c1e 0x12042774b5b888e 0x2d7625684af088e 0x273a5afc7471061) (w 0x2d8645989ef0b5e 0x2d8e202840909dd 0x12b242ac8551031 0xaec1da4b65884e)) (q (w 0x9dc1d44b678796 0xc6c1f843a98756 0x2da624084708757 0x1a625b5c4ad095e) (w 0x8e41034b6d8cba 0xaac19d4b6f82ae 0x2dce56e83ec96e3 0x11425bac1b1040d))))) (q (q (q (q (w 0x56c00a4b778566 0x18443424b7982ba 0x2df654f83b296f7 0x211439b4b7f87da) (w 0x9b400387811703 0x2e16188869a9707 0x2e1e17b8a5b07dd 0x1cde39c8737000d)) (q (w 0x193239cc43f085d 0x212c41648199032 0x20663a688189713 0x12aa5c5c0390959) (w 0xfba39cc4af0e72 0xb7c1674b8d953e 0x2e464268796971f 0xefc1f647ad8f5a))) (q (q (w 0xe3c1c8889c9727 0x2e5e54f83ec972b 0x24ea5ccca9f0769 0x24fa5cdc9750576) (w 0x13342074b9d871e 0x1d2e3a587b2973f 0x22c23d9c65d0e5d 0x18343004ba18796)) (q (w 0x1eac424460184c2 0x2e96062820a9747 0x12ba5d3c65d0e55 0xe441f84ba988ce) (w 0x1f6e53387da9757 0x1d1c3df4a678d22 0x2eb615b830e8e8f 0xfc43a3c7471061)))) (q (q (q (w 0x2ebe419881c9063 0xb9418547af8f5e 0xa8c1854bb185c2 0x2ed615d864c9767) (w 0x1ebe32687af0769 0x1a0a5dbc84d1035 0x29bc17b46938d26 0x206e5c8881a94df)) (q (w 0x1f963e388450fc9 0x1f1c3ecc8450fb1 0x17ba22dc40108b6 0xc6c43a4b9189a2) (w 0xbcc18e8bb9926e 0x2ee65168bb89777 0x26325dec65f0e5d 0xdc10643938726))) (q (q (w 0x11042164bbf818a 0x2f0e2a9854f1783 0x2f162b4841b0aa1 0x12ba5e3c65f0d1d) (w 0x106c2074bc98846 0x2f362dd840e9797 0x103a5e7c3cb1155 0x2a642a78bd18a56)) (q (w 0x3242554bd38912 0x2f5e20d84a697ab 0x2c5e4bd80c5162d 0x15425ecc27b0681) (w 0xabc3204aa5954a 0x103a5edc6970d36 0x154a5eec5630ad2 0x8f42f94bdf884a))))))) (q (q (q (q (q (q (w 0x2f8e08d81d097c3 0x2e125f2c57b081d 0x14942074be78cba 0x1c3c1b886d497d3) (w 0x16e45e64beb8e0e 0xcfc13a833c979b 0x18ac35d8706867b 0x2fb61b483a4867f)) (q (w 0x1c1c38582b30c7d 0xaac157870e97df 0xc3418782c30682 0x2fce165830e97e3) (w 0x12ba0e7c4cb039d 0x13442534bf58192 0x2206440801497ef 0x1d363a688490e5d))) (q (q (w 0x10040038b810f8d 0xd141a38b828f8f 0x153c29285f09703 0x9be137801497f3) (w 0x2faa5fdc4dd081d 0x8225fec7070c26 0x12242f84bff815a 0x111c2f84c018bea)) (q (w 0x67c4574c038be6 0x90c1044c059376 0x18342ff4c07815a 0x3026220842a8bff) (w 0x175a570cae10bc1 0x17922eac5d50812 0x201441a45d78986 0x302e282854e906b)))) (q (q (q (w 0x2c5253fca4f14fd 0x119c2534c0d8482 0x1c1c159870a981f 0x154c220854e9823) (w 0xc441858bb89827 0x305e52a85e0982b 0x1dda60cc14103e5 0x2bb40fa4c1b909a)) (q (w 0xf1c10f83b3183b 0x115422c87c6983f 0x112421f862688b3 0x2bb657683b49843) (w 0x153a611c1951832 0xf441f64c258ad6 0x17c412484e8984f 0x30a620484050bde))) (q (q (w 0x1fba342c48f0d09 0x14da3a6c5910e9a 0x177a615c5490a8e 0x30b625c849d1656) (w 0x142617c65f0c91 0x1a72222c02f088a 0x306c3f84c318c62 0x6a42ca8a410fe3)) (q (w 0x15f42bb840e9837 0x2f962ba8be49867 0x16525fdc4d717f5 0x1a1261ac457032e) (w 0x30de34e869705d2 0x207640e88330fe5 0x2d6c34c867b081d 0x1c7c38c850e9873))))) (q (q (q (q (w 0x30f652a85e49877 0x27425d8c3f83ea 0x310e0ca81f29883 0x3116383861d0d71) (w 0x311e42b821310f9 0x1652624c4230aa5 0x2ecc1874c4b8b52 0x12b40198b3a9767)) (q (w 0x1c403484aa989b 0x314657385e0989f 0x28b41f84c538b26 0x315e11f820a98ab) (w 0x822401c8351005 0x8fc1014835836e 0x2cac24d4203815a 0x1ba448f4c598bca))) (q (q (w 0x317661e81f298b7 0x24ca62fc4b90d15 0x1792630c93b0db6 0x12e449b44b5896a) (w 0x3196373892898c7 0x319e36486db1275 0x248a634c6e71265 0x1f442004c6b846a)) (q (w 0x31b656e872e8fa3 0x31be1e3823507da 0x31c649183c71241 0x7ca639c20f040d) (w 0x291c6134c7594aa 0xf2c4524c77900e 0x152c01c854e98f3 0x31f625884a698f7)))) (q (q (q (w 0x31fe2558035094d 0xeca63bcc770bc1 0x31a44944c818796 0x1a2c40185de98d3) (w 0x32163ed868a9907 0x152a643c20f0be5 0x10ba644cc7b085a 0x1a3a645c4a718fe)) (q (w 0x15ac5f74c8d8972 0x32462b585ee991f 0x324e452823d1189 0x319264acae70bc5) (w 0x122c2f74c9789fe 0xa943874c99891e 0x100264dc6390c4a 0x2e2439447cb8f96))) (q (q (w 0xec2154c9d8d16 0x32863118c9f8c4a 0x29763118a5d0c51 0x322a651c6310e0d) (w 0x1ff42f14ca588a6 0x32a60d483b6994f 0x1cb2655c04301dd 0x92442f4cad8d76)) (q (w 0x32c60d48594995f 0x12c425e8caf0bed 0x1f3e3e78400995f 0x52659c56b1911) (w 0x2de410581b10166 0x2314452885f0366 0x88c1178237156a 0x239629c88e5041e)))))) (q (q (q (q (q (w 0x1f1409c877f03ed 0x127459585e28eff 0x2ad625d8221013a 0x17923f2c7e50801) (w 0x20143fa4ad395a6 0x1fbe51e87ee8feb 0x4c429b4a3d87da 0x17cc29585f496f3)) (q (w 0x32de211854a996b 0x1a5a65ccba30e59 0x2740fa4cbb8c62 0x32fe208849e997b) (w 0x7d2660c38f07e1 0xb259bc09d166e 0x9842ff402d854e 0xa3e12d828e854f))) (q (q (w 0x1b4a149c25b0525 0x184c36a45ff8c26 0x180e13086028da7 0xb321aac25f06a9) (w 0x97416742cd84ba 0xa4612d8290859f 0xd4a36ac60f1525 0x184c36b435384be)) (q (w 0x1a0e30886828daf 0x190a31fc60f0c7d 0x184434346438c1e 0x19fe308867e8d0f) (w 0x1902340c6110d01 0x97c54e46418c1e 0x2a7612e8b8e9527 0x106215fc255057d)))) (q (q (q (w 0xfdc22e441987ea 0x18be303862e88bb 0xd32362c60b0d89 0x1824337434d84ae) (w 0x19ae304866a8cdf 0xa2227dc3f909f5 0x9642fd428984a6 0x2d4e0a98b528bf7)) (q (w 0x1a4a5a7c08b169d 0x2f45f946938c22 0x2a4612b8a90971f 0x2cf25f9c5c71851) (w 0xfdc22c4b3d8b96 0x2fc605e8bf088b3 0x1a3a0c741000d 0x1cec00347438e86))) (q (q (w 0x1cf639e80068e77 0x9a003c73f000d 0x1d8408440278e9e 0x1cfe3c0826c8213) (w 0x9b23a7c78304d9 0x1e1c13647618f0a 0x9b63c4826c8f03 0x10021b3c7a506cd)) (q (w 0x1f3420047838f92 0x1bb641f86ec8803 0x1d9a3b7c84d0edd 0x210c01347679086) (w 0x4264218108804f 0x1dc23aec8330eb9 0x1f143af4771900a 0x1da63e287688ebf))))) (q (q (q (q (w 0x20223b9c7c50ee5 0x21143e94785908a 0x1e26422878c8f0f 0x1d523c6c8471015) (w 0x211c39d4755908e 0x1d3e423874e8e77 0x1cf23c1c8470f05 0x21043b0473d9082)) (q (w 0x1e9642087ca8ec3 0x1a3e2c8291025 0x20a43c040079052 0x100641484008f03) (w 0x1fa23abc7fb0ead 0x1fec3a047c98ff6 0x1f2e3fd87ce8e83 0x1d623a9c7b70ea5))) (q (q (w 0x1edc3b147598f6e 0x1e8e3db87a28ec7 0x1d0a3dac7b70f69 0x96c00a47438f6e) (w 0x9ce139801484b7 0x52130c2610029 0x97c00a425d84ba 0x9c6138801484bf)) (q (w 0x523dbc8f30029 0x230c00a47cd9206 0x1f4e48480148f9f 0x523f4c9150029) (w 0x228c00a47fb9222 0x202648c8014900b 0x52405c90d0029 0x34140401590ba)))) (q (q (q (w 0x460088280801b 0x17ea009c0130501 0x180a140c60507f6 0xaa436a45fb8c1a) (w 0x181624586928c07 0x308a349c4911679 0x88462046d58422 0x20a624185ee9027)) (q (w 0xeca419cb2f0fb9 0x67c640483f95d6 0x3184549870a9083 0x31a42b1854f022a) (w 0x1c7435c8931081e 0x24cc6338719054e 0x24cc64b8931081e 0x10b2421c931081e))) (q (q (w 0x6a460c4845806a 0x91c11e8883118a 0xf141f64847841e 0x164c0cf88a4909b) (w 0x248a42ec5a30b96 0xc4442083cb171a 0x123c2e5869b114a 0x2fbc10784d70bde)) (q (w 0x3192451c9311802 0x248445188c38ad6 0x1c4438e8343127a 0x210c15389330d72) (w 0x228e63087191256 0xed42cb86470e5d 0x1eec3d58ae51096 0x67c49183ef0f72)))))))) (q (q (q (q (q (q (q (w 0x1a6c49083110796 0x2bdc452893d0e3a 0x17bc2d1848f0b96 0x30045f7820f09ae) (w 0x1c6449a88431262 0x318445188c309e2 0x1a6a2cbc92b1266 0x322463248a3891e)) (q (w 0x1e82479c5ef098a 0x240e1a684fb0f92 0x217437486e70a2e 0x21041ad80fb15ca) (w 0x21243b9874b03ba 0x67c1e5872d10a6 0x24ac2d185cb114a 0x1a8460088f3041e))) (q (q (w 0x24f435d88431266 0x24842cb8c610d8e 0x31e439640fb8e3a 0x3ea28bc5a30b96) (w 0x3ee4998c611186 0x1a3a421c3af0c99 0x3ea42ec3ef0e8e 0x319207dc5970d66)) (q (w 0x1c6c07d45979922 0x20fe41f877681f7 0x1284461cb3503e9 0x2440c7820891e7) (w 0x11c2486c5951213 0x12b4253891180da 0x158c5f28a84922b 0x1a741748b7a9233)))) (q (q (q (w 0x1fc42cc4b358d2e 0x2e36516868e967b 0x1d1260cc4b109a6 0x2b8c2ca4c23879e) (w 0xf2c2d7819f0e5e 0x229448c8bf29853 0x248449b865f1852 0x1c6c495892708ae)) (q (w 0x103c38e8711127a 0x310638c89351262 0x247a630c6c91945 0x31e649d8c678dbe) (w 0x1840f34c8198c2 0x320264bc1b30412 0x103c07d8c411232 0x30642534c419262))) (q (q (w 0x21045428343188a 0x214c427874b16be 0xf2c49b865f0e5e 0x311649a8453196e) (w 0x168c6228c611509 0x24f42928cb70a62 0x248a622c5c7114a 0x1a6c107831107de)) (q (w 0x24dc52384d10bea 0x165432e865f0fee 0xf2c0cf8c451852 0x24d42d185c7114a) (w 0x2b643974c45927a 0xf1c3a383ee9903 0x248c5168c191987 0x83c49b865f09a6))))) (q (q (q (q (w 0x31142f785f11722 0x310448c893d126a 0x24c420780fb0e32 0x24ac38e89210e22) (w 0x16bc61a49198e36 0x31065af868e9833 0x192420885f914b9 0x20ac59488550936)) (q (w 0x12c426c8a2d0d1e 0x33166268626988b 0x2292663cc6d07dd 0x45c2864caf995e) (w 0x332e2fc8c2e9993 0x7ac08583730269 0x17ca666c20703ce 0x333e2e584d90492))) (q (q (w 0x249a668cb890e55 0x334e229845715ea 0xed266ac31107dd 0x345a34c1d983a) (w 0x189a5a3c0110026 0x127266bc62b0506 0x336604e88c39186 0x230a66dc00b03a1)) (q (w 0x2a1266ec09d097a 0x33862448cdf99a6 0x145c18886f51529 0x24dc52388490d36) (w 0x165432f87f715ca 0x168c49d8ce11852 0x22940cf8489091e 0x246407d89230b96)))) (q (q (q (w 0x1c4449e8719126a 0x337228bc71d1242 0x3112670c1a90432 0x24dc493865f08ae) (w 0x3ec49884d7098a 0x24f438c89351232 0x337c49a4c458e22 0x337e62280fb0e32)) (q (w 0x2314003809703e9 0x333c11e87e710be 0x16bc08388a509f6 0x16542cc82bd0b5a) (w 0x238c49283b50766 0x67c64945ad841e 0x1eac57285ad0352 0xe741f687b9146e))) (q (q (w 0x15b44418923078e 0x83c66f8a850a72 0x145c62285ef0be6 0x1c6449a86a11276) (w 0x2484388893d1232 0x1bac48f45178e3a 0x30042b585ad9252 0x220a622c9190a2e)) (q (w 0x8f412388c519c2 0x115c61488a5188a 0x217c49b89270cbe 0x24d426c84d7098a) (w 0x1c74490893d0e32 0x3202622c9190e22 0x84436a81f50c8e 0x18c461b46d58796)))))) (q (q (q (q (q (w 0x248c51583ee9903 0x231405c885f044a 0x249c25580910daa 0x214c523819f08ae) (w 0x30a41e5865f0e5e 0x229464089370cbe 0x120c2e588831252 0x17cc2bf856b0b46)) (q (w 0x24f449a89311802 0x19741888cc68dab 0x28ae31886970d3a 0x324e49a8cd30b59) (w 0x24dc663c65f1851 0x24c42e58c81114a 0x24da669c93d126a 0x16bc6148a2b0cbe))) (q (q (w 0xe645484cdf878e 0xae427b838f072a 0xed41d9859907da 0x6a45758b2f0f72) (w 0x211c4628777146e 0xf1c66f88a5047a 0x15fc49488831246 0x324c66985ef1922)) (q (w 0x145c62286d5041e 0x1c4438e893d1242 0x1c6449a86a1125e 0x24aa07dc91901f6) (w 0x3ee07d84f78e36 0x318228bc4290aa5 0x84c59b46d58aea 0x26420b849e908f)))) (q (q (q (w 0x116627c8458882f 0x164a48cca4707d9 0x2b1424d4c4595c6 0x2b1632f84570e52) (w 0x1d32649c6d91275 0x247a669c65f08ae 0x1b8c4944cdf8dca 0x33963f8859299c7)) (q (w 0xc44397865d0d35 0x33a6370893299cf 0x31160cf8c450e59 0x2b942c94ceb8796) (w 0x33be3ef84a099db 0xfce4298a4707e5 0x33c60f98a3907d9 0x3ec66fccdf1271))) (q (q (w 0xf4456f872c99e7 0x154256fc6bd0b5e 0xcc12d4cf58272 0x19ac3e5882499ef) (w 0x2096059820a8cd7 0x2ac267cc4b10be5 0x16bc6754ab18482 0x33ee425872a99d7)) (q (w 0x210267ec65f0d15 0x16bc35786a51972 0x33fe3188ca09973 0x1c2a680c4f10a9d) (w 0xfc2681c3890d76 0x16bc2c94d058f86 0x43409a4d07832e 0x154a684c1ef03d6))))) (q (q (q (q (w 0x7e44624d0b806a 0x2d1e4988b469a1b 0x13ea687c22f15c1 0x7c20c47e58fca) (w 0x344e14186249a23 0x153a68acacd0bbd 0x17442074d1782ae 0x211410545cf8b9e)) (q (w 0x291c3f145d18aa2 0x209e3a28826908b 0x1ca268cc23507d9 0x23944414d1b8cbe) (w 0x1044278854a91cb 0x143a68fc5911a3b 0x34862a8854b022e 0x348e20f86330c45))) (q (q (w 0xa3a692c4f10b25 0x8d44724d27806e 0x34a620f862291cb 0x1542695c10509f5) (w 0x1f244064d2d82ae 0x1924082828109f6 0x2b9442a8c4b0b22 0x248a697c7291092)) (q (w 0x1642698c31107e2 0x126a695cc4b1a56 0x1a6a688c49d1a22 0x344425885dd1a62) (w 0x1fdc3f98a470fbe 0x10043ea87e71a56 0x24bc69786630f06 0x248a200c457124a)))) (q (q (q (w 0xffc68845dd91ca 0x1cec3f387d509f6 0x7c331c105000e 0x12742ca859100b2) (w 0x1ff45948ae50936 0x1fe42db48e58bbe 0x16c22e45b78f4a 0x205a02dc49f0936)) (q (w 0x2aac2f0445d8e8a 0x17823fcc72d0f4b 0x201a497c3ed159e 0x1892695c3c71232) (w 0x343a698c6290886 0x10a42a84d33878a 0x34de56d81f29a6b 0x17c269ccbfb0be5))) (q (q (w 0x34f669c8d3b8ac6 0x34fe2f784dd19e5 0x3506202843f1a41 0x350e202841f1a41) (w 0x351620186331669 0x2e326a3c1391a01 0x15a45424b8d96be 0x339667281f29a93)) (q (w 0x2db26a5c7451079 0xe241f64b6d8622 0x170c2e0840e9a9b 0x353e35d87088b83) (w 0x212c1f6872d0712 0x178c40387ff148e 0xafa515ca2b0962 0x34d26a8c7610f22))))))) (q (q (q (q (q (q (w 0x18c45154d5382ba 0x16c3ec8b0e9457 0x12743ed868e80b7 0x178c555872e8fb3) (w 0x24a26aac5b50796 0xec14745dd8bba 0x15426abc6250c46 0x1c2a6acc41f0ade)) (q (w 0xe241f84d5b8aaa 0x15440488cbe9abb 0x18ec2074cbf841a 0x15bc2b2840e9abf) (w 0x358e31b86229ac3 0x3282694c6371a51 0x35726b2c6230882 0x15e42074d5d948e))) (q (q (w 0x14c45f545818b02 0x35a63188ca31acf 0x28c629584891461 0x35ae202863b17d5) (w 0xfb26b6c6730d2d 0x35be1e3872d1a06 0x355a6b8c2ab168d 0xf1c1f64d739936)) (q (w 0x35de40a862e9aeb 0x2faa6bcc3c707dd 0x2d126bdc4050892 0x18ac3114d7d813a) (w 0x152c2088a2e9aff 0x1a2a2c7c4f10b1e 0x20045af8729067e 0x1c1a19fc7ff1096)))) (q (q (q (w 0xaac3874d818d9a 0x19c6338863d0d32 0x32426c1c40519e5 0x164a6c2c4810906) (w 0x330c3484d8795d2 0x315662a89229987 0x178a6c4c855185d 0x1b346904d8b867e)) (q (w 0x16542c785909b1b 0x16bc657458f95ca 0x13cc22c4caf8b46 0x13ce1e38ae088b3) (w 0x337a6b6cbfb1ad9 0x2dcc3964d8f8e32 0x23943188c6296e7 0x318e47189251266))) (q (q (w 0x320e25c865f1905 0x1a8429c8c5b18c5 0x15542d4845719be 0x31a2631cc79126a) (w 0x320c49b8c630c62 0x155449a8c790c56 0x35743844c638b52 0x2d1c2f086cb100e)) (q (w 0xc4419b8339046a 0x24dc42f869d1246 0x239425884b90976 0x337c35088e3124a) (w 0x36243fe4c6998f2 0x12e464185df0c2e 0x248c11a84f28c2f 0x1c7454b89210622))))) (q (q (q (q (w 0x220c4988d6119be 0x15542d48c790ae6 0x220c6348617126e 0x16a429c8c790ae6) (w 0x28f230bc4570aaa 0xcdc34f4a3d878e 0x185c49a469f8cf6 0xf1c515461798c6)) (q (w 0x320e2238d4498c7 0x363c49e86170b59 0x185e66f8711125a 0x1a2c4158b290b1d) (w 0x16a422b84b90cbe 0x357662d89328b1f 0x31e42c789370c62 0x16426c4c62b126a))) (q (q (w 0x21246978ae50a26 0xcfc39486190bbe 0x12e432f858f158a 0x163e29c85a908ae) (w 0x1a5c1d1867b168d 0x31a42588883166a 0x31e4471892511ca 0x24d422b8cdf0d42)) (q (w 0x1002471c93d0b52 0x15742ac8d2f0cba 0x16a422b8cdf0d42 0xfc45b686488803) (w 0x201c3fe8a4710aa 0x2cd434f885e91cb 0x23942f184b10976 0x1ad468b88c50446)))) (q (q (q (w 0x355c5a389230bf2 0x238c20088830746 0x14e42d484571266 0x24dc38783890d96) (w 0x362438386bb0b1e 0x337c3508935127a 0x10062d68c5b18f2 0x10022c7c3bf1231)) (q (w 0x24b466f86170e22 0x4fc0f944019b1e 0x1a7e0df81e68c2f 0x100666f840109ed) (w 0x35c227bc4b919f9 0x238e34b869d0cea 0x23144418ce110bd 0x115c11e82470492))) (q (q (w 0x17bc49089350bb2 0x100c38e87190bea 0x3192472c58901f6 0x239248cc92b144e) (w 0x360c07d857b0892 0x246466f840118f2 0x18dc49984430af6 0x31e466f840101f6)) (q (w 0x327430c89329233 0x10fc32f8ac50c46 0x1c6435888e5126a 0x1c1c35d893d1b06) (w 0x337c07d857b1232 0x34a2472cc790802 0x239449549258bfa 0x248c5a18b7291cb)))))) (q (q (q (q (q (w 0x2d0e38d8cde958b 0x92456248e591ca 0x12f442f85f5041e 0x1aec49e88e50962) (w 0x246438783890e0e 0x337c20080fb0af6 0x83c62a48e598f2 0x1b2c4718b349233)) (q (w 0x2fec31d87070e1e 0x360c49888e5126e 0x337c07d857b0806 0x24ca471cc790802) (w 0x3ec31b84490b2e 0x165e63c840119be 0x17bc2f884df1231 0x137c5c687be91cb))) (q (q (w 0x24d432f85ef11ca 0x165c38783891b1e 0x168c63c857b195e 0x24ac66f840101f6) (w 0x34fa2cbc8e3127a 0x165a472c0fb0af6 0x168c47289370e36 0x31e42008cdf11c6)) (q (w 0x822200ccdf0e22 0x229405c85978476 0x63c0d4819f118a 0x231657a8ce8914b) (w 0x188a471c673081d 0x110464548e58846 0x1c4c2fd4919894e 0x10945308550958b)))) (q (q (q (w 0x2d1e05884ae94c3 0x18a25b6c527081d 0x239431c85511a4e 0x1b342074b8d8846) (w 0x316e401868e98ab 0x3482632c1a903f1 0x12aa634c4050836 0xcc1474c7980d6)) (q (w 0x327635e872c9917 0x1d1619183290e89 0x12aa657c3591521 0x1c746384ce188a6) (w 0x1ffc425872f18e3 0x33a649e89350cbe 0x12ac04880b91a19 0x164c2ca854108a6))) (q (q (w 0x214c4248a6d15ca 0x24844528c710e5e 0x249c38d892b0e3a 0x20ec36248a58802) (w 0x197c452483b8f96 0x217c2ee8937126a 0x17842ef84b10986 0x24b449e8d8f19d2)) (q (w 0x337c388893719be 0x217e2418bd08bbb 0x16b465b86b71719 0x24ec20089270aaa) (w 0x24866808592914b 0x1b12452c8a51ab9 0x229466f49359a96 0x1a5a2eecc670bba))))) (q (q (q (q (w 0x18c457a88a5890a 0x2e145704937898e 0x31c439789230cba 0x31ac2f087ff1096) (w 0x15cc6b08883098e 0x16b420089271262 0x177466f892d127a 0x2e1623084a69247)) (q (w 0x23925c6c4c7173d 0x18c46518cb70d6a 0x133431d8b34973f 0x2e7c6ae4bd1881e) (w 0x337c2ee8923173f 0x2f5a491c401124e 0x14242a744cd899a 0x248e49185ac97af))) (q (q (w 0x2e7a635c1151525 0x1004493893b0aaa 0x24ec66f89230b5a 0xaac34e45ad8bba) (w 0x337c38885ac8bbb 0x2bd448884ac8b5b 0x319c2d649118846 0x100c20485828b5b)) (q (w 0x12bc03882088b07 0x22964528b349247 0x179249dc48317d1 0x23925cfc68b1006) (w 0x2d0c4954c678c62 0x24b42d6893d0b52 0x24ae291850e8b5b 0x108c2a88117196d)))) (q (q (q (w 0x46c0898c48925b 0x188c2268a5c927b 0x18e41d1870e9687 0x33a620e8d6298e3) (w 0x337a686c2a3051d 0x1a422d6c5ad0e22 0x130c2eb8cdf9006 0x34b65278d2c9a4f)) (q (w 0x34be5f28bdd1509 0x360c0e785f5199e 0x9244988401124e 0x14242a54d3f8b5a) (w 0x15ac6494d4b8836 0x324e2d686e31252 0x3ec6a4c57b1a91 0x17bc2d68c931272))) (q (q (w 0x16b46c181cf1abb 0x358e4988401124e 0x358c2e58d2f0be9 0x249c2d68d83039e) (w 0x24a2697c9310802 0x35c635086e318d2 0x362620d8a611675 0x24cc20e86371989)) (q (w 0x362449486e7150a 0x33cc69785eb047a 0x16b46c181cf1ac6 0x34fc4988401124e) (w 0x176424188c49267 0x73c64985ef1266 0x100449389311b06 0x2ba41da48c58b5a))))))))) (q (q (q (q (q (q (q (q (w 0x23164628ce2950b 0x106c253859b0a95 0x10044938d83039e 0x338c2d68cf31262) (w 0x360c0e78c930bde 0x231420089271262 0x35242f748c58b5a 0x249c6c181cf0bb2)) (q (w 0x100c49989310802 0x16b4462893901f6 0x231646289390e36 0x24ce282841b0a95) (w 0x2bda574cc931271 0x24e457485ef1ae2 0x10044938d83039e 0x1c442d688c51262))) (q (q (w 0x16f46ae4ae9918a 0x360c0e788c515d2 0x24c420089270b5a 0x16b6298840e8803) (w 0x2316207848f0d2d 0x2faa498c6310c45 0x14b43694ae98e36 0x130c62d85d69927)) (q (w 0x331666f85e498b7 0x1a42671c19f0b25 0x17f452e4cf38c56 0xdc08b825a9a5f) (w 0x85410488c69a7f 0x1b644ac4d49841e 0x13ce2d484f29abb 0x358e54484231469)))) (q (q (q (w 0xb5c23e851d06c1 0xb5e0ef81dd0536 0x31da1b0c1b111d1 0x16d4570451d8b6a) (w 0xe744ac4c7787a2 0x360e37089509ae3 0xfba6c4c1571109 0x35e44a04d8f878a)) (q (w 0x364e037825c9b23 0x36562d48ad11af1 0x25642ab855f1b11 0x132423845578bb6) (w 0xf2c3974d89895e 0x366615b830a9b2f 0x148c5324d9b876a 0x36765ef84250aa2))) (q (q (w 0x35e21b0c1b306c1 0x8c44a04d9f98da 0x229c11589409b43 0x369637389509b47) (w 0x2f1a6d3c6e312ad 0xe744974da98e8e 0x6943a14dab8abe 0xd8c3964dad8342)) (q (w 0x35e26d7c3cd07da 0x1d026d8c3c71732 0x103a6d9c1a3034e 0x17bc6dac5cb0b8e) (w 0x34ce2d58d329b6f 0x36e61e0839507d9 0x253c009801111d1 0xcc1808d0c9b77))))) (q (q (q (q (w 0x36f62848c489a1b 0x35fa6ddc00d1b75 0x8d44a04dbf8bf2 0x8dc18d8d949b83) (w 0x371634a830c9b87 0x12ba6e3c32f0615 0x148c2864dc98182 0x2ecc148830e9b97)) (q (w 0x373e11b89409b9b 0xc3a6e8c03b061d 0x1ae254ec30d153a 0x35b45f24dd386a2) (w 0xa2c3124dd58aea 0x376611e82089baf 0x3242564ddb836a 0x33262918cc89bbb))) (q (q (w 0x17846efcae70b21 0x71c0e188e89bc3 0x3796595849c9bc7 0x17ca6ddc94f1b75) (w 0x333c6194de789a6 0x37ae0dc81e89bd3 0x3bc07882ad0889 0x37ae0968dea888b)) (q (w 0x37b60f5810d03dd 0x1ca26f7c2a90521 0xd42a846fd8dfa 0xa2c1834df18416) (w 0x7a4175808c9be7 0x67c5b3408d83ce 0x37d60cb81f485d7 0xe3c58485731121)))) (q (q (q (w 0x2d9c5d18bbc9bef 0x2d42564b678796 0xa0c17c4df9884a 0x359e6b387069bf7) (w 0x15426fec36b06a9 0x29ba6ffc54b1a7e 0x2602537cbc70576 0x7141064e018656)) (q (w 0x2e641f74e0382b6 0x381e49585509c0b 0x97a704c15d1201 0x2da42564e0b822a) (w 0x38360378a9c96d3 0x2fd4552caa50959 0x2c9a707c42517be 0xb4c5c14b2782b6))) (q (q (w 0xcac6d48d789c23 0x384e23785a09b53 0x385612e825b061d 0x383e064815d1c1d) (w 0x12ac21180731b99 0x2fc4914e17895a 0x5740ad88fc9247 0x18a4154828e9c33)) (q (w 0x8d44474e1b8c46 0xf1411583ee9c3b 0x37de6fb894a9c3f 0x10945ef85230aa1) (w 0x388e3d683b09c43 0x81a40dc81b0c99 0x56c4404e2582b6 0x108c3144e27911a)))))) (q (q (q (q (q (w 0x38ae20f840e9c53 0x154a716c4231c35 0x200c2f34e079c0e 0xc7c43145e7978e) (w 0x1aec668868c9c5f 0x3346387870b0c56 0x183430788e513e5 0x38ce18e8cc09c63)) (q (w 0x108c5e48aa51891 0x296e52d82f4954b 0x189a71ac4630955 0x27c17c4e378846) (w 0x30441b683a49c73 0xbbc03a4e3b8e16 0xd45e04e3d85c6 0x18a25e0c5530a9e))) (q (q (w 0x153a71fc033006a 0x14ac2a74e41823a 0x3c0b04e438a02 0x12c46704e458012) (w 0x391e2fd862899c3 0x73a724c6310c49 0x25fa725c5f50b8e 0x4341034e4d871e)) (q (w 0x39460628b649c9f 0x238a729c85f0be5 0x110c21748e396b6 0x66c09181dc9cab) (w 0x27c054885a8247 0x233404d88668337 0x1ba44a0419b8336 0x1ba44d74e57930a)))) (q (q (q (w 0x279272dc9451cb3 0x127a72ec94b0dd2 0x12f43484415882a 0x25543748a0a9cbf) (w 0x2e7e25c8b9e9417 0x379625c8de50bc9 0x2604465822110c9 0x233c37388d69cc3)) (q (w 0x1b9c37489469cc7 0x270c37589509ccb 0x16d42f04e659cca 0x39a609f8b449ccf) (w 0x235a418c31d1061 0x256a735c8c70dd2 0x1272736ca110dd2 0x2a44654e6f8972))) (q (q (w 0x30c1054e7192f6 0x96c1834e7382aa 0x39d6008800d04ba 0xc2c183806919ed) (w 0xef438e835499ef 0x39d60098e749cef 0x16762ce85250a1d 0x235400680110f9d)) (q (w 0x1f6e3ed849c9cf3 0x39e646a80131cf1 0x8ac2d783f31779 0x4c4784e7b87a2) (w 0x39f64c1800d0022 0x23c273fc32f19ed 0x122c5bd4e818186 0x3a0e34c869d16f7))))) (q (q (q (q (w 0x3a1605e80c304e5 0x10aa740c0bd1d01 0x17f43144e879a62 0x3a2e2fe86249d13) (w 0x3a3615582a5060d 0x18a2747c23f1049 0x38341874e918822 0x3a4e292850c9c1b)) (q (w 0x26ca023c0470309 0x230274ac4bb0986 0x82a74bc5a90b56 0x157c4474e998482) (w 0x2fec34e4e9b93ba 0xfce1f98c9c9d3b 0x126a74fcb290939 0x115c24e4ea188ae))) (q (q (w 0x3a960d88e249d47 0x38925e1c5091785 0x2f400a4e258386 0x832753c0c3016e) (w 0x1fca754c15d0186 0x33be2c8841119de 0x277a755c61f0e0d 0x3a5e74b88b10b6a)) (q (w 0x1762703c71d1c0d 0x39da756c5f11802 0x1eca757c3bd022a 0xeec18747b39096) (w 0x100c20285d89d63 0x2d8674b8b609d67 0x236275aceb31805 0xb247414eb78cbe)))) (q (q (q (w 0x31ec0af4eb9860e 0x17ec3124ebb8a9e 0x103a75ec7210e3a 0xc3275fc4d909be) (w 0x1802760c031006e 0x1c2a300c65b0e32 0x100c2764ec397ca 0x102427344eb89d6)) (q (w 0x13b637588c689cf 0xb3a762c4b90bc5 0x3a34763c30d00d6 0x3a3615582a504ea) (w 0x3512764c04b0309 0x2372765c40517f6 0x640204ecd8dc6 0x3742f2849f0876))) (q (q (w 0x18c434c40418976 0x361e0cf8d869d9f 0x2372768c61d0a95 0x1b944634ed38dc2) (w 0x1b1c76bc8dd1dab 0x18f42ee4ed99822 0x3b6e5fd85ee8bbb 0x39e43678ca31cd5)) (q (w 0x1c447694ed99db2 0x1c22769c63111ae 0x35845804edd86da 0x1a5c46388d50cee) (w 0x3b4c76c88d51462 0x3b7e37088d69603 0x237438985fb0c4a 0x3b32770c2a30e22))))))) (q (q (q (q (q (q (w 0x19dc6b088cf0e22 0x235477086991d9b 0x39e67698ed91cf2 0x3b763678edd0e69) (w 0x3b4c5808e791d9a 0x1652580c8d51db2 0x13842074e7988ae 0x3b4e31888d69d9b)) (q (w 0x3b662f885311d59 0x143c690800b0859 0xacc22686429dc3 0x9a41a642b38e0a) (w 0x1d043c787a10512 0xec41da801d0206 0x29443d582f505ee 0x9a615d83eb0f72))) (q (q (w 0x1eac17b80590769 0x9a43dc870594a2 0x1c12134c2bb07d6 0xaec32547058576) (w 0x3b962d488d09dc7 0x3b9e22684411499 0x1432774c6390c49 0x1fda775c42b0016)) (q (w 0x18dc2074eed8f3a 0x3bc603881d29ddf 0x3bce26980bb0955 0xf861f0827b07c5) (w 0xf8e2e783db0e69 0x190a77ac03b1bfd 0x11242d64ef78892 0x3be62fa8c010be2)))) (q (q (q (w 0x112431f86950615 0x101420484e89df7 0x359c5f585ef1dfb 0x7140e4825a9dff) (w 0x3c0622b8a18838b 0x3c0e2a584431911 0x1cd2035c06b060d 0x1a0e20485c50d06)) (q (w 0xc3270bc0c11c2d 0x30cc56a406b80d6 0x1ba47694ad58806 0x66a769c8c715ae) (w 0x2372782c4d109c6 0x14b44714f078e32 0x238e3878e830e12 0x3c2615782a90619))) (q (q (w 0x3a0a785c15b1c29 0x84430b4f0d8c7a 0x2d2e05e8b4a8c2f 0x1e243c180050511) (w 0xa64317880f1022 0x8dc46940058c0e 0x25123c4ca8d10b6 0x17d2546c9550972)) (q (w 0x4bc0c64f0f97ba 0x3c4e05489449e23 0x23a278ac4b90bc9 0x181278bc15102aa) (w 0x1514664460585d2 0x167608d859c9993 0x3982342c6110d09 0xf546f547898f12))))) (q (q (q (q (w 0x39860aa8e8e9bd7 0x350a6a0c4471a81 0x101c6b54e8f8ade 0x1f961fc87e49ad7) (w 0x385a41dc60b1075 0x183c77c4e178012 0x31de1178c769df3 0x3c321f1c27d07c5)) (q (w 0x9f461c4f0d84ea 0x31a62b78c689873 0x2ba2703c7231c0d 0xf2c65c4ae98e2a) (w 0x36ae11a8daa9973 0x2aa73dc32b1cf5 0x342a055c73d0eb6 0xcd474e475b8062))) (q (q (w 0x3c661e88b729a17 0x82a78dc6510bf5 0x17f464f4f1d806e 0x2466d4c9f949a) (w 0xec30f8dee99b7 0x3c8656685e09e3f 0x3c8e4dc84bb10f5 0xc1c03582e3059d)) (q (w 0x3c9e22b8c289e4b 0x3ca630786110d31 0x1ffc795c84b1779 0x3cbe11488aa9e5b) (w 0x17ea798c06f19ed 0x34c432146558caa 0x6cc1044f338c4a 0x117622e862e9e6b)))) (q (q (q (w 0x26a279bc3750e11 0x2a3a79cc86d097a 0x3043e74a8f816e 0x31c5c54f3b818e) (w 0x3cfe0098e149e7b 0xa9a743ce870c51 0x3d0e35c8f418e32 0x193a7a2c4570b31)) (q (w 0x124c59a4f4788ae 0x16a44c74f498d2e 0x3d3622780509e97 0x9827a7c5cb17b9) (w 0x183400680110026 0x3d4e009825a9ea3 0x26d2369c5270da5 0x27727aac877097a))) (q (q (w 0x254a7abc8bf0b5e 0x3d6e32f8f598e42 0x3d760c981910e85 0x1d0a796cf2d1d89) (w 0x32b43854f5f827a 0x2e245e34cad9096 0xcd41854b89977a 0x3d8e19f8ec49ec3)) (q (w 0x1c3a7b2c7210bf5 0x23627b3c449088e 0x3dae46e8f698e32 0x389a649cc930e1d) (w 0x202a713c53902ba 0x27dc0098011001a 0x4c006825c9edb 0x4400688f49edf)))))) (q (q (q (q (q (w 0x22c27b8c9ad0026 0x7d45408f73832a 0xaec40d8a8a9eeb 0x3dde3188d569037) (w 0x1eba6a7c62b1a9d 0x115c4e747af8576 0x6a47b94f799352 0x3dee22b8c1a9ee7)) (q (w 0x26d25f4cbe918f5 0x1ba45064f7d813e 0x53409f888c9eff 0x24fc15d8952829b) (w 0x3bd60048ef49f03 0x3e0e0cf81a91141 0x251a7c2c1971151 0x5060a688850282))) (q (q (w 0x3e1e4a98ea31289 0x3e2610c821d10d9 0x29ce17b8a731501 0x44009800d0fa5) (w 0x1f8424e4f8b93e6 0x26c53947e185ee 0x3e3e26a869c9f1b 0x1136221844d144d)) (q (w 0x3e4621f8447144d 0xfba7c9c1950c2d 0x86c1f64f95863a 0x17415f4f97871e) (w 0x18ba7ccc3b10766 0x57a14cc61b0532 0x186e00780090742 0x3192551c0a91545)))) (q (q (q (w 0x21c2e94c658152 0x2d127cdc1e903ca 0x20f27cec31b0136 0xd741a686c50f46) (w 0x1b9437589c88f47 0x1c2c77c870e907b 0x13a77cc2410afe 0x1c1a070c44b01c2)) (q (w 0x26227cfc6130c1e 0x28227d0cbbb145a 0xbe45458953050e 0x286454a8986850f) (w 0x17c43988ed89f47 0x31b66368a949db3 0x3e964a9871912ad 0x270445785cb1865))) (q (q (w 0x2dc7b04fa78ada 0x3eae1208aa89f53 0x3c2542ca850b29 0x7aa7d6c2ef05d2) (w 0x26c0fa4faf8b46 0xaec7c64fb18352 0xf361e68c229f1b 0x308e73981b31579)) (q (w 0x3ece2d985b10fa1 0xbd225ac55b0969 0x10e42f24e239c46 0x177a7dac4c10d16) (w 0x12e422d46fd8dfa 0x3ed42d485b30b62 0x2d7c5668bbd178e 0x1eec3df87c11096))))) (q (q (q (q (w 0x270a22dc65f07de 0x6e455e4fb78dd2 0x29660d88a589f73 0x82205ac0b516c9) (w 0x11fc3364b65816e 0x3eee2d485e28cdb 0x3ef63a187d70831 0x355a67dccfb0f75)) (q (w 0x6cc5ff4fbf8546 0x3f062348d3e97ff 0x2dcc42886fb1e41 0x1bcc4974f218e5a) (w 0x1cda497cf210dea 0x18c438441a5834a 0x3f0e2bf870a9e43 0xfba774c28b1dd1))) (q (q (w 0x3a0a5f3c72f17ce 0x2a527e2cecf05c6 0x1fbc6584fc78622 0x134c2fa4fc987da) (w 0x1e463c88f989f97 0x3f2a7ccc83d128d 0x171c75f4de99bd2 0x3f3e2fa85f11f9b)) (q (w 0x251a7e8cccf1866 0x3f444574fd39f6e 0x8544468fd590d2 0x3f5e107821b043e) (w 0x28ac3dd8f2b138d 0x3cae11185a907da 0x17d44348fcd115d 0x87c10a857f0be2)))) (q (q (q (w 0x3e5c1f6888d041e 0x3f5c5204fcd9382 0x28dc3d583b30706 0x3cac4de8fcd0f72) (w 0x270454486e91386 0x3cae0d483c7128e 0x87c10a8fd51379 0x3f364e0820f0446)) (q (w 0xdfc1bd883f1481 0x3cac1c7888d1f9a 0x1c644dd89c50352 0x25f41e389470e36) (w 0x3f34446483f919e 0x20fc41e4f2b8436 0x301241fc963128e 0x2ae27e6c18f1bb2))) (q (q (w 0x2ae60c78c050472 0x178c22984b117a9 0x1ec43fa8acd1896 0x26ec2d48ab90766) (w 0x3f5651589c69573 0x397a7ebc18f0419 0x29644574fd98656 0x2af4118822b111a)) (q (w 0x2dc06180bd10d2 0x1bc55e4fdb841e 0x2a247628fd49fbb 0x3f7e1f687c1159a) (w 0x212c3b08bbd0f21 0x1ffc191837b0e96 0x12e47628d95100e 0x23dc4df8a2b138e)))))))) (q (q (q (q (q (q (q (w 0xe2c1c685a9078e 0x1e46188830a8ec3 0x44c1858ec11fb9 0x1a74180862691ef) (w 0x12c425e8b39138e 0x128424e8a890822 0x32443489a508ae 0x18544dd8091016e)) (q (w 0x2ef47ea49bf9652 0x191c2ca4ec18b52 0x15fc0b04fd58e5e 0x82c10485f10226) (w 0x168c2d788af047a 0xadc187828d1faa 0x3b044de8fcd076a 0x2b9442589bf1512))) (q (q (w 0xfb43dc87bb0f56 0x2ae24dfc9bb078e 0x26f43b089a506f6 0x2c141c7888d1df2) (w 0xbcc4a389bf0712 0x1c6c4dd897d078e 0x26fe7e98719138a 0x8ac4468c23115d)) (q (w 0x82c10481130462 0x2f1a611cfdb041e 0x16a45af89bd19f2 0x2a5463687bf0b46) (w 0xf8267cc65f078e 0x39cc1bc8abd0366 0x3344365888d02ea 0x33e41c48b05071e)))) (q (q (q (w 0xcc44e388f90cbe 0x308c4348335065a 0x82408988f70622 0x26fc1078fdb0416) (w 0x1c6c38c89bb138a 0x25f41e38727128e 0x269247bc83f12c6 0x23dc41e48f99572)) (q (w 0x130c7dd48f7928e 0x2ae675f85f4937f 0x103a582c1490e6d 0x1cda668c58118c2) (w 0xdfc1f64cf9814e 0x3eee2628c329df3 0x382a3b0c7611fbd 0x39cc1038209017a))) (q (q (w 0xf1c3b089469f9b 0x1c6c4dd88f90b52 0x251c54486e91386 0x25f41e3834305e6) (w 0x23e638c89c48ec3 0x270c38d89bb1d82 0x1eec4258a890dd2 0x1d84446838f1a32)) (q (w 0x1d864be83c7128e 0x1bc3dc8cd50615 0xd4c55e87ab1d0a 0x39cc0c781190766) (w 0x23dc1a182411f9a 0x20fc4b1897d078e 0x301638d8c049d83 0x82408a80c302c1))))) (q (q (q (q (w 0x63c602823d040e 0xfb43dc87ab0766 0x26f4760888d071e 0x23dc1a189470ec2) (w 0x20fc4b1897d078e 0x82c0d98e0a8ec3 0x2dc602cfcd1ce6 0x8dc457888d10d2)) (q (w 0x25f447b822f046a 0x3b063b0820f107e 0x271c2d78bbd11f1 0x1bc0e48f611376) (w 0x39cc6028e0b115e 0xecc3d588490416 0x23e61a18209031e 0x22bc5448ccf1d85))) (q (q (w 0xdac47c888d044e 0x21a408c83531526 0x26f47ed8c230412 0x27043b0820f1d82) (w 0x258c4be83c711ee 0x4664a3883d107e 0x3dc00d84350f8d 0x1cb423e80550a42)) (q (w 0x7d40f985e10bc6 0x2b3442481df03ba 0x1ec43d587710e92 0xf2c0ca85b50766) (w 0x6a42d48d3680ab 0x46438889cc86a7 0x113c225869c8233 0x11f66ad85e0889f)))) (q (q (q (w 0x3e623b0c1cf0bdd 0x15d42f841198232 0x15dc75f47c79a72 0xeca41fc5f10be6) (w 0x23e61f688f786f6 0x32ea602ca6d1979 0xe041d84d5b8962 0x14b461c4ec185ea)) (q (w 0x3b3c79088e30e1e 0x270c4e089c71672 0x251c38c883c91c7 0x29443d58ec09873) (w 0xdec1be8e229d83 0xf1c76087b9152a 0x138466883a49c47 0x3a0c34e848b04f6))) (q (q (w 0x2ce44348ecf1e1a 0xc7418d88e3138e 0x271415d8e230622 0x3edc30a883d1872) (w 0x251c4b189c11512 0x25f44e681191252 0x2d6c247840e8233 0x6840d248e38d36)) (q (w 0x6960a28b048343 0x172c0e78be50be9 0x172c5f249638b8e 0x462582c5f30bea) (w 0x4664a3883d0e22 0x1a3c34684370c5d 0x17ca16ac2d505b6 0x233a21bc24309c6)))))) (q (q (q (q (q (w 0x14ac4714b398282 0x30e657b85f091c7 0x2ada668c4571509 0x1b644e54ec18472) (w 0x3f541da49c99392 0x1eac572884b1397 0x3d8622b8cb09d87 0x15863c187ed0ac1)) (q (w 0x19323f6cd4f0e55 0xaec32f870508b6 0xc741f787b910aa 0x19ec6af445b878e) (w 0x3b3233dc69b0d3a 0x353e33d870589b6 0x19ac6afc2bb0761 0x146c41d826b06ba))) (q (q (w 0x212c397872d08f6 0x1ee43dd84350f56 0xf1c1f78d9509e6 0x40c657426b8b52) (w 0x3c2081c3b50762 0x2e4255447b810a 0x19ae68982f48a37 0x1a72337c8270cdd)) (q (w 0x2a02319c63309c2 0xcac5e348278152 0x2ed622b8bb49a27 0x17c2335c2bb0cd5) (w 0x2a45394ecd97ca 0x20fe125883e9f33 0x3ede2e38bfb1609 0xaec54587ad0769)))) (q (q (q (w 0x16a460b8fb08f5b 0xc6c04f82f6982f 0x1b743718a209f9b 0x28942d489dc9fa7) (w 0x2eae18d8baa9fb7 0x21e27eec4110c4d 0xc342004fdf8dba 0x17842a08c749fc3)) (q (w 0x14f46724c5398a6 0x1cb229ecc530a76 0x1bac6d34c538b52 0xbb41728ece98eb) (w 0x369e1b5870a99cb 0x3f8e4a8863112a9 0x3a5443384b910e9 0x3f9631c86269d2b))) (q (q (w 0x269a6d2c6eb1b49 0x17842f285a90976 0xb04196830a9fcf 0x3c4e78988c69fd3) (w 0x35c65ca8d711109 0xe4e5ca83931111 0x21fa7f5c2831fb9 0x50e29c81410286)) (q (w 0x3dba7f6c0a903ed 0xe843854f6f8022 0xdf417c4fef8d9e 0x3fc6523879d0756) (w 0x3fce43c839110c1 0x2192646c31d1919 0x23727fac97b013e 0x200c7624edf9dbe))))) (q (q (q (q (w 0x200c62f4ff7991a 0x14d409b4ff99d8a 0x337c762410d821a 0x115c62545358972) (w 0x21ec2d4886a99bf 0x3b9677288e09ff7 0x1ee4528838505f1 0x22ec1e88a1e870b)) (q (w 0x22ec0cb89d89ffb 0x3b145678a709fff 0x21843748870a003 0x401636f8878a007) (w 0x401e4ee86df1291 0x402651286df12b5 0x37d2805c6df117d 0x6a429e500d94da))) (q (q (w 0x403e37588a68a7b 0x21844ad84bb1b85 0x40463158d269b87 0x404e4d3819f1159) (w 0x218280ac5ab0a79 0x1ba44b65005a00a 0x402e80588a6a02f 0x1c3a020c7510081)) (q (w 0x3f7c43447518c62 0x1cdc14f873e9fbf 0x11ee19b847a853f 0x3ee280cc5a91239) (w 0x3f4c4e44fb9837a 0xfb45388ffc9393 0x406e37588e89fa7 0x74a80ec3cd1f65)))) (q (q (q (w 0x24fa80fc0090016 0x21c0f350218352 0x4096366870aa047 0x37b624a8ded1de1) (w 0x285a29ec5a90a79 0xdfc5514b9b9736 0xe145a24aa386fa 0x2a8c778c3f1070b)) (q (w 0x35363dc8d4ca04f 0x24ba814c765029d 0x94c17d502b8b52 0x1ee447c425384aa) (w 0x23e63bb8a3715d6 0x6ba6f6cded03d5 0x4140d7c73d0ed6 0x1dae22b88b88e7b))) (q (q (w 0x40b6117823710b1 0x164a783c6e51e0d 0x271a22cc59508b2 0x40c64aa902f8dd6) (w 0x40ce29585330309 0x26ca81ac3a10019 0x3b1281bc9b10cbe 0x20ac6794acf959e)) (q (w 0x25141c889b699e7 0x340098804a073 0x1b8c506503b8022 0x235a4e1cb551386) (w 0x80a5aac8df0db6 0x4c3fd42038366 0x275a81ec011001a 0x270a81fca190b52))))))) (q (q (q (q (q (q (w 0x20cc65849c38e22 0x29f653e898ca083 0x32a2821c2171155 0x19dc65d4ca98576) (w 0x411e5718728a08b 0x4400986e50fd1 0x360a824cdbb001a 0x3dfc4ab504b8dca)) (q (w 0x2a44d84f7fa096 0x403680687f6a09b 0x413e22b819719b9 0x41464668fb110cd) (w 0x37d62d58adb1be9 0x289445f82eb13b9 0x26c2829c975142e 0x284a82ac9611516))) (q (q (w 0x238282bc9710576 0x306282cc9771502 0x2a4464500da01a 0x38bc4b8505b92c2) (w 0x26cc18f88669c5f 0x417e10b8c42a0bb 0x231a3d9c7b30d35 0x1b7c4ba4f079e0e)) (q (w 0x2ef2831c93f20c3 0x88460b50659092 0x226411a8988982f 0x88c10e8888a0cf) (w 0x88c11a887ea0d3 0x255436f8a1ca0d7 0x22143748894a0db 0x4400688fca0df)))) (q (q (q (w 0x85c43e50718026 0x8a44505073843a 0x40f2839d07310fe 0x12e461e503d93f6) (w 0x222c2af89b6987b 0x41c64e99070a0eb 0x12ec43c855f10ad 0x41d62f085e320ea)) (q (w 0x41de44f855f1449 0x17942f085a91e45 0x41d42d49076a0f3 0x8cc43f5077a0f2) (w 0x87442b50798442 0x21aa83dd07910b6 0x26e283ec9a7013e 0x16a444f507fa06e))) (q (q (w 0x42067fd8233111e 0x420e44c82291175 0x42164dc90370e5d 0x39e2843c719130d) (w 0x3f9a844c1f50fe2 0x41dc7fd89df1d36 0x41644ef4e9ba0ea 0x25dc0d489dea0b3)) (q (w 0x42365a18550a117 0x218a847c4890ba5 0x7cc04d886b0352 0x10242c3509183ee) (w 0x1b6436d8a0ca127 0x28363708a208db7 0x42564da84bb10ed 0x425e4b09051134d))))) (q (q (q (q (w 0x423284cc0a91bc9 0x2862846c4231c62 0x2d1a84dc9770576 0x3f0457a4b4788d6) (w 0x297477b8cb71a86 0x108c71888e51686 0x423252ecf330c2a 0x28345074f338c2a)) (q (w 0x183c31146db8db6 0x1ff425d8e9e941b 0x32dc2938d20941f 0x108c2a84e9f8846) (w 0x440068f529f83 0x416c0d489a69ea7 0x42360fb81f30152 0x3a0a84ec42314c9))) (q (q (w 0x121448a509f8c6a 0x12162118af50d36 0x302601c85471811 0x4286454819712c9) (w 0x349a851c4c3178d 0x29044584d27863e 0x22d481d50a59886 0x429e5de89d8a077)) (q (w 0x822585c1b31615 0x3eb2854c0ad0392 0x19fe340867f0916 0x3b4078844b00a1) (w 0x21e404f89b69f5b 0x3df67be8876a157 0x38215ac2b51e99 0xddc08640e18052)))) (q (q (q (w 0x3cee0648f3a821b 0x389a7a6c2f31f41 0x3e7c5744e2782ae 0x3b2e2038eca95d3) (w 0x35b25ffc23b17fd 0x101c6bd4d6d8816 0x1176303845c9af7 0x19b2303c2451bd1)) (q (w 0x9147e8466d8c12 0x3e8610f8f9c9bd3 0x19ba7e8c213209d 0x85c02a466f8c12) (w 0xb5613382d480ab 0x19ea5c0c2571701 0x9f46a7467b84fa 0x2b562038ad49a9f))) (q (q (w 0x31b2223c4471af5 0x3ca44714c6d878e 0x353e19b8d4e91c7 0x37d228ec22f0a39) (w 0x12ec24e4d7b842e 0x139e20284e69beb 0x279a171c2e31edd 0xbac468504f8cbe)) (q (w 0x42b638e871b1192 0xaec82b831f10e5 0x33b60c78ceca15f 0x2302858cbff1201) (w 0x16bc45450b3833e 0x86442c50b592ca 0x311e623887ea16f 0x42e647082111181)))))) (q (q (q (q (q (w 0x42ee46d82111175 0x42de6238211216d 0x15de2f885771a71 0x2d9a85ec4bd14dd) (w 0x67c4ea50bf833e 0x113c02750c1916e 0x42ee85d8898889f 0x22ca85cd0b9113d)) (q (w 0x104467a50c38422 0x43162618ffa99eb 0x431e30082ff0955 0x38a479982a914b9) (w 0xc7c85e4a5d91ca 0x23442d790be9e67 0x42f646488d91142 0x136475f8bdd17f1))) (q (q (w 0x42f685e88da97f3 0x43262a88c011c55 0x103a5fbc42317ed 0x1c7c2dc85bb1d96) (w 0x115c5fb9050a197 0x1ec4542874908a6 0xf2c8568f830b5e 0x238446c88d10576)) (q (w 0xef25fbc8c91142 0x89442d5051837a 0x311e85b8c471142 0xc1a856c2b70761) (w 0x2b9c73c4ec79d8e 0x67c85bc5ab1d8a 0x3e0c7b988d0a19b 0x43460cf8e78a19f)))) (q (q (q (w 0x434e46b8c43116d 0x232a86ace851e69 0x219286bd06920d6 0x8dc75350d98466) (w 0x8d44434e819d02 0x8fc58a50db92ba 0x315e05b8c56a1bb 0x1e962d487a518a5)) (q (w 0x3a8286fcbff0ff5 0x6f445050e18972 0x296c1f750e3838e 0x1be45238a7094b7) (w 0xc742f28cc5100e 0x1bec41886908df3 0x2222418c31d0dee 0x410c46550d9a1b2))) (q (q (w 0x8bc11188a0a087 0x88c4665043a086 0x88c46b50e592f6 0x88c3e750e7930a) (w 0x1d2c6cd50e991e2 0x43ae02580ee9b37 0x2022419c8331d41 0x3c2876c1c3038e)) (q (w 0x1cc63c50ef848a 0x16a41e3892e98f3 0x31f62298c7ca1e3 0x129a35ec6bd0ff1) (w 0x1a439c50f3971a 0x8d442b473980e2 0x8bc40250f5846e 0x22ac1168864a1ef))))) (q (q (q (q (w 0xaec6d8422da05a 0x43ee22f8be4a1f3 0x2c710850f17bd 0x43f611588049c43) (w 0x180287fc0c91c29 0x1b425646018d0e 0x44063648c8e8d0f 0x13a2881c5290309)) (q (w 0x184434b5105888e 0x110c21646118c1e 0x28365068b42a20f 0x24b46ff82611c51) (w 0x13fc65b4b438846 0x3c0898e12a213 0x442e22f8bdc9c27 0x57a40cc2b71031))) (q (q (w 0x4e428b510d82ee 0x50e0a18b388a2f 0x15ac2b48a03081d 0x2bd424189109673) (w 0x444625e8da8a21f 0x25144a98861127e 0x3cca889c95512b6 0xf143d64f33813e)) (q (w 0x218448f893f013e 0x44564a288a712a6 0x215a01ec03d1701 0x57441251178456) (w 0x44660ab8c56904b 0x216288dc59d040d 0x2f5a88ec2270462 0x445c43e4bd782b6)))) (q (q (q (w 0x447e1958b88a22f 0x17ba2a6c4210a99 0xf445de459b8b36 0x448e1188014a243) (w 0x2dca715ce2b144d 0x1c3c38383890d76 0x1c2c54986b8a24b 0x2d62549c6c909fe)) (q (w 0x9e613f8279074a 0x25144308fd912a9 0x449e3188d6484ff 0x25bc4b8912112ed) (w 0xa8c78651219152 0x44ae31886252253 0x9042f8512d9eee 0x318427f8cb2a25f))) (q (q (w 0xe943874cb38ad6 0x328c64d86310da2 0x149429886b8a263 0x44d66da85f0a267) (w 0x14942988cb7191d 0x373289bc56b1f3e 0x11c42575139858e 0x37c60ae8df0a277)) (q (w 0x218a89ec43f0a95 0x7243f4513f8656 0x450e1c78d04a283 0xf4488f51458656) (w 0x27ee4fd840ea28f 0x301a8a4c74707d5 0x330c49f514b838e 0x4da8a6c95b12aa)))))))))) (q (q (q (q (q (q (w 0x4de0c2818b06de 0x28944ba8b9b1b61 0xc44187914f8dbe 0x454661b869b1e3e) (w 0x1ee45728593200d 0xe4c8a88c1507e2 0xc3c88a4c158b46 0x30dc34d8f1f0622)) (q (w 0x154438e87190e22 0x1c7438c8c152226 0x176420584f10aa2 0x2c84388854f0a4a) (w 0x275c83e8a8a982b 0x2b9442585932242 0x45463dc87bb14a2 0x45445388ffd07d1))) (q (q (w 0x263c5b38988a2a3 0x45444ae88ab130e 0x3c7c5f884011e9a 0x328c38587070712) (w 0x1bc64c842d182a 0x1acc0e885d90012 0x154427885090a4a 0x7f40fd8eb30a9e)) (q (w 0x83c11e82410486 0x1c6438885a30bea 0x390a0fdc18f0e3a 0x7f675681d102b6) (w 0xf1c5dc8b892079 0x202c48e84dd09be 0x9bc70a827304e2 0x5741008afb11da)))) (q (q (q (w 0xd457d4c158962 0x305454c85510416 0x168c0fe85c70362 0x229a60ac4890bda) (w 0x2cb44a4893f1082 0x1ee43d387ab070e 0xa0c1bc834307e2 0x39fc5d9830f0022)) (q (w 0xf84034806f001e 0x4452596c6890366 0x6cc0c78b2d229e 0xf1c5424b2d89c6) (w 0x21ec43184570576 0xc6c433887310d6 0x390e188830b0802 0x2cb473fd11d222d))) (q (q (w 0x63c2d184e31c86 0xea4034806f0366 0xaec52f4b2d9ae2 0x40f618784011736) (w 0xed41a191330c42 0x212c8908b3f0766 0xfc43dc87bb0f56 0x1c7438c87110b46)) (q (w 0x100418e906ca22b 0x453e188830b222f 0x454e59f8b7d07d5 0x455644382271151) (w 0x1eac310903d0769 0xfac1a187b92266 0x44548aa8b3f22a6 0x152c6b88b2d229e))))) (q (q (q (q (w 0x149429981391912 0x3b641058ab1081a 0x1bc0348eb31d5a 0x1c643888c150366) (w 0x7ec2f6818f0e3a 0x285c85587ac965b 0x218404f87ac982b 0x305436f894512a6)) (q (w 0x402c1e59008982b 0x42ae4198e78a07b 0x44564b2896112de 0x22fa8abc3931281) (w 0x285c5128a1d16ce 0x229c5b38954a2b3 0x277a5b3c95b12a6 0x456e50c89b91cf2))) (q (q (w 0x45668ac86df16cd 0x152a596cb2d1641 0x112421f87070d66 0x152c30e8a92a2bb) (w 0x32cc8808707001e 0x103c76c81fd0a4a 0x2cb47cf915d1b6a 0x1c440fd85ed0912)) (q (w 0x390c87c41fb8e3a 0x202c48e819f0802 0x9744028e1511e2 0x56c0ae8e1911da) (w 0x20220fec20f03fe 0x38664748b2d8dbe 0x15441068509006a 0x1c6438881fd0a9e)))) (q (q (q (w 0x44ca87cc2430e3a 0x5748afce0b04c2 0x1c441038ead02b6 0x304413983a4a2c3) (w 0x142435980350e16 0x7f42a78551041a 0x4584120824321f2 0x1c7438c87110b46)) (q (w 0x457451a41fd83f6 0x96c57d8c211823 0x17d4103815b02ba 0x7f411e85c70b96) (w 0xadc5cc41fd83f6 0x1a6c03a831107e2 0x83c64c84910906 0xfc287ccb3f0bda))) (q (q (w 0x1ac1a1831116fa 0x152c30e86032266 0x190487c85d90a4a 0x30dc1078eb31e12) (w 0x2cfc2f687190c22 0x38f4166406b8e22 0xc44721869b00e6 0x2cfc0358401182a)) (q (w 0x1c7438c87110b46 0xb3638e90630bda 0x42b2301d0b313bd 0x19061bc80750686) (w 0x176409984910906 0x23c3204133801e 0x4cc204853308da 0x4ce784832f0022)))))) (q (q (q (q (q (w 0x1d2236c48308d9 0x4cc19d82e705be 0x1cbc32e869b055e 0x1ee43dd87ab1096) (w 0x180c5b983ed0d76 0x30dc23685a3167e 0x35c416690630c22 0xf842f6820f0e32)) (q (w 0x4ce1d4871d0e22 0x23c20082e70615 0x1d47218491182a 0x11b42d183b5056e) (w 0x67c805408f967e 0x1ee43d5808f200e 0x25c2047cb3f07da 0x218c4bb88a91cf6))) (q (q (w 0x23c166c96512de 0x7fc5908d710266 0x301c38e87190e22 0x414a047c241041e) (w 0x29443d58a8b14be 0x418c59f83e90f72 0xc4434d8bba8267 0x32645908d710266)) (q (w 0x149404880fb0bb2 0x23c2a7820d1632 0x3acc603871d0e32 0x9042f6820f0e22) (w 0x252467188a6811f 0x2b941da90c10dd2 0x2cfc1f487b90f56 0xf8680b893e8753)))) (q (q (q (w 0xe2418882b70752 0x1244385869b00ea 0x176427886b31932 0x168c6408cb31912) (w 0x1c44759871908da 0x23c7cf85ed041e 0xfa638e81fb03fa 0xc2c5d982e70681)) (q (w 0x2e5c1da42e780ea 0x297e85389d68c83 0x297c2c8819f0ed5 0x1ee43dd8ae51096) (w 0x180c2a584f107da 0x1c1c320861f2026 0xa941d282910d96 0xb9c15b82c3160e))) (q (q (w 0xb9e59f800917e2 0x22e403bc07703bd 0x190415b82bb00ea 0x2ef445d476b967e) (w 0x180c52f819f1172 0x1eec3b7884b0ed6 0xb9c07d8bb907d6 0x301c1668c07167e)) (q (w 0x215c888888685cf 0x225c44f888b1132 0xfa488982e7071e 0x1c64236871d0b46) (w 0x83c3888eb3180e 0x7ec0fe808f0482 0x1dcc03b807485cf 0x39e454287f7056e))))) (q (q (q (w 0x263c0cf83cb08ae 0x25fc455898712f6 0x1c442d182e712ba 0x7ec38c846d0e3a) (w 0x21ca03bc20f03fa 0x2d7c15d90571cbe 0x404c1f587bf170e 0xb368a882cd167e)) (q (w 0x261c4c790bf1311 0xb344ae897f1156 0x328c1c4862b1e9a 0x1acc216870b0e0e) (w 0x153c2a880fb09e2 0x1dc04881ff017a 0x2438e87190b46 0x83c3888eb3180e))) (w 0x1de0fd81fd011e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(19,127242025229758921382625287),(22,109962371203209),(30,136123914096138966376498872388426949271558),(32,4371425231985412696714233838344356115507191822),(35,65289410570967669760229511),(42,2535548817783202240660741470543901),(45,454634856505781752285016908601761049657410),(53,835858323187158654105786830571487340026185093671663657889751267475482),(59,40379864461363033056567433405903659164),(70,544755278406032920444406988938),(85,1582191371073917348503010435743750),(90,1040445877024596103),(112,114910240563337),(125,1094498417932353582),(129,52174511276858908223245567086349860904),(132,127242468005662085500534803),(134,134700644655253),(140,14362820694),(145,703177750965524787600633831443),(153,2810231494007184989352486636008433230895382542),(155,534854175943384603354314457224),(160,117657944973335),(161,963857191876878359),(166,963853886832238615),(205,927828394320977935),(208,117570471193471488694116358),(210,117570471175457090184601610),(215,1338782645162543749576811622776838),(224,707150362641645626),(226,986380138286637190),(230,981886983952629915),(231,1026944424327389391),(253,4929182673506229621163016773165211),(254,4929182673506229621163016773165194),(257,5866771764703841624203),(278,85771571437601),(297,166029410197518),(301,91819019944070),(302,94018043199622),(303,98416089710726),(304,124804368777350),(308,1271288134118283426971757827006145081196797986),(309,11419319741546961422224856298497859665496098856992),(310,14905419600110310195234),(311,92918531571846),(312,95117554827398),(313,99515601338502),(316,16711983256),(319,111230030769521959713120310),(320,194621209362531),(323,91282533492991351870316558),(324,10847144912192706764806),(327,95668787273862),(328,126455112851590),(329,126455515504774),(332,1621361843598065703),(335,16616688727486171559200521059907477510),(339,15705358563),(345,131957033476281),(346,128103306305670),(351,10994736874783114616842),(359,1053944578930204810),(362,111234457600773039487164461),(363,212523165492200682788326650029407069528578917757329434),(369,1067478468093370536),(373,94905289007702009469853725),(414,131953275027600),(415,874060931337305936670510252112),(422,11289920813158069854226),(425,309514329630138465305336471574),(426,133052988022930),(432,716158662817660982),(435,128150416794022560659816468),(450,6510814431904284138174343830298638),(457,136349642858551),(468,2810206991017052948062766610361952169672130592),(469,11806208971939372072977),(486,123617277192009961460531234),(496,15436562490),(497,9335151509361906786461),(505,2535600816705977672617048215519264),(512,1425454),(522,12322888959833724805134),(523,12322888955985366491143),(524,12027736550504451858438),(539,1085491220019667089),(546,62871485144761566481203340),(547,1135044011537080521),(550,1094502817254269129),(551,8892123369431062618246),(556,57491443542417847953778846112267059206),(557,20771479611373918284407259527203119136),(558,297137347494716228791800496162),(573,72845455256526777952116878),(574,106394659703615545389318176),(578,596757829619378413292138127536),(602,12987052816778052313120),(614,1085485721589465289),(627,1008923428546789520),(629,1080987069898670224),(630,10603913246),(633,309514329630174497402702397472),(635,111225787599529900205940815),(637,12470512451469814947858),(651,1040449725516537879),(653,936862535503831185),(654,4612122915974116999197),(666,34155991763780352463994912),(670,37782510941182860168790047),(678,7969961829224621981831),(683,9150301215920327696438),(688,2434136767347830231678982132613144),(699,8892357587952867737753),(704,1121521666105114777),(705,1117015867454570701),(711,1950162546862784544),(715,716158662750642318),(717,8302021240249109840075),(718,133055739748507),(726,1103507267864068296),(731,2515266406971510306941989988876316),(736,1026942225773822109),(743,1139536064882999453),(744,569517707998561919609278292118),(746,1135030266232520860),(747,12987016787981636993041),(750,1121528812326559913),(755,2535581007247682056356713288040480),(765,16242262243),(767,1117027414004367540),(768,623994324020014191021168885930),(769,9298140883638609731611),(770,130307833077937),(771,8412728721337704718481),(776,16175112400),(779,10551785325185745502233),(781,9187311814154826997899),(791,13282196222757367775272),(793,1085494517279621265),(799,1080992019110232232),(800,19647258443769736394440730),(801,1117024664621220008),(810,16242204843),(817,30510117960608411251356660745974163549692723544070),(821,747785909949320968928634470447),(822,307042076882487431396084695084),(823,307042983687456028022492430370),(824,9335174030111171870889),(829,9187564032779745624237),(831,76171182140358783877128334),(832,1135039063399415980),(833,626471413208890032881357258924),(834,1135037413930541228),(835,936862535571259531),(841,557139818393957665187208216715),(847,66499000473371151367766155),(862,309521584070576447957808676896),(866,13724918087124272185396),(873,1135041812513841332),(874,9187573055923462873301),(875,1135043461982617780),(877,16644980966),(886,14462787848422581518390),(892,299615645240530850851462701088),(894,7708187196958688130282974519984208),(895,1020099166546597742856454406176),(898,1085492868750647441),(923,14351864145614343323654),(924,8486466158036507517062),(925,14499438098204019736582),(926,1683603422718953213516427619811334),(927,14315123789751604543522),(928,14942159955973048975366),(929,15089733908562725388294),(930,123616834470152191827386402),(931,3023169),(932,3514655),(933,3547451),(934,37782916774058281973399612),(935,14499591230488700059682),(936,1121528813870317752),(937,3350793),(938,3219725),(939,3318029),(940,3350797),(941,118211594018951),(942,3481873),(943,3547409),(944,8412728728488490205391),(945,3350805),(947,3449113),(948,3547417),(951,3416349),(952,3514653),(953,3547421),(954,3023135),(958,1121530462063755417),(959,1950141653927059470),(960,14794739135668052885538),(961,14499591248083033849922),(962,3187043),(963,3187015),(964,123155906691105),(965,788217906391629963),(966,3219811),(968,96218677100593),(970,19647258394225192422604814),(972,3481903),(974,3547439),(975,3186995),(977,36272091640008663909163026),(978,37783211944481459865616416),(979,3383607),(981,3383611),(982,32340979549718945017839630),(983,32644945066126123295170586),(985,126039408962314107372666940),(986,3350845),(987,80273610948675),(993,1445717609772875824),(994,3285353),(995,9187564041576979857568),(996,3318099),(997,14942313105852063088706),(998,80273610948709),(999,711649014735487006),(1000,15052993570294320398402),(1001,1035908187906162790),(1004,34156139261164601313984526),(1005,1661872248267030542),(1007,3481935),(1008,24181431311148993462222862),(1010,282280555275775397087943393298),(1012,1089951383434608754),(1014,114857140170669537115316284),(1015,2842945),(1016,2842911),(1018,3514715),(1020,37783211944482009621430304),(1021,1080944184179867760),(1025,3023201),(1026,702641815480746012),(1028,1116972981198831736),(1029,1053922586415644778),(1033,3579064710499651502097),(1036,1860080661596823626),(1037,32644945066125572801159182),(1038,2974043),(1041,1058448728514674830),(1042,968361891486376071),(1043,86441553765684210439553055),(1044,1013428677374484683),(1048,36574175408367542557073440),(1049,12802522322347705884742),(1050,986376289995956366),(1053,297140974714950986839901093940),(1054,16242098231),(1055,1026944424863801489),(1056,11585118278274758623261),(1057,109411771653769707727052827),(1058,2744641),(1059,24181431293125247895814161),(1061,3416445),(1062,11806208973589243494429),(1066,3383659),(1070,34156139261156903793066016),(1071,1026942225639629000),(1088,684627416971264024),(1105,1085489020191482032),(1106,9298244509318241714379),(1121,24181431311140196295327758),(1122,72846340947973834312122568),(1137,1085489020795486384),(1138,1044962122311327951),(1140,80273610948662),(1142,837749804301860922),(1144,80273610948672),(1145,23879015370781403396653070),(1146,927821796849270862),(1147,11584825526706659319834),(1148,86742825904327642453377050),(1150,981864992377716826),(1152,1008886590141939808),(1153,282276323961615250046836957202),(1154,125903880405126),(1156,87971600752655),(1158,104577987070891935062900751),(1160,70730683825120790760251596),(1162,8634058125577939419334),(1164,8486479672687237652682),(1166,1134987379708313724),(1168,104580053358461655569883162),(1169,932353985255563403),(1170,9187573052624927908041),(1173,1089990971155439762),(1174,1040450275608486035),(1175,37783396411922745173442592),(1176,1121528813870399686),(1177,8966104026902922125513),(1178,2434178864865468816020628893401122),(1179,9187564043225576104141),(1181,1026942225236975816),(1182,1040449725315375251),(1201,75264044999739703767072925),(1247,106390084321065885076029457),(1249,16980426966),(1252,16644980950),(1253,63145348290970494991996903881989120026),(1277,1080980472493310064),(1285,16108011632),(1286,9150666051479267909830),(1287,13023838208638473871374),(1299,1094495120471548102),(1300,8264925050529462878257),(1301,5050916748228279694518374927663136),(1302,95667176218673),(1303,12322934001327489499206),(1304,125359158403281),(1305,118761685925959),(1306,2031846),(1307,3383583),(1308,2629919),(1309,1445673074652561430),(1310,12802603372845937917984),(1311,1292568831210160160),(1312,10551947470165694996502),(1313,126454038732824),(1314,136354878718048),(1315,3547457),(1316,1292568830941724704),(1317,8264979067335235330075),(1318,1094503917638443206),(1319,1026940026482163865),(1320,3383599),(1321,12986944725439260139551),(1322,2892063),(1323,8855148803293056737310),(1324,720663362091032723),(1325,19647258394225192691089440),(1326,74962330121229603585056975),(1327,940906974040123966614305194044),(1328,972895730972352647),(1329,1026940026280878283),(1330,8412692695292820635790),(1331,1508768004556062768),(1332,1026937277300465809),(1333,8412670174545636294795),(1334,3547423),(1335,309519165923712734181814820878),(1336,11806425149669892284448),(1337,225322920576877649162462814222),(1338,8855139778499468304443),(1339,136354475982944),(1340,16643711040),(1341,12987016787981636935697),(1342,16644882496),(1343,8412683683694915035271),(1344,10551947470165694996494),(1345,86441775180659589822799886),(1346,27808651491857247890653210),(1347,2031703),(1348,2031830),(1349,11142315338119512449038),(1350,1080977166776803382),(1351,1013406134097330321),(1352,282280554095039643588122443794),(1353,616567590146562182670152319122),(1354,11806479192865622130736),(1355,132506722082992),(1356,118211527385238),(1357,10551974489564368805902),(1358,8633913992245169733770),(1359,2629947),(1360,309514328670813196232205615135),(1361,23878388113937700028153887),(1362,8523422700980246069390),(1363,19647258394216945615552526),(1364,1013424278857842841),(1365,3121505),(1366,1715924790516776992),(1367,1085491219751624864),(1368,1013428124329910414),(1369,968361891486449817),(1370,3579082724901046706193),(1371,5903674260600472125494),(1372,8412728726289198088337),(1373,932341340871843994),(1374,963850593868234838),(1375,8302003194510626160776),(1376,716150961068228654),(1377,76168193357941247314985006),(1378,16980525283),(1379,1753152),(1380,16913186940),(1381,64987179116067311202762888),(1382,3514721),(1383,11843318655411913613344),(1384,1445708812874547232),(1385,29319698112943135964528654),(1386,1085491218744606873),(1387,16644292638),(1388,3121439),(1389,1292586425543950368),(1390,3121473),(1391,309521584070549411513952895005),(1392,29319845722916825407553568),(1393,3121499),(1394,3383643),(1395,2892123),(1396,1121523865262686420),(1397,3416379),(1398,1292566082363932698),(1399,14631485530),(1400,6862904954082770862138),(1401,9335079445721024561305),(1402,1040449725382910154),(1403,1139536065151606984),(1404,67705712620638843091812430),(1405,7822338331537795268742),(1406,138555109851260),(1407,16644685902),(1408,9335174030106943537182),(1409,14362591262),(1410,9187505493131415257245),(1412,136354475016249),(1413,932333094467510411),(1414,932341891634380959),(1415,14315123807345938333762),(1416,136353804435486),(1417,15101272217),(1418,842261101920067731),(1419,716152614697943104),(1420,788217356300238987),(1421,842269348257251467),(1422,932341340804694166),(1423,16643522615),(1424,2031680),(1425,16644833376),(1426,15033172055),(1427,986406526632845459),(1428,3383631),(1429,2892111),(1430,1116972981198831671),(1431,3416411),(1432,68010231755542662560481310),(1433,1139547611231748312),(1434,9298244509318241714380),(1435,24181431293125797785845777),(1436,8302012232500166361208),(1437,62871780463815627174445190),(1438,1292583126337929242),(1439,1134992872366907451),(1440,8929061886975671803965),(1441,8523368657784717525126),(1442,19647110820264355939139598),(1443,1058459725174284427),(1444,121508115734677),(1445,842269899086880907),(1446,932347939015483531),(1447,9334975834338937225364),(1448,972895731307430035),(1449,118211795427475),(1450,136354878177310),(1451,8486340030308973068315),(1452,16711983288),(1453,132505715417264),(1454,72543814295617704243101838),(1455,3481969),(1456,1135030266030686301),(1457,1080987070167130256),(1458,788217906391629969),(1459,5111761502066994175337067939487770),(1460,70730204160228680669446282),(1461,8634058125027579117706),(1462,1103507267192979656),(1463,968361341596418201),(1464,833263249520951440),(1465,37783211921949166198521888),(1466,720663362091008147),(1467,65289669010057027776749704),(1468,73752592536779443454320793),(1469,1135037413930442924),(1471,19647258443769736931311642),(1472,2028404386284037923462673126735878),(1473,2028404384168011861222355525255174),(1474,1058460275534569670),(1475,19647258394225192691040270),(1476,37783101309053563100954672),(1477,936862532081139847),(1478,1085492868750647503),(1479,1058442130840871051),(1480,1085491220020134095),(1481,1441255788969918496),(1482,1116976274834137143),(1484,1445688469694529562),(1485,9150639005139001606187),(1486,837705268711596057),(1487,34156139369260888915304480),(1488,8043483046404751335483),(1489,3121467),(1490,932333094467453063),(1491,1711498158918238268),(1492,1058466322848465038),(1493,96718529974000387191210001),(1494,96218408665131),(1495,3481963),(1496,103915594293390),(1497,96218677321870),(1498,109411771653779054783848495),(1499,3416427),(1500,1080959577744744497),(1501,1080943079768596527),(1502,14020088508102268911676),(1503,932336942758183047),(1504,8486470663288824971407),(1505,73450730012249808406995078),(1506,1013428127551529110),(1507,13577366650333239574576),(1508,1040449725315760270),(1509,8412683688093565944007),(1510,1026944424931451080),(1511,702630265642000443),(1512,623997044324487280414646984908),(1513,8412710711340798976150),(1514,936862535503962271),(1515,1094493471136538771),(1516,1080963428250878096),(1517,74962293209726508034818248),(1518,1026944424662982860),(1519,968389382498336903),(1520,1013430876397363357),(1521,8043730777923791315082),(1522,1121521666642092236),(1523,7708108003858232444792497196466208),(1524,68916926151810173283926151),(1525,76171514204269013838266580),(1526,101716839432344),(1527,75264635363109006095352008),(1529,8855450584058294812829),(1530,932356186829086879),(1531,1544937361397004044785934315796476390903684017018340900894),(1532,68917073721255861844885649),(1533,1085492869623087313),(1534,9298280542513307254996),(1535,87421711687819),(1536,123709555318944),(1537,123709823721632),(1538,15975236169797300600849),(1539,1013397337668722827),(1540,119310837670039),(1541,1094495120471548054),(1542,1013412731167121555),(1543,1058466322915647686),(1544,8966153566498823217353),(1545,118211594494102),(1547,309514329630174494103362068497),(1548,104576695564619044209549341),(1549,27808651491856696322809878),(1550,18136064199188913963876366),(1551,309504657042854804172140847118),(1552,127007620407462),(1553,64683988425928083304095761),(1554,1121520016703504534),(1555,11806479192865420607517),(1556,4612172457219889520669),(1557,73752592532275843088703636),(1558,34155733486843123370377230),(1559,13356005721448725102666),(1560,1121528813870252208),(1561,1026944424662892697),(1562,104576031414278396255133725),(1563,76171219020335037466517712),(1564,9335079445721628868768),(1565,129206845071506),(1566,10588940058399395668000),(1567,29319698112917294823981070),(1568,1914091971287842864),(1569,10551803340134145040406),(1570,309520072064724675183499501597),(1571,711654513233231905),(1572,1040449725517127830),(1573,12765709902292852490266),(1574,62871780463815627778539664),(1575,114363102093451),(1576,1562802403186245664),(1577,14020088509750865256508),(1578,9335174032309725266120),(1579,788217356233130129),(1580,29319698112943136233275424),(1581,34156139337730741036646417),(1582,29319698112917294823981078),(1583,13577312604388730871887),(1584,9187573055923462799573),(1585,5050916748228279694518374927654944),(1586,86441553765684210439544854),(1587,9187564043226314367183),(1588,9187568539678377894089),(1589,102266997989527),(1590,37782916774043986778587184),(1591,309517654397557380915957006361),(1592,1121523315305160857),(1593,87421510402081),(1594,1982551),(1595,4612122915974116933661),(1596,114363102224523),(1597,118761685926023),(1598,113812741693515),(1599,114363102478471),(1600,623997044324487282064988283088),(1601,9298244509318174679241),(1602,1508768004824694864),(1603,123709823778849),(1604,8486475169637500305608),(1605,95668787273871),(1606,111225344855148633803726895),(1607,616567892894588977933727752392),(1608,1121520017039089872),(1609,76171514217785310546690228),(1610,1562802403186180128),(1611,8117288055794293702795),(1612,130307229155533),(1613,1121523315976634537),(1614,14020088512500852293692),(1615,73450914556265487358607560),(1616,8560329705974331457736),(1617,1121530463808970968),(1618,8486466158589753491531),(1619,1855536378965262368),(1620,94904624852840169098043423),(1621,62870046267194771252543623),(1622,126039704146252481790967868),(1623,282280554205729115229634494482),(1624,12765561280205473407007),(1625,616567590700005037278085365960),(1626,123709354016928),(1627,1040450275608510671),(1628,4612203982417885093917),(1629,1121528814205984976),(1630,10551893412126692425745),(1631,827009236169709322316370542671),(1632,11806208971389683367961),(1633,309519165813032273038830600224),(1634,34155991763778153507848224),(1635,37783101309053012942479389),(1636,119861331779735),(1637,13356465095208189386826),(1638,544757696257681158551681302668),(1639,123708816728209),(1640,264946977058585754074440089626),(1641,309519165923766794971811274812),(1642,1441249191900184608),(1643,127006881423399),(1644,24181431311140196295327761),(1645,981886983818403975),(1646,34155069322960886986653713),(1647,104576695564622343550132250),(1648,113808983597131),(1650,1121528813870096557),(1651,114856845130850747745271857),(1652,1121523315976560841),(1653,4612208486017445355549),(1654,1860071864429928530),(1655,60147454136610015368790030),(1656,19647258430245742634549270),(1657,1855611147165237296),(1658,118761684787223),(1659,792729753094414482),(1660,963141229284086599958348816394),(1661,1445724207648178236),(1662,13577366650333239771216),(1663,75264524642109967228846280),(1664,118761685434451),(1665,136903694131257),(1666,34155991687204313848217632),(1667,12765709898993713274909),(1668,544757697290793403921059741836),(1669,72846340947976033335107729),(1670,11879637135),(1671,29319845722916825407553565),(1672,827042477460455760500823244872),(1673,111225787599529898595065873),(1674,1932097572630626384),(1675,972895731106177177),(1676,11806353092076122865689),(1677,14020088509751939129436),(1678,118761684885575),(1679,104580053358429769665429575),(1680,8929206035155875692742),(1681,1085494518957662409),(1682,1558361475721682970),(1683,34155991763778151293124625),(1684,1121523315976626377),(1685,13023964301730452537376),(1686,8412683683694915084441),(1687,614091710584585833374241325254),(1688,127008761258150),(1689,29319808829428677921341469),(1690,1040450275608019079),(1691,29319845686869884500394006),(1692,8892357587952868163744),(1693,1013430876867567776),(1694,8892357587952868188320),(1695,116009685147786),(1696,1089990971021205705),(1697,8929264583050610270409),(1698,9298244509318174605513),(1699,118761684885527),(1700,5682236721587380559901),(1701,8966090515553747280019),(1702,1855584755664781344),(1703,1121528812594897041),(1704,2150183021712667094620374800023562),(1705,1040450275608092807),(1706,37782916796570231252451357),(1707,1044962122310992040),(1708,1121523315238314134),(1709,1121528814205984849),(1710,16643940406),(1711,11585037196439035723823),(1712,1121521666105204940),(1713,16644694215),(1714,8560329705974532849870),(1715,76171514204269013838307544),(1716,623997044361412295409798979800),(1717,9298280542513911234761),(1718,8892389116998885998797),(1719,7708108006276379231926934898696224),(1720,136349642924089),(1721,9187523510829668040878),(1722,11806479192865622130720),(1723,14905509701243808317480),(1724,11806479192865622065184),(1725,3579078221848289452046),(1726,195614173317910347790000766993),(1727,127008761233513),(1728,1139547610493419733),(1729,15435980854),(1730,1121520016703463627),(1731,11621863147636018077725),(1732,579421832554398342737652990090),(1733,5050854819189338533401534304747552),(1734,626472924550668016853850972358),(1735,11806208973588706623517),(1736,11806479189566751637536),(1737,94018647244934),(1738,309514329630138468605683433504),(1739,14020088505352482938909),(1740,96768768458795),(1741,130872714015405558066536474),(1742,8412683685340961161351),(1743,309517654212968340240143351840),(1744,29689028747281),(1745,85765531115537),(1746,1884247),(1747,1121515066820567219),(1748,309519165923712737481087778833),(1749,4464548965583463874585),(1750,123615100291544634567647238),(1751,114859759342597481028821024),(1752,37781330205425513064038426),(1753,122407096840658888262115334),(1754,1026944424931295389),(1755,8412728726288929980573),(1756,11806208973589042167833),(1757,98967590600758),(1758,8966158069548157419667),(1759,127006881423459),(1760,53329938096153),(1761,5111523776171343925250159546908719),(1762,8892380097151891718286),(1763,1085463729074946190),(1764,932356186829086859),(1765,981904030141407378),(1766,1035924132972314758),(1767,53329938096145),(1768,896312544523829383),(1769,9003105606938620502163),(1770,75264524660127665212891353),(1771,1044962122311000233),(1772,1013397337870123150),(1773,1013412731167154318),(1774,936862535235526815),(1775,1589821252104241226),(1776,29319845736440270149992480),(1777,842260551895662646),(1778,34155733468823776722681870),(1779,1013430876330262673),(1780,1026944420635943057),(1781,8117409665079062012051),(1782,321263112565330333312722423503567937839244),(1783,128108541042822),(1784,972895727750733959),(1785,1040428282691272873),(1786,12322861933837510909966),(1787,8265118744344961491001),(1788,968388282986668167),(1789,1360178899908419598),(1790,134706416214162),(1791,972895730300936330),(1792,1008868445380812817),(1793,986406526565638286),(1794,19647258443765338347929626),(1795,968382784086392978),(1796,67707778714526292569571424),(1797,98416425255046),(1798,8633913992245169840270),(1799,8412683685342639022215),(1800,16616688737389691836617105506075492358),(1801,579422437386256546727319494803),(1802,788210208669253766),(1803,968388282986913931),(1804,136349240868998),(1805,1040455772025503878),(1806,8043465016613079097377),(1807,11806208973588706598929),(1808,8929206034605582499975),(1809,37781330205429361757511722),(1810,968376734960574611),(1811,968361341193633816),(1812,1040455773166624934),(1813,601708682971479263127449272524),(1814,8523413693780991524998),(1815,8855274904080005603375),(1816,125908511481958),(1817,96718234826095207838384153),(1818,936862535705018507),(1819,1044962121573064870),(1820,11142189231282564939793),(1821,1121530462130905240),(1823,127008760782983),(1824,972895729025728659),(1825,2810212435535938036317691276519264170937819162),(1826,117657945956491),(1827,1089999768187879590),(1828,1121528813870399654),(1829,68917073748281311054004381),(1830,981834200615673881),(1831,720663361621237907),(1832,1040445877024710791),(1833,68917073730262514229903520),(1834,1049465171377447046),(1835,1884224),(1836,126457662259255),(1837,15436726350),(1838,15436873824),(1840,87421443252359),(1841,126458199785502),(1842,1884374),(1843,12987070831177165439005),(1844,160949132097932079029763121166),(1845,15436333086),(1846,16913318012),(1847,12322934001327489499150),(1848,927828388952268815),(1849,788217906391621767),(1850,8412526042313250930856),(1851,6936818043812565958802),(1852,12765628834750780792858),(1853,309519165923762277076787503121),(1854,98967590600768),(1855,702645114417717281),(1856,6457076578413041164321),(1857,9298244509318241452204),(1858,815247750492995727),(1859,8523413693231168536710),(1860,1094503917571063974),(1861,1094503917638443174),(1862,1053944579802652841),(1863,9187568546825404866761),(1864,127008760971335),(1865,995415378779332754),(1866,1080977169931051089),(1867,1135026963334570077),(1868,1013397337601654926),(1869,7140032177226632345236223594078240),(1870,8892375604000980631728),(1871,74055635715979087561023695),(1872,12322906976431257542726),(1873,12322906976431257542670),(1874,968361891486474387),(1875,788217355763310608),(1876,968370137823658119),(1877,9187577554024525258919),(1878,76170628652458287555674268),(1879,6936818043812565958807),(1880,842269348727054478),(1881,1135028616763613340),(1882,9298172442926029996188),(1883,8633787863964255625246),(1884,623994626140594960057253593254),(1885,7969961829221736317074),(1886,127558852501670),(1887,1026944424327389329),(1888,5866771765253798281270),(1889,8458787380978076171463203540656154),(1890,12987016787981905813536),(1891,8633913992795529773222),(1892,65289410570967669760229521),(1893,9298244509318174744777),(1894,9187505493132220924064),(1895,1121528814205984944),(1896,8597223194671640666322),(1897,132506788806686),(1898,10604142622),(1899,16241639454),(1900,9039918025895102906524),(1901,8892357587952868196564),(1902,9335174027362191507637),(1903,133056343293982),(1904,4908912642396202648349303235002568),(1905,13355929156955920621615),(1906,9298140884736309698590),(1907,1094503917571219657),(1908,1121523315976298665),(1909,65894353330339971014918343),(1910,2842927),(1911,9187528014429429596364),(1912,160949132097932087276167487502),(1913,1013423729169260689),(1914,118761685573767),(1915,1117024664621293736),(1916,11806208974138932199447),(1917,70428415436174596618125454),(1918,1080981022584717456),(1919,41875732786451682386022610691887317136),(1920,9298212923638247186507),(1921,8597218685024632193230),(1922,8892344068353730928655),(1923,15771877406),(1924,128104850071694),(1925,64986219880867479893917830),(1926,9298280541963685331113),(1927,8412728725739174199456),(1928,65288783476248604570755208),(1929,927828388281180175),(1930,12987016787981637378080),(1931,716156463526002742),(1932,37783211921949165929889821),(1933,16242286819),(1934,752189109372567687),(1935,15637995687),(1936,1121530463808970936),(1937,9298086833846011830353),(1938,8744810635517526139046),(1939,37782916841612276182507549),(1940,16175112368),(1941,963817603619627039),(1942,309519165923789313519502458912),(1943,702614872478982169),(1944,792729752087707787),(1945,37783101309046414865981457),(1946,720663362090942603),(1947,1121523863249158325),(1948,8265069165717538734161),(1949,932341339932188702),(1950,936862533691826311),(1951,564555066033151200969620537478),(1952,16309338339),(1953,1099011915177935026),(1954,12765628834200420999194),(1955,13355924648408021327914),(1956,9298244509318241714317),(1957,1134960438653182016),(1958,131951059410991),(1959,8412728729038313152669),(1960,124806650757288),(1961,1026919682631073959),(1962,8929151952371149840465),(1963,9150566931049000927325),(1964,12550225974),(1965,842241857379213366),(1966,123615100178952994481725446),(1967,1012654900665982928595003260938),(1968,104576031414278396255363103),(1969,41376602678799061265625369024492331040),(1970,16242204859),(1971,136903225057464),(1972,133601266843678),(1973,86869069873182),(1974,1053941280395296874),(1975,1026919682631098536),(1976,927840490828922958),(1977,981870484633411611),(1978,86446239585456102966550542),(1979,9187564043226314031272),(1980,8265123242997524987979),(1981,264946977058585753522872246294),(1982,8929151952371149299727),(1983,1982694),(1984,1053944571010342955),(1985,711654509138894875),(1986,6862891406993494630427),(1987,100953939941839588544659470),(1988,1008885483583037465),(1989,1035926881885814886),(1990,264946673646399610962649014289),(1991,1085495067438088337),(1992,1094495120404390089),(1993,10551803352778528759833),(1994,11806425149670160719904),(1995,11806208974138932191257),(1996,225328965611808598279024017439),(1997,41875225666782005104206695762565955729),(1998,19647110815760756311769105),(1999,16711983320),(2000,2398328957001978265617),(2001,96723363782084074471358512),(2002,7651278902),(2003,8302030247994227081244),(2004,1085463728873529489),(2005,1013424278857834649),(2006,435805674616520401644369838214),(2007,6936696433977169379421),(2008,86441553675605619815735313),(2009,123315045737123898500644930),(2010,111234162421339913628229664),(2011,75264524628598619060306077),(2012,7896048723000072126550),(2013,8412728726838752960665),(2014,2069018727022511956627962493747206),(2015,8560329705971848167591),(2016,1040450275608486038),(2017,1121530462734844057),(2018,623997044324487282614945054891),(2019,11806713413031996907576),(2020,1866207010990629628061817726304287),(2021,1013428677307007121),(2022,11142189240628413808657),(2023,8412728726285708402833),(2024,34156102417216046910119953),(2025,792357796324418850233786949664),(2026,7708172341677700124820318760296474),(2027,87421241901083),(2028,13577312602188029632529),(2029,9298276025712023183453),(2030,127558852329543),(2031,136353804320784),(2032,96768164479022),(2033,1121524407836917814),(2034,1121523314097201318),(2035,871575681714698272472981307409),(2036,842269349196734606),(2037,127558851551271),(2038,10551893420373096783894),(2039,1139547609419391129),(2040,1072075721095066102517565890574),(2041,1116971876787626000),(2042,927820692370874383),(2043,279807093454708262015361998880),(2044,34156139369260889183739936),(2045,9298140877039728304144),(2046,9298239962829606625341),(2047,8855419025868774957083),(2048,279803768724178326555694850080),(2049,15436218384),(2050,16644177936),(2051,16644784218),(2052,16913465468),(2053,16644276252),(2054,309517351944682983435171766286),(2055,10469695516),(2056,70424098393610353373347857),(2057,8043708243427744768027),(2058,29319808824921777947009053),(2059,126456319918135),(2060,76167713706561583562072155),(2061,80273610948695),(2062,20771215915288153484462613428554760226),(2063,981886983952621703),(2064,837719562094108699),(2065,66498483964537087903039633),(2066,1139547609419653304),(2067,195614173281016867888986054670),(2068,118477903405421912725274630),(2069,37783396411922195417628704),(2070,702640713217089569),(2071,131955757547575),(2072,16107880560),(2073,8154420235271450837128),(2074,75264044819568778020069511),(2075,8855491110951476633678),(2076,1117005962520567865),(2077,810742502202245148),(2078,1135043456008691771),(2079,9298212975316300472413),(2080,12359732910583863271455),(2081,86871888371745),(2082,9335174030110903369933),(2083,1562817797959811164),(2084,1089996466230231208),(2085,1884275),(2086,8634004026296579121167),(2087,8634085101539662078048),(2088,6936818042713054355595),(2090,747786513489713412628992614414),(2091,8855491099955487432747),(2092,708177872841491411418101317646),(2093,7600896314764337471503),(2094,8855364976073895190575),(2095,10551974491763392094230),(2096,136351924568119),(2097,16644522042),(2098,15200680128819680215100),(2099,1080947480969617441),(2100,83569393541151),(2101,711652310518341665),(2102,16644964464),(2103,15436283928),(2104,981883686357368922),(2105,711654513232846881),(2106,871584748658467005220858331168),(2107,7140032177226189380179673486155808),(2108,711652310518079505),(2109,711652313672720417),(2110,8043708236831480209423),(2111,9298240005716868702286),(2112,76170370100764090078830625),(2113,8855139800492855271457),(2114,940910601039015841510602686524),(2115,16308322368),(2116,264946977058585738679398121486),(2117,9298140900131283918875),(2118,5801308950768048777592174132060182),(2119,9298167940976811344081),(2120,708167595791243854139286085654),(2121,9150593986187239162008),(2122,8929151952371149709393),(2123,5801308950768048777645503533146144),(2124,279803768576604378913216659487),(2125,9298212957725321977899),(2126,69823878775441777262977166),(2127,76171219020334484220641449),(2128,8043618171433854951451),(2129,111225787599529899735777297),(2130,86446239585456102966550550),(2132,986376289995858059),(2133,32342160285472444838887450),(2135,594281947880267333963476230187),(2136,67705712670180088998838368),(2138,8043618171438351753274),(2139,279806791223248854756226211866),(2140,9297870667662847082529),(2141,8855148809893817745441),(2142,4868357726708106529163214493966366),(2144,8486484144393913065499),(2145,8264843959342521901081),(2146,76170370064718250629636177),(2147,584378731421040985658298343599),(2148,571997215223571449766892273814),(2149,76171219006822039359824091),(2150,279806791223248854758038175773),(2151,981871590654828571),(2152,104576031414278396255363101),(2153,708171221535739103332985470998),(2154,54710350418651130589495435),(2155,86871619936289),(2156,684626314707599393),(2157,837753100084658209),(2158,842260551761551505),(2159,72541415948638605697663088),(2160,100949475383920686996774982),(2161,842258351797813276),(2162,927828391167115297),(2163,1035914782559707169),(2164,5829828728713110102049),(2165,62871558931738411075223692),(2166,9150427321111833264248),(2167,62870636581023926715531404),(2168,37783396411922195417620512),(2169,8892357580805170086086),(2170,684626314707607585),(2171,47153494035810483368894497),(2173,75264044999738604926918859),(2174,47153494035810481221148689),(2175,7637740263871517638790),(2176,5050921702712394336472547949453512),(2177,65289853522512868277403784),(2178,623997044361407779714067169424),(2179,1049465170840576134),(2180,8966158070098450620623),(2181,68917073739274662092333259),(2182,6826020473684093976710),(2183,70730683838633239379574991),(2184,309519165923708233881460408337),(2185,5111761502068839273129533849911328),(2186,4746623651378161618327486150950938),(2187,1117024660660690993),(2188,968370137823649937),(2189,8929219543202287313046),(2190,702640711069343769),(2191,309519165923766788923356315665),(2192,7707939643711617683618049972248634),(2193,44131105699797613446176793),(2194,616564265231213465769741877280),(2195,75264524642109967430238414),(2196,9298280541963685273767),(2197,76171514199766513923932329),(2198,76171514199766513923932334),(2199,1013430876934234265),(2200,75264524642109967363121304),(2201,1094498969097773234),(2202,8412728726288392781981),(2203,616566683415326501548989210824),(2204,8486344543253510054022),(2205,70730204160229230425260170),(2206,972895731106586825),(2207,6862837375893064073265),(2208,73148092476746912555384946),(2209,279805883901577738494843027481),(2210,279805883901577738493769228305),(2211,309519165923766788923356061713),(2212,1661864000654606384),(2213,1013412731167056011),(2214,5111761487557965824537955056091168),(2215,9150666017938524872753),(2217,623968930305139101836910133274),(2218,6862891440529069260833),(2219,136349642915897),(2220,5111781310923889451167427206701082),(2221,856730678146176996341057290266),(2222,9187573042178493653193),(2223,73450397961819045542051974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522499,get4 s2522499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc88e822b10f9 0x2c848028d710636 0x55c04880fb1966 0x824756878b09d2) (w 0x1dc2fa8c01040e 0x1c7438c87111d66 0x1de0fd81fd180e 0x23e22b82bb0fc1)) (q (w 0x26b44fb896b0622 0x12c45fd8f2913a6 0xb362c98a5e81f7 0xb9e4258b2f22b6) (w 0x152c35b86231821 0x13a41f4c449087e 0x1e2c048840101f6 0x171c79a85cb0bea))) (q (q (w 0x7f46038077047a 0x1de38e871903f6 0x2f6a07dcf1f1bfd 0x1adc2ec86291932) (w 0x1c44759854b0a4a 0x2a44dc41fb8c22 0x2cfc5b9813311c2 0x83c2d18b211ae2)) (q (w 0x54c35d871d0802 0x152435c86d704e6 0x3acc216861d2266 0x17b438c8611186e) (w 0xc4401c87111c16 0x176464c869b20c6 0x382c216861d2266 0x3ec0fd8eb30072)))) (q (q (q (w 0x17b43888611186e 0x4ce38c871d00ee 0x32645ed8d351c31 0x153c28485250bb2) (w 0x7f630887111d66 0x3340718f250d35 0x7f401c8133153a 0x3ec38e807703f6)) (q (w 0x1c643888611186e 0x2a5446541338bda 0x29443a487b91eea 0x3b4a0fdc2870f36) (w 0x39c41d482bb209a 0x426c7cc41fb83f6 0x7ec47089b913be 0x40d406641fb87c2))) (q (q (w 0x2a741978335049a 0xc441c481fb0802 0x13c4359869b0e16 0x18f42ec8c891932) (w 0x3ec0998cb31902 0x1c642d18611186e 0x1c4475980770e3a 0x4022099c5ed041e)) (q (w 0x2c846b88b3f16e6 0x382c0a986b90d76 0x10b428486210a9e 0x2a746ff8ef504b6) (w 0x1c4475987190b46 0x45620fdc71d041e 0x7ec2008ad71ee6 0x1dc38c87110b46))))) (q (q (q (q (w 0xa6c3c041fb8266 0x36bc168860b0fce 0x1cb428a84fb1af2 0x95c8ad81fd87da) (w 0x1ee41d983b5020e 0x2bac597884b05ce 0x3dcc7ba8777146e 0x418c3508b3f15ae)) (q (w 0x95e38887190e3a 0xea601a80310aa1 0x11b604882571641 0x168c29c906303f6) (w 0x4cc10780770e3a 0x275c41389b083f7 0x36c43dc82bb146e 0xe3c32046d787de))) (q (q (w 0xc74125889920ae 0x3dcc5b386d71776 0x3ec54e8401217a 0x3ee59f820f224a) (w 0x1fdc60d8a471df1 0x277c301915b08ae 0x23844ad8a191372 0x3ee1078b3f01f6)) (q (w 0x263c3b5c65f1e4d 0x22ac4bf898712f6 0x39e445c479b9312 0xed41e588ad1162) (w 0x42943bb8aeb165e 0x1dac46d47e19ee6 0x234446688d91142 0x1c4407d879a960f)))) (q (q (q (w 0x7f207dc71d0e32 0xb9c1d98255020e 0x212c5758b3f076a 0x2df63bb8a370f72) (w 0x2e5e5838f731eea 0x180c8ad87f120b1 0x2443cd8b9717b7 0x1c44350853901f6)) (q (w 0x3ee38e820f0e32 0x92c5368617110d 0x30d430bc8630fee 0x22a44b881971fa2) (w 0x24fc4b2896112de 0x4cc0fd80fb1192 0x1c7403b87190b46 0x35e415b8e4281f7))) (q (q (w 0x28dc57587b9076a 0x32f47f941338eee 0x66c200806b2072 0x1c642d181331eea) (w 0x2b5c7b9871d039a 0x1ae1078711167e 0x7ee15b86930bb1 0x35c475d86410a4a)) (q (w 0x2b5c7b9806b0496 0x1c741078711167e 0x1c445909009001e 0x212c3dc8be680d7) (w 0x2b5c7ba8777146e 0x2c845ed8711167e 0x1c742d1806b0122 0x17b438c8711041e)))))) (q (q (q (q (q (w 0x1544886870a80d7 0x3204644842d0d66 0x10b630887190e22 0x3acc216806b20c5) (w 0x1c7403b85ed0e22 0x1ae07d800f0012 0xfb481c809d1fe5 0x153c27882e70f76)) (q (w 0x3dcc09990a50272 0xb9c3dd442d967e 0x3aec1f684f10d27 0x95c216824b1ae2) (w 0x83c3888539167e 0x1c645838f730e3a 0xb9c2c98ba084af 0x2124166442d965e))) (q (q (w 0xed43d887ab0fea 0x168c12b8b20859b 0x168c29c846d001e 0x95e3889009041e) (w 0x13c478f8bad0599 0x100409c854f0aa2 0x3dcc099819b214a 0xb32099cb3f160e)) (q (w 0x3aec278852503f6 0x2e5c89281330496 0x1a842d18539167e 0x3c38e820f0e22) (w 0x1c645838f7304ae 0x14e43cd8b970122 0x1c6438886a10b46 0x92c44f4133841e)))) (q (q (q (w 0x3f4460d887b027e 0x277c4608a1f08ae 0x23844ad8a191372 0x1c6438885a30266) (w 0x65c30b4133841e 0x22a44b88fd11832 0x25944b0896f12ee 0x1ac09988c9127e)) (q (w 0x1c7438c871101f6 0x2cfc5f3406b80ee 0x28dc3dc87771096 0x26e47bd89de81f7) (w 0x26c2099c8e11432 0xaec3ef81fb893e 0x2fdc84887e10ef6 0x1c7438c87111e0a))) (q (q (w 0x44ca12bc4e30962 0x382c0668a9d0c42 0x632166c71d0e32 0xc441c48df3089e) (w 0x2c8459f8d7907da 0x1f8451b82b70f72 0xb340078ebb214a 0x1c642d182570802)) (q (w 0x30042068be90a66 0x138c2a781391912 0x10447598cb315ae 0x1c4475685250a96) (w 0x95e03b806b0bea 0xb3610f821510b1 0x1dc56b82571642 0x3acc65985f509c6))))) (q (q (q (q (w 0x95e388806b1d5a 0x2304301884710f5 0x138c12b8b311372 0x10442fa84b10d12) (w 0x1ac75685250a96 0x1e6a12bc0770e22 0x2c1c7b990a516fa 0x1dac44741338266)) (q (w 0x84485d88971116 0x8543cd444f960e 0x1c4409c81332016 0x2c1c29c85a30d42) (w 0x45489941338e32 0x1c74383861d1526 0x456292854f0a96 0x277c301883322b5))) (q (q (w 0x95c0998a191372 0x12c403b87190b46 0x152c208854f0bea 0x3acc2928c89022a) (w 0x1c440358ead1db2 0x22a40cb91148267 0x104409988c912ca 0x3ab425885250a96)) (q (w 0x1c442d1806b0bea 0x1ae03b871d0e32 0x36d431d8ecb1469 0x1c442f68611186e) (w 0x280a099c06b0e32 0x95e4a78f9f0dbe 0x171c09985f517f6 0x4444465413380d6)))) (q (q (q (w 0x233446c88db10b6 0x26b47bd89f688db 0xcac636461793a6 0x26cc433897b2072) (w 0x1b7c50b47e1a06e 0x306c88984571067 0x1f863f090071642 0x3d343bd8799050d)) (q (w 0x211e200819b2122 0x1c1c36583a51d1a 0x1c6420f84430e1e 0x2a744234a938e3a) (w 0x34a40048ef50062 0x152c28486b702be 0x185c6da87e11526 0x1c7438885a30272))) (q (q (w 0x1ac124846d048e 0x1c6403b8133041e 0x253c09f8892908f 0x444c5ca83ec9527) (w 0x107c51a4b31878e 0x168c3f08a931b6a 0x1c1c2218db48fc3 0x154435987e11f3e)) (q (w 0x92423688470a9e 0x1c64388820f048e 0x4cc38e807700d6 0x1f860d4859288db) (w 0x17d41f482571b69 0x21ea12bc06b08da 0xfa6107824919ba 0x3afc24e809d10f5))))))) (q (q (q (q (q (q (w 0x1f7c1f485f50962 0x115c0d485950fe6 0x28644dc89df143e 0x4cc12b8a0711c2) (w 0x171c38c87110b46 0x405a099c07700d6 0x95e4b58db51d96 0xcac09f838f1af9)) (q (w 0x9244ae888710c6 0x41821f4c20f048e 0x25c41f485f522ba 0x24fc4b08db504ae) (w 0x1c44099896b1192 0x1ac03b871d0e32 0x29043f887e080d7 0x4ce3ed8bc680ef))) (q (q (w 0xcbc41d83571ee1 0x13cc200855d0ab2 0x1a6c5b9831104d6 0x11d4244848f0712) (w 0x149435985d30e16 0x4494631863d1e06 0x222c1e38dab136e 0x26ac4c889a712f6)) (q (w 0x1c4435085a31352 0x2c8a12bc68900d6 0x35e43e08acd1d36 0xc443d987ba84d7) (w 0xf1c6b8826b07da 0xf1c6d5426b9642 0x261c50b889708db 0x1c4413547b393ce)))) (q (q (q (w 0x291c6bc8e5684d7 0x1f6e22b85910fee 0x261c43984bb1b29 0x211e3ed87f193ce) (w 0x27564a486e913a9 0x123c34d8311108e 0x322427885250ba6 0x9ac423cc810c76)) (q (w 0x1c642d18611186e 0x175411c82570476 0x9ae107871100d6 0x9ac5cac4e7211d) (w 0x1c4403585d50476 0x81c2788cec84d7 0xfb40ab8d170f72 0x8dc1e3903904ae))) (q (q (w 0x26a44d3886712f6 0x95e035826b0b46 0xea40d98b2d06c1 0x345c10582070a12) (w 0x3f1c34d4b2d82ae 0x1d343fb865d148e 0x12823a6c3c70b22 0x24365948ae5121a)) (q (w 0x1ee44248ce71529 0x28cc4864ba1878e 0x35c43a68ba109e2 0x1ecc590900708ae) (w 0x168c12b8b2d965a 0x1c4438c826b0baa 0x34fc54e425780d6 0xcec74290d50416))))) (q (q (q (q (w 0x55c2e84bad84f6 0x123c34d8bad074a 0x149435985d30e16 0x18f431d8f030a12) (w 0x175438e82571902 0x184461b826b00d6 0x254a12bc7190e22 0x2cb457f45d19066)) (q (w 0xaec71148338e32 0x26c44bd8945165b 0x1d3622b874c975b 0x2eb4478880b11fa) (w 0x1a6c7d483110802 0x1c2c24782cf0712 0x149435985d31a9e 0x320478184f10a12))) (q (q (w 0x30dc12b8bff1066 0x1c7438c85a30c22 0x37c4388806b0baa 0x56c8af425784d6) (w 0x139c2928bff0a9e 0x37c412b84890ba6 0x1c4403585d504d6 0x2b9468f8ea084af)) (q (w 0x178a135c4571652 0x1ff44f7898f046e 0x168c43d8f2304d6 0x277c4dc8a1913de) (w 0x37c45eb891c9067 0x20cc11d8bad97fe 0x1ac2ea871904ae 0x320472c42578e22)))) (q (q (q (w 0x20ce308894515fe 0x43c43fb8c0510f1 0x2c8456b81a91962 0x2e825edc4571646) (w 0x6a41c88cbd146e 0x254c4c38a1710e6 0x211c8038bdb11b2 0x184461b85a31066)) (q (w 0x21fa1c8c789172a 0x234c46588df08da 0x1ac12b839088db 0x29ca1c8c7190e22) (w 0x3e2446948478576 0x37d2539d07b1122 0x21ec22b809d2082 0x238450c89b913be))) (q (q (w 0x1c442d1839113de 0xe4612b806b0e32 0x22744ac813f1ef5 0x2c8c1e3892f200e) (w 0x11b63d9846d1642 0x1ece4a986e91411 0xc443d987db13a9 0x14942e9848f0d36)) (q (w 0x11b46408f0309e2 0xe442ea85a3048a 0x30dc03582571066 0x1f6e38c87110c22) (w 0x74c03482b501dd 0xdbc1b68f9b203e 0x174c3858491074a 0x3c0c28485250d66)))))) (q (q (q (q (q (w 0x168c2368c810c7a 0x20cc1c885d50e3a 0x184461b806b04ae 0xad63ed87190e22) (w 0x43c45d0837f12b1 0x39e45918ae51642 0x401c2e881a91ef6 0x41c2236c71915ae)) (q (w 0xe8473e8f6d0e9a 0x1acc6a7870b0712 0x18f478184f10a4a 0x20cc15a846d1902) (w 0x1c642d18611186e 0x1ac388839104ae 0x26a41a989a6856b 0x3dec1a989e688db))) (q (q (w 0x45456b846d200e 0x14c42a78c890272 0x122427085d30a4a 0x1c642d182b50962) (w 0x1ac388839104ae 0x11b687289a8856b 0x1d3659182231641 0x1f6e4f38223130d)) (q (w 0x3b4a419c22312fd 0x1f844bf474d8e9a 0x1e5c5288b2f1742 0x100476980a9050e) (w 0xe2434d8311066a 0x1acc2e9870b091e 0x320478184f10a4a 0x168c3088c370e9a)))) (q (q (q (w 0x11b438883910e32 0x24be0358257056a 0x273a504c1a92155 0x2b5c3ed8a091066) (w 0x152c6448411022a 0x13842e985250a62 0x11b449784b10912 0x1c6438885a3056a)) (q (w 0x4561c8825700d6 0x12c42e983351145 0x209c2f185250802 0x4e453687fd0a9e) (w 0x32c460d87f715ca 0x277c4c784570446 0x27bc4708a191372 0x168c12b8391022a))) (q (q (w 0x456388806b0e32 0xe3c43391191115 0x291c56683ed137e 0x116c42988510802) (w 0x25ec4a283c7210a 0x26444d889b3134e 0x36a212bc9a91356 0x26044f4886d1e72)) (q (w 0xe461358ca6856b 0x1fc2270c2b51d2a 0x261c50988730656 0x3a546d444e189c2) (w 0x275c43589d912fe 0x1ff2270c4e1139e 0x202c25c8ec504d6 0x37c447e87fb1202))))) (q (q (q (q (w 0x95c270823b17fe 0x25ec11b886684af 0x3ce488f44e19352 0x27a44f3886d078e) (w 0x2ef443a47f19302 0x28b2497c3c7046e 0x23c45e381b30f16 0x20ac424892f1312)) (q (w 0x8dc4bf492f841e 0x9ac4974b9590d6 0x21ca497c20f1be2 0x2e544978987046e) (w 0x24be27087f11d2a 0xf1c5cac26b20c9 0x23c4480880b0972 0x2ffc47a88fd0ff6))) (q (q (w 0x95c1078df1125e 0x175438c85a317ae 0x95e0358711022a 0xd641bf80ff1521) (w 0x29041d9829b0646 0x29b43a58d7907da 0xf1c8428853148e 0x26cc4d3897b0352)) (q (w 0x2ef2497c8cd1356 0x234c1e38cb115c6 0x27a44e789e71ef2 0x35d44c44bdb9302) (w 0x1fdc1bf8be7948e 0x236c4aa8f7b1962 0x2fc622b83910972 0x3b1432f833f200d)))) (q (q (q (w 0x2fc65f889d90972 0x1ffc09c8d0105cd 0xf1c25c8ec51a6e 0x275c4c38a130352) (w 0x1a844978bf111b2 0xb9e38c8bdb0e22 0x88c46d84b91729 0x186422e4b95878e)) (q (w 0xb4414e84330792 0x13dc32686fd177a 0x2ebc3fe8849178e 0x1fcc5728a0916be) (w 0x23bc65884b90cbe 0x115c5ca88cb1312 0x1bf641988d08c33 0x18643edc7db11b1))) (q (q (w 0x2f6c173846d0dfa 0x45438c85a304ae 0x2eb4470425780d6 0x83c11b822310f6) (w 0x287c4c784b90722 0x27bc50c89b913be 0x175438c85a304ae 0x45608a871100d6)) (q (w 0x1004048905d14dd 0x2ffc3c58f351d2a 0x26c44d988f50366 0x437c74a42579352) (w 0x8cc44c42e78972 0x2ffc103887502ae 0x186610787fb0366 0x8ec5ff8df111d9)))))))) (q (q (q (q (q (q (q (w 0x12ec11b83909067 0x1c745eb883291df 0x25b464089749067 0x24fc4b586e90dbe) (w 0x88c1c884b114df 0x23bc43188331192 0x25942ea85a312ba 0x259c38c896f12c2)) (q (w 0x1c74388811500d6 0x2ef41f3895c9067 0x9ac4158849178e 0x20cc4b884b90722) (w 0x25944b0896f12ee 0x168c035811512ce 0x1ae38e87190e22 0x456572884b1fa9))) (q (q (w 0x19046ba87b90f76 0x222c6da839d2026 0x15b42b483c7136e 0x26b44d3897b0ad6) (w 0x168c4d489b11372 0x12744848e7884d7 0xe4622b8b2915ca 0x1ee40cf8ae51cf1)) (q (w 0x19066bc900b07cf 0x36d41888b212012 0x15ac2b4861111c6 0x1ac38885a30bd2) (w 0x12dc11d886c9067 0x1c2098ea1121a 0x145427d87e50fce 0x164439681ad0356)))) (q (q (q (w 0x2ca4572884b1cf2 0xc446bc87b90f76 0x11d424483c711c6 0x27844cb88ff1302) (w 0x20cc2ea85d313de 0x1a842d1853908ae 0x1c64035826b0a56 0x15ac80340078e22)) (q (w 0x1e0358007139e 0x1c644f3856b0ba1 0x2192003c06b000e 0xbac65e8401066a) (w 0xc446bc88ab1196 0x363c4c741ab9f06 0x29b43a581ab1182 0x3e0c73c87f7148e))) (q (q (w 0xcd443541ab8622 0x3ec36b8cbd0802 0x277c4bf8f73078e 0x21ca0d6c31111a2) (w 0x1b5c65e8401066a 0x28644c383c701f6 0x6b47c181ab11b2 0x18444718db50622)) (q (w 0x3ee2d185e90ad2 0x1fdc1888a471af1 0x234c2448cb111c6 0x273c4f389811ef2) (w 0x1c07d85d313de 0x1ac135852b0b46 0x2012003c7110e32 0x81c3c5815b02ba))))) (q (q (q (q (w 0x2cc207dc18f033e 0x3ec73c87f7148e 0x445a0d5c6411772 0xc440d580f1016e) (w 0x17643cd84910c82 0x2b746ba41ab8b46 0xe741e3872f035b 0x2ce44c188930cbe)) (q (w 0x6ac2e58db513f6 0x15ac2f4852b0b46 0x6ae2f585690ada 0xfb4175c7ef1cf1) (w 0x36d459f839d0c06 0x281c4c78a25113e 0x15b42b585a30356 0x6b46cb41ab8ad2))) (q (q (w 0x36d432f839d1162 0x27644bf89dd111e 0x6ac209c9d313be 0x15a42b6856b0b46) (w 0x1b7c09189028357 0x1eac3b7842d0766 0x1b0c36087b90f76 0x22e45b98d75033e)) (q (w 0x225c6da83c7073a 0x28644eb8987142e 0x15b42b481ab13ee 0x1a842d185390ad6) (w 0x1c64035871d0e22 0x291c6fb8d748247 0x27a41e38bbd10a6 0x48c4f789e71302)))) (q (q (q (w 0x1c64035826b0b46 0x1902091c0070e22 0x2a1404882b7229e 0x1e6c7c183c7172e) (w 0x2a4c30b41ab88ae 0x168c0d58db511aa 0x2cfc1ce8fc88357 0x289444f88e11b6a)) (q (w 0x115c0d58a07131e 0x6ae2d184130b46 0x22e45be8f9312a5 0x261c44b8db51ee6) (w 0x6ac4fb88d91432 0x14e42b5856d0ad2 0x1c6438886a10b46 0x2f6c4f741ab80d6))) (q (q (w 0x1c09181ab073b 0x1c6438885a304d6 0x89c456400780d6 0x15b42b48db51116) (w 0x48e4d489ad12f6 0x2b9480390d12015 0x22e20d5d0091742 0x6ac44b826b844e)) (q (w 0x18446da8b211ae2 0x17a42b5856d0ad2 0x1ac38c87110b46 0x2c8c6408e5c8357) (w 0x6ac2e989e30912 0x48c29587190e22 0x41b20d5c06b000e 0x104e5728849177a)))))) (q (q (q (q (q (w 0x24432f831d1035 0x3ec10488bb0802 0x39e207dc18f033e 0x83c22b80fb0826) (w 0x89c45840fb878e 0x253a07dc0fb111e 0x172c6da8b390dbe 0x15b429585a301f6)) (q (w 0x230207dc56b0ad2 0x281c44f8db5044e 0x3ee2b4856d01f6 0x104e3cd89831b69) (w 0x27dc44b8db504d5 0x15b42b4841301f6 0x63c5b2840081f7 0x2b9442a8e79176a))) (q (q (w 0xf1c32f8bbd1092 0x279c4c089e90fe2 0x6ac07d89ef139e 0x83c38c87110b46) (w 0x3ee03580070246 0x6ae22b8f831509 0x6ac46882151161 0x84446541ab967e)) (q (w 0x6aa108c8ab1112 0x85445c41ab8576 0x100410881ab11b2 0x238c6da8c47066a) (w 0x17a42b685690c22 0xaec20041ab8b46 0x6a44718a85066a 0x234c3c48489078e)))) (q (q (q (w 0x273c4f389811ef2 0x168c0d585d313de 0x21f2091c1230a56 0x113c58381ab8436) (w 0x86c449426ba172 0x104c1358db511aa 0x48c1ce856d0ad2 0x1c442d1800701f6)) (q (w 0x2a12003c06b0e32 0x3ee22b819f0796 0x8d4445857315fd 0x26e44d3897b09e6) (w 0x48e18887110aaa 0x35e45908c811cad 0x168c2f08807148e 0x174c244840b0aaa))) (q (q (w 0x25fa135c52b0bb6 0x1e5c1e38b2f1cf2 0x21ca1ceca8b0f5a 0x261c40582371cc2) (w 0x6c47408401073a 0x81c048818f0366 0xe7610781570416 0x104e83782351cad)) (q (w 0x225a216ce1d12fd 0x104a227c987046a 0x9ac1ce85871902 0x102c20185d50b46) (w 0x14ac2ed85d30912 0x28942b9889e84d7 0x1934337839b0732 0x21541f8915b075e))))) (q (q (q (q (w 0xf0c1e08a4715ca 0x178457088070ffa 0xe6e48d8a190aaa 0x39840ab8b751239) (w 0x8d443d889f17fe 0x115c1cd820f046e 0x9ac50c89df131e 0x1a2447183110246)) (q (w 0x11d42ea87190b46 0x14ac2ed85d30912 0x48e388800700d6 0x398410381b104ad) (w 0x8d45ff888b1c4e 0x2b342f0820f09c2 0x25ec1e3908510a2 0x179a12bc5db1372))) (q (q (w 0x9ae27989890972 0x27e428a86651269 0x314c397829b121e 0xf1c6d78d75177a) (w 0x2ef432f8842896f 0x164413584b71312 0x201c5238e7908ae 0x212c3fe885515ca)) (q (w 0x297a135c5e10ffe 0x2c8225bc97f078e 0x155413586ef21e2 0x2dc11d80f08a2b) (w 0xcac188840110e6 0x261c50984f3063a 0x1ffc42584b70a2a 0x2ee228ac5550bc2)))) (q (q (q (w 0x186474089891cc2 0x81c04881b1185a 0x83c0ab839d0416 0x177c1c887fc873b) (w 0x115c1ce90670972 0x3454428439d841e 0x276425b84b90bd3 0x55c5ba880a8bd7)) (q (w 0x21cc44b8bff1cc2 0xe744c38237046a 0x155428a820f0bd6 0x14561958cc0873b) (w 0x8ec44f887b12b6 0x291c1c8820f0472 0x12e42ef88070ffa 0x28644ef8a1f131e))) (q (q (w 0x168c0918257073a 0x17542aa87190d42 0x176c2e984910912 0x1c44003806b0a56) (w 0x25ec23684f28247 0x95e2ed89b9134e 0x25fc4c38f611195 0x1ff45238ae51af2)) (q (w 0x1d321cec5e1100e 0x1c641ce90d70ae6 0x155418882570bb6 0x88c1cd439d8e22) (w 0x277c4c788e108ae 0xc4412b839d1432 0x168c3448c3711c6 0x11d420585550e32))))))) (q (q (q (q (q (q (w 0x14ac2ed85d30912 0x48c388800700d6 0x26e4236892e84af 0x32c487888ca8737) (w 0x1ff4572845704d6 0x4040fe426b8bc2 0x29043f083c7076a 0x236448589870352)) (q (w 0x1d2c572884b04d6 0x1ff43ff8a4714da 0x2ef20fec5e1100e 0x88c46d84b90bd2) (w 0x2b9c2ef426b878e 0x232c1cec4b91962 0x1f6c22b826b1312 0x7f62ed85eb03fa))) (q (q (w 0x287c47084570739 0xe6c0fe8a1913be 0x168c29c812304ae 0x155438c87110d42) (w 0x1e00385db00d6 0x824059815b05cd 0xe440c78e95040e 0x418a091cae51cf2)) (q (w 0x3b020fec71d0ad6 0x95e4ba85870dbe 0x37d420b8095035d 0x57470540958976) (w 0x218c11d8bff040e 0xa9c4b686b9012a 0x41412b8c810e02 0x2ca45728595031e)))) (q (q (q (w 0x17846f087fd09e2 0x14ac2aa85a30a72 0x7c422b895f11d6 0x7544b781fd12ce) (w 0x28c438c8711186e 0x23b204ac71d12d6 0x81c1018e610362 0x436c11b815710c6)) (q (w 0x44fa0d7c95d041e 0x48c25c85e70476 0x178404a87fd12e2 0x174c4b38403035e) (w 0x15542d181fd0baa 0x25bc4b2806b0a56 0x25dc4ae89610e32 0x25638e8711000e))) (q (q (w 0x29ba091c32f0801 0x1c64035896b1462 0x6be38e80070e22 0x22a48908ae31831) (w 0xc2a0fec97712de 0x2443fe83111032 0x30b476285e70802 0x259c11184b91fee)) (q (w 0x25c432f81fd1e9e 0x257404a88c9035e 0x25ac03585550b46 0x259422b871112ee) (w 0x1c4b0871912de 0xaec07d40078e3a 0x3e5c09f8a3a80d7 0x6be50785e2812b))))) (q (q (q (q (w 0x21b20fec6cb1945 0x80e87a88910462 0x95e50b8b9b19a1 0x35d2135c6fd139d) (w 0x228a173c3b3153e 0x2a4200439b8912 0x13dc2088dbe873b 0x21545af8ea10c92)) (q (w 0x12e4424884f1652 0x102e22b8bbd0cbe 0x105e32f90471cf1 0x39e22e9cf9f17dd) (w 0x236a2eacbbd15c6 0xea465545e79d6e 0x88c64a8cb08bd3 0x6ae10a81aa8bd7))) (q (q (w 0x2612301d04f13d1 0x197c5da4617878e 0x19063aa88108c33 0x19be4d384b913b1) (w 0x32c2360c457185d 0x17d2361c22318a2 0x29fa36bc4df0496 0x113c4f346fd8842)) (q (w 0x17448668b22889f 0x2a123a6d06d2016 0x1be23aac19f078a 0x85446946f99062) (w 0x1fbe82189811166 0x2d5453e82231489 0x206619a86328fe3 0x20c609581530309)))) (q (q (q (w 0x10021cbc3970e7d 0x43644c042cb8596 0xc441f548338406 0x228e53a8988909f) (w 0x215a477cd7107e1 0x89c11588812296 0x438c603911c9207 0x7c4481887d100a)) (q (w 0x21fc11388a09207 0x82c0598e7e9213 0x240e712890302ba 0x6ae10881ab1211) (w 0x252108c4bd228d 0x2b747ca4909832e 0x243613a909e9217 0x39e402c80990e79))) (q (q (w 0x2ca4572849d0b22 0x115c25d85e30ffa 0x15442788cee8e7b 0x24be2aa890f8a9e) (w 0x1b0249ac1b516dd 0x192a360c7f3175e 0x192e4dc89b1206e 0x18a24b5c28b1fc9)) (q (w 0x27ba4e9c429051a 0x6e447a46038c06 0x242c5de49dd837a 0x27de5668ec49217) (w 0x32224fcc2c704b9 0x40024fdc5250a56 0x17d2507c235071e 0x28ee26f8a258486)))))) (q (q (q (q (q (w 0x274522c32b1689 0x2284115885a94bf 0x27b411188de94df 0x252c11188c694eb) (w 0x2a160de81e494fb 0x29ba549ca391f29 0x446c2a742cd859a 0x32244fd8ee094df)) (q (w 0x1b9451049fb800e 0x35744ab4a218dbe 0x3d3c6a14add9442 0x19e46494ae39b6a) (w 0x2c1e7678f210c62 0x27ea398c7310e0d 0xc2c20049fb979a 0x2ce6048809f1663))) (q (q (w 0x5060a08143118d 0x134448c861121f5 0x8f445541438ad6 0x206e22b881a9233) (w 0x25b645b83cb12d9 0x17ba5bec0330521 0x29047c24b95979a 0xe6c2ec4b9783e6)) (q (w 0x2740fb4ba19db6 0x2ebe22f8af4975b 0x35842fd8dff1c51 0x108c4ff845f08ce) (w 0xc741848400976b 0x18c450d8d050622 0x12c42fd86570c56 0x18a4313821b071e)))) (q (q (q (w 0x262c76b889b095a 0x5740ac8031006e 0x28840048bb51c42 0x195e7bf883d0846) (w 0x3b5c43b813f1489 0x17ec70d8ddd0176 0x24411a838f1436 0x298c44d893708c2)) (q (w 0x15cc6b089eb213a 0x28844ff856b0aca 0x195c7bf883d0846 0x34141c4870a94c7) (w 0x386c03680730f22 0x286c2fd88e50c56 0x12c45108e9f1946 0x195c5a1846b122a))) (q (q (w 0x108c5318d210812 0x22f23c8cf7f107a 0x1e44107821503ce 0x195c5a1806700e2) (w 0x288463489ff1276 0x32dc2118d210a52 0x1e4641e8f7f14c6 0x226c10783112285)) (q (w 0x23740ab878b0616 0x286c48a84b10f22 0x348474f84091946 0x1b403985511442) (w 0x18ac2118e1b00e2 0x2d0c23585fb11ca 0x20f47bf865714c6 0x3dfc5318b4308d2))))) (q (q (q (q (w 0x195e4c58657107a 0x15cc287815f1891 0xe247e147918aca 0x4e40af84ef1f42) (w 0x3a7c2a884091946 0x21dc4c587911a42 0x2fc05889391dae 0x108c004800f1b92)) (q (w 0x3dfc32b8bc915ea 0x1e4641e8a2118d2 0xbe2531c3a91685 0x24e418f8cc519ae) (w 0x29b454d88dd0192 0x8cc53d88070f3a 0x226c2648a1b10ee 0x15cc6b089eb21e6))) (q (q (w 0x27fc2aa856b0aca 0x2bd425884231442 0x3dfc32b8bc90122 0x30ec2fd4a7b907a) (w 0x37243c88e2d09fa 0x32dc49683a914c6 0x108c32b8bc914f6 0x29c232bcf7f107a)) (q (w 0xc74551831d070a 0x17d44f543858152 0x6223c8c4b10972 0x8e465f804f021a) (w 0x2eb446e8d5302ae 0x20ac1bf8a6d1652 0xcac7ec8d05106e 0x195c4da88771eaa)))) (q (q (q (w 0x1d4450d820f1316 0x28847bf883d0ae6 0xfbc0ec81f2821b 0x20dc1bf8a4714da) (w 0x12e434885351a0a 0x276c38a8a228313 0x1cb20ecc5ab0b6a 0x64467c492d87a2)) (q (w 0x7cc0fb873f0326 0xbc20c8c37f0716 0xefc5a081938582 0x4124044819107da) (w 0x288c36686cf081e 0x212c345865d125a 0x1ffc5238a6d16be 0x76476288071002))) (q (q (w 0x62418883230652 0x3b5c45e89eb0972 0x43411f82450496 0x244c4cf89fd13fe) (w 0x83c4c58657136a 0x1aec3a88a1b18e2 0x1c3c31b862b0e16 0x3dfc510883d0ae6)) (q (w 0xe0c1bf8b7e8113 0x65447c8c43021b 0x6264b988bd1682 0x2d3c5238d751445) (w 0x13f424f840f0fc6 0x15442a78411083e 0x3dfc4ff8a8113b6 0x20f42b98657136a))))))))) (q (q (q (q (q (q (q (w 0x39da178c98b1442 0xf5c16083bd1c82 0x32f40c782f112e6 0x274510883d0ae6) (w 0x1582178c657136a 0x178c21884770a32 0x1ff424f849d14a6 0xbc43bd8a370fbe)) (q (w 0x21dc84a8ed7013a 0x91c122823913d6 0x1bac36f899f13fa 0x262c0b28657136a) (w 0x1c5c51142f1841e 0x306450a4a7b984e 0x288c391872113b6 0x29ec3dc8ae50e2e))) (q (q (w 0x262c32b89b50312 0xb0459c4a7b917a 0xfb424f83111682 0x1ff45238b2907e2) (w 0x12ec0ec85e3100e 0x154443b89eb0822 0x29ec46e823f0482 0x5ec82482f1117a)) (q (w 0x2241c483a102ee 0x262c32b89b513fe 0x15cc7bf8c71041e 0x1f8a044ca21107a) (w 0x12ec18d849f1fe2 0x21dc7be89eb0822 0x55c11f82410aa2 0x20f42b98657136a)))) (q (q (q (w 0x5ee107898b1442 0x19d476783111de1 0xdc41c485fb2092 0x286c65187511eee) (w 0x5ec76b80a9070a 0x27fc63880891272 0x15cc32b89b51efe 0x83c4c58a21107a)) (q (w 0x5ee67a849e8113 0xe342da8adb0321 0x1ff43a780408323 0x28dc1e7875d0fbe) (w 0xcac5d68aa70ef6 0x24d445e4041813a 0x35e41f7897307a2 0x19d621c805a85e3))) (q (q (w 0x17944df86670b62 0x3f645e3868f0bc6 0x1f045948b5f159a 0xcac17887b90f7e) (w 0x10444c5899f13fa 0x28842b981570aa2 0x195c4da84b9107a 0x16c42d48674926b)) (q (w 0x1a3c2f185e50cce 0x2d7c5668bc70d22 0x1ee43df87c11652 0x262c4cf89fd05e2) (w 0x15cc0ab85510822 0x26d425c883d1442 0x315c20042f18cae 0x24d443b82f1063a))))) (q (q (q (q (w 0xbc641e81571316 0x19d62f885252191 0x328c3a883710da5 0x27ac1788a1b126b) (w 0x27fc0ab8d170cea 0x288441e85731efe 0xc22178c7270112 0x46c17087e900d2)) (q (w 0x3b233ac1e703de 0x4440be87e9015e 0x7942c7880682fb 0x19d42d1859d0bc6) (w 0xcac43b808502fa 0x18ac78f8d050622 0x20f42b98a7b0e0e 0xe1420084b90112))) (q (q (w 0xe2432b89b51316 0x27fc51083a32092 0x20f42b989351436 0xbc476b8a211efe) (w 0x1b4c38587270da6 0x1c9c2a785511a6a 0x28847bf883d0ae6 0x61c1bb870a82fb)) (q (w 0x20f42b9817d0742 0x286a0bec0891442 0x288451583ed159e 0x163e32b89b51efe) (w 0xf1c45e905112e5 0x1a7a2cec3bf07a2 0x16a445e89db0102 0x2a1233ac5a30b6a)))) (q (q (q (w 0xf1c45e89730102 0x19d42c783bf07a2 0xe841d181732092 0x262c51089ff0712) (w 0x5640a987e90112 0x3aba040c83d02fa 0xb1c0de859d1b4e 0xf441e388bd12e6)) (q (w 0x369c1de4173877e 0x1022cec3d5058e 0x1f42c78877071a 0x27f40f481e50b46) (w 0x4e404481651226 0x286c1c2840102e6 0xbc476b8f7f0ea2 0x1fa40408657136a))) (q (q (w 0x262c0be815902a6 0x106510883d0ae6 0x170433ac07d03cd 0xdd43868637009e) (w 0x25cc1a989db0082 0x1fa409c89ff0b3a 0x12e40be815902a6 0x1d4450d83850802)) (q (w 0xbc476b898b1efe 0xd5c13b8657136a 0x2040448f11025e 0x106510883d0ae6) (w 0x6fc69b85a913b5 0xbc476b8041031e 0x5640a987e90272 0x1d4450d84b902fa)))))) (q (q (q (q (q (w 0x3dfc41e85730102 0x10632b89b51442 0x200433483231881 0x16d42c78ec50322) (w 0x12e4489899f13fa 0x1ffa0c8c657136a 0x10040b98ec5195a 0x3dfc3a88a1b070a)) (q (w 0x195c4da82f11dae 0x5640a987e90102 0x20f42b9898b02fa 0xcc4824458f9442) (w 0x79c0b880ed065a 0x2a9a2cec07d015e 0x167443b809d0656 0x168c2d489db037e))) (q (q (w 0x64445e80410b1e 0x286c1c2840102e6 0x5643f480810ea2 0x27fc0be813902a6) (w 0x15cc32b89b51efe 0x2244c58a21107a 0xc3a020c2f11dae 0x1fa41638f1f015e)) (q (w 0x2d4c0c484010a96 0x103c6da83850a4a 0x111c5f491051436 0x17d46008d671ad2) (w 0x3b5c02089eb0be2 0x3dfc4ff872705e2 0x20f42b98657136a 0x106044898b1442)))) (q (q (q (w 0x2bdc040c5bd1a81 0x5ce4ff85f10bea 0x3dfc0becac51a51 0x20f451080411446) (w 0x23740ab8a6e8323 0x20f42b987170312 0x173c51080891316 0x27fc0208a230322)) (q (w 0x1c4c2fd8f768323 0x103c33e8ecf065e 0x328c36786cd2092 0xbc67bf8a2113fe) (w 0x2cbc0f98d470b31 0x3a843f187dd14da 0x276c20881a908ae 0x1c5c38a8d2112e6))) (q (q (w 0x163e32b89b5107a 0xf8c38583a12091 0x15cc7bf8c7113fe 0x28521f1ca21107a) (w 0xf8c38986cd0b1e 0x12e44c587170312 0x3dfc63882f11436 0x104511817313d6)) (q (w 0x20f451085730112 0x6221f1c657136a 0x1c5c5a98cf703d6 0xbbc17482ed081e) (w 0x10041f182e30cfa 0x26d41788a1b070a 0x644044898b0cae 0x288c6388fef2092))))) (q (q (q (q (w 0x20f42b98f7f0082 0x288c0be89ff1442 0x288441e8f7f0082 0x46c03487e88083) (w 0x55c68b820b040e 0x10446e817d9aa6 0x288441e85731efe 0x1f0c1f540418112)) (q (w 0x1c2c38383890c56 0x5f47bf4191863a 0x224510883d0ae6 0x21dc6f488bc8113) (w 0x88c10f821513d6 0x262c02080891dae 0x16fc571404193fe 0x127a0bec9ff0113))) (q (q (w 0x3b6c3ef85271466 0x2eb450d877b1946 0x12c443b809d14be 0x5f42f885ef0492) (w 0x195c4da8f7f13fe 0x226c10d838f027e 0x20f4510856b0082 0x276c1e8890885c7)) (q (w 0x22f438b87231446 0x226c10d82e30312 0x407451141898082 0x294c65186cd0aba) (w 0x12c46b0840f0bc6 0x3b3c34e8f970916 0xc5c3dc87fd0c66 0x21dc51b86310622)))) (q (q (q (w 0x3e847f68a1b168a 0x27f44ff83850152 0x20f45108913133e 0x4fc32b89b51efe) (w 0x10444d821b071e 0x44c2171c18913d6 0x122c6b0840f1e36 0x206419a8ecf0d3a)) (q (w 0x20f451089ff0c62 0x3b5c17184010082 0x7b445e42ef9efe 0x5b41df812103ae) (w 0x201c52387691f2e 0x31742f2848d031e 0x27fc2aa8d611462 0xe3c09f883d1442))) (q (q (w 0x486020889b0436 0x1d0c01f812502d5 0x15743e887530e8a 0x294c05180a70ab2) (w 0x28dc3b38acd1536 0x4fc3dc87bd0f82 0xca425c821b071e 0x15642ae87d083af)) (q (w 0xd9407c8b8287c7 0x2a6c0b680a3014e 0x17944038a6d0ed2 0x25ca0b6c13f18ba) (w 0xd961e08a230e2e 0xf8c1f5c745079a 0xca40eb8f9702da 0x244c4cf89fd0646))))))) (q (q (q (q (q (q (w 0x10444d821b071e 0x26d40c489eb0972 0x16da2c7c4750cae 0x3d743a187270346) (w 0x15642ae83e317d6 0x7cc7628a530aaa 0x1f043158a37159a 0x341405180a70f72)) (q (w 0x11d42c78b4507e2 0x267c4fe89ff0812 0xe3c09f8a211226 0x12e4020889b0436) (w 0x195c4da818913d6 0x1f2c14a8d768b1f 0x15642ae8295874a 0x3b14529837108fe))) (q (q (w 0x2b3438787070d1e 0x1efc3e0862b16be 0x12e410d83f11a0a 0xf8c1f58f968b3b) (w 0x1674194891303ae 0x20f44ff858f1ac2 0x226c1c7818913d6 0x1b7c32b89b50082)) (q (w 0x27f44cf86e91442 0x3ecc3338d8a83af 0x11e462f43cd879a 0x20045948b5f1a22) (w 0x34421f5c4b90ffa 0x3b1423b847f190a 0x1f5c40b862f07d6 0xf341b243eb8972)))) (q (q (q (w 0xfac3a284b91f2e 0x244c375821b0652 0x20f44ff8d610b3a 0xe3c0c489eb1436) (w 0x195c4da80411136 0x267c3748a210dbe 0x3e40b5436593fa 0x28c0538743007e)) (q (w 0x28dc3b38a9b03e6 0x1d4c1b287b90f7a 0x244c2ae81d707d6 0xca410d813f0dd6) (w 0x27fc2c78d610b3a 0xe3c0c489eb107a 0x195c4da80411136 0x267c3748a210dbe))) (q (q (w 0x3e5a01fca1b13fa 0x17940b68807148e 0x16741918329007e 0x286c25c858f1ac2) (w 0x27f44ff80d105de 0x28843748913133e 0x195c4da86df107a 0x10444d821b071e)) (q (w 0xfe76b818913d6 0x25ac07cc3710749 0x4842088ca30ea2 0x18c43ef869d093e) (w 0x2d1450d877b0622 0x425404e8a5f175a 0xb8c200803f10ee 0xe3c10d818913d6))))) (q (q (q (q (w 0x195c4da8f7f1442 0x10444d8ed7027e 0x18ac574403f9316 0x16c2d084f709fa) (w 0x6dc688841908a6 0x1e0c45e89db0faa 0x168c2da85b30b52 0x3b142aa85590aba)) (q (w 0x27f440388370bca 0x1bac51086e9133e 0x20f401f80411136 0x48632b89b50972) (w 0xcac0da859710ed 0x309c1f88973117a 0x10444d838f1aea 0x6264c5816d807e))) (q (q (w 0x24409081d7948e 0x276c11d88348243 0xb8e2da85a9117a 0xb8c2f181d7100d) (w 0xfc090809910ee 0x195c4da84b90122 0x96c0ad820a8243 0x22f4314823b17fe)) (q (w 0x276c75090cd0822 0x17ec50a871513a6 0x12e438b871312e6 0x22f4866897283af) (w 0x7245ff81c713b6 0x8240ae815b0fd2 0xa5438742ef8416 0x285214ac55d1dba)))) (q (q (q (w 0xa52177c71305de 0x197423f85550ab2 0x2b343158c8d0bca 0x1f0468285a316be) (w 0x38cc18e8a0f0f7e 0x75c49c898b071e 0x20f4374899f13fa 0x10444d8f7f0dbe)) (q (w 0x195c4da84b9007e 0x45144c541d79442 0x104431182958c56 0x285438a89db1d42) (w 0x75c43b87130bf6 0x3dfc25c81211446 0x10444d8657136a 0x3bf469041218122))) (q (q (w 0x3a8457b84110bde 0x1c5450a89db1d1e 0x15ac4da89ff0e26 0x75c14a8efe83af) (w 0x3dfc4ff80d1097a 0x10444d8657136a 0x4844f5856b0d12 0x262a068c83d1442)) (q (w 0x24e44b983cb0322 0x3a8450a8b8f0e42 0x152c3f484110c3e 0x14940ad88bd13b6) (w 0x359c2988db5179a 0x17c45118ebf17f2 0x28ec0b987910bea 0x354c06888770486)))))) (q (q (q (q (q (w 0x27fc09089eb0ad6 0x195c4da8f7f1442 0x288a068c83d007e 0x1f8c52380910312) (w 0x15ac0b9412181a2 0x3b120c4c2ef13d6 0x8ec4f588bd03b2 0x288409081890486)) (q (w 0xfc32b89b5107a 0x34459487fd0122 0x14544c5412190ee 0x3443f18a470242) (w 0x4502068c0411136 0x2c9c105820902ba 0x6262b585f08243 0x1c8c0ebc23b1681))) (q (q (w 0x100443b80b70242 0x20f471983ed0a2a 0x226c4c5838f007e 0x76409441218082) (w 0x940b5838706b6 0x1e1c20c80010032 0x11dc1f18b0f0ec6 0x1bac374899f13fa)) (q (w 0x10444d855d0ab2 0x155420885510272 0xe3c2f28ec5107a 0x1e9c020889b1316) (w 0x1f0456687bd0ece 0x1ee4594849d093e 0x34432b89b50242 0x21dc6bf8fd88003)))) (q (q (q (w 0x45c3f481c9180e 0x354c2a585510bf6 0x44f5856b0e3e 0x3dfc510849f0822) (w 0x20f401f8657136a 0x1ee4594898b01a2 0x609087bf16be 0x12e44f5856b1449)) (q (w 0x664da84b11eaa 0x301c18880631f59 0x18e43f48d05015a 0x2fe46b3815b0c56) (w 0x90c2fa81730be2 0xe3c32b801913fe 0x354c020889b1316 0x3dfc01f8a210ad6))) (q (q (w 0x10446c64025907a 0x18ac24f8eff0e0e 0xcac3dc8d051652 0x15ac01288770a2a) (w 0x34434489b513fe 0x10444d898b071e 0x195c01f80190002 0x19b2012ca21107a)) (q (w 0x10cc22b82dd0b4a 0x1a3c06d89bf1d8a 0x1d74566849f093a 0x1f046828b2916be) (w 0x145419587b90f7e 0x36045114121871e 0x10442d485551a42 0x2b3424f8ec50bca))))) (q (q (q (q (w 0x26d43dc87c11652 0x6400089db01a2 0x288441e8657007e 0x75a094c02513d6) (w 0x5b451182ef0e2e 0x38cc1f68401016e 0x27ac0908877071e 0x262c00089db004a)) (q (w 0x20f401f801901a2 0x26d4020889b1442 0x19b2090c99f0cae 0x16a42d2855d0646) (w 0x3b142f28d0508ae 0x2b34315849d18be 0x1f040948b2916be 0x267c09087b90f7e))) (q (q (w 0x262c1c780d1136a 0x44ed80411136 0x20f432b803f0032 0x601289eb1442) (w 0x22f42b5817d0be1 0x83c11a822713d6 0x3dfc51080011316 0x641e80411136)) (q (w 0xcd405b8fe91d05 0x28547bb873d10ee 0xf444b987210bf6 0x267c2d48a2b18c6) (w 0x7c432b89b51226 0x450d8631007e 0x262c11a8f7f1442 0x6651180411136)))) (q (q (q (w 0x1682012c0b705c5 0x17942298555126a 0x2b3401290950936 0x168c3dc87c11652) (w 0x318c6ba8411038a 0x3ddc49889d30c4a 0x1c7c39185fb12e6 0x26d4511801913b6)) (q (w 0x8d41c786310cae 0x450d8f7f1316 0x226c41e803f1442 0x19dc6ad40198082) (w 0x962aa8d6118b2 0x24c422b841105e2 0x17ec50a89db1a46 0x27fc00c87130e2a))) (w 0x262c11a8657136a 0x28840008a1b1efe 0x66020889b107a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133048558297143),(2,297137347494770285183347638311),(3,1094496220117393614),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,1089963476451598391),(18,2821383228899256256319162162078482559004098592),(19,127242025229758921382625287),(22,109962371203209),(30,136123914096138966376498872388426949271558),(31,133051511095351),(32,133051175551031),(35,65289410570967669760229511),(42,2535548817783202240660741470543901),(45,454634856505781752285016908601761049657410),(53,309517351981630540618521763869),(59,27808651527885493341773846),(64,76473487328188397346496713),(68,73148535509391543813988509),(70,544755278406032920444406988938),(71,264946674421302480245042307086),(74,19647258425742143007178777),(85,1582191371073917348503010435743750),(90,1040445877024596103),(112,114910240563337),(124,134702590918808),(125,309517351981630540618521722909),(129,52174511276858908223245567086349860904),(132,127242468005662085500534803),(134,19647258443769185967489047),(138,8458787380978076171463203540525082),(140,14362820694),(145,132503030833198),(153,309519165923712745178675937294),(155,534854175943384603354314457224),(160,117658348617751),(161,75264524637605818181296335),(166,963853886832238615),(189,100953275899579284265820174),(196,1121520017039089824),(200,616567892008618259864667783215),(201,71333560175304735186067596),(205,927828394320977935),(208,117570471193471488694116358),(210,117570471175457090184601610),(213,86871888822305),(214,14056981969858187427872),(215,240188175867049786649616719886),(224,707150362641645626),(230,981886983952629915),(231,1026944424327389391),(253,100953939941847834881998862),(254,9187573055923462799541),(257,1008889889078911009),(264,309519165923766788373600247825),(278,85771571437601),(297,166029410197518),(299,337598991677406690229001257338119525982234),(301,91819019944070),(302,94018043199622),(303,98416089710726),(304,124804368777350),(308,1271288134118283426971757827006145081196797986),(309,1008926173902356513),(310,14905419600110310195234),(311,92918531571846),(312,95117554827398),(313,99515601338502),(316,16711983256),(319,111230030769521959713120310),(320,194621209362531),(323,91282533492991351870316558),(324,10847144912192706764806),(327,95668787273862),(328,126455112851590),(329,126455515504774),(332,1621361843598065703),(335,16616688727486171559200521059907477510),(339,15705358563),(345,131957033476281),(346,4868332964278993687565909700861984),(351,10994736874783114616842),(357,129204093018158),(358,711654512695713825),(359,1053944578930204810),(362,111234457600773039487164461),(363,212523165492200682788326650029407069528578917757329434),(371,309504657079788838461712367642),(373,11843291631065303212058),(414,131953275027600),(415,874060931337305936670510252112),(422,11289920813158069854226),(425,309514329630138465305336471574),(426,133052988022930),(432,716158662817660982),(435,128150416794022560659816468),(450,34155069282441135797829663),(456,1022586835349055243417073352783),(457,136349642858551),(459,960678044181140015910979174434),(461,132505983885488),(462,95662813470735),(468,118761685377159),(469,11806208971939372072977),(496,15436562490),(497,123314123386405014953541657),(499,97020245041686963913449501),(500,4564002723181297032928555589623839),(505,2535600816705977672617048215519264),(512,1425454),(517,4685546137609459657245335354990652),(521,126454038536225),(522,12322888959833724805134),(523,309520072839559989372977274906),(524,12027736550504451858438),(534,981868288160776225),(539,1085491220019667089),(546,62871485144761566481203340),(547,1135044011537080521),(550,1094502817254269129),(551,1053965468308422689),(556,57491443542417847953778846112267059206),(557,20771479611373918284407259527203119136),(558,297137347494716228791800496162),(566,1008919576832491553),(573,72845455256526777952116878),(574,106394659703615545389318176),(578,596757829619378413292138127536),(602,12987052816778052313120),(603,940906974040123966614305194043),(614,1085485721589465289),(624,1008919575892967457),(627,1008923428546789520),(629,1080987069898670224),(630,10603913246),(633,309514329630174497402702397472),(635,111225787599529900205940815),(637,12470512451469814947858),(650,96718234826095206831693841),(651,1040449725516537879),(653,936862535503831185),(654,4612122915974116999197),(666,34155991763780352463994912),(670,37782510941182860168790047),(678,7969961829224621981831),(683,9150301215920327696438),(688,2434136767347830231678982132613144),(699,8892357587952867737753),(704,1121521666105114777),(705,1117015867454570701),(717,8302021240249109840075),(726,1103507267864068296),(736,1026942225773822109),(744,16644915306),(745,9187577558973267247304),(746,309519165923766794971609792538),(747,12987016787981636993041),(750,1121528812326559913),(755,8855491084563197567006),(756,534855084408654759800486330503),(757,240188176272882659873069162527),(765,16242262243),(767,1117027414004367540),(768,623994324020014191021168885930),(769,9298240005718076661856),(770,130307833077937),(771,8412728721337704718481),(776,16175112400),(779,1035896640617553979),(780,896306371543924372040243961903),(781,9187311814154826997899),(791,13282196222757367775272),(799,1080992019110232232),(800,2957581),(801,1117024664621220008),(805,896344759624742151614636867626),(810,16242204843),(811,133054799429687),(817,30510117960608411251356660745974163549692723544070),(821,747785909949320968928634470447),(822,307042076882487431396084695084),(823,8855419053355559501905),(824,9335174030111171870889),(826,66496823744058005491163275),(829,9187564032779745624237),(831,76171182140358783877128334),(832,1135039063399415980),(833,626471413208890032881357258924),(834,1135037413930541228),(835,936862535571259531),(841,53340385092371818682350289003013963802),(862,309521584070576447957808676896),(864,104878927046553096636031055),(865,240188176272918688670088126495),(866,13724918087124272185396),(873,1135041812513841332),(874,9187573055923462873301),(875,1013428676904296593),(877,16644980966),(886,14462787848422581518390),(892,36574175444396339576037408),(894,8412683683695116361863),(895,1020099166546597742856454406176),(898,1085492868750647441),(920,1139547610493460696),(923,14351864145614343323654),(924,8486466158036507517062),(925,14499438098204019736582),(926,1193221912967721508610925180425908607009390609),(927,14315123789751604543522),(928,14942159955973048975366),(929,15089733908562725388294),(930,123616834470152191827386402),(931,3023169),(932,3514655),(933,3547451),(934,5030631863654896539083273448939552),(935,14499591230488700059682),(936,1121528813870317752),(938,27808651491859996669722653),(939,3318029),(940,3350797),(941,118211594018951),(942,3481873),(943,3547409),(944,8412728728488490205391),(947,3449113),(949,37783101309053013278023709),(951,3416349),(952,3514653),(953,3547421),(954,3023135),(958,1121530462063755417),(959,1950141653927059470),(960,14794739135668052885538),(961,14499591248083033849922),(962,3187043),(963,3187015),(964,123155906691105),(965,788217906391629963),(966,3219811),(970,19647258394225192422604814),(972,3481903),(973,623994323983066660774645071931),(974,3547439),(975,3186995),(977,36272091640008663909163026),(978,37783211944481459865616416),(979,3383607),(981,3383611),(982,32340979549718945017839630),(983,32644945066126123295170586),(985,15705358442),(986,3350845),(987,80273610948675),(994,3285353),(995,9187564041576979857568),(996,3318099),(997,14942313105852063088706),(998,80273610948709),(999,711649014735487006),(1000,15052993570294320398402),(1001,1035908187906162790),(1004,34156139261164601313984526),(1005,1053965468711075873),(1007,3481935),(1008,12765561280206010277919),(1010,282280555275775397087943393298),(1014,114857140170669537115316284),(1015,123155906789409),(1016,1117019166458757153),(1018,3514715),(1020,37783211944482009621430304),(1021,1080944184179867760),(1025,3023201),(1026,702641815480746012),(1028,1116972981198831736),(1029,1053922586415644778),(1033,3579064710499651502097),(1036,1085494517279613073),(1037,267427390608980068933149515790),(1038,2974043),(1041,1058448728514674830),(1042,968361891486376071),(1043,86441553765684210439553055),(1044,1013428677374484683),(1048,65289927079803932852248712),(1049,123155504037921),(1053,297140974714950986839901093940),(1054,16242098231),(1055,1026944424863801489),(1056,11585118278274758623261),(1057,109411771653769707727052827),(1058,2744641),(1059,264946673646399610962649014286),(1061,3416445),(1062,11806208973589243494429),(1063,1441249191900184632),(1066,3383659),(1070,34156139261156903793066016),(1071,1026942225639629000),(1088,684627416971264024),(1105,1080949679992578107),(1106,9298244509318241714379),(1121,24181431311140196295327758),(1122,72846340947973834312122568),(1137,1085489020795486384),(1138,1044962122311327951),(1140,80273610948662),(1142,837749804301860922),(1143,11807033183448947097632),(1144,80273610948672),(1145,23879015370781403396653070),(1146,927821796849270862),(1147,11584825526706659319834),(1148,86742825904327642453377050),(1150,981864992377716826),(1152,1008886590141939808),(1153,4564074531561704300151951996756001),(1154,125903880405126),(1157,309519165923766780676683456544),(1158,9298244509318174343337),(1159,534855082268526168386226962446),(1160,70730683825120790760251596),(1162,8634058125577939419334),(1164,1013398437515231260),(1166,1134987379708313724),(1168,104580053358461655569883162),(1169,932353985255563403),(1170,9187573052624927908041),(1173,1089990971155439762),(1174,14020088509750529499165),(1175,532359555005559852862892752910),(1176,1121528813870399686),(1177,8966104026902922125513),(1178,76171514204273961841918163),(1179,9187564043225576104141),(1181,1026942225236975816),(1182,1040449725315375251),(1201,75264044999739703767072925),(1206,8486340029207381065789),(1247,106390084321065885076029457),(1249,16980426966),(1252,16644980950),(1253,63145348290970494991996903881989120026),(1257,1040455773166362759),(1258,15436824666),(1262,7600900817820719300686),(1275,15827815375333176762400),(1276,842269349062525062),(1277,569521335145023207765188395208),(1284,264946977058590268120166260767),(1285,16108011632),(1286,9150666051479267909830),(1296,16644980791),(1299,1094495120471548102),(1300,8264925050529462878257),(1301,5050916748228279694518374927663136),(1302,95667176218673),(1303,12322934001327489499206),(1304,125359158403281),(1306,2031846),(1307,3383583),(1308,2629919),(1309,1013428676904345745),(1310,12802603372845937917984),(1311,1292568831210160160),(1312,10551947470165694996502),(1313,126454038732824),(1314,279794095989244148338743451662),(1315,3547457),(1316,1292568830941724704),(1317,8264979067335235330075),(1318,1094503917638443206),(1319,1026940026482163865),(1320,3383599),(1321,12986944725439260139551),(1322,2892063),(1323,8855148803293056737310),(1324,720663362091032723),(1325,19647258394225192691089440),(1326,74962330121229603585056975),(1327,279798327561762279809043578897),(1328,972895730972352647),(1329,8523368657784717566090),(1330,8412692695292820635790),(1331,1508768004556062768),(1332,1026937277300465809),(1333,8412670174545636294795),(1334,3547423),(1336,11806425149669892284448),(1337,1008893188151312417),(1338,9150593953745940783137),(1339,136354475982944),(1340,16643711040),(1342,1008893182312103969),(1343,8412683683694915035271),(1344,10551947470165694996494),(1345,86441775180659589822799886),(1347,2031703),(1348,2031830),(1349,11142315338119512449038),(1350,1080977166776803382),(1351,1013406134097330321),(1352,282280554095039643588122443794),(1353,10588940040805330313248),(1354,11806479192865622130736),(1355,132506722082992),(1356,118211527385238),(1358,8633913992245169733770),(1359,2629947),(1360,309514328670813196232205615135),(1362,8523422700980246069390),(1364,1013424278857842841),(1365,3121505),(1366,1715924790516776992),(1367,1085491219751624864),(1368,1013428124329910414),(1369,968361891486449817),(1370,3579082724901046706193),(1371,5903674260600472125494),(1372,8412728726289198088337),(1373,932341340871843994),(1374,963850593868234838),(1375,8302003194510626160776),(1376,716150961068228654),(1377,76168193357941247314985006),(1379,1753152),(1380,16913186940),(1381,64987179116067311202762888),(1382,3514721),(1384,1445708812874547232),(1385,29319698112943135964528654),(1386,1085491218744606873),(1387,16644292638),(1388,3121439),(1389,1292586425543950368),(1390,2031858),(1391,309521584070549411513952895005),(1392,29319845722916825407553568),(1394,3383643),(1395,2892123),(1397,3416379),(1398,1292566082363932698),(1399,14631485530),(1400,6862904954082770862138),(1401,9335079445721024561305),(1402,1040449725382910154),(1403,1139536065151606984),(1404,67705712620638843091812430),(1405,7822338331537795268742),(1406,138555109851260),(1407,16644685902),(1408,9335174030106943537182),(1409,14362591262),(1410,9187505493131415257245),(1411,616567288468577138173910843565),(1412,136354475016249),(1413,932333094467510411),(1414,932341891634380959),(1415,14315123807345938333762),(1416,136353804435486),(1417,15101272217),(1418,842261101920067731),(1419,716152614697943104),(1420,788217356300238987),(1421,842269348257251467),(1422,932341340804694166),(1423,16643522615),(1424,2031680),(1425,16644833376),(1426,15033172055),(1428,3383631),(1429,2892111),(1430,37782879758955350617096239),(1431,3416411),(1432,96768432914478),(1433,1139547611231748312),(1434,9298244509318241714380),(1435,24181431293125797785845777),(1437,62871780463815627174445190),(1438,1292583126337929242),(1439,1134992872366907451),(1441,8523368657784717525126),(1442,19647110820264355939139598),(1443,1058459725174284427),(1444,121508115734677),(1445,842269899086880907),(1446,932347939015483531),(1448,972895731307430035),(1449,118211795427475),(1450,136354878177310),(1451,8486340030308973068315),(1452,16711983288),(1453,132505715417264),(1454,72543814295617704243101838),(1455,3481969),(1456,1135030266030686301),(1457,1080987070167130256),(1458,788217906391629969),(1459,5111761502066994175337067939487770),(1460,70730204160228680669446282),(1461,8634058125027579117706),(1462,1103507267192979656),(1463,968361341596418201),(1464,833263249520951440),(1465,37783211921949166198521888),(1466,720663362091008147),(1467,65289669010057027776749704),(1468,73752592536779443454320793),(1469,1135037413930442924),(1470,126455112851599),(1472,2028404386284037923462673126735878),(1474,1058460275534569670),(1475,19647258394225192691040270),(1476,37783101309053563100954672),(1477,936862532081139847),(1478,1085492868750647503),(1479,1058442130840871051),(1480,1085491220020134095),(1481,1441255788969918496),(1482,8412728727938734358728),(1483,86445058993852977741291542),(1484,1445688469694529562),(1485,9150639005139001606187),(1486,837705268711596057),(1487,34156139369260888915304480),(1488,5111763976136230234897721209520284),(1489,3121467),(1490,932333094467453063),(1491,1711498158918238268),(1492,1058466322848465038),(1493,96718529974000387191210001),(1494,10551893412126692392977),(1495,8523382168583667310797),(1496,103915594293390),(1497,96218677321870),(1499,3416427),(1500,1080959577744744497),(1501,1080943079768596527),(1502,14020088508102268911676),(1503,932336942758183047),(1504,8486470663288824971407),(1505,73450730012249808406995078),(1506,1013428127551529110),(1507,13577366650333239574576),(1508,1040449725315760270),(1509,8412683688093565944007),(1510,1026944424931451080),(1511,702630265642000443),(1512,623997044324487280414646984908),(1513,8412710711340798976150),(1514,936862535503962271),(1515,1094493471136538771),(1516,1080963428250878096),(1518,1026944424662982860),(1519,968389382498336903),(1520,1013430876397363357),(1521,8043730777923791315082),(1522,1121521666642092236),(1523,130875074973450518779068448),(1525,76171514204269013838266580),(1526,101716839432344),(1529,8855450584058294812829),(1530,932356186829086879),(1532,68917073721255861844885649),(1533,1085492869623087313),(1534,9298280542513307254996),(1535,87421711687819),(1536,123709555318944),(1537,123709823721632),(1539,1013397337668722827),(1540,119310837670039),(1541,1094495120471548054),(1542,1013412731167121555),(1543,1058466322915647686),(1545,118211594494102),(1547,309514329630174494103362068497),(1548,104576695564619044209549341),(1549,27808651491856696322809878),(1550,18136064199188913963876366),(1551,309504657042854804172140847118),(1552,127007620407462),(1553,64683988425928083304095761),(1554,1121520016703504534),(1555,11806479192865420607517),(1556,4612172457219889520669),(1557,73752592532275843088703636),(1558,34155733486843123370377230),(1559,13356005721448725102666),(1560,1121528813870252208),(1561,1026944424662892697),(1563,76171219020335037466517712),(1564,9335079445721628868768),(1566,10588940058399395668000),(1567,29319698112917294823981070),(1569,10551803340134145040406),(1570,309520072064724675183499501597),(1572,1040449725517127830),(1573,12765709902292852490266),(1574,62871780463815627778539664),(1575,114363102093451),(1577,14020088509750865256508),(1578,9335174032309725266120),(1579,788217356233130129),(1580,29319698112943136233275424),(1581,34156139337730741036646417),(1582,29319698112917294823981078),(1583,13577312604388730871887),(1584,9187573055923462799573),(1585,5050916748228279694518374927654944),(1586,86441553765684210439544854),(1587,9187564043226314367183),(1589,102266997989527),(1591,309517654397557380915957006361),(1592,1121523315305160857),(1593,87421510402081),(1594,1982551),(1595,4612122915974116933661),(1596,114363102224523),(1597,118761685926023),(1598,113812741693515),(1599,114363102478471),(1600,623997044324487282064988283088),(1601,9298244509318174679241),(1603,123709823778849),(1604,8486475169637500305608),(1605,95668787273871),(1606,111225344855148633803726895),(1607,616567892894588977933727752392),(1608,1121520017039089872),(1610,1562802403186180128),(1611,8117288055794293702795),(1613,1121523315976634537),(1614,14020088512500852293692),(1615,73450914556265487358607560),(1616,8560329705974331457736),(1617,1121530463808970968),(1618,8486466158589753491531),(1620,94904624852840169098043423),(1623,282280554205729115229634494482),(1624,12765561280205473407007),(1626,123709354016928),(1627,1040450275608510671),(1628,4612203982417885093917),(1629,1121528814205984976),(1630,10551893412126692425745),(1632,11806208971389683367961),(1633,309519165813032273038830600224),(1634,34155991763778153507848224),(1635,37783101309053012942479389),(1636,119861331779735),(1637,13356465095208189386826),(1638,544757696257681158551681302668),(1639,123708816728209),(1641,309519165923766794971811274812),(1642,1441249191900184608),(1644,24181431311140196295327761),(1645,981886983818403975),(1646,34155069322960886986653713),(1647,104576695564622343550132250),(1648,113808983597131),(1650,1121528813870096557),(1652,1121523315976560841),(1653,4612208486017445355549),(1656,19647258430245742634549270),(1657,1855611147165237296),(1659,792729753094414482),(1661,1445724207648178236),(1662,13577366650333239771216),(1663,75264524642109967228846280),(1665,136903694131257),(1666,34155991687204313848217632),(1667,12765709898993713274909),(1668,544757697290793403921059741836),(1669,72846340947976033335107729),(1670,11879637135),(1671,29319845722916825407553565),(1672,827042477460455760500823244872),(1673,111225787599529898595065873),(1675,972895731106177177),(1676,11806353092076122865689),(1677,14020088509751939129436),(1678,118761684885575),(1680,8929206035155875692742),(1681,1085494518957662409),(1682,1558361475721682970),(1683,34155991763778151293124625),(1684,1121523315976626377),(1685,13023964301730452537376),(1686,8412683683694915084441),(1687,614091710584585833374241325254),(1688,127008761258150),(1689,29319808829428677921341469),(1690,1040450275608019079),(1691,29319845686869884500394006),(1692,8892357587952868163744),(1693,1013430876867567776),(1694,8892357587952868188320),(1695,116009685147786),(1696,1089990971021205705),(1697,8929264583050610270409),(1698,9298244509318174605513),(1700,5682236721587380559901),(1701,8966090515553747280019),(1702,1855584755664781344),(1703,1121528812594897041),(1704,2150183021712667094620374800023562),(1705,1040450275608092807),(1706,37782916796570231252451357),(1707,1044962122310992040),(1708,1121523315238314134),(1711,11585037196439035723823),(1712,1121521666105204940),(1713,16644694215),(1714,8560329705974532849870),(1715,76171514204269013838307544),(1716,623997044361412295409798979800),(1717,9298280542513911234761),(1718,8892389116998885998797),(1719,7708108006276379231926934898696224),(1720,136349642924089),(1721,9187523510829668040878),(1722,11806479192865622130720),(1724,11806479192865622065184),(1725,3579078221848289452046),(1728,1139547610493419733),(1729,15435980854),(1730,1121520016703463627),(1731,11621863147636018077725),(1732,579421832554398342737652990090),(1733,5050854819189338533401534304747552),(1736,11806479189566751637536),(1737,94018647244934),(1738,309514329630138468605683433504),(1739,14020088505352482938909),(1740,96768768458795),(1741,130872714015405558066536474),(1742,8412683685340961161351),(1743,309517654212968340240143351840),(1744,29689028747281),(1745,85765531115537),(1746,1884247),(1748,309519165923712737481087778833),(1749,4464548965583463874585),(1750,123615100291544634567647238),(1751,114859759342597481028821024),(1752,37781330205425513064038426),(1753,122407096840658888262115334),(1754,1026944424931295389),(1755,8412728726288929980573),(1756,11806208973589042167833),(1757,98967590600758),(1758,8966158069548157419667),(1759,127006881423459),(1760,53329938096153),(1761,5111523776171343925250159546908719),(1762,8892380097151891718286),(1763,1085463729074946190),(1764,932356186829086859),(1765,981904030141407378),(1766,1035924132972314758),(1767,53329938096145),(1768,896312544523829383),(1769,9003105606938620502163),(1770,75264524660127665212891353),(1771,1044962122311000233),(1772,1013397337870123150),(1773,1013412731167154318),(1774,936862535235526815),(1775,1589821252104241226),(1776,29319845736440270149992480),(1777,842260551895662646),(1778,34155733468823776722681870),(1779,1013430876330262673),(1780,1026944420635943057),(1781,8117409665079062012051),(1782,321263112565330333312722423503567937839244),(1783,128108541042822),(1785,1040428282691272873),(1786,12322861933837510909966),(1788,968388282986668167),(1789,1360178899908419598),(1790,134706416214162),(1791,972895730300936330),(1792,1008868445380812817),(1793,986406526565638286),(1794,19647258443765338347929626),(1795,968382784086392978),(1796,67707778714526292569571424),(1798,8633913992245169840270),(1799,8412683685342639022215),(1800,16616688737389691836617105506075492358),(1801,579422437386256546727319494803),(1802,788210208669253766),(1803,968388282986913931),(1805,1040455772025503878),(1807,11806208973588706598929),(1809,37781330205429361757511722),(1810,968376734960574611),(1811,968361341193633816),(1812,1040455773166624934),(1813,601708682971479263127449272524),(1814,8523413693780991524998),(1815,8855274904080005603375),(1816,125908511481958),(1817,96718234826095207838384153),(1818,936862535705018507),(1819,1044962121573064870),(1820,11142189231282564939793),(1821,1121530462130905240),(1823,127008760782983),(1826,117657945956491),(1827,1089999768187879590),(1828,1121528813870399654),(1829,68917073748281311054004381),(1830,981834200615673881),(1831,720663361621237907),(1832,1040445877024710791),(1833,68917073730262514229903520),(1834,1049465171377447046),(1837,15436726350),(1838,15436873824),(1840,87421443252359),(1841,126458199785502),(1842,1884374),(1843,12987070831177165439005),(1844,160949132097932079029763121166),(1845,15436333086),(1846,16913318012),(1847,12322934001327489499150),(1848,927828388952268815),(1849,788217906391621767),(1850,8412526042313250930856),(1851,6936818043812565958802),(1852,12765628834750780792858),(1853,309519165923762277076787503121),(1855,702645114417717281),(1856,6457076578413041164321),(1857,9298244509318241452204),(1858,815247750492995727),(1859,8523413693231168536710),(1860,1094503917571063974),(1861,1094503917638443174),(1863,9187568546825404866761),(1864,127008760971335),(1865,995415378779332754),(1866,1080977169931051089),(1867,1135026963334570077),(1868,1013397337601654926),(1870,8892375604000980631728),(1872,12322906976431257542726),(1873,12322906976431257542670),(1874,968361891486474387),(1875,788217355763310608),(1876,968370137823658119),(1877,9187577554024525258919),(1878,76170628652458287555674268),(1879,6936818043812565958807),(1880,842269348727054478),(1881,1135028616763613340),(1882,9298172442926029996188),(1884,623994626140594960057253593254),(1885,7969961829221736317074),(1886,127558852501670),(1887,1026944424327389329),(1889,8458787380978076171463203540656154),(1890,12987016787981905813536),(1891,8633913992795529773222),(1892,65289410570967669760229521),(1894,9187505493132220924064),(1895,1121528814205984944),(1896,8597223194671640666322),(1897,132506788806686),(1898,10604142622),(1899,16241639454),(1901,8892357587952868196564),(1902,9335174027362191507637),(1903,133056343293982),(1904,4908912642396202648349303235002568),(1905,13355929156955920621615),(1906,9298140884736309698590),(1907,1094503917571219657),(1908,1121523315976298665),(1909,65894353330339971014918343),(1910,2842927),(1911,9187528014429429596364),(1913,1013423729169260689),(1915,1117024664621293736),(1917,70428415436174596618125454),(1918,1080981022584717456),(1920,9298212923638247186507),(1921,8597218685024632193230),(1923,15771877406),(1924,128104850071694),(1925,64986219880867479893917830),(1926,9298280541963685331113),(1927,8412728725739174199456),(1928,65288783476248604570755208),(1929,927828388281180175),(1930,12987016787981637378080),(1931,716156463526002742),(1932,37783211921949165929889821),(1934,752189109372567687),(1935,15637995687),(1936,1121530463808970936),(1937,9298086833846011830353),(1938,8744810635517526139046),(1940,16175112368),(1941,963817603619627039),(1942,309519165923789313519502458912),(1943,702614872478982169),(1944,792729752087707787),(1945,37783101309046414865981457),(1946,720663362090942603),(1947,1121523863249158325),(1948,8265069165717538734161),(1949,932341339932188702),(1950,936862533691826311),(1951,564555066033151200969620537478),(1952,16309338339),(1953,1099011915177935026),(1954,12765628834200420999194),(1955,13355924648408021327914),(1956,9298244509318241714317),(1957,1134960438653182016),(1958,131951059410991),(1959,8412728729038313152669),(1960,124806650757288),(1961,1026919682631073959),(1963,9150566931049000927325),(1964,12550225974),(1965,842241857379213366),(1967,1012654900665982928595003260938),(1969,41376602678799061265625369024492331040),(1970,16242204859),(1971,136903225057464),(1972,133601266843678),(1973,86869069873182),(1974,1053941280395296874),(1975,1026919682631098536),(1976,927840490828922958),(1977,981870484633411611),(1978,86446239585456102966550542),(1979,9187564043226314031272),(1980,8265123242997524987979),(1981,264946977058585753522872246294),(1983,1982694),(1984,1053944571010342955),(1985,711654509138894875),(1987,100953939941839588544659470),(1989,1035926881885814886),(1990,264946673646399610962649014289),(1991,1085495067438088337),(1992,1094495120404390089),(1994,11806425149670160719904),(1995,11806208974138932191257),(1998,19647110815760756311769105),(1999,16711983320),(2001,96723363782084074471358512),(2002,7651278902),(2003,8302030247994227081244),(2004,1085463728873529489),(2005,1013424278857834649),(2007,6936696433977169379421),(2008,86441553675605619815735313),(2010,111234162421339913628229664),(2011,75264524628598619060306077),(2012,7896048723000072126550),(2013,8412728726838752960665),(2014,2069018727022511956627962493747206),(2015,8560329705971848167591),(2016,1040450275608486038),(2018,623997044324487282614945054891),(2021,1013428677307007121),(2022,11142189240628413808657),(2023,8412728726285708402833),(2024,34156102417216046910119953),(2025,792357796324418850233786949664),(2027,87421241901083),(2028,13577312602188029632529),(2029,9298276025712023183453),(2030,127558852329543),(2031,136353804320784),(2032,96768164479022),(2033,1121524407836917814),(2035,871575681714698272472981307409),(2036,842269349196734606),(2037,127558851551271),(2038,10551893420373096783894),(2039,1139547609419391129),(2042,927820692370874383),(2043,279807093454708262015361998880),(2044,34156139369260889183739936),(2045,9298140877039728304144),(2046,9298239962829606625341),(2047,8855419025868774957083),(2049,15436218384),(2050,16644177936),(2051,16644784218),(2052,16913465468),(2053,16644276252),(2054,309517351944682983435171766286),(2055,10469695516),(2056,70424098393610353373347857),(2057,8043708243427744768027),(2058,29319808824921777947009053),(2060,76167713706561583562072155),(2061,80273610948695),(2064,837719562094108699),(2065,66498483964537087903039633),(2066,1139547609419653304),(2067,195614173281016867888986054670),(2068,118477903405421912725274630),(2069,37783396411922195417628704),(2070,702640713217089569),(2071,131955757547575),(2072,16107880560),(2073,8154420235271450837128),(2077,810742502202245148),(2078,1135043456008691771),(2079,9298212975316300472413),(2082,9335174030110903369933),(2084,1089996466230231208),(2085,1884275),(2090,747786513489713412628992614414),(2091,8855491099955487432747),(2093,7600896314764337471503),(2095,10551974491763392094230),(2097,16644522042),(2100,83569393541151),(2101,711652310518341665),(2102,16644964464),(2103,15436283928),(2105,711654513232846881),(2106,871584748658467005220858331168),(2107,7140032177226189380179673486155808),(2108,711652310518079505),(2110,8043708236831480209423),(2111,9298240005716868702286),(2112,76170370100764090078830625),(2113,8855139800492855271457),(2114,940910601039015841510602686524),(2115,16308322368),(2116,264946977058585738679398121486),(2117,9298140900131283918875),(2118,5801308950768048777592174132060182),(2120,708167595791243854139286085654),(2121,9150593986187239162008),(2123,5801308950768048777645503533146144),(2124,279803768576604378913216659487),(2125,9298212957725321977899),(2126,69823878775441777262977166),(2128,8043618171433854951451),(2129,111225787599529899735777297),(2130,86446239585456102966550550),(2132,986376289995858059),(2135,594281947880267333963476230187),(2136,67705712670180088998838368),(2138,8043618171438351753274),(2139,279806791223248854756226211866),(2142,4868357726708106529163214493966366),(2144,8486484144393913065499),(2145,8264843959342521901081),(2146,76170370064718250629636177),(2147,584378731421040985658298343599),(2149,76171219006822039359824091),(2150,279806791223248854758038175773),(2151,981871590654828571),(2153,708171221535739103332985470998),(2155,86871619936289),(2157,837753100084658209),(2158,842260551761551505),(2160,100949475383920686996774982),(2163,1035914782559707169),(2164,5829828728713110102049),(2165,62871558931738411075223692),(2166,9150427321111833264248),(2167,62870636581023926715531404),(2169,8892357580805170086086),(2171,47153494035810483368894497),(2173,75264044999738604926918859),(2174,47153494035810481221148689),(2175,7637740263871517638790),(2176,5050921702712394336472547949453512),(2177,65289853522512868277403784),(2178,623997044361407779714067169424),(2179,1049465170840576134),(2180,8966158070098450620623),(2181,68917073739274662092333259),(2183,70730683838633239379574991),(2184,309519165923708233881460408337),(2188,968370137823649937),(2190,702640711069343769),(2193,44131105699797613446176793),(2194,616564265231213465769741877280),(2195,75264524642109967430238414),(2196,9298280541963685273767),(2197,76171514199766513923932329),(2198,76171514199766513923932334),(2199,1013430876934234265),(2200,75264524642109967363121304),(2201,1094498969097773234),(2202,8412728726288392781981),(2203,616566683415326501548989210824),(2204,8486344543253510054022),(2205,70730204160229230425260170),(2206,972895731106586825),(2207,6862837375893064073265),(2212,1661864000654606384),(2213,1013412731167056011),(2214,5111761487557965824537955056091168),(2217,623968930305139101836910133274),(2218,6862891440529069260833),(2219,136349642915897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x326c22b84110049 0x17ec50a89db1262 0x26d44ff87130e2a 0x3dfc4c582350cae) (w 0x20f451080011436 0x9600c80411136 0x18c439091291d79 0x1c7c2fd912a81a3)) (q (w 0x25cc63185a913b6 0x640128a2301a2 0x10444d898b046a 0x3dfc0008a1b1442) (w 0xe941558e9c8033 0x3b3a012c3710d9a 0x44c415585fb0ca2 0xdc40128beb074a))) (q (q (w 0x27ac2b58ca30ea2 0x450d86310032 0x288441e8f7f0082 0x3fac24f400193fe) (w 0x96594801985f2 0x2a04090ca391ae9 0xe243158d048253 0x5b6385870702d7)) (q (w 0x12b20b9cfdd093d 0x5ec0fb417d8162 0x34f447185f4838b 0x144c29d87e483af) (w 0x1c2c31d8b6c83b3 0x169c2f142958e1e 0x2140c942e38966 0x6540fa419387ae)))) (q (q (q (w 0xbc609d874285df 0xa7a1adcc3d1fd9 0xa5c7084017802e 0xbdc07e805d0042) (w 0x1e740fb81f505f2 0x328a010c35f14da 0xba4618429f8d9a 0x8ec10342f79976)) (q (w 0x11721e6c1b506cb 0x841f742a18542 0x255a010ca4707e2 0x39c0f740018002) (w 0x17c45a4818481cf 0x11760078f3087d7 0x21c0f3817f01e5 0x17c451d8db488ef))) (q (q (w 0x1f40d981e688f3 0x14ee53681f688ff 0x32a417d82851701 0xc5418c8aeb0f32) (w 0x3ec47c687770ef6 0xfb2142c2bb0136 0x12e45694315871e 0x163e1e88f948633)) (q (w 0x16422cbc31d0041 0x2bc7f4459d8b52 0x173e10c88888b6f 0x2462319c6c11831) (w 0x19462d489810b5e 0x8320d7c4bb035d 0x134417b46579d62 0x1a7e07584ee8cfb))))) (q (q (q (q (w 0x1b060ae815b11e1 0x328a386cff51515 0x3cfa3a9c6311baa 0x234a3b1c011001a) (w 0x1da643689e71f1a 0xe9471d827b0d05 0xc043888e468d07 0xe8c1d08f6e8f23)) (q (w 0x1f562ee870e8f87 0x12523ebcd7122ad 0x17ca032c06500e6 0x17c23f2c2431d7e) (w 0x30e23f4c5cd0492 0x39e240bc2431476 0x8f42f848358b46 0x3c0c38348778b9a))) (q (q (w 0x3b84285489b9946 0x22f65fd86968a17 0x237665d861317f5 0x2ccc64d86710bf5) (w 0x2cf454046718c7a 0xa7c46e49098352 0x12c424e48dd9946 0x1dec2d187df0bde)) (q (w 0x244e22b81f52112 0x25842fd866b1361 0x1ee452887170e26 0xc4419789270756) (w 0x2374767886709c2 0x25ec7b886791a9e 0x1b3c3388631053e 0x1d441c48ca30d8e)))) (q (q (q (w 0x19dc6748afa89c3 0x3d440098011001a 0x13845c682f71976 0xa7c33886130d9e) (w 0x1c447bf44e19946 0xa1e14383e08c27 0x2592270c4e10c25 0x252335d0a5172e)) (q (w 0x10fc31140958436 0xcac1f746cf9942 0x2466195868e91bb 0x193a2a0c54103e5) (w 0x4ca12cc25504b2 0x27144e6813388ae 0x2af2493c7210e2e 0x24e67308bff21ba))) (q (q (w 0x2af24abcf2b119d 0x233c6068e612296 0x4641178215137a 0x24e4467496b92fa) (w 0x26f411a8223111a 0x89c4b5888c9273 0x2f94544496b92fa 0x83c4e08ccf08f2)) (q (w 0x25f44ab896b115e 0x25f44b588af1272 0x8dc4be44798232 0x24e623c8869137a) (w 0x55410381b50231 0x87c4be4957841e 0x11e44348957119e 0x22bc115897c92af)))))) (q (q (q (q (q (w 0x255e23c886912ae 0x255c446823112f9 0x33324abc47910d2 0x36d42bb496b9dfa) (w 0x5d464b457795aa 0x249c4dd49739f4e 0x12f44b985f10b7e 0x269418d8577138e)) (q (w 0x2af404880bf1252 0x2c546ed8c23040e 0x223445788cf1f72 0x25f4118822b043e) (w 0x21a449c89570232 0x11e64e0820f08f2 0x2ad2434c5a90bc1 0x29240fa48af88ae))) (q (q (w 0x1a72493c311119f 0x4ac0f346358c6a 0x1d363a690069253 0x24e64e286eb12a5) (w 0x1c1a4abc36d1e6d 0xdf417a461d8c3a 0x25ce523879d07e2 0x242a4bec0a9204d)) (q (w 0x20f24c5c3d10b5e 0x20f608c89470e3a 0x3e638380f90e1d 0xc1e1858b7d060d) (w 0xd524a3c5a91d89 0x15f436b411d823a 0x1b5e41f8af706ab 0x428a4cfc5ab0b29)))) (q (q (q (w 0x91c2bb49a58656 0x26d668684ac8aef 0x25024ddc0b90959 0x2f342f8427f84fe) (w 0x2716371883c937b 0x38ba4e6cc751079 0xbee17c82fb215e 0x25024f5c6eb1079)) (q (w 0x67c4cf49fd9b52 0x27fe1b08206933f 0xe5a507c4dd1799 0xfbc1f68321064e) (w 0x17943ae8800872f 0x110442f475d81b6 0x27ea220c4ab095a 0x13250acc910ad6))) (q (q (w 0xa9406f80290302 0x1c3c2288627095a 0x15ec31b841d0bea 0x13610a884c8053) (w 0x37e50c85af1171 0x134c05d84410be5 0x42f447041819f96 0x134c2be8e52883b)) (q (w 0x1c644e444519f96 0x22e67e5857f0ada 0x1b744c68215117d 0x2e6c5c34a1b88f2) (w 0x263445f871d07a2 0x2bf408c857f0dba 0x15b45888a1b0e3a 0x22e44e484010afe))))) (q (q (q (q (w 0x15b4303831115e6 0x2e40488fcb0afe 0x114426984ab0302 0x27640d489708303) (w 0x22e683489808c0f 0x2f2434a80730615 0x272605e8e1711ca 0x371217ac31d05e9)) (q (w 0x3240048c791bde 0xb3c0ad86569437 0x12ac6ee86591caa 0x37bc12e830d0d2a) (w 0xb3a510ca1b0192 0x3cf432c8f1f0cae 0x288e06484ab1bba 0x12bc2cf865908e1))) (q (q (w 0x1a541868f1f177e 0x286c5108a23098e 0x3c7c6ee459f8192 0x18c42cf830f1df6) (w 0x167e13d82770192 0x1d1250dc6e10001 0x1d1c6464a218782 0x306c63e8d369447)) (q (w 0x288c7ca4a258352 0x28ce1228ec89447 0x300a272cbf309c9 0xe3c7344a49847a) (w 0x39e07580e694df 0x29ee1958a3f1979 0x2252471ca3111c5 0x2a1646b89e5043a)))) (q (q (q (w 0x2244469821b1171 0x92476648b9a1ae 0x242a54dcdb5199e 0xc3c2004aa387a2) (w 0x2ad6293850e954f 0x2af650f831d131d 0x2b164958ab50e15 0x234a567c5752049)) (q (w 0x3ce44f44ad39dca 0x16a44574ad59d2a 0x26a403588b295c7 0x259c4e789e713de) (w 0x1c7463a406b96c2 0x2ae67cf8ab895d3 0x2af418e865f130d 0x341a345c6910d16))) (q (q (w 0x2b9451b81970a82 0x150438c85e68a83 0x1ee43dd884b0e5e 0x22f22f3c5af18ea) (w 0x18c4469865d0aea 0x179c515872f1946 0x235c49683d10d76 0x212c46f88cb11aa)) (q (w 0x1b9c3dc87bb0a82 0x1e022f3c5af0dba 0x182c362883911ce 0x36bc39782dd0a42) (w 0x21240ef81dd125a 0x13b40cb85410eda 0x16bc36e86e30dd6 0x309c1e883ef0536))))))) (q (q (q (q (q (q (w 0x13b637585e71282 0xe92290c71918e9 0x1b246308f210af2 0x150613a827b1a9e) (w 0x15e64a281cf1609 0x179e3758ae9127d 0x14b45ad8bfb0b09 0x3ca479087511862)) (q (w 0x2aec089820a8a5b 0x2439c460b8192 0x12bc24084ac8d8b 0x1f843548c528e73) (w 0x2cbc42583b30d53 0x2a040d4877715d6 0x314106476d8b52 0x20e631e869c8f03))) (q (q (w 0x21920bec17d1675 0xb3445588cb0426 0xfe372803e8427 0x35b2020c6e50081) (w 0x132c01442cd8812 0x11fe11d847e8053 0x3ea45ec3ad215d 0x101489b40fb8b5e)) (q (w 0x1bf620186fc925b 0x34255ec5751b01 0x92c0c040d18e2e 0x29be10d8a6e8303) (w 0x30da471cf2911c5 0x3e7c6b346118c22 0x2bce0f8908c95d3 0x432a57dc4052201)))) (q (q (q (w 0x45c7094afd8b7a 0x240e10789029623 0x5f212ac2551aa1 0x91423b417d8012) (w 0x139620284e488ef 0x146a2bcc94f0af1 0x101c37e451b89a6 0x10362068afa880f)) (q (w 0x2c1a37ec21f14bd 0x10242724a5f84f6 0x102e2d4840a89cb 0x7d239ec8af0e79) (w 0x28fe04d831b147e 0x3b3c618854116f5 0x2bee58684008a83 0xfc45388b078622))) (q (q (w 0x354c2148a0c94e3 0x2484e8dfe962b 0x38b47148e3f0846 0x2ce635a854a964f) (w 0x20d25a0c6b5196d 0x12c43cb85f3165e 0x3eba3cbc08f1516 0x20d62cc8591031e)) (q (w 0x38e25a4c09f10e9 0x35525a7c86d1452 0x2db625c8b5b8cbe 0x273c7bc81a919b1) (w 0x369408c4b7b892e 0x2dee5bd886c96fb 0x259a5bfc5230529 0x430c4484b83a1b6))))) (q (q (q (q (w 0x1d643e84b97a0e6 0xae415e812700f2 0x1e61da81dd03be 0x2792093c16703b9) (w 0x4fc4a44167a1ce 0x18c0f741dd911e 0x24320e6c1d3039a 0x22123acc28f0546)) (q (w 0x37ca486c89d0dbe 0x10025dacdd7055e 0x36544654bbf9fd2 0x2f6e46888c911c2) (w 0x23344d381a912c1 0x2fae6d4897e97d3 0xc1a5f7c1a91e89 0x42840fa42c5858a))) (q (q (w 0x1a40e94bf19eea 0x279c5bd896697e7 0x11ca5bdc8d31352 0x3c0664bf780da) (w 0x3e1c4a44c038016 0x303678089de980b 0x30463e986e911d1 0x305610781eb0fdd)) (q (w 0x3ce253aca751319 0x48260cc49d1cde 0x223c4bf81f7071e 0x4864a4896503ba) (w 0x222c611c3c70129 0x25145f4896112f6 0x236c63188de986b 0x3da41e3840b1b56)))) (q (q (q (w 0x2b4c46488cb10fe 0x233446888d311c2 0xcac42d4c379172 0x2f6e5ed88cb11b6) (w 0x30e64ad8a6f113d 0x26e261dc9731041 0x308c4c04c3d8b52 0x311e1d087089883)) (q (w 0x2cfc45483d112ed 0x7360e681e898a3 0x25fa61ecc3d134d 0x12e483f4c699e96) (w 0x367a636c6910d1a 0x394c7e54c85878e 0x324e75a84d30a36 0x17ba64bc4d118f1))) (q (q (w 0x1d4c6ea80290b5a 0xb3631884d1059a 0x16b62d48713131d 0x1d4e2958a311189) (w 0x22cc4c0822b10d9 0x12e44bd422d845a 0x2f9438748c59312 0x326e628895c9933)) (q (w 0x20e2650c4b912e1 0xb6439f48398666 0xfb414d872f1b5e 0xf1c89242d987de) (w 0x1741688254994f 0xb5a655c3b30762 0x1a1c26642d7886a 0x63221ac41b171a)))))) (q (q (q (q (q (w 0x137c54d418d8a66 0x114477944cd960a 0x1cbc5d183b488a3 0x3afc27184e489bf) (w 0x333c7878bdd09a6 0x50e0a18b9489cb 0x2c043428c911605 0x1a167358cbb05ee)) (q (w 0x1a5e34b87330c21 0x14940e7868715e9 0x2f2a343c423196e 0x73c25584ad0906) (w 0x1a1c531473391aa 0x2b5c374856b11ae 0x23545e68007118e 0x1cce49687328d0f))) (q (q (w 0x132c518893b196d 0x2d542118bc9095a 0x39aa399c8d50e66 0x132c2b489331222) (w 0x1ccc38c86870806 0x83c78c88ca8d0f 0x1c1c78783890d76 0x38ac4508b550e1e)) (q (w 0x23842b48f91089a 0x2f342dd85b90b7e 0x235434380070b7a 0x35a2226cb030b46) (w 0x319a2dcc6310ea6 0x1d4c38380071682 0x23547698b0315ae 0x3b5c46a8bcd089a)))) (q (q (q (w 0x15ac55789fa8b77 0x1cce2dd8ede8d0f 0x17b62f686850e32 0x16ec2f686871cc5) (w 0x11342dd8b5511aa 0x299c20a444d8e66 0x8544c144158c5a 0x17b622685bb916a)) (q (w 0x18fa2ddc5bb11a9 0xf72316c4490d2a 0xdb438b83411536 0xabc30787030e6a) (w 0x183c75f834087bb 0xf7456785ef055e 0x18dc318860f15ee 0x183e372894887bb))) (q (q (w 0x3f444a9463f93b6 0x1a164aa88a710c2 0x1044a246878082 0x10631f8ed70d0e) (w 0x3aea31fc0eb049a 0xd42158c03156a 0x2732343c629061e 0x18b43438f1f1a42)) (q (w 0x9d431f824701f2 0x17fc20185fb05be 0xcf4262827b0812 0x1d1c70f42df81d6) (w 0x229c430893f04fe 0x18ac00086e51282 0xb7c43b912f01f2 0x1c5438b82750622))))) (q (q (q (q (w 0x10242ff85f101d6 0x131413d87110e6a 0xb9417487130bde 0x112462a8ef685bf) (w 0x2daa316c27d04ea 0x2af456e463f8012 0x17bc16f862d0e22 0x1a1e17282e90e6a)) (q (w 0xe9412382410081 0x1a1c2ff81cf1932 0x1c4413e827504f6 0x17c407587150e26) (w 0x1cd42f782df0c5a 0x1b6a020c2e505d2 0x1a541978abd1aae 0x9f413a80411db6))) (q (q (w 0x17bc38887130bf6 0x171413e8eee8083 0x270a16fc0410b92 0xb7c57b84431a42) (w 0x16f438885c504fa 0x10602087310082 0x9f60c5836f0309 0x25940cb8f831151)) (q (w 0x1b8c08c42df9ee6 0x1716726888e8b7b 0x29ea2ffc06d0929 0x87c430462d843e) (w 0x40844a446879282 0x1cc68a4868e8e07 0x21a2399c4bd1231 0x1b45a147358aaa)))) (q (q (q (w 0x1d1e5308af5095a 0xfb42f182d70bc1 0x1dbc3dc87fd07de 0xb5e1e28777146e) (w 0x2f0a3b7c71b000d 0x1a846b548a18016 0xdec4278ece91ab 0x210480288612006)) (q (w 0x1fdc43a8a470e96 0x30a473c85d50cba 0xf442d78457033e 0x122c618484f90ca) (w 0x1bdc14c49199d9e 0xf145cc804c925b 0x13fc2b3854e9267 0x27360d480949387))) (q (q (w 0x22744c683931a31 0x263c0548c388727 0x3d1a4edc8e11372 0x28644dc82351876) (w 0x277c44f909b12b6 0xfc454a8b8294cf 0x2244117888894f7 0x89c4594a9b90fa)) (q (w 0x373401d863e957b 0x23c231fc0c9061e 0x2f8256bc15302b2 0x5446c94b019b6a) (w 0x315c5b28fa91ce6 0x2d06372894082a3 0x30fa5cac6d91319 0x2e660d4890918fa)))))))) (q (q (q (q (q (q (q (w 0x2f325d1c5050eb5 0xa8c7bb4bc386aa 0x3e2a5e5ce491d9e 0x13e47de4be18556) (w 0x164400f805909ea 0x2b94751849b1cf2 0x231a00fc4571652 0x15dc2e740598d0e)) (q (w 0x15da2e7c98310ca 0x86c10f885710de 0x11ac6e445cf8b9e 0x1c6c3888c688d0f) (w 0x4d41b981ea90df 0x2f1a1b9c00f00fa 0x30e64c489839e9a 0x30ee18d809b0041))) (q (q (w 0x237a62ac5230309 0x3d92633c89d0436 0x120c63f4c698e3a 0x28e45204c7d8912) (w 0x1c6c63a4a399aea 0x2e2e0188b8a98eb 0x331262ac52918a9 0x30489c4c7f863a)) (q (w 0x118c8794c998012 0x2d642a582950a4e 0x3e7c5fc85f496b3 0x17c42f68bf8995b) (w 0x84c10783550bea 0x17b63f781ab0ada 0x17d25fcc56d0be9 0x31e403a4cb3841e)))) (q (q (q (w 0x2c4627846300fe 0x20fc2488c32989f 0xd544de44918bea 0x26f63158e8a86ab) (w 0x198e62586630b21 0x22fa5ecc27717b1 0x3eec2f84c338db2 0x4f41cf4cbf8be6)) (q (w 0x2a443a087a90db2 0x3fc1ac826d0e9e 0x19747678da49523 0x36e44ac872b029e) (w 0x1cfc1cb876506c6 0x25341e387370e76 0xc9c188894311ce 0x3c3451a43638642))) (q (q (w 0x4646ce8aa50522 0x1ee44248363028e 0x25c3d58309128a 0x307c1d98091013a) (w 0xeb415b82bd1522 0x28fc20087270c8a 0x239c4a7894d078e 0xc9c18881391286)) (q (w 0x1aec62943978642 0x1c6c3be894b13aa 0x229c7bf8a350aee 0x46444281db154a) (w 0xd8c0a3813b01ee 0x244049809701a6 0x212465e81f5128a 0x1eac3b887490f72))))) (q (q (q (q (w 0xeb41cb83b50f62 0xe2409c894f078e 0xd34371814e81a7 0x1cec1cc87a10eca) (w 0x3fc1ac8a910e82 0x1eac0fa83b3012e 0x1ee415e82b9146e 0xf1c06983ef1b62)) (q (w 0x34e4a188e7129a 0x1a6419783331b75 0xd5c1ae872b0cba 0x2a1c6d2834d0c62) (w 0x2a946e6414f8dc6 0x253c0a781191b3a 0x1a3437887a2829f 0x1cac353851f0656))) (q (q (w 0x53c4aa865f177a 0xadc07f87410f42 0x25140488093012e 0x32f40fa83b50766) (w 0x28dc3d5884b16be 0xeb43dc87bb0f7e 0x239c1e38a3f0802 0x25520a7c1391286)) (q (w 0x35e41f6832b01a6 0x3a0a069c3c7029e 0x412c56e863114be 0x14e4376414f8d42) (w 0xc1c37786150a5a 0x1bbc786839f02ca 0xe240a787a9056e 0x25220edc6450e4e)))) (q (q (q (w 0x1cac32385990e36 0x41c0ed89590dea 0x1e7c0a78001069a 0xe2439f874f12aa) (w 0xd6418883270656 0xecc6bc83ed0572 0x2cbc42587b9076a 0x7cc3bb8a3715d6)) (q (w 0x19144a688e701a6 0xf1c51f84010e4e 0x23e408681f281a7 0x2022069c3c701a6) (w 0x2086c15d02b6 0x76e372814f8e36 0xc1e0d980ad0409 0x25d2193c0b91549))) (q (q (w 0x1c64000425784ae 0x21acc6e5069b 0xd8e372835d8e3a 0x74411e82390b0d) (w 0x154c69184ff06c6 0x2c6a98429162a 0x4375883d0012 0xe5e0ed8a350dca)) (q (w 0xe660d981b11011 0x8fc4c683c50725 0x1ff42f184bb10f2 0x267c3fb8ae5148e) (w 0x285c22b820f0b56 0x76c80386df06b2 0x3d5c175884c847f 0x2ac4804898d0fae)))))) (q (q (q (q (q (w 0x402c11f8b230e22 0xe5c87689750732 0x8340c7820b041e 0x2a944db86e50002) (w 0x280c51a86eb107a 0x401c36f8359142e 0x34ac83b439783b6 0x1f5c59187112012)) (q (w 0x22fc11e823b131a 0x76c80386e50002 0x1b7c4ba820f02ae 0xe7e375883d092e) (w 0x1f5c7ab82eb184d 0x67c3889009131a 0x1b94000839f03aa 0xd6450b81db200e))) (q (q (w 0x83c375883d02ae 0xbae36f8975072e 0x385c78489c91ded 0xe7e0ae88e51c5a) (w 0xe7c4db871d05d5 0x20f451a8397021a 0x1b9400086df0dd6 0x147e6048a0c85d7)) (q (w 0x402c59182290e99 0x1c51a851f0be2 0x1b9400086eb107a 0x147e36f8975136e) (w 0x3ea42c3c7fd20e9 0x8a44cf825715ca 0x1c445918b61207a 0x1bc4ba851f1a7a)))) (q (q (q (w 0x824805818f21da 0x1c22b82eb1e6a 0x43444e839f136e 0x20f41cb815d02ae) (w 0x28d437280010dd6 0x285c0ed90071406 0x161a175c6df06b2 0x3ea45728b23045a)) (q (w 0x1c12b8e791a7a 0x3d5c5e4903d136e 0xe64038806f12ea 0x5740ab810d21da) (w 0x280c104820b031e 0xd6450b81db200e 0x28d438890090dbe 0x1bac41e86e50002))) (q (q (w 0x1f5c695907484af 0x22fc11c823b131a 0x83c36f89b7047e 0x193c1d78392847f) (w 0x291c57288550b2a 0x12c42f188070ffa 0x2f24256815708a6 0x280c11f8423154a)) (q (w 0x17e41ac8a17200e 0x95c107900905d6 0x451a87111fb6 0x76c375883d0dca) (w 0xd8c4ba423f8dbe 0x3b0a11fc6df047e 0x25d43dc87bb033e 0x3d5c38e8c2707a2))))) (q (q (q (q (w 0x8f44c687d72016 0x83c11f8b231562 0x20f4388900904ae 0x401c37280010dd6) (w 0x1b7c1ac8a1703b6 0x95e3889008847f 0x1f5c80588791cf6 0x2ac411e8243131a)) (q (w 0x1b9400086eb107a 0xd6450b81db200e 0xe4e36f823f143a 0x402c4db818f216d) (w 0x55c11c8aa5041a 0x280c51a86eb107a 0xd6450b81db200e 0x83c36f823f143a))) (q (q (w 0x21cbc3931646 0xebe372839f8e22 0x31bc28fc71d12e9 0x3f6c32f898d0fae) (w 0xe5c44e83af2012 0x1b9400083931646 0x28741ac8a1703b6 0x95a1c9c6df047e)) (q (w 0x115c3728001185e 0x39e47ab8256872f 0x26dc1cb881f0fea 0x4341cc80711792) (w 0x824105818f02ba 0x17e411f8a1d0726 0x4375883d05d6 0x76c8038a350dca)))) (q (q (q (w 0x8fe36f8359142e 0x2fc0868dbd1011 0x1adc3ad4257818a 0x1b94000823f1c7e) (w 0xbae51a86eb107a 0x35d21c9cfdb035d 0x402c7ab897507ce 0x8f438e898d0fae)) (q (w 0xe4c5918d3d0482 0x115c00380911406 0x28d411f8257136e 0x1bac41e86e50002) (w 0x401c36f8359142e 0xe4e1d7900903b6 0x34f459182371641 0x1c5018393041e))) (q (q (w 0x451a823f04ae 0x1b7c375883d0dca 0x63c639439383b6 0x2cbc3fe8c4b0bc2) (w 0x104425087dd1652 0x243c28485550aa6 0x2c8c08688091fb6 0xe4c43c8437015a)) (q (w 0x115c003809105d6 0x28d411f8257136e 0x1bac41e86e50002 0x401c36f8359142e) (w 0xbae1d7900903b6 0x1f745db86190a3d 0x14242a984110942 0x2b4200810d1012))))))) (q (q (q (q (q (q (w 0x115c04880b70166 0x28d411f8257136e 0x1bac41e86e50002 0x76c8038359142e) (w 0xbac50e83af2012 0xcac590410d8dbe 0x43443c84bd0fb2 0x40241758a1d0cbe)) (q (w 0x95c4db8457075e 0xd6450b823f0122 0x237c51a81db200e 0x4375883d0dbe) (w 0x83c06c42578dca 0x174436807b040e 0x16642d485af031e 0xffc21e84fb0b22))) (q (q (w 0x1f24407862f07fa 0xb4440687850eae 0x2f1c3268281053a 0x1b7c32f8c2f19fa) (w 0x17637286eb0dd2 0x1c644f3903f1859 0x2cbc5db882b00ba 0x1f8c3ee8b290ebe)) (q (w 0x15542b58ad51832 0x1bac41e80f517ae 0x125c2c486e50002 0x33ca02ec7270d12) (w 0x39d43128b290622 0x9bc3e984bd093a 0x984742825b04e2 0x33c02e89051d4e)))) (q (q (q (w 0x243a02ec4970dd2 0xdf42b583f10ca2 0x26fc5e382f913ce 0x83c375883d063e) (w 0x1e7441587fd0f72 0x21ca06cc49d0fc6 0x20ac34480d91306 0x12c46488ad481b3)) (q (w 0x37c68988588727 0x8f448786510b5e 0x1274594882b0ad6 0x162400386890726) (w 0x20f424b86e50002 0x1721cbc7270dd6 0xadc4e9830b017a 0x2f1c32685f90622))) (q (q (w 0x27944f38603185e 0x20ac3ee8bb70dd2 0x2ca406c84010e4e 0x1c3448393093a) (w 0x125c37280010b12 0x251c1cb86eb107a 0x127459487fd041e 0x162400386890726)) (q (w 0x20f424b86e50002 0x24bc616405d8dd6 0x366375883d0b52 0x21b430187331301) (w 0x1740c487270d12 0xe4c24e8b291056 0x42c480070d12 0x1bac41e84970dca))))) (q (q (q (q (w 0x17612b835901b2 0x83c2008e33131d 0x17c444f818f1632 0x10a48978599123a) (w 0x154450889ef09e2 0x1ba45eb87110a9e 0x1bac41e86e50002 0x62638889ee81b3)) (q (w 0x1f8c52380d90ad6 0xe4c24e87dd165e 0x42c480070d12 0x1bac41e84970dca) (w 0x30b4388908081b3 0x42aa85731bca 0xe5e375883d0dca 0x125438c8bf70419))) (q (q (w 0x100418f87d90cba 0x24740c78b190106 0x10a420f840f0b32 0x281c74b84f109fe) (w 0x153c2a88a1110f6 0xe5c5eb8711121e 0x17406c85db09d6 0x12743ee8b2f0dd2)) (q (w 0x162400386890726 0x95c24b86e50002 0xbe202ec6eb107a 0x36618f86910532) (w 0x227c1198515131d 0x1f8c523871110f6 0x1c3448393093a 0x125c37280010b12)))) (q (q (q (w 0x237214cc6eb107a 0x8f44bb898f167e 0x15ac2f8871d041e 0x1bac41e887b13de) (w 0x438886e50002 0x1f8c52382990dca 0x1c3448393093a 0x125c37280010b12)) (q (w 0x421a14cc6eb107a 0x2f1c17c837d1fa6 0x17c4107823d145a 0x1c9c34486e50002) (w 0x26f44f343978802 0x2d3c5e386910506 0x437489e51452 0xe5a1ccc4010dca))) (q (q (w 0x1a241c983990ad6 0xe5e375883d092e 0x9bc1f88b8f130d 0x1c3c07c8389054a) (w 0xe665e386910c56 0xf9e439832b130d 0xff632f8d990c99 0xc441fe871907cd)) (q (w 0x17c410781ff0732 0x20f40ad815702ba 0xe6637280010dd6 0x38045e3871913cd) (w 0x1b94000839910da 0x20ac1cb87dd176e 0x1f8c523879d1652 0x125c3448393093a)))))) (q (q (q (q (q (w 0x33f21cbc6eb107a 0x1c644f38c2f1b7e 0xe5c2b58c0913ca 0x2edc37280010dd2) (w 0x1274594882b0fba 0x20f424b86890726 0x8cc00a43978dd6 0xe660ad815d1c4e)) (q (w 0xc7c06c84390d21 0xe643c5840110ca 0x41427d87e70f8a 0x63c289820f0406) (w 0x312c6168ec50b22 0xa641cb85db0b52 0x1ff4415805d02ae 0x1f74594879d165e))) (q (q (w 0x1a241c9849d0fc6 0x125c00382570dbe 0x4375883d0b12 0x2b94331405d8dca) (w 0x7ba082c0991652 0x1b2c11d8f2106de 0x3d2407d88ab12ae 0x1c1415d8b2d1ea2)) (q (w 0xcd413c8401225a 0x15cc3188339066e 0x162400383110aca 0x4375883d092e) (w 0x1e7438642998dca 0xaec5968f471042 0x17e414c8311092e 0x219425d85de872f)))) (q (q (q (w 0x2b3453d898110de 0xe66410881f148e 0x6ba1fec0990cc5 0x177c11987fd020a) (w 0x21bc43289791112 0x437586e91302 0xf40b741058dca 0x154c1418139070e)) (q (w 0x24404c8411061e 0x22444cb849d1d42 0x1e9c594876710da 0x80c3dc87bd09e6) (w 0x32ec2588105152a 0x182433282b7057a 0x192432782590cba 0x1adc79083890732))) (q (q (w 0x1b94000871d0d62 0x20f42b9856b0aaa 0x17e422b83110dd6 0xf41cb8400807b) (w 0x6c412d403d8532 0x83410582510366 0x188c686803b1812 0x18c414c803d0c4a)) (q (w 0x20f42b9856b092e 0x33044c7403d8dd6 0x8cc2f28807148e 0x266188887b1e46) (w 0x100489685f914cd 0x27bc04c8335131e 0xeb4322803d113e 0xc442b9856b0aaa))))) (q (q (q (q (w 0x424b85890e22 0xbac375883d0dca 0x26638c8a18807b 0x279c22784f3130d) (w 0x1554388803d0132 0x1c6418885730ad6 0x20f4372800105d6 0x1c6c4eb403d8dd6)) (q (w 0x2b347f3886a8133 0x35e420087c1066a 0xc444bf842d165a 0x1c6c4e7871113be) (w 0x155424b803d0132 0xbac38c85730ad6 0x1bac41e86e50002 0x25ec11a84f2807b))) (q (q (w 0x1c6c4d387111372 0x15ac2aa89a91116 0x358204cc3110ae6 0x3582082c9371c62) (w 0x2644d682519232 0xf479482508133 0x20f437481050132 0xbac37280010dd6)) (q (w 0x103c3588d22807b 0x2ce469140999232 0x94659a840f087e 0x328c35a8d1701f1) (w 0x9663a882ab0c62 0x1894896832f1ea5 0x1d4438c82ab04b2 0x3e7c3188b3303fa)))) (q (q (q (w 0x31846518f9f0132 0x1bac41e82eb007a 0x94201ec6e50002 0x328c599840f124a) (w 0x3ca448c8d6118c2 0x3d4472440998c62 0x1ac489642519ea6 0xaac38c8251065e)) (q (w 0x328c0fe8b331f3e 0x261a12cc6310ea2 0x2a44be8121108e 0x276c38d8c37186a) (w 0xeb437280011172 0x15ac18885fd0802 0x1c4437481050ae6 0x401e809904b2))) (q (q (w 0x486375883d0dca 0x48414ccfbf0c49 0x1b9400080990c62 0x1ae2090c6eb107a) (w 0x25ea175c6230a86 0x25fc4378865115e 0xe1e38d83f11f46 0x17847918fe71ff5)) (q (w 0xe1c3e08acd0bca 0x6a406943878e36 0x279c4368981072f 0x30dc1c389cf13de) (w 0xda417585fd0e36 0x1c443658f210712 0xcbc539827904a2 0x41409083350666))))))))) (q (q (q (q (q (q (q (q (w 0x9642aa856b0ae6 0x1ba431880990622 0x1b9400086eb107a 0x401a082c03d075a) (w 0x1c4438d9009072e 0x263410f86e50002 0x41446f833510f2 0x2c82090c03d0dbe)) (q (w 0xc443889009165a 0x17f40828401142e 0x48436f86e50002 0x1b9400085fd142e) (w 0x2e6a090c6df020a 0x388c59042598e32 0x4388900904b2 0x1b7c08283ad0dca))) (q (q (w 0x26d212cc4010622 0x108c4728e290d2a 0x23e41e3900885d7 0xbac4db8cbd0e22) (w 0x1c6c10f90070352 0x96419a8879131a 0x4375883d0242 0x1b7c08288df0dca)) (q (w 0xf1c47c4121807a 0xe0c1bf82e684b3 0xb9e1e382591482 0x237c80381a9131a) (w 0x414804803d0dbe 0x83c69e8a74870f 0x1b7c50186eb107a 0xe5c3888386872f)))) (q (q (q (w 0xf408286e50002 0x322c01b8d9c870f 0x103a1cbce291c5a 0x1c6c1c343998e72) (w 0x217a1c3c6e50002 0x129c3a3910f1dce 0x44221ffc0070846 0x1c1ff8b8d1462)) (q (w 0xe1c09088e2885b 0x65416b905e889f 0x2f348058b23131a 0x289c09c841f0b82) (w 0xf446f844f1816 0x168c48b89a11402 0x4145018387085a 0x4375883d0dbe))) (q (q (w 0x85c80542d78dca 0x3e4450785c11646 0x1b9400086eb107a 0x29d2227c6df1406) (w 0xb5c107844f03ae 0x280c0908387085a 0x1b7c01e810511be 0x1b9400086eb107a)) (q (w 0x41bc2b98d16807b 0x1ba410b822911ae 0x41651a86eb107a 0x3d0a090c56b0be9) (w 0x2e34364870b18d6 0x26120ebca3117a6 0xcbc16bc401165a 0xe1e188803d0dd2))))) (q (q (q (q (w 0x113e3858c6b0d71 0x103c7c583870735 0x18f422786c90d96 0x1c643d982a70c22) (w 0x153c270841b1422 0x1c0eb84970a96 0x28d437489f303b6 0x1b9400083ad007a)) (q (w 0x400a289c6eb107a 0x2c420088d7182e 0xd4412f80c1017e 0x1ae450883871f16) (w 0x27543d982a70e22 0xeb40eb84410aaa 0x31f42b589e511c6 0x1d4c380863d1ac2))) (q (q (w 0x1b9400081db000e 0x20f42b786e913e6 0xf451a85130dd6 0x75e37280010e32) (w 0x97e63e8d6114c1 0x10043f08eed050d 0x24405f80c111ae 0x24ec1cd84ab0622)) (q (w 0x1f4c21a840f0e32 0x142427f8b8d04be 0x275400381d709e2 0x1bac41e85a303b6) (w 0x27cc1d686e50002 0x75e01e8a350dd2 0x235c20082210509 0x275405f80c10f66)))) (q (q (q (w 0x12ac80189e50e32 0x118c6278c910e36 0x4375883d098e 0x27c44cc8a350dca) (w 0x14c0eb86e9007a 0x1b24227854e8443 0xa9c5e8825f89fe 0x35842708719050b)) (q (w 0x4375883d0442 0x1ba44f983ad0dca 0x88624b803d146a 0x125c6b084e10509) (w 0x235a142c9f30e32 0x31427890791732 0x36745ef90030122 0x27cc5c58df9084a))) (q (q (w 0x28d42b985550dd2 0x374a143c6eb107a 0xa1c53043518a12 0x1c22143c6eb107a) (w 0xd447c5863d0bba 0x20e418882d686a3 0x1b2c3808f8b152e 0x1ecc3888a1106a2)) (q (w 0xa1c3e98719054e 0x32444f2871b13aa 0x28d414284c703ae 0x20f43728001075a) (w 0x1ba4110803d0dd6 0x131c1c3867a85af 0x1ecc20487111422 0x28d437482850e32)))))) (q (q (q (q (q (w 0x4375883d075a 0x1f521c3c03d0dca 0x1b2c7c5839b8c7a 0x1f4c1c3835105ae) (w 0xa9c38d89d5050e 0x131c64889e50e32 0x20f43748221050a 0xeb437280010dd6)) (q (w 0x8860eb803d146a 0x1c3c34e86cb17c1 0x20ea142cf031136 0x2b342f085590aba) (w 0x346423a8b730f82 0xf1c207906f0826 0x261431d83890742 0xd5c36587070e16))) (q (q (w 0x27542d4839b1f16 0x1b7c142850509fe 0x2794110899913e6 0x2844375883d1922) (w 0x75c37280010e22 0xa1601e86e9146a 0x56c46b8a851ef5 0xa1e4d788a10272)) (q (w 0x400c0d784bb07f9 0x267c02988b717fe 0x5745948ae50fa6 0x3dec2f088d70ffa) (w 0x16a42aa89071332 0x1b9400087111422 0x26bc22b86eb107a 0x4e4374803d0442)))) (q (q (q (w 0xd4620989e485af 0x3f5c46b43578dd2 0x2f045728cb11cf2 0xa1c2f082d70ffa) (w 0x1ecc4ea85a908ae 0x8844d787190e36 0x28442b9855513ca 0x20f437280010e22)) (q (w 0xf43748a350dd6 0x20f4648857306ae 0xf451a81d70dd6 0xb5e38c87b2850f) (w 0x26bc6f0835788ae 0x16a427885550442 0x2844143850513aa 0xa1437280010e22))) (q (q (w 0x1bac41e8c9113ca 0x1ba401e8a3503ae 0x279414285730826 0x75c375883d1922) (w 0xa16374803d146a 0x32444f285730825 0x28d40eb86eb107a 0x1f4a143c6e9007a)) (q (w 0x22dc23d83070752 0x261411b822f10e2 0x1ba45eb841302ae 0x1b9400086eb107a) (w 0x279414390e7041e 0x75c375883d1922 0xa14374803d146a 0x9641c190d2850f))))) (q (q (q (q (w 0xeb445b8b5700aa 0x235c48389f11332 0x21487740558dd2 0x7d44388091066e) (w 0x235c4d78259197a 0xa1c110898500aa 0x414287111422 0x20f464889e50dca)) (q (w 0x1ba451a81d70dd6 0x1c6c4ea4055807a 0x235c02a81a9070f 0xf437280010dd2) (w 0x8141d4910680ab 0x63c8608239194e 0xff62b981570aa2 0x291c3a588f71ae9))) (q (q (w 0x16a41fe85930fee 0x345c60584f113aa 0x26141e3805502ae 0x32444f282210ae6) (w 0x1c4450886eb107a 0x1b940008a3503ae 0x156143803d0dd2 0x1f0435d8acd08f9)) (q (w 0xe3c1d283ed16e6 0x20f464889e5078e 0x284413a827b0dd6 0x28d40eb82850e22) (w 0xa1c37486e50002 0x261401e805520de 0x28440ed89d50b52 0x279437280010e22)))) (q (q (q (w 0x75c375883d1922 0x15601e86e9146a 0x13740ebc4ff1911 0x75a142c56b17f6) (w 0x39b20ebc4050aca 0x44f464442878e22 0x110611b898487fb 0xd5c2c8447b8dd2)) (q (w 0x11ec2f187fd15ca 0x28442d483fd09e2 0x279425889af0e22 0x75c3829003050a) (w 0x1b940008a350442 0x27cc02a86eb107a 0xc521abc03d0dd2 0x291c18ac985078e))) (q (q (w 0x28442f2847b900e 0x15cc388906f0826 0x279425883570aaa 0x1ba44f98055050a) (w 0x401e8a350442 0xe1c375883d0dca 0xf63728001007a 0x22dc4b685af1889)) (q (w 0x1bf446b4055875a 0x1aec02a8a49130a 0x11241c481390e0e 0xf45058f671532) (w 0x1c4450889af13aa 0x3afc80183fd09e2 0x75c0ed80071922 0x20f43728001146a))))))) (q (q (q (q (q (q (w 0x88637489f30dd6 0x235c83783c71399 0x15411e8247130a 0x13c41108c8f0d76) (w 0xf464885f107fa 0x1c4450889d513e6 0x1bac41e81db000e 0x1ba451a86e50002)) (q (w 0xf1c66982d68443 0x1b9400086e9130a 0x27542d4803d1416 0x1c4450889af03b6) (w 0x4374822113ca 0x11ec76242d78dca 0x4d423f90030466 0x2f5c68b87d320de))) (q (q (w 0x75c4d7803d1416 0x275411089e50b52 0x76c00387111422 0x31ec51a86cb0dd2) (w 0x1bac41e82d709e2 0xd4a0ebc6e50002 0x4e40eb88d721ce 0x275416b84f10a9e)) (q (w 0x20f40ed87111422 0x12e437280010dd6 0xf4505822113ca 0x27da0ebc6e9135e) (w 0x1cb42788851020a 0x75c45b896d00aa 0xf450583ad0d76 0x8844f285a9135e)))) (q (q (q (w 0x76c3888a1113aa 0x15637486e50002 0x315c20083c70321 0x104c11b815710e2) (w 0x282c25c898521ce 0x8844f28055007a 0x1bac41e87111422 0x26bc51a86e50002)) (q (w 0xdec65540558dd2 0x36bc7ca8bbd0652 0x282c1e38d9507da 0x16a437489f1007a) (w 0x212c4c281db13aa 0x201c3ff8a470e96 0x12e42d480551d8a 0x1c44508822113ca))) (q (q (w 0x26bc4ea803d1416 0x1b9400081db0dd2 0x15cc18a906e80ab 0x16a42ef8807148e) (w 0x12e42aa81db13aa 0x27944d7803d1416 0x20f451a80550ad6 0xd42082c6e90dd6)) (q (w 0x28d42b986e90ad6 0xa1a0c8c6eb107a 0x402a8191020a 0x4fc52040558dca) (w 0x16a423d85e0820b 0x15cc0c889e520de 0x1bac41e85550ad6 0x28440ed89d5146a))))) (q (q (q (q (w 0x24520ebc6e9075e 0x1c1c201841b0892 0x20f438c81d70ba6 0xf437280010dd6) (w 0x75e02a81db146a 0x2f5c3e980bf1c69 0xcfc22085e28443 0x29a44f290030b52)) (q (w 0x27cc51a84b1039e 0x439c52042338dd2 0x16a468d885314da 0x275401e8a0b13ca) (w 0x1aec1d78a1103b6 0xa1e37488d703ae 0x83c68d8ad91885 0x36dc60085a3116e))) (q (q (w 0x88446b82870ec2 0x4e420d840f0466 0x153c2a58c7b0cbe 0x20f438c86b30f66) (w 0x27cc01e8a0b0dd6 0x284402a81db13aa 0x1b2435d86e9075e 0x1b940008a3503ae)) (q (w 0x279430b87a480ab 0x1542aa856b0322 0xebc50881d70d76 0x1ba451a81db13aa) (w 0x312202ac6eb107a 0x3d1c325419182b6 0x27c43941d78576 0x75e83e81d71362)))) (q (q (q (w 0x10040eb8ee303f5 0x2ca41d6865d1e4a 0x67c43e41fb90aa 0xdec2e2838f0766) (w 0x201c523874b07da 0x2d843cd85e1167e 0x15543888221807a 0x7c412b85730ad6)) (q (w 0x42fe86eb107a 0x642119c0550dca 0x31405f82610a12 0x41520c8c60d213a) (w 0x114c7a681d7093a 0x2ec403a82878802 0x4d40f683df05c2 0xc2c1434135875a))) (q (q (w 0x1a041a08065092a 0x215409a827704f6 0x201c3fe879d1652 0x13ac56a81ff0bca) (w 0x6cc3888bff199a 0x5740ad82610106 0x15ac2aa803d075a 0x8cc2fe85f90ae6)) (q (w 0x18346b0871b000e 0x7c412b85650322 0x4375883d00aa 0x7ec3fe40658dca) (w 0x2b545fb85e5092a 0x2ffc106833d09d6 0x98404181b31632 0x154c20884290c42)))))) (q (q (q (q (q (w 0x155401e87110d6e 0x8cc2fe85f90ad6 0x18346b0871b000e 0x7c412b85650322) (w 0x4375883d00aa 0x3e8a09ac0650dca 0x75c17d8a8b06fa 0x1ff4523879d10aa)) (q (w 0x2b547a685e5100e 0xc1a0ebc03d075a 0x1c440eb41fb8476 0x6cc58c840103f6) (w 0x17f42fc856b0aaa 0x15940c8871b0466 0x20f402a81f104ae 0x19437280010dd6))) (q (q (w 0x15541b281d684ef 0x6c42fe85f90ad6 0x15940c8871b0466 0x4d402a81f104ae) (w 0x4375883d00ca 0x1b9400087110dca 0x25ec28a886683af 0x2ca424f89b31116)) (q (w 0x179440387fd148e 0x2a7404880b715aa 0x104431081d70802 0x9dc09a85090aa6) (w 0x42fe819100ca 0x15401e83ad0dca 0x15942b9856b0aaa 0x1bac41e81f104ae)))) (q (q (q (w 0x287c195887a80cb 0x215a09acd7507e2 0x226444f88971b52 0x75e01e8135071e) (w 0x25ec38d8ea112fd 0x6c41104233930e 0x15ac2aa820d1c06 0x95c38887190ae6)) (q (w 0x1540ad8c4903e2 0x4375883d0a12 0x75c11942778dca 0x201c3fe8a471652) (w 0x9dc05b8ad50bca 0x1c643888c490822 0x4284815b0aa6 0x155402a803d0dca))) (q (q (w 0x7c412b85730ad6 0x102a119c6eb107a 0x197c22b8c4b1086 0x263c4c3897b12fe) (w 0x2b9442a81d71312 0x179440387fd148e 0x9de02a803d15aa 0xa1e71880c92139)) (q (w 0x247416bc3c70815 0x1fec40588fd11e2 0x88413b8bff11ea 0x1c6c14387190e22) (w 0x437489d30466 0x155402a803d0dca 0x95c2b285730ad6 0x194375883d03e2))))) (q (q (q (q (w 0x202c22d88f08467 0x24743fd87cd0f6e 0x209470d8c0916ea 0xf4110823b17fe) (w 0x15cc2b5855500aa 0x1bac41e81f104ae 0x1c64119840100ca 0x38c459342218e22)) (q (w 0x1594119822104ef 0x19402a871b0dd2 0x1b9400081f104ae 0x261a110c6eb107a) (w 0x1c640eb898f1872 0x201c4008a4716be 0x1c441108ad50bca 0x194119840104ee))) (q (q (w 0xf437280010dd2 0x15cc2b5855500aa 0x20f40f882570aca 0x38cc4c040658dd6) (w 0x18640ebc821148e 0x9dc4d4871113de 0x27a42b286e90802 0x279c2b98891007a)) (q (w 0x402a871b139e 0x95c2b580650dca 0x886375883d03e2 0x8ec5ff8f0b0415) (w 0x36a44c04233816e 0x22cc1198ad510da 0x1c444f786031852 0x8844e982871ef2)))) (q (q (q (w 0x4374871b139e 0x27a42b280550dca 0x95c2b589e7007a 0x194375883d03e2) (w 0x64401e82b48443 0x62411089e70aca 0x15ac372800100aa 0x1bac41e81f104ae)) (q (w 0x209411942b580ca 0x30a445982b50476 0xf44f481890cbe 0x279c2b281911ef2) (w 0x154110871b139e 0x15ac03286e50002 0x1bac41e81f104ae 0xaec0eb864e856b))) (q (q (w 0x1c6c7bc82b50802 0x279c11085f90322 0x159402a86e50002 0x15cc448803d13d2) (w 0x1bac41e856b00ca 0x438c81f104ae 0x36a443640658dca 0x334c5b0823315aa)) (q (w 0xf1c4e789e91352 0x75c211873883af 0x6244f38981081e 0x38c41cc418993c6) (w 0x8cc43541d78846 0x102c6d48b5b1162 0x20f40328d530972 0x8861e380550dd6)))))))) (q (q (q (q (q (w 0x2dc02ec45700b9 0x7c470a88fd0122 0x21bc25c8f62856b 0x1940f882570442) (w 0x88632f86e50002 0x30470b8b6303ad 0x3a5c61e82331686 0x1e215dc5db1aa6)) (q (w 0x365c42987730e96 0x22b4809888b0796 0x264456a8bff2232 0x1bac41e8e171356) (w 0x385203cc4b1007a 0x130426180791d4e 0x88415d8d8b097e 0x354c01e86e90cbe))) (q (q (w 0x95c694806517ae 0x402a871b03e2 0x176c375883d0dca 0x32dc27f81d680f3) (w 0xb0c30f830e8443 0x345c365876301f2 0x3ba42a7854b089e 0x2f9a15dc0bd1f3e)) (q (w 0x164438587f70712 0x115c15d84f10d66 0x16a405e82211366 0x1ba403c89d90ff6) (w 0x34a45eb8d53007a 0x1b9400083ad0e36 0x19402a86eb107a 0x7b203cc1f104ae)))) (q (q (q (w 0x2dbc71d83a506de 0x433446081b30106 0x1acc00389b90e16 0x247456182bb0442) (w 0x1ba403c8a1f13be 0xbcc5eb8d53007a 0x97c2078ee90e36 0x95c6948f9f075a)) (q (w 0x20f4032805503e2 0x1e637280010dd6 0x201c5238d75130d 0x26c43858ec50712) (w 0x2f415d82210d66 0x284c50c903f1016 0x2f5c38c86e900f2 0x1c6c694803d1aa6))) (q (q (w 0x20f43728001075a 0x95c03280550dd6 0x213c42c407983e2 0x21ec43382e190d6) (w 0x1e6c682832b07ce 0x30043f284b1047a 0x88400381891922 0x354c38c86e9017a)) (q (w 0x97c207871b007a 0x1e46948f9f075a 0x18ac385838909e2 0x1b9400086b30e0e) (w 0x95c02a86eb107a 0x23d20c4c06503e2 0x2d0c110c80b056a 0x354c5eb87190312))))) (q (q (q (w 0x402a871b00ca 0x626375883d0dca 0x4d40cf85af0d25 0x26245e488bb1146) (w 0x361405e823d0486 0x27a44ec87fb1802 0x1c2c1c48189143e 0x2f5c38c84f10d66)) (q (w 0x103c38d803d1aa6 0x34a47cf83ad04be 0x19402a81f104ae 0x1b9400086eb107a) (w 0x8843fd407980f2 0x1c6403c8cb70576 0x95c0328d5317ae 0x15438d803d03e2))) (w 0x20f43728001075a 0x798dd6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(2,297137347494770285183347638311),(3,1094496220117393614),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,16616688727486171559200523809223426057),(12,6775072593529606585026371066912782),(15,562165579976300144974562315531499812175906),(16,71946493676246668789299004826024402958),(18,8377382952218088548518203918508046),(19,127242025229758921382625287),(20,1121523315909451977),(22,109962371203209),(30,16173719607),(31,16241639479),(32,9335174021313803460781),(35,65289410570967669760229511),(38,11806208973589243486237),(42,15435522103),(44,86871082713121),(45,454634856505781752285016908601761049657410),(46,3225259687868032204142832422993934),(50,977368534273679392),(53,5111746643766496111482519551737903),(59,27808651527885493341773846),(60,76170665352260304647938080),(64,76473487328188397346496713),(68,73148535509391543813988509),(70,544755278406032920444406988938),(71,264946674421302480245042307086),(74,2398346975798534291481),(76,9187573055923462791344),(85,1582191371073917348503010435743750),(90,1040445877024596103),(104,1121528813870080169),(105,309517350985362219609727647761),(108,61151790221315500427210358911792193550),(111,9298212941231439978587),(112,114910240563337),(115,66498631664601462463430801),(124,1121523865060966552),(125,37782879876059936313393181),(129,52174511276858908223245567086349860904),(130,86441553675610017862246425),(132,127242468005662085500534803),(134,136350113341495),(138,8458787380978076171463203540525082),(140,14362820694),(142,133055068405939),(144,1121520016703488160),(145,132503030833198),(147,5760432126540293277546574053056535),(148,309512515282083774287235506190),(153,309519165923762285324668370958),(154,792357796324364807038459904032),(155,534854175943384603354314457224),(160,117658348617751),(161,5050916747929848845424482691178696),(166,963853886832238615),(167,1794162),(168,8892118861434395500689),(179,1035951070201561121),(181,70426754796810164681179168),(182,616567892008618259864667684896),(185,100953866267494516076961806),(189,100953275899579284265820174),(190,7674777888649368551563),(192,8412728721339046895761),(198,66801121486515990867157128),(200,601708682934576767230818246815),(201,71333523232276441975726225),(205,927828394320977935),(208,117570471193471488694116358),(210,117570471175457090184601610),(213,86871888822305),(214,14056981969858187427872),(215,29319845682389374684241934),(224,707150362641645626),(226,6775032974612055878588697816588302),(230,4462669911486872350414054800654482),(231,1026944424327389391),(235,69823399137573463825432678),(236,34458075608697675058839570),(237,1794103),(238,981868287690530839),(253,716158662482206859),(254,9187573055923462799541),(257,1008889889078911009),(264,309519165923766788373600247825),(265,86871888756769),(278,123155772473377),(281,7932888169051608719494),(287,136350113316919),(296,75264524642111064458494120),(297,166029410197518),(298,262473513392659557448776220682),(299,16643448862),(300,86745039536134485736423450),(301,91819019944070),(302,94018043199622),(303,75264598406562766439227578),(304,124804368777350),(308,1271288134118283426971757827006145081196797986),(309,1008926173902356513),(310,14905419600110310195234),(311,92918531571846),(312,95117554827398),(313,99515601338502),(315,69823804979456633566773350),(316,16711983256),(318,7969808679346279465096),(319,13577884615420161097782),(320,194621209362531),(322,5050921703014625791376205243097294),(323,571993890308614609263431770214),(324,10847144912192706764806),(327,95668787273862),(328,126455112851590),(329,126455515504774),(330,75264524628593670587252920),(332,1044962122311016622),(335,9335174030110903435477),(336,297137347494716231541116469282),(339,15705358563),(345,131957033476281),(351,10994736874783114616842),(354,8671005639326553186472),(357,129204093018158),(358,75264524660127115457077455),(359,1053944578930204810),(362,111234457600773039487164461),(363,4685546137609459657244784793755707),(364,64475265903537215234865257122017591328),(367,8043618172539943247899),(368,539789010548616072404778049552),(369,12986944727088460570656),(371,309512515282083773737479692314),(373,8892371099301170503857),(375,10551803340134145040398),(376,1012654900665982928595003195398),(378,11142342363015744405542),(379,1121528813870252205),(381,747788327911460538984306098190),(396,34155733468823776454246414),(403,69823878766430176404488337),(422,1925234),(425,309514329630138465305336471574),(426,68917073739274108645089425),(428,1925175),(429,279803768576604364068803043350),(430,1532018),(432,716158662817660982),(433,1531959),(435,128150416794022560659816468),(441,4462655047742850250367179798225035),(450,34155069282441135797829663),(456,1022586835349055243417073352783),(457,75264487699076176057335889),(459,69823878815974173573497000),(461,1121528812863619241),(462,95662813470735),(463,2072690),(468,118761685377159),(469,11806208971939372072977),(471,2072631),(486,842260552030011537),(494,5132066195198657317092247775617196),(496,15436562490),(497,123314123386405014953541657),(500,4564002723181297032928555589623839),(501,557138306314228841378277933192),(505,2535600816705977672617048215519264),(510,8486475169637500330190),(511,73450766964293001883082960),(512,1425454),(515,118210990121095),(517,571966081251154743316013768764),(518,75264598469620858474914005),(522,299615645461887276137289482254),(523,309520072839559989372977274906),(524,12027736550504451858438),(526,5111761502069281994995005567393822),(534,73451135912689123448275159),(538,72846193315469501341966475),(539,1085491220019667089),(546,62871485144761566481203340),(547,1135044011537080521),(550,1013431425616298014),(552,68917073685208373128274065),(556,57491443542417847953778846112267059206),(557,20771479611373918284407259527203119136),(558,96768768565387),(566,1008919576832491553),(571,4462667441652123926058495919726737),(572,14362001441),(575,8117283551094550700171),(578,596757829619378413292138127536),(584,68917073689703725948608653),(602,12987052816778052313120),(603,940906974040123966614305194043),(614,9187505493128194007185),(623,37782916774041237999403034),(624,1139547611097399374),(626,8412728725735952588945),(627,1008923428546789520),(629,1080987069898670224),(630,5829734127279257419805),(633,309514329630174497402702397472),(635,111225787599529900205940815),(637,12470512451469814947858),(645,599232500292505204447992463560),(651,1040449725516537879),(653,1013423729169129617),(654,4612122915974116999197),(656,1925207),(662,75264524642103368145567896),(666,34155991763780352463994912),(669,1950076232918024206),(670,37782510941182860168790047),(672,623997044398305785206686482577),(678,7969961829224621981831),(683,9150301215920327696438),(688,2434136767347830231678982132613144),(699,1085492869622636697),(700,75263934260694927893184566),(704,1121521666105114777),(705,1117015867454570701),(711,96718677764131256539545629),(715,71946757431751741791064576996849999886),(717,8302021240249109840075),(718,12765709902292852555850),(719,75264524651106718908276895),(726,1058399244987883584),(731,842269349196734603),(732,623997044361412295409798979784),(733,125904685858849),(734,14362820723),(736,1026942225773822109),(738,981868287690743863),(743,8892344039765488967711),(744,16644915306),(745,9187577558973267247304),(746,309519165923766794971609792538),(747,12987016787981636993041),(755,712762),(756,534855084408654759800486330503),(757,240188176272882659873069162527),(758,968360791773462561),(765,16242262243),(767,71334740861516985543000203),(768,623994324020014191021168885930),(769,9298240005718076661856),(770,130307833077937),(771,8855419042361449373723),(773,932341340871843987),(775,14630674522),(777,2072806),(781,9187311814154826997899),(782,9187577554025263595719),(790,34155069282443883503108113),(791,13282196222757367775272),(793,309519165923793816569373777949),(794,1085494517749383337),(799,70730646931628243079741599),(800,2957581),(801,1117024664621220008),(810,16242204843),(811,6899870504772298784910),(821,86446239720617418101612566),(822,307042076882487431396084695084),(823,8855419053355559501905),(824,9335174030110903435433),(826,66496823744058005491163275),(830,9187564043226247192749),(831,76171182140358783877128334),(832,1135039063399415980),(833,344407132494860755771806254874387484573848),(834,594281946773462707135102500895),(835,1058459725174530187),(837,911200040096166663786538336303),(843,1085496168627806416),(847,72543814259587258091184289),(852,517286689366230118061172669833153459150879),(862,309521584070576447957808676896),(864,968361341193633856),(865,240188176272918688670088126495),(866,1035945575932190859),(871,8560329705974331482318),(873,1135041812513841332),(874,9187573055923462873301),(875,1139536065151049873),(877,16644980966),(886,14462787848422581518390),(892,36574175444396339576037408),(894,34155069282441684479819793),(895,1020099166546597742856454406176),(897,981886976972283931),(898,1085492868750647441),(920,34156139261156903793131568),(921,13577312604387052888081),(922,12987485177736650776608),(923,14351864145614343323654),(924,113813212414094),(925,14499438098204019736582),(926,145656971797817566969107077688709546737681),(927,14315123789751604543522),(928,14942159955973048975366),(929,15089733908562725388294),(930,123616834470152191827386402),(931,8523368657784785199302),(933,3547451),(936,1121528813870317752),(937,8892375604000712237256),(938,27808651491859996669722653),(940,76171219020334484086382726),(941,118211594018951),(942,240186966941090537341242687500),(943,3547409),(944,8412728728488490205391),(945,8412526041763293757582),(947,3449113),(948,38884462527692584542482336373040078880),(949,37783101309053013278023709),(950,2535585955985303143781221217329166),(951,133605495595214),(953,3547421),(954,3023135),(958,1121530462063755417),(959,1950141653927059470),(960,932332544376094855),(961,14499591248083033849922),(963,3187015),(964,123155906691105),(965,788217906391629963),(966,3219811),(968,76473192207292168823758991),(970,19647258394225192422604814),(971,37387782831934017577006319188285014030),(972,3481903),(973,623994323983066660774645071931),(974,3547439),(981,3383611),(982,32340979549718945017839630),(983,32644945066126123295170586),(985,15705358442),(986,3350845),(993,9187505471138766872729),(995,9187564041576979857568),(997,14942313105852063088706),(999,711649014735487006),(1000,15052993570294320398402),(1001,1035908187906162790),(1003,16644243513),(1005,1053965468711075873),(1007,3481935),(1008,12765561280206010277919),(1010,8412728728488221335697),(1012,1139534415279661201),(1014,114857140170669537115316284),(1015,123155906789409),(1016,1117019166458757153),(1018,3514715),(1020,37783211944482009621430304),(1021,1080944184179867760),(1025,3023201),(1026,702641815480746012),(1029,1053922586415644778),(1033,3579064710499651502097),(1035,9335079445721628532881),(1036,1085494517279613073),(1037,267427390608980068933149515790),(1038,2974043),(1041,1058448728514674830),(1042,968361891486376071),(1043,86441553765684210439553055),(1044,1013428677374484683),(1048,65289927079803932852248712),(1049,123155504037921),(1050,856711332602670283501880361034),(1052,1121528812326477993),(1054,1753174),(1055,1026944424863801489),(1056,11585118278274758623261),(1058,2744641),(1061,3416445),(1066,3383659),(1070,34156139261156903793066016),(1071,1026942225639629000),(1076,12987070831177367224352),(1079,133597173096512),(1083,1139534415279677597),(1088,684627416971264024),(1106,9298244509318241714379),(1116,123155906756641),(1118,72544182901655031775617067),(1121,24181431311140196295327758),(1122,1080977166776803392),(1127,19647110820264355939172366),(1130,9298280541962477576307),(1137,132505983983792),(1138,1044962122311327951),(1140,80273610948662),(1142,837749804301860922),(1143,11807033183448947097632),(1144,80273610948672),(1145,23879015370781403396653070),(1146,927821796849270862),(1150,981864992377716826),(1152,1008886590141939808),(1153,557138004341023851702978617377),(1154,125903880405126),(1156,27506087995559712257204238),(1157,309519165923766780676683456544),(1158,16644243480),(1159,534855082268526168386226962446),(1160,70730683825120790760251596),(1161,4564076983260720467581598351704078),(1162,8634058125577939419334),(1164,1121528813870227632),(1166,1134987379708313724),(1168,104580053358461655569883162),(1169,932353985255563403),(1171,53497365846896096621838350),(1172,66496823744058005826723980),(1173,1089990971155439762),(1174,1621353596187115559),(1176,1121528813870399686),(1177,19647221536763092773609498),(1178,76171514204273961841918163),(1179,9187564043225576104141),(1180,15705227370),(1181,1026942225236975816),(1182,1040449725315375251),(1187,106390084321065885076414496),(1195,136904768463029),(1201,75264044999739703767072925),(1205,326707630253518696933628729457309870325900),(1209,130868618297737561342558240),(1221,309519165923762277076183547933),(1234,111225787599529899735916561),(1245,936862535235395729),(1247,106390084321065885076029457),(1249,1094492921246458006),(1250,1753203),(1252,596756922740532746384017973387),(1253,63145348290970494991996903881989120026),(1257,1040455773166362759),(1258,15436824666),(1262,7600900817820719300686),(1269,1753143),(1276,842269349062525062),(1277,569521335145023207765188395208),(1278,309519165923712734182217351185),(1279,5903674262249538633782),(1284,264946977058590268120166260767),(1285,16108011632),(1286,9150666051479267909830),(1290,616563661211475943816483684552),(1293,1982567),(1296,1012669107979486760398422941730),(1297,279807093454649707523289243680),(1298,4198949041531298524770264944992278),(1299,1094495120471548102),(1300,8264925050529462878257),(1301,5050916748228279694518374927663136),(1302,95667176218673),(1303,12322934001327489499206),(1304,125359158403281),(1305,65289410557456870878118033),(1306,2031846),(1307,3383583),(1308,309512515282083774287235506198),(1309,1013428676904345745),(1310,12802603372845937917984),(1311,19647258389713345988214801),(1312,10551947470165694996502),(1313,126454038732824),(1314,279794095989244148338743451662),(1315,3547457),(1317,8264979067335235330075),(1318,1094503917638443206),(1319,1026940026482163865),(1320,3383599),(1321,12986944725439260139551),(1322,2892063),(1323,8855148803293056737310),(1324,720663362091032723),(1325,19647258394225192691089440),(1326,74962330121229603585056975),(1328,972895730972352647),(1329,8523368657784717566090),(1330,8412692695292820635790),(1332,1026937277300465809),(1333,8412670174545636294795),(1334,3547423),(1335,2398324453952106733582),(1336,792344193326417552523999510560),(1337,1008893188151312417),(1338,1117015863494377505),(1339,136354475982944),(1340,16643711040),(1341,792349331851415206456375836720),(1342,1008893182312103969),(1343,8412683683694915035271),(1344,10551947470165694996494),(1345,86441775180659589822799886),(1347,2031703),(1348,2031830),(1350,1080977166776803382),(1351,1013406134097330321),(1353,10588940040805330313248),(1354,11806479192865622130736),(1356,118211527385238),(1357,1008892088638775320),(1358,8633913992245169733770),(1359,2629947),(1360,309514328670813196232205615135),(1361,309519165923766780675810918429),(1362,8523422700980246069390),(1363,93469629595694),(1364,1013424278857842841),(1365,3121505),(1366,1715924790516776992),(1367,1085491219751624864),(1368,1013428124329910414),(1369,968361891486449817),(1370,1103514964244193426),(1371,5903674260600472125494),(1372,9187491977384999256209),(1373,932341340871843994),(1374,8264843959344669401113),(1375,8302003194510626160776),(1376,716150961068228654),(1378,9187568539678109270162),(1379,1753152),(1380,16913186940),(1381,64987179116067311202762888),(1382,3514721),(1383,1139547610023633080),(1384,1445708812874547232),(1385,9298167939323516395550),(1386,1080987069696835665),(1387,968358042658750528),(1389,1292586425543950368),(1390,2031858),(1391,309521584070549411513952895005),(1392,29319845722916825407553568),(1393,37782879903088132489469969),(1394,3383643),(1395,2892123),(1396,9298280542513307295960),(1397,3416379),(1398,1292566082363932698),(1399,14631485530),(1400,6862904954082770862138),(1401,708167596529302768272017711126),(1402,1040449725382910154),(1403,1139536065151606984),(1404,67705712620638843091812430),(1405,932341891298746414),(1406,8892371100401353335003),(1407,16644685902),(1408,8412728721890346262685),(1409,14362591262),(1410,9187505493131415257245),(1411,932338592024764462),(1412,136354475016249),(1413,932333094467510411),(1414,932341891634380959),(1415,14315123807345938333762),(1416,70730278001249820706267283),(1417,15101272217),(1419,716152614697943104),(1421,842269348257251467),(1422,932341340804694166),(1423,16643522615),(1424,2031680),(1425,16644833376),(1426,15033172055),(1427,69823878815974173909311662),(1428,3383631),(1429,2892111),(1430,37782879758955350617096239),(1431,3416411),(1432,96768432914478),(1433,1139547611231748312),(1434,9298244509318241714380),(1435,24181431293125797785845777),(1437,62871780463815627174445190),(1438,1292583126337929242),(1440,942144),(1441,8523368657784717525126),(1442,19647110820264355939139598),(1443,1058459725174284427),(1444,8855085735304879267855),(1445,842269899086880907),(1446,932347939015483531),(1448,972895731307430035),(1449,118211795427475),(1450,136354878177310),(1452,5050926654774266365506549070626955),(1453,309519165923789306921090285597),(1454,72543814295617704243101838),(1455,3481969),(1456,1135030266030686301),(1457,1080987070167130256),(1458,788217906391629969),(1459,5111761502066994175337067939487770),(1460,70730204160228680669446282),(1461,8634058125027579117706),(1462,309519165923789306371334471709),(1463,968361341596418201),(1464,833263249520951440),(1465,37783211921949166198521888),(1467,65289669010057027776749704),(1468,73752592536779443454320793),(1469,38884462676264130927647717288361721888),(1470,15436791994),(1471,75264524628592021319811256),(1472,2028404386284037923462673126735878),(1473,1008908581313396769),(1474,1058460275534569670),(1475,19647258394225192691040270),(1476,37783101309053563100954672),(1477,114363102060679),(1478,1085492868750647503),(1480,1085491220020134095),(1481,1441255788969918496),(1482,16643940416),(1483,8264852999535111446559),(1486,837705268711596057),(1487,34156139369260888915304480),(1488,5111763976136230234897721209520284),(1489,1094495120403849351),(1490,932333094467453063),(1491,1711498158918238268),(1492,1058466322848465038),(1493,96718529974000387191210001),(1494,10551893412126692392977),(1495,8523382168583667310797),(1497,96218677321870),(1498,1040455770481967273),(1499,3416427),(1500,1080959577744744497),(1501,1080943079768596527),(1502,14020088508102268911676),(1503,842268247806033966),(1505,8412728729038446862481),(1506,1013428127551529110),(1507,13577366650333239574576),(1508,1040449725315760270),(1509,9187564045975429071022),(1510,1026944424931451080),(1511,702630265642000443),(1512,623997044324487280414646984908),(1514,936862535503962271),(1515,1094493471136538771),(1516,131953543487632),(1517,41875550185327804406229248822024077342),(1518,1026944424662982860),(1521,8043730777923791315082),(1522,1121521666642092236),(1524,8043708259925788049435),(1525,4421874812761987910202224479043601),(1526,101716839432344),(1527,104576031409769848825667615),(1528,86446239720617418101612558),(1529,8043618172539877081231),(1530,932356186829086879),(1532,1013428127618302105),(1533,1085492869623087313),(1534,9298280542513307254996),(1535,87421711687819),(1537,927828394523099279),(1538,100953939995946005991702542),(1539,1013397337668722827),(1540,119310837670039),(1542,9298212975317508284491),(1543,1058466322915647686),(1544,126453636219014),(1545,118211594494102),(1546,67707963312575267686416417),(1549,27808651491856696322809878),(1550,18136064199188913963876366),(1552,127007620407462),(1553,37781330205429360616488985),(1554,1121520016703504534),(1556,4612172457219889520669),(1557,73752592532275843088703636),(1559,13356005721448725102666),(1560,1121528813870252208),(1561,136349911769116),(1565,8782530966338704681682979587874833),(1566,9298140911124588765262),(1567,29319698112917294823981070),(1568,554634920073753925085416341529),(1571,1121530463204581529),(1572,1040449725517127830),(1573,12765709902292852490266),(1574,62871780463815627778539664),(1576,1135009371148263485),(1578,7859263322892843270280),(1579,788217356233130129),(1580,29319698112943136233275424),(1581,34156139337730741036646417),(1582,29319698112917294823981078),(1583,13577312604388730871887),(1584,9187573055923462799573),(1585,5050916748228279694518374927654944),(1586,86441553765684210439544854),(1587,9150296712871999447073),(1588,1859771),(1590,7464550728467797728579036809797680),(1592,1121523315305160857),(1594,1794135),(1595,4612122915974116933661),(1596,114363102224523),(1597,118761685926023),(1599,279805884528870633537433624608),(1600,623997044324487282064988283088),(1601,9298244509318174679241),(1602,37782916774043986778521632),(1603,123709823778849),(1606,111225344855148633803726895),(1607,616567892894588977933727752392),(1608,1121520017039089872),(1609,5111731788788256146312184233951377),(1610,1562802403186180128),(1611,1085491219147350155),(1612,1035941726299480203),(1613,1135009371148230714),(1614,14020088512500852293692),(1615,73450914556265487358607560),(1616,8855274878243026100282),(1617,1121530463808970968),(1618,8486466158589753491531),(1619,616564265231213465769741869088),(1620,94904624852840169098043423),(1621,52174349017582079009859655311515041832),(1622,75263934278739563174346897),(1623,282280554205729115229634494482),(1624,12765561280205473407007),(1625,123709555343393),(1626,123709354016928),(1627,1040450275608510671),(1628,4612203982417885093917),(1629,1121528814205984976),(1630,10551893412126692425745),(1631,8412728728487885799577),(1633,309519165813032273038830600224),(1634,34155991763778153507848224),(1635,37783101309053012942479389),(1636,119861331779735),(1637,13356465095208189386826),(1638,544757696257681158551681302668),(1641,309519165923766794971811274812),(1642,1441249191900184608),(1644,24181431311140196295327761),(1645,981886983818403975),(1646,34155069322960886986653713),(1647,104576695564622343550132250),(1648,113808983597131),(1650,1121528813870096557),(1653,4612208486017445355549),(1656,19647258430245742634549270),(1659,792729753094414482),(1661,1445724207648178236),(1662,13577366650333239771216),(1663,75264524642109967228846280),(1665,136903694131257),(1666,34155991687204313848217632),(1667,12765709898993713274909),(1668,544757697290793403921059741836),(1669,72846340947976033335107729),(1670,11879637135),(1671,29319845722916825407553565),(1672,827042477460455760500823244872),(1675,972895731106177177),(1677,14020088509751939129436),(1678,118761684885575),(1680,8929206035155875692742),(1682,1558361475721682970),(1683,34155991763778151293124625),(1684,1121523315976626377),(1685,13023964301730452537376),(1686,8412683683694915084441),(1687,614091710584585833374241325254),(1688,127008761258150),(1689,29319808829428677921341469),(1690,1040450275608019079),(1691,29319845686869884500394006),(1692,8892357587952868163744),(1693,1013430876867567776),(1694,8892357587952868188320),(1695,116009685147786),(1696,1089990971021205705),(1697,8929264583050610270409),(1698,9298244509318174605513),(1700,5682236721587380559901),(1701,8966090515553747280019),(1702,1855584755664781344),(1705,1040450275608092807),(1708,1121523315238314134),(1711,11585037196439035723823),(1712,1121521666105204940),(1713,16644694215),(1714,8560329705974532849870),(1716,623997044361412295409798979800),(1717,9298280542513911234761),(1719,7708108006276379231926934898696224),(1720,136349642924089),(1721,9187523510829668040878),(1722,11806479192865622130720),(1724,11806479192865622065184),(1725,3579078221848289452046),(1729,15435980854),(1730,1121520016703463627),(1731,11621863147636018077725),(1732,579421832554398342737652990090),(1733,5050854819189338533401534304747552),(1736,11806479189566751637536),(1738,309514329630138468605683433504),(1741,130872714015405558066536474),(1742,8412683685340961161351),(1744,29689028747281),(1745,85765531115537),(1748,309519165923712737481087778833),(1750,123615100291544634567647238),(1751,114859759342597481028821024),(1753,122407096840658888262115334),(1754,1026944424931295389),(1756,11806208973589042167833),(1757,98967590600758),(1760,53329938096153),(1761,5111523776171343925250159546908719),(1763,1085463729074946190),(1764,932356186829086859),(1765,981904030141407378),(1766,1035924132972314758),(1767,53329938096145),(1768,896312544523829383),(1770,75264524660127665212891353),(1772,1013397337870123150),(1774,936862535235526815),(1775,1589821252104241226),(1777,842260551895662646),(1779,1013430876330262673),(1780,1026944420635943057),(1781,8117409665079062012051),(1782,321263112565330333312722423503567937839244),(1786,12322861933837510909966),(1789,1360178899908419598),(1790,134706416214162),(1791,972895730300936330),(1794,19647258443765338347929626),(1795,968382784086392978),(1796,67707778714526292569571424),(1798,8633913992245169840270),(1799,8412683685342639022215),(1802,788210208669253766),(1805,1040455772025503878),(1807,11806208973588706598929),(1810,968376734960574611),(1811,968361341193633816),(1812,1040455773166624934),(1814,8523413693780991524998),(1818,936862535705018507),(1819,1044962121573064870),(1823,127008760782983),(1826,117657945956491),(1828,1121528813870399654),(1829,68917073748281311054004381),(1831,720663361621237907),(1832,1040445877024710791),(1837,15436726350),(1838,15436873824),(1840,87421443252359),(1842,1884374),(1843,12987070831177165439005),(1845,15436333086),(1846,16913318012),(1848,927828388952268815),(1849,788217906391621767),(1851,6936818043812565958802),(1852,12765628834750780792858),(1855,702645114417717281),(1856,6457076578413041164321),(1857,9298244509318241452204),(1859,8523413693231168536710),(1860,1094503917571063974),(1863,9187568546825404866761),(1864,127008760971335),(1865,995415378779332754),(1868,1013397337601654926),(1872,12322906976431257542726),(1873,12322906976431257542670),(1874,968361891486474387),(1875,788217355763310608),(1876,968370137823658119),(1877,9187577554024525258919),(1878,76170628652458287555674268),(1879,6936818043812565958807),(1881,1135028616763613340),(1882,9298172442926029996188),(1884,623994626140594960057253593254),(1885,7969961829221736317074),(1887,1026944424327389329),(1890,12987016787981905813536),(1891,8633913992795529773222),(1895,1121528814205984944),(1896,8597223194671640666322),(1898,10604142622),(1901,8892357587952868196564),(1902,9335174027362191507637),(1906,9298140884736309698590),(1908,1121523315976298665),(1909,65894353330339971014918343),(1913,1013423729169260689),(1918,1080981022584717456),(1923,15771877406),(1924,128104850071694),(1926,9298280541963685331113),(1927,8412728725739174199456),(1928,65288783476248604570755208),(1929,927828388281180175),(1930,12987016787981637378080),(1931,716156463526002742),(1934,752189109372567687),(1935,15637995687),(1936,1121530463808970936),(1942,309519165923789313519502458912),(1943,702614872478982169),(1945,37783101309046414865981457),(1946,720663362090942603),(1949,932341339932188702),(1952,16309338339),(1955,13355924648408021327914),(1956,9298244509318241714317),(1958,131951059410991),(1959,8412728729038313152669),(1961,1026919682631073959),(1964,12550225974),(1965,842241857379213366),(1967,1012654900665982928595003260938),(1973,86869069873182),(1974,1053941280395296874),(1975,1026919682631098536),(1979,9187564043226314031272),(1984,1053944571010342955),(1987,100953939941839588544659470),(1991,1085495067438088337),(1992,1094495120404390089),(1995,11806208974138932191257),(1998,19647110815760756311769105),(1999,16711983320),(2002,7651278902),(2004,1085463728873529489),(2005,1013424278857834649),(2010,111234162421339913628229664),(2011,75264524628598619060306077),(2014,2069018727022511956627962493747206),(2016,1040450275608486038),(2018,623997044324487282614945054891),(2021,1013428677307007121),(2022,11142189240628413808657),(2023,8412728726285708402833),(2028,13577312602188029632529),(2029,9298276025712023183453),(2031,136353804320784),(2032,96768164479022),(2033,1121524407836917814),(2039,1139547609419391129),(2043,279807093454708262015361998880),(2044,34156139369260889183739936),(2045,9298140877039728304144),(2046,9298239962829606625341),(2047,8855419025868774957083),(2049,15436218384),(2051,16644784218),(2052,16913465468),(2053,16644276252),(2054,309517351944682983435171766286),(2055,10469695516),(2056,70424098393610353373347857),(2058,29319808824921777947009053),(2060,76167713706561583562072155),(2061,80273610948695),(2065,66498483964537087903039633),(2068,118477903405421912725274630),(2069,37783396411922195417628704),(2070,702640713217089569),(2071,131955757547575),(2072,16107880560),(2073,8154420235271450837128),(2077,810742502202245148),(2079,9298212975316300472413),(2082,9335174030110903369933),(2084,1089996466230231208),(2085,1884275),(2091,8855491099955487432747),(2093,7600896314764337471503),(2095,10551974491763392094230),(2097,16644522042),(2101,711652310518341665),(2102,16644964464),(2103,15436283928),(2113,8855139800492855271457),(2114,940910601039015841510602686524),(2117,9298140900131283918875),(2120,708167595791243854139286085654),(2121,9150593986187239162008),(2123,5801308950768048777645503533146144),(2124,279803768576604378913216659487),(2125,9298212957725321977899),(2126,69823878775441777262977166),(2132,986376289995858059),(2136,67705712670180088998838368),(2138,8043618171438351753274),(2146,76170370064718250629636177),(2147,584378731421040985658298343599),(2150,279806791223248854758038175773),(2151,981871590654828571),(2160,100949475383920686996774982),(2164,5829828728713110102049),(2165,62871558931738411075223692),(2169,8892357580805170086086),(2171,47153494035810483368894497),(2173,75264044999738604926918859),(2174,47153494035810481221148689),(2175,7637740263871517638790),(2177,65289853522512868277403784),(2178,623997044361407779714067169424),(2181,68917073739274662092333259),(2183,70730683838633239379574991),(2184,309519165923708233881460408337),(2190,702640711069343769),(2193,44131105699797613446176793),(2194,616564265231213465769741877280),(2195,75264524642109967430238414),(2198,76171514199766513923932334),(2199,1013430876934234265),(2201,1094498969097773234),(2202,8412728726288392781981),(2205,70730204160229230425260170),(2207,6862837375893064073265),(2214,5111761487557965824537955056091168),(2217,623968930305139101836910133274),(2218,6862891440529069260833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc358861d0a95 0x7c412b871100f2 0x1b94000806500aa 0x97a03cc6eb107a) (w 0xfca0c4c4ff1da2 0x3e2110c9591ae2 0x15ac4a5425f9812 0xaee1218b64856b)) (q (w 0x5ce048830102e5 0x7dc0f980970341 0xc0612484e4812f 0x20fc7e5818111c5) (w 0x69c00b41818496 0x3746d783cf01fa 0xeac1f781f703ea 0x291c536875f1096))) (q (q (w 0x16a42f188070ffe 0x1e2a00bc09b0636 0xc441143078366 0x18c4367430b806e) (w 0x1cc5b5431585ee 0xbc41f1433d895e 0xcfe3188fc485e3 0x1a741868f1f0959)) (q (w 0x18c42528622861b 0x27409443519862 0xabc151862686af 0xd962628b84855f) (w 0x12b4020860507b9 0x239452e87910ad6 0x2eb2020c5fb0846 0x33941ef43878432)))) (q (q (q (w 0xf3e521889c8733 0x24321eec6d91139 0x291c66a43e78ad6 0x165432e87f70d36) (w 0xf1c2d78c29033e 0x3b6c27f83fc87e7 0x2202209cb910bde 0x10d2220cd4b086a)) (q (w 0x104c50d4435880a 0x113e44a83e71126 0x113c4fd876f1ad5 0x113e1e783e71126) (w 0x224c20284411ad5 0x11ee05f824c8883 0x11ec4408bd70499 0x2e846c284ab01c6))) (q (q (w 0x2e446da8aaf081e 0xf9c53084410286 0xf3c449844f09a2 0x2fb47a091328287) (w 0x2e440a185310e16 0xf9c22784d10736 0x2f541264143879e 0x22540a18a1a879f)) (q (w 0x110621187468287 0x289c216444f89a2 0x11ec57e8d2088f7 0x11ee2f7854b0a4a) (w 0xffc0008d6907b9 0x17bc23d841f179a 0x11ee1f381431126 0x11f600086e51109))))) (q (q (q (q (w 0x2fec23e8c611219 0xf9c449814308f6 0x225223dc7110287 0x50a252c47b1436) (w 0xa7c1ee44bf8e2a 0x224c6a18af71db6 0x425283e70286 0x20a1c47b097e)) (q (w 0xd8c44243dd8dca 0x2cb4388889e88f7 0x220c18e8719112e 0x1b9403c8001094b) (w 0x221c44481431132 0x2f3225fc88508f6 0x83c10444c19f22 0x1dac44f44bf897e))) (q (q (w 0x1c64388888b112e 0x221c0a188991792 0x12946e6887d111e 0x1bc0d986e50002) (w 0x221425f81c900e2 0x2423d88871112 0x225a252c1431132 0x76c447808f06b2)) (q (w 0x220c5dc84bd110a 0x2fc05e88571116 0x22642528091015a 0x11ec44388890286) (w 0x354c5eb8880894b 0x221437280550002 0xf9c23d84a5110e 0x129608d854e88f7)))) (q (q (q (w 0x87c42b88930601 0x222423d81ab10fe 0x2f3424483fe897f 0x329c0c48637081e) (w 0x1c6c44743ff8b46 0x3afc445885706ae 0x1c3c36483890ec2 0x11ec43f88930e0e)) (q (w 0x2224443847d097e 0x215a1abc3e70bde 0x6246618ebf0656 0x17bc25883570c56) (w 0x224c388889f07fe 0x11f425f88871112 0x24341f381431132 0x22120a1c71d20de))) (q (q (w 0xfe0a1847b007e 0x2eb20a1c4c1000d 0x13a20bdc09d02f6 0x20624491050102) (w 0x20c4c3351f1d 0x6c412e43579d12 0x1bac44643ff8366 0x16942d38b0e88fb)) (q (w 0x20947528880897f 0xdcc23f44c197fe 0x2214260847c86e7 0x1c1ee447d841e) (w 0x2a6c23e906a87bb 0x26ea23ec2031122 0x11fe534840f0836 0x2512260c47d1111)))))) (q (q (q (q (q (w 0x26da26ec861013a 0xfa272c879013a 0x134425544e9827e 0x536274814c8a27) (w 0x20fa274cc671319 0xd567e58355000e 0x2d040008b13158e 0x6ac10985bb041e)) (q (w 0x15b41aa45158fde 0x147e1078b0306ab 0x6ac1aa900f08f1 0x1fbc10982150b76) (w 0x84c2dd851f041e 0x9421aac7ef0356 0x145228fc2f703fa 0x1e6c4ae435586aa))) (q (q (w 0x216c10d88568a63 0x8c410f887e8437 0xf1c1d9421b8436 0x174c51a45878352) (w 0x85e10b8b5a8b13 0x22c9cb491365 0x1b2c00045058a0a 0x16ee35c80008b2b)) (q (w 0x17ea2e9c5fd0001 0x1adc00045dd8d42 0x17e635880008bbf 0x143a2fdc6b50001) (w 0x1b1c000450f8d42 0x13fe27f80008bfb 0x1442281c5030001 0x142400045118d42)))) (q (q (q (w 0x181635087248a13 0x2ff2304c6c90001 0x1a84690460d8d42 0x185e63080008c23) (w 0x230cc6d50001 0x1a846a1461d949a 0x18ee51380008c43 0x3502223c6a1088d)) (q (w 0x1a84747463d8d42 0x192669780008c8b 0x2325c6a115d1 0x1a8432a464d993e) (w 0x194635090488c9f 0x297232ac6a10db5 0x103400046638d42 0x19963508adc881b))) (q (q (w 0x2003c0070001 0x2f5c00041fd83fa 0x1a3635089348cf7 0x2285c6a10a15) (w 0x1a846fe46939666 0x1a6635086d28d2b 0x2b122a0c5410001 0x1a84495469d8d42)) (q (w 0x1ace3508ab48d63 0x16e2216c42d0001 0x64400045b98d42 0x1ad643780008323) (w 0x2142c2850001 0x1a8408e46b79386 0x26604c8000823b 0x10235ccba30001))))) (q (q (q (q (w 0x1a8404440418d42 0x104e20980008113 0x2020a1c1430001 0x147c00040818d42) (w 0x61aa80008a3f 0x1cc21aacbc3107d 0x27a44f78603078e 0x195c01d8e068d43)) (q (w 0xee061815d0016 0x2ca400f84331d41 0x178c32f87fd1ff2 0x25244aa895312b6) (w 0x250c473894b128a 0x194200fc6e10dca 0x9c41378273120a 0xd740e181c70076))) (q (q (w 0x243c0d782b48caf 0x252c11e88a6856b 0x115c15a85a90b5e 0x1c8c4ad89531292) (w 0x83c33287170e42 0x21841798ac10122 0xd7432b820d016e 0xd8c4748e2502b6)) (q (w 0x2ef44aa42b58076 0x1eec110884b1456 0x256c4a583ef0b52 0xd8c4a089531292) (w 0x1e2c1078b1b02ae 0x2f46e6872106ba 0x195c38b803b058e 0xad45a583110e46)))) (q (q (q (w 0x2ef47f180f88443 0x1eec4ac884b0ad6 0x229c1f78adf0b5e 0x25044a9894912b6) (w 0x55c1108dd90dca 0x2ecc3c5820f1636 0x1c8c38b835d0e42 0x373430a8b4b0622)) (q (w 0x2f4163803b0cae 0x3c843324221856a 0xec6e682bb17b2 0xd7434a80bd1696) (w 0xef40078e7706d2 0xad41638221077e 0x1cf44a246958cae 0x2ffc5ec88611392))) (q (q (w 0x252c1e885a9114e 0x25044a9894912b6 0x83c1d6894311ce 0x2d2c38b87230f16) (w 0x177401d80bd1b9a 0xefc73b835d0e42 0xb1c00786570442 0xd743728695056a)) (q (w 0x16bc1e589ca8077 0xcb40084221833e 0x361c42042b58662 0x195e23d8a9a8797) (w 0xd2475f81431a75 0xc44028915301de 0x3ad4649818f1766 0x2d94031806f08ba))))))) (q (q (q (q (q (q (w 0x201445980b72152 0x44741c78235116a 0xec8aa8657044e 0x5740ab815b041e) (w 0x8c411980148693 0x5741a483071c4e 0x2202119c20f02b6 0x8c448083410aee)) (q (w 0x2414138826f19ee 0x3a941ff8ea71d02 0x30c05e80b7041e 0x46c87e8ea68693) (w 0x447423d856d0a9e 0x2f40618349045a 0x8cc103820b016e 0x366c40340b7841e))) (q (q (w 0x8ce57085e10622 0x2f2487f80731619 0x10427743498192 0x11ac234863d01d6) (w 0x1ce41a489c91246 0x242118bc91bba 0x7b2020c0bd001e 0xbf419f412d825a)) (q (w 0x44b4332433f9c92 0x11762788bee87ff 0x412a23dc84b0e5d 0x1c5c76344ef9c36) (w 0x154c08c46578e26 0x4e427884110a7e 0x1c541d789488a7f 0x1b1e11a847c8d2b)))) (q (q (q (w 0x3162364c8252161 0x1b9449f46cb8972 0x1b56372894a8da7 0x251236dc6e512a9) (w 0x1bc64a9895521c2 0x2ffc7308f1713fd 0x1c3605381f88deb 0x163e200858f1281)) (q (w 0x341c388c7231291 0x1fe43fe86a515ca 0x256c1e885b51cce 0x2e5c45385550e2e) (w 0x252c01d88c70ae6 0x412a352c6650ad6 0x1c661e885b51456 0x2502352c6a51281))) (q (q (w 0x1c5c4ad89550e32 0x22142b5894b0452 0x291c2c788a70ae6 0x1c5c4ad8e67100e) (w 0x15ac442894b0452 0x1a9445385550ae6 0x163e11389408453 0x412a114c2290cc9)) (q (w 0x19942ee86771796 0x1c544a446a592b6 0x255418e8d330e37 0x24fc45385550d4a) (w 0x1a96200822912b6 0x1c764a5856b0cc9 0x1a964ad87130d4a 0x1c6e45385ab0e35))))) (q (q (q (q (w 0x49e0ca812720bd 0x2514392d0cd0d29 0x255409388c7050e 0x29b43b9891907da) (w 0x412c3708311148e 0x1c6c2f08d0f100e 0x8bc3328573110a 0x24fc45383c50aaa)) (q (w 0x1c4c4a984090452 0x49e4ad86a50e3a 0x17864a78d610cc9 0xc8c5de819d04a9) (w 0x212c1d883b3063a 0x1afc35389550e96 0xa6c38c88070ffe 0x31dc3328e670ff2))) (q (q (w 0x253411785b50a3a 0x24fc45383c50aaa 0x1c742f081270452 0x8a62019092824f) (w 0x2182093c1271281 0x9043eb42558dae 0x49e09389c48a3b 0x1786332856b1389)) (q (w 0x1a96207848d1999 0x199235fc15d1389 0x5fc07747198ae6 0x1c6638c89c48e37) (w 0x177404189d311d1 0x37ac1bb872103de 0x2bd465e89448e3b 0x7a4243848d031e)))) (q (q (q (w 0x26947ac41e983de 0x7a41b78f2112aa 0x218461d84010e3a 0x256c4a188e7129a) (w 0x23a20f4c94114da 0x63c0de81f30a2e 0x1ac40f4808703d6 0x29b482581271bd6)) (q (w 0x21a44008b5f100e 0x25244ad86651ac2 0x17844a585550e46 0x1c8400f41e9929e) (w 0x32ec57a8393003f 0x121c249848d010e 0x16a409381e91a12 0x15944a78d612096))) (q (q (w 0x87438b895b0cca 0x252444286e3107a 0x7a62f0894b0e46 0x25045158f5b12a9) (w 0x412c2d483bf0e5e 0x21a43ff884b0cca 0x251425c801e8927 0x120c2dc8af512aa)) (q (w 0x15bc24981e91462 0x16a482586651ac2 0x1b8c41e871712b6 0x252438c8885043a) (w 0x252c2aa894f0e46 0x250200fc8c70bc2 0x163c45341e9863a 0x8ac12a894a843b)))))) (q (q (q (q (q (w 0x9564a0894f045e 0x2502249cdcf1295 0x1bd44a786d714fa 0x9544534517841e) (w 0x87444242558a2e 0x17841cf421d84aa 0x250411a894b0fd2 0x87610e8255110a)) (q (w 0x2c4c43b425580b2 0x8dc118894b110a 0x87443082551282 0x145e047895284ab) (w 0x87443082551b45 0x956290883c843b 0x3a45c48abf12a6 0x14cc25885a30622))) (q (q (w 0x138c4aa883f1d5a 0x256c1e88b130bea 0x231c113888506aa 0x2184107821d042a) (w 0x2504117894b0456 0x301a299c94f114e 0x3c5c05680ed00c6 0x2c4c756883f2066)) (q (w 0x89c442894f06aa 0x83c10a88c7043a 0x8bc4a5822b10c2 0x18e29988a71282) (w 0x12407081791d31 0x221458985f500c6 0x83c10a88c7044e 0x8bc4a5822b10c2)))) (q (q (q (w 0x3e92031c8a71282 0x63c37181798baa 0x38441e89551a92 0x149465a8d1709c6) (w 0x20fc2d183d10a56 0x324c4a2895b1292 0x87410a88c706aa 0x253c117894b041e)) (q (w 0x221411588610092 0xf464538941044e 0x83c1e88b131d59 0x2184117894b06aa) (w 0x89c442894f0456 0xf4610e88a71282 0x3c5c4748e4f0305 0x221410780ad0166))) (q (q (w 0x231c1158861044e 0x18c4538941042a 0x63475f418387a2 0x1244077418d9462) (w 0x18c1e88183031a 0x252c4428861107e 0x250411782270456 0x18e107894f114e)) (q (w 0x37a44a086f514f9 0x60e031820f129e 0x44ba0c6c2e507bd 0x16411b894b1626) (w 0x8ae0c188611282 0x4cc4a986e30c39 0x247c04f86e712a2 0x251441e8f17060e))))) (q (q (q (q (w 0x252419581850962 0x132c21f844b1596 0x25542be8fab0892 0x252c2bb8db50b7e) (w 0x253c4a08059046e 0x18c10e895b041e 0x8ae115818310c2 0x20f44ac841512a1)) (q (w 0x15b42bf84b106ae 0x17cc4a989550bc2 0x252c3d68577225e 0x250411b831b078e) (w 0x63c0f081b5127e 0x8744ad894f040e 0x39cc48f809f1e2e 0x25140c18861041e))) (q (q (w 0x4ac4748033006a 0x3c5c10580630456 0x14844a94033841e 0x16fc25889490266) (w 0x15dc2f885f512aa 0x253c11b831b1296 0x218404f821d12b6 0x2adc183891f0306)) (q (w 0x83c115820702ea 0xcc4a080630366 0xce0c18059128a 0x4c44a781cf190d) (w 0x16601980630456 0x73c02c8aa91b69 0x8ac098820f129e 0x2184249803300c6)))) (q (q (q (w 0x253c58040338306 0x4ce2668a8880b3 0x18c4a78301041e 0x18c6d0886080c7) (w 0x44d2031c033110a 0x37044a54175888e 0xce019888500c6 0x3f3a031c3010265)) (q (w 0x92403141338492 0x13fc0e74063929e 0x24fa0c1c54b0e8e 0x87648481e186ba) (w 0x8ae048803309e2 0xc44195848512a9 0x8ac2a98139168a 0x231c229910b1292))) (q (q (w 0x2e140488b0115ea 0x15a42b1909d098a 0x25043eb818317ba 0x2a2451a86651ac6) (w 0x18c4308033129e 0x8ae601815e8307 0x8f402c82010d49 0x8064a7875b0456)) (q (w 0x8ae0ae83611bb1 0x19cc06b814f1809 0x1f7c26b869b02de 0x1dec4aa83110ece) (w 0x2eb437e8b450ef2 0x1f5c11588c709ba 0x18c43080331282 0x15540c18945110a)))))))) (q (q (q (q (q (q (q (w 0x2a244a78bdd0bc2 0x18c2a982010272 0x15a44a78f4f0306 0x82a06bca890ac6) (w 0x2114477416f847a 0x192425e832b1f0e 0x2514019894f12aa 0x254c22b821c8403)) (q (w 0x13741a689450066 0x2524278818300c6 0x2a242f080d70a0a 0x2441008940843b) (w 0x231c11e816f1a7a 0x14146648949043a 0x60c031886101ae 0x253c7a78a350bc2))) (q (q (w 0x2e4a06bca890ad2 0x12340f589410fae 0xcc11e805906c2 0x231c54081e080b3) (w 0x1f8c5238a6d00b2 0x2f742f080330942 0x10442b4894f1e9e 0x2a2406b8a350852)) (q (w 0x1660c1894508ae 0x8f40b7c3610409 0x276048809d118e 0x1640f0c14f1291) (w 0x151c04e85e112a6 0x2a2451a80d70852 0x18c4308183128a 0x1a02cc5e1069a)))) (q (q (q (w 0x132c04eca890cca 0x17c42fa8db50b7e 0x16206bc23d129e 0x254a02cc0d71626) (w 0x6d449f834d13fa 0xe7c4ad8ccd0066 0x28c426b848d12aa 0x21842bf8be50aea)) (q (w 0x16458284b100c6 0x212206bc94f047a 0xd344a98d1b0722 0x21dc4ad85a30962) (w 0x171c2bc814f1292 0x1c1c35d8fb712aa 0x2c142f88db50892 0x16406b894f047a))) (q (q (w 0x178443b817481af 0x8f402c8b0501ae 0x392c2f84059929e 0x1c1c195816a81af) (w 0x1d8429389550e16 0xcc4a78cb7089e 0x5ea0b5cc910962 0x9fa0baca371652)) (q (w 0x24fa0c1c62b0c62 0x19c44ad8eb91aea 0xeac195891f12aa 0x9d415582a507e2) (w 0x60c38780f90712 0x25140ba87b91056 0x12c44a0824702d6 0x22464888610be2))))) (q (q (q (q (w 0x1994371883d00c6 0x1644638033129e 0x33ea0b5d04b0bc2 0x256c32f8d79078e) (w 0x80601986bb0bfa 0x256a102c1a903c1 0x814069821d873e 0x16446380331282)) (q (w 0x254c031886102d6 0xd740b5893f069a 0x1104544405982d6 0x15ac7324063946a) (w 0xf4831416b946a 0x3b3c1978f76840b 0x564480422b84ea 0x2ffc41288f0845f))) (q (q (w 0x56c70443919d4a 0xf7e372803287a3 0x260220ac2351579 0x105626084151e5e) (w 0x25fa21fc6b9158d 0x261c21f805d80ba 0x2cc04881f1069a 0x25043728941162e)) (q (w 0x53c02e8986887f 0x25040f886e5069a 0x2c5c21f88f1015a 0x1c9c1ff405d8122) (w 0x20f21ffc5dd12aa 0x253c37186651ac2 0x124638a895a887f 0x27c2f28b2b1f0d)))) (q (q (q (w 0x185413b89450976 0x247c01985dd2096 0x124e4ad84090e26 0x255433b8cbb2095) (w 0x10fc2f0894b0972 0x9dc82544a18962 0x13062ee82778dc2 0x135e21f840908c2)) (q (w 0x251426b8af51b05 0x271433284b10942 0x2e142ee44a192b6 0x102453482770846) (w 0xefc41a44d7a096 0x3d1c35686ab1abe 0x1c4c4a98f8108ae 0x25144138ed50476))) (q (q (w 0x1d2c572885509ae 0x179440387fd14da 0x124c43080870942 0x155449f84911292) (w 0x17844a5894f0066 0x10fc093895b123e 0x12464ad8717138a 0x1ff404f879d0049)) (q (w 0x136c2f28861100e 0x25141888cbb0962 0xffc49b89190ce6 0xcc2aa89551fc6) (w 0x247c21f85e11296 0x412c37086650922 0x3c4a012c6e3107a 0xa0c14782f9104a)))))) (q (q (q (q (q (w 0xabc662862b0c4e 0x125c48f831101d6 0x3c54403879d0972 0x18ac31340eb8066) (w 0x3b44a0802d18fe 0xcc0488f130476 0x2502157c4b9092e 0xcc2aa862b18fe)) (q (w 0xa0c0f482f887ff 0x100c07582af0c4e 0x3c54403879d123e 0x5ba075c48d0066) (w 0x127c0488f130476 0x3ac2088c090852 0x10fc09384eb07fe 0x20f42b9904b123e))) (q (q (w 0x125c34486650dc6 0x3c543fe8b290972 0xcc01285e11296 0xb431340eb8aaa) (w 0x3ca0b7c44501de 0x10443138d0d005a 0xb60b780910632 0x25044638f130b2d)) (q (w 0x21c1ff802d0476 0x100c4a188e7129a 0x3c5440384b9092e 0x362016c5550066) (w 0x19a402b807b0c82 0x36c06e8df5087a 0x349c18f8c5b013e 0x2d7c075802d10c2)))) (q (q (q (w 0x20043ce875f1652 0x12e478a88070ffa 0x49c0ea80330aaa 0x10fc23a85e11296) (w 0x15cc3778491123e 0x9433286e3107a 0x37ec71b402da096 0xc7c403862b0f3a)) (q (w 0x24443085d71a4e 0xcc2aa909d09ae 0x10242f0894b129e 0x20f4825891f087e) (w 0x2512012c0250dc6 0x33f2012c025005a 0xcd448c402d8c56 0x1044378871080af))) (q (q (w 0x197c5cf862b0c46 0x1ff459489530bba 0xcc4a289551e2a 0x256c82580570e42) (w 0x4274825407b8e2e 0x1614127807b0176 0x252c4a785550452 0x10fc20484030bc2)) (q (w 0x218203dc719004a 0x12e425d895500ae 0x1ec00f40d9928a 0x6ec0df88e8803f) (w 0x166429f86ca80f7 0x36e78a87fd15ca 0x37622b871312a5 0xcc2d4895b01b6))))) (q (q (q (q (w 0xedc16982be81b7 0x1f8473c86af0766 0x2b943a0879301b6 0x201c3fe813b0e96) (w 0x255425c8f1518ba 0x137405380a300ae 0x239c048909d128a 0x10244a780331286)) (q (w 0x15cc442904b0352 0x231c00f893f138a 0x17844a5843f05e6 0x427202bc0250aaa) (w 0x130c4a288610176 0x256c82289550972 0x28dc25887fd10d2 0x412c02b8a81187e))) (q (q (w 0x253c01985550352 0x10fc20485e11296 0x7c49f88c7004a 0x2ebc06c4057938a) (w 0xc446c840d98962 0xcc38a891912b6 0xcc6c840db887e 0x13dc32f87ec81d7)) (q (w 0x1ffc425880116be 0x1a9c5d3849482df 0x25344a98cab08ca 0xe24430808702de) (w 0xf1c6ba83290656 0x256c07589411b72 0x170c2b9888505e6 0x1ffc425874b024e)))) (q (q (q (w 0x36c4aa8baf128a 0x3642f28807148e 0xcc21f8025138a 0x412c2f0894b0aaa) (w 0x7c49f80571292 0x7e02b89490e2a 0x24c4311802d12a9 0x274c03d85a10a86)) (q (w 0x170c38f89530bba 0x17944008b5f024e 0xcc21f802501b2 0x256c2f0894b0aaa) (w 0x412c00f84810e2a 0x271402b8949087e 0x39cc1b0401f8cca 0x160c1148b6f0472))) (q (q (w 0x154c214904a805b 0x57475481b70d62 0x49c012801f0016 0x193c329807480af) (w 0x23a431180830bba 0x1d6106815b0a8e 0xfc43ae82dd0541 0x9fc19587330866)) (q (w 0x5cc24f891912aa 0x36e40c180750122 0x20045238b2916be 0x12ec2f288070ffa) (w 0x1b848258287128a 0x252c01988e70aaa 0xec49f86ef0812 0x940168573110a))))))) (q (q (q (q (q (q (w 0x15c1b085e1087e 0x49c4a0823b10c2 0x3a94474402d803e 0x49c02b802d060e) (w 0x964e28025003e 0x2402016cf090ec5 0x15e05e80c31d02 0x23c203ad0f711e1)) (q (w 0x2f600a8901046e 0x1d44651837104a1 0x27b206cc333065e 0x2f3c4c740db9fb6) (w 0x21246b740eb98a2 0x15b468b4127948e 0x3e7c2b9827882df 0x1bac36f89c11406))) (q (q (w 0x6de36b8173929e 0x2c40ddd0e91201 0x377c2f141bf8f12 0x10d453590f283ab) (w 0x29a425441e982e6 0x6a459e42378162 0x17d445c42799482 0x3084281840e84ff)) (q (w 0x2ea45c587390bba 0xa1e0b980310c52 0xabe033807103cd 0xafe4e7827912cd) (w 0x19d211bc173046d 0x3ac64d4245848a 0xdc1438e6481d7 0xb4e08b81630072)))) (q (q (q (w 0x11c416ec3571cc9 0xe401b8009095e 0x102428881630062 0x58e08b82d30a1a) (w 0xb4e4368ffb0bc5 0x12bc258845303a9 0x75601880391716 0x75217cc6e90fa5)) (q (w 0xb7c69b432f8b52 0x2345b08ed5057e 0x4e418581d3049e 0x57c0048a7309e2) (w 0x23608b871308a6 0x234c4688ee503a9 0x25fc2e28f9c83a7 0x2d120eac94910d6))) (q (q (w 0xafe04d831b071e 0x227c4ad887b131e 0x224415f89808617 0xc2c197894b10da) (w 0x23420081d303aa 0x298425784b10e26 0x4e40af8a730062 0x14a4204811709e2)) (q (w 0x15241a686110a4a 0x3f6a046c1630a8a 0x2c242f185ad1756 0x74e0b98389052a) (w 0x7564c085ad0bc5 0x250c4a5801712b5 0x2d140e9894d11ce 0x1ee43fe81d50636))))) (q (q (q (q (w 0x2cec0fb84b1146e 0x259a00bc2f30136 0xb4a04dc5e300ee 0x28dc25887fd002e) (w 0x5e17990911676 0x247447685a91449 0x5c20086871202 0x183c30884090e42)) (q (w 0x2d8c220904a802f 0x1c4c7838611002e 0x4e404681590f12 0x15142a4834d022e) (w 0x9cc328401782c6 0x564046c26f04e2 0x5cc0b1834d022e 0x756372895a83a7))) (q (q (w 0x13c430786d5065e 0x45c0e9815f069a 0x74c45c42958e26 0x152400b8b47052a) (w 0x412a00bc71f02c6 0xa5669f81d39c52 0x58c00b85050bba 0xafc6e48276857f)) (q (w 0x14142ee84fd0a92 0xa5213bc01702c6 0x14142ee827708d2 0x75a13bc01702c6) (w 0x185469f8a631842 0xa562a485450e8e 0x23942fd870704ad 0x13fc30a81d70892)))) (q (q (q (w 0x3cec2ef8e2c857f 0x13fc14a8009057e 0x15143a388c7022e 0x3b540b18e6b0a92) (w 0x277c13c8976857f 0x252413c893e8637 0x114c3c4832f8dca 0x38b41758dc9169a)) (q (w 0x37fc82584d50bba 0xbae3088409122a 0x1df2199ce2d0525 0x16dc33180110c36) (w 0xdc1998c990516 0x1fbc197433382e6 0x114c03882450666 0xbac5b180b1095e))) (q (q (w 0x37fc01b815f122a 0x1acc15f84f10272 0x102400b85dd022e 0x152430885250a52) (w 0xbae13b81630a8a 0xcbe10782af0fdd 0x58c2ee82eb03a5 0xbae1ae81d3802e)) (q (w 0xcce1f0807713a9 0x164420084531b91 0x1ff45368ae52122 0x1cfa04dc09b100e) (w 0x25c14e83250792 0x212c67e8bc7177a 0x1ffc8458a6d16be 0x34dc1cf88071002)))))) (q (q (q (q (q (w 0x21ac4b289d90bc6 0x23ec4e889d7139e 0x12c4534809b132a 0x7a427883330e8e) (w 0x3fea04bc17309fe 0xe7c53489df17d6 0x25944ea89d90e8e 0x13fc0f489d7139e)) (q (w 0xafc0e982eb012e 0x15142a4801704ee 0x26e0b9813902c6 0xa764f48a290ed1) (w 0xc7c1db838110c1 0x32a218fc691117a 0xc7c4aa8a130702 0xbec1418e370c56))) (q (q (w 0xa0e0d48bc90122 0x16a4141839f1cd9 0x1e646e48401053a 0x1dec2298aeb16be) (w 0xa0e52082790eee 0x259c2d4839f12ed 0xa0c2298236853b 0x13c404d829d04f2)) (q (w 0xbac04b84ff03d2 0x5c13b82bf03a6 0x4e40b185450a92 0x252c2d48e6c8137) (w 0xf844ea8055073e 0x25c04d84b10882 0x9dc15f81d305d6 0x58c2a28549002e)))) (q (q (q (w 0x43ac20740978272 0x2c411b846300ce 0xf82033c17314d2 0x19c3c4409b80aa) (w 0x240af8097041e 0x74c27f8549022e 0x2e345c5406782c6 0xc45b5409782e6)) (q (w 0x9dc2a481171822 0x13fc0338295002e 0x12a200bc16303a6 0x5cc27e81cf0b36) (w 0x12a4414847080cf 0x11c45e4904a8163 0x2c40e784c509fe 0x3042058c17300ce))) (q (q (w 0x45c058803114c6 0x5c0b185490a8a 0x242439088ec8163 0x23f42298f0f041e) (w 0x13c46078b85094e 0x1f3c04881630a92 0x45c00b80b10062 0x1c4c30041d382e6)) (q (w 0x74c26884c50946 0xc4531825d04e2 0x5c0b18545022e 0x45c04640b18162) (w 0x5c25681cf09fe 0x5cc0b185490162 0x74e3728058811b 0x5642f884d3049a))))) (q (q (q (q (w 0x73c49d84ff011a 0x2c425684af0996 0x5c0b185490a8a 0x199427f408d82e6) (w 0x18c0b981cf0163 0x18e0b18545002e 0x58c046854902f9 0x1a740bb85f0846f)) (q (w 0x73c27e84ff0a4a 0x58c2a28063046e 0x234004815f002e 0x1992031c173022e) (w 0x149c2f881770efa 0x132c0e7893b09fe 0x18c0608dc9095a 0x5c046800902be))) (q (q (w 0x45c0b185450a92 0x104302401782e6 0x1a1c03985dd1b9a 0x152427e8e1517ea) (w 0x73c08b815d0076 0x1060b980170192 0x1c7c01b87231539 0x148c89781611c8a)) (q (w 0x5c06481cf0a4a 0x5cc08b80410a22 0x2fd432c8b6a8083 0x391401b8039061e) (w 0x13fc281912f02c2 0x148c08b80c90082 0x5cc0e78525002e 0x149429185f08083)))) (q (q (q (w 0x44ea031c173039e 0x9040ff8e45069a 0x13fc00b8063098a 0xe40b981cf0a06) (w 0x45c031824102c2 0x5cc0e784ff002e 0x584716858880c7 0x13ba046c5dd022e)) (q (w 0x5742a484af0ca6 0x10408b871f0a22 0x58e00b81ff00c6 0x9040b186bf0119) (w 0x148c29384d10996 0x18c0208017039e 0x149429185f102e6 0x372a020c173039e))) (q (q (w 0x3eac2fa85f3179a 0x5cc08b81610482 0x120c1cf85d880c7 0x149425480670a1e) (w 0x17d42f7823d03fe 0x5c08b85450a92 0x394473240678082 0x10400b806700c6)) (q (w 0x18e37185028083 0x26244ae8b5b131d 0x19e4558981130e 0x34a2046c0411649) (w 0x279420789ef1996 0x8fc37484ff073e 0x29c43dc88550dca 0x1b9427f416382e6))))))))) (q (q (q (q (q (q (q (q (w 0x27a40f4c1e903ff 0x118c03989e702c6 0x15241e88af908d6 0xe3c046883d02ba) (w 0x125c4a589811122 0x114c0208017022e 0x110403682f8811b 0x7fc5c64163895a)) (q (w 0x5742a2854902c6 0x27ac0b98017022e 0x155c270895a82c7 0x2b342c885e50b52) (w 0xeac58341ff8fea 0x21840ff87c107e2 0x12b44a484b109aa 0x23a405f846900e6))) (q (q (w 0x125c0ae85450a92 0x114c00b811709e2 0x1ce4031847083ff 0x39140628039012e) (w 0x58c0ff883d02c2 0x18e0468017022e 0xe404b873916fd 0x5c08b8161018a)) (q (w 0xe3c440409782e6 0x15243858b5911d2 0x1f5c04b815d0a8a 0x5c08b80630712) (w 0x15240f486c080c7 0x27ac0318941002e 0xb72031c0631282 0x45c0b085110072)))) (q (q (q (w 0x18c2358d3f08ce 0x58e5a18c10812f 0x11ac664809702ba 0x5c08b806308ce) (w 0x57408b816280c7 0x1e2a04bc545002e 0x38b422483490d3e 0x17742ef416391ca)) (q (w 0x26fa0b1c44102c6 0x39b40f4cbc71006 0x11248018a2d0d26 0x412c51a84b114d2) (w 0x103c6e684ad02e6 0x2754505904b09fe 0x118c03981630f66 0x2fc234846b00e2))) (q (q (w 0x5742a28549012e 0x2340208017022e 0x2da2031c17300c6 0x31401b8e65050e) (w 0x5847228039002e 0x1432039c063022e 0xb72046c40908be 0xe403984670a22)) (q (w 0x45c0318161006e 0x45c235901a806f 0xdc0ab883d02aa 0x1c2c5444063802e) (w 0x149c664820902ee 0x11c403880bf0a1a 0x5c01b8157011a 0x406a031c063022e))))) (q (q (q (q (w 0x55441e806308d2 0x5c08b803702ae 0x12bc0188e1a806f 0x15245fa8e2c80c7) (w 0x1b8c825883d02ba 0x5c0a7871f0bba 0x8e41834071806e 0x12ac2588d8a80e7)) (q (w 0x23a42d4865f017e 0xe7c4a5895512b6 0x2bbc37589391946 0x149c217834d150e) (w 0x20f4288850d080a 0x5c08b85490072 0x1c466480370082 0xc405f82608073))) (q (q (w 0x2fd408b8063095e 0xc600b80370072 0xc601881171821 0xdc01c80bf095d) (w 0x3142574063802e 0xdc00b80630062 0x13fc59340318072 0x1bac37484790fa6)) (q (w 0x45c87f82610dca 0x5cc0188033002e 0xdc0ae89ea806f 0xde0188033002e) (w 0x11fc49d8529055d 0x1ce44198415099e 0x39142a484af095a 0x2fc018820f0082)))) (q (q (q (w 0xde0b98017006e 0x5c01b815713d5 0x7a200bc0310066 0x159c53240318986) (w 0x256a01bc1730a8e 0x252c4a4893f06a6 0x16ea01cc8c70066 0x1a020c34d054e)) (q (w 0x5cc20740638a1e 0x2360b98af680e3 0x73a04bc173149d 0x5cc53f411782e6) (w 0x5860b98bdc82ab 0x29920b1c17317f5 0x5cc647417782e6 0x7a60b98be4839f))) (q (q (w 0x4a0ffc1731901 0x5cc008401382e6 0x360b9800c8023 0x3582104c17317a1) (w 0x5cc69e423782e6 0x9de0b98d38847f 0x170213cc1731461 0x5cc2c0428382e6)) (q (w 0xa560b98dd4850f 0x383a14ec1731a59 0x5cc6ce42a782e6 0xafe0b98aa4855f) (w 0x2e3216ec1731d7d 0x5cc42f42eb82e6 0xbee0b9896285f3 0x2c12183c173107d)))))) (q (q (q (q (q (w 0x5cc6f4430f82e6 0xc960b98f6e863f 0x43ea199c1730ca1 0x5cc685434982e6) (w 0xe060b98bcc86af 0x36d21d5c1731e9d 0x5cc3e143b782e6 0xf460b987048793)) (q (w 0x1f921ffc173102d 0x5cc787440f82e6 0x10d60b98a14885f 0x2c9a21ec1731ea5) (w 0x5cc3a9443f82e6 0xb360b982cc8883 0x1142222c1730999 0x5cc180444982e6))) (q (q (w 0x10b60b9842c8603 0x9421cbc173072d 0x5cc142425182e6 0xc9e0b98326850b) (w 0x32fa0c0c1730301 0x5cc3e3445182e6 0xd560b9835488bf 0x222209c1730825)) (q (w 0x5cc0a1408982e6 0x11960b9851e8287 0xad2233c1731f6d 0x5cc09942b582e6) (w 0x35e0b980d68267 0x362016c1730059 0xcb40c940d982e6 0x32dc00b8fc082e7)))) (q (q (q (w 0xd8c01e895e8327 0x11d611b819288e3 0xfdc2ce447f926e 0xd344cd43f987f2) (w 0x124e2b581928923 0xfe21b2c36502c1 0x268c4ca8c2f103a 0xd341cf814f1336)) (q (w 0x11c44ce83fb07ee 0x30bc24843f98dca 0x12c424d87dd176e 0xfdc1fa80071922) (w 0x2644238899d07f6 0x15ac1cf89a30326 0x268437286eb1326 0x265c37489990dbe))) (q (q (w 0x250c372814f07f2 0xfde39a8d6e87eb 0xfe60c9827915e9 0x108c0c9856302ed) (w 0x11c62a18eea87f7 0x69e05181a703e9 0x12461fa813b1ebd 0x3ef2250c2dd1921)) (q (w 0x3f4011843300be 0x42641ad8319187e 0x8e1fa84b90152 0x263a02fc6e90065) (w 0xb742fb40fd8446 0x1f3c70a839c86b7 0xb121cec09111ea 0x2bb433542c584ea))))) (q (q (q (q (w 0x7ca251c3ad219e 0x86446544a795da 0x86610d888910ca 0x221a10dca5717b5) (w 0x291c27983f1173a 0x287a254c869100e 0x139c30644ab873e 0x2da45e444c59862)) (q (w 0x64c2b986628997 0x20c41588186899b 0xac6095856d048e 0x40a0edc1db12a9) (w 0x1d2c1f783ed0536 0x19ec4e344cf948e 0xeda26bc6eb00ca 0x3a8c50944db8afa))) (q (q (w 0x15cc33d44eb9366 0x13be0f882570dca 0x135a281c9552062 0x2b446ba450d8dca) (w 0x83c752450f8b52 0x1b944e384d70a23 0x309226bc9550dd6 0x2554372906d0a12)) (q (w 0x147e4aa902f02b6 0x147c4f490830a19 0x135e28184d712aa 0x255426b836312e1) (w 0x35c0a185f089af 0x41b44e3856b061e 0x15b42a741438dd6 0xc3e4e381530a12)))) (q (q (q (w 0x114606b84db08a1 0x308a0a1c14312a9 0xd7426dc9710c0e 0x26244aa839f143e) (w 0x76c0a182471132 0x11420a1c4d711b6 0x1b6c0a14451848e 0x100c225842e8287)) (q (w 0x13e41882b1009e 0xac621785c90be5 0x276400084ed0955 0x50c45d84d703b6) (w 0x1242187c6db061e 0x3ff2201c1f3034e 0x3ffc4aa8095073e 0x50c18788991312))) (q (q (w 0x1b6c0ed84d711b6 0x76e111853c8287 0x1d0a187c3f50e81 0xfd43e544ab87ea) (w 0x140e1fa8b0e89af 0x1e0a286c3f50fa1 0xfd439b451f87ea 0x148e1fa873a8a43)) (q (w 0x36ca02dc3f500b5 0xfd46d6453387ea 0x9a61fa82688a7f 0x69222dc3f508b5) (w 0xfd45c041a587ea 0x6861fa81a08a8b 0x822a3c3f50cd9 0xfd41f1402187ea))))))) (q (q (q (q (q (q (w 0x15261fa856087c7 0x12fa055c3f50155 0xfd417844bf87ea 0xb7e0f882de85e3) (w 0x3a4a1fac5db0d8d 0x119c22f406380c6 0xa4e3ac829288cf 0xa122b0c6890d15)) (q (w 0x1ac4624428589a2 0x242c4b745778326 0x15e64ae897112ee 0x15f63c485cf0425) (w 0x6aa148c2750521 0x83c3f782130892 0x1606825814e8893 0x160e06084691792))) (q (q (w 0x24fc4ad8da910c1 0x16164aa89531282 0x229c4ad82171295 0x20f210bc953127e) (w 0x160e2c1858998ea 0x13022c7c3f92095 0x53c2c184fd0e3e 0x13042c785a08983)) (q (w 0x13062c48469029e 0x1a42c08bc90b11 0x2382234c4690982 0xaba07ec9ef01fa) (w 0x135c40a44c1818e 0x160e370834c89af 0x256c56480b700f1 0x2de0e38977131e)))) (q (q (q (w 0x71e31880d90989 0xb4614d82d1195d 0x43fa262c5210e7d 0x88c46445899e3a) (w 0x197c7fc458f92ba 0x16a456d8a808b2f 0xb3c1488a9c8b37 0x190c2b98d348523)) (q (w 0xa82167c40702b2 0xfc478a835f0872 0xd7e3dc87fd07de 0x328a2cecaad0e51) (w 0x25122d6c919046e 0xce431a45b78dca 0x1ed413283d28b73 0x16a42d383e305e2))) (q (q (w 0x1e1c2814265827a 0x127c24e841908aa 0x9942f187fd1652 0x5a41f883ed0646) (w 0x69c54081f7027a 0x15742ac8a4714da 0x317a09ec4b91af6 0xca4191862f0a8e)) (q (w 0x1a3c16d835e84cb 0x1ee413283ef0d22 0x7d420c8a370006 0x16a42c687871022) (w 0xb8c2f185030a3e 0x20dc24f849d1d46 0x156409e87e3100e 0x1a3a001c4b90aba))))) (q (q (q (q (w 0x1f8c41b8ea10a8e 0x5a452083d2827b 0x29b41f783f1072a 0x7ca09ec13d148e) (w 0x18bc0d186910eea 0x98c13384910956 0x1ed44088419027a 0x12fc1f1851f0f0e)) (q (w 0x15642d485ab0b4e 0x29c05184b90aba 0x2b9c22c413d8006 0x4243bc41f58bc6) (w 0x16a42ce4109824a 0x3b3c258895b0cba 0x1aec155839b0ce2 0x3f8c651875101f2))) (q (q (w 0x6a44ae412592aa 0x148c814426392fe 0x2a0452080a704cb 0x54c1174267834e) (w 0x564021827c845f 0xb6e36f8a7484fb 0x3332171cea50d91 0x22ea1e9c5630756)) (q (w 0x153a1f1c875044a 0x3fba09bc1372206 0xdc0c944198ae6 0x5640234037857e) (w 0x107c03840478ae2 0x15cc12b803288ab 0x154a22cc1f10752 0x82a248c5510d62)))) (q (q (q (w 0x1166107815d08b2 0x8fc481805d07c5 0x20cc00381b5007e 0x20945d2820b040e) (w 0x11640ae800b041e 0x261c25e808e80bb 0x2574432898912fe 0x23e7a68091162e)) (q (w 0x219c435879710e5 0x3d34047823110c6 0x30c01f823f0802 0x82c41980070122) (w 0x2c1078825174a 0x63c02e845902ba 0x154c282834d00bb 0x81c1ef815d0852))) (q (q (w 0x1542047c15d041e 0x15ac32a40c382ba 0x2cc01a88330186 0x574105808f08b2) (w 0x8944554035841e 0x81a047ce7f10ca 0x574107834d00ba 0xd601a814f006a)) (q (w 0x2dda02ec3010431 0x214038800d0842 0xea4077400d810e 0x2ce10785e8810b) (w 0x1e242fb8407076d 0x2ce01a820f0166 0x17dc1db80450109 0x83c05988b90432)))))) (q (q (q (q (q (w 0x83c13f4045806a 0x78c0234085806a 0x32023c5f7076e 0x9f40c581850262) (w 0x56402387890086 0xd41078045010a 0x5640218136801b 0x83c00681ab0426)) (q (w 0x259a006c0350016 0x1b7c01940458b1e 0x2162b9804794ea 0xd400680b38ada) (w 0x22e402e81aa801b 0x3601a800d00bb 0x84c2b683b70be1 0xd410782190f12))) (q (q (w 0x1542061c00d0896 0x10c45c82dd0ac6 0xd4017802b0186 0x2c463d402b801a) (w 0x86422282dd0ac6 0x3401a820f0356 0xedc031854c805f 0x4c408b85f10b7e)) (q (w 0x5640c2800d0016 0xac107802f0ada 0xbc0ac856d026e 0x2e015800b041e) (w 0x34d4006c05f02cd 0xd400588b902b2 0xd400588b9010a 0xae1ef814e8017)))) (q (q (q (w 0x9140f5812f0319 0x13bc480402f80fa 0x1d201ac4150016 0x2c019803509de) (w 0x2b41054035882a 0x10540ab822d006a 0x1b9435b4035841e 0x83c17180348087)) (q (w 0x8d4021847c80bf 0xd4019820f0722 0xfd4360404380be 0x17c021807582ae) (w 0x26a021c03517fe 0x1d202fc033064e 0x14202fc05f17fe 0x14607780f1055a))) (q (q (w 0x1a042c1b306e5 0x1d404280b187be 0xe4203ac20f02ae 0x21601a820f07ea) (w 0x1a02061c1b11251 0xe7c2398495007a 0x30c1388033069a 0x2c0fd820f010e)) (q (w 0x23b4019802b0dca 0x7ec10780870186 0x2141ee805f0016 0x10c02f80750066) (w 0x2e0a042c0350056 0x30e10788ed0186 0xc74596839f1239 0x196c7b68c570802))))) (q (q (q (q (w 0x9c413787fb07ea 0x23c4130825d04e6 0x3a940fd80330016 0xf4424580c307be) (w 0x21c04284890902 0x1d40fd800b041e 0xd4015804300be 0x304c3728508810b)) (q (w 0x26a061c03300e2 0xfd414e8071083e 0xcc00580c311e2 0x10c02f807503f6) (w 0xb8c04280350056 0x2f2021c035041e 0x20ca02fc00b0a22 0x10c02f81b31566))) (q (q (w 0xeda01ac035041e 0x35c2f880070c7a 0x1c202fc1610087 0x55c0b78a990a4a) (w 0x216047803e80eb 0x5842f8805f00ea 0x1b64003405f841e 0x23e107842e80eb)) (q (w 0x15b40d9808307a5 0x20c89188f08107 0x3a942fb856d07ce 0x20e005820f0b96) (w 0x2ac4103806917c5 0x1a6042815702de 0x20c0474085841e 0x3841f54083810a)))) (q (q (q (w 0x389c2b68b6f1562 0x9cc1378231007e 0x3a9400588f1002a 0x8fc4b54015841e) (w 0x172c02f408596de 0x2c2c79a8061010a 0x20c10780150366 0xd4015820f00d2)) (q (w 0x12413983a6802b 0x14a462a8501030e 0x32b400582dd1a2e 0x17d40ab856d041e) (w 0x100202fc20f0ada 0x1c2f940619f52 0x89c6194069841e 0x15ac64383ab172a))) (q (q (w 0x17c01f8cb300d2 0x584243805080d3 0x17d4005820f0ad2 0x83c03480b90a36) (w 0x1114086406980be 0x9bc01982272076 0x83c478827304e2 0x56c5a840838016)) (q (w 0x58401f82dd0106 0xac02f806909b2 0x2cb202fc015006a 0xf742f84069863a) (w 0x584019802b041e 0x20e01a801509b2 0x15a40b0807f00a1 0x2b40058bf90bea)))))))) (q (q (q (q (q (q (w 0x134c0414051841e 0xd400a805f00a2 0xd618081aa802b 0x5418083df0001) (w 0xac107804280a3 0x14410c82130ada 0x2b4c2c84043802a 0x115c3ee8b2f17de)) (q (w 0xf6400840519d42 0x15cc16d405f87b6 0x4c4122407f9172 0x2161ac80328107) (w 0x1c3439883290a89 0x180c4f4837b0572 0xecc1da89e111a6 0xf422b83c71896))) (q (q (w 0x162c5de88da811f 0x6ec029808f0352 0x212c2a7813902a6 0x13c4536874b165e) (w 0x1443f187dd007a 0x1fc04287db1d42 0x22e425880fd078e 0x11b4015826b008a)) (q (w 0x2c20880150086 0x21601983af0066 0x54021807f0065 0x23e27f854a80ff) (w 0xf401940ad8dca 0x3a430d8f108173 0xd343ed40bd856a 0x79c0c7859908ae)))) (q (q (q (w 0x2bc05e80ed02e2 0x1f423688b9041e 0x3daa061c7890fde 0x35e46d8ad319a6) (w 0x1ee454a837b0b0d 0x1ddc51b831d15d6 0xca439f40e198ca 0x1f6c35085210572)) (q (w 0xd341bd8345068e 0x1d2c3868587076a 0x100406187f714da 0x23fc4f089e901c2) (w 0xf1c06b82230352 0x1b7c1d78a7501fa 0x9ac258861100c6 0x14c019846d0056))) (q (q (w 0x11400581bb0172 0x152c27885510272 0x21400a804300fe 0x21403f8033015a) (w 0x14c0a9855080a7 0x10c45c808500fe 0x12940f34053802a 0x28cc07280710912)) (q (w 0x4ac0a9820f1062 0x1f6c35a8a0880c7 0x12c42088b95069a 0x2604236826b008a) (w 0x15cc02988cb0056 0x154c00a80431172 0x9e424681e70236 0x54c0958063012e))))) (q (q (q (q (w 0x1e243f788b9041e 0x2c82031c0150086 0x10c45c857300a6 0xe7c07e407f802a) (w 0xd343ed8a090b52 0x11425884111682 0xac4c0846d04d6 0x5402180531196)) (q (w 0xd3466987da810b 0x3b40b881cd077e 0x7e42008091017a 0x1f843fb8a6d18ca) (w 0x2c841d780fd0b52 0x11b41358045041e 0x262446582631302 0x6ec03e805307a2))) (q (q (w 0x1e243f7800b00c6 0x5402188b90066 0x154409c802b000e 0x21403f854b09e2) (w 0xac03f80850c22 0x2de43048b2080c7 0x159c1ef800709fe 0x22e43f7805300c6)) (q (w 0x10e00a802b0086 0x64c02280550065 0x1e2445c84c9012e 0x102029c043002a) (w 0x84a020c4ff0c12 0x14c269821908a2 0x152a021c0150086 0x5e5e2841b002e)))) (q (q (q (w 0x84c2b685f7076e 0x14e10782190f12 0x18e28a82151865 0x5c22683b70002) (w 0x54021820f0bee 0x21605d840080ff 0x1fe00a807f0fe1 0x5403f856d0fe1)) (q (w 0x1fc01a88b880ff 0xd6021801500a6 0x1fc2029c01500b9 0x15b42fb407f802a) (w 0x14c32a800700fe 0x10c015820f006a 0x36090800c806b 0x153c038811b2045))) (q (q (w 0x14e0a9812b16a6 0x3cc0778bf3005d 0x83c021800c805f 0xba006c035002a) (w 0xfe4058402f80fa 0x2d4c01580710906 0x15c45194035801a 0xd4059805280ff)) (q (w 0x54c00a820f00fe 0x15b402740358256 0x2c10780350f12 0x54c2f68153002a) (w 0x18c2264035802a 0x17dc00386210112 0x54015820f0242 0x13e00681930086)))))) (q (q (q (q (w 0x3401581930161 0x18e615808e80a7 0x1ebc03fc3350801 0x125432e867f0113) (w 0xdb40c3806300e2 0x17c008845706ea 0x12402582e50fb6 0xefc07780f1069a)) (q (w 0xcbc0e6818f17e6 0x114021820f03ce 0x64c236802b04d6 0xd40dd807d001a) (w 0x13c3c487ef0016 0x18e1ef8053002a 0x5c401983af005d 0x6ec0158043041e))) (q (q (w 0x14c3c4800b006a 0x5402787ef00c6 0x3cc155818a805f 0x17fc078408f8092) (w 0x17c008818d05da 0x154420f8071011e 0x34021820f005e 0x2c01a81bb00fa)) (q (w 0x4c409780530f12 0x5402787ef00c6 0x1c41748dec805f 0x3c4024804b0022) (w 0xbc60a8bf301de 0x14c031812f0262 0x1fbc3c481bb00fa 0xac005820f009e)))) (q (q (q (w 0x4601a8043002a 0x30540f78bf30e35 0xbe3c487ef041e 0xbc17c83f900e9) (w 0xac2b8800d0086 0x6ec03e857314ea 0x1e243f7800b006a 0xbe00a80110ada)) (q (w 0x1f6c32e83111035 0x1c1a6849508ee 0x2fcc23684010db2 0x2440df806d015e) (w 0xac13580450086 0x29d42b3857100e2 0xd40dd807d0ae6 0x15b43c487ef0016))) (w 0x25c0150022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,86871888511009),(1,89804983590398458986859733795285542989484440774975502),(2,297137347494770285183347638311),(3,995415378846400626),(5,14429511713),(6,126458267123745),(8,972895729495515169),(9,98967590600851),(10,118209983537185),(11,1013428677844263113),(12,6775072593529606585026371066912782),(15,119307615756342),(16,8782530966035846037480816169443342),(17,153825078034754829045910159355506726273055),(18,14563565622),(19,127242025229758921382625287),(20,1121523315909451977),(21,1794081),(22,1049437680969285774),(23,968377286461169697),(24,309519165923789312967666040849),(25,442401),(26,968376184734900257),(27,1040449725315358862),(28,623989487689348250317785317398),(29,118210050777247),(30,16173719607),(31,123709487775768),(32,9187514494833447551090),(33,118211527262241),(34,1008908581716049953),(35,136354475524129),(37,968376184734867489),(38,11806208973589243486237),(40,343041848662144463806124594928179883851835),(42,15435522103),(43,8264929562377642434593),(44,15100780598),(45,55497419007053436558229603100800909382),(46,118208104431649),(47,1139514620849135755),(48,1085460979356147758),(50,977368534273679392),(51,5111761502069503355922785470251040),(52,37783101309038718284652591),(53,5111746643766496111482519551737903),(56,14228750536),(57,788217356501590155),(59,27808651527885493341773846),(60,788217349924118560),(61,986374640459890742),(63,132503030603822),(64,5050914270538354700687120524247155),(65,66498779098929819039178891),(66,113809185431598),(68,4888498989081505536464676782039066),(70,139103322218696),(74,2398346975798534291481),(75,119311441690777),(76,9187564043225575850098),(77,15436562487),(78,136354274689230),(85,193132550029904561722414415878),(90,1040445877024596103),(91,9297947230505981272188),(104,1121528813870080169),(105,309517350985362219609727647761),(108,9187564043225642967215),(109,9298276029017134923869),(110,1139460738806014006),(111,9298212941231439978587),(115,66498631664601462463430801),(117,138550948626493),(124,1121523865060966552),(125,37782879876059936313393181),(129,52174511276858908223245567086349860904),(130,86441553675610017862246425),(132,710602367484690443780088840211),(138,8458787380978076171463203540525082),(140,14362820694),(142,116010557792371),(144,1121520016703488160),(145,132503030833198),(146,41376907140259990364958654236685942816),(147,8783303496237146274366720655712288),(148,309512515282083774287235506190),(150,66497856869814173953056908),(153,123709554925713),(154,792357796324364807038459904032),(158,735682425572544176020687286822174360813977407936511860761),(160,117658348617751),(161,131956496031856),(166,1013393482733314071),(167,1794162),(168,8892118861434395500689),(170,968386083359498375),(176,123709622509772),(177,132506252378321),(181,15436882137),(182,616567892008618259864667684896),(185,8707705472140105195665),(186,1022603762376443580140264611857),(187,977397681265098894),(188,2535583484940964884589920981008410),(189,6775032974612055878588697816588305),(190,7674777888649368551563),(192,1085491219147202705),(193,111230362932560312025612342),(196,1085495067438080145),(200,571996912696964135681015406706),(201,127008090284239),(205,927828394320977935),(208,14351832620417824284678),(210,14351814606019314769930),(211,10551947481160811274251),(214,14056981969858187427872),(215,29319845682389374684241934),(219,139103321661585),(221,8264852994036614610977),(224,707150362641645626),(226,6775032974612055878588697816588302),(227,41875732783973081929155758403452272755),(231,75264635363109005894017224),(233,15100780659),(234,16912449651),(235,69823399137573463825432678),(236,34458075608697675058839570),(237,37782510941182860571664415),(238,981868287690530839),(240,7651147830),(244,136904298930380),(250,1282428977981034861928598644399261375155879942),(254,9187564043225642999922),(255,76171514199766513923891408),(256,5050926616387071076996054195290160),(257,1008889889078911009),(258,136355616604215),(260,76171514199766512648708300),(264,309519165923766788373600247825),(267,5111746643765315294641683496878111),(268,86871620321313),(269,5111761497232397998807281349951518),(270,8322433078),(272,940939013525403961419945697309),(276,1117015867454496920),(277,9187564045975429071021),(278,123155772473377),(279,8265109703064537874528),(281,29079742750146929419105613692732178458),(283,136903762043084),(287,1085491220020125856),(290,66496713050082214595928203),(296,9187564043223227007144),(297,166029410197518),(298,1925334),(299,16643448862),(300,86745039536134485736423450),(301,91819019944070),(302,94018043199622),(303,75264192488111803278229655),(304,124804368777350),(305,981886977643372571),(306,212942008510136900825406062598),(307,389298149470488493894053819065873750753298),(308,155186539809358292502740654338078587346978),(309,1008926173902356513),(310,14905419600110310195234),(312,95117554827398),(313,99515601338502),(315,1085491220020101280),(320,194621209362531),(321,121510733349021),(322,75264524637605817912795250),(323,136903761952921),(324,10847144912192706764806),(327,95668787273862),(328,579425458483162829202853544070),(329,9298244509314349064326),(330,9187564045425740357849),(332,1044962122311016622),(335,9335174030110903435477),(336,297137347494716231541116469282),(339,968387731083485319),(343,968387729405624455),(344,1139534415212970144),(345,131957033476281),(349,1013406134097363089),(351,1040449725315334286),(354,1058472368081854637),(357,129204093018158),(358,9187564045425673248975),(359,72544146400065821831536775),(360,282280554205729115229970063378),(361,871585958248666644077842006032),(362,111234457600773039487164461),(363,4685546137609459657244784793755707),(364,64475265903537215234865257122017591328),(366,123709286916241),(367,981886983817388059),(368,539789010548616072404778049552),(369,67707778719034290981707872),(371,309512515282083773737479692314),(373,132505379938511),(375,10551803340134145040398),(376,16617317561419300461217300369379508230),(378,11142342363015744405542),(379,1121528813870252205),(381,9187491980133442781341),(384,123709487816849),(387,123709823328401),(389,623967724294197779880613240854),(390,8892267506061763010702),(391,1823976541990764550),(394,75264524642109967228846253),(396,34155733468823776454246414),(397,5111707018196975146580953457221654),(399,123705595469969),(402,98967590625448),(407,67707963380129261694312481),(409,98967590600819),(414,8634058125027579355278),(415,623997044324487282064853688491),(420,9187491979034602627275),(422,1925234),(424,75264524642109966758838415),(425,309514329630138465305336471574),(426,123709756219537),(427,8892375602350840471697),(428,1925175),(429,8302025743848803926161),(430,1532018),(431,4594116865210905763658227894359473756846702624),(432,716158662817660982),(433,1531959),(434,8670983143871089336518),(435,128150416794022560659816468),(448,123709890977992),(450,34155069282441135797829663),(451,10551893411576533925905),(456,7932820615057198161984),(457,75264487699076176057335889),(459,8523413693780991525032),(460,76171514199764861837590708),(461,1121528812863619241),(462,7600770207383070752783),(463,2072690),(468,118761685377159),(471,2072631),(475,123709890822301),(484,1121498023584948377),(485,37782326473739374294351901),(486,842260552030011537),(487,515045625707156075652431675536),(488,132505379938449),(495,942113),(496,15436562490),(500,4564002723181297032928555589623839),(505,4888575735318684794046332956573725),(507,517287690242628605853346771535619414253600),(509,1040455223410811022),(510,8486475169637500330190),(511,1139534415279677585),(512,1425454),(513,8296213657101981575848109505986585),(517,571966081251154743316013768764),(518,75264487744117670493724786),(519,1013430876665798801),(521,72846267147486191104483442),(523,309520072839559989372977274906),(524,1139547609352282265),(526,5111761502069281994995005567393822),(534,8892371096552592826482),(538,75264118786712700137881800),(539,1085491220019667089),(542,98967590600871),(543,8523413693781327339694),(544,1085495068377948360),(546,1121520013012082833),(547,1135044009322422387),(548,932341340737601569),(551,8892371098751481864399),(552,123708950945945),(554,1040449725651321031),(557,2535581007247792759326507889188896),(558,104579868404599722252656671),(559,1121528813467697312),(562,75264524642104469267742834),(563,1121528813467205789),(564,14698537099),(566,1008919576832491553),(568,65894464010804413272228039),(570,1121523315238363340),(572,14362001441),(573,1878069771338743868),(574,1008889883777048600),(575,1121528813870309583),(578,596757829619378413292138127536),(584,8043748798918967836787),(585,1121523315909517519),(592,9187491979584224264337),(593,4421956529798799172582221770121238),(595,18136064199188913963876374),(596,3772904557833664395641168400351264),(597,1841990940500246534),(602,12987052816778052313120),(603,940906974040123966614305194043),(607,14315123814493904920648),(608,968387731083411591),(610,247603725516224686323537100806),(613,579425761895389517357620773002),(614,72544072590571531473723507),(615,71946777714161043026866710741162213408),(619,1625854446699905096),(621,4868318102953192130084776423186457),(622,927820691699654671),(623,37782916774041237999403034),(624,1139547611097399374),(626,9150512881256066441231),(627,1008923428546789520),(628,1116979579208007713),(629,827016490425814930981164548110),(630,5829734127279257419805),(633,309514329630174497402702397472),(635,111225787599529900205940815),(637,12470512451469814947858),(639,118211795902578),(644,118211661160562),(645,569518312498392242719450267763),(646,1837523629186318408),(647,309514329630138468605683499040),(649,1085491219147604110),(651,4746309176523072062011986095235086),(654,1117016413451837497),(656,1751918947952836614),(662,75264524642103368145567896),(664,623994323983066660776659091520),(665,14942272545964605792262),(666,34155991763780352463994912),(669,1950076232918024206),(670,37782510941182860168790047),(671,15089702383366206349318),(672,623997044324487282061497999474),(676,297135835857889432578000748568),(683,9150301215920327696438),(688,111230473617463475878625327),(699,69823509831548701609443443),(700,5111761502068100979982040536834080),(702,1085454381278830623),(704,1884379),(705,1925223),(706,623994323982922511496608399392),(707,94905288935630121780789279),(708,512560072930688757814973808778),(713,8855364976076176875535),(714,136905640812658),(715,309519165923820841466545692704),(717,309514329630138465305336471566),(719,75264524651106718908276895),(726,9187577559523090161840),(731,13825368142),(732,1085494517749325969),(734,14362820723),(744,16644915306),(745,129208120270962),(746,309519165923766794971609792538),(750,15705333875),(751,15235440754),(755,712762),(757,240188176272882659873069162527),(764,16443531378),(765,134705409843314),(770,1135035763589070963),(772,136905641074802),(773,932341340871843987),(774,9298280537014675341427),(775,14630674522),(776,8043753311868605218931),(777,2072806),(779,9187564043225643262066),(780,9187564043226247241842),(790,34155069282443883503108113),(793,309519165923793816569373777949),(797,986407080079966322),(798,981902930294153331),(799,70730646931628243079741599),(802,9187519000082476769395),(805,9298280537015010918515),(806,71032952232058840738758770),(811,1139507474493440166),(818,2031731),(823,8855419053355559501905),(824,9335174030110903435433),(829,972895727683526770),(830,9187564043226247192749),(832,1135039063399415980),(833,344407132494860755771806254874387484573848),(834,594281946773462707135102500895),(838,76171514199764863649734771),(842,2072666),(843,1085496168627806416),(844,1135041810433212531),(852,517286689366230118061172669833153459150879),(857,1103501769634365555),(859,968391028141899890),(862,309521584070576447957808676896),(865,240188176272918688670088126495),(866,1035945575932190859),(869,34155733468823776722993184),(871,8560329705974331482318),(873,12483190842),(874,15033327712),(877,16107069552),(886,14462787848422581518390),(888,827016490425814922734827257910),(892,36574175444396339576037408),(895,1020099166546597742856454406176),(897,981886976972283931),(914,626431815980846656745510273053),(921,13577312604387052888081),(924,113813212414094),(927,14315123789751604543522),(930,123616834470152191827386402),(933,3547451),(936,1121528813870317752),(938,27808651491859996669722653),(941,118211594018951),(950,2535585955985303143781221217329166),(953,3547421),(958,1121530462063755417),(959,1950141653927059470),(960,932332544376094855),(963,3187015),(964,123155906691105),(965,788217906391629963),(966,3219811),(970,19647258394225192422604814),(973,623994323983066660774645071931),(974,3547439),(981,3383611),(985,15705358442),(999,711649014735487006),(1003,16644243513),(1005,1053965468711075873),(1007,3481935),(1008,12765561280206010277919),(1015,123155906789409),(1021,1080944184179867760),(1029,1053922586415644778),(1033,3579064710499651502097),(1036,1085494517279613073),(1042,968361891486376071),(1052,1121528812326477993),(1054,1753174),(1061,3416445),(1070,34156139261156903793066016),(1076,12987070831177367224352),(1106,9298244509318241714379),(1121,24181431311140196295327758),(1122,1080977166776803392),(1127,19647110820264355939172366),(1130,9298280541962477576307),(1138,1044962122311327951),(1140,80273610948662),(1142,837749804301860922),(1144,80273610948672),(1145,23879015370781403396653070),(1146,927821796849270862),(1150,981864992377716826),(1152,1008886590141939808),(1156,27506087995559712257204238),(1160,70730683825120790760251596),(1161,4564076983260720467581598351704078),(1164,1121528813870227632),(1166,1134987379708313724),(1168,104580053358461655569883162),(1171,53497365846896096621838350),(1174,1621353596187115559),(1177,19647221536763092773609498),(1182,1040449725315375251),(1187,106390084321065885076414496),(1195,136904768463029),(1209,130868618297737561342558240),(1221,309519165923762277076183547933),(1250,1753203),(1257,1040455773166362759),(1258,15436824666),(1262,7600900817820719300686),(1269,1753143),(1276,842269349062525062),(1286,9150666051479267909830),(1296,1012669107979486760398422941730),(1297,279807093454649707523289243680),(1303,12322934001327489499206),(1306,2031846),(1307,3383583),(1308,309512515282083774287235506198),(1309,1013428676904345745),(1310,12802603372845937917984),(1311,19647258389713345988214801),(1312,10551947470165694996502),(1314,279794095989244148338743451662),(1315,3547457),(1317,8264979067335235330075),(1320,3383599),(1321,12986944725439260139551),(1322,2892063),(1324,720663362091032723),(1325,19647258394225192691089440),(1334,3547423),(1335,2398324453952106733582),(1338,1117015863494377505),(1339,136354475982944),(1340,16643711040),(1341,792349331851415206456375836720),(1344,10551947470165694996494),(1345,86441775180659589822799886),(1347,2031703),(1348,2031830),(1350,1080977166776803382),(1351,1013406134097330321),(1353,10588940040805330313248),(1359,2629947),(1360,309514328670813196232205615135),(1361,309519165923766780675810918429),(1363,93469629595694),(1365,3121505),(1372,9187491977384999256209),(1373,932341340871843994),(1379,1753152),(1380,16913186940),(1382,3514721),(1383,1139547610023633080),(1385,9298167939323516395550),(1386,1080987069696835665),(1387,968358042658750528),(1392,29319845722916825407553568),(1393,37782879903088132489469969),(1394,3383643),(1397,3416379),(1399,14631485530),(1400,6862904954082770862138),(1401,708167596529302768272017711126),(1402,1040449725382910154),(1405,932341891298746414),(1407,16644685902),(1411,932338592024764462),(1416,70730278001249820706267283),(1417,15101272217),(1422,932341340804694166),(1423,16643522615),(1424,2031680),(1425,16644833376),(1426,15033172055),(1428,3383631),(1430,37782879758955350617096239),(1431,3416411),(1432,96768432914478),(1434,9298244509318241714380),(1435,24181431293125797785845777),(1449,118211795427475),(1450,136354878177310),(1454,72543814295617704243101838),(1455,3481969),(1456,1135030266030686301),(1459,5111761502066994175337067939487770),(1462,309519165923789306371334471709),(1463,968361341596418201),(1464,833263249520951440),(1465,37783211921949166198521888),(1469,38884462676264130927647717288361721888),(1470,15436791994),(1475,19647258394225192691040270),(1477,114363102060679),(1498,1040455770481967273),(1501,1080943079768596527),(1502,14020088508102268911676),(1503,842268247806033966),(1509,9187564045975429071022),(1524,8043708259925788049435),(1527,104576031409769848825667615),(1528,86446239720617418101612558),(1535,87421711687819),(1539,1013397337668722827),(1540,119310837670039),(1542,9298212975317508284491),(1549,27808651491856696322809878),(1550,18136064199188913963876366),(1552,127007620407462),(1554,1121520016703504534),(1556,4612172457219889520669),(1560,1121528813870252208),(1566,9298140911124588765262),(1567,29319698112917294823981070),(1568,554634920073753925085416341529),(1571,1121530463204581529),(1572,1040449725517127830),(1573,12765709902292852490266),(1574,62871780463815627778539664),(1582,29319698112917294823981078),(1585,5050916748228279694518374927654944),(1588,1859771),(1590,7464550728467797728579036809797680),(1592,1121523315305160857),(1596,114363102224523),(1601,9298244509318174679241),(1602,37782916774043986778521632),(1606,111225344855148633803726895),(1608,1121520017039089872),(1610,1562802403186180128),(1611,1085491219147350155),(1614,14020088512500852293692),(1616,8855274878243026100282),(1617,1121530463808970968),(1618,8486466158589753491531),(1624,12765561280205473407007),(1628,4612203982417885093917),(1629,1121528814205984976),(1633,309519165813032273038830600224),(1635,37783101309053012942479389),(1644,24181431311140196295327761),(1645,981886983818403975),(1646,34155069322960886986653713),(1647,104576695564622343550132250),(1648,113808983597131),(1650,1121528813870096557),(1653,4612208486017445355549),(1656,19647258430245742634549270),(1659,792729753094414482),(1661,1445724207648178236),(1663,75264524642109967228846280),(1665,136903694131257),(1666,34155991687204313848217632),(1668,544757697290793403921059741836),(1672,827042477460455760500823244872),(1675,972895731106177177),(1678,118761684885575),(1682,1558361475721682970),(1684,1121523315976626377),(1685,13023964301730452537376),(1688,127008761258150),(1690,1040450275608019079),(1691,29319845686869884500394006),(1698,9298244509318174605513),(1702,1855584755664781344),(1705,1040450275608092807),(1708,1121523315238314134),(1711,11585037196439035723823),(1713,16644694215),(1714,8560329705974532849870),(1721,9187523510829668040878),(1722,11806479192865622130720),(1724,11806479192865622065184),(1729,15435980854),(1732,579421832554398342737652990090),(1738,309514329630138468605683433504),(1748,309519165923712737481087778833),(1751,114859759342597481028821024),(1757,98967590600758),(1761,5111523776171343925250159546908719),(1763,1085463729074946190),(1766,1035924132972314758),(1768,896312544523829383),(1777,842260551895662646),(1779,1013430876330262673),(1791,972895730300936330),(1794,19647258443765338347929626),(1798,8633913992245169840270),(1802,788210208669253766),(1807,11806208973588706598929),(1810,968376734960574611),(1812,1040455773166624934),(1814,8523413693780991524998),(1818,936862535705018507),(1823,127008760782983),(1828,1121528813870399654),(1837,15436726350),(1838,15436873824),(1842,1884374),(1846,16913318012),(1848,927828388952268815),(1849,788217906391621767),(1851,6936818043812565958802),(1852,12765628834750780792858),(1857,9298244509318241452204),(1859,8523413693231168536710),(1864,127008760971335),(1872,12322906976431257542726),(1874,968361891486474387),(1877,9187577554024525258919),(1879,6936818043812565958807),(1881,1135028616763613340),(1885,7969961829221736317074),(1890,12987016787981905813536),(1895,1121528814205984944),(1898,10604142622),(1902,9335174027362191507637),(1908,1121523315976298665),(1913,1013423729169260689),(1918,1080981022584717456),(1926,9298280541963685331113),(1929,927828388281180175),(1930,12987016787981637378080),(1936,1121530463808970936),(1942,309519165923789313519502458912),(1945,37783101309046414865981457),(1956,9298244509318241714317),(1958,131951059410991),(1973,86869069873182),(1979,9187564043226314031272),(1984,1053944571010342955),(1995,11806208974138932191257),(2002,7651278902),(2010,111234162421339913628229664),(2022,11142189240628413808657),(2028,13577312602188029632529),(2031,136353804320784),(2032,96768164479022),(2033,1121524407836917814),(2043,279807093454708262015361998880),(2051,16644784218),(2052,16913465468),(2053,16644276252),(2054,309517351944682983435171766286),(2056,70424098393610353373347857),(2058,29319808824921777947009053),(2060,76167713706561583562072155),(2069,37783396411922195417628704),(2070,702640713217089569),(2079,9298212975316300472413),(2082,9335174030110903369933),(2085,1884275),(2091,8855491099955487432747),(2093,7600896314764337471503),(2097,16644522042),(2102,16644964464),(2114,940910601039015841510602686524),(2117,9298140900131283918875),(2123,5801308950768048777645503533146144),(2125,9298212957725321977899),(2138,8043618171438351753274),(2146,76170370064718250629636177),(2147,584378731421040985658298343599),(2150,279806791223248854758038175773),(2151,981871590654828571),(2175,7637740263871517638790),(2183,70730683838633239379574991),(2184,309519165923708233881460408337),(2194,616564265231213465769741877280),(2195,75264524642109967430238414),(2198,76171514199766513923932334),(2199,1013430876934234265),(2207,6862837375893064073265),(2214,5111761487557965824537955056091168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522499 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c32e80890d01 0xcbc3ed818f092a 0x9ac003834d048a 0x11b43c487ef00fa) (w 0x5fc172805f0db2 0x75c07780f10092 0x1f401783bf0096 0x1140dd807114ea)) (q (w 0x15c42b987ef0f12 0xd4008856d0ace 0x54015800b041e 0x17400686150086) (w 0x13640b0400b802a 0xf7c1ae800a801b 0x38941b188e88017 0x2ffc1e6815d0476))) (q (q (w 0x43fc71680548023 0x209413088ed11d2 0xe7c6ca891c802b 0x53c18e84b911fa) (w 0x2c01e86e50ff6 0x100447a88ed11d2 0x3a945ff8391002a 0x23b403c823b104a)) (q (w 0x3a941718bff11d2 0x4411d800b104a 0x2d42138d888023 0x54c13040098012) (w 0x141c0ad854e802b 0x1d441b88ca28057 0xd629e85e6805f 0xfba021c2c10801)))) (q (q (q (w 0x34ac43440458786 0x13d42d480768093 0x13e6e384008097 0x1e3a029c8390801) (w 0x292c4e7405d861e 0x18e318818880bf 0x252c49f9015114d 0x1b608c86eb15de)) (q (w 0x229c4a98b6d12a9 0x153a03ac945127e 0x1de012895308ba 0x40241e3902b1645) (w 0x418c03ecb2112b2 0x814332839f0113 0x2b6332839e811f 0x2c64b38cdf12dd))) (q (q (w 0x401c0f88047011d 0x402c27183f2808f 0x34c02c845710c2 0xe7c59090090ba2) (w 0x81483181a9069a 0xeda047c0470cca 0x17cc2fa85cd1906 0x83c2be800109c6)) (q (w 0x7c4332834d011e 0x3132023d007008e 0x38a4211848501c6 0x9da047c4d107f6) (w 0x113c2b1808f221e 0x4fc44e408f89a2 0x15544f68c5d012e 0x11e0238afe8167))))) (q (q (q (q (w 0x54c11790191961 0x13c43bb8c49165e 0x24406389091502 0x12b4114846308a6) (w 0x108c0c9891115ea 0x317451c89ee816b 0x13fc3eb8c490272 0x12c426382eb012e)) (q (w 0x64c1a68555016a 0x1f5c49340b58352 0xfec2b684850122 0x64c1a680b509a2) (w 0x19948318b210352 0x33c205ac047015a 0x2a2205cc2df01d6 0x1d6c00a40b5816a))) (q (q (w 0x10fc48484f11892 0x102411484530122 0x244457a817d095a 0x56211819303e2) (w 0xc2c51c83531301 0x13fc3eb8c490272 0x135426382eb012e 0x64c20080150962)) (q (w 0x1d6c0654097869a 0x12140be85df01c6 0x13441fd808f047e 0xd342169063012e) (w 0x11c05686650846 0x401c54481f1016a 0x11c0058a88808f 0x3f6421982a0808f)))) (q (q (q (w 0x233c1e183c116be 0x12f459b862d0ef6 0x139443c8a810656 0x30fa047c9170352) (w 0x21e45ae84c30122 0x46204bc55513da 0x108c1b240ad8326 0x11c83640b58326)) (q (w 0x12e41af8690817b 0x34dc1cf80da8187 0x31e83181a91646 0x1ff475084311e29) (w 0x2fbc3f98ae50fbe 0x12ac25f87eb09f6 0x230c2d280a3034a 0x51450b84570bd6))) (q (q (w 0x2564063834d0292 0x12e45438a01122e 0x418c0d48aff1646 0x33c4510850c818f) (w 0x169c37d855b0dfe 0x34dc62e8a370b4a 0x762065c1a91482 0x2fbc78a84b50202)) (q (w 0x1ddc51b8b2f0ffa 0xf043ef836681af 0x3fc07b8745145e 0x3414133850d0822) (w 0x1bec2af855b0aa2 0x1b7c2aa86f70de6 0x169c2d280cb0272 0x154a06dc4b90bd6)))))) (q (q (q (q (q (w 0x1ff42088ae508ba 0x35c06d8f150d96 0x254c22b85eb0b4e 0x239c0658139069a) (w 0x12e406386df129a 0x2bfc5448a8720c6 0x2f433290071646 0x1f5c02688be818f)) (q (w 0x1ee480481b70602 0x25645448a3704b2 0x92c35b835a809b 0x290444e81391626) (w 0x2564047804d020a 0x1360d48a8915fe 0x229c1cf8cc712b5 0x115c02686df00b2))) (q (q (w 0x401c57f809d20c6 0x2f4063834d0ba2 0x57a026c6650c2a 0xafc01b84cb001e) (w 0x30fa004c0bb0012 0x1b7c04888610986 0x358c836809716ba 0x256201bcb230aaa)) (q (w 0x12c426486f90166 0xdc0048401002a 0x358c83681f11646 0x401c0d48a890326) (w 0x4a41cf9008802b 0xfec58980910fae 0x64c50685d3002a 0x401c54490631ac6)))) (q (q (q (w 0x2c840268665008e 0x3f7c18f84e8802b 0x2c23c86dd14ee 0x87c11181f10002) (w 0x11e453c80150cca 0x178a000c0150016 0x30a00ac4b30b66 0xde3dc80451056)) (q (w 0x7ca022c05d0511 0x5240fb404784b2 0x4332814e809b 0x11446f382188003) (w 0x16ac3aa405d841e 0x6844e8873e811f 0x1aa42c340978352 0x1eec3d58ae51096))) (q (q (w 0xfb2059c3c70f72 0x30e32e80bd99f6 0xb42063c4c10801 0xed46ba8d7901fe) (w 0x28dc57587b90b0e 0x32e0d483c70eee 0x306a000c0011469 0x35e2d4835319c2)) (q (w 0x8dc0e38b710ea1 0xbdc6188cbb0ce6 0x21ec845881281b7 0x1832070c9ef1372) (w 0x1c4c06d84e7004a 0x18c437286e30232 0x8dc01740db8002 0x32ec2dc867304a2))))) (q (q (q (q (w 0x4e401c402f85ee 0xf442b2868d0a9e 0x1b8c08c802f0962 0x438981f10dca) (w 0xa7c038402f81b6 0x8ac21e4039846e 0x19dc24482a31dba 0x34a401c8919208a)) (q (w 0xe60008e490c62 0x30c43a880d916e1 0x18c43678315224e 0x36c01c860481b7) (w 0xe6000802f0bba 0x30c42dc83351eed 0x1b3c2b2829e81b7 0x36e31880db07a2))) (q (q (w 0x2d840758ae100d5 0xe406d860480d7 0xbe000802f0bba 0x11ea01cc39b08c9) (w 0x7bc3dd8b6101d6 0x1c241c4836f14f6 0x100206dc59512ae 0x944684883900d6)) (q (w 0xbdc12780db0732 0x30c41888f4903fe 0x2cd42048cbb0cba 0x1554318839f069a) (w 0x165462340db8072 0x3c842fc8cfe81c7 0x15cc07182510746 0xe42aa80e101b6)))) (q (q (q (w 0x18c40f882f71a8a 0x36e000839f069a 0x2b3484b817b05a5 0x1ee43e08a371652) (w 0xc4406c83f10802 0x1d441c481f10132 0x38c2fc86ce81c7 0x12c41cf86311946)) (q (w 0x38e000802f01b6 0x25944b08ae312dd 0x291c1888d7910c6 0x294c03888071232) (w 0x38c2aa8c8301c2 0x36c25884e716f6 0xbc1a681f1073e 0xf478940db8002))) (q (q (w 0x7b40c788cf20b6 0xdbc34b8f4900d6 0x255c384839f0712 0x9442aa84010b2a) (w 0x16e401c8311066a 0x18c40f882f71862 0x36c000802f069a 0x1b44ab80e680d7)) (q (w 0x18c419b833904a2 0x14ac297839f0a82 0x1ac1e886170aca 0x4017834d01b6) (w 0x1ae3668070805f 0x1b944008b5f0305 0x5d4415406d8bc6 0x1b940c18861128a))))))) (q (q (q (q (q (q (w 0x36e37181190002 0x21844a28703166d 0x16f430884110dca 0x2b5406d87070d9a) (w 0x9206dc001005e 0x36e06d80e18dca 0x863ce82530041 0x27bc4f483c70c59)) (q (w 0x259c4d4805f10da 0x25242cd893e81c7 0x38c372895b09ba 0x36e0178ad501b6) (w 0x1b54071c6e51519 0x1b9438140e5805e 0x13e41a5810881cf 0xbc429084030e8a))) (q (q (w 0x4f42d384bf0a1a 0x156405180a703ea 0x230a001c55d0006 0x1c4c37840dd81ba) (w 0x169c3ef85490862 0x290469b877b0b4a 0x23a4161830881d3 0x9942a880f50c3e)) (q (w 0x28c05380e90272 0xccc19680dd0122 0xc4428419059e 0x185437786e511ce) (w 0x2532001c6390a72 0x1c4c03b40ed8dca 0x1b943fe813915ca 0x3b40018a5318ba)))) (q (q (q (w 0xe36980e70c1e 0x9942a780f50d65 0x317203bc5390272 0x28c053807701d2) (w 0x1bbc07c816501ba 0x239c4a487070a72 0xcc432b40778dca 0x3b403b82750516)) (q (w 0x1b6c00186d301ce 0xbc00080db01ca 0x145c49f40038b6e 0x16dc05486e51292) (w 0xc200831d0e26 0xbc07286db0daa 0xfc2001c5bd01c2 0x2b9469240778652))) (q (q (w 0x4e401287fd0a9e 0xd4c37281190bc6 0x28e0d4853d0b52 0x183a06dc38b012d) (w 0x38c36981d50146 0xe01780030daa 0x312a051cca112c1 0x290424c837f147a)) (q (w 0x12e450f82591506 0x6b484240dd8352 0x964520834d06fe 0x30f44dc83c70352) (w 0x2a3433780a301ba 0x1de1c680768147 0x205413682d505b1 0x68c6d785330a42))))) (q (q (q (q (w 0x136053804c81bb 0x13406e834d0161 0x2d7c42581a700ee 0x1ffc5238a6d15ca) (w 0x178c40387fd1002 0x25844b8893f0b52 0x18544b488eb12ee 0xf1c2d4817880ef)) (q (w 0x6a44ad894512aa 0x143c1bf83528163 0xc6c68e849a81bb 0x15543ef834d181a) (w 0x6a45208c5d0ef6 0x104402840e181ba 0x15cc2a7855109e2 0xd3409f8a19113e))) (q (q (w 0x3740f880e10272 0x3744dc80dd1592 0x28c37780770162 0x2aac25b4051873e) (w 0x9c41740778bc6 0x10c421d8fb5014e 0xe2c1be8549012e 0x9e1e38d751f2e)) (q (w 0x1347da853f0a19 0x1ee43df8a3716be 0x36a013ca53004e 0x291c5368d75009a) (w 0x16c40238027100e 0xca419180770b66 0xd344eb865f10ba 0x274447d80010dde)))) (q (q (q (w 0x14e44b283c713b2 0x2bc7558304804f 0x2a8447e86bb056e 0xe0c2848311017a) (w 0x2174200886b06fe 0x36a469a854f0aa2 0x275c2b9865f08b6 0x9c09c834d03ba)) (q (w 0x27644a489d10002 0x277c5778965078e 0xe7c0518051134e 0x9e000802f0006) (w 0x17c4f782e71295 0xe7c0138967139e 0x29b40e240038006 0x9e3fe8b29100e))) (q (q (w 0xd34017c0032095 0x2b942aa8126808f 0x16a462586c30fee 0x1ecc72d8e6d08ae) (w 0x27541cf83e10352 0xc0008047005e 0x153a001c0031cba 0x24642d682370d32)) (q (w 0x11e38a8002805f 0x1a445028021106d 0x86054831d1986 0x15543f1877f0a9d) (w 0x13625c8319093e 0x18ea028c56f11a9 0x1c7c2ee40778822 0x3b3c33c8dba812f)))))) (q (q (q (q (q (w 0x1d4406c80f90742 0x28e31880250ce2 0x1aec053c0c31d9d 0x328c06c83c70712) (w 0x2be012895b0ea2 0x177489640b18dca 0x438a80b10e3e 0x2c600185810da6)) (q (w 0x2f61958175006d 0x3b1421c85b10009 0x9c01187950cce 0x2a4010831d1446) (w 0x11ba002c3c70a72 0x1684588815f0106 0xa0c03884fd0a9e 0x35d4681872a8043))) (q (q (w 0x20dc4168a471096 0xf1c306862b09ee 0x1ec01084090cbe 0x274c38f8953042e) (w 0x1420080971a52 0x255454680bd10c2 0x24fc473802512b6 0x2c400186ef128a)) (q (w 0x7c40008615008e 0xc2c085bd0dca 0x860a78002800b 0x19342a04023800a) (w 0x11e31883351032 0x33ac2d786a70795 0x26c411088ac80f7 0x154427e84548107)))) (q (q (q (w 0x2bac04140978a9e 0x14ea041c84b165e 0x17940d4880703ba 0x12c4ad40a9987e) (w 0x3732025c94b1292 0xc32058c4af1ba2 0x26e205dc4d50176 0x3832041c9a70106)) (q (w 0x2aec064860b0b12 0x2aec31f806f017b 0x9437180ac80df 0x229c0cf8b66815b) (w 0x36e0c789208187 0x258206ec7871a21 0x3ccc45640838106 0x19403c81930802))) (q (q (w 0x46445488c110b2 0xbcc14740e18dd6 0x396164840081c7 0x33a073c28d0801) (w 0xbcc19d40cf85e6 0x3b6163840081d3 0x1002077c3030801 0x32420040c18182)) (q (w 0x3c617f84008193 0x2dc2079c2fd0801 0xbcc6b940f585e6 0x3f66e6840081ef) (w 0x100207fc2a70801 0xbcc71641019c2a 0x43673984008213 0x100208bccf70801))))) (q (q (q (q (w 0x2c74200411b9de6 0x4a65478400824f 0x1002095c2f31eed 0x1e2c200412fa18e) (w 0x4de179912c8263 0x100209cc3570801 0x274c200413d9dd2 0x5262cf8400828b)) (q (w 0xa4a0a9c2f3087d 0x2ed4200415985e6 0x5961798bca82c3 0x10020b3c2f3072d) (w 0x18fc200407980f2 0x5460a8840082df 0xa620b8c2bb0801 0xf3c200417585e6))) (q (q (w 0x5ee4fc840082f3 0x1002039c0730801 0x8cc200402d805a 0x36606c840082fb) (w 0x10020bfc33f0801 0x15c200403b8076 0x5ce0b9840080af 0x10020c2c2c50801)) (q (w 0x112420040b7816e 0x18e0318400830f 0x10020c4c2910801 0x2420040bb8176) (w 0x2f605e84008013 0x1002058c0b10801 0x1bc2004047808e 0x28e051840080df)))) (q (q (q (w 0x11e2057c0af0801 0x11a405e418b8016 0x1ac385406f80de 0x412c1a6406b8c6e) (w 0x68664a8e78831b 0x67c0d1c5af0ba9 0x1ee65c807a834b 0x15c08041a79292)) (q (w 0x544086902d14b2 0x15e107823508fa 0x8b20d4c2b7160d 0x4340a8890114b2) (w 0x1bac0c54151841e 0x6ae12484448317 0x17610782fb00b9 0x2c20aac42502a9))) (q (q (w 0x2c623580c10596 0x131c230812f0d35 0x2b5c06340c18ce6 0x2443b640c791e2) (w 0x1f3c47e8901078e 0x2d4c0aa80c70202 0x4060918184818f 0x2b343dc884907ed)) (q (w 0x2ea097c7b10f56 0x336c3c0407f80fe 0x4443240bb9716 0x61611e80ea82ab) (w 0x8e45b7810d15e1 0xa1c035870e821b 0x6b610d88d280d7 0x153a0d8c5a918c5)))))))) (q (q (q (q (q (q (q (w 0x55e2b981570d1a 0x219202ec05d030d 0xd4c06b84c3010a 0x26044c7898912fe) (w 0x25740118966830f 0xffc00682b08367 0x164c275400d8486 0x21489f8a6e836b)) (q (w 0x15940bb88870122 0x6cc0c984230ae6 0x20f4831897112ba 0x11d20bbc3e10dd6) (w 0x3240ddc4230e72 0x7160a78964837f 0x291c53d41c78816 0xcac399838f106e))) (q (q (w 0x440868863110e 0x6fc4b081c701d6 0x1b944b381771192 0xebc4bb865f12ba) (w 0x418c1ac896f12e2 0x4361f086eb107a 0x3ac16f90b50ba9 0x25dc1ac896f07d2)) (q (w 0x42d4108417792ca 0x90c11e886301c2 0x1c2f881771192 0x124c2b5814f12c2) (w 0xf84831883d021a 0x1b941d789770dd6 0x25c44ae835912de 0x4360c8819281c3)))) (q (q (q (w 0x15542b984a912c9 0x20f40c98177829e 0x1b9404d81b30dd6 0x25d44bb8967063a) (w 0x25c407083af0dbe 0x6440a941b392ba 0x54e23a81930812 0x25847fb85a90389)) (q (w 0x1bac1f0883d02a6 0x197c4ba81b31192 0x259c1d789770dbe 0x25741ac896f0dca) (w 0x21720c8c0e112e2 0xe1425888c9030a 0x1c4b085f11922 0x20f40a784930ad6))) (q (q (w 0x197c4ba809b0dd6 0x6441d789770dbe 0x25bc37280e1063a 0x3864b8895d06b2) (w 0x27c25e86470939 0x3820c2cfcd0e66 0x412b40e18316 0x6ce2b981928323)) (q (w 0x61a0dfc06913dd 0x6cc0a78889027e 0x98c2d481a0830f 0x25ec462814f12fe) (w 0x1e456388cb030e 0x64407086e50136 0xebc4c78359130e 0x2c56341879302))))) (q (q (q (q (w 0x4120c3c1870343 0x22244bf886914aa 0x64c0d9814f0aaa 0x53c2cd897e838b) (w 0x7c40e288c51ce2 0x26040c3809b158e 0x3841d78191131e 0x55403341c58dca)) (q (w 0x54c4bd88c51e66 0x26c56381c51196 0x26240c880e10dca 0xebc4c78359130e) (w 0x19e0d081871302 0x4fc0488a4510f5 0x53c39c8009071e 0x6cc23a8423113e))) (q (q (w 0x4fe1ac88e10046 0x2bd443584530d85 0x2a425884c3218a 0x1ce400485550122) (w 0x11d42118193029e 0x1b941ac80230366 0x20f404d8067075e 0x38403c81910dd6)) (q (w 0x53c00481ac8153 0xebc37283590846 0x1e4375883d0136 0x53c569400981c2) (w 0x3dac00488cd1e5a 0x1b9409f83c70152 0x26c0338191075e 0x1bac41e80e100f2)))) (q (q (q (w 0x2a60a784da8013 0x236c01181b31132 0x1bac41e8009143e 0x384372809b00f2) (w 0x260338191075e 0x22440a7805f1881 0x64407086e50366 0x234c01083af13de)) (q (w 0x2c9441e807900aa 0x19c07086e50012 0x1ce40488a6e8013 0x11d4211889f11c2) (w 0x24b202fc1b302a6 0x10e428c82f509ae 0x3c54762866114a2 0x26e46368c8d006e))) (q (q (w 0x25cc403883700be 0x286448d8a052136 0x1bbc1d780e10dca 0x26c30a83590322) (w 0x20f40048067063a 0x4144eb405f8dd6 0x54c44b88d9029e 0x1dc02d413f8366)) (q (w 0x365421c85b1207e 0x3c54762801500ca 0x26c46368f6b0972 0x2d7c566813f0046) (w 0x1f044fa8a371652 0x35e459687b90f7e 0xc74375883d00be 0x6441d780e10dca)))))) (q (q (q (q (q (w 0x26c1ac800900ce 0x226405488da802b 0x64437281b302a6 0x16e1d78a1f00ce) (w 0x22ec07d814f13b1 0x26cc01188db0022 0x2eec375883d00b6 0x287c5099057165a)) (q (w 0x384372809b002a 0xd640048067075e 0x27a40df89e6802b 0x3841ac8009002a) (w 0x260c58067075e 0x4cc22b8cdd10c9 0x25fc131879b12f6 0x232c0a784930ad6))) (q (q (w 0x2c7c03c8ac700aa 0xd644c48987075e 0x5600480e10dca 0x26e443d8c0d19b1) (w 0x2a7c09a405b91c2 0x17e1c1837f0766 0x236442d8da911b5 0x96402f81f300cf)) (q (w 0x91c07590cf00b6 0xd641d78015060e 0x17bc25885f100f2 0x53c24980070ad6) (w 0x1bac41e80e100aa 0x17e0c886e50012 0x16e470908b00b5 0x4145f4838710d5)))) (q (q (q (w 0x1ee451b814d012a 0x17c01f838f026a 0x17bc258805b078e 0x53c24980070ad6) (w 0x24375883d00aa 0xebc03c81910dca 0x19c00a80e106b2 0xebc00a835900b6)) (q (w 0x15ac2f784b100f2 0x1540a78493000e 0x24375883d01c2 0x3aea00ac1910dca) (w 0x13fc29b8c250216 0x17c00a82dd0c12 0x124c2b580070bde 0x1bac02a883d029e))) (q (q (w 0x384372819100f2 0x9645f840158012 0x16c20e879b219e 0x5418382470336) (w 0x15ac2f8839f06b2 0x124c0038c910962 0x1b940708055029e 0x1bac41e80090322)) (q (w 0x25ec738891280b7 0x261c465897f04c6 0x9243dc813480bf 0x53457980b9146e) (w 0xe3c00385f1073e 0x53c249856b00be 0x64437280e100aa 0x16c01f8359002a))))) (q (q (q (q (w 0x16e375883d0012 0x236c46c806911c1 0x15ac1cf805f00b6 0x15441e814f0926) (w 0x38437281910dd6 0x16e1ac80150012 0x17e50c818510f5 0x2cb45b980df13ad)) (q (w 0x18ac38386bb00be 0x1ee45948a510ac2 0x17e1f787bf16be 0x20c02f81b513b1) (w 0xe3c3dc87bb1652 0x3d34075879b07de 0x12c401f8243047a 0x1c648912f0be2))) (q (q (w 0x20f41cf814f0926 0x1bac02a825700ca 0xd6400a805b03e2 0x62c00480e10dca) (w 0x1ac11b852c8013 0x5d433b8671054a 0x18c431281650256 0xfe11e8466802b)) (q (w 0x2572023c063008d 0x36202ac009007a 0x259c04c831102ee 0x1bac01e883d12ee) (w 0x240c8809b075e 0x54202dc6e500aa 0x8b43c4807300ae 0x16c00580470406)))) (q (q (q (w 0x2404d83af0dca 0xe92023c0550322 0x7f415585fb1a2e 0x5dc04c87511946) (w 0x26401183111192 0x20f44bb896708fe 0x177402a86eb007a 0xebc0048047026e)) (q (w 0x62c1ac81910136 0x7fc64889ea8047 0xebc372861902c6 0x2404d819106b2) (w 0x45aa40098046 0x64c36e883c8047 0xf60048959004a 0x44634047946a))) (q (q (w 0x1f44a440558012 0x24fc02bc39f029e 0x3f202dc0090cca 0x41c3f0405f8312) (w 0x1d2c57280ab0b0e 0x214c42482bd0036 0x32c5de84df1502 0x1c0c06b85a901a6)) (q (w 0x254c2c0865f1292 0x239c8258497031a 0x231c4a58955129a 0x24fc309895b078e) (w 0x78200dc0091282 0x218419584c31b2a 0x184c4ad801b010a 0x250449f89551296))))))) (q (q (q (q (q (q (w 0x40a00dd04b0012 0x133c4294065856e 0x16a4642872f0646 0xadc4ad83c70cbe) (w 0x25240b7839f1f4a 0x25544a5814f069a 0x244a0893f129a 0x2b200dc01b2096)) (q (w 0x1a600d80678012 0x130c2c2406b873e 0x1ce004895510c2 0x6ec08c803503c1) (w 0x1ac4ad8073010a 0x6c034834d1296 0x133a00dc00900b6 0xc441918afb056e))) (q (q (w 0x16a45de8c8510a6 0x256c4a483c70cbe 0x6c463839f029e 0x25544a5834d12a6) (w 0x244a0893f129a 0x1b14098401b80d2 0x2e005820f017a 0x6e00480330035)) (q (w 0x8a01ac58312a1 0x114c08d402380ba 0x16044ea8c2910c2 0xe7c4ad865f01a6) (w 0x412c02c88a7032a 0x250449f895512a6 0x176004801b031a 0x16bc195865f1909)))) (q (q (q (w 0xe7c4a4886112b6 0x231c037814f0486 0x254c453904b00ba 0x250449f895500b2) (w 0x1760c6801b0012 0x63402e800b0045 0x2d412a400b8036 0x17ba011c01b0016)) (q (w 0x46c26983490702 0x34c27688611292 0x464033839f12b6 0x40ca84930052) (w 0x164453800b118e 0x254c49f89410036 0x2a02ec0090046 0x3212005c009015a))) (q (q (w 0x67c2d784df0352 0x53c4ad89490cbe 0x254c02e800b073e 0x16445383c50046) (w 0x244a0893f12aa 0x2e00480330036 0x5f444281691ae9 0x35c2d480c70166)) (q (w 0x1444a4870300e2 0x1c4c4ad83c70e3e 0x24fc00588c70002 0x6e004894b1282) (w 0x1484572884905b1 0x52c04987e10166 0x1db427a85a9028e 0x46438f89490096))))) (q (q (q (q (w 0x21844a688e70036 0x1c4c4ad83c700fe 0x24fc00588c70182 0x2c4004894b1282) (w 0x8e38f89488037 0xf1c00d80910eda 0x24fc463871312b6 0xd34004894b1282)) (q (w 0xfcc3be8ca48037 0x3acc2ec83a10da2 0x40438f8dbb1292 0x1c4c4ad893f1282) (w 0x93445385ef00a6 0x3040f484d10bea 0x2c463800100fe 0x6e004801b00b2))) (q (q (w 0x155c57280db024d 0x327435e883d1092 0xf1c01289590dba 0x16a40048941127e) (w 0x44940a4802c8097 0x32400585a90096 0x250449f83c7004a 0x196407e402d8012)) (q (w 0x134402c85130176 0x2524080802d1296 0x1c4c38f834d12b6 0x2c004801b0192) (w 0x1c4c057834c8037 0x2449f89410016 0xf41a6402d8036 0x1c0a00dc01b005a)))) (q (q (q (w 0xe7c4ad80d3029e 0x2c03f88612096 0x244a9893f1282 0x104175402d8036) (w 0xec402f834318f2 0x16a4732812f01fe 0x24fc4ad83c71292 0x32451a82b71282)) (q (w 0x412c1cf814f02de 0x6c004802d118e 0x2ec02f403d8016 0x252c2688059192e) (w 0x412c0a7816f007a 0x2401688c70192 0x19c016c01b0016 0x782025c39f007b))) (q (q (w 0x14e4ad80518362 0x24fc4a0800b0096 0x231c000803d005a 0x15fc0bc404b8012) (w 0x7fc01c88a504ee 0x134402c8619073e 0x3f8c031804b1296 0x2c34488c70002)) (q (w 0xb430a801b0012 0x240444001807a 0x229c22983f28037 0x12e26880590a26) (w 0x12c4a581b10035 0x53c1cf894912b6 0xb401e80010192 0x2c0048941127e)))))) (q (q (q (q (q (w 0xd32000c0090066 0x6e004800b815a 0x2449f804700ad 0x3140868108805b) (w 0x4640c983fb0ac6 0x28d400086d90dba 0x244ac802d00aa 0x632016c0090066)) (q (w 0xf6004800b8016 0x11e004861312b5 0x11c02bc0ad073d 0xf44a9845b12b6) (w 0xcc4a6893f1282 0xf6000800912aa 0x654702800b1f01 0x252c02c88a7078a))) (q (q (w 0x25044aa831d007a 0x244638033127e 0x76c4a4400b8002 0x138438f811912b6) (w 0xd34012904b0326 0x2449f8941092e 0x4bc1da403d805a 0xf1c4a487030b52)) (q (w 0x360c1cf895b029e 0xb4019893f1282 0x2401e80011f02 0x17742708136808f) (w 0xe7c029405d804a 0x125c01e804700ba 0xcc49f89410002 0xd201ec02d0012)))) (q (q (q (w 0xf44a5802d059a 0xe5426240358012 0xc5c05280a10276 0x307425389330626) (w 0x221401a8f811c0a 0x65451f88610302 0x252c02c88a7078a 0xcc463800b007a)) (q (w 0x250449f88e7129a 0x16f2005c0010012 0x57415740358926 0x116c10e403d818a) (w 0x25344a5895512a6 0x40048941127e 0x6c023c18d2096 0x116c02b895a8037))) (q (q (w 0x25344a5895512a6 0x11c0048941127e 0x8a00dc0010036 0x1c4c0c6895b0362) (w 0x2449f8941005a 0x1384012839e808f 0x14e004802d092e 0x10410482eb1c69)) (q (w 0x4bc8258d5f0686 0x2fc23489490b52 0x11fc4ad83c712a6 0xc4c09781028083) (w 0x12427985a90536 0x19ec0a785551292 0xf402088e92096 0x256c1e3894d08fe))))) (q (q (q (q (w 0x399402e80508083 0x3e04029895b0082 0x250449f894b008e 0x2c00084970012) (w 0x73a00dc02d0036 0x804732816b002e 0x24fc4aa8953063a 0x6c00080091282)) (q (w 0x5e0c6802d2096 0x23a44ad80bf0095 0xf433d84e11292 0x24fc732816b029e) (w 0xb424b80091282 0x412c00b801b0016 0xb400d8035002f 0xa5c00e8044806b))) (q (q (w 0x296c1348199033a 0x3e044a98e05170e 0x229c1a6831d078a 0x24fc473895500b2) (w 0x185400080091282 0x7601a801b002e 0x3c8415185f91c91 0x110421b80f501d2)) (q (w 0x19f461880350072 0xa400e84d10c62 0xb4000801b002e 0x600480330016) (w 0x2e4a08021118d 0x250446380051295 0x2a00bc0010012 0x2e00b80010012)))) (q (q (q (w 0x229a00bc0091281 0x1ec43081190022 0x25246ca832b0dc6 0x24fc389871f12b6) (w 0x2ca406e401b8012 0x15740368037097e 0x218444280f90656 0x229c008836116de)) (q (w 0x24fc37790cd08ae 0x44a2894d11ce 0x240128d530a72 0x1cc0088074803b) (w 0x2c000800912b6 0x3e419590108043 0x441b08b6f10c2 0x1a54866801d114e))) (q (q (w 0x1b846a9813d0042 0x9449f86652096 0x6c4a985dd128a 0x5c4aa8001151a) (w 0x6e2de80090016 0x6c00ec0091295 0x256c6ca80228037 0x2a3418e893f0e26)) (q (w 0x6c4a089550002 0x1c9445340238012 0x847e688610022 0x29440118f8112a6) (w 0x239c49f86e1006e 0x1be418e89450016 0x2504000801b151a 0x742de800912aa))))))))) (q (q (q (q (q (q (q (w 0xd341cf80208017 0xb5c4ad401b8016 0x39940a7839f1292 0x24fc4a2834d12a6) (w 0x5c00580010012 0x252c00489550036 0x1c250400b8012 0x4444170401b881a)) (q (w 0x861c98584803b 0x3994003839f0036 0x40058009069a 0x6e51a85812096) (w 0x254c4a481a512b5 0xd340a7839f078a 0x1644a28665114e 0x40048941127e))) (q (q (w 0x8e00489550016 0x1c4c4a4807b12b5 0x136464840298e3e 0xb66ac80970702) (w 0x1644538029127d 0x136458840358012 0xb41c0815f1922 0x1b34341402d86aa)) (q (w 0x23464882dd159e 0x252403d895b036e 0x4f40a28d29005a 0x1b8c08c80350bba) (w 0x6c0118001004a 0x2c02c88a7127e 0xa04319402d8012 0x1bb41cf878d12b6)))) (q (q (q (w 0x229c37786150a72 0x13b410e403580b2 0x53c4a480350232 0x2184016834d12a6) (w 0x229c1e281950c5a 0x24fc02c8945118e 0x8c00080091282 0xbba016c01b0016)) (q (w 0x3c4c45383c51526 0x250449f8059118e 0x17c201ac0010012 0xde2b581210102) (w 0xb600580350059 0x255201ac39f01d5 0x82016c02d0012 0x34a40e4838102e2))) (q (q (w 0xac38a85dd11d2 0x354c00080090e3e 0x46400580230ad6 0x86016801b0dc6) (w 0x2dc45381a7127d 0x6ac006815b03a2 0x464004812902e2 0x60c07c402b8dc6)) (q (w 0x1efc2ee8b5f027a 0x229c1958e1f0052 0x244a0893f10c2 0xdc120823d0002) (w 0x6c00080210056 0x1b8c08c856b005a 0x17c2010c00b0046 0xa61218a3b0702))))) (q (q (q (q (w 0x2ca45af81830031 0x387c3dc87bf14a2 0x218445384bd013e 0x244a0893f128a) (w 0x3d3401b823d0002 0x250418e914c8033 0x17c4258864b0c56 0x24121800d0242)) (q (w 0x1b8c08c856b005a 0x64010800b0046 0x437181190042 0xb400580230036) (w 0x3e940d188a6801b 0x2dc07589451292 0xe7c0c7811303a2 0x240948171029e))) (q (q (w 0xe0420740198002 0x6e01485750af6 0x1824258831d02d9 0xe7c55c85f50a62) (w 0x6ac00c82430002 0x8c016801b069a 0x2522010c00b001a 0x168c04685790186)) (q (w 0x15d42bd840f006a 0x6400d834d0042 0x2c01180090356 0x53a00cc00d005a) (w 0x744ad401b801a 0x24fc02c89451f4a 0xe7c00080091282 0x2c00680190036)))) (q (q (q (w 0xca005c00912aa 0xcc005400d8012 0x140a7400b8012 0x400480031296) (w 0x1c2094003802e 0x25443708e65029e 0xc00580010012 0x2df400180550ad6)) (q (w 0x28a002c009118e 0x24fa003c00b0012 0x5c0058009015e 0x28dc6a64007800e) (w 0x941e282ef0ea2 0x24fc02c8f13114e 0x2c00080091282 0x1540028003000e))) (q (q (w 0x4e402c824c802f 0x117c2bf86310012 0xe40f48cbb091e 0x154005861902c6) (w 0x256c1e384a28033 0x1640a0814f1f02 0x640048941127e 0x15ac2bf8295073e)) (q (w 0x5c30c81630072 0x1402a86310006 0xcc00488c70016 0x1c82540038012) (w 0x10aa002c665001a 0x189c610871302ae 0x94407185dd05ee 0x18c40008c7101ee)))))) (q (q (q (q (q (w 0x943a88ca306e2 0x3c32003c00b0012 0x252433882ab0e3e 0x1d44003812501f2) (w 0x1a2482586150c62 0xfc4a58005001a 0x9400586650006 0x354c825400d8012)) (q (w 0x1b8c00480250232 0x256a006c00d0006 0x3e433882ab014e 0x1b8c08c8d53000e) (w 0x1d4465183890d76 0x24fc01288a7078a 0x2c31880091282 0x1400686650006))) (q (q (w 0x1600480332096 0x141a64007829e 0x16bc08a80fa801b 0xfb44ad87b90f76) (w 0x2a2411f851d073e 0x25247d2819f013a 0x16445383c5000e 0x244a0893f128a)) (q (w 0x14001800b0002 0x5e004803300b6 0xa6c19080651661 0x143c6ca80910622) (w 0x4443084bb035e 0x16a41e38e65025e 0xe7c22b895b0362 0x2c001834d12a6)))) (q (q (q (w 0x24fc4a08005002e 0x44a28033129a 0x2400389491296 0xe7c0088dc28033) (w 0x24fc4a080050006 0x25244a58001128a 0x6600c8009000e 0x6473281b10439)) (q (w 0x1400580071292 0xcc49f8941002e 0x218200cc0091296 0xfbc0ef85e301aa) (w 0x291c3b987fd00c2 0x1fdc57282b71f02 0x254c22b8e79011e 0x25242d5819f001a))) (q (q (w 0x6445383c5000e 0x2504001800b1296 0x44a28033127e 0xa1473240198012) (w 0x256a00dc1630c32 0x24fc4a0839f07e6 0xc01f88a70066 0x2524006895308ae)) (q (w 0x240008945000e 0x1400b80190036 0xe1d680018016 0x2002c34f0001) (w 0x1c84000400787aa 0x2e07280008013 0x2006c1cb0001 0xeec0004017837a))))) (q (q (q (q (w 0x6e0e180008033 0x200ec1b90001 0xef400040218e2e 0xa639180008047) (w 0x2015c35d0001 0x10c000402d8772 0xd607680008067 0x70201bc3d70001)) (q (w 0x378c00040038006 0xf675780008073 0x201fce250001 0x27740004041977e) (w 0x11606880008087 0x2023c17b0001 0x5cc000403b8076 0x12e63480008093))) (q (q (w 0xaa000ce770001 0x741394051a096 0x142c1fe4053802e 0x149c0e740558c7a) (w 0x15ac31e83fd00aa 0x192c221861080ab 0x15421a8c91080a 0x199401540558ad6)) (q (w 0x38a4077833c80af 0x271202dc00b0846 0x16c4e2405d828a 0x2c2ee80510052) (w 0x1c04088837880b7 0x271400285510aa6 0x177409e83250c46 0x15c01680330016)))) (q (q (q (w 0x150c08f405f80a2 0x1c2438783771aca 0xc94002805f0c3e 0x15c00585dd027a) (w 0x271202fc03300a2 0xa431187010c22 0x177409e83250da2 0x15c01980510016)) (q (w 0x187c604870e80c3 0x17c085837900c2 0x4f4192802d000a 0x15c01980510bba) (w 0x154202fc00b00b6 0x1832030c6230566 0x1404030861f08e2 0x37fa030c645023e))) (q (q (w 0x97a031c6230566 0x20f403080630c3e 0x17c1e4836f0dc6 0xa40028021006a) (w 0x2c2ee813d064a 0x16c02b803300a2 0x252c2cb8944800b 0x1b944aa895312b6)) (q (w 0x6ac043812d0b46 0x177409e83250042 0xcc02880570016 0x229c806894480bf) (w 0x3b544a9895b1292 0x1b9400f40618dca 0x1860058060803f 0x25544a2804d1295))))))) (q (q (q (q (q (w 0x1c43728ed50a02 0x33403081ab00be 0x3a1c31584110122 0x189469886291fc2) (w 0xa4016805b000a 0x17740238021006a 0x1602880570016 0x1407881bb1389)) (q (w 0x14d2016c05100ae 0x25244a2894b0b52 0xc44372895512b6 0x1361808340806b) (w 0x65c02dc6a3082d 0x229c4a286330b5e 0x17e4a9895b1292 0x50c02686e51daa))) (q (q (w 0xb47438029006a 0x1407986250c56 0x177409e80470042 0xcc02880570016) (w 0x177402e8050800b 0xf7c002400b8016 0x57a002c0190016 0x64a005c577099a)) (q (w 0x664e28051003e 0xcca016c01f0e15 0x93a000c001006e 0x7940f6848f0092) (w 0x15cc11b856b0116 0x271401b80570a9e 0x8c01e811d021e 0x5840008013006e)))) (q (q (q (w 0x1402880090bba 0x403404880408003 0x252445389450d0a 0x3b54199895312b6) (w 0x17740b080138dca 0x14401080010012 0x600c8029000a 0x8c1b583690059)) (q (w 0x140008057000e 0x3b5402f89548003 0x6400480010dca 0x2a000c0210052) (w 0x177401489c5127a 0x1e00080510012 0xe7422b8e9111e5 0x10c12d87cf1016))) (q (q (w 0x14400e80170006 0x17740b08013031e 0x1c02880210012 0xe00280010052) (w 0x25142d7805b0c65 0x254c4ad8949114e 0x243728ed512aa 0x1c014800300a6)) (q (w 0x60108001031e 0x39c553804b1c7d 0xc1ef80008007 0x60158051000a) (w 0xbc01e8113022d 0x13c223835119fe 0x94417b8ce50246 0xac2ee817f008a))))) (q (q (q (q (w 0xe02880090042 0x9ec741801f01b1 0xac31880090006 0x14402b80210002) (w 0x401d89c48003 0x64c4e240018056 0x239415481668007 0x9c4a340059c52)) (q (w 0x229c02c894b151a 0x2524371900d107a 0x256c01289550052 0x1e0048953128a) (w 0x177400381370cc9 0x412c0008f130012 0xc01086e5118e 0xf7c82586e5004a))) (q (q (w 0x1e37280388007 0x1c214815d0921 0x2a8a003c00d0036 0x256c4aa89530b6a) (w 0x1b944a58941114e 0x441e80110012 0x2e37180210006 0x21844a980311291)) (q (w 0x1b944a5895b12aa 0x47a680210052 0x412a005c0090016 0x1e371883d000e) (w 0x4da005c3df0015 0x17748258001002a 0x2e332800b0012 0xf2006c0cf0419)))) (q (q (q (w 0x9c412e827307ca 0xc1218c07040e 0x3bf464840118016 0x4e2b5864b0c1a) (w 0x254c4ad898b1fc5 0x1b944a088a71292 0xa402a86150026 0x412a009c00b0002)) (q (w 0x177400981591c92 0x8400880010012 0x271400581d30cca 0x56c121800c8023) (w 0x444e2800f007e 0x36000800b0006 0x177400080052095 0x64e2800d0012))) (q (w 0x834332856b0751 0x4005800302ba 0xc00383df138a 0x56) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h59 h91 h96 h97 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522499 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z761,Z4149,Z761,Z761⟩,(R u34 (R Z1729 u2 2) 34),(R Z2538 u97 97)⟩,⟨⟨Z281,Z3921,Z281,Z281⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),Z2801⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1161,Z2094,Z3111⟩,⟨⟨Z608,(R Z4070 u96 96),Z608,Z608⟩,(R u59 Z1356 59),Z2269,Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3809,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z786,Z4165,Z786,Z786⟩,Z1781,Z2636⟩,⟨⟨Z314,Z3940,Z314,Z314⟩,(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z2912⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,Z1196,(R u34 Z2137 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z630,Z4099,Z630,Z630⟩,Z1436,(R Z2324 u111 111),Z3560⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3854,(R Z165 u2 2),(R Z165 u2 2)⟩,Z810,(R u98 Z1827 98),Z2697⟩,⟨⟨Z342,Z3960,Z342,Z342⟩,Z1051,Z2028,Z2977⟩,⟨⟨Z519,(R (R Z4035 u91 91) u96 96),Z519,Z519⟩,(R Z1234 u96 96),(R u59 Z2186 59),Z3325⟩,⟨⟨Z654,Z4117,Z654,Z654⟩,Z1501,Z2362,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3901 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z866 65) 82),Z1881,Z2756⟩,⟨⟨Z386,Z3980,Z386,Z386⟩,(R u82 Z1107 82),Z2056,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z562 u91 91),Z4053,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u18 Z1302 18),Z2247,Z3405⟩,⟨⟨Z704,Z4133,Z704,Z704⟩,(R Z1549 u96 96),(R (R Z2458 u47 47) u64 64),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z4153,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z289,(R Z3925 u96 96),Z289,Z289⟩,Z941,(R u98 Z1942 98),Z2859⟩,⟨⟨Z429,Z4006,Z429,Z429⟩,(R Z1178 u119 119),Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z615,(R Z4075 u96 96),Z615,Z615⟩,Z1394,Z2276,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,Z790,Z1792,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z320,Z3945,Z320,Z320⟩,(R u82 Z1000 82),(R Z2006 u111 111),Z2922⟩,⟨⟨(R Z484 u2 2),Z4023,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1200,(R u98 Z2152 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z634,Z4105,Z634,Z634⟩,(R (R Z1443 u91 91) u96 96),Z2332,Z3582⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,Z818,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z346,Z3965,Z346,Z346⟩,Z1064,Z2041,Z2994⟩,⟨⟨Z529,(R Z4040 u91 91),Z529,Z529⟩,Z1248,Z2211,Z3337⟩,⟨⟨Z659,Z4121,Z659,Z659⟩,Z1507,Z2369,Z3633⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3907,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z891 18),Z1893,Z2768⟩,⟨⟨Z398,(R Z3984 u91 91),Z398,Z398⟩,(R u82 Z1115 82),Z2060,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R u82 Z1316 82),Z2254,Z3439⟩,⟨⟨Z720,Z4137,Z720,Z720⟩,(R Z1627 u31 31),Z2472,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z778,Z4157,Z778,Z778⟩,Z1746,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z300,Z3931,Z300,Z300⟩,(R Z967 u91 91),(R u98 Z1949 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4010,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R Z2116 u97 97),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z619,Z4079,Z619,Z619⟩,Z1401,(R (R Z2297 u47 47) u61 61),Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,Z794,(R u34 Z1801 34),Z2678⟩,⟨⟨Z330,Z3951,Z330,Z330⟩,(R u82 Z1010 82),Z2011,(R u125 Z2943 125)⟩,⟨⟨Z498,Z4027,Z498,Z498⟩,Z1214,(R u98 Z2160 98),(R u125 Z3209 125)⟩,⟨⟨Z645,Z4109,Z645,Z645⟩,(R (R Z1469 u31 31) u61 61),Z2341,Z3595⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3878,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z829 u96 96),Z1850,(R u125 Z2731 125)⟩,⟨⟨Z353,Z3971,Z353,Z353⟩,(R u18 Z1077 18),Z2045,Z3007⟩,⟨⟨Z539,(R Z4044 u91 91),Z539,Z539⟩,Z1271,(R (R Z2221 u111 111) u123 123),Z3352⟩,⟨⟨Z669,Z4125,Z669,Z669⟩,Z1516,Z2375,Z3641⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3912,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z902 82),(R Z1903 u97 97),Z2781⟩,⟨⟨Z403,(R Z3988 u96 96),Z403,Z403⟩,Z1126,Z2064,(R u59 Z3073 59)⟩,⟨⟨Z593,Z4061,Z593,Z593⟩,(R u82 Z1329 82),Z2258,Z3456⟩,⟨⟨Z724,Z4141,Z724,Z724⟩,(R (R Z1631 u31 31) u64 64),(R (R Z2484 u111 111) u128 128),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3801,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z782,Z4161,Z782,Z782⟩,Z1770,(R u59 Z2602 59)⟩,⟨⟨Z307,Z3936,Z307,Z307⟩,(R u18 Z974 18),Z1962,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4014,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,(R u34 Z2128 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z624,Z4091,Z624,Z624⟩,Z1411,(R (R Z2302 u47 47) u61 61),Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R u65 Z129 65),(R u65 Z129 65)⟩,Z804,(R u34 Z1813 34),Z2682⟩,⟨⟨Z335,Z3956,Z335,Z335⟩,Z1032,Z2019,(R Z2962 u123 123)⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,Z1227,Z2170,Z3318⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,(R u125 Z1482 125),Z2356,Z3614⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3896,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R u1 Z840 1) 18),Z1867,(R u125 Z2746 125)⟩,⟨⟨Z375,Z3976,Z375,Z375⟩,(R u18 Z1089 18),Z2052,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z547,(R Z4048 u91 91),Z547,Z547⟩,(R u18 Z1290 18),Z2236,Z3380⟩,⟨⟨Z681,Z4129,Z681,Z681⟩,Z1545,Z2380,Z3661⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3916,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z909 82),(R u34 Z1911 34),Z2794⟩,⟨⟨(R u1 Z411 1),Z3996,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1154 u31 31) u55 55),Z2083,(R u59 Z3080 59)⟩,⟨⟨Z599,(R Z4065 u96 96),Z599,Z599⟩,Z1337,Z2265,Z3463⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4145,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u34 (R u1 Z1668 1) 34),Z2488,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z771 u95 95),Z4150,(R Z771 u95 95),(R Z771 u95 95)⟩,(R u98 Z1735 98),(R Z2539 u97 97)⟩,⟨⟨Z282,Z3922,Z282,Z282⟩,Z917,(R u98 Z1936 98),Z2802⟩,⟨⟨(R u1 Z423 1),Z4003,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1167,Z2096,Z3112⟩,⟨⟨Z612,(R Z4072 u96 96),Z612,Z612⟩,(R u59 Z1357 59),Z2270,Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z787,Z4166,Z787,Z787⟩,Z1789,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,(R u82 Z997 82),Z1988,(R u59 Z2914 59)⟩,⟨⟨Z460,(R Z4019 u96 96),Z460,Z460⟩,Z1197,(R u98 Z2145 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z631,Z4101,Z631,Z631⟩,Z1440,Z2329,Z3561⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,Z812,(R u98 Z1828 98),Z2699⟩,⟨⟨Z343,Z3962,Z343,Z343⟩,Z1052,Z2031,Z2978⟩,⟨⟨Z522,(R Z4036 u91 91),Z522,Z522⟩,Z1235,Z2198,Z3327⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,Z1502,Z2364,Z3619⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3902,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z886 18),Z1882,Z2761⟩,⟨⟨Z387,Z3981,Z387,Z387⟩,(R u82 Z1109 82),Z2057,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z564 u91 91),Z4054,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u18 Z1303 18),Z2250,Z3420⟩,⟨⟨Z715,Z4134,Z715,Z715⟩,(R Z1550 u96 96),(R (R Z2459 u47 47) u64 64),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z4154,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,(R u98 Z1740 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z293,Z3928,Z293,Z293⟩,Z950,(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2111 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z616,(R Z4076 u96 96),Z616,Z616⟩,Z1395,Z2283,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,Z791,(R Z1794 u97 97),Z2647⟩,⟨⟨Z323,(R Z3946 u96 96),Z323,Z323⟩,(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R u59 Z2926 59)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,Z1202,(R u98 Z2154 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z637,Z4106,Z637,Z637⟩,(R (R Z1445 u91 91) u96 96),Z2333,Z3589⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,Z821,(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z347,(R Z3966 u96 96),Z347,Z347⟩,Z1065,Z2042,Z2995⟩,⟨⟨Z530,(R Z4041 u91 91),Z530,Z530⟩,Z1254,(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨⟨Z660,Z4122,Z660,Z660⟩,Z1510,Z2370,Z3635⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3908,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z894 18),Z1894,Z2776⟩,⟨⟨Z399,Z3985,Z399,Z399⟩,(R u82 Z1119 82),Z2061,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z586,Z4058,Z586,Z586⟩,(R u82 Z1323 82),Z2255,Z3445⟩,⟨⟨Z721,Z4138,Z721,Z721⟩,(R (R Z1628 u31 31) u64 64),Z2474,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,Z4158,Z779,Z779⟩,Z1753,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z302,Z3933,Z302,Z302⟩,(R Z969 u91 91),(R u98 Z1950 98),Z2901⟩,⟨⟨(R u65 Z443 65),Z4011,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1184,(R u34 Z2119 34),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z620,Z4081,Z620,Z620⟩,Z1404,(R (R Z2299 u47 47) u61 61),Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,Z795,(R u34 Z1802 34),Z2679⟩,⟨⟨Z331,Z3952,Z331,Z331⟩,(R u82 Z1011 82),Z2013,(R u125 Z2944 125)⟩,⟨⟨(R Z507 u66 66),Z4028,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1215,(R u98 Z2161 98),(R u125 Z3211 125)⟩,⟨⟨Z646,Z4110,Z646,Z646⟩,(R (R Z1470 u31 31) u61 61),Z2343,Z3596⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,(R u18 (R u1 Z833 1) 18),Z1852,(R u125 Z2743 125)⟩,⟨⟨Z356,Z3972,Z356,Z356⟩,(R u18 Z1081 18),Z2046,Z3015⟩,⟨⟨Z542,(R Z4045 u91 91),Z542,Z542⟩,(R Z1282 u91 91),(R (R Z2222 u111 111) u123 123),Z3359⟩,⟨⟨Z670,Z4126,Z670,Z670⟩,Z1525,Z2376,Z3642⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3913,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z903 82),(R Z1904 u97 97),Z2782⟩,⟨⟨Z405,Z3991,Z405,Z405⟩,Z1129,Z2070,(R u59 Z3074 59)⟩,⟨⟨Z594,Z4062,Z594,Z594⟩,(R u82 Z1331 82),Z2259,Z3458⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4142,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1632 u64 64),(R (R Z2485 u111 111) u128 128),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3803,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z783,Z4162,Z783,Z783⟩,Z1777,(R u59 Z2603 59)⟩,⟨⟨Z308,Z3937,Z308,Z308⟩,(R u18 Z981 18),(R (R Z1979 u47 47) u55 55),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4015,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1190,(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z625,Z4093,Z625,Z625⟩,Z1412,Z2307,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,Z805,(R u34 Z1814 34),Z2690⟩,⟨⟨Z336,Z3957,Z336,Z336⟩,Z1038,Z2020,Z2965⟩,⟨⟨Z513,Z4032,Z513,Z513⟩,(R Z1229 u96 96),(R u59 Z2173 59),Z3319⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R u125 Z1493 125),Z2357,Z3615⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3897,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 (R u65 Z859 65) 82),Z1874,(R Z2749 u119 119)⟩,⟨⟨Z377,Z3977,Z377,Z377⟩,(R u18 Z1094 18),Z2053,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z551,(R Z4049 u91 91),Z551,Z551⟩,(R u18 Z1296 18),Z2240,Z3385⟩,⟨⟨Z692,Z4130,Z692,Z692⟩,Z1546,Z2435,Z3680⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3917,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z910 82),(R u34 Z1917 34),Z2795⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1155 u31 31) u55 55),Z2088,(R u59 Z3081 59)⟩,⟨⟨Z603,(R Z4067 u96 96),Z603,Z603⟩,(R u59 Z1345 59),Z2266,Z3464⟩,⟨⟨Z751,Z4146,Z751,Z751⟩,(R u34 (R u1 Z1669 1) 34),Z2512,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z772 u111 111),Z4151,(R Z772 u111 111),(R Z772 u111 111)⟩,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z287,(R Z3923 u91 91),Z287,Z287⟩,Z934,(R u98 Z1937 98),Z2804⟩,⟨⟨(R u1 Z424 1),Z4004,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1176 u95 95),Z2102,Z3117⟩,⟨⟨Z613,(R Z4073 u96 96),Z613,Z613⟩,(R u59 Z1361 59),Z2271,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z788,Z4167,Z788,Z788⟩,Z1790,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z317,Z3943,Z317,Z317⟩,(R u82 Z998 82),Z1991,(R u59 Z2915 59)⟩,⟨⟨Z462,Z4020,Z462,Z462⟩,Z1198,(R u98 Z2148 98),(R u125 Z3175 125)⟩,⟨⟨Z632,Z4103,Z632,Z632⟩,(R (R Z1441 u91 91) u96 96),Z2330,Z3568⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,Z814,(R u98 Z1829 98),Z2700⟩,⟨⟨Z344,Z3963,Z344,Z344⟩,Z1053,Z2039,Z2989⟩,⟨⟨Z524,(R Z4038 u91 91),Z524,Z524⟩,Z1236,Z2200,Z3328⟩,⟨⟨Z657,Z4119,Z657,Z657⟩,Z1503,Z2367,Z3620⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3903 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z887 18),Z1886,Z2762⟩,⟨⟨Z392,Z3982,Z392,Z392⟩,(R u82 Z1113 82),Z2058,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R u18 Z1305 18),Z2252,Z3424⟩,⟨⟨Z718,Z4135,Z718,Z718⟩,(R Z1552 u96 96),(R (R Z2460 u47 47) u64 64),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z4155,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R Z296 u66 66),Z3929,(R Z296 u66 66),(R Z296 u66 66)⟩,Z962,(R u98 Z1944 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2112 u97 97),(R Z3121 u123 123)⟩,⟨⟨Z617,(R Z4077 u96 96),Z617,Z617⟩,Z1399,Z2285,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,Z792,(R Z1795 u97 97),Z2652⟩,⟨⟨Z328,Z3949,Z328,Z328⟩,(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),(R u59 Z2927 59)⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,Z1211,(R u98 Z2157 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z638,Z4107,Z638,Z638⟩,Z1447,Z2335,Z3591⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3875,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z824 u96 96),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z348,Z3969,Z348,Z348⟩,Z1071,Z2043,Z3003⟩,⟨⟨Z531,(R Z4042 u91 91),Z531,Z531⟩,Z1259,(R Z2218 u111 111),Z3341⟩,⟨⟨Z667,Z4123,Z667,Z667⟩,Z1513,Z2371,Z3637⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3909,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 (R Z900 u2 2) 18),(R Z1899 u97 97),Z2778⟩,⟨⟨Z400,Z3986,Z400,Z400⟩,(R u82 Z1120 82),Z2062,(R u59 Z3042 59)⟩,⟨⟨Z588,Z4059,Z588,Z588⟩,(R u82 Z1325 82),Z2256,Z3451⟩,⟨⟨Z722,Z4139,Z722,Z722⟩,(R (R Z1629 u31 31) u64 64),Z2476,Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3799,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z780,Z4159,Z780,Z780⟩,Z1763,Z2594⟩,⟨⟨Z304,Z3934,Z304,Z304⟩,Z970,Z1955,Z2904⟩,⟨⟨(R u65 Z446 65),Z4012,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1185,(R u34 Z2125 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z621,Z4083,Z621,Z621⟩,Z1406,(R (R Z2300 u47 47) u61 61),Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,Z796,(R u34 Z1810 34),Z2680⟩,⟨⟨Z333,Z3954,Z333,Z333⟩,(R u82 Z1012 82),Z2016,Z2946⟩,⟨⟨(R Z509 u66 66),Z4029,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1218,(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,(R (R Z1471 u31 31) u61 61),Z2345,Z3604⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 (R u1 Z836 1) 18),Z1854,(R u125 Z2744 125)⟩,⟨⟨Z369,Z3974,Z369,Z369⟩,(R u18 Z1087 18),Z2047,Z3016⟩,⟨⟨Z543,(R Z4046 u91 91),Z543,Z543⟩,(R Z1285 u91 91),Z2223,Z3373⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,Z1532,Z2378,Z3644⟩⟩,⟨⟨⟨Z244,Z3914,Z244,Z244⟩,(R u82 Z906 82),Z1905,Z2783⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,(R (R Z1151 u31 31) u55 55),Z2076,(R u59 Z3075 59)⟩,⟨⟨Z595,Z4063,Z595,Z595⟩,(R u82 Z1332 82),Z2261,Z3460⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4143,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u111 111) u128 128),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3806,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z784,Z4163,Z784,Z784⟩,Z1778,Z2623⟩,⟨⟨Z309,Z3938,Z309,Z309⟩,(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4016,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1191,(R u34 Z2132 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z626,Z4095,Z626,Z626⟩,Z1413,Z2309,Z3543⟩⟩,⟨⟨⟨Z158,Z3849,Z158,Z158⟩,Z807,(R u34 Z1815 34),Z2691⟩,⟨⟨Z340,Z3958,Z340,Z340⟩,Z1043,Z2021,Z2966⟩,⟨⟨Z517,Z4033,Z517,Z517⟩,(R Z1232 u96 96),(R u59 Z2180 59),Z3321⟩,⟨⟨Z652,Z4115,Z652,Z652⟩,(R Z1494 u95 95),Z2358,Z3616⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3899,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 (R u65 Z862 65) 82),Z1877,Z2753⟩,⟨⟨Z378,Z3978,Z378,Z378⟩,(R u18 Z1095 18),Z2054,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z556,(R Z4050 u96 96),Z556,Z556⟩,(R u18 Z1297 18),Z2241,Z3395⟩,⟨⟨Z694,Z4131,Z694,Z694⟩,(R Z1547 u96 96),Z2453,Z3682⟩⟩,⟨⟨⟨Z275,Z3918,Z275,Z275⟩,(R u82 Z912 82),(R u34 Z1918 34),Z2799⟩,⟨⟨(R u1 Z417 1),Z3998,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1156,Z2091,Z3085⟩,⟨⟨Z605,(R Z4068 u96 96),Z605,Z605⟩,(R u59 Z1350 59),Z2267,Z3465⟩,⟨⟨Z752,Z4147,Z752,Z752⟩,(R u34 Z1719 34),Z2525,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3764,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z773 u95 95) u111 111),Z4152,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z288,Z3924,Z288,Z288⟩,Z935,(R u98 Z1938 98),Z2805⟩,⟨⟨(R u1 Z426 1),Z4005,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1177 u95 95) u119 119),Z2103,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z614,(R Z4074 u96 96),Z614,Z614⟩,(R Z1362 u31 31),Z2275,Z3493⟩⟩,⟨⟨⟨Z113,Z3817,Z113,Z113⟩,Z789,Z1791,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z318,(R Z3944 u91 91),Z318,Z318⟩,(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R u59 Z2916 59)⟩,⟨⟨Z472,Z4022,Z472,Z472⟩,Z1199,(R u98 Z2151 98),Z3177⟩,⟨⟨Z633,Z4104,Z633,Z633⟩,(R (R Z1442 u91 91) u96 96),Z2331,Z3572⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,Z816,(R u98 Z1836 98),Z2710⟩,⟨⟨Z345,(R Z3964 u91 91),Z345,Z345⟩,Z1063,Z2040,Z2992⟩,⟨⟨Z525,(R Z4039 u91 91),Z525,Z525⟩,Z1247,Z2205,Z3335⟩,⟨⟨Z658,Z4120,Z658,Z658⟩,Z1504,Z2368,Z3632⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3906,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z890 18),Z1892,Z2767⟩,⟨⟨Z395,(R Z3983 u91 91),Z395,Z395⟩,(R u82 Z1114 82),Z2059,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z568,Z4056,Z568,Z568⟩,Z1311,Z2253,Z3434⟩,⟨⟨Z719,Z4136,Z719,Z719⟩,Z1620,(R Z2461 u64 64),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z777,Z4156,Z777,Z777⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z299 u66 66),Z3930,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z964 u91 91),(R u98 Z1948 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4009,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z618,(R Z4078 u96 96),Z618,Z618⟩,Z1400,Z2294,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,Z793,(R Z1796 u97 97),Z2671⟩,⟨⟨Z329,Z3950,Z329,Z329⟩,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R u59 Z2928 59)⟩,⟨⟨Z497,Z4026,Z497,Z497⟩,Z1212,(R u98 Z2158 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z639,Z4108,Z639,Z639⟩,Z1455,Z2339,Z3594⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3877,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z828 u96 96),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z349,Z3970,Z349,Z349⟩,Z1074,Z2044,Z3004⟩,⟨⟨Z536,(R Z4043 u91 91),Z536,Z536⟩,Z1267,(R (R Z2219 u111 111) u123 123),Z3343⟩,⟨⟨Z668,Z4124,Z668,Z668⟩,Z1515,Z2374,Z3639⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3911,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z901 82),(R Z1901 u97 97),Z2779⟩,⟨⟨Z401,(R Z3987 u96 96),Z401,Z401⟩,(R u82 Z1121 82),Z2063,Z3071⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,(R u82 Z1328 82),Z2257,Z3452⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2482 u111 111) u128 128),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3800,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z781,Z4160,Z781,Z781⟩,Z1765,(R u59 Z2596 59)⟩,⟨⟨Z305,Z3935,Z305,Z305⟩,(R u18 Z972 18),Z1958,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4013,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,(R u34 Z2126 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,Z1407,(R Z2301 u61 61),Z3538⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,Z797,(R u34 Z1811 34),Z2681⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,Z1023,Z2018,(R u125 Z2955 125)⟩,⟨⟨(R Z510 u66 66),Z4030,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1224,Z2166,Z3317⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,(R (R Z1473 u31 31) u61 61),Z2354,Z3613⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3895,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 (R u1 Z838 1) 18),Z1866,Z2745⟩,⟨⟨Z372,Z3975,Z372,Z372⟩,(R u18 Z1088 18),Z2051,Z3017⟩,⟨⟨Z545,(R Z4047 u91 91),Z545,Z545⟩,Z1288,Z2229,Z3378⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,Z1534,Z2379,Z3651⟩⟩,⟨⟨⟨Z247,Z3915,Z247,Z247⟩,(R u82 Z907 82),(R u34 Z1910 34),Z2793⟩,⟨⟨(R u1 Z408 1),Z3995,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1153 u31 31) u55 55),Z2077,(R u59 Z3079 59)⟩,⟨⟨Z597,Z4064,Z597,Z597⟩,(R u82 Z1334 82),Z2262,Z3462⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4144,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3808,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z785,Z4164,Z785,Z785⟩,Z1780,Z2630⟩,⟨⟨Z310,Z3939,Z310,Z310⟩,(R u18 Z984 18),(R (R Z1983 u47 47) u55 55),(R Z2911 u128 128)⟩,⟨⟨Z455,(R Z4017 u91 91),Z455,Z455⟩,Z1192,(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z628,Z4097,Z628,Z628⟩,Z1418,(R u125 Z2322 125),Z3553⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3852,(R Z164 u2 2),(R Z164 u2 2)⟩,Z808,(R u98 Z1826 98),Z2696⟩,⟨⟨Z341,Z3959,Z341,Z341⟩,Z1046,Z2025,Z2972⟩,⟨⟨Z518,(R Z4034 u91 91),Z518,Z518⟩,(R Z1233 u96 96),Z2185,Z3323⟩,⟨⟨Z653,Z4116,Z653,Z653⟩,Z1500,Z2359,Z3617⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3900,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R u65 Z864 65) 82),Z1880,Z2755⟩,⟨⟨Z384,Z3979,Z384,Z384⟩,(R u82 Z1103 82),Z2055,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z559 u91 91),Z4051,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u18 Z1299 18),Z2242,Z3399⟩,⟨⟨Z695,Z4132,Z695,Z695⟩,(R Z1548 u96 96),(R (R Z2456 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨Z277,Z3919,Z277,Z277⟩,(R u82 Z914 82),(R u34 Z1922 34),Z2800⟩,⟨⟨(R u1 Z420 1),Z3999,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1158,Z2093,Z3091⟩,⟨⟨Z606,(R Z4069 u96 96),Z606,Z606⟩,(R u59 Z1351 59),Z2268,Z3467⟩,⟨⟨Z755,Z4148,Z755,Z755⟩,(R u34 Z1720 34),(R Z2537 u97 97),Z3759⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
