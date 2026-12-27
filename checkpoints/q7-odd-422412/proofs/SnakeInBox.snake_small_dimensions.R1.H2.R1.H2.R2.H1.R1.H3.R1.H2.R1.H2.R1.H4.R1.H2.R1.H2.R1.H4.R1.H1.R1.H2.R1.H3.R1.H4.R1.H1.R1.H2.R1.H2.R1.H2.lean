import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119859653066816) (lf 90119) (lf 90119)) (lf 102816082665643) (lf 133605092925651) (lf 3490077)) (node (node (lf 43432789794823) (lf 16241279077) (lf 43432789794823) (lf 43432789794823)) (lf 16174817457) (lf 1558295504352788506) (lf 3211601)) (node (lf 10330320810210796666888) (lf 1548349) (lf 132506789404873) (lf 95667712540696)) (node (lf 12953329817) (lf 15638012103) (lf 68727329415253) (lf 14631067738))) (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 16443416787) (lf 3309863)) (node (node (lf 936845490254872712) (lf 136355548954736) (lf 936845490254872712) (lf 936845490254872712)) (lf 1482805) (lf 121510666338508) (lf 3440993)) (node (lf 50031738724379) (lf 106115557138589) (lf 15906726059) (lf 95667980976156)) (node (lf 1417379) (lf 99739700883462732043010058) (lf 942167) (lf 100067235512366))) (node (node (node (lf 900812294652502150) (lf 119861129461846) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360112928808026126) (lf 119311441649815) (lf 3473723)) (node (lf 12013723795) (lf 12282290327) (lf 1876069) (lf 3506539)) (node (lf 981886983818403986) (lf 811075) (lf 1067481769849749676) (lf 1335326)) (node (lf 127005338443943) (lf 15906480331) (lf 1990843) (lf 102266795671606))) (node (node (node (lf 13624369291) (lf 133055537627226) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 66526963769369) (lf 3260741)) (node (lf 17044108140551) (lf 16711688345) (lf 128108608643239) (lf 3309943)) (node (lf 1288047087694561294) (lf 98531217821732469624815622) (lf 7852679251) (lf 16643981342)) (node (lf 11342766217) (lf 62127843434573) (lf 3350935) (lf 12482797626)))) (node (node (node (node (lf 1138823) (lf 126456722931776) (lf 1138823) (lf 1138823)) (lf 129204227498123) (lf 133605092909203) (lf 3440927)) (node (node (lf 11745222791) (lf 1015909) (lf 11745222791) (lf 11745222791)) (lf 63225878470707) (lf 1810525) (lf 3342675)) (node (lf 84122774184073) (lf 68723839311931) (lf 136905372803273) (lf 10201186328)) (node (lf 417827) (lf 14027399305) (lf 112434528969722038816768052) (lf 1876131))) (node (node (node (lf 13355786375) (lf 1015875) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 14564368533) (lf 3244331)) (node (node (lf 1812127763) (lf 16644014200) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 53332287299617) (lf 3539297)) (node (lf 50029859659787) (lf 1581121) (lf 68727060930667) (lf 10469621788)) (node (lf 1482925) (lf 128656552321162) (lf 712759) (lf 11677581358))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 118761685827734) (lf 3326269)) (node (lf 14161436819) (lf 16711606453) (lf 958565) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 696393) (lf 1657386792527724592) (lf 12885426206)) (node (lf 127005338427527) (lf 14027432077) (lf 133056612221114) (lf 117659958689846))) (node (node (node (lf 10537246859) (lf 1876064) (lf 10537246859) (lf 10537246859)) (lf 106114751783081) (lf 136903762043081) (lf 3211591)) (node (lf 30238650327047) (lf 1116992775226982552) (lf 127558852821158) (lf 3187075)) (node (lf 35736342749213) (lf 117661167575174) (lf 7718330419) (lf 12214255651)) (node (lf 1384585) (lf 62128917192781) (lf 3383707) (lf 12483035194)))) (node (node (node (node (lf 1335435) (lf 136352327729216) (lf 1335435) (lf 1335435)) (lf 8633913991695816810658) (lf 1744981) (lf 3178789)) (node (node (lf 14026907785) (lf 133056342933606) (lf 14026907785) (lf 14026907785)) (lf 133602945179827) (lf 53332555816989) (lf 3359067)) (node (lf 10268876937) (lf 68723839311925) (lf 1925227) (lf 15369175064)) (node (lf 1466531) (lf 8560262142083443769480) (lf 1117027414004498612) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 827470) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 1761367) (lf 3506479)) (node (lf 5570256915) (lf 1482901) (lf 1585320401054597152) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 1441187618913386528) (lf 110016382146554406048989228) (lf 15369207836)) (node (lf 1368103) (lf 6241755211) (lf 8121131097) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 53332287348809) (lf 3440961)) (node (lf 86321931657363) (lf 12282306713) (lf 2007269) (lf 3482023)) (node (lf 8117414157133615939732) (lf 1876169) (lf 132506990739664) (lf 14630469662)) (node (lf 8486322021408760414342) (lf 8707854109071898132620) (lf 1711436585126035516) (lf 15369420854))) (node (node (node (lf 11611119757) (lf 16241279072) (lf 11611119757) (lf 11611119757)) (lf 132504104607919) (lf 1117012018828214424) (lf 3195211)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 1908841) (lf 3416479)) (node (lf 53330676293663) (lf 7047028807) (lf 134706483716307) (lf 12885426211)) (node (lf 58827026571307) (lf 16174948553) (lf 3424531) (lf 128655343566906)))) (node (node (node (node (lf 1006706695) (lf 14630469699) (lf 1006706695) (lf 1006706695)) (lf 3288703019) (lf 7852466261) (lf 3309861)) (node (node (lf 936836692953890952) (lf 133056611369066) (lf 936836692953890952) (lf 936836692953890952)) (lf 133602945163411) (lf 68725987057741) (lf 3539291)) (node (lf 1269787) (lf 106115557187757) (lf 1630362445917274154) (lf 133051108442136)) (node (lf 368681) (lf 58829979639883) (lf 991335) (lf 16643981347))) (node (node (node (lf 1188989886728839174) (lf 16107044942) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 1433647) (lf 5839151175) (lf 3326259)) (node (lf 10403094675) (lf 3691405335) (lf 133606435250403) (lf 3342697)) (node (lf 120407060603019) (lf 106115489988768) (lf 130307900154029) (lf 133051376877596)) (node (lf 56628540203047) (lf 5436448781) (lf 16712016089) (lf 131953073193006))) (node (node (node (lf 10403045515) (lf 15369715802) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 66526963769429) (lf 3547567)) (node (lf 117108525703317) (lf 16711688373) (lf 7047274535) (lf 3342709)) (node (lf 18144022454287) (lf 125358554317000) (lf 132506722107568) (lf 15435874334)) (node (lf 3288670217) (lf 1504246261309030414) (lf 3227907) (lf 133053121708086))) (node (node (node (lf 1171471) (lf 15436914790) (lf 1171471) (lf 1171471)) (lf 16174686381) (lf 50033349713947) (lf 3408207)) (node (lf 118209782145171) (lf 12685107371) (lf 62129453998121) (lf 3383707)) (node (lf 53330676293657) (lf 7047159881) (lf 133605898215603) (lf 1335374)) (node (lf 58827831861259) (lf 63228026216531) (lf 3293463) (lf 12483264570))))) (node (node (node (node (node (lf 155655) (lf 12885688384) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 118211795902611) (lf 3522845)) (node (node (lf 43433863536647) (lf 16242221170) (lf 43433863536647) (lf 43433863536647)) (lf 1466419) (lf 121510733439131) (lf 3162451)) (node (lf 10330573015638421454868) (lf 35738222026805) (lf 132506789404841) (lf 100065759117336)) (node (lf 105563922071704) (lf 13490512009) (lf 68727329415221) (lf 786467))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 14295916693) (lf 3326247)) (node (node (lf 1204243) (lf 16107143280) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 121510666338460) (lf 3473761)) (node (lf 32437673615379) (lf 106115557073053) (lf 15772442795) (lf 100066027552796)) (node (lf 1482915) (lf 99740291233316286277107722) (lf 942135) (lf 102266258800686))) (node (node (node (lf 1138699) (lf 14362083414) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 118211661586583) (lf 3506491)) (node (lf 14161207443) (lf 100617260679318) (lf 827491) (lf 3539307)) (node (lf 981886983818403978) (lf 598083) (lf 1974385) (lf 11677319198)) (node (lf 127005875314855) (lf 13758980237) (lf 1925339) (lf 105565330604086))) (node (node (node (lf 13624500363) (lf 136354072559706) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 30238650343447) (lf 16711491737) (lf 128108608413863) (lf 3342711)) (node (lf 1288046537603203086) (lf 127008023060679) (lf 7852679219) (lf 1015838)) (node (lf 15637749927) (lf 53331750412361) (lf 3482023) (lf 12482887738)))) (node (node (node (node (lf 1204359) (lf 128655746220096) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 1089990970954121427) (lf 3473695)) (node (node (lf 95667109314694) (lf 1876092) (lf 95667109314694) (lf 95667109314694)) (lf 63225878437907) (lf 53332555817045) (lf 3178841)) (node (lf 10268893333) (lf 68723570860085) (lf 136905372803241) (lf 117657945423896)) (node (lf 811043) (lf 15638143177) (lf 136905641320661) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 14362001486) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 16443482325) (lf 3359023)) (node (lf 3422740499) (lf 11363716799950764785684) (lf 1585320401323098192) (lf 3162467)) (node (lf 50031738740763) (lf 35738221944865) (lf 68726792478797) (lf 117658213859356)) (node (lf 1876141) (lf 128657491845258) (lf 13798705061769037660214) (lf 117659421818926))) (node (node (node (lf 2885804043) (lf 128657222615126) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 118211594469526) (lf 3350935)) (node (lf 7748434236364146507923) (lf 12953510057) (lf 1876195) (lf 3375473)) (node (lf 103914654638221) (lf 11953940565911115726914) (lf 1657386792259289136) (lf 548894)) (node (lf 127005875298439) (lf 15906611405) (lf 1711436585663037532) (lf 119858981978166))) (node (node (node (lf 11610988683) (lf 15435874400) (lf 11610988683) (lf 11610988683)) (lf 11879702697) (lf 119311441666201) (lf 3342663)) (node (lf 47830836371463) (lf 1116998272785121432) (lf 1044962122311188646) (lf 3219847)) (node (lf 53328528793629) (lf 126457260597382) (lf 7718199347) (lf 12215148598)) (node (lf 1908905) (lf 62128917192777) (lf 3178761) (lf 12483076154)))) (node (node (node (node (lf 1335443) (lf 12885917760) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 5973385299) (lf 3195173)) (node (node (lf 14027202701) (lf 136354877866086) (lf 14027202701) (lf 14027202701)) (lf 102816485367955) (lf 68725718605909) (lf 3391835)) (node (lf 119307280490633) (lf 68723839311917) (lf 59930564976683) (lf 126454038577176)) (node (lf 1859747) (lf 1663051) (lf 1103514964915290292) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 1876046) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 5973401683) (lf 3522863)) (node (lf 5570453523) (lf 2007221) (lf 12986944727638820388896) (lf 3178857)) (node (lf 102814874558611) (lf 175926222913568) (lf 110016824868412175078228012) (lf 126454307012636)) (node (lf 30239724216359) (lf 7315497035) (lf 8121032793) (lf 15369355310))) (node (node (node (lf 10403029131) (lf 14362312790) (lf 10403029131) (lf 10403029131)) (lf 1450033) (lf 66526963769431) (lf 3473729)) (node (lf 117108257235091) (lf 16711606441) (lf 1892455) (lf 3506545)) (node (lf 8117414157133615939724) (lf 1745101) (lf 132506990739632) (lf 786462)) (node (lf 1384489) (lf 44535523139599) (lf 3162371) (lf 126456051843126))) (node (node (node (lf 13758603405) (lf 16643981408) (lf 13758603405) (lf 13758603405)) (lf 16174686383) (lf 1794139) (lf 3244363)) (node (lf 118207768879251) (lf 1414163272303001626) (lf 62129454243913) (lf 3473789)) (node (lf 35736342732825) (lf 4899528713) (lf 16309313747) (lf 12886237248)) (node (lf 58827831877675) (lf 131955422757064) (lf 3162391) (lf 131953878499386)))) (node (node (node (node (lf 1543626759) (lf 786499) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 7852433429) (lf 3326245)) (node (node (lf 936845489046913160) (lf 136355146301546) (lf 936845489046913160) (lf 936845489046913160)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3318163)) (node (lf 17044376608779) (lf 106115557187741) (lf 1630361895557480490) (lf 136349643374616)) (node (lf 434217) (lf 50033081278475) (lf 991319) (lf 16644333688))) (node (node (node (lf 10268778631) (lf 16241279054) (lf 10268778631) (lf 10268778631)) (lf 1360113478899417126) (lf 5839151127) (lf 3473717)) (node (lf 12013707411) (lf 3691307031) (lf 1053968771944571042) (lf 3359083)) (node (lf 120409073885339) (lf 581699) (lf 132507057627309) (lf 136349911810076)) (node (lf 56628003266567) (lf 7315628109) (lf 136905574121688) (lf 133052584837166))) (node (node (node (lf 11476787339) (lf 126458467762266) (lf 11476787339) (lf 11476787339)) (lf 62125695688745) (lf 53332287332377) (lf 3178821)) (node (lf 954862087250813074) (lf 16711590041) (lf 6913024071) (lf 3162487)) (node (lf 17044242358287) (lf 1630279) (lf 1085497268139327664) (lf 15704342558)) (node (lf 7046832169) (lf 1504245711217672206) (lf 3260675) (lf 136351656640566))) (node (node (node (lf 25840603750411) (lf 15705350250) (lf 25840603750411) (lf 25840603750411)) (lf 12953460905) (lf 1558296054712647754) (lf 3457359)) (node (lf 118209782145159) (lf 12550824107) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 10805813401) (lf 99135754527527676485877768) (lf 1099011914909499570) (lf 14362001443)) (node (lf 90067113590792198824411146) (lf 63228026183699) (lf 3424537) (lf 12885450816))))) (node (node (node (node (node (lf 548871) (lf 12885729344) (lf 548871) (lf 548871)) (lf 129204361732267) (lf 133605361377491) (lf 3359007)) (node (node (lf 43433863667727) (lf 16643981413) (lf 43433863667727) (lf 43433863667727)) (lf 32439284441139) (lf 14698569931) (lf 3277139)) (node (lf 10330573015638421454856) (lf 35738222026797) (lf 136904835915977) (lf 102264782405656)) (node (lf 319523) (lf 14564335817) (lf 68727597867093) (lf 1335392))) (node (node (node (lf 9597689991) (lf 16241279043) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 14832836821) (lf 3162411)) (node (node (lf 1543675923) (lf 136355683172466) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 121510666272924) (lf 3490145)) (node (lf 50029859659795) (lf 864795044787683500) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 1417385) (lf 120410282221707) (lf 843863) (lf 105564793733166))) (node (node (node (lf 1006739467) (lf 14362124374) (lf 1006739467) (lf 1006739467)) (lf 96218744414351) (lf 118761685926086) (lf 3522875)) (node (lf 12013756563) (lf 12953510069) (lf 860261) (lf 3244397)) (node (lf 981886983751221386) (lf 630851) (lf 1657386792527921232) (lf 12214255646)) (node (lf 100617059360903) (lf 14832771277) (lf 1925307) (lf 12214362166))) (node (node (node (lf 7453250302387237781643) (lf 14630748250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702701) (lf 136903762043093) (lf 3342661)) (node (lf 47830836387863) (lf 864791196094234776) (lf 127008828350631) (lf 3424633)) (node (lf 1318945) (lf 118210990497927) (lf 64329148424243) (lf 11677319203)) (node (lf 1450153) (lf 62127843434569) (lf 3514795) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 981902380739747986) (lf 3490079)) (node (node (lf 10805698701) (lf 128658296356966) (lf 10805698701) (lf 10805698701)) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3211609)) (node (lf 10805780631) (lf 68723570860077) (lf 9150634525732254580904) (lf 119856968712216)) (node (lf 1368227) (lf 14564270217) (lf 136905641320629) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 14630469710) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 16443416725) (lf 3408175)) (node (lf 5570224147) (lf 1482931) (lf 1585320401323098144) (lf 3195235)) (node (lf 50031738707987) (lf 175926223011888) (lf 68727060930637) (lf 119857237147676)) (node (lf 1876149) (lf 1679437) (lf 2039929) (lf 119858445107246))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 96768768688270) (lf 1777753) (lf 3375425)) (node (lf 1220629) (lf 12953510041) (lf 1908965) (lf 3408241)) (node (lf 6936696433977169445004) (lf 1679561) (lf 132507057856721) (lf 639006)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 1711436585663037500) (lf 12214599734))) (node (node (node (lf 95118293049483) (lf 15704342624) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849705) (lf 136903762043033) (lf 3424585)) (node (lf 47832447049751) (lf 1531963) (lf 127558852591782) (lf 3375485)) (node (lf 35736342749209) (lf 1646665) (lf 16443662563) (lf 12482723875)) (node (lf 15637749897) (lf 12396716465226540220488) (lf 3326217) (lf 15369453626)))) (node (node (node (node (lf 89070240874630) (lf 639043) (lf 89070240874630) (lf 89070240874630)) (lf 8633913990596238000266) (lf 7852433491) (lf 3227941)) (node (node (lf 14027202721) (lf 15436054630) (lf 14027202721) (lf 14027202721)) (lf 102816619585683) (lf 68725718605853) (lf 3473755)) (node (lf 14563877013) (lf 68723839311901) (lf 1630362445917470794) (lf 128653061865496)) (node (lf 368675) (lf 50033081294923) (lf 1117027413064843444) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 15435874382) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 5973401671) (lf 3162419)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 1859683) (lf 3211625)) (node (lf 120407060603027) (lf 12953559201) (lf 132507057873101) (lf 128653330300956)) (node (lf 56628003282983) (lf 6241787981) (lf 66528306077785) (lf 126455514972206))) (node (node (node (lf 11476770955) (lf 14630518874) (lf 11476770955) (lf 11476770955)) (lf 35737416622125) (lf 53332287348761) (lf 3506497)) (node (lf 99516339626131) (lf 16711606425) (lf 7047274595) (lf 3539313)) (node (lf 8117414155484147122316) (lf 1876173) (lf 1085497268139327664) (lf 827422)) (node (lf 3288670247) (lf 1504246261309063238) (lf 3187075) (lf 128655075131446))) (node (node (node (lf 13758734477) (lf 1015904) (lf 13758734477) (lf 13758734477)) (lf 12953460909) (lf 51133398278171) (lf 3342667)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 62129454243881) (lf 3506557)) (node (lf 53328528777241) (lf 5973352521) (lf 16309313715) (lf 1335363)) (node (lf 58827831894059) (lf 1728595) (lf 3211543) (lf 133053390143546)))) (node (node (node (node (lf 2617368583) (lf 1876035) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 14564368595) (lf 3162407)) (node (node (lf 936845490254889100) (lf 15704490090) (lf 936845490254889100) (lf 936845490254889100)) (lf 8929043885775664726162) (lf 121510733455517) (lf 3375457)) (node (lf 32437673631771) (lf 103916399665309) (lf 15906726115) (lf 10201563160)) (node (lf 434221) (lf 58829174300683) (lf 991287) (lf 1015843))) (node (node (node (lf 11342651529) (lf 16643981390) (lf 11342651529) (lf 11342651529)) (lf 1360113478899417102) (lf 5839052823) (lf 3359035)) (node (lf 14161191059) (lf 12282388647) (lf 1089997568963535010) (lf 3391851)) (node (lf 120409073868947) (lf 614467) (lf 1080994218402152652) (lf 10469998620)) (node (lf 88859811120682653817520134) (lf 7315496973) (lf 1990891) (lf 136351119769646))) (node (node (node (lf 13624270987) (lf 128657491050586) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 66526963769417) (lf 3195205)) (node (lf 1237015) (lf 12953395353) (lf 6912794663) (lf 3211639)) (node (lf 1288047087694594070) (lf 43435608825863) (lf 1990771) (lf 16107044894)) (node (lf 11879653543) (lf 1712209) (lf 3293443) (lf 12214829110))) (node (node (node (lf 43432789794827) (lf 16107044965) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607913) (lf 1558296054712647706) (lf 3490127)) (node (lf 819738705199775878) (lf 12550758555) (lf 108807751456828358694338600) (lf 10200793112)) (node (lf 106113677893785) (lf 14027399367) (lf 2007157) (lf 14362632278)) (node (lf 90068884478223274941366282) (lf 102158438002440724053245970) (lf 3522841) (lf 12885540928))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369502784) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 120410953375891) (lf 3408159)) (node (node (lf 11745222795) (lf 16644874360) (lf 11745222795) (lf 11745222795)) (lf 32439284424723) (lf 990912328639266970) (lf 3293523)) (node (lf 10330573015638421438472) (lf 35738222026781) (lf 136904835915945) (lf 105563317338136)) (node (lf 352291) (lf 15638077641) (lf 68727597867061) (lf 1335397))) (node (node (node (lf 11208302727) (lf 16643981379) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 16443449557) (lf 3195179)) (node (node (lf 1812111379) (lf 16241361010) (lf 1812111379) (lf 1812111379)) (lf 4094074901) (lf 53332555800657) (lf 3514795)) (node (lf 32437673615371) (lf 851282596235411612) (lf 1941613) (lf 105563585773596)) (node (lf 1876137) (lf 119860459298954) (lf 843831) (lf 11677491246))) (node (node (node (lf 2885787659) (lf 15369683030) (lf 2885787659) (lf 2885787659)) (lf 792729753094504590) (lf 118761685926038) (lf 3277117)) (node (lf 14161240211) (lf 12282405017) (lf 893029) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 696387) (lf 1657386792527921200) (lf 12482723870)) (node (lf 127005875364007) (lf 15906513101) (lf 1794235) (lf 12214452278))) (node (node (node (lf 1207006484530044938) (lf 827488) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 132503030849709) (lf 119311441764505) (lf 3162439)) (node (lf 30238650327059) (lf 1116998272919437480) (lf 127558852821190) (lf 3449251)) (node (lf 18144022470681) (lf 127008023044231) (lf 7718330451) (lf 11678277678)) (node (lf 15637815465) (lf 62128917192783) (lf 3547567) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 133053792796736) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 1089990970819895442) (lf 3522847)) (node (node (lf 14027071631) (lf 131956831289446) (lf 14027071631) (lf 14027071631)) (lf 102816619602099) (lf 68725987057755) (lf 3277145)) (node (lf 14563877015) (lf 68723570860061) (lf 9150666052578913616040) (lf 10201333784)) (node (lf 1400995) (lf 15638012041) (lf 136905641074869) (lf 15704809578))) (node (node (node (lf 13355835527) (lf 786510) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 9003002018649834406036) (lf 3457327)) (node (lf 3422773267) (lf 1548469) (lf 1585320401323032608) (lf 3309923)) (node (lf 50031738707979) (lf 175926223011872) (lf 68727060930605) (lf 10469769244)) (node (lf 1026919682631073954) (lf 5436448843) (lf 8121131113) (lf 11677728814))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 96768768655502) (lf 53332287348821) (lf 3408193)) (node (lf 29138736029715) (lf 16711688375) (lf 1941733) (lf 3457393)) (node (lf 8117288054694580748428) (lf 1745097) (lf 132507057856689) (lf 14362001438)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 1711436585662906428) (lf 12214640694))) (node (node (node (lf 112711552835723) (lf 16107044960) (lf 112711552835723) (lf 112711552835723)) (lf 12953460911) (lf 136903762026649) (lf 3162443)) (node (lf 84023517546404981246148614) (lf 33539064422427) (lf 127008761233574) (lf 3391869)) (node (lf 53328528793625) (lf 5973286983) (lf 16443662547) (lf 12483584058)) (node (lf 1400875) (lf 16174948557) (lf 3244301) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 6241853525) (lf 3260709)) (node (node (lf 792721504878035080) (lf 131957099724906) (lf 792721504878035080) (lf 792721504878035080)) (lf 133603213631667) (lf 68725987057749) (lf 3490139)) (node (lf 7969714099905612644488) (lf 95509714816837451367415836) (lf 1630362445917470762) (lf 131951596797976)) (node (lf 434211) (lf 58829979623499) (lf 991347) (lf 16241680498))) (node (node (node (lf 40133852209159) (lf 15704342606) (lf 40133852209159) (lf 40133852209159)) (lf 8707709976289488486540) (lf 5973401623) (lf 3309875)) (node (lf 10134659219) (lf 3691405351) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 102814874558603) (lf 12953460897) (lf 132507057873069) (lf 131951865233436)) (node (lf 30239724199943) (lf 7315529805) (lf 1693419988130267224) (lf 128654538260526))) (node (node (node (lf 13624254603) (lf 14630559834) (lf 13624254603) (lf 13624254603)) (lf 62125695688749) (lf 66526426882073) (lf 3522881)) (node (lf 99516339658901) (lf 12953493657) (lf 7047274567) (lf 3309941)) (node (lf 8117414157133615890572) (lf 1876181) (lf 132506990543024) (lf 1875998)) (node (lf 7046766631) (lf 1504246261309063182) (lf 3195139) (lf 131953610063926))) (node (node (node (lf 112711552966797) (lf 15435874405) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 51133398212635) (lf 3359055)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 66528037642281) (lf 3539325)) (node (lf 53330676293661) (lf 7047094345) (lf 16309182643) (lf 639011)) (node (lf 58827026554891) (lf 63228026200147) (lf 3277079) (lf 136351925076026)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 14832804051) (lf 3211559)) (node (node (lf 936845490254889096) (lf 133057014022256) (lf 936845490254889096) (lf 936845490254889096)) (lf 8929061900174174208146) (lf 121510733389981) (lf 3408225)) (node (lf 50029859676187) (lf 103916399599773) (lf 130307900334251) (lf 10469228572)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 942183) (lf 1335420))) (node (node (node (lf 13490135177) (lf 1015886) (lf 13490135177) (lf 13490135177)) (lf 1360113478899384334) (lf 119311441748167) (lf 3391803)) (node (lf 10403111059) (lf 12282388631) (lf 1089999767986790562) (lf 3457387)) (node (lf 981870491076804746) (lf 680003) (lf 1080994218402152620) (lf 286750)) (node (lf 100617059377319) (lf 14027432139) (lf 1990875) (lf 11677958190))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 53332287234073) (lf 3227973)) (node (lf 17044108140563) (lf 16711688361) (lf 128108608643271) (lf 3252619)) (node (lf 1288047087694594062) (lf 56630151012359) (lf 7852679267) (lf 16241279006)) (node (lf 1384615) (lf 53331750412365) (lf 3326211) (lf 105565599039546))) (node (node (node (lf 25840603750407) (lf 16108003440) (lf 25840603750407) (lf 25840603750407)) (lf 16174686377) (lf 1558296054712582170) (lf 3539279)) (node (lf 1253401) (lf 846779546229620890) (lf 136905372803303) (lf 10939990040)) (node (lf 12953329821) (lf 14564270279) (lf 68727597867123) (lf 14630469667)) (node (lf 90068884532266470469812234) (lf 120410953392339) (lf 3293467) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd62455c3e707a9 0x1be430248ad870a 0x574458c64d115f 0x22d623087129167) (w 0x1c5a45bc6f90c99 0x22e6450886f08c2 0x5c445dc12b02b9 0x22f643187610fee)) (q (w 0x21aa32bc5e70cad 0x195245ac893116a 0x22fe30683330bca 0x1fa2372c6e70dc9) (w 0xe1423848c18256 0x231623583589187 0x12c2463c6f90c55 0x22bc34e48c982e2))) (q (q (w 0x18f2466c1611197 0x22dc315463d8df2 0x23460f1850e919f 0x183a469c6f90d95) (w 0x1b7c36248d58bce 0x14ce1a585330cbe 0xcca362c8c70d95 0x1b4430548d784ba)) (q (w 0xc1c39b48d98c5e 0xcbc183872c91b7 0x237e07a844891bb 0x23862cc859b1091) (w 0x238444985a510a1 0x238e095815e91c3 0x16a43ed48e582e2 0x16743e448e78b36)))) (q (q (q (w 0x1f4a474c8e710a2 0x224a475c5990b3a 0x23ae47587db0b4e 0xcca476c1f50479) (w 0x1ba431a48ef8c9a 0x18d60cf828d0c22 0x23c61c084e30a19 0x1652479c3090659)) (q (w 0xc2c2e645958566 0xf1c2a948f58b0e 0x13dc2a348f78ab2 0x9c02044f784b6) (w 0xdf41c2844891f3 0x23f61be836a91f7 0x23fe0b780e302c1 0x193214dc2ad0535))) (q (q (w 0xcbc17889018c7a 0x13a2481c1710612 0x202427f8905838e 0x204440687a50f86) (w 0xcc44588160920f 0x1bbc378869e9213 0x24362f486ec9217 0x1954487c6a70d49)) (q (w 0x19ea489c4af1223 0x1a9c33e467b8da2 0x12ba48ac6310cfb 0x1bc432749179196) (w 0x4e400a49198dde 0x1be4348491b826a 0x190a48fc69d123b 0x1bc431f49218bca))))) (q (q (q (q (w 0x1a5a491c6070c7f 0x246c3f349219242 0x1e0400a491b8ede 0x4ec09981370f03) (w 0x2474376413b9236 0x24963cf80149237 0x523b9c7730029 0x1dbc00a47858f0a)) (q (w 0xd2c2f086648edf 0x119c46249278c36 0x18be2f1862e918b 0x8fa494c653047e) (w 0x502315c5e90c56 0x520a0c143001e 0x22a20a1c3590f12 0x18123c4c8530b36))) (q (q (w 0x16743e3460591a6 0x16a43e1492b907a 0x1dac00a492d8ffe 0x18ce2f386328ed7) (w 0x1f72497c2630671 0x71c16149318b52 0x1bbe37886ee9267 0x21ca306c5e50c19)) (q (w 0x12ba49ac8430b36 0x6ba2f2c5e50d4a 0xd2a3bec8470efa 0x1e7c0d749378cb6) (w 0x166c3fb479f9116 0x166c3b049398fca 0x16743b0493b8e9e 0x186a49fc745127b)))) (q (q (q (w 0xcc22f0c19f0bc2 0x101c223461b9222 0x6340c882c29283 0x251610682489287) (w 0x251e4088597101d 0x25263e1859d1021 0x252e3e6859d10e5 0x25363ff85a1101d)) (q (w 0xcc2486c90d0ced 0x1be433b494f9252 0xf644a9c69d12a3 0x255e378869292ab) (w 0x256644a84ff1145 0xf644adc67b0c15 0x213427f884892bb 0x258613b833892bf))) (q (q (w 0x13b24aec95d02c1 0x71c1284963838e 0xc24183873c92cb 0x1ce418387f492cf) (w 0x25ae45f816092d3 0x523b3c7670029 0x1de400a49439286 0x1cbc08f88548ef3)) (q (w 0x8fc46c816092db 0x25c6201844692df 0x6340e7497388ce 0x154c1c3850c839f) (w 0x167c42749758aae 0xe2c2ac49778b4a 0x178c3674979870a 0x21d424a885492f7)))))) (q (q (q (q (q (w 0x1be435d497d8e5e 0x25fe0fa82f48df3 0x6a41744981861e 0x149c2a942e9834a) (w 0x261648c832e9307 0xc9a1c8c1eb0721 0x133c2a04327855e 0xcbc48082f2930f)) (q (w 0x262e37485d29313 0x26360cf80070c22 0x9020f8c1f103ee 0x233c198498f83ea) (w 0x174c0034991847a 0x1aec28c45d38baa 0x1aee37786cc8bab 0x8522eac5e90ba9))) (q (q (w 0x1bc431646cd8446 0x1fdc0fa87bc9327 0x179e2f38644932b 0x12f60c984cb0979) (w 0x19da322c63d0dd9 0x178c329467791a6 0x1b4435f45e38d9e 0x1462320c6410d9f)) (q (w 0x190417a48d383ea 0x1bc435e46418a32 0x1b16362823c932f 0x1a0a35ec9930d79) (w 0x19ba341c65b0dd2 0xd2c1d0865b0dd2 0x19be29485d08743 0x1c9a4c9c5290a91)))) (q (q (q (w 0xd42254999861e 0x10941ac499b8062 0x155c0f3850c933b 0xa0c161499f8aa2) (w 0x268e0d282ea9343 0x164a4d2c1f50fbd 0x16ea4d3c5bb0566 0x73a4d4c4f10afa)) (q (w 0x524d5c2c303be 0xabc19c46ff8dfe 0x17a437685d0935b 0x1c4c5865a8bd3) (w 0xa1c4c6498b8696 0xc8c0a649af850a 0x13444d349b180da 0xa5c16149b38b76))) (q (q (w 0x249e493819e852f 0xda225dc4cb0975 0x186c25649b586fe 0x128c1a984a48c37) (w 0x129635386d28947 0x237a369c405088d 0xdfc22348df918a 0xf3404d49b78896)) (q (w 0x9bc12649b9878a 0x26f646584ac9377 0x3940ae49bf82ba 0x1bc637886069383) (w 0x270e1ca839b1315 0xcba4e2c92305e9 0xf2c2a049c7862a 0x11ec2f486908a83))))) (q (q (q (q (w 0x110c220842e8bd3 0xf5c4a984aa9393 0x14a428a49cb87ce 0xa41c18040939b) (w 0x15620f4c1e9139f 0x1bc434949d189fe 0x4ac23f88bb0d27 0xe6408f847e8de3)) (q (w 0x1544117854093a7 0x1b4434a49d58ab2 0x1afe28d847b0d7e 0x12c2368c53b06b1) (w 0x27660af89d79196 0x1024edc11d02b9 0x96050809d004a 0x12b24eec48f08fd))) (q (q (w 0x1a924efc47d123e 0xfac2a244a5894a 0x254c1ea46a589e6 0x1e924f1c4b113c3) (w 0x275c0ae49e58502 0x27a61f3854493cf 0x27ae0e1850309d1 0x12b24f6c3e30961)) (q (w 0x123c3df49ef88c2 0x1996332834a93e3 0xcbc48cc9190ba1 0x16ea4f9c30902f2) (w 0xdac222454d8a9a 0x232e465815c93eb 0x111a4fbc657138d 0xbca4fcc4450066)))) (q (q (q (w 0x129425549fb861e 0x19dc2a249fd8a8a 0x27d64fc89f493ff 0x12ba500c3e70a91) (w 0x1ba432d4a03923e 0x13a232dc34b0d56 0x13a2502c50703be 0x281e28381c38386)) (q (w 0x172a32fc65f0695 0x16c435dc5450d76 0xd41b44a098b66 0x13ba505c4e709d2) (w 0x16ea468c4e711a2 0x4ac3a14a0d89fe 0x284634e84ae941f 0x11fa509c12b05ed))) (q (q (w 0x3dc2384a158256 0xd2a50bc4450896 0x183c0b046638cc6 0xd2a307c65901ba) (w 0x255425846838d06 0x286623289f492ab 0x1a5a4f2c17113c9 0x22dc34846978d4e)) (q (w 0x3642174691865e 0x22de32285ce885f 0x23e250dc4ff0aa1 0x64c25d41e183c2) (w 0xa7e0c8829e8977 0x164a0e6c18d0399 0x64c25f459389a2 0xa760c8829c897f))))))) (q (q (q (q (q (q (w 0x852108c18f0421 0x63c1094215831e 0x7460c681d08427 0x1642478c4cd11e1) (w 0x13442ca459189a2 0x143e266850e8b2b 0x14fa29ec4cf0a79 0x1334286453f899e)) (q (w 0xa6e0c8829a8a1b 0x7f2366c18f0d99 0x131427d41fd830e 0xd8619d836089f7) (w 0x7fa1d1c33d0745 0x131427e41ff830e 0x1626264858889fb 0x14c2146c1890519))) (q (q (w 0xcfc1fe4531898e 0x7ee0c381fa87fb 0x12da0dec1850379 0x3cc4b9418b8316) (w 0x18d60c48634896f 0x270a0c3c18703e1 0x177400341f1867a 0x177e2ef80068bbb)) (q (w 0x1a2ebc5d7000d 0x176c00345d98bb2 0x2d62f880b4800f 0x67a2edc611033d) (w 0x18540cf45f18c26 0x184e30b819e8c23 0xaaa0cfc619033d 0x19741a542ab8c76)))) (q (q (q (w 0xd2e330834a8c2b 0x16aa1bdc66d06f5 0x1b842d546178dba 0x18ee37185aa8c33) (w 0x17ea2d5c6db0b55 0x1b9c05a45fb8dce 0xdee373837a816b 0x17f2300c6a70c01)) (q (w 0x196430145fd8cb2 0x196637486aa8c07 0x17ca32ec6e90ccd 0x1ba430e45f38dd2) (w 0x189637486248c3b 0x1ab22d5c6e90b55 0x1bac31346618dd6 0x199e37586708c4f))) (q (q (w 0x17c22ebc6eb0bad 0x1bac30a45f18dd6 0x176636f85d88c2b 0x197a308c6df0c21) (w 0x1b24003465f8dbe 0x184e3648612800f 0x17e21a5c6c90695 0x1a6c2ff45f98d36)) (q (w 0x19b634d86868bff 0x198a2eec69b0bb9 0x192c2f646638d36 0x188e32586228bdb) (w 0x192231cc64b0c71 0x192c2ef46498c96 0x6360c680148bbf 0x520d1c1a30029))))) (q (q (q (q (w 0x63c00a41938326 0x6460c88014831f 0x520d0c1a10029 0x1e1c00a464b8eea) (w 0x1a1e3a080148ce3 0x5234dc78d0029 0x1e4c00a46a78f2e 0x1ab63cd80148d57)) (q (w 0x6ba00ac78f0029 0x440d7400d801a 0x4e00981ae8023 0x62e26183410315) (w 0x23c20d7c4cb097d 0x255c33c44bf83c6 0x69428685588d93 0x1b6e4cf8987045e))) (q (q (w 0x173236ec12113f5 0x340c846df8c8a 0xc1c19746e18022 0x1b9e1e585568dc7) (w 0x1522374c2ef0a31 0x1a4c0af46eb8bc6 0x1dd64ad815e8e83 0x8bc4c3478787b6)) (q (w 0x17823c6c5510ab2 0x246c23f478f8626 0xc3c24a81210ba2 0x1e5e2c58a0c8f27) (w 0x1e6e18485e30661 0xcc2478c49513a5 0x177c35848f99232 0x1bac19846b18316)))) (q (q (q (w 0x25ce08c81528dd7 0x44009800d0ecd 0x270e27f89d4933f 0x1564293825311f1) (w 0x112a47cc4ff0aa2 0xc0419c49fb86ce 0x7c250fc253143b 0x195c19741f187f6)) (q (w 0x172c48683d49443 0x17a2486c5290732 0x11f2511c5290732 0x149c2ab4a258d26) (w 0x28a612985d1144f 0x11f2515c67b07b5 0x1b762e786dd0aca 0x28b62a2867707a9))) (q (q (w 0x632517c0dd0891 0x198c35b4a31805a 0x14c433186c69467 0x28de37785cc946b) (w 0x282a51cc5290a89 0xfd42234a3b89fe 0x28fe1608446947b 0x1b7624a81210db9)) (q (w 0x290619985e30a95 0x11f2521c2c109d1 0x36a522c11f092a 0x291e0ab81530172) (w 0x112a524c35b0895 0xd241fe4a4b805e 0x177c335868906c2 0x11fc00f80490162)))))) (q (q (q (q (q (w 0x267a526c8ab08f6 0x1a0c1fe499f8f66 0x293e00f83608d07 0x1d0a528c90f0955) (w 0xf744f2c55713ca 0x1d0a529c4ab095a 0x9e44cf4a5582b2 0x29660bc832e94af)) (q (w 0x111252dc5290b95 0x11ec52ec35b07ea 0x29862cb87bc94bf 0x112422280c3081d) (w 0xd8c28084e694c7 0x299e1fa847c94cb 0x139a534c2810671 0x16f43db4a6b86c6))) (q (q (w 0x1ef43df8a090a52 0x1ee41f38a610f76 0x29b605883fc9413 0x29be2ab83870aa5) (w 0x62c1fe866d0d5d 0x277423d85150162 0x172c376891d0df2 0x1edc1cc87bf14e3)) (q (w 0x29ce3dd85270b7a 0x29d61b381cb09dd 0x94c14083330f49 0x2774536847a94ef) (w 0xf5c52783d494db 0x12a453b8556949f 0x195c33d8a4f07ba 0x1a1453686990d2a)))) (q (q (q (w 0x14ac30a834b0cd2 0xe643d387b114e2 0x16f43db87bf0953 0x11742cc85b114e6) (w 0x29843dd845908a6 0x272a295ca090f7a 0x16f43db8399149a 0x166c34e8951123a)) (q (w 0x1e9c1f384ab0b32 0x29843dd87bd0eca 0xa042ac4a098a56 0x7c05886b0949b) (w 0x11fc23d85150092 0x247437c83d507ae 0xe64255869d12a2 0x170450787a28d63))) (q (q (w 0x172a536c7bb08fe 0x1abc3df86630b0a 0x1b3c37685150316 0x1ec45368695123a) (w 0x16f43db87bd0f4e 0xf8c1ef85270f76 0x1d943d385270d62 0x16f43db83990a56)) (q (w 0x29843dd87bd0b32 0xff41a48a4e8b0b 0x1c2eb86850cd2 0x11ec024801f0162) (w 0x24741ea83d708fe 0xd26255869d12a2 0x1ef42a884f10b6d 0x105452986a10dca))))) (q (q (q (q (w 0x11fc23d80b10d06 0x1edc1cc87a70f62 0x1a7448e87bb0b7a 0xf8c1ef89e5095a) (w 0xe642c2834907ba 0x16642cd85bd0f6e 0x1e9c2958a090f72 0x29843dd87bd0eca)) (q (w 0x14ae07b84488163 0x1d9a058c9f10161 0x1341d145858272 0x27ea026c3d907aa) (w 0x16fc3dd468581f6 0x2c43d687bd0b2e 0x1d9e00083608163 0x12b24f2c5e10d71))) (q (q (w 0x28262e789f19216 0x294e19789110959 0xc24530ca210d51 0x13bc1c084e894db) (w 0x29de1b3844894e7 0x139a53cc91702b9 0x14b42a24a7b86b6 0xd8c5314a7d87c2)) (q (w 0x14043c64a7f869e 0x37451e4a81869a 0x28940ae4a8388fa 0x2c605887ae944b) (w 0x260a542c34f134d 0x12741ac498384a6 0x29842574a87893e 0x23e647c8a8987ba)))) (q (q (q (w 0x13f2545c3650891 0x10fc2434a339466 0x282c1a983c1134e 0x139c54085510f1a) (w 0x17421e0c1af09fe 0xc3c2578a8d9216 0xd40e64a8f8936 0xa7a0e6c4e909ce)) (q (w 0x1ee2548c2c3055a 0xf741f38a939386 0x2a1c3904a958f66 0x13f40fd836d151e) (w 0x145c35c8629073a 0x157c2f08611139a 0x17440ed821d0b06 0x14a42a285490b96))) (q (q (w 0x1be43b287b10f66 0x1bbc351897b0d3a 0x7ee24484af0d3e 0x295e2a981e514ad) (w 0x2a5e29a83ef0aa1 0xd6254cc50906b1 0x29aa54dc46908ca 0x3ec53b4a6b8a0a)) (q (w 0x2a7e2e187ac953b 0x2a86273837f1415 0x1eaa551c6570665 0x167c3da4aa58b42) (w 0x283421589a6954f 0xf144564aa989fe 0x14244d348ad884a 0x14144d34aab869e)))))))) (q (q (q (q (q (q (q (w 0x5ac390849d150e 0xc24197449d8f66 0x7341ff8a3e955b 0x28144d38a0b09d2) (w 0x1e9251fc4ff1556 0x1b5432b82cf155a 0x1adc27e4aaf8162 0xde40ed8a329563)) (q (w 0x1e8c55785450a92 0x12c424b84990b8e 0x16b43d387b1095e 0xf9c2d187a109a6) (w 0x28ce3dd80b10f7e 0x2abe0b782d50e01 0x269c1ff8a43088d 0x1a8c4bd854509e2))) (q (q (w 0x168c3d08aaf1466 0x1ee41f385a10f56 0x1eec05887b3147e 0x1ecc51f87b90a52) (w 0x1612519c0b10f7e 0xf043908585826a 0x12c425683dd0936 0xcc21e0c7bf0f66)) (q (w 0xb3c3d24a438612 0x1aa432b8a431567 0x23dc3d182530782 0x5bc2d187a10b8e) (w 0x2a6c23683670e02 0x1ecc27f8aa109ce 0x113405887bf0f76 0xf063db81af1466)))) (q (q (q (w 0x5bc380846d1549 0x16142434aa58162 0x10fc1b389e30726 0x13c439084e706b6) (w 0x1eac3d18545151e 0x1a8c2d085c712f6 0xf9c2948aa50962 0x28cc22683c10f72)) (q (w 0x1efc3db81af0f76 0x1ebc3d687bb154e 0x1ee21e0ca9f0e86 0x2a5451f849d03f6) (w 0x2c42d687b309a6 0x1efc3db81af0f76 0x2a4a24ec7bb154e 0x11b4380816f03f6))) (q (q (w 0x134c54a85a10f56 0x1efc3db80b10b5a 0x127455387b3115a 0x1eb454f83c10f76) (w 0x269a0fdc7430f5e 0x139a1e0c34f070e 0x16843dd449d89e2 0x1c86541815c8b0b)) (q (w 0x28ce222835b1155 0x151251fc2950585 0x1a8c4bd85cb1352 0x267a4d4c69f0dde) (w 0x295c28e8537140a 0x13fc50689a70b1e 0x2474390451d8f66 0x12bc354869d11aa))))) (q (q (q (q (w 0x4ac2d187a1155e 0x14743dc83e70e86 0x1eec05885850f56 0x1ebc0fd87bf091e) (w 0x1eec55385c50f46 0x16163cd854a8a3b 0x157c390c6f91399 0x14a42a286bb0d96)) (q (w 0x1ed427f87b907ce 0x1eec05884f10b3e 0x7ec24787b70732 0x1bd41ee85e48d77) (w 0x14f411785cb0ab2 0x26a4257453d8a4e 0xf9c3cdc5290bcb 0x5e429e8a570f72))) (q (q (w 0xb3c4cf87010f4a 0x15f42c782d305aa 0x269c2dd87a106a6 0x1eec05887b30b46) (w 0x1aec0fd848f0f6e 0x147628e87af0f7e 0x4120f8c3f703e1 0x56606e874302b2)) (q (w 0x147429ec5b90161 0x24dc1b981588d77 0xfdc1fd85d30896 0xd6c00f804907ea) (w 0xf541eb89dd08f6 0x1a742fe8951123a 0x1e9c3d884ab0d52 0x16843d5848f0eca)))) (q (q (q (w 0x9fc164899e82b3 0xf9c3dc855904f2 0x5643dd4a5787ba 0x13e41bd4159889a) (w 0x197c308803706ba 0xc2c0fe86290bb2 0x172c2e782f70a5e 0xfdc1fd856b08f2)) (q (w 0x1d943d387b10ac2 0x186a01bc39b0732 0x283c23e41fd8612 0x1ecc54d83ad006e) (w 0x16843d5846d0e02 0x179c35080b10f76 0x1bbc34e891d0d52 0x7ec24784ab0d3e))) (q (q (w 0x1ee201bc51d089a 0x17143d18037152e 0x295c0ac83990f6e 0x1c0435d85a30f42) (w 0x1eac54d83ad08da 0x2c43d987bb0b42 0x11fa01bc1fb0a3a 0xdc3df4159923e)) (q (w 0x9e42ab40378f5e 0x26142e741fb87ba 0xdee2de803686bb 0xe6e1f3852913f9) (w 0x12b41fbcaa30d51 0x1e94129817908f3 0xf9c3dc8a4d0ab2 0x1d943d3834907ba)))))) (q (q (q (q (q (w 0x1a7227cc0370aba 0xe6c25584d50e42 0x5e40fe439b87ce 0x23dc3d182531566) (w 0x1ecc54d80370b82 0x1c0427c85a70f42 0x123c21880b108da 0x13e41cd87b9089a)) (q (w 0x10c4058846d0e02 0xe6e1cc844d091e 0x156a28ec3090d21 0x1eda297c53b04f2) (w 0x1ac21cdc53d0736 0x14f624783e70a52 0x5e42b5c30911f1 0xb3c16a87a50e02))) (q (q (w 0x2c401b85c10f46 0x1ee42d487a1091e 0x15743db844d0a7a 0x1ed401b87a70eca) (w 0x1efc1cd87ab0b4a 0x11ea1cdc7af06f6 0x254448e88ab0872 0x10e61f384ab0d3a)) (q (w 0x24741eb8a5508fd 0x151425786cb12a2 0xe641f385291352 0x5e4257453d891e) (w 0x1a7c38087a503f6 0x255c16a82cf0a76 0xfd4200847b06b2 0xb244cf87b313ea)))) (q (q (q (w 0x14243da85a70f42 0x14f43dc84ff0a16 0x1edc1cc80b1006e 0x11ea0fdc4f1091e) (w 0x1bb4538891d0826 0x26a42e584d70956 0xf9c294853d121a 0x14f6218848f0732)) (q (w 0x1544171853b133d 0x13e41ee87010f1a 0x2c43b287a70692 0x1edc1cc80370aba) (w 0x12a21a4c7bf091e 0x117c22d8a710a4e 0x123c1cc80370aba 0xccc4c185148953))) (q (q (w 0x1aa434e86570df2 0xf74297878c89f3 0x1d0c0b884f9095e 0x7344cf87a5096a) (w 0x1c0416a82e305c2 0xe643da83490952 0x1ee42c68431091e 0x7ec2dd857d0a7a)) (q (w 0xdc2ae87b70f7e 0x17043d143498162 0x1e940bc835d0612 0x12a616a82cf0e02) (w 0x15f41a485a70f42 0x123c05880370b76 0x28b20fdc7bf03f6 0xf9c2948439086a))))) (q (q (q (q (w 0xe6427884ff0f72 0xd262d287b5091e 0xdc2dd857d0951 0x1e841a4848f0162) (w 0x1efc0fd87ab0b52 0x2882058c7b70162 0xe6c05841fb8602 0x572058c37b0f5e)) (q (w 0x16fc01b434981c6 0x62a01bc0b10f5a 0x4e40a740b18cb6 0xe6e48786c086f7) (w 0x28e221cc1790961 0x12e453544a987ce 0x14be0ad847c89f3 0x1b7229ec6590bb5))) (q (q (w 0x4ac0b14611861e 0x34e06980ca8c53 0x178232dc3f50895 0x1622358c25f04c2) (w 0x22ea35dc6630dae 0x106435d46d791aa 0x3e422342a98552 0xaa42e546dd8812)) (q (w 0x7942ac42a98ba2 0x1c8625284b08e03 0x7e428d47438a8a 0x1d960e584ec83f3) (w 0x152a3d1c41d081d 0x248417a47ad894a 0xde01b87a88f5f 0x23c23d4c67d0d81)))) (q (q (q (w 0xf2c2a847b18e82 0x16fc4d347b386b2 0x1ede13a83388f6b 0x23423dcc12108f9) (w 0x30c0c647bf8972 0x123c0fe48d18062 0x24360b8874483fb 0x248624789131485)) (q (w 0x9324c1c30f0ba1 0x2143e3499f83de 0x13ee27d85b693fb 0x177a507c46114a5) (w 0xcba516c123024e 0x9642ed4a558622 0x4a42ee4a5784aa 0xc0c1974a71824a))) (q (q (w 0x95412c819e9507 0x4c008876a9527 0x127254ac00d0fa2 0x224127449d896a) (w 0x2a7e139824c952f 0x56609581590955 0x942552c2670499 0x13a2553c24f0d9a)) (q (w 0x247c23d4aaf8382 0xf5a55ac4ad1567 0x1f4454a4ab792a6 0x1d140b787cc952b) (w 0x2aee09981509573 0x2af619183211529 0x55a55dc0d51575 0x9205cc1530172))))))) (q (q (q (q (q (q (w 0x2afe05081ed071e 0x1f1a0e8c1e303a1 0x16d42e54ac187ce 0x2b0e0e082488b6b) (w 0x2602562c69d0959 0xb7454a4ac78242 0x47c0af4ac985ae 0x2604322866e9597)) (q (w 0x23442244645861e 0x99c4ba48d1888a 0x7d43624acd834a 0x1e8c22446c59326) (w 0x2b460608190959f 0x111c569c37f06d5 0x2b5e2038ad58896 0x94256cc3a9090d))) (q (q (w 0x146256dc18f031a 0x6d44c646bd8d7a 0x129425941b58376 0x233c11d44b39326) (w 0xe2c1c08448919f 0x17642f7806695bb 0x111c0178ad280cf 0xbc27745d98896)) (q (w 0x32422345ef805a 0x2b7e27f84e895a7 0x1f0a4d0c1b11341 0x20d2570c8090b4e) (w 0x2b963e38ae38b4e 0x2b9e3e685a710d5 0x2ba63eb85a7111d 0x12c23a1c3e70e85)))) (q (q (q (w 0x1f2255bc3e7156e 0x1f4a575c5a50b4e 0x2bae57588490b52 0x1ca2576c16f0e9d) (w 0x2bbe3f1874d023a 0x1fcc3ae811d0e6d 0x2bce24d84ac95e3 0x210257ac0e312d5)) (q (w 0x26a57bc7cb0b52 0xf9c1eb4af980b2 0x2bf612e87fc95f7 0x2bfe3fe80850e91) (w 0x1a9a580c26f101d 0x2c0e4418011001a 0x2c1613482630019 0x2c1e12482250429))) (q (q (w 0x1fb4008800d0edd 0x63c0c682489613 0x42585c011001a 0x1d5c0064b0d8eae) (w 0x2c3c5868686961f 0x92402c8a30961b 0x60419c4a31849a 0x2c260098b08961f)) (q (w 0x2c4617f85c10539 0x103a585c0131615 0x2c32241c483083e 0x1dca586c7570026) (w 0x82c0068b138026 0x2c4a58ac8070402 0x2c4e403800d0022 0x156458bc3c7130d))))) (q (q (q (q (w 0xe644004b198aa6 0x2c7653983689637 0x92258fc4b909dd 0x13ba590c1e503be) (w 0x107c2064b2386b6 0x9441028aa6964b 0x7940ef8246964f 0x123c248873c9653)) (q (w 0x1cec23086fa9657 0x218c230870c965b 0x2cc656e850c965f 0x2cce1d484870b91) (w 0x2cd63f484910e49 0xf5a59bc39907a9 0x102456a4b398732 0xd6c51586949677))) (q (q (w 0x7141614a2b88f6 0x1cb424d8864967b 0x3045884b2b9656 0x21c1264b3f85fe) (w 0x13345054b418416 0x2cac4be4b4386a2 0x2cae294875a92fb 0x2d1622389f901f9)) (q (w 0x17142e081af09d1 0x2d261f384ae968f 0x2c84127805b0429 0x77e0f281df034a) (w 0x2d2e13c827f1619 0x154a5a6c03f022d 0xe643a84b4f89fe 0x2d4e1cc847e96a3)))) (q (q (q (w 0x1d625aac3f106b1 0x2c1b54b5789fe 0x143a5acc40f14c6 0xe2e2dc81eb0716) (w 0x18dc0de819b0519 0x7405785dd0c42 0x8ec11e82f105ea 0xcb432688c70c7a)) (q (w 0x12417a401d83ea 0x66e463863d047a 0x7d4196801d0c9a 0x66e0fa819a803b) (w 0x1d3a310c1f50a2d 0x123c3a84b5b8b4a 0x2d7e28384e896bb 0x10361b4800b0819))) (q (q (w 0x23425b0c0610289 0x115c3874b63806a 0x1154439445388a6 0x1c2a229c4530e36) (w 0x114c428884308c2 0x115e1cc889c88a7 0x27d25b2c0f90d0d 0x21c21c0c4450702)) (q (w 0x9225b3c71908aa 0x2d5a5b4c24f00b6 0x2d5e3a2893f0b4e 0x2dae16f82d91619) (w 0x165c5b6c5bd0ebd 0x2dc60bb892096df 0xd225b9c50b1631 0x140de434982ce)))))) (q (q (q (q (q (w 0x1acc35a861d0c2a 0x1626281d709fa 0x2a52560cac10fad 0x12c25bac27504f6) (w 0x21455b4b7787ce 0x120e063848296f3 0x2b222a0c4cf0a81 0xc7455d4ac9859a)) (q (w 0x1b8600986e09577 0x29fa59ec0fb1679 0xd445554a7f88d2 0x1a0e19f86829557) (w 0x2dca264c4c90d75 0x6140da46bb834a 0x6d60d58acc830b 0x1cf2507c179141d))) (q (q (w 0x2c22566c87502d6 0xac5254b098fda 0x2dce0e28a909497 0x2dee01a84e303a1) (w 0x9245b482290429 0x2dfe1a6898696fb 0x154a5c0c3f515a9 0x11225c1c4cd099e)) (q (w 0x2dfc2864b8586d6 0x2dfe377866e8a1b 0x148c0d74b878d3e 0x13a4539850e9713) (w 0x27964f284fc9717 0x445c6c01315b5 0x2e3e1318269160a 0x2c1400880130d35)))) (q (q (q (w 0x1ab2582c26904c6 0x2e4600680110026 0x2c742774b93910e 0x2e561cc8480963b) (w 0x1e325cbc3990a35 0x4fa1e7c551079e 0x8141244b99817e 0xe3e1c780409737)) (q (w 0x221c441857f1115 0x24942bf8b029117 0x3400880130d5a 0x4c0c9457f9116) (w 0x222e265800d0022 0x6325cec28f0dc1 0x10842c94b9f8026 0x1cec24a88628843))) (q (q (w 0x184e30986468b27 0x191e29485c50fa9 0x177a5c3cb871691 0x25ec2a54ba181c2) (w 0x2e9604482509747 0xbfa5d3c17f0671 0x26a45a44ba98266 0x2eb635886649757)) (q (w 0xac05f80590d0d 0x112c1bf899c975f 0xdfc238499d888e 0x2ece132824c9763) (w 0x9425b2cb3d16c9 0x7141284bb5810e 0x2ee6139824e976f 0x1d62286c50d1631))))) (q (q (q (q (w 0x165c3b04bbb8b32 0x2efe2de875a977b 0x23c19c4bc18ebe 0xb24169888a9787) (w 0x4400986fe978b 0x1bfe388800d0e22 0x525e3c43d02c1 0x21ec0098011001a)) (q (w 0x4c006818e9793 0x4400687789797 0x1cb25e6c8330026 0x57c4718bcf823a) (w 0x7d435e88ec97a3 0x2f4e27f81cc8d7b 0x2152320c1f50c81 0x2f3a5eac82f0732))) (q (q (w 0xe643784bcf8256 0x2f660f7824897af 0x1c2a5edc5a71121 0x1e12076c0ed01c6) (w 0x2f760088013001a 0x1f925b1c00916c5 0x2f7e382874701ca 0x3b438180e50f91)) (q (w 0x2f862cb886281db 0x2f8e11e88d911c5 0x1a6a5eec86917b9 0x21e40088013001a) (w 0x2c0e0098b0297cb 0x245611e891507ad 0x2d245f3c0851199 0x2fae04283da97d3)))) (q (q (q (w 0x20ba1a4c11d0691 0xcc25f6c753010a 0x5b41974bef84ba 0x13640eb84fc97e3) (w 0xb6c16480fc97e7 0x18a25fac00f0012 0x1cc2504629810a 0x1b625fbc151029a)) (q (w 0xa9414685890c72 0x168c2d4884e8b13 0x134426685ba8c73 0x1f540dc888c89a3) (w 0x23ca0dcc23f11da 0x14a431046d99232 0x2fe613783389233 0x11fa4d1c1a91345))) (q (q (w 0xc0c00e4bfb8f5e 0x762cb859d0b32 0x210c5fec1710e9d 0x125c3314bff8ffe) (w 0x1e3e188878e9803 0x300e24c84970cc9 0x30024f6c45d13d9 0xfac0584c018932)) (q (w 0x264c24c84970abe 0x1bbc4bd866f0b9a 0x2c6198864f0ca6 0xfac2a283790961) (w 0x2c629480b08a8b 0xe822dac5b50955 0x123c24c849707ce 0x243c33789930a8a))))))))) (q (q (q (q (q (q (q (q (w 0x194c32a86ef12f6 0xe8629483310c9e 0x572602c0851055 0x7bc17b4c0781ba) (w 0x14ce1dd85329813 0x302e2ef866b06c1 0x173a0e6c1dd0399 0x9cc5b44c0d8b62)) (q (w 0xd742d88a52981f 0x304609385d294a7 0x2c625afc1c116bd 0x23ca609cb4f0452) (w 0x18e43e44c1584a6 0x193c5bf884c982f 0x5c4247832f11f2 0x23a42d388491086))) (q (q (w 0x210442583090f92 0x1d3c3ff85bf0b7a 0x2dfe3f287c90c72 0x30662e8851308fd) (w 0x1df24ddc1ef1375 0xb5c5c74c1b8646 0x3b403c817d0672 0x3b642388bb11c6)) (q (w 0x57c17a8079133d 0xc8c16e877c908f 0x1e4127499f8672 0x5f416b899e971f) (w 0x307634e8b48933f 0x211a60fc26f174d 0x2122423c8d50bce 0x1134426857d141a)))) (q (q (q (w 0x19bc2e788e90b4e 0x211c35486f7095a 0x4ac3e4848f04de 0x16fc420884b1086) (w 0x286c4264c218b7a 0xaa442485270a52 0xf74474859d0b4e 0x12b4257839706ea)) (q (w 0x211440b848f13ba 0x1bbc34e88430f92 0x3b430388af12ae 0x3084180830f0e56) (w 0x16f4420884b0256 0x2dfc3f2855d0b7e 0x98c3be40ed8e9e 0xe5e4cf82d704d2))) (q (q (w 0x305a4cfc3211835 0xe5c38540ed81da 0xe5e0b5816f0e56 0x210a60dc92302c5) (w 0x2dfc3a780ed072e 0xe5e07485d281db 0x29400d83751315 0x173c1dc80450836)) (q (w 0x57c0ae84ad095e 0x243c3768149028e 0x190c31e86010c1a 0xc3c08e849b05e6) (w 0x4ac2478a78808b 0xee62df8840828f 0x2eb2116c22d0299 0x1a4c4e9441b87d2))))) (q (q (q (q (w 0x262e21481568c03 0x214a3b3c7670745 0x2c448c40ed81da 0x240a058c25d0612) (w 0x212c0fa823b056e 0x1eac3e48c170b7a 0x94c521864d118e 0x274e3ff874f02e2)) (q (w 0x8ee11d82b705e1 0x2c45bfc5bd1095 0x274e4e988528163 0x23242be844d1419) (w 0x156429383dd0b9a 0x2124426895f169e 0x1bbc48780b112bf 0x193432786550df2))) (q (q (w 0x205c19785a7182e 0xc243d587c9108a 0x274c3ff874f02e2 0x1f94429884311d2) (w 0xfbc50d40b181da 0x18f411d49d38a6a 0x1934479423b918e 0x8ee184823b182f)) (q (w 0x155c4bc83cb06b1 0xbd409583b892f3 0x1c2a610c62d0c7e 0x308e30688ff05c2) (w 0x90415b82f10c86 0x3b43d58c051842 0x30863e480b10fca 0xbda091c1231821)))) (q (q (q (w 0x6cc2ed81231836 0x6ce0db82bb056e 0x6cc1208c230c61 0x1eac3bd8845102e) (w 0x3014185830d0f92 0x214c07687ab1842 0x2dfa058c0b10fca 0x1eac3f280b103ea)) (q (w 0x23a431c884301da 0xe5a058c74f0f92 0x123c2e740ed81ce 0x6de129823e8367) (w 0x15242a3837709f9 0x25e215bc21d043e 0x2045164377884a 0xee21cbc15d02c2))) (q (q (w 0x210c0b88a53091e 0x1d3c42887e50612 0x165c427497990a6 0x2a4a4bcc85112f2) (w 0x165c4284c059802 0x306417a4c11909e 0x18f448e86ef1833 0x123c5bf864d0c9e)) (q (w 0xe6450a4c1b8256 0x211c42586991843 0x94c3f2812b0b7a 0xc242478c1b1486) (w 0x210c0b887e510a6 0x1df2423c3b91056 0x28b260dc2c905a6 0x117c601839701c2)))))) (q (q (q (q (q (w 0x18543468462872f 0x211e423874e9847 0x14a40cd83a10a31 0xcc432686f903ea) (w 0x16220cdc30904ba 0x11f42e784150166 0x18fc4ab86ef05e6 0x123c09588e30c0e)) (q (w 0x156429d8a988743 0xfbc5aa4a998aae 0x57a612ca9916ab 0xe841dc4c27938a) (w 0x211c3d5882b010a 0x210c15a874f02e2 0x16b43f288530612 0xe862ae80b112f2))) (q (q (w 0x28d41dcc1f505e1 0x1064264819d054a 0x1bbc2e885cf076e 0x193432783750c7a) (w 0xc24198892103fa 0x167c4af42a5891e 0x193c32a86ef121e 0x150c1bac3091086)) (q (w 0x214c1848273065e 0xe8442789790fca 0x21221dbc74f0f56 0x9240e384198b3e) (w 0x25e460d820504ca 0x2c43d583a1109e 0x13c435885468b9f 0x151448286650b06)))) (q (q (q (w 0x212424c84970b9a 0x27cc377897b121e 0x193c329865512ee 0x205c16a832f0e16) (w 0x1f94184877b108a 0x2412423c84f0162 0x211c421495f89e2 0xe840d787ab12f2)) (q (w 0x214c2e7884b0a52 0x306a1dbc3b7109a 0x1ffc4bc80b104f2 0x2d3c20c45cf909a) (w 0x25e40588c1b0a6e 0x21342e783a1109e 0xe5c25844198ffe 0x2141f38b4902be))) (q (q (w 0x205c16a870b1056 0x22bc4bc80b1108a 0x19343bd8655121e 0x214c184825d0662) (w 0x106442183b70fca 0xdd21cbc74f0ffe 0x2c460d832f04f2 0x25e43f288530612)) (q (w 0x66c42683a1109e 0x205c3a783971096 0x214c42187e5108a 0x1ffc5fe87ff076e) (w 0x85412443759086 0x7ac0e1439796d2 0x14041f885588387 0xede04288e28743))))) (q (q (q (q (w 0x19a20cc39911a5 0x3841de80470442 0x52417a85d101be 0x180c2f386ef13b6) (w 0xc3c354869f11aa 0x1edc3be4047823a 0xdd416282cb133e 0x168445240678162)) (q (w 0x123c43141498b36 0x233425842219152 0x58446c8240877b 0x180e2cf88928b9f) (w 0xda3d5c59b1021 0x10ec4654845849e 0x289221dc9df095a 0x10ee21d8433086e))) (q (q (w 0x23544a88bc707b1 0x2572423c6a90d3a 0x211c2588437086a 0x184e3098316908f) (w 0x2e92465c05502a9 0x8ac5a748cd841a 0x23c54f48d38466 0x1f4c27f87d6811f)) (q (w 0x257608f89be91b3 0x1d124bcc2011765 0x2140b0499f93fa 0x93a4fec0e5137f) (w 0x221a5d2c26b037e 0x445e54bfd8b2e 0x306e5388a929797 0x2c0a4aec49112b9)))) (q (q (q (w 0x9745004b039106 0x180e30188a49403 0x2d22614c59f10d5 0x27a2615ca01094a) (w 0x2d22252cb49094a 0x27723d6c3e70f5a 0x2d743b14c2d8732 0x1cdc08f885e96bb)) (q (w 0x18063008aca985f 0x23545654c318922 0x30d62cb88709867 0x20f221dc12b0875) (w 0x167439d4c378b36 0x1e3c6014c398e46 0x30f624d87389877 0x30fe004800b0289))) (q (q (w 0x53a620c12b0f81 0x2e45b04c4380e6 0x16943f74b6187a2 0x311e247843a988b) (w 0x226a624c8631152 0xc244544995932a 0x3136184883e9897 0x25ac32682bb0c55)) (q (w 0x20ea627c3330c57 0x123c41f4c518b2e 0x31562ce87ca98a7 0x294a2fac5f501dd) (w 0x19341974c57891e 0xc2443a4c59915e 0x2d865b0815298b7 0x317639483990e69))))))) (q (q (q (q (q (q (w 0x2db262fc1491821 0x7c423e4b6d8b46 0xc7458641f188fe 0x14a441c4c61863e) (w 0x24445a44c63906e 0x24c649888529223 0x25dc42485a11121 0x3400986aa9093)) (q (w 0x206449349778022 0x2c62632c8570efe 0x2172633c5530466 0x2022634c89d091e) (w 0x31b64088c6b8b32 0x284a637c16b0e4d 0x12443934a1383ea 0x31ce2f9893698e3))) (q (q (w 0x204463ac59b0ffd 0x31e648d85ca98ef 0x1a9a63dc2231795 0x3400880130b46) (w 0x168c3a24c7d952a 0x1f4a640c75f18ff 0x1f62641c5a30b3e 0x57a5edcc8317b6)) (q (w 0x30cc34c4c85823a 0x2140b58bd09867 0x1f9c41687510e5a 0x322613b888a990f) (w 0xb74564859d1725 0x245c5654c8b85ae 0x31544314c8d8922 0x1cec563886298ab)))) (q (q (q (w 0x2b1e3fb889b1152 0x1cec3b0811d1301 0x321a647c7f71152 0x2b343b14c919596) (w 0x1fcc0fa8896959b 0x1f742ce88a89927 0x1ede18c87b6992b 0x1d1a619cc3311e1)) (q (w 0x223264bc7e3010a 0x2db43a24c998b3e 0x3246648872496db 0x16743fb4c9b97a2) (w 0x322a64fc7c1193b 0x1bb43374c8b85c2 0x5c40b787069943 0x5c40bc86fc9947))) (q (q (w 0x1c141db86fc994b 0x2282653c7090e1a 0x1c4a654c7d70b3a 0x1e02655c7030b4e) (w 0x32b60098011001a 0x32be0b782750dfd 0x32c60b7816b0df5 0x32c437e81750e3d)) (q (w 0x25de43f89769967 0x275e4fe83e713ad 0x32d638484611079 0x32de431812b0fed) (w 0x1fda656c8591959 0x329c1db8cb988c2 0x24e2653cb2f196a 0x3126218859b1892))))) (q (q (q (q (w 0x32ee38e84611151 0x32463a38c971921 0x32f641f8777008d 0x1c6a65cccb90e09) (w 0x10c42cd893b13fa 0x1cea4fec6a911aa 0x126c41f4cbf8936 0x126c39b4cc18e52)) (q (w 0x32f43944cc39146 0x1ca635488d5076e 0x20f265eccbf1151 0x8d404d4c5198a2) (w 0x33162cb8b02997f 0x12bc65a83e71171 0x30dc4154cc7895a 0x21042d2885a986f))) (q (q (w 0x214c2d288949993 0x218c2cd88409997 0x333e631883e999b 0x3346426859b1141) (w 0x334e41f8c630ba1 0x2d4a66ac3b70ff9 0x22ea66bc15f0d26 0x20ea4dec48f137a)) (q (w 0x13fc5264cd98b7e 0x317c424889f19b7 0x168466c83e70b7e 0x336625883dd0862) (w 0x9d466ec323174d 0xb3c4fe8c3699bf 0x30de07f843119b2 0x5bc21882cf1275)))) (q (q (q (w 0xb3c6244c37986e 0x20b2624c16f186e 0x31224dec7e3137a 0x275c44f4c4988aa) (w 0x275e22a816f1076 0x211c27f83dd1499 0x212441d89d7010a 0x1684218816f0b82)) (q (w 0x170462f49d79892 0x275e624843113ae 0x2bba624c427088d 0x2bbe0b0815d010a) (w 0x2dfa033c17f00cd 0xedc303895716a6 0x1f94415812b091e 0x321a415c84110a6))) (q (q (w 0x1aa446a8c911176 0x2c2424786f096ff 0x331a66cccad0f3e 0x321a5bfc97d16fe) (w 0x235448e8c9b0a5e 0x2dfc66386a90d3a 0x5fc0ab452f92fa 0x32443948c8699c3)) (q (w 0x2f241cc8cd88e53 0x2b1a66cccad179a 0x22bc31f869d13de 0x277a4f7c97d0c0e) (w 0x329c6488c870256 0x5bc07f897d13de 0x4ac23089de958f 0x1e7c5848b93091e)))))) (q (q (q (q (q (w 0x8b2643c16f195a 0x26f2116c323066e 0x33824dec83f196a 0x1ca2653c32300da) (w 0x27bc6638729867e 0x13ba297c97d0a5e 0x23da670c2c10886 0x11c41ac844909c6)) (q (w 0x338e0d58a6504ee 0x78413a817f0141 0x329c25083c5069a 0xb0c0e5818d00da) (w 0x2b1c64380db19c2 0xfd420484010ae6 0x275c2df882b01fe 0xb3c16285bd02de))) (q (q (w 0x58466e89ee8ae7 0x26f466c8275010a 0x15ea653c16f01fe 0xd8c2728471084e) (w 0x15cc161844b088e 0x5bc4eb882b01fe 0xb141678ca701ba 0x12b2213c5bf0b7a)) (q (w 0x25f44f78ac70e52 0x1134370827719ba 0x2e2c2748447099a 0x109c2ba8577057a) (w 0xb141678ca701ba 0x5bc4eb85bf1056 0x8b45d344278b7a 0x2b1c64380db0646)))) (q (q (q (w 0x30fc4cd83f50802 0x8e416189ab0016 0x5bc4eb882b01fe 0xb1465380dd084e) (w 0x8b62df85bd059e 0x23544be8729158d 0x8d411986a902aa 0x9dc1ee89750962)) (q (w 0x14ba272c16f0db6 0xfcc13a809f02fe 0x10a421286e109ca 0x30fc238835706a6) (w 0x17644e78365089a 0x15dc225844715aa 0xb1465380dd045a 0x3fc2de8427059e))) (q (q (w 0x5bc4eb85bf1056 0x4ac432422d8596 0x337c39544278ff2 0x114c24784ad008e) (w 0x1dec40b87e50efa 0x5bc07f884110a6 0x1fbc2cc87f689cb 0x7a41c684488a5f)) (q (w 0xd4c23845738082 0x3e407d81928db7 0x8b62e0822c8e53 0x2cbc59686111149) (w 0x12b465c8cbb08c2 0x15fc18081b28c23 0x337c534879f195a 0x25f4308457f82fe))))) (q (q (q (q (w 0x255c377869d0afe 0x58430388af0c7e 0x5bc07f89bd010a 0x184606e85c30aff) (w 0x337c3bdccc51725 0x2242415cb7f102f 0x20aa448c5970b32 0x3fc16286110b86)) (q (w 0xb3c06e822d02de 0x20ae647889a8c23 0x227a4d5cc3d114d 0x12c42cb8cc107ce) (w 0x18fc34e882b198e 0x26f65778607115e 0xf744e486d10aad 0x1dec25880cd04ee))) (q (q (w 0x12242c880dd0206 0x22bc2fd869d095a 0x1dec66f8aef0c12 0x20aa066c0dd02de) (w 0x21466f81611246 0x3342308cb51722 0x13a453984ef099a 0x6bc06e816f01fe)) (q (w 0x18fc448882a819b 0x1dec66f8aef0c0e 0x3740b78c5f019a 0xb141168611059e) (w 0x205c4de40cd8582 0x2fa466f8cbc8b23 0x32d445c88871722 0x5bc07f859108c2)))) (q (q (q (w 0x8b430882c5019a 0x121a066c2cf01ba 0x56c17b45918272 0x23542f38c9b1922) (w 0x337c29286a903de 0x137c2bf83a70962 0x25d42ab855307ba 0xd4c37082770a6e)) (q (w 0xdfc226847106ae 0x324141844b088e 0x139454882c3001e 0x33416782c50b86) (w 0x275c07f816f045a 0x25c02e852482b7 0x8dc2a9833509c2 0x4403582090a6e))) (q (q (w 0x112a035c2811706 0xfbc25f83590806 0x4c29b85570aa6 0xe842b9806b031a) (w 0xa045c182c50396 0x25d429b800c80d7 0xa045c1806b039e 0x8e42e184e502b6)) (q (w 0x3fc4eb80cd059e 0xd4c599406b858a 0x111c1bf8471084a 0x3c06280c90896) (w 0x1ce20adca910586 0x165c3fa88a7151e 0x12c435485e71056 0x29342a983dd0a4e)))))))) (q (q (q (q (q (q (q (w 0x112c22384e3089a 0x1dec6718cdf07fe 0x172414081af01fe 0x82607f82c502b6) (w 0x10744618cbf0ab5 0xb44cd82770892 0x2cc43bd8027006a 0x30440ad8209039e)) (q (w 0xb3c11c82c500d6 0x5bc4eb822d019a 0x11439d402781fe 0x209c3cc88851152) (w 0x165c44f406b8fee 0x12c41f38cc0819b 0x33465e415b895a 0x1cea0adc4ad02b6))) (q (q (w 0x1e644548cbd008e 0x73e0b787f7104e 0x229c39c849b008d 0x165c41287f50f2a) (w 0x32f2023c16f039e 0x11c663815b08c2 0xb3c162877b19be 0x9c11680ff02de)) (q (w 0x1fe40fa889c804f 0x56e4488602808f 0x196a013c2cb004d 0xf6c23d80dd06b6) (w 0x23544a8891d02c2 0x21425686a90d3a 0x22a441e848f0732 0x73e44d886310a2)))) (q (q (q (w 0x218439c80851861 0x337c2cb883b1132 0x5bc0e782c50ef6 0x171416785c713ae) (w 0xef20e7c027045a 0x2282104c08507ce 0x165c45040cd819a 0xcd62cf888e84ef)) (q (w 0x167c41d437f913e 0xb2c0e743a7906a 0x2cb41628816839f 0x5bc65a80851862) (w 0x226c07f85c7165e 0x9c16784610b8a 0x9e165822d039e 0x73e008800d173d))) (q (q (w 0x21464b812b1059 0x112a116c16102ba 0x1f9a1dec4471762 0x167c3ac4471966a) (w 0x12b461b8b5c89cb 0x156e01380ff13fa 0x10441ed835b142d 0x19b42ee83fd0106)) (q (w 0x12d40c58a650d5e 0x146c097812d07ea 0x247437c8b5308f6 0xe64256869d12a2) (w 0x134c2df875116ba 0x15743a7873f0e96 0x16f43ad8bbb03ea 0xb3c2ad87610e8e))))) (q (q (q (q (w 0x1d7a041c0270e9a 0xb3c3b080830b2e 0x95c29e4083804e 0x264c47a84f70316) (w 0x2dbc3ad85291232 0xb3c3b085990b2e 0x1a7c37c897b0dde 0xf9c258869d0d46)) (q (w 0x1d5439f80830eba 0x9c3a687470ec6 0x4b62d785cc8107 0xb141658cdf1619) (w 0x3fc0418cb3004e 0x118416787608107 0x2c62041c0270106 0x69413e812f8a06))) (q (q (w 0x165c2e0875e84fb 0x9c04182cf0ec2 0xcc22089b4804f 0x1c9408f87e68107) (w 0x13de2de815a8883 0x1bfa29ec5a10e9d 0xb3416582c519be 0x3034256455b804e)) (q (w 0x190c31e890f0dda 0x15ce187849b1302 0x1c542cb85bd0e31 0x32c437d811d0ae6) (w 0x1c1438e871b0ab6 0x9c16682cf0dfa 0x9c167871a8ab7 0x170438c4573859a)))) (q (q (q (w 0x9c2b9855b0b2e 0x11544264027859a 0x19bc42f455b8e2e 0x1c1422a87e48ae7) (w 0x15fe2cc87ee88ab 0x25c04e83890081 0x180e19189608713 0xdd20f6c1ed071d)) (q (w 0x13443da406780ce 0x184643c8b04871f 0x25d232dccaf1945 0xd441e0466d9706) (w 0x131626289e48783 0x14ca357c4c71469 0x65c00e4533898e 0x1160b58044803b))) (q (q (w 0x26ba15bc199056d 0x6ac54c46d18312 0x1dee0d58c248e7f 0x1b621e0c3850781) (w 0x2e0c1bb46d98612 0x1dee13c877a86ef 0x32323dac16b12b9 0xbc56747e582d6)) (q (w 0x8a45e548179496 0x2146294886c9057 0x24d2448c17f0e5d 0xc8c5c948c3804e) (w 0x4c0c68b1c91eb 0x251248cc00d0022 0xa540c84945837e 0x25860e38b8a92bb)))))) (q (q (q (q (q (w 0x222a286c50d0cd9 0x98c1348961058a 0x19b60bf873284d3 0x114c4bac48f0959) (w 0x22ec457869d126a 0x1e2449c8ccd1276 0x25842ba82c301ba 0x71c2df82cd0596)) (q (w 0x170401b816511c2 0x2872229cc5f1186 0x166444a478984de 0x24be191892e9303) (w 0x71c19c8b69160d 0x114c47089af84d2 0x230c2e080370b7a 0x78c1cb445398be))) (q (q (w 0x2f0a0f1cb190a1a 0x93c2ab8215044a 0x71c5be824916d2 0x23842e0803704e2) (w 0x317c22985bd1186 0x114e0b3872e872f 0x9c435859910e5 0xd6c51748c3806e)) (q (w 0x26f62e0815a936b 0x13ce27a84f3124d 0x125427ac5bf10b5 0x166444749279306) (w 0xdc013886a9393 0x184616285990c22 0x249e493890b15e5 0x166443588b50cda)))) (q (q (q (w 0x14a42cc87ef02ca 0x22d40ba89268cdb 0xc8c399871310d6 0x14a4336833917ca) (w 0x166444a87ef111a 0xb140ad89bd0c22 0x18464e482cb059a 0x1cec4c185bf0b25)) (q (w 0xb2c66f8b928b27 0x1ac439466d858a 0x32f40ba8cc680d7 0xb34439871b0e76) (w 0x1fdc2c986f5121e 0x22a4450889b0a52 0x26f40ad86110cda 0x164e2cc886a859b))) (q (q (w 0x21d2166c4f70599 0x21ca27bc037004e 0x30d2308c037004e 0x922336c037004e) (w 0x25840d78523066e 0xb34165866d038e 0x19142df897c916b 0x1fa43a9886d023a)) (q (w 0x47417949278e5e 0x9c4934983861e 0x22d42de85c1006e 0x21d401b802710de) (w 0xb0a4e4c037004e 0x25845b485750e52 0x27240e382cb066e 0x22d61668397116a))))) (q (q (q (q (w 0x16f443a892710dd 0x19b42e08037004e 0xbe41128326924f 0x71c13483390492) (w 0x9a616688b5124e 0xdc0138cdf17b9 0x9a613482c50596 0x922193c2c517b9)) (q (w 0x25840d7852304de 0xb34291c1c70596 0x2da439448b584d2 0x170416189af066e) (w 0x22d419bc4b90aea 0x9a40e382cb12c2 0x9a630882cd072e 0x2e2c19b82cd0a46))) (q (q (w 0xb3413481c70596 0x113451e4269872e 0xc9e3018326859b 0x2fea19bc66d0c21) (w 0x25b40fa830f17aa 0x1cbc436885512fa 0x9c3f484f70ea6 0xc0de44f7806e)) (q (w 0x6242f886350c3e 0x130c26386208007 0x87415181d50006 0x23b450982f50482) (w 0x16f427b400383ea 0x265c31780028313 0x756303860b0c7e 0x622151c17f0311)))) (q (q (q (w 0x4ac0ea41898b7e 0xa8c193818883ab 0x9f42df8037004e 0xcdc2de88c30b82) (w 0x31242bd418984d2 0x156447d83590802 0x2df416082bd1662 0x78c16581b50a76)) (q (w 0x56c2de85c10976 0x6241388b83072e 0x2f0c2ab41b584d2 0xb14585882b044a) (w 0x71c124824f0596 0x6241388b83036a 0x1bc1e8418984d2 0x1d644ed873280df))) (q (q (w 0x2140ea83b6836b 0x9a62cb887283c7 0x2502151c2011795 0x89c1c442bd81f2) (w 0x32943a44327849a 0x1a40c143379946 0x26a1cbc09f0136 0x2dda0a5c09f0296)) (q (w 0x27c40d944c3921e 0x32454844c7891e 0x5c45dd44f78586 0x294c24784f48a47) (w 0x26042bf83090b32 0x26f40ad8c6b0a46 0xf9c59b44f58312 0x15fe46783308a47))))))) (q (q (q (q (q (q (w 0x152a2f8c65711ad 0x17c435446118e42 0x178c46b461f8962 0x188612e85b30a96) (w 0xef231acc6f0e91 0xff4077841101fe 0x177c00386890bee 0x22ec471801b015a)) (q (w 0x277c35483f511aa 0x20021dec12b095a 0x5c438f466d98e2 0x1d3231ac63502ee) (w 0x1d62390c7fd02e2 0x1a1a45ac80902e2 0x1ff2461c77302e2 0x233e4058801172a))) (q (q (w 0x66c0ad85bd1135 0x1ef444288271152 0x20444de87f71142 0x22f23dec4f50312) (w 0x12b406e86a911aa 0x1fdc4138799077a 0x13ca1dec76110c6 0xcc42a583050606)) (q (w 0x24745338ad4860b 0x2d2453c869d01ba 0x83c44d433187ce 0x12041c9839900ca) (w 0x247456a806907ea 0x12c44f3869d01ba 0x25ec1824065907a 0xc16457864d0c16)))) (q (q (q (w 0x13ce22f8a831759 0x5ec22488fd0139 0x1a4279871b01ee 0x22bc326830504a6) (w 0x224c44288270f32 0xc16226883d07ce 0x1a342ef80df08c5 0xdac1b686150cca)) (q (w 0x238c06e80810892 0x1942268305117a 0x204444288270f32 0x224c2d280430312) (w 0x1cec245848d07ce 0x20f409583310922 0x1fdc47087bd0ec2 0x13d443188a1137a))) (q (q (w 0x56c2df87bd010e 0xac408a82ea80cb 0x1b7416180cb037e 0x56c07c82990812) (w 0x1ef403286ad11c2 0x20f2032c4f50312 0x238443187610662 0x13d445080650232)) (q (w 0x6fe3648b3680cb 0x218c032848f1151 0x16fc0ad406589ea 0x5c43b0406580ca) (w 0x13d4408806505d7 0x10745c240658312 0x272182c40f069e 0x3745c0433182f6))))) (q (q (q (q (w 0x13ce0438a9e883b 0x2b52346c59910b5 0xc245294305860a 0x1ef652a8c048d93) (w 0x2c4a449c42513e9 0x201a493cb4b02e2 0xcba3abc75702e2 0x79415149418caa)) (q (w 0x205a151c24f04a2 0x94c5b448178016 0x1334267855092db 0x26be2a085569303) (w 0xbd24dec0f915ad 0x97449449c98bce 0x9742a3492991ae 0x2a9c02f848693af))) (q (q (w 0x3c05f8ad893cb 0x27c61298bd893df 0x3f22eac1ef0ba9 0x3744fd410d821a) (w 0x16ec2be835c93fb 0x100414d857a943b 0x13fc550429b8b16 0x7760ee86ba945f)) (q (w 0x28d65e984ff09d2 0x2834502858f05c9 0x107c215857a940b 0x2a0e50f899294d3) (w 0xcb254cc87f06b1 0xc3c64a4a9f8bc6 0x6fc5a94aa19872 0x1c8c32287d6837f)))) (q (q (q (w 0x2192322c7dd0faa 0x2b1e44e883f16a6 0x11f42b9c57310b9 0x2b1e3778957158e) (w 0x1122567cb7d0aad 0x1122017c02f0056 0x16f44e1836b021a 0x12fc161410d9302)) (q (w 0x12fe22384490aee 0x543bc8bd70f01 0x2b5e06e80fb0d0e 0x250c2bb8b630585) (w 0x1b742de8ad7088e 0xa6c0608a6895af 0x11142e085bb09be 0x11f2060c41f088e))) (q (q (w 0xa845e6429b8256 0x117c22d82670992 0x94c15281fd006e 0xf141e5855706ba) (w 0xe0420f84a1075a 0x20f450e856b0a16 0x1ff43848309141e 0x20bc4188815105a)) (q (w 0xa962a1855d0912 0x1c5426fc309141d 0x2876436880b1136 0x1a6432b8a4315c1) (w 0x155a56cc39908f6 0x1a642938657182a 0x17a6184847b0bd2 0x19343768a2911e5)))))) (q (q (q (q (q (w 0xa044d748f38612 0xe642f449af8c06 0x247452f8b368bd3 0x2b8a514c39912a2) (w 0x26043e3892b1386 0x3dc16a84be94bf 0x1d8426f86fc95c7 0x2f8a577c7530e92)) (q (w 0x38c5eb4b0583ea 0x294c62a871b0fb6 0x2bbc4a4894b0612 0x169c4464b07943a) (w 0x169c42d4b2d8faa 0x2cb456c8b318f96 0x12841e5855704a6 0x270c1c083f5083e))) (q (q (w 0x128c244817b160e 0x16f44c089d514be 0x1640f6809895b3 0xabc5fb8c3f028a) (w 0x12841e682e50562 0x142c1c08409083e 0x17042448b071386 0x26044ea8a5f0946)) (q (w 0x252256ccad90b7a 0x4ac5a9891d11e6 0x1f542ce889a960f 0x24fc62a8b071667) (w 0x17a46564b078b7a 0x1dec16d8b131792 0x142c1c083f5083e 0x297c56c8b071386)))) (q (q (q (w 0x16f4244898113aa 0x20bc0a3882c8bd3 0x2f5c0a3886c94bf 0x30449f8a5f18aa) (w 0x10ac22389f501ba 0xf141f884a1083e 0x16f424485e907ba 0x1c86390882e8bd3)) (q (w 0x297e4a581711291 0x2b6643681711015 0x2d5a583c1711001 0xa6c4004a5f94be) (w 0x18b4463895711e6 0xdc5ab80850372 0xf2c2ab825304e6 0xe041fa841f0942))) (q (q (w 0x26044ea8a5f1386 0x17a439085bd0912 0x6fe09581be8373 0x2b640df8b0710a9) (w 0x27d41ad80c1127e 0x128420f842b088a 0x6e41ee83c507e2 0x16f424485e90e42)) (q (w 0x6e620f877a8183 0x142c1648381161a 0x2b8c2448aef1386 0x17a62de898113aa) (w 0x218c40084df0e19 0x3745eb84df90aa 0x2b8c2de84bf143a 0xe040dc8010897f))))) (q (q (q (q (w 0x12fc4e1850b0592 0x2b8c2448ad7054a 0x17a42de898113aa 0x5b438741b98182) (w 0x17a40dc83371006 0x16f44c089d515c6 0x1c8415241b98182 0x287457784df037e)) (q (w 0x27d41ad80f7141a 0x107c2158445088e 0xf741e283f10942 0x16f424480c10372) (w 0xf1453481428183 0x222c0088a6f0dc2 0x7ac4d78013001a 0x2e0c4d685411632))) (q (q (w 0x16f41408cdf02fe 0x128413986e68287 0x12bc20f803707ba 0x235434e8447076e) (w 0x1bc434c891d01ba 0x204c1cc8171142a 0x1d8c44e883f10ca 0x12240a180c110ea)) (q (w 0x2842060c4a30b7a 0x28a465041b99452 0xc244c28cd2854b 0x246c337442b8ffa) (w 0x2f543a98309142a 0x200c437885510da 0x195c556880c897f 0xf9c3ae8a150d32)))) (q (q (q (w 0x2a3226fc3990372 0x20045a485290612 0x2b1a26fc4df10be 0x29e434f80dd147a) (w 0x4ac18483e71692 0x1d6c42e880b112e 0x16f425f842b09be 0x1d741f382a489bf)) (q (w 0x1312152c30902e2 0x76c1b8830b09ae 0x14642da866f0432 0x1a7437689930952) (w 0x24740df897b0d9e 0x28541f385290d2a 0xa943a4880d0ee2 0x2c1c3a841db8732))) (q (q (w 0xa9656c875a8433 0x137c390821903b6 0x3042de8489097e 0x6e40b8876283b7) (w 0x2194451881307ce 0x76c43a889d107e 0x76e06085bd0912 0x14a44d4818918a9)) (q (w 0x137e25781b910be 0x111c48e83f50535 0x51c25780dd0d3a 0xb7c16c8bcc8b6b) (w 0x2f322f4c59d107a 0x17a43e382c50596 0x26ec01b42c599be 0x238c1db851900f2)))))))))) (w 0x1a6434a88d50d9e 0x2f543a98529142a 0xb2e437885510da 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(2,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(14,299613830707999702000601530415),(18,62871522110316105037971596),(19,106115153797167),(23,118761685377159),(27,1425454),(34,2535548817783202240660741470543901),(35,1053944575707963435),(38,827043686533867342118183862342),(50,9150666050926625734753),(51,117660227706966),(53,74960263707529944708153375),(55,71334740861516989502693515),(65,14564253847),(71,1085482420906836129),(88,117660227911766),(90,127242468005662085500534803),(92,8117414157133615882380),(96,73451135867647629280862267),(102,136355684155504),(105,64383048328715367900954771),(118,117570471175457090184601610),(134,2776773571725186053705765424288944449249230982),(145,117570471193471488694116358),(150,14020088512500382638140),(151,8892384612846214152361),(157,707150362641645626),(160,119859250954395),(161,1094507215434817693),(163,309514329630138465305336471574),(164,16644980823),(165,7674696811760306995336),(172,240188176272918691969226989599),(173,16644980966),(194,2089335797133173826439968242941962),(195,2170465435547780508135207559380998),(196,16644579511),(197,194621209362531),(198,91819019944070),(199,94018043199622),(200,98416089710726),(201,124804368777350),(205,20771479611373918284407259527203119136),(207,14905419600110310195234),(208,95117554827398),(209,99515601338502),(215,16242262243),(217,14020088509750865256508),(218,86446682307337513307734038),(219,1360184397399375886),(220,4381532820947998282513641844105248),(222,10847144912192706764806),(223,264946977058590268120166260767),(225,127008761110697),(230,70126220951324129169359015),(231,1026919682631073959),(232,1049465169229701254),(234,47688366808428672603897123629693132814),(237,73450397984372782437761083),(238,1121528814071259303),(239,128655344132265),(240,109962371203209),(241,18943669410329915909079727572120764447),(244,13355909257),(246,128103306305670),(248,57491443542417847953778846112267059206),(252,13355924648406880313355),(253,238056951521312),(254,309514329630174497402702397472),(255,10994736881380184383498),(260,279803768576604364068803043350),(264,1053944579064430763),(265,1053937981860438154),(266,1053944578930204810),(268,981890278393331745),(272,1117012562409168989),(278,86446239720557494717898774),(285,37781330205429361757511722),(308,16643940448),(315,136355548913776),(318,1085496168560468137),(326,11289920813158069854226),(331,1094477526070509718),(333,12765561280206010277919),(334,1089971177462849682),(335,1089973376486105234),(337,8412557569709665730702),(338,128655746220065),(340,517249969341432039186687935647780430217282),(341,15643361425051380760596),(347,111234457600773039487164461),(350,986407080079843475),(354,12953296974),(357,39881586497194923089334035753361432608),(358,118207567044691),(372,136351657074840),(373,1116958684795641889),(386,73148498570861897797746822),(403,435807790716392139002920157318),(408,7674638254519522279564),(410,131956831314032),(411,105563317608481),(420,10551803352778528759833),(421,14794739153262386675778),(430,4612208486566060326944),(432,12027736550504451858438),(442,117660630597718),(443,1085489020795486384),(445,66499000473371151367766155),(447,133057014972528),(448,1049465171511795922),(452,53198934889711962890010758),(453,16108036313),(455,1121523865262686420),(456,7969930299079226892424),(459,62871226962402128384057480),(461,2974049),(464,132506654941360),(465,12175328519691929477130),(467,16242229326),(475,86441553765684210439553055),(476,11585037196439035723823),(478,185595547259120661357855148113465523292250570987143178),(480,136905439715529),(487,1085496168627699853),(507,194068164771872),(510,12470512451469814947858),(518,8043744303020015943879),(524,109411771653779054783848495),(525,153824247165813226898073070772647151149090),(526,1035946120788467735),(528,134706416476340),(531,981886981669904411),(533,594281948101542712598958923808),(535,73752592536779443454320793),(540,12986944725439260139545),(541,29319845736439718850330655),(544,8043618171433854951451),(553,702614320642777113),(554,7896044216647773003834),(555,1053910488633172043),(568,981886983817895994),(572,3579082729848245190688),(577,133055739748507),(590,127006881423459),(593,14832844956),(594,34156139369260889183739936),(596,111225787599529900205940815),(601,2535581007247682056356713288040480),(603,118211795427475),(605,15705358563),(606,16242229475),(607,594281949061075163750039519291),(609,15827815375332908326944),(610,297137347494716228791800496162),(611,37783211944481459865616416),(612,297140974714950986839901093940),(616,16711983320),(623,2676386185941146917464577976979297962568572960),(626,15435980830),(633,132502896590987),(634,1117019163706990689),(635,8929174493463661822102),(636,9187573052624927908041),(637,7627077364375599745628966268502056),(638,13282196222757367775272),(646,74962293200719305290121384),(647,1117024664621220008),(654,1562817794536857632),(657,100949475383920686996774982),(661,972895730301067417),(663,136354878406714),(664,13429734148749316948012),(665,307042076882487431396084695084),(670,14362239006),(671,131957302050988),(672,130307833176236),(674,111234162421339913628229664),(678,9187577559523492823249),(685,8855401009271242760281),(693,5050916748228279694518374927654944),(697,940906974040123966614305194044),(703,19647258394225192691089440),(706,309519165813032273038830600224),(708,36272091640008663909163026),(712,8117553796212875042955),(713,15436030048),(714,16645005524),(725,14352107383980324208694),(730,35893516913771843344625443881936486431),(743,14206428078128464511811598),(745,14351864145614343323654),(746,1860080661596823626),(747,14499438098204019736582),(748,1035946125889290383),(749,14315123789751604543522),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(753,3023169),(754,5050854819189338533401534304747552),(755,3547451),(758,3350793),(759,127008760782983),(760,1950120765420855328),(761,3186967),(762,118477903405421912725274630),(764,3318039),(765,3449113),(766,3547417),(767,3318043),(768,264946977058585738679398146062),(769,1085473624679514269),(770,3023135),(774,3514655),(775,1950141653927059470),(776,34155991763778153507848224),(777,2515266397298923014271456770277404),(778,14499591248083033849922),(779,14462787848422581518390),(780,14905509706191610757174),(781,29319845722916825407553568),(782,3186983),(783,34155733468824325874638880),(784,36574175408367542557073440),(785,3350823),(786,3186987),(787,3219755),(788,86441553765684210439544854),(789,794777152295140920940162179086),(791,3481903),(793,3547439),(794,105563586043937),(796,16242098231),(797,15053083658781287170102),(798,3383611),(799,3416379),(800,32644945066126123295170586),(802,4868357715826667050696222863384602),(803,6899902007426614665270),(804,3350845),(805,80273610948675),(811,3547457),(812,3187043),(813,54408192786748712834834463),(814,3187015),(815,14647165200672710262850),(816,3219811),(817,14942313105852063088706),(818,15052993570294320398402),(819,3219787),(822,8043645193034236928064),(823,14020088508102268911676),(824,80273610948709),(827,3023183),(829,3481935),(830,3514703),(833,282280555275775397087943393298),(834,1040449725516931207),(835,80273610948638),(838,126458467917914),(840,190769629986848),(841,2842911),(843,3514715),(845,1035908187906162790),(850,13577312604388663763017),(851,1089951383434608754),(853,1080944184179867760),(854,1116972981198831736),(855,277331515939597768003812868140),(856,123616834470152191827386402),(861,1121528814071316649),(862,32644945066125572801159182),(863,32342381650910976496189482),(866,309519165923712734181814820878),(868,37783396411922745173434400),(870,1053944579265749130),(871,3481963),(872,2028404386284037923462673126735878),(873,1094495120471548054),(875,15975290227836303171606),(876,4612172457769041354800),(877,1117012018358452376),(878,1094493471136735379),(879,1418702609883955260),(880,1026919683100868776),(881,1441187618846146589),(882,3449209),(883,1085489020191482032),(884,109411771653769707727052827),(885,34156139261156903793066016),(887,3416445),(892,3383659),(895,810742502202212376),(896,132506722107561),(912,12885540897),(916,1022435325195247754),(927,9187564032779745624237),(928,1562766664964194318),(929,34156139369260888915304480),(939,125906967076897),(946,1044962120432017543),(947,54837267154132689459542323985201561671),(949,819735405792378934),(951,837749804301860922),(953,864771402066083904),(954,1508723469435748366),(956,80273610948686),(957,136905372631213),(958,963869287847886934),(960,981864992377716826),(962,80273610948704),(963,23879015370781403396653070),(964,106114617442365),(966,1085496168627699916),(967,123617277192009961460531234),(969,4612172457219889520669),(971,9187573055923462799573),(973,5050854819189338528897934677377056),(975,98967590600828),(977,1089990971155439762),(980,2974031),(981,136352327458880),(982,34155991763780352463994912),(983,1562782060006162458),(984,2535566147130843000300927109513230),(985,72846340947973834312122568),(986,3579078226246335963158),(987,106115422855328),(988,12765561280206010277917),(990,3568289389565677743199059641352937964952633376),(991,614091710584585833374241325254),(1010,3579078221848289452046),(1035,8929206034601757237383),(1045,1067478468093370536),(1058,96768164479022),(1059,29319661219454985995280398),(1060,16242229462),(1064,1053911039865626720),(1093,124806650757288),(1096,106113677393948),(1097,8486497687635838517448),(1109,12322934001327489499206),(1110,125359158403281),(1111,3383583),(1112,2629919),(1113,1445673074652561430),(1114,1035933474257379361),(1115,1418702609883824188),(1116,1117024659184681049),(1117,10551947470165694996502),(1118,708176663915671775896394014742),(1119,157784281055264),(1120,837722313356206107),(1121,7084207325725359611937),(1122,1026940026482163865),(1123,3383599),(1124,12986944725439260139551),(1125,66497856824778177679360139),(1126,1058448728514674823),(1127,104580717454782197068726298),(1128,972895730300936330),(1129,1121528813870096557),(1130,3547423),(1131,1441214007527989280),(1132,9187527987483609186358),(1133,8855139778499468304443),(1134,96722109052197495596605472),(1135,8412683683694915035271),(1136,16644882646),(1137,10551947470165694996494),(1138,86441775180659589822799886),(1139,16644489303),(1140,16644751542),(1141,16644882614),(1142,11142315338119512449038),(1143,226503757791264),(1144,104576695564619044209549341),(1146,74960522110598757613805688),(1147,132506722082992),(1148,5050916748228279694518374927663136),(1149,118211527385238),(1150,126457864577158),(1151,10551974489564368805902),(1152,2629947),(1153,37782510824073876090470431),(1154,1044962122311065775),(1155,559606930624056423382736355374),(1156,19647258394216945615552526),(1157,3121505),(1158,819708462857895969),(1159,3514721),(1160,11843318655411913613344),(1161,1445708812874547232),(1162,24181431311148993462222862),(1163,1292586425543950368),(1164,69823878815973622005727400),(1165,3121499),(1166,3383643),(1167,2892123),(1168,309514329630138468605683433504),(1169,2580767),(1170,80273610948732),(1171,596745134016519892940522004513),(1172,4169256920475211399182),(1173,16644489294),(1174,117660630564928),(1175,869290946961080477),(1176,14362787964),(1177,1040432131183337622),(1178,16644751456),(1179,14315123807345938333762),(1180,136353804664890),(1181,16644751390),(1182,16643448862),(1184,235299850911776),(1185,824241204979908742),(1186,8670811988390934077609),(1187,136355683762240),(1188,136352328237120),(1189,16644489312),(1190,133055269830720),(1191,19647258394225192422604814),(1192,3383631),(1193,2892111),(1194,29319698112943135964528654),(1195,3416411),(1196,1121524408642306150),(1197,2744607),(1198,842273747645841542),(1199,1040455771018879081),(1200,74962256293718160435437736),(1201,1044962120432017583),(1202,1040432130981970062),(1203,85766269542459),(1204,8929061886975671803965),(1205,2398292919958622093326),(1206,96218408640561),(1207,14508844000472858901004302),(1208,972895731307430035),(1209,8117414157133615824923),(1210,12987070831177367224352),(1211,1080962878159519856),(1212,102816082665614),(1213,3481969),(1214,14631010397),(1215,11585037196439035699226),(1216,16175112400),(1217,11585118260681968443421),(1219,130307833036972),(1220,2398346977998832664602),(1221,66498926925102680015872140),(1222,2028404384168011861222355525255174),(1223,11142315338119445266446),(1224,19647258394225192691040270),(1225,13577366650333239574576),(1226,9150639005139001606187),(1227,3416427),(1228,7084252354570109820987),(1229,118211594215559),(1230,8412710711340798935190),(1231,100059182391311),(1232,100615380688935),(1233,136352328163480),(1234,7084387452663326171179),(1235,9187568547375831777492),(1237,1089956879381831773),(1238,106115020226720),(1240,58337054090517623562469515),(1241,1121529363693240532),(1242,118761684787223),(1243,118211594494102),(1244,995408229403050120),(1246,8486488680434569994374),(1247,10551893420373096783894),(1248,10551929440923711389721),(1249,75264524655623515829674192),(1250,1292566082363932698),(1251,1441220604597633053),(1252,1950091627960025114),(1253,34155733486843123370377230),(1254,13356005721448725102666),(1255,109412682498185),(1256,1121528813870252208),(1257,1121528814138876109),(1258,8892384613399460028624),(1259,13577312604388730609711),(1260,29319698112917294823981070),(1261,10551803340134145040406),(1262,12765709902292852490266),(1263,29319845736440270149648410),(1264,1589814654229102662),(1265,29319698112943136233275424),(1266,38884381549102805915778324874065657998),(1267,29319698112917294823981078),(1268,13577312604388730871887),(1269,1085494518957400233),(1270,12987052816778052313120),(1271,70730278001252019729522835),(1272,96218407903275),(1273,37782916796576828725092377),(1274,1035946675981140168),(1275,1950127362490499101),(1276,118761685926023),(1277,1040449725516660871),(1278,1040449725516537879),(1279,1508768004824694864),(1280,111225344855148633803726895),(1281,1562802403186180128),(1282,5050916748232006472816148891484312),(1283,1121523315976364201),(1284,37783211944482009621430304),(1285,1044962122311319752),(1286,1121530463808970968),(1287,4464548965583463874585),(1289,94904624852840169098043423),(1290,12765561280205473407007),(1291,74961333870937287085834423),(1292,9187514494833447813320),(1293,1121528814205984976),(1295,106113609998385),(1296,238048629981216),(1297,309519165923766794971811274812),(1298,27808651527870649867649046),(1299,132505111232621),(1300,1022603762376565184480989020239),(1301,60147454136610015368790030),(1302,123615100291544634567647238),(1303,9187564043226314383574),(1304,792729753094414482),(1305,827009236169938983353821290570),(1306,75264524655623515695136942),(1307,1878069771875745852),(1308,13577366650333239771216),(1309,9187564043226314358984),(1311,842273746773524627),(1312,4169432579004432777248),(1313,11806479192865622065184),(1314,12765709898993713274909),(1315,544757697290793403921059741836),(1316,118211594076231),(1317,118211594018951),(1318,132506722107585),(1319,827042477460455760500823244872),(1320,1932097572630626384),(1321,37783396411922745173442592),(1322,1441220604597805088),(1323,117269494144196338226946082),(1324,1441205211435073561),(1325,14020088509751939129436),(1326,118761684885575),(1327,9150670556176124919841),(1328,194068164870176),(1329,8929206035155875692742),(1330,1085494518957662409),(1331,1558361475721682970),(1333,1121523315976626377),(1334,1589839392301080608),(1336,122407096840658888262115334),(1337,127008761258150),(1338,1040455773166428295),(1339,1040450275608019079),(1340,29319845686869884500394006),(1341,127558852821063),(1342,13577366650333038239821),(1343,9187568546825404866761),(1344,1085496168560591049),(1345,911182205488357403853501104189),(1346,9187568547375831777481),(1347,1026942225773822109),(1348,7711175922556344959008),(1349,972895730502123655),(1351,37782916796570231252451357),(1352,8929061901822569136274),(1353,122105197422654854925770786),(1354,819754099772031030),(1355,96768768655495),(1356,1080980472493310064),(1357,1121521666105204940),(1358,1040450275608289415),(1359,202864257892400),(1360,1116992773615493179),(1361,238048629882912),(1362,1085463729074946190),(1363,8633913992245169733770),(1364,75264561580636860640370904),(1365,1121529364297220297),(1366,1441220604597854240),(1367,1044962122311000233),(1368,14905509701243808317480),(1369,1589821252104241226),(1370,29319845736440270149992480),(1371,34155733468823776722681870),(1372,100059182276633),(1373,8117409665079062012051),(1374,7121294492848293650486),(1375,8597119583838906024076),(1376,1080963972637270070),(1377,1040428282691272873),(1378,1855536378965327904),(1380,106114416058422),(1381,10551947455322220896270),(1382,10469998625),(1383,72846414644858892733243558),(1384,98416425255046),(1385,972895729025728659),(1386,1035946125889290374),(1389,788210208669253766),(1390,128107534688406),(1391,1121528813870399654),(1392,126456723587136),(1393,8966167077297705115801),(1394,15436529742),(1395,15436529760),(1396,131956831862896),(1397,15436791990),(1398,963823652342865945),(1400,1080966175620202523),(1401,12987070831177165439005),(1402,19647073926776208520060942),(1403,119861130215514),(1404,7674638253419138211976),(1405,12322934001327489499150),(1406,864753256096997423),(1407,105557411618831),(1408,1089968428347703360),(1409,1089970077414260850),(1410,264946673646399610962649014286),(1412,837768498281513018),(1413,8412526042313250930856),(1415,106115489988761),(1416,56826413423925238221193362),(1417,864790096045736000),(1418,58035339234529919429312576),(1419,130307833077932),(1420,1085496168627437740),(1421,8043645166094993940544),(1422,1040455773099180166),(1423,1094503917571063974),(1424,11745444009),(1425,127008760971335),(1426,995415378779332754),(1427,6862977020473640075402),(1428,96218677321870),(1429,1053911039865626654),(1430,128658296979562),(1431,9150566928848098377817),(1432,126458468417626),(1433,136355146809450),(1435,12322906976431257542726),(1436,12322906976431257542670),(1437,8966153565944704819334),(1438,968374537145409671),(1439,56826413423925238221193367),(1440,102816149790859),(1441,127008962789590),(1442,7969961829223346929810),(1443,127558852501670),(1444,12987016787981905813536),(1446,7969898751338826875028),(1447,1121528814205984944),(1448,981843547941068830),(1449,12765628834750780792858),(1450,132506453704913),(1452,599232500292505206097327055048),(1453,14362140702),(1454,119853277749278),(1455,1121523315976298665),(1456,39216688545572550453213186462837874828),(1457,118761685573767),(1458,64986515114354246910296094),(1459,1089954680358510679),(1460,96768768655499),(1461,136902151077918),(1462,15772074014),(1464,309514329630138468605683433501),(1465,73146875099735434166681735),(1466,869294795721678902),(1467,12987016787981637378080),(1468,279803768576604378913216659487),(1469,128106460790951),(1470,8744810635517526139046),(1473,16175112368),(1475,309519165923789313519502458912),(1476,16242204843),(1477,9150666051479267508390),(1478,564555066033151200969620537478),(1479,96768768655375),(1481,1116991675178483832),(1482,12765628834200420999194),(1483,13355924648408021327914),(1484,981870491076845706),(1485,1058442681200779430),(1486,8412557571359201657000),(1488,1012654900665982928595003260938),(1489,1914091971019407408),(1490,100617059377294),(1491,106115489988765),(1492,6936818042713054355603),(1493,41376602678799061265625369024492331040),(1495,85222285762590),(1497,96218878656654),(1498,96218677297291),(1499,824254950485901447),(1500,132502896558222),(1502,16643940382),(1503,16308322334),(1504,7651278878),(1506,136904432869548),(1507,10551929462364255281166),(1508,1053941280395296874),(1509,1026919682631098536),(1510,98967590600782),(1511,981870484633411611),(1512,86446239585456102966550542),(1513,75264524642109965081100456),(1514,119853948862539),(1515,264946977058585753522872246294),(1517,16242229430),(1518,98967590600800),(1519,963872585039691799),(1520,136354072518746),(1521,225322920576877649162462814222),(1522,1035926881885814886),(1523,13023757126250176700438),(1524,279803768724178316658479456278),(1525,12322780866295170981919),(1526,6442835983),(1527,11806425149670160719904),(1528,1441187618913247257),(1529,1621361843598065703),(1530,136901345599627),(1531,65894279435249244284600468),(1532,106115489980576),(1533,27808651491857247890653210),(1534,16644874355),(1535,117660629778465),(1536,122408351372412926619615298),(1537,123315045737123898500644930),(1539,1288112508703596570),(1540,1414224295198343194),(1541,2069018727022511956627962493747206),(1543,132502896558219),(1545,75264524655624065786445995),(1547,1855551770315939888),(1548,63145348290970494991996903881989120026),(1549,136128068075627420567365118791552516448262),(1550,15200626076827052007456),(1551,106115489980573),(1552,104576031414278396255363103),(1553,2434136767347830231678982132613144),(1555,18136064199188913963876366),(1556,15435980896),(1557,279807093454708262015361998880),(1558,104576695564622343550132250),(1559,8855419025868774957083),(1561,309517351944682983435171766286),(1564,136351656935452),(1565,20771215915288153484462613428554760226),(1566,8928926761944420720733),(1568,6863008500583537827867),(1569,8117490718327281238164),(1570,126456320155706),(1571,37782510941182860168790047),(1573,1116958682648125499),(1574,42885316059195),(1575,19647073926784454924427278),(1576,16644980814),(1577,53332555817038),(1578,136354073067610),(1579,37783396411922195417628704),(1580,157784281153568),(1581,52780920709179),(1582,1053928080819183644),(1583,16644980950),(1584,851283145185796126),(1585,1080992561818869838),(1586,539769061058762446553242501160),(1587,1085496168627544240),(1588,1053962166686457949),(1590,136354878455872),(1593,10293733599277256081474),(1594,117660630065216),(1595,136353804714048),(1596,1562817797959811164),(1597,1026919682966642856),(1598,8929251052458102587560),(1599,12214755358),(1600,16241836062),(1601,15436529779),(1602,10551803340134145040398),(1604,8892353066758370107560),(1605,12953419929),(1609,8855491099955487432747),(1610,16644489340),(1611,102258474082319),(1612,128658296430698),(1614,136351924568119),(1615,136351925583930),(1617,864774697848676383),(1618,83569393803297),(1620,136355549462640),(1621,126456052252696),(1622,981883686357368922),(1625,85772108308513),(1627,9150566947541339070491),(1628,9150422813660022513722),(1630,1116978477548707933),(1631,8744693536429454770312),(1633,1080949679992873053),(1636,126458468679770),(1637,15436791932),(1638,136354073329754),(1639,131957099700302),(1640,136355549724784),(1641,14020606488578863251516),(1642,708159734268174703672722456607),(1643,264946977058585738679398121486),(1645,1121528813870252225),(1647,12953428125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc1e6826f0139 0x238c1db84a100f2 0x1a6422388d5083e 0x5fc5eb8a1501ba) (w 0xe641ee83e70eba 0x17a625184890372 0x17a442f83e709bd 0xf9c2da44df8912)) (q (w 0x137c3ad885d112e 0x16f424482c50596 0xb745e642c58946 0x5bc38482d719be) (w 0x19ba26fc82f0e9a 0x1bb42a485b5943e 0xda2f4c5290d96 0x1bb420c866f0f12))) (q (q (w 0x285434a891d0d9e 0x21b45ea87530a52 0x322a378c86f10aa 0x5bc38b878999be) (w 0x28a42f448f38eba 0x24fe0b288f307ce 0x1d440b787890e19 0xb745e4493f927e)) (q (w 0x5bc38a82d719be 0x137c378893f0eb6 0x16f424482c502ca 0x1e2438e42c58946) (w 0xf9c0dc876302de 0x227441f88651146 0x3040ed82c510ea 0x30625185bd0912)))) (q (q (q (w 0xef435086e50b6d 0x10544e182b5095a 0x1a0c1c08b4508b6 0x2d4c23d812507ea) (w 0xe643f5855d0862 0x275427883e307be 0x1d1c0b881b907ba 0x1fa43f387e30fe2)) (q (w 0x1c142de87ed0912 0x2c220edc5c10182 0x43420f82c90ef6 0x270c28585090702) (w 0x247434e84ad1972 0x27543b7804303b6 0x1d1c0b881b907ba 0x16f43f8817b0fda))) (q (q (w 0x12243f487e70fc6 0x43625180c10b82 0x23fc00682c90f81 0x325c285877b11aa) (w 0x11ec01b8cb90d32 0xfd420f8aa7156a 0x244fc8b63005e 0xf744ea87470732)) (q (w 0x12243f187f10372 0x170438285bd0fda 0x1f044e18c9c858b 0x275420486dd0702) (w 0xef62de85c10fda 0xef40bd82c50219 0x1d1c0b881b907ba 0x16f43f887df0946))))) (q (q (q (q (w 0x17043f487e70fc6 0x1a62086c0c10912 0x2afc0ed82531546 0xf741de87ed13aa) (w 0x4343a381710372 0x1fc43ef80690086 0x1fa43f387e30b7a 0x128c06085c10912)) (q (w 0x1fbc4e187f6821b 0x76e3f685a70b3a 0x2b8c162810d0edd 0x27541de81db0f82) (w 0x1d1c0b881b907ba 0x1f9c3f684890fbe 0x1fa42de87f10fc6 0x128c0a185c10182))) (q (q (w 0x19bc19587de821b 0x1b2c37685e91326 0xf9c0dc8a2902ca 0x1fc43fc810d0fe6) (w 0x3043f487e70fc6 0x3062e085bd0912 0x1cb2086c4bf10e9 0x1d220dcc75102d2)) (q (w 0x59e393870702ce 0x2fec13981f5006d 0xf14184812b06ee 0x21b44018bd50ea6) (w 0x1224250887510aa 0x5b437d41db884a 0x12240ed810c858b 0x2fea086c0c10b7a)))) (q (q (q (w 0x76e1cc8121061e 0x4340a1c1430945 0x21d4165882e877b 0x4342de8489077a) (w 0x21d4378882e8597 0x43416581650286 0x2b82086c5bd0912 0x11e2165ccab02f2)) (q (w 0x14a437443bd889a 0xe64556880d0cde 0x2474354865716a6 0x1a7c377869d0df2) (w 0xc242b944bf895a 0x294437a44df9002 0x217c26f83e70ae7 0x1ff439081fc8b6f))) (q (q (w 0x1d220fec83f105a 0x290c400880b1842 0x1aa434e8657123a 0xb1c52f45e9895a) (w 0xcdc13c846d124e 0x7f40f385bd0bd2 0xef20fec44d04a6 0x7f4409876302e2)) (q (w 0x12244ea837704a6 0x12841e283550b7a 0x7f608680c1084a 0xef641f87210855) (w 0x195c25f8aad1015 0x19ba215c4ad0d52 0x5c43ae83e70ae6 0xf9c0ac44bf8612)))))) (q (q (q (q (q (w 0x12fc406874902b3 0x16dc21582a50732 0x1d8c1cc81588857 0x56644e88651146) (w 0x12240fe83bd0856 0x434060844d0b7a 0x2f3416c883c83fb 0x94c2a382750b5e)) (q (w 0x172c180833903ca 0x1a7c4bd86ef19a6 0x20fc63184ad0d46 0x62459943bd9072) (w 0x50e0a181fc8857 0x1134244817f0779 0x9ec05043bd8946 0x337c16b8bcd007a))) (q (q (w 0xef40b2816f0e12 0xf341e284a30e9a 0x1d721dec4250942 0x2a0a25fc85f1842) (w 0x12fc337817f07ce 0x1a8c4bd869d123a 0x1134256869f0dde 0x5fc04e45738912)) (q (w 0xdc03c85af84de 0x1d6c42e83b711c6 0x12b435488d50ae6 0x264a2b9c44d0912) (w 0x1a7c4bd86ef0b6a 0x23cc1f384ab0d46 0x11b421545b582ca 0x16d43ad816f0e2a)))) (q (q (q (w 0x56422684890ae6 0xf340fe8143077a 0x43425184a1078a 0x109422685bd0912) (w 0x99c01b410d8182 0x1fa40b884788287 0x1134244837704a6 0x1f7c06087ed115a)) (q (w 0x5662e0810d0e8e 0x1a7412985d50499 0x2d24259803700f2 0x5c41f38c2b1396) (w 0x5643f985290fd2 0x113424487df0e8e 0x1f9c1cc87f90182 0x4343f185bd0fe2))) (q (q (w 0xa041bb41598b82 0x3040ac87ed115a 0xda0fec10d0b82 0x272c03c8c970b5e) (w 0x128c25087e9079a 0xe640ac81fd0fe6 0x1f9c3f187f1115a 0x1134212810d0fda)) (q (w 0x17042de84890182 0x4360fa81da8183 0x5665f880e31165 0x22520fec58d1419) (w 0x86442a43778b4e 0x193445783b6877b 0x240455643cd806e 0x1b9a251c2f30857))))) (q (q (q (q (w 0x21401b44b3878a 0x4ac3d7829a8ae7 0x16d64d68bdc8b5f 0x1454254835b0939) (w 0x254437c897b166e 0x14a41f386ed0de6 0x2d4a24ec3990cde 0x2d4a2dbc52918f2)) (q (w 0x1bda2eac66f1236 0x38c5f445e99392 0x2cac3ae46a182de 0x5c45018a148dcf) (w 0xb160b482c48dd3 0x252a378c85110dd 0x14a420c46f38312 0x20b41f3885e8833))) (q (q (w 0x12fe25f88968deb 0x1d4a37dc3991399 0x237a396c855076e 0x5a43a9476f86ca) (w 0x18d631a88030e5e 0x45a1d0c2730741 0x1d723c4c0d101e6 0x2a2a3d7c74d07ce)) (q (w 0x247460e485181f6 0x236e46d880c91bf 0xb1437e81730e3d 0xddc3ee416782ce) (w 0x1d7461787b082e7 0x69409742c5912e 0xdde52a8a56825f 0x2a5a3d8c1710e8d)))) (q (q (q (w 0x9fc58448f38392 0xfd4515490184f2 0xa5a48dc4470892 0x1fa2493c1cb01f6) (w 0x2f723d8c7df0f62 0x1b3c37d493f866e 0xf9c44b49858d2a 0x2d2419589929353)) (q (w 0x1b0437c890f0d96 0x724277432b87ce 0xe644d449af86ce 0x21d24d4c3db07b2) (w 0x4cc3bc49bb8de2 0x169c3e049c3826e 0x272e105818e9393 0x1282449c41f1125))) (q (q (w 0x1fba4fcc35506ae 0x325c11e49c99392 0x83c3944a1184ba 0x287e0428cd6943b) (w 0x28a639386011015 0x5de39b817710dd 0x1f32175c2eb10e5 0xe6448d490d921a)) (q (w 0x28f65a8875a9457 0x2d62528c1370299 0x297e06089f51126 0x29a62ce85a31149) (w 0x1f64537c5970fb5 0x3e40c74a8394d2 0x1d820c7c2c3167a 0xa0c4c4406b80d6))))))) (q (q (q (q (q (q (w 0x2eda545c1c70586 0x7945814a8d8056 0x1af61cc86bc952f 0x1f8c3f886010e49) (w 0xb6458546018fce 0x171c4304ac785be 0x47408f8ad78fea 0x38c41d83e714f2)) (q (w 0x21c464087390e32 0x59415a817f0302 0x205e01588168303 0x18ae12e862b11ad) (w 0x18aa56cc17110e1 0xb84534462b810a 0x2b8e100823695c3 0x31644ed82b91311))) (q (q (w 0x1fd439c8969023a 0x26264e388a692d3 0x171443088f11131 0x193448e88a70b8e) (w 0x203c41d89691312 0x1d7c4b4c73915c2 0xf62577c16502f6 0xacc21049b5936a)) (q (w 0x1641254b07941a 0x55c06382250d4e 0x21c04b424b829e 0x2f605e81110d4e) (w 0x12bc0a681fb0d51 0x2f412584890906 0x2dec520825300e2 0x11b44b485bb09e2)))) (q (q (q (w 0xdc1f38aef0c72 0x20ec570880f0c56 0xad453482e318fa 0x11b4583889f1106) (w 0x32045348bdb0c72 0x112453b8421056a 0x2f6c31c846d088e 0x29a416d82b514d2)) (q (w 0xcbc488889e817b 0xad45ed8a6911f2 0x1b41bd41119076 0x126c247873910c2) (w 0x1b452841fb8912 0xc5418487390fea 0x31f40fd81110602 0x220c16d82e30216))) (q (q (w 0x2b844078a69056a 0x3d407986a715de 0x53a036c639017a 0x123c43040bd80d2) (w 0x229c03688708223 0x1b456c8c8080db 0x1b615a8ae1101e 0x232422f8c3b114d)) (q (w 0x15645f883dd095e 0x94c12c864d0d3a 0x227c4b588af09fe 0x22043158085137e) (w 0x2f6c5348795104a 0x5b4071883b056a 0x7ee438806d0e32 0x6bc172851f1641))))) (q (q (q (q (w 0xd645068a050b1e 0x2d3c2ac83c71536 0x220c27f83a104e6 0x1b4194863914d2) (w 0x2f6c64081fb006e 0x33c08041fb856a 0x17b435885df0072 0x20422d845f0cca)) (q (w 0x243c47f88c900fa 0x194432a88af0bf6 0xf9c0b680e30c9a 0x117c332424b84c2) (w 0x29c4c6437b88b6 0x40c03e8081054e 0x1aa446a85fd11fe 0xe8607189e70962))) (q (q (w 0xdec241c78f114d 0x92c5f883a10b1f 0x2094440825f04c2 0x1b438c816d0f2a) (w 0xeb441d887107ce 0x232422689a68c57 0x290432a84f1121e 0x220c1a9862b0666)) (q (w 0x1b438c816d14d2 0x18ae41d887107ce 0xb9433181d31561 0xacc1dd845b08be) (w 0x16ec2a48b491192 0x1954278897b121e 0xca41998a410ca6 0x2fc20e9c3e702da)))) (q (q (q (w 0x1e54125837b0906 0x18ac54d81d304c2 0x1c6443886391106 0x29a42ce883b00da) (w 0x220441282b50b4e 0x300c29685e48497 0xecc4f444838f1e 0x1a8c4a8897b149e)) (q (w 0x293a1d9c3e70d3a 0x2d241d883bb13fe 0x19ac35c84fd0766 0x120c45343b387ce) (w 0x5b413083e717e2 0x220c54d81d30f2a 0x1c64438889f0c72 0x29a42ce883b00da))) (q (q (w 0x220441282b50b4e 0xe405381008907 0x57403e80810bbe 0x194445785fb11fe) (w 0xecc2f684830c9a 0x16a43ca845f0496 0x74c130816d01c6 0x18e4441862b1536)) (q (w 0x20ec036871910e2 0xad42d38a690b3a 0x40644f8881104a 0xe84354865717e1) (w 0x97c13081010962 0xf9c3158a9b03a6 0x220444181fb113e 0x29a42d38795104a)))))) (q (q (q (q (q (w 0x5b441d859d0c72 0x3204438806d0e32 0xacc1724101856a 0x2f4c0478bf883a7) (w 0x20ac4698537035e 0x29345a782d918fa 0x220c27f82df0502 0x23e15a8bdb14d2)) (q (w 0xf044d3835307e5 0x203c04783f283f7 0x23cc1c4424b8202 0x1e404280371602) (w 0x19cc33487668713 0x123c22f865f0c2a 0xf5c5a484b1092e 0x19ec34e84a907b2))) (q (q (w 0x58430588af12f6 0x30f40c043a182de 0xe841c483b382fe 0x92c1d683c910e2) (w 0xf741e081fb09e2 0x169c41288811106 0x1c64071883b0b52 0x3204047889f00da)) (q (w 0xad45ed8a6905be 0x7ee4538101101e 0x2c044798327158d 0x220c03c8085006e) (w 0x2afc542424b901e 0x2b1c1188025804a 0x203c4418b0117f2 0x21c424d86a08463)))) (q (q (q (w 0x31f2193c0710e72 0x94193838985b2 0x1b438c883b1106 0x29a416f808f113e) (w 0xe22012c8a7056a 0xb7c441802504ea 0xda012c2b514d2 0xb7c03680250462)) (q (w 0x21c2012c80f14d2 0x229c0fd80250766 0x404407808f113e 0x602012c2b51902) (w 0x704125817f1356 0x1e401b8b01049e 0x1aa446a88ff137e 0x21c40b783e70962))) (q (q (w 0x2f6c5348025089a 0x1b438c80e31076 0x404407808f113e 0x2452012c2b51902) (w 0x2d1a036c39903ea 0x23e27f85c503ba 0x238c080c8b11559 0x63c07c8ad28303)) (q (w 0x1f645b482490d4e 0x8140d741c1804a 0x9944798249163a 0x7741698b0283bb) (w 0x77601287d9038e 0x7940e18945035d 0x71c16189a3173a 0x8c64c4873883f7))))) (q (q (q (q (w 0x2544125c9b502c1 0x21441d4327915e 0xe8655688a68713 0xb540f48cbf1605) (w 0x943ec84490592 0x1a9c16783968767 0x3dc07d80f903da 0x1f644418a9b0766)) (q (w 0x15642858557004a 0xe5e1648b0283db 0x943ec81ed0a76 0x7b62ac850b0aae) (w 0x15621d9c1550305 0x3e44b844838b72 0x108c16a83b28bcb 0x1a9c02c88930702))) (q (q (w 0x1cfc11982cf0bca 0x120c01782c91606 0x142428581ed011a 0x1f642ab855909fe) (w 0x974407408d804a 0x21c401287d9004e 0xdac56e89a683db 0x71c46880f90bca)) (q (w 0xbc04381c10d4e 0x70601287d91106 0x7a458182270135 0x1f6446882c905aa) (w 0x80c1cb43b3804a 0x2e94126824f0766 0x70601287d90382 0x78404d8075072d)))) (q (q (q (w 0x22620f0cba5049e 0x9141cc85270a4a 0xb0c43084bd13d2 0x32420384d309ae) (w 0xd6c2ef844b0c76 0x5841ec805101c2 0x23544a8897b02be 0xe4c354869d0d46)) (q (w 0x2adc05180f90962 0x1d7c41d86a707ce 0x78403c80870112 0x11b454d84690e32) (w 0x7b401b81c1089a 0x2094441808d113e 0x21c401287d90f2a 0x2362d681650862))) (q (q (w 0x70604d80710305 0x78620984330d05 0x943ec82d516cd 0xeec2a441498292) (w 0xfa434e86cb095e 0x8405480ee848b 0xece0b0823f02be 0x91445788c70712)) (q (w 0x1a2c34785f30696 0x209444080ff08c6 0x9c40781710292 0x21c43af80250fb2) (w 0xe243af42458b5a 0x203c32688d68697 0x21c401287d9004e 0x2fcc1f48ba28777)))))))) (q (q (q (q (q (q (q (w 0xccc35989370ca6 0x37c070804f0ba6 0x58411f815f047a 0xeec45788c70696) (w 0x22042d682450e32 0x203c0b88795104a 0x1d7c01287d9004e 0xf9c41d424590e2)) (q (w 0x91445286210697 0x1f64013880f02e2 0x916438875f004a 0xecc19383af18e5) (w 0xd6c41d808507b6 0x112445788c712a2 0x1c6419980f70c9a 0x209444088a508c2))) (q (q (w 0x5c40a4884f089a 0x943ec8027101e 0xc9a1d9c8710ebe 0x193441d808507be) (w 0x9c40781710666 0xeee43880250fb2 0x1ba209c08507b1 0x104c41d406f8a76)) (q (w 0x213c224835b12a2 0x108e0a4844d0ebe 0x2141ed85130479 0x229c154853107da) (w 0x129c1648b03042e 0x231c4a884230dde 0x1a04199864d0c9e 0xeec33186150d8e)))) (q (q (q (w 0x203c0b8844906b6 0x16b4438875f004e 0x9141d9844d05a6 0x943ec8149109e) (w 0x25aa10bc881104a 0x9c40781710712 0x37443880250fb2 0x12ba013c75f042e)) (q (w 0x2b8a10bc3df091a 0x1f62122c31f00e2 0xb3c40780250312 0xece01287d9101e) (w 0x229a1ddc0f90d4d 0xfca1f6c2f10612 0x3ec1dd4423877e 0x10ce1328b028777))) (q (q (w 0x943ec82c903b9 0xb0c1dd81dd9092 0x2eca231c0250fb2 0xb4c1648b030406) (w 0x932241c0250fb2 0x120a25ec33304a6 0x37c2ef4483810e 0x300c02885de8a27)) (q (w 0xaa2292c4af07ae 0xf9c1ef889f144e 0x117c29283dd094e 0x16b43ca88251102) (w 0x1f6416a871902f2 0x229c1d98871004a 0x218426989bc894f 0xf8c600848f0c32))))) (q (q (q (q (w 0x38425388c9095a 0x1d7c218815f02c2 0x220413281dd1076 0xb2458185ad104a) (w 0xecc438817905a6 0x19344a888af00f2 0x1954487864f0dde 0x229c04486a70146)) (q (w 0x943ec82d50e32 0xa545d441dd8906 0x129c04486a6894f 0x1ce43fa83010402) (w 0x7744e38aad065e 0x5e416982c91606 0x943ec82d50e32 0x120c45383b310e2))) (q (q (w 0xb244bc8b0283bb 0x943ec81dd05a6 0xb2414f8462894f 0x943ec86a7038a) (w 0x2d2214fc483094e 0x1f6441d89bd0222 0x21240058871004a 0x21c416a871902f2)) (q (w 0x259414f88a70766 0x243c0ee80250fb2 0x2a9444f84bd0caa 0x5e416982c91606) (w 0x943ec82d50e32 0x4460ee83b310e2 0x1d7c09589bd10c1 0xa0c23181c71092)))) (q (q (q (w 0x193431e82f105ea 0x8043fa8309155a 0xa7c005811103de 0xb2458188a70906) (w 0xb5438c817905a6 0xecc43880250fb2 0x1d7c19b896a8223 0x943ec80dd01ee)) (q (w 0x7761d9832910e2 0xb0c0f282ad0865 0x92403c825303ba 0x56c0e38c5f12ca) (w 0xa7e01287d90222 0x1fd2111c223152d 0x7bc1d9820107da 0x71c1618283053e))) (q (q (w 0x943ec811102b6 0xf9c2aa889e87db 0x147c258883b07ba 0x7ac38c81af08c2) (w 0xfb458182d10386 0x193432a863d121e 0xab411188a510e2 0x4440ad81c70586)) (q (w 0x88e14f80250fb2 0x7ec1d0c3a10fe9 0x88c194888305a2 0x943ec811102b6) (w 0x8041d041fb8766 0xecc11181fb1606 0x71c16182ad053e 0x943ec811102b6)))))) (q (q (q (q (q (w 0x88e0b8875e83f7 0x7ee1d9887103f6 0x7940d7827312c1 0x7ec1dd820f16d2) (w 0x56c62f81c7053e 0x44601287d90222 0x1d7c08883890f75 0xecc111887083f7)) (q (w 0x20ec5f384b0853f 0x1eec438855907ba 0x1d7c14f80dd0222 0x9e413f83968713) (w 0x943ec84ff0712 0x213c0a48c5f1092 0x524104883a8713 0x1eec06e829f0ebe))) (q (q (w 0xe2444f88710222 0x116c0134389909e 0x4443dd887108be 0x40c1538a92872f) (w 0x12b424b88a68743 0x7ec0b088af0d3a 0xa7c438875f01ba 0x7741d0832e8777)) (q (w 0x1eec1d987951102 0xe2407b87190222 0x18242fd80250fb2 0x7ec0b088af0c9a) (w 0x7763af829f01ba 0x77433183e31075 0x12c425683b50776 0x1a7443888251102)))) (q (q (q (w 0x3740fd8161115e 0x20ea0eec75f053e 0x20ea1d0c87107be 0xe8425783b107ae) (w 0x1a74305867b10e2 0x3740fd8161115e 0xcbc2c7875f053e 0x19340ee839704b2)) (q (w 0x1c640fd8161115e 0x2094440838901ee 0x21c401287d90f2a 0x37408887bb0766) (w 0xeca0eec75f053e 0x12c435486570666 0xdcc01c41fb90e2 0x3bc19782a7020e))) (q (q (w 0x1c2f58a570bee 0x2f1c01180510ba6 0x104c1eb815f0152 0x96441d8085137e) (w 0x23542fe895103f6 0x12c4354869d0cae 0x943ca88251102 0x4443dd83b310e2)) (q (w 0xecc18888a6800f 0x12b44a983da8073 0x184c0de8c0309ba 0x13c08d80510482) (w 0x18cc04281230bba 0x178446a89bf0152 0x45448d41078c3a 0x21845fb83990916))))) (q (q (q (q (w 0x1fd411885c702f6 0x1c6412082ef03fe 0x3ac0708021109e 0x189420881070002) (w 0xe45498a570cc6 0x2094440832f0602 0x2140ee80250f2a 0x21c400383df07c6)) (q (w 0x4641d9825504b2 0x1eec46a89bf0c66 0x229a01cc83b0222 0xe435484ad0f7a) (w 0xecc3ca88251102 0x20ec1f181110f76 0x13ea01cc871000e 0x30042f086b70b0e))) (q (q (w 0x229426988a71806 0x1e54412888102b6 0x95412c854310e2 0x3ae1d981110f76) (w 0x54a083c2530aad 0x2c0c04682350466 0x94c4e888490a16 0x1ce415081070ab2)) (q (w 0x22046018af30bc2 0x95412c8795104a 0x12241d981110f76 0x229c1298871095a) (w 0x1b9448784ad01d6 0x46401c86510caa 0x1c41d83e307ba 0x1e3c197403990e2)))) (q (q (q (w 0x12b44538c03011b 0x57c457864d0d3a 0x209444082590072 0x1eec04283b30f2a) (w 0x1c41d83e30222 0x13c2ef403990e2 0x8fc11e80a90042 0x22bc46389bf02be)) (q (w 0x290c56b404f810a 0x229c1d98871091e 0x13c60188a681d7 0x209444080eb0c9a) (w 0xf8c08887bb0f2a 0xe443880071076 0xecc438803908f2 0x70404f40078ebe))) (q (q (w 0xbc555836a8073 0xb5458181e90072 0x77419484490592 0x943ec815b05a6) (w 0x52442783b304a6 0x1c6201cc007089a 0x56c01c839705aa 0xe600380250fb2)) (q (w 0x229422e8459004d 0x1eec4388447160e 0x213c22681dd0222 0x123c51540278292) (w 0xd6444c83ff10c2 0x21c4441853b0a6e 0x2c0a075c1dd088e 0x41e01287d9058e))))))) (q (q (q (q (q (q (w 0x20ec04280eb0aad 0x11241b187bb0ebe 0x774088802704a6 0x5244278039089a) (w 0xb4408340eb800e 0x274445284610e32 0x1c013825310e2 0x9601287d90072)) (q (w 0x9601280eb114d 0x11341d9832711dd 0x1eec0428149109e 0x12ba013c75f0222) (w 0xffc34e8861091e 0x7744388447064e 0x229c08887bb010a 0x20ec01283dd16aa))) (q (q (w 0x1c2268149109e 0x2742003c8830ebe 0x2d3a012ca1b045e 0x188430f40398a6e) (w 0x227c0f681fa81d7 0xd2c08887bb000e 0x41e003889f10e2 0x7b443883e7004d)) (q (w 0x4443dd8007113e 0x572003c83b020e 0x9e06f8103014e 0x21c41d98223000d) (w 0x45c45680a0800f 0x41e0498156814f 0x4460a781130141 0xe34020411b80e6)))) (q (q (q (w 0x7061f389548293 0x1dca0eec48f08f5 0x19dc1ec41e9810e 0x7ee4c288f083db) (w 0x13ba111c67707ad 0xe6c37d4231838e 0xbbe3498480853f 0xc9e008800d1719)) (q (w 0xb8e17182db1795 0x86e10f821b05e9 0x223c3eb85b91209 0x28341c085ba843f) (w 0xd2e5ac840a8653 0x238a1b9c77507ad 0x5621c4c12b05de 0x974520415982da))) (q (q (w 0x282c1be84e6871b 0xe6e0b689c0872f 0xb7438581751085 0x5ac42143a18e56) (w 0x19e033874f0e56 0xb5c3858aed1085 0xce418d83a08767 0x1edc1d9877d04f6)) (q (w 0x19e5ff816500ce 0x53a1d0c5030ab1 0x11c430043b381a2 0x212c2d487d4876b) (w 0xfb60428c4e8777 0x1f2431c85c10161 0x74e0e985ba8163 0xa72205c48f1691))))) (q (q (q (q (w 0x2374400429d8192 0x113c22886648823 0xf941f086648867 0x874153898c889f) (w 0x9c08181d90032 0x660b081050666 0xdfa013c1690dc5 0x1aaa081c1c70b82)) (q (w 0x25da082c133026e 0xabc1248b210456 0x40c1058bb482d3 0x40c14b80cc83b3) (w 0x118e2f78964854f 0x80414b81af06fe 0xa3c15382d312ee 0x40c0ec82950d56))) (q (q (w 0x40c14a86ab119a 0x40e08182c303b2 0x33200cc019065d 0xb4c4bb40cd8b82) (w 0xcba066c0cd0592 0x1645cc41d99166 0x5a454682ff020a 0xb0443f85c70546)) (q (w 0x8040d48103057e 0x5c443740cd819a 0x3e407d86aa8207 0x10440dc8800820b) (w 0x4ac3f941698fce 0x328c40141b990be 0xd244918982851f 0x145441042958512)))) (q (q (q (w 0x1ac2151c33d0682 0x178c50042a78606 0x88e111854886ff 0x2d321bfc37f17dd) (w 0x32e45bb441182f6 0x11e6099814c88e3 0x20fa083c095020d 0x1b82241c87515f6)) (q (w 0xb1442f44a784ce 0x21ac0b78712858b 0x5b414744bd8eb2 0xcdc147c70f0ea6) (w 0x140e12e899289f7 0x151a28fc5a1000d 0x14963ae87630dce 0x21ba298c5a10ffd))) (q (q (w 0x2bf441c45558ab6 0x161e5ae87528ab7 0x163e4df895b17d5 0x108a2f5c75710d1) (w 0x59404b4387870e 0x10d621a83d88847 0x21b42f6c39906e5 0x20bc086872e8be7)) (q (w 0x1fa442a886d10ea 0x214162410d92fa 0x20e445187370eba 0x170421d87de858b) (w 0x1d2428f8803091e 0x4ac0ea815e8bef 0x17ee132803683ab 0x1dec3cb846f05c9)))))) (q (q (q (q (q (w 0x147a172c1a50352 0x2a8c36a46018b82 0x145a309c25d0a8e 0x1be40b080190096) (w 0x1a7432b88d50bfa 0x123c22a84ad0d52 0x1c143f587e10eda 0xb545ef85290fd2)) (q (w 0x12e43f885a90f82 0x166c3fb84b50a3e 0x18042d287ef0e8e 0x62025c4310bee) (w 0x4a432b88d50bfa 0x11542578a790d52 0x941ee87e9091e 0x1fac3f0876d0862))) (q (q (w 0x12c3f940198e0a 0x17dc16a8bdf0032 0x166c3fb8bc50e8e 0x16a43e085a50fde) (w 0x2c2200cc4310c02 0x13fc1cb82c9004a 0x102c3f4404b93d6 0x9743f18aa30d52)) (q (w 0x12c3f98905006e 0x1fdc21885a50fde 0x11562d487c10b36 0x2c7400485ef164d) (w 0x16f43f845fd838e 0x17f401b86130a52 0x115427885071612 0x6402587f30592)))) (q (q (q (w 0x18043e087ef0fee 0x169428f85a90862 0x21aa00cc5f70b36 0x22542d28759188e) (w 0x6ca025c5a51992 0xbcc22ac29b0aca 0x181c31f89570dde 0x147e24788e30256)) (q (w 0x21422b2c50b0ab1 0x20aa2fbc3591536 0x97464945fd899e 0x184e00589bc8c03) (w 0x1dba0edc49503b5 0x5b457a4619869a 0x187e4c089d482db 0x46a061c0c313dd))) (q (q (w 0x16b427a411b82f6 0xd461a8861889eb 0xa24ec48f0939 0xb5c00640038256) (w 0xb9458b461985ba 0x2e3a172cb4f13a2 0x35c63d462184a6 0x5ec04b815704d6)) (q (w 0x15c62b884448c4b 0x2a3a072c0e50e19 0xb3c0c4462b8a52 0xb3e5ad87588313) (w 0x28a2025c04b1889 0x200440187fd0cda 0x32cc229870e8c73 0x19463a0847c88a7))))) (q (q (q (q (w 0x197e0b2815102cd 0x198e38680e30f95 0x55a335c48f1929 0x14e0a2814100a6) (w 0x227443281e30ff1 0x1c0a0a0c83f0ec6 0x2b0a336c71b0b3a 0xda0f3caaf03ce)) (q (w 0x237c23e467392f2 0x20b409587e28cef 0x4ac5ca46818e9a 0x1a3e57c81548d17) (w 0xa3a19bc2df066d 0x57a147c33705be 0x197a19bcbd10882 0x51232fc16500a6))) (q (q (w 0xe641c4469380b2 0x1d8c43287f9113a 0x115c4324389907e 0x20fc451848308af) (w 0x5940a986348907 0xbae17588108d43 0x1d4c42a85f3105d 0x2ccc2478a1e8be7)) (q (w 0x1a9e62a8c951256 0x1ace3038997172d 0x145628a87a907ad 0x2004363c10102c1) (w 0x562372c7e70cc6 0x1f8c3fe87090612 0x51a340c7c70d02 0x1b5c361470b81c6)))) (q (q (q (w 0x1c662ce871a8daf 0x3840af8c1b1545 0x1cae46a822d010a 0x283c3ae856b0ec1) (w 0x1bf45df8309093a 0x1d8c2c387470e92 0x13ec3a687510ea6 0x1aa4188872a893b)) (q (w 0x32e4247897514a6 0x1db43f087eb0e0a 0x1cae2d687e70fc6 0x1c7239cc8c50f11) (w 0x20e20b6c7dd02da 0x2db23a0c75d010a 0xc543fc474f8312 0x5423abc9670e4a))) (q (q (w 0x314c416405380a6 0x129e13684a682a3 0x1d7e0bd807302a5 0x152c2a383e7199d) (w 0x26c0bd89ce8ecf 0x22b43d9476f813a 0x6240584775884a 0xf9c3fe437586ea)) (q (w 0xf9c3f9477d901a 0x159613685648f2b 0x12b425883e31805 0x1ece65987528f53) (w 0x174223cc0d108f1 0x1dd455445e98bd2 0xac408b477589fe 0x11065e784408f6f))))))))) (q (q (q (q (q (q (q (q (w 0x1f2a3ddc05d07a1 0x2b2c3e547bd9882 0x1f6654f85488f93 0x25d23fac25d0a91) (w 0x2e24277480f889a 0x20ae1838c58904b 0x2cea41dc5bf0181 0x1574555484f8016)) (q (w 0x2d3c1e389d090a3 0xa6405f893290c3 0x1004233844690e3 0x204c042816c9103) (w 0x32220b6c763107e 0x22dc17a427d84fa 0x224e1638b129107 0x302a44cc1e517c9))) (q (q (w 0x7c02483f907f6 0x2ce41ea8b5308f6 0x7e1cc8951123a 0x2e72024c12b0901) (w 0xfe626682c303d6 0x22ea081c1030eb9 0x2dca44fcaad1162 0x12c1ba48a58016)) (q (w 0x8dc1e581528097 0x99c124423780ee 0x30e2453c1c50402 0x7ac5c548b18312) (w 0x15c453241eb89d2 0x13e43c6835906fa 0x2a6c3cb8a0d06b2 0x13e627f8b8310c2)))) (q (q (q (w 0x15c60e7888b15bd 0x15c4133856d1469 0x7f426881e50b7a 0x2c14405456d941a) (w 0x1a0404283ed0dca 0x13ec0b685bf093a 0xbb42d18007056a 0xb6413e416d806e)) (q (w 0x11b412984b902da 0x168c00384f90ada 0x5b615a85a90162 0x13fc0b681cd09d1) (w 0x2c42d1800709f2 0x13e413982b50b52 0x1c15a85a90162 0xa044a4416d8b46))) (q (q (w 0x9f62de8994839b 0x325413e823b0399 0xbb42d18007056a 0xdc129859d02da) (w 0x27744a541cd84e6 0x167444d8399192a 0x93211dc2b518aa 0x22ec03c82b91812)) (q (w 0x1a6446a85e711c6 0x168c00385bd0476 0xad462a812b039a 0x8ee2ce816d0ec2) (w 0x40445d82b90945 0xb7447a427d8612 0x26b419c871b0e76 0x252c175816f02d6))))) (q (q (q (q (w 0x16743b082b502ca 0x8ee0b681cd0476 0xa060b286a71295 0xa044d686031725) (w 0x4bc4ca81db0e76 0x168c00385bd1136 0x315409581cd05da 0x167441e8761006e)) (q (w 0x4be0b682b5192a 0x252c175810111c9 0x16744088761056a 0xdc0428c95025e) (w 0xad462a883d0476 0x16fc2ce816d0ec2 0x1a097c5a3000e 0x8ee2d181cd8b7e))) (q (q (w 0xca42ac858d1131 0x142c38042818702 0x116c22f84c88653 0xd7432a890f095a) (w 0x32ac1658a59075a 0x142416d830906b2 0x163416c85bb1012 0x123c1948be50542)) (q (w 0xa0420284011662 0x21ac40f88790b3a 0x1c44a85a90162 0x169c15a88eb0b46) (w 0x169c25e4281825e 0x247450a87588597 0x123c1cc84ad0d3a 0x16f42df8b2d1662)))) (q (q (q (w 0x2254226886b106a 0x169c15a85a3000e 0x2c423682cb025e 0x4bc15a88eb0b52) (w 0xb8445a42818502 0x23ac43582db897a 0xe062d3812f056a 0xeb615a82e111d5)) (q (w 0x11408082b90369 0x1e2c43b881f0e66 0xcc20dac5a70eb2 0x57c03c827900e2) (w 0x20240da87590202 0xa0444a8381075a 0x6d609785a710d6 0x6d409585bf1661))) (q (q (w 0x1c15a85a70eb2 0x2cb20dac12f0b46 0x1d640718bd70b7a 0x32ac11d8b31091e) (w 0x21ac44a8381036a 0x20d415a85a3000e 0x27d20dac5a7025e 0xa061a784650802)) (q (w 0x23ac43c81b516aa 0x16a405885a7025e 0x4be2d18007056a 0x247434e82db1691) (w 0x21ac24787590536 0x20d4598812f15d2 0x23ac2d3823b112a 0xb6c0a341b5856a)))))) (q (q (q (q (q (w 0xfd422380dd0eb2 0x8ec44a8b31036a 0xf9c47585a90162 0xad40978ae910d6) (w 0x1d620dac5a7106a 0x2cc42368cab0e16 0x4bc57483e70476 0x23ac0da886b106a)) (q (w 0x169c15a85a90162 0x23ac23682ca85b7 0xb2e15a85a90162 0x6d416582db02e5) (w 0x66c3b941b5856a 0x1aac338864b002a 0xac40aa42cb924a 0xc84191801285b7))) (q (q (w 0x2a4417d82c28663 0x209458e800b0066 0x20c0e9434f9712 0x2ca413286e08107) (w 0x74e1568887048e 0x25c312816500d5 0x22041ac803b1372 0x89411389a306a2)) (q (w 0xa0c0e986cd042a 0x71407d8b3d052e 0x74e0c488870012 0x2042141c68b10c5) (w 0xa0a14bc18918b2 0x2b5434b83f5080a 0x21401b81d31282 0x6243b08811107a)))) (q (q (q (w 0x57406e80791136 0x56c3b0829702be 0x4ac2df886283a7 0xa0c62581d28507) (w 0x74e0c488110ec2 0x18bc17b89a10481 0x57c303860b0c7e 0x4460bd81108507)) (q (w 0xdea14bc2ad1265 0x13fc60943818a26 0xfb60e38a3e875b 0xda6479836912c5) (w 0x12760c481e912c9 0x99458982c90f55 0x2c8424e80f90ffe 0x24cc0c481c70492))) (q (q (w 0x63c2de834e893b 0x83e24e820f038e 0xcc59e8b1f1299 0x71c0c48933041e) (w 0x12761328b12841f 0x83c40382ad0dc1 0x128e0f282650312 0x81437082d3128d)) (q (w 0x16f42518249055a 0x1e940e38807041e 0xaf458d420f8312 0x71c3fe8b1d07b6) (w 0x8c41ad820f1016 0x204a251c1890f4a 0x254440186cb0952 0x16e448387fd0946))))) (q (q (q (q (w 0x8540d089470b2e 0xad403c805b0bde 0x13c4003880b09a6 0x1e9410781af120a) (w 0x9cc5c544a38312 0x128c1278c7b0592 0x6bc0e388070386 0xbec0c487a5041e)) (q (w 0x63c1648c768947 0x12f60c4820b162a 0x8540d080f11345 0x7ac60781a18312) (w 0x24cc01981c3097a 0x83c0d782310946 0x12f60c487a5038e 0x31ec5b4818f1639))) (q (q (w 0xcc0e388070592 0x128c0e182311266 0x6243d2820f035e 0x3e458e44a3897a) (w 0x6bc23181e9038e 0x1e942518965041e 0xab424e41e98312 0x9240f381e91266)) (q (w 0x1e940e381af0946 0x224a0f4c189041e 0x2e5a231c18903ca 0x20043fe865f0dae) (w 0x25940f785bf1076 0x17043a480870fbe 0x83c40580f90e52 0x118c49980dd055e)))) (q (q (q (w 0x71c0f584b50562 0x2c4c0f482910592 0x1e94139826504d6 0xb244088c750312) (w 0x1e94132826b1626 0x17040d042918312 0x5940a6816688c7 0x145c36188d502c2)) (q (w 0x2d3c40688130a52 0x2f142fe8225044e 0x7bc40584630592 0x83c438874900f2) (w 0x24cc05b80f101ba 0xa640c78b1d096a 0x9245b481e90ee6 0xa4447981c7049e))) (q (q (w 0x1eaa113c1890f4a 0x63c3ff822705a6 0x2da447987730532 0x71c0f482910492) (w 0xc920f4c1890f4a 0xba458c422791a6 0x24da148c18904e2 0x12aa174c48b091a)) (q (w 0x3294387446393c2 0x1c1c0c4866c893b 0x127438382d9093a 0xb7c32d83388947) (w 0x1c0c251871902ca 0x127438386fd0312 0xb7c38c44a38e1e 0x128c19183210dfe))))))) (q (q (q (q (q (q (w 0x127438381890e06 0x1a190c70f1966 0x6245ba449d8b82 0x12ae42780068947) (w 0x7f601281fd0ae1 0x12f6095830905e5 0x147a284c2671735 0x5ac315450b8612)) (q (w 0x15662de80068a27 0x1a202c405000d 0x12e4003456d8af6 0x6be2ae81ae8973) (w 0x1a2bcc579000d 0x157420745758aea 0x10062008006881f 0x1a204c409000d))) (q (q (w 0x15bc00345778aee 0x15ee2ae85c88adf 0x1a2c5c58b000d 0x15744a342998532) (w 0x16f62ae89b28b1b 0x1a2dfc55d14c5 0x15741e045c18f2e 0x172636e80068783)) (q (w 0x1a2f7c55d14fd 0x157454846038f7e 0x192e2ae8c5e8c4b 0x212232dc55d18f9) (w 0x15740ad465f8aba 0xe9e2ae83a682b7 0x205a336c55d18a1 0x157427b46718aba)))) (q (q (q (w 0xc162ae830489ef 0x1a340c55d1505 0x249c00340c18182 0x1b362ae8b068d4f) (w 0x10821a5c55d0695 0xb9400344218aba 0x1b5e2ae87a285cb 0x1a36ec55d0ee9)) (q (w 0x157445241d383a6 0x1b4e36980068dcb 0x1a37fc881000d 0x157414e470190e2) (w 0x13e627c8006853b 0xd3a140c281000d 0x7f4003434f8aba 0x7f646d87f2800f))) (q (q (w 0x21d44dd83090fb1 0xdc459b455d90de 0x1a742528951003e 0x1f543ee84af0a52) (w 0x1f343e387cb0fae 0x167c2d187c50ed2 0x12541878c18803f 0x99400841218242)) (q (w 0x17c465470b84d6 0xd3e0e3834e8e33 0x9c45b481d11631 0xbc20e8c0090312) (w 0x15a62b4855f0dbe 0x1bb417885630b99 0x145c36186f90bce 0x1fbc44a83090ad2))))) (q (q (q (q (w 0x320c0c488090b8e 0x15842e542f18b3e 0x2254435848f08f6 0x1b0437c86970dda) (w 0xbc442d83990a32 0x149c0f783a70b3e 0x2582178c5211932 0x93c2fe854f0592)) (q (w 0x6bc0e389050386 0x1484114821100b6 0x71c0c7834e8a2f 0x35606a8154869f) (w 0x153e56f82430759 0x14fc28b85698d02 0x8a410882f1035e 0x28d434045178a42))) (q (q (w 0x82c17881af0d83 0x8a429085170a7e 0x27ac16385fc8dbf 0x14fc17881af0dbe) (w 0x262394c2290a42 0x27ac02081890306 0x16c02a8729035e 0x261c1a686df078e)) (q (w 0xbc400482290a7e 0x27ac2fe82db0a42 0xbe42a0853f0dbe 0x8a402f80550a2e) (w 0x60e1788521035e 0x84c17d834f0ad1 0x85429f82f1035e 0x60e11485210306)))) (q (q (q (w 0x7a4361863513ed 0x327c29785190312 0x1fc43f187250732 0x94c4be86d88427) (w 0x149c0e381e916fa 0x9cc28642f18472 0x1c64109853f05e2 0x17f415785410562)) (q (w 0x854108823903be 0x60c24e81cd0452 0xbee29381ef0a42 0x202c3fe81db0e4d) (w 0x143624a8c38869f 0x1bdc32b8635065d 0xd3c3ab850d0ba2 0xac438c821305f6))) (q (q (w 0x77c2fe82af0a82 0x8a410a82110472 0x7bc2908183093a 0x317423d42fb8a4e) (w 0x2a842e8434f8f72 0xfd41a7891d0dda 0x14345b484e10ada 0x74413882d70522)) (q (w 0x149c10982fb0312 0x165411c853f03de 0x1c64156898706a6 0xabc10a85410562) (w 0x8a410881df0bfa 0x7460c1849d0a42 0x195c31a86e31025 0x146464a86c30312)))))) (q (q (q (q (q (w 0x227441f84570e7a 0x7bc29381d10ff2 0x15041588719039a 0x77c2fe82af042a) (w 0x127429082290422 0xbc434641d18306 0x1c640e887e710ca 0xabc10a85410562)) (q (w 0x8a410881df0bfa 0x60c0e6849d0a42 0x60c0e681d118aa 0xa461fa868a8427) (w 0x73410981d110c5 0xabc16d41d18306 0x1f543e381db0e46 0x15040f7812f0fba))) (q (q (w 0xb2410a805500be 0x127410885650bfa 0x14fc0e88987078e 0x15629081830452) (w 0x1544e482730759 0x8442b285fd0592 0x7444c383c7093a 0x14840c182290a7e)) (q (w 0x1f9c09787ca80ab 0x15942fe82c900aa 0x261c29f83c703a2 0x60c24e81cd0422) (w 0x54a02ac2290a42 0x106a05cc0b9028a 0xf9c4f1418387d6 0x1f5c29187c683a3)))) (q (q (q (w 0x2040b141db8faa 0x84e2e387ca8423 0x1a742b0891d148a 0xc5424d8af31412) (w 0x114c391844d0fba 0x1a043e6874508da 0x171c03c87c88453 0x2a541008263049a)) (q (w 0x1aa416f88d505b2 0x8a43e187dd15e6 0x11b42298723089a 0x8a634087cd0e8a) (w 0xdc3a2899f1595 0x2bcc35488d50426 0x1c0c3e681750fba 0x8a4391844d08da))) (q (q (w 0x5ac3a242298d02 0xbc61a686da85b7 0x179c2b189830e89 0x2bcc24d86a91412) (w 0x11340ba87dd061e 0x1f3411487c10e46 0x1c0c2368a6e82eb 0x1684058417582ea)) (q (w 0x1a020bac1750453 0x44c04c42fb88da 0xbee17d8228862b 0x4dc0ae89fd0ed5) (w 0x1b5c03981530232 0x235464181751576 0x1a0454d89750d52 0x11342e387cb0fba))))) (q (q (q (q (w 0x291a1a7c7d10f9a 0x2a6c0ba834f00e6 0x5bc34084650fa2 0x1f3438185a10162) (w 0x23e432387d6869f 0xc0418d85d10f86 0x1bbc3408c83091e 0x7a18dc9750d3e)) (q (w 0x1f5c3e383e70b8a 0x11a418d834f0dba 0x1f742478c830d02 0x1c0c0b785a10162) (w 0x1f442e387cb05f6 0x1d143e68175089a 0x1c8c16d87cc803f 0xbee48687c285b7))) (q (q (w 0x16405f802b0ed5 0x2af405381568637 0x1f4416b82dd16ea 0x45408782db02ca) (w 0xb6c17d8ac900e2 0x1c456482fa821f 0x8ac192411585b6 0x25c18d814c869f)) (q (w 0xb5c16e8b75157a 0xbec08582db02ca 0xbc474431b822a 0x1f0c5ba809705c2) (w 0xc6c08a87b7121a 0x2c21d6c10f02ca 0x8dc1ac88fb0b36 0xeb43b5805b00b2)))) (q (q (q (w 0x1f6c55e80a1012e 0xb8416e8ac916ea 0x364068890d0f86 0x45418d81170f6e) (w 0xb6c0b287d1021e 0x43e55e82fa80b7 0xb6a08ac2af05cd 0x16e02d803d021e)) (q (w 0x2c3a087c5970181 0x1f0c02d8ac904ea 0xe64111405b921a 0x2ae438142238a52) (w 0x1a04060405b80b6 0x28dc327423791d2 0xb9e0978c9e85b7 0xbee13c80710141))) (q (q (w 0xb5e16b82dd0021 0xc6e0d786c10fad 0x16843408a9b0161 0x274c18d43ad8fa2) (w 0x320c34083ad0fae 0x6c44cf823e8637 0x94c30884f109da 0x1aa431983e70f42)) (q (w 0xe2a1e3c05b16ee 0x2af45d3441b8a86 0x8fc12e87c305be 0xf1c4cf84ed0362) (w 0x2ddc35486330f42 0x267c1ec43c780b6 0x5d420d83c706b6 0xf9c3408c830f42)))))))) (q (q (q (q (q (q (w 0x1f345bb869d12a2 0x1f1c226805b0636 0x13c425488d88637 0x106e1398860878f) (w 0x139c1ad81db0425 0x6bc294874309e2 0x2ddc34e89510faa 0x171402d87c70fae)) (q (w 0xbc43ee8c830836 0xc6c1d687cd089a 0x1f5a0edc17502f6 0x84e3e383e70836) (w 0x1daa00fc1db003d 0x307a0edc1350272 0xc6c0ba82df157a 0x5d455687c282eb))) (q (q (w 0x12c435486570fba 0x16c1d6831b0426 0x1f0464187cd089a 0x2d0a00fc681003e) (w 0xacc2b841758996 0x84e1368267141a 0x2462110c22110e5 0x5d416982c9178a)) (q (w 0x28ec517885082eb 0x1d5c4cc88128637 0x138632b8aac8837 0x69c0d5859f17c9) (w 0x9cc5c1450d835a 0x1f44482850c8a2f 0x143626684cb0b46 0x329412983f712e9)))) (q (q (q (w 0x16f416a8b4f089a 0x167c3e8888710f2 0x13341ab85a30b2e 0x1e7c4348b13099e) (w 0x21640d681ab034e 0x1c421fbc49d0b8e 0x195416a890f0872 0x113419685a3075a)) (q (w 0xd5c1aa8bfd0b7a 0x2c4c1848869099a 0x6b40d581a70f3e 0x2fec4b9873086ab) (w 0x123c5b8839903ea 0x156442c89f910f6 0xc244348355039a 0x6ac0d3879f1626))) (q (q (w 0x2540498833035a 0x15445c183dd04a6 0x1fb419284cf099a 0xdc0d681ab07ee) (w 0x3ec37240938a2e 0x19540bc84c2812b 0x113419687111066 0x1f4444385bd05aa)) (q (w 0x9742ac85a30b2e 0x21a42668357006e 0x1e7c184809310fe 0x6ac0d681a71626) (w 0x14342ac43558fda 0x138437b435586aa 0x17ac1d6c66f06af 0x21a40e68859091e))))) (q (q (q (q (w 0x1e7c184809310fe 0x6ac0d681a71626 0x14341aa887b0fda 0xdc2f5819a87ef) (w 0x1e7c1aa887b07ee 0x2c4c40e84c10fda 0x21a40d581ad034e 0x140a1aac09310fe)) (q (w 0x1e7c1fbc8d70bc6 0x6ac0d681a71626 0x21ec2f5809310fe 0x21a441983e70b8a) (w 0xdc049887f06aa 0x24c286849c8127 0xf9c231409386aa 0xe6443f844d06b6))) (q (q (w 0x13442738833091e 0x1fb442c887b02da 0x7342ac888710f2 0x168c2ce85a7093a) (w 0x6243e884cd0996 0x6ac0d3879f0126 0x1e12049c869035a 0x2acc257416d9186)) (q (w 0x22ec09582ee834f 0x15c030814e8357 0x2f60bd80bc80c3 0x5ee20d87570fbd) (w 0x1fe20d6c8bd1021 0x18d20d5c8650356 0x2722030c16500c2 0x80c16b42ef836a)))) (q (q (q (w 0x51c3ee43558126 0x16c3e687cb0f82 0x103c060441b8e8a 0x5f44d882d68873) (w 0x24c0c4800901fa 0x62400480fd0216 0x24c19182d688c7 0xb8411b805285af)) (q (w 0x4dc09c817d0216 0x2407e846305ae 0x127c21c410b8312 0x24c1ac417d86a6) (w 0xb5e04988c4846f 0x42009c0930025 0x24c00640118126 0xd660498a9a801b))) (q (q (w 0x2a1a231c0931159 0x24c301449f8126 0x130e04986e08983 0x2e72265c0931615) (w 0x24c4ce44cd8126 0x13460498bca899f 0xb8a281c0930cb5 0x24c5aa42e38126)) (q (w 0x29e04980a68a1b 0x2b1a193c093064d 0x24c63d45178126 0x73e04981ce8a33) (w 0x17da290c0930c31 0x24c25345238126 0x150604986dc894f 0xcc22a8c0930ae1)))))) (q (q (q (q (w 0x24c00343318126 0x15a6049870a800f 0x84a2b6c0930e71 0x77c26540938126) (w 0x4840e6885483bf 0x181c31f89570dde 0xc643f482950692 0x98c49783390e5e)) (q (w 0xb8416f870f17ba 0x21d40c487cd05b2 0x486379886d0ea6 0x16a42d184f90161) (w 0x9c40c487cd15ce 0x168c24e42138de6 0xa560c487cd04c7 0x21545ea87931121))) (q (q (w 0x21b443a81cd0de2 0x1f3414a87e90b46 0x48610981210312 0x20a2109c2650489) (w 0xcf43168997139a 0x165c24e42458682 0x151c15d84d9000a 0x1be446a86cb02c2)) (q (w 0x20a429489cd0d86 0x914476823f0fc2 0xd0c1a28341067a 0x26b40ef4245868e) (w 0x4bc3f041df925e 0xcf4024426384c6 0x5c43a54049867e 0xcfc19e81dc84cb)))) (q (q (w 0xa56455881a83bb 0xa5218cc1cd1031 0x22ac40a42958cf6 0x20a40ee86950cf6) (w 0x98c411833d0676 0x98e40d85a30632 0x69e19f833d034d 0x73440c848f1051)) (q (w 0xc6413281a68633 0x98c3e281890ff6 0xf7440d81cd1032 0x1afc247881a834f) (w 0x20a419f8341067a 0x156441081cd1032 0x4cb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4036862325767564787853464871448049601174822926),(2,297137347494770285183347638311),(3,75264524642104469267742834),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,1053922586415644778),(12,7084112724291507142688),(14,299613830707999702000601530415),(15,119309226369078),(18,1121528813870252205),(19,1441187618846138397),(23,118761685377159),(27,1425454),(28,9187564045425672847533),(34,2535548817783202240660741470543901),(35,1053944575707963435),(36,1558295503346032671),(37,1035947775425462304),(38,827043686533867342118183862342),(39,8377647825138995449960361045000223),(41,544759510679549847462585991314),(42,1941675),(45,12214255649),(48,8117481728719608438817),(50,9150666050926625734753),(51,14362001441),(53,9150422815860588953632),(54,264946674421302480245042307086),(55,72845898136035275971076235),(65,616564264604325957923587162263),(70,1012731670813146649328397598752),(71,1121528813870080169),(73,9187564043225642967215),(74,7932937721842857205875),(83,547222696003848361992449523848),(88,14362787926),(90,127242468005662085500534803),(92,544759510679549847462585925770),(94,8117274542246364086411),(96,121510666362994),(97,8634067138824306352275),(102,1080966727188471920),(105,64383048328715367900954771),(106,66497856869814173953056908),(114,8043465012764586795031),(117,36574175444396339576037408),(118,117570471175457090184601610),(128,1292601816894627872),(129,131948912058401),(130,8855405529915917942896),(131,8117508748120295710868),(133,869281049879920779),(134,8634058113479888076847),(135,121510666363001),(136,544759209185919669107931947148),(138,1116998273389215912),(141,544759209186050283942687490201),(144,128655813894240),(145,117570471193471488694116358),(150,14020088512500382638140),(151,16173719607),(157,707150362641645626),(160,4746623645331245223080485649244192),(161,132503030833198),(163,309514329630138465305336471574),(164,977373488317800582),(165,7674696811760306995336),(168,119853277749326),(172,2398346975798534291481),(173,16644882547),(179,105563586494497),(180,11806898097458479595610),(182,864771402066083873),(185,15436529788),(186,1121523315171057836),(187,1080949679992610849),(189,105565599793213),(190,8154429270511741804690),(192,37782289463144990367801358),(193,18777373921608059924054163248659177506),(194,2089335797133173826439968242941962),(195,2170465435547780508135207559380998),(196,1581239),(197,194621209362531),(198,91819019944070),(199,64986515114354248252702858),(200,98416089710726),(201,124804368777350),(205,20771479611373918284407259527203119136),(207,14905419600110310195234),(208,614088988509009120326826672262),(209,99515601338502),(211,14026686531),(213,539798076754199746246133145622),(214,708176663915698833779585720342),(215,15705333875),(217,14020088509750865256508),(218,15435522103),(219,1360184397399375886),(220,8855419042361449373723),(222,10847144912192706764806),(223,264946977058590268120166260767),(224,34155733468823776454246414),(225,127008761110697),(230,1794162),(231,98967590600871),(232,34155733468823776722993184),(233,5030617007165167375125153919229984),(234,18943669410329915171187442776304508942),(236,2398346963154150572054),(237,8080493645739030790198),(238,1558314197057232963),(239,70729281728434558066753693),(240,34458075608697675058839570),(241,18943669410329915909079727572120764447),(243,1040455770481967273),(244,127005874454574),(245,1117024664487215270),(246,1661872248266997774),(248,57491443542417847953778846112267059206),(252,13355924648406880313355),(253,309519165923793816569373777949),(254,8855301948774091194429),(255,10994736881380184383498),(260,279803768576604364068803043350),(263,1058472918306521134),(264,10551893411576601034759),(265,1062952328142102685),(266,1053944578930204810),(267,12986944727088460570656),(268,981890278393331745),(269,1414190210337841178),(271,616566683452201953300887420982),(272,136354072559709),(273,309519165923762285324668370958),(275,75264524642091273853288628),(276,14362787955),(278,86446239720557494717898774),(280,1040455772025577647),(283,14228750536),(285,1794103),(290,279806790116250537957490155534),(293,6775032974612055878588697816588302),(305,548919),(306,7650959402),(308,16643940448),(315,136355548913776),(318,309512515282083773737479692314),(320,1121522765482598514),(321,3712052357313431324092304363569166),(326,11289920813158069854226),(327,136900540301345),(328,104579868404599722252656671),(330,15680241412846687666243),(331,1040432131384664214),(332,100617327632498),(333,12765561280206010277919),(334,950359589014364275),(335,106692315775975040398090319),(337,199027308986435),(338,128655746220065),(339,1012669107979486760398422941730),(340,517249969341432039186687935647780430217282),(341,15643361425051380760596),(347,111234457600773039487164461),(350,986407080079843475),(354,72544183234974734742839328),(357,39881586432807836647900275015529390112),(358,118207567044691),(359,15436791838),(363,119311441690777),(365,1445724207648178236),(369,136900741783705),(370,616566985978867821882864173170),(371,1117025211222769719),(372,117269494288334069109948482),(373,136352327729185),(375,126456320933943),(376,136354006147224),(381,8892267487368991449224),(386,69521278376613707965841523),(394,65591900280288358920470668),(397,9187564043226314358899),(400,10200817688),(403,810744151738220686),(404,136905372598441),(405,7362824205291480153206371719323709),(408,869298643206906003),(410,131956831314032),(411,86446239720617418101612558),(421,69521278381151396816289907),(423,864795044787683505),(424,118210990121095),(426,869290946826805387),(427,1715940181867454496),(428,136903762043084),(430,4612208486566060326944),(432,12027736550504451858438),(436,70126220897290829648232623),(441,24181431311140196295327758),(442,14362820694),(443,7870367245624612272400289526726688),(445,123314123386405014953541657),(447,279807093454649707523289243680),(448,136129065463146919049809389030130734678022),(451,131957033410763),(452,70730204065609649999839246),(453,16108036313),(454,4169432579004432769056),(455,1121523865262686420),(456,7969930299079226892424),(459,1044962122311319761),(461,10551929459065653248025),(464,1085494517749383337),(465,12175328519691929477130),(467,15435980878),(470,309519165923766780676683554848),(473,66496823744058005826723980),(474,579421831705618354792619565070),(475,86441553765684210439553055),(476,11585037196439035723823),(477,128657223237738),(478,119859653066785),(480,136903225057395),(483,61149538703032508463458321038026858550),(486,97022716900882642953830431),(487,1085496168627699853),(502,8523238035801190350995),(507,37783101309046965024448544),(508,8597025012095827361942),(510,12470512451469814947858),(512,118211795902578),(514,120410953375858),(516,118211661160562),(517,106390084321065885076414496),(518,8043744303020015943879),(519,981901281160478835),(520,7969898749689559433364),(521,12322785372643577421855),(524,896306371543924372040243961903),(525,8043618185728982695958),(526,1035946120788467735),(528,134704335847539),(529,792711609139134497),(531,981886981669904411),(533,1418702606461001760),(535,73752592536779443454320793),(537,123314123386405015691821122),(538,12322825909438941618190),(540,8154442783510117376146),(541,29319845736439718850330655),(544,981886983817388059),(551,123314603015258981840576578),(553,85772107784223),(554,517286689366230118061172669833153459150879),(555,1053962167894270027),(561,14832836817),(568,7140022254965532469084536254709792),(572,56826413324833400894414988),(577,12323506033806040596494),(590,1532018),(591,121510733349021),(593,106114953125942),(594,34156139369260889183739936),(595,1085466478256726191),(596,111225787599529900205940815),(597,1035946121862733938),(601,132505983885488),(603,118211795427475),(604,129208120270962),(605,15705358563),(606,94905288935630121780789279),(607,856727051368718100774339076155),(608,74962256311735308865028210),(609,98968060395688),(610,297137347494716228791800496162),(611,37783211944481459865616416),(612,297140974714950986839901093940),(613,810744701695393960),(614,842273747646120104),(615,995413729243398294),(616,98967590625448),(623,7707909931336695836263705259753531),(624,1950127362490720288),(626,15435980830),(633,132502896590987),(634,126456119107681),(635,7785363769252576936051),(636,9187564043225575850098),(637,12886147105),(638,13282196222757367775272),(641,819754099772031091),(644,1085496714558021798),(645,2535585955985303166299219354181646),(646,16174973137),(647,1117024664621220008),(649,309519165923789306921090277405),(650,32644945174223510810738702),(651,1121502421899927724),(652,98967926169768),(654,1562817794536857632),(655,2535585955985303143781221217329166),(656,106114416058503),(657,9187446939189165613191),(658,13577884630810639073310),(661,972895730301067417),(663,136354878406714),(664,117660630016064),(665,307042076882487431396084695084),(670,14362239006),(671,131957302050988),(672,9187564043225978699891),(674,111234162421339913628229664),(678,9187577559523492823249),(679,75264524655623515695079595),(680,9187564043223227007144),(682,1080981568514555993),(684,1925234),(685,1080969468920078383),(686,72544182685493795607765040),(690,1121528812326477993),(692,98967926202507),(693,5050916748228279694518374927654944),(694,64987289796530653948436616),(695,16443400306),(697,95662813470735),(698,15235178610),(699,14161436786),(700,124808731189362),(701,128657491705971),(703,19647258394225192691089440),(706,309519165813032273038830600224),(707,14630494238),(708,36272091640008663909163026),(709,136905641074802),(710,136352327688256),(711,23879015370789649801011222),(712,8117553796212875042955),(713,15436030048),(725,14352107383980324208694),(727,27808651527886044909617183),(730,7121235940555579719776),(731,309520072839559989372977274906),(734,1121523865061326963),(735,8043753311868605218931),(736,9187564043225643262066),(740,972895729294139506),(743,14206428078128464511811598),(745,14351864145614343323654),(746,309519165923766794971609792538),(747,14499438098204019736582),(748,1035946125889290383),(749,14315123789751604543522),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(754,972895731307700371),(755,3547451),(756,37782916774041237999403034),(758,264946674421302465400494309390),(759,9187519000082476769395),(760,1950120765420855328),(761,70730203660261490925191182),(762,118477903405421912725274630),(764,3318039),(765,11879686190),(767,3318043),(768,72544183090809514660061227),(770,3023135),(774,3514655),(775,1950141653927059470),(777,1035948325248360595),(778,14499591248083033849922),(779,14462787848422581518390),(781,29319845722916825407553568),(782,3186983),(783,1085496168627806416),(784,96218407903247),(785,3350823),(786,6863013045421294633075),(787,3219755),(788,86441553765684210439544854),(789,309519165923789306921090285597),(791,3481903),(793,3547439),(794,12886179873),(796,579421831926979286975669067790),(797,15053083658781287170102),(798,3383611),(799,3416379),(800,32644945066126123295170586),(802,4868357715826667050696222863384602),(804,3350845),(805,16644751475),(808,27808651527870649867649038),(811,3547457),(812,3187043),(814,3187015),(815,15436791923),(816,3219811),(817,8043600154838469697559),(818,15052993570294320398402),(819,3219787),(821,1116992769656332379),(822,16643940430),(823,14020088508102268911676),(824,981902925864427635),(825,102815948193838),(827,279803768724232379098615513114),(829,3481935),(830,3514703),(832,16644489331),(833,282280555275775397087943393298),(834,1040449725516931207),(835,80273610948638),(837,104576031409769848825667615),(838,126458467917914),(839,4462645152685717694410785045962888),(840,190769629986848),(841,981886983751221391),(843,3514715),(845,1035908187906162790),(848,8117432186925086769185),(850,13577312604388663763017),(851,8523364138790316728434),(853,1080944184179867760),(854,1116972981198831736),(855,277331515939597768003812868140),(856,123616834470152191827386402),(857,10588913037351588585514),(861,1121528814071316649),(862,267427390608980068933149515790),(866,309519165923712734181814820878),(867,37781330205416716232736782),(868,37783396411922745173434400),(870,9187564043225643245683),(871,3481963),(872,2028404386284037923462673126735878),(873,986407080079573106),(875,981904029939548275),(883,1080992561818869790),(884,240188176272882659873069162527),(885,34156139261156903793066016),(887,3416445),(889,16644579424),(890,1080983763846643793),(892,3383659),(893,109412398870107956041179215),(895,968391028141899890),(896,8523220017003292156018),(912,12885540897),(917,296757131589196120772567925162057333473311),(918,86446239315251122252668960),(927,9187564032779745624237),(928,131948911910927),(929,34156139369260888915304480),(935,15772164126),(943,8117490733720444027033),(946,1044962120432017543),(947,111230030895605706849525808),(949,819735405792378934),(951,62871485216827957417459852),(956,80273610948686),(957,136905372631213),(958,1080969470195408960),(960,981864992377716826),(962,80273610948704),(963,23879015370781403396653070),(964,65289927079803932852248712),(967,123617277192009961460531234),(970,8855274878243026100282),(973,5050854819189338528897934677377056),(975,98967590600828),(980,8276094665860160089353458796740640),(982,34155991763780352463994912),(983,131947905556510),(984,105565598990369),(985,85772107784222),(986,3579078226246335963158),(987,7969808679346279465096),(989,71334740861516985543000203),(990,8043618185727237677083),(1004,4169450593402942357552),(1010,3579078221848289452046),(1018,13577312604387119996975),(1031,12987485177736650776608),(1045,1292568831142920221),(1058,96768164479022),(1059,29319661219454985995280398),(1064,1121528812863561843),(1072,1121528813870227632),(1089,37783211921946417352228890),(1093,124806650757288),(1103,37782289463144990367801366),(1107,8892172917275381571719),(1109,12322934001327489499206),(1111,3383583),(1112,136352395132956),(1114,1035933474257379361),(1116,1117024659184681049),(1117,10551947470165694996502),(1119,157784281055264),(1120,837722313356206107),(1123,3383599),(1124,12986944725439260139551),(1127,104580717454782197068726298),(1128,972895730300936330),(1129,1121528813870096557),(1130,3547423),(1131,1441214007527989280),(1136,16644882646),(1137,10551947470165694996494),(1138,86441775180659589822799886),(1139,16644489303),(1140,16644751542),(1141,16644882614),(1142,11142315338119512449038),(1143,226503757791264),(1145,127005405601927),(1147,132506722082992),(1148,5050916748228279694518374927663136),(1150,126457864577158),(1152,1085469776858718266),(1153,37782510824073876090470431),(1154,1044962122311065775),(1156,19647258394216945615552526),(1157,3121505),(1159,3514721),(1161,1445708812874547232),(1163,1292586425543950368),(1165,534855082268526168386226962446),(1166,3383643),(1167,2892123),(1168,309514329630138468605683433504),(1170,80273610948732),(1172,4169256920475211399182),(1173,16644489294),(1174,117660630564928),(1176,14362787964),(1177,1040432131183337622),(1178,16644751456),(1179,14315123807345938333762),(1180,136353804664890),(1181,16644751390),(1182,16643448862),(1183,7084360466806670032929),(1184,235299850911776),(1185,824241204979908742),(1188,136352328237120),(1189,16644489312),(1191,19647258394225192422604814),(1192,3383631),(1194,29319698112943135964528654),(1195,3416411),(1196,1121524408642306150),(1198,842273747645841542),(1199,1040455771018879081),(1200,74962256293718160435437736),(1201,1044962120432017583),(1202,1040432130981970062),(1205,2398292919958622093326),(1206,96218408640561),(1207,14508844000472858901004302),(1210,12987070831177367224352),(1211,1080962878159519856),(1213,3481969),(1214,14631010397),(1215,11585037196439035699226),(1221,66498926925102680015872140),(1223,11142315338119445266446),(1224,19647258394225192691040270),(1226,9150639005139001606187),(1227,3416427),(1229,118211594215559),(1231,100059182391311),(1234,7084387452663326171179),(1236,827016490425324027076103684110),(1239,1040455773166362759),(1243,118211594494102),(1245,131957099700320),(1247,10551893420373096783894),(1249,842259452384034894),(1250,1292566082363932698),(1252,126456320933946),(1253,842269349062525062),(1256,1121528813870252208),(1259,13577312604388730609711),(1260,29319698112917294823981070),(1261,10551803340134145040406),(1262,12765709902292852490266),(1263,29319845736440270149648410),(1266,38884381549102805915778324874065657998),(1267,29319698112917294823981078),(1268,13577312604388730871887),(1269,1085494518957400233),(1270,12987052816778052313120),(1272,96218407903275),(1273,37782916796576828725092377),(1277,1040449725516660871),(1281,1562802403186180128),(1283,1121523315976364201),(1286,1121530463808970968),(1288,91280762078642418556985386),(1289,94904624852840169098043423),(1291,74961333870937287085834423),(1292,9187514494833447813320),(1293,1121528814205984976),(1294,71032767692543465094471831),(1296,238048629981216),(1297,309519165923766794971811274812),(1298,27808651527870649867649046),(1302,123615100291544634567647238),(1304,792729753094414482),(1305,827009236169938983353821290570),(1306,75264524655623515695136942),(1307,1878069771875745852),(1308,13577366650333239771216),(1309,9187564043226314358984),(1310,1053962164874338334),(1312,4169432579004432777248),(1316,118211594076231),(1317,118211594018951),(1321,37783396411922745173442592),(1322,1441220604597805088),(1323,117269494144196338226946082),(1325,14020088509751939129436),(1326,118761684885575),(1327,8486497689285307326664),(1328,194068164870176),(1330,1085494518957662409),(1331,1558361475721682970),(1333,1121523315976626377),(1334,1589839392301080608),(1336,122407096840658888262115334),(1337,127008761258150),(1338,1040455773166428295),(1339,1040450275608019079),(1340,29319845686869884500394006),(1341,127558852821063),(1342,13577366650333038239821),(1344,1085496168560591049),(1348,7711175922556344959008),(1349,4685689757393953241241532473016346),(1353,122105197422654854925770786),(1356,1080980472493310064),(1358,1040450275608289415),(1361,238048629882912),(1362,1085463729074946190),(1363,8633913992245169733770),(1366,1441220604597854240),(1370,29319845736440270149992480),(1374,7121294492848293650486),(1376,1080963972637270070),(1378,1855536378965327904),(1382,10469998625),(1383,72846414644858892733243558),(1384,98416425255046),(1386,1035946125889290374),(1389,788210208669253766),(1391,1121528813870399654),(1394,15436529742),(1395,15436529760),(1397,15436791990),(1400,1080966175620202523),(1403,119861130215514),(1405,12322934001327489499150),(1407,105557411618831),(1412,837768498281513018),(1415,106115489988761),(1416,56826413423925238221193362),(1417,864790096045736000),(1420,1085496168627437740),(1422,1040455773099180166),(1425,127008760971335),(1426,995415378779332754),(1430,128658296979562),(1431,9150566928848098377817),(1432,126458468417626),(1433,136355146809450),(1435,12322906976431257542726),(1436,12322906976431257542670),(1438,968374537145409671),(1439,56826413423925238221193367),(1440,102816149790859),(1444,12987016787981905813536),(1447,1121528814205984944),(1449,12765628834750780792858),(1454,119853277749278),(1455,1121523315976298665),(1456,39216688545572550453213186462837874828),(1457,118761685573767),(1458,64986515114354246910296094),(1460,96768768655499),(1461,136902151077918),(1467,12987016787981637378080),(1468,279803768576604378913216659487),(1475,309519165923789313519502458912),(1483,13355924648408021327914),(1485,1058442681200779430),(1488,1012654900665982928595003260938),(1490,100617059377294),(1493,41376602678799061265625369024492331040),(1495,85222285762590),(1500,132502896558222),(1502,16643940382),(1504,7651278878),(1508,1053941280395296874),(1510,98967590600782),(1514,119853948862539),(1515,264946977058585753522872246294),(1518,98967590600800),(1520,136354072518746),(1521,225322920576877649162462814222),(1522,1035926881885814886),(1524,279803768724178316658479456278),(1525,12322780866295170981919),(1526,6442835983),(1529,1621361843598065703),(1530,136901345599627),(1533,27808651491857247890653210),(1536,122408351372412926619615298),(1537,123315045737123898500644930),(1539,1288112508703596570),(1541,2069018727022511956627962493747206),(1547,1855551770315939888),(1551,106115489980573),(1553,2434136767347830231678982132613144),(1555,18136064199188913963876366),(1556,15435980896),(1557,279807093454708262015361998880),(1558,104576695564622343550132250),(1561,309517351944682983435171766286),(1569,8117490718327281238164),(1571,37782510941182860168790047),(1574,42885316059195),(1578,136354073067610),(1579,37783396411922195417628704),(1580,157784281153568),(1581,52780920709179),(1584,851283145185796126),(1585,1080992561818869838),(1586,539769061058762446553242501160),(1587,1085496168627544240),(1588,1053962166686457949),(1590,136354878455872),(1599,12214755358),(1601,15436529779),(1602,10551803340134145040398),(1605,12953419929),(1609,8855491099955487432747),(1610,16644489340),(1611,102258474082319),(1612,128658296430698),(1615,136351925583930),(1618,83569393803297),(1620,136355549462640),(1622,981883686357368922),(1625,85772108308513),(1627,9150566947541339070491),(1630,1116978477548707933),(1633,1080949679992873053),(1636,126458468679770),(1637,15436791932),(1638,136354073329754),(1639,131957099700302),(1640,136355549724784),(1641,14020606488578863251516),(1642,708159734268174703672722456607),(1643,264946977058585738679398121486),(1645,1121528813870252225),(1647,12953428125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193448e81dd1035 0x1e9c0fa82648633 0x12743f085591042 0x94c18c832c84cb) (w 0xc2413281c7159e 0x6243fd849d0fc2 0x206441482630f8a 0x69e0d38559039a)) (q (w 0x2ab2132c599103d 0x127416a87e1194a 0x1a6432b8265104e 0x6243fd882903ba) (w 0x73440c82630f8a 0x1a520d3c81b034e 0xcf419d8049052a 0x12743f081cd1032))) (q (q (w 0x1d2c0d38823102a 0x1242cf881e8093 0x255c0ee8828834f 0xcf419d8beb0cf2) (w 0x170c40c881b0e96 0x97412241dd902a 0x6243fd874b02e2 0x91640d82630f8a)) (q (w 0x149c0d881b7169d 0x265c41182a315be 0x19e412288270c66 0x2fac04285970cfe) (w 0x77441081af102a 0x1d2c024833d0676 0x27c42a541b7834e 0x25444cb86cb0a36)))) (q (q (q (w 0x205445583e70cf2 0x165c4138adf1046 0x206c1a0833d0676 0x6bc48284f1038e) (w 0x98c3e280490a22 0x7760d381b70f4e 0x2354199862102c1 0x2ee441142458cae)) (q (w 0x20541ed88ab00f2 0x206c19e833b0cfe 0x1e9c13187c5038e 0xcca132c1a7036e) (w 0x5c403c824f04a6 0x99432b87fb0e96 0x6dc3d381a7038e 0x98c3e281891036))) (q (q (w 0x130c1298b9a852b 0x24cc15682d30666 0x209c14a816101ba 0x1d2c0b880490b2e) (w 0x71c40d81890ff6 0x6dc3d382630f8a 0x195c0ee8821034e 0x1032024c26511aa)) (q (w 0x4a40af41a7887e 0x37c5d041b780fa 0x17140d740df8092 0x136c5cb41dd893a) (w 0x1a5433d86cf17d6 0x277440142638732 0x1d2409582631026 0x98e1cc81f51012))))) (q (q (q (q (w 0x2eaa132c50d0aad 0xb5427d848f0efa 0x203440985271006 0x14e41ac87fd0a6e) (w 0xa8e2e18800852b 0xb241698b13052a 0xdc40288c0a852b 0x7044ec80a90046)) (q (w 0xf9c0428b790412 0x22fc0af40518092 0xc660b788748413 0x1de43438adb0ae5) (w 0x100c069432d80f2 0x128420f84ce81a7 0x4ac4e2815c8677 0xc6618c8762867b))) (q (q (w 0x1cfa19fc46d0e2d 0x10d4258434184ce 0x25d445143438cfe 0x1f5a1a2c8af0d3a) (w 0xd1e2d1827705aa 0x12b2081c1031019 0x22bc34e83499986 0x9e32b8026881b)) (q (w 0x203401386a90691 0x1fcc07187d70312 0x4d439b816b027a 0x10340ae40278eba) (w 0x464223844d004e 0x1cdc0b580c7017e 0x9e437875d026a 0x56640681fd02b1)))) (q (q (q (w 0x1e44451804510dd 0xa2439b875d10fa 0x12409e81350fe6 0x1d0464240458fae) (w 0x324c17a86430c1a 0x1fcc3ae81190ab2 0x5dc09e81fd0e6e 0x5de01b8135101a)) (q (w 0x2134013833f088d 0x31c05f85a104ee 0x167c0e6417782ee 0x1b4a144c88f03fb) (w 0x32a44268027067e 0x6243eb80bf0b52 0x9e0c487d70b46 0x32a4426846d0da5))) (q (q (w 0x1f5c0ac87170b52 0x9c0bb8933008a 0x4f406280bf0232 0x9e09a82890eba) (w 0xdc64980850505 0x170c41c81af043e 0x9dc42682bd020a 0x3c3eb81cd0b42)) (q (w 0x11611d84d30fe6 0x324c04282531321 0x52401b808b0136 0xf0c1df81c3043e) (w 0x20e41848487035e 0xd64451849f0b86 0xaf4406846908da 0x1f5c4268189080e)))))) (q (q (q (q (q (w 0x7342d185a104ee 0x2c3f9804515e2 0xa242698027001e 0x13ea013c5c70eba) (w 0x168c3eb8189068e 0x2ab2013c1cd004e 0x111a022c48f1226 0x1fca062c90f101e)) (q (w 0x6244068309093a 0x526032886e827b 0x5244998741006d 0xcbc32688af02be) (w 0x20340b882990016 0x3c4437875d0312 0x4f609e88a281e3 0xbca078c2d501e2))) (q (q (w 0x1aa420a85e70b12 0x123c4ba84c713be 0x12743f988a3027a 0x9c42f80a30b5a) (w 0x6244068171056a 0x1724226886f0eba 0x228c09e8c568293 0x9c42f81491142)) (q (w 0x1d740c4880d02e2 0xd141cd413d90de 0x1c5c09e884d0aaa 0x624406817101e2) (w 0x21bc3ae802710be 0x1f5c2d4884c81e3 0x3c4654413d81e2 0x56607984468293)))) (q (q (q (w 0x1a0c4ab83af08fd 0x5745128a790c0e 0x5bc22d845f091e 0x37407987171146) (w 0x21f4051844d088e 0x10c4437875d10be 0x28e013813d0812 0x5bc071834502b9)) (q (w 0x1c5c236815882ef 0x10240a480a302ee 0x217c07887d7027a 0x28e437875d004e) (w 0x1772078c049030d 0x1242ef413d8092 0x56602489368293 0x18520bbc0490cc9))) (q (q (w 0x1242e941878092 0xa0e02485d6843f 0x1322144c0490551 0x12453842a98092) (w 0xd160248a2c867f 0x1aba0c2c0490309 0x12460043478092 0x76024801c8693)) (q (w 0x66a1cdc0491805 0x124076419b8092 0xebe02486d081db 0x14ca091c0490245) (w 0x1241bd43bf8092 0x13e024804e86f7 0x10ca206c0491845 0x12422744158092))))) (q (q (q (q (w 0x60e0248182883f 0xba2219c0490f51 0x1241c042e98092 0xe062ac88968093) (w 0x2af2177c2b505dd 0x3c08544358312 0xb9e15a82e68217 0x2c92227c4530f65)) (q (w 0x168c3e144398872 0x1f7428987cc88a7 0x11fe3ea87c10e46 0xdd2250cc830399) (w 0x167c44a44c38b4a 0x25c13a8520898f 0x5c4409803b00e6 0x1d8c0b28875159a))) (q (q (w 0x1bfc4928351046e 0xcc21a8c3190e3a 0x304068815705ba 0x2b340b8881300e6) (w 0x10244db823710ea 0x1d8c0b2835105bb 0x73418c871d0dfe 0x1d8c0b282dc8663)) (q (w 0xb7618c871d0dfe 0x5c440981891929 0x2494017846d10ea 0x1c740e6833105ba) (w 0x22a216ec7630632 0xb8416e83198b2e 0x5c40b788130e3a 0x6aa16ec76310ea)))) (q (q (q (w 0x1d8c16e83f501c6 0xd9c236844b0e3a 0x1f740b98c9514ee 0x15e434243318012) (w 0x292c55343518976 0x2cf40e285770012 0x101422b83308977 0x12ec0b983670896)) (q (w 0xc45534331907e 0x156400483310056 0xfd420283888057 0x115c21387868063) (w 0x25641b387648663 0x15640184389912a 0x1c740bc8763010a 0xac236803710ea))) (q (q (w 0x3ec24e84490896 0x5e641f81891026 0x169444a89590ec9 0x5e62a1817910a6) (w 0xb4c47b82790f3d 0x134c14085230592 0x111a1c4c5430712 0xe2416185b90aee)) (q (w 0x5e60bc80fb006a 0x169442988fd0891 0x22542ab85530b72 0x924552802d0582) (w 0xb24169879f04ce 0x10042a6873e8713 0x14ec1ac84470ade 0x5cc12483890582))))))) (q (q (q (q (q (q (w 0x166445485a510a6 0x17221c4c267112a 0x80c2a989250b72 0x1e7c133838900aa) (w 0x1694429817905a6 0x5cc44a85991152 0x166445481730592 0x16644544179912a)) (q (w 0xe740fc4267912a 0xc3410d85d083f3 0xc364d2880a8437 0xe263b181711025) (w 0x238a1cec5290949 0x2832202c48f122e 0xacc252c86106b2 0x132613980368977))) (q (q (w 0xc5a1d0c27f0741 0xdec0248649032e 0x65e070848f091a 0xd841ca865d02b1) (w 0x1a744a883d907ae 0xcbc12f8197095e 0x238c0b080e10666 0x116c32b88d5036e)) (q (w 0x65e1f387e508be 0x97c27e83bf13d1 0x57c45788ef04c2 0x61c24784770d6a) (w 0xf5c59c8217095e 0x65c33f86a90daa 0x65e1f3845f08b6 0x1b5459b83bf0a91)))) (q (q (q (w 0x57210bcaa30cfe 0x13f4092854b0c0a 0x6540cc80df0292 0x197435a8361042e) (w 0x1234174837b030e 0xf9c22f845b091e 0x6560cb808100fa 0x666257891f03e1)) (q (w 0x2d606780b50c11 0x33e0db80df02b9 0x7c64d486f507b1 0x85e400812b0fbd) (w 0x204141c2830be9 0xc5e0db88e31176 0x1f321cac25d006d 0x168c02d44778b46))) (q (q (w 0x3d401d87b6899f 0x13f62cb82ea89b3 0x123c1c4451388da 0x14862ce82ea8a37) (w 0x24f2291c1890d01 0x14ce0c4805b02de 0x32cc29bccdf16d5 0x5be190816f0a66)) (q (w 0x5bc0b28cdf0b69 0x624147894a8643 0x1bca147c32102de 0x9d413d8bdd05b2) (w 0x5be227816f051e 0xc8c645427b961e 0x5ba13dc16f04f6 0x9ee13d82751916))))) (q (q (q (q (w 0x5bc170816b0de5 0x5bc17088b082d7 0xb8449e816b04f6 0x5ae0b7818900b6) (w 0x25a0b7c363046d 0x73204fc09f0792 0x9ee0b584fb0a26 0x8dc00683650721)) (q (w 0x262147c07300e2 0x3641478321805e 0xec13d84d9022e 0x59427d863501ea) (w 0xec190427b82d6 0xc860b584fb02ca 0xa3a191c16b09f5 0xec26c811701b2))) (q (q (w 0x594190832301ea 0x21aa08bc16b0c6a 0x4540ab428f916a 0x9fc00680d7058e) (w 0xec050846d05f6 0x18d416b807302ca 0x14fa006c16b022e 0x15641d583d1045e)) (q (w 0x292c338817d001a 0x28413d800b0012 0x1cc0b2803b0132 0x45c0b5863505ae) (w 0x13ea006c16b09f6 0x146201dc16b0076 0x456127825103ca 0xbac08bc2d500b5)))) (q (q (q (w 0xa3c27d85990b4e 0x5ac27d80f514ee 0x93e2cc828e82fb 0x5f423682eb06ce) (w 0x112a13dc16b09f6 0xb1e0b584fb01ea 0x5f4236859905d5 0x86217dc16b09f6)) (q (w 0x12d428a8bd50732 0x1e4016850f09d6 0xd3c192809f034a 0x53c15280d70a52) (w 0x59420781450ab2 0xe1431a803b07ba 0x40c39083c908da 0x2416e84670a1a))) (q (q (w 0x3423182fb051e 0xb5c13d82c70016 0x5ac27d80f502fa 0xee2cb81cc805b) (w 0x5f423682eb005a 0x16a016c16b09f6 0xa3c353809f8b3a 0x5f423682eb0b32)) (q (w 0x5160b5802d09f6 0x51414786d713f5 0x2c01685c70b32 0x5f423682eb01ea) (w 0x1272016c16b09f6 0xa3c1b3844b081e 0x3d400585c70b32 0x5f4233846d05d6)))))) (q (q (q (q (q (w 0x2e207ac16b09f6 0xf2401680f50076 0x118c23682d705d6 0x3427d863502fa) (w 0x360b581650012 0xb62038135090d 0x165c17582d5099d 0x5ac27d81cd0077)) (q (w 0x3d61c488748173 0x2f40a980d7069d 0x161c23d414580d2 0xe6433c89570d16) (w 0xecc2074153966e 0x5f61a983c50792 0x179406c80bd02d9 0x5940be82370676))) (q (q (w 0x13ec07b8635001a 0x1b3427e41a582d6 0x31c207835307e6 0x54c1528559034a) (w 0x2e41de87b107ba 0x341b5835b0e42 0x10fc1fa816b06fa 0x14a40968a38834b)) (q (w 0xbac07a83090206 0x19e44a886ef0d96 0xef43d883dd166e 0x14341ad87210172) (w 0x694223846d08ce 0x4b60b584fb01ee 0x4b415285970ab1 0x694223846d05d6)))) (q (q (q (w 0x4b60b584fb01ee 0x5ac27d846d0a41 0x86606c80bc834b 0x16c13dc5a30ab1) (w 0x31c20742c7825a 0x9841d7417d82fa 0x21bc0f982110fb2 0xbd443387531376)) (q (w 0xe6418489dd05e6 0x19bc3ae42dd825e 0x10c16e812b08ea 0x111c06e80f302da) (w 0x23542f389570dde 0x19fc33c812f07ea 0xb1c1528b3702a6 0xf7407a8309034a))) (q (q (w 0x2e41de87b109f6 0x341ad816b0e42 0x2da2096c12d00b6 0xdc14b81c70ad2) (w 0x288c2c3812b0c82 0xa940b683990a52 0xef400685590812 0x16c0b580f507ea)) (q (w 0x40c2cc828f034a 0x11b417580f50612 0x112c0be816b09f6 0x119c286863502ca) (w 0x40e0b584fb05ae 0x2e408180f7013d 0xbac09687210f62 0x40e0b584fb08da))))) (q (q (q (q (w 0x5f62d184010889 0x13ec295812f00b5 0x2fd42b441a582d6 0xb762ac82a4858f) (w 0x53c08c84810732 0x21c16380970212 0x1a439084fb02ca 0x288c5e042fb8c6a)) (q (w 0x305a190c75d0b0e 0xc8e31488af04ba 0x87c0f982610bb5 0xa1414382a50aba) (w 0x84425e82f50ab2 0xbec34c88d50bce 0x219c4378323006e 0xc840b8812b0f06))) (q (q (w 0x167417580f50612 0xef41ee85bf0872 0x14ac02d87210172 0x5b40d2804309f6) (w 0x112406e87b1001a 0x5ac081844507ea 0x14ac02d817d025a 0x5ac27d812d0206)) (q (w 0x5f4079844882fb 0x5ac27d812d0206 0x53c06384468207 0x10440488237078a) (w 0x34407981650f12 0xa9428d81be8123 0xd6c2c6812d8ab2 0x1c841de87b107ba)))) (q (q (q (w 0x40c3a480b91006 0x112c0b584fb08da 0x118c1e4814f018e 0x3cc068809105ae) (w 0x5ac31a84fb02ca 0x13ec236858c8123 0x1b416e417d82d6 0x94c2b4803715fe)) (q (w 0x35c08986930846 0x13ec0b280530d42 0x1a439083bd0f62 0x7d40f4406d8c6a) (w 0x1a642f382f51292 0x69626082a5119e 0x2522032c06511d5 0x1940d283f5142e))) (q (q (w 0xf740be806d0602 0x2e410b88030f62 0x5b4081850d0e92 0x118c235800d0122) (w 0x1960b584fb08da 0x19fc0f485e712fd 0xc041528b371292 0xef43d8806d0ab2)) (q (w 0x16343a482170e42 0x118c032835b06d6 0x13ec1ee846b08da 0x2440b681030172) (w 0x114a032c16b001a 0x2e4207844701ee 0xf741ad812d02d6 0x1c841de87b109f6)))))))) (q (q (q (q (q (q (q (w 0x40c3a480b91006 0x1b6032816b0122 0xc042ac8a230549 0xb1c04b810900a6) (w 0x18a40b1803700f2 0x123c14d869911aa 0x1ec40b2894901ea 0x85c4018721077a)) (q (w 0x40c286880d0e92 0x34048816d00d2 0x5ac27d852b0c6a 0x112406e80b90182) (w 0x1b4032844507ea 0x2e4032806d0b7e 0x5ac2cf828e80cb 0x168c08b858c80db))) (q (q (w 0x2522048c16b09f6 0x1bfc21780f70b16 0x119c04880c10802 0x13ec31a810300ca) (w 0x12aa032c0b902d6 0x93c175409181e6 0x1a4c0a2409782d6 0xe0c07ac0a10132)) (q (w 0x133a081c44906d6 0x15b408bc30501ee 0x30452f834d007e 0x13ec2368635001a) (w 0x45a096c16b02ca 0x10441a54117801a 0x3cc06884b715aa 0x11b431a800d022e)))) (q (q (q (w 0x310a08bc16b09f6 0x12dc2238237018e 0x25a0a2c0f301a2 0x16a08bc0b9022e) (w 0x1a408180f70b4e 0x4b408b809102da 0xa3c31a80b9001a 0x59403284fb08da)) (q (w 0x3d2048c09702d6 0x24cc26740f580d2 0xabc1a7809d0116 0x111c06380c9029a) (w 0x244032800d02ca 0x5ac06880f3001e 0x8dc03980c10a26 0x22e25b80b902d6))) (q (q (w 0x27a063c46b0821 0x149c32080370e02 0xa941d5839907a2 0xef408c800f0ab2) (w 0x1ec417585970e42 0x53c0ab846d0602 0x8dc0458073028a 0x2e40b58165018e)) (q (w 0x24425b80f300ca 0x22e0b5863501a2 0x5ac05c803b0181 0x27e08480f48077) (w 0x42063c6410991 0x27401e822b055e 0x53c02986930132 0x1a405c806502ca))))) (q (q (q (q (w 0x18d4006808b02da 0x27a029c03b02d6 0x5b405c806502ca 0x14c01d800d0116) (w 0x28204fc16b0c6a 0x272050c03d03ca 0x441a782330f76 0x11241b182370142)) (q (w 0x2440328165013e 0x34045816d00d2 0x14c06c80d70076 0x2d82048c16b0c6a) (w 0xfc0088237045e 0x1a4c04c809d007a 0x35c06c80910d42 0x5b4034803b00a6))) (q (q (w 0x340b581650c6a 0xee04580650172 0x1a840ab86930629 0x194087863502ca) (w 0x1a423682eb0172 0x18d4006808b02da 0x1af201fc16b0076 0x46c152852704a6)) (q (w 0x165c060855907a2 0x21c3498721006e 0x1ec4032807900ba 0x11ac11b80b9077a) (w 0x1a423682eb08ce 0x18d4006808b02da 0x14fa029c16b0076 0xf441cc8527018e)))) (q (q (q (w 0x2f403082a50232 0x1a41de80c10ab2 0x165c0b587210c6a 0x26404e81130456) (w 0x1a401f830100a6 0x1ec40b6823705d6 0x119c235846d0c6a 0x5ac0b2808b0076)) (q (w 0x13ec03280b9001a 0xfe24e803b82d6 0x14e06b831d0299 0x3dc2078513088d) (w 0x53406c8b110b8e 0x11e40b68137040e 0x5940d48071063e 0x18d427d803b001a))) (q (q (w 0x133a030c03f02d6 0x14c008803f05a2 0x5ac27d8635026e 0xfe03081650076) (w 0x4c01e81e5014d 0x3cc0688053029e 0x59401f816d0266 0x18d427d803b001a)) (q (w 0x34a01fc06102d6 0xf411b80130526 0x4cc07980d10822 0x1cc0b682d70ada) (w 0x18d4030803f00d2 0x340b5816509f6 0x2fb42f9400d8076 0x10406d868e8077)))))) (q (q (q (q (q (w 0xeea007c009001e 0xf6152800d0312 0xfe0c482e11665 0x245b1802f154d) (w 0x14e1f38836805f 0x1860c4823b0fa9 0x225c0718053028d 0x1fc444e812f0eb6)) (q (w 0x18442e85a3093a 0x1c540c487d5007a 0xacc506403d807e 0x14e19f8a92807f) (w 0xda030c201006d 0x29b44ba4065914e 0x24603c8bb88117 0x262a04ccc470031))) (q (q (w 0x1dec46985c1084a 0xf4436407180e2 0x27e4608854813b 0x1aaa050c1c312c1) (w 0x124421d40a7804e 0x2bdc3e687c10e46 0xa3a05cc3750b52 0x10f44aa40c78b4a)) (q (w 0x335440040c9886e 0x904300823e81a3 0x374545803681a7 0xc1c41581ad076e) (w 0x218c43987f70e76 0x18d42cb858d0d02 0xa5c08a40d98882 0x1e41da40f3838e)))) (q (q (q (w 0x3742ac80f31516 0x8e422081e903b2 0x1f7452987da81eb 0x5ec07a894b1292) (w 0x364173863512fa 0xc415873481eb 0x265c31f83b50c72 0xcdc305862f0c0e)) (q (w 0xdc26985590c6a 0xcdc457864d02d2 0xb9c07a8037010a 0x22a2001c0d90c6a) (w 0x71c04880d98a16 0xdc04280d881eb 0x21cc17587f701ea 0x165c2c6868110c6))) (q (q (w 0x250c14c818e81b3 0x23cc5b482490342 0x24e40e3855904e6 0x3d6173812b0f7a) (w 0x1fc4081c09119ad 0x1fe40e3848f0ab2 0x252a084c7e9193e 0x1f6c64a830918ae)) (q (w 0x884081410f9292 0x68452441039136 0xc41988b690492 0x8240c082530056) (w 0x40c2cd83750122 0x43c0e381e90ab2 0x36411c80f50212 0x1d7c16b403185ce))))) (q (q (q (q (w 0x15643f883991236 0x1cac060830101ee 0x1fdc49c848f14a6 0x85c09587bd084e) (w 0x3d60428119013e 0x40e3f48c2d0fe1 0x202c44d8c690d91 0x50408181e310da)) (q (w 0x57c30389570ab2 0xc401b808501ea 0x36400184d305ce 0x19c2cd82ea8007) (w 0x642001c003001a 0xa5c14c84a716d2 0x2040b080dd1266 0x762018c1c7002e))) (q (q (w 0xd1410f82f30156 0x19640c581f90062 0x243c4f681590736 0x1954457863d0df2) (w 0x156442e832f0c9a 0x218c42b877f09a6 0x126424b87e70612 0x48c17a403190ca)) (q (w 0x18f4116898f0042 0x295432688af118e 0x1aa44f6815918ca 0x264412c82551442) (w 0x2142ac885d03ea 0x125c24c8031006e 0x3154432830914a6 0x218c3f388570efe)))) (q (q (q (w 0xc42a83bd1002 0x25b4356400381b2 0x37407d80f91212 0x860e38a8b0122) (w 0xc2444f80dd1515 0x54452940318256 0xc2441e882f107e 0xc3f187fd107e)) (q (w 0x11040bd81d881b3 0xc39080d881eb 0x3662cb87f68007 0x3e60798a1d12c9) (w 0x101207dc0310631 0x165c13b88a907ce 0x3ec01b4109810a 0x9a4001866d0212))) (q (q (w 0x3ee34080d917c2 0x3ec084c00d0c95 0x22c45140fb8b1a 0x21bc42f87f31172) (w 0x21c0c9410f8006 0x3cc0f5811386a2 0x78c01b81c71266 0x43c07b8559112e)) (q (w 0x134c6548cd10b3a 0x228442f87f31072 0x3ec00181b90146 0x43e12286a88147) (w 0x15d40f5411788e2 0x4b60e3811b9266 0x4b406e80f7022d 0xf9c0758037038e))))))) (q (q (q (q (q (q (w 0x1f8c3fb87e91272 0x1ac420a863a822f 0x1934197830311de 0x29e44f388af091a) (w 0x4ac15a84d31176 0x1e4079412d87ce 0xe640f18373006e 0x51609582b509a6)) (q (w 0x3740a285591135 0x20f443983e7025a 0x5120a6c8850f32 0x9245b485110342) (w 0x2a744f481c7077e 0x16cc01b825304be 0x51c477848b089a 0x2d245bb89ed01d6))) (q (q (w 0x25ec2cd837507ce 0x22ec457869d0c16 0x53c62d832e829f 0x53445d88af0c9a) (w 0xc444e414f822e 0xf9c0758145006e 0xa6408941578ab2 0x71c49980f303d6)) (q (w 0x55c43681e3006e 0x134c0a780dd0ab2 0x5342cd8375056a 0x31341974113822e) (w 0x4f431b414f8c9a 0x284c00e80ab051a 0x3cc01b825d00f6 0x6c06e8559106e)))) (q (q (q (w 0x18f447188bb00f2 0x44c3bb814f115e 0x7615a8117029a 0x252c089c22114f1) (w 0x2dda08bcc9f0256 0x19ec34e8b3706de 0xff43458695123a 0x3b40a482e90d12)) (q (w 0x1ba41b9848b00fa 0x3a4073889b0732 0x1e643ed81170ab2 0x252c1f388e7110a) (w 0x39e64f812b1256 0x23bc0ec82a702ed 0x22bc245848d08ba 0x4ac45d8a7913ce))) (q (q (w 0x27b405681e081db 0x255c34e868b16ee 0xaaa08bc607115e 0x1ac445583030cf6) (w 0x5dc1ad80ab014a 0x11742248a41062e 0x11342d985b108c2 0x122c07680dd0b3a)) (q (w 0x2961f386e9091a 0xd6c48e82910895 0x2945bb81d10d3a 0xe64374848d022e) (w 0x3b406e85590faa 0x39c2ce87cf0ed2 0x23a44738c9f07ce 0x7600e894b1256))))) (q (q (q (q (w 0x296597810f16ed 0xd440c8896d12d5 0x24cc03c81eb0532 0x71c05280f701e6) (w 0x37408d40a58ab2 0x3ac01b81c7014a 0x21546668c550dea 0xc00e882d10c6)) (q (w 0x3ca001c0a301f6 0x202a00ec07901ba 0xad40f481e30ab2 0x25243ef880109a6) (w 0xe00180fb0ffa 0x28e0b8800d1269 0xa052c0d70179 0x166c03340a38146))) (q (q (w 0xc0518811001a 0xf7c24c84ae8007 0x2f61bd84328147 0x28c06bc0490865) (w 0x37c5568655121e 0x170c00140e781c2 0x3b655688a881d7 0x158c01089951105)) (q (w 0x22a439d806b023a 0x5ec035c5970c96 0x3ce24480eb01b2 0x1cec1f3862b1151) (w 0x19b413b88731136 0x3ac07980d90b2e 0x299432540f38d02 0xda07dc0eb035e)))) (q (q (q (w 0xd8c0cd810f8462 0x2214439889b1152 0x6bc2cb864b04ee 0x127c07d868101b2) (w 0x13f4075800301e6 0x1ac65e887281e7 0x3ac06c817b0b2e 0x9cc043876e80d7)) (q (w 0x3ee03489eb0462 0x155c29383570ba1 0x2654042899104a6 0x2a7435680fb006e) (w 0x12bc22683dd057a 0xc24336864b095a 0x29b40d785971152 0x13da07dc5971152))) (q (q (w 0x195c07641178886 0x121c1c983db0cfe 0x4641ad8091022e 0x860108231038e) (w 0xf5c4a8864d1559 0x864020809b07ba 0x17402b8393046e 0x15e09c8591074a)) (q (w 0xf0c17883ef0221 0xb415e81350752 0x39c0b040918d5a 0xdec46486a911aa) (w 0xd241f180a50e36 0x441508a930bc2 0x121411b850d00de 0x10c09c805707fe)))))) (q (q (q (q (q (w 0x96412a8a750122 0x2654042899104a6 0x3ec24c8021006e 0x1e6443988a90612) (w 0x165c325866d110a 0x4606c81af13d6 0x864b28063154d 0x3ac079801100d5)) (q (w 0xe5c54040118006 0x6bc0088a650a02 0x8f2008c68101d6 0x21412e88ef118e) (w 0xdc41e88a1132a 0x3ac0d780a10b2e 0x276a008c6810022 0x474545882b01ba))) (q (q (w 0x42400840578612 0x5dc22c84328023 0x1632031c0a313da 0xe00181cd0022) (w 0xda008c10102b9 0x3a40b0406b8be2 0x1bbc22a84bc80df 0x1934327863d123a)) (q (w 0xc0ad40918612 0x36616d832e814b 0xc13340e98a4e 0xff40a4868881d7) (w 0x3ce052855881db 0x3ee1848c570b25 0x1a32044c089006d 0xc29740fb81f6)))) (q (q (q (w 0x44651b86068213 0xc08480fb03a5 0x238405280f301d6 0x3ae00188eb0006) (w 0x29607580a50399 0x1a7423e82cd12e9 0x123c30388af12ae 0x3ce415815e81d7)) (q (w 0x25c00180a518d9 0xd6401f40038006 0x286c1d085350aa2 0xe42a8403f804a) (w 0x3d411382d3020e 0x374159842d0836 0x11943668447141a 0xf741e0850d0a82))) (q (q (w 0x168c2d08375007e 0x186c08640398006 0xcc201fc97d02f6 0x15ea04bc83f010a) (w 0xca400340398072 0x325c097899e800f 0xfc0aa81190412 0xabc158861f079e)) (q (w 0x154422680370592 0xe84003825304e6 0x156427f802513a2 0x41a01fc0030072) (w 0x5d42a880b9055e 0x432052c27904fe 0x2e64be817b11f2 0xec4f3809901c9))))) (q (q (q (q (w 0x50405c81550232 0xad41b48235006e 0xb945a78b1918ce 0x10a42268375014a) (w 0x1704232842508de 0xfc1ee850d07e2 0xc27f80390ab2 0xa2c05a403989a6)) (q (w 0x87c06786b107f6 0x123417481770092 0x1f40408199032a 0xee22f819708b6) (w 0x147a01fc20509a1 0x1fcc18480310ae6 0xcba04cc3e71146 0x544048c3090122))) (q (q (w 0x264052c7e3107e 0xf3419740998dea 0x215443a83090062 0x1c1205ac7e9105e) (w 0x29f435882d506f6 0x2e63b687eb0a96 0x1314072c2610665 0x134c2d680b906f2)) (q (w 0x2e619783130eda 0x1fc412482c9007d 0x141c2a58a3904a6 0x70201fc1c709e2) (w 0x6bc1ad80f900f2 0x2e401f890512c6 0x195c4bd8a5500d6 0x123c25786a90d46)))) (q (q (q (w 0x1ae3f387f90fe6 0x2e620280310ae5 0x276207ac85f1146 0x1c7200ec9e7003a) (w 0x1e7400e803b05aa 0x134c2d680311112 0xeda01dc12b0862 0xec01b825d117e)) (q (w 0x37c04081608077 0x2a2a07cc127068a 0x1c341bd80f9180e 0x3ee42b877f05aa) (w 0x104c2c283710735 0x3ec01b825d009e 0x243c46484af0146 0x193432a88af12a2))) (q (q (w 0x215c4328309065e 0x1ac07a803b0efe 0x1ae052882c8077 0xec052c5a106e9) (w 0xee05a809900d6 0x1f02035c5a31581 0x168c3ee40998b46 0x111c48e8a6681eb)) (q (w 0x12bc06e801f0d3a 0x123c0a385a306ea 0x1f2a07dc12b188e 0x26407a80fb0b46) (w 0xc01d847700d6 0x1e543f1403b8072 0xdc0f1838080d7 0x134c41c88a30062))))))))) (q (q (q (q (q (q (q (q (w 0x156441b40f5856a 0x20fc01880370336 0x1ac07a83e71062 0x257c01b40fb8dea) (w 0x1ac450884b90f5a 0x295418981ff0fe2 0x1be419781b70df6 0x62c32b863311aa)) (q (w 0x198431386a90d3a 0x6430b863b095e 0x1fe43f187f3091e 0xc2d687eb0eda) (w 0xba200cc2b509a6 0x29e438e888908be 0x37407b814713ce 0x2e444e41078256))) (q (q (w 0x16ac0838559028a 0x2e621882b509a6 0xc601883951241 0x10dc064801d0ae5) (w 0x1e7405c812d06ea 0x4ac018883f1112 0xc2d6801901ea 0xde451c804c8033)) (q (w 0x76333818706de 0x2040ac812302b9 0x185c1a18451086e 0x12bc0518497003a) (w 0x25444bd890f1192 0x194c32a8657115e 0x217c184832f0c9a 0x1dfc42b882d10ca)))) (q (q (q (w 0x2d407d80190fce 0xec26985ad056a 0x277200cc0030072 0x23941e9801d8a3a) (w 0x4ac1f388a30202 0x15641ab8cd28063 0xc40a8883f0612 0xcba018c6f500d6)) (q (w 0xcfc35b819f056e 0x204037404d94aa 0x1342ac810280df 0x24744bd80e500de) (w 0x1a74351865711aa 0x1f0424784af0d52 0x1db43fc87e30fe6 0x1f52026c4d30fd6))) (q (q (w 0xc2424785d50ab2 0x4ac3ee87c70fae 0x6ac52e83d4816b 0x113433d855908ae) (w 0x4ac45d89e70c16 0xd6c0a940b9808a 0x11b4223844907ea 0x1564071889d0e3a)) (q (w 0x24c402280b901ba 0x2d4022883f008a 0x13601885ad009a 0x2d6257890b09bd) (w 0x1bc2a2834502ed 0x193432988af12f6 0x125c0088a6d155a 0x217429480b50932))))) (q (q (q (q (w 0x217c42b877f0ab2 0x138c2dd406f8fce 0x15f40f78087048e 0x94c06c89030f02) (w 0x1bac01b82b90812 0x66c53b84470892 0x198c42e846d0a52 0xc03780dd0ab2)) (q (w 0xc2442f87cb10ae 0x20b44328af70fce 0xe401d8031009a 0x1f32018c0190006) (w 0x215404f887504fa 0x6600c80310fd2 0x242018c59f0fdd 0xe601884c7091e))) (q (q (w 0xee2b2877b0995 0x19344b7821f06ed 0x163c45784dd06be 0xa40a5404d845a) (w 0x55456a85d90896 0x2ad406d807307ea 0x246c226846d06b2 0x49402680dd0956)) (q (w 0xed466b81190252 0xe6401d8037192e 0x156416487f11202 0x1fbc3b687eb07ba) (w 0x3043fc848f0fc6 0x14a014c04b0502 0x104c551815f06be 0x1f8c3b687eb192e)))) (q (q (q (w 0x9cc01d404d91aa 0x14e164850d0077 0x2954026806f806e 0x1aa434e865712a2) (w 0x12c1408029095e 0xa63fc848f0fde 0x25c1db84db0d65 0x22740bc8037008e)) (q (w 0x1564023c895107e 0xee164803a809b 0xec01b80850301 0x15941a08bcc8123) (w 0xfd406e80c4812f 0xbd42d7833d0c86 0x20dc04b803703ea 0x123c184812b0122))) (q (q (w 0x2a241ba85590592 0x311c24783750502 0xe4014804d0612 0x216a014c0030032) (w 0xa400c80398b3e 0xee1ee803a809b 0x35a048c0530005 0x49c0dd8283068a)) (q (w 0x8b40af898f0156 0x240c32688af118e 0x288435480a3155a 0x24401b808503ea) (w 0x216c15a84310502 0xc2441688570efe 0x156442e87e710ca 0xa40018019009a)))))) (q (q (q (q (q (w 0xdaa014c0190096 0x124224840d06da 0x1365308b488097 0x131c184848f066a) (w 0x1a2a048c3a70062 0x22bc48e88bb083a 0xe6424786e8812f 0xa400c80908173)) (q (w 0x92a01cc0190072 0x1a744a886a911aa 0xdd46238cca8123 0x31601c85588183) (w 0xe7425784d5053d 0x1ac3f887f9091e 0x3263f787e30fe6 0x182c1fa867b1465))) (q (q (w 0x12a06bc8bb0356 0x2ddc22680d701ba 0x222421880970d3a 0x1f4040802b0f3a) (w 0x1ba41b9848b091a 0x227422b88a307ce 0x1a4425f402b8256 0xac184848f009a)) (q (w 0x2232015c0c90b5a 0x34c4d484dd03c6 0x214305862f0cf6 0xad40158037076e) (w 0xc241d6402b8192 0x20dc41c883f02a2 0x32406080c90056 0xa40018019018a)))) (q (q (q (w 0x288436a402b8072 0x12e09181590d4a 0x1b2c07085450819 0x11344a886c70122) (w 0x2041af81f10382 0xb54386404d8862 0x243c03e8b770092 0x4462c894102be)) (q (w 0x126424b804d0096 0x219418480b50a52 0x20b442f87e70b5a 0x216c3bf88570dea) (w 0x3324001855910ba 0x6401480390056 0x6461485588023 0x40439640298022))) (q (q (w 0xa0443a8053006e 0xc261882f0fd2 0x2b4076402b90d6 0x6dc34b80810d16) (w 0x227c080894111c6 0x21d418485d50926 0x215441784310f06 0x30a4015886f0986)) (q (w 0x21ac04f802910da 0x4600c80110fd2 0xa600880191905 0x1562015cc470fb9) (w 0xe6400e40398052 0x4ac5968ae5008e 0x2e200ecb311392 0x2cb457281731582))))) (q (q (q (q (w 0x2cc400e89c9036a 0x4400c80390052 0x4600c801115ce 0x12941ac8421088d) (w 0x94c551401990c2 0xf74209867f0032 0xb240e782c1004a 0x241401b8a0715be)) (q (w 0x13fc0d784e706b6 0x1f8c0d7831b003b 0xa60e685c30006 0x7b201cc5c30021) (w 0x2414118803f06b6 0xfc1fb8036807f 0xe742448486807f 0x2a9c278811700be))) (q (q (w 0x241411889650042 0x1e464b8037038e 0x1fc40d787f9007e 0x1fcc3f180030072) (w 0x294008802900d6 0x72014c011039a 0xc00880a50b86 0x12ec1608018803b)) (q (w 0x7d401fc57f04a6 0x2b7c48281b1006e 0xc242e181af106e 0x7405284ff107e) (w 0x7601480030022 0x11e57880f30e6d 0x127c5a4817b14c1 0x1e401040498912)))) (q (q (q (w 0x4e424f8909090e 0x2da406e873704a6 0x1aac312830900ae 0x1414269802712b2) (w 0x183c223404b838e 0x7041ec844d0cfe 0x844f2404d87ce 0x124026807912ca)) (q (w 0x8c41ad81170096 0x14140d781c7012a 0x127c02340218006 0x4140e586248093) (w 0x3a013c027014e 0xf4429f82330352 0x17424383ff1532 0x10403481390136))) (q (q (w 0x45c277400f8012 0x6c407385ce8083 0x3c1c384870082 0x10c09c82d50e2e) (w 0x94c0248047004e 0x256464983091322 0x281c269879110fa 0x2140018505035e)) (q (w 0x7401c8021006e 0xe32007c0110052 0x8401b800f07ce 0x74014801109e2) (w 0x4044df400f8072 0x9c38b804301ce 0x863c8887d1146 0x2a8c33f8a7b0825))))))) (q (q (q (q (q (q (w 0xb5401083e704ba 0x3c0d78905006e 0xa400880030072 0x60a007c0a5003a) (w 0x28e43b384970b06 0x25ec2788cd30b9a 0x193c32989050dde 0x66c294832f006e)) (q (w 0x6bc41b883f0612 0x1ddc41c88310b86 0xa4008801d001e 0x992007c011039a) (w 0x1a6c279827300aa 0x861ff8a18803b 0x11a4428401d803a 0x167c00e8002804f))) (q (q (w 0x3c0138613012a 0x2f9200ec0030022 0x94c3bd86bb0592 0x22540fa83091322) (w 0x842e1859f1932 0x7401b8085004e 0x4400780310006 0xc9a00ec00f0cbe)) (q (w 0x2e9412682030592 0x14a43758253010e 0x170c64c88950612 0xc400180950d36) (w 0xf9c2cf80110c26 0x8600e800f066a 0x2d2409383b10745 0x57c4768afb0cea)))) (q (q (q (w 0x231c4a8804f0d52 0x9744778aa3115e 0x1e2c0108037010a 0xc4239859f066a) (w 0x197c008800f003a 0x73400783a7001e 0x170c0d7400f8022 0x8627f8905003b)) (q (w 0x173c25d80dd0031 0x2b7c4c881b104a6 0x170c43681af03ea 0xc24010803717da) (w 0x1fa4001801110ea 0x1ac420f4021801e 0x16042c18a390a8e 0x26ec48285cd09e2))) (q (q (w 0x1e0c2e1886d035e 0x193c377882f10ce 0xc24197865312f6 0x21bc3f4801110ea) (w 0x21b2014c00f0042 0x2fb412e88ed0b86 0x19344638029006e 0x21bc43a8309065e)) (q (w 0x3c3f480110042 0x7340078c29014a 0x3a45a7400f8022 0x283404983090afa) (w 0x168c010c01f0fba 0x170c0d78a348053 0x128404c80030052 0x12014c00f0022))))) (q (q (q (q (w 0x14b45a48379092e 0xdfc0488051129e 0x10c4042838d04ba 0x8641d440318612) (w 0x111c24380c301fa 0xe624f823707fe 0x13c425484e10da9 0x76c01c83530b7a)) (q (w 0x26bc2e187d508fe 0xc401b801d14d6 0x7c3ee87d71582 0x16b43e387c10ed2) (w 0x3c26980290022 0x128405285a30006 0x4200ec00f0022 0xc600e8029839a))) (q (q (w 0xe6220897d14f1 0x25f401c8bd70de9 0xf413784cb19be 0x2fa416240398242) (w 0x32b2023c97d021a 0x337c5e489770832 0x265c33d8483008e 0x26fc04286070c16)) (q (w 0x4bc16c8039006e 0x1bd201cc55905be 0x318a023c4b112ea 0x1a7425682890ab2) (w 0xfac30388af0dde 0x22ec0a3848f07d2 0x20c4417883f1072 0x4bc2d68039105a)))) (q (q (q (w 0x19f40f8872c8073 0x2144c786310c1a 0x4ac07588e28093 0x454331871d00f2) (w 0x15bc2dd84e305c2 0xd6c02480370242 0x62416c84470892 0x2dda024c09d01ba)) (q (w 0x4ac2478b53123e 0x198c387871d0e2e 0x624024844d08da 0xb843844049813a) (w 0x156407182bb0092 0x1fca01cc12f0072 0x9d427c806b0f36 0x12616c82df1612))) (q (q (w 0x8b401b826f03bd 0x1c94354817f11aa 0x12422687b512ea 0x1fe43f3848f013a) (w 0x122025c5590fd2 0x38c04e870508da 0x1fe4247804b0ab2 0xe601c87e90fce)) (q (w 0xe601c85a906e9 0x12637983e70225 0xd5410a8225161d 0x21401b826f049a) (w 0x1c6c1cc837300f2 0x1242ac80e31136 0x31546548cb707ce 0x1bcc173859d1256)))))) (q (q (q (q (q (w 0x1a01cc0390312 0x25d41ee8ac1089a 0x1f2c3e687dd0836 0x1f2c45d88af0d3a) (w 0x2f5a003c1890f82 0xf2024c1890cd6 0x1f3400380490ab2 0x6243e087c70f96)) (q (w 0x33c1708702800f 0x10c431d87dd01d6 0x1ef43e387cb09a6 0xf62d681890ed2) (w 0x1f3401e802b06e9 0x3740c487c10f96 0xbda015c039000e 0x18c0f781490156))) (q (q (w 0x9bc2f3869d049a 0x1a6448e80790036 0x3ac4ee8cd7036e 0xe6401b87dd091e) (w 0x23a42ac87d503c6 0x1c06e802b0fb6 0x1f1c3e587cd09a6 0x1da43e087cf0f7a)) (q (w 0x168c003c1890072 0x123c33b87d68037 0xfd400f87dd0d9a 0x7c3e387cb088e) (w 0x336c560402b8312 0x106c01cc18907ba 0x16841ba802b01ba 0x6c3e687bd0a46)))) (q (q (q (w 0x5ba003c189000e 0x6e223844907fe 0x2da2015c23b000d 0xf61c784e304de) (w 0xe3c3ea83c70fb9 0x104c4a886cb0b86 0x101c3b5803d006e 0x1124223835306b6)) (q (w 0x1f1c2698a770036 0x29400dc0390312 0x148c00f800701ba 0xf601581890f9a) (w 0x29e2024c435183d 0x552025c11d0936 0x2dc01680c30786 0x10d424f810b0ed6))) (q (q (w 0x29ac025872303b6 0x170c0d7802f0fba 0x7c16f80390f82 0x5c07e402d8312) (w 0x101c33480ff06c2 0xec42228187081a 0x104c1eb835b06de 0x12bc258867b082e)) (q (w 0x267c4df80910c16 0x10c400d802d006e 0x1f3c3e3800709a6 0x148c01c85ad003e) (w 0xf401581890f9a 0x5ac00381cd014a 0x342d48066800f 0x6e1ad84ec802f))))) (q (q (q (q (w 0xae00381891905 0xb600381890941 0x5fc16c84a30671 0x19142f4830111d6) (w 0x1c3ee848f0a52 0x1f3401b809d03ea 0x1f5c01687bd0f96 0xbe00382ef0312)) (q (w 0xc3c16f80490e45 0xbc3ee800711d6 0x2e1c57240398312 0x48424780070072) (w 0x1f7401687cb005e 0xbbc0c487d7013a 0x624575402d800e 0xb6003802d001a))) (q (q (w 0xb4017c02b0ab1 0xe600382ee805b 0xf6006800715d5 0x2bac140877b0a2d) (w 0xac0c4827111d6 0x1ef2015c02d000e 0xe400381890942 0x2cc1cf8184805b)) (q (w 0x18bc17b89dd131e 0x874185863f12ae 0x194461386070c16 0x123c4cf88e317c6) (w 0xb425087cb0fba 0x7d401c87d30f9e 0x62404e802b006e 0x624573802f000e)))) (q (q (q (w 0x62401e402b800e 0x1c4e4402b8056 0xd1a003c02b0312 0x1c7a015c2a9033a) (w 0x1c3a7402d8a6e 0xe6003893c805f 0x1ebc3b1862b0059 0xe400387470eba)) (q (w 0x1c3a9802f013a 0x1c0978746805b 0x1c0c48745005a 0xbe1068036805b) (w 0xda01cc1c5006d 0x92401b403d8392 0x12e13680368093 0xda029c251006d))) (q (q (w 0x71c01b40558416 0x176135803680af 0xda02fc243006d 0x2cf401b40639462) (w 0x1ae5b4803680d3 0xda03ec905006d 0x8e451a408196ca 0x24e5af8036810f)) (q (w 0xda04bc9af006d 0x33401b4099831e 0x2765a080368137 0xda04fc1e7006d) (w 0x142401b40a587da 0x2ae4e58036814f 0xda056c54f006d 0x5e401b40b38426)))))))) (q (q (q (q (q (w 0x2de08a8036816b 0xda01dc03b006d 0x25401b40a18142 0x860108036812b) (w 0xb201bc00d00cd 0x280c5a9402d802e 0x624016874480cf 0x743a34007800e)) (q (w 0xb600387df0fd2 0x1ec205cc3470511 0x1ec401640c1800e 0x168401b40c3800e) (w 0x326247856a818b 0x1fa200dc1b10035 0x1d1c00387df0062 0x1c01840c18182))) (q (q (w 0x85c2478066819b 0x1ff43be81cd1002 0x9ec40585a30e92 0x19e00388031026) (w 0xad4033800d1259 0xc43b14067800e 0x33403340cf800e 0x34e0e68586819b)) (q (w 0x2f043a680d7970e 0x168c0678309019a 0x1d72060c0c100ce 0x19c00380c10062) (w 0x30401487528183 0x5c03385a3000e 0x1c09787de80cf 0xc43a340c180ce)))) (q (q (q (w 0x19c003812f0fd2 0x8da00bc0170182 0x9e01383590bca 0x2022018c0070619) (w 0x30600380678b3e 0x1f32066c2cb0f09 0x1c3e18745003a 0x83c06040cf802e)) (q (w 0x170c2c340c1819e 0x19544878b4901b7 0x1d4c3b18309065e 0xb4007874d0eba) (w 0x30606080cf000e 0x1c3e180290e89 0x3042ac4029802e 0x38e20282a28183))) (q (q (w 0x200c3be8aff1026 0x30406180070e92 0x8fc00d83d881cb 0x24842e187508037) (w 0x1d4c1f3825d0ec6 0x394007874d0eba 0x30400380c3019e 0x7a403340c18ab2)) (q (w 0x17b440040e5800e 0x39e00387fd042e 0x5842c1830b0221 0x28a074c0df0bc2) (w 0x3b6226837b0122 0x3b2028c0510e85 0x334383804301d2 0x113415e82d5153a))))) (q (q (q (w 0x1b1412d825700a2 0x202407388130a52 0x2bfc423859f0a62 0x202c3be800301ca) (w 0x20343a487fd1006 0x33c0038771100a 0x13d2021c0c1005a 0x202066c7610142)) (q (w 0x254020844715a2 0x1ac2dc853d00ae 0x167c3ac805700fa 0x1b9c18486eb04a6) (w 0xb40d780cd0ec6 0x1d743a9874d07ce 0x1c0608043001e 0x66c3b14041819e))) (w 0x1d4c3ad804100d7 0x10c00787550eba 0x30400380cf005a 0x83)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136352328269855),(2,297137347494770285183347638311),(3,1581242),(6,1761313),(7,7084387494444835012639),(8,8043645209524763361311),(9,98967590600851),(10,1053922586415644778),(11,1523767),(12,616566985868115293249096302707),(13,6775072593529606585026371066912782),(14,58035302048264908162990111),(15,119309226369078),(16,41377110001503295114385222037823406112),(18,1121528813870252205),(19,75264524570040276482154611),(20,102266796130336),(21,2434178864865911650498078105501768),(22,102262299377696),(23,129205167022126),(24,1053944571681431595),(27,704545),(28,100616522227758),(29,9187564032778067124270),(30,127004801294382),(31,22747306785215233354061724317834101188809074196512),(32,131953878523936),(34,37782510941179012280967200),(35,106394327545096192712704032),(36,96768433111086),(37,132503030800430),(38,4361238033757342429150546114109454),(39,1022662088029581465168818470943),(40,153825576495253248389362498283154331402271),(41,93469629595694),(42,102815813951534),(43,127005875298350),(45,12214255649),(46,11879653422),(47,97318256042030),(48,102815948431406),(49,792727003308638254),(50,8892172917275247042606),(51,126456723038272),(52,968374537145081902),(53,2292177234607770280767311355052062),(54,15435980833),(55,1121528812594978862),(56,75264524642080826546430066),(62,1044962122311065646),(65,616564264604325957923587162263),(67,75264524655623515695136815),(68,9597673518),(69,37782510941183410327478304),(70,1012731670813146649328397598752),(71,1121528813870080169),(72,874050957662197947152369704974),(73,1121523315976249390),(75,1040455773166034990),(76,64986515114352048893673518),(77,1080966727187955758),(78,102816149495854),(79,1040455770146414638),(80,9150666051479267631150),(81,12987070831176561827872),(82,8523238035799512604718),(83,1085496714423746606),(85,842267148361449518),(86,75264524655623515695046702),(88,14362787926),(89,1062952328007753774),(90,1085493962355916846),(91,98967187734574),(92,34712057846538332364166607396868133299494366806060),(94,8276094665860160089348510792810521),(96,131957167439904),(97,12483190842),(98,942113),(99,126456722808865),(100,5050916748228279694517825171841056),(104,708167596012244501651687473183),(105,7651172382),(106,66497856869814173953056908),(107,2535583484941518313933730031599646),(108,4612208495362153349152),(109,15771344926),(111,15089589791725851959306),(113,39049966908340134111508768357670445070),(115,539798076127001435043195510798),(117,710642567847198789508945674266),(120,264949393471234821048244518918),(124,8296213653474466247241273599811609),(135,1040455772025577518),(157,707150362641645626),(161,132503030833198),(164,1841990940500246534),(168,119853277749326),(173,16644882547),(179,105563586494497),(196,1581239),(198,91819019944070),(209,99515601338502),(211,8043757813818898055367),(215,15705333875),(217,14020088509750865256508),(222,10847144912192706764806),(223,264946977058590268120166260767),(230,1794162),(234,18943669410329915171187442776304508942),(238,1859771),(244,127005874454574),(248,827016490425868965929550397454),(253,309519165923793816569373777949),(254,1794151),(260,2398292919958622126094),(267,8043645209524696244251),(269,114859537981668596111482906),(272,136354072559709),(273,309519165923762285324668370958),(276,14362787955),(283,14228750536),(305,569510450458629531428922548271),(315,136355548913776),(320,1121522765482598514),(330,75264377086165727271379008),(334,950359589014364275),(359,15436791838),(369,136900741783705),(397,9187564043226314358899),(405,7362824205291480153206371719323709),(406,80273610948623),(415,14942272545964605792262),(428,136903762043084),(430,4612208486566060326944),(442,14362820694),(445,15052993577442018426905),(453,16108036313),(454,4169432579004432769056),(462,309519165923820841466545692704),(467,15435980878),(476,11585037196439035723823),(480,136903225057395),(508,8597025012095827361942),(514,309514329630138465305336471566),(517,106390084321065885076414496),(533,1418702606461001760),(537,1010265462141132823407404638240),(590,1532018),(601,132505983885488),(612,16174686254),(614,842273747646120104),(616,98967590625448),(626,15435980830),(637,12886147105),(641,819754099772031091),(658,13577884630810639073310),(664,117660630016064),(670,14362239006),(674,111234162421339913628229664),(680,9187564043223227007144),(684,1925234),(685,1080969468920078383),(693,5050916748228279694518374927654944),(707,14630494238),(708,36272091640008663909163026),(710,136352327688256),(711,23879015370789649801011222),(731,309520072839559989372977274906),(734,1121523865061326963),(752,15089887040847405711394),(759,9187519000082476769395),(760,1950120765420855328),(764,3318039),(765,11879686190),(767,3318043),(774,3514655),(782,3186983),(785,3350823),(794,12886179873),(799,3416379),(805,16644751475),(811,3547457),(815,15436791923),(822,16643940430),(824,981902925864427635),(825,102815948193838),(832,16644489331),(835,80273610948638),(845,1035908187906162790),(875,981904029939548275),(887,3416445),(893,109412398870107956041179215),(928,131948911910927),(947,111230030895605706849525808),(958,1080969470195408960),(963,23879015370781403396653070),(967,123617277192009961460531234),(982,34155991763780352463994912),(1018,13577312604387119996975),(1058,96768164479022),(1093,124806650757288),(1111,3383583),(1123,3383599),(1128,972895730300936330),(1129,1121528813870096557),(1130,3547423),(1131,1441214007527989280),(1143,226503757791264),(1156,19647258394216945615552526),(1159,3514721),(1165,534855082268526168386226962446),(1166,3383643),(1172,4169256920475211399182),(1181,16644751390),(1183,7084360466806670032929),(1192,3383631),(1198,842273747645841542),(1205,2398292919958622093326),(1213,3481969),(1229,118211594215559),(1231,100059182391311),(1245,131957099700320),(1247,10551893420373096783894),(1249,842259452384034894),(1259,13577312604388730609711),(1269,1085494518957400233),(1273,37782916796576828725092377),(1293,1121528814205984976),(1309,9187564043226314358984),(1310,1053962164874338334),(1321,37783396411922745173442592),(1322,1441220604597805088),(1323,117269494144196338226946082),(1325,14020088509751939129436),(1337,127008761258150),(1353,122105197422654854925770786),(1361,238048629882912),(1376,1080963972637270070),(1378,1855536378965327904),(1391,1121528813870399654),(1407,105557411618831),(1416,56826413423925238221193362),(1420,1085496168627437740),(1422,1040455773099180166),(1425,127008760971335),(1439,56826413423925238221193367),(1444,12987016787981905813536),(1454,119853277749278),(1475,309519165923789313519502458912),(1495,85222285762590),(1502,16643940382),(1525,12322780866295170981919),(1529,1621361843598065703),(1533,27808651491857247890653210),(1556,15435980896),(1557,279807093454708262015361998880),(1561,309517351944682983435171766286),(1584,851283145185796126),(1599,12214755358),(1601,15436529779),(1612,128658296430698),(1639,131957099700302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x123c1ce84d7037d 0x202440981cd1002 0x200c405877d03d2 0x3c3ef880d0ffa) (w 0x10401480c1000e 0x1d8c18480d68087 0x1d343ae87530eb6 0x1c02187470e92)) (q (w 0x39a021c0410182 0x202c3be8aff039a 0x304003800f1006 0xa602180410052) (w 0x1d743a9806b0eb5 0xa43a387550e92 0xa600380c10086 0x1c3ef80d10e91))) (q (q (w 0x20040ea880a8083 0x1c3ef874915fe 0x3449d4043802e 0x1c0018029001b) (w 0x1c16a84fa80d7 0x1ac00b802900b6 0x1c0018bbc8053 0xc240698a5280d7)) (q (w 0x1d243a387610ec6 0x1ac00380030ea6 0xe0038003001a 0x5c00382d50f85) (w 0x1f3400e81cc801b 0x5c003800f0022 0x36001800d001f 0x167c1ba828100dd)))) (q (q (q (w 0x1c3e188090b4a 0x3c0148003002e 0x1c0fe88088023 0x116c05c401d801e) (w 0x12b410d83df07c6 0x101431f86ef0d3a 0x181c4578263091e 0x7402082171002)) (q (w 0xa42a1859f1026 0x1ff440287df0b5a 0x343838aff1006 0xc008800f1012) (w 0x1143a8400d800e 0xa040e680b50076 0x1c3a487470b3e 0x5c3a280290eb2))) (q (q (w 0x343a9800d0006 0x7616a86fc8023 0xee00681fd0eb1 0x117c22d83df0055) (w 0x22c02289f306ba 0xae2a185110612 0x22c1ae845b0b11 0xee45fd80af0612)) (q (w 0xac3ad8a3d03ea 0xec3a88b5d0856 0x1d4c2cf87630612 0x1c3a487470b5a) (w 0x4400e87590e9a 0xc00680170e8a 0x3600682cf0052 0x1f0a008c0a71115))))) (q (q (q (q (w 0x7600b800703d2 0x15c1698011035d 0x74010807d0592 0xa427f8017005a) (w 0x286c1ee80e28023 0x204c00b87c3052a 0x8601480070a62 0x3e4015c0a30179)) (q (w 0x18c4306890f02be 0xc456f81b10482 0xb543838021035e 0x1f0c4018aff1026) (w 0x1c3b888050ffa 0x440618029002e 0x860078003001a 0x10a00ec00f0039))) (q (q (w 0x3c0e684d30ab2 0x3e0068021003a 0x7d456f81b1007d 0x1d8c184875b035e) (w 0x1d4c06d856a803b 0x4429e801d0ec6 0x1d14001800d0052 0x1c3a48747002e)) (q (w 0x3243a84011801e 0x443b18753039a 0x3400787470e92 0x360018029000e) (w 0xb442a8400f818a 0x13ec06382c900e2 0xdc02d800f0c6a 0x1c001800d02ca)))) (q (q (q (w 0xbb4001c029002e 0x362e38002800f 0xa007c2930005 0x17140014011863a) (w 0x760178002802f 0xa010c1370005 0x4cc001402985fa 0xbe17f8002805b)) (q (w 0xa018c0070261 0xbe40014037893a 0xfe03080028077 0xa020c0550005) (w 0x1c09d4043863e 0x11659f8002800f 0xa02acb110005 0x19cc001405b899a))) (q (q (w 0x1ae630800280c3 0xa037c9c30005 0x26c0014071811e 0x22e04e80028103) (w 0xa047c3f90005 0x294001406580ca 0x26e0558002812b 0xa04ec0b30005)) (q (w 0x77400140a592ba 0x29e64180368007 0xd446886d71335 0x2e0058671108a) (w 0x1a4005804b00b5 0x68a004c0650012 0xda005c021005a 0xb24268403582b6)))))) (q (q (q (q (q (w 0x11ea025c2d3007e 0x1a7437d891d0ace 0x123c5c38b490656 0x216c44a88090732) (w 0x2042cf83a71932 0x29c00b800d0312 0x1d425983d080cb 0x9c00983ef0a76)) (q (w 0x22c1d5869b0592 0x197c2cf80090992 0x5c169800d00ca 0x1b461480a7006a) (w 0x17ec02d4009806e 0xe4052402780ba 0x9e013808b0092 0x2b1201ac681006d))) (q (q (w 0x2240294039891e 0x1324024403d807a 0xd400180a080a7 0x26458e40038012) (w 0x43c02d808f0066 0x1040d789eb09d2 0xc02b801d007e 0x15c0298009006a)) (q (w 0xdc00480350006 0x139c1c584488007 0x138c0d385bc8067 0x17bc06584030066) (w 0x139c1c588d08067 0xd42718082806b 0xac42d080b10066 0x34007804105c6)))) (q (q (q (w 0x6bc04984d105b2 0xc01f8009003a 0x1f341ce87c6801f 0x168c3eb87d50fba) (w 0x134403980d50912 0xc00e81af0126 0x1f1a019c03f0012 0x1f743e587231866)) (q (w 0x742d18c7f0faa 0x1f1c02687cc806b 0x168c63f84030fae 0x1e401a8033046e) (w 0x211458e84f106b6 0x3c2748a7309de 0x6bc04d800d0076 0x1eb2007c009003a))) (q (q (w 0x1f2c3e387cd091e 0x94c2d187d70fba 0xd62af85b68067 0x1f1c0fd8495023e) (w 0x1f543ee87cb0e46 0x13c400680328077 0x6bc007805f09d2 0x8a2007c009003a)) (q (w 0x740d78009012e 0x74062800e803b 0x10c281400f8052 0xf2c04e401d80aa) (w 0x111c1ac807702aa 0x2ec11480430006 0x10c0178045053a 0x6bc04f801d0026))))) (q (q (q (q (w 0x4e0078009002e 0x1f1c619807900c1 0x1f543ee87cb0e46 0x762d18c7f0a06) (w 0x4c00b81af013e 0x4e006800f0012 0x4c00882ad005d 0xec3eb4011801e)) (q (w 0x5c00885a318fe 0x2c8c3c34011801a 0x1a1c00a832d0732 0x84003806f031a) (w 0x7408c8009005a 0x2400b81af013e 0x1e0078011001a 0x1f1c24a803503f5))) (q (q (w 0x1f543ee87cb0e46 0x5c2d18c7f0fae 0x46400680070016 0x3c01e80c50022) (w 0x18a003c0370012 0x28ec00c8045017e 0x9446981430782 0x6bc05680710aa2)) (q (w 0x2e0048017006e 0x2c0d484c91631 0xc00384ff002e 0x9c16140078012) (w 0xc02b804b0017 0x2422007c0070012 0xc04021806b127e 0x3c06e82bf005e)))) (q (q (q (w 0x1e416a81e90312 0x12c169804904a6 0xc02b82c9016e 0x2a007c0070012) (w 0x25ec292896b01ba 0x3c0b383330ca6 0x5c0d7807d09e2 0xb540f48189006e)) (q (w 0x12c024825300f2 0x15c00182c9016e 0x1a1a005c0070012 0x13ec03c82090112) (w 0xb540f48189005a 0x464025804904a6 0xb2405b800b00b2 0x2400380570006))) (q (q (w 0x254006813e801f 0x3c0b38209175e 0x624005811900b2 0x94c03c82d503d2) (w 0xb2405b804b0092 0x2400380570006 0x2c0a185508017 0xb4c164804b0092)) (q (w 0x24001800700ae 0x231c4a8801a8007 0x235c1c6864d09e2 0x3c4120400784ba) (w 0x2b04048840a8013 0x1f2c2d080b10f9a 0x1f7400f87d7001a 0x21c340400b8f8e))))))) (q (q (q (q (q (w 0x267c00b800b035e 0x168c3a28c830006 0x1e1f380068017 0x3e042859710e6) (w 0x244205800d1001 0x1df42948051089a 0x204c3b8880b1006 0x10c404284d30312)) (q (w 0x1e04280068023 0x160435c878f01b1 0x24a40028bf303ae 0x1fd44eb83e507c2) (w 0x26ec43a8aa30daa 0x974003878310ce 0x134c2d682b50022 0x88c4204007810a))) (q (q (w 0x210c429800d07ce 0x14c412e85a11096 0x1e0c48085000e 0x142c084970b95) (w 0x1fd42a2892907d2 0x1aa436a86f70ece 0x49423e40059546 0xdec52d81490ac2)) (q (w 0x34416804702a2 0x1fd41f482d50e12 0x1a6435486d50dee 0x333c002807f00f6) (w 0x20dc15a8831105e 0x20fc0c487fd0ab6 0x17c42d684d30eee 0x1c00181890ffa)))) (q (q (q (w 0x1e00b80030016 0x225443585290009 0xad40428c990b3e 0x1c03383a704ba) (w 0xc00581890b5a 0x3c3364005802e 0x140ad81890b1a 0x1c5a002c0030016)) (q (w 0x21f4219837b05aa 0x1e43780a310de 0x342c181b310bd 0x1bdc003878f0bc2) (w 0x228c3c8887d0d52 0x203412c825510de 0xcfa007c0030312 0x3442f81f10046))) (q (q (w 0x2a4c003869d12a2 0x5840af83110f1e 0x3c32b88d5065e 0x228c41c879110fa) (w 0x624406825910de 0x13c477400f8006 0x2a8c35480070023 0x20e43c88003001e)) (q (w 0x9dc0c4880d1146 0xc00580050e82 0x342c34005802e 0x1d4c3b185291856) (w 0x1d2400b875b0e9a 0x143ae800b0312 0x9e400c40058006 0xc6c16485510582))))) (q (q (q (q (w 0x5c0d78adf05a6 0x19a002c0050016 0x96404640078312 0x3e326869d0056) (w 0x37c0de81f70481 0x22009c0e10c46 0x96452b861d037a 0xac354865714aa)) (q (w 0x2a407082590026 0x3c457815f137e 0x2600788c7010a 0x2a8c35480110055) (w 0x21ac16a87130012 0x167c3c58877112a 0xe9c00b82b51932 0x2c0018005000e))) (q (q (w 0x3e0068862800f 0x11241ad858f0732 0x1e642f08433089a 0x584457869d110a) (w 0x341104011810a 0x21cc52a8010801b 0x584457864d1152 0x3a008c003010a)) (q (w 0x3dc008401381d6 0x95412c80090e36 0x6242c684d3056a 0x22a443988850f32) (w 0x192c00b85971136 0x25ac001800b000e 0x6242c68003010a 0xc2008c00b000e)))) (q (q (q (w 0xe200ac48f0936 0x2fac48d8951089a 0x3e00780850732 0x3bc0008023002a) (w 0x37454985f90bfe 0x1e6445484d30012 0xc15a889b110a 0x341ae40018152)) (q (w 0x21cc00085830622 0x4c0af40019152 0x21cc00180850002 0x3a000c0dd1152) (w 0x12b4226844906b6 0x1aa44548873001a 0x4406e80011546 0x192c2c680171136))) (q (w 0x1c0c485970b42 0x19b2000c0030016 0x1c0ad8001000e 0x40028bbc8003) (w 0xdc062800109ca 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h59 h72 h79 h92 h95 h97 h103 h112 h125 h126
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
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
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4069,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1051,Z2093,Z3456⟩,⟨⟨Z318,Z4147,Z318,Z318⟩,(R u72 Z1228 72),(R (R Z2302 u47 47) u61 61),Z3690⟩,⟨(R Z586 u28 28),Z1500,Z2679,Z3922⟩,⟨(R u72 Z820 72),(R u98 Z1828 98),Z2971,Z3998⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1095 18),(R u98 Z2151 98),Z3505⟩,⟨⟨(R u72 Z405 72),Z4163,(R u72 Z405 72),(R u72 Z405 72)⟩,Z1288,(R (R Z2376 u112 112) u126 126),Z3760⟩,⟨Z628,Z1538,(R u125 Z2735 125),Z3943⟩,⟨(R u82 Z902 82),Z1874,(R u63 (R u59 Z3030 59) 63),Z4017⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4114,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2205,Z3594⟩,⟨(R u65 Z446 65),(R u92 Z1375 92),Z2541,Z3808⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1669 1) 34),(R Z2804 u126 126),(R Z3962 u79 79)⟩,⟨Z950,(R u98 Z1937 98),(R u127 (R u125 Z3163 125) 127),Z4034⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,Z2242,Z3637⟩,⟨Z517,(R u92 Z1439 92),Z2624,Z3856⟩,⟨(R (R Z749 u31 31) u47 47),Z1770,(R u59 Z2915 59),(R Z3979 u79 79)⟩,⟨(R u82 Z999 82),Z2014,Z3328,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4073,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1059,Z2106,Z3463⟩,⟨⟨(R u72 Z332 72),(R Z4151 u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,Z1248,Z2329,Z3706⟩,⟨Z593,Z1504,Z2690,(R Z3928 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2989,Z4004⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4101 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R u98 Z2158 98),Z3521⟩,⟨⟨(R u1 Z417 1),(R Z4167 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),Z2453,Z3764⟩,⟨Z633,Z1606,Z2755,(R Z3949 u103 103)⟩,⟨(R u82 Z910 82),(R (R Z1901 u97 97) u103 103),(R u63 (R u59 Z3037 59) 63),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3604⟩,⟨(R u65 Z452 65),(R u92 Z1424 92),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z695,(R u34 Z1720 34),(R (R Z2883 u55 55) u64 64),(R Z3966 u79 79)⟩,⟨Z962,(R u98 Z1944 98),(R (R u125 Z3175 125) u126 126),Z4039⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4134 u112 112),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1213,Z2257,Z3644⟩,⟨Z529,(R u92 Z1444 92),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z780,(R (R Z1794 u97 97) u103 103),(R u59 Z2927 59),Z3983⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2025,Z3341,(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4077,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1071,Z2117,Z3488⟩,⟨⟨(R u72 Z392 72),Z4155,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1265,Z2333,Z3733⟩,⟨(R u92 Z605 92),Z1513,Z2700,Z3933⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R Z3013 u126 126),Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4106 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),Z2170,Z3542⟩,⟨(R u1 Z424 1),(R u92 (R u82 Z1328 82) 92),(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z643,(R (R Z1630 u31 31) u64 64),Z2776,Z3954⟩,⟨Z917,(R u34 Z1910 34),(R u59 Z3074 59),Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),Z2228,Z3616⟩,⟨Z486,(R u92 Z1428 92),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z720,(R u98 Z1737 98),(R (R Z2906 u119 119) u128 128),(R Z3971 u79 79)⟩,⟨Z967,Z1955,(R (R Z3201 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4138 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1217,(R Z2275 u112 112),Z3663⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),Z2647,Z3875⟩,⟨Z787,(R u34 Z1802 34),Z2946,Z3987⟩,⟨Z1027,(R u72 Z2056 72),Z3405,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1077 18),(R u34 Z2131 34),Z3495⟩,⟨⟨(R u72 Z401 72),Z4159,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1277,Z2343,Z3741⟩,⟨Z618,Z1528,(R (R Z2724 u55 55) u61 61),Z3937⟩,⟨(R u18 Z890 18),Z1866,(R u63 (R u59 Z3023 59) 63),Z4013⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4110 u103 103),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1129,(R u59 Z2184 59),Z3561⟩,⟨(R u65 Z437 65),(R u59 Z1357 59),Z2525,Z3800⟩,⟨Z653,(R (R Z1656 u95 95) u128 128),Z2789,Z3958⟩,⟨Z935,(R u34 Z1918 34),(R u92 Z3117 92),Z4030⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4126,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,Z2235,Z3620⟩,⟨Z498,(R u92 Z1433 92),(R u59 Z2603 59),Z3849⟩,⟨Z726,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2910 u119 119) u128 128),(R Z3975 u79 79)⟩,⟨(R u18 Z982 18),(R (R Z1983 u47 47) u55 55),Z3321,Z4047⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,(R u72 Z1224 72),Z2294,Z3682⟩,⟨Z554,(R u125 Z1482 125),Z2666,Z3881⟩,⟨Z796,(R u34 Z1813 34),Z2958,(R Z3994 u103 103)⟩,⟨Z1043,Z2076,Z3428,(R Z4064 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4070 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,Z2094,Z3458⟩,⟨⟨Z319,Z4148,Z319,Z319⟩,Z1235,Z2309,Z3697⟩,⟨(R Z588 u28 28),Z1501,Z2680,Z3923⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1829 98),Z2972,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u98 Z2152 98),Z3506⟩,⟨⟨Z406,(R Z4164 u126 126),Z406,Z406⟩,(R u18 Z1293 18),(R (R Z2378 u112 112) u126 126),Z3761⟩,⟨Z630,Z1540,(R u125 Z2744 125),Z3944⟩,⟨(R u82 Z903 82),Z1877,(R u63 (R u59 Z3031 59) 63),Z4018⟩⟩,⟨⟨⟨Z194,(R Z4115 u112 112),Z194,Z194⟩,Z1156,Z2211,Z3595⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨(R Z668 u79 79),(R u34 Z1714 34),Z2859,(R Z3963 u79 79)⟩,⟨Z952,(R u98 Z1938 98),(R u127 (R u125 Z3164 125) 127),Z4035⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4131,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2247,Z3639⟩,⟨Z518,(R u92 Z1440 92),Z2630,Z3857⟩,⟨(R (R Z750 u31 31) u47 47),Z1780,(R u59 Z2916 59),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z1000 82),Z2016,Z3335,(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,(R Z2111 u97 97),Z3464⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4152 u126 126),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1254,Z2330,Z3725⟩,⟨(R u92 Z594 92),Z1507,Z2691,Z3929⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2994,Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4103 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),(R u98 Z2160 98),Z3536⟩,⟨(R u1 Z420 1),(R Z1311 u28 28),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z634,Z1620,Z2761,Z3950⟩,⟨(R u82 Z912 82),(R (R Z1904 u97 97) u103 103),(R u59 Z3042 59),Z4023⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4119,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1178 u119 119),(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z455,(R u92 Z1425 92),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z711,(R u34 (R Z1729 u2 2) 34),(R (R Z2884 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z963,(R u98 Z1948 98),(R (R Z3198 u61 61) u64 64),Z4040⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4135 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,(R u72 Z1214 72),Z2258,Z3651⟩,⟨Z530,(R u92 Z1446 92),(R Z2644 u123 123),Z3868⟩,⟨Z781,(R (R Z1795 u97 97) u103 103),(R u59 Z2928 59),Z3984⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2028,Z3351,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,(R u34 Z2119 34),Z3489⟩,⟨⟨(R u72 Z395 72),Z4156,(R u72 Z395 72),(R u72 Z395 72)⟩,Z1267,Z2335,Z3735⟩,⟨Z606,Z1515,Z2710,Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R Z3016 u126 126),Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4107 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),(R u59 Z2173 59),Z3543⟩,⟨(R u1 Z426 1),(R u92 (R u82 Z1329 82) 92),(R Z2461 u64 64),Z3793⟩,⟨Z650,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2778,Z3955⟩,⟨Z922,(R u34 Z1911 34),(R u59 Z3079 59),Z4027⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4123 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1182,Z2229,Z3617⟩,⟨Z489,(R u92 Z1429 92),Z2594,Z3831⟩,⟨Z721,(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),(R (R Z3972 u79 79) u112 112)⟩,⟨Z970,Z1962,Z3317,Z4044⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4139 u112 112),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u72 Z1218 72),Z2276,Z3665⟩,⟨Z542,(R (R Z1470 u31 31) u61 61),Z2653,Z3877⟩,⟨Z789,(R u34 Z1803 34),(R u125 Z2955 125),Z3988⟩,⟨Z1032,(R (R Z2058 u103 103) u112 112),Z3422,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4085 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),(R u34 Z2137 34),Z3496⟩,⟨⟨(R u72 Z402 72),Z4160,(R u72 Z402 72),(R u72 Z402 72)⟩,Z1282,Z2345,Z3756⟩,⟨Z620,Z1529,(R (R Z2726 u55 55) u61 61),Z3938⟩,⟨(R u18 Z891 18),Z1867,(R u63 (R u59 Z3024 59) 63),Z4014⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4111 u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,(R (R Z1151 u31 31) u55 55),(R u59 Z2186 59),Z3568⟩,⟨(R u65 Z440 65),(R u59 Z1361 59),(R Z2537 u97 97),Z3801⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),Z2795,Z3959⟩,⟨Z936,(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4127,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1189,Z2236,Z3632⟩,⟨(R Z509 u66 66),(R u92 Z1436 92),(R u59 Z2608 59),Z3850⟩,⟨Z735,Z1746,(R Z2911 u128 128),(R Z3976 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),Z3323,Z4048⟩⟩,⟨⟨⟨Z314,Z4144,Z314,Z314⟩,(R u72 Z1225 72),(R (R Z2297 u47 47) u61 61),Z3684⟩,⟨Z558,(R u125 Z1491 125),Z2670,Z3918⟩,⟨(R u72 Z814 72),Z1824,(R Z2962 u123 123),Z3995⟩,⟨Z1044,Z2083,Z3434,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4071,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1053,Z2102,Z3460⟩,⟨⟨Z320,Z4149,Z320,Z320⟩,Z1236,(R u125 Z2319 125),Z3703⟩,⟨(R Z590 u28 28),Z1502,Z2681,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z2977,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4097,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3517⟩,⟨⟨(R u1 Z408 1),Z4165,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),(R (R Z2379 u112 112) u126 126),Z3762⟩,⟨Z631,(R Z1548 u126 126),(R Z2749 u119 119),Z3945⟩,⟨(R u82 Z906 82),Z1887,(R u63 (R u59 Z3035 59) 63),Z4019⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4116,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1167,(R (R Z2217 u111 111) u123 123),Z3596⟩,⟨(R u65 Z449 65),(R u92 Z1421 92),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨(R Z670 u79 79),(R u34 Z1715 34),(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z960,(R u98 Z1942 98),(R u127 (R u125 Z3165 125) 127),Z4036⟩⟩,⟨⟨⟨Z244,(R Z4132 u126 126),Z244,Z244⟩,(R u72 Z1211 72),Z2252,Z3641⟩,⟨Z519,(R u92 Z1441 92),Z2636,Z3860⟩,⟨Z777,Z1781,Z2922,Z3981⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2017,Z3337,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,(R Z2112 u97 97),Z3465⟩,⟨⟨(R u72 Z381 72),Z4153,(R u72 Z381 72),(R u72 Z381 72)⟩,Z1259,Z2331,Z3726⟩,⟨(R u92 Z597 92),Z1509,Z2697,Z3930⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2995,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4104 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1114 82),(R u98 Z2163 98),Z3538⟩,⟨(R u1 Z421 1),(R u92 (R u82 Z1316 82) 92),(R (R Z2458 u47 47) u64 64),Z3767⟩,⟨Z637,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2767,Z3951⟩,⟨(R u82 Z914 82),Z1905,Z3071,Z4024⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1179 u95 95) u119 119),Z2223,Z3614⟩,⟨Z459,(R u92 Z1426 92),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z718,(R u98 Z1735 98),Z2897,(R (R Z3969 u79 79) u103 103)⟩,⟨Z964,(R u98 Z1949 98),(R (R Z3199 u61 61) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z281,(R Z4136 u112 112),Z281,Z281⟩,Z1215,Z2259,Z3654⟩,⟨Z531,Z1447,(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨Z783,Z1799,(R u125 Z2943 125),Z3985⟩,⟨(R u82 Z1012 82),(R Z2034 u8 8),Z3359,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4079 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1074,(R u34 Z2125 34),Z3491⟩,⟨⟨(R u72 Z399 72),(R Z4157 u126 126),(R u72 Z399 72),(R u72 Z399 72)⟩,Z1273,Z2339,Z3738⟩,⟨(R u92 Z607 92),Z1516,(R (R Z2721 u55 55) u61 61),Z3935⟩,⟨(R u18 Z886 18),Z1854,(R Z3017 u126 126),Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R u59 Z2178 59),Z3553⟩,⟨Z429,Z1341,Z2488,Z3794⟩,⟨Z651,(R u92 Z1644 92),Z2782,Z3956⟩,⟨Z924,(R u34 Z1916 34),Z3085,Z4028⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4124 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1184,Z2230,Z3618⟩,⟨Z491,(R u92 Z1430 92),(R u59 Z2596 59),Z3832⟩,⟨Z722,(R u98 Z1740 98),(R Z2908 u119 119),(R Z3973 u79 79)⟩,⟨(R u18 Z971 18),(R (R Z1979 u47 47) u55 55),Z3318,Z4045⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z4140 u112 112) u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u72 Z1222 72),Z2283,Z3670⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),Z2654,Z3878⟩,⟨Z790,(R u34 Z1810 34),(R u125 Z2956 125),Z3991⟩,⟨Z1038,Z2064,Z3424,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),(R u98 Z2145 98),Z3498⟩,⟨⟨(R u72 Z403 72),(R Z4161 u126 126),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1285,Z2362,Z3758⟩,⟨Z621,Z1532,(R u125 Z2731 125),(R Z3939 u126 126)⟩,⟨(R u18 Z894 18),Z1868,(R u63 (R u59 Z3025 59) 63),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4112 u103 103),(R u72 Z184 72),(R u72 Z184 72)⟩,(R (R Z1153 u31 31) u55 55),(R u59 Z2190 59),Z3589⟩,⟨(R u65 Z441 65),(R u92 Z1369 92),(R Z2538 u97 97),Z3803⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R Z2800 u126 126),(R Z3960 u126 126)⟩,⟨Z941,(R u34 Z1924 34),(R u127 (R u125 Z3161 125) 127),Z4032⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4128,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,Z2240,Z3633⟩,⟨Z512,(R u92 Z1437 92),(R u59 Z2614 59),Z3852⟩,⟨(R (R Z747 u31 31) u47 47),Z1753,Z2912,(R Z3977 u79 79)⟩,⟨(R u82 Z997 82),Z2011,Z3325,(R Z4049 u126 126)⟩⟩,⟨⟨⟨Z315,Z4145,Z315,Z315⟩,Z1226,(R (R Z2299 u47 47) u61 61),Z3686⟩,⟨(R Z559 u79 79),(R u125 Z1493 125),Z2671,(R Z3919 u79 79)⟩,⟨Z815,(R u98 Z1826 98),Z2965,Z3996⟩,⟨Z1046,Z2088,Z3439,(R Z4067 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4072,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,Z2103,Z3462⟩,⟨⟨(R u72 Z329 72),Z4150,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1247,(R Z2324 u111 111),Z3704⟩,⟨(R Z591 u28 28),Z1503,Z2682,Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z2978,Z4003⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R u98 Z2157 98),Z3519⟩,⟨⟨(R u1 Z411 1),(R Z4166 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1305 18),Z2446,Z3763⟩,⟨Z632,(R Z1551 u126 126),Z2753,Z3946⟩,⟨(R u82 Z909 82),(R (R Z1900 u97 97) u103 103),(R u63 (R u59 Z3036 59) 63),Z4020⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4117,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3602⟩,⟨(R u65 Z450 65),(R u92 Z1423 92),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z694,(R u34 Z1716 34),(R (R Z2881 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨Z961,(R u98 Z1943 98),(R u127 (R u125 Z3166 125) 127),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z4133 u112 112),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1212,Z2253,Z3642⟩,⟨Z524,(R u92 Z1442 92),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z778,Z1792,(R u59 Z2926 59),Z3982⟩,⟨(R u82 Z1009 82),Z2019,Z3339,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,(R Z2115 u97 97),Z3467⟩,⟨⟨(R u72 Z388 72),Z4154,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1262,Z2332,Z3729⟩,⟨(R u92 Z601 92),Z1510,Z2699,(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z3007,Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4105 u103 103) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2166,Z3540⟩,⟨(R u1 Z423 1),(R u92 (R u82 Z1325 82) 92),(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z638,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2768,(R Z3952 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R u59 Z3073 59),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1180 u95 95) u119 119),Z2224,Z3615⟩,⟨Z462,(R u92 Z1427 92),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z719,(R u98 Z1736 98),Z2898,(R Z3970 u79 79)⟩,⟨Z966,(R u98 Z1950 98),(R (R Z3200 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z283,(R Z4137 u112 112),Z283,Z283⟩,(R u72 Z1216 72),Z2265,Z3661⟩,⟨Z536,Z1455,(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨Z784,(R u34 Z1801 34),(R u125 Z2944 125),Z3986⟩,⟨Z1023,(R u72 Z2053 72),Z3375,Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,Z1076,(R u34 Z2128 34),Z3493⟩,⟨⟨(R u72 Z400 72),Z4158,(R u72 Z400 72),(R u72 Z400 72)⟩,Z1274,Z2341,Z3739⟩,⟨Z613,Z1525,(R (R Z2722 u55 55) u61 61),Z3936⟩,⟨(R u18 Z887 18),Z1860,(R u63 (R u59 Z3019 59) 63),Z4012⟩⟩,⟨⟨⟨Z150,(R Z4109 u103 103),Z150,Z150⟩,Z1126,(R u59 Z2180 59),Z3560⟩,⟨(R u65 Z434 65),(R u59 Z1356 59),Z2512,Z3799⟩,⟨Z652,(R u92 Z1649 92),Z2783,Z3957⟩,⟨Z934,(R u34 Z1917 34),(R (R Z3097 u28 28) u64 64),Z4029⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4125,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1186,Z2233,Z3619⟩,⟨Z497,(R u92 Z1432 92),(R u59 Z2602 59),Z3848⟩,⟨Z723,(R u98 Z1742 98),(R (R Z2909 u119 119) u128 128),(R Z3974 u79 79)⟩,⟨(R u18 Z974 18),(R (R Z1982 u47 47) u55 55),Z3319,Z4046⟩⟩,⟨⟨⟨Z293,Z4141,Z293,Z293⟩,Z1223,Z2285,Z3680⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),Z2665,Z3879⟩,⟨Z793,(R u34 Z1811 34),(R u125 Z2957 125),(R Z3993 u103 103)⟩,⟨Z1039,Z2070,Z3427,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R u98 Z2148 98),Z3500⟩,⟨⟨(R u72 Z404 72),Z4162,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1286,Z2364,Z3759⟩,⟨Z622,Z1534,Z2733,(R Z3940 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,(R u63 (R u59 Z3029 59) 63),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4113 u103 103) u126 126),(R u72 Z185 72),(R u72 Z185 72)⟩,(R (R Z1154 u31 31) u55 55),Z2198,Z3591⟩,⟨(R u65 Z443 65),(R u92 Z1370 92),(R Z2539 u97 97),Z3806⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1668 1) 34),(R Z2801 u126 126),(R Z3961 u79 79)⟩,⟨Z948,(R u98 Z1932 98),(R u127 (R u125 Z3162 125) 127),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z2241,Z3635⟩,⟨Z513,(R u92 Z1438 92),Z2623,Z3854⟩,⟨(R (R Z748 u31 31) u47 47),Z1765,(R u59 Z2914 59),(R Z3978 u79 79)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2013,Z3327,Z4050⟩⟩,⟨⟨⟨Z317,Z4146,Z317,Z317⟩,(R u72 Z1227 72),(R (R Z2300 u47 47) u61 61),Z3688⟩,⟨Z565,(R Z1494 u95 95),Z2678,Z3921⟩,⟨(R u72 Z817 72),(R u98 Z1827 98),Z2966,Z3997⟩,⟨Z1048,Z2091,Z3447,Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
