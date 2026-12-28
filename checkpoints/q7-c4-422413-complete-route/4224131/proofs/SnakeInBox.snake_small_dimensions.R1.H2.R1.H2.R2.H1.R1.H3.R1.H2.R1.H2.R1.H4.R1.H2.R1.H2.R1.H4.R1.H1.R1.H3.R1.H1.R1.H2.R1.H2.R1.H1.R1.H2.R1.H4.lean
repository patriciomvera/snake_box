import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2577180 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16913031292) (lf 90119) (lf 90119)) (lf 8707709976289488486540) (lf 14564368595) (lf 3440927)) (node (lf 14161240211) (lf 3825655847) (lf 68725718605853) (lf 3539297)) (node (lf 120407194837147) (lf 106115557138589) (lf 8855486620552901755048) (lf 119857237147676)) (node (lf 1417379) (lf 58829979607051) (lf 134706483601589) (lf 128654538260526))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 119311441748167) (lf 3408175)) (node (lf 30238650327047) (lf 35737953542169) (lf 139103053717661) (lf 3375473)) (node (lf 1279072875734867994) (lf 106115557105825) (lf 68727060930667) (lf 119857371365406)) (node (lf 100616656707719) (lf 14832738507) (lf 16376463576) (lf 131953610063926))) (node (node (node (lf 7453250302387237781643) (lf 131956428636256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816619602099) (lf 123709622509769) (lf 3408193)) (node (lf 118209782210711) (lf 12953526425) (lf 106994141352965631956762658) (lf 3539325)) (node (lf 88521357615247) (lf 696387) (lf 202317723697256) (lf 1597603)) (node (lf 15637815465) (lf 7583948877) (lf 1135040162709586106) (lf 138550948364346))) (node (node (node (lf 927837191354310794) (lf 138553901154406) (lf 927837191354310794) (lf 927837191354310794)) (lf 7852204085) (lf 1558296054712582170) (lf 3162451)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 128108608643239) (lf 15369175064)) (node (lf 123708011454617) (lf 127007486189767) (lf 16443662547) (lf 16241279011)) (node (lf 129204361715851) (lf 118211795902611) (lf 3187075) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 13825253454) (lf 1204359) (lf 1204359)) (lf 20267261990) (lf 14832836821) (lf 3178789)) (node (lf 29139004497941) (lf 3691307031) (lf 68725718556701) (lf 3178857)) (node (lf 120407060603019) (lf 139101174472861) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 1876137) (lf 129206509478091) (lf 9298262528114529304756) (lf 102266795671606))) (node (node (node (lf 204807) (lf 123159932829786) (lf 204807) (lf 204807)) (lf 132504104607917) (lf 118761685926086) (lf 3162419)) (node (lf 118207768879251) (lf 101717107974297) (lf 9298167940976811278492) (lf 3539313)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 110016824881924623227781164) (lf 126454441230366)) (node (lf 127005338427527) (lf 14832738445) (lf 15571026104) (lf 12482797626))) (node (node (node (lf 112711552966797) (lf 15436914790) (lf 112711552966797) (lf 112711552966797)) (lf 102816619585683) (lf 14564384921) (lf 3522881)) (node (lf 7896026202252887867526) (lf 33539064422427) (lf 8929278099347788546210) (lf 10200834072)) (node (lf 87971601793166) (lf 1745091) (lf 16175169712) (lf 14362632278)) (node (lf 58827026571307) (lf 7584096333) (lf 1711436585662906428) (lf 117660629778496))) (node (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 14832853203) (lf 3539287)) (node (lf 32437673631771) (lf 68723570860085) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 1008911880453062808) (lf 127007486173319) (lf 134706483585203) (lf 100067235512366)) (node (lf 1417261) (lf 133605092909203) (lf 3416479) (lf 15033172035)))) (node (node (node (node (lf 1335435) (lf 131955220676686) (lf 1335435) (lf 1335435)) (lf 97318524477583) (lf 14832803989) (lf 3326245)) (node (lf 954862087519248530) (lf 100617327796375) (lf 123709890977949) (lf 3391851)) (node (lf 120407194820747) (lf 1581121) (lf 15906726091) (lf 95668115193886)) (node (lf 1026919682631073954) (lf 129206509461643) (lf 843863) (lf 113261912113206))) (node (node (node (lf 11476770955) (lf 128657491050586) (lf 11476770955) (lf 11476770955)) (lf 1080969475564880044) (lf 1777753) (lf 3211577)) (node (lf 100615582834823) (lf 12953526455) (lf 193520556802136) (lf 3252619)) (node (lf 8117414157133615890572) (lf 614467) (lf 139104396091597) (lf 138549069316126)) (node (lf 8486322021408760414342) (lf 183623744045126) (lf 2072795) (lf 119859250413626))) (node (node (node (lf 113811198697611) (lf 16108003440) (lf 113811198697611) (lf 113811198697611)) (lf 8929043885775664726162) (lf 123709622395033) (lf 3260741)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 958565) (lf 102264782405656)) (node (lf 106113677910173) (lf 1745101) (lf 7852679267) (lf 15033720928)) (node (lf 58827026554891) (lf 1728595) (lf 16980549853) (lf 15369502784))) (node (node (lf 5570453523) (lf 12416622741) (lf 990912328639266970) (lf 3473755)) (node (lf 32437673615379) (lf 68723839311917) (lf 1621353597059760168) (lf 95667980976156)) (node (lf 811043) (lf 8486466154191170060422) (lf 133605898215603) (lf 13087653934)) (node (lf 11879686315) (lf 8929206032956583854226) (lf 3383707) (lf 15436636262)))) (node (node (node (node (lf 873787397950750854) (lf 123159664394326) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688270) (lf 5973401623) (lf 3162411)) (node (lf 30238650343447) (lf 101167352037526) (lf 123709890928797) (lf 3539307)) (node (lf 8043618172539944263818) (lf 21475369020) (lf 129207851638955) (lf 10603749406)) (node (lf 56628540203047) (lf 630859) (lf 16443580633) (lf 12214640694))) (node (node (node (lf 13624270987) (lf 15033213024) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 53332287332377) (lf 3506491)) (node (lf 118208171532435) (lf 12953526453) (lf 15101296800) (lf 3219847)) (node (lf 157232243359766) (lf 1663171) (lf 9298240007368016167116) (lf 12482723875)) (node (lf 11879653543) (lf 13893189774) (lf 1990843) (lf 126456320278586))) (node (node (node (lf 113811198828687) (lf 16913309820) (lf 113811198828687) (lf 113811198828687)) (lf 3825639475) (lf 1794139) (lf 3342667)) (node (lf 119307817394325) (lf 12550824091) (lf 2007269) (lf 117657945423896)) (node (lf 123708011454623) (lf 1630279) (lf 7718330451) (lf 15704342563)) (node (lf 129204361732267) (lf 50033618214931) (lf 139104664527037) (lf 133053792796736))) (node (node (lf 10403111059) (lf 16443154581) (lf 68725987057755) (lf 3375457)) (node (lf 50031738707987) (lf 106115557187741) (lf 15638257865) (lf 10469531676)) (node (lf 1859747) (lf 127557845983430) (lf 13724904574675183108148) (lf 123156980039726)) (node (lf 11879686285) (lf 5704933397) (lf 3490077) (lf 16107724912))))) (node (node (node (node (node (lf 548871) (lf 117661569302606) (lf 548871) (lf 548871)) (lf 1433647) (lf 14832804051) (lf 3473695)) (node (lf 14161436819) (lf 3825655831) (lf 68725987057749) (lf 3162467)) (node (lf 102814874558611) (lf 139101174472885) (lf 1925227) (lf 123155772080156)) (node (lf 1482915) (lf 99740291179273090748661770) (lf 16980549845) (lf 131953073193006))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 119311441748119) (lf 3457327)) (node (lf 47832447049751) (lf 35737953443865) (lf 139103053652125) (lf 3408241)) (node (lf 121506840682651) (lf 106115288670369) (lf 62129722712109) (lf 123155906297886)) (node (lf 127005875314855) (lf 15906480331) (lf 16376463544) (lf 133053121708086))) (node (node (node (lf 95118293049483) (lf 133055940280416) (lf 95118293049483) (lf 95118293049483)) (lf 100617462112403) (lf 15101272279) (lf 3440961)) (node (lf 118209782145159) (lf 12416524441) (lf 133606435250403) (lf 3383707)) (node (lf 88521357582479) (lf 1459221260487196738) (lf 132507057856689) (lf 13825064995)) (node (lf 15637881001) (lf 7584096335) (lf 2072701) (lf 12885450816))) (node (node (node (lf 927837191354310790) (lf 131957099724906) (lf 927837191354310790) (lf 927837191354310790)) (lf 7852236853) (lf 12765561280206010400794) (lf 3293523)) (node (lf 972878684850667668) (lf 35738222026797) (lf 128108608413863) (lf 126454038577176)) (node (lf 864779649745649816) (lf 127008023060679) (lf 16443662515) (lf 16241680498)) (node (lf 8633913991695816810658) (lf 133604958691475) (lf 3293443) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 15369617486) (lf 1335431) (lf 1335431)) (lf 166029410254886) (lf 16443449557) (lf 3195173)) (node (lf 99516339626131) (lf 101717107957927) (lf 123709890978005) (lf 3211625)) (node (lf 102815008776339) (lf 139100905906333) (lf 1630362445917274154) (lf 133051376877596)) (node (lf 1482925) (lf 113813212455051) (lf 942183) (lf 105565330604086))) (node (node (node (lf 1138699) (lf 14630559834) (lf 1138699) (lf 1138699)) (lf 132504104607913) (lf 118761685926038) (lf 3277107)) (node (lf 87421443301511) (lf 12416639157) (lf 9298154428528259072156) (lf 3309941)) (node (lf 8117414157133615939732) (lf 106115221553312) (lf 139104396091627) (lf 128653464518686)) (node (lf 127005875298439) (lf 15906480269) (lf 134155989614776) (lf 13087752250))) (node (node (node (lf 112161729912970) (lf 15704342629) (lf 112161729912970) (lf 112161729912970)) (lf 133603213631667) (lf 15101272277) (lf 3547567)) (node (lf 7896026205551422750854) (lf 1414163272303001642) (lf 827491) (lf 10939990040)) (node (lf 87971601760398) (lf 1679561) (lf 16175136944) (lf 14630469667)) (node (lf 58827831877675) (lf 794701) (lf 1711436585126035516) (lf 119859653066816))) (node (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 12148170901) (lf 14832853195) (lf 3277145)) (node (lf 50029859676187) (lf 68723570860077) (lf 127558852591782) (lf 138548666662936)) (node (lf 319523) (lf 127008023044231) (lf 16309313747) (lf 102266258800686)) (node (lf 4094009387) (lf 8929206034056162730178) (lf 3482023) (lf 15033983072)))) (node (node (node (node (lf 1597579) (lf 133054732320846) (lf 1597579) (lf 1597579)) (lf 96218744414351) (lf 16443416725) (lf 3162407)) (node (lf 1237015) (lf 101167352135846) (lf 121510733455517) (lf 3441003)) (node (lf 120409073901723) (lf 175926223011896) (lf 15906726059) (lf 100066161770526)) (node (lf 1368103) (lf 8634058124478226456770) (lf 843831) (lf 117659958689846))) (node (node (node (lf 13624254603) (lf 131956025983066) (lf 13624254603) (lf 13624254603)) (lf 1080969475564880040) (lf 53332287348821) (lf 3359035)) (node (lf 118207768879239) (lf 12416639145) (lf 123709890961569) (lf 3309943)) (node (lf 1302559) (lf 680003) (lf 139104396091565) (lf 11678277678)) (node (lf 3825541159) (lf 113813078204559) (lf 2072763) (lf 123157785346106))) (node (node (node (lf 96217938911367) (lf 16241279077) (lf 96217938911367) (lf 96217938911367)) (lf 8929061900174174208146) (lf 15101272217) (lf 3293509)) (node (lf 101715094462613) (lf 103916399648939) (lf 1876195) (lf 105563317338136)) (node (lf 123705863954589) (lf 1876173) (lf 7852679251) (lf 1876131)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 16980549821) (lf 126456722931776))) (node (node (lf 10134659219) (lf 16443187381) (lf 1810525) (lf 3490139)) (node (lf 32437673615371) (lf 68723839311901) (lf 16175145191) (lf 100066027552796)) (node (lf 1368227) (lf 14564270279) (lf 1099011914909499570) (lf 113261375242286)) (node (lf 12684992683) (lf 8929206034056095482002) (lf 3424537) (lf 15704342595)))) (node (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 5839151175) (lf 3244331)) (node (lf 47830836387863) (lf 100617260679318) (lf 139103322218701) (lf 3309933)) (node (lf 8043618171440365453450) (lf 21475369016) (lf 15772246187) (lf 13087522846)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 16443580601) (lf 15369420854))) (node (node (node (lf 11476885643) (lf 15369764960) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 1549287205854937112) (lf 3522875)) (node (lf 118209782145171) (lf 12416622745) (lf 15101264032) (lf 3375485)) (node (lf 19193389082) (lf 1728707) (lf 9298240007368016167084) (lf 12483584058)) (node (lf 12416524455) (lf 13893157006) (lf 1925339) (lf 128655343566906))) (node (node (node (lf 783713206178758790) (lf 128658296356966) (lf 783713206178758790) (lf 783713206178758790)) (lf 3557187605) (lf 51133398278219) (lf 3359055)) (node (lf 119309428072601) (lf 12550758555) (lf 1892455) (lf 119856968712216)) (node (lf 106113677893785) (lf 56630687948871) (lf 7718330419) (lf 15704809578)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 139104664395965) (lf 138551351017536))) (node (node (lf 12013723795) (lf 9002857885867424759956) (lf 53332555816989) (lf 3408225)) (node (lf 87421711769747) (lf 139101174472891) (lf 15638257833) (lf 13087506460)) (node (lf 368681) (lf 1663051) (lf 16980549875) (lf 11677769774)) (node (lf 15906250925) (lf 7852466261) (lf 3522845) (lf 16241279043))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119860592590926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 166029410254886) (lf 16443416787) (lf 3490079)) (node (lf 1220629) (lf 3691405351) (lf 68725987057741) (lf 3260771)) (node (lf 120407060603027) (lf 106115557073053) (lf 59930564976683) (lf 126454307012636)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 16980549813) (lf 133052584837166))) (node (node (node (lf 13355901063) (lf 133055269191766) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 119311441649815) (lf 3506479)) (node (lf 87421443301523) (lf 11511025036863824265240) (lf 9298167940976811344076) (lf 3457393)) (node (lf 121506840682645) (lf 106115490054320) (lf 68726792478765) (lf 10604027934)) (node (lf 100617059360903) (lf 13758980237) (lf 16376332472) (lf 138550679928886))) (node (node (node (lf 112710479093899) (lf 138553498501216) (lf 112710479093899) (lf 112710479093899)) (lf 133602945179827) (lf 123709622509721) (lf 3473729)) (node (lf 6715326495144419672198) (lf 7084382990303170461848) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 87421577519247) (lf 1646787) (lf 16175169768) (lf 13825761358)) (node (lf 1400875) (lf 794703) (lf 1711436585663037532) (lf 13087801408))) (node (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 7852171285) (lf 1558295504352788506) (lf 3359063)) (node (lf 972878685320454294) (lf 35738222026781) (lf 127558852821190) (lf 128653061865496)) (node (lf 1008894837821505688) (lf 127008023109831) (lf 134706483716307) (lf 16912449571)) (node (lf 8633859947400709554314) (lf 133605361377491) (lf 3326211) (lf 14630469699)))) (node (node (node (node (lf 1597575) (lf 126457662455886) (lf 1597575) (lf 1597575)) (lf 97318524510375) (lf 14564368533) (lf 3227941)) (node (lf 954848893111279762) (lf 101717107957911) (lf 123709890977997) (lf 3342697)) (node (lf 120407194820755) (lf 9298023808194401697964) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 1876141) (lf 129207314800843) (lf 942167) (lf 12214362166))) (node (node (node (lf 2885902347) (lf 15369715802) (lf 2885902347) (lf 2885902347)) (lf 864788446912544936) (lf 118761685827734) (lf 3309875)) (node (lf 100615985504407) (lf 106115288719529) (lf 1843297) (lf 3342709)) (node (lf 8117414157133615939724) (lf 1597507) (lf 132507057873101) (lf 131951999451166)) (node (lf 6715398561535624495238) (lf 1062970472097464460) (lf 2072819) (lf 113262180548666))) (node (node (node (lf 96217938911371) (lf 15705350250) (lf 96217938911371) (lf 96217938911371)) (lf 133602945163411) (lf 14564368537) (lf 3178821)) (node (lf 1253401) (lf 1414163272303001626) (lf 860261) (lf 95667712540696)) (node (lf 87421510402190) (lf 1745097) (lf 132506990739632) (lf 14631067738)) (node (lf 32438747488267) (lf 925773) (lf 14020088509751603462204) (lf 123158187999296))) (node (node (node (lf 5570224147) (lf 138554706460786) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 14698569931) (lf 3359067)) (node (lf 50029725442067) (lf 68723570860061) (lf 127008761233574) (lf 86871887822876)) (node (lf 352291) (lf 7896134315035445444742) (lf 16309313715) (lf 105564793733166)) (node (lf 7315234859) (lf 8043744303020015894674) (lf 3514795) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 138552290541646) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 1761367) (lf 3211559)) (node (lf 17044108140563) (lf 101167352135830) (lf 121510733389981) (lf 3457387)) (node (lf 8043492070650799079562) (lf 175926223011896) (lf 130307900137643) (lf 102265185058846)) (node (lf 30239724216359) (lf 8634058123378647646346) (lf 712759) (lf 119858981978166))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 1080969475564863656) (lf 48934106603545) (lf 3391803)) (node (lf 118209782161559) (lf 12416639129) (lf 15101296856) (lf 3449251)) (node (lf 157232243359766) (lf 811075) (lf 132507057627309) (lf 12214255651)) (node (lf 7046766631) (lf 13893189830) (lf 1990891) (lf 12483076154))) (node (node (node (lf 113810124955783) (lf 16242221170) (lf 113810124955783) (lf 113810124955783)) (lf 8929061901273685835922) (lf 14564270233) (lf 3342661)) (node (lf 101715631349911) (lf 12685107379) (lf 1908965) (lf 13087473688)) (node (lf 106113677910169) (lf 1876181) (lf 7852679219) (lf 15435874339)) (node (lf 102816082665643) (lf 63228026200147) (lf 16980484317) (lf 128655746220096))) (node (node (lf 10403094675) (lf 12685058197) (lf 53332555817045) (lf 3539291)) (node (lf 50029859659787) (lf 106115557187765) (lf 132506789404873) (lf 102265050841116)) (node (lf 1400995) (lf 15638012103) (lf 2007157) (lf 117659421818926)) (node (lf 15906218155) (lf 5973385299) (lf 3375389) (lf 15705071722)))) (node (node (node (node (lf 10134610055) (lf 15369683030) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 5839151127) (lf 3309867)) (node (lf 47832447000599) (lf 1515577) (lf 123709890863261) (lf 3342701)) (node (lf 8043618172539877081226) (lf 175926223011896) (lf 1062978719843958954) (lf 113260301500446)) (node (lf 100617059377319) (lf 761933) (lf 16443449529) (lf 126456051843126))) (node (node (node (lf 13624369291) (lf 126458870415456) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 123709622509781) (lf 3350935)) (node (lf 100615985488007) (lf 106115288604825) (lf 123709823844512) (lf 3391869)) (node (lf 19193389078) (lf 1859779) (lf 9298226494919463764140) (lf 12886237248)) (node (lf 15637749927) (lf 113813011087502) (lf 1925307) (lf 131953878499386))) (node (node (node (lf 927828394254614662) (lf 131956831289446) (lf 927828394254614662) (lf 927828394254614662)) (lf 7852171315) (lf 1558296054712647754) (lf 3457359)) (node (lf 828750302635278484) (lf 846779546229620890) (lf 7047274535) (lf 123155503644696)) (node (lf 123705863938201) (lf 47834057990151) (lf 7718199347) (lf 16107044899)) (node (lf 102816082649227) (lf 120410953392339) (lf 1139544861982818492) (lf 13825065027))) (node (node (lf 14161207443) (lf 1499191) (lf 68725718605909) (lf 3490145)) (node (lf 87421711769739) (lf 103916399665309) (lf 16175145161) (lf 113260167282716)) (node (lf 434221) (lf 58829979623499) (lf 16443662549) (lf 15369355310)) (node (lf 12684992653) (lf 7852499029) (lf 3359007) (lf 16241942642))))) (node (node (node (node (node (lf 1138823) (lf 123159127523406) (lf 1138823) (lf 1138823)) (lf 20267261994) (lf 14295916693) (lf 3522847)) (node (lf 15944596496403) (lf 3691405335) (lf 68725987057693) (lf 3309923)) (node (lf 102814874558603) (lf 139101174472877) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 1482921) (lf 120410416455883) (lf 16443416757) (lf 138550143057966))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 118211661586583) (lf 3522863)) (node (lf 100615582834835) (lf 106115288719541) (lf 9298167940976811344028) (lf 3482023)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 110016382146554406048989228) (lf 15369224222)) (node (lf 127005875364007) (lf 15906611405) (lf 134155989614776) (lf 105565599039546))) (node (node (node (lf 112711552835723) (lf 15435874405) (lf 112711552835723) (lf 112711552835723)) (lf 133602810945683) (lf 14564384969) (lf 3506497)) (node (lf 7895918115861830975622) (lf 1531963) (lf 8929260084949279064226) (lf 86871619387416)) (node (lf 87971601793174) (lf 1679555) (lf 132506990739632) (lf 14362001443)) (node (lf 32438747504683) (lf 925775) (lf 1711436585663037500) (lf 113262583201856))) (node (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 12416622771) (lf 121510733439179) (lf 3424599)) (node (lf 1269787) (lf 68723839311931) (lf 127558852821158) (lf 131951596797976)) (node (lf 1008911880453079192) (lf 118211393151111) (lf 134706483716275) (lf 16912769148)) (node (lf 8633913990596238000266) (lf 120410953375891) (lf 3350935) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 97318524510351) (lf 16443482325) (lf 3309861)) (node (lf 954862087250813074) (lf 101717107859607) (lf 139103322218715) (lf 3359083)) (node (lf 102815008776331) (lf 9298010295745849426076) (lf 15906726115) (lf 10940039198)) (node (lf 1876149) (lf 120410416439435) (lf 942135) (lf 13087719478))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328744) (lf 118211594469526) (lf 3326259)) (node (lf 118208171548823) (lf 106115288719513) (lf 6510321753) (lf 3162487)) (node (lf 8117414155484147122316) (lf 581699) (lf 132507057873069) (lf 133051511095326)) (node (lf 8486285992611741450374) (lf 1695823) (lf 2072811) (lf 117660227125306))) (node (node (node (lf 113810124955787) (lf 16107044965) (lf 113810124955787) (lf 113810124955787)) (lf 6863008549520194945170) (lf 15101272265) (lf 3195205)) (node (lf 5973155865) (lf 1414163272302936090) (lf 893029) (lf 100065759117336)) (node (lf 88521357631641) (lf 1876169) (lf 1990771) (lf 15033172003)) (node (lf 58827831894059) (lf 925793) (lf 16980549869) (lf 12885729344))) (node (node (lf 3422773267) (lf 12685090997) (lf 14698569883) (lf 3391835)) (node (lf 50031738724379) (lf 68723839311925) (lf 1908841) (lf 10940022812)) (node (lf 417827) (lf 8486430125394151096454) (lf 16309182643) (lf 11677491246)) (node (lf 7315365933) (lf 8929188018558074372242) (lf 3547567) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 119861129461846) (lf 1597587) (lf 1597587)) (lf 96768768688294) (lf 5973401683) (lf 3309863)) (node (lf 17044108140551) (lf 828762948696850582) (lf 139103322218709) (lf 3506539)) (node (lf 8043618172539944263826) (lf 175926223011896) (lf 15772442795) (lf 105563719991326)) (node (lf 30239724199943) (lf 1679437) (lf 1684408939645157430) (lf 123157516910646))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 53332287348761) (lf 3473723)) (node (lf 100615985488019) (lf 106115288703129) (lf 123709823844512) (lf 3187075)) (node (lf 157232243359766) (lf 1630403) (lf 139104127393965) (lf 12215148598)) (node (lf 7046897705) (lf 113813011087502) (lf 1990875) (lf 15369453626))) (node (node (node (lf 113811198697607) (lf 16912449637) (lf 113811198697607) (lf 113811198697607)) (lf 1482805) (lf 8265118743802991411352) (lf 3162443)) (node (lf 119307817394327) (lf 12550824107) (lf 1941733) (lf 113259898847256)) (node (lf 123705863954585) (lf 1026937276964864194) (lf 64329148424243) (lf 15436374118)) (node (lf 96218878664843) (lf 63228026216531) (lf 139104664527069) (lf 131954281152576))) (node (node (lf 12013707411) (lf 16443220149) (lf 53332555817037) (lf 3318163)) (node (lf 50031738740763) (lf 106115557187757) (lf 132506789404841) (lf 105563585773596)) (node (lf 1466531) (lf 15638143177) (lf 68727329415253) (lf 119858445107246)) (node (lf 12685025453) (lf 7852433491) (lf 3391773) (lf 16107044931)))) (node (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 106114751783085) (lf 12617969311018801217558) (lf 3359023)) (node (lf 30238650327059) (lf 35737953558553) (lf 139103322218653) (lf 3285391)) (node (lf 10478164998020038606868) (lf 106115557171377) (lf 1941613) (lf 117658348077086)) (node (lf 127005338443943) (lf 893005) (lf 15638143161) (lf 128655075131446))) (node (node (node (lf 13624500363) (lf 128657893703776) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 14564384981) (lf 3375425)) (node (lf 118208171532423) (lf 12953526441) (lf 1859683) (lf 3416479)) (node (lf 88521357615255) (lf 630851) (lf 1974385) (lf 1335363)) (node (lf 12416589993) (lf 6510207053) (lf 1794235) (lf 133053390143546))) (node (node (node (lf 927837190347636870) (lf 133056342933606) (lf 927837190347636870) (lf 927837190347636870)) (lf 4094107701) (lf 1558296054712647706) (lf 3539279)) (node (lf 972865490711134356) (lf 1548349) (lf 128108608643271) (lf 10201374744)) (node (lf 123708011454621) (lf 118211393167559) (lf 16443662563) (lf 16107462768)) (node (lf 129205167055019) (lf 133605092925651) (lf 3162371) (lf 13826023502))) (node (node (lf 12013756563) (lf 3825655859) (lf 68725718605901) (lf 3514795)) (node (lf 102815008792731) (lf 103916399599773) (lf 16175145129) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 16443662517) (lf 126455514972206)) (node (lf 15906349229) (lf 7852433429) (lf 3408159) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18fc437c6c30bf9 0xee2439c13910e3 0x1b0c31f4875806e 0x21e6438831890ef) (w 0x16a43dc0f70271 0x17bc324487d806e 0x191a43fc31b0c93 0x2206302831b0bda)) (q (w 0x1eca441c01d0775 0x130c272488581ee 0x2226361861e910f 0x222e41780f70f71) (w 0x4f4446c86f0cf1 0x18ce3618632911f 0x1cb2448c3cf10b9 0x21dc30f4893879e))) (q (q (w 0x225e14e8294912b 0x1a8244cc3650769 0xe41dd489b8d86 0x227e1e78862913b) (w 0xee2450c38b06ad 0x17bc30348a3806a 0x77e0ef821c914b 0x1a82453c3cf1065)) (q (w 0x7c1dd48a99112 0x20cc23d87089157 0x22be25883cf115b 0x187e2f8861f040d) (w 0x22c631186a70c05 0x1ef2459c2e50e11 0x22de3d988b5879e 0x1f5a45cc0930529)))) (q (q (q (w 0x3dc09d48bb879e 0xbc1198200917b 0x440c8803700a2 0x23060e78206917f) (w 0x230e40b8365105d 0x8fc30486b70c51 0x3040a6462982fe 0x231e1c583b4918b)) (q (w 0x4f2464c2e70629 0x99c12748cb8132 0x2336319863e849f 0x1512467c1590295) (w 0x69c27348d18a56 0x1e2c3e984f311a7 0x16a246ac7d70eda 0x21c409e48d78892))) (q (q (w 0x114425d48d98632 0x2bc02c880288a3 0x52246dc1470292 0x1d2400c48dd80b2) (w 0x1643c848df8fc6 0x13400c48e18ed2 0x238e3b388010f0e 0x19f22f8c5f10d75)) (q (w 0x2396323867d8cfe 0x16aa473c6a70cb9 0x135426c82c108a6 0x23a6115832a8b57) (w 0x19022f8c5f10bf9 0xc64475c6bd0d7e 0x23be361866c91db 0x17b431c48f18cf2))))) (q (q (q (q (w 0x23d635f863491e7 0x23cc33948f78bfe 0x1f9c3a6801891e7 0x23e647786ba8e9b) (w 0x23ee3b388010031 0x1cf63e2873d0031 0x1d463a887eb0031 0x1cee3d5873b0031)) (q (w 0x195247ec1f7061d 0x23fe30883430bce 0x240624d849706ad 0x188a481c3e50851) (w 0x191410486238bd6 0x1d440278806920b 0x201c02c8778920f 0x46400781169213))) (q (q (w 0xd5c3a98018822f 0x1d4e11b82cc8233 0x1992333c6b50ccd 0x226c2fe46658d86) (w 0x1c4c2ca871e8bfb 0x1e3c39b80189137 0x189e2f786268e6f 0xca2485c1d70431)) (q (w 0x243e183890d843e 0x1af2488c1a70535 0x17b430249138d7e 0x245e22485a4922b) (w 0x64248cc1bd0321 0x16410c491b843e 0x8242f68624923b 0x1d240c845ed8c0a)))) (q (q (q (w 0x19341a14605903a 0x21643b381908e93 0x5fc2f386108ecf 0x184602681488bcf) (w 0x169242cc0a5028d 0x88c48d491f8af6 0x13642bf89189237 0x24660b985a50b52)) (q (w 0x10aa472c8e50631 0x13c39e492187ce 0x5cc0bb829a9247 0x43c085874c924b) (w 0x1340a649278226 0x1f1a495c10f1253 0xcec21749239246 0x1640a6492d866e))) (q (q (w 0x1f242c687d8925f 0x24ce11383249263 0x196a49ac9050631 0x1afc337465b8d86) (w 0x24e648084b4926f 0xeea49dc5a909fa 0x15ec2d0493d86ca 0x25064738602927f)) (q (w 0x250e41184f3103d 0x6424a2c5310a91 0x16942d482770382 0x8a4194494783ee) (w 0xa4a4a5c3071293 0x251c4a6c17302ee 0xc9c19584530b56 0x16a2d5c2af02c2)))))) (q (q (q (q (q (w 0x251e1dd83b50072 0xd5a4a7c33706e1 0x12e41da83390742 0x254e134829292a3) (w 0xe8424681170081 0x69c4a9891a822f 0xe2c1dc491b929a 0x254e0d384ea929b)) (q (w 0xfc4aac1a70439 0x1441dd83b906e2 0xb9c172870c92af 0x1c2c17287be92b3) (w 0x25760ee821c92b7 0x257e19b833d09d9 0x62440c8810279 0x62399c7330ee2))) (q (q (w 0x62492c92d124a 0x2423a2c7df0e8a 0x3ac414496184d6 0x77410c49638e06) (w 0x4f24b3c05112cb 0x4ba4b4c2091162 0x15124b5c4a30616 0xf84215496d8a6a)) (q (w 0x6be0b981ae92df 0x25c6136856304a5 0x25ce0ce82230435 0x25d62c8858b1049) (w 0x1ee439480e90e09 0x135426c85a292ef 0x25ee1bb854a92f3 0x20a24bec5eb0d49)))) (q (q (q (w 0x25fe38188450902 0x1a3a4c0c4f506f1 0xda41dd46c38d86 0xbb40e782ce9307) (w 0x2416482831a930b 0x1522454c8a90a81 0x70c2a549878a3e 0x262e1b383ba9313)) (q (w 0x8b2347c8770d1d 0xce41da498d837e 0x23ac18b498f866e 0x264e1e788229323) (w 0x14f24cac5491045 0x941dd499789ae 0x266e31f83169333 0xc5c4cec8cd0599))) (q (q (w 0x268635b85de933f 0x268e0bf80050c12 0x82a0e4c1c903a2 0x245409a49a5839e) (w 0x269e310820a826b 0xc624d4c63f0631 0x225418c49ab85e6 0x26be17389ad840e)) (q (w 0x177e2f085df0009 0x264a2f0c38f0771 0x17a44d349b1844e 0x244c35149a78c6a) (w 0x26d601383ba9367 0x79a4dbc8cd0631 0x1afc31049b983e2 0xc624dec6351377))))) (q (q (q (q (w 0x233418b49bf85ce 0x233646682ce9383 0x8ac4e1c30f0649 0x271e0c28187138b) (w 0x18ea4e4c29f0f11 0xbb438045ef8bde 0x5e426984c68c77 0x272e31986ba898f)) (q (w 0xef24e6c0550295 0xf1c42049cf871a 0x274e1e7881093a3 0x17ae35285eb0c89) (w 0x201a352c3cf0dcd 0x22a410349d593a6 0x275e1af83b49153 0x8624ecc6a70d29))) (q (q (w 0x8624edc1f303ee 0x1afc34849dd8372 0x278627a854493bf 0x51a348c9bb0d21) (w 0xf3c43449bb82d2 0x193435b866093c7 0x17a431082068cc3 0x195e35b86568bd3)) (q (w 0x1cca4f2c159028d 0x172a4f3c05500b2 0x10f41ab49e98a42 0x27ae217842b06be) (w 0x27b6220835f0859 0x27be20084030969 0x27c64f689eb06ae 0xef24f9c3c70fad)))) (q (q (q (w 0xd7c1ab49f586ca 0x27e6246835693ef 0x10ba4fdc2ed0ded 0xd5a4fec023004e) (w 0x1641dc49ff8812 0x1f1c02a89229403 0x280e23384b49247 0xd5a502c18b0469)) (q (w 0x10ba503c43d0882 0x54c25c4a0986ce 0x283622783569417 0xa6a2f4c5e90c69) (w 0x11bc0a64635846e 0x28460e787a6941f 0x1622509c40306ad 0x28562d085a904e6))) (q (q (w 0x8c250bc48b13f1 0x16a2118c233030a 0x70c280423389de 0x16a250cc5a10b4a) (w 0x8d40df8a1b8382 0x287610d821d03ae 0xeea50fc1e10439 0x188c1034a21809e)) (q (w 0x289602c83bc9447 0x289e14a81bb035d 0x51c03f8a298536 0x1b2c00c4a2b816e) (w 0x110c25d46cb8daa 0xcac1378328945b 0x144d0864c945f 0x8ec4d149a18686))))))) (q (q (q (q (q (q (w 0xf1c41942398472 0x52403c88ce8477 0x23fe47f817e9463 0xb3a519c3c71045) (w 0x3bc37f45e98bd2 0x134c2624a35902e 0x28de1b9836c898b 0x12a2472c8e50961)) (q (w 0xef2253c4a706a2 0x92c14d44a9807a 0x28ee1f2842a9473 0xc6251ec3c70f05) (w 0xe341da499d933a 0x16840e185a4947f 0x10bc1b9842a9483 0x291644684b09487))) (q (q (w 0x26c09c4a478272 0x292e12182949493 0x4ea526c6bf0bfd 0xb9c1668a4f91ee) (w 0x294e47b82ce94a3 0x10aa52ac0e91492 0xbcc18b4a578886 0x14f61d3853c94b3)) (q (w 0x152a52dc5210a0d 0x56c1934a5d89e6 0x2936526866e94bf 0x298607b846110f6) (w 0x1182506c44b1419 0x14f2531c37f01d6 0x29962a5854503f6 0x117434a86a70ce1)))) (q (q (q (w 0x14d41ab46958a1a 0xfc2533c97b0a8e 0x4e2534c5bb0b6a 0x137c2b94a6b81d2) (w 0xd942174a6d8b42 0x29c623c846094df 0x251a4eec9dd0439 0x228a539c3bb003e)) (q (w 0x23c425848a3807a 0x1de253ac45f11e3 0xf0c3c14a77878a 0x29ee2c9876894f3) (w 0x29f60d184f709cd 0x1dfa32ac6550685 0x1dd253fc7750b22 0x6e40d74a818b22))) (q (q (w 0x2a1618483269507 0x1af435f867b0961 0x2a1e02783b88d7b 0x172a544c04f0299) (w 0xb9c18b8a8b91d6 0x2a3e20784b4951b 0x223409c4a918816 0x1a9c32e83b0911b)) (q (w 0x1a043248a588cbb 0x10a4012842a8d4f 0xee401083b49527 0x2a5e15a85a4952b) (w 0xc9a54cc2ed0599 0x8ac1924a9b82c2 0x2a4c1b78428953b 0xed454a8370953f))))) (q (q (q (q (w 0x2a862218a1886e3 0x6ba551c4430969 0x2a9614982950046 0x1c42553c3c70ee5) (w 0xf3c3bc4aa982ae 0xe9c25a4aab8f06 0x1a0c35b864c955b 0x2aa4366464d8686)) (q (w 0x19361e0864c8d07 0xa4a554c1bf0531 0x1f414a4aaf855a 0x139c0dd85a89563) (w 0x68c2734ab389f6 0xd0a55bc4fb156b 0x2ae634f86510792 0xdb2478c8f108b9))) (q (q (w 0x2aee27284e7004e 0x168255ec36909d9 0x167414a4abf89e6 0x2b0e07b82d09583) (w 0x4f2562c1bd0a01 0x1182303c64b0c0e 0x194c1a14ac781ee 0x2b260ac84ba8ca7)) (q (w 0x2a7a565c3190ed9 0x19841a14acd8886 0x19ce33f86728cc3 0x12c2336c8770cd9) (w 0x1541dd46a78d4e 0x2b3e1b2842890ef 0x1512568c9cb0b91 0x17fc09d4ad389e6)))) (q (q (q (w 0x1692337c66f0d7e 0xcf42634ad58562 0x258603b8960898f 0x94a262c1790989) (w 0x5cc0d6425382ee 0xfb619d83ec835b 0x13222c4c4d90b11 0xcdc1b644c982f2)) (q (w 0x9460bb825086db 0x78a1f8c33b07e1 0x5d40f341e382ea 0x7960ba81e483cf) (w 0xfba1f5c33b07d5 0xcec1f943ef8676 0x6c60b981b087e7 0xdba12ac17704a9))) (q (q (w 0xce41ca436f866e 0xe4e19c8392872b 0x14e2280c4d50a01 0x135c29d453989ae) (w 0x93e0bb824e8a77 0x279a4b8c17712e1 0x5d44dc49e7809e 0x28de19b8a369373)) (q (w 0xe12534c33b14d1 0xcc41c143858662 0x74e0b681d28707 0x15e2278c4cd09e1) (w 0x5bc11f457989a2 0x14a62678528847f 0xf6a293c4cf0a4d 0x5ac0cd43db8666)))))) (q (q (q (q (q (w 0x13060b884c08337 0x287a4b5c04912d5 0x5bc3144a1f809a 0xc7e18f891a8c53) (w 0x45a48dc4990969 0x4c4ab4117893a 0x27ae49689ea92af 0x25420e4c16d0391)) (q (w 0x25e449d49518696 0x27c649689f09277 0x1250ec04d1439 0x179400245e38bc6) (w 0x1796304817e800b 0x5fa304c60b02fd 0x183c0bf460b8c1a 0x1836327834282ff))) (q (q (w 0x165a1a1c6510685 0x1abc2cb460f8d66 0x17de35f85f68b2f 0x17e22f9c6b50be5) (w 0x192c2fd45f98cfe 0x184e35b86128bf7 0x165a30cc6b70c31 0x1ae430445978d6e)) (q (w 0x183635c860c8c13 0x1a12305c6b10c15 0x1a7c1a1464b8d3e 0x193e33b86628687) (w 0x194a2f1c6770bc5 0x18f431746518cee 0x1631e80048c5f 0x620b9c1730031)))) (q (q (q (w 0x5e400c41838306 0x5d60ba801882f3 0x620bbc1770031 0x1cfc00c41818302) (w 0x194e38780188c7b 0x62331c7570031 0x1d7c00c46778ec6 0x1a1637780188cff)) (q (w 0x64200cc75b0031 0x440c8400b8016 0x5600a81908023 0x13020c8c7410321) (w 0x1312260c4cb066a 0x134c26444cb867a 0x5e619e81788993 0x64231ec32d0c79))) (q (q (w 0x1c6c32941918fda 0x198e3f886628ca7 0x19fa33bc7fd0ced 0x1bec342467f8ff2) (w 0x663fa80188d0b 0x255a08bc3a9022d 0xd4c4a8469f800e 0x1ac632483188d5f)) (q (w 0x2a62359c8f50599 0x229443d46b581de 0x93a35cc6a90d6f 0x1ec2d2824f851a) (w 0x29fc21e842b0d7f 0x16e42b9877d06ae 0x2a442da8771098a 0x27bc3b8877d06ae))))) (q (q (q (q (w 0x10f63b8877d06ae 0xdba377c9cb0b8d 0x2c0bb46fb8042 0x3dc524470f8022) (w 0x5740a986cd0e22 0x1d0623984b88e7f 0x1bc23abc2e5062d 0x11cc24e845f01de)) (q (w 0x1d7e45e87108eb7 0x1ad417689b70ed9 0x12742a486f10646 0x28642d284b5074e) (w 0x2a023b1c77d0976 0x1dac3b187ed8886 0x16b42dc82370f0e 0x1dc4262877f0ae6))) (q (q (w 0x1d8e2da8777087a 0xb3c23185050b95 0x190431988ef1226 0x3bc3b683190c7e) (w 0x15243b5832305da 0x240437887870b72 0x12d423983a7093a 0x1df425d8a190b4a)) (q (w 0x16d43c0843d0ee2 0x1dfc3b187ed07a2 0xe9c2a444638eee 0x4824a8c3230ec7) (w 0x193c31649578bf6 0x16441fc823f07b6 0x19c477875b0b26 0x17bc08f86b504b6)))) (q (q (q (w 0x172436086bb0bf6 0x127437880ef05da 0x153c25a877708e6 0x1e1c2ba843d0efe) (w 0x16e43b584630af6 0x28a2033c77f0fda 0x173212dc00900fa 0x244c16784610a0a)) (q (w 0x2a021fcc8f5126e 0x19c246877f1546 0x26c09e4067887a 0x118e1c38370887b) (w 0x19c22e6c6b30bfd 0x250409d45fb8cba 0xe41ca462d8762 0x19761dd83b50c9f))) (q (q (w 0x265a359ca0d0969 0x1d6e2a2854b03f6 0xec23f6c2f10bcd 0x2afc3c149b786b2) (w 0x23bc35d85cb0a42 0x1bc417680ef08c2 0x11cc2048499081e 0x118253fc37f0ed6)) (q (w 0x120407785cb11f2 0x26c5304a8185da 0x1bc438886cd0902 0x2a460af815902c2) (w 0x5e254cc57d157d 0x1aca56bc0bd016e 0x16d43c0877314fe 0x1dc43be835700ce)))))))) (q (q (q (q (q (q (q (w 0x1ddc2dc85ad0f0e 0x29b41da46b38b6e 0x1b042f786b5046e 0xbb43c185210b96) (w 0x11cc54c878106f6 0x1bc43c38403081e 0x2a445654a6d8932 0x118433a86490976)) (q (w 0xbb4077877514da 0x126420186f1159e 0x172a536c78708e6 0x29b425a4a7f8be2) (w 0x19c2da86b3141a 0x16b43b8877d06ae 0x16dc3bb85b90ed6 0x29b62408a628d67))) (q (q (w 0x172a56cc6b10ce9 0x29cc2754adb91da 0x2b7e03e83ec95bb 0x1da24d9c9b30b8d) (w 0x22643b94ae18b2a 0x4ea571c37b06fe 0x2b9e31f8ae590de 0x1cca574c63f1191)) (q (w 0x2bae00880150016 0xca415e82b70452 0x46a15ec77d064e 0x3ac5244aed8012) (w 0x2b6656c846095df 0x2bc612680b70529 0x295409d850514fd 0xac45784a7f85da)))) (q (q (q (w 0x2bd62798a6495e7 0x1c444f38af31595 0xdfc3b983b914fe 0x172c360864901de) (w 0x2a044f3c2ed0a42 0x1e0c29085950ed2 0x1b343ba86f115ea 0x110c23983a1093a)) (q (w 0x1df425d84b908a6 0x1a0a565c7870f02 0x1da445289e70276 0x14842e585950d82) (w 0x1bc43c180ef05da 0x1df4239849d15ea 0x2b8c3ba8acb0f0e 0x225a341c37b0f02))) (q (q (w 0xc5c0638897846e 0x1db400782e714a2 0x29fc378815f00b6 0x18fc3b4841f08b6) (w 0x180443785950cce 0x1c4407b809b0276 0x2b6a22dc6cd0eea 0x294627985450a3e)) (q (w 0x29443c189e715c1 0x1db437882e70902 0x1b3422d815902a6 0x1a0c25a843108a6) (w 0xee41da8a9506b2 0xdfc57187730eea 0x2b2c3c3878106f6 0x1e0c2908a8088b7))))) (q (q (q (q (w 0x1df424e8af50de2 0x1e0a341c7870f02 0x12045408a510a42 0xa8c31449e785ce) (w 0x72c1ec829f0542 0xb3c1668465062e 0x3dc47a89370c7e 0x1cfc38885ff10de)) (q (w 0xb9c4f386f102a6 0x1dd43668a910eda 0x1a0c25a8aa308a6 0x1e1c3b58acb08b6) (w 0x153c3bd85ad0b72 0x1acc03385b50f02 0x19c2db877680cf 0x2ec061873280cf))) (q (q (w 0xa4a341c42f08b7 0xdac21746b38372 0x1cfe48985c88de3 0x117a4f3c8f908bd) (w 0x16343ba4a7f8ce6 0x2b2e526845e9523 0x2afc56dc58b0efd 0x3bc4f385c895c3)) (q (w 0x253c1dd49e785da 0xe54579c039000e 0x1e1257cc37115ef 0x117a57dc0671522) (w 0x2bf62e486b50aae 0x1e0c50c8acf154d 0x100c57d8ae10efa 0x102420780670f0a)))) (q (q (q (w 0x12d43b8877d06ae 0x22e611b88b8954f 0x2b8629386510d35 0x4ea57dc0390e65) (w 0x12044f34aff81d2 0xc9c0fb822e93cf 0xbdc1944b018656 0x112c5534b038452)) (q (w 0x2a9e3b8877d06ae 0x15742a98ad10d69 0xf442154ad18902 0x12040778afc960b) (w 0x3ac240845e95fb 0x96e041825a960f 0xabc52f4b0987e2 0x4b403a808e9617))) (q (q (w 0x8421740758262 0x2bae3be8aea961b 0x10aa1edc66107b5 0x128c1ab4661815e) (w 0x1bec0a544a18942 0x179c34e44a3885a 0x1bee33e84b08d3b 0xfc2587c5210b89)) (q (w 0x2c46216842900fa 0x1bc2589c36309c9 0x179c34646f18186 0x2c5e35e85c8962b) (w 0x38a58cc0930279 0xdd4273496192c2 0x223c2584b1b89da 0x2c7e17288e4963b)))))) (q (q (q (q (q (w 0xec2590c4870961 0xdac2164b2386f6 0x2c9e1bb88d0964b 0x2c42594c07f0529) (w 0x1d6a595c34d06c6 0xa4a27ac34b09ea 0x2b2c09c4b2d8496 0x125424983569597)) (q (w 0x2cbe05f8b248927 0xc92598c52b15a5 0x9c0d64b338562 0x94a59ac4e709ca) (w 0x2cde14d829904ce 0xc6a59cc0bd0356 0x13f41ab4b3b853a 0x111c21f8356967b))) (q (q (w 0x2d0627c84e4967f 0x2c92589c4f91625 0xdcc55d4b438186 0x11341ab4b4589ca) (w 0xb04195444d88aa 0x2d262078a14968f 0x28525a5c4f3157e 0x15125a6c34d09fa)) (q (w 0x13e450a4b4f8a5a 0x2d4e2c485a496a3 0x2d5621684e30531 0x8c0dd828f0359) (w 0x168a274c42d09d2 0x16a25abc5850556 0x29da274c36309d2 0x162c3c24b59896a)))) (q (q (q (w 0x12345538b510efe 0x29dc3bb8b590916 0x123c25a4b518efa 0x2d463bb8a7716a2) (w 0x2d445acc4431521 0x152a5a8c78514ee 0x14bc5758b5b837e 0x92414d4b5d8a8a)) (q (w 0x2d8615585a496bf 0x9dc2c44b638b0e 0x2d9e5598aea96cb 0x13ec5b4c2b30b51) (w 0x151c0df85a896d7 0x8b25b6c52b09fe 0xd445534b6f83e2 0x16343c24b71869a))) (q (q (w 0xdbc0048a6896e7 0x2dc43b884f3159a 0x11cc25a4a6986ea 0x2dde1d08aa296eb) (w 0x29a61d78a691479 0x1164588877d142a 0x29dc5b9877516e2 0x61c2c44b7996a2)) (q (w 0x29a45884b7b8a02 0x29dc5b88b5108b2 0x28f2534cb730eea 0x23465bc8a6911a2) (w 0x162c3bf84f314f1 0x7ec2a54a698f0a 0x151453c4b518a72 0x2dac5758b5116e7))))) (q (q (q (q (w 0x1dfc3b483510b0e 0x162c2c78a150b42 0x1de453487850efa 0x29a43bc4b5191a2) (w 0x2d9e2998b6694d3 0x1dc42648b7314f2 0x16842c2877911a2 0x1e1456d8b5114d2)) (q (w 0x29e62798a3c94d3 0x29a45b8877d142a 0x1512534c78515b6 0x28f42d0858516ce) (w 0x23442648a6914f2 0x23463c28adb0ee2 0x239251ec4e10531 0x167c51e4a6985ce))) (q (q (w 0x23445ac8a76947b 0x15fc5b048d18f0a 0x2d464c885c894f3 0x29425b0c4230529) (w 0x21fc3404b6785ce 0x2de604c813896e7 0x4a25b9cb730961 0xbdc1924b7d8212)) (q (w 0x2e061258aa496ff 0x16a42bf8b5d0eb5 0xf1c3c184fd0b42 0x2344033844f0696) (w 0x234646885ad14ee 0xd9453bc3890769 0x1dd43bf8b3f16bb 0x1df43b8858d0b16)))) (q (q (q (w 0x2e0e46887730f0a 0xed257ec2ed15f9 0x22643bf4b8586f6 0x20c3994b878b16) (w 0x116c0d58a6f052a 0x1da41b288c709da 0x2e262c5858f0efe 0x1e0c22e855914b5)) (q (w 0x23bc36184f315c6 0x12c42c586790efe 0x1e0e0e085008ab3 0x1e043c385590f09) (w 0x2a445c184310eee 0xe1c5c345598f0a 0x1dcc3be8771167e 0x1de42ac8a9111a2))) (q (q (w 0x15d42d145598f0a 0x2e2e1b284e495c7 0x2a44468877315b6 0x1e143b88b830992) (w 0xdcc1b845598ab2 0x13245c44adb876a 0x23443b98b838b5e 0x1df459f87850ab2)) (q (w 0x13222acc59f0ee2 0x162c3bf8b8b16ba 0x1dc43be8b3f0f0a 0x23443b9855916bb) (w 0x22622acc7851522 0xe441da4b89870e 0x169414784ed0992 0x2c44216840508b6))))))) (q (q (q (q (q (q (w 0x1dfc3b48acf06ca 0x16342c5858f0eea 0x150222dc7850ee2 0x161c2d24b8d8a42) (w 0xd9c441842c971f 0xd342c18a189723 0x2e5620283569727 0xe0e3a486570705)) (q (w 0x195e27f84f3035d 0x23443b9845908b5 0xe3c1da4b978ab2 0xd945a183e70e66) (w 0x1dd43bf8769159e 0x1dcc2c6858b0b1e 0x2e5c3bb878511a2 0x2bec1dd45598ab2))) (q (q (w 0x2bee1b288991722 0xd9457d807d0859 0xd7c5884afb959e 0x2ec5374b97869a) (w 0xd5c39981ad07ba 0xddc1c3838f003e 0x1dc457d88990776 0x2bee0de83650efa)) (q (w 0x18a25ccc0e70275 0x13bc2a04b9b84b2 0x2e7e1588326973b 0x1aae32886ab0af1) (w 0x27fa5d0c2c114bd 0x181c3604ba38742 0x98c1fd86aa8c0f 0x2e961ba83b484c7)))) (q (q (q (w 0x10aa5d3c3910771 0x2eae1f48ba98176 0x98e2e582630b89 0x22645d6c3a30a89) (w 0x231c3414baf89e6 0xee4027875e8d07 0x2b042b9475f8716 0xd9c2128733049a)) (q (w 0x1dc43be8b3f0d06 0x10845c2845c8d07 0x13143af868307a2 0x2cfc2db85b50eee) (w 0x16e43b587710efa 0x2ebc3bf85930ed2 0x1a0433c88a511de 0x1df43b88b3f0962))) (q (q (w 0xaf2341c8d10ee6 0x115c14a82df01ae 0x15d42be85630b92 0x2d9c3b682b10b46) (w 0x1de4258867b1226 0x1dfc2da84f509e6 0x1da42dc876b0b22 0x1e1c34187750b2a)) (q (w 0xaf655585590ef2 0x2afc56785651715 0xa342b9468389e6 0xf7c2be842b0b4a) (w 0xd5c27e875a8ebf 0x291652288bc918f 0xee43bb804f0e22 0x2e44399838b0b6e))))) (q (q (q (q (w 0x16d4262875f118e 0x1da45d585b90ed6 0x1de43be87710b26 0x2aac15e86830efe) (w 0x2b0646887730ab2 0x2baa5d8c3e90855 0x29e42da88c712da 0x1da42798a9916d6)) (q (w 0x1dc42c885950efe 0x2b043b4c7750efa 0xaf65558559057a 0x98c038850505a1) (w 0x117c23083f507b6 0x17fc47a89371226 0x13c38880f7117a 0xe5c2db83b90eee))) (q (q (w 0x1ccc3b588c70716 0x1df45d585b90ebe 0x10542a7876f0ef6 0x1e043418771098a) (w 0x10c45c887870b6a 0x1dfc53d88d10ee6 0x23443b984310d06 0x156415e84310ed2)) (q (w 0xaf62ac85ad1556 0xd9444c864f0775 0xd2c1af865c898b 0x193e5d6875a8ab3) (w 0x16d432e83750eb5 0x284a341c34b0b6e 0x181c2e247118742 0x2e2c57d84ec8c0f)))) (q (q (q (w 0x2a44468877306ca 0x11e43bb858b0efe 0x2e2a399c779057a 0xecc238475f89e6) (w 0x13243994769885e 0xaf423c87770b76 0x1e1c3c287710ef2 0x1e1c23c87770b6e)) (q (w 0x2af215ec779057a 0x167c5c147338356 0x1dc422d8b5d167e 0xfc222dc7850efa) (w 0x1f4567476b8802 0x29ba3bbc365085a 0x1dd23bcc08100f2 0x23443b982bd08b6))) (q (q (w 0xde627c837888b7 0x116e3c2858d08b5 0x1dee27d82c30b51 0xc623c0c3611681) (w 0x16c415e478785ca 0x6e40d6445b88b6 0x13ec15985a292db 0xaf42d6845a9427)) (q (w 0xd7c1f48428857b 0x29ee5ac82bc88b7 0x29ec3c2844f00cd 0xaf455ec4b5057a) (w 0x2bee05b81469583 0x12745a0ca0d0975 0x1df415e8ac116b3 0x2e5c3ba4b5d8ee2)))))) (q (q (q (q (q (w 0x251a5c1c54f0b1a 0x2b725d6c35f1722 0x16443bf836109f2 0x12cc0a98bad0eea) (w 0x2b0424e8aa716ba 0x1dfe4688773057a 0x1dfc25583a1170d 0x1dcc5b88a7b096a)) (q (w 0xb3a560c2bd11a2 0x2b045484add91e6 0xed423384289583 0x2a9c468877306be) (w 0x12d454882bd091a 0x2a4615e8ac114f6 0x2dc4255844f0969 0x1e14033834b0efe))) (q (q (w 0x1e142db82bd1522 0xd7c214477f9522 0x8dc1494a9187ca 0x29ee53d8784954f) (w 0xd2c1b98b270cb9 0x12d45c189009583 0x23443b9878514f6 0xaf43bf87710efa)) (q (w 0x2af23b8c77f0b5a 0xaf43bf8771091e 0x1dc62c285a4857b 0xd5a3b9c5850bb9) (w 0x113c480477d881e 0x15123bfc4bb0972 0x1392468c357074e 0x16dc50a4a7b89e6)))) (q (q (q (w 0x2c9e15f85a8957b 0x168c5aec40b0b11 0x2e0e2438b1696e3 0x2e1e0c3818b045d) (w 0x117a5d6c3a50095 0x1f40b94bb381de 0xf143c84bb58046 0x10b25dcc797176f)) (q (w 0xf3c3cb4bbb86ce 0x2efe1e787a0977b 0x2c7a534c47914d1 0x3ec39b4b1f88f6) (w 0x2f0e1e387a09783 0x1e5a5e2c3c70f21 0x121c3534bc7878a 0xbcc24388e48d4f))) (q (q (w 0x2f2e5de87a09793 0x23825e6c3c30f41 0xdec44c4bcf878a 0x2f4e17685ca97a3) (w 0x26fa5e0c0fd1781 0x1441dc4a8b9516 0x2f5e44a820697ab 0x26fa5ecc8790275)) (q (w 0x10ea5edc2e7119a 0x12641ab4bdd812e 0x2f8625a8bdf893a 0x2f8e17082a1062d) (w 0x1e6c00a80110e6d 0x7c108896c97cb 0x2f9e23d8a7492db 0x8625f2c00b17c9))))) (q (q (q (q (w 0x1441de4be98442 0x2fb620083ec97d7 0x2fbe4ee81b10439 0x8724fcc40913f1) (w 0x15ca4dcc21b1372 0x2d3c5064bf1848e 0x2fd6289854897e7 0xeea5fbc1530291)) (q (w 0x100456f4bf980b2 0x2fee32d83b095bf 0x2ff6087810b0e6d 0xc9a5f2c79b17c9) (w 0x4aa15bc301056e 0xc041934bff8206 0x2ffe0458bfe9803 0x2ef2601c1bd0361))) (q (q (w 0x3bc4c24c0582b2 0x2410f805a980f 0x3ac09d4c09801e 0x4d609a86389817) (w 0x303639683cf0e45 0xbb44c289cb13d1 0x30460c98208981f 0x11c25a4cb490b41)) (q (w 0x2dec50c4c139146 0x9b41284b7b942a 0x10a45da842c982b 0x30661108548982f) (w 0xc6260dcb3f0b41 0x1dac2164c1d919a 0x308603d8176983f 0x308e10e803b1371)))) (q (q (q (w 0x10ac612c37306dd 0x30a61f38c27885e 0x2104615c3c7100d 0x268e0f589a2985b) (w 0x872617c1a70531 0x2892618c17502e6 0x262a619c3370672 0x2e43a64c3580b2)) (q (w 0x6f40d64c37817e 0x20fa61cc4e509da 0x10042164c3b8b6a 0xb2a61ec3671412) (w 0x1a442854c3f937a 0x310605c81468d23 0x310e36c80b90d95 0xd5a622c36509d9))) (q (q (w 0xd9461c4c4786c6 0x6ec12982949893 0x312e59b81af030e 0x482626cc1f085d) (w 0xb34627c6390bf2 0x15d44d9854098a3 0x26ce2d485a509de 0x212230cc6190bc9)) (q (w 0x314e26984d51716 0x2dfa44ac8950409 0xd942754c558452 0xddc1ba842c98af) (w 0x176e2ed8b6498b3 0x10bc21580211849 0x312c00f8b3696cb 0x30fe61f820a984b))))))))) (q (q (q (q (q (q (q (q (w 0x316e00f802109d9 0x31763a883cf0cfd 0x1eca62fc0830855 0x2dc46f4c61879e) (w 0x3c0644c63817a 0x318c0a64c65800e 0x2a9e0c98aa698cf 0x189c2f782050596)) (q (w 0xa4c05e8c2098d3 0x2f5c18d4c6b8532 0x1d6c1ba83ba98db 0x31c627984e698df) (w 0x270e0c281b91385 0xa4c05e81af030e 0x114c25d4c73852a 0x31de02a898298eb))) (q (q (w 0xe5231ac1930c69 0xdd44a74c798742 0x31f629085c698f7 0x283263fc8a30291) (w 0x253a640c3b90716 0x3f40a44c8386e6 0x3b4043811e990b 0x3b627e8544810f)) (q (w 0x1f1a643c3c70f59 0x1f32644c7cd0786 0x164c4064c8b8786 0x2172647c791191b) (w 0x20f2648c7a10b26 0x1f5a649c7970b26 0x2644404c958786 0x32662c8879c992f)))) (q (q (q (w 0x1bf264dc5931091 0x32763d6871d01d2 0x1ef439680e90e11 0x32862ca8818993f) (w 0x1e5a651c1bf0b45 0xf0c3914ca19942 0x2172652c72d0e3a 0x32243eb4ca78b22)) (q (w 0x1f5c1e787cc9913 0x1c4c2c987289953 0x208c1e188029957 0x1c5c52c86ec995b) (w 0x32c62c88818995f 0x19da653cca71045 0x32ce42a80110016 0x32d6111821f0015))) (q (q (w 0x32de111821f0e1d 0x1edc008800b0e75 0x2ac029814a9973 0x32f61e387bc9977) (w 0x2c0ba8173042d 0x19fa65fc1910022 0x1e42660c7450786 0xf143d64bcd979a)) (q (w 0x32e600a8cb89987 0x94616e85b904a1 0x1c7265fc015197d 0x443294cc5878e) (w 0x1c9c00a87270016 0x12044c889e8998f 0x33143964cc985e6 0x333600a873c9997))))) (q (q (q (q (w 0x3332667c3c70f8d 0x33363e8800b0022 0x1f32668c0530e79 0x14c0c14cd3878a) (w 0x7d42a44cd5809a 0x33460268cd099af 0x86c0eb805302e9 0x1f1a66cc221042e)) (q (w 0x33763e68cdb878a 0x337e085810f0e79 0x13b2670cb1b06d9 0x6ec10b4ce38986) (w 0x100c1f64ce5837e 0x33a603f829a99cf 0x26e2675ccc30f65 0x2142676c21d03b2))) (q (q (w 0xf1440a4cef879e 0x33ce1e2881299e3 0x1eca67ac5331831 0xf144e94cf7878a) (w 0x33e61e7870893a7 0x33ee23c847b0e19 0x2d9267ec3c50e89 0xf0c41946f18de2)) (q (w 0x1ef2680c80519ff 0x110c5e34c87990e 0x341607d8c409a07 0x3102683c3e9184d) (w 0x9c60f4c418216 0x14c0a64d0993fa 0x33cc4214d0b817e 0x343e1e2883e9a1b)))) (q (q (q (w 0x17ee22e83590bf5 0x1faa688ccf11089 0x3044924d13878a 0x345e0d2829a9a2b) (w 0x27464ea89d313a1 0x34663bb859f1715 0xfc268dc3e106ad 0x307c3784d1d93de)) (q (w 0x44c49280550042 0x4bc0b446f1821e 0x10b4010814c9a3f 0x348e02f814c9a43) (w 0xf144024d259842 0x1c0424388369a4f 0x16e46264cfb99f6 0x34a62de81e4989b))) (q (q (w 0x872695c2f5064d 0xf1c36b42db85b6 0x34be1e787509a5b 0x49c09583a90095) (w 0x34c61e287de8097 0x12aa699c3c71015 0x25fa69ac34b069a 0xf14407497f99f6)) (q (w 0x34de69a84b899f7 0x1caa69cc2bf0655 0x2a4c0624d3b8a42 0x6a410d4d3d8856) (w 0x13242734d3f98b6 0x86a6a0c5bd0b72 0x331a6a1c01d0046 0x131a6a2c2250442)))))) (q (q (q (q (q (w 0x2b12263c51d0b6a 0x14762d185a506ee 0x102c1a68ac50b51 0x79a6a3c51d0b12) (w 0x614672821b006e 0xc926a4c1bf0376 0x13cc2a34d4b85f6 0x353e2c5872e9a9b)) (q (w 0xa7415c8b730e2d 0x16142d085a30862 0x13fc5ad4b7388e6 0x354e1e2871c9aa3) (w 0x35442d185d70a89 0x13fc2a545d789fe 0x355e112854a9aab 0x3566389858f0e5d))) (q (q (w 0x13fc2d4857b0566 0x164c3894d5b9482 0x161455f87290556 0x356c66385850b4a) (w 0x35762d68d4e9ab7 0x1ca26afc5910e3d 0x168a6aec4f31aba 0x2dcc3914d6184de)) (q (w 0x1c6c3938531141a 0x175c6634b738a8a 0x175e6ae8d5b16e6 0x15142a585cf1945) (w 0x2dce2c587288b9f 0x173e6ae85cf198d 0x328e2c28d610bb9 0x16b46b0c58d0e5d)))) (q (q (q (w 0x14c459f8d638e3e 0x35742eb85cf1946 0x173e393871b1ab6 0x11822ebc37f0e41) (w 0x13cc3944ca386fe 0x2c44004836e9ab7 0x2f5c18a4d5d87e2 0x73c30f4bd7839e)) (q (w 0x35960e785088c3f 0x221a6b3c4790e41 0x139a443c37706e6 0xf1c3964d6989f6) (w 0x35b631386749ad7 0x19726b7c2b116fd 0x35c61b8894f0742 0xc2e250830b0bb9))) (q (q (w 0x305a6b9c2b10525 0x7fc2a44d75804e 0x35e615885a89aef 0x35ee11182ad0655) (w 0x33a605b8ce915f5 0x9b42b4808304a5 0x1b5c21b88029afb 0x360613682929aff)) (q (w 0x2b542158d7d0529 0x249446f4d838562 0x361e05d86529b0b 0x36262148375153d) (w 0x362e41f84370dc9 0x363637484371085 0x363e10f83070649 0x36462a481ff197d))))) (q (q (q (q (w 0x94a6c9c037042d 0x365614c829300f6 0x365e1828301198d 0x331a6c9cd930435) (w 0x356a6ccc22b0452 0x1cba6adc7130b26 0xb541494d9b8b6a 0x6f410d4d9d9b2a)) (q (w 0x2e46184d9f8382 0x43c0858d849b43 0xeea6d1c0c1118a 0xd2c6374da598f6) (w 0xd2c1ca83b898df 0x2a6e1608a9a9b4f 0x36a621483750b51 0x16a24b2c04d12c9))) (q (q (w 0x115c2d04dab8862 0xd3c26c835509aa 0x1834001819a9b5b 0x13c4344868b0c26) (w 0xc9a001c4cd036a 0x2f92306c2c105f2 0xd5a344c22b0452 0x124425c468b8b0e)) (q (w 0x39604980e49b5f 0x9ea6d8ca070975 0x172404282370aea 0x23d4489811f059a) (w 0x1cda042c2ed0bee 0x115a6d9c0a50156 0x13226dac34b06a2 0xcec5da44c9867a)))) (q (q (q (w 0x2b7e2118ade976b 0x2eb22edc40f0bb5 0x135c29e4bad8066 0x2b1626a8ac48a7b) (w 0xada631c0c118c5 0xce45d142b782b6 0x1c4619d87109747 0x36ca306c15b0c19)) (q (w 0xbf45ff4db3815a 0x1c3e00a870e97ff 0x2d3268bc0c31a2d 0x23146334b4d869e) (w 0x36a62238da898cf 0xf6a357c3510d5d 0xd545c943db8666 0x2ce60048b389727))) (q (q (w 0xe0a355c4d10d55 0x25e428e43838662 0xc2e0c6830a8a3b 0x118a533c18d14cd) (w 0x1c03144638696 0x644387406180c2 0x1c3e2238b9680c7 0x2af2626c5bf1899)) (q (w 0xbb45684abd8b62 0x32e63db8cb895a3 0x2cda586c01d1619 0xbcc5a84db7834a) (w 0x36ee011814a9b73 0xc0404580fb0095 0x1c576404b801e 0x9c2718c028117))))))) (q (q (q (q (q (q (w 0x36f624386fa95db 0x36fe15383030649 0x7d40f34dc1997e 0x86428a803f1b87) (w 0x370a28ac0591402 0xc926e1c2171b26 0x283456a4dc5854e 0x37261bf8a809b8f)) (q (w 0x372e00980170e79 0x6ba6e6c0b71495 0x36746e7c2530012 0x135c2a34dd184d2) (w 0xdbc2164dd389aa 0x375e0ff8c189bab 0x27a26ecc01d0531 0x3ec57d4ddb9226))) (q (q (w 0x377e0d3851c9bbb 0x378605b824d0535 0x75c0c04de399a2 0x372c122824d199a) (w 0x379629085089b97 0x2fe46d3cda7129d 0x37a601f83b89bcf 0x13226f5cddf0531)) (q (w 0xf1c4064ded8a2e 0x37c61e1883c9bdf 0x30aa6f9c3cf1079 0x373400a4df593a6) (w 0x2dc5948afa9bef 0x37ee05681469bf3 0x13c2542c1511509 0x13242724b15962a)))) (q (q (q (w 0x37fe0dc8d949bfb 0x5ca600c1511801 0x30c2700cc6b034a 0x168a701c0b7017a) (w 0x1443294e0584ee 0x15c4cc4e0780ae 0x168c13682949c13 0x383600a8c309c17)) (q (w 0x88c0c88cb50022 0x543314e0f843e 0x88c10f8cb50022 0x338667084ec996b) (w 0x380c49780b71651 0x2ca661980591c02 0x24b2708cab70469 0x384e00688df18c6))) (q (q (w 0x210c70ac58d1031 0x38662da84ca9c2f 0x278270dc37f08c9 0xdfc2864e1d8a3e) (w 0x15141d5875a9c3f 0x16062c085729c43 0x1522711c4790fb5 0x1e408a4e258a66)) (q (w 0x38a60ec82169c4f 0x2b526ebcdd71265 0xbd465f4e2b887e 0x8a46b74e2d85ee) (w 0x1e469482dc9c5f 0x2d414a4d29801e 0x38ce24e8a069c63 0x2e065c081b91659))))) (q (q (q (q (w 0x21a471ac3c71025 0x38e624087049c6f 0x2c008801502f1 0x9040314e3b89a6) (w 0x38fe00a81729c7b 0x2dfa720c1910022 0x10142c44b7f843e 0x39160ce8e2c9c87)) (q (w 0x391e15f82230649 0x1402724c40f16f5 0xcdc1da4ba5974a 0x83c1dc4adb95b6) (w 0x393604b80049c97 0x376e33d84871bb5 0xbe4727c10305b9 0x394e01282989ca3))) (q (q (w 0x8c0d08e3d0529 0x395e2de84c89cab 0x194a72cc425018d 0xdcc4ff4e5b806a) (w 0x27fe215842f125a 0x16926c3cd171b0d 0x376272ec5830812 0x114c0634dd9803e)) (q (w 0x9042c44e5f8886 0x69410e4e618496 0xb7403c82949cc7 0x7472d4e658492) (w 0x399e106854a9cb7 0xa4a734c0bb0529 0x68c71e4e6b834e 0xc92736c2950532)))) (q (q (q (w 0x163438f4e6f85a6 0x39ce5b88d789ce3 0x15d456a4e7589fe 0x39e62da872a9cef) (w 0x2d742d44e7b8e5e 0xafc27d8e7d8b46 0x3a0615f85a29cff 0x168c74082b91c75)) (q (w 0xaac1598e3a9d03 0x16242028a929d07 0x54c25d4e8596ba 0x105405f8c429d0f) (w 0x2dc05e86ca9887 0x4400580189d13 0x5d2745c84d002a 0x1d12746c0150016))) (q (q (w 0x202c00a80110016 0x3a462a185a29d1f 0x12cc1da8cfd0ea1 0xce474885dd0b4a) (w 0x3419b8013002e 0x3a4e2c5866299fb 0x3bc1684e958cee 0x1c1442f81cf047a)) (q (w 0x188447a85930f72 0x162c3ce4e978412 0x3a5c74dc7a31d33 0x3a7631388c09d2f) (w 0xb4431b86231181 0x211c0e4823d01de 0x1ee438287ef10be 0x3a6c0cc8197032a)))))) (q (q (q (q (q (w 0x90c14941c99d2e 0x20d42c5882e9d2f 0xf141c141c98392 0x2ecc23081cd07aa) (w 0x188447a893705a2 0x8f40cc820901de 0x1e7c41f88651062 0x1c1c42d884b0f76)) (q (w 0x36404641c98392 0x95400583d584f6 0x95c0e44e9b9d2a 0xaf474d8065002a) (w 0x5432b8e968393 0x2c40b24e9b8012 0x1c0274fcc6b0532 0x4ec45e8ea181d2))) (q (q (w 0x1ee22f6c5ed1d47 0x17b43df8ea58b16 0x64c011814d0b9e 0x3a541148dd91d3e) (w 0x16b40e48e9b0236 0x13cc23985b10b5e 0x13f41ab83970942 0x33f472e89790b46)) (q (w 0x12cc15e8a9d0452 0xc9419385dd0b4a 0x5920e4c9330b66 0x35c22b85ed8182) (w 0x9541ea4e9b9896 0x1c00780111d36 0x13cc25984a10392 0x25e42d185a509fa)))) (q (q (q (w 0x16cc2d685dd1cba 0xc94114832719fa 0x23020e4c933153a 0x7221eac1cf0d22) (w 0x1a220e4c3251d22 0x6440b9858f0526 0x440058cb30452 0x15ec2c28063002a)) (q (w 0x8a454e81c909b2 0x73c61f41c9864a 0x1a462778ae28967 0x542d6858f1965) (w 0x724181830712f2 0x2a741498be4953b 0x18c00a800b02e6 0xc1c0c889790022))) (q (q (w 0x151254ec1c90606 0x1c1a571c4d509ae 0x17642a64cfd81d2 0x8ac0e484ff0b46) (w 0x15ec2d141c9953a 0x201c1bf8828953b 0x3a4607b8ea09cbb 0x19dc158858f17c9)) (q (w 0x16b400880150016 0xafc15c853309ae 0xdfc5304e9b8392 0x3a862c986629d3f) (w 0xae415f82b117ca 0x164c5f24ea78392 0xae415f8ea98562 0x3a9c00588490392))))) (q (q (q (q (w 0x3a9e0e482bf0572 0x2f947538c9b0021 0x72415c82bf0562 0x5475488489937) (w 0x72415c82bf1936 0x3a9e2798b349937 0x38ec15882031936 0x326e0e482b9057e)) (q (w 0x2bac1138dd3197d 0x72415f82b91936 0x326e2c9885e95d7 0x3aa605180990db1) (w 0x3aae3c481cf0f3d 0x3a6c57582290a91 0x54005875095d7 0x346ba4e9b8022))) (q (q (w 0x3dc3764d75800e 0x3ac37a4ead81de 0x1c5404d87ae9d5f 0x26c3c94eb18da2) (w 0x22f2754cea90d9e 0x3a6a759c2071162 0x2c3314e9b9076 0x3ad64248011002a)) (q (w 0x32ca75bc303064d 0x10945a24cb3802a 0x3aee37d86249d73 0x240a75ec1cf1d65) (w 0x12d275fc37506ee 0x3a45bc4ec1893e 0x3b1614f83169d87 0x3b1e26e81b509e1)))) (q (q (q (w 0x1c8a764c4fb164d 0x288c3014ecb92d2 0x3b365268b069447 0x1ab2767c78106ad) (w 0x97411f85790c5e 0x163c2ca88248af3 0x1ab60ab8c748c5f 0x3b4626c84d50b41)) (q (w 0x23043cf819910b5 0x23243ea41998412 0x16d43d14ed390ce 0x364c6354ed58f3e) (w 0x11460ab84509daf 0x52276ccadd08c1 0x229445e4edb82b2 0x3b7e23086751dbb))) (q (q (w 0x51a770c3cf1031 0x120c3284ee398c6 0x1fb617787ec9dcb 0x1952773c63f137d) (w 0x3b92774c4850906 0x2c414c4485890a 0x3bae2a78d949dcb 0x208a343c6870981)) (q (w 0x1a7c4dc4eed9dc2 0x26464c885c69ddf 0x3382778c0510431 0x6e459a4ef398b6) (w 0x15c0d2821a9deb 0x3be650088029def 0x168a079c0f30bbd 0x114c2d24efb89e6)))))))) (q (q (q (q (q (q (q (w 0x35a60cf8d689dfb 0x1bfa77fc593103d 0x250c2a54f0181d2 0x3c1626d8f039046) (w 0x2b4a783c62f0f25 0x3bfc3c94f098a3e 0x26a443788bc9dff 0x205c3e489a985ce)) (q (w 0x205a785c71f0b6e 0x3c2c3174f0d8b76 0x28d2785c7af0f26 0x24ba787c0e717ee) (w 0x53c46d4f1181ce 0x280246dc0e7146a 0x18e43398a7106f6 0x236e40b88db059a))) (q (q (w 0xf0c789ca511045 0x13aa78ac47905ce 0x250c411854b0422 0xdfc1d88359078e) (w 0x136c40b80591006 0x27a47894f178cb6 0x14142304f1388f2 0x114c0644f198b96)) (q (w 0x52c0a484b700f2 0x11cc24086ff02a6 0x71410e81a91e32 0x3c4c40c8f0f059e) (w 0x18cc47789131e2e 0xb9c18b863f0c82 0x9fc46d4f13902e 0x1ab440c8f151006)))) (q (q (q (w 0x1e4c789829f0db2 0x16dc40b87c905ce 0x1ebc77f85b51042 0xf6a356cf071e16) (w 0xc1430248db87ea 0xe7c1ff86aa9e17 0x121c2e5811f0b92 0x3c4e452813a87ff)) (q (w 0x208c2ba8abf103d 0x27a42e485930862 0x3c4c34086c10962 0x3c5607b879308f2) (w 0x13bc75486b90a81 0xae44d985a308a6 0x208c30285210afe 0x1ae61138223043e))) (q (q (w 0xca45178d391e15 0x3c1278dc15f1e2f 0x3c6c37f848113d2 0x1b043c98593103e) (w 0x3c5440c86b91e26 0x16dc40b80f71042 0x2b4c41146b98b6a 0x98c40f851f0a42)) (q (w 0x29c4258837d0b26 0x1e4c40d87e108f2 0x87c15c86049e0b 0x57c19483270446) (w 0x244c33c8f051032 0x22f42ff886f126e 0x1ae416f82ed0dfe 0x16d440b882101ee))))) (q (q (q (q (w 0x1ab43d7854f0b6e 0xc0478546b98e3e 0x1e4c35c862e9e0b 0x3c2e09a82ce8d73) (w 0x11444018ba31401 0xf1c40c84b90976 0x1ae440e81551362 0x26c635682271046)) (q (w 0x1692789c3c71005 0x26e278ac57f0572 0x233c07e80c90046 0x5640258cd51db6) (w 0xdec1bf8ef89e37 0x3b8478d86ff1502 0x16d440b88210a42 0x1ebc3f189b10b6e))) (q (q (w 0x88c10f86050d72 0x18bc35682271046 0x14542a449b18f26 0x3b841e288231006) (w 0x1ae435681591032 0x27a44ca45159362 0xdfc23088ef0d76 0x276c24080591006)) (q (w 0x181437f8a3503fe 0x205c4108d491e0a 0xb7c3d785b70b6a 0xca41958a2f0c5e) (w 0x1ab43c989b10a2a 0x2842ef45158d72 0x1ab614183168143 0x28d235cc5b51041)))) (q (q (q (w 0x121c62849958b6e 0x24ca4d8c2ed01d2 0xffa628c26904ce 0x17e435d811f0112) (w 0x209a044c6390c66 0x37208fc5150b5a 0x2f6206ec26f04ea 0xffe074827585ca)) (q (w 0x300a28aca4d14c5 0x21cc1894ee1803e 0x3c6e21c83da9df3 0x3c1a78ec47b1765) (w 0x3a4166411f823e 0x3c8648a813a9e3f 0x2b9a791c4fd0a95 0x3c9e18d8f2581ee))) (q (q (w 0x3ca618b827f0599 0x1bee31c847b0df5 0x3bec2ba8f090b8d 0xb2a795c81f1046) (w 0x1ae2796c205050a 0x18cc7968f2f839e 0x18bc4df863f1112 0x209c3e482e70f26)) (q (w 0x3cc608f87af0eea 0x3cb644486331e59 0x232413f8281187d 0x73c1738f2d0c7e) (w 0x25ec1d383569e67 0x187c31f497b8a92 0x4f279bc8c91e6b 0x23d448a82cb050e)))))) (q (q (q (q (q (w 0x1ebc10386210c4a 0x3ce63c9811f0eea 0xb42078c0f101e5 0x6542f280f1026a) (w 0x3c60cb8289050a 0x24544658ba10db1 0x1f84078820b0c4a 0x1e4c3ba87471036)) (q (w 0x1bfc17482eb05be 0x209c08f8f3905da 0x1ebc7978f310f5e 0x1e4c317811f0eea) (w 0x27c05040f18e3e 0x28615c8326813f 0x8ac1148f050c0a 0x11e44f488231e2e))) (q (q (w 0x2652079c817146a 0x3cb435d413582a2 0x4d441085b701e6 0x8a44c940f38f26) (w 0xc9c15c82bf0c0a 0x3cc175c2df0652 0x4d42da8821039e 0x3c408f87750f5e)) (q (w 0x3ce41388191e62 0x1ae2044c4870111 0x1b641768089130a 0x1f840a881550dfe) (w 0x3a0459a40898a9e 0x250c6a6822b0452 0x27a42ba851f1046 0x4d640f85c90b96)))) (q (q (q (w 0x1dd479785e90ee9 0x1ebc079808905d6 0x3c4413811f0eea 0x1e4c31788191e62) (w 0x12e42468b408113 0x16d44d2882081e7 0xbae08f87750f5e 0x1aec09ac7410269)) (q (w 0x244c09a45e98c66 0xb2c14282eb0c42 0x73c0ac88270bd2 0x1e4c2c985b51042) (w 0x1ebc07880891e62 0x12e208fc11f0eea 0xbb437f813596b2 0x209c3f1881d023e))) (q (q (w 0x22479881590f5e 0x7402f408981e2 0x16b40448f0681e3 0x1522044c7930c5e) (w 0x3aa438f411f8a56 0x17a6204897a85d7 0x1bfc36cc1530269 0x1f8c40e82e50e83)) (q (w 0x265678c82ce92f7 0x18cc4778b599226 0x26fc5d0c63f0c82 0x208440b847901ee) (w 0x209c17385b50b6e 0x2b1a740c8190f5e 0xacc3024f0586fe 0x1a442e34f078556))))) (q (q (q (q (w 0x3a06740871e8d23 0xb9c78bcf350631 0x3cb603885789e33 0x15242a585351679) (w 0x3cbe78c8820967b 0x3c1c11089871519 0x1ebc4138089053a 0x18142188a78930f)) (q (w 0x1ebc110822514d2 0x2b7c2b94f318112 0x91414a4f358522 0x181448c857f1e6a) (w 0x3b5c6aa821903ae 0x2bc4700804d1e62 0x1f8c2da84cb130e 0x16dc40b847916ce))) (q (q (w 0x209c40c80891d02 0x73c16549878f5e 0x5f412e8ae11d03 0x17241cf83fb0d56) (w 0x190431989130b96 0xb9c18c8a690c7e 0x261c3ba817d88f2 0x206c3f085b7102e)) (q (w 0x153c3d788271032 0x1bc5cd425d8a7e 0x1ae24c3c2cf0596 0x26fc320891313d2) (w 0x97441187af05ce 0x20642db881708f2 0x162c795425d904e 0xc6478386411226)))) (q (q (q (w 0x1ebc41382e70442 0x14fc044825d104a 0x14fc2c58f028d73 0x1dd412e88250d72) (w 0x24c46c46b99dda 0x364c6a18c209737 0x3b5e0d38c2f0526 0x25d440f8b671325)) (q (w 0x9742dd881708f2 0x3cbc3d788271032 0x1f2441387af0d72 0x14741368d4684bb) (w 0x21ec45c82cc8d73 0xc6431f886f0c66 0x79c10b48b981ee 0x16b44ba4f039b26))) (q (q (w 0x29c46f4f07903e 0x2a741bb87829e57 0xddc2d24783923e 0x3cbe5ab85850a02) (w 0x14a255ac1c31569 0x2cc478345298d3a 0x2cc62998ad28d3b 0x16b42648ab70c0a)) (q (w 0x3c1c2798b570d3a 0x97612e8eed0112 0xad427c84550b51 0x9a4137829288ab) (w 0x3c1e2b6829a8d3b 0x3cc63e489af0f5d 0x3cc279ac1cf17b5 0x19244df4f31839e))))))) (q (q (q (q (q (q (w 0x21bc7734f398d82 0x22f436c871e9e77 0x16ec40b8afd0dfe 0x23bc31987e3103a) (w 0x16d441286411226 0x9744df863f10de 0x3cf63d787c9104e 0x1eba79fc4810241)) (q (w 0x1ebc41389bf1e4a 0x1347714f258f92 0x39c51a8f0f02a6 0x1d02771c0890f5e) (w 0x1f8c40e8ba10902 0x1c7c77189bf05ce 0x1ebc413825d1e4a 0x205c79e88210f92))) (q (q (w 0x1d0479887748e83 0x3cf441088270f5e 0x13bc5c689428e83 0x25f42c5881f11a6) (w 0x209441088270c8a 0x2243a085b70992 0x1ebc41389bf1e7a 0x3b9a3a0c7750f92)) (q (w 0x3c644134b8d95ca 0x3cf441087c90f5e 0x2e862d787418e82 0x33840e2805912a9) (w 0x25ec7718b39059e 0x207c0d388bd0e3e 0x16b441284c90b16 0x18cc43780890f92)))) (q (q (q (w 0x1d0440b85af0f5e 0x187c3ba4ee384ba 0x16bc41087af1dc6 0x187e3a085b10e82) (w 0xa7428f87731b29 0x13bc4a1831b0a82 0x25d440f81a711a6 0xb7c17286ff093e)) (q (w 0x1a8412e87c90632 0x1d042d684c90f5e 0x22430f863f1742 0x181402483ac8ee7) (w 0x17742c1858506ae 0x1e0424f87e3103a 0xdec1bf851f1006 0x207c2328d65156e))) (q (q (w 0xb444ba855d0ab6 0x17fc47a893713be 0x1bfc38f88bd01ee 0xc6416f82e512f6) (w 0x1f2404488250992 0x73c3a0881704ba 0x20843d787730eea 0x16b430f863f1742)) (q (w 0x1263a085b10e82 0x1a6212ec19d1b29 0x26f4167455d9d3a 0x291230fc1cf1182) (w 0x89c552474188f2 0x3a3a3b9c2b109e6 0xf3c4354775878a 0x26f603b80e292f7))))) (q (q (q (q (w 0x12c2522c19312d1 0x10744464ba19dd2 0x2b2a446ca750962 0x223644684170832) (w 0xd5a6b2c4790b91 0x288c09e4e9d872e 0x15d42188b829dc7 0x7fc0fb8d4c9707)) (q (w 0x3ba602b821c9dcf 0x224a787c5950f2d 0x22946054f259b32 0x1e7427987a09e63) (w 0x3d061158d549e7b 0x21a27a1c3c51019 0x3d1e1e78f458b1a 0x13aa523c0eb148d))) (q (q (w 0x103c7304f4989f6 0x176e2ed85a49e97 0x349a64cc5951931 0x16543d04f4d88f2) (w 0x3d367a684b09e9f 0x168c204837708ad 0x3bec4174f518b4a 0xf0c4314f539066)) (q (w 0x3d346784f55901e 0x3aa404e86c69eaf 0x102c730409d882a 0x3d662798efb0b52) (w 0x2c727adc0c70531 0x3a327aec4790136 0x38a746c1910022 0x11ec52340918122)))) (q (q (q (w 0x26861e489a081c7 0x1512523c8551965 0x5cc1494cb389fe 0x3d8600580111ebf) (w 0x20ca7b1c9f30f8d 0x1cc27b2c86b08f2 0xa241044d679ace 0xc6c440863f1112)) (q (w 0x1c24179886a9ecf 0x1c2407588329ed3 0x145628a8c0a9ed7 0x22327b6c0f71119) (w 0x1634385488d81d6 0x201407786fc9edf 0x3dce0d18d949ee3 0xc6c0c9829d0531))) (q (q (w 0x13cc2d44f758412 0x205c05187949eef 0xcf419b84e49ef3 0x20d4446870a9ef7) (w 0x3df671e8aa4911b 0x3dfe00380090239 0x16927c0cbdb10d5 0x3dc3c4468b8d16)) (q (w 0x3e162c185a49f07 0x3d7a7b0c0631ec1 0x11e47b64f5f82ee 0xa0414189689f0f) (w 0x13dc2a542819ece 0x3d9e1e1886889ef 0x21bc47a863f1e51 0xcc43164f298bfe)))))) (q (q (q (q (q (w 0x2a9c105462d865e 0x288e511813a954f 0x1c1a7c4ce610b49 0xf3c4a14f8b86fe) (w 0x3e367b388129287 0x194a7c7c3c30f79 0x15fc2d24f91814e 0x5c3314f938576)) (q (w 0xaec0054f958026 0x203c29088109f2f 0x3e6e1e188149f33 0x1eb264ccc991dfd) (w 0x163442f4eff9f1e 0x1bfa7c7c975103e 0x14b45694f6f9ede 0x2c00a867e9f3b))) (q (q (w 0x1fdc47f4f9f8022 0x20c247fc75d109e 0x4a27d0c86708f2 0x38927d1c30d03fa) (w 0x15fc77d4e2583ee 0x3e9e78c87309f4b 0x168a7d4c53115a5 0x73c5614fab8afe)) (q (w 0x3eb604989689587 0x2b0a7d7c47b0ded 0x151a4d3c1cf134e 0xe042324fb183fe) (w 0x7c474640f581ea 0x542c786768703 0x3ece5f2800b0022 0x1e8a7dac58f1d31)))) (q (q (q (w 0x1c8264dcfb51936 0x2f0a7dbc7b11d46 0x3cc433a4bc395d6 0x1eec45e872a9e63) (w 0x3eee1148e3a9f73 0x3eda7dec0e91445 0x23044074fb79816 0x73c4314fbf8f5a)) (q (w 0x22f43984fc18f7a 0x3cc45364fc38f82 0x64400a8f609f8b 0x2d44b08e309ec3) (w 0x3f1e2c5885a92c3 0x21aa7dbcfb70de9 0x17327e4c815078e 0x3f2e176813d01d2))) (q (q (w 0x20c2780cf010f5d 0x3dc7854fb99f72 0x3f3675e88289e17 0x3f3e41f87b30e46) (w 0x22327e8cebd106d 0x1644394488d8b1a 0x16444174fd38e3e 0x1b3c2c986e29fab)) (q (w 0x3f667a389929faf 0x54008800b0e99 0x3f760e488929fb7 0x204a7cfc8511f3d) (w 0x3f864068fdf8b16 0x3af47edc82d1fb5 0x3f9615587709fc7 0x28d63d78a350599))))) (q (q (q (q (w 0x3f9e45e8eb10279 0x29aa7dbcfb70e29 0x10f43624fe98136 0x3f9e20a8fe69fd7) (w 0x3fb643584870e11 0x209a7b2c3cf1ec9 0x39ca7f7c6eb086e 0x61c0dc81c1165a)) (q (w 0x1ae414c4ff1855a 0x3fd6605870c9fe7 0x205a474c2ad11d1 0x16444304fd59faa) (w 0x10dc3714ff7904e 0x3fee7cc88149ff3 0x36527fec5410786 0x3e642e54fff8d3a))) (q (q (w 0x387422b5001902a 0x16a42ba840b0b8a 0xec270ec4f31df6 0x1044047441b8836) (w 0x1f62208c127025a 0x115a801c7d30b16 0x39cc6bc90058b0e 0x3e3c27a8efb09e6)) (q (w 0x18a803c5b70b76 0x16dc7a3500992f2 0x33420a84ad200e 0x2d146bc50078562) (w 0x20d47a984f30abe 0x14fc15887e71faa 0x10547ae880519fe 0x35e27aec5910b1a)))) (q (q (q (w 0x13cc341857d08ae 0xac47ea88351ea6 0x22947f34f538a7e 0x3d4c23c84b10d02) (w 0x16442c68415095a 0x229e23c88a69ea7 0x3f9e4198f6d0f79 0x3d747a988a71639)) (q (w 0x229e803809b019a 0x188c0e78aa71585 0x17fc3018fa111ea 0x21b47b6887b0b6a) (w 0xac445387c1106e 0x229e04d90070b1a 0xa4c22b836114e5 0x39cc6bc826d0b0e))) (q (q (w 0x2a9e1588efb09e6 0x3d1a4c1c01d1305 0x229c15881c90b5a 0x38747a341c9886e) (w 0x11e4258867b1226 0x3e3c43685bf106a 0x33425682b10b72 0x7242c68437082a)) (q (w 0x5920e4c1c90b66 0xc1437f48a785f2 0x1ebc11489b1064a 0x309a70ec605104e) (w 0x3d4e14c842f004e 0x2b542d184470a01 0x7e40974f5d8562 0x594803c305064a)))))))))) (q (q (q (q (q (q (w 0x21bc33c8f56a017 0x3f0e7e18836a01b 0x15842b78b6115a9 0x168c270857296c3) (w 0x10a42cc84e4a01f 0x10942718d78a023 0x35cc807855f2022 0x13b2807cb61052a)) (q (w 0x10ba809c291084a 0x404c14c901589c6 0x15b42b18ad50b46 0xc925b0cb61201e) (w 0x168a807c2291f62 0x1c478d50139afa 0x19e4561845f0962 0x21bc1cc88f5126e))) (q (q (w 0x11e443d8a610bfe 0x38744c94f1b81ee 0xa5411b82451c3b 0x16d44108f1b0126) (w 0x205c413881b0f5e 0x3d942584f1b8a9e 0x20da447c88f1ecb 0x2cca80bc7c101ee)) (q (w 0x3d7480cc2291aee 0x2a9412280630ac6 0x406e101897916c2 0x3c6a80ec36514e5) (w 0x3c6e2db81c92036 0x3c6a80dc203128d 0x35544474f1b8562 0x2abc0dc89190862)))) (q (q (q (w 0x407e04982ad030a 0x223c218856315a9 0x16dc049901f1e82 0x158c28e488f9e36) (w 0xa5414c81a31e82 0x223e78d82ad111e 0x3c6e05d80c302f1 0x3712447c5b9111d)) (q (w 0x2c0411781650602 0xcf459f501f8316 0x13cc3af8baf1af2 0x408e5228d72a043) (w 0x13cc53d84251af1 0x408e0499022a04b 0x209c3d787411e19 0x251c806813c9e1b))) (q (q (w 0x3c3406184250b76 0x2b5421880930406 0x407c2798f8e9e1b 0x403615884ad0406) (w 0x180c31183c51f7d 0x30c2128947027a 0x2b542d18f0d201a 0x408c03d825304da)) (q (w 0x72406682030562 0x11c2786c093111e 0x13cc73941098212 0x403615882691ba2) (w 0x10bc7a8840f0b11 0x1fc03b8083200e 0x39cc804825309c6 0x1ae4580901f02ca))))) (q (q (q (q (w 0xac414c829512f2 0xac47058e72a00f 0x408e2c58f42a03f 0x195c0138a7319e6) (w 0x401c813c20309e6 0x80c1588299203e 0xe3c44c5007895a 0x223c7869006a053)) (q (w 0x73c4334f0d819a 0x26d462550078f82 0x312a815cb37184a 0x40b612d8b37004e) (w 0x152a7b9c1871ee5 0xab46ca81bd0456 0x40be4478f0d030e 0x3dcc81781891a8d))) (q (q (w 0xab444781871b2a 0x96c2154f0d9e1a 0x409422b502f9896 0xa546bc840b06e6) (w 0x3d642798efb14f6 0x40746224f598562 0x16f42648f58a03b 0x12b40668f0d111e)) (q (w 0x25e47178f7ca04b 0x80c8128f7d8562 0x31344c950259e1a 0xa5414c84e30492) (w 0x2c72818c2b1203e 0x4074413881708f2 0x40c404989d30b7e 0x72410185bd0992)))) (q (q (q (w 0x40768128f0d111e 0xac44bc8ff31549 0xd341bb8b529fe7 0x2a941208e730a02) (w 0x40741018b538562 0x4076786888f204a 0x39d615681871ce9 0x217273fc1871cfd)) (q (w 0x40d643490338b16 0x3fc459988a71a71 0x334786901d095a 0x28ce5198d7e914f) (w 0x35cc2c384e31621 0x35e44bc8e3d0022 0x4ba6bfc2b10b4a 0x103c2098165020e))) (q (q (w 0x35bc2c48b9f03f2 0x33046bf818b05ee 0x16fc5198b430176 0xac421885a5095a) (w 0x2c04209900a9467 0x39b416c8f4b1cc2 0x25e42d28a33052a 0x10c425682030562)) (q (w 0x229c786888f019a 0x181a519d0250392 0x205c411852108f2 0x2c42303c8271042) (w 0x33061b28acf080a 0x35fe0d584e3128d 0x330430380930532 0x16942de85750b7e)))))) (q (q (q (q (w 0x181e10182b11af2 0x28ca660c3650859 0x10c4786888f0c0e 0x2d4c81281c9114e) (w 0x3c344478203204a 0x28cc4478e749467 0x40762188ec8a017 0x2182812cfc710c9)) (q (w 0x367419250378b16 0x6240c38ff11a8e 0x28cc805901d055a 0x223e4478f0d114e) (w 0x440c8800b1c7d 0x28ce575888e914f 0x274a71fc57b0a39 0x6e41924f0d9466))) (q (q (w 0x223a805c293154a 0x3af440b501d8b5a 0x311281cc7af1042 0x16c40499039148a) (w 0x72478685af0992 0xfc2522d01d111e 0x38ae0418d7d1c56 0x1dc5cf896b02c9)) (q (w 0x94c03185d300fe 0x2cfc2718b570b46 0x16c4715842b085e 0x25e414c82951ee6) (w 0x269c40b503b925a 0x16bc81d87af1042 0x64c14a82370b62 0x12b452282b10532)))) (q (q (w 0x223c80e81c9019a 0x2a940048252934f 0x16146ca81bd035e 0x94a522cd790b4a) (w 0x3d765528f5d0b0a 0x40ee0dc85d31665 0x3d740c38d950a3a 0x1bec7404f5d8176)) (q (w 0x1efc41a870b0df7 0x1c1437d882ea07b 0x409481e858b0f72 0x6e459982df0612) (w 0x35f450481af0b62 0xa5414c82370a3a 0x80c2d789931eba 0xdf7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874275668825586712615),(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(36,117660630597718),(37,58337349292467648046801043),(48,113261375897743),(49,1026919683100868776),(51,1094498417932353582),(58,544757697290793403921059741836),(66,8458230325794783856397525666996250),(67,85837127803408787347546131),(68,117660227911766),(69,981886983818403975),(72,534854176828936406932898627730),(78,6715326495140123959319),(79,117570471175457090184601610),(80,106115490029728),(110,851279846114009238),(113,3579078226246335963158),(114,972878685320454167),(118,16175169737),(120,927837190884548746),(121,1026944424797028512),(122,12765628834200420605963),(132,8117553796212875042955),(139,557139818393957665187208216715),(140,64080595611984007657504902),(143,139104396075184),(154,1026944423119028381),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,20771499906162922329044076764288475183),(191,14905419600110310195234),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(204,11142887389289425362991),(205,10847144912192706764806),(214,819750800968704134),(215,1035923583082487942),(216,1035927981128999046),(228,477900169350012179683788185625),(233,10994736881380184383498),(239,1058448728514674830),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(280,131954281685166),(281,14497022057),(284,16616688732438838669006218255830958086),(285,131956025802831),(287,11289920813158069854226),(295,837771247530205330),(296,56826413423925238221193362),(297,1089973376486105234),(298,1089973376620322962),(301,1035943925054292115),(302,73146875104243433854066857),(305,7707625168855826912316079257256002),(314,292766413452714010),(320,35737819275295),(347,106115020071065),(350,1425454),(365,842269348727054478),(373,7896026205551489368087),(389,76473561164692741804105885),(399,69823878667341090608521391),(417,1805998431794724930),(438,963883583378350214),(439,1035941177416278150),(440,8486466158039662133442),(444,127008090169542),(448,1026919682966642856),(449,32040223946947669793529866),(450,12175328519691929477130),(457,1053962173398221003),(458,1053962173263995018),(490,486447588594638895),(493,34458075595187426402336786),(501,1089990970954121427),(502,981902380739747986),(503,1089988771796639890),(504,1089990970819895442),(505,1089990970954113170),(508,8458074324795364698291946002014234),(511,35738087579677),(520,465519862336850895076083253388),(525,1504250109868236874),(542,157236001497113),(550,1026940025743884441),(552,123708548309145),(554,127007083389081),(557,8966090515553747280019),(561,8486488679886425268418),(578,14942425704640249831490),(585,8412710713539151020189),(592,9335079443521531822237),(593,569517707998561919609278292118),(595,1135030266232520860),(596,932353984919879819),(601,3947873480190435123238),(608,194621209362531),(610,8634116677871190270156),(611,1062978720112394410),(612,16242262243),(613,15705358563),(628,70126220951342823417389230),(632,197919140266024),(634,1135039612953878729),(635,132506654736553),(640,1080992019110232232),(650,3948017612972643049501),(654,1099010265910280359),(659,13429734148749316948012),(660,2515296122368525333366585419956258),(668,1135039063399416012),(669,1135039063399415980),(670,1135037413930541228),(684,1053962174002225353),(686,199568541573167),(700,4317051569788667977746),(704,8966135550450710519986),(708,1135041812513849524),(715,1751962934055714870),(725,123708011634841),(742,1292566082363998234),(743,1139543208419901470),(747,8043492043707663343646),(749,1089992620355592376),(751,14351864145614343323654),(752,120410415939723),(753,14942159955973048975366),(754,14315123789751604543522),(755,15089887040847405711394),(756,8892357585753643434160),(757,3023169),(758,67707778822618181855805591),(759,3547451),(760,3121439),(761,3449113),(763,3416349),(764,3514653),(765,7342218522535402266698),(766,3023135),(770,963869287847886934),(771,188590895143650928649014609596070547588100455420780575),(772,14499591230488700059682),(773,14647165183078376472610),(774,106115422724249),(775,1819516928466272310),(776,788217906391629963),(777,3186983),(780,11031603344631304355874),(783,481918149437284378),(785,3481903),(787,3547439),(788,282280554095039643588122443794),(790,43435205845018),(791,16242098231),(793,3383611),(794,100615380688935),(797,8043483046404751335483),(798,80273610948675),(804,3547457),(805,3285347),(806,13097697254072893694018),(807,1135039612953886923),(808,1824012830304206914),(809,711649014735487006),(810,1837523629186318402),(811,1085495614979235974),(813,3383631),(814,1053962173465329862),(816,972895731106177177),(817,1035908187906162790),(818,3383639),(819,3449175),(822,2842945),(823,23287029786),(825,3514715),(827,1089951383434608754),(830,3514721),(831,1080944184179867760),(833,1135040712935071945),(834,702641815480746012),(835,222109000056931),(836,8892199938323725557814),(837,68916741630317993651536053),(839,2974017),(840,14020354227077420752956),(842,32342381650910976496189482),(846,103916131229862),(847,7896138818633998917771),(850,131951596675096),(851,4612122915974116999197),(853,4317051569790144495668),(854,1441187618913443863),(855,1013423729370775712),(856,29058670652),(857,828762948696940713),(858,11585118278274758623261),(859,1950108670390165526),(860,623994928667391452265783386279),(862,209463475404888),(863,1098997068817916055),(865,3383659),(869,684627416971264024),(876,1026944423119020189),(887,1418702609883955260),(888,4908875494824631247585896018624655),(893,23112693357173216347412322528322595942170045890607),(903,1089990971021189321),(904,1026942225236975816),(921,1040455772629557383),(923,819735405792378934),(925,837749804301860922),(926,864771402066083904),(927,1878069771875614780),(928,4612122917624927969311),(930,927821796849270862),(932,1747451636638908482),(934,981864992377716826),(936,1008886590141939808),(937,1414228693312036890),(939,1441187618846343197),(941,1135039612953886924),(943,1085494518957662415),(945,132505983885488),(947,1135006073687965820),(948,544759813907237043329574289551),(949,1089990971155439762),(952,139102717935797),(953,72846377683815101770375336),(954,927840490828922977),(955,1040450275608486035),(956,1040449725315375251),(957,127008089907353),(958,9039931538342447481026),(959,1139536065151385760),(960,127008761307337),(961,9335147007963316027569),(963,175926223003677),(1014,123617277192009961460531234),(1068,720663361889706131),(1079,3383583),(1080,2629919),(1081,176473696845846),(1082,113813010866315),(1083,113812742332551),(1084,19260776508),(1085,1288079525166702614),(1086,783720354011013254),(1087,29058670648),(1088,35737886253078),(1089,113812742267015),(1090,8264979067335235330075),(1091,1094503917571219657),(1092,3383599),(1093,8486484160886587252763),(1094,73148055569716076792700959),(1095,623980117222848017455126929433),(1096,131956831207521),(1097,131951999328286),(1098,176474770718758),(1099,100615380738099),(1100,127008023109834),(1101,117659959279646),(1102,113813078196363),(1103,131957099675745),(1104,68916594069877852527411339),(1105,13892804747),(1106,3547423),(1107,1026919682631073959),(1108,508966138500472874),(1109,113812742398087),(1110,8855419025868775497821),(1111,12987588811659330461784),(1112,2482463),(1113,8855139778499468304443),(1114,131953878376506),(1115,131956429242426),(1116,55617339620467223978008607),(1117,131954281029696),(1118,157236270161951),(1119,39881627086777164891029225775240962187),(1120,166033436925999),(1121,8043712770668483002454),(1122,968374535870169230),(1123,76171219020332837369381058),(1124,1441220604597854264),(1125,157233854013465),(1126,1445688469694529562),(1127,1013416029701980302),(1128,72846340947973834312057026),(1129,1044962122311065775),(1130,68311392862410090492641326),(1131,127557778735257),(1132,35738154688534),(1133,34458075608699324796076050),(1134,932341340871843994),(1135,963850593868234838),(1136,6715330993791345016878),(1137,76168193357941247314985006),(1138,436899747295928380),(1139,3481935),(1140,1085473625350676640),(1141,3121473),(1142,25569009724),(1143,3383643),(1144,3579082731499056414794),(1145,2842939),(1146,3416379),(1147,2580767),(1148,3121499),(1149,1134987379708313724),(1150,9298010295745849467036),(1151,72539681625894415052931112),(1152,9335079445721964413122),(1153,1094495120471548102),(1154,35737886384166),(1155,67705712620638843091812430),(1156,8264857495984155508782),(1157,792729753295634571),(1158,869298093920985248),(1159,1139516820342284448),(1160,1040432131183337622),(1161,3416445),(1162,3514655),(1163,134154848501913),(1164,1094493469056270503),(1165,123709555384477),(1166,932341891634380959),(1167,139104530137272),(1168,986407080079573139),(1169,7084265876919165763648),(1170,7932924192900087103622),(1171,842260551895662682),(1172,788217356300238987),(1173,842269348257251467),(1174,14430003350),(1175,932341340804694166),(1176,133055269830720),(1177,1085473625686343855),(1178,35738154819622),(1179,3416411),(1180,9335079445721628868802),(1181,9335137992516784636088),(1182,127008023109774),(1183,139104530268376),(1184,2744607),(1185,1049456367767396438),(1186,139104395829424),(1187,932353986195079302),(1188,1085473625686253728),(1189,1139543209829310624),(1190,113813211955339),(1191,1035945575462789254),(1192,8892326051758548132001),(1193,1044962120432017583),(1194,1040432130981970062),(1195,1950109220213071898),(1196,1134992872366907451),(1197,8929061886975671803965),(1198,842269348726947979),(1199,15503745190),(1200,65289927314005958895829145),(1201,8265123215508995563547),(1202,842269899086880907),(1203,932347939015483531),(1204,25841073643542),(1205,9334975834338937225364),(1206,100067437764751),(1207,972895731307430035),(1208,134702658117778),(1209,869295345141883022),(1210,16242098279),(1211,8486340030308973068315),(1212,1876152),(1213,138554572243041),(1214,3481969),(1215,1135030266030686301),(1216,1085494518286459078),(1217,127007485780103),(1218,94905289007684416478355482),(1219,52174511276858908223245567086349860904),(1220,132503567728809),(1221,118211392684167),(1222,864792845160399020),(1223,1695939),(1224,4612208495362153349176),(1225,131955757424726),(1226,63145348290970494991996903881989120026),(1227,1135037413930401964),(1228,113809588076679),(1229,226503757889592),(1230,292766965087748122),(1231,2398346977999235465242),(1232,2292159902540046309876428223627270),(1233,16616688737389691836617105506075492358),(1234,1360145915297783846),(1235,4685714519520502856751231021604889),(1236,562999985562935327),(1237,175930249584669),(1238,35738154819626),(1239,562985691509022762),(1240,4612122900030191558685),(1241,7969822170901023391804),(1242,113810661818503),(1243,183631797149770),(1244,8633913992245169733770),(1245,67706930164301651246252182),(1246,7969822200590522040467),(1247,175930249584699),(1248,173177443942456),(1249,623980117333645621125616820380),(1250,5111763965556690314089785361506460),(1251,76171218835662161023672476),(1252,6863008486290155315225),(1253,3121467),(1254,932333094467453063),(1255,1058466322848465038),(1256,16107962574),(1257,16107815009),(1258,131956429406286),(1259,118211393175753),(1260,3481963),(1261,103915594293390),(1262,96218677321870),(1263,3416427),(1264,132506990731465),(1265,133057014022241),(1266,1013416029702013078),(1267,4612208486017445355549),(1268,14020088508102268911676),(1269,68917073721256414755258518),(1270,1013428127551529110),(1271,15101239507),(1272,8412728725739107090582),(1273,131954280882240),(1274,1040449725315760270),(1275,68916704772862492213305538),(1276,68917073748282960992862402),(1277,7084252354570109820987),(1278,118211594215559),(1279,8412710711340798935190),(1280,113813010899103),(1281,1013430327178846411),(1282,1080969475833340072),(1283,8412728726839155589314),(1284,968389382498336903),(1285,123709823377565),(1286,1026944424662892738),(1287,986404327542407310),(1288,7084387452663326171179),(1289,134155922235561),(1290,9298249011818089087188),(1291,8412728729038447247554),(1292,9003092098339969892552),(1293,118759605280937),(1294,72543519035104939872608395),(1295,1058442130840871051),(1296,113812742332555),(1297,25841342079002),(1298,932356186829086879),(1299,69519986937908557633470598),(1300,8486326530506415587462),(1301,69519986919886462005698694),(1302,15101255840),(1303,106115020226720),(1304,8301904115868982468750),(1305,596745436358569651407346196505),(1306,777492239024432028772729323570),(1307,977398780709625990),(1308,1094477526070509718),(1309,1094495120471548054),(1310,8597223194671707512982),(1311,129207314800838),(1312,16376332457),(1313,118211594494102),(1314,5132048862224091231889720836808878),(1315,1089970077414260850),(1316,1288077324264357913),(1317,828762948898046099),(1318,2842911),(1319,21139546138),(1320,8892371043767577747516),(1321,1292566082363932698),(1322,26296350451642499535708185),(1323,123709488251030),(1324,1441220604597829661),(1325,13356005721448725102666),(1326,16175128752),(1327,869298094524833945),(1328,3394610777814538117142),(1329,104576031414278396255133725),(1330,9298244509318241878237),(1331,72846340898429289400500397),(1332,4612122917624928018491),(1333,1288061931101593622),(1334,104576695564619044209549341),(1335,1040449725517127830),(1336,12765709902292852490266),(1337,932353986195153054),(1338,3579082731499056414746),(1339,129206509478086),(1340,133605159788725),(1341,132506655146182),(1342,1085494518957400233),(1343,1932094823784398874),(1344,4612172457219889520669),(1345,1035925232752582790),(1346,1139516820946149533),(1347,113813010768011),(1348,932332544376094859),(1349,4612172457769041363003),(1350,4612172457769041354808),(1351,134705275666645),(1352,8966104026902922125513),(1353,118761685926023),(1354,13893189767),(1355,134154915602585),(1356,1094507216106094805),(1357,123708011675801),(1358,139104530268344),(1359,69521204589670402503540930),(1360,73753330469601033963888840),(1361,15101296855),(1362,8486331036855090659496),(1363,2810223328393717148566990025089894683858157720),(1364,824256049930616982),(1365,131956429144110),(1366,130307229155533),(1367,869295345343209638),(1368,950360688727310483),(1369,127008761381033),(1370,1040455771153162409),(1371,127008761110697),(1372,14794797708855044898882),(1373,70126220951341723301773506),(1374,1044960472574132436),(1375,134156593717464),(1376,9335137988668561154249),(1377,94904624852840169098043423),(1378,1080992019110232231),(1379,12765561280205473407007),(1380,123709555220639),(1381,3394610782210705539094),(1382,69521536631063729275470018),(1383,1040450275608510671),(1384,4612203982417885093917),(1385,16175169767),(1386,134154915684535),(1387,1022417731398590602),(1388,3394610777814941007898),(1389,1035947225669820618),(1390,1562782060006162458),(1391,119861331779735),(1392,277331515939669829996165742636),(1393,1974501),(1394,27716214810),(1395,21542199322),(1396,1855551770315939896),(1397,16980517057),(1398,128106460790951),(1399,10551947485558790660121),(1400,1094475876803010707),(1401,8486466158039729242251),(1402,9298244509318174769373),(1403,579425459663930110101102878920),(1404,579425459663930110101102854338),(1405,824246703410593939),(1406,940939013525403965817992208413),(1407,157234122448925),(1408,8855306451275415355552),(1409,1085473625619144864),(1410,118761685434451),(1411,12765709898993713274909),(1412,73148498570860252624249006),(1413,869298094457725081),(1414,118211594018951),(1415,14020088509751939129436),(1416,8929206035155875692742),(1417,127008761372873),(1418,31738066351063605577056290),(1419,4612208489316651565116),(1420,19194372127),(1421,127008761258150),(1422,436899747295649814),(1423,3579078226248617910301),(1424,1585335794821431325),(1425,183632065585222),(1426,1040450275608019079),(1427,127557845917865),(1428,7637780809464249835658),(1429,8929264583050610270409),(1430,1094477526137757862),(1431,1040450275608092807),(1432,139104396042413),(1433,106115490046128),(1434,8560329705972183711912),(1435,8929061901822569136274),(1436,8929264565456209174663),(1437,21476352065),(1438,8892357580804297457837),(1439,1026940026482163906),(1440,1026944423790395552),(1441,1040450275608289415),(1442,70126220951343373106135234),(1443,106114684551321),(1444,9298249011818089128152),(1445,76171255945347832521400536),(1446,1135040163179331785),(1447,132506923630797),(1448,4612208486566060326968),(1449,5111766455643270619336960078364840),(1450,70428452361209932601024662),(1451,139103791669429),(1452,69293027771475730904177011535785713690),(1453,132506721919145),(1454,1135041812513890484),(1455,842273746773524627),(1456,8966158069547218174135),(1457,118761551487157),(1458,8486470663288824971407),(1459,8892371043767577747515),(1460,127557845835945),(1461,127008090022057),(1462,1139543212648235177),(1463,864788446912536744),(1464,9298249011817350627508),(1465,126454441336862),(1466,15101263965),(1467,123709488210123),(1468,1288059732078313497),(1469,623994928667391452267931140296),(1470,66499000473371151367766155),(1471,869297544769167533),(1472,73450729886136926427553966),(1473,9039881945962806476829),(1474,13893156939),(1475,131953543487662),(1476,1040451924875927757),(1477,1044962122311327951),(1478,562985691508891674),(1479,118761551495349),(1480,118761685901447),(1481,1139542662556877013),(1482,9039931532844889342146),(1483,8929206035155875651785),(1484,19194404895),(1485,83017490464799),(1486,202325776801900),(1487,106115490046112),(1488,123323420671525002857349186),(1489,1026942225639629000),(1490,8855486620551492485288),(1491,129206508961931),(1492,972895731106373779),(1493,1094493471136735379),(1494,13624508557),(1495,1085494518219399373),(1496,1094493471136465043),(1497,12765561280206010277917),(1498,116009685147786),(1499,113261912268854),(1500,123159128227894),(1501,972895730904776839),(1502,123157517049910),(1503,131953609941046),(1504,6715331001493094449206),(1505,1139516820811276342),(1506,113261912399926),(1507,123157516771382),(1508,563003285641371677),(1509,131956429209654),(1510,1080977172481187894),(1511,6715330993792620085294),(1512,127008023109707),(1513,14020088505352482938909),(1514,113813010899083),(1515,3947895998738931843119),(1516,35738154688538),(1517,562985691508981786),(1518,103970904394658978847711239),(1519,8412728729037172129949),(1520,8412728726288393060509),(1521,1441187618846318617),(1522,819754099772031030),(1523,3579078226249758515226),(1524,1085463729074946190),(1525,932356186829086859),(1526,981904030141407378),(1527,8486322025257252274310),(1528,9003105606938620502163),(1529,72846451646456524242100418),(1530,132506923172011),(1531,1013397337870123150),(1532,113812742463647),(1533,227054453342278),(1534,6899902026121131114550),(1535,8117409665079062012051),(1536,869295895300268189),(1537,1049465169229701254),(1538,7121262956105425625142),(1539,94905289007702009469853725),(1540,7121240444704291709071),(1541,157236269932573),(1542,131956429013022),(1543,309519165923766777377276010522),(1544,20268245039),(1545,8117553796213210955915),(1546,1103514961828012178),(1547,7969961822627082592394),(1548,132506990272685),(1549,9003056068442566787266),(1550,292766965087682586),(1551,73148055835491134084399250),(1552,873796744135131270),(1553,8633913992245169840270),(1554,599232499111764944048062873743),(1555,8486470663288824971398),(1556,69521315270132641979064454),(1557,123159127662688),(1558,131956429406304),(1559,1040432681274695830),(1560,7158124910807975280774),(1561,113812541137055),(1562,968387731083485319),(1563,8043748777478558138458),(1564,8523413684433464967302),(1565,133605696028768),(1566,968391031765778567),(1567,2213875028714106208294),(1568,968376734960574611),(1569,7932816107608877383704),(1570,1040455773166624934),(1571,69823878766432928203858114),(1572,69823804979453883109982342),(1573,599232499111764944048062873734),(1574,968382784086392978),(1575,1418684464183353370),(1576,1085473625216540847),(1577,125908511481958),(1578,1085473625619234989),(1579,1044962121573064870),(1580,128107534688406),(1581,127008760782983),(1582,1080987065670254726),(1583,972895729025728659),(1584,123157785485370),(1585,824246153117778006),(1586,963870386017198219),(1587,6752224487990373728342),(1588,130873009199294454394380330),(1589,7158165463547197513866),(1590,35737886384170),(1591,9298244509316563935374),(1592,132506655146150),(1593,41875347299334766884662372359449338012),(1594,15100805273),(1595,127007485845639),(1596,1053963823470960778),(1597,1049465171377447046),(1598,14020088509751939129404),(1599,932333094467387531),(1600,68917073730261963869634699),(1601,1035947225669755014),(1602,720663362090942603),(1603,131955221282874),(1604,1080987069697228864),(1605,1008911877231206464),(1606,126457662259255),(1607,126457663111246),(1608,131956831862896),(1609,126458871070816),(1610,1080969470195392576),(1611,292764765795901465),(1612,15436791990),(1613,16242229430),(1614,7600896314770914394139),(1615,8855274911783164182555),(1616,123159665098848),(1617,12765628834750780792858),(1618,1080987069696950302),(1619,131956832125040),(1620,131956429291584),(1621,126456052301854),(1622,1080981572138311766),(1623,96721149830549149864886302),(1624,123159664451680),(1625,16175169705),(1626,69521647212432485109850214),(1627,564559297937638673671957897362),(1628,837768498281513018),(1629,788217906391621767),(1630,131953878229050),(1631,8412526042313250930856),(1632,1040450275608486038),(1633,113262180704314),(1634,113260301787166),(1635,810742502202261534),(1636,37783101309053012338475037),(1637,131955221053470),(1638,864790096045736000),(1639,113262583488576),(1640,7084337941660231131200),(1641,123158187860032),(1642,7158151948349799022735),(1643,132502963724459),(1644,72844938756707060769087634),(1645,113262583357504),(1646,123159128309824),(1647,7084391984856363483200),(1648,8523413693231168536710),(1649,1094503917571063974),(1650,101716571013289),(1651,995415378779332754),(1652,824250002012627091),(1653,123159128260666),(1654,6862977020473640075402),(1655,16108003425),(1656,138552290541665),(1657,133054732320865),(1658,139104395583661),(1659,123157785206842),(1660,131951865110556),(1661,128656685744225),(1662,8633778846316015902747),(1663,1080983763846643791),(1664,1080983771161567322),(1665,977399328853844022),(1666,968361891486474387),(1667,73450730012249808406995078),(1668,73148055835466941607329927),(1669,968370137823658119),(1670,133055941034098),(1671,128657893703759),(1672,138553499172988),(1673,15033983055),(1674,7932924197847889428614),(1675,968374537145409671),(1676,8523413693780991615123),(1677,68916704768357243050016915),(1678,1089994819513245842),(1679,4543804502870635784723267683778700),(1680,7969961801183921356935),(1681,62266099893248066636038278),(1682,510089935692546074918104678534),(1683,119860592648282),(1684,56826413405907541311021203),(1685,869297544769216672),(1686,113259899133976),(1687,1008886590141939825),(1688,13826023521),(1689,15369617521),(1690,1135028616763613340),(1691,9298172442926029996188),(1692,106114684625056),(1693,8633787863964255625246),(1694,65289927304997658451706002),(1695,1040455770549117063),(1696,1044962120163614886),(1697,96768768532615),(1698,8892141388779454971934),(1699,623994928667391452265783394471),(1700,1053944579802652841),(1701,1139516821147680944),(1702,132506990731440),(1703,133051511005214),(1704,16174751913),(1705,113260301656094),(1706,16174678185),(1707,132506721837225),(1708,133053122068510),(1709,1085495615516033054),(1710,4908912642396202648349303235002568),(1711,117658348216350),(1712,133051510874142),(1713,139102583504926),(1714,14020088509750865256508),(1715,9298140884736309698590),(1716,127008761045161),(1717,131951999180830),(1718,2842927),(1719,869297544702066861),(1720,4746653366473757432138642799214726),(1721,106115154460838),(1722,118761685573767),(1723,132503836164269),(1724,127557845917879),(1725,869295345141883040),(1726,134704335896755),(1727,70428452320659943097426078),(1728,1103483076057931942),(1729,7969961819877766783126),(1730,6752183951195412414550),(1731,532369531816789994538309599262),(1732,70428415467721786926940354),(1733,8634085116382599127127),(1734,8929233021562488823895),(1735,1139516820946280621),(1736,72846193198358316763701416),(1737,96768768655499),(1738,8929061902373466046630),(1739,7121294485151041167390),(1740,8892199937224012447774),(1741,129203220398110),(1742,8929075413172348158118),(1743,128104850071694),(1744,532372856252041408883350126726),(1745,64986662710816038026526806),(1746,8597218683924583137414),(1747,4746653365566915461945481910894726),(1748,118211594494136),(1749,15570763865),(1750,125909115519128),(1751,123709756276893),(1752,8412728725738905682080),(1753,716156463526002742),(1754,1008925627905581208),(1755,73146875099735434166681735),(1756,4612208486566060294173),(1757,752189109372567687),(1758,1932112966128959517),(1759,1139516820879220912),(1760,626466575771387920914379538600),(1761,8744810635517526139046),(1762,869298094457921712),(1763,73752887725212070577709239),(1764,37782916841612276182507549),(1765,4929100957977402469016370397888576),(1766,828762948898119827),(1767,599232499111751435999570624679),(1768,4908912633630383511871285630451880),(1769,16175112368),(1770,69521204589668203077222534),(1771,1085473625417834669),(1772,101167351849095),(1773,106692315775975040330727453),(1774,824246703410618515),(1775,9003092073048182218919),(1776,1094475325906346131),(1777,601696894284332867983982583872),(1778,13356005721448725102634),(1779,38884584370724171464149310769110007942),(1780,113810930253963),(1781,9003092073048182218902),(1782,16242204843),(1783,126457662546022),(1784,1035951067181662287),(1785,126458870505574),(1786,131956429406321),(1787,68915560944106289157628051),(1788,828762947488833683),(1789,824246703410593945),(1790,1089999768255258822),(1791,73146875104243433854083241),(1792,58639691477383589835980938),(1793,58639654547857848767987850),(1794,127556033904821),(1795,7637740263321761865758),(1796,113811198763143),(1797,1044936280902115478),(1798,4624869764775942602002249773301894),(1799,8412584591307564245134),(1800,72544072590558885479588012),(1801,7195054434899507363926),(1802,123159664549984),(1803,133055941099616),(1804,16309338339),(1805,12765628834200420999194),(1806,343040186620158840487297621211713787805727),(1807,13355924648408021327914),(1808,1135039612953886861),(1809,9298023757610624966720),(1810,139104395698349),(1811,8043492070650799120522),(1812,1058442681200779430),(1813,599228873404343367673035808947),(1814,68915893012529460567990440),(1815,1085473625619226797),(1816,968375087236792473),(1817,68917073748281861346967709),(1818,133054732320881),(1819,133057014775922),(1820,8486204904174586142811),(1821,124806650757288),(1822,8412557571359201657000),(1823,9335147007963316027559),(1824,8412526040113757872262),(1825,1135041812513841332),(1826,564558995558641344821335548071),(1827,106115489980585),(1828,5111773883888338342963127003054280),(1829,932356185419800747),(1830,1012654900665982928595003260938),(1831,6936818042713054355603),(1832,7121285483450149871763),(1833,896317493198766215),(1834,68915671629080378624761991),(1835,16242204859),(1836,65591568229887283272237190),(1837,5829869268257387700254),(1838,8265123242997524987979),(1839,8302012201159990853766),(1840,9298262511619103187123),(1841,824254950485901447),(1842,6936818046012461760659),(1843,1085495065290563751),(1844,968375087236792467),(1845,1040432681274720431),(1846,69823878640316744065187990),(1847,7121285486749288890539),(1848,117658348314654),(1849,76171255904794542201036980),(1850,9298249016763542331561),(1851,118760209309813),(1852,133601266843678),(1853,86869069873182),(1854,1135040162575089844),(1855,1135040162508054697),(1856,11585037196439035723823),(1857,124806986391724),(1858,9298262528113656627335),(1859,123709554942109),(1860,6752224486891466080280),(1861,1053941280395296874),(1862,1026919682631098536),(1863,927840490828922958),(1864,981870484633411611),(1865,1035908187906162803),(1866,1089997563459879046),(1867,828762948898177171),(1868,126456051949622),(1869,1008905284121591904),(1870,1026937276696379469),(1871,32342160285471893740576790),(1872,1035908187906162743),(1873,1288149350664855583),(1874,126456320385082),(1875,8892371099298955641000),(1876,963870386016215063),(1877,8633913996085943459883),(1878,711654509138894875),(1879,6862891406993494630427),(1880,7896044219949998620695),(1881,409860004838195231),(1882,1035926881885814886),(1883,1139516820946329760),(1884,574474002033404908086943563927),(1885,166582521921624),(1886,481935191867514911),(1887,1094502817254269129),(1888,139103322177693),(1889,10551803352778528759833),(1890,1441187618913443865),(1891,24160051239),(1892,127008090103977),(1893,8264852966542716223510),(1894,10588994098295986184221),(1895,69823878815972524306301122),(1896,1876184),(1897,96723363782131356625494072),(1898,100063209406518),(1899,8523269561548874842287),(1900,27808651491857247890653210),(1901,1013416029702013070),(1902,238050374803487),(1903,3394610777814538117146),(1904,1049465169229701263),(1905,25841342078998),(1906,828762947891437703),(1907,132506654843053),(1908,932341341542989959),(1909,6863017558368784269427),(1910,131956429471830),(1911,4746613748160595722418004988051598),(1912,932341891634380939),(1913,8523413693231168536719),(1914,70126220951324129169359015),(1915,932345739992227975),(1916,2398346976348290105366),(1917,134156593717432),(1918,134155519590553),(1919,1080977172749623354),(1920,7896044218846057586715),(1921,8633913992795529773222),(1922,104576031414278396255363103),(1923,1094499516303065238),(1924,16175128685),(1925,3357577669831192469526),(1926,510089633608593032164407500825),(1927,123157516910679),(1928,932341340804661275),(1929,117661569523798),(1930,133605159870645),(1931,481920898283561007),(1932,563008781655957551),(1933,1022435325195247754),(1934,12765583798204147130397),(1935,11584825526706189361181),(1936,28789956634),(1937,16174882992),(1938,7121253957702196666398),(1939,409863304178499615),(1940,10588723865274370416666),(1941,64684283546847403920375894),(1942,4317051569790614159411),(1943,76473413563709757532315816),(1944,190771374579741),(1945,4612167939325604323375),(1946,4612167939325604257818),(1947,4612167939325604331567),(1948,209465354231867),(1949,157788307726395),(1950,1049438776252481590),(1951,10478313633852252463130),(1952,16174817449),(1953,126457662455905),(1954,133057014005847),(1955,133057013882967),(1956,127006881947814),(1957,9298262516566905512115),(1958,12987489725868378169432),(1959,131953610063959),(1960,9003020035797189853336),(1961,69521167673662056447795350),(1962,1080992567254663265),(1963,12987642854858214350936),(1964,5111763977042961520105792212492440),(1965,529893954154101045986321383558),(1967,7158165463545855164550),(1968,8412544060560386654376),(1969,131955221332032),(1970,12987642866953647562840),(1971,1090003058870198351),(1972,9298239962829606625341),(1973,8855419025868774957083),(1974,3579082731498989117471),(1975,133055269535772),(1976,8043708243427744768027),(1977,8929264565456276480169),(1978,11807276394876959727663),(1979,132506655064248),(1980,8043744286519219970071),(1981,15571148995),(1982,72846267003352858871840936),(1983,981886983952621703),(1984,76171181577315914944430106),(1985,6863008500583537827867),(1986,139102718173368),(1987,4612122917624860860447),(1988,76170296584027418222059699),(1989,8633778838071021232156),(1990,1090003065044353121),(1991,16242229462),(1992,55314186107630342338822174),(1993,133605159772313),(1994,126456924520550),(1995,8412548558111894610055),(1996,8855491110951476633678),(1997,1135020364117450849),(1998,132506923622605),(1999,1080962878159519856),(2000,9298212975316300472413),(2001,41875144472763757057525538908229812372),(2002,1094507216105832629),(2003,76168156288769828441153566),(2004,139104396042445),(2005,133606233538741),(2006,83016282325023),(2007,7084252339178893434944),(2008,1085495066230128813),(2009,8929251052458102587560),(2010,15436529779),(2011,10552519497145816154170),(2012,10552591572333919191146),(2013,8892353066758370107560),(2014,265738219356938269),(2015,11142887376095554420783),(2016,8855491099955487432747),(2017,10552672637127211860092),(2018,4612167953620597465117),(2019,128658296430698),(2020,138554572914812),(2021,4611951758295274070038),(2022,67707889160773311794634783),(2023,70730425570687812551573551),(2024,76170369974642956996829215),(2025,126458199785502),(2026,126458468679770),(2027,126456052252696),(2028,133057014841441),(2029,981883686357368922),(2030,9334921797190789373982),(2031,133054732230734),(2032,133056343687246),(2033,539796265136745083090195832863),(2034,139102717927605),(2035,594277112176844781152308486175),(2036,10551929455767118389273),(2037,10552240255272455757852),(2038,9298239962829606887517),(2039,9298122867041077305433),(2040,9298028310694316089513),(2041,5111766455643270619334760451080342),(2042,10552672603038190100511),(2043,138553901891708),(2044,8486186877131357364311),(2045,9298240005716868702286),(2046,911200040096166714914433204321),(2047,8929075414271926919334),(2048,940910601039015841510602686524),(2049,133056343572544),(2050,74054971570139839136702616),(2051,9298212957725321977899),(2052,828761299496566952),(2053,69520355917831526730317998),(2054,41875590807094370280769246002928795816),(2055,1085495066498629805),(2056,9039945051890846941382),(2057,1044951124510441651),(2058,8597223188074167853206),(2059,9298140900131283918875),(2060,132504104657069),(2061,932353985121140783),(2062,601697196515711172506942693401),(2063,9298249011815740006550),(2064,72846304054482388022468791),(2065,126457662562401),(2066,133056612319338),(2067,73148904466759126075842607),(2068,1040451924875927691),(2069,599232499886541710892159123602),(2070,599232500034174211926862971030),(2071,4908912641791702714433506632712326),(2072,41875590804629975145063280617647251542),(2073,131956831314032),(2074,133057014972528),(2075,138553901154419),(2076,70730204191744524695232543),(2077,9335155989320893276327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577180,get4 s2577180 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577180 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c37d84311489 0x40744d38f0d0562 0x16cc519888f0392 0xf3c81a41c9911e) (w 0x223e0e48d528df7 0x18e24d3c2b116c1 0x3a043768a339b7a 0x366459982df1b2e)) (q (w 0x80c5528237048a 0x365e2da872b0562 0x102c22b8683154d 0x13cc77d90211af2) (w 0x3d046cb4aa78562 0x2a9c3948d4f0e62 0x1c9c06684ad0406 0x365e44781c90e2a))) (q (q (w 0x365e6cb81c91125 0x2a946be8ba912e1 0x16946bc8aa709fe 0x10dc38f88930562) (w 0x1c9c4478d970862 0x72410184ad019a 0x13de11584f6911f 0xac444781c91fb9)) (q (w 0x224c2568f58911f 0x16f42dc84c9019a 0x3df26cbc1c9111e 0x365c5b94dbd9cea) (w 0x72444785b90e5e 0x18120e4c88f0b66 0x3f6c3b38cb91f0e 0x16dc27b900f0afe)))) (q (q (q (w 0x223e4d384f31df6 0x187a6cbc1c90d49 0x218c64f870905da 0x297c1e7886b0f7a) (w 0xadc1828f9e9e1b 0x1c2451989849eb3 0x1ef44318f59193e 0x5cc6b94a3390d6)) (q (w 0x18c0058f59802a 0xadc18280110322 0x3c341e78a329ebb 0x223c2da8d971467) (w 0x942128a36911f 0x365e2b185a2946f 0x3c360d184fb1ae6 0x1d0436d488f911e))) (q (q (w 0x1ef44d887089fbb 0xa5411b83cf10d6 0x1b447ee86eaa01f 0x9dc5cf80d71fbb) (w 0x3bec6bc8e73203e 0x7247ee501d89e6 0x4f4049900e9fbb 0x25fc2588681114a)) (q (w 0x12b41018b0102b6 0x16ec0e4901d1fba 0x407a7eec88f1ee6 0x13cc5538d791d72) (w 0x1b543708aa794f6 0x2e7a75cc4c90406 0x39cc80f827701ae 0x403e2798efb1af2))))) (q (q (q (q (w 0x223c0e484ad1d72 0x3d7452f4eb99fba 0x28cc3524a5f92f2 0x3dcc0e48fdd1d72) (w 0x29c525488f911e 0x292e2798d789467 0x2d4718856f0855 0x223c2188a4a9d73)) (q (w 0x2e1c13b8b329ebb 0x138c53989d29fbb 0x25fc1e78fe6a03b 0x1a9452f85b7095a) (w 0x3d7444784311d92 0x35e426d89430392 0x250e447843116c2 0x80c7ee901d1b29))) (q (q (w 0x223c2188d790b4a 0x1ba2447c9431eba 0x1b8c2da89438b16 0x11247c74b618392) (w 0x8a4804826d15aa 0x39d4552900d1666 0x7045a34ec98b6a 0xadc739815b14be)) (q (w 0x25e46a38d949ebb 0x2c0406b8ad49fcf 0x3f9c0c38fdd1fe6 0x80c5b08ec90b6a) (w 0xd9c0d74b61911e 0x2d47a9842f0532 0x3fce01381ae9d93 0x2582806c42d0532)))) (q (q (q (w 0x258605a842b07be 0x373e5528dcf1b29 0x1b4475e85b70db5 0x250c0e48b610dca) (w 0x2d8644781c90dc6 0xa6405a85911325 0x264e11581b91122 0x223c52f815b0656)) (q (w 0x26c4382501d96c2 0x16924d8c7b910c2 0x2a942248ec91afa 0x3b242c88e1c9d93) (w 0x8dc4d8824516c2 0x223c80e8203154a 0xc3c4c983249363 0x26c44c9c187030a))) (q (q (w 0x26c680e8b61111e 0x35c11790270531 0x2b542d18dc5064e 0x373c136818b04d2) (w 0x223c1018993154a 0x223e80e89b116c2 0x56c15b8f250655 0xade44781c90d8e)) (q (w 0x224c5258b831df5 0x1cc438a86ed05da 0x235a4c9c88f056e 0x11244d8c0b516aa) (w 0x357c224896096ab 0xadc0e486c70e52 0x1ca46a7888f1326 0xade158888f1326)))))) (q (q (q (q (q (w 0x223e0e486a515d6 0x258615b83091616 0x203a4c9c5ad056d 0x11ec41a4b0b8786) (w 0x40e4446c88d0b1a 0xabc2d88b551ede 0x16347c64b618b5e 0x29ac43d87009707)) (q (w 0x223c4c98b609a9f 0x29124b0c2b712c2 0x29161578f8f0892 0x223c15b820312c2) (w 0x2d546b149619326 0x258415b888f055e 0x25844c98a4492c3 0xade10182b7111e))) (q (q (w 0x1b842648aa70d49 0x80c25685b90daa 0x1a960e482b70b7a 0x1a9437185b91285) (w 0x403a352c2b70392 0x32b2447c2af0b72 0x250e1578b551706 0x38e818809301c5)) (q (w 0x205c07184310c0d 0x3dbc4a185bf111a 0xabc5aa82b70c1a 0xadc35285b9111e) (w 0x181e2dc82b681c7 0x351c14c80b51f1d 0x25e46de8b53030e 0x181c15b82af0406)))) (q (q (q (w 0x139a071c0e30d4a 0x38a157c1a30382 0x2dca071c2b70b66 0x1b1c2dc872f111e) (w 0x224c07182b70392 0x38e15b85b301c6 0x269c27a857d08ad 0x12b42da8a4b1df6)) (q (w 0x8ac8048aa48393 0x3004193832b060a 0x208215bc20302a2 0x4022303c85b0b22) (w 0x31cc122860da032 0x38c0e48203056e 0x22360c289c48d4b 0xadc63982450d4a))) (q (q (w 0x72607182030392 0xdcc4f0850f14f5 0x407c20580c108ae 0xade52584f31df6) (w 0x1bfc4138afd102d 0xada352c7af104a 0xade25680e30392 0x223e205842508ad)) (q (w 0x3bec53d84f5203e 0x250e2648a4b09e6 0x258619c838f1ebd 0xed402783371ebd) (w 0x250a4c9c9610772 0xade25681c9056e 0x304715902b1ea5 0x373c5528dcd1f1e))))) (q (q (q (q (w 0x72407182031cea 0x373a4e2c5bb056e 0x544600832b0456 0x40ac05e899293c3) (w 0x3d4c6128a0e9327 0x17044c98f8f0182 0x27844e38dcf1b9a 0x27140e480e30406)) (q (w 0x15b415741c9856e 0x2c040d1832b155e 0x38c0a882030392 0x1b9c21b8822856f) (w 0x27164f488329327 0x33e445a8c0705da 0x244c44f897b0bde 0x25fc7b286810cf6))) (q (q (w 0xeec4e949e1895a 0x29166c58820941f 0xa4c0a184e3141d 0x36ac2d28563052a) (w 0x2c042db89e10862 0x7242da80e31e1a 0x2aba15bc2b70406 0x2c040e081b91b2e)) (q (w 0x72407181510656 0x164437f49e18406 0x10dc3d74aa78e0a 0xf3c6534aaf8da2) (w 0x1b1421b86fe96ab 0x28244e181ae96c3 0x30414c851d1afa 0x9140e489d316aa)))) (q (q (q (w 0xadc10189e118e6 0x37fc58042b781c6 0x80c0a88c010656 0x270e15b81c901c6) (w 0x1a042f78f470d49 0x19ec489867911de 0x1a96256897f0962 0xa6480f8e2b2029)) (q (w 0x1b6a4f0c0c1052a 0x8dc35a8a35086e 0x17bc5078143052a 0x2abc17685c90d82) (w 0x3f746ca84e316c2 0x3fbc6d585a50aea 0x38c4f086a50862 0x72415b8f731602))) (q (q (w 0x270c256897f0406 0x9a419246a58b76 0x27867f38c73170e 0x72407182030d4a) (w 0x168a352c9c3056e 0x21a2507ce731fba 0x172474089e90aaa 0x19ec2f78913113e)) (q (w 0x121c17684b10d02 0x227e67c897b116a 0x404445ac3cf1325 0x36542c484e3080a) (w 0x227c21885a51fba 0x1a942648203141e 0x278415b81c91386 0x80c0e482b71386))))))) (q (q (q (q (q (q (w 0x13c4e941c981c6 0x3d7c0d58c6a856f 0x297c0dc8b468d4b 0x9145cf8b4711fa) (w 0x55405682950532 0xcac06e88fc913f 0x55444f8f5d064e 0x37607181c9015a)) (q (w 0xca20e4c04f1279 0x249244fc2291f62 0x1de601a805f0ef2 0x52a47ec3051291) (w 0x1de606081470ef2 0x60206ec2b101b9 0x252605b828f12be 0xac46de85bd1285))) (q (q (w 0x1a0e2d686829287 0x396a4e1c0591c0d 0x2bc62149e1828a 0x28d60568e88941f) (w 0x2af204ec27d0139 0x4c7094a5f9da2 0x2d1e4248cb4957b 0x118a5aac4151b45)) (q (w 0xaac7054463868e 0x310e03d8d289707 0x361a025c18b0095 0x13fc3b94c738182) (w 0x32b65758e748ee7 0x2b8258ac4cd1629 0x133c2944ae1899e 0x252605e89488a53)))) (q (q (q (w 0x2cf20b7c16f0471 0xac47394239831a 0x32d64bc8d46967b 0x278235cc9790d71) (w 0x5c55e49e180f2 0x28c60ac8a30957b 0x17a2025c1510095 0x403c6de45e99ba6)) (q (w 0x3742dc82b11286 0x52a4a1c203095a 0x1bc662081470de2 0x3f62694cf451045) (w 0x351e06e89430b72 0x361e05e80b702e9 0x1a926c5c3510cb9 0xadc0b946a58022))) (q (q (w 0xa6414a82491bb2 0x231420a8abd0182 0x44c6848b54856f 0x92415b80c10282) (w 0xac40608299052a 0x351c4a180dd01c6 0x2c340108c1e8283 0x3740a086f0856f)) (q (w 0x16e40718d470182 0x7d474640dd81ba 0x1bc62d980dc8283 0x1a924a1c0ef17cd) (w 0x22ba352c1911bee 0x16c410486250cfa 0x36540c98aeb150a 0x37415880e30de2))))) (q (q (q (q (w 0x3745758155116a 0x2e1c6e248af81c6 0x80c45788b58606 0x373a457c0dd15d6) (w 0xc1c6ca81b90d4a 0x25e45cf832b0606 0x80c37888af0562 0x2042352c0dd01c6)) (q (w 0x7c40f246f1878a 0x2a161538eb6915f 0x1a9606e85ad0d49 0x1fc0418a6f1a49) (w 0x373a5f3c253001e 0x245f3851d2076 0x105455e85b304a6 0x3041588299052a))) (q (q (w 0x80c2d68aeb116a 0x1a9607186a501ba 0xd46fc8dd91249 0x22d606081470296) (w 0x208a5f3c521107d 0x34b43734c1f9e26 0x349604d8ee29a13 0x12d26a3c2ed14a9)) (q (w 0x2fcc5254da39e96 0x1c7a6dec4f31b57 0x17f42a04d619ac2 0x1a442a045fd827a) (w 0x1a4663486a90d82 0x27326e6cf731601 0x3bc38649cd817a 0x1ec424086f49bef)))) (q (q (q (w 0x20d4605870a9bf3 0xbd45234dff8e5e 0xc0474d4e0785ee 0x2c0088f589c17) (w 0xbd47f881912012 0x384e0fb82b112f2 0x38760c381c11679 0x168a715c2031601)) (q (w 0xac413482770ee6 0x39ce0778c0e9cb7 0x4400a817319c1 0x20ba73ac1910016) (w 0x20f2744c70501de 0x3b264218eb78b16 0x1c22786c24902ed 0x3c4e373872d1fd2))) (q (q (w 0x3c960d3895f1dad 0xa4a7a3c051174d 0x3fa43944f598ada 0x207c3dc86e30e0a) (w 0x208c78987bc9ebb 0x3d9623c84b09e27 0x2c02486c3051219 0x392c2634f8d8372)) (q (w 0x1cb464f813a9c97 0x61c12e4fb182b2 0xc1410f832484bb 0x3f661568f72860b) (w 0x3c7a042c0850bfd 0x12047394ff185da 0x1c5439586ed0e42 0x3acc41b500f8e5a)))))) (q (q (q (q (q (w 0x3af44194eb3a00e 0x10c4582501190c6 0x61c156888ca02b 0x1ec460586f4855b) (w 0x293e0748a4e911b 0x3f363918fcd107d 0x208a80cc1410a91 0x274c764501d8b1a)) (q (w 0x1ace3598aa4a043 0x20ba023c0470759 0x3a4439050279d7a 0x57c7d850319d5a) (w 0x40e645e87229f63 0x3a3281dc2491cd1 0x90465b503d83aa 0x69c1498ed70492))) (q (q (w 0x410666a8c84a07f 0x39a2821c19d1b25 0x2ec4905045849a 0x92405d8a289243) (w 0x11e435e8d64a08f 0xa6c0418b36a093 0x289e5138b5ea097 0x3caa826cc331861)) (q (w 0x2b47c84f2b816a 0x42c07f86849f23 0x225644a8318a09f 0xe241d650518326) (w 0x4346318924a0a7 0x117c1fb8382a0ab 0x2ec5af438388c2 0x3ebe7d787caa0af)))) (q (q (q (w 0x1f543e58e1b0f8d 0x416611b8a289c37 0x4ba82dc04d1189 0x53c6fd505d8826) (w 0xd342008dd4a0bf 0xfc43a4dd587e2 0x4186110801090eb 0x309a513c249144d)) (q (w 0x21d410e4dd59baa 0x41960b3812aa0c7 0x410a833ca690f8d 0x67410b5043844a) (w 0x23044185069844a 0x2ac60418ab0a0d7 0xb3a836c25b1895 0x44482a506f85ca))) (q (q (w 0x19bc6515055882a 0xc5c44b82cca0e3 0x46a44bc6470c72 0x28fc264507382a6) (w 0x41d611b8e80947f 0x1e1a83bc3871419 0x26e2466c1cf119a 0x40f283cc1a500ae)) (q (w 0x40f610d821d037e 0x2461e83f11411 0xade00482b6a0f7 0x15c4275859f052d) (w 0x13c1db4571988a 0x413602c904ca0fb 0x35e46b98d351589 0x22741da507f82be))))) (q (q (q (q (w 0x383c4858010a103 0x160612285809217 0x4ba841c57d1541 0x228c4625085811e) (w 0x346c4f55087809e 0x3b4268dc9ed002e 0x11045cb50898886 0xcec19b8428972f)) (q (w 0x423602785e0a117 0x30a2847c0b502c5 0xe3c6094c298176 0x234c02d800f07de) (w 0xce483b4c138992 0x2e9e0278ba6a0ef 0x1ddc60b81791889 0x138c14d509186ca))) (q (q (w 0x424e215842d0ade 0x1c7437e8ff10f59 0x425e55a8f72a12b 0x281e19c8389140d) (w 0xbaa84cc0d50189 0x110c845409d813a 0xde61b0837885d7 0x1312233c467076d)) (q (w 0x286284dc8990742 0x2f143d04e499c92 0x2ec605c8bb0a13b 0x27a284fc0070729) (w 0x422c62350a185e6 0x15d45a84c479206 0x428e2d485a1053a 0x63c0c482c512f1)))) (q (q (q (w 0x429e2798b44a14b 0x231a233c4670851 0x42843e050a995c6 0x42ae37a87bb0f7a) (w 0x139c856c1b91aa9 0x2b32857cea709e6 0x2b362218a9907be 0x13cc2c382c50b51)) (q (w 0x15ca858cabf1566 0x12da859c403081e 0x43c33f50b582b2 0x2b3c55050b78216) (w 0x110c7688403081e 0x42ee0ee8beea173 0x233e51880c9119d 0x28c642887f906ad))) (q (q (w 0x42f614e81931209 0x42aa85fc9550579 0x23bc489845f20d6 0xc6c31f86411112) (w 0x1f6c60787d6a0d7 0x41ac3d386f70faa 0x424c5768a1d057a 0x2afc2d285a1053a)) (q (w 0x158408d800706de 0x10ac21683d107d2 0x54c0ac813f1a6a 0x16d42d684730976) (w 0x1e8208dc0e70b72 0x1e943cf86f3181e 0x20546518836981f 0x3cd415e50c190ce)))))))) (q (q (q (q (q (q (q (w 0x1cf400c88fb01de 0x30dc39d86851862 0x1a160a180b9017e 0x3045d58d211249) (w 0x29040c182c4986f 0xfa42b080210b4a 0x1a14215842d029a 0x16b425d815702b2)) (q (w 0x46c61b85b90b6a 0x8dc4cf41839d0e 0x29066fb88368d0b 0x1ef21c9c3a10725) (w 0x1eec3e086f51992 0x2ecc3794c378f62 0xb3c74485930f2a 0xc4c31f863311de))) (q (q (w 0x164c3dc431392b2 0x7141898cc98f12 0xea42d28041053a 0x2a7c25583d10ac2) (w 0xe4c2398af5159a 0x3b442d68d350b6a 0xc4e2dc811b0306 0x8644ee81f90469)) (q (w 0x27041674d218082 0x27164e288309383 0x271422e80ef1f15 0x18fc32088ef1226) (w 0x290421483d1062e 0x16844e084e31ee2 0x6ec16281b10afe 0x34840e281d71232)))) (q (q (q (w 0xc5e4ac8007143a 0x27040e781210e0d 0x27a4384412192b2 0x29044e280ef0e0e) (w 0x19042fb89130242 0x256418b8067062a 0xa7c6844121986e 0x11cc189909d0242)) (q (w 0x34d42da83930b72 0x60c0ac81570b5a 0x255c33a411b8236 0x1f6c07782ed1946) (w 0x1f2c37b87d50f8e 0x16b4239811b0f4e 0x46e0ac85b50b72 0x3dc44d683c71f81))) (q (q (w 0x4868358c3712b2 0x1f543ed8e730fad 0x4843d387cb0dee 0xdbc2d28abf053a) (w 0x10b403383d10ac2 0x46c0a1804d0856 0x1c2dc85b508e6 0x60c0ac85ad1a6a)) (q (w 0xdbc84985a080cf 0x304215842d0ac2 0x34d40c1800700ce 0x2712033c4bb0b5a) (w 0x244c49b90c108be 0x19e74380668237 0x1c5a090caed182d 0x245431f8ea31192))))) (q (q (q (q (w 0x60e0cc86251112 0x33240c18eb30e61 0x58c7cb805c8307 0x60c15e89b90442) (w 0x15242d2829d0646 0x12ac54f8aad0ac2 0x4845668af509fe 0x16e42da8ae314ca)) (q (w 0x60e2d68d3500ce 0xc4e010801d0859 0x22f4418431780ba 0x2f6c31f81cf10de) (w 0xaf48078e910632 0x256485181211372 0x298432486ac8727 0x2904860837f0cea))) (q (q (w 0x1e944338815106e 0xe4e4ac83930e62 0x1f6c356c5211b91 0x1bdc3e587d50f8e) (w 0x328c38349198fae 0xb3c17686fd0e02 0x353c2ff88f5126e 0x1ab439649579d22)) (q (w 0x1c8438e872b0dda 0x24c0e289568d5b 0xfa4191842b0432 0x35d409081730b52) (w 0x4862dc85b51372 0x20c4383816f0d69 0x71c0e6862d1096 0x3efc4608197032a)))) (q (q (q (w 0x23d474882091446 0x3a8c30186230bfe 0x3a4409082bd181e 0x16e42da85ad0d5a) (w 0x16b41c989191f92 0x3a8a090c5b90b6a 0x4820b7c6ad1e76 0x11cc0c18c87062e)) (q (w 0x1692090c5b900ce 0xdbc2b0842d2132 0x16d42d68af5153e 0x19c2d68d3515c6) (w 0x60e090800f000e 0x24dc08d845f0c75 0x6542ff8ea2832b 0x16b40b08d3d07a2))) (q (q (w 0x16d43568e91001e 0x6540b78918832b 0x3f242da85ad08e6 0x4840c18c870b5a) (w 0x1d32090c0670b72 0x194c00c87451d3e 0xa6a0c1c0930186 0x36142b781959aea)) (q (w 0x16d420a81830856 0x2b5484741839756 0x2a7c1b78561085a 0x16b4571800715ea) (w 0x16b469a81978b6a 0x11cc03381210306 0x5be2da816e839b 0x269c56a856320fd)))))) (q (q (q (q (q (w 0x16d42d6816f1232 0x19d44528ff482df 0x1cc441b8a412182 0x16d423981cd02de) (w 0x5be09085ad00ce 0x1cec2b780c30329 0x16b457a8197153e 0x16e43db8bab0b6a)) (q (w 0x1e9c73b85c4832b 0x6543de90ab0a42 0x1bd453188ef0d76 0x1ec43d687bb0f82) (w 0x11cc090816f0e2a 0x34d403385b90b6a 0x2f7a090c4bb0b5a 0x2b8c0b7ca6509fa))) (q (q (w 0x4842da85ad032b 0x202c74f884c832f 0x188c0cc41cd905a 0xc5e15e813d0c06) (w 0x16842bf82c51a92 0x16d41b183750b52 0x26e418b43238b72 0x2c4c0038d75003a)) (q (w 0x10a41f4856b018a 0x24c0e68bdf0646 0x332c0ae85b908e6 0x19c0cb812102be) (w 0xdd45ef41978b6a 0x10b42b08ed10b42 0x65e09081970856 0x12ea0e6c0f708bd)))) (q (q (q (w 0xa7c4404197832e 0x1e9c36883178132 0x1e2425d815f02ba 0x19c2dc81970e2a) (w 0x29340e641978242 0x34cc518432390f6 0xa7445c439397c2 0x20143e382e7151a)) (q (w 0x18fc769462d9f32 0x21ec530886f06fe 0x10ac6d48093053a 0x16840498c588c77) (w 0x18ec1e885610646 0x18b411d85b50b5a 0x11cc0af8ccb0726 0x6540cb849d0932))) (q (q (w 0x16b42da80670242 0x16b40ca8fc90976 0x5ba033c1210b6a 0x19c3d68cbd0f6e) (w 0x16e42da85ad0242 0x1aac12b8e8e80cf 0x29a415e84390442 0xa742a48b5102fa)) (q (w 0x12942d28397074e 0x13fc6c484030ac2 0x1b5c17390a316ce 0x20243ee88050f8e) (w 0x16b42a78473100e 0x1f4a090c53f00ce 0x19244df878b0b26 0x5be1bf845d0cea))))) (q (q (q (q (w 0x2314216831306dd 0x5bc68741958182 0x1e542c9882e82df 0x6540b7c16f032f) (w 0x2bd427e8a9f07a2 0x16d42398ae314ca 0x5440a781210246 0x4862d68067094e)) (q (w 0x41040a58bb51371 0x48e0c5822d19aa 0xa6c07e8d7502e5 0x128a11dc0c1032a) (w 0x48c11d82c5015e 0x12942d283a70a92 0xfa4201856f0ac2 0x2bd427f84fd1b12))) (q (q (w 0x48403384a70b72 0x16d42d68ae314ca 0x3ad42c986888247 0x158411d85a50572) (w 0x13f46c483e90ade 0x14f42a4822b15ea 0x19c253812311fa 0x16b45718a650242)) (q (w 0x16b40338d110b6a 0x1e4457a8c8c8243 0xad475c412395c6 0x95e07b8ede8477) (w 0x5ba1c9c86f15d1 0x48c57a8d8907a2 0x2b8c532823b0247 0x59c2d685b508e6)))) (q (q (q (w 0x16920b7c0670242 0x100c2b084a512a2 0x29940338af51b12 0x5bc2da85ad15c6) (w 0x2994239812282df 0x5f438b412395c6 0xc8c39187250e32 0x1c8444087ca82fb)) (q (w 0x24c15e829d02fa 0x10b411c82210b4a 0x441e884030ac2 0x13f453c8d8906de) (w 0x60c0038af509fe 0x14fc2a784730246 0x19c5718a650242 0x3a2a091c5b50b5a))) (q (q (w 0x5f61158d991fc6 0x23f40be83010141 0x14f42a48227057a 0x129c0b7812311fa) (w 0x16d42d680670242 0x28603385ad1a22 0x4863cf859310b5 0x28603380a113a1)) (q (w 0x1f1c1738f392001 0x5be33988968247 0xf0c43541838126 0x2840338cea8477) (w 0x110c40340678b72 0x12664778ca28143 0xf6a24ec44300cd 0x11742e480f907ee))))))) (q (q (q (q (q (q (w 0x190447789131946 0xe5c17389bf0c7e 0x129442288390f9a 0x11cc20a837f093a) (w 0x19c05084090a9e 0x110c41440a18b5a 0x20fa050c0670142 0x19c05085b50886)) (q (w 0x3e63368ca28143 0x128e07782ed1db1 0x167c600462d86fe 0x17a41158e9b0c77) (w 0x20ec0a888fd14ca 0x16d42d6849d094e 0x30b2050c0a100ce 0x28603380a10886))) (q (q (w 0x20fc72e82570e45 0x16d4239849d1052 0x419c40240a18142 0x16b42188257902a) (w 0x1e2c0608f52893b 0x2bd42cf87d30b26 0x1f541bf845d07a2 0x192447789bf0f96)) (q (w 0x11cc25886810cf2 0x12941a98a650862 0x1baa356c409095a 0x142c29482a30892) (w 0x1b0c18d90c10592 0xb8c170864911de 0x12c447286810cf2 0xdfc3b288670862)))) (q (q (q (w 0xb2643388370fb6 0x11cc29f849d0d5a 0x12b425283970b6a 0x16b405080670812) (w 0xb9c35e900085c3 0x325224ec8150f8e 0xb9c4e2452994d2 0x10c429446ad8f96)) (q (w 0x1d9653487d48d7b 0x19ec48986bd0d59 0x127411d84310962 0x10c42da847305c2) (w 0xb862d680a100ce 0x1f2c3ea8f050e2d 0x19e432488ef137e 0x95c2da84b10d02))) (q (q (w 0x95c16485ad0862 0x10c42da84730a7e 0x102425684a5072e 0xb842d680a100ce) (w 0x48e091881484af 0x48c11d852919fd 0x16d42d6847304ae 0x48e05080670862)) (q (w 0x23f40e0863b0ee9 0xd4c2da8a650bd2 0x129c0a88409094a 0x2844e985ad095a) (w 0x66212bc12300ce 0x49413d82451d76 0x2bd42cf8599064e 0x89c15e817d0602))))) (q (q (q (q (w 0x11cc53285e90452 0xd4c25384310b6a 0x16b405084ad094a 0x95c09180670812) (w 0x20cc782872c8247 0x28409189d2824b 0x16e42218cf68143 0x16e405087ad00ce)) (q (w 0x28611082bc80cf 0x1292091c3c30f65 0xd241a3908b0886 0x18b2033c5ad00ce) (w 0x264439417d839e 0x15fc55f42579d8a 0xb861158d388593 0x7321a4c59310c1))) (q (q (w 0x2da21a9c0f715ba 0xf0c414449d89fe 0x169414e88c88a53 0x93a31dc5c90aea) (w 0xad4718424f80f6 0x1af67688a188d5b 0x1dd64f488f91945 0x4d2425cd3b0e59)) (q (w 0x286c69c487382be 0x2f9c42048f9857e 0xb2c13f898691fb 0x496092886284ff) (w 0x20a248cc37f14b5 0x3af43ea4951a072 0x261e0f082bc92af 0xb322f5c5eb0a81)))) (q (q (q (w 0x110448049a79d5a 0x12c433e88969383 0x22ce45987d6938b 0x2c1a4e9cebd0e45) (w 0x3ac5bc4a199e62 0xd261a487a49437 0x1bd438a8ecd1f6d 0x3df250ec7b10f82)) (q (w 0x1712518cd7909fe 0xf442fd4a639f32 0x22022fdc42b085a 0x1042546c29d0126) (w 0x67c7a44aad82ce 0xdac0d484ec959b 0x2b7647e88448353 0x5d2476c8ed13d1))) (q (q (w 0x102454f4ae983ba 0x18fc18d4b518806 0x1bdc28a87d496f3 0x175e2eb872a8a2b) (w 0x49a5f3c1bf0f05 0x220438e4c01820e 0x2b7c14a4c378f8e 0x2a7c5a88d5c98b3)) (q (w 0x38cc5954b5180ce 0x2ec0ba4c8d97be 0x1a1264ac29b1a2e 0x69c617829b053a) (w 0x32f600e8e628d0b 0x15241b883a315ed 0x2d4650b8b5095ef 0x110c5518b4d1696)))))) (q (q (q (q (q (w 0x33563fe8855104a 0x2e3a593c4ff164d 0x2dc45934cf78572 0x2bac0c384ff057e) (w 0x3aa404e8712964f 0x2b6c5719076813b 0x54c37b4b718886 0x343e122900899ff)) (q (w 0x128a62ccc590ae5 0x9c72944a38902 0xdfc0e784a29a43 0xdc40038c789a67) (w 0xbb43dc4c799ae2 0x37445524d398e0a 0x285c25a4d3b9efa 0x35d64b4871c9a7b))) (q (q (w 0x373a6e4c01f0361 0x292c56a8aa504da 0x2dc469e4dd18562 0x3c8c52e898f1bef) (w 0x398e4798bb29ca7 0x39ce15f82b9197d 0x39de10b8ee10431 0x3aba2edc5db0969)) (q (w 0x12aa743c13910f6 0x38b2754c4b50ec6 0xada757c32512f2 0x220c83d42b7803a) (w 0x132460b8c449107 0x21541c3838d167e 0x220c60bc3650ffa 0x326c3178365000e)))) (q (q (q (w 0x325c6ac488384fa 0xa7c2648c3917f2 0x112459f86e90712 0x18bc1b287fd10aa) (w 0x325e441827d1936 0xe441b28d8b1621 0x220c3fe8c972122 0xe3c317827d1936)) (q (w 0x326c3fe8c972122 0x325e441862f04fa 0x170260bc38f182d 0xc9475781650612) (w 0x34645fc82110656 0x132461c8c451ad2 0x112459f893d0712 0x215433b90910886))) (q (q (w 0x362e60b83650ffa 0x30e46b48cf71215 0xe42648b3f06ae 0x1c3c6c583910716) (w 0x220c64b87d9182e 0x18bc1b287fd10aa 0x4242441c27d1936 0x220c44c4c178626)) (q (w 0x220e13e8c9b0c5e 0x3ddc4348c979c6a 0x18bc22482c119ef 0x33da6c5c27d1936) (w 0x9f464d862f0892 0x20d42d8886c99ef 0x267a23dc47b090e 0x3ca453582870506))))) (q (q (q (q (w 0x1efc385895b01d2 0x220c0ae8d0c8507 0x20d45368864850f 0x16cc43685bf0b7a) (w 0xa0c18d863f11de 0x362c3ec88831026 0xf1442142838e16 0xa0c3978157133f)) (q (w 0x204c67b829d050e 0x9cc72142839106 0x1622143cabf1eee 0x38448b82790826) (w 0x104c06f40e18892 0x112415d85c30b12 0x2afc7b340df8c5e 0x204c64d80e101be))) (q (q (w 0xa0c31784491106 0x3d9a06fc27d0b86 0x204c13e8c9b14a2 0x10c5be40e19106) (w 0x121c23c870b106a 0x10c600441388e6 0xbcc173870b0f7e 0x3ecc20980e105be)) (q (w 0x215415d82c301a6 0xa0c6c587d904fa 0x37c05980a90cee 0x3ddc7b340b38c5e) (w 0x326c31784490166 0x2ce441881304fa 0x112405984bb1085 0x1322059c2830c5e)))) (q (q (q (w 0x3a9a069cb130b5e 0x353411085af0992 0x160c7d983570a6e 0x1ff442a8abf0b0a) (w 0x1dec7b3827d1936 0x12ec421827d1936 0x112414180b310da 0x34c44188130c5e)) (q (w 0x9f464d80b310da 0x124464640b38c5e 0x2cc18b86e881a7 0x386097870a81bf) (w 0xb12141c4390ca9 0x37c6ac441384e6 0x220c67940df84fa 0x2df466a884296fb))) (q (q (w 0x300657588830b2a 0x1f6460083c710d1 0x37e441881301be 0x300627990ad1a81) (w 0x9cc5758b5b0589 0x13242878d4c991b 0x56416290b1037e 0x32345a58a150972)) (q (w 0x110c55f8f7704e6 0x21a42798b7d1086 0x326c05980df192e 0x2ce42a827d0c5e) (w 0x37e42a8b4b0969 0x5640af8c131bfd 0x824312822d122a 0x1e141dc81930972))))))))) (q (q (q (q (q (q (q (q (w 0x139c53e81fb152a 0x2bd432788d3214e 0x112c264854b15a6 0x215406f844317e6) (w 0x13cc05987a30ffa 0x12745988a4681bf 0x37c5ab8fa9141a 0x1e8c3fe885509e6)) (q (w 0x3b448040df8166 0x291c29988551546 0x12743fe893b0556 0x1e8c06f8f8f0886) (w 0xe4c45e450f8166 0x100c5008b08942b 0x2c26060842b0e22 0x374250cc3d11431))) (q (q (w 0x1440b1849d1462 0x24dc230837b0772 0x2d409c86770bfe 0x286421580930176) (w 0x20d4584872f01d6 0x2e442398a170e16 0x335455184bb17c2 0x110c287886d169a)) (q (w 0x37c42f8f8f0b22 0x2cc3d187fd10aa 0x10140c3809081bf 0x10ac77e88d70a02) (w 0x2d415a800f13da 0x110c189816300b6 0x7042ed8b328123 0x143e6bc82b10a02)))) (q (q (q (w 0x162442fc48f1545 0x3f74287834d0e1e 0x246221809115aa 0x2a845bd85d11545) (w 0x2ec68d870f06a2 0x24402886771242 0x37c05987a310aa 0x2262048c4430626)) (q (w 0x244287cc170072 0x24f4048c4430ffa 0x21544808e489433 0x119c3874b098ffa) (w 0x110c5518b0906be 0x24606f80911432 0x2a8c5f084910e1d 0x24422187fd10aa))) (q (q (w 0x2362048c4430976 0x15e47f8446785e6 0xb7c70385c90f7e 0x119c3ec8b9f1cfe) (w 0x244c58383d307b2 0x2bbc2ff88f5126e 0x27e437488350136 0x11cc22784530e16)) (q (w 0x12e425d813510da 0x1e8c3fe88550efe 0x3ac79f43d98166 0x1e1250cc5f713f3) (w 0x3b5c7038fff1822 0x1e8c15887fd1666 0x64c7ad4b318166 0x1e1411782091812))))) (q (q (q (q (w 0x2df605987a31bb2 0x30bc0d38c211ae5 0x188c5988b7d00a2 0x26c6ec813d0c06) (w 0xac439788250dd2 0x1ff405987a31f1e 0x1efc0e28d4696fb 0x1ff442a903f12aa)) (q (w 0x3e3c41280b30f46 0x150429088649813 0x2cf42778d950b7a 0x21b41588869170e) (w 0x188c59880b30f46 0x4f40c9860312fa 0x2df4604878512d2 0x1ba404d886d1cfe))) (q (q (w 0x3e3c158872f104a 0x3bba598c0b30f46 0x1e0475e82bd034e 0x3f64264886516fa) (w 0x16cc2d788350f7e 0x1e8c2d58b310b62 0x2447c780df0166 0x16fc3df4b318e5e)) (q (w 0x2bbc7f48b7d906a 0x114c69e8dfe95df 0x21bc57786e908aa 0x1e8c3fe88550c7e) (w 0x2447c788250166 0x21b2577c70b0e5e 0xbcc4ad8c098b66 0x2bbc18c4c138e16)))) (q (q (q (w 0x1c2c59887d91826 0x7c46f68e1095df 0x3a5c7328d949663 0x1444408677053a) (w 0x1e8c0d38ee912aa 0x167c25a4c8d8166 0x1e044698ed717be 0x21546468ded1662)) (q (w 0x1f6446c82df0ffa 0x323605987a301be 0x179430980290335 0x180c311820703d6) (w 0x4f44b4825f0546 0x236464687851102 0x5743ec86e90136 0x3e3c1ec8aef02be))) (q (q (w 0x214c048882512ea 0xa639780b30ec2 0xa4048c0df1c6d 0x107c1e983848053) (w 0x19542a084350a0a 0xd741d883c109e2 0x1a34309819b0002 0x7ac2f385e50cb2)) (q (w 0x25f431188e7040e 0x180c0d9825f0cce 0x25a446c88810c02 0x16921aec09b087a) (w 0xdb21c2c2ab1b02 0x2b342278c2f004a 0x33821eccb6b0566 0x36540f88cbd1cae)))))) (q (q (q (q (q (w 0x10d60d38c2f1dae 0xc846e682fb1c25 0x27b471a443d8562 0x110c0608aa31612) (w 0x1e8c06f88691f1e 0x38d2278c0290166 0x110c060842d06ca 0x2cc3d180df10d2)) (q (w 0x15e22f2c4f10052 0xc7c21e460187a6 0x5641588b9f0656 0x228c33b431f90aa) (w 0x52c0a480bd016e 0x2cc3d180290122 0x64c6098934887b 0x1e1433b8ce91bba))) (q (q (w 0x10f402c804f00aa 0x13c4048831f0fb2 0x37c05987a30052 0x3bc2dd8834887b) (w 0x1efc5eb82cd10ca 0xa6c5af829d046e 0x19dc49a81930532 0x13c0a180550f0a)) (q (w 0x18cc05987a300b2 0xa6a309c3190c7e 0x2dc0a6807f1822 0x184c18c863f1112) (w 0x10f40a9870b1826 0x1e8c06f831f0fb2 0xa427880910166 0x25d626484ec8cb3)))) (q (q (q (w 0x2b360d583690b7a 0x1a143df4aef9672 0x53415e80e70216 0x304c30980b70cb2) (w 0x1f6421e81530e16 0x2cc3d180df063e 0x196601484f10122 0x69c6c98b3112a9)) (q (w 0x148c151827e9613 0x2e9c4328bd7039e 0x19da13fc8530a82 0x2445778659174e) (w 0x2cc3d1802909e2 0x139c0e790508a47 0x13bc29184c910ca 0x18cc0ab86e904fe))) (q (q (w 0xc64322897d0c7e 0x196433b8b090f0a 0x1c2c609861315de 0x1f64434843d02a6) (w 0xa42788091063e 0x24605987a301be 0x21b443284812141 0x16fc2d985bd106a)) (q (w 0x190448980910f7e 0x54c3858c130632 0x13c418f87d9087a 0x1e8c06f88690052) (w 0x2cfc34540298166 0x37e1218e688123 0xf6a13fc0bb12dd 0x19da18fc3f5082e))))) (q (q (q (q (w 0x2cc3d18b91210e 0x363415a8f7687eb 0xfd44128f8f082f 0x1e8c1e78cf310d2) (w 0x10c401488430166 0xa41e78842887b 0x3ddc291c86909e3 0x3e3c05987a3056a)) (q (w 0xa46c684150862 0x10ec55c866a8c27 0x184c3fd8853019a 0x2eea32cc0291086) (w 0x8cc2a0468b8186 0xa84151817f03de 0xc6c18c8651053a 0x214c31f86a10792))) (q (q (w 0x1a943ec87610ff6 0xa442180b30f46 0x25c01689a083df 0x4f409d8207012a) (w 0x1ba40f7886f1112 0x1d843fd88530cb2 0xa4421872f0862 0x101474e834283df)) (q (w 0x169421584fd0cd6 0xad405a88d70876 0x2e52119c431019a 0x19662d485a509fa) (w 0x25be23b839908b9 0xd5c1af83bf1025 0x23bc4b7883507ba 0x196414e831b0c7e)))) (q (q (q (w 0x1f643fe8855072e 0x210c05987a30d4a 0x10ac1e8842d0052 0x11e29a80469343) (w 0x21b42c281e9148d 0xa8c3f685a50bce 0xc6c18c829d0542 0x151255cc76110a6)) (q (w 0x2bbe2cd8e430a66 0x14cc18585b11bfd 0x2ae431f886f0ffa 0x1e8c35287d9093a) (w 0x13f401488430166 0x177a584c8690b42 0x81c04a809703a2 0x21b413185271102))) (q (q (w 0x291c0f48aef1612 0x3fcc14c829d0556 0x19044448913095e 0x183c26d8ab90c7e) (w 0x19443a486550d36 0x1d84215842d1342 0x210c39786a50fb2 0x8cc3748431093a)) (q (w 0x209410181ef10d2 0x2cc3d180290c26 0x21543fe88530ff6 0x74614e8880812f) (w 0x25c04980cf1101 0x210c39786a50fb2 0x7bc43482330dd2 0x1e8c0148613104a))))))) (q (q (q (q (q (q (w 0x1ff442987fb0166 0x2ae421d409790aa 0x214c1a186550cd6 0x259a067c4310ff6) (w 0x19dc6c48a470442 0x1efc81d85871d0a 0xd5c2c1886d137e 0x13f406783970cb2)) (q (w 0xa747bb85a90b4a 0x10c43fe88550636 0x33e05987a3104a 0x1d243358bdd0bbd) (w 0x20d407a896f0686 0x214c2de85bf10ca 0xa442187610ff6 0x209421583d10e5e))) (q (q (w 0x7be21880930c26 0x24843458bd50ced 0xdba119c0b30f46 0x8cc0d381a5169a) (w 0x22f441a85b108da 0x10b40f787bf2096 0x184c41284310856 0x1a404980b30f46)) (q (w 0x23bc397813b027a 0x184c067863f10de 0x291a067c097057a 0x89c13b81ef9aee) (w 0x1f641588ad51266 0x2cc3d18431019e 0x390a067c097057a 0x8ce14a842b04da)))) (q (q (q (w 0x148a131c2a30fd9 0xa44cf40cf819e 0x38c42f643439026 0xcac1808c51052a) (w 0x3b5c7c781ef044e 0x89c1588b271666 0x1a9415e84f110d2 0x2cc3d187fd0fb2)) (q (w 0x8e20f7c0291086 0xdbe558842b087e 0x94c4b385bf1ba9 0x69414a836f02e6) (w 0x3b5c7c7819d148e 0xdbe3fe80b30f46 0x5cc21dc05119e5 0x210c1b780bb08db))) (q (q (w 0x1ff476b8f8f0052 0x2cc3d18219034a 0xa4236884286df 0x1e8c10c81a50ffa) (w 0x3e3c1b780df0166 0x1ff405987a31dae 0x11ec07489c486df 0x1d8c097870b12b6)) (q (w 0x9ac2d28431167e 0x2154148826904da 0x1efc05987a30ffa 0x11b6014884303de) (w 0x1d8c23889450b81 0x1ff442a8b3f0846 0x1d8c23d80e08a4f 0x21b41ab82e7162e))))) (q (q (q (q (w 0x9dc2c282790b0e 0x16a42d284fd0aea 0x3b5c7c788550a4e 0x1efc3fe80b30f46) (w 0x386014884303de 0x11ec074808514d5 0xd5c3b1812f0e16 0x161413c858710da)) (q (w 0x16a42d284fd04ee 0xa5404980e10862 0x1efc462872f08da 0x784018803b007e) (w 0x215406f817303ba 0x3b5c7c780291086 0x2cc3d181a50ffa 0xdbc80c836f0426))) (q (q (w 0x2cc3d18855033a 0x38605d8676810b 0x86c6c982991bb2 0x1e8c76b8f8f010a) (w 0x210c4f187fd0166 0x3bec11a40858052 0x7747b9825304da 0x69c4aa829303e2)) (q (w 0x21405987a30622 0xdbe028800f03de 0x16a2236c05120c5 0xe2c3878b3f158a) (w 0x1ff442a83b912c2 0x3e3c028800f000e 0x24223dc0b30f46 0x21544b0838b0e1e)))) (q (q (q (w 0x1c05987a30ffa 0x10942d44091801e 0x24604883b88a4f 0x6740288221148e) (w 0x1e8c1b78f8f08da 0x11b423d80850166 0x30c070436f86de 0x132428c83b681c3)) (q (w 0x37641b48cbd09da 0x3e3c0d382931842 0x1e8c3fe836f01c2 0x33ca1b7c3430166) (w 0x291c06f86770122 0x67401488430442 0x21414c8211034a 0x1e8c1b78c2f1f1e))) (q (q (w 0xa442189e30166 0x291c67a8522810b 0x1e8c04282b30556 0x220439740918166) (w 0x24c0708f8f1292 0xaac523829d0536 0x2cc3d180850566 0x2fa443440e183de)) (q (w 0xa4421836f879e 0xacc1558a4703ae 0x10ec05987a3010a 0x33ca21dc0291086) (w 0x11b6014884300ae 0xa44218439019d 0x33e15a86e90566 0x88411c843f04fd)))))) (q (q (q (q (q (w 0x26c41283cf10d2 0x291c3fe872f027a 0xad437482b30556 0x210c05987a3010a) (w 0x19dc31f886f0052 0x11ec02c8cf288f7 0x10ec014884308da 0x11ee1248e4e88db)) (q (w 0x21414e846d0635 0x3ba4679446d83de 0xacc1558a4703aa 0x6940148843010a) (w 0x38228cc0b30f46 0x69404282ab04a6 0x146405987a30cee 0x291a28cc43b0cee))) (q (q (w 0x21415982ab06de 0x2cc3d180291086 0x299c434436f88da 0x248421f859f09e2) (w 0x231439780f7106a 0x39c07081a71f1e 0x18cc16582cf046e 0x1efc17388c90c7e)) (q (w 0xdbc0e281f103aa 0x21b421d846d0a32 0x291c14e87fd0122 0x1e8c04282b30556) (w 0x972042c1ef0166 0x360477d4091837e 0x3c06340e18556 0x1324157436f800e)))) (q (q (q (w 0x2b4c0fd8ba7045a 0x2cc3d18cf30a96 0x7bc18880291086 0x2f433b84f3010a) (w 0x3e3c2788869016e 0x2cc3d1872f0182 0x210c21c80968877 0x25e04287850052)) (q (w 0x21b423a85b11069 0x25c25884850caa 0x1e8c3fd80b50dd2 0x4cc01488430166) (w 0x6cc12f817f0bce 0x7ac3b0888112d2 0x214c0f788d91dc6 0x1e1409e886f0cf2))) (q (q (w 0x5fe21d8093010a 0x334679836108ad 0x3bec15284eb0816 0x5fc7c784f31eee) (w 0xa7401488430166 0x97c30486310326 0x7ac44089690366 0x7bc21d88d91dc6)) (q (w 0x1d8404287850126 0x13c443483cb10a6 0x268a0bfc0291086 0x1a4016801b0366) (w 0x4f409d8209040e 0x7ae12f88a50c4e 0xd5a152c3e714dd 0x14c45238b3f16c6))))) (q (q (q (q (w 0x1e8c3fe88550a66 0x10ee27f84fd0166 0x1a400d802d0009 0x4f409d8209040e) (w 0xc6a002c86f1112 0x2394340864903d6 0x1fec42982078962 0x7bc01488430ec2)) (q (w 0x3b3a236c0850f0a 0x21b429585310992 0x7ec73687bf137e 0x3bec7bb8a5d0816) (w 0x1e8c3fe885515a6 0xc6c14e817f0166 0x40ba278c34303de 0x17742cc85b31722))) (q (q (w 0x2cfc2d445198a8a 0x215428c843b0a62 0x21405987a30ffa 0x2df22efcf8f02fe) (w 0x177c4368479137e 0xc6414e82df09e2 0x7bc01488430636 0x1cbc23684730686)) (q (w 0x2482c8e8089e3 0xb9c2dd902b10ca 0x11e441a85bf0f7e 0xa442180b30f46) (w 0x5fc042878503de 0x14cc52345e78c66 0x177c28c82ab0566 0x5fc04280b30f46)))) (q (q (q (w 0x13fc11645199f1e 0x7bc18885450a92 0x306a2efce25010a 0x177c21d85310bb2) (w 0x3e3c2f3886d0a32 0x10ee23987fd10aa 0x2d5c2648ab7148d 0x2b4c279852b0a66)) (q (w 0xaac1598a468a33 0xb9c2e385751df6 0x11e441a85bf0f7e 0x146428f81fb10da) (w 0x244c21d8ad314ba 0x1e8c278863f0c82 0x7bc01488430166 0x11b6397846d0686))) (q (q (w 0x12740d780cf0531 0x1e8c345842d06ca 0x10c40bf80850166 0x33e2368613104a) (w 0x25c37482b52019 0x21405987a3093a 0x184c412843102fe 0x1464143409788da)) (q (w 0x5fc21580b30f46 0x25c30988250862 0x160c55f409788da 0x6561fa819488db) (w 0x1e8c7c7827f0879 0xfd604b84310166 0x2cc3d184171049 0x33ca20bc4310052)))))))) (q (q (q (q (q (q (w 0x210c0bf842d06ca 0x10c41fa84170052 0x105c143842a87eb 0x105e2e1843102fe) (w 0x40b412d85bf07e1 0x105c7c7842d0856 0x1e8c0bf808507ea 0x40b21fac4310166)) (q (w 0x3e3c216842b0b66 0x2cc3d1817f010a 0x105e05987a30a32 0xfd621883f510da) (w 0x10f656981fb14b9 0x13cc24e8b83148e 0x13c605987a302fe 0x1a9c38580ff0329))) (q (q (w 0x40b412d8299053a 0x2d34216842b1fe6 0x21b42788f8f093a 0x7bc0148843082e) (w 0x1e8c04b817f010a 0x40aa0cac3f50166 0x105e210825b189a 0x191c33e843b0961)) (q (w 0x7bc3df88c90c7e 0xa6014884307ea 0x289c5aa804f0ced 0x5fc04280b30f46) (w 0x195c2d143f59f1e 0x90c14e8b5d18d6 0xfd48158029001e 0x1ff420b8a091452)))) (q (q (q (w 0x2cc3d1817f010a 0x170c0ca8f8f012e 0x2412d8c268053 0xa60148342812f) (w 0x5fc04285b31895 0x30221a1c0b30f46 0x16c41f843f58052 0xd0c1fa8b3713fa)) (q (w 0x10fc05987a302fe 0xa44368f8f032a 0x13fc2cf8dce8687 0x289c51482430a8a) (w 0x21b429883430012 0x21547c78b3f0052 0x1e8c0bf80850ffa 0x3532014c1950166))) (q (q (w 0x263477d43438a5e 0x297428c843d16ba 0x65401484f31706 0x7bc18880b30f46) (w 0xa6291817f010a 0x2162a081b71629 0x192418d81eb0631 0x19243138f748167)) (q (w 0xdd4562829882ff 0x112415a842d0b52 0x6de0268be8832b 0x1aa20f5c155028d) (w 0x11e422e41ef8166 0x105e028817687eb 0x8844f944219dd2 0x13c6061873c8877))))) (q (q (q (q (w 0x11e43e6848119fd 0x148e0d384ec8a33 0x16a216dc2db0299 0x2934232452f96b6) (w 0x13cc5f98abe8b87 0x440058e0c8bb3 0x177c0ec8be88bbf 0x17b64e9883e8bcf)) (q (w 0x183e10885ad12e9 0x78c0f380511bd1 0x14c427e8af88c27 0x47c2a48a5d0a96) (w 0x16bc63c411f931e 0x13cc2a1859b0bba 0x166e08f898f09fa 0x228c43a80510081))) (q (q (w 0x427c56d4631871e 0x263c32e8b3f1906 0x19662798f7a8ca3 0x234a335c9b709d9) (w 0x21743d08c2f0b3e 0x1a9e03c873c8d37 0xfaa374d08b0fc5 0x3dec55d43eb9aba)) (q (w 0x1bfa3b0c4f30e17 0x2db426446ff9fd6 0x1e1627f893f1566 0x1e8e09e89410761) (w 0x170c45e47bf86fe 0x2dd483847d981ee 0x1e1421e8e8e8ff7 0x462412cabf0b0a)))) (q (q (q (w 0x4400585310f02 0x10f45698e3b002a 0x1e1426c8585104a 0x2afc23684f31ef6) (w 0x291c2c58eb48233 0x16842998d510b0a 0x136649f85450b52 0x3ad42d6858b148d)) (q (w 0x136427f8533104b 0x136427f8824906b 0xb142018660904b 0xd5c2c185a50bba) (w 0xee4579838b118a 0x326a429c04f1146 0x17441d648658b5a 0xeb62c183570716))) (q (q (w 0x18fc394897715c9 0xa74067831b0b16 0xeb42d2830b0b66 0x214c2a485ad03f2) (w 0x20d44128e250302 0x2b8c26c84fd09fe 0x166a067c5ad2006 0x16c46ca825b1752)) (q (w 0x152454185ad0b66 0x6660cc8cc884b7 0x1364067825b1935 0x209471285ad0442) (w 0x3e3a067c8350a92 0x33e2d680cf1722 0x326a12dc3d708bd 0x33c2c285a50556)))))) (q (q (q (q (w 0x33e4c781190b5a 0xeb66a78e870f61 0x136600480bd166d 0x33c40685ad1fbd) (w 0x21e452441198232 0x107409c459b85ce 0x6746c9805c904b 0x16543cf483592e6)) (q (w 0x9bc70248539042 0x137e26f85a090db 0x23b20f7c1ef0a81 0x2f2243cc2f30902) (w 0xae47d549418862 0x1e4c2dc862e9293 0x104c2d440898112 0x372410b44138b42))) (q (q (w 0x61c502462f8432 0x3bec5ae8f768f27 0x18ae325862a92b7 0x192e17f82fd197d) (w 0xe024b3c3a10769 0x25be1948327037e 0xee41dd83731745 0x2a8c2218b5086e7)) (q (w 0x23d449b8b58933f 0x1ef417688bd0bfe 0x26862da85b910c6 0x117a1bcc44f06f1) (w 0x16e481a49a3960a 0x41c33f49b7834e 0x26dc14c49c58206 0x33940fb8f9e93a7)))) (q (q (q (w 0x40d24f1c26f042e 0x18fc1bf865b0cd6 0xc6c43184c91066 0x20443eb85bd0b7e) (w 0x87410b8051196e 0x3c51c88510ff2 0x274c14d8241053a 0x255232dc9b703ba)) (q (w 0x132481a866b98b6 0xacc7cf81d51472 0x92433f824113a6 0xc6a32dc9b70cb6) (w 0x16f432d49d395ce 0x364a32dc9b70536 0xacc7cf4a05846a 0xd47134a278556))) (q (q (w 0x32f416e8145138a 0x21442df903d13c6 0x62c32d828d051e 0x19fa0a2ca2703aa) (w 0x4074428c0bb0186 0x21a62dc88690cb6 0x3d124e2c2771bbd 0x196c06088230b72)) (q (w 0x20cc3df881093c7 0x13b42df805106b2 0x218c264903512aa 0x77432d80930b7a) (w 0x2cb44f1872d10d2 0xa2c9b7028a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3874275668825586712615),(2,15238852613418722279455),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(20,1982578),(35,8892321548159524642955),(36,117660630597718),(37,869294244556415123),(48,113261375897743),(49,1026919683100868776),(51,1094496220117393614),(58,544757697290793403921059741836),(66,911158025053400114022767231010),(67,85837127803408787347546131),(68,14362787926),(69,981886983818403975),(72,8929061901823307538601),(75,69521167655635012883234963),(78,963870386419859479),(79,117570471175457090184601610),(80,132503030833198),(89,130869909619371662761017375),(103,9335137987568378314830),(105,599232802892935526924194168989),(110,1135013221251162159),(111,968375087236817043),(112,1085494516071702694),(113,869295344000442415),(114,972878685320454167),(118,16175169737),(120,927837190884548746),(121,1026944424797028512),(122,12765628834200420605963),(124,11843291631065303212058),(132,8117553796212875042955),(139,557139818393957665187208216715),(140,1139543211372970062),(141,69291121041790809157195973726378098714),(143,9335137988668359827632),(144,128658296979562),(145,1008908578696323130),(146,7018308004812538888719964559761467),(154,1026944423119028381),(160,1067478468093370536),(162,1080966727188471920),(183,104881067035475740862144538),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,309517351981630540618521763869),(191,1950159254032228399),(192,873793445264703622),(193,104881066652667023689203735),(200,107214464712872),(202,8855473101504662151318),(203,126458468417626),(204,11142887389289694806063),(205,10847144912192706764806),(212,1040455773166362759),(214,819750800968704134),(215,1035923583082487942),(216,1035927981128999046),(219,8892118868581959327883),(228,1040449725315408011),(230,12765561280206010277919),(232,101709187899414),(233,10994736881380184383498),(239,1058448728514674830),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(245,869282149592932502),(247,2292179711696885356113830747586591),(259,2028481148541329181534812146778143),(280,131954281685166),(281,623995835435480081990893887638),(284,1085484071449395373),(285,1135039055814991951),(287,11289920813158069854226),(295,102266997989527),(296,56826413423925238221193362),(297,1089973376486105234),(298,1089973376620322962),(299,2398346975798534291481),(301,12765664863547799822362),(302,8929061902373466005673),(305,1012672734756945604285812719641),(314,292766413452714010),(319,972895731307700371),(320,35737819275295),(321,123314123386405014953541657),(323,9298249016766092738771),(338,8523382168583599734931),(342,76171218835662160956563612),(343,1040455771018895529),(347,1089990971020664967),(350,1425454),(356,1094507216106094773),(365,6899870504772298784910),(368,132504104542368),(373,15101255875),(386,869295894897729693),(389,76473561164692741804105885),(393,118761685377159),(395,35737819144217),(399,4206308057702352912402),(401,3394610782212584628246),(417,1085496718316142765),(420,138553901629564),(425,27808651527886044909617183),(430,1260130955539798662951303127302610869253562393),(438,963883583378350214),(439,963857191877664907),(440,8486466158039662133442),(441,1026942225639661710),(444,127008694198473),(448,1026919682966642856),(449,57491484122094753617131021208209539082),(450,118759538204838),(457,1292601816894627896),(458,1053962173263995018),(470,10552519497145680912406),(490,486447588594638895),(492,69823768081461586374811817),(493,34458075595187426402336786),(501,599232500292505204447992463560),(502,981902380739747986),(503,1089988771796639890),(504,1089990970819895442),(505,1089990970954113170),(506,12765709902292852555850),(508,8458074324795364698291946002014234),(511,35738087579677),(520,465519862336850895076083253388),(521,8560262133286075433112),(523,62569069307998209462886534),(525,1504250109868236874),(528,512565815771121345115649622159),(538,40213832639012752343226469995987198125),(541,7084346957657390309440),(542,16175128749),(550,1026940025743884441),(552,123708548309145),(554,127007083389081),(557,8966090515553747280019),(561,1035948325181448397),(563,562985689629827094),(566,1139543212379799765),(573,6936818045461833425043),(578,14942425704640249831490),(585,8412710713539151020189),(588,15237492540627860709402),(590,132505648160937),(592,9335079443521531822237),(593,4612095886679368613917),(595,1135030266232520860),(596,932353984919879819),(601,3947873480190435123238),(608,194621209362531),(610,8634116677871190270156),(611,1062978720112394410),(612,16242262243),(613,15705358563),(620,8929061901822569209991),(623,1099005317906890951),(628,70126220951342823417389230),(632,64986847178252377344000064),(634,1135039612953878729),(635,132506654875817),(640,1080992019110232232),(647,8523368657784717983887),(650,579413972580698003049355411487),(652,58034379909235001332031552),(654,1099010265910280359),(657,1040455772025577647),(659,1044953324406112407),(660,1008926170882457679),(663,132506722173097),(668,1135039063399416012),(669,1135039063399415980),(670,1135037413930541228),(684,1053962174002225353),(686,199568541573167),(696,40379986145916227773438749987652812950),(700,4317051569788667977746),(704,8966135550450710536373),(708,1135041812513849524),(715,1751962934055714870),(717,37782141889192400624238617),(725,123708011634841),(737,1292583126337929242),(742,1292566082363998234),(743,1139543208419901470),(747,8634058098081557733406),(748,73753367385608828988694722),(749,1089994819378847928),(751,68915929865478614002499726),(752,120410415939723),(753,14942159955973048975366),(754,133056008216690),(755,596758131740044746872449204366),(756,1085489020795371696),(757,176479200444520),(758,70730425300422352389496879),(759,3547451),(760,3121439),(761,3449113),(763,3416349),(764,3514653),(765,65289927034732198289334346),(766,508966138500341782),(768,289712426936337281473950670866),(770,963869287847886934),(771,128658297241706),(772,14499591230488700059682),(773,14647165183078376472610),(774,72844901903756808494145704),(775,76473192207292168823758991),(776,788217906391629963),(777,1053956124741828779),(780,11031603344631304355874),(783,481918149437284378),(785,3481903),(787,3547439),(788,282280554095039643588122443794),(789,2908467),(790,309517351981630540618521722909),(791,8486322025807343861928),(792,986402129592811659),(793,3383611),(794,100615380688935),(797,940931151892014619635155959867),(798,80273610948675),(804,3547457),(805,68915745429563624255717533),(806,13097697254072893694018),(807,1135039612953886923),(808,70730646976670289486274764),(809,711649014735487006),(810,1837523629186318402),(811,1085495614979235974),(812,16175128771),(814,1053962173465329862),(816,972895731106177177),(817,1035908187906162790),(818,3383639),(819,3449175),(821,8523413676186657964167),(822,2842945),(823,23287029786),(825,3514715),(827,1089951383434608754),(830,3514721),(831,1080944184179867760),(833,133606837706953),(834,571983612963129057768741756954),(835,222109000056931),(836,8892199938323725557814),(837,972895730905047175),(839,2974017),(840,3732416490909387120726476448981034),(842,32342381650910976496189482),(845,594279531172465898895574876214),(846,103916131229862),(847,7896138818633998917771),(850,106115153797167),(851,7084247865269100265536),(853,4317051569790144495668),(854,118209782366361),(855,1013423729370775712),(856,29058670652),(857,8486331036855090684078),(858,11585118278274758623261),(859,1950108670390165526),(860,76171255940843680185082023),(862,1099010265910542536),(863,1098997068817916055),(865,3383659),(869,684627416971264024),(876,1026944423119020189),(884,14497112150),(887,1418702609883955260),(888,131955220676705),(893,133057014972513),(895,10552501466254228578332),(901,8560329705974331457736),(903,1089990971021189321),(904,1026942225236975816),(921,1040455772629557383),(923,819735405792378934),(925,837749804301860922),(926,864771402066083904),(927,1878069771875614780),(928,4612122917624927969311),(930,927821796849270862),(932,1747451636638908482),(934,981864992377716826),(936,1008886590141939808),(937,1414228693312036890),(939,1441187618846343197),(941,1135039612953886924),(943,1085494518957662415),(944,8892371099301103386824),(945,132505983885488),(946,579413971437062924173486784571),(947,1135006073687965820),(948,544759813907237043329574289551),(949,1089990971155439762),(952,139102717935797),(953,8892380088356335665329),(954,309519165923766794971609792538),(955,1040450275608486035),(956,69823399006950930005614726),(957,127008089907353),(958,9039931538342447481026),(959,1139536065151385760),(960,127008761307337),(961,9335147007963316027569),(962,1139543212379799721),(963,175926223003677),(969,131954281717937),(977,355825057190371350),(1004,409872651033993247),(1014,123617277192009961460531234),(1021,68010046828697926813081626),(1042,1288077327754059802),(1050,510089633608674139846841974918),(1061,8855491084563197567006),(1064,8855405529915917942896),(1065,128657223237738),(1068,720663361889706131),(1071,139103322202327),(1074,16980426934),(1078,15570804917),(1079,3383583),(1080,2629919),(1081,1026944423119298717),(1082,13892935819),(1083,113812742332551),(1084,4612194984015260295197),(1085,1288079525166702614),(1086,783720354011013254),(1087,29058670648),(1088,35737886253078),(1089,133054799429687),(1090,8264979067335235330075),(1091,1094503917571219657),(1092,3383599),(1093,8486484160886587252763),(1094,10552519497145681133599),(1095,74054971570132142487961751),(1096,131956831207521),(1097,131951999328286),(1098,292766964282376230),(1099,129361814882671981649944602),(1100,127008023109834),(1101,117659959279646),(1102,113813078196363),(1103,1085495066498539680),(1104,68916594069877852527411339),(1105,13892804747),(1106,3547423),(1107,1026919682631073959),(1108,508966138500472874),(1109,113812742398087),(1110,8855419025868775497821),(1111,1053939631262097546),(1112,2482463),(1113,8855301932278463569979),(1114,968375087236645023),(1115,131956429242426),(1116,55617339620467223978008607),(1117,131954281029696),(1118,157236270161951),(1119,39881627086777164891029225775240962187),(1120,166033436925999),(1121,8043712770668483002454),(1122,968374535870169230),(1123,76171219020332837369381058),(1124,1441220604597854264),(1125,157233854013465),(1126,32341164021669329054703642),(1127,557137702331033461370897154182),(1128,72846340947973834312057026),(1129,1044962122311065775),(1130,68311392862410090492641326),(1131,127557778735257),(1132,35738154688534),(1133,34458075608699324796076050),(1134,932341340871843994),(1135,963850593868234838),(1136,6715330993791345016878),(1137,76168193357941247314985006),(1138,436899747295928380),(1139,3481935),(1140,1085473625350676640),(1141,3121473),(1142,4612194984015327404092),(1143,3383643),(1144,3579082731499056414794),(1145,2842939),(1146,3416379),(1147,2580767),(1148,118760209195168),(1149,1134987379708313724),(1150,8855491120847081283680),(1151,72539681625894415052931112),(1152,9335079445721964413122),(1153,1094495120471548102),(1154,35737886384166),(1155,67705712620638843091812430),(1156,8264857495984155508782),(1157,68915892971990466314748043),(1158,869290946961080477),(1159,1139516820342284448),(1160,1040432131183337622),(1161,3416445),(1162,3514655),(1163,134154848501913),(1164,109412398870107956041179215),(1165,123709555384477),(1166,932341891634380959),(1167,139104530137272),(1168,986407080079843475),(1169,7084265876919165763648),(1170,7932924192900087103622),(1171,842260551895662682),(1172,788217356300238987),(1173,842269348257251467),(1174,14430003350),(1175,932341340804694166),(1176,133055269830720),(1177,1085473625686343855),(1178,35738154819622),(1179,3416411),(1180,9335079445721628868802),(1181,9335137992516784636088),(1182,127008023109774),(1183,139104530268376),(1184,977349845126225949),(1185,3579078226249758760989),(1186,139104395829424),(1187,932353986195079302),(1188,133606233612469),(1189,1139543209829310624),(1190,113813211955339),(1191,1035945575462789254),(1192,10552546536335765930043),(1193,1044962120432017583),(1194,1040432130981970062),(1195,70729244407042865610743839),(1196,1134992872366907451),(1197,9298249016766092476596),(1198,842269348726947979),(1199,15503745190),(1200,66196326490279354777616518),(1201,8265123215508995563547),(1202,842269899086880907),(1203,121509928083654),(1204,25841073643542),(1205,9334975834338937225364),(1206,100067437764751),(1207,8412584595705812050080),(1208,134702658117778),(1209,869295345141883022),(1210,1089999768187879590),(1211,8486340030308973068315),(1212,1876152),(1213,138554572243041),(1214,3481969),(1215,1135030266030686301),(1216,1085494518286459078),(1217,127007485780103),(1218,94905289007684416478355482),(1219,129204093018158),(1220,132503567728809),(1221,118211392684167),(1222,864792845160399020),(1223,1695939),(1224,4612208495362153349176),(1225,8855401009271242760281),(1226,63145348290970494991996903881989120026),(1227,1135037413930401964),(1228,113809588076679),(1229,226503757889592),(1230,292766965087748122),(1231,69521647356566916585554114),(1232,4929219782689277243562001869021210),(1233,104580053358461655569883162),(1234,1360145915297783846),(1235,94906506713487256108621874),(1236,562999985562935327),(1237,175930249584669),(1238,35738154819626),(1239,562985691509022762),(1240,8523368657783174389913),(1241,7969822170901023391804),(1242,113810661818503),(1244,8633913992245169733770),(1245,67706930164301651246252182),(1246,7969822200590522040467),(1247,175930249584699),(1248,76472970819354333613318338),(1249,932341339932188702),(1250,72542522874900561591132327),(1251,76171218835662161023672476),(1252,6863008486290155315225),(1253,3121467),(1254,932345738918355079),(1255,1058466322848465038),(1256,16107962574),(1257,35737886253082),(1258,131956429406286),(1259,118211393175753),(1260,3481963),(1261,103915594293390),(1262,96218677321870),(1263,3416427),(1264,85222285762590),(1266,1013416029702013078),(1267,4612208486017445355549),(1268,14020088508102268911676),(1269,68917073721256414755258518),(1270,1013428127551529110),(1271,15101239507),(1272,8412728725739107090582),(1273,131954280882240),(1274,1040449725315760270),(1275,68916704772862492213305538),(1276,10478313633852252479517),(1277,7084252354570109820987),(1278,118211594215559),(1279,8412710711340798935190),(1280,113813010899103),(1281,1013430327178846411),(1282,72542633514826559015665803),(1283,71032804631086303169601739),(1284,968389382498336903),(1285,123709823377565),(1286,1026944424662892738),(1287,968361341193633816),(1288,7084387452663326171179),(1289,134155922235561),(1290,4612095881731566403615),(1291,8412728729038447247554),(1292,15385147557458993209373),(1293,10551947467966604615705),(1294,76170370253894177950154810),(1295,1058442130840871051),(1296,113812742332555),(1297,25841342079002),(1298,932356186829086879),(1300,8486326530506415587462),(1301,69519986919886462005698694),(1302,15101255840),(1303,106115020226720),(1304,72846267106938949104754862),(1305,828762948898070675),(1306,824246153117777944),(1307,119310837670039),(1308,1094477526070509718),(1309,1094495120471548054),(1310,8597223194671707512982),(1311,1089995919091949766),(1312,9298140883638609731611),(1313,118211594494102),(1314,8634085150470546735193),(1316,1288077324264357913),(1317,1085494518286393527),(1319,173177041051677),(1320,8892371043767577747516),(1321,1292566082363932698),(1322,26296350451642499535708185),(1323,123709488251030),(1324,1441220604597829661),(1325,13356005721448725102666),(1326,16175128752),(1327,127558047432916),(1328,3394610777814538117142),(1329,940906974040069923420387377230),(1330,9298244509318241878237),(1332,4612122917624928018491),(1333,1288061931101593622),(1334,104576695564619044209549341),(1335,1040449725517127830),(1336,12765709902292852490266),(1337,932353986195153054),(1338,3579082731499056414746),(1339,129206509478086),(1340,133605159788725),(1341,132506655146182),(1342,1085494518957400233),(1343,1932094823784398874),(1344,4612172457219889520669),(1345,1035925232752582790),(1346,1139516820879220896),(1347,113813010768011),(1348,932332544376094859),(1349,4612172457769041363003),(1350,101714959540255),(1351,134705275666645),(1352,8966104026902922125513),(1353,118761685926023),(1354,13893189767),(1355,134154915602585),(1356,1094507216106094805),(1357,123708011675801),(1358,139104530268344),(1359,69521204589670402503540930),(1360,73753330469601033963888840),(1361,15101296855),(1362,8486331036855090659496),(1363,126458199769116),(1364,824256049930616982),(1365,131956429144110),(1366,37222278570141407825091914341341610124),(1367,7896044216647773003834),(1368,116010826260627),(1370,1040455771153162409),(1371,127008761110697),(1374,107214665932886),(1375,134156593717464),(1376,9335137988668561154249),(1377,94904624852840169098043423),(1378,1080992019110232231),(1379,12765561280205473407007),(1380,123709555220639),(1381,3394610782210705539094),(1382,8929264577001349898375),(1383,1040450275608510671),(1384,4612203982417885093917),(1385,16175169767),(1386,134154915684535),(1387,1022417731398590602),(1388,3394610777814941007898),(1389,1035947225669820618),(1390,9298240005718076661856),(1391,119861331779735),(1392,33853944816845430664478764),(1393,1974501),(1396,7158178969948368552070),(1397,16980517057),(1398,128106460790951),(1400,1094475876803010707),(1401,8486466158039729242251),(1402,9298244509318174769373),(1403,4888640139939716502281388394299568),(1405,824246703410593939),(1406,940939013525403965817992208413),(1407,157234122448925),(1408,8855306451275415355552),(1409,1085473625619144864),(1411,12765709898993713274909),(1413,1053955570086527073),(1414,118211594018951),(1415,14020088509751939129436),(1416,8929206035155875692742),(1417,127008761372873),(1419,4612208489316651565116),(1420,19194372127),(1421,127008761258150),(1422,436899747295649814),(1423,3579078226248617910301),(1424,1585335794821431325),(1425,183632065585222),(1426,1040450275608019079),(1428,7637780809464249835658),(1429,8929264583050610270409),(1431,1040450275608092807),(1433,106115490046128),(1434,8560329705972183711912),(1435,8929061901822569136274),(1436,8929264565456209174663),(1437,21476352065),(1438,9298249011815740006580),(1439,1026940026482163906),(1440,1026944423790395552),(1441,1040450275608289415),(1442,70126220951343373106135234),(1443,8486371567602402451558),(1444,9298249011818089128152),(1445,76171255945347832521400536),(1446,1135040163179331785),(1447,132506923630797),(1448,4665518777508030118012423333544130),(1449,5111766455643270619336960078364840),(1450,7932942225441410891910),(1451,139103791669429),(1454,1135041812513890484),(1455,842273746773524627),(1456,7895909108658951888924),(1458,8486470663288824971407),(1459,8892371043767577747515),(1460,127557845835945),(1463,864788446912536744),(1464,8892366595152055836879),(1465,126454441336862),(1466,15101263965),(1467,123709488210123),(1468,27649384504),(1469,623994928667391452267931140296),(1471,869297544769167533),(1472,73450729886136926427553966),(1473,127555631227030),(1474,13893156939),(1475,131953543487662),(1476,1040451924875927757),(1477,1044962122311327951),(1478,562985691508891674),(1479,118761551495349),(1480,118761685901447),(1481,1139542662556877013),(1483,8929237561452778873033),(1484,19194404895),(1485,83017490464799),(1486,202325776801900),(1487,106115490046112),(1488,123323420671525002857349186),(1489,1026942225639629000),(1490,8855486620551492485288),(1491,129206509101195),(1493,1094493471136735379),(1494,13624508557),(1495,1085494518219399373),(1496,1094493471136538771),(1497,12765561280206010277917),(1498,116009685147786),(1499,113261912268854),(1500,123159128227894),(1502,123157517049910),(1503,131953609941046),(1504,6715331001493094449206),(1505,1139516820811276342),(1506,113261912399926),(1507,123157516771382),(1509,131956429209654),(1510,1080977172481187894),(1511,6715330993792620085294),(1512,127008023109707),(1513,14020088505352482938909),(1514,113813010899083),(1515,3947895998738931843119),(1516,35738154688538),(1517,562985691508981786),(1519,8412728729037172129949),(1520,8412728726288393060509),(1521,1441187618846318617),(1522,819754099772031030),(1523,9335147007963315970217),(1524,1085463729074946190),(1525,932356186829086859),(1526,981904030141407378),(1527,8486322025257252274310),(1528,9003105606938620502163),(1529,72846451646456524242100418),(1530,132506923172011),(1531,1013397337870123150),(1532,113812742463647),(1533,227054453342278),(1534,6899902026121131114550),(1535,8117409665079062012051),(1536,1085494516809949353),(1537,1049465169229701254),(1538,7121262956105425625142),(1539,94905289007702009469853725),(1541,157236269932573),(1542,131956429013022),(1543,41875550224940676663520618621694238746),(1544,20268245039),(1546,1103514961828012178),(1547,69823436044572409724002442),(1548,132506990272685),(1550,292766965087682586),(1551,131955758317654),(1552,873796744135131270),(1553,8633913992245169840270),(1554,599232499111764944048062873743),(1555,8486470663288824971398),(1556,69521315270132644193656966),(1557,123159127662688),(1558,131956429406304),(1559,1040432681274695830),(1560,7158124910807975280774),(1561,113812541137055),(1562,968387731083485319),(1563,7600923336363443945494),(1564,8523413684433464967302),(1565,133605696028768),(1566,968391031765778567),(1567,2213875028714106208294),(1568,968376734960574611),(1569,6936818040514165268627),(1570,1040455773166624934),(1571,601708682971479263127449272524),(1572,69823804979453883109982342),(1573,599232499111764944048062873734),(1574,968382784086392978),(1575,1418684464183353370),(1576,1085473625216540847),(1577,125908511481958),(1578,1085473625619234989),(1579,1044962121573064870),(1580,604188189753717388217981264050),(1581,127008760782983),(1582,1080987065670254726),(1583,972895729025728659),(1584,123157785485370),(1585,824246153117778006),(1586,963870386017198219),(1587,6752224487990373728342),(1588,130873009199294454394380330),(1589,7158165463547197513866),(1590,35737886384170),(1591,9298244509316563935374),(1592,132506655146150),(1593,64986515114354246910296094),(1594,15100805273),(1595,127007485845639),(1596,579425459774628592790361669826),(1597,1049465171377447046),(1598,14020088509751939129404),(1599,932333094467387531),(1600,68917073730261963869634699),(1601,1035947225669755014),(1602,720663362090942603),(1603,131955221282874),(1604,1080987069697228864),(1605,1008911877231206464),(1607,126457663111246),(1608,131956831862896),(1609,126458871070816),(1610,532372856547274895651708911754),(1612,15436791990),(1614,7600896314770914394139),(1615,8855274911783164182555),(1616,123159665098848),(1617,12765628834750780792858),(1618,1080987069696950302),(1619,131956832125040),(1620,131956429291584),(1621,126456052301854),(1622,1090003613928317097),(1623,96721149830549149864886302),(1624,123159664451680),(1625,16175169705),(1626,76171255940843680185090215),(1627,564559297937638673671957897362),(1628,837768498281513018),(1629,788217906391621767),(1630,824254950485975175),(1631,8412526042313250930856),(1632,1040450275608486038),(1633,113262180704314),(1634,113260301787166),(1635,810742502202261534),(1636,126456320933946),(1637,131955221053470),(1638,864790096045736000),(1639,113262583488576),(1640,7084337941660231131200),(1641,123158187860032),(1643,132502963724459),(1644,72844938756707060769087634),(1645,113262583357504),(1646,123159128309824),(1647,7084391984856363483200),(1648,8523413693231168536710),(1649,1094503917571063974),(1650,101716571013289),(1651,995415378779332754),(1653,123159128260666),(1654,6862977020473640075402),(1655,16108003425),(1656,138552290541665),(1660,131951865110556),(1661,128656685744225),(1662,8633778846316015902747),(1664,1080983771161567322),(1665,977399328853844022),(1666,968361891486474387),(1667,73450730012249808406995078),(1668,131955221004312),(1669,968370137823658119),(1671,8965946382771606093992),(1672,138553499172988),(1673,15033983055),(1674,7932924197847889428614),(1675,968374537145409671),(1676,8523413693780991615123),(1678,1089994819513245842),(1679,4543804502870635784723267683778700),(1680,109413756493959),(1681,62266099893248066636038278),(1682,391839008923312153),(1683,119860592648282),(1684,133057014841456),(1685,869297544769216672),(1686,113259899133976),(1687,1008886590141939825),(1688,13826023521),(1689,37782879876059936313434141),(1690,1135028616763613340),(1691,9298172442926029996188),(1692,8486340029207381065789),(1693,4908939880702995718222862546747560),(1695,1040455770549117063),(1696,1044962120163614886),(1697,96768768532615),(1698,8892141388779454971934),(1700,1053944579802652841),(1701,1139516821147680944),(1702,132506990731440),(1703,10552519480646496935958),(1704,16174751913),(1705,113260301656094),(1706,16174678185),(1707,132506721837225),(1708,133053122068510),(1709,1085495615516033054),(1711,117658348216350),(1712,133055269552158),(1713,139102583504926),(1714,14020088509750865256508),(1715,9298140884736309698590),(1716,127008761045161),(1717,131951999180830),(1718,2842927),(1719,869297544702066861),(1720,4746653366473757432138642799214726),(1721,106115154460838),(1722,7600770169993567715350),(1723,132503836164269),(1724,127557845917879),(1725,869295345141883040),(1726,134704335896755),(1727,70428452320659943097426078),(1729,7969961819877766783126),(1730,6752183951195412414550),(1731,7158160953350030549130),(1732,70428415467721786926940354),(1735,1139516820946280621),(1736,72846193198358316763701416),(1737,96768768655499),(1738,8929061902373466046630),(1739,133606233538739),(1740,8892199937224012447774),(1741,129203220398110),(1742,8929075413172348158118),(1743,128104850071694),(1744,532372856252041408883350126726),(1745,76171366553746431651799219),(1746,8597218683924583137414),(1747,4746653365566915461945481910894726),(1748,118211594494136),(1749,4888642616424737661255459213418679),(1750,125909115519128),(1751,123709756276893),(1752,8412728725738905682080),(1753,716156463526002742),(1754,1008925627905581208),(1755,73146875099735434166681735),(1756,4612208486566060294173),(1757,752189109372567687),(1758,596758131850878358442324009143),(1759,1139516820879220912),(1760,626466575771387920914379538600),(1761,8744810635517526139046),(1762,869298094457921712),(1763,73752887725212070577709239),(1765,4929100957977402469016370397888576),(1767,599232499111769452597506064552),(1769,16175112368),(1770,599232500292500697545736077446),(1771,1085473625417834669),(1772,101167351849095),(1773,106692315775975040330727453),(1774,824246703410618515),(1775,9003092073048182218919),(1776,1094475325906346131),(1777,601696894284332867983982583872),(1778,13356005721448725102634),(1779,38884584370724171464149310769110007942),(1781,9003092073048182218902),(1782,16242204843),(1783,126457662546022),(1784,1035951067181662287),(1785,126458870505574),(1786,131956429406321),(1787,596756620582909861617053794498),(1788,8043618171438351753274),(1789,824246703410593945),(1790,1089999768255258822),(1792,58639691477383589835980938),(1793,58639654547857848767987850),(1796,113811198763143),(1797,67706967192906584519057504),(1799,8412584591307564245134),(1801,9298028311794096201905),(1802,123159664549984),(1803,133055941099616),(1804,16309338339),(1805,856725237389638869256136818714),(1806,9298248990374592127145),(1807,13355924648408021327914),(1808,1135039612953886861),(1809,9298023757610624966720),(1812,1058442681200779430),(1813,8855306451275012636719),(1814,68915893012529460567990440),(1815,1085473625619226797),(1817,68917073748281861346967709),(1820,8486204904174586142811),(1821,124806650757288),(1822,8412557571359201657000),(1823,9335147007963316027559),(1824,8412526040113757872262),(1825,1135041812513841332),(1826,564558995558641344821335548071),(1827,106115489980585),(1828,623994928667391452268266717384),(1829,71335294362919492103053487),(1830,1012654900665982928595003260938),(1832,7121285483450149871763),(1833,8892357587952801013936),(1834,68915671629080378624761991),(1836,65591568229887283272237190),(1837,8892199942172217614513),(1838,8265123242997524987979),(1839,8302012201159990853766),(1840,9298262511619103187123),(1841,11621863147636018077725),(1842,6936818046012461760659),(1843,1085495065290563751),(1844,968375087236792467),(1845,1040432681274720431),(1846,69823878640316744065187990),(1847,7121285486749288890539),(1848,117658348314654),(1849,8412584594056276205740),(1850,571997215260455925765106925736),(1851,8597218666330316988586),(1852,133601266843678),(1853,86869069873182),(1854,1135040162575089844),(1855,1135040162508054697),(1856,11585037196439035723823),(1857,124806986391724),(1860,8486484144393913065499),(1861,1053941280395296874),(1862,1026919682631098536),(1863,927840490828922958),(1864,981870484633411611),(1865,1035908187906162803),(1866,1089997563459879046),(1867,828762948898177171),(1868,126456051949622),(1869,1008905284121591904),(1871,32342160285471893740576790),(1872,1035908187906162743),(1873,1288149350664855583),(1874,126456320385082),(1876,623994625882480176606483972252),(1877,8633913996085943459883),(1878,711654509138894875),(1880,7896044219949998620695),(1882,1035926881885814886),(1883,126458870521952),(1886,481935191867514911),(1887,1094502817254269129),(1888,139103322177693),(1889,10551803352778528759833),(1891,24160051239),(1892,133056343834720),(1893,8264852966542716223510),(1896,1876184),(1898,100063209406518),(1899,8523269561548874842287),(1901,1013416029702013070),(1902,238050374803487),(1905,25841342078998),(1906,828762947891437703),(1907,132506654843053),(1909,6863017558368784269427),(1910,131956429471830),(1912,932341891634380939),(1913,8523413693231168536719),(1914,70126220951324129169359015),(1915,932345739992227975),(1916,2398346976348290105366),(1917,134156593717432),(1918,134155519590553),(1919,1080977172749623354),(1920,7896044218846057586715),(1921,8633913992795529773222),(1923,1094499516303065238),(1924,16175128685),(1925,3357577669831192469526),(1926,7158178974346951868550),(1927,123157516910679),(1928,932341340804661275),(1929,708174245916458614943049252976),(1930,133605159870645),(1931,481920898283561007),(1932,563008781655957551),(1933,1022435325195247754),(1934,12765583798204147130397),(1935,11584825526706189361181),(1936,28789956634),(1937,16174882992),(1938,1040432681274704047),(1939,409863304178499615),(1941,6752197464743073595478),(1942,4317051569790614159411),(1943,76473413563709757532315816),(1944,190771374579741),(1945,4612167939325604323375),(1947,4612167939325604331567),(1949,157788307726395),(1950,1049438776252481590),(1952,16174817449),(1953,126457662455905),(1955,129206509232267),(1957,9298262516566905512115),(1958,12987489725868378169432),(1959,131953610063959),(1960,9003020035797189853336),(1962,1080992567254663265),(1963,12987642854858214350936),(1964,1094499516370313382),(1966,708171223601909578370112487526),(1967,7158165463545855164550),(1968,8412544060560386654376),(1969,131955221332032),(1970,1585335794821455960),(1972,9298239962829606625341),(1973,8855419025868774957083),(1974,3579082731498989117471),(1975,133055269535772),(1976,8043708243427744768027),(1979,132506655064248),(1980,8043744286519219970071),(1981,15571148995),(1982,72846267003352858871840936),(1983,981886983952621703),(1984,76171181577315914944430106),(1985,6863008500583537827867),(1986,139102718173368),(1987,4612122917624860860447),(1988,76170296584027418222059699),(1990,72542670448849852262834336),(1991,16242229462),(1992,6752197464743073595422),(1993,133605159772313),(1994,126456924520550),(1996,8855491110951476633678),(1997,1135020364117450849),(1998,132506923622605),(2000,9298212975316300472413),(2001,41875144472763757057525538908229812372),(2002,1094507216105832629),(2003,76168156288769828441153566),(2004,139104396042445),(2005,133606233538741),(2006,83016282325023),(2007,8043645193034236928064),(2008,86447051553017398090276976),(2010,15436529779),(2012,10552591572333919191146),(2013,8892353066758370107560),(2014,265738219356938269),(2015,11142887376095554420783),(2016,8855491099955487432747),(2017,10552672637127211860092),(2018,4612167953620597465117),(2019,128658296430698),(2021,4611951758295274070038),(2022,70730425570672415227732015),(2023,70730425570687812551573551),(2024,76170369974642956996829215),(2025,126458199785502),(2026,126458468679770),(2027,126456052252696),(2028,8929264569304701395113),(2029,981883686357368922),(2030,9039985566143403696302),(2032,133056343687246),(2034,139102717927605),(2035,623994928667391429176039235764),(2036,10551929455767118389273),(2038,9298239962829606887517),(2039,9298122867041077305433),(2040,11585118260681968443421),(2041,1035937327380496551),(2043,138553901891708),(2044,8486186877131357364311),(2045,9298240005716868702286),(2046,911200040096166714914433204321),(2047,8929075414271926919334),(2049,133056343572544),(2050,74054971570139839136702616),(2051,9298212957725321977899),(2052,828761299496566952),(2053,69520355917831526730317998),(2055,4868357726708106529163214493966366),(2056,72544183234950541930258463),(2057,1044951124510441651),(2058,118207567044691),(2059,9298140900131283918875),(2061,932353985121140783),(2062,131955757572208),(2063,9298249011815740006550),(2064,1090003066655867086),(2065,126457662562401),(2066,133056612319338),(2067,69521277890198554091577375),(2068,1040451924875927691),(2069,599232499886541710892159123602),(2070,599232500034174211926862971030),(2072,981871590654828571),(2073,131956831314032),(2074,133057014972528),(2075,138553901154419),(2077,968376736571383955),(2081,1085468127255666827),(2082,1094492919300546707),(2083,69521167570066619963170950),(2084,4612208489316584456252),(2085,8929174493463661822102),(2086,7637740263871517638790),(2087,6899798441129537486876),(2088,752136875925692458),(2089,8707921669663512699020),(2090,8080642278820653785222),(2091,968376736504135827),(2093,7932924206644854997131),(2094,74054823978158554413744268),(2095,824246153520562329),(2096,72846193157824270782759051),(2098,4543804502870635771214118203359380),(2099,510089329237041093083753201723),(2100,1085468127255675049),(2102,599232500034115663481835536518),(2103,11584848044703789326362),(2104,3948017612972643049498),(2105,557138910998504083376164716682),(2106,11585361481450796834863),(2107,8412728727938801459403),(2108,70729798237272470224715911),(2109,8929206034605582499975),(2110,932356186828955787),(2112,13893157003),(2113,601711403128400909682379235528),(2114,4462655056206179551408873255616652),(2116,15369773271),(2117,14497276099),(2118,120410416078987),(2120,69823436044572409723961478),(2122,777488611213829415970521333810),(2123,8929264587446643253417),(2125,8634116679520659103951),(2126,131955221250102),(2129,8560262096446395260988),(2130,125906967773336),(2131,72846304045476288749224130),(2132,9298244509316899504322),(2135,1085494518957392046),(2137,1094498969097773234),(2138,1013430876934512799),(2139,8855279415932480438384),(2140,72543851207124649225347272),(2141,69520134529876093897367686),(2142,101716033282095),(2143,1040432130646196270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577180 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196e43384810e0d 0x1bd23dfd00f0e61 0x21a63768701158e 0x26de41980f70f79) (w 0xac45cf8e130655 0x3b0c47b8ff093c7 0x23146d2423d847a 0xaac59480071146)) (q (w 0x2e416d4a2780b2 0x2fe428d8c7b03ce 0x30cc60181750772 0x79a523c87500b2) (w 0x382428d8aed05b6 0x291c02c83b917f2 0x2bb45fc4a4790ea 0x13cc5138a47043a))) (q (q (w 0xa2523c18b00b2 0xddc2804a4d8b16 0x299e7f385a3030e 0x6b2559c0b11e55) (w 0x6b600f81bb0516 0x31a0ddc5b718b1 0x3b2255cc4431dfa 0x31a55dcaab01ba)) (q (w 0xb541924ac79546 0x2b966bc828d0382 0x2a6c55580dd1c2d 0x390c5a98acf018e) (w 0xbdc62a80610b66 0x2b54572806316fe 0x7412082490496 0x2d4a030c28d12f2)))) (q (q (q (w 0x16cc2de842512ea 0x315458080d7018e 0x924125806316fe 0x25e400e82910482) (w 0x39fa06ec061051a 0x2ae455d4a9b8b66 0xa3412085b316ba 0x18406e8a9b195a)) (q (w 0x1861258249003a 0x88c72382d3042d 0x18614880dd00c2 0x92c73e81c11b25) (w 0x376148828d0482 0x1444ad8df50289 0xd341bb8f8885a7 0x9041258e7d0a02))) (q (q (w 0x402255dc28d1537 0xb4c55d82170442 0xa34120824b01ba 0x18a169c1dd0522) (w 0x41a410b8abb8442 0x368c2d24ae58482 0x2a6c21a844315cf 0x4c120824b00c6)) (q (w 0x774146897915ca 0x14416980dd0522 0xb4e26d8e9481bb 0x92c169895f1f29) (w 0xb4e12481770522 0x10d62d582eb018d 0x318a576ccad1ef9 0x15046944aef8b1a))))) (q (q (q (q (w 0x13b47c74af98d52 0x16340144b058992 0xc644758d649613 0x942de8b0491d7) (w 0x92c14882d30186 0x32dc737821485a7 0x2c563528e16960b 0x1cb4398884b0a81)) (q (w 0x2cb62c687c8964f 0x256c598ca4d0e51 0x2d4e125828d0482 0x173c2998ad31661) (w 0x2b925a9c24b16a6 0x11340634ae583ba 0x119c382444d967e 0x2934233c7d310c2))) (q (q (w 0x256c5768b530126 0xb4c4bc8ae50b66 0x904148828d0496 0x3d2c82e8e6096a7) (w 0x3e3c05a8aac96b3 0x10c5ac85a51572 0x18c16c8d9d16a6 0x39f44ad84ff15da)) (q (w 0x904124824b0b66 0xa344bc8ae5000e 0x3e3a572c29105a6 0x2b94576c24b0182) (w 0x92c146824112b6 0x13c4ae495b8b66 0x264e4c9884092bb 0x4c640828d15cd)))) (q (q (q (w 0x139c26a85b3009e 0xa44576824b0992 0x2c545554ae585a6 0xe2c29c82010462) (w 0x5a2118c1db0066 0x14e60fc80431ade 0x2b9e08781690291 0x1042d982ff0461)) (q (w 0x13c08781490a72 0xbdc1184b1583b6 0x14e40208b1515ce 0x16cc03181db15ca) (w 0x2bb42738ab709aa 0x904027814912ba 0x2b4060895b0522 0x92c26482d3021e))) (q (q (w 0x307c1258b088463 0x16f4060895b0462 0x14e620283f08463 0x255410a81c11535) (w 0x9041258e7d01ba 0x7744ad8291051a 0x41c441940dd85a6 0x20a2572c72d10c6)) (q (w 0xf0c391883f20e2 0x13b454d4ae595ca 0x39f44ad82910382 0x2b9e120828d0496) (w 0x4082100c1db0401 0x8040318aed89f6 0x28dc1d483a715ce 0x9247a585a5089a)))))) (q (q (q (q (q (w 0x25e41698013000e 0x9041468e7d0462 0x92c2d984c912b6 0x364206808e8403) (w 0x2d64097812d0b4a 0x2bb206cc2410492 0x9041468e7d12b6 0x258a096c24b0b66)) (q (w 0xea65728f6b0786 0x3ac53185f10271 0xea440286fd102a 0x16fc2ba897f194a) (w 0x13b40498a370b4a 0x10c06c43a98992 0x18c54d83a9020e 0x9041258201025a))) (q (q (w 0x8c44ad82d30522 0x16f42d9828d12f2 0x4b65ae8ab8820f 0x8063eb8f690631) (w 0x1bf440a89ab0f8d 0xea41e382008753 0x24c09e886f0c7e 0x3d2c2d58ac68753)) (q (w 0x8c4083812d0b4a 0x92412082d3000e 0x212a226c28d0496 0x1cc417989b30b7a) (w 0xea439687170dda 0x8c4083812d12b6 0x92412082d3000e 0x246c226828d0496)))) (q (q (q (w 0x92c09685a51cc2 0x1c14682410492 0x16cc083823105a6 0x1dac29c85a4820f) (w 0xea62258f84825b 0x41a225cab90b49 0x359c391410785aa 0x14e672f85da889b)) (q (w 0x14e455580e31d91 0x1c17b90091cfe 0x8c40308b0512b6 0xa44169801312f2) (w 0x904146824b0492 0x27d41c884c88a73 0x38c70b45db988a 0x176c06385ab1556))) (q (q (w 0x14e419281c11536 0x256c003824b1cfa 0x8c40308b05020e 0xa44169801312f2) (w 0x16cc1248241051a 0x38e37d8ec880c3 0x2be229cc425129d 0x1d1c28f86fb8166)) (q (w 0x24c46b0881b0fc2 0x13bc27d8c45117e 0x2f7c06c48bf9612 0x207c0718467172e) (w 0x293458488bf0e52 0xd401782d50b7e 0xb4c00982910126 0x9041468e7d12f2))))) (q (q (q (q (w 0x13241188061057a 0x37408385bd0496 0x7ba06cc95b0b66 0x1fbc3aa88470a42) (w 0x40943e988610e52 0x39f42778a4d206a 0x18415e8241051a 0x3742de824b0462)) (q (w 0x1bea071c95b0b66 0x1d1c41188210a42 0x3584413881b0fc2 0x38c2ed8b091262) (w 0xb4c14885bd01b2 0x39f4277810712b6 0xaf4120828d0496 0x8c403085b301ba))) (q (q (w 0x3dbc605881680c3 0x39f206ccb091ac2 0x1ae206ec2b309fe 0xacc06e82991cda) (w 0x184120824b00c6 0x25e415a8dac81bb 0x2b5406b816481c7 0xac44bc8f60820f)) (q (w 0x20fc25987b28463 0x6e45f38d948497 0x3fa447b89a685a7 0x206438187231052) (w 0x1c0a233c7b30dba 0x20fc422880702fa 0x5f64bf87b31052 0x2c1a2edc98f0fbd)))) (q (q (q (w 0x23bc43780eb104a 0x1bec2da884a8df7 0x18fc32089130b96 0x172a40dc4811612) (w 0x1ca4179881b1e12 0x190437d89130e2e 0x206e24085910c7e 0xbb4412c5b90f4d)) (q (w 0x1c5c37d85f513f2 0x17d6584881b1356 0x147c2908ad30fad 0x4e420e84648df7) (w 0x16d43ea441d8ce6 0x16443e98b090df6 0x206e2da8b088df7 0x1a6434b88a50839))) (q (q (w 0x3af415e441d8a16 0xdfc1dc87c6917f 0x26e40e2803f083a 0x1e2c0d387d512aa) (w 0x10762c887d30b2a 0xba4260862b047d 0x165416782d11bca 0x2f7a11fc5910b1a)) (q (w 0x7dc0fc812f06f2 0x1f5c11f81c5042e 0xacc1558015087a 0x2444149807300f2) (w 0x14439e8065049a 0x1f143e88b0900ae 0x1f4c2ca878b034e 0xdfc20d423f8b22))))))) (q (q (q (q (q (q (w 0x239c11f87c71c36 0x180c47a893713be 0x1db420e813b0bfe 0x3dc7c387cd1d7a) (w 0x20943ea8459058e 0x1bdc38b86fb1036 0x21211fc5f51612 0x66c00081d30a42)) (q (w 0x182430586150c36 0x3b8c4b482ef0366 0x180c4be831b0632 0x609e886f0c7e) (w 0x38ea174c5b91611 0x3a0c0d184e11f56 0x1e2220dce831eb2 0x17f220ec5950526))) (q (q (w 0x24c2d1871509de 0x16443dc8efb0f7a 0x3bec3de85210532 0x16543c4841d0ace) (w 0x1ee458484c30f76 0x2abc58e441d8b22 0x2f843d945fd88f2 0x1eac27c859f0bfa)) (q (w 0x3ac40e845fd8f6e 0x1e2420e8609856a 0x8fc17487150b2a 0x182411f441d882a) (w 0x16543c484150e2a 0x1654000460985d2 0xaf43da87390b22 0x159c77e8c608c17)))) (q (q (q (w 0x182c0498eb1052a 0x1c542ca8789082a 0x10f43de460b9612 0x10740d386090c16) (w 0x8fc584841b03d2 0x16443dc85950f12 0x10f465c441b85d2 0x18261558fa4883b)) (q (w 0x81a20eca7d083a 0x1ed43d4873908f2 0x16443dc88d3057a 0x2103c5950f12) (w 0x81c3d984531d62 0x1ed439c87150862 0x1054584841d0f7a 0x16443dc88d3057a))) (q (q (w 0x2305c5950f12 0x2f843d982070832 0x1eac46982bd0c16 0x1edc3da87390e2a) (w 0x16543c4841d0f7a 0x16443dc87811612 0xad475885fc8003 0x1ee446984150e2a)) (q (w 0x81e2ca87890b22 0x7c4610805112a9 0x81c76b8c2f0526 0x69c27683690f56) (w 0x16443dc85950f12 0x15fc0dd8a78840f 0x81c65c82ab048a 0x16543c48ab71612))))) (q (q (q (q (w 0x29e20ddc5910f72 0xaac122857f18b2 0x10662cc8c58840f 0x48c15a84530b51) (w 0x1e243d6835d0da2 0x1ed43d487390e2a 0x2adc0f48cb88247 0x234c15e81230002)) (q (w 0x16443dc841d0f7a 0x11642ca8789040e 0x7bc38a40019612 0x48e3da87a90e72) (w 0x1ed43d4873903dd 0x16d43dd41e98f7a 0x6ec15e41ef8a42 0x1ef438a81ef03d2))) (q (q (w 0x1ee400084ef083a 0x2c242ca87890b22 0x1c62d8cec8377 0x48a0f4c1a719c2) (w 0x6ec0f482bd03de 0x427784fb1972 0x106c20e87bd040e 0xba43c487b90dea)) (q (w 0x16445848595082a 0x611f85f508b2 0x89c5a385011291 0x48e158832b1af6) (w 0x57c5538d391431 0x3264584844f0246 0x2a9a091c4150b22 0xb7c0af85c90902)))) (q (q (q (w 0x2d1c2ba8b330656 0x2c240918a7915aa 0x105464c82b10b22 0x18042e441239226) (w 0x12040438ff1160e 0x10541638aa71a72 0x17dc2c8858d0b2a 0x17fc489893711ea)) (q (w 0x1aca0ddc0f71492 0xc9c19582df0ea6 0x23d409181bb02be 0x16ac3718a490bfe) (w 0x3dc64c82c70562 0x10542c88f87107a 0x6ee07b859a8247 0x114c79d80e510f5))) (q (q (w 0x32640dd86e3056a 0x1f4c7c3883d082a 0x1b8a072c5910246 0x2a9c072815d0376) (w 0x20f409187d30bea 0x164439484151f0e 0x48e32c87f881cb 0x16446e80790295)) (q (w 0x2e7c17d89e280f3 0x30cc7a38e028377 0x28342d441e980b2 0xbee64183ba83df) (w 0x164513835d9af2 0x106e1588b29000e 0x107606b8e590775 0x35e45bd870f1b49)))))) (q (q (q (q (q (w 0x8c0d38211083a 0x17de2128c828b37 0xa545bf819d1c79 0x164440145fd8532) (w 0x363c2b186b88c03 0x30bc0ce826d2012 0xac414c82951bd6 0x50c7e5871c8ac7)) (q (w 0x24c11b8291042a 0x16dc6a7871c842b 0x1b0440188a50182 0x377c2ba85c70b22) (w 0x16d47cc82151ae6 0x1bf440682df03e6 0x3c941928fe7102a 0x87c6c783050656))) (q (q (w 0x158c04982b10316 0x57c4ea42158f5a 0x3a3c2bf8a4c8c17 0x69c0ce8ddf101a) (w 0x275230ac2150562 0x255465e81431cbe 0xddc28084ed1bda 0x9b45cf8a370b46)) (q (w 0x32dc687869d070a 0x1f7c15889790446 0xc3a30dcd7300f6 0x1a747ff85ad0c16) (w 0x185430d832b064a 0x8562b182b1042a 0x182e65f819d1e05 0x208230acc730e3d)))) (q (q (q (w 0x5ca30dc82718fa 0x244c30d8e69086a 0x59430a8d4f0bfe 0xa4404982b11e56) (w 0x3f54072886082cb 0x59420a80e58b22 0x21ac24089a082cb 0x1cb44198f6b0e12)) (q (w 0x2ec3d744358b6e 0x5943dc873b0b22 0x1446ef8575086a 0x7cc4ed8217123a) (w 0x132c103860b060a 0x25e42da85ad0b6e 0xb7c1958d431e4a 0x3f9a0b2c2b1064a))) (q (q (w 0x3ffc6ef85d304ee 0xac4792832502ca 0xc16060841a82cb 0x2e921aecda506b9) (w 0x10746bc859b12c2 0x2e7c182835d1cd2 0x8447f382770b0e 0x8c14881a71bbe)) (q (w 0xc1611182b112f2 0xeec012887502e9 0x7420b4175843a 0x9b4533895f02ea) (w 0x35cc6ca807b070a 0x31a182c2b1060a 0x31140ba802500b2 0xddc280895f09da))))) (q (q (q (q (w 0x2e7c1c28b5701ae 0x35cc7ff8d9500f6 0x5d62d784c90562 0x377c10885851c1d) (w 0xac44bc830502ea 0x15fc70741758446 0x343c6b98ddf0422 0x594111821f02ea)) (q (w 0xac44bc8563042a 0x138c20e8d7882cb 0xe2c02083bd027e 0xac44bc818106ae) (w 0xce41de41758046 0x25a43df4215866e 0x138c6bc845702be 0x2ec05b80a70776))) (q (q (w 0x15f42af878102ea 0x16d410a81930126 0x31620bac5b70b5a 0x5d456a85a309c2) (w 0xa4415e82b10b6e 0xc1627183ba82eb 0x1c7a1aec2b10b46 0x115c0ac8b0912d2)) (q (w 0x102c1dd893d06c2 0xd8604982bd01ae 0xd84182c3051af1 0x7e45cf817506ba) (w 0x6e41c08e4103ee 0x64c15889790d66 0xd8220bc2910046 0xcac0c9835d02ea)))) (q (q (q (w 0xc1419281fd03e6 0x25e401181a31c82 0x3f3a0bac4170562 0x5440af85b50b6e) (w 0x6f42e9830f1cfa 0x5d4552851d030a 0xac420b832b064a 0x5d614882bd0d4a)) (q (w 0x61c0d78fdd06b9 0x32c20bac02302ea 0x20f44b487230182 0xc3c0af8093057a) (w 0x14742e9832b030a 0xac48058a83154a 0x8c0c982bd0d4a 0x22641b743058522))) (q (q (w 0x16c01c8ecb0b56 0xac40d18b010286 0xd7601181930126 0x402c28e82770609) (w 0xaf435282b106ba 0x30ea0bac1750522 0x1ecc16f8fff1d02 0x2b741768690860b)) (q (w 0x1c8c0a88703108a 0x210441f81cf1dc6 0xd8635282b10f66 0x105e8038ee30e61) (w 0x25c42258dd91331 0x16b41b081590837 0x2ccc5c38d950b6a 0x35cc03d80930562)))))))) (q (q (q (q (q (q (q (w 0x106a1b0c2bd02ea 0x56420dc07b0562 0x21144bf89e8883b 0x1c8c0a885ad0b6e) (w 0x73c3198ee30d76 0x1ecc420883f060a 0xb7c7ff85b5083a 0x24c35282b106c2)) (q (w 0xaf40ba8d73046e 0x3ffc0e08d96860b 0xc145cf832b1602 0x5d615881751ae6) (w 0xc168038c3f0f81 0x3a041668cfd0e55 0xd86104862111ea 0x26cc4b484431d61))) (q (q (w 0x1ef43dd87150a42 0x10760af815906c2 0xcac0dc81f72011 0x64c16f8305083a) (w 0x110c6c14305846e 0x1c547588968883b 0x140637f86ec89c3 0x1bac3988fe9104d)) (q (w 0x2454280836105da 0x56427082090c4a 0xd862d58b9f02be 0xaf41b082690609) (w 0xa5411b82990326 0x5d420e85ab0562 0x57c1848b9e860b 0x24542d880d88613)))) (q (q (q (w 0xaf42d682090c4a 0x5d414c841d0326 0x36618283090562 0x362182cf8d0655) (w 0xac414c830502b2 0x35fc80f40d982ea 0x16bc14a85b50d72 0xac40ba829901b2)) (q (w 0x5d414c830502b2 0x2b4453f40d98562 0x210c07786b50c72 0x16d4422897f1052) (w 0xd8638185af0b76 0x3bc41485b11089 0x23d416582d105da 0x20fc0e782050c42))) (q (q (w 0x544352870306c2 0x8dc14c8193060a 0x1ecc1588175052a 0xd8615e86a501b2) (w 0x20f45c382a504a5 0xb7c2db8a4d1666 0x20fc04d84b31032 0x20a40ad85bb0dba)) (q (w 0x245457f88bd0e06 0xc144b482090c4a 0x3643d983610e46 0xa6414a8193046e) (w 0xaf435282b102ea 0x64c2da8d9481b3 0x73c311880f0412 0x327457f8a230c06))))) (q (q (q (q (w 0x57c0ac86fd0e3a 0x1a9440387ad0562 0x5d60b282bd01b2 0x70454e8873061d) (w 0x2c041828fff03ee 0xac44bc8175173e 0x1a9406c88070fbe 0x2bfa0bac165057a)) (q (w 0x1bf438e8c9d0b9a 0xc940af815905be 0xc963d682b10656 0x8dc1928b8702e9) (w 0xaf406c86a5100e 0x5646ba417582ca 0x24c0c98305064b 0xac40ba82951ae6))) (q (q (w 0xaf435280d9100e 0x1cc04640d982ca 0xc0c3b8827b081a 0xc9440340738b0a) (w 0x5960ac8e5e811b 0xa6411b80931f95 0x1a720bac2b11ae6 0x2b1213dcb01138a)) (q (w 0x3c544a48d7306ee 0x14e41dd4305848a 0x219a192c4d90286 0x1a7419343619fa2) (w 0x8a480442a7854e 0x2062153c2a70656 0xac430643778182 0xc9420d8ec8881b)))) (q (q (q (w 0x13f4153840d048a 0x25c477d8ad50b46 0xac46b9829900f6 0x40aa153c0d90d4a) (w 0x90c122826d1df6 0x251a192c2b10522 0x115a206c0c7084a 0x50c0608ba718de)) (q (w 0x35c0b28f5f081a 0x1444327440d8562 0x3c05b805b0772 0x3bec2c38ad3081a) (w 0x1dcc01181231496 0x14fc19282950d66 0x3bec55241238562 0x48c599826904ee))) (q (q (w 0x3b9c72041238562 0xc9614a8aa50046 0x2ccc1928d772011 0x229a206c2b112f2) (w 0xac44bc840d0452 0x2e7c72d832a881b 0x48e158840d0246 0x2454206caff0a01)) (q (w 0xa9a20dc2090c4a 0x48e06c82bd0246 0xa9e0d78ff31155 0x118443482ed106d) (w 0x17fc47a8937059a 0x3ac2259ce911d46 0x48a206c13d081a 0x36457580d91e82)))))) (q (q (q (q (q (w 0x180c3118fbe8247 0x56437e871d15fe 0x1eb415e85af02be 0x2a1474745018246) (w 0x36428088e91296 0x8a474745018246 0x2e7c1958e5b0a73 0x2a922b1c2b111d2)) (q (w 0x261411b880f1b7a 0x2bfc2ff88f5212a 0x1bf4156871d193a 0xac42b1815f02b2) (w 0xaf406c8501102a 0x48c3d6880b0fbe 0x140435288068a03 0x3592091c2bd0246))) (q (q (w 0x244c16681cd0aae 0x3dc2ff88f5126e 0xa52280c479117a 0x71411b82190286) (w 0x3dc462782cf059a 0x201423c81510dfa 0x155c280871c8aaf 0x16d42dd8813100a)) (q (w 0x2bac40a82b1100e 0x89c59982df0ac6 0x17041038d908aaf 0x132c5998aeb1ba6) (w 0xac479287ad0aae 0x155e06c8123044e 0x3c942ab85b71fc1 0x36409182270562)))) (q (q (q (w 0x36409182271aaa 0x2b5422186008aaf 0x3c944068b3304ee 0x36409182270562) (w 0x57c1568d910aae 0x374c57585631666 0x155c06c8123044e 0x158e6c78dc08aaf)) (q (w 0xc0414a8a27020d 0x24cc628886d04ee 0x89c1588f250656 0xac44998dd31b22) (w 0x16d465645cd844e 0x17340c381850c16 0x182a2e6c2271ba6 0x374c0c382ad0a56))) (q (q (w 0x14b46e342ad844e 0x1702295c5491ba6 0x132c7298ad50832 0x32fc62882770a56) (w 0x15240ff82ad0ac6 0x17342a5815f0bb6 0xac4499832b1e4a 0x48c1138dd30aae)) (q (w 0x48e2d980d981b2 0x402c5c08e1d1535 0x2cf2156c2b11666 0xbd474d8293037a) (w 0x16e415882f705aa 0x138c25481728a57 0x2cf41ae8e6505ba 0x6ac117818b03e2))))) (q (q (q (q (w 0xab41588293052a 0x38521aecb331c3a 0xa6409684e3085e 0xd740308249203e) (w 0x16fc421852b055a 0x1a943f588070b72 0x36409182b1057a 0x4fc2cd8fe086bb)) (q (w 0x8342df8e6505ba 0xbd46e283050b0e 0x377c0d281a71c82 0x17f406e8293033a) (w 0x25e40dd835d16fe 0x48e06c81230562 0x4b40638da916f5 0x8342df8e6502ca))) (q (q (w 0x371418285850b0e 0x6940d38e4105ea 0x184149819d1bbe 0x16ac5bf85fd02b2) (w 0xc1615889790376 0x2b121aec12301b2 0x18414984a989c6 0x2b5411984291b52)) (q (w 0x40ec221812d0b52 0x8ce2df85b30562 0x3f742c48b5d151d 0x1b5c04d88028a57) (w 0x138c539808d0e3a 0x64c295851d0b46 0x16ac15882bd095a 0xd742d981bb02b2)))) (q (q (q (w 0x23606c81230466 0x35cc091c0610531 0x36404682338562 0x362046c0d90b72) (w 0x35c447435d8b72 0x3bec53d84f502ca 0x1acc2648c431496 0xbd46e285bd1266)) (q (w 0xa541ae8cad1c82 0x8cc71780dd1caa 0xac44bc81bb15d6 0x4202046c08d01b2) (w 0x2ec21740d986ca 0x28e20b2c36507d2 0x355a1aec027004a 0x48c14944ad89fe))) (q (q (w 0x147602a814c8247 0x44c02980bd0299 0xebc59f80ce8a57 0x50626b81408aaf) (w 0x220a0d0c1a1054d 0x2c47c845638b1e 0x1626087904e8b0b 0x28ca2cdcaeb0231)) (q (w 0x2482345cd8552 0x17f60048c288ba7 0x18b20dbc1d7036d 0xd3485c46018902) (w 0x176632c85d88c1b 0x2a7a30acae314c9 0x263c1b8461ba116 0x2d12316caf30c57))))))) (q (q (q (q (q (q (w 0x3b445a446919ef6 0x1bee8458d888d73 0x28aa37fc34d2105 0x292c51847538012) (w 0x6460c885de8f7f 0x379a2efc007128d 0x3b445bd480b80b2 0x15c62b88a6e9027)) (q (w 0x2d42412ced11c91 0x167c20c4869a116 0x1ce15c80728833 0x34ea1c1c4d10705) (w 0x942fb44d1995a 0x220e32c8c008bef 0x317a1aac3550dfd 0xaac79746ff80f6))) (q (q (w 0x22ae32c90a6911f 0x15c204bc0bb012d 0x2d40ca457186ca 0x20d61118834832b) (w 0x24f2268c2b109a1 0x2b3a474cc4918b6 0xf1404648f78aca 0x2bfc0748a529237)) (q (w 0xf561ea8714923b 0x23242ac5ad10a9 0x26c36d4947878e 0x87c4ed83289297) (w 0x61c15882d292b7 0x13ec54e8fd885a7 0xb4e16989618562 0x2c42254c3750951)))) (q (q (q (w 0x247c6ca84a90b62 0xea422185a91fca 0x16b46ca43a98562 0x258e6df82b1123f) (w 0x26864a3891b1081 0x3ec409d85bf1ed5 0x247a4d3c1590e5a 0x8ce11982b10316)) (q (w 0x223c1228a3712e9 0x2341d781870ee2 0x1dc615882991ae6 0xcac0fb827b0461) (w 0x329a13dcb9f0562 0x168c2b38ab7128e 0x6e470e8d730382 0x23e422182b10656))) (q (q (w 0x3f2c394427b84f6 0x1b8c04d870510c2 0x34d475f8a4c91f3 0x110c6bc8aa3133e) (w 0x9ec0af82b112f2 0x2174653808d075e 0x2c223fcc9470ff2 0x279a21ac823086a)) (q (w 0x20cc2f2857515a2 0x110c2dd85b515aa 0xaf41678fc1086a 0x5d42ff81a711ea) (w 0x21ac3968c9f05da 0x56438487bd1f62 0xf1c3fc827b02be 0xf1c4d34175811a))))) (q (q (q (q (w 0x57c1048625122a 0x48c0d382bd0326 0x23413d82b102ea 0x2ccc17a823084f7) (w 0xc1415644359ade 0x32d2156c27b02ea 0x9ec15682f50b72 0x5d615881750246)) (q (w 0x2da413dc4431f1d 0x258c1188e3f037a 0x2ccc6df8d4b060e 0x373a0dec1750562) (w 0xb4c44782311b1e 0x6f42d982b10f06 0x16cc0ba41bd82ea 0x138420d8d62855b))) (q (q (w 0xea418485ab02b2 0x2c0415682bd02ea 0xab416982b10326 0x8cc11742f582ea) (w 0x5d415682d305ea 0x8c42d78770845f 0xb4c1178d8f034e 0x6f40ba82b1055a)) (q (w 0xc1c4b08230845f 0x8bc5998dbf1a96 0x26841588175037a 0x265c359854c82eb) (w 0x2bac158834b09ea 0x30476541bd82ea 0x168c20581bd08ae 0x80c3df865701ae)))) (q (q (q (w 0x48c0c985bd1caa 0x37414a80930376 0x25e40ba8aeb1c5e 0x391449940d78562) (w 0x48c0ba8979044e 0x1a9406b41bb8562 0x134206bc1bb057a 0x2ccc0ba85b514ba)) (q (w 0x21b46aa83248377 0x25e414a80230cae 0x6f61588b3302ea 0x80c0de82370495) (w 0x64c3528b3305be 0x6ee10181bb01ae 0x8dc1eb83770529 0x1c0c4bf86b51766))) (q (q (w 0x210c414895102a2 0x211415885b50b76 0x35c3d9817515d6 0x182451b8dfc837b) (w 0xa5435987731496 0x8c4158808d075e 0x8be0ba82290456 0x9b4119cefb1d91)) (q (w 0x24540de822f1a1e 0x188431288f5126e 0x64c10182b10412 0x8ac1188e5b173e) (w 0x1a940dd81750452 0x8a41158d0e8377 0x2c8a0dec1750562 0x7f441e804106b6)))))) (q (q (q (q (q (w 0xc3c40c8a5d03e6 0x54409f80c10286 0x245409e872318d6 0x3a0431b863911ce) (w 0x6f4599832b05be 0x24c6b98237048a 0x1ecc3f582b10532 0x6ec0ba8aeb01ae)) (q (w 0x3b2209fc08d1236 0xac409f8d9501c2 0x246c0dd817501ae 0x16d44b88232827f) (w 0x1ec48d813f107e 0xac40dd8d730532 0x8c209fc0d702ea 0x375c15e41bb9aee))) (q (q (w 0x7f60ba82b1027e 0x41e13b81070529 0x24cc575830f18a2 0x4fc15e82270656) (w 0x7f40ba82b101ae 0xc0441a82308467 0x2341d78dd90466 0x5d409f82bd1266)) (q (w 0x41a119c1fd0562 0x25cc7468c510602 0x25e40fe82330432 0xaf4113832b1266) (w 0x41e1588175027e 0xd445fa89970a91 0x13f456a80c108ae 0x31444368277052a)))) (q (q (q (w 0x25e410c89db1d1a 0x5444e381551266 0xaf4113832b020e 0xac457580d7027e) (w 0x31440dd41fd82ea 0x7f40a182950377 0xcac0838151138e 0x4fc15e82271266)) (q (w 0x5d457582b101ae 0x89c0dd893281af 0x31a083c2b102ea 0x3c0838295133e) (w 0x56441a805d0026 0x89c791832b1e4a 0x5d44bc808d075e 0xac46ec80d70b56))) (q (q (w 0x7dc72d8230820f 0xac45cf82e10656 0x19646d5413f82ea 0x25e43598773045e) (w 0x5d411380d70562 0x38413d83848377 0x8ac11482310522 0x6ec0de817501ae)) (q (w 0x3bec20e8f8e83fb 0x6f413681fd01ba 0x8a411582310376 0x35c1588aeb12f2) (w 0x41c5f441bb82ea 0x6ec59981f302ea 0x3d742068d5e837b 0x1ebc78082cc83e7))))) (q (q (q (q (w 0x164447c87b883fb 0x17fc47a8fd303fa 0x57c2d58aeb03e6 0x5d406b813f02b2) (w 0x6ec599823705be 0x25e471780dc83e7 0x3760ba8aeb0562 0x7cc22188691545)) (q (w 0x25e41d7854d09fa 0xc3c0ff82b1011a 0x2bac134815f01ba 0x35c09f81bb1666) (w 0x3741878ee702ea 0x57c0ba8aeb04d2 0x6ec59980d7027e 0x6ec2a58174811b))) (q (q (w 0x3c5fa81e681bb 0x41c13b82190896 0x13fc32b84350462 0x4fc0ac817501ba) (w 0x8c0dd8b3301ae 0xac404682950526 0x6140de8aa48047 0x6ec0468a5d0046)) (q (w 0x1ee2011c2b102ea 0xc62046c59101ca 0x3ebc28a40d785be 0x3763e587cd0f8e) (w 0x1e52083c66f08bd 0x4aa09fc6db0132 0x3af43e041759f46 0x6ee3988867106e)))) (q (q (q (w 0x22320dec1d90c5d 0x6e455441f39d46 0x47601a811c83fb 0x8e208dc11b0c81) (w 0x3c02e42198442 0xf14647422f8012 0x4f414f83928463 0x1ec409f86db0f96)) (q (w 0xb9c12b42338f2a 0x9a635b86988497 0x1cb213bcb8d1089 0x1c5438b83c316ce) (w 0x1c743918731089a 0x1e9418b86ea84f7 0xab623c8814853f 0x1f02158c24b0f99))) (q (q (w 0xb4e4ac86f505e6 0x476017811d025d 0x4182156c2ad1009 0xa446108d932086) (w 0x89455d42f58186 0xc16210821c8603 0x12d2183c2e71515 0x17645f983790efa)) (q (w 0x1512184c4f3169e 0x1024468430f83f6 0x1240118088864b 0xd6e03d89bc8093) (w 0x275a1bbc52d1965 0xb3a1c9c35f113a 0x9521d4c5cb1396 0x1ab40b1425580f6))))))))) (q (q (q (q (q (q (q (q (w 0x2f8425d8c790813 0x1cbc2db8419096a 0x1ca438d87270b16 0x15ca206c0230996) (w 0x18cc74044198b32 0xc6415e82370c7e 0x15242a28d45081a 0x37dc26582070e56)) (q (w 0x1c5417387270e36 0x1cbc2d687310b72 0x32ac011871716e6 0x106e5518fd2881b) (w 0x27fa20ec5430c2a 0x100c859840f0d7e 0x2a8c22185350472 0x10746aa8af7198e))) (q (q (w 0x16e42d68207081a 0x1c9c6fb8b730e5e 0x103665584cb0e36 0x113c46385d50969) (w 0x10761a5834d01da 0x351410880e11135 0x18fc44488c1057a 0x8441164421937e)) (q (w 0x108438a8d411106 0x1cc4279871b0622 0x252458444218b9e 0x1c7c21087171b32) (w 0x14f43278aa30772 0x13cc569843d0b9e 0x1c9c20e840d14ba 0x226a206c72b0e36)))) (q (q (q (w 0x13242af85a31d06 0x14f425a8aa31156 0x13cc569843d0b9e 0x10867e9841d881a) (w 0x10d62a285d50c29 0x10d427e899f0841 0x1c9c206841d0836 0x16742b9440d8e36)) (q (w 0x106e5d5824d208a 0x1c5c4e18f170579 0x594265841a883b 0xc4420e441b87d2) (w 0x108678b872a883b 0x42cc4f582f51095 0x132c38883070b02 0xd941af873106ae))) (q (q (w 0xee41dd85ad0716 0x1c6c3938421057a 0x11cc395841b083a 0xd5c16983a7098e) (w 0x177c1af890117be 0x16e438a80230e2e 0x21f438d872701b2 0x1a2c32980391386)) (q (w 0xe844fb40d99756 0x1c6c39383b90776 0x1c54169841c85eb 0x8c2dc841b0e2e) (w 0x143c394441d8e56 0x107438985930886 0x19c5ef89010b6a 0x1086393871b142e))))) (q (q (q (q (w 0x1c4a17ac60d05e9 0x1314394859301b2 0xd2c1a684411522 0x36617a85b50842) (w 0x15d40118db90e2d 0x16a42d08713053a 0x311c37687290b26 0x124439884411d7e)) (q (w 0x123c50b848d0916 0x1c6c39380d900ce 0xf4c32640d988e6 0xdfc48c845d0982) (w 0x1b0c65784910e42 0x1b0435d864911de 0x1cc414e8575161e 0x13e449f85a90b42))) (q (q (w 0x11cc2a787250e32 0xbd60118e790b22 0x148454085b90e29 0x1c8439886ed06fe) (w 0x1c9c50b890117be 0x113c17a44218e36 0x1bb217ace790842 0x2f7c39087310bea)) (q (w 0x1c741bc8a171202 0x3f4c44d802305ea 0x1c6c39380d90e3e 0x2da466340d98e5a) (w 0x1824279843d064a 0xbd638d872701b2 0x108627983251695 0x27a438a85bd0e55)))) (q (q (q (w 0x18cc477891315fa 0x1cb418c863f0c82 0x11cc17a872f0842 0x1c5c1798a170e42) (w 0x1cc45ef86ed0046 0xbd6393871b1202 0x168403388f70ebd 0x1c9c6ad889b064a)) (q (w 0x1c6c50b80d90e36 0xbd46ac82f50e4e 0x110615a8efc85eb 0x16d417ac2f51661) (w 0x36617a80d9081a 0x1ba217ac0ef15b1 0x5c2d686770b1a 0x12d4480800d0026))) (q (q (w 0x1ba2206c4f909aa 0x63427c83571612 0x16b425a849b092e 0x13062c587f088bf) (w 0x16b47c744c58ffa 0x131448083751622 0x16b424b818d08be 0x168222fc4b5091e)) (q (w 0x117e25a845f0ba2 0x1ec40758ead0de9 0x163402444979d22 0x1bf417287c6898b) (w 0x13860e7880e89a3 0x1e52287c5910091 0x302c3ca45159f06 0x16062188f648a9b)))))) (q (q (q (q (q (w 0x22641dd80392121 0x16dc03345a19722 0x17460048d068b57 0x34aa2ecc54f1699) (w 0xa143cb45e58572 0x188c0118ff10412 0x17fc30187cd11ea 0x1c0c3918aff07fe)) (q (w 0x2c84435460d908a 0x2bfc43783cf0cf2 0x18de3068cf91126 0x1fdc1fd83cb15c1) (w 0xf3c5e985c9038e 0xbb42438985059e 0x17fc48988f501d2 0x33e4449897b15fe))) (q (q (w 0x1f6a0e3c60d0c6e 0x3eea14fc731053e 0x7fc74d43cb89ee 0x26d45f741ff84de) (w 0x282a137c059043a 0x228c54443fb97be 0x28a468c805e8c1b 0x400a31bc00f0182)) (q (w 0x40ec1248637034e 0x231400f85b90992 0x17ec22187cc8c6f 0x1f2c1bf8519078a) (w 0x1f6c2df85198faa 0x248c06081470b66 0x1f6a31bc8c50c6e 0x248c06085190b66)))) (q (q (q (w 0x231431b8b5f0b7e 0x14662de80c1028e 0x42a231bcb850fb1 0x1234245848f0b76) (w 0x23b42dd885a8917 0x1fc4239848b10ba 0x1c14247886105e6 0xad4772448b8922)) (q (w 0xd941c88bea891b 0x17bc165464da122 0x6ac78384ec8cdf 0x1f4c33bc98306d2) (w 0x1f2449880230b22 0x1192352c0230e7a 0x2f428e46b381ee 0x16e45668f8e8d7f))) (q (q (w 0x1c7e00e89988deb 0xa6414d81c31c79 0x38c005472589aa 0x69400386f519da) (w 0x239423340e380ae 0x264a393c97f05a6 0xb4c3938467079e 0x10445d683b68e5f)) (q (w 0x273c1868f7f0e5e 0x348454e8167046e 0x8940488e010526 0x8c07181c1037e) (w 0x33b400486a5001a 0x86c00386f51372 0x4192071c057034a 0x9b434e80231ea2))))) (q (q (q (q (w 0x273c7bf829304d6 0x15c0d289b91a42 0x3407182ab1c02 0x9ae37a80070012) (w 0x10dc5578fcb0d8d 0x1c9c2338fef16c2 0x124352826b05a6 0x24c004800d1c02)) (q (w 0x273c14982370532 0x26e407182ab1a42 0x15c00381a50dea 0x1bd402b89b90b5e) (w 0x6942468007034a 0x9ae1d08a9481c7 0x122233c5ed0f65 0x3c64430448d811a))) (q (q (w 0x16dc51f45ed8f72 0x41ea1b4c73306d2 0x1c78d8b250ae2 0x2c222b8c7330356) (w 0x15c437a80490cee 0x11040b1436986d2 0x16b40464571881e 0x21ea046c04906d2)) (q (w 0x36da33bc8c910e2 0xda47c747278012 0x110c345408d811a 0x273483986be8e5f) (w 0x1cbc0048007011a 0x1dc62db8b08811b 0x1bd404687738092 0x1bd43b9408d8e5e)))) (q (q (q (w 0x1ee479b88608e5f 0x16b42da85910c0e 0x9c69084d9053a 0x1a941b480550776) (w 0x1bd402480070012 0x136604680e3057a 0xa9c59b85ad0919 0x1bd400483690566)) (q (w 0x1364397808d01c6 0x68414c42a78e3e 0x38c1b4871f054e 0x12cc20e41a1811a) (w 0x4a411b897f143a 0x167c7bf808f052e 0x15142d685b9040e 0xe8c1d2876b0996))) (q (q (w 0x59c1bd838714ee 0xf443888055003e 0x2a5459f8449088e 0xd9c5048c3d1316) (w 0x2b8c0d0868b0186 0xda4011800d0012 0xda4448801f811a 0xa5456290128253)) (q (w 0x10761b38876854f 0x11cc0f985ad02e9 0x191c437867d0962 0xaac18d808f0c7e) (w 0x10c461e8009053a 0x8c345844902ce 0xf9420e8f7f011a 0x23e2dc80c31412))))))) (q (q (q (q (q (q (w 0x224c04782a70531 0x30c5048447083a 0x29342dc80490d16 0x4a400f83690b22) (w 0x15c4c580e2811f 0x107423340e3811a 0x243b588290b72 0x38c15e808d011e)) (q (w 0x29dc0618a090d16 0x282459f8a4d07ca 0x3434580c306ce 0x23c1b4883d1076) (w 0x23c41e8cb1011a 0x22ea047c369011a 0x8c04687cd003e 0xf54395401f811e))) (q (q (w 0x23e0039078811b 0x38e00380512175 0x12e2094cff30859 0xa20bac4bb1382) (w 0xa9e2c781f38b6e 0x163c1b4c5b50051 0x119e2dc802887ab 0x3e452c44b38b1e)) (q (w 0x13662d6802881f3 0x2bc0f5472f8b1e 0x1e0e55189d08efb 0x11641d780670a7e) (w 0xa413e85950112 0x157470f47af8b1e 0x334a2aec4bf039e 0x1efe34c86490636)))) (q (q (q (w 0xa743df8f090a0d 0xa4113855f1df6 0x165404484430b1e 0x141e25f837f04fa) (w 0x141e283855d0579 0x5a407e80fb02e5 0x28dc113814d0296 0x1394857896d004e)) (q (w 0x13cc32c850709ce 0x2242248443075e 0x219a283c27d0b2a 0x1d9441f455d8b6a) (w 0x25241148e8a8ecb 0x141c2ae876509ee 0x16d422184310b5a 0x2242c7802909e6))) (q (q (w 0x3d32283c27d0b2a 0x1f2c4df86470cfa 0x25241148fda8abb 0x16b441b855d09ee) (w 0xebc28385b71052 0xa427984430862 0x9f42ca80890b1e 0x13dc4a485388a0f)) (q (w 0x16b440a906709e6 0x10c440385b7100a 0x314c59f45398886 0x29722aec659175e) (w 0x141c52e45398a72 0x2242c9855d0a72 0x163c014827d0b2a 0x159433084128a0f))))) (q (q (q (q (w 0x13cc1648abf0796 0x229a29ccf77037e 0x14e427390af0442 0x13cc1648f77037e) (w 0x2242838a5d1da2 0x163c014827d0b2a 0x229c71d8c708a0f 0x8842af90ae8a73)) (q (w 0xb2476881bf0a72 0x8ca3b2cf77157e 0x16dc13d828112ae 0x163c014827d053e) (w 0xf2a119c2bd058e 0x110c26182331292 0x16b42c9855d0892 0x141c52e876509e6))) (q (q (w 0x1654044858f0052 0x3bd4273423384fa 0x9f452e84f30466 0xa0618d8cda8467) (w 0xa04323867d1ead 0x26a43e642818b6e 0x9ec1408829108a 0x15fc77d829d0b6e)) (q (w 0x89c85285390b5a 0x157411982250442 0x1d9421884430892 0x1654044859314ba) (w 0xb1c2c7802904fa 0x221c5d142338a0e 0xd941da85a12136 0x3ccc3e9427b80ce)))) (q (q (q (w 0x88411482bd0503 0x15ca114c2330b26 0x1d8a14fc5a5049e 0x15fc1ab8eb50452) (w 0x185427f829f0afa 0x21842da81210996 0x10a4215859b06be 0x1fc41538067075e)) (q (w 0xb1c11985931092 0x1654044858f0052 0x1d0439443cb84fa 0x3ad41238177009e) (w 0x16b42b988610452 0x10c40cb81210996 0x110c41e85e906e6 0x166427f8b3f04d6))) (q (q (w 0xa9c03387f1064a 0x164c424858f0052 0xf2c2ca8089088e 0xa42da827d0466) (w 0x2cfc5c842478b1e 0x35b40cc432584d6 0x14439482bd039a 0x16d438883b9009e)) (q (w 0xfa419286630726 0x65c033824707a2 0x16540448473054e 0x2124163858f0052) (w 0x9f411985930fe2 0x48445f87288333 0x16d40cb804f00a2 0xa41c585b70772)))))) (q (q (q (q (q (w 0x164c119827d0b1e 0x15f414f842a848f 0x132c463832587be 0x2cfc2cd85b50797) (w 0xa42ca8089048e 0x1fc442482c70b1e 0xebc13e82330b26 0x2cfc2cd83ca848f)) (q (w 0x1fc442485b5075e 0xaf411582808797 0xf4431b87288457 0xd9c4c58a0900aa) (w 0x165404485930e3e 0xfa45f8428184fa 0x13fc6a885a28987 0x8aa261c4c31d6a))) (q (q (w 0x166475a854b095a 0x16b443084c30afe 0x198c2da84cb0242 0xa42db81970502) (w 0x9f42ca80890b1e 0x8ae2c982470466 0x21843f882290471 0x16d409083510b5a)) (q (w 0x22416385930796 0x9f42c780290b2a 0x13fc29742298466 0x8ac2bf8eb50797) (w 0xa0433182290986 0x16d426585b7032e 0x16540448593048e 0x9f4119858f0052)))) (q (q (q (w 0x20f42c982331e86 0x22455182330b26 0x66613e81990b2a 0xd3421f83df0c35) (w 0xa9c0338aa28453 0x163c01485950112 0x6646488df104fa 0x8ae13e8593101a)) (q (w 0x37ca123c09910f5 0x164c2ca80890886 0xa0613e81991922 0x16d414085590d79) (w 0x163c01485950112 0x8ac153827d0332 0x198c027894c8503 0x11e441e44c39762))) (q (q (w 0x2c3c35b86c08a0f 0x664648883d08f2 0x218413e82a7032e 0x1ca414085750e5e) (w 0x17c4535452f8b26 0x2f842398705161e 0x130c394852f096a 0x2a4c049835f06ae)) (q (w 0x1584090842b0852 0x32442ca80890b6a 0x8ac3f888490332 0x15d42c9872f10c2) (w 0xa413e82810afa 0x16d4090422b8b1e 0x12c433d8913161e 0x10c4221883d08f2))))) (q (q (q (q (w 0x218414085750456 0x324415381970e5e 0x9f42ca80890b26 0x8ae0cc858f0052) (w 0x1392140c0b914dd 0xfa414044198832 0x24f402a804f02f2 0x130e0cc89d08503)) (q (w 0xa411582810886 0x9f42ca80890b1e 0x157602c893c8a5f 0x224221822b0986) (w 0x1cf2261c27d0b2a 0x17a647d80191e32 0x14bc26188e913a1 0x224221822b0332))) (q (q (w 0x2112261c27d0b2a 0x24f44e8452f8b5a 0x18de3d7874c8be3 0x104c0eb84e30439) (w 0x19842bf890b0322 0x35a42158429053e 0x242a14fc04d1da2 0x192446487d71e2a)) (q (w 0x11742d28675053a 0xdfc14f83d10ac2 0x11e4026893d1022 0x6641e788330cfe) (w 0xb1c2db8bb1165e 0x2246b4858f0052 0x3b44115827d0b2a 0x9c409746478986)))) (q (q (q (w 0x238c49e8f9a8d6f 0x2cbc0cc864710d6 0x130c11582031762 0xa413e85950112) (w 0x24f458546478b1e 0x191c4318019009a 0x6645978bb10b6a 0x1654044858f0052)) (q (w 0x191e261822b04fa 0x19c2f8caa30be1 0x16dc0cc804d127a 0x1654044858f0052) (w 0x1d12388c22b04fa 0x1c4484886378c6e 0x130c3748b2f1762 0x163c014822b0b6e))) (q (q (w 0x1c4613e85950112 0xc6c07784810235 0x1f5c4fa87091166 0x2b245bb804d02a6) (w 0x2104419867f0976 0x169414e871110d6 0x2ec42da83d10ac2 0xd5c2db8199165e)) (q (w 0x2c4c76882c7064a 0x22426186e90456 0x163c014827d0b2a 0x18dc33f411b8c8e) (w 0x2ec408d8acf053e 0x16dc0cc84c3165e 0x163c01482c70456 0x46e13e85950112)))))))) (q (q (q (q (q (w 0x15ac2af84df0851 0x130c11585ad0236 0x1654044858f0052 0x3fe441e411b84fa) (w 0x9416d8b38853f 0x69c2918ce10042 0x5e402989b8864b 0x158621b88f089bf)) (q (w 0x38b22b5c1571bf5 0x54404543218642 0x18de05f814b029a 0x1d62323c1511a09) (w 0x5c60b681711c3e 0x18bc49981d51ce5 0x8c6aa84f30642 0x32fa190c54b1ba6))) (q (q (w 0xcac5178b030386 0x152c19086e99ba6 0x1c4666b8e768643 0x188c16886350415) (w 0x4ec2ff860311ea 0xb4602a86368417 0x1bfc136812304a5 0x3ddc55285a5035e)) (q (w 0x1bfe07e86108c6b 0x31c2190c2270641 0x3fc23acc4f31cce 0xdcc25d4763949e) (w 0x1d9615a829486e7 0x30ba3d7c2671221 0x69c5af47bf815a 0x26fc3368a708ff3)))) (q (q (q (w 0x1036221840c8cdb 0x14660118cdf0a31 0x59a353c0350d4d 0xdbc093811d01a6) (w 0x1f14154869d04e2 0x39ac48881a70fa2 0x49e017802319a2 0x1bdc093843b1999)) (q (w 0x23d449b891315fa 0x1f2c07b81390bfe 0xa42d785bb0fb6 0x1c5c02887c70b6a) (w 0x16f43d38cd10e7a 0x85c7358ce50126 0x24444aa86a7034e 0x206c3e441278046))) (q (q (w 0x8c09380bb0877 0x325421d41279222 0x49c0f087c5034e 0x338c49841278046) (w 0x244409380251a2e 0x24c2093c1a70046 0x70c6e5443b8046 0x8c79282171a7e)) (q (w 0x38450246a7834e 0x99c59b8dd91842 0x1f443e280630486 0x16f42da8127034e) (w 0x29bc66747fd8046 0x94c3eb824f0106 0x1ff40c582211b2a 0x8c09381a712aa))))) (q (q (q (q (w 0x62e2de85b50122 0xe0412184f1166d 0x1f44048818b03c2 0x49c2de81a70046) (w 0xacc03140918b6a 0x3c9410b826703b2 0x49c2da843b0122 0x8c3b681a70fa2)) (q (w 0x24c42cf842a8123 0x79c0c08c210106 0x83c01b8c5b1e4a 0x24426488d30f8a) (w 0x322a093c0230eda 0x1f1c67088c50896 0x24c20c0c1a70046 0x23540c0818b988a))) (q (q (w 0x24426484db04fa 0x1c011876d034e 0x9b41338b37001e 0x26e41c0800f0076) (w 0x1f4484b81270436 0x1db404884c9034e 0x24c2093c2d70046 0xaac1c08d93192a)) (q (w 0x2ad40d387d10f8a 0x24426481271cd6 0x24c2093c0230eda 0x333a0c0c0230176) (w 0x23540c0873d00a2 0x132433584db04fa 0x1db409389550122 0x62c3e341818046)))) (w 0x99c18087d7078e 0x85c0c08c2f1222 0x69c3e884c9024e 0x49e01180910eda)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084261361771176714298),(1,3874275668825586712615),(2,15238852613418722279455),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(15,13893034119),(17,1581239),(20,1982578),(35,8892321548159524642955),(36,14362820694),(37,869294244556415123),(48,102816619585687),(49,1026919683100868776),(51,1094496220117393614),(57,76471679349087146746249367),(58,544757697290793403921059741836),(60,932341340871843987),(66,911158025053400114022767231010),(67,85837127803408787347546131),(68,14362787926),(69,981886983818403975),(70,70729023347879346392391710),(71,8634008573885799587975),(72,1058472918306521134),(75,8486470661088258408595),(78,963870386419859479),(79,117570471175457090184601610),(80,132503030833198),(89,130869909619371662761017375),(103,9335137987568378314830),(105,599232802892935526924194168989),(107,21476384833),(108,1013431425616298014),(110,579423646275164651110762283039),(111,968375087236817043),(112,1085494516071702694),(113,8486434621845811880075),(114,76170813119897921515085883),(118,16175169737),(120,927837190884548746),(121,1026944424797028512),(122,12765628834200420605963),(124,2535566147433517388750229428477978),(131,414381199000330266),(132,8117553796212875042955),(139,557139818393957665187208216715),(140,1139543211372970062),(141,96217938223159),(142,36558191914900458220800452084559372427),(143,9335137988668359827632),(144,128658296979562),(145,102816686727334),(146,7018308004812538888719964559761467),(147,1089998115698114606),(148,69521204589650608743833750),(150,1089990970752565394),(154,1026944423119028381),(159,8043600154838469697559),(160,130304208887976),(162,1080966727188471920),(178,8966158069548157690003),(183,104881067035475740862144538),(184,1630431714076123171),(185,873790146729820294),(186,9335079445721561710752),(187,873796743799586950),(188,124804368777350),(190,5111746643766496111482519551737903),(191,1950159254032228399),(193,104881066652667023689203735),(200,8412526041763293757582),(202,1080990368836018329),(203,126458468417626),(204,16173719607),(205,10847144912192706764806),(208,117661637206151),(212,1040455773166362759),(214,833264349032538255),(215,1035923583082487942),(216,1035927981128999046),(219,1085463729074856075),(221,76170960693835118029013039),(222,71032878224385271357874344),(227,76171182081770207010316335),(228,1040449725315408011),(230,12765561280206010277919),(232,101709187899414),(233,10994736881380184383498),(239,1058448728514674830),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,8670902060383414247575),(245,869282149592932502),(247,8560316194625022345400),(249,1794162),(254,100617193595030),(255,8744765601171123798112),(256,11807051246234491912304),(259,1094498968896200885),(261,55313890536329616965230618),(266,13893132430),(268,1085484071449387181),(276,1094501167718375630),(277,15435522103),(279,113260302065807),(280,126457663111265),(281,132506653777975),(284,1085484071449395373),(285,1135039055814991951),(286,37783174879836731571675161),(287,7084261361771176714304),(291,10551947470167238500377),(293,37781330205429360616488985),(295,102266997989527),(296,56826413423925238221193362),(297,1089973376486105234),(298,1089973376620322967),(299,2398346975798534291481),(301,12765664863547799822362),(302,8929061902373466005673),(305,1012672734756945604285812719641),(308,1634856696474230806),(309,121509928083591),(311,8486434619096563007647),(314,292766413452714010),(315,76170591209447962200760346),(317,73450766964293001883082946),(319,972895731307700371),(320,8966158076145764524191),(321,123314123386405014953541657),(323,9298249016766092738771),(335,8486511163792654278743),(338,8523382168583599734931),(339,1794103),(342,9298140911124588765262),(343,1040455771018895529),(344,4543735157975533664551676160458777),(347,1089990971020664967),(350,1425454),(356,1094507216106094773),(360,65894390201300223350005895),(361,1135009371148263485),(365,6899870504772298784910),(368,132504104542368),(372,1531991),(373,15101255875),(378,27808651491859996736970781),(381,8486479672687170011270),(384,8892357563211104788655),(386,62569069307998211073687698),(387,563009333223759931),(388,72846451641952924614648002),(389,76473561164692741804105885),(391,132506721853613),(393,118761685377159),(395,35737819144217),(399,4206308057702352912402),(400,132504104689839),(401,3394610782212584628246),(402,599232802819099002784970039455),(417,1085496718316142765),(420,138553901629564),(425,27808651527886044909617183),(426,8966198610192349454549),(429,972878686595522707),(430,1094484123408851079),(432,76170960693801026524143647),(436,1925234),(438,963883583378350214),(439,963857191877664907),(440,8486466158039662133442),(441,8412728729037641613454),(443,132506923409577),(444,127008694198473),(448,1026919682966642856),(449,7018003432872599576237763171926026),(450,118759538204838),(457,118211393167499),(458,1053962173263995018),(468,37782916774041237999403034),(470,10552519497145680912406),(485,16175005865),(490,1925175),(492,69823768081461586374811817),(493,34458075595187426402336786),(501,599232500292505204447992463560),(502,981902380739747986),(503,1089988771796639890),(504,1089990970819895442),(505,1089990970954113170),(506,12765709902292852555850),(508,8458074324795364698291946002014234),(509,8412728717491897098397),(511,35738087579677),(516,64986847178267221757771932),(518,1139538814333362391),(520,465519862336850895076083253388),(521,8560262133286075433112),(523,76170960549704534508036118),(524,73450766955283603068076210),(525,8966171580347039801491),(526,118211392823431),(528,623994928704289444015313060034),(538,132506856521949),(542,16175128749),(544,134155519582361),(550,9298167939323516395550),(552,123708548309145),(554,127007083389081),(557,8966090515553747280019),(559,139103322177709),(561,1035948325181448397),(563,1532018),(566,1139543212379799765),(573,6936818045461833425043),(578,14942425704640249831490),(581,8486515705333284651073),(582,9298194960925039476894),(585,8412710713539151020189),(587,8043618172539943247899),(588,15237492540627860709402),(590,132505648160937),(592,9335079443521531822237),(593,4612095886679368613917),(595,1135030266232520860),(596,131957033328807),(598,16174669993),(601,1531959),(608,15436636275),(609,119307682406455),(610,14362820723),(611,1062978720112394410),(612,16242262243),(613,15705358563),(616,7600923335263932358715),(620,2072690),(623,579424551788798115483334361226),(624,8634004010904221769771),(628,70126220951342823417389230),(634,1135039612953878729),(635,132506654875817),(640,37783175050993310567456799),(643,8486511148949247336539),(647,14362820711),(650,8043618185727237677083),(652,7932942225441410826304),(654,932332544376094855),(657,1040455772025577647),(659,1044953324406112407),(660,1008926170882457679),(661,8080516178032161185927),(663,133605696176224),(668,8892371100398333034664),(669,1135039063399415980),(670,1135037413930541228),(678,10552519494939812552733),(683,626470506071717885851318370496),(684,1053962174002225353),(686,1040449725315539103),(688,29319845736439720394178585),(689,16242040887),(693,1013410532143874201),(696,557139818689132599111352303772),(700,4317051569788667977746),(704,1585386374235431003),(706,824242854582894622),(708,842260551895662620),(715,1751962934055714870),(717,139104395919438),(720,8523368657784718016706),(725,133605495595214),(737,1292583126337929242),(742,100617461899411),(743,1139543208419901470),(744,8966153565948462940307),(745,8486470650642897944723),(747,8634058098081557733406),(748,1135039611745673331),(749,1597518),(751,932353986195079307),(752,120410415939723),(753,14942159955973048975366),(754,106115422920864),(755,596758131740044746872449204366),(756,623992509044486440081238220847),(757,176479200444520),(758,76170812975723905808867375),(759,3547451),(760,1080990918927638670),(761,3449113),(762,7084261361771176714269),(763,126458401448087),(764,3514653),(765,65289927034732198289334346),(766,8486488680436113793171),(768,37782879876059936313393181),(770,963869287847886934),(771,128658297241706),(772,1094507216105824437),(773,579424854020289055635369484460),(774,113810125013131),(775,76473192207292168823758991),(776,788217906391629963),(777,1053956124741828779),(778,1135039612953886941),(780,11031603344631304355874),(781,8486475169637500305608),(783,481918149437284378),(785,3481903),(787,3547439),(788,282280554095039643588122443794),(789,1035945575932575944),(790,1035945575932559499),(791,8486322025807343861928),(792,986402129592811659),(793,3383611),(794,4908939876472566983792355158851718),(795,65894390138245978464043143),(797,940931151892014619635155959867),(798,80273610948675),(803,968380033428332691),(804,3547457),(805,68915745429563624255717533),(806,581901641900173301612312649862),(807,1135039612953886923),(808,70730646976670289486274764),(809,711649014735487006),(810,1837523629186318402),(811,1085495614979235974),(812,16175128771),(813,9298212941231439978587),(814,1053962173465329862),(816,972895731106177177),(817,1035908187906162790),(818,3383639),(819,3449175),(821,8523413676186657964167),(822,37782510941175713746083866),(823,1950091627960090666),(825,3514715),(827,37782289463144991978414102),(830,3514721),(831,1080944184179867760),(833,133606837706953),(834,571983612963129057768741756954),(835,222109000056931),(836,8892199938323725557814),(837,972895730905047175),(839,2974017),(840,8560329705974532849870),(842,32342381650910976496189482),(845,594279531172465898895574876214),(846,103916131229862),(847,7896138818633998917771),(850,7896138809285666750528),(851,4929202483569467735550586523082816),(853,4317051569790144495668),(854,118209782366361),(855,1013423729370775712),(856,29058670652),(857,12765556771658043711519),(858,11585118278274758623261),(859,66497856887841766803456140),(860,1135040162575392984),(862,1099010265910542536),(863,932345738851205255),(865,3383659),(869,684627416971264024),(876,1026944423119020189),(884,72846377683817300659396768),(887,1418702609883955260),(888,131955220676705),(890,963884132261617799),(893,8597218685024632193230),(895,788217906391654539),(901,8560329705974331457736),(903,1089990971021189321),(904,72846377850447738093035693),(911,13892771975),(914,8597025012095827361942),(915,8929061901823173116039),(919,2072631),(921,1040455772629557383),(923,819735405792378934),(925,837749804301860922),(926,864771402066083904),(927,1878069771875614780),(928,4612122917624927969311),(930,927821796849270862),(932,1747451636638908482),(934,981864992377716826),(936,1008886590141939808),(937,8486326528306452881555),(939,1441187618846343197),(940,1085494518957334699),(941,1135039612953886924),(943,1085494518957662415),(944,8892371099301103386824),(945,562982392370028573),(946,100617260572822),(947,1135006073687965820),(948,544759813907237043329574289551),(949,1089990971155439762),(952,1794135),(953,14698594490),(954,309519165923766794971609792538),(955,1040450275608486035),(956,69823399006950930005614726),(957,127008089907353),(958,968380033428308121),(959,1139536065151385760),(960,127008761307337),(961,131956161044686),(962,1139543212379799721),(963,175926223003677),(969,131954281717937),(977,355825057190371350),(983,8523229028602338467990),(991,8523224525002308313241),(1004,409872651033993247),(1014,123617277192009961460531234),(1020,8523238035801190350995),(1021,68010046828697926813081626),(1029,4746653365566915461932288912212102),(1033,76171255940843682332836040),(1037,1925207),(1042,76171255940843682668413128),(1061,8855491084563197567006),(1064,8855405529915917942896),(1065,128657223237738),(1066,16980418674),(1068,720663361889706131),(1071,139103322202327),(1074,16980426934),(1076,569521335145023207765188395208),(1078,15570804917),(1079,3383583),(1081,1026944423119298717),(1082,13892935819),(1084,4612194984015260295197),(1085,1288079525166702614),(1087,29058670648),(1088,35737886253078),(1090,8264979067335235330075),(1092,3383599),(1093,8486484160886587252763),(1095,9335133491663721636008),(1097,131951999328286),(1098,292766964282376230),(1099,129361814882671981649944602),(1100,127008023109834),(1101,117659959279646),(1103,1085495066498539680),(1104,68916594069877852527411339),(1105,13892804747),(1106,3547423),(1107,1026919682631073959),(1108,508966138500472874),(1109,8892371099301304778958),(1110,8855419025868775497821),(1111,1053939631262097546),(1112,2482463),(1113,8855301932278463569979),(1114,968375087236645023),(1115,131956429242426),(1116,55617339620467223978008607),(1118,157236270161951),(1119,783685165141942303),(1120,166033436925999),(1121,8043712770668483002454),(1122,968374535870169230),(1125,157233854013465),(1126,32341164021669329054703642),(1127,557137702331033461370897154182),(1129,1044962122311065775),(1131,127557778735257),(1132,35738154688534),(1133,34458075608699324796076050),(1134,932341340871843994),(1135,963850593868234838),(1136,6715330993791345016878),(1138,436899747295928380),(1140,8523413693780991590574),(1141,4612208489316584267836),(1142,4612194984015327404092),(1143,3383643),(1144,3579082731499056414794),(1145,2842939),(1146,3416379),(1149,1134987379708313724),(1150,8855491120847081283680),(1151,72539681625894415052931112),(1152,9335079445721964413122),(1153,1094495120471548102),(1154,35737886384166),(1155,67705712620638843091812430),(1156,8264857495984155508782),(1158,869290946961080477),(1159,1139516820342284448),(1160,1040432131183337622),(1161,3416445),(1162,3514655),(1163,134154848501913),(1164,109412398870107956041179215),(1166,270248416054075421),(1168,986407080079843475),(1170,7932924192900087103622),(1171,842260551895662682),(1172,788217356300238987),(1173,842269348257251467),(1174,14430003350),(1175,932341340804694166),(1178,35738154819622),(1179,3416411),(1180,9335079445721628868802),(1181,9335137992516784636088),(1182,127008023109774),(1184,977349845126225949),(1185,3579078226249758760989),(1186,139104395829424),(1188,133606233612469),(1189,8043465012764586795031),(1190,113813211955339),(1191,1035945575462789254),(1193,1044962120432017583),(1194,1040432130981970062),(1197,869290946961080462),(1198,7637794315864481456267),(1199,15503745190),(1202,842269899086880907),(1203,121509928083654),(1204,25841073643542),(1205,9334975834338937225364),(1207,8412584595705812050080),(1211,8486340030308973068315),(1212,1876152),(1214,3481969),(1215,1135030266030686301),(1216,1085494518286459078),(1217,127007485780103),(1219,129204093018158),(1220,132503567728809),(1221,118211392684167),(1222,864792845160399020),(1223,1695939),(1224,4612208495362153349176),(1225,8855446079355061403737),(1226,63145348290970494991996903881989120026),(1227,1135037413930401964),(1228,113809588076679),(1229,226503757889592),(1230,292766965087748122),(1231,69521647356566916585554114),(1233,104580053358461655569883162),(1234,1360145915297783846),(1236,562999985562935327),(1238,35738154819626),(1239,562985691509022762),(1240,8523368657783174389913),(1243,8855419042361449373723),(1244,8633913992245169733770),(1245,67706930164301651246252182),(1247,175930249584699),(1249,932341339932188702),(1251,76171218835662161023672476),(1252,6863008486290155315225),(1256,16107962574),(1257,35737886253082),(1259,118211393175753),(1260,3481963),(1262,96218677321870),(1263,3416427),(1264,85222285762590),(1266,1013416029702013078),(1267,4612208486017445355549),(1268,14020088508102268911676),(1270,1013428127551529110),(1271,15101239507),(1272,8412728725739107090582),(1273,131954280882240),(1274,1040449725315760270),(1277,7084252354570109820987),(1278,118211594215559),(1280,113813010899103),(1281,1013430327178846411),(1283,71032804631086303169601739),(1286,1026944424662892738),(1287,968361341193633816),(1288,7084387452663326171179),(1289,134155922235561),(1290,4612095881731566403615),(1291,8412728729038447247554),(1293,10551947467966604615705),(1295,1058442130840871051),(1296,113812742332555),(1297,25841342079002),(1298,932356186829086879),(1300,8486326530506415587462),(1302,15101255840),(1303,106115020226720),(1306,824246153117777944),(1307,119310837670039),(1309,1094495120471548054),(1310,8597223194671707512982),(1312,9298140883638609731611),(1313,118211594494102),(1314,8634085150470546735193),(1315,8892380096052782817439),(1316,1288077324264357913),(1318,1982567),(1320,8892371043767577747516),(1321,1292566082363932698),(1322,26296350451642499535708185),(1323,123709488251030),(1325,13356005721448725102666),(1326,16175128752),(1327,127558047432916),(1328,3394610777814538117142),(1332,4612122917624928018491),(1334,104576695564619044209549341),(1335,1040449725517127830),(1338,3579082731499056414746),(1339,129206509478086),(1340,133605159788725),(1341,132506655146182),(1342,1085494518957400233),(1344,4612172457219889520669),(1345,1035925232752582790),(1347,113813010768011),(1348,932332544376094859),(1350,101714959540255),(1354,13893189767),(1355,134154915602585),(1356,1094507216106094805),(1360,73753330469601033963888840),(1361,15101296855),(1363,126458199769116),(1366,37222278570141407825091914341341610124),(1367,7896044216647773003834),(1368,116010826260627),(1369,824242854582894678),(1371,127008761110697),(1374,107214665932886),(1375,134156593717464),(1376,9335137988668561154249),(1377,94904624852840169098043423),(1378,1080992019110232231),(1381,3394610782210705539094),(1383,1040450275608510671),(1384,4612203982417885093917),(1385,16175169767),(1387,1022417731398590602),(1389,1035947225669820618),(1390,9298240005718076661856),(1391,119861331779735),(1393,1974501),(1396,7158178969948368552070),(1397,16980517057),(1399,824246153117778035),(1400,1094475876803010707),(1402,9298244509318174769373),(1403,4888640139939716502281388394299568),(1405,824246703410593939),(1406,940939013525403965817992208413),(1407,157234122448925),(1413,1053955570086527073),(1414,118211594018951),(1415,14020088509751939129436),(1416,8929206035155875692742),(1417,127008761372873),(1419,4612208489316651565116),(1420,19194372127),(1421,127008761258150),(1423,3579078226248617910301),(1424,1585335794821431325),(1427,111230473644551597720403998),(1429,8929264583050610270409),(1430,117660630016064),(1431,1040450275608092807),(1434,8560329705972183711912),(1435,8929061901822569136274),(1436,8929264565456209174663),(1437,21476352065),(1439,1026940026482163906),(1440,1026944423790395552),(1441,1040450275608289415),(1445,76171255945347832521400536),(1446,1135040163179331785),(1450,7932942225441410891910),(1451,139103791669429),(1455,842273746773524627),(1458,8486470663288824971407),(1459,8892371043767577747515),(1463,864788446912536744),(1464,8892366595152055836879),(1465,126454441336862),(1466,15101263965),(1467,123709488210123),(1468,27649384504),(1473,127555631227030),(1476,1040451924875927757),(1477,1044962122311327951),(1478,562985691508891674),(1479,118761551495349),(1480,118761685901447),(1481,1139542662556877013),(1484,19194404895),(1485,83017490464799),(1486,202325776801900),(1488,123323420671525002857349186),(1491,129206509101195),(1493,1094493471136735379),(1495,1085494518219399373),(1496,1094493471136538771),(1497,12765561280206010277917),(1498,116009685147786),(1499,113261912268854),(1500,123159128227894),(1502,123157517049910),(1503,131953609941046),(1504,6715331001493094449206),(1505,1139516820811276342),(1506,113261912399926),(1507,123157516771382),(1509,131956429209654),(1510,1080977172481187894),(1511,6715330993792620085294),(1512,127008023109707),(1513,14020088505352482938909),(1514,113813010899083),(1515,3947895998738931843119),(1516,35738154688538),(1517,562985691508981786),(1519,8412728729037172129949),(1520,8412728726288393060509),(1521,1441187618846318617),(1522,819754099772031030),(1524,1085463729074946190),(1525,932356186829086859),(1526,981904030141407378),(1527,8486322025257252274310),(1529,72846451646456524242100418),(1531,1013397337870123150),(1532,113812742463647),(1533,227054453342278),(1534,6899902026121131114550),(1535,8117409665079062012051),(1538,7121262956105425625142),(1539,94905289007702009469853725),(1542,131956429013022),(1543,41875550224940676663520618621694238746),(1544,20268245039),(1546,1103514961828012178),(1547,69823436044572409724002442),(1548,132506990272685),(1550,292766965087682586),(1551,131955758317654),(1552,873796744135131270),(1553,8633913992245169840270),(1554,599232499111764944048062873743),(1555,8486470663288824971398),(1557,123159127662688),(1558,131956429406304),(1559,1040432681274695830),(1560,7158124910807975280774),(1561,113812541137055),(1562,968387731083485319),(1563,7600923336363443945494),(1564,8523413684433464967302),(1568,968376734960574611),(1570,1040455773166624934),(1572,69823804979453883109982342),(1573,599232499111764944048062873734),(1574,968382784086392978),(1579,1044962121573064870),(1582,1080987065670254726),(1584,123157785485370),(1586,963870386017198219),(1587,6752224487990373728342),(1588,130873009199294454394380330),(1589,7158165463547197513866),(1590,35737886384170),(1591,9298244509316563935374),(1592,132506655146150),(1594,15100805273),(1595,127007485845639),(1599,932333094467387531),(1601,1035947225669755014),(1602,720663362090942603),(1603,131955221282874),(1604,1080987069697228864),(1608,131956831862896),(1609,126458871070816),(1610,532372856547274895651708911754),(1612,15436791990),(1615,8855274911783164182555),(1616,123159665098848),(1617,12765628834750780792858),(1619,131956832125040),(1620,131956429291584),(1628,837768498281513018),(1629,788217906391621767),(1631,8412526042313250930856),(1632,1040450275608486038),(1633,113262180704314),(1634,113260301787166),(1635,810742502202261534),(1636,126456320933946),(1637,131955221053470),(1638,864790096045736000),(1639,113262583488576),(1644,72844938756707060769087634),(1646,123159128309824),(1647,7084391984856363483200),(1648,8523413693231168536710),(1651,995415378779332754),(1653,123159128260666),(1654,6862977020473640075402),(1655,16108003425),(1656,138552290541665),(1661,128656685744225),(1664,1080983771161567322),(1665,977399328853844022),(1668,131955221004312),(1669,968370137823658119),(1672,138553499172988),(1673,15033983055),(1674,7932924197847889428614),(1676,8523413693780991615123),(1678,1089994819513245842),(1679,4543804502870635784723267683778700),(1680,109413756493959),(1681,62266099893248066636038278),(1682,391839008923312153),(1683,119860592648282),(1686,113259899133976),(1687,1008886590141939825),(1688,13826023521),(1689,37782879876059936313434141),(1690,1135028616763613340),(1691,9298172442926029996188),(1696,1044962120163614886),(1698,8892141388779454971934),(1700,1053944579802652841),(1702,132506990731440),(1705,113260301656094),(1716,127008761045161),(1717,131951999180830),(1720,4746653366473757432138642799214726),(1726,134704335896755),(1730,6752183951195412414550),(1731,7158160953350030549130),(1735,1139516820946280621),(1737,96768768655499),(1741,129203220398110),(1743,128104850071694),(1744,532372856252041408883350126726),(1746,8597218683924583137414),(1747,4746653365566915461945481910894726),(1751,123709756276893),(1752,8412728725738905682080),(1753,716156463526002742),(1754,1008925627905581208),(1757,752189109372567687),(1761,8744810635517526139046),(1770,599232500292500697545736077446),(1773,106692315775975040330727453),(1774,824246703410618515),(1776,1094475325906346131),(1777,601696894284332867983982583872),(1783,126457662546022),(1785,126458870505574),(1787,596756620582909861617053794498),(1788,8043618171438351753274),(1792,58639691477383589835980938),(1793,58639654547857848767987850),(1797,67706967192906584519057504),(1804,16309338339),(1808,1135039612953886861),(1809,9298023757610624966720),(1812,1058442681200779430),(1813,8855306451275012636719),(1817,68917073748281861346967709),(1820,8486204904174586142811),(1821,124806650757288),(1829,71335294362919492103053487),(1830,1012654900665982928595003260938),(1832,7121285483450149871763),(1838,8265123242997524987979),(1841,11621863147636018077725),(1844,968375087236792467),(1845,1040432681274720431),(1848,117658348314654),(1850,571997215260455925765106925736),(1851,8597218666330316988586),(1853,86869069873182),(1854,1135040162575089844),(1855,1135040162508054697),(1856,11585037196439035723823),(1857,124806986391724),(1860,8486484144393913065499),(1862,1026919682631098536),(1863,927840490828922958),(1865,1035908187906162803),(1867,828762948898177171),(1868,126456051949622),(1869,1008905284121591904),(1871,32342160285471893740576790),(1872,1035908187906162743),(1874,126456320385082),(1876,623994625882480176606483972252),(1877,8633913996085943459883),(1880,7896044219949998620695),(1882,1035926881885814886),(1883,126458870521952),(1886,481935191867514911),(1888,139103322177693),(1889,10551803352778528759833),(1891,24160051239),(1896,1876184),(1898,100063209406518),(1901,1013416029702013070),(1902,238050374803487),(1905,25841342078998),(1907,132506654843053),(1909,6863017558368784269427),(1910,131956429471830),(1912,932341891634380939),(1913,8523413693231168536719),(1915,932345739992227975),(1916,2398346976348290105366),(1917,134156593717432),(1919,1080977172749623354),(1925,3357577669831192469526),(1926,7158178974346951868550),(1927,123157516910679),(1928,932341340804661275),(1929,708174245916458614943049252976),(1931,481920898283561007),(1932,563008781655957551),(1933,1022435325195247754),(1934,12765583798204147130397),(1935,11584825526706189361181),(1936,28789956634),(1938,1040432681274704047),(1939,409863304178499615),(1942,4317051569790614159411),(1944,190771374579741),(1945,4612167939325604323375),(1949,157788307726395),(1950,1049438776252481590),(1955,129206509232267),(1959,131953610063959),(1962,1080992567254663265),(1967,7158165463545855164550),(1969,131955221332032),(1970,1585335794821455960),(1972,9298239962829606625341),(1973,8855419025868774957083),(1974,3579082731498989117471),(1975,133055269535772),(1976,8043708243427744768027),(1979,132506655064248),(1980,8043744286519219970071),(1984,76171181577315914944430106),(1987,4612122917624860860447),(1991,16242229462),(1993,133605159772313),(1996,8855491110951476633678),(1997,1135020364117450849),(1998,132506923622605),(2000,9298212975316300472413),(2003,76168156288769828441153566),(2004,139104396042445),(2006,83016282325023),(2010,15436529779),(2012,10552591572333919191146),(2014,265738219356938269),(2016,8855491099955487432747),(2017,10552672637127211860092),(2018,4612167953620597465117),(2019,128658296430698),(2022,70730425570672415227732015),(2024,76170369974642956996829215),(2025,126458199785502),(2026,126458468679770),(2027,126456052252696),(2032,133056343687246),(2034,139102717927605),(2038,9298239962829606887517),(2039,9298122867041077305433),(2043,138553901891708),(2045,9298240005716868702286),(2046,911200040096166714914433204321),(2050,74054971570139839136702616),(2051,9298212957725321977899),(2056,72544183234950541930258463),(2058,118207567044691),(2059,9298140900131283918875),(2061,932353985121140783),(2062,131955757572208),(2065,126457662562401),(2067,69521277890198554091577375),(2068,1040451924875927691),(2070,599232500034174211926862971030),(2072,981871590654828571),(2073,131956831314032),(2075,138553901154419),(2077,968376736571383955),(2081,1085468127255666827),(2082,1094492919300546707),(2084,4612208489316584456252),(2085,8929174493463661822102),(2086,7637740263871517638790),(2088,752136875925692458),(2089,8707921669663512699020),(2090,8080642278820653785222),(2091,968376736504135827),(2093,7932924206644854997131),(2095,824246153520562329),(2102,599232500034115663481835536518),(2103,11584848044703789326362),(2106,11585361481450796834863),(2107,8412728727938801459403),(2110,932356186828955787),(2114,4462655056206179551408873255616652),(2116,15369773271),(2117,14497276099),(2118,120410416078987),(2120,69823436044572409723961478),(2125,8634116679520659103951),(2126,131955221250102),(2129,8560262096446395260988),(2130,125906967773336),(2132,9298244509316899504322),(2135,1085494518957392046),(2137,1094498969097773234),(2138,1013430876934512799),(2139,8855279415932480438384),(2142,101716033282095),(2143,1040432130646196270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577180 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c11f85b70f95 0x24420d87c90b5a 0x49c02b80510e7a 0x606011876d00b2) (w 0x1f2c08e8fc50ded 0x16b42db85ab0fb6 0x1a7413882a906de 0x364c11085b90022)) (q (w 0x1f4438b822f00ba 0x62e011801d0f8e 0x1a9a107c0231bc5 0x244413383010ada) (w 0x1f543e881c30316 0x49c10781810122 0x62e011876d034e 0x16dc08e84b501b9))) (q (q (w 0x24441b78a370b56 0x91434e82710552 0x364c11085b90022 0x254c010805d2086) (w 0x1c5c04887d10316 0x69c093820f045e 0x24601181810eda 0x39ac79282450601)) (q (w 0x1db43e8809101bb 0x1f1c4f98023024e 0x1f1a048c0230302 0x348461083c710ea) (w 0x7040df89531cd6 0x1f143eb823503fa 0x24410d895503e2 0x476011876d034e)))) (q (q (q (w 0x47411286091999 0x2444aa821b03e2 0x8c093876d034e 0x476773830c8123) (w 0xbd2093c0ef0ded 0x1b3a0c0c2e70902 0x1b2a0c5c0230b26 0x2d320e1c45b0726)) (q (w 0x1b8455188690b56 0x70c5a6420f8886 0x13c0c58162847f 0x58c113805a8317) (w 0xee40c586cb1762 0x1b8c1ab8ea916ee 0x37dc25a8bdf0976 0x1b542218b91047e))) (q (q (w 0x42ca0c5c6e1041e 0x16e4127420f9c32 0x103c52b85a5041e 0x110c25a818b0806) (w 0x89c50081628317 0x1b8c0c58a4c841f 0x8fe1b285a08317 0x285a127c90304f5)) (q (w 0x100c1278b111302 0x2d2a127c4b50852 0x93c1b18a1704f6 0x110c0c586e1096a) (w 0x8dc735418b8daa 0x19c5c881c2849f 0x62c25a8901091e 0x70e22186d50dc2))))) (q (q (q (q (w 0x70c136ca4d0dc5 0xaa642f818a84f7 0x1b543708b2b1271 0xaa413d84430316) (w 0x2d0c365418b8386 0xd7468e41c38ff2 0x10ac21686cb0a56 0x1b3c060892b0886)) (q (w 0x9ec5d58a4c84f7 0x30449581c30dc6 0x70e25984430d9e 0x34b213dc92f1a59) (w 0xd7421642a986ce 0x2cbc3718a4d1fae 0x283c221810b0d96 0x17c3bb85d285eb))) (q (q (w 0xc0620a83131b0a 0x245d8856300bd 0xbd40a683010d9e 0x70e22181c3141e) (w 0x70c180c3130d95 0x283c22182f5029a 0xbd60278d2c8387 0x34b436785b90ac5)) (q (w 0xbd45aa818b0dce 0x62c37381c3000e 0x3ccc2d686ea8387 0xa436685b50dca) (w 0x1b44369858f0236 0x2eca1aec6cf0386 0x1e1c31f88ef16ea 0x3f41e886db0d8a)))) (q (q (q (w 0x304462842b0222 0x70c36886d306ba 0x62c37382f50886 0x40b460b805e8223) (w 0x1b3c189842d0856 0x110c36a80290b1e 0x80c0888a0f0386 0xbd65d883008387)) (q (w 0xbd40e1827b0579 0x283c0c586e70886 0x444507814d0222 0x20415486ca8387) (w 0x62c373842d0856 0x70c0888443141e 0xb9476086c48223 0x12d20e1c6d30886))) (q (q (w 0x21bc57f86c501a6 0x1bac17383190c7e 0x1b4c22186d50dc2 0x162c37181110d8e) (w 0x110c760427b8052 0xaa41ff86c48553 0x44436386d304f6 0x22f436d427b8da2)) (q (w 0x21bc36881110d8e 0x1baa13dc27b0b6e 0x18fc4df83190386 0x70e36886d304f6) (w 0x3f5a13dc2e70c75 0x16e40e142a9847e 0x27a42de86e485eb 0x1b9c18c86411226)))))) (q (q (q (q (q (w 0x1b4c0c586eb08e6 0x34c13641c38386 0x70c17986c505ea 0x1b4c36a86e10dd6) (w 0x127c0b18db08387 0x1b5437081c30936 0x3422088caa30222 0x1b54154418b8316)) (q (w 0x62c08880230886 0x11d423b87488223 0x70e68987de8317 0x279476d8c6501e1) (w 0x2d940a640f18046 0xaa66be842a84db 0x13cc85789490991 0x110c30d42f58046))) (q (q (w 0xd7619d83450603 0x152a1b1c989138d 0x174401443678dd2 0x10f41648538881f) (w 0xd9e11383668877 0x112e07b82e70599 0x140222dc2211c51 0x124c084447785ce)) (q (w 0x16540444109871e 0xf961f28028891f 0xa2129c54f04a5 0x15fc0144245848a) (w 0x13c62b980288937 0xa2264c54f0991 0x15b4014452b8ace 0x157e2af80288ac7)))) (q (q (q (w 0xfc22b2c5650051 0x15ec01443f18a9e 0xf7e1ef80288acf 0xfba1f1c3e30051) (w 0x153c1f943ef8a9e 0xfa61f4802887e7 0xa22b4c5690051 0x153c2e0456d8ade)) (q (w 0x15ce2be80288adf 0x2c42126c24d0051 0x2a64014457b8a9e 0x15fe57880288afb) (w 0x2caa2d5c54f1695 0x153c59c45ad8a9e 0x16de5d580288b6b 0x1c3a2dcca790051))) (q (q (w 0x1a0c01445c18a9e 0x186e2a78c4a8ba3 0x204a31dc54f166d 0x153c61246838a9e) (w 0x1a9e2a786b88d3b 0x3e3a35cc54f1cfd 0x153c7b746c58a9e 0x1b362a78fe08d97)) (q (w 0xa212ec54f04b9 0x153c836435586aa 0x1b8682280288dab 0x412a15bc54f056d) (w 0x153c6ea46e98a9e 0x19e03380288e1f 0xa2164c2c90051 0x153c41247499762))))) (q (q (q (q (w 0xa1e2a782868edb 0x30521f5c54f07d5 0x252401447778a9e 0x182630480288f0f) (w 0x4b23e4c54f1cf9 0x153c3b5412d8a9e 0x81e10380288ed7 0x9520b2c1650051)) (q (w 0x106c01442558a9e 0x10862a784208837 0xa220cc4190051 0x14bc01442818502) (w 0x1c9e2a787268a5f 0x18d2192c54f0649 0x28ec01446358a9e 0x8a611480288fa3))) (q (q (w 0x34a3fecde10051 0x37401440d38a9e 0x10ee21d802881bb 0x1ef2014cf930051) (w 0xa2c1ad454f9166 0x1ec44d2883086b7 0x1e9c56187d49027 0xaa240cc7cb0e2e)) (q (w 0x245c35680b50892 0xd6c12942a9856a 0x2cfc848435b9fca 0x209600780170012) (w 0x20f411984670f65 0x130c3d942338b26 0x18da41ac74908ce 0x54437f463780a6)))) (q (q (q (w 0xb6c0138c4c9087 0xfc216dc0bf0012 0x14c16d485f93de 0x24bc0718da085b7) (w 0x38e16d8c3300b2 0x2744434c1591459 0x24f407148718642 0x38e011887100b2)) (q (w 0xb6c011858f17f9 0x2ff2071c46701c6 0x42c0878d150966 0x16642bd487185b6) (w 0x21f621885a690ef 0x17ea441cd150e6d 0x54c37948879a06 0x221c23c84810f2e))) (q (q (w 0x1e943cf879506fe 0x23842d985bd0b7e 0x221e438814d0406 0x221a446c4731545) (w 0x1172443cc410172 0x23bc1bf864b1c72 0x18fc417884910c2 0xc542c58fc70d9a)) (q (w 0xf4416e85b305be 0xa7413682110426 0x119c2de819d0bfa 0x14643fc824916be) (w 0x53449788872076 0xb6c25988830172 0x27a43d0424990e2 0x11e4320891314a2))))))) (q (q (q (q (q (q (w 0x1e543d287970632 0x16f4259878b0f3e 0xb6c0ee804d17de 0x21c482d80e30b66) (w 0x104a136c2490b7e 0x244c22189e91e7a 0x1bcc18c84810c82 0x1e2c3cf87950f4a)) (q (w 0x2bc1368bf70b1e 0x119c2de89dd1256 0x136c2df80e30b66 0xb6c438905b17de) (w 0x9b6124804d03ba 0xb6c5f78efb0f25 0x1ddc026896501c6 0x416c128826708ce))) (q (q (w 0x9b416f82dd001e 0x38e438824903ba 0x3bc24082ed1329 0x94673186b48493) (w 0x5ca133c0fd1251 0x9b6685892d1252 0x1ca41bf82690a15 0x9a62c5882f0f72)) (q (w 0x156c2a886ef0595 0xb2c2aa85c685b7 0x1a6436185ef0d76 0x218417382db0a12) (w 0x1f4c2df85b10f72 0xb2e2c58fb50046 0x416c13480930e1d 0x78c003800f0076)))) (q (q (q (w 0x9a60e286cd03ce 0x11e422e85530b89 0x21841a5899f107a 0x1aec13485b3132e) (w 0x142c34b86c30ce6 0x1fc4165882f06fe 0x135c7da858b0d8a 0x71428986cd03ea)) (q (w 0x9a62898fc70a3e 0x14ea165c4c9215d 0x78c13484c90eb2 0x139a16dc51303ea) (w 0x2972284cdc30a86 0x9a42648509041a 0x83628981f503c6 0x83416d85d50f05))) (q (q (w 0xb2c134420d898a 0x8342d9853b03ba 0x2e0a16dc1f50a26 0x1d841558635146e) (w 0x50453e84f314f6 0x14ec1a582db14fa 0x8342d981dd132e 0x144c26481f5000e)) (q (w 0x1d640f2420d84d2 0x16cc29d82690992 0x7d4289820d03ce 0x18242658206841b) (w 0x3bec43686b684d3 0x267c5e342db89e6 0x180437982db1932 0x6643d2879f0f22))))) (q (q (q (q (w 0x4c29e81c509ae 0xd2c0f380310076 0x12b40a082690936 0x14ec4cb846703c6) (w 0x8340f981f509b2 0x2a8c3d940318a26 0x1e242ca83c50092 0x9a429e80310f5a)) (q (w 0x119c0f184ad0282 0x7cc0fa84d90a76 0x1e52018c513041a 0x9a401887b10332) (w 0x78c29d84ad0282 0x83423381f309b2 0x172a018c1f50a26 0x32547da41419226))) (q (q (w 0x84c1da834b129e 0xb5c2338347152a 0x7941d183b903ce 0x144c018899710ea) (w 0x24447bc41e383ea 0x1d640f1420d8126 0x79c0f284670992 0xc40fa851310ea)) (q (w 0x7962d9861283c7 0xc40fa851303c6 0x78c0f2853a83c7 0xc628981f50062) (w 0x78e2c58df32065 0x139a0f2c8990091 0x204c15e41f5973a 0x223a16bc193034e)))) (q (q (q (w 0x162c26c42db830e 0x230c20689d0868f 0x16cc273858d0092 0x16bc26c84c909da) (w 0xe8e2d88347105e 0xe8c16b888916f1 0x1f2c2d785b3053a 0x20bc39787950046)) (q (w 0x21da1d1c5b1068e 0x110c294440d8952 0x10345c585a9100a 0x147c25085dd0b06) (w 0xb8c17280850e02 0xc6c18c8be305be 0x12458982a90db6 0x222431f86a10b1a))) (q (q (w 0x20b426c84c905ae 0x16bc41987e70e96 0x8c3e585b30f62 0xd1c417872f0f2a) (w 0x1312171c3a30b62 0xa647758385084a 0x20bc1d182e309da 0x16cc3978795068e)) (q (w 0x16bc26c84c90b62 0x13642d984c485c7 0xc2e29b830a8747 0x3ad41858b1f0e09) (w 0xd5c7da82db0566 0x21243dc87f1107a 0x10c417184d9068e 0x167421f8443088e)))))) (q (q (q (q (q (w 0x3ed2185c5b30746 0x162c3e983478046 0x3baa185c4d90616 0x3ed426c85b305b6) (w 0x2742185c4d90616 0xe8c221830b188a 0xc2e2d784d90992 0x3ed21d1c8991799)) (q (w 0x1036179848714a2 0x1a0445285bf0a99 0x10c42d987a51642 0x1e5c07187130de6) (w 0x22647da44a18886 0x154448c879089af 0x1e7c2648b0f11d2 0x1e52273cfb50b7a))) (q (q (w 0xbd2273c4e70b7e 0x29743c586890b7a 0x3ed425087a1081a 0x110c3cb85b30f4a) (w 0x1b0c48984e70de6 0x121c59086790cf6 0x110c3cb85b30f4a 0x103625086f30862)) (q (w 0x10c458f85b10f29 0x10343d287890de6 0x139e22187968943 0x250437944a18942) (w 0x2c82250c4e70942 0x16c43d282ed1bb6 0x1e5c20687890862 0x139e3cf86f30886)))) (q (q (q (w 0x142652e8227215d 0x183c0398d8f197d 0x23a412a859f09f6 0x1e941b28b8b127a) (w 0xf44568879114de 0x139c3ca89430786 0x10c426485090f42 0x1e5c066840d0f12)) (q (w 0x1e2c3cd86f30886 0x16bc039cfb50942 0x9562dd8794819b 0x17bc477891315fa) (w 0x2c8434086790cf6 0x10c403980cd0f4a 0x1e5c20687890de6 0x112436740738886))) (q (q (w 0x1634044407380e6 0x332039c073019b 0x54c6d7440d8886 0x139e22480cc8943) (w 0x132402281a90e6d 0x2ffc13c85bd0262 0x4ae5cc812a8353 0x4ac1388efb177d)) (q (w 0x1e6405982bd0352 0x1e2c452878d0e6a 0x1a047da80730bca 0x1e543d28b3f1eca) (w 0x10343cb84310b7e 0x1e0a095c79b0f1e 0xe941d58ad31132 0x3ed4039812b00ea))))) (q (q (q (q (w 0x10fc3cd878f167e 0x4ae2c680890b66 0xb7c17c83190f15 0x6a67b286810c92) (w 0x4ac1d084210745 0x3ed459f84470352 0x163404485b30f4a 0x1e6c2df879509ce)) (q (w 0x1e5c03984310f1e 0xc32095c713081a 0x114c01441a983ee 0x7de0f987948053) (w 0x9e63c7879b0db1 0x4272186c51f060d 0x34c55143a389e6 0x1e3c3cd858d0112))) (q (q (w 0x244c2e343a59f6a 0x14844df82e70c82 0xeae2ba85670f4a 0x1e9227dc0f703ed) (w 0x13ec5c6851389b2 0x1e3c3cd88730f16 0x1e241d282790e26 0x13ee248806684f3)) (q (w 0x9e61d2846704f1 0x3bc2294c4431931 0x49c3e5453783ae 0x1cec45e89c2824f) (w 0xae474d453b8e9a 0xc0e1818e9a8a7b 0x1e822a1c5eb0631 0x2222a6c4c9215e)))) (q (q (q (w 0x1e6c3c7858d167e 0x154e2068bbc8aa3 0x15322adc8e91f69 0x3ed42a887a11f3a) (w 0xc845df454d8aa6 0x153420681670f2e 0x2efa095c12b09ce 0x19e47b287a51f52)) (q (w 0x10c47da88bd10de 0x1c4c2a8840d0f2e 0x2eda095c12b0f12 0x10343cb8fb51712) (w 0x33409587950aa2 0x1e5c61a8bb68257 0xc86206854d0256 0x1e440a6842517f1))) (q (q (w 0x80c3cb83c5179e 0xc845e0840d0a9a 0x532190c0730256 0x32ec5e78db31782) (w 0xc8422b814f0dfe 0xd2c206879700e6 0x4ac101855106a2 0x367c0c843218a9a)) (q (w 0xd3c26a870a884b 0x115e01180cc869f 0x1c22273c1df0991 0xd3a2a6c7bd1286) (w 0x21fc334434f89a6 0x154e049817e8aa3 0x3ddc55f82730a71 0x39d22b3c2250442)))))))) (q (q (q (q (q (q (q (w 0xd3c15982ab1d06 0x361c3fc8ae8869f 0x69c37a895512ba 0x160e06680591866) (w 0x33842cec5bd0991 0x3322e5c0530b06 0x17622e5c5cb034e 0xc922eac7611156)) (q (w 0x172c06681a709ce 0x1f6a192c2bd0b06 0x96a273c2d313f6 0x1aec13d425b8902) (w 0x160e33a88ef0c92 0x33ba12dc48104b6 0x244c12445cb95c6 0x2f5c42645e591de))) (q (q (w 0x1d9c1b487b705ce 0x18142c6885508ce 0xaf44bc9089053a 0x333426a84d311a6) (w 0x134e0c7818d0312 0x164426ad0891039 0x6240c784d31d6a 0x7b40e94189831a)) (q (w 0x42942298ed0831b 0x30c39341898312 0x134e15a88d6831f 0x6260c485cb1075) (w 0x8c3cd859509a9 0x6262e5883b0312 0x194c01c84270769 0x13567e9801d00fa)))) (q (q (q (w 0x26b417384d9082d 0x366c73d8715039e 0x8c38b8e7108ce 0x135444c82bd0126) (w 0x744e186530072 0x16fc1f9441780fa 0x7c06344d588ce 0x16122f5c07d0b97)) (q (w 0x1f41f6834d0d3e 0x150463486a88c0b 0x1cb4277852105ce 0x13642be85a70e62) (w 0x1c5c15e81cf056a 0x10143028e7b0046 0x3f4c5f683ed07e6 0x15f603e84d50e2a))) (q (q (w 0x15f41c784170771 0xeea2bec5eb0b0a 0x105e2be8427082e 0x6241c988a10769) (w 0x16ec0e78fc68727 0x3d7a2bec58b0f72 0x170a0e8c73d03a2 0x7422c2c87b01ee)) (q (w 0xcec04983bb0072 0x1a2c20b802300fa 0x1e9a0e8c3b50846 0x198a2e1c7cb0b0a) (w 0x2c455985eb8b22 0x74403e85cb00fa 0x13b44c181788163 0x2c65da807d0162))))) (q (q (q (q (w 0xfb42e5c34d0d3d 0x1816058807d03a2 0x1ec438081cf20dd 0x24dc23287cb1062) (w 0xeb424b85ff11ea 0xb7c46c85c28c1f 0x181415e860f025e 0xdec1c88033007a)) (q (w 0x105c01183d10126 0x13541f6840719ce 0x105e03e81d10162 0x2c420b8beb0bbd) (w 0x1354024858d03e6 0x1e9a058c1d100fa 0x13543b941d1838e 0x105e058842700fa))) (q (q (w 0x2fb41f68405152d 0x1f401280c7082e 0x32a058c0b1084e 0x31e058807d0e3e) (w 0x32e27382d30f4d 0x3ed2096c29d0259 0xda4058833b047e 0x3ed2169c0c70846)) (q (w 0x2c420bcbb5188a 0x31c16983e50992 0x139c5f5855a89cf 0xf9426484270162) (w 0x105a273c2d3018e 0xf9426484e7071e 0xf9616980c70162 0xcec21384230b41)))) (q (q (q (w 0xd44169865c882f 0x31c21184270af6 0xf7c1c942d387ca 0xb4c19d80c7084e) (w 0xe4e1158cc885a7 0x1c7c1f2cea10e6d 0xb4c20b80b100fa 0x280c1db40b1818e)) (q (w 0x12e450b8bec818f 0x3240ab84510976 0xb4e0c4807d0676 0xfc41d084d90955) (w 0x50c20183b7018e 0x109c25d84b502a6 0x31e058807d0846 0x31c1698c771931))) (q (q (w 0x11a467340c78162 0x31c060807d096a 0xfbc0f941438162 0x1f40a18bed0802) (w 0x31e05880c70182 0x30403e84d50091 0x17841f641438162 0xcec02c8c310b96)) (q (w 0x2c406080bd00fa 0x3fbc78c86d285a7 0xe8621b8a45155e 0x25fc09780d71951) (w 0x199432486790962 0x13641d0841f0cd2 0xfb46738033080e 0x228c1dc835907e6)))))) (q (q (q (q (q (w 0xf4404983bb211a 0x50c0568023018e 0x30426a804f057a 0xb4c0588ba700fa) (w 0x142c34789be81af 0xdec26c8add108a 0x13c84683b907e6 0x1ecc0e780230f9a)) (q (w 0xaf403e80c109aa 0x2e9c06b883f05a6 0x1f462e80c70162 0x35e05880bd018e) (w 0x107a097c29d0525 0xf4404983590aa2 0x30840978143086e 0x28d406086a50676))) (q (q (w 0x1f405880bd176a 0xb4c27685ea85a7 0x2f45da8ad70286 0x2d9a169c07d0162) (w 0x3fbc3168aaf095e 0xd6426c834d083e 0x42341dd83f307da 0x13c1e8863f0cca)) (q (w 0x101c68f435989aa 0xfb467381490066 0x13c84688a30772 0x8c1ac831905be) (w 0x50c05680c70126 0x2c406082d301ae 0x388c2b0435980fa 0xe3c1f987cb09b2)))) (q (q (q (w 0xee401183d106f6 0xb4c02783590da6 0x304056802300fa 0x18b20a1c1430162) (w 0xfb41a68405157e 0x35c060838f15be 0x2f403e81430ea2 0x241c1dc80c70162)) (q (w 0x2c403e80bd0286 0x3a82063c0c7075e 0x109c1dd823f0072 0x1f419d80bf0846) (w 0x1c7c06440d78162 0x31c03e80d70287 0x109c510873681af 0x31c058807d017e))) (q (q (w 0x31c03e80d70286 0x50e19d823e81af 0xb4e1a8838707d9 0xe441acc5950e6d) (w 0x2bc04480ab00fa 0xe4606380b101ae 0x2b7c0a480d50b49 0xf402783ed080a)) (q (w 0x35c05782d3072a 0xf61c8807d0162 0x2ac01e838f06b1 0x35c057808900fa) (w 0x30e201ec0c70162 0x2ae06383bd003a 0x1cda057c14f0dfd 0x940448595150e))))) (q (q (q (q (w 0x31c058807d084e 0x13c0bc4025807a 0x1f405583bd003a 0x2c401e8025144a) (w 0x31c03e83e48157 0x9483e407d8156 0xef2055c0b1007a 0x2c4055807d00aa)) (q (w 0x13c2012c025007a 0x235a01ec3690996 0x6241ab407d89fe 0x2c60c489008157) (w 0x2a82063c18913e1 0x62450640d58312 0x5260c48af481af 0x4200ac1890029))) (q (q (w 0x62400540118312 0xb4e0c485aa8017 0x124a1abc189167d 0x6243bf43598312) (w 0xe860c48bf28723 0x18a1dbc18917c1 0x62465f40638312 0x4d60c48134877b)) (q (w 0x41da1f2c1891d19 0x62450343ed8312 0xfc60c48a1687df 0x2f7a1f9c1891c65) (w 0x6242f344018312 0x6460c481908807 0x192a202c1890ca1 0x6244b744078312)))) (q (q (q (w 0xe060c48380882f 0x182a211c189133d 0x62445344278312 0x11a60c4855688a3) (w 0x7ba249c1891bed 0x62418441ef8312 0xdce0c483728613 0x14e2210c1890841)) (q (w 0x6241fd44af8312 0x3ce0c480f287f7 0x34a0bac18902e9 0x6245a040d38312) (w 0x3760c480dc89ab 0x42221dc1890875 0x62441241098312 0x13b60c4887289cf))) (q (q (w 0x159a212c1890849 0x7fc2a441898312 0x1d44421870283ff 0x20a429788351502) (w 0x1ecc2c781f30c6e 0x1e5c2ca808901c6 0x24244fa44f18046 0x13c41bd837f1cba)) (q (w 0x1364414823315ba 0x324c2ca808903e6 0x1e5c101883f0b1e 0x88c18142338046) (w 0xc0e6c7832b064e 0xcac19382231c15 0x352429e44f1921a 0x924381890d09e2))))))) (q (q (q (q (q (q (w 0x7cc41484670f66 0x17bc47789130b1e 0x20fc35486a10d46 0x13c642280230f2e) (w 0x244c12481f31051 0x3b0c2ff88f5126e 0x1c0c17b87b3047a 0x3a6c10f890d0652)) (q (w 0xae416082bf0dba 0x1e1a11ec0230f2e 0x150474d84ef0b1e 0x8f41958223043e) (w 0x1e5c4228add09e2 0x210411987230046 0xafc74d421f907e 0x87c181890f0572))) (q (q (w 0xd9c6a481fe843f 0x87c11383290656 0x8c52e8c9283ff 0x12cc3cb421f844e) (w 0x8c65042238046 0x2f4c76e86c0847b 0xafe414870312fe 0x106425f8bd114b5)) (q (w 0x1d441f4842f1842 0x1fac0288057182e 0x17fc4ef893d06ca 0xafc0ad86dd048e) (w 0x13640f988fd1052 0x20fc2c78c930a5e 0x210439180230f2e 0x7fc10f82230f66)))) (q (q (q (w 0x87c616823d0466 0x7fe18c871682b7 0x73c10fc5b30f51 0x277c52d87ff0a1a) (w 0x88e19a83310c42 0x87e11188c1043d 0x150414484dd0005 0x1b0c45286a1027a)) (q (w 0x1ffc2908a5b0d32 0xcc41118209043e 0x87e1a0833f066a 0x1ea20a1c143159d) (w 0x50a111c4b30332 0x8f65d7823386ae 0xa2619983310d65 0xafe199833107e9))) (q (q (w 0x1c6217bc3b10fb9 0xcc414484651e22 0x13643ff43038666 0xcae1e187dc8653) (w 0x50a10fc21f0e31 0xf3c3fb43678886 0x1fda111c22307eb 0x1f6438c44198786)) (q (w 0x13760338aa2897f 0x1f84278c4430286 0x164c3f7858f0b2a 0x163c0f982230fd2) (w 0x13fe2c887e08447 0x14be52d86b10d31 0x1ea2112c2250435 0xfec23387190512))))) (q (q (q (q (w 0x1fa437c867309ea 0x143423c84810d2e 0xcd419683310d2a 0x7cc3f287ff0666) (w 0x1dbc0e783690fe6 0x119c3d483690fe6 0x1be41fd87188a73 0xafc12482890fd2)) (q (w 0x190431988ef1226 0x37414e83150c7e 0x13d43d482e70a72 0x8c3e1832d08ce) (w 0x1f943ff82230f1a 0x13641b487f303e6 0xc5427f87ee862b 0x1ea4218827a862b))) (q (q (w 0x8c3e184671eca 0x192423c82230f1a 0x23bc35d86790cea 0xafe0f987e5057e) (w 0x1ffa13dc58104f5 0xafe3f484d9057e 0x12d4239858308b9 0x1f0c19983310886)) (q (w 0x1f94111878d0046 0x1ffc15f831503e6 0xafe23387a909b2 0xc5631e87fd097d) (w 0x7cc3f283330662 0x1e3400f84670f52 0x75c00843fb8446 0x81c1fd805112aa)))) (q (q (q (w 0x1e340d381f3156e 0x109443e43fb8446 0x24c122852b083e 0x1a4c6178e6b0cce) (w 0x7140eb850d1d06 0xcc4197805112aa 0x16443f78333066a 0xfec18a82230f1a)) (q (w 0xcc40d383690fe6 0x1ea40f987e50666 0x88c3c6801f08ce 0x9163f085910fde) (w 0xc2a085210651 0x1b0c31386a1040a 0xcc40e7850d0d32 0x1ea41a0833f066a))) (q (q (w 0xafc3fb822308ce 0xc541b487f2862b 0x1f842c882450ede 0x13c25f42458fba) (w 0x7cc3f283330662 0xc563ee84670f52 0xa2407388c50e31 0xc5434b867308ca)) (q (w 0x106c0e7863d0a1a 0xcd419883690fe6 0x1f9423387a90666 0x1e3400f824503e6) (w 0x225a18ac7dd0446 0x39c33986f905ca 0x30482d830304ce 0x119c3d480230f86)))))) (q (q (q (q (q (w 0x9143ee81f30fca 0xca2181c2230f1a 0xcd419887f314b6 0x27647a382bf0fee) (w 0xc0c38c82890ce2 0x7cc3f284670f52 0xa2618a876f0fba 0x18f2181c3690835)) (q (w 0x1e3400f83030512 0xf1c12287dd0446 0x10b2122c2bf0fee 0x18f44fe80270ed6) (w 0x3fc07e80fb0c76 0x1e3406082450202 0x2ebc1fa42898446 0x18f42c587ef09ce))) (q (q (w 0xf143ee804f00aa 0x1e3414488c5048a 0x16343f042898446 0x1fa41228289057f) (w 0xc562c682448513 0x35043e481ad1189 0x1fdc27985b305b2 0xcb412080e30786)) (q (w 0x6b6111878d048a 0x2e0c129807f1375 0xa2401184f30552 0x88c3c682450182) (w 0x1f843ee81ad0832 0x1fa42c587ef062a 0x20c31e41ad848a 0x6b400f8a6f0392)))) (q (q (q (w 0x304122858b0fde 0x88c3c683150fc2 0x2444482876e8107 0xa5414e80230f86) (w 0x1e34060829b0326 0x162c3f741ad8446 0x20c12281ad0483 0x3c7a041c3150fc2)) (q (w 0x90412241ad85ca 0x1f642dd87e484a7 0x1c6419983310f52 0x87a144c5bd0106) (w 0x1d7c3fb421f8106 0x132412987f3043e 0xa2412282bf048a 0x1fdc6088c708653))) (q (q (w 0xec432f821f0c4e 0x1fcc26483290fba 0x914198832f0512 0xcac3fb421f84a6) (w 0x16343f08c7106ca 0x132429181a70fd2 0x88c3c682450a06 0xa26129821f0ede)) (q (w 0x20c38c8b19185d 0x2cec12982230f1a 0x88c3c680230f86 0x28f2041c21f0ede) (w 0x229404143299e36 0x14417b40838c92 0xcc419781e112aa 0x315a0f0c2230f1a))))) (q (q (q (q (w 0x69c62281430652 0x16343f081e105ee 0x914198832f0cbe 0x87c3b782230f1a) (w 0x20c14487f304a6 0x8c0bf87c28107 0x24c0bfc2230f1a 0xcbc1d8865f0f46)) (q (w 0x30415f41e18662 0x197c0f0871902fe 0x1e34198832f0762 0x1f820bfc2450446) (w 0x5fc3ee831506ce 0x22620bfc76f0106 0x5fc12041e187de 0xc2c25a417f848a))) (q (q (w 0x132458d8c710162 0x20c122832d0b5e 0x5fc111878d034e 0x31c429787f6843f) (w 0xcd419887f30992 0x69c12280230f86 0x94e111878d02fe 0x18fa144c2bf0489)) (q (w 0xafe3ee831917f6 0xcc41978289188a 0x5fc0d380230f86 0x12fa144c2230f1a) (w 0x5fc199833100b2 0xa2428b8955057e 0x8c3e18331065e 0x1f940bf82230f1a)))) (q (q (q (w 0x1ffc17382530b76 0x1ea401187c3043e 0x91412082230f1a 0x34e0698782843f) (w 0x94c27982f30df2 0x16cc2de87ff1a82 0x16343f787e1034e 0x8c3e1832d0b16)) (q (w 0x1e340bf8083048a 0x3112041c21f0446 0x16343f787e1034e 0x914111878d0b16) (w 0x87c2de84c902fe 0x12d2041c083048a 0x254726417f80ce 0x167423340958106))) (q (q (w 0x67e0cf8224843f 0x6f2111c58b0fa5 0x294c1d641bd830a 0x1b42112c2c72062) (w 0x1924534831b1392 0xa92120cf650d02 0x2469142458176 0x94e05b80fb001e)) (q (w 0x207a144c4d910d5 0x162c0f9429f853e 0xbce74b8eea857f 0x4ec437863f0401) (w 0x2172100c72d0622 0x163c3d042bf857e 0xaf47e0820a85ef 0x21442dd84c90d36))))))))) (q (q (q (q (q (q (q (q (w 0x7cc2c688231242 0x136c3de800f0f42 0xd643c1420b854e 0x2484428844714de) (w 0x16343d0882307ce 0x82c64f81f30b1e 0x4cc15f800f002e 0x130c3a488228417)) (q (w 0x155433743118b2a 0x3fb45908b170d02 0xaf41298fc10e12 0x10c434d82e71082) (w 0x21ac3eb8a6f14ae 0x3041f389210992 0x208c2dd82e30046 0x7cc2c7858d0f42))) (q (q (w 0x136c22c820b0e5a 0x82e2df87bd057e 0x274215fc3ff0e11 0x1654411431582a6) (w 0x11243a443298f42 0xcae3d083290b1e 0x36c472903b0a9d 0x82c45687d70862)) (q (w 0x36c660819481b7 0x94443540db9082 0x3bac1eb87bd06b6 0x8dc1268f0d0486) (w 0x5c0048765056a 0xcb61058833001e 0x3c3421883d70a99 0x208c3b2832d049a)))) (q (q (q (w 0x3c00b800901b6 0x2bec05281eb1066 0x210482f88ad0e12 0x2744105832b0ad6) (w 0x1d9206dc32b0ad6 0xcac05280db00fe 0x36e2c78310814b 0x69c3fe41eb8f42)) (q (w 0xcae45684b08623 0xcb633e85810855 0x1ba2197c55d2065 0x40cc5378ab1217a) (w 0x8c3eb832f057a 0x3242197c2c705ee 0xcbc1f48a6f0606 0x21044c98a68865f))) (q (q (w 0x82c4198ddd02a6 0xcc601187d7014a 0x244c1b4824910c5 0x18fc32086730c66) (w 0x1c240778757112e 0x21ac14e82e70662 0x1f5c2c684d90afe 0x208c10588330046)) (q (w 0xcbc4118f4f065e 0x21044c9832a865f 0x208c05b8f4e8663 0xc54197c32f0172) (w 0x36e06d87a11bba 0xcc419590151e39 0xc5638488331082 0x204342805f1189))))) (q (q (q (q (w 0x242db842b2066 0xb1c2a7832f001e 0x1c2401187d701de 0x82c06d80b71066) (w 0x19cc33e83150886 0x3bc163854f112e 0x20cc38480230fae 0x82c05280db016e)) (q (w 0xc567e089ac814b 0x16341888369057a 0x153c0528823194e 0x36c01187d7058e) (w 0x12cc3de40a583d6 0x42f428c40db814a 0x36c3d0903b20ae 0x1ef400480e3057a))) (q (q (w 0xba43de40db814a 0x29606d8823014a 0x2a41f484450855 0x5c09a40db9046) (w 0x2945c6872c83d7 0x119c3de89b70512 0x1f5c052872d0416 0x92a0afc1eb02be)) (q (w 0x1ef20f5c7bd136e 0x8c3eb82e708ce 0x2944d4872c8497 0x1f5c3de820b1066) (w 0x16340af42e98046 0x415c85e903a8657 0x51415e832b1046 0xba601187d705d2)))) (q (q (q (w 0xa74195c9d30e59 0x1cb44db80230fae 0x17c2197c20b014a 0x241978c2f00b6) (w 0x40cc0078851014a 0x21ac2d9849f02be 0x57c2c6882305d2 0x12e20afc15f05ee)) (q (w 0x802174c4bb07e6 0x1f5c105872d1ed6 0x163c3d080a50046 0x110c411420182be) (w 0x16b481942f78b1a 0x208c10580170162 0x12dc100c2010b1a 0x57c05282f702c6))) (q (q (w 0xbde2c787a10046 0xbdc22282010969 0xa22100c58d1046 0x29410588330bea) (w 0x80406d815f0e12 0x5860b08c7485ef 0x36c17b80231e9d 0x29b443540db8402)) (q (w 0x50c26c88631022 0x3244411844306d2 0x286c2ff89370b2a 0x1b9c41980230f42) (w 0x1c24536828885ef 0x218c052815f0e5a 0x82c419820106d2 0x1c244198f311022)))))) (q (q (q (q (q (w 0x2940af820b0e5a 0x329c22185b6865f 0x3da2198c2011922 0x3dac3d0825709b2) (w 0x18a40d642578fae 0x72c47a82a30542 0x26c52a85ff1df2 0x1ef42a788231e26)) (q (w 0x95c13e846702ca 0xcbc198836910c6 0x36c37382f70fae 0x3dac384884f00ca) (w 0x82c052872d02be 0x92c43540db8402 0x29c126829482bf 0x8c19587d6814f))) (q (q (w 0x29e053829d014a 0xfdc2f785790599 0x3d948248a750d02 0x1364435815f08f2) (w 0x20cc03284670f7a 0x36c420827d0416 0xa220afc5b70862 0x6b643786791eca)) (q (w 0x57c41189931492 0x82c41980a70dce 0x36c42080a50e5a 0x10aa0afc329014f) (w 0xe6423041cb8152 0x2b2c2ff83db126e 0x21ac21c84790272 0x24c05484d90dce)))) (q (q (q (w 0x213c03284310856 0x2104052872d1066 0x57c1f4841501b6 0x6b409c40a98416) (w 0x11240e541398132 0xfa405481390dce 0x20cc05387a102be 0x2104052872d0416)) (q (w 0x20c2f140a781b6 0x4e604186548153 0x12120afc0830d55 0x20c04f41ad8106) (w 0x2ce04180b2813f 0x120e5c0830505 0x20c5d040058106 0x20e041818a8403))) (q (q (w 0x19fa0c5c0670f05 0xb1c024424b80a2 0xa0e13e839284af 0x3012144c133092d) (w 0x8c08c42958046 0xa861ae84228233 0x233a166caeb08d1 0x39412b42f78046)) (q (w 0x50c3b58a6e81cb 0x1f0447687ba84af 0x1f52194c7a70f7a 0x1312195c72b17b2) (w 0xcbe0f990290b7e 0xed44a783750869 0x14430d802508e2 0x1c20a88a30772))))) (q (q (q (q (w 0xcc60f9838f001e 0x2ac36a80450c61 0x1c084802507ba 0xe3c4eb81f30026) (w 0x1ca44bb8bd8808b 0x21841738045211a 0x1242c587b90fa6 0xcbc0f980230662)) (q (w 0x1f52022c5bb0b7e 0x1ca2197c1cf0b76 0x162c73881c706ce 0xd9c02441c78e2a) (w 0x7cc4d6858d0afa 0x1bdc1978fbc8663 0xcbe01183310f4e 0xafe3eb82bf0f79))) (q (q (w 0x26b42c681e50af9 0xcbc0e881f3071e 0x13c02882bd038e 0x8c065804503e6) (w 0x2e0c1558526808b 0x11602285e0838f 0x4220e8c38f17a9 0x4261c7801313ae)) (q (w 0x1c08480250da9 0x1e0f986c503e6 0x74400388990ee5 0x16c42df838f008a) (w 0x1160c281b0800f 0xe3c0f9800709ad 0x4243b880888213 0x3ed40f94007800e)))) (q (q (q (w 0x10b42218d108213 0x6c621e834e830b 0xacc2a5830f0ecd 0x7460618d211706) (w 0xa6c2cf856d0855 0x30c01381d11a42 0x61600f80c3030a 0x1d9a070c1a701c1)) (q (w 0x74615582b31832 0xd5c21583df0471 0x85c0e8828f0a6a 0x164441383491002) (w 0x16da0e8c22110c2 0x75c2a388fb0b3e 0x1d9c11081d10062 0x164441381850566))) (q (q (w 0x8e2018c34910c2 0x4411085370452 0xc43708f5f2086 0x20040f9818504d2) (w 0x21841a48591104e 0x43c07e80ca8063 0x6160c48a5c81fb 0x1cc2018c3690061)) (q (w 0x20dc23387c11d7a 0xc415e836910ce 0x32c52088cc83a3 0x7963ed87c10e1a) (w 0x79409ac1530269 0xc415e81d11002 0x119c011836910ce 0x2dc181840e8063))))))) (q (q (q (q (q (q (w 0x175c425808c83a3 0x742de8726811b 0x18ec1b441e586d2 0x6fc0c842218012) (w 0x882187c21b0532 0x8860d281e503be 0x77c11080c30989 0x30e1b481a503ca)) (q (w 0xef20efca110fa9 0x36ec82641e5945e 0x164418088de8443 0xc06331833b068a) (w 0x1160f380451371 0x20a0f3c7af185d 0x2e0c3e4409f813e 0x1f2c07b87a6865f))) (q (q (w 0x44608886dc8663 0xcce216876b085d 0xe0219ac9b90579 0xcee10d821d037e) (w 0x4161f3810508e1 0xcfe4968a430155 0xf7c1a0c5730079 0xd7c0128428868b)) (q (w 0xad44d8435b93da 0x18c03f896a86bb 0x18e0bb80770486 0x7060dc81c109d5) (w 0xb040a18f771ea9 0x8c09088530892 0xf9c05c842a8487 0x8c153879e8583)))) (q (q (q (w 0x39dc388861286bf 0x2264407438f8a96 0x26453083c306f6 0x46c0cc872b10c6) (w 0x119c26c87bb1f42 0x20c42c7812110a6 0x1b94011879f06be 0x13647d0435f8486)) (q (w 0x21bc33c84b11712 0xa043958099027a 0x8cc21888e90992 0x8c3cf87f50286) (w 0x4841af82430dca 0x33ec01188530046 0x7560ea82bc8487 0xd7e0998f870001))) (q (q (w 0xe4e77d90051eed 0x2eda1ccc29d17ad 0x90c41f43b18046 0xed65f482bc8487) (w 0x20a21dec4ad0579 0x82c33f43e9910a 0x20c47d08f6c8417 0xfd62a9813c87df)) (q (w 0x5ae0b6816b0409 0x2f2a0b6c4010979 0x2c67042058046 0xfde19d8c2e8017) (w 0xfda1fdc2b50f7d 0x20c20f3c1a703ce 0x24c34243f79e2e 0x8be117863a8833))))) (q (q (q (q (w 0x19dc225829d049d 0x106443d85ff11ea 0x8fa127c0f705ce 0x93c15e41e183c2) (w 0x93e0b98c44847f 0x12220cc9670cb9 0xffc379441f8286 0x108e0f382bc87ff)) (q (w 0x10a626684cf0a81 0x79a125c0570495 0x8020f3c1a7045e 0x148c15e422f8396) (w 0x255401f89b8885f 0x31141228172886b 0x3d7a122c733000e 0x11160d382f385e6))) (q (q (w 0x3072225c7270579 0x147c4c8445d89a2 0x10041f9835a88c3 0x100605986a887e7) (w 0xaf2047c08f0579 0x26347bb44659dee 0x14b41ab8185830a 0x196421e8a5d15a6)) (q (w 0x11c62c6804908d3 0x19641ab846d0155 0x2972236cb131f52 0x61621e88ab030a) (w 0x13240c2846d0add 0x23940be446d88e2 0x10ea238c97f0196 0x32c0a043cb8796)))) (q (q (q (w 0xc6c098864112fe 0x21b42d1829d04e2 0x11c415e41318936 0x4742578075095a) (w 0x52421e81670262 0xd44569851f1c42 0x13cc26c83690eb6 0x168a03ac3cb0862)) (q (w 0x1d8208ec49b0576 0x12bc1618efb0abe 0x344403a8449023a 0x4cc21e84f50796) (w 0x11b426c836909e6 0x189c0b580b280eb 0x1ecc1f48276823b 0x50626488d28263))) (q (q (w 0x12c203ac07513a1 0x16bc0a040838106 0x37e15580de8283 0x5ae24e85b91971) (w 0x3a3a138c4d919e1 0x8663ef84ad0432 0x18e41e880930659 0x73c16783531e16)) (q (w 0xf144078219057a 0x9a423c82e701ee 0x124114804906d2 0x408c66182711f0e) (w 0x2ec207421980ea 0x86610c8d268453 0x1d436683c32065 0x9de1b482718432)))))) (q (q (q (q (q (w 0x218c09281831d3d 0x11e41e180f70266 0x3bfc26c823b05ce 0xab47cc8306824b) (w 0x3bfc09284d9102a 0x3404138821904ee 0x136409841258432 0x49403a883d0b16)) (q (w 0x49403a8230824b 0x1d603a81251926 0x496210844705a5 0x71c098c43d08a1) (w 0x13242728ab718e2 0x2744262846909e6 0x86622384e88307 0x7ca118c2e71735))) (q (q (w 0x9d20c1c0750306 0x8ee099870512ee 0x4ea138c4470bb1 0xacc12e427594a6) (w 0x60e0c1902284bb 0x11cc1ac830d01d9 0x1d40c181f284ef 0x234c2dd84c88307)) (q (w 0x3c5c41f42c389e6 0xb9c16182bd0b76 0x1ecc03a85b1108a 0x2e7446942c38306) (w 0x25f42dd84c915ba 0x211417383190c8a 0x21043d980750b62 0x20fa161c1830586)))) (q (q (q (w 0xb0c15e88c10b76 0xb9c18c863f1112 0x1ecc03a85b1108a 0x7cc0c18eb70306) (w 0x14cc5f2418380ea 0x62420982bb1a9a 0x13cc19087851eee 0xb4e2308d4c8587)) (q (w 0x624173829d0aea 0xc843d28f77157e 0xb2a196c58f061b 0x330c2d8832d0b76) (w 0x422c22480c48597 0x3160068017125a 0x60c03a82cb0211 0x60c2c78bcc8597))) (q (q (w 0x7cc03a42cb8596 0x1e921a9c2cb065b 0x1e7c37984d91f8a 0xd663ca879104f2) (w 0x279c240855504a1 0x2bac058878284a3 0xf44128840f8f4a 0x1e543c7840d0856)) (q (w 0x163402483a50de6 0x103a210c0230f12 0x23d449b891315fa 0x108404983ad0bfe) (w 0x1bcc2c680490b5a 0x10343c787950f12 0x1036011858f074a 0x10342ca84dd0091))))) (q (q (q (q (w 0x8c206836906b2 0x10362c7835983e6 0xbb42aa888d0b91 0x103e1d286f30ec6) (w 0x1e92210c0231785 0x16340248421081e 0x3a409d85ff1226 0xe943c887890de6)) (q (w 0x3a60118359081a 0x33aa1acc19913a2 0x1221acc35901d2 0xec43cb43a58b2a) (w 0x3a41ac83b18046 0x93e0bc824e81d3 0x112409f88bd0da1 0x28c04c80490286))) (q (q (w 0xc840a184c48147 0x8c206c58f06b3 0x10860f9840f81d2 0x1e5c21dcf870a25) (w 0x274210879502c2 0x1e2420781330092 0x2ebc5e544478046 0x111c0a182330886)) (q (w 0x111e011878f01d2 0x1e54024843b0f11 0x924289443b8046 0x13b41b486f30f3e) (w 0x24dc489843b0f2e 0x1e5443d85ff11ea 0x1e243c7840f0842 0x20a21dc4470046)))) (q (q (q (w 0x21ec2cb886f0cf2 0x10c422187950f2e 0x10ec20a814303e6 0x8c3cc8789088e) (w 0x20e20780e909b6 0x3d404f43a5874a 0x3dc1e88937020e 0x90c36f86c90bfe)) (q (w 0x264051813f14de 0x20c207809306d2 0x50c22484430842 0x26607483a50046) (w 0x20dc52d81ad0d0d 0x93a04fc82b1066 0xf4458683db00ca 0x3d9423a858510ae))) (q (q (w 0xdec01c8243013e 0x12c444c8a7709b2 0x17fc43789df0cf2 0x103c26d8099027a) (w 0x110c21884150842 0xeec5d783970286 0x4cc01180c50466 0xe607483a506ca)) (q (w 0xaf456182851349 0x23d4311824302b6 0x20a445e85ff0c06 0x10840a184430072) (w 0x103c1d283690106 0x13643e0403981d2 0x232c43786791eca 0xe43d887b30da2)))))))) (q (q (q (q (q (q (q (w 0x50c21884430892 0x103c0418421074a 0x24b4127403981d2 0x1422032c007054a) (w 0x8f2041c0230992 0xa0c10240998cb2 0xe41a3409f8072 0x3a601c82828147)) (q (w 0xe40118227071d 0x3a41e2879101eb 0x1e5204fc09f0046 0x27c0748109117e) (w 0x27e01c80230486 0x27c099c0a306d1 0x27e01c80231926 0x8c04f80391991))) (q (q (w 0x28e05181f2813f 0x9e207ac13301e9 0xe404f80230506 0xeb404989a2827f) (w 0xfe435d85ff11de 0x15d424082ed161e 0x136406a86f30692 0x484294819706b6)) (q (w 0xa0c6488c991992 0xe404f80231f6a 0x28c09f82890266 0x8c074909c8243) (w 0xecc56d41218242 0x12ec25c841906e6 0x14a43fd415b945a 0x3a43cf87950f22)))) (q (q (q (w 0x2bac1768348832f 0x1e243798eab123a 0xe407a82bd01d2 0x4fc09080230266) (w 0x28c09f8289032e 0x4cc04f80390046 0x1e41108c228073 0xec03cc8dd00b2)) (q (w 0x312201dc8dd04de 0x27e01182d10502 0x27a051c0391819 0x2e24051809f8aba) (w 0x163c02482330132 0x792051c2830b2a 0x164113895b033e 0x4241ac81f281d3))) (q (q (w 0x42605180f58046 0x48637980ef181d 0x220a099c34706d1 0xe438982d10e92) (w 0x17bc603413f8046 0x191c7b286f30d02 0x1e2409f88830862 0xe438982d10f2a)) (q (w 0x13c63f413f8046 0x326426c87a5027e 0x90c01d82bd068e 0xe438987970266) (w 0x42605181090046 0x4ce051802306b2 0xbd4279889f17c9 0x3a4099836909ee))))) (q (q (q (q (w 0x28c38982050212 0x2744051c0390046 0x4261e780a481d3 0x12bc15c886d064d) (w 0x4ce17084f3113e 0xec2074c0e90506 0x224a051c0e90146 0x50c37840e98072)) (q (w 0x1241e787bd0986 0x3a614180e90b2a 0x30ac2ca84c3083d 0x1c8c3d988410506) (w 0x18ba074c03901d2 0xaf4113802306c6 0x12ba09fc1c5039e 0x13cc3c38197887a))) (q (q (w 0x3a40cfc4f70106 0x216a074c3d50506 0x6b64178e891946 0x110c1ad80d90969) (w 0x110c03390b4838b 0x1c1c35a883080cf 0x22c17b41e590ce 0x3cc0ad42059db6)) (q (w 0x12d427e861482b7 0xaf2110cb710926 0x76415e419d833a 0x6960d282bc83b3) (w 0xaf202bc0570579 0x80c02f405380a6 0x16e101805a80bf 0xaf210bc2170579)))) (q (q (q (w 0x80c116421b8436 0x87610e82bc844f 0xaf20eec1dd0579 0x13415e41a7834e) (w 0x84e10982bc809b 0xaf2108c2110579 0x16415e405180a2 0x75e0eb82bc80b3)) (q (w 0xaf20d7c203035d 0x80c4c6422d8d3e 0x90e50f82bc847b 0xaf2142c2031669) (w 0x80c30d42a597de 0xb461018a288573 0xaf2170cc350579 0x80c34e42f59862))) (q (q (w 0xc9e1018c4885ef 0xaf21a3cc330579 0x351415e43499976 0xdce67682bc86c7) (w 0xaf21c7ccd90579 0x270c15e43a59b26 0xec649782bc875b 0xaf21d9ce010579)) (q (w 0x80c32b43d19c06 0xfe640582bc87b7 0xaf2207c8d30579 0x80c2e944199c96) (w 0x108610186d4883f 0xaf221dc2030ea5 0x184415e44479e8e 0x11a6101877888c3)))))) (q (q (q (q (q (w 0x2a0a236d0430579 0x80c85744718406 0x12166b482bc88eb 0xaf224bc20316dd) (w 0x100c15e43d987b2 0x25e10180968807 0xaf20c8c1910579 0x101c15e41b7836e)) (q (w 0x126e48882bc880f 0xaf20a2c1450579 0x80c45744ad8cd6 0x12ce52382bc8963) (w 0xaf2213c4270579 0x80c47444b79cd6 0x7a60f482bc897b 0xaf2182c3050579))) (q (q (w 0x9bc15e411b8236 0x12fe26f82bc84df 0xaf2094c2030251 0x342c15e44c38c9a) (w 0x133e3fc82bc899b 0xaf206ec0dd0579 0x80c078420f841e 0x116e22d82bc81e3)) (q (w 0xaf2268cae90579 0x9b415e40af815e 0x83610682bc84db 0xaf2212c4250579) (w 0x157415e41898312 0x137e29b82bc89af 0xaf2272c53b0579 0x38c15e44e9a09a)))) (q (q (q (w 0x99e13382bc81c7 0xaf2275cc230579 0x80c12941bd837a 0xc4618882bc84a7) (w 0xaf2070c0e10579 0xc3c15e43fb87f6 0xcee19d82bc861f 0xaf2276cc190579)) (q (w 0x30c15e4045808a 0x80e10182188187 0xaf20a0c1410579 0x92c15e41e783ce) (w 0x92e12e82bc8433 0xaf212ec4350579 0x1e415e4435888a 0xee01d82bc80f3))) (q (q (w 0xaf20c7c18f0579 0xc3415e42c38586 0x2e71d800a857b 0x1e7c186cfb506d1) (w 0xda2222c0e90046 0x1e7c22284f586b2 0x1e5c5db80e90046 0x2192222c02301d2)) (q (w 0xd6426c44f78046 0x8c07484f709ff 0x3d607480f489ef 0x21c78e831f1641) (w 0x18e42fc86730cfa 0x4fc25182cf06fa 0x55436787991f6a 0x1bcc077848705da))))) (q (q (q (q (w 0x1e9414a87a102a2 0x1e5c3c780a3088a 0x8c3c480390e26 0x50c044408781d2) (w 0x179214ac431086e 0x1a0433c867b0bde 0x1e5404382951642 0x1e2427b87a501ea)) (q (w 0x1b3c0a886f30f2e 0x1c4c3c780a302aa 0x111401180e90072 0x8c0748797176e) (w 0x8c1b3889a810f 0x28e01c80870506 0x8c2c7809f091d 0x27e14180a3054e))) (q (q (w 0x16403c8c850409 0x35aa03cc08702b2 0xe404f871d0072 0x163c033848e8147) (w 0x8c04f80a3054e 0x67c1414067810e 0x12ea033c3d500ce 0x8c039c27900e6)) (q (w 0x564039409f82b2 0x19c04380390e26 0xe42039c3690046 0xe438981590f1e) (w 0x28e0338023010e 0x1e5407784810ee9 0xbb42c5879103e6 0x1e9413c86f30f12)))) (q (q (q (w 0x1cc3cf87a10146 0x21c01180670f3a 0x1e54240812081d3 0x3a4079803b01eb) (w 0x1e3c3c480a30f4a 0x1c4c0ac82790de6 0x21c011803900ce 0x18043ca403b80e6)) (q (w 0x3cc3c887a5027e 0x1e7c01d815b15d6 0x1bcc3c7878900e6 0x19c389815904f2) (w 0xee04380230072 0x1e2051cad104a1 0x1bcc079836701ea 0x1e943c7816104f2))) (q (q (w 0x4cc3c4809f09b2 0x21c0ac80730076 0x8c03380390e26 0xec09987a1178a) (w 0x21c033871302b2 0x32a401cc0230072 0x19e07d88588077 0x110c2e0876d1545)) (q (w 0x1e64d4883280e7 0x21e39882e703fd 0x14b41c484190a91 0x3a605081bc813f) (w 0x19f431f86bb04f5 0x147207ac6390c66 0x198a045c71f0116 0x19e0a7834900ce))))))) (q (q (w 0x12d2090c2710541 0x4341d840b18162 0x4ce23c8b66821b 0xb8a09fc0391ec5) (w 0xbc4042414f88b2 0xa0425e41518a42 0x2240f984f082ab 0x22dc141859502c3)) (q (w 0x50a0cfc58f04fa 0x2e240f541bd8892 0xd4c0de82330dce 0x3141e7886b0e5a) (w 0xa0c08d85950112 0x1cbc0cf827d0072 0xc58076 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084261361771176714298),(1,3874275668825586712615),(2,1860211499386290207),(3,14698537099),(5,69823362217048873356296358),(8,98967590600843),(10,98967590600851),(12,1053922586415644778),(15,13893034119),(17,1581239),(18,14161666199),(20,123707206082674),(24,623994626066979143638536126578),(28,1581242),(29,131956429242432),(30,1099004767009914994),(34,4746653355894328151246808166744110),(35,8892321548159524642955),(36,14362820694),(37,869294244556415123),(38,87420772114478),(40,113809051181102),(41,87420772081710),(43,113809051148334),(44,113810124955694),(45,711647365468045359),(47,927820147581829167),(48,102816619585687),(49,5131957243779634189048558698709126),(50,8523382168583599734918),(51,69519101399605880581570606),(57,623994323835524239983390613619),(58,67707889606682459985420319),(60,72543592520305418281902111),(62,1085485720045691033),(65,1085496168560468083),(66,911158025053400114022767231010),(67,96723363592961477826797598),(68,14362787926),(69,8043712763525483167879),(70,4868357726708106529146168976728094),(71,8634008573885799260206),(72,127005874454574),(74,15089589791725851959306),(75,8486470661088258187311),(76,132506655056079),(78,963870386419859479),(79,8892389115898166353966),(80,132503030833198),(81,563013181447299101),(82,131952066846832),(83,1080944732324888602),(84,1823976541990764550),(85,116561924391106),(87,716158662683484206),(88,1139534415280013506),(89,15975330763532491046943),(97,129204898291758),(98,8855446063958207160366),(99,1013428127551553686),(101,1135012671697158205),(102,14362787955),(103,9335137987568378314830),(105,594281042625068497138319859827),(106,9003092098339768557768),(107,123709622419650),(108,1013431425616298014),(109,131956496031856),(110,8892371076209278074926),(111,118209782390931),(112,1085494516071702574),(113,118210050646062),(114,9298194960925039247419),(116,8892389115896488370222),(118,16175169737),(120,557137702810698346883380871215),(121,123709756555424),(122,95207520417570222393270331),(124,2535566147433517388750229428477978),(126,9298023791699646570557),(130,8117553798961654112403),(131,414381199000330266),(132,131952066846817),(134,8080606236828891242542),(136,118207701319704),(139,557139818393957665187208216715),(140,1139543211372896334),(141,87415134281774),(142,1950113618595274783),(143,9335137988668359827632),(144,76171219002316789793800307),(145,102816686727334),(146,76171219006818190397816947),(147,8043645193032022056987),(148,69521204589647310141702191),(149,977381185301667894),(150,981900727042334777),(151,100617260679225),(152,1085494515870269607),(153,72846303590546747431591995),(154,123708078547101),(156,224307083640908),(159,131955221282880),(160,9335097463416457945134),(161,127008090284239),(162,1080966727187955758),(164,1135039612953878749),(167,16980508891),(168,61147023387113378019977310188389957666),(170,69823399115041719041540143),(173,8634112178119316619424),(175,526983834202898484),(176,1040455221195456598),(178,8523364149785433104498),(181,72845750462991397850857530),(182,8302007720652993462429),(183,104881067035475740862144538),(184,1630431714076123171),(185,873790146729820294),(186,1139534415212855456),(187,873796743799586950),(188,124804368777350),(190,5111746643766496111482519551737903),(191,8302016736649750888562),(192,4612095886679771406365),(193,67707446821770997436784671),(194,8892371099301103386816),(196,1085494518286262318),(197,1080983771766440050),(198,10994750418568285085706),(199,7932937721840172687406),(200,810742502202130478),(202,1080990368836018329),(203,132506654769320),(204,16173719607),(205,10847144912192706764806),(206,100616656707630),(207,131953878057015),(208,117661637206151),(210,100616522227758),(211,127005875298350),(212,9298023808194401697969),(214,7018293148323141635529339782684731),(215,1035920284480225327),(216,8892371092703496577207),(219,1085462628623540270),(221,76170960693835118029013039),(222,127008023109785),(224,127006882013353),(225,15034073283),(226,1013428127551176734),(227,1044953324406104245),(228,1040449725315408011),(229,15052993577442018426905),(230,12765561280206010277919),(232,8486470648442263855218),(233,10994736881380184383498),(234,102815948431406),(235,95119232557102),(236,129204227498030),(238,102815813951534),(239,8633941019883402027051),(240,8671010169866900070594),(241,131956832206963),(242,777502515631912631258514415666),(243,571990564692568881429140627502),(244,8670902060382340440110),(247,1044958822299877560),(249,1794162),(250,13577844094020107509868),(251,100063209275446),(254,100617193595030),(256,15054128499942016950360),(257,8560329705974398525487),(259,1017933374835564658),(261,1080984316354281584),(262,571994192503022838055887429655),(263,596749668300000180995028615214),(264,97317987409966),(265,94019452526638),(266,13893132430),(267,96768433111086),(268,8855369480777396781102),(269,96768164479022),(270,93469629595694),(271,1859771),(272,623994626214575618077056688322),(273,126456723038272),(274,539789615453954977121853235222),(275,864788446778294319),(276,8486470661088258187378),(277,15435522103),(278,7896138818633998622766),(279,123323420671525002857250841),(280,680112267572240415),(281,1040449725315776706),(284,1085484071449395373),(285,69520097519254218824179743),(286,864792845160382511),(287,571983611118188938019704520735),(288,460568706347327129583469920321),(289,1058437182568620078),(290,69823804997472681343860919),(291,10551947470167238500377),(292,940939013525403961419945697309),(293,837770147347193902),(294,100617327632498),(295,69823399115048315239088262),(297,7600882804521855770671),(298,129204830814262),(299,69823509831548701609443443),(301,4381309994158557169832240638828570),(302,579425761341856577560853463086),(305,1012672734756945604285812719641),(307,716158662482157614),(308,8892384605699858407538),(309,121509928083591),(310,64985924732963950345469998),(311,8486434619096227373102),(312,1135039611678564467),(314,270248416054075418),(315,596753900167634689695825797179),(316,123707273224246),(319,972895731307700371),(321,15436562487),(322,8560329705972183662639),(323,9298244507667900555379),(324,981886983817388059),(335,8486511197880870289497),(336,1035951623783432392),(338,8486322022506594091054),(340,118209983733913),(342,9298140911124588765262),(343,1040455771018895529),(344,4543735157975533664551676160458777),(347,981902925864427635),(348,569508639874070957905364803631),(350,5111763977041337715664569053397038),(351,8855301948774091194399),(352,986407080079646867),(353,626470506182294753752276975662),(356,1085494518286295154),(357,554659404363947973620892442655),(358,9335137987018622599362),(360,8486326530504804843567),(361,596756920895452965011437617208),(363,747786514412194790885234630746),(365,1139542662556606645),(368,968387730009546798),(372,1013428126678778013),(373,15101255875),(377,480376957082565696043135058035),(378,7157994304219489812526),(379,569508639874070957905968783407),(381,8486479672687170011270),(384,69521536590523082264887430),(385,968387731620257906),(386,62569069307995462026018862),(387,563009333223759931),(388,8892389116449130143938),(389,139104328818854),(390,15772467382),(391,55314997849946225621712942),(392,8523220008206661992494),(393,118761685377159),(394,72544183090835354257162287),(395,35737819144217),(400,119309226369078),(401,3394610782212584628246),(402,8523359635189078581294),(403,69823804979453883109654575),(404,623994323982949556184922161210),(405,8633941004493057916954),(406,67707446821770992806273055),(407,9298203949430515875955),(408,8043645209524696244251),(409,8043748798918967836787),(410,8633913987295756763182),(413,833264898251276334),(415,968390482211733654),(416,1035945026377891954),(417,1085496718316142765),(418,1035946126090846322),(419,113812541005870),(423,8523359645636184432812),(425,67707446821770991665422367),(426,8855473107004368265330),(427,119311441690818),(428,8523328109443474677814),(429,1013428677844263113),(430,1040450275608289433),(431,7084112727590310699039),(432,76170960693801026524143647),(433,8892141388778313203742),(435,127008694264015),(436,1925234),(438,963883583378350214),(439,963857191877664907),(440,8486466158039662133442),(441,6862968009424483991598),(443,132506923409577),(444,127008694198473),(448,98967926169768),(449,7018003432872599576237763171926026),(450,118759538204838),(455,72844938747696012753780782),(457,596756922666741262641865859224),(458,1053962173263995018),(460,6825777228170817658927),(464,8892389116998886039746),(465,1049465720596250678),(466,96768164454446),(468,37782916774041237999403034),(469,606645629580995414719925280822),(470,932325396811464734),(472,932332544376094766),(473,58639691477374792870477870),(474,1085462629361762350),(475,1013428676837523613),(478,16174620718),(485,132506655064178),(488,58639654475795856079536174),(490,1925175),(492,69823768081461586374762542),(493,1085495614509203503),(495,118211795902578),(497,117112149532786),(498,98967590625448),(500,8265123232001669980187),(501,569518312498392242719450267763),(502,1013430327245922507),(503,623992510003536965385897599007),(504,1013431426891710658),(505,8302030246898340216989),(506,15976168497935576064031),(507,70730203633231648703078447),(508,4746653365566915461923491409870894),(509,1040432129908088878),(511,6715317440110234353695),(512,13614147522097668440095),(513,72846451475293346297135150),(514,8634112174271697117388),(515,6973711529760827613230),(516,64986847178267221757771932),(518,1040445325859799155),(519,1044962122311065646),(520,465519862336850895076083253388),(521,8560262133286075433112),(523,869298094256513184),(525,8634044614227690414194),(526,118211392823431),(527,8486470650642897723439),(528,569516195771272634766690508847),(529,1040432129304018990),(530,1049437680767713326),(531,70729023460508926341382190),(532,24696987749),(535,1040455772025577518),(538,4685716995400618433612464750747694),(541,8486326520609804279855),(542,16175128749),(544,134155519582361),(547,129206508937262),(549,6863013036624194723886),(550,9298167939323516395550),(552,98967590600871),(554,127007083389081),(555,14362878067),(557,1085496714423746606),(558,510089330380653642965227749402),(559,139103322177709),(560,720663361889591342),(561,1035948325181448397),(562,932345739991900206),(563,1532018),(564,69823399006943233356906543),(566,1085468126852767790),(568,1035925232282550319),(570,1085494518957391919),(571,37783175050993310903001119),(573,6936818045461833425043),(578,127008760995886),(581,8486515705333284651073),(582,9298194960925039476894),(583,14362787895),(585,72846267147485640744566978),(587,864788446711185455),(588,15237492540627860709402),(589,1040432131183132718),(590,132505648160937),(592,123709756268701),(595,1135030266232520860),(596,131957033328807),(598,8523413676186322133038),(599,1085494515870302376),(600,1053939631060500527),(601,8892380096052782686254),(603,1040432681274720302),(606,8523413693780991590447),(607,579424551788757579237524848686),(608,15436636275),(609,581901641900173301612312313902),(610,14362820723),(611,1062978720112394410),(612,15705333875),(613,15705358563),(614,968361341394935854),(615,8523238035799512604718),(616,7158178967747667476526),(617,127557778727065),(618,123708749922464),(619,1040449725315407918),(620,2072690),(622,1013429777355882610),(623,932341891499909166),(624,8634004010904221769771),(626,5801308951070280178505419569807406),(627,1040449725315776659),(628,7637668199130117226542),(629,8633913987296629211182),(630,132506990256174),(634,8671010159969349058614),(637,8302030246898272804978),(639,9335092946622892916790),(640,37783175050993310567456799),(643,8486511148949247336539),(647,14362820711),(649,100063880560694),(650,8043618185727237677083),(654,932332544376094855),(660,126458938466486),(661,134705409581170),(673,508966138500620348),(679,8855301948774091194429),(684,1053962174002225353),(687,16443531378),(689,15235178610),(690,134705409843314),(692,134704335839346),(695,1135035763589070963),(696,557139818689132599111352303772),(697,16443416690),(700,4317051569788667977746),(701,8043753311868605218931),(703,828762947421626482),(708,842260551895662620),(717,139104395919438),(726,8523377665534265466995),(730,8523233532200489115763),(736,981902930159935603),(742,100617461899411),(743,1139543208419901470),(744,132505044328562),(746,76171219006820939109875827),(748,1135039611745673331),(749,1597518),(756,623992509044486440081238220847),(758,76170812975723905808867375),(761,3449113),(762,7084261361771176714269),(763,126458401448087),(765,65289927034732198289334346),(766,8486488680436113793171),(771,128658297241706),(772,1085494516071702642),(774,113810125013131),(780,11031603344631304355874),(783,481918149437284378),(789,1035945575932575944),(790,1035945575932559499),(793,3383611),(797,6863013045421294633075),(807,1135039612953886923),(809,711649014735487006),(812,16175128771),(813,9298212941231439978587),(816,972895731106177177),(817,1035908187906162790),(822,37782510941175713746083866),(831,1080944184179867760),(833,76171182108823694370996339),(840,8560329705974532849870),(851,1135034664279015539),(854,118209782366361),(855,1013423729370775712),(860,1135034112643768435),(862,1099010265910542536),(863,932345738851205255),(865,3383659),(866,15436791923),(869,117658214096924),(870,126457662562382),(884,7785363769252576936051),(893,8597218685024632193230),(903,569518312461471699435135221875),(914,8597025012095827361942),(919,2072631),(923,819735405792378934),(925,837749804301860922),(926,864771402066083904),(927,1878069771875614780),(928,4612122917624927969311),(930,927821796849270862),(932,972895727683526770),(934,981864992377716826),(946,100617260572822),(948,544759813907237043329574289551),(957,127008089907353),(958,968380033428308121),(960,127008761307337),(962,1139543212379799721),(969,131954281717937),(996,1135034661795692659),(1000,986407080079573106),(1014,123617277192009961460531234),(1021,68010046828697926813081626),(1022,824250001945419890),(1036,6369256037378551627566080588136495),(1037,1925207),(1071,1013429777086955635),(1074,16980426934),(1076,123709488111775),(1079,3383583),(1082,13892935819),(1084,4612194984015260295197),(1088,35737886253078),(1089,7932816104309470052406),(1092,3383599),(1093,8486484160886587252763),(1098,292766964282376230),(1100,127008023109834),(1105,13892804747),(1106,3547423),(1108,508966138500472874),(1112,2482463),(1114,968375087236645023),(1115,131956429242426),(1116,55617339620467223978008607),(1118,157236270161951),(1122,968374535870169230),(1132,35738154688534),(1133,34458075608699324796076050),(1135,963850593868234838),(1138,436899747295928380),(1141,4612208489316584267836),(1142,4612194984015327404092),(1143,3383643),(1144,3579082731499056414794),(1145,2842939),(1146,3416379),(1149,1134987379708313724),(1151,72539681625894415052931112),(1154,35737886384166),(1161,3416445),(1162,3514655),(1163,134154848501913),(1170,7932924192900087103622),(1171,842260551895662682),(1178,35738154819622),(1181,9335137992516784636088),(1182,127008023109774),(1186,139104395829424),(1189,8043465012764586795031),(1190,113813211955339),(1191,1035945575462789254),(1199,15503745190),(1204,25841073643542),(1205,9334975834338937225364),(1214,3481969),(1215,1135030266030686301),(1219,129204093018158),(1221,118211392684167),(1223,1695939),(1224,4612208495362153349176),(1228,113809588076679),(1229,226503757889592),(1230,292766965087748122),(1234,1360145915297783846),(1238,35738154819626),(1239,562985691509022762),(1243,8855419042361449373723),(1245,67706930164301651246252182),(1247,175930249584699),(1256,16107962574),(1257,35737886253082),(1264,85222285762590),(1266,1013416029702013078),(1268,14020088508102268911676),(1273,131954280882240),(1278,118211594215559),(1289,134155922235561),(1290,4612095881731566403615),(1297,25841342079002),(1302,15101255840),(1307,119310837670039),(1310,8597223194671707512982),(1312,9298140883638609731611),(1323,123709488251030),(1326,16175128752),(1327,127558047432916),(1332,4612122917624928018491),(1335,1040449725517127830),(1339,129206509478086),(1341,132506655146182),(1342,1085494518957400233),(1348,932332544376094859),(1350,101714959540255),(1361,15101296855),(1363,126458199769116),(1366,37222278570141407825091914341341610124),(1367,7896044216647773003834),(1368,116010826260627),(1371,127008761110697),(1374,107214665932886),(1375,134156593717464),(1376,9335137988668561154249),(1378,1080992019110232231),(1385,16175169767),(1389,1035947225669820618),(1390,9298240005718076661856),(1399,824246153117778035),(1403,4888640139939716502281388394299568),(1405,824246703410593939),(1406,940939013525403965817992208413),(1407,157234122448925),(1413,1053955570086527073),(1421,127008761258150),(1427,111230473644551597720403998),(1430,117660630016064),(1431,1040450275608092807),(1441,1040450275608289415),(1451,139103791669429),(1455,842273746773524627),(1459,8892371043767577747515),(1464,8892366595152055836879),(1465,126454441336862),(1467,123709488210123),(1473,127555631227030),(1476,1040451924875927757),(1477,1044962122311327951),(1478,562985691508891674),(1479,118761551495349),(1481,1139542662556877013),(1497,12765561280206010277917),(1500,123159128227894),(1506,113261912399926),(1509,131956429209654),(1515,3947895998738931843119),(1516,35738154688538),(1517,562985691508981786),(1522,819754099772031030),(1534,6899902026121131114550),(1539,94905289007702009469853725),(1542,131956429013022),(1550,292766965087682586),(1551,131955758317654),(1555,8486470663288824971398),(1563,7600923336363443945494),(1570,1040455773166624934),(1579,1044962121573064870),(1584,123157785485370),(1587,6752224487990373728342),(1589,7158165463547197513866),(1590,35737886384170),(1591,9298244509316563935374),(1592,132506655146150),(1601,1035947225669755014),(1603,131955221282874),(1604,1080987069697228864),(1612,15436791990),(1619,131956832125040),(1620,131956429291584),(1628,837768498281513018),(1633,113262180704314),(1634,113260301787166),(1635,810742502202261534),(1637,131955221053470),(1639,113262583488576),(1646,123159128309824),(1647,7084391984856363483200),(1648,8523413693231168536710),(1653,123159128260666),(1656,138552290541665),(1674,7932924197847889428614),(1676,8523413693780991615123),(1682,391839008923312153),(1687,1008886590141939825),(1688,13826023521),(1689,37782879876059936313434141),(1690,1135028616763613340),(1691,9298172442926029996188),(1705,113260301656094),(1720,4746653366473757432138642799214726),(1726,134704335896755),(1746,8597218683924583137414),(1747,4746653365566915461945481910894726),(1754,1008925627905581208),(1783,126457662546022),(1788,8043618171438351753274),(1813,8855306451275012636719),(1821,124806650757288),(1832,7121285483450149871763),(1844,968375087236792467),(1848,117658348314654),(1853,86869069873182),(1856,11585037196439035723823),(1857,124806986391724),(1860,8486484144393913065499),(1865,1035908187906162803),(1868,126456051949622),(1874,126456320385082),(1877,8633913996085943459883),(1880,7896044219949998620695),(1882,1035926881885814886),(1883,126458870521952),(1886,481935191867514911),(1891,24160051239),(1898,100063209406518),(1901,1013416029702013070),(1905,25841342078998),(1907,132506654843053),(1909,6863017558368784269427),(1910,131956429471830),(1913,8523413693231168536719),(1916,2398346976348290105366),(1917,134156593717432),(1926,7158178974346951868550),(1927,123157516910679),(1932,563008781655957551),(1936,28789956634),(1939,409863304178499615),(1942,4317051569790614159411),(1945,4612167939325604323375),(1949,157788307726395),(1950,1049438776252481590),(1970,1585335794821455960),(1976,8043708243427744768027),(1979,132506655064248),(1984,76171181577315914944430106),(1987,4612122917624860860447),(1997,1135020364117450849),(2000,9298212975316300472413),(2003,76168156288769828441153566),(2004,139104396042445),(2006,83016282325023),(2010,15436529779),(2012,10552591572333919191146),(2016,8855491099955487432747),(2017,10552672637127211860092),(2018,4612167953620597465117),(2019,128658296430698),(2022,70730425570672415227732015),(2024,76170369974642956996829215),(2025,126458199785502),(2026,126458468679770),(2043,138553901891708),(2045,9298240005716868702286),(2046,911200040096166714914433204321),(2051,9298212957725321977899),(2056,72544183234950541930258463),(2059,9298140900131283918875),(2061,932353985121140783),(2062,131955757572208),(2065,126457662562401),(2067,69521277890198554091577375),(2073,131956831314032),(2075,138553901154419),(2077,968376736571383955),(2088,752136875925692458),(2089,8707921669663512699020),(2090,8080642278820653785222),(2106,11585361481450796834863),(2114,4462655056206179551408873255616652),(2125,8634116679520659103951),(2126,131955221250102),(2129,8560262096446395260988),(2132,9298244509316899504322),(2139,8855279415932480438384),(2142,101716033282095),(2143,1040432130646196270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577180 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b745c483e90561 0x67c01c81bd0466 0xcb439788450fd6 0x22408d822b0e46) (w 0x9f401c80c51e1e 0x31601d819f0b1e 0x55437583170e61 0x163c7cd827d037a)) (q (w 0x31401d82830e5e 0x46e13e85950112 0x1cac5c482471061 0x6f40aa82330dca) (w 0x21bc58587f504fa 0x46c4df8f330c7e 0x163c13e85950112 0xf54062803b033e))) (q (q (w 0x3ccc431411b8506 0x1cbc0cf811b10d6 0x46e1ea80c50076 0x46c41f8f331089) (w 0x1cbc0cf83d5018a 0x58411540c58076 0x67c2c7827d0b2a 0x2bc03340c5818a)) (q (w 0x2be050823880cf 0x1e9a08dc4632151 0x55606280390332 0x112412081f30f61) (w 0x29740c481618862 0x66404487c10f66 0xa0c397827d0b2a 0x67e2c78155018a)))) (q (q (q (w 0x6fc2b286610589 0x29747bb8abf0592 0x2641a9871502c2 0x66404487c10f66) (w 0x13240aa80390b2a 0x1cbc062819f08ea 0x5561ea827d0506 0x9f40a48aa3091d)) (q (w 0x31414183d50e5e 0x5cc63840c582aa 0x1e4c187415582f2 0x13a40d2846506e6) (w 0xec402c803901f6 0x5860628bca81f7 0x108a07dc26701f5 0x21d419a417983d2))) (q (q (w 0x69c0cfd0bf0333 0x11602282a483d3 0xbd20f5c479060d 0x16400383d1021a) (w 0x78c1b4410d868e 0x81626f842683ff 0x10ac5628d7d0b4d 0xad405a84490532)) (q (w 0x1414183422b8d5a 0x26dc23c866d17b6 0x1f5c431883310d6 0x9066068039079e) (w 0x4e477c80950221 0xa7415a839d08fa 0xfa417388b9060e 0x20e44148add108a))))) (q (q (q (q (w 0x22dc12087cd0e9e 0x106c17a802b181a 0x7cc10a84d90072 0x5840f181ff003e) (w 0x78c26c81f3091a 0x44620d848c812b 0x4e60288d2f0431 0x2540f981ff0222)) (q (w 0x78c0b0801f09b2 0x1e9429081ea812b 0x7cc3ca84d91daa 0x1e2c3c487a10f2e) (w 0x4460f180c50072 0x3ec2ac822b02d1 0x16401c80c10296 0x3ee1b4801f021a))) (q (q (w 0x5a42b984a52109 0x940568291007a 0xe2c1d881a9043a 0x1184102803f0066) (w 0xee41fc800f1146 0xda4265820701f6 0x44400f84d9021a 0xe40f1809500b2)) (q (w 0x132462284c4804b 0xe0415584348067 0x92c85f821b130e 0x29ba01ec1a712be) (w 0x22040498eb10dd2 0x2ec51e40958e2a 0x130c622824f18ae 0x3ee0d3895f003e)))) (q (q (q (w 0x2444408f271295 0x3ec02485bb181a 0x10d414e82b5012a 0x24400f803d00a2) (w 0x940b081a712be 0x940b081a70066 0xcc26b84c48067 0x43d84033804a)) (q (w 0x67a000c0390f82 0x940b081a706d2 0x2a3424d40fb8066 0x303409c824d096e) (w 0xcc048801f01f6 0x87207dc02502c2 0x3ec088c0590332 0xcc0b081a706d2))) (q (q (w 0x9fc3414025804a 0x3a4c36284430b82 0x30c2d785bb088e 0xce1b48025061a) (w 0x1e942408521060d 0x3ee0f984d90f2a 0x9e43cf86f31f6a 0xe43c587890f42)) (q (w 0x4e60198025018a 0x253a0a5c0d708bd 0xee40a5834b16ee 0x9416d81910776) (w 0x52e10a8033011e 0x66605d83e714ad 0xee41f6846b0969 0x92c019814b0ade)))))) (q (q (q (q (q (w 0x1704058414b804a 0x1b14058c2eb0886 0x3a4a0cfc0250b62 0x66436241eb80a2) (w 0x52c0cf856f03d6 0xcc09c808f004a 0x2ac43a81168297 0xd541ad82f5096a)) (q (w 0xcc04784430836 0x85401281390296 0x6666d383ba822f 0x7cc26c81170919) (w 0x4bc50a41178296 0x1cf40bb8173033f 0x1d341d6873b11f6 0x23c01c82eb0836))) (q (q (w 0x123402881f309b2 0x136401981f3022e 0x45e01281390296 0xc0c060860d09d1) (w 0x369414781ee83d7 0xfc1c583b1043a 0x7ac1dc83f91146 0x45c02c8347021a)) (q (w 0x9409c808f0296 0x3bc12d40338066 0x16bc19087950f4a 0x78402483690b76) (w 0x1e2401c878b0066 0x9413c86f30f1e 0xd64019403f818a 0xfc3cf80fb018a)))) (q (q (q (w 0x1e243d082790de6 0x9406280390f16 0x4f445e894a807f 0x69c4af83b681f7) (w 0x45c82980d6822f 0x1bb410b81f903f6 0x1c846638afd03b2 0x244c7e180fb01b2)) (q (w 0x1904437863311de 0xaac04a831b0c7e 0x14421a829d056a 0x16ec1b4803d0496) (w 0x16bc061809106f2 0x257c01281e10092 0xf6019803f034e 0xcc01e805902f1))) (q (q (w 0x58c25d403d807e 0x10d415a859f076e 0x13240f4840f00a2 0x23c0d3895f0072) (w 0x941bc803f007a 0x1dec0c840958066 0xdbc0eb802908a6 0x69c21190bf066a)) (q (w 0x3c9c14e84b68053 0x24441b88fb049a 0x93410688d88187 0x30c11f82e70e9a) (w 0x99406840c38122 0xedc0af86c70862 0xa7415a80930b8e 0x17cc1e686ed08fa))))) (q (q (q (q (w 0xc1c25b849b1226 0x190432185f505ce 0x1c843988521049a 0x1cac39683ad010e) (w 0x401480510186 0x12404a81f309b2 0x9401c836706f2 0xcc0d3895f0122)) (q (w 0x44401f803d011e 0xcc01f81a7007a 0xb9c2808254804b 0x1e2438985af0f4a) (w 0x3143cb80390f16 0xdec1b8403386d2 0xaec2c38181122e 0x2f943ca8d350956))) (q (q (w 0x1e243c580e90b76 0x12d41de85af0f4a 0x35c25d81630de6 0x9401c809f0f1e) (w 0xce062803304f2 0x11e485184b30849 0xb9c1908059004a 0x31401c878b0f12)) (q (w 0x22c28d82a4807b 0xf43cb82790772 0xda43d2879501d2 0xcc02c85af0b76) (w 0xda2019c025018a 0x1e2c01285af057a 0xcc06287890072 0xf60628e988067)))) (q (q (q (w 0x1e945c681f30a29 0xe43c5803d09b2 0x11201ec0c50f12 0x16464c82e110ea) (w 0x31401e871304de 0xfe206803d8066 0x4cc0fb404589b2 0x1e2c01280450f4a)) (q (w 0x31401f803d0f12 0x114c10740458072 0x5241e5864f0972 0x1e5c13c854b09b2) (w 0x9429f8f3d008a 0xf426d8033018a 0xdec0c04033807e 0xf613c83b90de6))) (q (q (w 0x9c41ab8b8f0155 0x173455788f0807f 0xee41eb873b06f6 0xaac01f8049088e) (w 0x92c04f801f0806 0x16ec3d884790f56 0xcc2d787c1004a 0xd5c13f80aa808b)) (q (w 0x173465c408784e2 0x144447884ed155e 0x16ec3d8847906f6 0xdc2045c5af0f82) (w 0xf5c0458adb0bb2 0x14439d80870092 0x1eac3d987b1008a 0x92c04f85af003e))))))) (q (q (q (q (q (q (w 0x11601980250b76 0x168c2d4840b0155 0xee42888da501da 0x85420182ab007e) (w 0x22e04f85af003e 0x5cc47d819f0e99 0x21c1d6873d02ee 0x1f9a04ac051003e)) (q (w 0x1f14400871b08ee 0x9401c80948187 0x30c04ac4c50066 0x16ec04f85af0072) (w 0x94019824b0116 0x1fac04a40d1808a 0x27c2d7804501a2 0xcc125808b0b76))) (q (q (w 0x15c40554045804a 0x13542ec84b5076e 0x27c02285db01ae 0x941d780390b5e) (w 0x23c17d40458066 0xe2c06f8924812b 0x2bc1dc85f70322 0x254166843f0776)) (q (w 0x101204ac08f004a 0x9401c80cf0b62 0xbca04fc045075e 0x25142a282110b3e) (w 0x254028809f0a62 0xcc1258045011e 0xebc0128039019e 0x23c749409f8982)))) (q (q (q (w 0x11404f856f000e 0x21c362408f8066 0x2bc06f80148157 0x23c05583510236) (w 0x11404f856f0496 0xebc2ed8033004a 0x15bc04a859a808b 0x7c125810d0116)) (q (w 0xebc0228059068e 0x812022c033004a 0x9423680110142 0x66420d82f480b3) (w 0x3cec47d408b842a 0xe4272873b0e7a 0xf8c1a0408f89b2 0x2bc1de8014812b))) (q (q (w 0x9a400b824d012a 0x22c047836903e6 0xda40f9826900b2 0xcc0128045003e) (w 0x13240508342808b 0x3841258c71095e 0xcc02281a7004a 0x31c421e8e8280b3)) (q (w 0x1140d3805901ba 0xae2012c0250066 0x30446282d100fe 0x2dc12682d08067) (w 0x16601c81de808b 0xc0c060860d1105 0x24f402a89248117 0x23e060841b0392))))) (q (q (q (q (w 0x25606284f50619 0x13fc06288650f49 0x2543cf8f190f4a 0x31401c87890f16) (w 0x3d41674095804a 0xe4111409f88f2 0x20bc23b88608157 0x2dcc75b85bb0b16)) (q (w 0xda475280ab0b5e 0xe3444c84c481a3 0x30c3f540d981a2 0x30c53b82328187) (w 0xe42c6804906ca 0x22dc06c85af01a2 0x1cc36240c386d2 0xda406185bb0b5e))) (q (q (w 0x3661b384c481a3 0x30e1b480c301a2 0x53c7e3858b0bd9 0x34606180250156) (w 0x3a67e3858b204d 0x34475280250186 0x3b60f980d196e6 0x1ac0e688f31031)) (q (w 0xe43e587a700da 0x1c447a881880d7 0x1ac09b83230bfe 0xe43e583310f4e) (w 0x22dc1e78fcc80d7 0x1b601280c301da 0x23ac1e488ef0705 0xb9c01580f70c7e)))) (q (q (q (w 0x647d08831137e 0x92038c83f10ce 0x1b480840fb9fa2 0x30c01280ed116e) (w 0x22c44d2406d981a 0x311419881930276 0x942648b2d048a 0xe43ea87c50f4e)) (q (w 0x44675e87ca821b 0x1e9c3ea810d03e6 0x9406180950072 0x97c0a8410d80da) (w 0x95c007805a822f 0x245409e809300ca 0x24f40c982090c4a 0x13242c68049188a))) (q (q (w 0x30c0368025003e 0x46e26c805b812a 0x73c5118f19202d 0x7c1d78071026f) (w 0x318408d81f3004a 0x254061810d00b6 0x4e61f7883e80e3 0x1c40b28049026e)) (q (w 0x254630811b03e6 0x43403680250186 0x1c03c407180b6 0x26dc05340798f7a) (w 0x21ac03c867f0416 0x43402d807109b2 0x177202dc095003e 0x22a416f851f2136)))))) (q (q (q (q (q (w 0x64c2778599112a 0x31145c58143048a 0x136438d84c91ce2 0x1cac78c81cf0e62) (w 0x16c38a87170e5a 0x30c04a803900da 0x30c7dc405b804a 0x16c06c80d080db)) (q (w 0xfcc06583a880e3 0x123422184b508e6 0x1643ed83310a42 0x1e9c3e287d70faa) (w 0x1c426c80250072 0x1e607680c300b6 0x3074320873f200d 0x32c14483290632))) (q (q (w 0x1af423983f30aea 0x110c175835b096a 0x136424680250072 0x3b4061805b00e2) (w 0x1364000407980f2 0x1e40f983670092 0x1f52000c05b00e2 0x9401c805b8222)) (q (w 0x403881f30186 0x29e1b0802480f3 0x1b603881f300d9 0xe6c12c83fd02bd) (w 0x3a045eb850b0b8e 0x1b40e7852111da 0x21bc31986c31226 0xb9c4df863f0c82)))) (q (q (q (w 0x7cc06184d9014e 0x9403c800100e2 0x3f044db8f8080db 0x7cc000807900da) (w 0x94061807109b2 0x1b64d787308003 0x73c038807989b2 0x438a87170e56)) (q (w 0x601280c30072 0x20ba038c5af206d 0xb9c2c5883d0a02 0x16ec75280710156) (w 0x3a942d880e880e3 0x412053c071004a 0x21c1c3823b04ee 0x1ee443087d30cc6))) (q (q (w 0xe4003858b0d8a 0x44c78095003e 0xb9c04f40c3814e 0x222c41e882f039e) (w 0x162c7e387b910c2 0x1c405380c30156 0x2642624071804a 0xda4038c00100e2)) (q (w 0xf7c146842a813f 0xd5c2b985a5068a 0xaa455640a7a152 0x8e402381a9094e) (w 0x1a047b2843102d6 0x228c1dc80b3005e 0x1cec05383510716 0x1f043d8848d0836))))) (q (q (q (q (w 0x1ce43da87a70f66 0x7cc134801f0072 0x1c4012898f09b2 0x11e04a8001013e) (w 0x1ac3a088db020d 0x1f3419887cb08f2 0xd841cb84150f9e 0x7cc02380e5014e)) (q (w 0x1c426c809f131e 0xe401280950002 0xcac0e7827480d7 0x3dc1fb40a785ce) (w 0xd8403582e7014e 0x136404f81f3008e 0x11e03880250072 0x1ecc3e0835f0f61))) (q (q (w 0x193c1dc406b8072 0x1ac07d8138813f 0x1f347c387ca814f 0x4e40e780a7135e) (w 0xda40f984d900d6 0x1c402380990092 0x11e00080250072 0x1c61b4806b96e6)) (q (w 0x1cac0e7806b00f1 0x1c5c38a802500e2 0x39c2035c0470072 0x4cc39840718132) (w 0x1c40f984d90e42 0x1c5438b872300d6 0x11e0008039008e 0x2dc424981190bb1)))) (q (q (q (w 0xabc113406b875e 0x10f41848a5d0992 0x1e64c7806b00e3 0x33c0588c832035) (w 0xedc38240a7875e 0x218422182710146 0x3a942c586c5105e 0x1e44c7801f014e)) (q (w 0x9404a8001008e 0x25401c80710072 0x40238025131e 0x32c1448bd880e3) (w 0x1234221835b076e 0xda411080390f4e 0x263c03884d9008e 0x187c19540798002))) (q (q (w 0xd6c1db80cb0512 0x88403c80e50886 0x263c01c84d906d2 0x1c40008047004a) (w 0x29f42af8a1280f3 0x10f430480a7895e 0x404a807100f2 0x1c40e28fd280e3)) (q (w 0x3e9c3954079808e 0x1e421e83090b9e 0x11c03887150e2e 0x4012898f0072) (w 0x1e7c78c85128003 0x31401c878b0f12 0x11e0ff81e3004a 0x1ec407e84790651)))))))) (q (q (q (q (q (q (q (w 0x13c0038049118a 0x1ecc3e0873b0b22 0x7c00080390f72 0x78c0ff804709b2) (w 0x3f411b899c80e3 0x30446282d101ce 0x17a4000804f0076 0x7fc0f184d900e2)) (q (w 0xe40128047003e 0xb9c28388ec80f3 0x181c7fb8fd50b22 0x1c03c8049194e) (w 0x9401c80710bd2 0x7fc02384d9003e 0x7c022803b03c6 0x401281e3008e))) (q (q (w 0x11c2068368808f 0xa744828ca880e3 0xccc3748ab10326 0xd94060806514de) (w 0x9401c858d0092 0x1c400f8001008e 0x304537406586d2 0x124060825680e3)) (q (w 0x11c26c85b10b1a 0x1cea03cc00102c2 0xca2055c0390bd2 0x149447f40b18196) (w 0x10cc0d98261073e 0x22545eb830711d6 0x218c23c82e714d2 0x1ef4419886b1f82)))) (q (q (q (w 0x1240038025079e 0x11fc23e80028187 0xb9c44a83070a86 0x20fc4148845039e) (w 0x30c3d9884115ba 0x13c003893d0076 0x406280790156 0x94032804709b6)) (q (w 0x201dc161003e 0x18c0b440798212 0x139c68c8e69116a 0x3c00b801f037a) (w 0x136426484c5156e 0x58403280470072 0xea031c0010076 0x3464558407980f2))) (q (q (w 0x1c604780710992 0x163417383990afd 0x1ecc3e6883f108a 0x18c038804900f2) (w 0x11c03281610076 0xee00080250072 0xc343d2813304a9 0x1e2401c878b0b5e)) (q (w 0xc8426c4047818a 0x18e06283af0b36 0x3aac03189af0f49 0x1e2c3c48797008e) (w 0xec01280c50072 0x152424b84c6808f 0x21c1c4852d06ee 0x2640608abd0572))))) (q (q (q (q (w 0x7c0128039082a 0x131400083690b5e 0x18e023803b06d2 0x5a44b581fd044d) (w 0x10ec03b807f128a 0xae41688421067e 0xe406082a9087e 0xebc2cd801f004a)) (q (w 0x31aa032c00109b2 0x18b42388db5056a 0x1944c7811f080a 0x2b04031801f004a) (w 0x42d883af0b36 0x4c2032c03b008e 0x13cc6388ab716ae 0xec26c84c900ca))) (q (q (w 0x5a2032c063008e 0x2bec0438769092a 0x415468a8abd0842 0x105406082a90066) (w 0x400f80250072 0x11c2b786c5000e 0xce03180650076 0x297403bc43d044d)) (q (w 0x13240198079956e 0xec02380250072 0x7c045403380c6 0x1644316866280ff) (w 0x1fc02485d1003e 0x401d80470066 0x40128045018a 0x1160198047003e)))) (q (q (q (w 0x27a045c65902a9 0x18c00f808b009e 0x13cc023800100ca 0x4c2032c03b008a) (w 0x1942bf87fd0566 0xcc0f98269008a 0x18c02380010076 0x304210842a8067)) (q (w 0x3ed400f86c50886 0xee0198001004a 0xd6c06a404586d2 0x1e7c1d58c990a52) (w 0xe43c587890f42 0x11401d8033018a 0xb442b480d4808f 0x110c060835b14ae))) (q (q (w 0x12240014063803e 0xc1c44a8705073a 0xb9c0e781350a86 0x1ee43f887d30a42) (w 0x181c65385911fee 0x11c26c80630092 0x31401c803b008a 0x1160198001004a)) (q (w 0x1cdc3d2804f0079 0x10743a4859b0f2a 0x1e2464c852903e6 0xebc06280390f16) (w 0xec02280330002 0x11c42cf8c6a807b 0x35c457b864f096a 0x174403f862b0c5a)))))) (q (q (q (q (q (w 0x7c26c836903e6 0x1142ed803b007a 0x401283af018a 0xcc06c803b8066) (w 0x49c24083a8807b 0x4d429086f70196 0x1f6c3ea80590f96 0xe43d387c50fae)) (q (w 0x2c2022c001004a 0x1eac3e081351bf2 0x7cc1b484d90072 0x11e0198001007a) (w 0x11fc23e80031129 0x14844f481cf0a86 0x16638687010e0e 0x948038a411839))) (q (q (w 0x11c1b481f3008a 0xcc01e84d90196 0xf4c79640638072 0x79432d8bb30b92) (w 0xb5c14940659062 0x3a04124829d046e 0x164031806517ae 0x222431988ef1226)) (q (w 0x31418c863f0c82 0xd9c02484db004a 0x11c1b481f3008a 0x25426c81350196) (w 0xcc01d803d0002 0x3bc5ed40598072 0x21ac41987091f82 0x114012813500b2)))) (q (q (q (w 0x426c836903e6 0x60238033007a 0x43fa8f191001 0xda40f98045008e) (w 0xcc012803d09b2 0x6e42af8c708003 0xf411e82271df6 0xec000843d14ba)) (q (w 0x80a000c0250072 0x44e8402589f2 0x17f482a826c8067 0x18ec0d3870f0182) (w 0xee000818f0182 0xf600084e10f59 0xe43d68f7108ba 0x158c77940458002))) (q (q (w 0x11e0d384230936 0x14c02cc2ab0675 0x18e33183b3034a 0x126c029804d02ed) (w 0x41d414940658846 0x18fc14e81930c66 0x73c18c8bd7112a 0x401c8cce80ff)) (q (w 0x2560008c86811f 0xe9410d80530cfd 0x409f409f814a 0x2ae05e844a814b) (w 0x2c6019800109b9 0x4272061c4cd1a29 0x2a8a067c001018a 0x162c36287d30916))))) (q (q (q (q (w 0x3460f980330072 0x15ec37d837507d5 0x218414e8b930b52 0x222c2218b8d13a6) (w 0x42c586c50f72 0x136407240d58066 0x29406a80b081b3 0x35404a80d901a2)) (q (w 0x62a04ac0a501a2 0x2543948fd30b16 0x18ea04ac00101a2 0x25c199870f004e) (w 0x1372052c0010182 0x12422180c10fa2 0x346000858b0b22 0x37ba052c0a50d89))) (q (q (w 0xcc067809501a2 0xcc068885d0002 0x11204ac095019e 0x28c3d24045878e) (w 0x33e2dd85af0f2a 0x1e2413c83ff0e25 0x35606280390f16 0xf1c61b40d98066)) (q (w 0x401c81e70126 0x110c1c28eeb053a 0x69c019858d0092 0x2c2072c09501b2) (w 0x3a607280b183e6 0x1742af844106dd 0x11c014801d1de6 0x69c072836901d2)))) (q (q (q (w 0xcc04a800101b2 0x28b406981628053 0x1634024844306ba 0x35404a80010072) (w 0x7cc26e40478066 0x11c058405d8002 0xfc422a81628163 0xe425d84b50922)) (q (w 0x36601980d5012a 0x401e8d250dad 0x114c66280e5878e 0x2c4024800101b2) (w 0xcc014804706d2 0x1e9c02d871681d3 0x11c1b480450072 0x5b202dc0e90052))) (q (q (w 0x1c72076c45502ba 0x16c07680e5011a 0x2c402484d90376 0xcc06a836901d2) (w 0x40148095008e 0x3940008cc480b7 0x1241b4805b08a6 0xcc01480470162)) (q (w 0x18ec118886a8053 0xe43eb81f30b62 0x69c39680db0f7a 0xcc06280290f42) (w 0x1fec4314047812a 0x8fc43585af0616 0x69c0238833136e 0x3143d08033012a))))))) (q (q (q (q (q (q (w 0x20443de80390fae 0x11e014872d0002 0x3b8a02dc3f11545 0x163404d83691f82) (w 0x110c22980490dce 0xa4023872d0066 0x16b41db82be808f 0x218c1b4858d0092)) (q (w 0x36441989b70ff6 0xa4408872d008e 0xcc04a80010072 0x12141d184128053) (w 0x1e2437980cf0992 0x11e00080c50072 0x3040d386e914ad 0x28b40ab8153008e))) (q (q (w 0x1242218029012a 0x2f12023c0330b1a 0x297a046c001018a 0x10b431d83dd0952) (w 0xb0404680c114ae 0xcc2c680490886 0x17c633409b8052 0x295c42f800f0102)) (q (w 0x11c04d808d0182 0x16340248443165e 0xa401980950002 0x16204dc1f3008f) (w 0x158c25f84b7009a 0x19405e80c119c2 0x404681a70622 0x4d4014405986d2)))) (q (q (q (w 0x16404780450066 0x254023809b06d2 0x13ac02040458052 0x90c1c081f904ba) (w 0x19fc1ec800b009a 0x27c05e80c10f26 0x401c81a700ca 0x1e8401980db012a)) (q (w 0x2e01480c5008a 0x12842dd854f0629 0xa401c87d70066 0x295a023c00b008a) (w 0x163442f80490182 0x26b409a854e809b 0x11c02683691f82 0x1e843eb80db0016))) (q (q (w 0x31401c8029008a 0xb9c400400b8066 0x1fd42c6807f09b2 0x10bc17580491036) (w 0xcdc3c787c50f56 0xcc04a800b067a 0x354a005c0c50072 0xaa428740298002)) (q (w 0x31401c878b0fa6 0x1e5c16581f28067 0x31401c818300ea 0xce01980458002) (w 0x3264023c1f302fd 0x4062879d0b16 0x1660f9848c809b 0xad449d82a90d8a))))) (q (q (q (q (w 0xcc229800b009a 0x1f409482988067 0x3372026c2b50892 0x114032c0390002) (w 0x127c27e86a6808b 0x455182a109f6 0x3ca03ac4430016 0x1f603a803902c6)) (q (w 0x28c430816302e9 0x1f441780750e0a 0xcc01c858b0f72 0x42218047008a) (w 0x136402c4033808a 0xa4019c0330d8a 0x1c8c2c5805c8053 0xa601987290052))) (q (q (w 0x3f4a023c4390af1 0x38ea014c0330052 0x2443c5403388b6 0xb0a02cc0c50072) (w 0x13cc06280390282 0xcc26440758016 0x103c07081a70496 0x1f61df822e8067)) (q (w 0x2c06282bd0f11 0x13cc019807500b2 0xa744cd40338016 0xb9457f8f7710de) (w 0x1e2413c86f30642 0x2c06280390f16 0x2b4c29984ae80b3 0x2d5c7d480d7093a)))) (q (q (q (w 0x494551407589e6 0x2c022805900ea 0x9e202cc4c50052 0xef40b184af0c12) (w 0x114c21e80c50072 0x35c56983a70972 0x89203fc00b0796 0x7cc75587a505ce)) (q (w 0x1e2c3c48279013a 0xa5a046c0c50072 0x6e40e0852b146e 0x18241a784af1df6) (w 0x1a4426c807f011a 0xf2c22184530742 0x11402c843d0a96 0x2c01484f30002))) (q (q (w 0x16621e85ce808b 0x4144638407f8016 0xb9c39584c9039e 0x16ec226408d8e62) (w 0x494551873116ce 0xcc03f8e71011a 0x1c5c38a80290016 0x297203fc0450072)) (q (w 0x1b2046c60906c6 0x39ec04681cf00b2 0x1c4c38a871700fe 0x31401c8029008a) (w 0x3145dc40298016 0x2bc00a40458002 0x309c06f83e1002b 0xcc00080c10076)))))) (q (q (q (q (q (w 0x4d402280ab0496 0xcc36280290016 0xa409a804480b3 0x9cc3bd819680db) (w 0x3141908f77157e 0x2e0c0cb407f8016 0xae431d84f30346 0x4129800b0182)) (q (w 0x164014806d098a 0x53408080a4811b 0x2342da80bd05ee 0x402c806d04a6) (w 0xcc7da40598052 0xaa41fd86c480db 0x26ea046c02900da 0x30401d8c270102))) (q (q (w 0x1b1405580010072 0x234014805900da 0x37c13f80148103 0x92c005803b0886) (w 0x204362802900da 0x11bc46240158066 0xae431d82f713fa 0x1b1405280c1012e)) (q (w 0xa47da80150002 0x6fc16987a48067 0x15d403f84130f0a 0xb947bb8abf053a) (w 0x1e2c3c483210de6 0x2c27980c50072 0x1b6007805e8077 0x1fe01c816908d1)))) (q (q (q (w 0x1d452b8443050d 0x12406082a900fe 0xa401d85b50b1a 0xcc00a80590016) (w 0x20fa019c1f3002b 0xda201dc8451e32 0x6043d24059802a 0x1e2401c878b09b2)) (q (w 0xdfc01481350de6 0xcc3ca80590f3e 0x11406280010f22 0x6942754045802a) (w 0x31444180c300a6 0x54022802906d2 0x14c188822880a7 0x5400080c104ce))) (q (q (w 0xd3a02cc029008a 0x37418881a7071e 0x1fe0008cea80eb 0x1d2040c01509b1) (w 0xa402280150002 0xa7c47240758016 0x20f4033847905ce 0x1d43dc8fd51fee)) (q (w 0x16426c80490b22 0x54014803300ca 0x23ac037804680b3 0x3d474082cf14d2) (w 0x203c01e82ad0dae 0x33c417380c5100a 0xda401980590102 0x19403f8001002a))))) (q (q (q (q (w 0xa4060804d078a 0xec0058059008a 0x1fc032801506d2 0x3fda01dc0590102) (w 0xda401d86071e32 0x20403f8065002a 0x7f403b403b80b2 0x2c01c80c114ba)) (q (w 0x11401480590076 0x157c0d88efa807b 0xe401d803d030a 0x2c00a80450002) (w 0x6dc23680108077 0xa40e880528023 0x5ba01ec045002a 0x3a2403181ad016e))) (q (q (w 0x1242c8880d0f72 0x25fc0328001007a 0xe401d80810196 0xda401982690022) (w 0x2c0148045002a 0xc440298074807b 0xcc1348011007a 0x2c00a802906d2)) (q (w 0x330c0be403d808a 0xda401d80330102 0x11e01e80150002 0x201440780f5180d) (w 0x11c1e286fd102a 0xf40be897f00ca 0xec01980810002 0xeca01dc01506d2)))) (q (q (q (w 0x3443dc403d8afe 0x11e02280290076 0x11401c80d10fa5 0x1262024c0290076) (w 0x18fc4068e890902 0x3447ea8607154e 0xe409a80cb063a 0x9a4008803d053a)) (q (w 0xc402e800106d2 0x124023803b09b2 0x2c00a804503e6 0xf415981970052) (w 0xda40f982690022 0x2c00a80450052 0x216c69987048023 0x11c068880d105e))) (q (q (w 0x1141b480010062 0xcc04080150022 0x2c014803b026a 0x4421e80a68023) (w 0x1141b4803304d2 0x34c2008c00b002a 0xc0400887eb0002 0x44009800d002e)) (q (w 0x2c00886590002 0x2005c2c70003 0xbf4000400d8b66 0x4e2de80008023) (w 0x200ac2d90001 0x43c00040178226 0xc607f80008053 0x2019c10b0001))))))))) (q (q (q (q (q (q (q (w 0x40c000403985f2 0xf616e80008077 0x2022c00b03a5 0x119c00040478b7e) (w 0x14e0ea80008093 0x202cc1dd0001 0x76c000405d85aa 0x19617f800080c7)) (q (w 0x2033c9270001 0x337c000406f97fa 0x1de5af800080eb 0x203fce510001) (w 0x40ec0004081883e 0x23e2c48000811b 0x204ad0b70001 0x101c000409788f6))) (q (q (w 0x2760a280008137 0x204fc1230001 0x1c94000406180c2 0x29626780008147) (w 0x632053c4d10001 0x38c000400b8016 0x2c619280008157 0x205bcf0d0001)) (q (w 0x15c4c54001843e 0x67404f40578342 0x3ed402440c38566 0x2761e7809c818b) (w 0xfa057c351015d 0xed422882ab129a 0x14400680c3043a 0x32e637862c807f)))) (q (q (q (w 0x84c1f282ab013d 0x198a067c0c300a6 0x3ad2068c0a7007e 0x21e06f8087015e) (w 0x162c043801f01a1 0x34061809d0d8a 0x3adc8118eb7018a 0x1b1402440878092)) (q (w 0x10aa057c0ab013b 0xdd42bd40d190be 0xa84551834d0d4e 0x9ac1ca40d58886) (w 0x176425a8d710c56 0x31e1c580c681af 0x1ce00680730091 0x26e04d80650469))) (q (q (w 0x11c04380730139 0xf9406f819880e7 0x14c02c80a7019e 0x14e06280c300ae) (w 0x28b41db80b70811 0x8c22185c1007e 0x21c035805300ae 0xfe00980c50092)) (q (w 0x193c108859f013d 0x35c2278adb15ee 0x1ac00680570332 0x14e0628049010e) (w 0x14c0288c6f0459 0x314039800d007e 0x354362403f8026 0x124028c047001a))))) (q (q (q (q (w 0xfe057803f010e 0x46032801108a1 0x50c029c58f0255 0x427202bc0cd007e) (w 0x15e02480570b1e 0x13cc2a580530311 0x14e01f80570092 0x10441b680d102cd)) (q (w 0x28c02e830503f2 0xad401180a50536 0x167c58d842f095a 0x4c264840f008e) (w 0xcec0678049042e 0xfc0d3809f0556 0x26c01e405780a6 0x30c011805700c2))) (q (q (w 0x27c155833b019e 0x15e029803f034e 0x58c1b68a2d13a1 0x24c052829b060a) (w 0x19144be8b271102 0x2c6c27780570636 0x1324256842f081e 0x8c00680490026)) (q (w 0x33c15a829d0122 0x69c04f82ab0676 0x39c202bc053007e 0xec4e98653056e) (w 0xa740488049008e 0xcec02b803501ce 0x14c0d3809f0556 0x11c08a403b807e)))) (q (q (q (w 0xec4e989e1014a 0x24402b80e7006a 0x27c155833b053a 0xee01f8053034e) (w 0x85c01d80a1095d 0x27c155833b019e 0xfc02981a70186 0xec05580b08077)) (q (w 0x2a01dc049007e 0x2e04281ed0c32 0x11201fc1430199 0x185c30e819b02f6) (w 0x24144e9802d0152 0x11d484e402d98da 0x3ed401d80130992 0x163c190803f0b1e))) (q (q (w 0x68c04f403f9f6a 0x42f404640458566 0x2a029c0bb00ee 0x220417782f10366) (w 0x1aa446c89691dc6 0x6c016400b8166 0x6e4e9890500d2 0x88a016c0231911)) (q (w 0x22941fa40578046 0x24d408b890480b3 0xa743f6899080c3 0x6d404f85770d1a) (w 0x1840c980031d8e 0x47435485410782 0x20e456e883f108a 0x9f401683c30e9e)))))) (q (q (q (q (q (w 0x120c2e2402d89b6 0x1841e480030aee 0x47435486c11ffa 0x20244038ffb00cb) (w 0x8c3e3880f04fa 0xec26d8743102a 0x4c01d803f005a 0x1484032402d801a)) (q (w 0x1d544238861107a 0x322413e8fc70b16 0xec01f8023005a 0x27a016c00d0026) (w 0x10b415a84d309c6 0x8040e584310dce 0x1b9a032c841109e 0x8040e58065016a))) (q (q (w 0x19642083bf109e 0x134c05a84e30859 0x27c37380698892 0xc6c3f6829d0546) (w 0x194002863f0632 0x213c01d811d0d02 0x1f5c43588110eba 0xb480e90330046)) (q (w 0x27ca016c03f001a 0x1c32032c03f0046 0x20dc3fd80eb076e 0x295a035c867008e) (w 0x2c049801b025a 0x2a8a005c0190056 0x1504277801b8d4e 0x16c00585210057)))) (q (q (q (w 0x110c035811d0d52 0x5c43a5400b8076 0x14c5a1805b0016 0x132413e8443004a) (w 0x1aa4214869909b6 0x171a005c03b00b2 0xc34685770fda 0x15041e08ec7036a)) (q (w 0x209c3a3852100c2 0x1b04214800b1042 0x1942c680590d52 0xb400684db04fa) (w 0x2e01d803f0026 0x1004012c4430055 0x1f1c7fd858d1006 0x3400588090e86))) (q (q (w 0xb4009803b0046 0x2e0168051007e 0x20cc7e280d30e11 0x21ac2c68823008e) (w 0x40cc4318811001a 0x332c009802d0016 0x39c79086248017 0x29740f8803d0412)) (q (w 0x12bc3e48ee70516 0x29ec2ea8193038e 0x342798c71008a 0x2c01f80130992) (w 0x98c18c402b8076 0x19e403e802d8636 0x4f4371886f0c7e 0x211c3aa8093016a))))) (q (q (q (q (w 0x1431f802c80a3 0x1b8c02c868100fa 0x218441e8051009a 0x1b142c58755108e) (w 0x1b12002c0570d9a 0xac00680050242 0x16005803f0076 0x17540e3843d198d)) (q (w 0x13cc022800114f6 0xfc005800d000a 0x32a2000c00516e6 0x2cb43e983670132) (w 0x95a002c58b0046 0x311402981931f5a 0x7d2005c03b048a 0x1d1c03085210326))) (q (q (w 0x1aa400588271042 0x162c2c6803b00b2 0xae00684c9000a 0x1634015800b1045) (w 0xf2005c4c9000a 0x4c005402b8516 0xcba005c03f0002 0x24144b4829d0126)) (q (w 0x2c2798c710326 0x1324002803b001a 0x2e01f80010026 0xf2437184390005) (w 0x150441e81951eca 0x21842908061004a 0x16434086a9001a 0x1c417875504fa)))) (q (q (q (w 0x217400f80810cc6 0xec0098fc7000a 0x1b14000803f0b16 0x31c0b340038016) (w 0x17402184110082 0x39c07582d10e0a 0x8c44089d30126 0x198c0318007105e)) (q (w 0xeda012c01f0102 0x17420881670886 0x24c07582d10e0a 0xd4017888113a6) (w 0xaac15a8eb5004a 0x20bc011829d0566 0xec0408663000e 0x61c3e44025803e))) (q (q (w 0x9404f83db035e 0x1c2e08003001a 0x2c36280810cc6 0x7c01d858b000a) (w 0x3032001c03f0002 0x400181430886 0x2002c0031ce2 0xc73880050132)) (q (w 0x27a000c00316e6 0xdac1994003856a 0xe0348002800b 0x163c04483210285) (w 0x1e7da89d10b1a 0x3454040801300e1 0x7c01d80c11512 0x2c2c68eec8017))))))) (q (q (q (q (q (q (w 0x9600389d10002 0x3454016c58d11bd 0x7c01280290066 0x1e00089d1000e) (w 0x3ed4012c4750075 0xbe00380130992 0x3c05c805f0299 0x4401587c8801f)) (q (w 0x13cc01b81691706 0x220c022800318e2 0x51c462827d0e1e 0x1c01d806d0182) (w 0x342648001118a 0xe0178013008e 0x1324015c5d50d89 0x1c009800d006b))) (q (q (w 0xccc01a40038006 0x2405e814d0042 0x4c023800d0006 0xe0038001005e) (w 0xc01d83271f69 0x2606680130992 0x2402a89990a39 0x2004c0030002)) (q (w 0xe4c3e4402195de 0x31c43c084f3051e 0x84027800d0196 0x1c00080c1015a) (w 0x2400180130992 0x12c400880968043 0x29f43b28a5d02d2 0x2dc168829b02e6)))) (q (q (q (w 0x13240108a89028e 0x1c000803b0026 0x2435f80030012 0x12001c0010006) (w 0x2605f8033002e 0xa406080051105 0x175413e8033002e 0x40018007001a)) (q (w 0x1600984c9005e 0xccc01380150535 0x9f40148883002e 0x1e00080c10066) (w 0x20bc38280f910c1 0x462c586cd1f8e 0x1e01780070005 0xb2002c0050d8a))) (q (q (w 0x14003802f0342 0x400180290066 0x8c01289d08007 0x3ed400180130992) (w 0x3ed2002c0030046 0xec00984c9097a 0x140018023000f 0x1fa001c00308ae)) (q (w 0x1601c804b082e 0x3cf200ac4430035 0x1e543cf87a510f2 0x542c7878b0de6) (w 0xc02380d509b6 0xba200ac00d0026 0xc000801502a6 0x11c42f4015819a))))) (q (q (q (q (w 0x3e00780c114ae 0xac00dc58d183d 0x3c00680218992 0x40018013002a) (w 0x334003800f8076 0x2e0058000800f 0x205c4118879104d 0x2cb42c686cb1042)) (q (w 0x5403c86c4802b 0x11c01d800d0992 0x2c0018001026a 0x1e009800f000e) (w 0x534005c4430625 0x1c0018001017e 0x4c010400f819a 0x53428e800b001a))) (q (q (w 0x4003800f017a 0x21a400040078006 0x167c25d400b8006 0x8c35c82851c56) (w 0x253c35784d4801f 0x3469b803b001e 0x3e001800102b2 0x564007808302b5)) (q (w 0x11c26480010006 0x324078807b000a 0x8c01d80130016 0x279476d801d02b2) (w 0x115a002c0030002 0x1c00080050efa 0x224004806e800b 0x1e2c68fb50b1e)))) (q (q (q (w 0xa43a283c70129 0x295c00d40098066 0xcc42f8009017a 0xc0008005002e) (w 0x22c24080108013 0x5dc0b988fb025e 0x39c033808f00ea 0x2400b80330052)) (q (w 0x14018803f001a 0x31c2005c0130002 0x12042fd400f8356 0x1c14430844306fe) (w 0x1b143668fc7105e 0x2c05e800f0b16 0xc01f800d0012 0x400280170062))) (q (q (w 0x1a001c0130992 0x1400180098046 0x21e404a40038002 0x23c03a801911f6) (w 0x4c003801f00ce 0xc00680330052 0x1b12003c001000a 0xfc00f808b1a2a)) (q (w 0xc0198029000e 0x12001c001000a 0x12400180010012 0x122001c3390003) (w 0x163402440058b16 0x260e18000800f 0x400482eb0fc5 0x22643f84009800e)))))) (q (w 0xc00487e3000a 0x70002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h95 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577180 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4102,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1126,(R u98 Z2145 98),Z3463⟩,⟨(R u65 Z450 65),(R u59 Z1350 59),Z2339,Z3764⟩,⟨Z648,Z1538,Z2696,Z3951⟩,⟨(R u82 Z902 82),Z1872,Z3001,Z4029⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2198,Z3538⟩,⟨Z529,Z1406,Z2374,Z3826⟩,⟨(R (R Z695 u6 6) u16 16),Z1646,Z2755,Z3971⟩,⟨Z951,(R u98 Z1936 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4046⟩⟩,⟨⟨⟨Z244,Z4137,Z244,Z244⟩,Z1262,Z2254,Z3615⟩,⟨Z557,(R u124 Z1439 124),Z2512,Z3879⟩,⟨Z752,(R u34 Z1716 34),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3992⟩,⟨(R u82 Z1009 82),(R u40 Z2014 40),(R u125 Z3175 125),Z4064⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4157,(R Z350 u72 72),(R Z350 u72 72)⟩,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z614,Z1501,Z2624,Z3933⟩,⟨Z822,Z1778,(R u125 Z2944 125),Z4011⟩,⟨Z1065,Z2094,Z3318,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2154 98),Z3488⟩,⟨Z471,(R u59 Z1361 59),Z2348,Z3793⟩,⟨Z653,Z1542,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨(R u82 Z909 82),Z1881,Z3016,Z4034⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4124,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1223,(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z542,Z1423,Z2379,Z3832⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),Z2779,Z3975⟩,⟨Z962,(R u98 Z1949 98),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z4051⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,Z1273,(R u124 Z2259 124),Z3619⟩,⟨Z562,Z1455,Z2539,Z3920⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1732 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3996⟩,⟨Z1027,(R u40 Z2025 40),(R (R Z3200 u61 61) u64 64),Z4068⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),(R u125 Z2308 125),Z3724⟩,⟨Z621,Z1507,(R Z2644 u123 123),Z3937⟩,⟨(R Z829 u72 72),Z1791,Z2948,Z4017⟩,⟨Z1076,Z2106,Z3331,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1161,(R u98 Z2161 98),Z3496⟩,⟨(R Z510 u66 66),Z1381,Z2359,Z3803⟩,⟨Z659,Z1606,(R u125 Z2734 125),Z3963⟩,⟨(R u82 (R Z916 u66 66) 82),Z1894,(R u63 (R u59 Z3035 59) 63),Z4038⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4128,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1232 u72 72),Z2223,Z3582⟩,⟨Z546,(R u124 Z1427 124),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3854⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2793,Z3980⟩,⟨Z967,(R (R (R Z1984 u7 7) u47 47) u55 55),(R u127 (R u125 Z3153 125) 127),Z4055⟩⟩,⟨⟨⟨Z342,Z4146,Z342,Z342⟩,Z1285,Z2267,Z3637⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z806,(R u98 Z1739 98),(R u59 Z2914 59),Z4000⟩,⟨Z1039,Z2064,(R u125 Z3209 125),Z4072⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1328 82),(R Z2324 u111 111),Z3738⟩,⟨Z630,Z1515,(R (R Z2671 u36 36) u60 60),Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),Z1796,Z2958,Z4021⟩,⟨(R u82 Z1103 82),Z2115,Z3341,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4115,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2180 59),Z3517⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),Z2368,Z3809⟩,⟨Z668,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2745,Z3967⟩,⟨Z935,(R u40 (R u34 Z1906 34) 40),(R u124 Z3111 124),Z4042⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4133,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,Z2236,Z3595⟩,⟨Z551,(R u124 Z1433 124),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3868⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),Z2800,Z3985⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z4059⟩⟩,⟨⟨⟨Z346,Z4152,Z346,Z346⟩,(R u18 Z1290 18),Z2276,Z3670⟩,⟨Z604,(R u125 Z1492 125),(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z813,Z1746,(R u59 Z2926 59),Z4007⟩,⟨Z1053,Z2077,Z3221,Z4076⟩⟩,⟨⟨(R u65 Z443 65),(R u82 Z1334 82),Z2332,Z3758⟩,⟨Z637,Z1529,(R u124 Z2681 124),Z3947⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1850 u68 68) u104 104),(R Z2989 u60 60),Z4025⟩,⟨(R u82 Z1114 82),(R u34 Z2126 34),Z3456,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4103,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,(R u98 Z2148 98),Z3464⟩,⟨(R u65 Z452 65),(R u59 Z1351 59),Z2341,Z3765⟩,⟨Z650,Z1539,Z2700,Z3952⟩,⟨(R u82 Z903 82),Z1875,(R u124 Z3003 124),Z4030⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2200,Z3540⟩,⟨Z531,Z1411,Z2375,Z3827⟩,⟨Z701,Z1649,Z2757,Z3972⟩,⟨Z952,(R u98 Z1937 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4047⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,Z1264,(R u124 Z2255 124),Z3616⟩,⟨Z558,(R u124 Z1440 124),Z2525,Z3881⟩,⟨Z755,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2898,Z3993⟩,⟨(R u82 Z1011 82),(R u40 Z2019 40),Z3177,Z4065⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4158,(R Z351 u72 72),(R Z351 u72 72)⟩,(R u18 Z1306 18),(R Z2301 u61 61),Z3704⟩,⟨(R Z615 u68 68),Z1502,Z2630,Z3934⟩,⟨(R Z824 u72 72),Z1780,(R u125 Z2945 125),Z4012⟩,⟨Z1071,Z2100,Z3325,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4107,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2157 98),Z3489⟩,⟨Z491,Z1369,Z2356,Z3794⟩,⟨Z656,Z1546,(R (R Z2724 u55 55) u61 61),Z3958⟩,⟨(R u82 Z910 82),Z1882,(R u63 (R u59 Z3029 59) 63),Z4035⟩⟩,⟨⟨⟨Z194,Z4125,Z194,Z194⟩,Z1226,(R (R Z2219 u111 111) u123 123),Z3559⟩,⟨Z543,(R u124 Z1424 124),Z2380,Z3848⟩,⟨Z720,(R (R Z1657 u95 95) u128 128),Z2781,Z3976⟩,⟨Z963,(R u98 Z1950 98),(R (R u124 Z3123 124) u128 128),Z4052⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4143,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1274,(R u124 Z2261 124),Z3620⟩,⟨Z564,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3997⟩,⟨Z1032,(R u40 (R u8 Z2026 8) 40),(R (R Z3201 u61 61) u64 64),Z4069⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4164,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1322 82),(R u125 Z2310 125),Z3729⟩,⟨Z622,Z1509,(R (R Z2645 u119 119) u123 123),Z3939⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,(R u125 Z2955 125),Z4018⟩,⟨(R u18 Z1081 18),Z2111,Z3335,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4111,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1167,(R u98 Z2163 98),Z3498⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2362,Z3805⟩,⟨Z660,(R (R (R Z1627 u16 16) u24 24) u31 31),(R u125 Z2735 125),Z3964⟩,⟨Z917,Z1899,(R u63 (R u59 Z3036 59) 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4129,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u72 72),Z2224,Z3589⟩,⟨Z547,(R u124 Z1429 124),Z2474,Z3856⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),Z2794,Z3982⟩,⟨(R u18 Z972 18),Z1997,(R u127 (R u125 Z3154 125) 127),Z4056⟩⟩,⟨⟨⟨Z343,Z4147,Z343,Z343⟩,Z1286,(R u124 Z2268 124),Z3639⟩,⟨Z594,Z1478,(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨Z807,(R u98 Z1740 98),(R u59 Z2915 59),Z4004⟩,⟨Z1048,Z2065,(R u125 Z3210 125),Z4073⟩⟩,⟨⟨(R u65 Z434 65),(R u82 Z1329 82),Z2329,Z3739⟩,⟨Z632,Z1516,(R u124 Z2678 124),Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R Z2962 u123 123),Z4022⟩,⟨(R u82 Z1107 82),Z2116,Z3434,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2184 59),Z3521⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),Z2369,Z3816⟩,⟨Z669,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u125 Z2746 125),Z3968⟩,⟨Z941,(R u34 Z1910 34),(R u124 Z3112 124),Z4043⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4134,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,(R (R Z2247 u36 36) u60 60),Z3596⟩,⟨Z554,(R u124 Z1436 124),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3873⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2801,Z3986⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z4060⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4153,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u18 Z1296 18),Z2281,Z3680⟩,⟨Z610,(R u125 Z1493 125),Z2594,Z3930⟩,⟨Z815,Z1763,(R u59 Z2927 59),Z4008⟩,⟨Z1057,Z2088,Z3222,Z4078⟩⟩,⟨⟨(R u65 Z446 65),Z1337,Z2333,Z3759⟩,⟨Z645,Z1530,(R u124 Z2682 124),Z3948⟩,⟨(R u18 Z890 18),Z1852,(R u124 Z2992 124),Z4026⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3458,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4104,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2151 98),Z3465⟩,⟨Z459,(R u59 Z1356 59),Z2343,Z3771⟩,⟨Z651,Z1540,Z2710,Z3955⟩,⟨(R u82 Z906 82),Z1877,(R u124 Z3004 124),Z4031⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2205,Z3542⟩,⟨Z539,(R Z1418 u60 60),Z2376,Z3829⟩,⟨Z710,(R (R Z1654 u95 95) u128 128),Z2762,Z3973⟩,⟨Z960,(R u98 Z1938 98),(R (R u124 (R Z3120 u123 123) 124) u128 128),Z4049⟩⟩,⟨⟨⟨Z282,Z4140,Z282,Z282⟩,Z1265,Z2256,Z3617⟩,⟨Z559,Z1441,Z2537,Z3918⟩,⟨Z761,(R u98 Z1730 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3994⟩,⟨Z1023,(R u40 (R u8 Z2020 8) 40),(R (R Z3198 u61 61) u64 64),Z4066⟩⟩,⟨⟨⟨Z406,Z4159,Z406,Z406⟩,(R u18 Z1308 18),(R (R Z2302 u47 47) u61 61),Z3716⟩,⟨(R Z616 u68 68),Z1503,(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨(R Z825 u72 72),Z1789,Z2946,Z4015⟩,⟨Z1072,Z2102,Z3327,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1156,(R u98 Z2158 98),Z3491⟩,⟨(R Z507 u66 66),Z1370,Z2357,Z3800⟩,⟨Z657,Z1548,(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨(R u82 Z912 82),Z1892,(R u63 (R u59 Z3030 59) 63),Z4036⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4126,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1229 u72 72),(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨Z544,Z1425,Z2435,Z3849⟩,⟨Z721,Z1659,Z2782,Z3977⟩,⟨Z964,(R Z1955 u104 104),(R u127 (R u125 Z3151 125) 127),Z4053⟩⟩,⟨⟨⟨Z340,Z4144,Z340,Z340⟩,Z1277,(R u124 Z2265 124),Z3632⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),(R (R Z2911 u104 104) u128 128),Z3998⟩,⟨Z1037,(R u40 (R u8 Z2027 8) 40),(R Z3202 u61 61),Z4070⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),(R u125 Z2319 125),Z3733⟩,⟨Z625,Z1510,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨(R u18 (R u1 Z836 1) 18),Z1794,(R u125 Z2956 125),Z4019⟩,⟨(R u18 Z1083 18),Z2112,Z3337,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1176 u95 95),Z2170,Z3500⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),Z2364,Z3806⟩,⟨Z666,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2736,Z3965⟩,⟨Z922,Z1903,(R u63 (R u59 Z3037 59) 63),Z4040⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1234 u72 72),Z2227,Z3591⟩,⟨Z548,(R u124 Z1430 124),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3861⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),Z2795,Z3983⟩,⟨(R u18 Z974 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u127 (R u125 Z3161 125) 127),Z4057⟩⟩,⟨⟨⟨Z344,Z4148,Z344,Z344⟩,Z1287,(R u124 Z2269 124),Z3641⟩,⟨Z597,(R u125 Z1480 125),(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨Z809,(R u98 Z1742 98),(R u59 Z2916 59),Z4005⟩,⟨Z1051,Z2070,(R u125 Z3211 125),Z4074⟩⟩,⟨⟨(R u65 Z437 65),(R u82 Z1331 82),Z2330,Z3741⟩,⟨Z633,Z1527,Z2679,Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2965,Z4023⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),Z3451,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2186 59),Z3524⟩,⟨Z522,Z1394,Z2370,Z3817⟩,⟨Z670,(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z2749 u119 119),Z3969⟩,⟨Z948,(R u40 (R u34 Z1916 34) 40),(R u124 Z3113 124),Z4044⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4135,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,Z2250,Z3613⟩,⟨Z555,Z1437,(R (R Z2487 u104 104) u128 128),Z3874⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2804,Z3988⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3165 125) 127),Z4061⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4154,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3684⟩,⟨(R Z612 u68 68),(R Z1494 u95 95),(R u59 Z2603 59),Z3931⟩,⟨Z816,Z1764,(R u59 Z2928 59),Z4009⟩,⟨Z1063,Z2091,(R Z3229 u128 128),Z4079⟩⟩,⟨⟨(R u65 Z447 65),Z1341,Z2335,Z3762⟩,⟨Z646,Z1532,(R u124 Z2690 124),Z3949⟩,⟨(R u18 Z894 18),Z1860,(R u124 Z2994 124),Z4027⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3460,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4105,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2152 98),Z3467⟩,⟨Z460,(R u59 Z1357 59),Z2345,Z3773⟩,⟨Z652,Z1541,(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨(R u82 Z907 82),Z1880,(R u124 Z3007 124),Z4033⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,Z2211,Z3543⟩,⟨Z541,Z1421,Z2378,Z3830⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),Z2776,Z3974⟩,⟨Z961,(R u98 Z1948 98),(R u124 (R Z3121 u123 123) 124),Z4050⟩⟩,⟨⟨⟨Z283,Z4141,Z283,Z283⟩,Z1271,(R u124 Z2257 124),Z3618⟩,⟨Z560,Z1447,Z2538,Z3919⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1731 98),(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨Z1025,(R u40 (R u8 Z2021 8) 40),(R (R Z3199 u61 61) u64 64),Z4067⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4161,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1316 82),Z2307,Z3719⟩,⟨Z618,Z1504,(R (R Z2642 u119 119) u123 123),Z3936⟩,⟨(R Z828 u72 72),Z1790,Z2947,Z4016⟩,⟨Z1074,Z2103,Z3328,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1158,(R u98 Z2160 98),Z3495⟩,⟨(R Z509 u66 66),Z1375,Z2358,Z3801⟩,⟨Z658,Z1551,(R u125 Z2731 125),Z3962⟩,⟨(R u82 Z914 82),Z1893,(R u63 (R u59 Z3031 59) 63),Z4037⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1231 u72 72),(R (R Z2222 u111 111) u123 123),Z3561⟩,⟨Z545,Z1426,(R u40 Z2446 40),Z3850⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2783,Z3978⟩,⟨Z966,Z1958,(R u127 (R u125 Z3152 125) 127),Z4054⟩⟩,⟨⟨⟨Z341,Z4145,Z341,Z341⟩,Z1282,(R u124 Z2266 124),Z3633⟩,⟨(R u4 Z585 4),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z804,(R u98 Z1737 98),Z2912,Z3999⟩,⟨Z1038,(R u40 (R u8 Z2031 8) 40),(R u125 Z3208 125),Z4071⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1325 82),(R u125 Z2321 125),Z3735⟩,⟨Z628,Z1513,Z2647,Z3942⟩,⟨(R u18 (R u1 Z838 1) 18),Z1795,(R u125 Z2957 125),Z4020⟩,⟨(R u18 Z1094 18),Z2114,Z3339,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1177 u95 95) u119 119),(R u59 Z2173 59),Z3505⟩,⟨Z517,(R Z1391 u123 123),Z2367,Z3808⟩,⟨Z667,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u125 Z2744 125),Z3966⟩,⟨Z934,Z1905,(R (R u59 Z3042 59) u60 60),Z4041⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2230,Z3594⟩,⟨Z550,Z1432,(R (R Z2484 u111 111) u128 128),Z3866⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 (R u65 Z1689 65) 98),Z2799,Z3984⟩,⟨(R u18 Z985 18),(R (R Z2006 u104 104) u111 111),(R u127 (R u125 Z3162 125) 127),Z4058⟩⟩,⟨⟨⟨Z345,Z4151,Z345,Z345⟩,Z1288,Z2271,Z3661⟩,⟨Z598,(R u125 Z1491 125),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z810,(R u98 (R Z1745 u66 66) 98),Z2922,Z4006⟩,⟨Z1052,Z2076,Z3220,Z4075⟩⟩,⟨⟨(R u65 Z440 65),(R u82 Z1332 82),Z2331,Z3756⟩,⟨Z634,Z1528,Z2680,Z3946⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2971,Z4024⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3452,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1210,(R Z2192 u47 47),Z3536⟩,⟨Z524,Z1400,Z2371,Z3823⟩,⟨(R Z694 u16 16),Z1643,Z2753,Z3970⟩,⟨Z950,(R u40 (R u34 Z1917 34) 40),(R u124 Z3117 124),Z4045⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4136,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,(R u124 Z2252 124),Z3614⟩,⟨Z556,(R u124 Z1438 124),Z2488,Z3875⟩,⟨Z751,(R u34 Z1715 34),Z2859,Z3991⟩,⟨(R u82 Z1007 82),(R u40 Z2013 40),(R u127 (R u125 Z3166 125) 127),Z4062⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4155,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3688⟩,⟨(R Z613 u68 68),Z1500,Z2623,Z3932⟩,⟨Z819,Z1777,(R u125 Z2943 125),Z4010⟩,⟨Z1064,Z2093,Z3317,Z4080⟩⟩,⟨⟨(R u65 Z449 65),(R u59 Z1345 59),Z2337,Z3763⟩,⟨Z647,Z1534,(R u124 Z2691 124),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R u124 Z2995 124),Z4028⟩,⟨(R u82 Z1120 82),(R u34 Z2137 34),Z3462,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
