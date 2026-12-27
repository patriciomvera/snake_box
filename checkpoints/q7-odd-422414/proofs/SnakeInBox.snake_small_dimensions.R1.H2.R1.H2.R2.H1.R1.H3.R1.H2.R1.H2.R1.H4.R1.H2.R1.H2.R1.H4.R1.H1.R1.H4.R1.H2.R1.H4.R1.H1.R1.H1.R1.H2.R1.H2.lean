import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2573716 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622121) (lf 133605361344659) (lf 139104664395965)) (node (lf 783705509597364358) (lf 35737953558553) (lf 120410684874907) (lf 3293523)) (node (lf 1269787) (lf 1441187618913386528) (lf 15503777959) (lf 123155503644696)) (node (lf 127005338443943) (lf 15906480331) (lf 134706483716275) (lf 123159127523406))) (node (node (lf 13355835527) (lf 132503030849681) (lf 14564368533) (lf 3514795)) (node (lf 1204243) (lf 106115288604825) (lf 139103322218715) (lf 3342691)) (node (lf 103914386186389) (lf 1630279) (lf 7181262891) (lf 1523770)) (node (lf 15637815465) (lf 936862535504150670) (lf 139104664576181) (lf 133055537627226))) (node (node (lf 5033287691) (lf 133603213615283) (lf 972895731106496662) (lf 3522863)) (node (lf 29139004497941) (lf 103366643761306) (lf 9298167940976408625308) (lf 3252619)) (node (lf 53328528777241) (lf 1646665) (lf 139104127639725) (lf 113261912113206)) (node (lf 837765199746654346) (lf 123709085573325) (lf 1892535) (lf 133057014022256))) (node (node (lf 112710479126669) (lf 12685058197) (lf 123709622509721) (lf 3547567)) (node (lf 819738705199775878) (lf 103916399599773) (lf 194621209395299) (lf 105562780467216)) (node (lf 123708011454617) (lf 120410416455883) (lf 132506990739632) (lf 131953878499386)) (node (lf 15906218125) (lf 8855446076609906966728) (lf 1024059) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 62126769446957) (lf 1089990970954113170) (lf 139104597278908)) (node (lf 44533509398537) (lf 35737953542169) (lf 120960977551514) (lf 3473751)) (node (lf 120407060603019) (lf 106115288670369) (lf 66527500755017) (lf 138548666662936)) (node (lf 819750800968704134) (lf 14027432077) (lf 16309182643) (lf 133054732320846))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 1761367) (lf 3522841)) (node (lf 10134659219) (lf 9150449853405433594024) (lf 139103053766861) (lf 3506535)) (node (lf 121506572181645) (lf 12027736550504451858438) (lf 129207851638955) (lf 1785946)) (node (lf 58827026571307) (lf 113813011087502) (lf 1135043461982863572) (lf 128657893703776))) (node (node (lf 10403045515) (lf 837769598330101906) (lf 66526963769431) (lf 3359031)) (node (lf 117108525703317) (lf 35738222026781) (lf 1585320401323032608) (lf 3506553)) (node (lf 35736342700049) (lf 14564270279) (lf 1080994218401956012) (lf 128655075131446)) (node (lf 1417261) (lf 132505178595529) (lf 1693419988130267224) (lf 138555109113976))) (node (node (lf 25839664226315) (lf 1499191) (lf 136903762026649) (lf 3293509)) (node (lf 1253401) (lf 139101174472885) (lf 16242262243) (lf 123154966773776)) (node (lf 1008911880453062808) (lf 120410416439435) (lf 1990771) (lf 113262583201856)) (node (lf 1360113478899384334) (lf 8855446076609906933904) (lf 876635) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 106114751783085) (lf 7852499029) (lf 3162371)) (node (lf 97317584773257) (lf 101717107974297) (lf 68725987057749) (lf 3318163)) (node (lf 837755303000948874) (lf 106115221553312) (lf 132506789404841) (lf 119857237147676)) (node (lf 1035927981531652230) (lf 1504246261309063238) (lf 68727597867123) (lf 123159664394326))) (node (node (lf 110510650499207) (lf 7084346957107568115856) (lf 1540278906820018198) (lf 3309861)) (node (lf 10403111059) (lf 1531963) (lf 123709890928797) (lf 3285391)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 1062978719843958954) (lf 1966192)) (node (lf 102816082665643) (lf 53331750412361) (lf 2040051) (lf 138553498501216))) (node (node (lf 13624369291) (lf 7852171285) (lf 53332287332377) (lf 3522871)) (node (lf 47832447000599) (lf 68723839311901) (lf 123709890961569) (lf 3391869)) (node (lf 88521223381137) (lf 15638077641) (lf 1657386792527921232) (lf 138550679928886)) (node (lf 7315267629) (lf 132505178595473) (lf 16712114409) (lf 7315267629))) (node (node (lf 9961593089371192508422) (lf 1396146124410372118) (lf 136903761928345) (lf 3162443)) (node (lf 101715094462613) (lf 139100905971869) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 1417385) (lf 1053955576194228362) (lf 64329148424243) (lf 126456722931776)) (node (lf 96218744414351) (lf 63228026216531) (lf 8389566573) (lf 96218744414351)))) (node (node (node (lf 11208302727) (lf 97318524493969) (lf 16443416787) (lf 3293443)) (node (lf 7674638247921714299016) (lf 101717107875993) (lf 68725987057693) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 1117024664621465800) (lf 133051376877596)) (node (lf 11342766217) (lf 114912858300559) (lf 68727597867061) (lf 123159932829786))) (node (node (lf 110512261243017) (lf 1466419) (lf 14430134471) (lf 3359023)) (node (lf 14161240211) (lf 102816351084699) (lf 139103053717661) (lf 3506545)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 139104396091627) (lf 105564793733166)) (node (lf 102816082649227) (lf 62128917192781) (lf 1990887) (lf 138553901154406))) (node (node (lf 42333143965709) (lf 16443154611) (lf 123709622509781) (lf 3440961)) (node (lf 118207768879251) (lf 106115557187741) (lf 123709823778976) (lf 1179664)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 132507057856721) (lf 119859250413626)) (node (lf 12685025453) (lf 132506252353737) (lf 1121530463204868280) (lf 12685025453))) (node (node (lf 113809185431687) (lf 1515577) (lf 1794139) (lf 3490127)) (node (lf 7969822190145161576596) (lf 1581121) (lf 128108608643239) (lf 102264782405656)) (node (lf 1368103) (lf 6241787981) (lf 16443662563) (lf 136352327729216)) (node (lf 96768768655502) (lf 133605361361107) (lf 68727329366077) (lf 96768768655502))))) (node (node (node (node (lf 141838208024582) (lf 35737416622097) (lf 981902380739747986) (lf 139104127525053)) (node (lf 927820697673220230) (lf 66524816023607) (lf 120960977617098) (lf 3342675)) (node (lf 102814874558611) (lf 1441187618644951072) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 100617059360903) (lf 13758980237) (lf 134706483585203) (lf 126457662455886))) (node (node (lf 11208417415) (lf 106114751766673) (lf 16443482325) (lf 3547567)) (node (lf 3422724115) (lf 136902151184553) (lf 123709890977949) (lf 3359079)) (node (lf 121506572230805) (lf 56630687948871) (lf 130307900334283) (lf 1572928)) (node (lf 15637881001) (lf 936862535504150670) (lf 139104933028053) (lf 136354072559706))) (node (node (lf 9597722763) (lf 102816619585683) (lf 1777753) (lf 3277107)) (node (lf 86321931657363) (lf 846779546229620890) (lf 1843297) (lf 3375481)) (node (lf 35736342732817) (lf 7047028807) (lf 139104396091597) (lf 117659958689846)) (node (lf 1053944579064430763) (lf 132505178595533) (lf 1761463) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 119311441666201) (lf 3178821)) (node (lf 963870386017198226) (lf 139100906021037) (lf 133606435250403) (lf 113259361976336)) (node (lf 123708011454609) (lf 129206509478091) (lf 132506990543024) (lf 133053390143546)) (node (lf 1433647) (lf 8265082710607389065360) (lf 942187) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 35737416572945) (lf 1744981) (lf 139104060407996)) (node (lf 97317584773263) (lf 66524816023577) (lf 120410617757850) (lf 3490135)) (node (lf 120409073885339) (lf 106115490054320) (lf 66527500754985) (lf 1277980)) (node (lf 1035927981531660455) (lf 15906611405) (lf 133605898215603) (lf 136353267253326))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 1540279456911474758) (lf 3522845)) (node (lf 10403094675) (lf 9150449853405433594008) (lf 121510733389981) (lf 3539303)) (node (lf 121508719730837) (lf 118211393167559) (lf 129758144512202) (lf 1835104)) (node (lf 58827831894059) (lf 1712209) (lf 1135043461982863540) (lf 131956428636256))) (node (node (lf 11476787339) (lf 1089971177462849682) (lf 53332287348761) (lf 3424567)) (node (lf 954848893111279762) (lf 35738221977629) (lf 1585320401054597152) (lf 3539321)) (node (lf 53328528744465) (lf 15638012103) (lf 1135037413930401964) (lf 131953610063926)) (node (lf 4094009387) (lf 114912858284177) (lf 1693419988130267192) (lf 4094009387))) (node (node (lf 25839664226311) (lf 1396146674501828646) (lf 136904298930377) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 106115557073053) (lf 1892455) (lf 126453501706256)) (node (lf 1008911880453062800) (lf 129206509461643) (lf 7852679267) (lf 117660629778496)) (node (lf 1360112928808026126) (lf 8855446076609772716176) (lf 876603) (lf 1360112928808026126)))) (node (node (node (lf 4764917767) (lf 97318524526737) (lf 7852433429) (lf 3227907)) (node (lf 114910844690577) (lf 106115288719529) (lf 53332555767837) (lf 3375457)) (node (lf 981870491076804746) (lf 869298094524989600) (lf 136905372803273) (lf 123155772080156)) (node (lf 7046832169) (lf 1504246261309063182) (lf 66528306159701) (lf 128657222615126))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 14564384979) (lf 3326245)) (node (lf 12013723795) (lf 103916399648939) (lf 139103322218701) (lf 3375473)) (node (lf 8117414157133615939732) (lf 127007083520135) (lf 129207784521898) (lf 1982578)) (node (lf 129204361732267) (lf 62128917192783) (lf 2040039) (lf 128658296356966))) (node (node (lf 13624500363) (lf 12416622771) (lf 66526963769417) (lf 3277117)) (node (lf 47832446984211) (lf 95509714816837451367415836) (lf 123709890896033) (lf 3416479)) (node (lf 106113677893785) (lf 14027399305) (lf 1657386792527921200) (lf 105565599039546)) (node (lf 11879686315) (lf 132506252353741) (lf 16712114393) (lf 11879686315))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 9150593986187843240088) (lf 3342667)) (node (lf 101715094462601) (lf 139100905906333) (lf 1612345848116068390) (lf 138548129792016)) (node (lf 1482921) (lf 1053962173263995018) (lf 7718330451) (lf 128655746220096)) (node (lf 792729753094504590) (lf 12470512453668838203410) (lf 8389566557) (lf 792729753094504590)))) (node (node (node (lf 13355786375) (lf 132503030849705) (lf 14295916693) (lf 3326211)) (node (lf 7674638256168252850316) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 1117020816129196200) (lf 136349911810076)) (node (lf 15637749927) (lf 114912858267791) (lf 13724936101522781667380) (lf 126458467762266))) (node (node (lf 756688309946753158) (lf 11289920815357093109778) (lf 118211661586583) (lf 3440943)) (node (lf 14161436819) (lf 846779546229620890) (lf 139103053652125) (lf 3539313)) (node (lf 1318945) (lf 1035945575865450695) (lf 132507057873101) (lf 131953073193006)) (node (lf 129205167055019) (lf 62128917192777) (lf 1990871) (lf 133056611369066))) (node (node (lf 86321394720907) (lf 12685090997) (lf 119311441764505) (lf 3473729)) (node (lf 100615582834823) (lf 139101174472891) (lf 123709555343520) (lf 95667175669776)) (node (lf 123708011454621) (lf 1663051) (lf 132507057856689) (lf 123157785346106)) (node (lf 11879686285) (lf 123709085524113) (lf 1024115) (lf 11879686285))) (node (node (lf 113811198713999) (lf 35737953558581) (lf 121510733439179) (lf 3539279)) (node (lf 7969822186296669536392) (lf 35737953509409) (lf 128108608413863) (lf 105563317338136)) (node (lf 56628540203047) (lf 7315628109) (lf 16443662547) (lf 138551351017536)) (node (lf 96218677297294) (lf 120410819158163) (lf 14020088509751603462204) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 1089988771796639890) (lf 139104597410012)) (node (lf 1187857) (lf 66524279136297) (lf 990912328639266970) (lf 3359063)) (node (lf 120407060603027) (lf 106115557171377) (lf 1908841) (lf 133051108442136)) (node (lf 127005875364007) (lf 14832771277) (lf 16309313747) (lf 128656685744206))) (node (node (lf 13355901063) (lf 132504104607917) (lf 14832803989) (lf 3244303)) (node (lf 3422740499) (lf 136902151184537) (lf 139103053766869) (lf 3424615)) (node (lf 103914654638221) (lf 56630687883271) (lf 130307900334251) (lf 1687630)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 139104933028021) (lf 138553095848026))) (node (node (lf 11476770955) (lf 133603213631667) (lf 53332287348821) (lf 3309875)) (node (lf 117108257235091) (lf 102816283967642) (lf 1585320401323098192) (lf 3424633)) (node (lf 53328528777233) (lf 7047094345) (lf 139104396091565) (lf 119858981978166)) (node (lf 1053937981860438154) (lf 114912858316945) (lf 1117025763931635894) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 136904298930389) (lf 3195205)) (node (lf 963870386017198214) (lf 139100906021021) (lf 15705358563) (lf 117657408552976)) (node (lf 864779649611399312) (lf 129207314784459) (lf 132506722107568) (lf 136351925076026)) (node (lf 1360113478899417126) (lf 8855378520966094717072) (lf 942171) (lf 1360113478899417126)))) (node (node (node (lf 4764803079) (lf 62126769446953) (lf 6241820755) (lf 1139544861982818492)) (node (lf 114909770817679) (lf 66524279021593) (lf 1810525) (lf 3539287)) (node (lf 120409073868947) (lf 106115490054304) (lf 136905372803303) (lf 105563585773596)) (node (lf 1035923583082487942) (lf 15906480269) (lf 1099011914909499570) (lf 138552290541646))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 1540279456911474710) (lf 3178789)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 139103053766813) (lf 3244397)) (node (lf 121508719730829) (lf 127007486189767) (lf 129758144512170) (lf 1884262)) (node (lf 58827026554891) (lf 53331750412365) (lf 1117027414004367540) (lf 133055940280416))) (node (node (lf 13624270987) (lf 7852171315) (lf 66526426882073) (lf 3473719)) (node (lf 954862087519248530) (lf 68723839311925) (lf 12986944727638820388896) (lf 3187075)) (node (lf 53330676293657) (lf 13490512009) (lf 1135039063399170220) (lf 133053121708086)) (node (lf 7315234859) (lf 132506252353743) (lf 1693419988130136120) (lf 7315234859))) (node (node (lf 43433863553039) (lf 1396146674501828630) (lf 123709622395033) (lf 3162439)) (node (lf 84628054252200188107210760) (lf 139101174472877) (lf 57731273252903) (lf 131951059927056)) (node (lf 434221) (lf 129207314768011) (lf 7852679251) (lf 119859653066816)) (node (lf 97318524510375) (lf 1728595) (lf 745531) (lf 97318524510375)))) (node (node (node (lf 9597689991) (lf 132503030849709) (lf 14564368595) (lf 3260675)) (node (lf 6493974569610265067656) (lf 106115288719513) (lf 68725987057741) (lf 3408225)) (node (lf 981886983751221386) (lf 696397) (lf 136905372803241) (lf 126454307012636)) (node (lf 11879653543) (lf 1504246261309030414) (lf 66528306159669) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 8855234388183685070992) (lf 14564384967) (lf 3162411)) (node (lf 14161207443) (lf 103916399648923) (lf 123709890863261) (lf 3441009)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 1941613) (lf 2031736)) (node (lf 102815948431499) (lf 53331750412305) (lf 2040023) (lf 133056342933606))) (node (node (lf 15944059559947) (lf 12685058227) (lf 53332287234073) (lf 3350935)) (node (lf 47832446984199) (lf 106115557187765) (lf 123709823844560) (lf 3383707)) (node (lf 123705863938201) (lf 15638143177) (lf 1657386792527724592) (lf 113262180548666)) (node (lf 12684992683) (lf 123709085556881) (lf 16712114361) (lf 12684992683))) (node (node (lf 113809185431691) (lf 12416639155) (lf 9150562459341049888920) (lf 3359055)) (node (lf 6789122479188201341064) (lf 7084401006900703232156) (lf 1612345298024710182) (lf 1245208)) (node (lf 1482925) (lf 6241755211) (lf 7718330419) (lf 131954281152576)) (node (lf 96768768688294) (lf 120410953392339) (lf 8389566525) (lf 96768768688294)))) (node (node (node (lf 10134610055) (lf 106114751783057) (lf 14832836821) (lf 3350935)) (node (lf 7674638256168252850312) (lf 136902151184565) (lf 123709890978005) (lf 3539297)) (node (lf 103914654638235) (lf 1745101) (lf 1117024664621220008) (lf 1425454)) (node (lf 12416589993) (lf 113813078204559) (lf 139104933028083) (lf 128657491050586))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 14430134423) (lf 3457327)) (node (lf 7748434236364146507923) (lf 103366643826858) (lf 8265136760400524181660) (lf 3309941)) (node (lf 18143888220177) (lf 963883583378350214) (lf 132507057873069) (lf 102266795671606)) (node (lf 129204361715851) (lf 62128917192721) (lf 1990839) (lf 136355146301546))) (node (node (lf 95118293049483) (lf 12416622741) (lf 123709622509769) (lf 3506497)) (node (lf 118207768879239) (lf 103916399665309) (lf 1013430876934635680) (lf 100065222246416)) (node (lf 106113677861009) (lf 58829979639883) (lf 132507057660081) (lf 126456320278586)) (node (lf 15906250925) (lf 132505178546321) (lf 1024107) (lf 15906250925))) (node (node (lf 113811198697611) (lf 66524279136309) (lf 121510733439131) (lf 3211601)) (node (lf 7969822190145161576584) (lf 1441187618913452080) (lf 15504007367) (lf 117657945423896)) (node (lf 100617059377319) (lf 14027432139) (lf 16443662515) (lf 117661569302606)) (node (lf 1450033) (lf 133605361377491) (lf 139104664527069) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 1089990970819895442) (lf 139104597409980)) (node (lf 44531361898505) (lf 66524279136281) (lf 120960977617050) (lf 3424599)) (node (lf 102814874558603) (lf 106115557171361) (lf 66528037642343) (lf 136349643374616)) (node (lf 127005338427527) (lf 15906513101) (lf 16309313715) (lf 131955220676686))) (node (node (lf 13356032135) (lf 132503030833297) (lf 16443416725) (lf 3490073)) (node (lf 5570224147) (lf 136901614182553) (lf 121510733455517) (lf 3457383)) (node (lf 121508719763613) (lf 12027736546106405347334) (lf 130307900137643) (lf 1753174)) (node (lf 1400875) (lf 114363102445710) (lf 139104664330421) (lf 126458870415456))) (node (node (lf 13624254603) (lf 133603213598867) (lf 53332287348809) (lf 3326259)) (node (lf 99516339658901) (lf 1548349) (lf 1585320401323098144) (lf 3449251)) (node (lf 53330676293661) (lf 14027399367) (lf 139104127393965) (lf 126456051843126)) (node (lf 1053944578930204810) (lf 123709085573321) (lf 2039929) (lf 138554706460786))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 123709622493337) (lf 3227973)) (node (lf 963870385950048390) (lf 106115557138589) (lf 16242229475) (lf 119856431841296)) (node (lf 1008894837687255184) (lf 129207314800843) (lf 1085497268139327664) (lf 138550948364346)) (node (lf 1360113478899417102) (lf 8855446076609906966672) (lf 942139) (lf 1360113478899417102)))) (node (node (node (lf 1543626759) (lf 62126769446929) (lf 7852433491) (lf 1139544861982818492)) (node (lf 97316510998665) (lf 106115288719541) (lf 53332555816989) (lf 3244381)) (node (lf 120409073868939) (lf 106115489988768) (lf 132506789404873) (lf 113260167282716)) (node (lf 1035927981128999046) (lf 1695823) (lf 2007157) (lf 119861129461846))) (node (node (lf 92918464454791) (lf 132504104607889) (lf 1540279456911376406) (lf 3260709)) (node (lf 14161191059) (lf 9150449853405433495704) (lf 139103322218709) (lf 3342701)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 129758144315562) (lf 1917034)) (node (lf 10994736881380184383498) (lf 62127843434573) (lf 1135043461982617780) (lf 136354475212896))) (node (node (lf 11476885643) (lf 7852204085) (lf 66526963769429) (lf 3506487)) (node (lf 1237015) (lf 68723839311917) (lf 123709890961617) (lf 3219847)) (node (lf 53330676293649) (lf 14564335817) (lf 1974385) (lf 136351656640566)) (node (lf 4094042157) (lf 123709085573265) (lf 1693419987324829752) (lf 4094042157))) (node (node (lf 43433863536651) (lf 1396146674501730326) (lf 136904298930329) (lf 3342663)) (node (lf 84122774184073) (lf 139101174472861) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 160532187676712) (lf 981897982156300426) (lf 7852679219) (lf 123158187999296)) (node (lf 97318524510351) (lf 47834460741651) (lf 2072701) (lf 97318524510351)))) (node (node (node (lf 10134560903) (lf 106114751783081) (lf 14832804051) (lf 3285391)) (node (lf 7674566190327676371080) (lf 136902151184567) (lf 53332555702301) (lf 3440993)) (node (lf 1286173) (lf 178126521466952) (lf 132506789159081) (lf 128653330300956)) (node (lf 12416524455) (lf 1504245711217672206) (lf 68727597867093) (lf 136353804124246))) (node (node (lf 110512261177481) (lf 8855301943827363070096) (lf 14564384919) (lf 3244331)) (node (lf 12013756563) (lf 103916399583387) (lf 139103322218653) (lf 3457393)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 13429788191944845393964) (lf 2064508)) (node (lf 129205167038635) (lf 62127843434513) (lf 2039991) (lf 136354877866086))) (node (node (lf 24740957921293) (lf 12148170901) (lf 66526963769369) (lf 3375425)) (node (lf 100615582834835) (lf 106115557187757) (lf 123709823844512) (lf 85771570872336)) (node (lf 106113677893777) (lf 14564270217) (lf 1657386792259289136) (lf 117660227125306)) (node (lf 15906218155) (lf 132505178579089) (lf 16712016057) (lf 15906218155))) (node (node (lf 96216999387271) (lf 828762948696850582) (lf 9150593986187843141784) (lf 3440975)) (node (lf 7969714099905612644488) (lf 9298023808193998979228) (lf 15638257891) (lf 100065759117336)) (node (lf 12081004712) (lf 7315497035) (lf 7718199347) (lf 133053792796736)) (node (lf 96768768688270) (lf 118211795902611) (lf 8389369917) (lf 96768768688270)))) (node (node (node (lf 11208351879) (lf 132504104607919) (lf 16443449557) (lf 3482023)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 123709890977997) (lf 3309923)) (node (lf 121506840682651) (lf 14228750536) (lf 1925227) (lf 1490998)) (node (lf 11879653513) (lf 114363102478534) (lf 139104664576213) (lf 131956025983066))) (node (node (lf 2885804043) (lf 102816485367955) (lf 14430036119) (lf 3506479)) (node (lf 15944596496403) (lf 103366643826842) (lf 9298154428528259072156) (lf 3342709)) (node (lf 35736342732825) (lf 1035945575462789254) (lf 139104127639757) (lf 105565330604086)) (node (lf 129205167022219) (lf 101553901283135817486237712) (lf 1892567) (lf 138554169589866))) (node (node (lf 95118293082253) (lf 16443187381) (lf 136904298930391) (lf 3522881)) (node (lf 118209782145159) (lf 139100906021045) (lf 1859683) (lf 102264245534736)) (node (lf 123705863905425) (lf 12175328519691929477130) (lf 132506990739664) (lf 128655343566906)) (node (lf 15906349229) (lf 132506252353681) (lf 1024091) (lf 15906349229))) (node (node (lf 113811198697607) (lf 35737953558569) (lf 121510733373595) (lf 3162451)) (node (lf 7969822190145161560200) (lf 1441187618913452064) (lf 15504007335) (lf 119856968712216)) (node (lf 96218610196615) (lf 14832738507) (lf 134706483716307) (lf 119860592590926)) (node (lf 35737416622125) (lf 120410953375891) (lf 139104664527037) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce6103820f0e71 0x1ce436d82050dc1 0x1ce61d983908db7 0xe923e5c34f063d) (w 0x2a3e6c3a9068e 0x1b5435147cf81ba 0x1f4e283872c8fa3 0x195a3eac6c70c75)) (q (w 0x12c04047d78daa 0x1f6e1e283a48fb3 0x1bd232fc6230cbd 0x1f7e39a87dd88ae) (w 0x1b123f0c5070e69 0x1f9632c87e38d8e 0xc7a3f3c3030b96 0x1b5431c47e988c6))) (q (q (w 0x1fb636386968fd7 0x1fbe26586c58d8a 0x141c2e447f18b9a 0x1fd636a86c28fe7) (w 0x1b623fbc7d10d85 0x18c23fcc731077a 0xc5c0b786690d22 0x1a9e30f86a68c63)) (q (w 0x192231cc7d70c71 0xd9c24147d78fea 0x1fee1a8851c8feb 0xe9c3fec37d0f95) (w 0x200636a86b28fff 0xf161e283cb063d 0x1ab2401c6c50b99 0xc5c29b86670d82)))) (q (q (q (w 0x20160dd81fa8d5b 0x1aca403c17b03c9 0x81418148098fd6 0x20362f687289017) (w 0x6ec390480f8e42 0x17ac3ac48118e3a 0x1ffc1d448138bd2 0x2056123800a8fff)) (q (w 0x1a8a40bc28304d5 0x75c30346a39002 0x14e42af481983aa 0x207617781349037) (w 0x135c26c84150ff9 0x14aa40fc489090e 0xa6c0bb48218a72 0x20961e684da9047))) (q (q (w 0x1cda413c2e5057d 0x1a62414c72305de 0x20b632e882b8d36 0x136a417c22b0621) (w 0x1a6c33c483187b2 0x2a419c63f0cf3 0x2a41ac1050212 0x1d9a41bc103020e)) (q (w 0x1d6241cc7590bbe 0x1caa41dc837106a 0xf1c18f483d8992 0x136c25984af107f) (w 0xcd41cf484189ae 0x20fe24f883e9087 0xc7c25983c109b1 0x2116420846d08ce))))) (q (q (q (q (w 0x211e25984af063d 0xbb430581dd061d 0x208e15088229093 0x212e25483610911) (w 0xc023f4c45b0fd1 0x187c31e484d905a 0x213e32d81e90c7b 0x1922428c3c1063d)) (q (w 0x1f942e646498daa 0x2156324865690a7 0x1884327485784de 0x216636386868c43) (w 0x1b0c342c6d50d09 0x16b41c3860490b7 0x188c35d485d863e 0x2c4073485f8aae))) (q (q (w 0x188e311864090c3 0x844187486383d2 0xc7a433c2ed10cb 0x112439a48698952) (w 0x21b6342869290d7 0x5da368c6d30da1 0x8440bb46d3842e 0x8ec30b864290df)) (q (w 0x198c18b46178c5e 0x5bc30e86328cc7 0x18ce08782c08c3b 0xaf2437c21710dd) (w 0x21c616b830b03a6 0x1a4a439c2db057d 0x2a43ac1e90fd6 0x6ec0fa48778372)))) (q (q (q (w 0x21ee0dd852e90f3 0x14b243ec21f0615 0x213c180487f89c6 0x220e25084869103) (w 0x1a4c36ac6d50ce9 0x221e1ec8846910b 0x192a444c7370e62 0x894187464b8faa)) (q (w 0x332445c2ed0fab 0x223613084250256 0x204c3af85ed0f39 0x2236054888c9027) (w 0x7ea447c3690905 0xb2438a4185830a 0x141c27948918eba 0x109409180cc9127))) (q (q (w 0x95c06641238156 0x15841a8851a912b 0x85c0fc48978ac6 0x8f415e489982fa) (w 0xd542b2489b85aa 0x187c35b489d869e 0x14429784e8913f 0x7540ef852e9143)) (q (w 0xabc0b982aa9147 0x5c40ba82ac8557 0x22961018302855f 0xaf416080b70495) (w 0x1140258094914f 0x15841c3854a9153 0x146c2b248ab8aca 0x5c40ba82a8915b)))))) (q (q (q (q (q (w 0x22c60cb818a915f 0x1e4459c0750015 0x22de19b83a8916b 0x68c1ac48b98016) (w 0x94c12d82be9177 0x22fe0e98176917b 0x7aa460c19d02ed 0x7540e248c38c96)) (q (w 0x1842462c2bf058a 0x5bc001862d0d9a 0x6a60d481ad0c23 0x1cd20d6c5910e69) (w 0x6b439b45918b6a 0x231e2dd8732835b 0x23263a185bd0f29 0x23242e185bb0e99))) (q (q (w 0x79c31c83008e9b 0x232e1a3833e9193 0x173a466c025074d 0xe923ebc26f0fae) (w 0x71a465c3a91196 0x233e0fd81f903a6 0x234614082830e0d 0xc7a469c1fb0e39)) (q (w 0xa1c2e648d58792 0x1df42da878a91af 0x236e0bd84f491b3 0x237602780510a65) (w 0xf8a46fc3670751 0x23862b0856306a2 0x238e025804d0a65 0x133626686c50b9d)))) (q (q (q (w 0x14b2472c5070b9d 0x200433a48e78a72 0x187e30f865a8ceb 0x7da400c58f0c09) (w 0x187c35b48e98376 0x163c16386088c3f 0x23ae29c86048d6f 0x1cd4476c2830e45)) (q (w 0x23c6114817691df 0x16c427348f385d2 0x170427348f58b66 0x129443448f78b7a) (w 0x122a47cc48310d3 0x2c47dc10d07fe 0x23fe20f85ac91fb 0x2002480c85504d9))) (q (q (w 0x43424348018a6a 0x182c13186049207 0x7540ec81f6920b 0x24260ca81f6920f) (w 0x7ea485c2590b59 0x98c2d6490d809e 0x122a487c60b0c0a 0x163c3034911887a)) (q (w 0x245612a82489227 0xc2a48bc4190809 0xf241d349198526 0x24762ae85489237) (w 0x79a48fc50f0abd 0x108c30549219012 0x19fe366867e9247 0x13361de85070999))))) (q (q (q (q (w 0x20fa338c6cd0ce1 0xf3426a483f893a 0x249e16d8608924b 0x24a61a6834b0349) (w 0x81439d82030dd9 0xa1c3bc473b83c6 0x24b61fe848a9257 0xea2352c6c70d49)) (q (w 0x127c18f4335866a 0x24be20e831e8d8f 0x8da195c32b073d 0x68428d493182ea) (w 0xc7a28dc55f0ac6 0xd5c18f4933883e 0x117418f4935883e 0x76417a493788b2))) (q (q (w 0x24ee235831e9273 0x1b1a49ec7f709e1 0xf1c428493f893a 0x2486490855490a3) (w 0x19024a0c3cd073d 0x96c187464190be 0x98c2d7485f8622 0xbac09746018c02)) (q (w 0x674156405d80ba 0xc7a4a1c30f061a 0xe1426b494587b2 0xc6418e847509b6) (w 0x252612282c4928f 0xc324a5c2d70581 0x135a4a6c31103b2 0x18124a7c4d9069e)))) (q (q (q (w 0x24a419f4951883e 0xde01b831e92a7 0x131a4aac3490679 0xef4265484d909a) (w 0x1ae634d86b892af 0x12224acc19702ed 0xe7a4adc4a906ca 0x1284304495d86ce)) (q (w 0x258642a830292bf 0x9342b7861702dd 0x16be20f85ae8c2f 0x258e245837f090d) (w 0x259605b82b50221 0x13624b3c28f10dd 0x3b24b4c16307aa 0x139a015c02b051a))) (q (q (w 0xdc2146c5bb0b7e 0x25ae243848300a2 0x16b24b6c2d105fd 0xbfa4b7c2590b06) (w 0x5641f2485390a6 0xc7418d84d509ae 0x25ce1c5854a92e3 0x15924bac22b0ac1)) (q (w 0x21b426549778a1a 0x54c1864979885e 0x11b4233831e92f7 0x7f4282856492fb) (w 0x25fe14583030b9e 0x251249dc4651275 0x7744b9494587a6 0xaf24b9c5650abe))))))) (q (q (q (q (q (q (w 0x173a4c0c25904c6 0x1fbe28384570fde 0x260e18f83f506dd 0xe92484c90903f5) (w 0x14aa4c2c0510092 0x1ae434c49878a7e 0x132c44283908d33 0x1886310868a8d73)) (q (w 0x131a442c2a302ed 0x1542343c6870fda 0xec426547ed8766 0x262e11483109313) (w 0x7024c6c1950319 0xb644bd498f83ae 0x19ae33583169323 0x264e2a681d70a65))) (q (q (w 0x2656068814d12f1 0x1942345c69b0d15 0x841cf46518cc2 0x1a642624997874a) (w 0xf344cb49998aa2 0x26760b0830c9337 0xecc39c86750aa1 0xe7c4cb833e933f)) (q (w 0x268e1d985549343 0x13ba127c24f0b35 0x216421649a58a0e 0x199c18b49a78d2e) (w 0x26a61b189a08ccf 0x120a4d5c31f10a2 0x13124d6c365093e 0xc5a4d7c42f10da)))) (q (q (q (w 0x74435646698cd2 0x26c636285c88d5b 0x18124d9c10f0915 0x14c1b749b5894a) (w 0xbfa4dbc52d0a56 0x26ee2e789b98fca 0x167c4dec4af0c09 0x136420e84da937f)) (q (w 0x270e24e87f49383 0x18124e2c2d9057d 0xc8c39c49c7908e 0x272e059800a9393) (w 0xc0a286c50d0abd 0x2b444a49cd8502 0x18062118600912b 0x26524b8c4b112e1))) (q (q (w 0x186400149958896 0x186e30d80028c33 0xa309c6130005 0x18b40b740038c2a) (w 0x5be317816e8c2b 0x189a18bc665062d 0x198431446278d36 0x18ae330862a8c53)) (q (w 0x18d2316c6cd0cd9 0x1b3c18b462f8d9a 0x184e3608612862f 0xa31ac6c10ccd) (w 0x1ac40b740038d62 0x1986348868082df 0x19a230cc6910c31 0x195432346658d22))))) (q (q (q (q (w 0x186e32a861a8c8f 0x247232ac41912dd 0x13c4504667870e 0x7740b888ac8cd3) (w 0xe2c2b1466d8a96 0x142428586308d03 0x142e02781c48a13 0x2312318c113057d)) (q (w 0x1552348c0090172 0x1ac6180869b8c3e 0x10b2360c22b02ed 0x1b02366c5cd10b6) (w 0xd844d046c1844a 0x22862a1851a8d9f 0xe9c1cf804d06e5 0x15940ee854a915b))) (q (q (w 0x77c2a4454b8abe 0x24764de88c58c12 0x1a82167c2cf0c39 0x56426c46a18c36) (w 0x26f625a83d512df 0xc0c3f2c7e50b9d 0x157c0fe8505139f 0xb6c30549d18ac6)) (q (w 0x1b3606886cc93a7 0xe9a442c29d1109 0xdcc0268005067e 0x19d41c849d59342) (w 0x14d429549d78aa2 0x276e20c860893b3 0x15324eec2e50c11 0x264c29549df83ae)))) (q (q (q (w 0x278600f800a9327 0x26da366c2870d99 0x1adc2e649e38a72 0x2a35bc6c305fe) (w 0xf407d40db81b6 0x279e173817693cb 0x27a611282d7061d 0x1812462c8c50c09)) (q (w 0xd9c4c949eb8b46 0xc0c30f85569327 0x98e131860a93db 0x21324f7c37f0a55) (w 0x21b421549f1828e 0x46008832893e7 0x12ee25c84bb063d 0x19ee17f865f0cf5))) (q (q (w 0x5da4a8c41d12a1 0x243a4fac22d044e 0x8bc18749f792a2 0xd2c1a3855e93f3) (w 0x158c1a8856093f7 0x1986330869e93fb 0x461c980110721 0x14aa34fc22f0ac9)) (q (w 0x93c2e744e389c6 0x3c30d424f8b92 0x27fe1ca83910082 0x10ac21780a707e5) (w 0xfcc4ff86829403 0x29e215842f014e 0x2a501c38106e1 0x1a3c24d4a05820a)))))) (q (q (q (q (q (w 0xd94295449b8c6a 0x1041af46358a76 0x1ab2347c3950722 0x141c2a8855706f6) (w 0xbfc41684c686f7 0x43c1b684888d5b 0x28261ad8392940f 0xb02505c47f057d)) (q (w 0x269c2634a0d85b6 0x283e2bc852c934f 0x27c2508c10b057d 0x95412549f18592) (w 0x285616282c11427 0x285e1a783551035 0x6fc50cc1070581 0x37406c800a9437))) (q (q (w 0x122405c8404943b 0x28864a284d8943f 0x3fa348c0bb0d21 0x223618680fd111a) (w 0x288e16b81b70581 0x1222512ca171061 0x101400480b906e2 0x143c2734a2792d6)) (q (w 0x28a629c881b136e 0x3f407f80a90199 0x28ae17181768153 0x12ae25584a7063d) (w 0x277a516c22f0621 0x277e29585330716 0x28be34786710cc5 0x11a62388469063d)))) (q (q (q (w 0x11c620e83850f95 0x120a3e5c53b0abd 0x228c3054a1f943e 0x41424348a38a82) (w 0x28ce177860a9463 0x182a4c3c365130d 0x182251ac54105c6 0x28e62d28a3785be)) (q (w 0x19ca51dc10d0015 0xd6c4ec461b8c36 0x28f64a2881a93b3 0x1f2a51fc23d02ed) (w 0x89c2b347cb928a 0xe2c1c084828acf 0x279e17589e69483 0xd7a521c385063d))) (q (q (w 0x3c18a83ef0c36 0xe54053842b0082 0x1a4c36a86850e72 0x3e1d984c5135e) (w 0x181a020c05f0129 0xb5c185461b8a8a 0x277c18e8a1e8e73 0x10543fa49af9326)) (q (w 0xd861b08a1e948b 0x1fd2523c5410c0d 0xc7a524c4230832 0x26ba4f5c86913d6) (w 0x1a642aa49af86ce 0x293625584889497 0x10b42158013064d 0xc7c29f890e8027))))) (q (q (q (q (w 0x291620e8a44864f 0x131a062c0c50179 0xba40bb46c58d8a 0xc3411188f2949f) (w 0xbb452748f38622 0x294e18d84bc94a3 0x1872479c15d11e5 0x9b2104c209041a)) (q (w 0x43c00545718ae2 0x55c1864a55821a 0x24be1bf892e94af 0xc3418782231045) (w 0x4342454a5985b6 0xd8c3ed4a5b8802 0x23561e188d48fb7 0xc7a4d4c3191351))) (q (q (w 0x297629c8a1712a2 0x19b628d83810cd9 0xb124bac51112e9 0xad42434a5f848e) (w 0xfe4304858d14c3 0x199435e4a638b3e 0x299e34c84ca94cb 0x11242654a698aa2)) (q (w 0x28c62008a3094d7 0x243a4d8c9b10995 0xc7a536c31d0a86 0xc742a44a6f870e) (w 0x255c34c855694e3 0xcbc1d34a73877a 0x29de1f8842c94eb 0xc9a53cc815057d)))) (q (q (q (w 0x285c4564327908e 0x211a456c3190692 0x29ee26d84d908d6 0x181a53ec5a10c11) (w 0xe2c2af4a7f8b42 0x15144424a81863e 0x2a1605d84049507 0x181a543c3c11275)) (q (w 0x7f41854a8983ba 0x2a3616a81769517 0x292e1de8a4b12ad 0x14c2547c4df09e1) (w 0x2d400545318b02 0x1d262f487489523 0xb12549c28b0e9d 0xa2c3564a958376))) (q (q (w 0xb740bb46ad88ae 0x12c418f4a9785c2 0x9541624a99896a 0x42c1604a9b8582) (w 0x2a7e4be8164953b 0x7e2550c2e50c15 0x6ec1604aa380ee 0x2a9e2738532954b)) (q (w 0x100a554c07d0751 0x63c0fd4aab882a 0x9543044aad9212 0x2ac601381fa955f) (w 0x120a363c41d0d8d 0x121a559c4890172 0x171255ac41d082a 0xdca55bc4e50b1a)))))))) (q (q (q (q (q (q (q (w 0x253c23a4ab986fa 0x2af612082bc9577 0x14cc296838106dd 0x11cc18d8476957f) (w 0x93e532824e88e7 0xc4223bc3cf09b1 0xc32532c2290542 0xb9e1738ac18536)) (q (w 0x2b0e17281030265 0x273a562c07b03f1 0x13ca4e7c2050a0e 0x4e23fbc5cf0fee) (w 0x63a563c1350156 0x1f8c3f94ac98336 0x266434b85f11597 0x7d22f8c507098a))) (q (q (w 0xb5c5464acd8302 0xb0405b82bc951b 0x2b460ec8562959f 0x2b4e425832d063d) (w 0x2b562bd84190b59 0xebc1c883770aa1 0x1f4435986a90cf2 0xebe0a2870a86ef)) (q (w 0x2a56bc869090d 0x1c7456cc07d00fe 0x2b761e4839e95b7 0x13c256fc2590495) (w 0x85444b46a38d46 0x188c0f34ae182e2 0x190632081e895c7 0xbda572c37d07c5)))) (q (q (q (w 0x215c1814ae784aa 0x122420b8a4290af 0x5c40e34a438916 0x13c4678aad031e) (w 0x2ae41d341c7955a 0x2ae60dc8a14919f 0x153242bc28110ad 0x263c2954ae98716)) (q (w 0xd1c521498f8a66 0x14ca575c3a9074a 0x14d42974aed86ce 0x1856317861495df) (w 0x2732317c38507d5 0x18e40f249cd840a 0x2bc611287388c73 0x9ae32b864904d5))) (q (q (w 0x2bba579c1df0a99 0x105c2444aef834e 0x152257ac9b3080a 0x105c2024af783ba) (w 0x246e197891a95f3 0x2bee18f83f915ad 0xc6c25289db15ad 0x136c258885093b7)) (q (w 0x151e2a3860a95fb 0x184257fc349067d 0x157a02ac05500ae 0xe0429946118a26) (w 0x1b436c4b018a5a 0x1caa582c7251607 0x8143914b078766 0x2c2e1db85569613))))) (q (q (q (q (w 0x131a534c3b314d1 0x14f42964b0d8932 0x1c8c33d89c8961f 0x1c9c398872d0e4a) (w 0x2c461d983928cf7 0x1c8c589c1470e15 0x14b457982c0962b 0x15cc2774b179602)) (q (w 0xc8c34287d10856 0x15ce0de81fa89df 0x2c6629a848d13a5 0x7c0248acf0015) (w 0x2c6e16081f703ea 0x1244f04b1d8362 0xc3a4f0c1f703ea 0x105c2034b1f951a))) (q (q (w 0x6c40bb4b2188fa 0x181c21185ac9647 0xaf2593c60b164b 0x1b142e64b2984ea) (w 0x2cae05d848a8d8b 0x9d429681df0579 0x1daa596c1b711ee 0xaf23b5c7710646)) (q (w 0x65c0fa4b2f84b6 0x2c9451a4b31833a 0x13c2592c2e30a82 0xb8c4534b338fa2) (w 0x2cde20b8402966b 0x2b82491c9230b59 0x15042964b398a8a 0xb0259ec1b31677)))) (q (q (q (w 0x2cba483c1b1120e 0x248c2d54b2f84a6 0xed41de87868b57 0x2cfe29e88969247) (w 0x1fba5a0c9450ac9 0xe4a5a1c14b077a 0x14e42b04b458daa 0x122c4b18370968f)) (q (w 0x258e2ce860686e3 0xc3253bc68714ed 0xe2c2a44b4985aa 0x182430381bb1697) (w 0x2d3e12f8b2f169b 0x14ca55fc1bb157d 0x16e455b4b518376 0x2d4e5988176956f))) (q (q (w 0x12fa5aac2d705aa 0x253c5abc3190636 0x181c5a5860896b3 0x7d40dd88aa9697) (w 0xb545a7830c96b7 0x16ec23e8b36969f 0x5fc5514b5d8b1a 0x6e400581771547)) (q (w 0x1cc0054b5f8362 0x2d7e5af81f700ee 0x8640bf807703e5 0x2d86297872e83e7) (w 0x79c1c981a706ba 0xc7a1aec71d00da 0x7e21eac3d507b6 0x5da5b1c01d0046)))))) (q (q (q (q (q (w 0x8540bb4b6583ae 0x12f25b4c21b16cf 0x12ec1c2884710d2 0x77458e4b6b8846) (w 0x4242444b1d83be 0xc641f44b6d86da 0xecc26443e787ce 0x177c49f872887d3)) (q (w 0x154a5b7c8470e6e 0x2dce1028b718a0e 0x3da5bac22d02ed 0xb9454e4b77806a) (w 0x2dee16d830a96f3 0x1ccc5bec5e50e51 0x14e413188ea96ff 0x181c5b5860a84c7))) (q (q (w 0x1b54504835c96d7 0x132434e86930c46 0x1c743918b05029e 0xeac0fe8215044a) (w 0xf2439283d90e56 0xc6447083dd0db2 0x12341e483d907ba 0x23821aec5450c16)) (q (w 0x14845b04b818632 0x1b540f3839306b6 0x132434e86930c46 0x8540e9871d160a) (w 0x1c2c0a28b8103fa 0x12341ae8729095a 0x1cac1d585450c16 0x1b641e4872507b2)))) (q (q (q (w 0x7644fe435d87ba 0x1cba1aec54506ba 0xe1446481ab1146 0x1c8416383e315ca) (w 0xbcc385814305c6 0x1c8c36c8203160a 0x15141ae8b6b05da 0x2cfc27b856087b3)) (q (w 0x23240d5872f161e 0x211c4a286050b46 0x5c4582820307b2 0x1c840ec81d5058e) (w 0x1c2c36c814305c6 0x2dac176872305e6 0x7d20d5c54506ba 0x15840ea8b0f09f2))) (q (q (w 0x168c5708b6b03b2 0xd744238605128a 0x6ae2a281ab0e3a 0x1ccc0d5896b16f9) (w 0xf4c302859f0832 0x15141ae8847128a 0xf662f5872e8357 0xf8c57283851146)) (q (w 0x2dac17187210356 0x26c20d5c54506ba 0xf8e2df87270892 0x181439a88970b1e) (w 0xf0c1d584a513d6 0x14141e6872b11aa 0x50c0d5880d0ac2 0x1c2c0ec81710db2))))) (q (q (q (q (w 0xb8c390872305e6 0x15141ae8b6b05da 0x225c28283e28357 0x18142c787350ac2) (w 0x17b439489eb094a 0xf5c395831f028e 0x1c2c39181ab07be 0xbcc0ec82ed0e42)) (q (w 0xeac1ae8b6b05c6 0x181a0d5c54502e2 0x1cba1aec5a505be 0x1cca1f1c7290bd2) (w 0x1cbc2d884f98bc6 0xd74406c5390a43 0x17f40ce85d89147 0x2d8628a855f0aca))) (q (q (w 0x17bc423888908d6 0x178c39748898a9e 0x11c45c1c81b1703 0x2c144314b858a2a) (w 0x168c26488d50d3a 0x1c8c2ec814f02f6 0x8ac0ce86d90e3a 0x14540fe89f516d2)) (q (w 0x2e02431c3ab0e3e 0x2e145b08863168e 0x16c42d987330e5a 0x1234444872b0b6e) (w 0x2d1c29048638a2a 0xa8c5bd48898a2a 0x2d864a284d48547 0x1bd25c1cb830e65)))) (q (q (q (w 0x5ac0548323132a 0x157446a8aa10e4a 0x2d843958b830756 0x67c39185d90b46) (w 0x22244fa822b033a 0x1c7c2d888630a2a 0x1cb42da87270b6e 0x23ac5c048898b66)) (q (w 0x16c439988890ba6 0x8ac5bd486390c6 0x228c43181769113 0x228e2f3873290c7) (w 0x218c4cac7210b62 0x2a8629c860690c7 0x1c725c1c81b0a41 0x16343994b8590fa))) (q (q (w 0x2e261ee831e970f 0x18225c5c10b090d 0xd5428e4b8d85e2 0x14761b6800a86ab) (w 0x1b325c7c83303d1 0x6ac2b146cd889a 0x11ac367893a8357 0x2e461b383a488d7)) (q (w 0x2e4e1e7807b0749 0x1c845cac5e10e6d 0x1941c183a2972f 0x27402283a3824a) (w 0x5fc03d8aad0132 0xe8c04e4b998332 0x644002801f0132 0xe921d1c1991732))))))) (q (q (q (q (q (q (w 0x11409280650706 0x1ec0fb8099013a 0x6641d180270322 0x4962e18726808b) (w 0x6463a7844d0ded 0xe0e224844d0e01 0xe0c383844b0f5d 0x1e4422b86fc8707)) (q (w 0x1bf614983108747 0x1c0618d831d07c9 0xe8e1c183a30f2d 0x1352383c04b03e9) (w 0x152430747918756 0x1c9a3cbc31d095e 0x16dc2e187350892 0x1c1e38381f89733))) (q (q (w 0x2e6e18c897d1061 0x1caa5cec5b90e65 0x207a5cfc6d9029e 0x11644284ba18946) (w 0x24dc26d4ba389b2 0x2e9e06380fe974b 0x1b1a5d4c5a7063d 0x7743334bab88ba)) (q (w 0x2c8605c8b208ccf 0xb9a5cfcb9f0e45 0x57453242e782a6 0x26d62cf89b494cb) (w 0x22b2308c3c90c21 0x5d459248ad869e 0x2d3e0ba8b4e964b 0x1b3a59fc171167d)))) (q (q (q (w 0x129453146cf8632 0x38c00380e494c7 0x3960048ab881c7 0x1ab2514c3191451) (w 0x75c2a446ad829a 0x13fc2c384e69573 0x242e2be890a975b 0x2ebe028847f06e5)) (q (w 0x44600280070221 0x2baa5c9c3671725 0xabc1854bb186ce 0x9c27d8ac89767) (w 0x1e341da86f289f7 0x1b5c1da870e8de7 0x2ede147830a976b 0xc8c2794bb982ee))) (q (q (w 0x2ef61be836e9777 0x1e363c683230f71 0x2efe0b985c10319 0x93a5e0c04f13c1) (w 0x58c36c424f8fc6 0x2f0e1d983b70e56 0x1352497c92f09b1 0xc6c18e841707ca)) (q (w 0x2f1e2de8732978b 0x7025e4c07b074d 0x706296852b00a6 0x1e02182c3050c0d) (w 0x2a5e5c6e9076e 0x1f843964bcd80fa 0x14b4580854c8fc3 0x141b588ca8a9b))))) (q (q (q (q (w 0x2f460dd8b1a979f 0x44a0d5c5450355 0xf340b34bd38162 0xe340324bd587a2) (w 0x2f5e0248082871b 0xafa5ecc0b1057d 0xb540ba889b0a16 0x2c40c6827697b7)) (q (w 0x12844e9418d800e 0x2f7e29c89d297bb 0x5da48cc22b1231 0x15143054be18526) (w 0x14cc15b8a4297c7 0x186a5f2c3670792 0xaf25f3c5450b56 0x5da13ac27503ae))) (q (q (w 0x26040bb4be99136 0x226c0f6830a97d7 0x16d43934bed85aa 0x5be0b7865297df) (w 0x2b3c16080510225 0x6460c887428ca7 0xaf456785b10495 0x2fc628385ca8e87)) (q (w 0x2cae0868b2b057d 0x139a5f9c2410e65 0x42c2444bf5830e 0x1f4e2dc87d297ef) (w 0xc4416b82d511e1 0xcc0bb48f1861a 0x51447886d897f3 0x2fee0a387230276)))) (q (q (q (w 0x7da5fec36d1365 0xb8451f4bff8442 0x7ea600c2c50582 0x8a451f4c0380ee) (w 0x91415e4c058446 0xb6408182ba980f 0x302e104866a9813 0x2c92239c4d108e5)) (q (w 0x301e16b81b7180e 0x16b2606c8370e15 0x29c65a58b2714e2 0x11fc3294c0f84be) (w 0x28ae16f8a2a9823 0x2012609c2430579 0x7745934c1591c6 0x7742964c1794e2))) (q (q (w 0x81c36c4c198a9a 0x30760ae88f09837 0x91460fc23d14e1 0x308e2ed87329843) (w 0xb6c612c7370b7a 0x30a61e68564984f 0x2b32615cacd0e39 0x1bd2616c71d042e)) (q (w 0x1c2c0a08bfb0542 0xb5c16a817705b2 0x30be2dd872697f7 0xe640414c318892) (w 0x2782619c53311c6 0xc8c3924c35821a 0x24b456c8727186f 0x148c27a8c3514be)))))) (q (q (q (q (q (w 0xc440468c3309be 0x7dc598817902fe 0xac438e881116b6 0x22ac2dc872d0ac2) (w 0xb5c16a81770456 0x161c1624b5b85b6 0x16428487349867 0xf4436c88f500ae)) (q (w 0x94420983230e4a 0x30cc08081190236 0x137c29284f109ea 0x29a02bc5b90e5a) (w 0x2f9439240598646 0x1cd42cb8c3100b2 0x16ec39380570b62 0x16e43968b5b02f6))) (q (q (w 0x176c2ef87330e52 0x158445585350bf6 0x8ac613871f058e 0x18ac16b82d502ee) (w 0x1f4434286d50d3a 0x132434a86d10d26 0x1cac24c8bfb0756 0xb6438582db0e6e)) (q (w 0x290c15b852e80af 0x165c02c872506ce 0x16ec39384490b92 0x177c399872f0e52) (w 0x1cd439685db0bba 0x145c28a85110ab2 0x1a143f180570a0a 0x132434986970daa)))) (q (q (q (w 0xb5c16a81770756 0x1c2c16d87370932 0x15e3958bfb05b2 0x162053c3671341) (w 0x1b640538725076a 0x165c14386f502ba 0x1f8c39785fb0b9e 0x177436a86850da2)) (q (w 0x131c34986950d2e 0x11e42dd87270892 0x4662ed87330e5a 0x1cd408c85df0e51) (w 0x145428885350622 0x158c28281a30a2e 0x1c7c16380570aca 0xb6c39b8499184e))) (q (q (w 0x5dc11582d90e16 0x1cac5fd82d705aa 0x11242d8873480af 0x16ec3938323001e) (w 0x176c2ee85df0e66 0x4662d88c22801f 0x24a2128c5b10e65 0x2574114804504f2)) (q (w 0x1cbc36c85cf014e 0x17741d583bd0fc6 0x131c2f887290d2e 0x16ec39384490bbe) (w 0x1cd42ed85070e66 0x2fec00787250232 0x126416b82d502ee 0x1c2c16d87370e56))))) (q (q (q (q (w 0x309c02b873105b2 0x176c5ce400f8e5a 0xb6c39b800f008b 0x135c0cf888c801f) (w 0x1f5a02bc1610622 0x29e143844d01a2 0xafa08ccb2f16a5 0x213c17e44f585be)) (q (w 0x14560d88ace8a13 0x165e3c1817b0e81 0x218a2e4cb6b0ac5 0x218a2fdc30b044a) (w 0xc7a2fdc5fb05da 0x2a0c2fd469587ae 0x1b4418285608da3 0xc162fd85d70baa))) (q (q (w 0x181a2eac2db0579 0x178c3af45d785b6 0xba418645fb8bce 0x79c41983928da3) (w 0x8ac1128a4e8ebf 0x1d3c0bd87b69067 0x24a61e88564911b 0x15ae2e5856b09e1)) (q (w 0x792521c1b71675 0x8141804a4f834e 0x191e32386be9507 0x1b6e39d86db0ee9) (w 0xc3a119c19d0465 0x24044e6473b843a 0x107c23a49018502 0x2cee111830e883f)))) (q (q (q (w 0x7e25a9c3230729 0xb341674b5b82fe 0xb3e0dd8b78859b 0x5da5f2c03f035d) (w 0x19aa5fdc2130432 0x14ca248c4950922 0x2f940f44c2386da 0x114c4c44be583ca)) (q (w 0xa1413e861c9313 0x30ce081800a984f 0x154a61cc103057d 0x2a2fcc5cb0bf2) (w 0x6fc3194c3b9436 0x30f620089028c67 0x265a61fc1bd03ed 0x14a42454c4186ce))) (q (q (w 0x266a294c4010b1a 0xd8c297499b86ce 0x14ba622c53b1887 0x312629d8c4786ca) (w 0xf52625c3cf09b5 0x313626d84d70962 0xd82627c3c10d9d 0x25f21b0c31d093e)) (q (w 0x14445a34c518782 0x302e1dc8c0a98a7 0x2b2262ac9fd10d1 0xe1c4be4ac9803e) (w 0x316642884d498af 0x1196510846509ad 0x4e262dc58f11d5 0x119c1ea44218842))))))))) (q (q (q (q (q (q (q (q (w 0x182262ec4d709b2 0x18bc1d24c5f8b3a 0xa6c4ce462f8f9a 0x31862f38794933b) (w 0x158c44e838b063d 0x24a61178928913b 0x136a631c29d0619 0x12c425a88511276)) (q (w 0x136c25a893a98cb 0x167c3044c6789b2 0x31ae29c856298d3 0x31b63f586b316e5) (w 0x2272637c16308ed 0x110c26a4c71883a 0x163405c8b5c98e7 0x135c62b89f696bb))) (q (q (w 0x135a62bc4a109b2 0x13c5754c75908e 0x14ba63bc53311c6 0x2e2263cc1d303ba) (w 0x96c30343d787ae 0xf7448f4b8984be 0x143c1ee856498f7 0x184c312807098fb)) (q (w 0x1896251896e80e3 0x13644e0889d09b5 0x25be28b831e913b 0x317263fc93b09ad) (w 0xa445d34c5d82be 0x5dc5288b3a8523 0x17742ef879c974f 0x1dec2ef876c9903)))) (q (q (q (w 0x320e2ed87a08ef7 0x1e2a50cc1b91431 0x131c2648449076a 0x7f41d58098990b) (w 0x322603f81f8990f 0xc0a645c9e10e39 0xb4a105c27f0416 0x1f4484416f82de)) (q (w 0x320e2ef8c8285a7 0x32362ee85db0f75 0x300a647c32311b5 0x1fc0fd4c038376) (w 0x131c22486f09923 0x2ed45354c85990a 0x1bcc535471b8e36 0x321438d84990f92))) (q (q (w 0x1b8c1d986ec8de7 0x17943e346ed9246 0x7da38dcc830f4a 0x1bda491c1b10426) (w 0x1bea37bc8d11526 0x1bd2468c8d11256 0x14fc621492b81a2 0x17942f487ba9527)) (q (w 0x1ea261dcc3b176b 0x71456747a98bd2 0x1e22621c24b0012 0x2f8a641c7850bc6) (w 0xa0c36e4c8585c6 0xc0417f82030de2 0x325628b85649927 0x280a64bcc5302ed))))) (q (q (q (q (w 0x268a501c0530a4e 0x1a641f449a3840a 0x176c3ca46999346 0x125c249866a9933) (w 0x5ec5c78b529937 0x32765ce872c971f 0x1e925f1c2f317c5 0x17cc4294c9f8bc2)) (q (w 0x178c3d045f38bee 0x44a2fbcbb50f3a 0x13d23cec005000e 0x1e225dac177147e) (w 0x3240984ca18bce 0x17b464f4ca3894e 0x30e61218c38993f 0x1cda138c8c304e1))) (q (q (w 0x53c36b48c38bbe 0x5ec396414f828e 0x1b543428058994b 0x2eee0bd8bba994f) (w 0x32043d285e90f7d 0xa0c22485ce8f4b 0x32a612082be9903 0x1e7e3e185df0f3d)) (q (w 0x1f0e3a082830f15 0x22aa655c1470e1d 0x6aa656c56103be 0x141454741ab83b2) (w 0x32be0d088be951f 0x17ec3b185eb0f75 0x1e542f187928f77 0x1e561768be68f27)))) (q (q (q (w 0x2a2a3dfc5e30f7d 0x17ac3904a8b9046 0xba45a54cb18e5e 0x17a43d14cb382ea) (w 0x306c39847bd8f7a 0x17ac2ee87669837 0x8ac5464cb58e5e 0x177439b4cb7861a)) (q (w 0xba45604cb98e5e 0x5cc0ba82349977 0x28b60ae8a2c997b 0x30721d7c3af0db1) (w 0x327c41c4c1d852a 0x327e1d987309073 0x17862f385e10f8d 0x17843b385db0ec5))) (q (q (w 0x1d9e2ef879a8bc3 0x24860d385351241 0x1c9c39a844914e5 0x32fe60d87310db2) (w 0x25ea660c2d71675 0x8941854cc393ce 0x17942f68762998b 0x1d642f387a08ec7)) (q (w 0x53437a47598ec6 0x1bfc2f28704829b 0x1d142f6873c8f43 0x1bd40a0870a998f) (w 0x25d629c89749993 0xc34185822f02cd 0x333627c872e9997 0x52e36c814b0de9)))))) (q (q (q (q (q (w 0x263a667c293105d 0x55c4fc4cd186ce 0x295e1778a5699a7 0x7023cac1750f29) (w 0x1efc3e341c18a72 0x24c5c847bf991a 0x2edc18682350116 0x16dc5928177051e)) (q (w 0x2f6c53847c785b6 0x332a646c2db147e 0x2f6c131830d023e 0x28fc15f8177051e) (w 0x335616d83050f2a 0x1224245858b13bd 0x1d742f587b299af 0xafc4ed8a8499b3))) (q (q (w 0x2a1608584ad1716 0x1ce25edc23d17b5 0x2d1239cca3f180a 0x14ca5a2c693076a) (w 0xbb46624c05837e 0x33541498888998b 0x2a265448b4a9113 0x16ac523c2ed148d)) (q (w 0x228a66ac2ed0a82 0x1a4a66dc7210b7a 0x1c941d984cb09de 0x170c08987270f8e) (w 0x175415f81bf031a 0x88c1148739191a 0x141c53986d914ae 0x2dec0fe85b70e6a)))) (q (q (q (w 0xb6c186813b0e66 0x30942de88890e62 0x78c26180e919b6 0x3a65cc85c10e5a) (w 0x13be39785bd09f1 0xa5c1498177180e 0x336c61280e9051e 0xa5e0ee823481d3)) (q (w 0x1c8227cc20714e5 0x277c50f47399146 0x14aa3e3c31d06ca 0x98c089853908fe) (w 0x5dc0c6804f17b6 0x2bc451f85d5057e 0x170411584e705b6 0x170c65f488996f6))) (q (q (w 0x1cb42db87350a0e 0xebc44487310b82 0x16f460e8c251322 0x3a466d86f5052a) (w 0xbac3ea40e983c6 0x228e1bf8bae8fab 0x1b6a0f0c1e10719 0xc143ca438d83c6)) (q (w 0x1e560ba8cd48db7 0x15a059c0b317b1 0x12bc48e40578542 0x26460ba8be6923b) (w 0x63252bc4151789 0x30ec3b1418d816e 0x2a161728a84975f 0x24725e2cc110581))))) (q (q (q (q (w 0xa3c5f6491d8b3e 0x1f1e31a87c697b3 0x5da5edc3b516a5 0x123c36b4b2d965a) (w 0xe1428d46e78dce 0x181c21184bd0632 0x141c5394be78c16 0x18245368ba894e7)) (q (w 0x32f45db4ba990d2 0x74c0e24bed85d2 0x1bf611486fc980f 0x1cda368c28f0da1) (w 0x30763998c118bb6 0x257261dc44d0de9 0x30dc3964c8d8642 0x163c4af8728986f))) (q (q (w 0x2c9c29a8b70997f 0x78c5f68c1b0e62 0x2cb25f6c2db0e6a 0x22264448293051e) (w 0x1f8c2f28cbf0fe5 0x22243988bed0d6a 0x78c16d85c10e5a 0x1cac0b1815b0e6a)) (q (w 0x1c82444c73301d2 0x33344448bed8bce 0x58437a844d184a 0x1c9c39a80e90e56) (w 0x1c02444c5bd0e66 0x23fc2d684d51492 0x1b7a65fc4a112be 0x1be2377c6ef0bce)))) (q (q (q (w 0x274a37cc7050bce 0xd86250836115ee 0x2d22444c5b71111 0x270423a4af7851e) (w 0x251c1f28b4989b6 0x9545df827699ab 0x2efe1218c0884ab 0x1086258842109ad)) (q (w 0x1ec63d685db0f61 0x302626c87fd143d 0x136a54ec2d91539 0x119c5104cdd92fa) (w 0x179c3ad4cdf89ae 0x338607487ad8f5a 0x27dc66a8a450ccd 0x136426b894f1812))) (q (q (w 0x1bf467087590942 0x222418682db0622 0x217426c46fd983a 0x15c2368467108e) (w 0xc3416d8ce10dfa 0x29444448c1d0da2 0x15e4448c1d061a 0x15045b28a3f0ba9)) (q (w 0x1822233cb27182e 0x2a2237ec4d711fe 0x12bc2d681770f2a 0xc3c23387ad0dfa) (w 0x1b4407480570526 0xa4c5288889183a 0x5da02bcc1d00ae 0x1b4402b888b199e))))))) (q (q (q (q (q (q (w 0x16f42db8889183a 0x3a625084d880af 0x15c233c2170e39 0x7d40dd85e08b5b) (w 0x21e2368c71d02fa 0x15c36846fd82fa 0x2a2d6c5ad0f7e 0x35c31846d18486)) (q (w 0x6ec5f4463184ee 0x1d5c224875a90bb 0x84442e85e08eaf 0x2f442f048798616) (w 0x1c742d688790612 0x9da2d6c7bf00ae 0x7b40dc81130162 0x15320f6c2bd057e))) (q (q (w 0x1efc2f082d70376 0x15c38e85c109ce 0x9d40bb45ad8b5a 0x87c147889704eb) (w 0x246402b871d1996 0xa545c248798b5a 0x2efc4f082ba852b 0x75c0fa887904e6)) (q (w 0x87c147889702ee 0xa5448c871d10fa 0x17042f080570b5a 0x2ca2139c5e1001e) (w 0x21f45db81770362 0x19b2147c21f1232 0x254c041894117aa 0x145c159827716c6)))) (q (q (q (w 0x226445581f50e0e 0x2a342e086fd02fa 0x56c147830705ae 0x178410f816302c2) (w 0x15c2d682730e3a 0x2a344b3830c84e7 0xb5c5f0428f842e 0xa3c42f830f0622)) (q (w 0xa562248aca851f 0x15c139828f0e39 0xa3e1d7872a84e7 0x1c72139c2730bc1) (w 0x21bc38e405780ae 0x9ce2de82728577 0x1f22175c2eb10c9 0x9ca183c7c50bb6))) (q (q (w 0xff424142738b86 0x15e2e180568b5b 0x8740b38a850bed 0x2c444d81b901b6) (w 0x13d41848bd904ee 0x85c1088a3f182e 0x36e13982db00ae 0x12845138a410c15)) (q (w 0x36c0ad81ed06c2 0x169c13b80b1122e 0x2a2451f84f517b2 0xc241088217182e) (w 0x36e139805705b6 0x2edc1498275164d 0x9cc16d80db16f6 0x217410b86fc81b7))))) (q (q (q (q (w 0x2bdc60b41ed8f2a 0xb6c2e180db061e 0x36e139805703da 0x246410f8b391771) (w 0x7b42de80da83db 0x15e13982db00ae 0x36e3ae85ed0f35 0x1bd4385813d0db1)) (q (w 0x15e02b8738827b 0x1cd43958a730db1 0x1f042f3876083db 0x1f142f3876484e7) (w 0x1124630875684eb 0x1cd2149c7ad04ea 0x16f402b43619876 0x19b610b831080af))) (q (q (w 0x182a37ec2ed1675 0xbbc26c830f0cce 0x170402b4667896e 0x1d5e518800a80af) (w 0x2d4a3b0c073187d 0x53439147958766 0x1f062248124829b 0x2ed23e2c3671565)) (q (w 0x29da3e4c2c105c6 0x30e4005485d891e 0x1db2432c2e51432 0x6d45da48798bd2) (w 0x15c39147c98f92 0x273c14586f490fb 0x21f438e872d1113 0x1f7602b814d0fba)))) (q (q (q (w 0x320c1d983230d71 0xd6c1b683690f26 0x6d460f489995ea 0x226e16082bf037e) (w 0x1fce3f9880116e5 0x196c24687e3113e 0xb1c180884d0cb2 0x226e102889b1003)) (q (w 0x226c3da85e50f35 0x2444c479b8e3a 0x21f42de879b0b86 0x170c57a4899984a) (w 0x1eca44dc00900a6 0x21342f1848d140e 0x1ed444d82c1058e 0x30942de879b1132))) (q (q (w 0x1e6e38e887d040a 0xafa44cc5bd16fd 0xd9c3c1489b8da2 0x132c00583b30d22) (w 0x20ac24384890fe6 0x197424687e3113e 0xc0442686590cb6 0x1e6c44c889b058e)) (q (w 0x1c7443e8205184a 0x16f40878b7e8d23 0x14d4636479b8d22 0x5cc0bc8b2703ca) (w 0x304c0c68631034e 0x63610281130486 0x6340818baf1075 0xac438e89cf04f2)))))) (q (q (q (q (q (w 0x81439688010b7a 0x1a443cd8a3b0e3a 0x1f043ee887d184a 0x6fc0da8c20831b) (w 0xb9416082bf1136 0x6340a38c250e16 0x6340a38c0d10fa 0xc020c6c73110fa)) (q (w 0x27c436b46318c72 0xda4244848d095a 0x269a31cc6df0dc6 0x122c24483ed091a) (w 0x1b5e53385568d23 0x1b7e03a836b0749 0x1c9a3cdc18d101d 0xc8449684c713e6))) (q (q (w 0xe843dd83ed091a 0x1d436f848b0912 0x27c438743a186d2 0xdb4244848d095a) (w 0xe843aa85eb0f0a 0x1b5c1d583b30c72 0xe86283820509f2 0xe8231ccca10ea9)) (q (w 0x1c8c396871d0f82 0x63461280570f36 0x12241b68cb08743 0x1c8c0a3870b095a) (w 0x309402b83a1101e 0x54407a43a1831a 0x33443dd46df8186 0x1e223c2c5bd09ce)))) (q (q (q (w 0x1e6e3aa85e70b7a 0x1b5c1d9880f0f0a 0x1f0438e8507040a 0x21f41d0818d0e5a) (w 0x1ce42568a308fbb 0x51c005870b101e 0x30941d0887d0fba 0xe943cd43a1831a)) (q (w 0x141c36b83ab0766 0x1c8c0248051040a 0xe8402b871d031a 0x19623cdc7c10e5a) (w 0x27c41808493049e 0x1d5438785e70592 0xeec50285070f0a 0x141c36b83b30772))) (q (q (w 0x1c7439682050bde 0x1c8c3cd880f0f82 0x15c612818d0742 0x203c084870a849f) (w 0x2c082870a8773 0x93c0a383b9101e 0x63402b83a10e46 0x178c3b941478e62)) (q (w 0x5dc3bb817d182a 0x6e4162824509ce 0x30540be87c8831b 0xc040fe8706849f) (w 0xe860dc82c1058e 0x1234244804d03f5 0xe8432e882b07d2 0x1f240be82d31906))))) (q (q (q (q (w 0x139c0c6824f0bee 0xb1416f82e3048a 0x63602b81b90582 0x336a122c1bd1845) (w 0x6360a38c25031a 0xeac1d989850f05 0x16f455385f6849f 0xb4e0278051021e)) (q (w 0x14d426f86a30aa5 0x5e4658852f0a66 0x141c4f081fb03fa 0x13c02480510012) (w 0xe860a3818d05a6 0x14d444881fd0d61 0x93c297810913c2 0xe843b88cd901b6))) (q (q (w 0x634028804f05a6 0x36e0a380570012 0x6ec0c6c2430589 0x1dcc2f18776849f) (w 0x1c0c2f1870485a7 0x2d4481848d0d5a 0x9e44dd43a181ae 0x112412183a104ee)) (q (w 0x1e4c0bb817d05a6 0xb1c17185bd0bee 0x90c127889b09ea 0x1d4c2f6876c85a7) (w 0xee62de87588743 0x1d4c2f385bd0eed 0x1b5e2de87ba8d47 0x14d437783bd1331)))) (q (q (q (w 0x232c295848d00f6 0x1c1e27383671566 0xc8c53489d90d71 0x139c38386390766) (w 0xee436b85bd0c73 0x141c16987270892 0xee62de87b485a7 0x1ae612787b30bc6)) (q (w 0xee63ae85e70771 0x2c2e182d30d72 0x36c0a38c2500ae 0x5f4598827685a7) (w 0x2b3c16f82e302ee 0x4342de85f70376 0x1c9a35cc0b1016e 0x170c3dd87590c72))) (q (q (w 0xee43e085070b7a 0x36c169800b0d72 0x2c5206dc147184a 0x12b424342d390ca) (w 0x18e6172889a8773 0x336a35ccc331629 0x309402b80db05a6 0x36e39a8731028e)) (q (w 0x2ffa0a3c3230f11 0x22f412a42d380e6 0x1b5e127800a84ab 0xc7a0a3c1470f69) (w 0x7544c847079142 0x7d2387c1c111ce 0x9da3aac21b02fa 0x35c14c8b470336)))))))) (q (q (q (q (q (q (q (w 0x1ab442687a103fa 0x1c640bb848f0337 0x18e412182c705be 0x6fc00584491136) (w 0x1ddc59288e70e9a 0x139c3b1871b0bee 0x15c2de85e504d2 0x66c38d429981b6)) (q (w 0x66e3ac82430bee 0x2f414580d70f41 0x163c56a842710a6 0x66c24688eb121e) (w 0xb7c3c781770892 0x226c2e18243058e 0x2c9429c81bf0016 0x1d6438d85f711ce))) (q (q (w 0x7020cdc76d09ce 0x66a247c8e703aa 0x36c02b82990b7a 0x14c0048af48337) (w 0x1b5c1b68af48533 0xa64160424f849e 0x241c0bb42999136 0x1b5c0dd8c228c73)) (q (w 0x1d363018c548e33 0xb1c246884d03fa 0x1d8e12c8aae8ebb 0x1db6475826315a9) (w 0x1e161a4834d01f5 0x9da3b5c76b0ed1 0xc7c4fe898d033a 0x9540ea852702ee)))) (q (q (q (w 0x90c05a83fb058a 0x1224503889b0016 0x1efc31a85e1090e 0x1ab438243fb89ce) (w 0x10bc39b876b0bb6 0xbda356c0cf01ae 0x75405e82550256 0x1cda0eac243058a)) (q (w 0x1a1435687059932 0x35c1d184c70d26 0x2c1b382c703aa 0x2ff4245889b0b86) (w 0xfec24685e10f7e 0x15c26180db0336 0x1e342ed814683ab 0x1a1c215832115ba))) (q (q (w 0x29342e187050892 0xfb423d84170982 0x130c1fd848d03aa 0x66c06d87bf0c6a) (w 0x17843df871909ce 0x1c8a0a3c4e70336 0x170c14c8b990eba 0x51c0cd8057090e)) (q (w 0x1db466641d581b6 0xfee0ea814701b6 0xfec23d88211999 0x139c0cd80db03aa) (w 0x1c3c3dd41d5828e 0x51c27380db03aa 0xfee3b6848683ab 0xa2c05e80d70df1))))) (q (q (q (q (w 0x16ac3f185cd04ca 0x181c34b858f1216 0x129423d875d098e 0x2c35183fb091a) (w 0x93c122852b0526 0x7542e18ccd0a72 0x130c02b84e7028e 0xd6205ec19b01b6)) (q (w 0xe7a06bc517006e 0x16f405e414791aa 0x237451d871a817b 0x17843df84e7017a) (w 0x17dc46e800a8337 0x2f9a0eac4e7017a 0x139c29c88e7056e 0x130c0ea81030bee))) (q (q (w 0x29540cd80bd01b6 0x93e3ac81d5817a 0x232a132c1d50f75 0xbd21fdc0510092) (w 0x2c131860b020a 0x23742958ae108fe 0x93c13285390e1e 0x15c273819b03aa)) (q (w 0x2f62de80bd01b6 0x1ca206dc39906dd 0x41c35c41059186 0xb94608419b962a) (w 0x170c399829903ab 0x2f444c8739162a 0x179c3bb424f80ae 0x16f412742658ea6)))) (q (q (q (w 0x15c44c8b15106a 0x51437040bd817a 0x2ffa0a2c14f0e1a 0xd434a414f80f6) (w 0x1cc4548ca30136 0x1ce11082d300b6 0x199a04dc25b04ed 0x4744af424f82b6)) (q (w 0x264c15b895e823b 0x1cc214cc3670a66 0x21444cb42d39112 0xc6429f89c68983) (w 0x1b0c2fc82fc8987 0x1aac3e8865f0d66 0x240878af48a2f 0x10ee21d848a8b57))) (q (q (w 0x287a2fbc1f70e39 0x12221c0c31d0702 0x213a2fcc369130a 0x240a31ac80b040a) (w 0xdb4241466787fe 0xe1c4fb468792d6 0x214234ac45f126e 0x6ec38e46a387ea)) (q (w 0x24dc21989ac8d5b 0x1b86356852c8d73 0x1be629682b70c15 0x24da382c3690b55) (w 0x14ec49b436386c6 0x11741b188430a36 0x83c36c470d924a 0x1c66474871c8e1f)))))) (q (q (q (q (q (w 0x21423aec92b0e4d 0xf341e0c3c1123a 0x1db6556871c8ed7 0x14ca3bbc1f50e39) (w 0xff44d646538ca6 0xc9e22c8327126e 0xff618e83f912d5 0xea22cc3310881)) (q (w 0xee2b28359033e 0x25c04e81db00c9 0x76e54c84d6812f 0xbf23c4c1b91559) (w 0xce446f42fd8c3e 0x3f412e80cc8f1b 0xe1c295478f81ee 0x1e6e468873e8f27))) (q (q (w 0x1caa0a4c1490de9 0xb9c360414b8296 0x1ece0d181768f43 0xed40368b450991) (w 0x1a061c28680876b 0x1ed61c2838b0a35 0x1a061bf8c790d01 0x19b23ddc15b18cd)) (q (w 0x1efe0bb866d8542 0xbae0a982e705d6 0x136a3e0c3db09b5 0x1caa3e4c3db02be) (w 0x36407b47dd962a 0x14e44fe47f38186 0x20d618c8a529003 0xbd241dcc9f0e49)))) (q (q (q (w 0x534395484382e6 0x1f060b187c0829b 0x5da426c9a50e59 0x32ec433884f94ca) (w 0x1da6655876890cb 0x1c2a433c9f90295 0x21f639186f5027e 0x29e2444c2411645)) (q (w 0x222415f48919432 0x17c0e248898582 0x30cc44848a180b6 0x54c15648919432) (w 0x22ae26f898e9153 0xbfc0fe82c71635 0x23460fe8a4e9187 0x1b6247fc0f1025d))) (q (q (w 0xc0a48cc70b0286 0x1da43c048c39186 0x1c0c2f486fe8ed3 0x1d263a487448e07) (w 0x24ae29c8b6b0a35 0x175458d82410da5 0x1c7a369c2db0376 0xf34235475d8eba)) (q (w 0x87c38e446b88be 0x9c60bd82709283 0x63a4a9c93f09a9 0x2b240fb4967803e) (w 0xa74453498583ea 0x2dea4c6cb7b05b6 0x26364c681b1110a 0x19aa4c7c1bb0ca5))))) (q (q (q (q (w 0x252228c45108aa 0x12ec09c445582d2 0x19ae0858c008273 0x2b42460c1d31181) (w 0x11c404f49a78a8a 0xc8421749d981ee 0x135c09180f693c3 0x27c60048bc08247)) (q (w 0x8ea35bc6570d6d 0x36a323c59b0c8e 0x115c26340db86fa 0xd3c1a4895c93e7) (w 0x28160c1880493f3 0xb12513cc911799 0xea2058c2430162 0x19d41c94243919e))) (q (q (w 0x14b429e8b168727 0x1f2c28887068a7b 0x233e18c831d07a6 0x182251ec96f1479) (w 0x218c39a425b84b6 0x293e10d871c949b 0x26a2529c37f06dd 0x184446a831f0a1a)) (q (w 0x299e59788a68a1b 0x15942a1851313a9 0x25de635856312ee 0x158c4fd808b074d) (w 0x71402985aa93ab 0x163447b8ab680a7 0x1bde37b879a8b57 0x1e6e25b815909ad)))) (q (q (q (w 0x31d2539c8050e39 0x247c42348319062 0x28a253cc4d50bfa 0x28a6250884709a6) (w 0x70a546c5130ac9 0x5c4431405380a6 0x169412d85d88387 0x59212dc55902ee)) (q (w 0x5d44314559844e 0x2abe4348608954f 0x156c30389a710c5 0x2e0c2da89770ba2) (w 0x25de1f884308ba3 0x1b3c406861113d5 0x17462d985b50ba2 0x96e2a2860304b5))) (q (q (w 0x5dc17189eb0eb1 0x16c412d83c30792 0x15145b5425b8ba2 0x174412d88630792) (w 0x2daa0e1caa70386 0xdf44db425b8a72 0x70c39243c38a56 0x18463b387b88ba3)) (q (w 0x294a3b3ca3702ed 0x83c2aa47b980a2 0x300c1208bf4901b 0x2c6c5aa8310936f) (w 0x122a4f5c1bb043e 0xb404e4a3786ce 0x2a6466f4aa780ee 0x14442b24ab79736))))))) (q (q (q (q (q (q (w 0x2b2e21280cc9593 0x2c6a568c2d90581 0xb5e0d882d70422 0x7d2570c0210679) (w 0x92a4b3c1f712ce 0xef42644af58176 0x1f2623687c895ef 0x2c8e62e8b15908e)) (q (w 0x2c9653381d7164d 0x74c0ee896314cd 0x230e0dd88c29653 0x21ea59dc3b30995) (w 0x21425a2c53f06ca 0x2d5626a86090b46 0x15525b1c1871921 0x2c661de8af71632))) (q (q (w 0x25a41fe894f063d 0x140a1fecc6f02c6 0xe6e0fc85650736 0x181a0fdca2703f5) (w 0x239a513c2df1302 0x2e245934b6b8376 0x12bc2878b4096e7 0xd1c57044af908e)) (q (w 0x60456481f90a06 0x11a42ec450f8a22 0x2ade0aa8ab69593 0x157c0fe85050fcd) (w 0x169c2eb47e78ac6 0x31ac46888e695c3 0x22f429c850a91a3 0xaf25c1cb89165e)))) (q (q (q (w 0x100a285c2bf0a16 0x2e620b847d0172 0x11f632b84df1665 0x27c60fb89f10105) (w 0x1d1a599c93f09ad 0x25fa472c74f11ca 0x166a4bfc6570d86 0x103c2b68a010bbe)) (q (w 0x1a0e35f86830856 0x1afe18788c10619 0x23062dc84e90a05 0x134c42384d106b1) (w 0x1a3c4ff8672970b 0x329c215831507de 0x17b42f586d50d0a 0xc5619184cb0d26))) (q (q (w 0x23e01a808f0271 0xc9a09cc53910f5 0x195415f432788ba 0x128416d8927090e) (w 0x15042988a4687df 0x1d9414187528a63 0xf3c236892e8bd7 0x1f2436346559896)) (q (w 0x1c6a339cc4b18ba 0x195442289a909c6 0xe2c23083cf0ce6 0x1e9462e8c4b12fa) (w 0x121a271c673108a 0x15f42bd82bf0c02 0x85438e46018b62 0x5c42a288968cab))))) (q (q (q (q (w 0x1a3e4b3871c8ce7 0x140a363c20503c9 0x306c0f343338666 0x86c566471b8c46) (w 0x180454a85aa925f 0x17524d4c10d0802 0x161c27285d70a4a 0x17424ffc5b90af2)) (q (w 0xd3c1f545d194ba 0x143629d850c869f 0x1d662f084a10eb1 0x14ca30fc61f1345) (w 0x23aa0dec36b037a 0xf2446a88691492 0xf26021806486d7 0x31da4d1c09d013e))) (q (q (w 0xe4c2aa4a4786ce 0x187e30f8a828727 0xf82566c15116ed 0x68440d43e192e2) (w 0x2bc07d497198d6 0xa9c2da8405016a 0xc6c18c803908d2 0x2be1b387cc8073)) (q (w 0xa9e25b815509b1 0x6ec0fb81951009 0xb7c3b182bc96ef 0x258440b4b9982ee) (w 0x208c4bd49618506 0xc3412986be975f 0x36e02680da976b 0x1b325dbc103025d)))) (q (q (q (w 0x1fba2b7c56f0aee 0x14fc56445778766 0xa7e14f835d0b4a 0x15ae35586cb0ad5) (w 0x31c23f7c15d013d 0x29a43954ac988e2 0x1d545b381f494d3 0x56463f423d847a)) (q (w 0x151a5b3ca99137a 0x1cc22a3c4b305c6 0x29a43984b099612 0x1bb45e587aa94d3) (w 0x14b60dd852c8ddb 0xe523d5c5ed0f31 0x22f40bb4395876e 0x3442174bb9832e))) (q (q (w 0x26aa5e0c44b177f 0x90a4d5c85114ea 0x141fd4243804e 0x1d8c08f8bc487f7) (w 0x2f2e16d85d5141a 0x2f361d4837d074d 0x211a5ecc1110911 0x210407484d9115a)) (q (w 0x8a45f548ad879a 0x8bc5448223180e 0xadc61a4a8985b6 0x2cd60ba8b3497c3) (w 0x202a4b7c96f1681 0x168c557426b84d6 0x11242634aaf8636 0xc6c1fa8ad697cf)))))) (q (q (q (q (q (w 0x19ee33d872a97d3 0x131a5f5c3b90fb9 0xa841894bf5891a 0xb945084c018452) (w 0x302616d87dc9423 0x1f7439d86fd0a15 0x3a45088c09051e 0x2a241874c0d8276)) (q (w 0x43c14787dd0e76 0x32c2544c13b057e 0x24643914c0d981a 0x304e43e8c5d1233) (w 0x284416d8c090942 0x182c2cf8a6e9813 0x2a24250894f12be 0x4ec6668a111812))) (q (q (w 0x1e62544ccb1181a 0x2a241f147998f52 0xc743e547a99972 0x2a260db8b0e8f97) (w 0x2472587c15d1801 0x12a4536491d863a 0xe061c5838094db 0x2eba1c5c88f0d0d)) (q (w 0x57c271468785b2 0x223e58e852c89c7 0x1f1a3a1c5b70e85 0xf3438647c7930e) (w 0x1ed618c87b48e1b 0x2e0a4d4c5bb1351 0x7645944b1d82ea 0x35e18d80d69653)))) (q (q (q (w 0x143a4eac3d113a9 0xc6c1f0450f8436 0x1ce0a8807287c3 0x2f20a8c2e31649) (w 0x91c4d440bd8b8e 0x35e1ee80d69353 0xf82193c45f064d 0x133c34a43e1863a)) (q (w 0x1ce0848072899f 0x54229ec1bb0a79 0x1a4c5fa415182ea 0x1636300858c8d2b) (w 0x1dca300c07f16b5 0x28c323477390f2 0x3ac136824d0826 0x1134068828711ae))) (q (q (w 0x1b0c34686510c52 0x141c05340a38d0a 0x87c659441382f6 0x74c35f850b0b42) (w 0x32c416d85d5061e 0x2d72314ccb9199a 0xb6c15f892713fe 0x21e622486c48c8f)) (q (w 0x11340518c37085d 0x120c3a487bd0e06 0x1d7466685691406 0xc6423a48d78852) (w 0x2d04428854909aa 0x1804562889102ce 0x208c0cb81a311ae 0x2d94285821716f6))))) (q (q (q (q (w 0x1ea427789d303ae 0x175415886290bde 0x167c2ce85a105b6 0x10a4323857b0b72) (w 0x2782448cccd1972 0x1c0c1cf844d0146 0x128426987490f7a 0x33342b48ac502ce)) (q (w 0x1d26214875d0bde 0x20c0b384a10f39 0x1b143cc48d7823e 0xe0c005810d0f7a) (w 0x1d2446b807702c6 0x9e4411819703f2 0x142c0bb821716f6 0x13c15887a909de))) (q (q (w 0x16742d0858f0baa 0x47c2468ccd0c8e 0xafc44888a30c52 0x1cd23a4ccb905b6) (w 0x5843ccc72b10f2 0x5c443882ad04f2 0x1674448848d0e92 0x3334323858f0b42)) (q (w 0x18a465c87a909de 0x148439a46299962 0x128443c872a8a43 0x31cc33d4749891a) (w 0x182c38382c710a6 0xc64520835b06fa 0xa0c3a4896b0906 0x13bc2dc871f0e46)))) (q (q (q (w 0x163c1c786290f52 0x171c21485ab0b3e 0x19ee6668cb90a42 0x2f9a3a4c8ed0e3d) (w 0x1c8c39582ff105a 0xafa451c48d1123 0x18a43d488a3058e 0x10a405c85211962)) (q (w 0x1d2433d8cb90942 0x2e6290862909de 0x30da451cb3b0e55 0x1a1421588d78b72) (w 0x1c8c1f6838f0d6e 0x83c3e989ec93c3 0x135439886d90756 0x1bd43958b611646))) (q (q (w 0x2784221844d0892 0x18a465c87a90e46 0x333433d83f90a42 0x18a427787490172) (w 0xf0426a40b98a42 0xfe42d543c1924a 0x10a465c8ccd0b3e 0x205a33dc5210b8e)) (q (w 0x93427682ff10aa 0x28042cd80130596 0x18b433f86bd07da 0x198c332849b0b56) (w 0xde420883450b1e 0x2f9c26585cf0b9a 0x15a4346869d0d96 0x32e42f787a9199a)))))))))) (q (q (q (q (q (q (w 0x2e423c85c70852 0x18a43a487230e3e 0x936290844909de 0x187433e820b077d) (w 0xde464d83170412 0x16e438342098926 0x8241a083bb0e62 0x171c5f384cb0756)) (q (w 0x185c40b42098892 0x10b400980d309da 0x19bc34183ed0686 0x64c2c7861d0b56) (w 0x1a143f185cf0b9a 0xb2c10486930d2e 0xac42148cb9199a 0x1c7c33d85c71962))) (q (q (w 0x73c32884490172 0x93432f82ff0606 0x18a429087490e46 0x1ffa009c7a909de) (w 0xc7c0b28349116a 0x3a42dc8c4f12fa 0x12841e08851187a 0x284438580130e56)) (q (w 0x333405c867b0e4a 0x32c431484291972 0x4e6668c2f07c6 0x2e638b85e90e21) (w 0xe920c9c58f124d 0x135a0e7c7cd14de 0x29744b5420982b6 0x3a451083d3082a)))) (q (q (q (w 0xb2e1748a7c849b 0x1cc43968c371125 0x15a18bc7270e6a 0x5f438e40578b6e) (w 0xd0661b842a82fb 0xd0e39589f30e69 0x2dda1a2c0570e3d 0x1d8c0bb437991c6)) (q (w 0xde61bc8abe877f 0x157a0fbcc1903ed 0x14ec1e18563195e 0x177c3a843c39602) (w 0x68c15443d38e8a 0x3e40ae803c8823 0x6cc4b340f981f6 0x1c00480828367))) (q (q (w 0x4ec09a87dc882b 0x126e3a487348927 0x278a276c5eb0e79 0xa1c5a143c38786) (w 0x1cd437a87310db2 0x1486395872d0e3e 0xb4e39682d30e69 0x1c8c29dc70f0e61)) (q (w 0x16ae06c86de8b37 0x15da2e3c7e90fe5 0x16845c64577850e 0x17ae191842a8bd3) (w 0x205c14186490d6d 0x122457c848a8c2f 0xb9e173828e8c53 0x199620e84711501))))) (q (q (q (q (w 0x1c4c3b781430dd1 0xdd45174143828a 0x2dc43c541458722 0xdd62aa83b30f06) (w 0x19be59d886d0bd5 0x26543b285ed0f45 0x132c1d884908cf7 0x16e43f043b1898e)) (q (w 0x2d1a248c739132a 0x1414248873116d2 0x1d5a248cb971962 0x32c439c87611546) (w 0x1f745cb880f095a 0xbbc664467d97f6 0x1cac33e873b0cda 0x1b0a33ecb970276))) (q (q (w 0xa1c2e78727194e 0x1c7c22183270816 0xeac1ea87250dea 0x2e4c59185bd09ae) (w 0x1cb433e84a101d2 0x17b42f385b90e6a 0x2e5c39c89950922 0x4ec390880f1962)) (q (w 0xb6c172887c8817 0x257c2c18b8a8923 0xf8c009887d0942 0x12445e8873b199a) (w 0x16c44d4467d8276 0x4142ed873316be 0x19fe5fd867d0e6e 0x1ccc5af8c3514bd)))) (q (q (q (w 0x41465c85db1022 0xac45fd81e30e6e 0xb9459187dc8d2f 0x1a5c5fd8bd105b6) (w 0x91c5af46b78816 0x2fec35b8ccd0026 0x1cec0a646b78816 0x1a5c35b84910cfe)) (q (w 0x2e82205c13b0816 0x12b41f1467f8216 0xb945e880c31586 0x1af616a86968d6f) (w 0x1af443e82dd0d2d 0xf6c5b346978922 0x19f40a646bd98ce 0x1a5c09d8cb90e76))) (q (q (w 0x2fec1208ccc8cfb 0x2dfa33ec0130cfa 0x2fec08582bd0482 0x19f44088bd1154a) (w 0x19f634b82b103c6 0x1a5c33e873b10f9 0x19b458f467d8276 0x1f245b7466d843a)) (q (w 0x19b43ee869798ba 0x102a336c13b0cfa 0x2dbc62e440b82e6 0x2c4db8c188dbf) (w 0x2b3c1108bfb057a 0x78c4088bd11436 0x102c54b8cb90562 0x30c5db46e98cda)))))) (q (q (q (q (w 0x1c3e08583e28e0f 0x2a5c38788891999 0x3d40118c028e1f 0x20445678b2f0016) (w 0x23c38782b103c6 0x23e0638a971432 0x2f44387c2590025 0x1c465e881751696)) (q (w 0x2a9c35b8a1d01cd 0xf5c01a8acd0522 0x31c25c84bb1592 0x2c1eb8aa68523) (w 0xa444ee8ac30b4e 0x2864063808f0e22 0xb4020408f952e 0x5dc28a800b00ee))) (q (q (w 0x1ba450c808f17f6 0x19f4205866d152e 0xf7c1f040418276 0x253c499408f87aa) (w 0x23a148c4b70f36 0x26f45d28937079e 0xf862358952811f 0x1cda205c46f1895)) (q (w 0x32dc1884045808a 0x126c14386f502c2 0x19b639a871f04f2 0x1c7233ec3f10d99) (w 0x19d42ab46b7931e 0x2672366c50716a6 0x64447246e985d2 0x1b41038b8e8323)))) (q (q (w 0x1c462508b7e80db 0x2dfa389c9630e65 0xa0c3f3471792c6 0x3f412e80f68e7b) (w 0x2761e4809c84bb 0xde11480371345 0x25fa1e4c2390025 0x26fc51e4745889a)) (w 0x2f4438e47518a72 0x1ccc61b89768eaf 0x7618e52 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,123158255870139),(8,827042477460455760500823244872),(9,1917106),(21,693282995252667918627511648273),(27,4300385880692834866341770484220049),(28,9187568535829147361433),(29,4888635183947949998675866315522182),(32,102816082436129),(34,2064615),(41,73148646149317538956542123),(42,15717511525130361974661126),(43,1581239),(44,56831271426894235342291427456484769871),(46,58337054090517623562469515),(54,279805581928444819058503049233),(56,2877773149089082458118),(57,72845861093901949281116299),(71,1013428124397052049),(75,515044717463179285298995609736),(77,6973693518111768363158),(78,4219246330294658346999938901188744),(81,6957173539756478022558477596229657),(83,4464580488031405129753),(84,534854176828936409132123234440),(87,1058466322848489614),(88,842273747041968275),(89,103366643605651),(92,128657491460124),(94,1035928528602734689),(98,64383048328715367900954771),(107,72845750544066088493457553),(109,119860794843279),(113,117659959230615),(114,8929066404873044705419),(116,1139534415481405600),(124,4381495708741934918596408827347078),(130,2064602),(136,102265051635847),(140,842274846889312426),(142,76473561115163589048770715),(145,557138306314228841378277933192),(146,1499222),(156,9335137998013403193519),(158,85772108693537),(161,1008911880117420065),(162,6774587279018832520536411041497158),(163,1085484072322023622),(164,83567246057489),(165,123155504037921),(166,123158188458017),(167,1085481321395208337),(168,76473708765659781815255213),(183,37478951172067865624117276),(190,100616656707630),(194,1040432130981970062),(198,842273747041992851),(200,7626800098753644282063944331755574),(201,1139531664957333621),(205,7084391982655930638369),(212,32340684347767820887670790),(213,139104395698349),(214,138555109056627),(217,71032878224385271357874344),(222,1058470171138973835),(224,76473450479738993033724076),(225,1139547611097399503),(227,579425458483194356600140841094),(231,1067469673812541582),(234,103916399468659),(237,1013428676837245085),(240,130302598029450),(246,614085964644618292200747696160),(249,788223404620783751),(251,76171182131347187582713998),(253,932341341542989970),(260,1013430876934512797),(261,11806208971389213605905),(281,8855301948225745174700),(286,72844680538322124993282214),(289,70730204160208885702017159),(290,1058470171944280203),(294,626470505961059946005140193440),(295,1139539363686260893),(296,2039922),(298,467997858884264306003884032134),(301,9335137998013873062076),(302,7969808679346279465096),(305,1139543212648267957),(306,133053793386560),(309,279794095989347741577211330592),(312,31131869222130632009891854),(313,133057014612080),(314,136355683713144),(326,1859799),(327,123155772473377),(328,76473598008643490063556753),(329,9150675054829426393177),(330,127243907148985244444270679),(331,8855504605810728960144),(332,40546322231644941599426053730656018587),(335,76473745627647470988599449),(337,9335174003719671251113),(339,1139534414742790297),(341,1116998273120780440),(343,1116994424628682904),(349,106114953125934),(357,1139544311153041589),(358,1842040971433844776),(359,9335110967618539217053),(361,614090803520912363533076127776),(363,106115422871725),(371,8265010639266032779297),(373,106114617417881),(382,1661864000654606384),(386,139104932995265),(387,138555110080632),(394,18943588268311194510422012578471608343),(395,108208011521560239842902054),(403,9335110970919221928151),(405,968388282987135177),(409,8560329705973458714759),(410,1040449725315760270),(416,12618608887587232473170),(417,12987624843750588809241),(418,1581110),(423,8855446081008154804368),(426,1117024664621359272),(430,1139547610761617589),(432,136349643120727),(433,8670983143871089336523),(437,9335137998014544224463),(440,8634062630277010899082),(442,911198830801286066893874798640),(443,13245271208861257801798),(444,71032730812578761746538665),(445,61147003124512628533347499552801423432),(448,1090001416650145997),(449,1117015863091470423),(453,990912328639283339),(454,1080969473349263407),(457,34156139261164601313984526),(458,12322933991431280402446),(461,596757225156504630374375481510),(464,119859653853248),(465,1117015867252736089),(471,85771571437601),(472,123323420671523352985853984),(474,29319845682389375690997777),(476,1139531116342124698),(479,1139531664017686696),(480,76473524262211140770791631),(481,76473450479738995181469876),(482,116562259992721),(484,1916979),(489,138553096323126),(490,123709286916241),(491,132505379938449),(492,1916987),(496,616566985831266862540575596744),(497,1917146),(499,1080987069898670224),(500,12987016787981905813536),(503,76473708689116180872913050),(509,1035945575932190859),(510,73450877631246095569395857),(517,9187491972433707212945),(520,9150634504838647824564),(521,36574175471421784959868953),(522,113259563843727),(527,9150688561780017922200),(528,8301994203254759858316),(541,8080642289268698595479),(552,1837521980254421017),(554,4543735173391551892811294102880392),(556,7969961829224621981831),(562,1121528813467697312),(563,106114751733806),(564,136903761952921),(565,75264524637605818181296335),(568,14832836817),(569,9150580475388960710808),(571,1013430876330262673),(574,1445780281935847462),(583,76473450479738993235148974),(584,1139514622124163105),(585,67707963330606158870315041),(589,136352328237113),(597,121510733349021),(599,9335137995815923720368),(605,139103053611165),(608,1013426478284095623),(609,1139544861915750605),(614,2454451367624149555046293497446417),(615,9335142496116479287505),(625,123708950913169),(630,9150449853955188408377),(631,1917111),(634,1139513522210095258),(636,34155991763778151293124625),(637,128106460790951),(644,19647258430254539801411598),(645,8633923006042299809964),(646,75264524660117768534352077),(647,72846304045474638944657577),(650,846779546028318867),(651,888878731603387024313852297264),(653,9150670557827942711496),(654,1058466322579603590),(656,74962256289213461229142160),(660,604188190085763263703031169171),(662,1062978719843836079),(664,626471110792823555704424341674),(669,131951059542065),(670,76170997623352613364146330),(675,1139534414541709485),(677,9298244509318241714380),(678,9298240006267967209642),(684,72844864978737964850053272),(691,8892393620597372199057),(693,130568453148416927244681254),(695,4464630027627306311705),(696,93696068076206599713513494),(697,1058442130840731787),(699,299615645461932311582196629529),(710,73450582456313818746601626),(712,1761400),(715,8486430115490425069607),(717,131954281414705),(725,64986551913254707258335368),(726,1094495670428688586),(727,1135043461982658740),(739,64987289796530653948436616),(740,9335137998563024797872),(744,9335174030111171772494),(746,1139516821147631786),(747,1139544861982597307),(752,16913416378),(756,1139544311152943261),(757,12618036865563303231567),(760,309521583996816496009782427728),(761,37783396393906147640672288),(763,96768432914478),(764,990912328505090187),(765,15704998003),(768,932341891634372743),(776,138553901924454),(777,218254266155014),(778,164380478373928),(779,5131994359914411147643331310567456),(780,222652312666118),(781,1139544862318100653),(782,224853617901608),(783,279807093454649707523289243680),(784,2810167),(785,3547439),(786,1013430326641533073),(787,3514649),(788,8929210537655118545042),(789,3547421),(790,3187015),(791,72543814313632103021019278),(792,19647258394225192691089440),(793,1058466321573306507),(794,34154552733070276633559054),(796,6899893027718841974926),(798,3481903),(800,34155991687194967395319822),(803,9335151513209727836338),(804,3383607),(805,2548015),(808,3547447),(809,71032730812568866141847708),(810,132503030833198),(815,3547457),(816,2908499),(817,213310893555784),(818,1085495068377948360),(819,990912328974688403),(820,1090000867430719627),(821,8080516178031825715357),(822,9150670551777742864441),(823,279805582297415733729571758112),(824,3187019),(825,9335169526511208628397),(826,3023183),(828,3514703),(829,14631256184),(830,36574286205931623916429337),(831,1013430325232271517),(832,1085496717645291693),(833,123323051700608133906350132),(834,3383639),(835,869297543963713689),(837,3514711),(839,8486322025807008301102),(840,542278793642921171429886263318),(842,1855604549021794336),(843,15100747921),(844,279807093454708262015361998880),(845,1445717610041311280),(847,1085495067505336465),(848,195164521971718),(849,8302021239699354034383),(850,3449191),(851,3481959),(854,129205167022126),(856,34156139261156903793066016),(859,71032730812568866141732910),(860,1058469622188810455),(862,1121520013012082833),(863,869298094256513184),(864,132504104632497),(866,36574286124867380446691360),(867,11142342363015744405542),(870,299615645461887276137289482254),(871,8486488679886492393677),(872,842273747645841542),(873,76473524266697145997189292),(874,3383631),(875,71031291808897980798419078),(877,1139543762806513837),(879,123708481151121),(880,1062978719843835950),(883,8043483056850581823504),(884,1139534413736353945),(886,1080987069696835665),(887,133053390389264),(889,7140032177226189398194071995605024),(891,1116998272919207993),(892,76473266012298258220015771),(894,1139516820207960209),(896,1080981022584717456),(897,128657491427352),(898,8929210537655454359691),(899,56826413324833400894414988),(902,74962293205220159091564751),(903,16443588789),(904,139104463102173),(905,1139547610761625714),(907,1139547610761871548),(908,1058448728581586990),(909,15975961310911032279054),(924,1982650),(925,869298093920878737),(926,596758433233301089616807780384),(929,1121499673859096746),(930,1020135437826175645975857856537),(932,105565331071033),(934,9335137990317962666160),(936,76473524293741836055969961),(938,1085468127255675049),(939,1058449279075876910),(940,133056008265914),(942,117659959230487),(943,24181431311148993462222862),(944,103372086837130244748140566),(945,139102986346675),(947,9335151500564941340840),(948,8265069192108703334433),(949,9335147004664445804751),(950,8486322022506594091054),(953,128657491755072),(955,96768433111086),(957,138553096405056),(962,7416487435122425118868),(964,69520134529876093897367686),(966,8671010166567827783815),(967,534854175943384603354314457224),(968,123709823844433),(969,1058470171273437386),(970,100949475365906288218857486),(971,626471413208890032881357258924),(972,74961665479920170859692064),(974,119857237680263),(975,138554573013104),(976,1085473624947925145),(978,16913350874),(981,123159932829755),(982,133055940870240),(984,138554707279968),(985,128105521250476),(986,1117025214175879373),(988,995415378242396315),(989,1121520016233603229),(990,136355147104376),(991,7121253956603625078937),(992,1013428676904624273),(993,9150512902143969075257),(994,1058466873409659027),(995,8929282601847367581901),(996,123708548259985),(997,1085496718383653069),(999,968358042658816138),(1000,3383655),(1002,1085473624679514269),(1003,36573843362457421347078166),(1004,783720353071489158),(1005,1058459725644046478),(1006,123158188490785),(1007,136349643186265),(1009,3449209),(1010,1445722007819452472),(1011,596758433233301089616807788576),(1012,119311441690777),(1013,3383599),(1014,13577312604388730871887),(1015,62871263855890825760309384),(1016,36574286124865180886564896),(1017,65289927079803932852248712),(1018,1058466873409683663),(1019,36573843430029008950460454),(1020,131951059804241),(1021,1117024664621293736),(1022,119311240405195),(1023,977397681265098894),(1024,1139543212648112304),(1025,1589837196700614712),(1026,1058448728514674830),(1027,11142297321521979711530),(1028,3023151),(1029,11806425149669892284448),(1030,13577312604387119996945),(1031,1786042),(1032,129204092354606),(1033,15705260218),(1034,1094477525801844870),(1035,11437526296992653131814),(1036,139104596893867),(1037,1139543212648366288),(1038,76472675527300427052957836),(1039,1013430877135569050),(1040,1139543212648317130),(1041,106115288629401),(1042,1085491219751624864),(1043,1139513522008596634),(1044,103914385932352),(1045,3514721),(1046,2892097),(1047,1085473625417785504),(1048,1139543211977146528),(1049,1139543209829441713),(1050,1008927827197239452),(1051,102814874558598),(1052,16913219770),(1053,131955220553809),(1054,1585390220311396384),(1055,1013431426891784399),(1056,1139534415280070816),(1057,7084401006900166336668),(1058,1139534414675706009),(1059,139103322218696),(1060,1139531664957218976),(1061,1139531116141191322),(1062,13208904651218371756102),(1063,869293695672983697),(1064,123709286916303),(1065,36574286084320138514333728),(1067,19647073926779507122053142),(1068,3449175),(1069,3088727),(1070,284755528844466903997535723542),(1071,106115020226720),(1072,963870386218524806),(1073,139104932995244),(1074,9334921792243121725585),(1075,72846045642424522569351201),(1076,139103053766856),(1077,136345952133207),(1079,106114953126063),(1080,869297544769192109),(1081,1139516821147631770),(1082,1589797059895279630),(1083,842269349062525062),(1084,36574286124867380379582496),(1085,1062978718233223343),(1086,105563586494497),(1087,1094504467595583658),(1088,19647258394225192422604814),(1089,1139534415481421978),(1090,136902151184556),(1091,1139543211977187537),(1092,8965964399368870363290),(1093,1139543209829310624),(1094,9150620988537844391975),(1095,1058470169796796589),(1096,554655170503718310191405924384),(1097,13208413754460270542886),(1098,116560246309013),(1099,9150670557827942449320),(1100,1786039),(1101,6936818045460759527558),(1102,1085491219214500000),(1103,3481969),(1104,8633859946850014077069),(1105,12987516696336368525344),(1106,11806208971939372072977),(1107,8929070911221921120426),(1108,614076596982460083579682824349),(1109,8670879544034477555811),(1110,1139543211977072800),(1111,1116998273120780461),(1112,1035929631336022183),(1113,932325396946477190),(1114,113809252556943),(1115,968387732895285383),(1116,7933032307878446350474),(1117,65289669010057027776749704),(1118,102816753819802),(1119,98967926169768),(1120,1053969871657287846),(1121,96722736381154319414001696),(1122,9335151511563212128460),(1123,1761394),(1124,19647258394225192691040270),(1125,8486466158039661658246),(1126,936862532081139847),(1127,76473708761182573151494313),(1128,747792257178849425033580109862),(1129,93469629595694),(1130,132505379938511),(1131,133604487913543),(1132,113257751429198),(1133,13208332681418425950255),(1134,129207784136843),(1135,1058466322848465038),(1136,72846488503903778604712080),(1137,129207784038539),(1139,1139543212648317098),(1140,1058448728581857422),(1141,1139544862318485724),(1142,105561236906039),(1143,136352327213111),(1144,869297544769044625),(1145,1139516820946100369),(1146,2040035),(1147,1859767),(1148,1139531116342493384),(1149,986406529451647123),(1150,8080642289267893158022),(1151,465521373494125413362618785932),(1152,279794095952431733781381193750),(1153,990912328639144083),(1154,139104060407989),(1155,842269349196808334),(1156,96218677321870),(1157,136355885252787),(1158,788221204657979531),(1159,9335169527061367455956),(1160,986406529451376791),(1161,139104060145781),(1162,851282596369686674),(1163,1103514963975757970),(1164,105563586428961),(1165,1085481323139809415),(1166,9335147007963584798933),(1167,1085497268072218825),(1168,71635164107590728847581198),(1169,842269349196734606),(1170,1085491220020134095),(1171,1139544860908855483),(1172,1085495067438227601),(1173,76473708761182573486997692),(1174,1094495120404332698),(1175,1085494515534741673),(1176,8855301946026721869968),(1178,134704738697353),(1179,123709622509772),(1180,7084401006900703273116),(1181,136904298930380),(1182,1697914241036337190),(1183,123709890977992),(1184,132504104607790),(1185,74960522106096258303393944),(1186,132506252378321),(1187,9150598488137598763160),(1188,1094477526070542490),(1189,869297544030929050),(1190,106115221528736),(1191,123709823721632),(1192,139104060383445),(1194,977398780709625990),(1195,12987016787981636993041),(1196,101716906573991),(1197,1139539913039519898),(1198,1058466322915647686),(1199,1139544861244612796),(1200,36572404367797585294180384),(1202,851278746333962378),(1203,8486322025807343861928),(1204,1013430876196315281),(1205,8634067138824709456076),(1206,11806479192865420607517),(1207,8892344070006086434985),(1208,1139543212648169641),(1209,9298244509318241820880),(1210,9335137998015349399721),(1212,29319698144468883111936022),(1213,869298094524833945),(1214,123709622419609),(1216,134702725243050),(1217,64987548258139110620332170),(1218,8597218666330316988586),(1219,1139539913509396685),(1220,12987052816778052313120),(1221,869295894494970001),(1222,626472924439766858985140256943),(1224,9335169527061702738093),(1225,76171182131347190535807180),(1226,2039994),(1227,114363102478471),(1228,34156139369260889183813712),(1229,8892389113150192607367),(1230,1013416031648391321),(1231,34156139369260888311283782),(1232,8486466158589753508040),(1234,13208413754460270772294),(1235,1139543210836074669),(1237,581901340000755290431814746247),(1238,1058469622188753101),(1239,623994928667413969166757707983),(1240,36574286156395326617550880),(1241,986403780672577675),(1242,1139544312226996437),(1244,1697892797673570336),(1245,36573843362462369485094944),(1246,123708816728209),(1247,1139544312227045589),(1248,123709354016928),(1249,8670983144970466771151),(1250,869297544366366874),(1251,1139544861982859464),(1252,100949475365906288218857546),(1253,98416425255046),(1254,96718234826095207838384153),(1255,299615645461891771489036132384),(1256,596758433233301074223644999712),(1257,1139540462862344379),(1258,8892393606853006991505),(1259,34156139369251542462447686),(1260,4482848325663525781442146834940040),(1261,1139531116543705242),(1262,1139544860908806301),(1263,9298240006267967611082),(1265,76473450479738995181469900),(1266,4381495706021261461097490666356870),(1267,106115557032093),(1268,1085473625619144864),(1269,8892389095555858817184),(1270,34155991687204313848217632),(1271,1062978719844114637),(1272,62266173752290751940788358),(1274,132503232192657),(1275,9335169527061367455961),(1276,1058466323519627465),(1277,132506990485703),(1278,132506990485680),(1279,1139544311622803643),(1281,130305953980587),(1282,8670811988390866698375),(1283,1058466873409495179),(1284,1504313881341321230),(1285,8154447280511064170674),(1286,1139516821147566234),(1287,1103515515208163498),(1288,1139531114798792861),(1289,1089975025887764626),(1290,8929066404872709161106),(1291,1139543212648243401),(1295,8929215044004330766538),(1297,1058452027854921882),(1298,9335137998014946812064),(1299,1139540460647653546),(1300,626470808782878217314353397921),(1301,139100906021032),(1302,1085473625417654417),(1303,6774587278111916776881606179225670),(1304,1094495670428213395),(1305,1139540462862344349),(1306,1139539913106481325),(1307,1058466323049865370),(1308,1139547609687875765),(1309,986391133134340230),(1311,842273747646120104),(1312,130306826453197),(1313,1139539913509134509),(1314,1058466323519676623),(1315,1058470171944542347),(1316,1103511116020621519),(1317,34156139337730741036646417),(1318,139104395559032),(1319,132503030800430),(1320,139101174472872),(1321,995415378242396298),(1322,120409073868934),(1323,8855450582408893153424),(1324,9334921798840191492241),(1325,1094495119531794579),(1326,1139543212648243404),(1327,1094477525197996179),(1328,8117553796212002873523),(1329,9335147000265996673211),(1330,106114214731921),(1331,8929070911222122463402),(1332,72543813804668712628379680),(1333,12987052816778589241376),(1334,9335169527061702992077),(1336,626472622208523650349258932396),(1337,1058448727910498350),(1338,936862535436583047),(1339,284755528881373903497283764246),(1340,76473598080715931871019216),(1341,1139547610023592096),(1343,1139544312226742453),(1345,11806425149670160719904),(1346,9335142492817742848157),(1347,1121520016837714127),(1348,1085496717980688557),(1349,869298093719494705),(1350,1121528812326690992),(1351,1612416774937829414),(1352,116008611299462),(1353,1139539912234213546),(1354,1058448728716075162),(1355,103916399558813),(1356,123709890822301),(1357,102816485294234),(1358,986394433816969373),(1359,68010084159090768928276624),(1360,1139544862318485692),(1361,792729753027223687),(1362,1058449279075868826),(1364,932356186829086859),(1365,981904030141407378),(1366,8486322025257252274310),(1367,1139547609620979900),(1368,896312544523829383),(1369,120960977551507),(1370,120411087610010),(1371,132506251927705),(1372,1080994218401956011),(1373,614086269680446730454357508248),(1374,1094478076094881962),(1375,71032730812578761746538634),(1376,869298094323531929),(1379,8117414157133615882380),(1381,995394484165582994),(1382,65289410557456870878118033),(1383,103366643761299),(1384,869297543829495962),(1385,76473081472792229632860314),(1386,136355885244596),(1387,1139531116342476954),(1388,113811198722191),(1389,113809252540462),(1390,1085481323207401670),(1391,1103514961828012178),(1392,9335115467920034455733),(1393,1950085030084952078),(1394,8265082710607321956496),(1395,9298023808193931870364),(1396,1135039063399309484),(1397,986402131404865678),(1398,1058470171944542378),(1399,129206173147179),(1400,1085473625619234989),(1401,1135039063399170237),(1402,1089987120515678387),(1403,12987016787981905428497),(1405,9335146996416699236506),(1406,8302030247448095752349),(1407,1035947225669755014),(1408,129207784546474),(1409,79170139185167),(1410,113259361722383),(1411,123152886276175),(1412,131954280636463),(1413,13577312602188029493265),(1414,12987070831177165439005),(1415,869298093518168209),(1416,12322934001327489499150),(1417,85768417058849),(1418,1139534415615172753),(1419,76171182131347188388020378),(1420,61151627840742612990354422816785563665),(1421,846779546095444138),(1422,9335137971623983227054),(1424,133055739748507),(1425,139103321661585),(1427,9335169527061367193780),(1428,76473745411448850015985837),(1429,986399381686542483),(1430,8670811989490915508392),(1431,102816753819818),(1432,101716571013289),(1433,1013430327178756256),(1434,9335142475223409205418),(1435,995415378779332754),(1436,9335169526511208620205),(1437,12987016787981637378080),(1438,1139539913509036205),(1439,9150670557278186635437),(1442,9335110967619747274927),(1444,74961702814824861019668632),(1445,9335151511563211866284),(1446,626471413208682846405227020459),(1447,76473413397078220452782240),(1448,1058470170803527855),(1450,76473745582604879591497916),(1451,1135028616763613340),(1452,9298172442926029996188),(1456,1085491220020134100),(1457,1040445325121503367),(1460,132503232192687),(1461,9335137998015013806255),(1462,1058466873409249419),(1463,15101305032),(1464,13577348635934797389872),(1465,9335169527061367193785),(1466,1085466478122467473),(1467,1058448728514699406),(1468,1139531114798727325),(1469,1139516821147680944),(1470,1785971),(1471,1982682),(1472,1917043),(1474,76473118393306922014220424),(1475,1099002567986659442),(1476,139104060121269),(1477,990912328639144093),(1479,255041945181199821217651351566),(1480,1058466322915647630),(1482,2064443),(1483,2064570),(1484,9335043396030935941288),(1485,1085491218744606873),(1486,1892466),(1487,123158188392481),(1489,8302025744398761451680),(1490,1013428127618662560),(1491,9334921794992437723281),(1492,626472622208528145703354466485),(1493,1013431426891849943),(1494,15235178663),(1496,1058466322848104590),(1497,74960522106096258035064984),(1498,869298094189404320),(1500,842274846687944858),(1501,108202698242195238399959087),(1502,981899631557959818),(1503,12617969311017995788313),(1504,12618009843414642122777),(1505,869283246352506959),(1506,8154375214670621786268),(1507,1499250),(1508,936862535235526801),(1509,76472048338016765945921697),(1510,113813212414094),(1511,8671005660219421343883),(1512,1058449279075877039),(1513,981870491076845706),(1514,8892272009660383592600),(1515,927826745054322822),(1516,8117553791813754781831),(1517,100949106403997718168084494),(1518,9335115474518849102011),(1519,9335137998014611202235),(1520,8080525187430506422427),(1521,1139543211641249949),(1522,747805852612901954708832616486),(1523,12987052816778924843040),(1524,1139531116678127770),(1525,76472823218374097180508193),(1526,1523827),(1527,2039894),(1528,13872496542763753201720),(1529,102816485367922),(1531,990912328102273181),(1532,810742501195522185),(1533,98967926202513),(1534,1058466323049701515),(1535,1085463728873414798),(1537,8670811983992216232071),(1538,1058470170803527819),(1539,1053939631262097546),(1541,279803768429039432424491483185),(1543,5132063722038993922395282962063532),(1544,2064499),(1545,1013430875323596833),(1549,131951059410991),(1555,1842038771873669164),(1556,1085495068646301872),(1557,1040428282355720238),(1558,1040437628204556334),(1560,133598783742041),(1562,8080516174183870578843),(1563,126457662332999),(1568,1058466322915647623),(1569,4908922536848503224489126426689708),(1570,1085496716705767594),(1571,1062978719374221482),(1572,1085496717511073962),(1574,1013428674152865937),(1575,8486515704233438339277),(1576,1013429227197423769),(1577,9335137998015349260457),(1579,76473708765680674817704089),(1580,1013430876934668495),(1581,1139543212648267893),(1582,123709823328401),(1583,1139547611231649980),(1585,1121502422705283232),(1586,9187491980133442781341),(1587,1121520016233332893),(1588,1139544311153205436),(1589,1139543212648169648),(1596,129206173704365),(1597,1085497268072161425),(1598,1085494517279621265),(1600,113643491624268673533354039),(1602,1139543211641364653),(1603,5350195369497797992497),(1604,932341891634348167),(1605,792727003308638254),(1606,1058466322915647559),(1607,108202661326189092844003375),(1609,792356585258722879859044245536),(1610,1085481872895901865),(1611,76473450479741741410156716),(1614,933990),(1618,126447528566823),(1619,8376917447770257617167462351634511),(1620,1094478076094881946),(1622,9298244509318241558704),(1624,1917114),(1626,16913350842),(1628,2064618),(1629,1139516820744831129),(1630,1080963428250927248),(1631,42041866003515193329132112970132127888),(1632,869297544030847121),(1633,869295894427836569),(1634,1139543209829400749),(1635,119859251167286),(1636,85772108308513),(1638,1982698),(1641,1085473625686122641),(1643,623995230898868868974619549850),(1645,1523895),(1646,1013424279059169433),(1647,1085491220019675289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573716,get4 s2573716 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573716 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dbe003879d1429 0x1cc439a8c371099 0x15523d4c7d10f37 0x1ea432b42fd85fa) (w 0x1f361db880c8f53 0x15523e9ca351999 0x1c443e947e1840a 0x1fec26d47118b7a)) (q (w 0x1f2c49b435586aa 0xb0412086be8f97 0x15c421647d3857e 0x4a2b8c6850c92) (w 0x1432406cccd0482 0x2354546450d863a 0x12e4634484d863e 0x21b65368a5c90ab))) (q (q (w 0x239652289f9063d 0x14ca499c81b0ee9 0x25c41184953851a 0x1fc38e496398d6) (w 0x25fe40a8a9492ef 0x24ca4c7c7c9127d 0x278a499c5050a0e 0x32a24d1c53913de)) (q (w 0xb5455e49a985aa 0x14ac4908532936f 0x278602b87229243 0xfe408884ab0fe9) (w 0x2812088c31b1762 0x278e2de8ccd00fe 0x73c1f58a490531 0x1cc44908067015e)))) (q (q (q (w 0x80c2ed873706d6 0x1f1c29586d90e66 0x265c1d585c109ce 0x1c7427783670c52) (w 0xa662de89e113c6 0xadc4348a490c11 0x14ac29989af039e 0x2bc31484e707a2)) (q (w 0x16f41b385c11722 0xa642de8ccd00f2 0x135a0e7c899000e 0x1b6214ccc65150e) (w 0x7446641498292 0x1d6e3d5875a8f8f 0xb1c29a813b0d61 0x83c30486051082))) (q (q (w 0x1fd43778419148a 0xeac3ac83cf10a2 0x1f9440546b196fe 0x73a145c28b089a) (w 0x1c220e7ccdb0b86 0x1c12377c6ff0bbe 0x2c400547058b86 0xadc548848a8163)) (q (w 0xd9c0e787050162 0x2c62de8ccd16fe 0x2c405981cf0015 0x2dfc66680b10c66) (w 0x4340c640b18b7a 0x2f43d8418d8016 0xbdc18385c10946 0x16dc47b852b0c06))))) (q (q (q (q (w 0x15c244889b04aa 0x1c140c681bb036e 0x73c5bf83670162 0x2dfc52a85bd199a) (w 0x2f2058c1cf0b7a 0x2acc3ac87ad0b82 0x2dfc13a83670016 0x2c44ca81cf199a)) (q (w 0x16fc31440bd8b7a 0xda400480af0092 0x1acc342842a831b 0x1c7435887e10526) (w 0x14d413987270642 0xdac2df88df030a 0x13c02486690756 0x21a41f684890bf2))) (q (q (w 0x291c273818d11f2 0x15c66685e104ca 0x2f41b480b1132a 0x2c6058880f0b7a) (w 0x2f6002807d0f11 0x60c0d8821503e9 0x6363e48b32830b 0x73e54a8ae71549)) (q (w 0x9565598bd90015 0x1f1a132c1731261 0x223c2a6427387a2 0x136462884d684eb) (w 0x7dc4db84e68527 0x6ec474821f10de 0xc1e33a8b0a83ef 0xc4442f89e90f65)))) (q (q (q (w 0x23e0ac808e8a9b 0xa44210805f0f2d 0x12dc26c89bd07aa 0x9d60dd82748523) (w 0x2bda210c4491619 0x1afa2dec20710ea 0xb6466945f998c6 0x19a608589c48c67)) (q (w 0x19d65cd893f19bd 0x1ac64b189a71321 0x2d444538bcb169d 0xe6a382c0570376) (w 0x60628881810436 0xe6e011801d1009 0x2efa384c28704dd 0x6ec4c04759889a))) (q (q (w 0x1d363a688ea8f13 0x96a3cbc1610525 0x1c4459a425b9002 0x13ec1d347118362) (w 0x41af44fb83f2 0x18b433883290022 0x125c1bd8663145e 0x132c2648989089e)) (q (w 0x197436a889f1056 0x61d986570cb6 0x33340588af5146d 0x96c635401196fe) (w 0x3b404484ca84b7 0xca627d85648113 0x33721afc1871805 0x9d42f0449782c2)))))) (q (q (q (q (q (w 0x261227dcb7f01d2 0xc1c1ca45e18ab6 0x29e421185a8860f 0x135a1cac3cd124a) (w 0xbec2ab45a9896e 0x254423a42fb8b96 0x1d72316c539142e 0x12b440e466380ae)) (q (w 0x1acc3498b188ce3 0x6042df850e8f57 0x13a40a882ad14e2 0x60608f816682a3) (w 0x4a287cc0f1695 0xb6c5e88b1b0572 0x1a2c46b842e8f5b 0x1c7c226826d0c9e))) (q (q (w 0x205464486f50e6a 0x7c43d688730472 0x1c9c58d81b904f2 0xb6c18582d7110a) (w 0x7c62dd80570eba 0xae40bb85a10c8d 0x7e22ddcbb9032e 0xb5c58d85bb03e2)) (q (w 0xb5c41182db0616 0x2d320f8c2db0616 0x8440bb89b70b42 0xb6c0f8821f042e) (w 0x7e616d870483e3 0x2a940248bad0ae5 0x15ce16d81bb057a 0x1b643988a4b0e55)))) (q (q (q (w 0x12840b380fb0886 0x61c40280150ede 0x139c2b9800b0736 0xaf4567825703f2) (w 0x14d455281bb023e 0x15c2eb89271696 0x8740fe81f105b6 0x5dc5a783090276)) (q (w 0x1c3a0fcc21f042e 0x85c0bb81f90f12 0xc26257892683f3 0x59c63e8ba916fd) (w 0x97c493811f0612 0x208c1878151117a 0x263453381bb0a1e 0x7c40fc830b00ae))) (q (q (w 0x7e44c685c505b6 0x2cd20a8c1f100ae 0x15c0f881510362 0x7c6138871e82a3) (w 0x15c59a81b71999 0x74c2ce8bb283f3 0x9c616d80571032 0xc341878b291285)) (q (w 0xc260ba82db00ae 0x274c62f82971765 0x15ce0b882db00ae 0x47c1f18bc50a61) (w 0xc240b185730942 0xb6c138894b057a 0x48a298c1f902a2 0x125c423897d06a6))))) (q (q (q (q (w 0x1284567879d01ce 0x1f4c42486bf096e 0x5d416d805702c2 0x2bc2091c54703f2) (w 0x48c2988305055e 0x200c262412380ae 0x1cd439587f90892 0x77424686070b1e)) (q (w 0x33044248279054a 0x1c9c186830f13d2 0x1fe2157c12305b6 0x112424687f1190a) (w 0x48c393872b0f32 0x9e4157815d0276 0x292c3984531854a 0x1cac2248c1b0db2))) (q (q (w 0x163c2eb861b0a6a 0x48c16d87270a62 0x57409d81510e3a 0xabe1528735055e) (w 0x2dec0ee857d0c0d 0x7e416d82af10e2 0x88c0c08572855f 0x48c0a88b7b198a)) (q (w 0xabc138894b0612 0x16c4156412383f2 0xabc091817102ea 0x2dfa091c05703f2) (w 0x2df20c0c167095a 0x1ccc0c081f98942 0x48c0bb82a30452 0x16c402b88a70d7e)))) (q (q (q (w 0x2dfa0c0c5a505b6 0x229c12585271656 0x2d2c2eb80570b62 0xc1416d81230302) (w 0xcec014800a84e3 0xae431483a5106a 0xabe0718527037e 0x62c1578bcb0a65)) (q (w 0x24c04580910b66 0xc3414b816302ae 0x5cc129823f16f6 0x15c47a85b104e2) (w 0x6045a585d702a2 0x24618282db0246 0x32e21280ab0195 0x59a133c29d04cd))) (q (q (w 0x68411485d909a2 0x99c0bb82a3033a 0xaf42fc811f0196 0xb6c0c08091057e) (w 0x112c52540918246 0x32e36c86f50e62 0x2c1438d868d0ec1 0x32c39585d316aa)) (q (w 0x69c4e98535124e 0x28e445386bf0276 0xc1402b871d05b6 0x149c3ae85b3143e) (w 0x274c0a887270a16 0x15c45389270b46 0x8a40fe82db0b62 0x24451c81770546))))))) (q (q (q (q (q (q (w 0x2c140f840cb8246 0x24ec62c875d0e5a 0x16cc09b81670e3a 0x2b40e2853f00c6) (w 0x8e456f82b90012 0xa8c0d382290196 0x168c0bb88a70d7e 0x24449389d31472)) (q (w 0x54416d80570b62 0x32f45bd40638246 0xb6c02b88a714ce 0xc3c65e89428123) (w 0x104c39640cb80ae 0x1bd438f87310e6a 0x18c0a887270e3a 0x6a4397413780ae))) (q (q (w 0x27fc03388d103d6 0x30dc5ea85c5074e 0x2fc060800d0642 0xac07580ed085e) (w 0x193c31e86270d16 0x11340bd826f0c9a 0x293436c872d0cda 0x1d7437a871f0e16)) (q (w 0x1c9c09d815b0e3a 0x15c031812302a2 0x2c744a1400d826e 0x15c09b800d061a) (w 0x36031815105b6 0x97c12986470b89 0x58c015c30d1286 0x18c16d8057001a)))) (q (q (q (w 0xb6c02b802a801b 0x904323402b80c6 0x15f42e240bf8b42 0x3ae006872a8183) (w 0x29c28289290db1 0x1c9c09b871d02f6 0x2c740bb40a782a2 0x8bc494830b0346)) (q (w 0x29c375418185b6 0x48c0a881810de2 0x29e392813700c6 0x189c415808903d1) (w 0x9bc326864f0c7a 0x2260bd8a4d050e 0x20ac07680870995 0xa1c137864f0c4e))) (q (q (w 0x1cb40bd8089149a 0x1c7409d8123014e 0x18c1d1802b026e 0x3ac3318151001a) (w 0x9bc1438a4c8057 0xc8c217868d0ca2 0x48c015872d02f6 0x18c1d181370e3a)) (q (w 0x198c0a88727001a 0xae2468192801b 0x15c38f800d0de9 0x29c412c8b4a801b) (w 0xc8446040878a16 0x9b4327868b085e 0x226629850b0472 0x142c5a5857d0a1d))))) (q (q (q (q (w 0x1bd42b78734814f 0x10bc346865104da 0x2dcc29285030642 0x29c2dc873314ce) (w 0x9e40cb81a30112 0x15c16d82290616 0x1bd43498342814f 0xd0a075c42f0d0a)) (q (w 0x9bc32786f51056 0xe7c534872481db 0x5e428185050ff6 0x1234075832101da) (w 0x249c29385250a6a 0x9e412f8b2f1712 0x3ae0b181770276 0x12f2076c5271795))) (q (q (w 0x2b841bf82591416 0xb6c07689d30c0e 0x132c2b8869281db 0x1ca45c8883b0fe2) (w 0x1cac385828710ba 0x22c04986f50e6a 0xb6c04380eb16f6 0x5dc05f873302ae)) (q (w 0x58c1d1875d014e 0x18c00683450276 0x48c02b872702a2 0x8bc58e830a81d7) (w 0x1d74053817701d6 0xb6c39381630746 0x15c031812302a2 0x29da053c345001a)))) (q (q (q (w 0x1cac394867d0056 0x59c54286f5149a 0x4ec1a281230e4e 0x1ccc03183a3014e) (w 0x15c434a89268057 0x2fc01540eb8b1e 0x9e40cb80888057 0x5dc11585110616)) (q (w 0x54416d87270056 0xe8c00683450246 0xae02b875d00c6 0x2f7c55083951451) (w 0x16e403182db0c5a 0x9b2044c00d0056 0x1e8a09bc6510cda 0x10c41f886ff089a))) (q (q (w 0x6401d4179885e 0x23042698847170a 0x4dc34681790642 0x11cc25085d70ab6) (w 0x2c745bd83bf04b2 0xd14053872702e6 0x16e439980570eba 0x8e4031802b001a)) (q (w 0x54409180890a16 0x2242858c4305b6 0x54416d80570b72 0x2dfa015c00d0246) (w 0x16e404882b907de 0xac053800d00c6 0x149c50f403b82a2 0x257c5ee8cbf0b4e)))))) (q (q (q (q (q (w 0x16e45bf82db0942 0xb6c01d850b057a 0x34031812302a2 0x131a015c02b014e) (w 0x59a01dc9570dce 0xac0538b7f150a 0x1b12015c00d0b72 0x1cac385814101d6)) (q (w 0x2a143ae86f50e6a 0x1ccc13c83450e4e 0x97c493848d017e 0x18c02b89430746) (w 0x2df416d802b061a 0x15c4a180bf0e66 0x22616d802b00c6 0x140c3e0832d12a9))) (q (q (w 0x343ce8189108e 0x13c60385250196 0x12dc5c48b2f117a 0xd5412f895f124e) (w 0x250c58e830f033a 0xb6c015830d00ae 0x36044806302a2 0xae29c80ed0a55)) (q (w 0x8d405f84ff199a 0x1a1c0ca81770316 0x5740b08b7b00ae 0xb6c0918823061a) (w 0x2ea2031c00d02a2 0x3e2044c79d0666 0x22443087850cca 0x95c513855b0a06)))) (q (q (q (w 0xac28582b90ec6 0x8ac0bb80bf0b8a 0x2dec3438057060a 0x208c186806302c2) (w 0x340a882db0246 0xcf41f583a48057 0x140c29f85270fb2 0x2262e28087114e)) (q (w 0x29e29389210e61 0x2b3c299851d0ca5 0xe9c3768b05014e 0x237429f808107d6) (w 0x3045a540cb8e3a 0x16e419f80cb0a16 0x2c1405340898112 0x1e141d480a78dda))) (q (q (w 0x2c56780ab0a4e 0xc642a488dd0102 0x226430871d0112 0x301c29388cb014d) (w 0x16cc3a1804f0fb2 0x32f40fe871d0112 0x1762044c2350342 0x11a429384830bfa)) (q (w 0x2abc1c08c07080a 0x68465e85b10e86 0xb6c186815d046a 0x344118b7b02a2) (w 0x245c49340a78246 0x1714199886911f2 0x120a060c00700ae 0x3043238ad50bfa))))) (q (q (q (q (w 0x68465e82b90a4e 0x1c3ce80a7046a 0x5740318089000a 0x15c3438b7b02c2) (w 0x48c411830d0056 0x306006815105b6 0x14cc2be8bc5124d 0x15c06082bd114e)) (q (w 0x5440158cbd0d0e 0x208c186815d16f6 0x30600682db0246 0x142c5a5857d010d) (w 0x1c3ce80a70182 0x1a1c02b8089000a 0x18c0ae816116f6 0xb6c0918823061a))) (q (q (w 0xae015800d02a2 0x18e05b857d15bd 0x11fc1bf8835063d 0x108c031850b0a56) (w 0x15c01589d30c0e 0x208c18681610d0e 0x340a882db0246 0xeac34e883c8057)) (q (w 0x69c40d8b0515c6 0x260465e80ed028e 0x181c593848d0846 0x7f438e868713a6) (w 0x5740b0813b16f6 0xb6c0918823061a 0x242043c00d02a2 0x13f404385390a4a)))) (q (q (q (w 0x13a447a84e709ee 0xc340ae802b13fe 0x54416d81231046 0x16e4008402b801a) (w 0x79c4038b050e5a 0x1cc439587ab0fd6 0x21cc02b871f0db2 0x1c7465e8a0d034e)) (q (w 0x107407c408783fa 0x1425e883501ce 0x2a842a18c0700a6 0x96411f82570bae) (w 0x8ac36083bf017e 0xac5068873010e 0xc3409d816102ba 0x34343882316f6))) (q (q (w 0x15c16d81510246 0x2dc05d8486801b 0x4c25087630492 0x934418402b9026) (w 0x32029c4a1115a 0x22a444540878b6a 0x15c0ba8171198a 0x15e43994089860a)) (q (w 0x29e50786048123 0x2fe187854d1959 0x18e2036c3b700d9 0x3060dd8a9b16ee) (w 0x1c00988151999 0x297c39940cb8012 0x2c8c0c6810481d7 0x1f7443e89190276)))))))) (q (q (q (q (q (q (q (w 0x11b436f891881db 0x3b643e87dd01da 0x1cca07cca950e39 0x21c608412390fe) (w 0x4de39985e70e42 0x6b40a0c5bf0019 0xa1c3f8872d0e72 0x1bd441d857708ae)) (q (w 0x1ccc39287310e6a 0x57439580570e3e 0x8bc09b813b02c6 0x16843994137960a) (w 0x59e40a873282a3 0x1cca0bcc5810e65 0x161439941818b16 0x6362c387328313))) (q (q (w 0x92a0c9c57f0e65 0x15a420341978ad2 0x6a62cf87328347 0x10120d6c3f90e65) (w 0x15a420441f18ad2 0x8d620087328457 0x1cca120c5890e65 0x15a42e242498b06)) (q (w 0x9362bd87328497 0x1cca123c2470e65 0x15a4273425f925a 0x9b64df873284cf) (w 0x243a138c91d0e65 0x26d4399429d8ad2 0xabe52d87328547 0x1cca184c56913ed)))) (q (q (q (w 0x28c4399431994c6 0xcee57d87328667 0x2c82072c56901c9 0x15a44c8433d8ad2) (w 0xd562b48b26868b 0x1cca1bfc56918ad 0x15a465f43818a52 0xe8e66b8732872b)) (q (w 0x29b21dfc5690db5 0x15a426743ef8ad2 0xfe62d6873287e3 0x284a200c8890e65) (w 0x1b4c39944058ad2 0x10264a48732880f 0x28a2218c569114d 0xff4399444b8ad2))) (q (q (w 0xe62b4803887fb 0x28521e0c3c10e65 0x163439944698ad2 0x133e2b48b3488e7) (w 0x1cca268c5690c51 0xb2c39944d38ea2 0x139e2f487328597 0x1cca274c7d30e65)) (q (w 0x15a438244f79862 0x13fe42a873289fb 0x1cca287c9a90e65 0x15a43584511936e) (w 0x14a64bf87328a4b 0x1cca298c56915e9 0x44439945478ed6 0x15262b4886c8223))))) (q (q (q (q (w 0x422a6c5690e21 0x15a427d40118ad2 0x156e53f873289f7 0x4da053c0a70e65) (w 0xa0c33d41378ad2 0x263c62e4569998e 0x15ce52b81a28ae3 0x4d205fc21f017d)) (q (w 0x302a08acac7022a 0x208c18943bb8776 0x15ee0ac8c4c8af3 0x15f60ad8ba30411) (w 0x2a6425a83c71749 0x135a1e3c15b0afa 0xa643dd44b595fa 0x11b454c429982b6))) (q (q (w 0x182c29f897c88db 0xbbc104824f1286 0x182a0adc4b702b6 0x93e17282a7070e) (w 0x13a2153c36517ed 0x21e20abc15705b2 0x163c39a872b11da 0x8940ec81430c0e)) (q (w 0x12b42468545044e 0x151439389fd0942 0x19ca0a1c8c710d2 0x182c0ec84e9973a) (w 0x50e12885450286 0x26522b3c3dd0acd 0x50c1338b811512 0x6ac1a2457d8b66)))) (q (q (q (w 0x2df40d5c1430afa 0xd1617983448afb 0x15fe09d888b173d 0x15f42bf822709d1) (w 0x1606259831e8aff 0x2e43b9813f0e05 0x12dc2c08a251736 0x181c0d4888b0afe)) (q (w 0x4ec0d585450c16 0xbb407640b98afa 0x29ea05cc0b905e6 0x4fe09d8465110e) (w 0x119605c83050fb9 0x2f8a2b3c5130acd 0x2e7c2a285670976 0x4fc05c830508ca))) (q (q (w 0x151438b413f8172 0xd14232c1ab05e6 0x159e0d583e2868b 0x132402882c30eb5) (w 0xeac46a8bbd1056 0xa0c18187e70cba 0x9ec0b740518e46 0x324c10583030bda)) (q (w 0x141427886ab0cbe 0xed43c588d50abe 0x1edc3d786f1111a 0x5e402887790f46) (w 0x1c74473812309be 0x89c10a88bf06b6 0x159c12d8c7903fa 0x5c40ba82690bde)))))) (q (q (q (q (q (w 0x45c09f81ab0392 0x12dc24684ff08ca 0xd14303858f0c16 0x146044854505e6) (w 0xab40b088350b91 0x5c40ba860b198a 0x222c11283050a8a 0x1440d5826905da)) (q (w 0x5c40d889668113 0xa0c4dc85ca822f 0x9442be84e88247 0x2e7428d416f8afa) (w 0x15f441a8713070a 0x6ac3038423097a 0x15140b781d90c16 0x12bc339416f80a2))) (q (q (w 0x7262be816f04a2 0x19ec1d085690fcd 0x22409f81ab04d2 0x764303858f0562) (w 0x9b44a285450392 0x7262be816f0a8a 0x182c0ec89450ac5 0x5bc2a2826d0392)) (q (w 0x110c42941c98afa 0x13b43a9858f16c2 0x9b464286050eca 0x1f9a105c2510a8a) (w 0x13b43a989a71226 0x172a112c5450eca 0x290c49984df127a 0xab63b8817b0ee6)))) (q (q (q (w 0xb8c303858f0e7a 0x2ce438e81ab044a 0x7241058847123e 0x15141368945027e) (w 0x9a42be816f04a2 0x15f4128849b0112 0x206a176c2690112 0x1ef43e88a43151e)) (q (w 0x223447782ff0cae 0x89417687790f6e 0x251448f8b390e3a 0x151413681ab108e) (w 0x5bc0e4820b04a2 0x9a409f80890afa 0x1de415683a082df 0x2ce438e858f0356))) (q (q (w 0x108c4a28847123e 0xb1c389860b0c0e 0x2242be854502de 0xc0c23e88e68393) (w 0x22fc28287b7111a 0x2cfc40d87e703fa 0xf8c2a2817102ea 0x163c09f81ab0392)) (q (w 0x211c48f8b390e3a 0x182c3038423128a 0x15140b782c70e26 0x9a424d82690afa) (w 0xb1c2be87130112 0xf8a044c54502de 0x181c21184bd0d02 0x14430581ab0112))))) (q (q (q (q (w 0x1462a2816f058e 0x2a82044c21f04b5 0x2df42ad413f9066 0x14e41f1416f85e2) (w 0x27a0b7c4ad02de 0x32520d5c22700be 0x5bc0d58177045a 0x53425d83d7006a)) (q (w 0x5be25c813b173e 0xf5c18f80350fdd 0xe142b141ab845e 0x1c820e4c22f0a86) (w 0x2fe2105c00d0bda 0x208c18980ff05d2 0x272112c41d084a 0xf5c18f81ab006a))) (q (q (w 0x8bc3958cc9044a 0x2e409d828f0392 0x1f7402b871f060a 0xd41778866806b) (w 0x5bc01a409d8276 0x2e43d0857882df 0xc14177809d0e3e 0xd409d816f00ae)) (q (w 0x231c006880e806b 0x2762568b7d095a 0x21f405cc4b7029a 0xf6c5d2820a82df) (w 0x12cc5b78729027a 0x5bc05c813b0942 0x6ae664872a82df 0xa3a05cc0b902de)))) (q (q (q (w 0x2c5405c416f83f2 0x29645f641c982de 0x2e409d81c90fba 0x220c5f5416f82de) (w 0x329c20785ea83f3 0x65a105c6850766 0xafc0998257015a 0x8961af800a815b)) (q (w 0x6ba113c28305fd 0xeac2a8422f839a 0xab62518b8a84af 0xba648c84970279) (w 0x173a176c8b3173d 0x128c14942f390b6 0xf3c0af84dc860b 0xd165c08b9c82bf))) (q (q (w 0x9400e88df1701 0x94405880b501ce 0x4c12488c4870b 0x2f340d688d51972) (w 0x237c1d4847b0f8e 0x2d4073801d004a 0xe14058824b0162 0x7401288df068a)) (q (w 0xd1605880b501ce 0x14d4163849b05f9 0x4144e3860904a2 0xeac39887230b36) (w 0x106418d87970f8e 0x8ac20180e3166e 0x2c405a80e7068a 0xbf41f587c685fb))))))) (q (q (q (q (q (q (w 0xc7418d80b101ce 0xbf605a83450806 0x9400283730751 0x23ac0824385803a) (w 0x2c407382fd070a 0x100c20c831d166e 0x155a17ec0b5068a 0x1c74391889f040a)) (q (w 0x10b41cd800d0d12 0x1cd42248507101e 0x1ca42ef873704a2 0x33c39687310e56) (w 0xea41d58373173a 0x1439383ed0f8e 0xc74115801d004a 0x2cdc0af82730806))) (q (q (w 0x38c1a282fd1556 0x10f405880b501ce 0x33e1b48aea816b 0x57e0a988ff12f5) (w 0x8ae1b481090915 0x8ac139cb7d118d 0x15c00280e7016a 0x1421b80e6816b)) (q (w 0x67c188422b80ae 0x1407080f302a6 0x68c46342fd80ae 0x3cc17e8cc28347) (w 0x3ce02b800501c2 0x3cc07f805d1045 0x15c00280e102a6 0x54c4a6405d8456)))) (q (q (q (w 0x11e023815e81e7 0xd6207fc1290911 0x128c25583e70876 0x3bc02380ff026a) (w 0x31c0bb81a1161e 0x9cc0a980f10626 0x8ac05a80e701e6 0x14070805d01e2)) (q (w 0x2db441c404780ae 0x245416c82ef0026 0x11c095805705b2 0x424139404780ba) (w 0x15c00280e7008e 0x17639d871c808f 0x2d60a982a1105d 0x2d466187d51045))) (q (q (w 0x140708153008e 0x1c22023c7cf00ae 0xb6c05f40d181a2 0x32c205fc21f061e) (w 0x2da463540cb8196 0xeac3fc848d04c6 0x108426584c70e6e 0x94439a40e18892)) (q (w 0x20442ed851081df 0x78c39b85dd0e5e 0xa3427e40f18e42 0x3c4006880d080e) (w 0x85c108817705aa 0x96a078c721043e 0xc0c11381fd058e 0x316c09140f38506))))) (q (q (q (q (w 0x200428282c70976 0x3fe29c856104b6 0x4262508241090d 0x2e045be836716a1) (w 0x128450b8b608247 0x28ec36b41298636 0x57e0c1812b848a 0x2df4275826717da)) (q (w 0x19bc2b689b0842f 0x1b92115c3b30a0e 0xeac1db84fb0116 0x153c1cb83930646) (w 0x7f403384eb04ce 0x2dc435986d50e4a 0x20142e185b70e6a 0x2d441ad852d0a6a))) (q (q (w 0x7d40fe84eb04ce 0x22e10b8bed0376 0x1b8c2db886b1495 0x1e043be812b1806) (w 0x2de42e180570ed2 0x14b429a854f04ea 0x4ae0dd81f503fa 0x22c0958b070725)) (q (w 0x14d41ad806703fa 0x14b45a8880503ea 0x2df410b8bed0376 0xf92045c4eb04ce) (w 0x211412784d9156e 0x4ae25b894f1646 0xaf210bc3d70ac5 0x1e4c620409b8136)))) (q (q (q (w 0x11a2127c99306ce 0x1aba17ecb810376 0x11a2189c537184e 0xa742208a030902) (w 0xd9c608831b0662 0xc765be86671702 0x1acc2a98c870aa1 0x165c28388930fa2)) (q (w 0xd1646c87830f0e 0x267c4eb87910e55 0x1cb439887350a0e 0x19c29a8539068a) (w 0x201438e86f9160a 0x19419080270036 0x260c56b8b8b0882 0xd6c0338429063a))) (q (q (w 0x290c2da85c306ca 0x2c60885bf04ce 0x2df41b38bed0cce 0x2dec22a401b9702) (w 0xa4458818b032a 0xbc49a8766863b 0x19c38e8b05063a 0xbc5bb8b98805f)) (q (w 0xc245c58a0300ca 0x1ae43f484350866 0x19c333800b0036 0x170c5be836706ca) (w 0x16fc1338a430b6a 0x6e6088b8117da 0xbf438e831d1609 0x5a217ec067000e)))))) (q (q (q (q (q (w 0x2c1404b8099026e 0x63a09bc06500ce 0x1c740c7c80516ee 0xd5c17e81370613) (w 0x19c22087e908e2 0x128423f85c306ce 0x12b4032847b10d2 0x16fc1338a430036)) (q (w 0x2df41b28c1117da 0x329431842fd9702 0xb1415f81a7058e 0x8cc39180fb112a) (w 0x25c04c815d03fa 0x1c74582871f026e 0xd1c1a5881b031e 0xbf421a8331069a))) (q (q (w 0x21a4252816f00ca 0x6c23f84a1095a 0x16fc13385c31486 0xd945f680671822) (w 0x6e5c08b7d06ce 0x2c5a8818704cd 0x11c4017418f900a 0xbe2e186b90fd2)) (q (w 0x3341ea80fb0639 0x264017844107ea 0x6540cb8a1103c2 0x170c458818b02e6) (w 0x99c4c3852b1486 0x1c7445b8b051822 0x6c5be88fb031e 0x9c5c0806717da)))) (q (q (q (w 0x5a404b402f8032 0xbe2df802e812f 0x26621c833111f1 0xc418f83f511f1) (w 0x99c4c380990052 0x2c14608802f0b7e 0x23ec0c7871d116e 0x19c5f6801b16fa)) (q (w 0x6c47d800b1702 0xb4a00dcb7d17da 0x10fc06b802f8fbe 0x5dc2df85b5086e) (w 0x21a416d82df0e46 0xc658284a10e56 0x199c06c8a430166 0x12b40b7871d051a))) (q (q (w 0x2c0868667152a 0x272c47e836506ce 0x6c6088b8116fa 0x6945cc409997da) (w 0x16d415585bf0a32 0x24c0b183df07b6 0xc9c26b84d5146a 0xbe01787228167)) (q (w 0xba066c763032d 0x332439585bf0b6a 0x2e041cd871d0e56 0x26406e8b7d0216) (w 0x98c5ba402f8036 0x17540b48095005e 0x2c140598007019a 0x9446f839b0e3a))))) (q (q (q (q (w 0x5c01180dd00ce 0x304404c801b01be 0x2df408580651702 0x1965c08c11146a) (w 0x2e045be853f188d 0x19423f8952812b 0x2df45c08c11012a 0x25c1ee802e80cb)) (q (w 0x1c7458280dd002e 0x6c01288df0736 0x12845c0810b00ce 0x2df404c88690952) (w 0x15dc39a402f9822 0x1cb439287310dea 0xbc0a0813707ba 0x21a40b7872b0b6a))) (q (q (w 0x5c60884a10952 0x2c1406f871f01ba 0x9446f839b0e3a 0x42c033801b0132) (w 0x2e0403281b716fa 0x10f45018482802f 0x19415b80170c16 0x26401288df1822)) (q (w 0x19c5be8b810036 0x5c21e8486802f 0x2442017c01b16fa 0x37c00384690a4e) (w 0x2645c080170036 0x242c15f406596fa 0x16d40db80310c0e 0x37406f800708d2)))) (q (q (q (w 0x1c74033802511be 0x5c4ad8be90736 0xbc256816f1702 0x6c04c8c1116fa) (w 0x5e2f3872100ca 0x281c29786030581 0xdb45f681bf021e 0x30445c08b7d002e)) (q (w 0x6e23f860a802f 0x53443e808f0291 0xbe1fb80c4804b 0x1c8a018c1710365) (w 0x86438e40658292 0xf0c4d18262812f 0x2ce10d85648133 0x342062c1fd1191))) (q (q (w 0x11b414940d182f6 0x2cda06bc155096a 0x15c4a140df8346 0x52659e853c826f) (w 0x134201bc171006d 0xda4004842907f6 0x4962e08125178e 0xa345758a47038d)) (q (w 0xda40028335017a 0x2baa0aac07d024a 0x232c5548501121a 0xda4002807d02aa) (w 0x126c448873480fb 0x5a61b4848882ab 0x19c40258ad1172d 0xa3c004800505da))))))))) (q (q (q (q (q (q (q (q (w 0x4ec067804300ea 0xa6420d8aba82e3 0x19424281310412 0x1d41b483050946) (w 0x5c409d80cf0086 0x20fc24f84968087 0x10c48c813d0f2e 0x10e067807502e2)) (q (w 0x128c41f849f05d1 0x121435184d88317 0x4ec02181710316 0x10e067807506d2) (w 0x128441f895d1971 0x2bcc161417182d2 0x32e45cb852f0746 0x7c4250849f0096))) (q (q (w 0xda40678009093a 0x624523404b82d2 0xd2c025854b0317 0x20fc49f81f102e2) (w 0x5a4250849f093a 0xcac1b4848b0012 0xda40b4893f107e 0x99c5238b808097)) (q (w 0x5a61b4825f0b7e 0x1d741c186910e55 0x2bfc1a682510f1e 0x1c9c025804315a6) (w 0x1344092800501ce 0x122c20b81690012 0xda424484ad10d2 0x1cb40bd85bc81cf)))) (q (q (q (w 0x1cac38f87310db2 0x5ac0738147173a 0x1f438e84ad001a 0x10c067807500ce) (w 0x2426881250096 0x122420b848d02d2 0x32e465883690916 0x5a424584d10316)) (q (w 0x2f3a021c3690012 0x124027836912a6 0x17ec463404b8086 0x1241b480051196) (w 0x2e740258043021e 0x10e021810f17da 0x12e02187c50015 0x7c2027cadd1341))) (q (q (w 0x26c0bb407594ae 0x60c0c28755047a 0x9945988b2c80fb 0x1dc02b801d00fa) (w 0x60c66d81bb03ea 0x128453083948137 0x99c2e1827500ea 0x26c2e082770b6e)) (q (w 0x2f1c0fa807d04ca 0x1fc44c8cdb0376 0x1c02b801d00ee 0x201466d407d8306) (w 0x98a03ec18300fa 0x3104025407f8942 0x87417583ae8137 0x972067c13b061e))))) (q (q (q (q (w 0x2b2073c0dd005a 0x2e45be8bed0216 0x4ec2ed87371052 0x2b602b8cc905f2) (w 0x231a05cc10b02ad 0x12dc60840ad815a 0x176c4634125918e 0x23c056872a828f)) (q (w 0x201c325826e815b 0x24dc5b7896882af 0x1f045b7416988ba 0x6ac0b4c16909ae) (w 0x4f2056c13b015a 0x496056814b024a 0x15c0ad83f10595 0xfe4394417188be))) (q (q (w 0x5c439b8c110bbe 0x135c26c893706fa 0x2b409e814b024a 0x11c22040ad8276) (w 0xd1c1a987f30ae6 0xf1c55b8a99118e 0x118426b84a309b6 0x135c0e48c10808f)) (q (w 0x4ec056804708c2 0x11e09d8169118e 0x1bf4092c1470e6d 0x2b409d82a102ee) (w 0x4ec111831082d3 0x262c0bb417182d2 0x5a60b481710276 0x5c60e0897504cd)))) (q (q (q (w 0xa6c0a388f30e6d 0x1caa0b4c0ad02d2 0x5a41734185808e 0x279a0c5c0ad008e) (w 0x2b409d830f016a 0x1b040238169051e 0x27430540b58316 0xc3418782a1052e)) (q (w 0x61406780b50276 0x51c39b828f05de 0x11e056804702d2 0x104204ec08f00c9) (w 0x39c07e83590b6a 0xb423185c30662 0x1f745cf80dd0956 0x2b6023813b029a))) (q (q (w 0x4ec0568bab09b5 0x2b409d84d8815b 0x231c0858bec816b 0x33e05a80470fba) (w 0x1f7415382e51971 0x33c09a8bed008e 0x231c09d87e900c2 0x5345cf87dd015a)) (q (w 0x22ea056c047016a 0x17c18f81770662 0x170c15440cf80c2 0x33c04f85b5033a) (w 0x39c07b80fd0192 0x2e7c06e802d015a 0x4ec05a814d0fba 0x21f2056c273008e)))))) (q (q (q (q (q (w 0x11840ed409d813a 0x4ec0328b9f1232 0x2d60568353008e 0xb40a6808f10f9) (w 0x272016c047016a 0x37c22c409d808e 0x32426b84a31532 0x118406e80f7000e)) (q (w 0x2d6016813b013a 0x3dc05a8acb09ad 0x27406e846104ba 0x27601680070276) (w 0x5ec10280170c81 0x674551871d0e46 0x1c7c39a82a90a0e 0xeac2e188c70b6a))) (q (q (w 0x16fc39680fd01ce 0x534016813b01ba 0x2b4023809d173e 0x3dc06483d70e62) (w 0x534016813b01ba 0x11c04e8b9f0fba 0x2fb4463402d815a 0x2fdc1728104816b)) (q (w 0x1ff423887dd016a 0x2740a6802d08b6 0x412064c047015a 0xe1c3fe860b17ee) (w 0x1fa423880c908b6 0x53401687dd015a 0xfe2067c047013a 0x324067811517da)))) (q (q (q (w 0x116c3f487fd0712 0x5343ee802d08e2 0x4ec00280ad013a 0x11c391402d808e) (w 0x2b60a7871c813b 0x1c72064c07b0e39 0x88438e40cf97f6 0x31c16e812e81bb)) (q (w 0x41c0da82c0818f 0x17c17087070016 0x53405a802d0276 0x17e0238b9f0fba) (w 0x231c0ea82c10169 0x2d402387dd020e 0x37c0df8b8081bf 0x276206fc8c7016a))) (q (q (w 0x5dc01985ab033a 0x36406180c70262 0x4ec06f800b0206 0x1f740a680b5005a) (w 0x31e02f8047173e 0xc7c0bb823f005d 0x3640618acd0066 0x2c3f485c70206)) (q (w 0x17c063805b00c2 0x4ec0a687dd173e 0xb605a802d008e 0x940958b231231) (w 0xb405a80470276 0xfa2012c125013a 0x12345f3402d86f6 0xce16b871c805f))))) (q (q (q (q (w 0x1c72023c1b10e39 0x2ddc38e405b920e 0x1861d589d080bf 0x21e204ec31512f1) (w 0x30438e40b58bea 0x22e045871c8183 0xc2063c8c30e39 0x1c7206cc0570422)) (q (w 0x195c07940df96a2 0x3de10a811681cf 0x2a8208ac2130061 0x85a08bc15105e2) (w 0x1a8427041258442 0x31616380c4825f 0x4c65f184e702ed 0x132209ac4b708ed))) (q (q (w 0xec20a3c3ad092a 0xa2430e814f88a2 0x106456b4151828e 0x96c400831f0e9a) (w 0x27d464b416987de 0x29aa0c2c86904c6 0xecc32e80011056 0xdac434809a8003)) (q (w 0x954524811c8317 0x12844208c590912 0x2e5208ec04306ce 0xe7a0c7c7dd095a) (w 0x3a20cac32d0796 0x11dc03241a38a8e 0x3ea0d2c13b01ae 0x14d412b40fb92fa)))) (q (q (q (w 0x6ce0ac82908363 0xbd208ec8e50239 0x1fc49589390ce6 0x6c426a41b58252) (w 0x173c2c784430c0a 0x196c3f1889f17e2 0x6c628382ff0cb2 0x2d220ddc8cf09a5)) (q (w 0x23c0ac83d5129e 0x123a047c4b71646 0x14e4475860b0326 0x227c415802c837f) (w 0x196c32e844f08a6 0xecc28382271376 0xef410789ec805b 0x225c07f8842838f))) (q (q (w 0x14429c822104b6 0x2b940df84828393 0x31ac10b8869128a 0x6fe29c82a31002) (w 0x29ac24683ab0135 0x313c08e41d597ce 0x1de03b871c823b 0x62c1b589fb009d)) (q (w 0x13e1b388c70a72 0xc844d2807b1155 0xf5a0edc39f074a 0x78629c89710546) (w 0x1acc302858f05f5 0x19dc36a85350fc6 0x261a0fac39113ae 0x7d20c9c4c30326))))))) (q (q (q (q (q (q (w 0x141c191848306b6 0xeac39a8725035a 0x4ec074808f0e62 0x3b425180250e4e) (w 0x1ad4105829483eb 0x26b2104c4490d66 0x83418141938326 0x74c12d420b84fe)) (q (w 0x74e24788e70382 0x83629c898711c1 0x83e26b87c1127d 0x83a015c02b1969) (w 0x58433a416382c6 0x846256816e841f 0x84e26c894f07c9 0x2ab210ac4ad1465))) (q (q (w 0x182210cc3a91562 0x12b417787f5049a 0xf2c0d688f88437 0x1a4c3e881db078a) (w 0x76e021836703aa 0x237c18f8111067d 0x1ec1944111815e 0x244106407b87a2)) (q (w 0x87c04481250e9a 0x1d62044c5390546 0x148c5c3412585e6 0x6b41c5848312ca) (w 0x107c23a895f138e 0x251c40f84d7129e 0x139c0ad420d8942 0x30a20adc057096e)))) (q (q (q (w 0x1f041a58081043e 0x26c24f893f11ca 0x10c4cd8b9112ba 0x231c3ae409b879a) (w 0x87e62788e4843b 0x1efa110c1ad090d 0x7f438e885f0062 0x1b6429081ed09f2)) (q (w 0x1cc40ed84490a0e 0x231c396804f0e4e 0x32c439a8bed173a 0x203c395899500ae) (w 0x27ec4ae4223972e 0x62e1b5818b0a72 0xecc1f483230289 0x1efa0a2c447088a))) (q (q (w 0x112404e422781b2 0x1c844638727186e 0x20ec5ce872d0e4a 0x88c39580ef013b) (w 0x24409f40ef97da 0x2240e081bf027f 0x3bc4078b970286 0x74a077cbed0446)) (q (w 0x22604481bf027e 0x4fe06886210eb1 0x15c38f80ef1961 0xc9402a811a81df) (w 0x1a0c16380a10202 0xc2c56c818d0702 0x1a14295852f184e 0x7f42c7871d0c56))))) (q (q (q (q (w 0x74413c828504fa 0x13e434e86930a6a 0x266426681ed1362 0x1234317844914d6) (w 0xd9c46382550e4e 0x1c2c39685070086 0x1cc45ce8735101e 0x5740a986d90ff2)) (q (w 0x1c9a02acbed01de 0x1cb429088c703b6 0x1cc45ce8735101e 0x9445f6805500ae) (w 0x27439a405597da 0x2fb41288bed00aa 0x156658872b172e 0x179c407804f0111))) (q (q (w 0x2e72027c0550e42 0x2e5c027805597da 0x231c10f404f9962 0x2264208bed101e) (w 0x1b438e86e9044d 0x2c8c36c88c70e4e 0x231c106409d8e5a 0x2fb40ad809d101e)) (q (w 0x22639880890e4a 0x276463811d101d 0x1c9c2268c370249 0xa1c5f6809d118e) (w 0x141c04481610dea 0xac39a87310e5a 0x62c407402b80ae 0x5dc2f381ba8113)))) (q (q (q (w 0x156a03fc05100fe 0x99c0dd817714a2 0x1c84044807f0132 0x25ca03fc53900a2) (w 0x11ac1f084d50a26 0x60c38e409d879a 0x3be0c3871c8143 0x202080c17f0e39)) (q (w 0x78c0e2408183c6 0x4960f182308237 0x1c720a1c1b90e39 0x242438e415b83de) (w 0x5fe43d871c82c3 0x1c72072c0e50e39 0x2da438e4183969e 0x62e0f9871c830f))) (q (q (w 0x1c720dccb310e39 0x2ffc38e41bf957e 0x716167871c8383 0x1c720edc5150e39) (w 0x30d438e41198232 0x7be491871c83db 0x74a0f9c7550e39 0x91438e41d383c6)) (q (w 0x87e36b871c841b 0x1c72039c0730e39 0x78c45042238802 0x8c64c2871c844f) (w 0x1c72119caa50e39 0x27ac38e41498292 0x9160f1850a847f 0x1c72126c9f10e39)))))) (q (q (q (q (q (w 0x2dac38e4255967a 0x6f60de871c84af 0x1c7209cc1390e39 0x2d8c38e425f925e) (w 0x9ce5a2871c84c7 0x1c7213ecbe10e39 0x180438e423d847a 0x106020871c850b)) (q (w 0x1c72143c3790e39 0x78c29241fb83f6 0xa36294871c8513 0x1c7205ec0bd0e39) (w 0x7dc38e427584ea 0x73e0e7871c83ef 0x1c72148cc890e39 0x153438e42938736))) (q (q (w 0xa5e2f0871c852b 0x1c7214cc35f0e39 0x219438e429b90ee 0x3de07b871c8543) (w 0x1c72112c2250e39 0x38438e40bf817e 0x3c6078871c81c3 0x1c72091c1230e39)) (q (w 0xc438e415f82be 0x2ce059871c8063 0x1c720b8c1e302e1 0x36438e407d80fa) (w 0x1ee03d871c81b3 0x1c720e4c1c90e39 0x86438e41e39792 0x45608a871c8433)))) (q (q (q (w 0x92a153c0250e4d 0x2e9a154c02500ae 0x6ac1d78cbb14ca 0x1cac154813b0436) (w 0xddc189421b809e 0xa840bd8bbb0fee 0x74410a81ab075e 0x8243f685570a6a)) (q (w 0x86c3928c371076 0x112428f813b0bde 0x1cd43988507054e 0x1cac15484790e5a) (w 0x7465cb880f009e 0x5dc150817103c1 0x85448281ab075e 0x4ec0288539006a))) (q (q (w 0x7445cb872b009e 0x1c841ec8995101e 0x13e02b871f00aa 0x154027807f0055) (w 0x1dda015c995172e 0xac658404f9282 0x442015c0570e3e 0x63c19988b50fb6)) (q (w 0x20ac0ea8b13173e 0x231c3938c810d92 0xac391872b0e42 0x2fb4407872d0a0e) (w 0x17aa03fc7350e62 0x13141538059081a 0x1b54342882b1676 0x141c2e786c30d92))))) (q (q (q (q (w 0x20ec2f684f700b3 0x1cc45f6807f0e4a 0x1cb439a872b0e42 0x1fe134802b0936) (w 0x44608b818701fd 0x2e7c08b89f5042d 0x14e4391872b1626 0x2c14163850882e3)) (q (w 0x182c0fe89f502f6 0x12b408b80ff0222 0x38439340ff8a72 0x20ac39581c9118e) (w 0x3fc38580f30cba 0x22429c82a302e2 0x9a424d807f17da 0xac39a872d0e46))) (q (q (w 0x137c647872681c3 0x1f4407081d3118e 0xa8c0b880f30cae 0x22439285390e46) (w 0x1cd4396807f17da 0x1fe5cb880f0056 0x186224806114d5 0x34c207866107e5)) (q (w 0x10bc21585cd09c2 0x1a9c34586c3191e 0x226326864f0c92 0x1b6429d83b713d9) (w 0x257c38581a9011e 0x141c0d882c70592 0x3b2070c4a10e62 0xf9207fc13b0b52)))) (q (q (q (w 0x4744a781f50326 0x203c250805301d2 0x4ec0128bed172e 0x6ec09881b480a7) (w 0x231c08e872501c2 0x2e5c5f6880f0942 0x126c391872100fe 0x14c015872d04d2)) (q (w 0x1fc015872d0e46 0x1ed447284be8057 0xf3441284d91382 0x1d6422682f280a7) (w 0x202c32f856a80ff 0xc8c03f40e18a0e 0xae015873480ff 0x21f2074c9770015))) (q (q (w 0x11bc49d8065137a 0x277c02540ff81fe 0xaa088c367049e 0x56435e402b932a) (w 0x4ec63281a4822f 0x1ee06e807a823b 0x4c6079882d00c1 0x3f412e88af12b1)) (q (w 0xae02a802a81fb 0x4d202ac2050aa5 0x30c0f8413582b2 0x12b41dc81330836) (w 0xae0158cb08187 0x4ce1ef80dd1139 0x1c7a0accab71231 0xae5f6802b178e)))))))) (q (q (q (q (q (q (w 0x2020b8cab70e15 0x12c43480af032a 0x1742025c04306ce 0x1b62040c38f0a1a) (w 0x2be3928b05060e 0x1520c7c9c90e55 0x51c0a740558a0a 0x53e158802a828f)) (q (w 0x2dc066c47f0199 0x2de0158a0d0baa 0x99c13a85330e46 0x320c9c02b0d5a) (w 0x1c8c0cac02b118e 0x3e41b683a28353 0x1ddc0f68101051a 0xcc288817708ce))) (q (q (w 0x1c8c0dac02b0d5a 0x64e4f081930352 0x15442ca85930775 0x1f8c44f8bf106ea) (w 0x31c28386590cb6 0x1f0c3c3878b0f02 0xac13386e10a6a 0x1c9c00b8b108353)) (q (w 0x267c35983230daa 0x1cd439585070fda 0xd6c1b387310352 0x1f7437085350a66) (w 0x1ab4133827516f2 0x6a6015819305f2 0xa0c000c001018d 0x1edc3c187a70e2a)))) (q (q (q (w 0x1f7439881a90e8e 0x14cc2f78b7906ce 0x147c23c826704ea 0xac0c982f90d5a) (w 0x86415780e88353 0xac35680bd06ce 0x1c2a0e4c72501d3 0x11e438f82830002)) (q (w 0x17bc39a802b0a3e 0xac39886ad16f2 0x2de43ee81c90e56 0x6a40c982f90d5a) (w 0x1ea418040018056 0x9f408581fd0fba 0x1c9c15e82c5058e 0x9d426f88c7031a))) (q (q (w 0x1ab40d480e90002 0x6015819305f2 0xe4a045c08b0e61 0x22c3d387830766) (w 0xd6c1b3806703fa 0x14cc29a8a730eee 0x1ab413386e102be 0x2f1c01580010e62)) (q (w 0x2f1c07440018002 0xac1b380df04ce 0xac06684688117 0x2ec3018902819b) (w 0x33601580cd159e 0x1bb4005818b02ed 0x30dc01586ad0722 0xc0432b86d50e4a))))) (q (q (q (q (w 0xb7c13e810d03fa 0x33415e82c5058e 0x1f742da87270e46 0x9545bc835b016e) (w 0x1b8413a820d0a66 0x22c00086ad04ce 0x16dc00082510056 0x2a7401540018002)) (q (w 0x21e043802a81bf 0xb14072853106e1 0xaa074c02b1536 0xb54015418b97e6) (w 0x6a616f802a8327 0xaa0e4c2dd0055 0x1ab401541b7836e 0x59e0b3802a83a3))) (q (q (w 0xaa087c10f0055 0x42c015410d821a 0x74e15c802a8217 0xaa0eac2b50055) (w 0xb640154107820e 0x40e081802a83c3 0xaa0f8c2bd0055 0xb0c01541f58582)) (q (w 0x85615f802a8413 0xaa10bc2e50055 0x53c0d74219858a 0x86e0a7823a835f) (w 0xaa023c0470055 0xb6c01541438286 0x91e123802a8477 0xaa127c2b30055)))) (q (q (q (w 0xb84015425585c6 0x9a615b802a84bb 0xaa150c9e90055 0x288c01542a3855e) (w 0xaae51a802a8553 0xaa157ca390055 0xc64015417f82fe 0xace481802a8563)) (q (w 0xaa075c0eb0055 0x2c5c01542b5959e 0xae64d9802a856f 0xaa072c0e50055) (w 0x2dec01542bd941a 0x60e0c1802a857f 0xaa0dfc1bf0055 0x16c01542c194e6))) (q (q (w 0xb0e1ae802a80b7 0xaa162cb790055 0x2cbc01542c9917a 0xb3e51f802a8597) (w 0xaa169cbfd0055 0x53c5f242d59656 0xb662eb802a85af 0xaa007c00f0055)) (q (w 0x13d401541c5838a 0x76e0ed802a85b7 0xaa08cc1190055 0x7b401542dd8baa) (w 0xb7e515802a83db 0xaa0f7c1ef0055 0x2a5c01542e1906e 0xb96660802a85c7)))))) (q (q (q (q (q (w 0xaa173c8f10055 0x66c015421f843e 0x88e111802a8337 0xaa174cc050055) (w 0x10c401542eb8812 0xbc635b802a85df 0xaa119c2330055 0x52401540f981f2)) (q (w 0xbce335802a8293 0xaa17aca270055 0x914015423f847e 0xbe6370802a848b) (w 0xaa12bc2570055 0x4e401542fb8eae 0x17e02f802a8273 0xaa063c0c70055))) (q (q (w 0x9cc01540338066 0xbf6333802a84e7 0xaa181ca110055 0x1c64015427d84fa) (w 0x8f611e802a860b 0xaa183c4690055 0xa7c01543139512 0x28e0a780a2853f)) (q (w 0xaa18ac4730055 0x133c01543199796 0x106020802a863b 0xaa143c2870055) (w 0x19fc0154321901a 0xca6248802a864b 0xaa195c9dd0055 0x143c015432d8c66)))) (q (q (q (w 0xcce288802a8663 0xaa19ac8730055 0x2f4015428d851a 0x9d613a802a817b) (w 0xaa0fbc1f70055 0x73c015433f8cd2 0xa4e149802a839f 0xaa006c00d0055)) (q (w 0xa640154295852a 0xd1654d802a8533 0x8ba14dc29b0055 0x3dc015422f829e) (w 0x896112802a81ef 0xaa156c2ad0055 0x53c07840bf817e 0x5060a0802a81e3))) (q (q (w 0xaa091c1230055 0x1b44015414f82be 0x4ae095802a82bf 0xaa184c3090055) (w 0x209c01540c18182 0xae05c802a8697 0x16c05cc16102ed 0xd360008b8080b7)) (q (w 0xee455c82490c1d 0x85c18184ad1096 0x2a407143038216 0xc6c19780290ffe) (w 0x6740cf833b02d6 0x40442588c7012e 0x5dc0e98977050a 0x32c19080130016))))) (q (q (q (q (w 0xd3400081950606 0xc52014c143008e 0x2a614d8167046a 0xa600080291971) (w 0x93c1b882491695 0xa4023801303a6 0x32e4000834d0286 0x3f429040298002)) (q (w 0xe9c0f7834f02d6 0x9c01180b9179a 0x59c0fd89770032 0x94406583210026) (w 0xd3400082c5032a 0x465c80430052 0x9e1a688c68047 0x20ec24d844900b1))) (q (q (w 0x1cc4392872d0e6a 0x944395872708f2 0x8c1a68027001a 0x2e7a011c0011972) (w 0x13bc01140278082 0x293c14240018002 0x246c367831e8047 0x4a014c97711aa)) (q (w 0x7445c0404783a2 0x8c120837080b3 0x93c02c81670446 0x7440a1804703a6) (w 0x95c60840238002 0x27a065c267008f 0x1a7c17b812d024e 0x129c11f81ce813f)))) (q (q (w 0x66404f83d7011a 0x61c0bb82b30eee 0xc1c1a284150176 0x204fc0c10466) (w 0xc0439140cb8196 0x1bcc39540e38cbe 0x231c39380e30d3a 0x250406e8a4f05be)) (q (w 0xb1c085827d03fa 0xba207ec1f10432 0xa3428e82d30312 0x5dc3bb8c8b0202) (w 0x3f40c58247030e 0x407b808b0196 0xcb8046 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1080990369440292910),(1,220453289410566),(6,16980295873),(7,15033966781),(8,932344090925940851),(9,1917106),(11,14429347855),(13,9335115471219240435867),(17,1035951074295767086),(18,1761313),(19,123158187589665),(20,596756620250818924846089560110),(21,986394431803498610),(22,1382810917751983999916422046837730521983148064),(23,12987503189936136970272),(24,8671005642625155178542),(25,12953428014),(26,1139543211910078497),(27,524949448326762066995364200593),(28,9187428918740993122419),(29,871575679870109442291643645984),(32,9731162145),(33,14698537099),(34,2064615),(35,1085496717980098606),(37,76473229100791863127883823),(39,1085473624478236718),(40,139104395567159),(41,5111781311226158132898731801182364),(42,13577853039093062574127),(43,1581239),(44,11476557870),(45,810741401750978606),(46,869298092914122798),(47,129203958825006),(48,7140004938915411448747889822990368),(49,134702389682331),(50,105563317993505),(54,34155954825249060334985233),(56,2877773149089082458118),(57,72845861012834956428271662),(58,594279228830492691171216851059),(59,79724190687278),(61,1085481321864765486),(62,1058469619772219438),(63,299612925378793142670347132953),(64,9335174030111171854543),(67,16980582593),(68,28409287425890310251487321304264585782441577734191),(69,1058472370967797806),(71,9335169517713907490961),(72,16443531378),(74,139101979623539),(75,97318121644078),(76,9335137998015014060238),(77,8892389113150192607425),(78,623997044324487281515031126223),(79,23021338347662120861714298893850554152079328174126),(80,100616522227758),(81,849264348114804446112893894681),(83,9335115480016474161266),(84,559615092755095888628296859694),(86,1085481321059459118),(87,62264992881410568043757615),(88,1695927),(89,1085495067505139758),(90,309521583406471140555536924704),(91,76472638678866419527270515),(92,810742502336348206),(94,1035941725963640878),(95,1085496166010060846),(96,129202952192046),(97,5131991912145547659635698408038515),(98,57128275416953138807308302),(99,11806974588824431476768),(100,113809185431598),(101,614089292363962176445641768992),(102,626469296813802820954270023795),(103,98967925956654),(104,93696215596118192817561625),(107,123708950945945),(108,1058472369222688814),(109,119860794843279),(110,132503030603822),(111,120409476645021),(112,2454456322406842484918067816349728),(113,1950164195794616352),(114,819739803905843246),(115,1020139065821633027777430478880),(116,579422134675060176569446064174),(117,93468824330354),(118,12886179873),(119,127004801294382),(120,12953460782),(121,792358098593123057195991621664),(123,1085493966248714286),(124,129204562903086),(125,68009604453651418717520008),(127,1139547610023460897),(128,92919940833326),(129,10537361555),(130,2064602),(131,10537361547),(132,9335065931621728469106),(133,14698127515),(134,14698111123),(135,14698111115),(136,9298240006267967594703),(138,8671005642624953622574),(139,136904298438801),(140,101716369686574),(141,1053936882281431087),(142,9187491972435854729249),(145,124258706415662),(146,7084346956007787855919),(148,9335137998014946959561),(149,1139534411521564825),(151,4206335084793312657414),(152,344405803104593280469449782231131922817056),(153,1085491215993020462),(154,1139534414675681425),(155,9150454358654194024600),(156,1139543212648120366),(158,85772108693537),(159,36573806464473370882072601),(160,16980435137),(161,11476754478),(162,479173070185680136428511368532915827367968),(163,123323420671523352381489177),(164,1058470168857100334),(165,123155504037921),(166,123158188458017),(167,8670987648568080523310),(168,58488567355921001171205125268318715929),(170,614085966415816465603772252192),(171,255032575083620988169172074518),(172,8892344059007547342881),(173,97318255845422),(175,100617327558790),(176,93469830922286),(177,1013430327178698897),(179,98415552807026),(180,626472622171607635956560248947),(183,1139532212229529633),(184,132506251894812),(188,134705409581170),(190,100616656707630),(191,129758144315438),(192,124808731189362),(193,9335133471322622132270),(194,626470506330044367074091171985),(195,132503232192558),(196,15235440754),(197,12148170866),(198,15235178610),(199,100953570588129946547904586),(200,7626800098753644282063944331755574),(201,12953559221),(202,16980123762),(203,819754100241612915),(205,864776349599670305),(209,76473192180282117944770674),(210,8302025738899659399201),(212,16980091061),(213,123155772538913),(214,120410819158130),(215,1342130966025822218),(216,42041399453588977567467017059187490848),(217,76473413581746696365514897),(218,76171182131343340499517486),(219,15772000427),(220,101716235460654),(221,76473708761182573151199346),(222,1058470171138678830),(223,8670987648019867975726),(224,1085460978416599086),(225,1139547611097399503),(226,1139539913039126574),(227,34155991763765507513384977),(228,12685058205),(231,76170997470221978421116974),(232,15771983918),(233,12013887643),(234,12685041819),(237,103365704048686),(240,12953559197),(241,936862535235280942),(246,986385086827159598),(248,12617924778),(249,1085468126920122414),(250,12617859226),(251,9298217485518836449326),(252,9335038905077034336289),(253,932338592495321134),(260,103366039781530),(261,11806425149669825126432),(262,1058470171943985198),(263,1085491219952836761),(264,1139532216457388065),(265,72543851202616101191286928),(266,12617924762),(267,16980091037),(268,11946770586),(269,1378164161628233746),(270,100065759608855),(271,8670793958046955520046),(272,990912328840200306),(274,8671010126431492587566),(275,8633846428353745231919),(277,2454456322406842629050850762940448),(279,1342132619454013450),(280,8597218666330316947502),(281,129205233991726),(285,16980123837),(286,8892154900677513232430),(287,1085496715765874734),(288,14161436786),(289,70730204160208885702017159),(290,1053945678844493871),(291,12013690994),(292,134704335839346),(293,1117019165787865203),(294,62266173729764506728448046),(295,12685041835),(296,2039922),(298,16980091053),(299,1139543212648316974),(301,1139543212648005808),(302,12684992669),(303,1085494515199189038),(305,1040445324785672238),(306,1080969475833340048),(307,15436898419),(308,12684976283),(309,279794095989347741577211330592),(310,1139540463198052466),(312,9335133493865563725938),(313,1139539913039519790),(314,1135039063265132590),(323,8670987648019868229678),(324,5132063720829809704225341080231983),(325,299615645498780756036223762457),(326,8670663344861400154158),(327,123155772473377),(328,932341891030114350),(329,129202750808110),(330,1139534412393635886),(331,72846525437937515333238830),(332,1058472915756965934),(333,94018043166766),(334,9335169523761758765171),(335,9335174026812435374233),(336,132504104575136),(337,120410080436338),(339,704545),(340,129205569691802),(341,139103993299117),(342,123709756686493),(343,139104932823221),(344,1139534965237260402),(346,12617859219),(347,9298240006267967193242),(348,120410617757835),(349,106114953125934),(350,139101174317210),(351,139101174431920),(352,129203757498414),(353,139104932954293),(354,139102919147677),(356,12416622746),(357,12416622762),(358,1842040971433844776),(359,100617327837352),(361,129207314825355),(362,120410080772243),(363,91284894117780385517895718),(364,139104597409985),(365,139100369076378),(366,139101174382762),(367,16980091048),(368,10537361542),(369,12684951709),(370,106114483224721),(371,106115221422225),(373,100616723710066),(374,67707483715237151939543073),(375,846776797584769139),(376,8670987648018660163630),(377,986388935117963421),(378,139104060088490),(380,129758144512046),(381,129205234171950),(382,120960977658003),(386,129204428587054),(387,819748601005752435),(388,8671005642622873157678),(393,132506923581613),(395,108208011521560239842902054),(396,9334966838136409505953),(398,1139510772894089331),(402,123709756276893),(403,9335110970919221928151),(404,139100905734177),(405,139104597278877),(406,132504104444049),(408,106115020046450),(409,106115020177522),(410,139101174382746),(414,121510196109427),(415,120409476710557),(416,12618608887587232473170),(417,12987624843750588809241),(418,12148097178),(421,139100167577754),(426,9335169523759611019379),(432,136349643120727),(433,8670983143871089336523),(440,8634062630277010899082),(447,76473708689116178658041971),(454,1080969473349263407),(471,85771571437601),(479,1139543209829310579),(480,76473192180282668304949362),(484,1916979),(489,138553096323126),(490,123709286916241),(497,1917146),(510,70730462473201303516487794),(514,851280397144834163),(517,9187491972433707212945),(521,36574175471421784959868953),(522,113259563843727),(528,106390084357094681826557981),(549,626470506330017346576241139827),(563,106114751733806),(585,67707963330606158870315041),(589,136352328237113),(608,1013426478284095623),(609,1139544861915750605),(625,123708950913169),(631,1917111),(635,66528104685657),(639,1139527816330846322),(651,888878731603387024313852297264),(653,9150670557827942711496),(654,1058466322579603590),(664,950359589014364275),(675,9335106467318923386994),(676,76473708761182572748939379),(684,72844864978737964850053272),(685,1139540460714762354),(693,130568453148416927244681254),(695,4464630027627306311705),(696,123709756219537),(701,123709554925713),(712,1761400),(727,1135043461982658740),(760,309521583996816496009782427728),(761,37783396393906147640672288),(763,96768432914478),(776,138553901924454),(777,218254266155014),(778,164380478373928),(779,5131994359914411147643331310567456),(780,222652312666118),(783,279807093454649707523289243680),(785,3547439),(786,1013430326641533073),(790,76473708761182572614697112),(792,19647258394225192691089440),(794,34154552733070276633559054),(804,3383607),(808,3547447),(810,132503030833198),(828,3514703),(837,3514711),(839,8486322025807008301102),(843,15100747921),(844,279807093454708262015361998880),(845,1445717610041311280),(850,3449191),(851,3481959),(862,1121520013012082833),(864,132504104632497),(867,11142342363015744405542),(870,299615645461887276137289482254),(874,3383631),(886,1080987069696835665),(887,138553096077336),(889,7140032177226189398194071995605024),(891,1116998272919207993),(896,1080981022584717456),(902,74962293205220159091564751),(930,1020135437826175645975857856537),(932,105565331071033),(940,12618117929805699014681),(942,117659959230487),(943,24181431311148993462222862),(945,139102986346675),(950,8486322022506594091054),(955,96768433111086),(957,138553096405056),(966,8671010166567827783815),(970,100949475365906288218857486),(973,108208011521560239305146455),(974,119857237680263),(975,138554573013104),(978,16913350874),(988,995415378242396315),(996,123708548259985),(997,8892389116998886039767),(998,13577312604387052888081),(1000,3383655),(1003,36573843362457421347078166),(1006,123158188490785),(1007,136349643186265),(1008,13577312604387119996975),(1009,3449209),(1013,3383599),(1019,36573843430029008950460454),(1027,11142297321521979711530),(1028,3023151),(1029,11806425149669892284448),(1035,11437526296992653131814),(1039,1013430877135569050),(1040,1139543212648317130),(1041,106115288629401),(1045,3514721),(1048,1139543211977146528),(1053,131955220553809),(1061,1139531116141191322),(1062,9187564032779678744752),(1063,869293695672983697),(1064,123709286916303),(1067,19647073926779507122053142),(1068,3449175),(1071,106115020226720),(1073,139104932995244),(1086,105563586494497),(1088,19647258394225192422604814),(1089,1139534415481421978),(1099,9150670557827942449320),(1103,3481969),(1105,12987516696336368525344),(1106,11806208971939372072977),(1110,1139543211977072800),(1114,113809252556943),(1116,7933032307878446350474),(1123,1761394),(1124,19647258394225192691040270),(1129,93469629595694),(1130,132505379938511),(1133,13208332681418425950255),(1134,129207784136843),(1135,1058466322848465038),(1137,129207784038539),(1139,1139543212648317098),(1141,1139544862318485724),(1146,2040035),(1148,1139531116342493384),(1152,279794095952431733781381193750),(1154,139104060407989),(1164,105563586428961),(1168,581900130225930512271197724686),(1170,1085491220020134095),(1181,136904298930380),(1184,132504104607790),(1187,9150598488137598763160),(1197,1139539913039519898),(1199,1139544861244612796),(1200,36572404367797585294180384),(1202,851278746333962378),(1205,8634067138824709456076),(1206,11806479192865420607517),(1207,8892344070006086434985),(1208,1139543212648169641),(1211,113809051148334),(1214,123709622419609),(1230,1013416031648391321),(1237,581901340000755290431814746247),(1245,36573843362462369485094944),(1248,123709354016928),(1249,8670983144970466771151),(1254,96718234826095207838384153),(1255,299615645461891771489036132384),(1256,596758433233301074223644999712),(1258,8892393606853006991505),(1261,1139531116543705242),(1266,4381495706021261461097490666356870),(1270,34155991687204313848217632),(1274,132503232192657),(1281,130305953980587),(1284,1504313881341321230),(1302,1085473625417654417),(1307,1058466323049865370),(1312,130306826453197),(1318,139104395559032),(1319,132503030800430),(1321,995415378242396298),(1330,106114214731921),(1333,12987052816778589241376),(1338,936862535436583047),(1345,11806425149670160719904),(1349,869298093719494705),(1353,1139539912234213546),(1359,68010084159090768928276624),(1360,1139544862318485692),(1370,120411087610010),(1371,132506251927705),(1376,869298094323531929),(1389,113809252540462),(1396,1135039063399309484),(1398,1058470171944542378),(1399,129206173147179),(1407,1035947225669755014),(1408,129207784546474),(1409,79170139185167),(1410,113259361722383),(1412,131954280636463),(1425,139103321661585),(1437,12987016787981637378080),(1444,74961702814824861019668632),(1451,1135028616763613340),(1452,9298172442926029996188),(1456,1085491220020134100),(1464,13577348635934797389872),(1470,1785971),(1472,1917043),(1475,1099002567986659442),(1479,255041945181199821217651351566),(1486,1892466),(1487,123158188392481),(1490,1013428127618662560),(1496,1058466322848104590),(1498,869298094189404320),(1504,12618009843414642122777),(1505,869283246352506959),(1507,1499250),(1513,981870491076845706),(1515,927826745054322822),(1517,100949106403997718168084494),(1527,2039894),(1544,2064499),(1545,1013430875323596833),(1549,131951059410991),(1556,1085495068646301872),(1557,1040428282355720238),(1558,1040437628204556334),(1563,126457662332999),(1568,1058466322915647623),(1570,1085496716705767594),(1572,1085496717511073962),(1575,8486515704233438339277),(1587,1121520016233332893),(1596,129206173704365),(1597,1085497268072161425),(1600,113643491624268673533354039),(1605,792727003308638254),(1606,1058466322915647559),(1607,108202661326189092844003375),(1614,933990),(1618,126447528566823),(1628,2064618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573716 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x122c11883990165 0x2ec0c381770172 0xc1c07483450432 0x32c5c040b381ee) (w 0x13412082b88177 0x1ddc2fb81010016 0x62c123818702ee 0x8c06580bb0026)) (q (w 0xa32011c00101ee 0x1dc07c8231013e 0x71403980dd0382 0x5343ee8b9f0216) (w 0x3dc0e8808b047e 0x9a039c13b0002 0x8c09d8073017e 0x23d402340238002))) (q (q (w 0x11e011800104a2 0x23540ad8aff074d 0x70c55a884d0052 0x2e02014c5b51096) (w 0x8e0118251008e 0xbac11e8267029d 0x9da023c1d101f2 0xb2c00582930142)) (q (w 0xb3c0f882df05ee 0x43c08681ed0caa 0x7440f982f3008e 0x8c00084ef00ae) (w 0x25dc12182908003 0x11e0008b7c8047 0xf8a039c2c703e9 0x5da03bc00103a2)))) (q (q (q (w 0x2c0fd82550202 0x1dc075834503ea 0xa1a050c047017a 0x28405dc3e3031a) (w 0xd1400081770432 0x11c03b81f504aa 0x40e887a480ef 0x25dc02d40a180ee)) (q (w 0x32e07583450016 0x1e9407ec18d04e9 0x28410c80770002 0x74c0094077808e) (w 0x40603b81d10143 0x8ec17783190305 0x7ec4bb8242824f 0x4b60f882b502ce))) (q (q (w 0x53e5be81950209 0x2e406484f70075 0x7c410b81a904aa 0x56e0c580b88077) (w 0x20ac06481150076 0x31c0e3865d0db2 0x1cb424d87230a0e 0xa0c1e9403b8e6a)) (q (w 0x1124163877b1376 0x141c0c6872703e2 0xec13a8611118e 0x2df408087350e62) (w 0x4a01dc001029e 0x2df401d812d03aa 0x40405e80770002 0x4540ad81f08077))))) (q (q (q (q (w 0x1f745cf82170192 0x213c0d540c7832a 0xccc01981e1075e 0x72406780228193) (w 0x3243ee8b9f0336 0x412011c001025a 0xec5be8023018e 0x1dc00080bd0202)) (q (w 0xee46e81be8047 0x27b416381fd05f5 0x126c3918507005a 0x1c7c392872d1076) (w 0x65439885ef0a3e 0x8c00081050e6a 0x8e00083e3008e 0x94013800d0209))) (q (q (w 0x8e39580010046 0x6fa013cb7d04a1 0x8a016c03b01ca 0xb82011c001004e) (w 0x2cea013cbd30526 0x99c13a4077828a 0x25c2063c251010e 0xbd40bb80b901b6)) (q (w 0x3260e885390272 0x25040fb80db0ac9 0x3dc0648104819f 0x3e2011c0010046) (w 0x99c0c680a70f72 0x74447385390272 0xb6133802c8203 0x2340c6824d01f1)))) (q (q (q (w 0x1a3c2b2801f050e 0x13c0fb823f0462 0xb408081d11282 0x8c00083e2809f) (w 0x40238bc68003 0x5dc12a81da8003 0x31e4529860c8047 0x62c0bc81770a82)) (q (w 0x1d62023c2df03e2 0x99c091408d8146 0xa6c1ff8370822b 0x25c4b7412383a2) (w 0x20c441849d15d2 0x5241ff82fd02ee 0xd140608b0105f2 0x39409180e9060e))) (q (q (w 0x45413380010496 0x1c02c830681cb 0x29d418f400781ca 0x127411040e590a2) (w 0x313c4bb80e481d3 0x32c27288c70152 0x407480430116 0xb4c0c4820c81cb)) (q (w 0x9d40c082ac8247 0xaec0ec8187039e 0x48c146801f0eee 0x3e411983450212) (w 0x7e00081d10182 0x16a054c1430151 0x90410c405b868a 0x1c00f84e50152)))))) (q (q (q (q (q (w 0x122c026805a8213 0x2a4075800b0212 0x136003801f09ca 0x904003801f0025) (w 0x7c026800506e2 0x92a002c00701ca 0x1e30184d506c6 0x61c026c2311851)) (q (w 0xd1406d800704ea 0x304119853305f2 0x16e13381d1005a 0x2a615d81931339) (w 0x10140cb82530615 0x3ae0028b7c81cb 0x4260e8800507c5 0x32a091cb230db1))) (q (q (w 0x5dc0c6828711c6 0x7d410c834504aa 0x86400280fd0182 0x32a07ec0eb0212) (w 0x3f41f140cb817a 0x2ec34740fd800a 0x86406580fd030e 0x140758109068a)) (q (w 0x25dc19b83a6800b 0x147400e84408177 0xf9411b834700be 0xc9c26a84d70126) (w 0x412b80b70496 0x77458085330116 0x135200ec26705f2 0xa5c2ae824b0f96)))) (q (q (q (w 0x11fc240801d04ea 0x429982f903da 0x2e200ec10d04ce 0x745c040b795b6) (w 0x8da00ec059000a 0x584182879d026a 0x12dc17840b98612 0x2e406d800709aa)) (q (w 0x49c14a824b06c6 0x99c17c853304ea 0xe745e98440800f 0x1c343b6833d023e) (w 0x92c5d280bb0f96 0xbe400383cd052e 0x99c00085331602 0x745be4007817a))) (q (q (w 0x67c0cc8776803b 0x18c25b832a8173 0x2ee15a81f10226 0x3ec28383611375) (w 0x2ac39687490e46 0x2dc5e981b90172 0x6a410b825502ee 0x1cc439380bb058e)) (q (w 0x40ca88c71526 0x22c05e801d000a 0xbda05bc1d10e6a 0x2dc08240b984ca) (w 0x2d5c01e40b78116 0x5944be80fb124a 0x9843ce805317a6 0x62c16581f10392))))) (q (q (q (q (w 0x1344a08187149e 0x3dc0648c4500f6 0x40e8808b016e 0xf605e801d000a) (w 0x1ee01e80a10009 0x25f41a481e302c9 0x12840d1831f0782 0x2de13881950a8e)) (q (w 0x32e205dc3330575 0x42c4638c4f016e 0xf400e80050002 0x4a05bc03d07c6) (w 0x2dc02681870316 0x74000803d00f6 0x7c4031895e807b 0x1cb45b8873480c7))) (q (q (w 0x18c16380e30d76 0x128439880a70a6a 0x7f400e8001032a 0x1ee00281d103da) (w 0x1c8c39b85070a2d 0x1cb439a879b0e92 0x231c3988727014f 0x1ec13a81b509be)) (q (w 0x7400281ed03fa 0x1c8a03dc03d03a2 0x180c39680b78362 0xdbc591817f0dee) (w 0x17c39a80490106 0xb1c10b82df0f3a 0x63404881f10986 0x7400081950e62)))) (q (q (q (w 0x1403d803b03a2 0x5cc17b4049807a 0xbec645868f0206 0x412018c1d10062) (w 0x1362024c07b0092 0x11fc2ae84d5153e 0x3124085853305f2 0x7440f680dd1282)) (q (w 0x5400c82c080bf 0x30dc3ac86f4802b 0x3ec346871f0e6a 0x984163801501c6) (w 0x2c0bb81f10526 0x293c02f8119031a 0x7b462481fd1282 0xf4002810f021a))) (q (q (w 0x231c39380f703a2 0x6600e80010092 0x7243ce8bd70611 0x7c406e8a4f02ee) (w 0x404027818d0062 0x12407b80190076 0xf400e800503a2 0xc600280a10033)) (q (w 0x64463800d1971 0x29044b54049803a 0x25944af860b0492 0x13e250810f0216) (w 0x1cd43988749016d 0x13c0f882c70e5a 0xc40248cb90942 0x1400e803d0032))))))) (q (q (q (q (q (q (w 0x62c0c3403d8002 0xf4018801303da 0xf8c00c801d000a 0x2ec07640198032) (w 0x92c00f810b03da 0x7e0e88019004a 0x4016800700b5 0x6fa003c01f03a2)) (q (w 0x3e4065818d11c6 0x1c00f81d10182 0x5dc2338310805b 0x74406c83330232) (w 0x26ac25881a48063 0xc407682e112ee 0x64012813b0002 0x19201ec02d000e))) (q (q (w 0x11c0958049812e 0x11e07681d10276 0x4640bb80f50091 0x4ec0e4812104ba) (w 0xa9c05387308093 0x62c0c3803b09be 0x7f4023804903e2 0x41c14980151916)) (q (w 0xc407682e10206 0x1c016803d0076 0x4ec00081d1003e 0x56403240078032) (w 0x246200fc13b0266 0x6cc032402d8082 0x1e9409d812b042e 0x174054813c8063)))) (q (q (q (w 0x42c09d8269061e 0x75415d830e807b 0x4ec01e83330026 0x1400e80070032) (w 0x9400687a50002 0xc200ec0070032 0x74076801f0216 0x400c8007000a)) (q (w 0x13404f80ce800b 0xbe415e8941052e 0x31c06c80f90a66 0x99c002800103a2) (w 0x1e00282511702 0x14000805f018d 0x2df400382671702 0x9d2003c00504a2))) (q (q (w 0x3e429982f9019a 0x661338b8103a2 0x22c04e80290165 0x27a00ec001000a) (w 0x3e417c88e7052e 0x7407b826703a2 0x176200cc0191702 0xf941a882370372)) (q (w 0x135426b85ff0126 0x11fc49d81dd00c6 0x2c0417c82751916 0x2e0408681d10a66) (w 0x1c0028001022a 0x2e02003c01904ce 0x400c800700be 0x141288b7d04ce))))) (q (q (q (q (w 0x21f408b8064800b 0x660c8874a800f 0x5dc0be81b904ed 0x7c410b81a917a6) (w 0x2d5c4f2401d83a2 0x5dc26a80ab0596 0x25f42718bd30226 0x14a014c3cd01ae)) (q (w 0xa405682e302ca 0x77c00e827503e6 0x6f40af821f03e2 0x99c2db82f91602) (w 0x1f402b808b178e 0x760e880050002 0xbac0af826711c5 0x403e80c101f2))) (q (q (w 0x2a014c1d1000a 0x1f4018c10d021e 0x601480050002 0x2f1a01ec6a70f35) (w 0x14000803b04ce 0x142778029003a 0x160c981768003 0x761a5816f1825)) (q (w 0x2e72014c0f90025 0x105201dc00100b2 0x8c61580970022 0xc1c1a280c10002) (w 0x2e0460880290076 0x284008c001173a 0xc45be402383a2 0x8c008800104c6)))) (q (q (q (w 0xc601880108053 0xee3768a6b0e55 0x181414e842701f5 0x120c109852302ca) (w 0x1a7401d84a100ea 0x16fc163872701c6 0x6e40d082ef0a06 0xc74139823704ca)) (q (w 0x7f4086810b0282 0xa4c14c801103da 0x234c0108735002a 0xc4000802301de) (w 0x64c15d40218052 0x992014c1d90172 0x8401482ef01e2 0x42c0f680310532))) (q (q (w 0x8601180110002 0x2df2002c0330009 0x5da010cb810042 0x1954022853905ea) (w 0x8412f801103da 0x2e045be80010046 0x464002830c8043 0x4ec0008c2d0066)) (q (w 0x99402482ee800b 0x322c1128027002a 0x42c081810705c2 0x1401680050002) (w 0x2e0401080230022 0x5600f8b9e800b 0x322a013c23f017d 0x543ee80dd0206)))))) (q (q (q (q (q (w 0x4ec0028027003e 0x2e7401180110042 0x16cc00085c10002 0xb545be40018002) (w 0xd540eb811b0a4e 0x16d4004823b0002 0x304419a800d032e 0xaf413382b6800b)) (q (w 0x1f72002cb81000a 0x8144644011803a 0x41258723002e 0xb1c12782170022) (w 0xd52008c731034e 0x14c416a8a371406 0x140088215032e 0x466088b8116fa))) (q (q (w 0x38200ac0050e45 0x1c7c39a874902f6 0x400280150e5a 0x207c3ee401d8e62) (w 0x8442988209042e 0x745be813b03f2 0x466088011000a 0x760e5861505ad)) (q (w 0x122c392835b031d 0xe43938a371106 0x273418f86f50b6a 0xb1c33c865713b6) (w 0x18c40bb863f0fd6 0x440d381b7100e 0x8145c08b7d12b6 0x1c7c396817b002a)))) (q (q (q (w 0x1cc440401f8002 0x1caa010c001040a 0x1dc18f86f50f92 0x20ac32b89db139a) (w 0x18fc3f582c70cf2 0x5ec10288070c62 0x1f4446d40238002 0x202c13586570aea)) (q (w 0x1854117402782f6 0x1cc30f4029839a 0x1bd42b8872b0052 0x9c13d827f0502) (w 0x1bc3938c370046 0x1c940108017160a 0x1c7c0bd801f15da 0x178c4ad80150e5a))) (q (q (w 0x99c5be85e51702 0x5660887310002 0x53400fc2170185 0x9409d80ff0fba) (w 0x2df42ed87370043 0x160028011002a 0x65c12d80090235 0xcd411d83bf0d82)) (q (w 0x3143914009857a 0x14e40b481a706aa 0x46133800111ce 0x218c00880170495) (w 0x2df400087370012 0x145c083130bb6 0x2439b401184ce 0x8412540098bb6))))) (q (q (q (q (w 0x4401280091822 0x16000800516fa 0x1c8a004c2c9057d 0x201c19a87eb01ce) (w 0x239c55081a704b2 0x439b8a4d0352 0x462ed8b8102ea 0x9645b8853505b1)) (q (w 0x1cc404383350e6a 0xa7c29a8054802b 0x273424d86f50586 0x1acc00a87230c6a) (w 0x5ec0f487eb0cae 0x1caa00ac7310002 0x14d424684a10d32 0x9c24d82c3055e))) (q (q (w 0x343928c370e46 0x19c00b8bb10e4e 0x443988737002a 0x2e042ed872d0002) (w 0x46133800516fa 0x6a4004825b1611 0x400881fd0e6e 0x1c7c2ed8b81000a)) (q (w 0x241429382088013 0x84424481a90ec6 0x240028c1116fa 0xb940bb40059702) (w 0x4341b388b88013 0x39416e401191ba 0x7a40f581fd034e 0x2084134801a802b)))) (q (q (q (w 0x26400dc8e70a72 0xeac60d89208047 0xd9c0088c41116a 0x1cc4087810d0016) (w 0x7f45e185568023 0x15ac13c82bf061a 0x1c942c8823b0a0e 0x1fac31186b30022)) (q (w 0x43400d80150e62 0x99c0068b7d002e 0x1cb40bd8c11000a 0x7454140118002) (w 0x56102820b0d8e 0x14d440388090aa9 0x310429581a70756 0x1caa00ec36715da))) (q (q (w 0x43ca806d0246 0xa0433c86f517de 0x7a431a863f0936 0x81400e872502f6) (w 0x1a6a016c0010e46 0x81436380150052 0x19e44158076802b 0x20ec00a863f0053)) (q (w 0x9ec37a8b230e56 0x30dc013827f0502 0x5c582806f0e4e 0x81400e8725005a) (w 0x43c00d800b0e62 0x1c8c5be85e5021a 0x4396817b0022 0x304428f800504ce)))))))) (q (q (q (q (q (q (q (w 0x23e2002cb810e3e 0x135420c83ab1412 0x112c5b0812911d6 0x1c9c030872b1062) (w 0x1c945be85490b7e 0x195c36a88630a72 0x2934079865d1056 0x460a0872300a2)) (q (w 0xa244e884e306c1 0x1c9c030872b079a 0x50439180010b7e 0x6145be40158a72) (w 0x1c940088b0318f6 0x3cc32e882b002a 0x14e44318a4d0936 0x504391800100a2))) (q (q (w 0x228a008c0051702 0x29aa00ac44312fa 0x14d414e401d9076 0x135436c87010f9a) (w 0x1c9439880151646 0x1d742b78900802b 0x128400a80278dea 0x16fc393801d0e56)) (q (w 0x20ac0f381a7012a 0x196c32e87eb113e 0x126c39a880b0cae 0x443988b7d040a) (w 0x400281410e46 0x1f8200ac0050b66 0x1fac44f81e715de 0xb610286570cb6)))) (q (q (q (w 0xb445285b30935 0x237c1d580790db2 0xd9c02583391882 0x1c8c0008b7d002a) (w 0x1cc40028b810282 0x2c8c01340158022 0x1974415801d0e56 0x1c8c24d87351016)) (q (w 0x50400b8727160a 0x1400080110e62 0x4600285b3002a 0x445be878d0095) (w 0x2e04000801500ce 0x14022871f000a 0x8aa008c5c1000b 0x1c9c2db87350892))) (q (q (w 0x4439680050b86 0x2ba00ac7310e4a 0xa2c61b86f50d2e 0x1cd42e185070e4e) (w 0x814008872d0b6e 0x1402b87230e62 0x5600a872b0002 0x8040a882cd05fd)) (q (w 0x195c349814703fe 0x25c41678214802f 0x1d7c46483ab058e 0x5a41ad81a703fa) (w 0x441088e70046 0xb6a00ec0990626 0x16dc0024023859e 0x8b401189f4804f))))) (q (q (q (q (w 0x6c00e8169160a 0x1c8c2ed8b7d0e6e 0x4392800500ae 0x441338313004e) (w 0x15ea008cb81002a 0x2c400840158886 0x42c3ee4005800a 0x7a008c0ff0042)) (q (w 0xc9443e401b8216 0x9409d800d06fe 0x6c0a6401d800a 0x9409d801d0fba) (w 0x24147401b800a 0x4400d40098276 0x7845da4011800a 0x246200dc33f01be))) (q (q (w 0x4ec08e887d0816 0x2df40088736803b 0x3460840118bb6 0x1600280250022) (w 0x141284011978e 0x8600288c6803f 0x2f02011c0051739 0x1c7c61b87350146)) (q (w 0x8c2f786f50e56 0x5340108727004f 0x1cd2016c01f000a 0xd84398872d139e) (w 0x23a018c6f70e46 0x3b4032832909fe 0x15640bb4033800a 0x20c45b0855b096e)))) (q (q (q (w 0x18b413682df112e 0xcc01885390376 0xb401180210e4e 0x2f1c00f80050002) (w 0xa0438f402d800a 0x192400b40318dea 0x1cdc0bd885704de 0x1c94395871f0e5a)) (q (w 0x1d7401880010dea 0xb40a687230042 0x189438540178046 0x195c08283df12da) (w 0x80c32487310db2 0x442b826f040a 0x5ec10e80398e6e 0x1437a871f0e5a))) (q (q (w 0x5c3918001005a 0xb639180310046 0x193c3458015085d 0x1cb40bd832304de) (w 0x1c943ae86bd0dee 0xa9c076871f00ca 0x5c016813b004a 0x145e380010046)) (q (w 0x5e1e48900802b 0x1cc40288863004d 0x1c9c3ae80171972 0x1c8c37a871f0042) (w 0x400a8005029a 0x2e7461b808c802f 0x8439382510e6a 0x1c7c37a80050bde)))))) (q (q (q (q (q (w 0xcc65c40279972 0x4ec07680650d7a 0x2f1c00a8017004e 0x141c03f4015800a) (w 0x18442ef877f0f46 0x5e15387370f3e 0x1dd43b884130ef1 0x9ba013c6fb0e7e)) (q (w 0x19243f18019194a 0x1d7440586570cb2 0x1cc439386f7004e 0x2f1c0008021003e) (w 0x1cd200cc023000a 0x14e438f872b0262 0x1bdc3938723004f 0x275425b8164805b))) (q (q (w 0xf3445689250a36 0x84040862d005a 0x2f1c01180190a72 0x342016c005002a) (w 0x1cb439a87450c92 0x235439186f50e3e 0x400c87270562 0x2f1c011802d09ca)) (q (w 0x7c0108005002a 0xca00cc02d07c6 0x6600c814d01fe 0x115c41585f30685) (w 0xe4137872b0c9e 0x5ec10e87370e6a 0x8c37a871f0e5a 0x400f86f70e46)))) (q (q (q (w 0xb600c8005178e 0x1d6465c8c8d0209 0x1cb4068864f0d16 0x1cd41e786f5173a) (w 0x53438f8065000e 0x400c802d054e 0x1e0028015178e 0x1c00ac0050329)) (q (w 0x1cb409f87348033 0x8c00086f5186e 0x1c7c00f80210e4e 0x3102016c00700ae) (w 0x62400589c310a2 0x26c1b381110546 0x1c9a018c0050086 0x1a7432880d10042))) (q (q (w 0x1f7c62083ab0996 0xc4151872b0016 0x32e4082804306ce 0x437a872d0e6a) (w 0x8c0168007000a 0x5da00cc01f0032 0x6438f402d8666 0x41200cc00700ae)) (q (w 0x9400680050056 0x6400381ab0296 0xf5401b81768057 0xb94012801f128e) (w 0x6409d801b027a 0x1932019c0070056 0xc4413c826f007a 0x2e1c26f81770452))))) (q (q (q (q (w 0xcc0d680e903aa 0x1d7415381370b5e 0x940068031003e 0x5ec09e82e502c6) (w 0x2e7409d801b0e5a 0x6438f802b000a 0xde000800700ae 0x7f40d3827902ad)) (q (w 0x64c42f8333061a 0x943ae813b000a 0x15c00c871f02f6 0x270201cc001000e) (w 0xe4019803707be 0x4ec00d813d0e5a 0xac0028b9d0032 0x5c3774037800e))) (q (q (w 0xf7c114831104f2 0x2d2401c8177079e 0x4f45ac872d05ca 0x9438f800d0276) (w 0x2e7400f80570032 0xdc003802b000a 0x4dc01c872c802f 0x145ce801703c2)) (q (w 0x7c00380190276 0x62c0c98244802f 0xb941fe849d0066 0x14000801b027a) (w 0x1c01580190276 0x1e00b83e3002e 0x273a00bc0290d51 0x1cb439887350892)))) (q (q (q (w 0x1c9c391849b0e56 0x7c01180010042 0x17cc05a81548033 0x1cd401384490e6e) (w 0x1c9c391849b0e56 0x2f1c00f80190042 0x49444b4019800a 0x1400085390376)) (q (w 0x9e01180071646 0x5c2014c1ad1385 0x1b4440873105a2 0x5ec0038725160a) (w 0xae00086d90406 0xa415184c10015 0x2e00283670086 0xaac03680270e61))) (q (q (w 0x128436c801f0e4e 0x1c0008b23118e 0x145ce872d0e3e 0x1c9a013c00b0e4a) (w 0x1c01085710056 0x145ce872d0e3e 0x6401387370016 0x5b40d7400b8e46)) (q (w 0x184c32186370436 0x1ac03480a50006 0x19240f4880704de 0x22944b086570fd6) (w 0x80c00f849b0e6a 0x147c0038b230db2 0x1cb40bd87230032 0x438f8005173a))))))) (q (q (q (q (q (w 0x145e3800b020a 0x14e401a860a8007 0x201c01f80708017 0x34c191862303d2) (w 0x1f5c3fb86cb01aa 0x11240bd85071902 0x1cac396849b040a 0x2c3988723173a)) (q (w 0x410b801f0e6a 0x2e7c042800501da 0x2e00182a70e3e 0x2ec4151807905d9) (w 0x14076810b06ce 0x86200cc003173e 0x40bd81eb034e 0x137c5c340278472))) (q (q (w 0xd04647858f07da 0x1f8c42c86a50b9a 0x1732014c0050002 0x1f4410d86c30b32) (w 0x4bc30c8c8f0c8a 0x9a015c0050002 0xa431d802b00de 0x9bc11c80a501aa)) (q (w 0x1c9461b8089102e 0x147c23c810b0032 0x1c8c005873701da 0x145ce872d02f6) (w 0x112424d80010e3e 0xc153801f0e6a 0x2e00581050e56 0xe341d58b8f0e59)))) (q (q (q (w 0x1af463387251606 0x4ec000801d0046 0x2c55b871f054e 0xc07680070022) (w 0x145c06b83168033 0x1cd40bd82050a0e 0x1cb439b849b0e62 0x4ac00c8723173a)) (q (w 0x4438f800b156e 0xc09d802501da 0xe00380050002 0x1c9c224802f0c2d) (w 0x205c327882b0042 0x8e4011872d02f6 0xc38f80010026 0x32e2005c7350e46))) (q (q (w 0x7c395800b0006 0x89c162400b8022 0x410b84ad0926 0x3b40858b9f0006) (w 0x32e400183e30016 0x5ec64e400b8006 0x7c101873512c2 0x1c7c65c8b230db2)) (q (w 0x400982390e46 0x2c0018007000a 0x3b40958cb88023 0xc00380110276) (w 0xe0028bc70016 0xa94173400b802a 0x46003800302ba 0x14087833102ed))))) (q (q (q (q (w 0x46c01640138006 0x453282e50026 0x1c001815d000a 0xaa4198884e8027) (w 0x560018007000a 0x5ec283801709e5 0x1cb439a8731186e 0x11e438f872b0e4a)) (q (w 0xc02b80230002 0x8439380110a3e 0x28b41508822802f 0xc003815d002e) (w 0x1cd422485f0802f 0x1cac41d84990e5a 0x64c56040198e16 0x5745328009003b))) (q (q (w 0x1cc2004c0070006 0x5408587370032 0x1c9c01180110016 0xcb400440118042) (w 0x4c00180170022 0x1cb403687308013 0x1cb2008c6d90e4a 0x1b5436c872517b6)) (q (w 0x54c00d40138d26 0x1bca00ac003000e 0x2c14005872b0026 0x8439380010012) (w 0xa3c00a801f0046 0x5da004c009002a 0x57453282e5003a 0x412009c0070006)))) (q (q (q (w 0x2600480178016 0x14576818d03e1 0x6dc54581e48033 0x1a743118019034e) (w 0x1cb465c842102f6 0x1c7c39b870b0e6a 0x2c0038001001e 0x231c3938251173a)) (q (w 0xa3c0048057000a 0x1cac00180150026 0x81c3664009802e 0x1d2c3a78747076e) (w 0x94400087410dba 0x15c44638727041e 0x15c00380050012 0xc458280110006))) (q (w 0x83c00080231972 0x15c44638727001a 0xc00380050012 0xc463800d020a) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h61 h79 h95 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573716 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1187,Z2109,Z3222⟩,⟨(R Z347 u79 79),Z1400,Z2320,Z3704⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),(R u123 Z2640 123),Z3931⟩,⟨Z950,(R u98 Z1937 98),Z2947,Z4105⟩⟩,⟨⟨(R u65 Z127 65),Z1218,(R u98 Z2158 98),Z3337⟩,⟨Z406,Z1437,Z2358,Z3774⟩,⟨Z703,Z1746,(R u61 Z2720 61),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z2998,Z4130⟩⟩,⟨⟨(R u1 Z207 1),Z1268,(R Z2218 u111 111),Z3543⟩,⟨Z471,(R (R Z1497 u95 95) u125 125),Z2381,Z3854⟩,⟨Z790,Z1799,Z2788,Z4038⟩,⟨(R Z1070 u81 81),Z2039,(R u127 (R u123 Z3062 123) 127),Z4162⟩⟩,⟨⟨Z288,(R u82 Z1331 82),Z2256,Z3620⟩,⟨(R Z559 u79 79),Z1534,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3903⟩,⟨Z822,Z1880,(R (R Z2907 u119 119) u128 128),Z4061⟩,⟨(R u82 Z1121 82),Z2058,(R u63 (R u61 Z3128 61) 63),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1197,(R Z2116 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨Z372,Z1406,(R (R Z2326 u111 111) u125 125),Z3721⟩,⟨Z653,Z1649,Z2655,Z3939⟩,⟨(R Z964 u81 81),(R u98 Z1944 98),(R u123 Z2954 123),Z4111⟩⟩,⟨⟨Z139,Z1225,Z2170,Z3439⟩,⟨(R u65 Z434 65),Z1442,Z2363,Z3791⟩,⟨Z715,(R Z1770 u33 33),Z2745,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),(R Z3012 u114 114),Z4136⟩⟩,⟨⟨(R u65 Z231 65),(R Z1282 u81 81),Z2229,Z3572⟩,⟨Z498,Z1503,(R (R Z2459 u47 47) u64 64),Z3863⟩,⟨Z794,(R u98 Z1827 98),(R Z2802 u114 114),Z4045⟩,⟨Z1076,Z2043,(R (R Z3092 u59 59) u64 64),Z4167⟩⟩,⟨⟨Z303,Z1341,Z2265,Z3639⟩,⟨Z565,Z1539,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3909⟩,⟨(R Z826 u79 79),Z1893,Z2912,Z4067⟩,⟨(R (R Z1154 u31 31) u55 55),Z2062,(R u63 (R u61 Z3138 61) 63),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1210,(R u34 Z2134 34),Z3317⟩,⟨Z396,Z1423,Z2341,Z3756⟩,⟨(R Z665 u79 79),(R (R Z1657 u95 95) u128 128),Z2680,Z3951⟩,⟨(R Z969 u81 81),(R (R Z1979 u47 47) u55 55),Z2966,Z4115⟩⟩,⟨⟨Z174,Z1229,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨(R u65 Z443 65),Z1447,Z2368,Z3823⟩,⟨Z719,Z1781,(R Z2751 u125 125),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1051,Z2016,(R u127 (R u123 Z3045 123) 127),Z4140⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1308 18),Z2236,Z3579⟩,⟨Z522,Z1516,Z2474,Z3874⟩,⟨Z814,(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z4049⟩,⟨(R u18 Z1089 18),Z2047,(R u123 Z3099 123),(R u18 Z1089 18)⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1367 u31 31) u59 59),Z2269,Z3661⟩,⟨Z594,Z1545,(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),Z2922,Z4073⟩,⟨Z1167,Z2076,(R u61 Z3182 61),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1214,(R u98 Z2151 98),Z3325⟩,⟨Z402,Z1428,Z2345,Z3762⟩,⟨Z694,(R u98 Z1735 98),(R Z2694 u114 114),Z3958⟩,⟨(R u82 Z999 82),Z1988,Z2978,Z4124⟩⟩,⟨⟨Z187,Z1235,(R u123 Z2210 123),Z3536⟩,⟨(R u65 Z450 65),Z1490,Z2374,Z3831⟩,⟨Z723,Z1791,Z2781,Z4019⟩,⟨Z1063,Z2025,(R u127 (R u123 Z3055 123) 127),Z4157⟩⟩,⟨⟨Z262,(R u82 Z1323 82),Z2250,Z3616⟩,⟨Z542,Z1529,(R (R Z2485 u111 111) u128 128),(R (R Z3897 u15 15) u79 79)⟩,⟨Z818,Z1850,Z2897,Z4055⟩,⟨(R u82 Z1113 82),Z2054,(R Z3123 u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨Z333,Z1394,Z2276,Z3686⟩,⟨Z614,Z1606,Z2624,Z3924⟩,⟨Z917,(R u34 Z1916 34),(R u123 Z2940 123),Z4077⟩,⟨(R (R Z1180 u95 95) u119 119),Z2096,Z3195,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1190,(R Z2112 u97 97),Z3223⟩,⟨(R Z348 u79 79),Z1401,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z650,(R (R Z1631 u31 31) u64 64),(R Z2643 u119 119),Z3935⟩,⟨Z960,(R u98 Z1938 98),Z2948,Z4108⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u98 Z2160 98),Z3339⟩,⟨(R u1 Z414 1),Z1438,Z2359,Z3784⟩,⟨Z704,Z1763,Z2732,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u82 Z1011 82),(R Z2007 u119 119),Z3003,Z4131⟩⟩,⟨⟨(R u65 Z221 65),Z1273,Z2223,Z3559⟩,⟨Z486,(R Z1498 u125 125),Z2435,Z3858⟩,⟨Z791,(R u34 Z1802 34),Z2793,Z4039⟩,⟨(R Z1071 u81 81),Z2040,(R u127 (R u123 Z3063 123) 127),Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2258,Z3632⟩,⟨(R Z561 u79 79),Z1535,Z2525,Z3906⟩,⟨Z823,Z1881,(R (R Z2909 u119 119) u128 128),Z4062⟩,⟨Z1129,Z2059,(R u63 (R u61 Z3135 61) 63),Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1199,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨Z387,Z1413,(R (R Z2328 u111 111) u125 125),Z3722⟩,⟨Z654,(R (R Z1654 u95 95) u128 128),Z2656,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z965 u81 81),(R u98 Z1948 98),Z2958,Z4112⟩⟩,⟨⟨Z158,Z1226,(R (R Z2191 u47 47) u59 59),Z3458⟩,⟨(R u65 Z437 65),Z1443,Z2364,Z3792⟩,⟨Z716,Z1777,(R (R Z2747 u119 119) u125 125),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1038,Z2011,(R Z3013 u114 114),Z4137⟩⟩,⟨⟨(R u65 Z232 65),(R Z1285 u81 81),Z2230,Z3575⟩,⟨(R Z507 u66 66),Z1512,(R (R Z2460 u47 47) u64 64),Z3864⟩,⟨Z795,(R u98 Z1828 98),(R Z2804 u114 114),Z4046⟩,⟨(R u18 Z1081 18),Z2044,(R (R Z3093 u59 59) u64 64),(R u18 Z1081 18)⟩⟩,⟨⟨Z306,(R (R Z1363 u31 31) u59 59),Z2266,Z3641⟩,⟨Z588,Z1540,Z2594,Z3912⟩,⟨(R Z827 u79 79),Z1894,(R u61 Z2917 61),Z4068⟩,⟨(R (R Z1155 u31 31) u55 55),Z2063,(R u63 (R u61 Z3139 61) 63),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1211,(R u34 Z2137 34),Z3321⟩,⟨Z399,Z1425,Z2342,Z3758⟩,⟨(R Z666 u79 79),(R Z1658 u128 128),Z2690,Z3952⟩,⟨(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),Z2968,Z4119⟩⟩,⟨⟨Z184,Z1230,(R u123 Z2199 123),Z3496⟩,⟨(R u65 Z446 65),Z1478,Z2369,Z3826⟩,⟨Z720,Z1782,(R (R Z2752 u119 119) u125 125),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1053,Z2019,(R u127 (R u123 Z3049 123) 127),Z4153⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2240,Z3602⟩,⟨Z528,Z1525,Z2476,Z3875⟩,⟨Z815,(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z4050⟩,⟨(R u82 Z1103 82),Z2051,(R u123 Z3100 123),(R u82 Z1103 82)⟩⟩,⟨⟨Z329,Z1369,Z2272,Z3670⟩,⟨Z599,Z1546,(R (R Z2619 u55 55) u59 59),Z3917⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),(R u61 Z2929 61),Z4074⟩,⟨(R Z1176 u95 95),(R Z2089 u33 33),(R u61 Z3183 61),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1215,(R u98 Z2152 98),Z3327⟩,⟨Z403,Z1432,Z2354,Z3763⟩,⟨Z695,(R u98 Z1736 98),(R Z2697 u114 114),Z3959⟩,⟨(R u82 Z1000 82),Z1991,(R Z2990 u50 50),Z4127⟩⟩,⟨⟨(R Z188 u66 66),(R Z1260 u17 17),Z2211,Z3539⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),Z2375,Z3832⟩,⟨Z777,(R Z1793 u97 97),Z2782,Z4030⟩,⟨Z1064,Z2028,(R u127 (R u123 Z3056 123) 127),Z4159⟩⟩,⟨⟨Z275,(R u82 Z1325 82),Z2253,Z3617⟩,⟨Z546,Z1530,(R (R Z2486 u111 111) u128 128),Z3900⟩,⟨Z819,Z1852,Z2898,Z4056⟩,⟨(R u82 Z1114 82),Z2055,(R u63 (R u61 Z3125 61) 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z336,Z1395,Z2307,Z3688⟩,⟨Z615,Z1623,Z2630,Z3925⟩,⟨Z935,(R u34 Z1922 34),(R u123 Z2941 123),Z4078⟩,⟨(R (R Z1181 u95 95) u119 119),Z2097,(R Z3203 u64 64),(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨Z353,Z1403,(R Z2324 u111 111),Z3716⟩,⟨Z651,Z1643,Z2647,Z3937⟩,⟨Z961,(R u98 Z1942 98),(R u123 Z2952 123),Z4109⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R u98 Z2161 98),Z3385⟩,⟨(R u1 Z420 1),Z1439,Z2361,Z3787⟩,⟨Z711,Z1766,Z2733,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),Z3004,Z4132⟩⟩,⟨⟨(R u65 Z226 65),Z1274,Z2224,Z3560⟩,⟨Z489,(R (R Z1499 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z792,(R u34 Z1811 34),Z2794,Z4040⟩,⟨(R Z1072 u81 81),Z2041,(R u123 Z3068 123),Z4165⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),Z2261,Z3633⟩,⟨(R Z563 u79 79),Z1536,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3907⟩,⟨(R Z824 u79 79),Z1886,(R (R Z2910 u119 119) u128 128),Z4063⟩,⟨(R (R Z1151 u31 31) u55 55),Z2060,(R u63 (R u61 Z3136 61) 63),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1200,(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨Z388,Z1414,Z2329,Z3724⟩,⟨Z663,(R (R Z1655 u95 95) u128 128),Z2678,Z3946⟩,⟨(R Z966 u81 81),(R u98 Z1950 98),(R Z2963 u125 125),Z4113⟩⟩,⟨⟨Z172,Z1227,(R (R Z2193 u47 47) u59 59),Z3488⟩,⟨(R u65 Z440 65),Z1444,Z2365,Z3813⟩,⟨Z717,Z1778,(R (R Z2748 u119 119) u125 125),(R (R Z3975 u15 15) u79 79)⟩,⟨Z1039,Z2013,(R Z3015 u114 114),Z4138⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),Z2233,Z3577⟩,⟨(R Z510 u66 66),Z1513,(R Z2461 u64 64),Z3866⟩,⟨Z796,(R u98 Z1829 98),(R Z2805 u114 114),Z4047⟩,⟨(R u18 Z1083 18),Z2045,(R (R Z3094 u59 59) u64 64),(R u18 Z1083 18)⟩⟩,⟨⟨Z310,(R (R Z1364 u31 31) u59 59),Z2267,Z3642⟩,⟨Z590,Z1541,Z2604,Z3914⟩,⟨(R u18 Z894 18),Z1898,(R u61 Z2918 61),Z4069⟩,⟨Z1156,Z2064,(R u63 (R u61 Z3140 61) 63),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1212,(R u98 Z2145 98),Z3323⟩,⟨Z400,Z1426,Z2343,Z3759⟩,⟨(R Z670 u79 79),(R u34 Z1723 34),Z2691,Z3955⟩,⟨(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z2969,Z4121⟩⟩,⟨⟨Z185,Z1231,(R u123 Z2204 123),Z3517⟩,⟨(R u65 Z447 65),Z1479,Z2370,Z3828⟩,⟨Z721,Z1789,Z2753,(R (R Z3979 u15 15) u79 79)⟩,⟨Z1057,Z2020,(R u127 (R u123 Z3050 123) 127),Z4155⟩⟩,⟨⟨Z249,(R u82 Z1319 82),Z2241,Z3613⟩,⟨Z532,Z1527,(R (R Z2482 u111 111) u128 128),Z3881⟩,⟨Z816,(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z4053⟩,⟨(R u82 Z1107 82),Z2052,(R u123 Z3101 123),(R u82 Z1107 82)⟩⟩,⟨⟨Z330,(R u123 Z1371 123),Z2273,Z3680⟩,⟨Z612,Z1547,(R (R Z2620 u55 55) u59 59),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u61 Z2930 61),Z4075⟩,⟨(R (R Z1177 u95 95) u119 119),Z2091,(R u61 Z3184 61),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1216,(R u98 Z2154 98),Z3328⟩,⟨Z404,Z1433,Z2356,Z3764⟩,⟨Z700,(R u98 Z1739 98),(R Z2699 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z1007 82),Z1997,Z2992,Z4128⟩⟩,⟨⟨(R Z190 u66 66),Z1262,(R u123 Z2212 123),Z3540⟩,⟨Z455,(R (R Z1495 u95 95) u125 125),Z2377,Z3848⟩,⟨Z788,(R Z1794 u97 97),Z2783,Z4034⟩,⟨Z1065,Z2031,(R u127 (R u123 Z3057 123) 127),Z4160⟩⟩,⟨⟨Z281,(R u82 Z1328 82),Z2254,Z3618⟩,⟨Z547,Z1532,(R Z2487 u128 128),Z3901⟩,⟨Z820,Z1866,Z2901,Z4059⟩,⟨(R u82 Z1115 82),Z2056,(R u63 (R u61 Z3126 61) 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z342,Z1398,Z2309,Z3690⟩,⟨Z616,(R (R Z1628 u31 31) u64 64),(R u123 Z2634 123),Z3929⟩,⟨Z948,(R u98 Z1932 98),(R u123 Z2942 123),Z4103⟩,⟨Z1182,Z2102,Z3220,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨Z360,Z1404,(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z652,Z1644,Z2652,Z3938⟩,⟨Z962,(R u98 Z1943 98),(R u123 Z2953 123),Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R u98 Z2163 98),Z3437⟩,⟨(R u1 Z421 1),Z1440,Z2362,Z3789⟩,⟨Z713,(R Z1769 u33 33),Z2736,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3010,Z4135⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2228,Z3561⟩,⟨Z497,Z1500,(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z793,(R u98 Z1826 98),Z2799,Z4044⟩,⟨(R Z1074 u81 81),Z2042,Z3071,Z4166⟩⟩,⟨⟨Z300,Z1337,Z2262,Z3635⟩,⟨(R Z564 u79 79),Z1538,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3908⟩,⟨(R Z825 u79 79),Z1892,(R Z2911 u128 128),Z4064⟩,⟨(R (R Z1153 u31 31) u55 55),Z2061,(R u63 (R u61 Z3137 61) 63),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1202,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨Z391,Z1421,Z2333,Z3745⟩,⟨Z664,(R (R Z1656 u95 95) u128 128),Z2679,Z3949⟩,⟨(R Z967 u81 81),Z1958,Z2965,Z4114⟩⟩,⟨⟨Z173,Z1228,(R (R Z2195 u47 47) u59 59),Z3493⟩,⟨(R u65 Z441 65),Z1445,Z2367,Z3817⟩,⟨Z718,Z1779,(R (R Z2750 u119 119) u125 125),(R (R Z3976 u15 15) u79 79)⟩,⟨(R Z1048 u17 17),Z2014,(R Z3017 u114 114),Z4139⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2235,Z3578⟩,⟨Z512,Z1515,Z2472,Z3868⟩,⟨Z797,(R u98 Z1836 98),Z2859,Z4048⟩,⟨(R u18 Z1087 18),Z2046,(R (R Z3096 u59 59) u64 64),(R u18 Z1087 18)⟩⟩,⟨⟨Z316,(R (R Z1366 u31 31) u59 59),Z2268,Z3651⟩,⟨Z593,Z1542,(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1900 u97 97),(R u61 Z2919 61),Z4070⟩,⟨Z1158,Z2068,Z3177,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1213,(R u98 Z2148 98),Z3324⟩,⟨Z401,Z1427,Z2344,Z3760⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2692,Z3956⟩,⟨(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),Z2977,Z4122⟩⟩,⟨⟨Z186,Z1234,(R u123 Z2206 123),Z3521⟩,⟨(R u65 Z449 65),Z1481,Z2371,Z3829⟩,⟨Z722,Z1790,(R Z2778 u50 50),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1058,Z2021,(R u127 (R u123 Z3051 123) 127),Z4156⟩⟩,⟨⟨Z261,(R u82 Z1322 82),Z2242,Z3614⟩,⟨Z541,Z1528,(R (R Z2484 u111 111) u128 128),Z3896⟩,⟨Z817,(R u98 Z1840 98),(R (R Z2884 u55 55) u64 64),Z4054⟩,⟨(R u82 Z1109 82),Z2053,(R u123 Z3106 123),(R u82 Z1109 82)⟩⟩,⟨⟨Z332,(R Z1388 u95 95),Z2274,Z3683⟩,⟨Z613,Z1552,(R u123 Z2622 123),Z3923⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),(R u61 Z2931 61),Z4076⟩,⟨(R (R Z1179 u95 95) u119 119),Z2094,(R u61 Z3187 61),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1217,(R u98 Z2157 98),Z3335⟩,⟨Z405,Z1436,Z2357,Z3773⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z2997,Z4129⟩⟩,⟨⟨(R u1 Z206 1),Z1267,(R u123 Z2216 123),Z3542⟩,⟨Z460,(R (R Z1496 u95 95) u125 125),Z2380,Z3849⟩,⟨Z789,(R Z1796 u97 97),Z2787,Z4035⟩,⟨Z1069,Z2034,(R u127 (R u123 Z3061 123) 127),Z4161⟩⟩,⟨⟨Z287,(R u82 Z1329 82),Z2255,Z3619⟩,⟨Z558,Z1533,Z2488,Z3902⟩,⟨Z821,(R Z1877 u33 33),(R (R Z2906 u119 119) u128 128),Z4060⟩,⟨(R u82 Z1120 82),Z2057,(R u63 (R u61 Z3127 61) 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z345,Z1399,Z2311,Z3697⟩,⟨Z617,(R (R Z1629 u31 31) u64 64),(R u123 Z2635 123),Z3930⟩,⟨Z949,(R u98 Z1936 98),Z2946,Z4104⟩,⟨Z1184,Z2103,Z3221,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
